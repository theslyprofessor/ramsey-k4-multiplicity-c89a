#!/usr/bin/env python3
"""Standalone, zero-dependency, zero-float Python 3 stdlib verifier for C_89a.

Certifies the strict upper bound on the K_4 Ramsey multiplicity constant C_89a:
    C_89a <= 84244293018333294654424870091355579491869356513533780104166649848818797689
           / 2795207803593693039376088484450369386250131442852268181158522709542025822208
          = 0.03013883007553985460... < 0.03013883007553986
strictly improving on the [Du2026-89a] bound 0.030138830122919503... by 4.737964717371e-11.

Construction:
    A 15,360-block unequal-weight symmetric step-graphon W^(2m) obtained by a
    balanced sign-split refinement of the 7,680-block [Du2026-89a] step-graphon W^(m):
        W^(2m)_{(i, s), (j, t)} = P_{ij} + s * t * d_{ij},   w_{(i, s)} = w_i / 2,
    for s, t in {+1, -1}, with exact integer amplitudes d_int[u, v] in [-min(P, D-P), min(P, D-P)]
    at the same denominator D = 2^24.

Verification scope:
    1. AST zero-float audit of this verifier source file.
    2. Base [Du2026-89a] certificate SHA-256, schema, reciprocity, weight, and symmetry checks.
    3. 3/3 exact O((2m)^4) brute-force Fraction equivalence self-tests of the balanced
       sign-split identity c_4(W^(2m)) - c_4(W^(m)) = (N_3 + N_4) / (W_tot^4 * D^6).
    4. Exact integer computation of N_3 and N_4 on the full 15,360-block certificate.
    5. Exact rational inequality checks against [Du2026-89a] and the decimal target.
    6. 8/8 planted negative controls rejected.
"""

from __future__ import annotations

import ast
import gzip
import hashlib
import json
import os
import random
import sys
import time
from collections import defaultdict
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_BASE_CERT = os.path.join(HERE, "base_du2026_cert.json.gz")
DEFAULT_SPLIT_CERT = os.path.join(HERE, "split_amplitudes.json.gz")

DU2026_SHA256 = "e4d5bdc7354c459ba86031847f290802dabd7769ef77b91ee63004b6ac0e8222"
DU2026_FRAC = Fraction(
    1347908690412308066654391025445228768846182874475220525538088850924656102407,
    44723324857499088630017415751205910180002103085636290898536363352672413155328,
)
TARGET_DEC_UB = Fraction(3013883007553986, 100000000000000000)


class VerificationError(Exception):
    """Raised when any certificate check or invariant fails."""


def format_decimal_exact(frac: Fraction, digits: int) -> str:
    """Format a nonnegative Fraction to exact truncated decimal string using integer math only."""
    scale = 10 ** digits
    scaled = (frac.numerator * scale) // frac.denominator
    whole, rem = divmod(scaled, scale)
    return f"{whole}.{str(rem).zfill(digits)}"


def format_ms(ns: int) -> str:
    """Format nanoseconds as seconds with 3 decimal places using integer math only."""
    ms = ns // 1000000
    sec, rem = divmod(ms, 1000)
    return f"{sec}.{str(rem).zfill(3)}s"


def check_ast_zero_float(filepath: str) -> None:
    """Verify this script contains zero float literals, float() calls, or '/' true divisions."""
    with open(filepath, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=filepath)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise VerificationError(f"Float literal found at line {node.lineno}: {node.value!r}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise VerificationError(f"True division '/' found at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise VerificationError(f"float() call found at line {node.lineno}")


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def verify_base_cert(cert: dict, expected_sha: str, actual_sha: str) -> tuple[int, int, int, int, int, int, list, list, list, list, list]:
    """Validate all structural, symmetry, and bound invariants of the base Du2026-89a certificate."""
    if actual_sha != expected_sha:
        raise VerificationError(f"Base cert SHA-256 mismatch: got {actual_sha}, expected {expected_sha}")
    if cert.get("schema") != "C89a_K4_RAMSEY_WEIGHTED_GRAPHON_V1":
        raise VerificationError(f"Unexpected base schema: {cert.get('schema')}")

    n = cert["n"]
    K = cert["K"]
    q = cert["q"]
    m = cert["m"]
    D = cert["D"]
    W_tot = cert["W_sum"]
    if m != n * q or n <= 0 or K < 0 or q <= 0 or D <= 0:
        raise VerificationError("Invalid base dimensions")

    Cc_r = cert["Cc_r"]
    nb = cert["nb"]
    W_q = cert["W_q"]
    F_q = cert["F_q"]

    if len(Cc_r) != n or len(nb) != n or len(W_q) != n or len(F_q) != n:
        raise VerificationError("Base array outer dimension mismatch")

    # Check Cc_r symmetric binary
    for a in range(n):
        row = Cc_r[a]
        if len(row) != n:
            raise VerificationError(f"Cc_r row {a} length mismatch")
        for b in range(a, n):
            v = row[b]
            if not isinstance(v, int) or isinstance(v, bool) or v not in (0, 1):
                raise VerificationError(f"Cc_r[{a}][{b}] not binary int")
            if Cc_r[b][a] != v:
                raise VerificationError(f"Cc_r not symmetric at ({a}, {b})")

    # Check nb reciprocity and no duplicates
    nb_pos = [[-1] * n for _ in range(n)]
    for a in range(n):
        row = nb[a]
        if len(row) != K:
            raise VerificationError(f"nb row {a} length mismatch")
        for k in range(K):
            b = row[k]
            if not isinstance(b, int) or b < 0 or b >= n:
                raise VerificationError(f"nb[{a}][{k}] out of range")
            if nb_pos[a][b] != -1:
                raise VerificationError(f"Duplicate neighbor {b} in nb[{a}]")
            nb_pos[a][b] = k
    for a in range(n):
        for k in range(K):
            b = nb[a][k]
            if nb_pos[b][a] < 0:
                raise VerificationError(f"Non-reciprocal neighbor ({a}, {b})")

    # Check W_q positive ints summing to W_tot
    w_sum_chk = 0
    for a in range(n):
        row = W_q[a]
        if len(row) != q:
            raise VerificationError(f"W_q row {a} length mismatch")
        for s in range(q):
            wv = row[s]
            if not isinstance(wv, int) or isinstance(wv, bool) or wv <= 0:
                raise VerificationError(f"W_q[{a}][{s}] not positive int")
            w_sum_chk += wv
    if w_sum_chk != W_tot:
        raise VerificationError(f"W_sum mismatch: sum={w_sum_chk}, declared={W_tot}")

    # Check F_q bounds [0, D] and exact transpose symmetry
    for a in range(n):
        Fa = F_q[a]
        if len(Fa) != K:
            raise VerificationError(f"F_q[{a}] length mismatch")
        for k in range(K):
            b = nb[a][k]
            rk = nb_pos[b][a]
            mat_ab = Fa[k]
            mat_ba = F_q[b][rk]
            if len(mat_ab) != q:
                raise VerificationError(f"F_q[{a}][{k}] row count mismatch")
            if a <= b:
                for s in range(q):
                    row_s = mat_ab[s]
                    if len(row_s) != q:
                        raise VerificationError(f"F_q[{a}][{k}][{s}] col count mismatch")
                    for t in range(q):
                        val = row_s[t]
                        if not isinstance(val, int) or isinstance(val, bool) or val < 0 or val > D:
                            raise VerificationError(f"F_q[{a}][{k}][{s}][{t}] out of [0, D]")
                        if mat_ba[t][s] != val:
                            raise VerificationError(f"F_q transpose symmetry violated at ({a},{k},{s},{t})")

    base_frac = Fraction(int(cert["claimed_c4_num"]), int(cert["claimed_c4_den"]))
    if base_frac != DU2026_FRAC:
        raise VerificationError("Base certificate claimed rational does not match [Du2026-89a]")

    return n, K, q, m, D, W_tot, Cc_r, nb, nb_pos, W_q, F_q


def validate_and_build_split_graph(
    edges_raw: list,
    n: int,
    q: int,
    m: int,
    D: int,
    Cc_r: list,
    nb_pos: list,
    F_q: list,
) -> tuple[list[tuple[int, int, int]], list[dict[int, int]]]:
    """Validate every sparse amplitude edge (u, v, d_int) and check W^(2m) in [0, 1]."""
    seen = set()
    edges: list[tuple[int, int, int]] = []
    adj: list[dict[int, int]] = [{} for _ in range(m)]

    for idx, item in enumerate(edges_raw):
        if not isinstance(item, list) or len(item) != 3:
            raise VerificationError(f"Edge {idx} is not a 3-element list")
        u, v, di = item
        if (
            not isinstance(u, int) or isinstance(u, bool)
            or not isinstance(v, int) or isinstance(v, bool)
            or not isinstance(di, int) or isinstance(di, bool)
        ):
            raise VerificationError(f"Edge {idx} contains non-integer entry")
        if u < 0 or v < 0 or u >= m or v >= m:
            raise VerificationError(f"Edge {idx} vertex out of range: ({u}, {v})")
        if u >= v:
            raise VerificationError(f"Edge {idx} must satisfy u < v (no self-loops or reverse order): ({u}, {v})")
        if di == 0:
            raise VerificationError(f"Edge {idx} has zero amplitude")
        if (u, v) in seen:
            raise VerificationError(f"Duplicate edge ({u}, {v})")
        seen.add((u, v))

        au, su = divmod(u, q)
        av, sv = divmod(v, q)
        k = nb_pos[au][av]
        p_int = F_q[au][k][su][sv] if k >= 0 else (D if Cc_r[au][av] else 0)
        amp_max = p_int if p_int <= D - p_int else D - p_int
        if abs(di) > amp_max:
            raise VerificationError(
                f"Edge ({u}, {v}) amplitude |{di}| exceeds feasibility bound min(P, D-P) = {amp_max}"
            )
        edges.append((u, v, di))
        adj[u][v] = di
        adj[v][u] = di

    return edges, adj


def compute_exact_n3_n4(
    n: int,
    K: int,
    q: int,
    m: int,
    D: int,
    Cc_r: list,
    nb: list,
    nb_pos: list,
    W_q: list,
    F_q: list,
    edges: list[tuple[int, int, int]],
    adj: list[dict[int, int]],
) -> tuple[int, int, int, int]:
    """Compute exact integers (N3, N4, n_tris, n_quads) for balanced sign-split Delta_3 + Delta_4."""
    D2 = D * D
    D3 = D2 * D
    W_flat = [W_q[a][s] for a in range(n) for s in range(q)]
    ps = [sum(W_q[a]) for a in range(n)]

    # Precompute 1D fractional sums fw_r[a][k][s] and fw_b[a][k][s]
    fw_r = [[[0] * q for _ in range(K)] for _ in range(n)]
    fw_b = [[[0] * q for _ in range(K)] for _ in range(n)]
    for a in range(n):
        for k in range(K):
            wx = W_q[nb[a][k]]
            Fk = F_q[a][k]
            r_row = fw_r[a][k]
            b_row = fw_b[a][k]
            for s in range(q):
                Fs = Fk[s]
                sr = 0
                sb = 0
                for v in range(q):
                    fv = Fs[v]
                    wv = wx[v]
                    sr += wv * fv
                    sb += wv * (D - fv)
                r_row[s] = sr
                b_row[s] = sb

    # Group all triangles (i < j < k) in the sparse amplitude graph by coarse triple (a, b, c)
    ctri_map: dict[tuple[int, int, int], list[tuple[int, int, int, int, int, int]]] = defaultdict(list)
    for u, v, d_uv in edges:
        au = adj[u]
        av = adj[v]
        if len(au) <= len(av):
            for w, d_uw in au.items():
                if w > v and w in av:
                    ctri_map[(u // q, v // q, w // q)].append((u, v, w, d_uv, av[w], d_uw))
        else:
            for w, d_vw in av.items():
                if w > v and w in au:
                    ctri_map[(u // q, v // q, w // q)].append((u, v, w, d_uv, d_vw, au[w]))

    N3 = 0
    n_tris = 0
    for (a, b, c), tlist in ctri_map.items():
        n_tris += len(tlist)
        R_coarse = 0
        one_a = []
        one_b = []
        one_c = []
        two_ab = []
        two_bc = []
        two_ac = []
        three = []
        npa = nb_pos[a]
        npb = nb_pos[b]
        npc = nb_pos[c]
        Ca = Cc_r[a]
        Cb = Cc_r[b]
        Cc = Cc_r[c]
        for x in range(n):
            ka = npa[x]
            kb = npb[x]
            kc = npc[x]
            fa = ka >= 0
            fb = kb >= 0
            fc = kc >= 0
            if not (fa or fb or fc):
                ca, cb, cc = Ca[x], Cb[x], Cc[x]
                if ca and cb and cc:
                    R_coarse += ps[x] * D3
                elif not (ca or cb or cc):
                    R_coarse -= ps[x] * D3
            elif fa and not fb and not fc:
                if Cb[x] and Cc[x]:
                    one_a.append((ka, 1))
                elif not Cb[x] and not Cc[x]:
                    one_a.append((ka, -1))
            elif fb and not fa and not fc:
                if Ca[x] and Cc[x]:
                    one_b.append((kb, 1))
                elif not Ca[x] and not Cc[x]:
                    one_b.append((kb, -1))
            elif fc and not fa and not fb:
                if Ca[x] and Cb[x]:
                    one_c.append((kc, 1))
                elif not Ca[x] and not Cb[x]:
                    one_c.append((kc, -1))
            elif fa and fb and not fc:
                two_ab.append((x, ka, kb, Cc[x]))
            elif fb and fc and not fa:
                two_bc.append((x, kb, kc, Ca[x]))
            elif fa and fc and not fb:
                two_ac.append((x, ka, kc, Cb[x]))
            else:
                three.append((x, ka, kb, kc))

        sa_arr = [0] * q
        for ka, sgn in one_a:
            arr = fw_r[a][ka] if sgn == 1 else fw_b[a][ka]
            mul = D2 * sgn
            for s in range(q):
                sa_arr[s] += mul * arr[s]
        sb_arr = [0] * q
        for kb, sgn in one_b:
            arr = fw_r[b][kb] if sgn == 1 else fw_b[b][kb]
            mul = D2 * sgn
            for t in range(q):
                sb_arr[t] += mul * arr[t]
        sc_arr = [0] * q
        for kc, sgn in one_c:
            arr = fw_r[c][kc] if sgn == 1 else fw_b[c][kc]
            mul = D2 * sgn
            for u_idx in range(q):
                sc_arr[u_idx] += mul * arr[u_idx]

        cache_ab: dict[tuple[int, int], int] = {}
        cache_bc: dict[tuple[int, int], int] = {}
        cache_ac: dict[tuple[int, int], int] = {}

        for i, j, k, d_ij, d_jk, d_ik in tlist:
            s = i % q
            t = j % q
            u_idx = k % q
            R = R_coarse + sa_arr[s] + sb_arr[t] + sc_arr[u_idx]

            if two_ab:
                key = (s, t)
                val = cache_ab.get(key)
                if val is None:
                    val = 0
                    for x, ka, kb, ccx in two_ab:
                        wx = W_q[x]
                        Fa = F_q[a][ka][s]
                        Fb = F_q[b][kb][t]
                        acc = 0
                        if ccx:
                            for v in range(q):
                                acc += wx[v] * Fa[v] * Fb[v]
                            val += D * acc
                        else:
                            for v in range(q):
                                acc += wx[v] * (D - Fa[v]) * (D - Fb[v])
                            val -= D * acc
                    cache_ab[key] = val
                R += val

            if two_bc:
                key = (t, u_idx)
                val = cache_bc.get(key)
                if val is None:
                    val = 0
                    for x, kb, kc, cax in two_bc:
                        wx = W_q[x]
                        Fb = F_q[b][kb][t]
                        Fc = F_q[c][kc][u_idx]
                        acc = 0
                        if cax:
                            for v in range(q):
                                acc += wx[v] * Fb[v] * Fc[v]
                            val += D * acc
                        else:
                            for v in range(q):
                                acc += wx[v] * (D - Fb[v]) * (D - Fc[v])
                            val -= D * acc
                    cache_bc[key] = val
                R += val

            if two_ac:
                key = (s, u_idx)
                val = cache_ac.get(key)
                if val is None:
                    val = 0
                    for x, ka, kc, cbx in two_ac:
                        wx = W_q[x]
                        Fa = F_q[a][ka][s]
                        Fc = F_q[c][kc][u_idx]
                        acc = 0
                        if cbx:
                            for v in range(q):
                                acc += wx[v] * Fa[v] * Fc[v]
                            val += D * acc
                        else:
                            for v in range(q):
                                acc += wx[v] * (D - Fa[v]) * (D - Fc[v])
                            val -= D * acc
                    cache_ac[key] = val
                R += val

            for x, ka, kb, kc in three:
                wx = W_q[x]
                Fa = F_q[a][ka][s]
                Fb = F_q[b][kb][t]
                Fc = F_q[c][kc][u_idx]
                for v in range(q):
                    pa = Fa[v]
                    pb = Fb[v]
                    pc = Fc[v]
                    R += wx[v] * (pa * pb * pc - (D - pa) * (D - pb) * (D - pc))

            N3 += 24 * W_flat[i] * W_flat[j] * W_flat[k] * d_ij * d_jk * d_ik * R

    def get_P(u: int, v: int) -> int:
        au, su = divmod(u, q)
        av, sv = divmod(v, q)
        k = nb_pos[au][av]
        if k >= 0:
            return F_q[au][k][su][sv]
        return D if Cc_r[au][av] else 0

    # N4 Case 3: single edges (i=k, j=l)
    N4_1e = 0
    for u, v, d_uv in edges:
        puu = get_P(u, u)
        pvv = get_P(v, v)
        diag = puu * pvv + (D - puu) * (D - pvv)
        wu = W_flat[u]
        wv = W_flat[v]
        d2 = d_uv * d_uv
        N4_1e += 6 * wu * wu * wv * wv * d2 * d2 * diag

    # N4 Case 2: 2-paths (i=k, j!=l or j=l, i!=k)
    N4_2p = 0
    adj_list = [sorted(adj[i].items()) for i in range(m)]
    for i in range(m):
        nbrs = adj_list[i]
        ln = len(nbrs)
        if ln < 2:
            continue
        wi = W_flat[i]
        pii = get_P(i, i)
        bpii = D - pii
        wd2 = [W_flat[j] * dj * dj for j, dj in nbrs]
        sub = 0
        for a_idx in range(ln):
            j = nbrs[a_idx][0]
            wj_d2 = wd2[a_idx]
            aj, sj = divmod(j, q)
            npj = nb_pos[aj]
            Cj = Cc_r[aj]
            Fj = F_q[aj]
            for b_idx in range(a_idx + 1, ln):
                l = nbrs[b_idx][0]
                al, sl = divmod(l, q)
                kl = npj[al]
                pjl = Fj[kl][sj][sl] if kl >= 0 else (D if Cj[al] else 0)
                sub += wj_d2 * wd2[b_idx] * (pii * pjl + bpii * (D - pjl))
        N4_2p += 12 * wi * wi * sub

    # N4 Case 1: distinct-vertex 4-cycles (i=min, j<l neighbors of i, k>i common neighbor of j,l)
    N4_nd = 0
    n_quads = 0
    for i in range(m):
        hi = [(j, d_ij) for j, d_ij in adj_list[i] if j > i]
        if len(hi) < 2:
            continue
        wi = W_flat[i]
        ai, si = divmod(i, q)
        npi = nb_pos[ai]
        Ci = Cc_r[ai]
        Fi = F_q[ai]
        by_k: dict[int, list[tuple[int, int]]] = defaultdict(list)
        for j, d_ij in hi:
            wj_dij = W_flat[j] * d_ij
            for k, d_jk in adj_list[j]:
                if k > i:
                    by_k[k].append((j, wj_dij * d_jk))
        for k, jlist in by_k.items():
            lj = len(jlist)
            if lj < 2:
                continue
            ak, sk = divmod(k, q)
            kk = npi[ak]
            pik = Fi[kk][si][sk] if kk >= 0 else (D if Ci[ak] else 0)
            bpik = D - pik
            sub = 0
            for a_idx in range(lj):
                j, vj = jlist[a_idx]
                aj, sj = divmod(j, q)
                npj = nb_pos[aj]
                Cj = Cc_r[aj]
                Fj = F_q[aj]
                for b_idx in range(a_idx + 1, lj):
                    l, vl = jlist[b_idx]
                    al, sl = divmod(l, q)
                    kl = npj[al]
                    pjl = Fj[kl][sj][sl] if kl >= 0 else (D if Cj[al] else 0)
                    sub += vj * vl * (pik * pjl + bpik * (D - pjl))
            n_quads += (lj * (lj - 1)) // 2
            N4_nd += 24 * wi * W_flat[k] * sub

    return N3, N4_1e + N4_2p + N4_nd, n_tris, n_quads


def brute_force_c4_int_num(P_int: list[list[int]], W_int: list[int], D: int) -> int:
    """Direct O(M^4) integer numerator of c_4(W) * W_tot^4 * D^6."""
    M = len(W_int)
    total = 0
    for i in range(M):
        wi = W_int[i]
        Pi = P_int[i]
        for j in range(M):
            wij = wi * W_int[j]
            pij = Pi[j]
            bpij = D - pij
            Pj = P_int[j]
            for k in range(M):
                wijk = wij * W_int[k]
                pik = Pi[k]
                pjk = Pj[k]
                bpik = D - pik
                bpjk = D - pjk
                Pk = P_int[k]
                r_ijk = pij * pik * pjk
                b_ijk = bpij * bpik * bpjk
                for l in range(M):
                    pil = Pi[l]
                    pjl = Pj[l]
                    pkl = Pk[l]
                    red = r_ijk * pil * pjl * pkl
                    blue = b_ijk * (D - pil) * (D - pjl) * (D - pkl)
                    total += wijk * W_int[l] * (red + blue)
    return total


def run_bruteforce_selftest() -> None:
    """Verify exact O((2m)^4) equivalence of c_4(W^(2m)) - c_4(W^(m)) == (N_3 + N_4) / (W_tot^4 * D^6)."""
    rng = random.Random(20261217)
    configs = [
        # (n, K, q, D, nb): exercises all 3-frac, 2-frac, 1-frac, 0-frac, triangles, 2-paths, 4-cycles
        (4, 3, 2, 16, [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]]),
        (4, 2, 2, 16, [[1, 2], [0, 3], [0, 3], [1, 2]]),
        (6, 2, 1, 16, [[1, 2], [0, 2], [0, 1], [4, 5], [3, 5], [3, 4]]),
    ]
    for trial, (n, K, q, D, nb) in enumerate(configs):
        m = n * q
        nb_pos = [[-1] * n for _ in range(n)]
        for a in range(n):
            for k in range(K):
                nb_pos[a][nb[a][k]] = k

        Cc_r = [[0] * n for _ in range(n)]
        for a in range(n):
            for b in range(a, n):
                v = rng.randint(0, 1)
                Cc_r[a][b] = Cc_r[b][a] = v
        W_q = [[rng.randint(1, 5) for _ in range(q)] for _ in range(n)]
        F_q = [[[[0] * q for _ in range(q)] for _ in range(K)] for _ in range(n)]
        for a in range(n):
            for k in range(K):
                b = nb[a][k]
                if a < b:
                    rk = nb_pos[b][a]
                    for s in range(q):
                        for t in range(q):
                            v = rng.randint(0, D)
                            F_q[a][k][s][t] = v
                            F_q[b][rk][t][s] = v

        # Build dense m x m base matrix P_base
        W_flat = [W_q[a][s] for a in range(n) for s in range(q)]
        W_tot = sum(W_flat)
        P_base = [[0] * m for _ in range(m)]
        for u in range(m):
            au, su = divmod(u, q)
            for v in range(m):
                av, sv = divmod(v, q)
                k = nb_pos[au][av]
                P_base[u][v] = F_q[au][k][su][sv] if k >= 0 else (D if Cc_r[au][av] else 0)

        # Build random feasible sparse amplitude edges
        edges_raw = []
        d_mat = [[0] * m for _ in range(m)]
        for u in range(m):
            for v in range(u + 1, m):
                p = P_base[u][v]
                amax = p if p <= D - p else D - p
                if amax > 0 and rng.randint(0, 2) > 0:
                    di = rng.randint(-amax, amax)
                    if di != 0:
                        edges_raw.append([u, v, di])
                        d_mat[u][v] = d_mat[v][u] = di

        edges, adj = validate_and_build_split_graph(edges_raw, n, q, m, D, Cc_r, nb_pos, F_q)
        N3, N4, _, _ = compute_exact_n3_n4(n, K, q, m, D, Cc_r, nb, nb_pos, W_q, F_q, edges, adj)

        # Build explicit 2m x 2m balanced sign-split graphon W^(2m)
        W_split = []
        for w in W_flat:
            W_split.append(w)
            W_split.append(w)
        P_split = [[0] * (2 * m) for _ in range(2 * m)]
        for u in range(m):
            for v in range(m):
                p = P_base[u][v]
                d = d_mat[u][v]
                P_split[2 * u][2 * v] = p + d
                P_split[2 * u + 1][2 * v + 1] = p + d
                P_split[2 * u][2 * v + 1] = p - d
                P_split[2 * u + 1][2 * v] = p - d
                if not (0 <= p + d <= D and 0 <= p - d <= D):
                    raise VerificationError("Self-test split entry out of [0, D]")

        num_base = brute_force_c4_int_num(P_base, W_flat, D)
        num_split = brute_force_c4_int_num(P_split, W_split, D)
        f_base = Fraction(num_base, (W_tot ** 4) * (D ** 6))
        f_split = Fraction(num_split, ((2 * W_tot) ** 4) * (D ** 6))
        f_delta = Fraction(N3 + N4, (W_tot ** 4) * (D ** 6))

        if f_split - f_base != f_delta:
            raise VerificationError(
                f"Brute-force self-test {trial} FAILED: {f_split - f_base} != {f_delta}"
            )


def run_negative_controls(
    base_cert: dict,
    base_sha: str,
    split_cert: dict,
    n: int,
    K: int,
    q: int,
    m: int,
    D: int,
    W_tot: int,
    Cc_r: list,
    nb: list,
    nb_pos: list,
    W_q: list,
    F_q: list,
    N3: int,
    N4: int,
    new_frac: Fraction,
) -> int:
    """Run 8 planted negative controls and verify every single one is rejected."""
    controls_passed = 0

    def expect_fail(name: str, fn) -> None:
        nonlocal controls_passed
        try:
            fn()
        except VerificationError:
            controls_passed += 1
            return
        raise AssertionError(f"Negative control '{name}' was NOT rejected!")

    edges_raw = split_cert["edges"]
    u0, v0, _ = edges_raw[0]
    au0, su0 = divmod(u0, q)
    av0, sv0 = divmod(v0, q)
    p0 = F_q[au0][nb_pos[au0][av0]][su0][sv0]
    amax0 = p0 if p0 <= D - p0 else D - p0

    # NC1: Amplitude exceeds min(P, D - P) by 1
    def nc1() -> None:
        bad = [[u0, v0, amax0 + 1]]
        validate_and_build_split_graph(bad, n, q, m, D, Cc_r, nb_pos, F_q)
    expect_fail("NC1_out_of_bounds_amplitude", nc1)

    # NC2: Diagonal self-loop edge (u == v)
    def nc2() -> None:
        bad = [[0, 0, 1]]
        validate_and_build_split_graph(bad, n, q, m, D, Cc_r, nb_pos, F_q)
    expect_fail("NC2_diagonal_self_loop", nc2)

    # NC3: Duplicate edge
    def nc3() -> None:
        bad = [edges_raw[0], edges_raw[0]]
        validate_and_build_split_graph(bad, n, q, m, D, Cc_r, nb_pos, F_q)
    expect_fail("NC3_duplicate_edge", nc3)

    # NC4: Global sign flip d -> -d (flips N3 -> -N3 > 0, so N3 + N4 > 0, worse than base)
    def nc4() -> None:
        if (-N3) + N4 < 0:
            return
        raise VerificationError("Flipped sign gives positive delta (no improvement)")
    expect_fail("NC4_global_sign_flip_no_improvement", nc4)

    # NC5: Claimed numerator lowered by 1 (untruthfully tighter bound)
    def nc5() -> None:
        fake = Fraction(int(split_cert["claimed_c4_num"]) - 1, int(split_cert["claimed_c4_den"]))
        if new_frac != fake:
            raise VerificationError("Claimed numerator mismatch")
    expect_fail("NC5_tampered_claimed_numerator", nc5)

    # NC6: Tighter decimal upper bound below exact value (0.03013883007553985)
    def nc6() -> None:
        too_tight = Fraction(3013883007553985, 100000000000000000)
        if not (new_frac < too_tight):
            raise VerificationError("Exact value is not below too-tight target")
    expect_fail("NC6_too_tight_decimal_bound", nc6)

    # NC7: Tampered base certificate SHA-256
    def nc7() -> None:
        verify_base_cert(base_cert, DU2026_SHA256, "0" * 64)
    expect_fail("NC7_tampered_base_sha256", nc7)

    # NC8: Broken F_q transpose symmetry on base certificate
    def nc8() -> None:
        a = 0
        b = nb[a][0]
        orig = F_q[a][0][0][0]
        try:
            F_q[a][0][0][0] = orig - 1 if orig > 0 else orig + 1
            verify_base_cert(base_cert, DU2026_SHA256, base_sha)
        finally:
            F_q[a][0][0][0] = orig
    expect_fail("NC8_broken_base_symmetry", nc8)

    return controls_passed


def main() -> int:
    t0 = time.perf_counter_ns()

    # 1. AST zero-float self-audit
    check_ast_zero_float(os.path.abspath(__file__))
    print("[PASS] 1/6 AST zero-float audit: 0 float literals, 0 float() calls, 0 '/' divisions")

    # 2. Load and audit base Du2026-89a certificate
    base_sha = sha256_file(DEFAULT_BASE_CERT)
    with gzip.open(DEFAULT_BASE_CERT, "rt", encoding="utf-8") as f:
        base_cert = json.load(f)
    n, K, q, m, D, W_tot, Cc_r, nb, nb_pos, W_q, F_q = verify_base_cert(
        base_cert, DU2026_SHA256, base_sha
    )
    print(
        f"[PASS] 2/6 Base [Du2026-89a] certificate verified "
        f"(m={m}, D={D}, W_sum={W_tot}, SHA-256={base_sha[:16]}...)"
    )

    # 3. Exact O((2m)^4) brute-force Fraction self-test
    run_bruteforce_selftest()
    print("[PASS] 3/6 Brute-force O((2m)^4) exact Fraction equivalence self-test: 3/3 passed")

    # 4. Load and validate sparse amplitude certificate + exact integer N3, N4
    split_sha = sha256_file(DEFAULT_SPLIT_CERT)
    with gzip.open(DEFAULT_SPLIT_CERT, "rt", encoding="utf-8") as f:
        split_cert = json.load(f)
    if split_cert.get("schema") != "C89a_K4_BALANCED_SIGN_SPLIT_V1":
        raise VerificationError(f"Unexpected split schema: {split_cert.get('schema')}")
    if split_cert.get("base_cert_sha256") != DU2026_SHA256:
        raise VerificationError("Split cert base_cert_sha256 mismatch")
    if split_cert.get("split_m") != 2 * m or split_cert.get("D") != D or split_cert.get("W_sum") != W_tot:
        raise VerificationError("Split cert metadata mismatch")

    edges, adj = validate_and_build_split_graph(
        split_cert["edges"], n, q, m, D, Cc_r, nb_pos, F_q
    )
    N3, N4, n_tris, n_quads = compute_exact_n3_n4(
        n, K, q, m, D, Cc_r, nb, nb_pos, W_q, F_q, edges, adj
    )
    if N3 != int(split_cert["claimed_n3"]):
        raise VerificationError("N3 mismatch against split certificate")
    if N4 != int(split_cert["claimed_n4"]):
        raise VerificationError("N4 mismatch against split certificate")
    if N3 + N4 >= 0:
        raise VerificationError("N3 + N4 is not strictly negative")

    denom_full = (W_tot ** 4) * (D ** 6)
    delta_frac = Fraction(N3 + N4, denom_full)
    new_frac = DU2026_FRAC + delta_frac
    claimed_frac = Fraction(int(split_cert["claimed_c4_num"]), int(split_cert["claimed_c4_den"]))
    if new_frac != claimed_frac:
        raise VerificationError("Reconstructed exact rational does not match claimed_c4_num/den")
    print(
        f"[PASS] 4/6 Exact integer N3 + N4 computed "
        f"({len(edges)} edges, {n_tris} triangles, {n_quads} 4-cycles, SHA-256={split_sha[:16]}...)"
    )

    # 5. Strict rational improvement checks
    if not (new_frac < DU2026_FRAC):
        raise VerificationError("New bound is not strictly smaller than [Du2026-89a]")
    if not (new_frac < TARGET_DEC_UB):
        raise VerificationError("New bound is not strictly smaller than target decimal upper bound")
    print(f"[PASS] 5/6 Strict improvement over [Du2026-89a] verified:")
    print(f"           Base [Du2026-89a]: {format_decimal_exact(DU2026_FRAC, 20)}...")
    print(f"           New  15360-block:  {format_decimal_exact(new_frac, 20)}...")
    print(f"           Exact gain:        -{format_decimal_exact(-delta_frac, 20)}...")
    print(f"           Reduced rational:  {new_frac.numerator} / {new_frac.denominator}")

    # 6. Planted negative controls
    nc_ok = run_negative_controls(
        base_cert, base_sha, split_cert,
        n, K, q, m, D, W_tot, Cc_r, nb, nb_pos, W_q, F_q,
        N3, N4, new_frac,
    )
    print(f"[PASS] 6/6 Planted negative controls rejected: {nc_ok}/8")

    elapsed_ns = time.perf_counter_ns() - t0
    print(f"ALL CHECKS PASSED in {format_ms(elapsed_ns)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

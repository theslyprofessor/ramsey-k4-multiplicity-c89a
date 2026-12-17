# Upper Bound Record for C_89a (Ramsey Multiplicity Constant of K_4)

## Result

We certify a strict upper bound improvement on the $K_4$ Ramsey multiplicity constant $C_{89a}$:

$$
C_{89a} \le \frac{84244293018333294654424870091355579491869356513533780104166649848818797689}{2795207803593693039376088484450369386250131442852268181158522709542025822208}
$$

- **Exact decimal expansion:** `0.03013883007553985460... < 0.03013883007553986`
- **Previous record (`[Du2026-89a]`):** `0.03013883012291950177...` (`0.0301388301229196*`)
- **Strict gain over `[Du2026-89a]`:** `-4.737964717371e-11` (exact rational margin `-67807211269874979327473263903240741448277761403885518506993770860256 / (503316504^4 * 16777216^6)`)

## Construction

Starting from the unequal-weight $m = 7{,}680$-block symmetric step-graphon $W^{(m)}$ of `[Du2026-89a]` ($n = 192$ coarse groups $\times q = 40$ sub-blocks, denominator $D = 2^{24} = 16{,}777{,}216$, total integer weight $W_{\mathrm{tot}} = 503{,}316{,}504$), we construct a $2m = 15{,}360$-block unequal-weight symmetric step-graphon $W^{(2m)}$ via a continuous balanced sign-split refinement:

- Each block $i \in \{0, \dots, m-1\}$ of weight $w_i$ is split into two sub-blocks $(i, +1)$ and $(i, -1)$ of equal weight $w_i / 2$.
- For each pair of blocks $(i, j)$ and signs $\sigma, \tau \in \{+1, -1\}$, the red edge probability is set to
  $$W^{(2m)}_{(i,\sigma),(j,\tau)} = P_{ij} + \sigma \tau \, d_{ij},$$
  where $d_{ij} = d^{\mathrm{int}}_{ij} / D$ is symmetric, zero on the diagonal, and satisfies $|d^{\mathrm{int}}_{ij}| \le \min(P^{\mathrm{int}}_{ij}, D - P^{\mathrm{int}}_{ij})$ so that every entry of $W^{(2m)}$ is an exact integer multiple of $1/D$ in $[0, 1]$.

Under this balanced sign-split, averaging over $(\sigma_1, \sigma_2, \sigma_3, \sigma_4) \in \{\pm 1\}^4$ eliminates all subgraphs with any odd-degree vertex and yields the exact algebraic identity:

$$
c_4(W^{(2m)}) - c_4(W^{(m)}) = \Delta_3(d) + \Delta_4(d) = \frac{N_3 + N_4}{W_{\mathrm{tot}}^4 D^6},
$$

where:
- $N_3 = 24 \sum_{0 \le i < j < k < m} w_i w_j w_k d^{\mathrm{int}}_{ij} d^{\mathrm{int}}_{jk} d^{\mathrm{int}}_{ki} \sum_{l=0}^{m-1} w_l \left(P^{\mathrm{int}}_{il} P^{\mathrm{int}}_{jl} P^{\mathrm{int}}_{kl} - \bar P^{\mathrm{int}}_{il} \bar P^{\mathrm{int}}_{jl} \bar P^{\mathrm{int}}_{kl}\right)$
- $N_4 = 3 \sum_{i,j,k,l=0}^{m-1} w_i w_j w_k w_l d^{\mathrm{int}}_{ij} d^{\mathrm{int}}_{jk} d^{\mathrm{int}}_{kl} d^{\mathrm{int}}_{li} \left(P^{\mathrm{int}}_{ik} P^{\mathrm{int}}_{jl} + \bar P^{\mathrm{int}}_{ik} \bar P^{\mathrm{int}}_{jl}\right)$ (decomposed into distinct-vertex 4-cycles, 2-paths, and single edges).

Multi-start exact coordinate descent over all $52{,}547$ interior fractional edges participating in the $27{,}644$ interior fine triangles of $W^{(m)}$, followed by exact integer quantization to $D = 2^{24}$, produces $51{,}387$ nonzero sparse integer amplitudes (`27,007` active triangles, `863,799` active distinct-vertex 4-cycles) with:
- $N_3 = -78316703573153846747498845714803292164516281488361090498690752737792$ (`-5.472305546287e-11`)
- $N_4 = +10509492303278867420025581811562550716238520084475571991696981877536$ (`+7.343408289162e-12`)
- $N_3 + N_4 = -67807211269874979327473263903240741448277761403885518506993770860256$ (`-4.737964717371e-11`)

## Verification

Run the standalone, zero-dependency, zero-float Python 3 stdlib verifier:

```bash
python3 -W error verify_c89a.py
```

The verifier runs in under 2 seconds with zero warnings and checks:
1. AST zero-float self-audit of `verify_c89a.py` (0 float literals, 0 `float()` calls, 0 `/` true divisions).
2. Base `[Du2026-89a]` certificate SHA-256 (`e4d5bdc7354c459ba86031847f290802dabd7769ef77b91ee63004b6ac0e8222`), schema, reciprocity, positive weights, and transpose symmetry.
3. 3/3 exact $O((2m)^4)$ brute-force `Fraction` equivalence self-tests of $c_4(W^{(2m)}) - c_4(W^{(m)}) = (N_3 + N_4) / (W_{\mathrm{tot}}^4 D^6)$ across unequal-weight synthetic graphons covering all contraction branches.
4. Exact integer computation of $N_3$ and $N_4$ over all `51,387` sparse amplitudes, verifying feasibility $|d^{\mathrm{int}}_{ij}| \le \min(P^{\mathrm{int}}_{ij}, D - P^{\mathrm{int}}_{ij})$ and exact equality with the claimed 74/76-digit reduced rational.
5. Strict rational improvement over `[Du2026-89a]` and `3013883007553986 / 10^17`.
6. 8/8 planted negative controls rejected (out-of-bounds amplitude, diagonal self-loop, duplicate edge, global sign flip, tampered numerator, too-tight decimal target, tampered base SHA-256, broken base symmetry).

## Files

- `verify_c89a.py`: Standalone zero-dependency zero-float Python 3 stdlib verifier.
- `split_amplitudes.json.gz`: Sparse signed integer amplitude certificate (SHA-256 `881392d73a1ee43eea8039414a120caaa99e8c613b685bacb7f587ff86949457`).
- `base_du2026_cert.json.gz`: Base `[Du2026-89a]` 7,680-block step-graphon certificate (SHA-256 `e4d5bdc7354c459ba86031847f290802dabd7769ef77b91ee63004b6ac0e8222`).
- `README.md`: This summary.

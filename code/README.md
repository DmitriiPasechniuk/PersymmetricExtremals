# Figure, exact checks and numbers of the chebyshev2 article

This archive accompanies *Resolvent energy of isospectral Jacobi matrices: persymmetric extremals and an L-value*.

`./run.sh` takes under a minute and writes its outputs to `results/`. The checks need Python 3 with SymPy (mpmath ships with SymPy); the figures also need NumPy, SciPy and Matplotlib and are skipped without them (see `requirements.txt`). The archived outputs were produced with Python 3.9.6, SymPy 1.14.0, mpmath 1.3.0, NumPy 2.0.2, SciPy 1.13.1 and Matplotlib 3.9.4.

In the scripts and their outputs, `Omega`, `Psi`, `Psi-hat`, `Psi_0` denote Ξ₀, Ξ₁, Ξ_q, Ξ_q⁰ of the article; `s`, `t`, `p` denote σ, τ, χ_q; `r`, `r1` (printed `r_1`) denote Π₁, Π₂; `C-hat`, `E-hat`, `P-hat` and `C-bar`, `E-bar`, `P-bar` denote C_q, E_q, P_q and C⁺, E⁺, P⁺; `X` denotes U, `s-hat` denotes s = π/ℓ, and `omega_1`, `omega_2`, `omega_3` are ω₁, ω₂, ω₃. Further, `T_C`, `T_E`, `T_P` denote ε_C, ε_E, ε_P; `Th2`, `Th3`, `Th4` denote Θ₂, Θ₃, Θ₄; `Cb`, `Eb` label the terms of C⁺, E⁺; in `facts.txt`, `q'` denotes ρ and `l'` denotes t = πs; in `derivations.txt`, `qc` denotes ρ, `l-check` denotes πs, `m` denotes λ, and primes denote d/du.

| Article item | Script | Output |
|---|---|---|
| Figure 1: resolvent kernels (I − J)⁻¹/n of the persymmetric extremal and of the semi-iterative matrix (n = 240, Chebyshev spectrum); the diagonal profiles 2(1 − t), 2t and φ_sin, and the diagonal of J₃₀* | `figure.py` | `results/kernel_figure.pdf` |
| Figure 2: the kernel Ξ and R′ of Section 6, with u₁ = 0.0378 and u_B = 0.950, and the ratios D_{n+1}/D_n for n = 3, …, 6 (mpmath, 30 digits) | `sign_figure.py` | `results/sign_figure.pdf` |
| Section 6 and Appendix B.5: every inequality of Section 6.3 and B.5, namely the coefficients of q⁰, q¹, q² of C_q, E_q, P_q (Table 2), the closed-form majorants at q₀ = 1/72, the bounds (6.10), (6.11), the chain on [ℓ_B, ∞), the bounds (6.12) for u ≥ u_B, Ξ₀ > 0, and I₃ < 1/500. Also the four integrals πξ₁, …, πξ₄ of Section 6.6 (series truncated after z³⁰), enclosed with width below 10⁻³, so that the printed values −2.64, −3.11, −3.06, −2.92 are correctly rounded; and, from these printed values, the increments of (5.5) and T₃ < 0. All in exact rational arithmetic; every intermediate value is printed. | `facts.py` | `results/facts.txt` |
| Appendix B, numbers: every coefficient of Table 2, every truncation mod q³, and each printed bound of Section 6.3 and Appendix B.5 recomputed from the printed numbers before it. Exact rational arithmetic. | `expansions_check.py` | `results/expansions.txt` |
| Appendix B, algebra: each displayed step of the derivations of (6.1), 𝒱a₁ = 𝒱a₂ = 0, the formula for Ξ₀, the first integral, the u-form and the q-form of Ξ₁, and the display for Π³a₂Ξ₀, checked separately as an identity of rational functions, with whole-identity cross-checks. SymPy. | `derivation_check.py` | `results/derivations.txt` |
| Theorem 1.4: the terms n ≤ 9 of the fast series enclose c_sin with error below 10⁻¹¹, which certifies c_sin = 1.142692179…, L(g,2) = 0.5506574166… and L(g_χ,3) = 1.729941294… (exact rational interval arithmetic). Three checks that do not use the theorem: c_sin by quadrature of (1.2), L(g,2) by its Mellin integral, and both sides of the moment identity. Also the constants of Sections 4–5: F(1/2) ≥ 308553/262144, (49/80)F(1/2)⁴ > 7/6, c₁ < 15/8, c₂ < 19/9, the bound w²(8/11 − w²) ≤ (6/25)w of the proof of Theorem 5.4 and 7/24 − 6/25 > 1/20. | `printed_numbers.py` | `results/numbers.txt` |

## Method of `facts.py`

Every inequality between real numbers is decided in exact `Fraction` arithmetic with outward rounding, with the least precision that closes it.

**Constants.**
- π comes from Machin's formula, log 2 from 2 artanh(1/3), and √2 from integer square roots.
- The proof uses π ∈ (3.14, 3.15), log 2 ∈ (0.6931471, 0.6931472) and √2 ∈ (1.41421, 1.41422); the location of u₁ in Figure 2 uses π ∈ (3.1415, 3.1416).
- e^{−x} is bounded above and below by Taylor sums, rounded outward to four significant digits (six for u₁).

**Section 6.3 and Appendix B.5.**
- The integer coefficients of q⁰, q¹, q² are computed by exact multiplication of truncated series.
- The majorants C⁺, E⁺ replace Θ₄ by Θ₃ and every minus sign by a plus sign. Their values at q₀ = 1/72 are bounded through the coefficientwise bounds σ ≤ (1 − q²)⁻¹ and Θ₃ ≤ (1 + q)/(1 − q), hence τ ≤ (1 − q)⁻⁴, χ_q ≤ (1 + 7q)(1 − q)⁻⁵, Θ₂⁴ ≤ 16q(1 − q²)⁻⁴.
- The program then checks each inequality of Section 6.3 and Appendix B.5 in the form printed there.

**Section 6.6.**
- The four series for F(p), πF(1 − p), √(1 − z/2) and log(1 − z/2) are truncated after z³⁰.
- The product, times the bracket of (6.14), is integrated exactly by ∫₀¹ z^{k+1/2} L_z^a dz = a!/(k + 3/2)^{a+1}. The result is a polynomial in log 2 with rational coefficients, each monomial c (log 2)^b being evaluated at the endpoint of the enclosure of log 2 that makes the bound valid, as in Section 6.7.
- The truncation error is bounded by the estimate stated in Section 6.7 and integrated by the same rule.
- The consequences in Sections 6.5 and 6.6 are derived from the printed two-decimal values, each taken with its rounding interval of half-width 1/200.

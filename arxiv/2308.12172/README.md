# Multiple-Scale Analysis of the Simplest Large-Delay Differential Equation

Lean 4 formalization (`v4.36.0`) of Gregory Kozyreff,
*Multiple-scale analysis of the simplest large-delay differential equation*
(`arXiv:2308.12172v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies were observed in the compiled LaTeX source
(`KozySIREV2023pourArxiv.tex`, `arXiv:2308.12172v1`) during
formalization:

1. **Exponential factor in the peak-amplitude envelope (Section 1.1, eq. `\label{maxpeakr}`, line 179)**
   - **Preprint statement**: Substituting `s = t / (T + 1)` and `z = t / T³` into eq. `\label{sol}`,
     `r ^ s * exp(-ln(r)² z / 2)`, eq. `\label{maxpeakr}` displays the envelope factor
     `r ^ (t * (1 / (T + 1) + ln(r) / T³))`.
   - **Exact algebraic identity**: Since `exp(-ln(r)² z / 2) = r ^ (-ln(r) z / 2)` for `r > 0`,
     substituting `s = t / (T + 1)` and `z = t / T³` gives
     `r ^ (t * (1 / (T + 1) - ln(r) / (2 T³)))` (negative sign and factor `1/2`), as proved in
     `Papers.arxiv_2308_12172.multiscaleFactor_eval_eq` (`LinearEquation.lean`).
   - **Counterexample witness**: `Papers.arxiv_2308_12172.peakEnvelope_discrepancy_witness`
     (`LinearEquation.lean`) proves that for `r = exp 1`, `T = 1`, `t = 2`, the true prefactor
     from eq. `\label{sol}` is `exp(0) = 1`, whereas eq. `\label{maxpeakr}` evaluates to
     `exp(3) ≠ 1`.

2. **Real `O(T⁻²)` coefficient in the general-`r` spectral expansion (Section 2, eq. `\label{spectrumwithr}`, line 276)**
   - **Preprint statement**: Eq. `\label{spectrumwithr}` displays
     `λ ~ (1/T) * (-ln(r) / (2 T²) - 2 n² π² / T² + (ln r + 2 i n π)(1 - 1/T + (1 + ln r)/T²) + ...)`.
   - **Exact asymptotic expansion**: Expanding `u = T λ` from `u / T + 1 = r exp(-u)` around
     `u₀ = ln r + 2π i n` to order `T⁻³` gives `u = u₀ - u₀/T + (u₀ + u₀² / 2)/T² + O(T⁻³)`.
     Expanding `u₀² / 2 = (ln r)² / 2 + 2π i n (ln r) - 2 n² π²` and factoring out
     `(ln r + 2π i n)(1 - 1/T + (1 + ln r)/T²)` leaves `-(ln r)² / (2 T²) - 2 n² π² / T²`, with
     `(ln r)²` rather than `ln r` in the numerator of the first term
     (`Papers.arxiv_2308_12172.charBranchScaled_asymptotics`, `SpectralAsymptotics.lean`).
   - **Counterexample witness**: `Papers.arxiv_2308_12172.spectrumwithr_discrepancy_witness`
     (`SpectralAsymptotics.lean`) proves that for `r = exp 2` and `n = 0`, the exact root
     `Re(T * λ₀(T))` differs from the expression printed in eq. `\label{spectrumwithr}` by
     `1 / T²`, which is not `O(T⁻³)`.

3. **Typographical definition of `τ` in the three-time setup (Section 3, line 302)**
   - **Preprint statement**: Line 302 introduces the three-time ansatz `Y(τ, η, z)` with `τ = 1 / T`
     and `η = t / T²`.
   - **Consistent definition**: Throughout Section 3.2 (lines 377, 381, 416, and 440), `τ = t / T`
     (so `∂_t = (1/T) ∂_τ + (1/T²) ∂_η + (1/T³) ∂_z`, `τ(t - T) = τ - 1`, and
     `τ - η + z = (t/T)(1 - 1/T + 1/T²)`). The Lean formalization uses `threeTimeFast T t = t / T`,
     and `Papers.arxiv_2308_12172.threeTime_tau_discrepancy_witness`
     (`ThreeTimeAndDiscussion.lean`) records that constant `1 / T` fails both the derivative and
     delay-shift identities.
   - *(Minor notation notes, not affecting mathematical correctness)*: line 345 writes `f_1` in prose
     right before `Y_1` in eq. `\label{discretegrowth}`, and line 421 writes `\partial / \partial S^2`
     for the second derivative `\partial^2 / \partial S^2` shown in eq. `\label{SC:primary}`.

## Source & Attribution

* **Title**: Multiple-scale analysis of the simplest large-delay differential equation
* **Author(s)**: Gregory Kozyreff (Optique Nonlinéaire Théorique, Université libre de Bruxelles (U.L.B.), CP 231, Belgium)
* **Copyright**: Copyright © 2023 Gregory Kozyreff (retained under CC BY 4.0)
* **Source**: [arXiv:2308.12172v1](https://arxiv.org/abs/2308.12172) (`arXiv:2308.12172v1`); arXiv math.DS (2023)
* **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: The source work is provided without warranties of any kind (Section 5 of CC BY 4.0; see [legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

This formalization covers all analytical results in Sections 1–4 of the compiled LaTeX source
(`KozySIREV2023pourArxiv.tex`, `arXiv:2308.12172v1`):

* Well-posedness of `y'(t) + y(t) = r * y(t - T)` on `ODE.IsGlobalRetardedSol` (global existence and uniqueness from continuous initial histories on `[-T, 0]`) and dimensional time rescaling `T = T̄ / t̄ᵢ`.
* The Gaussian diffusion fundamental solution `Y(s, z) = exp(-(s + s₀)² / (2(z - z₀))) / √(2π(z - z₀))`, its PDE verification `∂_z Y = (1/2) ∂_s² Y`, its identification with `TauCeti.heatKernel ((z - z₀)/2) (s + s₀)`, Gaussian initial-profile rescaling, and peak-envelope scaling.
* Exact exponential characteristic equation, reduction to the Lambert-$W$ form `u exp u = r T exp T`, real principal root via `Real.lambertW`, contraction-based existence of all fixed-mode complex branches `λ_n(r, T)`, and rigorous `O(T⁻³)` (and `O(T⁻⁴)` resummed) asymptotic expansions as `T → ∞`.
* Two-time strained-coordinate multiple-scale expansion (`r = 1` and `r ≠ 1`), discrete secular non-divergence (`a₁ = -1`), and `O(T⁻²)` diffusion solvability (`a₂ = 1 + log r`, `∂_z Y = (1/2) ∂_s² Y`).
* Rigorous asymptotic validity on diffusive slabs `0 ≤ t ≤ Z T³`: `O(T⁻³)` relative DDE residual bound for general `r > 0`, uniform absolute `O(T⁻³)` residual for `r = 1`, Grönwall error bounds `‖y(t) - y_approx(t)‖ = O(T⁻³)` against exact global retarded solutions for all `r > 0`, and concrete instantiation on all Fourier diffusion modes.
* Three-time multiple-scale expansion (`τ = t/T`, `η = t/T²`, `z = t/T³`), nested `O(T⁻²)` solvability conditions, and discussion equations (Minorsky's delayed oscillator and the `± √2` square-wave counterexample).

Figures and numerical ODE simulations (`figDDE`, `figDDEr`, `figDDEspectrum`, `fig:square`) are outside formal proof scope. Three typographical discrepancies in the displayed equations of `arXiv:2308.12172v1` are documented with compiling Lean counterexample witnesses and corrected formulas in `## Formalization Notes`.

## Module Map

| Source section | Lean module | Summary |
|:--- |:--- |:--- |
| §1 & §2 (exact) | [`Papers.arxiv_2308_12172.LinearEquation`](Papers/arxiv_2308_12172/LinearEquation.lean) | DDE well-posedness (`ODE.IsGlobalRetardedSol`), Gaussian Green function (`TauCeti.heatKernel`), Lambert-$W$ reduction, diffusion dispersion |
| §2 (asymptotics) | [`Papers.arxiv_2308_12172.SpectralAsymptotics`](Papers/arxiv_2308_12172/SpectralAsymptotics.lean) | Contraction fixed-point branch `λ_n(r, T)` and `O(T⁻³)` spectral asymptotics |
| §3.1 & §3.3 | [`Papers.arxiv_2308_12172.TwoTimeExpansion`](Papers/arxiv_2308_12172/TwoTimeExpansion.lean) | Strained fast coordinate, `O(1)`/`O(1/T)`/`O(1/T²)` solvability reductions |
| §1 & §3 (profiles) | [`Papers.arxiv_2308_12172.PeriodicDiffusion`](Papers/arxiv_2308_12172/PeriodicDiffusion.lean) | Truncated multiple-scale approximation `multiscaleApprox`, delay factor ratio, `PeriodicDiffusionSol` & Fourier mode instantiation |
| §1 & §3 (residual) | [`Papers.arxiv_2308_12172.ResidualBounds`](Papers/arxiv_2308_12172/ResidualBounds.lean) | `O(T⁻³)` DDE residual bounds on diffusive slabs `0 ≤ t ≤ Z T³` (`r > 0` and `r = 1`) |
| §1 & §3 (Grönwall) | [`Papers.arxiv_2308_12172.RigorousApproximation`](Papers/arxiv_2308_12172/RigorousApproximation.lean) | Grönwall comparison bounds against exact global retarded DDE solutions |
| §3.2 & §4 | [`Papers.arxiv_2308_12172.ThreeTimeAndDiscussion`](Papers/arxiv_2308_12172/ThreeTimeAndDiscussion.lean) | Three-time transport/nested solvability reductions, Minorsky's equation, and square-wave `± √2` counterexample |
| Umbrella | [`Papers.arxiv_2308_12172`](Papers/arxiv_2308_12172/) | Public re-export of all paper modules |

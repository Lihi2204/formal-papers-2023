module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori,
"Self-exciting negative binomial distribution process and critical properties of intensity
distribution", arXiv:2301.06726v2 (20230501.v2.2.tex), https://arxiv.org/abs/2301.06726.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2301_06726.DoubleExponentialCore

import PaperLib.Analysis.LaplaceTransform.WienerIkehara.CarrChmaj
import PaperLib.Analysis.LaplaceTransform.WienerIkehara.IkeharaDelange
import PaperLib.Analysis.LaplaceTransform.WienerIkehara.Kernel
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Double Exponential Kernel for the Self-Exciting NBD Process

This module completes the formalization of Section 3.B (`K = 2` double exponential kernel) of
Sakuraba, Kurebayashi, Hisakado, and Mori (`arXiv:2301.06726v2`, `20230501.v2.2.tex`), publicly
re-exporting Sections 1--3 from `Papers.«arxiv-2301.06726».DoubleExponentialCore` and formalizing
Section 4: critical Gamma cumulant-generating scaling, complex Laplace evaluation, Carr--Chmaj and
Ikehara--Delange Tauberian bridges (including direct Gamma-law instantiations), Section 4.b
concrete witnesses, and the Section 3.B.a eigenvalue-ordering discrepancy counterexample. All
proofs use standard Lean axioms.

## Main declarations

- Re-exported from `Papers.«arxiv-2301.06726».DoubleExponentialCore`: NBD Laplace jump-series,
  Taylor remainder bound, steady-state Lagrange--Charpit equation, subcritical (`n₁ + n₂ < 1`)
  diagonalization, characteristic trajectory, invariant, and boundary normalization, and critical
  (`n₁ + n₂ = 1`) normal form and log-Laplace scaling.
- `HawkesNBD.cgf_gammaMeasure_critical_eq`, `HawkesNBD.tendsto_cgf_gammaMeasure_sub_log_critical`,
  `HawkesNBD.gammaPDFReal_critical_laplace_eq`, `HawkesNBD.tendsto_critical_density_tauberian`,
  `HawkesNBD.tendsto_critical_density_gammaMeasure_tauberian`,
  `HawkesNBD.tendsto_critical_cumulative_ikehara_delange`,
  `HawkesNBD.tendsto_critical_cumulative_gammaMeasure_ikehara_delange`,
  `HawkesNBD.section4b_critical_witness`, `HawkesNBD.section4b_subcritical_witness`,
  `HawkesNBD.doubleExp_eigenvalue_ordering_counterexample`: Gamma scaling, Tauberian bridges,
  witnesses, and Section 3.B.a source discrepancy counterexample.

## Source correspondence

In `20230501.v2.2.tex` (Section 3.B, lines 517--711):
- `\label{critical}`, `\eqref{alpha}`, `\eqref{power-law_exponent:2}`:
  `HawkesNBD.cgf_gammaMeasure_critical_eq`, `HawkesNBD.tendsto_cgf_gammaMeasure_sub_log_critical`,
  `HawkesNBD.gammaPDFReal_critical_laplace_eq`, `HawkesNBD.tendsto_critical_density_tauberian`,
  `HawkesNBD.tendsto_critical_density_gammaMeasure_tauberian`,
  `HawkesNBD.tendsto_critical_cumulative_ikehara_delange`,
  `HawkesNBD.tendsto_critical_cumulative_gammaMeasure_ikehara_delange`,
  `HawkesNBD.section4b_critical_witness`, `HawkesNBD.section4b_subcritical_witness`,
  `HawkesNBD.doubleExp_eigenvalue_ordering_counterexample`

## Formalization Notes

- Section 3.B.a (`20230501.v2.2.tex`, line 564) writes $\beta_1 \ge \beta_2$ for the eigenvalues of
  `doubleExpMatrixH`, reversing the ordering required by lines 568 and 635 ($\beta_1 = 0 <
  \beta_2 = (n_1 \tau_1 + n_2 \tau_2) / (\tau_1 \tau_2)$ at criticality) and lines 616--619.
  Formalized with $\beta_1 \le \beta_2$ ($\beta_1 < \beta_2$ for `τ₁, τ₂, n₁, n₂ > 0`) and disproved
  in `doubleExp_eigenvalue_ordering_counterexample`; see `Papers/arxiv-2301.06726/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2301_06726.HawkesNBD

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix Topology

/-! ### 4. Gamma law scaling, Tauberian verification, and Section 4.b witnesses -/

section GammaScalingAndTauberian

/-- Exact cumulant-generating function of the critical Gamma model
`TauCeti.Probability.gammaMeasure (2 * ν₀ * α / (ω + 1)) ε` at `-s` for `s > -ε`. -/
theorem cgf_gammaMeasure_critical_eq {n₁ n₂ τ₁ τ₂ ν₀ ω ε s : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ = 1)
    (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hε : 0 < ε) (hs : -ε < s) :
    cgf id (gammaMeasure (2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)) ε) (-s) =
      -(2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)) * Real.log (1 + s / ε) := by
  have hα_pos := doubleExpAlpha_pos hτ₁ hτ₂ hn₁ hn₂ hn
  rw [TauCeti.Probability.cgf_id_gammaMeasure (by positivity) hε (t := -s) (by linarith),
    neg_div, sub_neg_eq_add]

/-- Small-cutoff limit $\varepsilon \to 0^+$ of the renormalized log-Laplace transform of
`gammaMeasure (2 * ν₀ * α / (ω + 1)) ε`, matching `-a * Real.log s` for all `s > 0`. -/
theorem tendsto_cgf_gammaMeasure_sub_log_critical {n₁ n₂ τ₁ τ₂ ν₀ ω s : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ = 1)
    (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hs : 0 < s) :
    Tendsto (fun ε : ℝ ↦
        cgf id (gammaMeasure (2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)) ε) (-s) -
          (2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)) * Real.log ε)
      (𝓝[>] 0) (𝓝 (-(2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)) * Real.log s)) := by
  set a : ℝ := 2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)
  have hcont : ContinuousAt (fun ε : ℝ ↦ -a * Real.log (ε + s)) 0 :=
    continuousAt_const.mul ((continuousAt_id.add continuousAt_const).log (by simpa using hs.ne'))
  have hlim : Tendsto (fun ε : ℝ ↦ -a * Real.log (ε + s)) (𝓝[>] 0) (𝓝 (-a * Real.log s)) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [cgf_gammaMeasure_critical_eq hτ₁ hτ₂ hn₁ hn₂ hn hν₀ hω hε (by linarith),
    show 1 + s / ε = (ε + s) / ε by field_simp, Real.log_div (by linarith) hε.ne']; ring

/-- Complex Laplace transform of `gammaPDFReal a ε` on `-ε < Re z`:
$\int_0^\infty \mathrm{gammaPDFReal}(a, \varepsilon, \xi)\,\mathrm{e}^{-z \xi}\,\mathrm{d}\xi =
\varepsilon^a / (\varepsilon + z)^a$. -/
theorem gammaPDFReal_critical_laplace_eq {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    {z : ℂ} (hz : -ε < z.re) :
    (∫ ξ : ℝ in Ioi 0, (gammaPDFReal a ε ξ : ℂ) * Complex.exp (-z * ξ)) =
      (ε : ℂ) ^ (a : ℂ) / ((ε : ℂ) + z) ^ (a : ℂ) := by
  have hw : 0 < ((ε : ℂ) + z).re := by simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have hgam := LaplaceTransform.integral_cpow_mul_exp_neg_mul_Ioi_complex
    (s := (a : ℂ)) (w := (ε : ℂ) + z) (by simpa using ha) hw
  have hcongr : (∫ ξ : ℝ in Ioi 0, (gammaPDFReal a ε ξ : ℂ) * Complex.exp (-z * ξ)) =
      ((ε ^ a / Real.Gamma a : ℝ) : ℂ) *
        ∫ ξ : ℝ in Ioi 0, (ξ : ℂ) ^ ((a : ℂ) - 1) * Complex.exp (-((ε : ℂ) + z) * (ξ : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hξ.le]
    have hpow : ((ξ ^ (a - 1) : ℝ) : ℂ) = (ξ : ℂ) ^ ((a : ℂ) - 1) := by
      rw [Complex.ofReal_cpow hξ.le]; push_cast; rfl
    have hexp : ((Real.exp (-(ε * ξ)) : ℝ) : ℂ) * Complex.exp (-z * ξ) =
        Complex.exp (-((ε : ℂ) + z) * (ξ : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    calc ((ε ^ a / Real.Gamma a * ξ ^ (a - 1) * Real.exp (-(ε * ξ)) : ℝ) : ℂ) *
          Complex.exp (-z * ξ)
        = ((ε ^ a / Real.Gamma a : ℝ) : ℂ) * ((ξ : ℂ) ^ ((a : ℂ) - 1) *
            (((Real.exp (-(ε * ξ)) : ℝ) : ℂ) * Complex.exp (-z * ξ))) := by
          push_cast; rw [hpow]; ring
      _ = ((ε ^ a / Real.Gamma a : ℝ) : ℂ) *
            ((ξ : ℂ) ^ ((a : ℂ) - 1) * Complex.exp (-((ε : ℂ) + z) * (ξ : ℂ))) := by rw [hexp]
  rw [hcongr, hgam, Complex.ofReal_div, Complex.ofReal_cpow hε.le, Complex.Gamma_ofReal,
    Complex.cpow_neg]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos ha).ne']

private lemma integrableOn_exp_gammaPDFReal {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ σ ∈ Ioo (-ε) 0, IntegrableOn (fun ξ : ℝ ↦ Real.exp (-σ * ξ) * gammaPDFReal a ε ξ) (Ioi 0) :=
  fun σ hσ ↦ by
    have hint := TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha hε
      (t := -σ) (by linarith [hσ.1])
    rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ha hε] at hint
    refine hint.congr_fun (fun ξ (hξ : 0 < ξ) ↦ ?_) measurableSet_Ioi
    dsimp only [smul_eq_mul]; rw [TauCeti.Probability.gammaPDFReal_of_nonneg hξ.le]; ring

private lemma antitoneOn_gammaPDFReal_of_le {a ε : ℝ} {S : Set ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hS_conv : Convex ℝ S) (hS_pos : S ⊆ Ioi 0)
    (hle : ∀ ξ ∈ S, a - 1 ≤ ε * ξ) : AntitoneOn (gammaPDFReal a ε) S := by
  have hf_anti : AntitoneOn (fun ξ : ℝ ↦ ξ ^ (a - 1) * Real.exp (-(ε * ξ))) S := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun ξ : ℝ ↦ ξ ^ (a - 2) * Real.exp (-(ε * ξ)) * (a - 1 - ε * ξ)) hS_conv
      ((continuousOn_id.rpow_const fun ξ hξ ↦ Or.inl (hS_pos hξ).ne').mul (by fun_prop))
      (fun ξ hξ ↦ by
        have hξ_pos : 0 < ξ := hS_pos (interior_subset hξ)
        have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (a - 1)) ((a - 1) * ξ ^ (a - 2)) ξ := by
          simpa [show a - 1 - 1 = a - 2 by ring] using
            (hasDerivAt_id ξ).rpow_const (p := a - 1) (Or.inl hξ_pos.ne')
        have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(ε * x))) (-ε * Real.exp (-(ε * ξ))) ξ := by
          have hlin : HasDerivAt (fun x : ℝ ↦ -(ε * x)) (-ε) ξ :=
            (((hasDerivAt_id ξ).const_mul ε).neg).congr_deriv (by ring)
          exact (hlin.exp).congr_deriv (by ring)
        have hpow_mul : ξ ^ (a - 2) * ξ = ξ ^ (a - 1) := by
          calc ξ ^ (a - 2) * ξ = ξ ^ (a - 2) * ξ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = ξ ^ (a - 1) := by rw [← Real.rpow_add hξ_pos]; congr 1; ring
        refine ((hpow.mul hexp).congr_deriv ?_).hasDerivWithinAt; rw [← hpow_mul]; ring)
      (fun ξ hξ ↦ mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.rpow_pos_of_pos (hS_pos (interior_subset hξ)) _).le (Real.exp_pos _).le)
        (sub_nonpos.mpr (hle ξ (interior_subset hξ))))
  intro x hx y hy hxy
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg (hS_pos hx).le,
    TauCeti.Probability.gammaPDFReal_of_nonneg (hS_pos hy).le, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf_anti hx hy hxy)
    (div_nonneg (Real.rpow_pos_of_pos hε a).le (Real.Gamma_pos_of_pos ha).le)

/-- General Carr--Chmaj Tauberian bridge for the critical double exponential kernel:
if a nonnegative, eventually non-increasing intensity density `P : ℝ → ℝ` has complex Laplace
transform `ℋ z / (ε + z) ^ (2 * ν₀ * α / (ω + 1))` on `-ε < Re z < 0` with `ℋ` analytic on
`{-ε ≤ Re z < 0}`, then
`P lam / (lam ^ (-1 + 2 * ν₀ * α / (ω + 1)) * exp (-ε * lam))` tends to
`(ℋ (-ε)).re / Γ(2 * ν₀ * α / (ω + 1))`. -/
theorem tendsto_critical_density_tauberian {n₁ n₂ τ₁ τ₂ ν₀ ω ε ξ₀ : ℝ}
    {P : ℝ → ℝ} {ℋ : ℂ → ℂ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ = 1)
    (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hε : 0 < ε)
    (hP_nonneg : ∀ ξ ∈ Ioi (0 : ℝ), 0 ≤ P ξ) (hP_anti : AntitoneOn P (Ici ξ₀))
    (hP_int : ∀ σ ∈ Ioo (-ε) 0, IntegrableOn (fun ξ : ℝ ↦ Real.exp (-σ * ξ) * P ξ) (Ioi 0))
    (hℋ_anal : AnalyticOnNhd ℂ ℋ {z : ℂ | -ε ≤ z.re ∧ z.re < 0})
    (hℋ_eq : ∀ z : ℂ, -ε < z.re → z.re < 0 →
      (∫ ξ : ℝ in Ioi 0, (P ξ : ℂ) * Complex.exp (-z * ξ)) =
        ℋ z / ((ε : ℂ) + z) ^ (((2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1) : ℝ)) : ℂ)) :
    Tendsto (fun lam : ℝ ↦
        P lam / (lam ^ (-1 + 2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)) * Real.exp (-ε * lam)))
      atTop (𝓝 ((ℋ (-ε)).re / Real.Gamma (2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)))) := by
  set a : ℝ := 2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)
  have hα_pos := doubleExpAlpha_pos hτ₁ hτ₂ hn₁ hn₂ hn
  have ha_pos : 0 < a := by positivity
  have htaub := LaplaceTransform.carr_chmaj_tauberian_eventually_antitone (φ := P) (l := -1 + a)
    (ϑ₀ := ε) (δ := ε) (ξ₀ := ξ₀) (by linarith) hε hε hP_nonneg hP_anti
    (by simpa only [neg_add_cancel] using hP_int) (by simpa only [neg_add_cancel] using hℋ_anal)
    fun z hz1 hz2 ↦ by rw [hℋ_eq z hz1 (by linarith)]; congr 2; push_cast; ring
  simpa [show -1 + a + 1 = a by ring] using htaub

/-- Carr--Chmaj Tauberian theorem verified directly on the critical Gamma law
`TauCeti.Probability.gammaMeasure (2 * ν₀ * α / (ω + 1)) ε`. -/
theorem tendsto_critical_density_gammaMeasure_tauberian {n₁ n₂ τ₁ τ₂ ν₀ ω ε : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ = 1)
    (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hε : 0 < ε) :
    let a := 2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)
    Tendsto (fun lam : ℝ ↦ gammaPDFReal a ε lam / (lam ^ (-1 + a) * Real.exp (-ε * lam)))
      atTop (𝓝 (ε ^ a / Real.Gamma a)) := by
  intro a
  have hα_pos := doubleExpAlpha_pos hτ₁ hτ₂ hn₁ hn₂ hn; have ha_pos : 0 < a := by positivity
  let ξ₀ : ℝ := max 1 ((a - 1) / ε)
  have htaub := tendsto_critical_density_tauberian (P := gammaPDFReal a ε)
    (ℋ := fun _ : ℂ ↦ (ε : ℂ) ^ (a : ℂ)) hτ₁ hτ₂ hn₁ hn₂ hn hν₀ hω hε
    (fun ξ _ ↦ ProbabilityTheory.gammaPDFReal_nonneg ha_pos hε ξ)
    (antitoneOn_gammaPDFReal_of_le ha_pos hε (convex_Ici ξ₀)
      (fun ξ hξ ↦ lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hξ))
      (fun ξ hξ ↦ (div_le_iff₀ hε).mp ((le_max_right 1 _).trans hξ) |>.trans_eq (mul_comm ξ ε)))
    (integrableOn_exp_gammaPDFReal ha_pos hε) (fun _ _ ↦ analyticAt_const)
    fun z hz1 _ ↦ gammaPDFReal_critical_laplace_eq ha_pos hε hz1
  have hre : (((ε : ℂ) ^ (a : ℂ)).re) = ε ^ a := by
    rw [← Complex.ofReal_cpow hε.le, Complex.ofReal_re]
  simpa only [hre] using htaub

/-- Ikehara--Delange cumulative Tauberian bridge (without monotonicity assumptions) for critical
power-law intensity densities with algebraic Laplace singularity at `-ε`. -/
theorem tendsto_critical_cumulative_ikehara_delange {n₁ n₂ τ₁ τ₂ ν₀ ω ε : ℝ}
    {P : ℝ → ℝ} {ℋ : ℂ → ℂ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ = 1)
    (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hε : 0 < ε)
    (hP_nonneg : ∀ ξ ∈ Ioi (0 : ℝ), 0 ≤ P ξ)
    (hP_int : ∀ σ ∈ Ioo (-ε) 0, IntegrableOn (fun ξ : ℝ ↦ Real.exp (-σ * ξ) * P ξ) (Ioi 0))
    (hℋ_anal : AnalyticOnNhd ℂ ℋ {z : ℂ | -ε ≤ z.re ∧ z.re < 0})
    (hℋ_eq : ∀ z : ℂ, -ε < z.re → z.re < 0 →
      (∫ ξ : ℝ in Ioi 0, (P ξ : ℂ) * Complex.exp (-z * ξ)) =
        ℋ z / ((ε : ℂ) + z) ^ (((2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1) : ℝ)) : ℂ)) :
    Tendsto (fun Λ : ℝ ↦
        (∫ t in Ioc 0 Λ, Real.exp ((1 + ε) * t) * P t) /
          (Λ ^ (-1 + 2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)) * Real.exp Λ))
      atTop (𝓝 ((ℋ (-ε)).re / Real.Gamma (2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)))) := by
  set a : ℝ := 2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)
  have hα_pos := doubleExpAlpha_pos hτ₁ hτ₂ hn₁ hn₂ hn; have ha_pos : 0 < a := by positivity
  have hlim := LaplaceTransform.tendsto_weighted_integral_of_laplace_algebraic_singularity
    (φ := P) (l := -1 + a) (ϑ₀ := ε) (δ := ε) (by linarith) hε hP_nonneg
    (by simpa only [neg_add_cancel] using hP_int) (by simpa only [neg_add_cancel] using hℋ_anal)
    fun z hz1 hz2 ↦ by rw [hℋ_eq z hz1 (by linarith)]; congr 2; push_cast; ring
  simpa [show -1 + a + 1 = a by ring] using hlim

/-- Ikehara--Delange cumulative Tauberian theorem verified directly on the critical Gamma law
`TauCeti.Probability.gammaMeasure (2 * ν₀ * α / (ω + 1)) ε`. -/
theorem tendsto_critical_cumulative_gammaMeasure_ikehara_delange {n₁ n₂ τ₁ τ₂ ν₀ ω ε : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ = 1)
    (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hε : 0 < ε) :
    let a := 2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)
    Tendsto (fun Λ : ℝ ↦
        (∫ t in Ioc 0 Λ, Real.exp ((1 + ε) * t) * gammaPDFReal a ε t) /
          (Λ ^ (-1 + a) * Real.exp Λ))
      atTop (𝓝 (ε ^ a / Real.Gamma a)) := by
  intro a
  have hα_pos := doubleExpAlpha_pos hτ₁ hτ₂ hn₁ hn₂ hn
  have ha_pos : 0 < a := by positivity
  have hlim := tendsto_critical_cumulative_ikehara_delange (P := gammaPDFReal a ε)
    (ℋ := fun _ : ℂ ↦ (ε : ℂ) ^ (a : ℂ)) hτ₁ hτ₂ hn₁ hn₂ hn hν₀ hω hε
    (fun ξ _ ↦ ProbabilityTheory.gammaPDFReal_nonneg ha_pos hε ξ)
    (integrableOn_exp_gammaPDFReal ha_pos hε) (fun _ _ ↦ analyticAt_const)
    fun z hz1 _ ↦ gammaPDFReal_critical_laplace_eq ha_pos hε hz1
  have hre : (((ε : ℂ) ^ (a : ℂ)).re) = ε ^ a := by
    rw [← Complex.ofReal_cpow hε.le, Complex.ofReal_re]
  simpa only [hre] using hlim

/-- Concrete non-degenerate critical witness at `(τ₁, τ₂) = (1, 3)` and `(n₁, n₂) = (1/2, 1/2)`
(`α = 2`, `β₂ = 2/3`), verifying diagonalization, log-Laplace scaling, Gamma `cgf` scaling, and
`carr_chmaj_tauberian` at `(ν₀, ω, ε) = (1/5, 1, 1/10)`. -/
theorem section4b_critical_witness (ν₀ ω ε s : ℝ) (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hε : 0 < ε)
    (hs : 0 < s) :
    doubleExpAlpha (1 / 2) (1 / 2) 1 3 = 2 ∧
    doubleExpCritEigLarge (1 / 2) (1 / 2) 1 3 = 2 / 3 ∧
    (doubleExpCritEigMat (1 / 2) (1 / 2) 1 3)⁻¹ *
        doubleExpMatrixH (1 / 2) (1 / 2) 1 3 * doubleExpCritEigMat (1 / 2) (1 / 2) 1 3 =
      Matrix.diagonal ![0, 2 / 3] ∧
    Tendsto (fun s₀ : ℝ ↦
        (-ν₀ * s₀ + criticalLogP (1 / 2) (1 / 2) 1 3 ν₀ ω (s₀ / 2) ((1 - 3) * s₀ / 2)) /
          Real.log s₀) (𝓝[>] 0) (𝓝 (-(4 * ν₀ / (ω + 1)))) ∧
    Tendsto (fun r : ℝ ↦
        cgf id (gammaMeasure (4 * ν₀ / (ω + 1)) r) (-s) - (4 * ν₀ / (ω + 1)) * Real.log r)
      (𝓝[>] 0) (𝓝 (-(4 * ν₀ / (ω + 1)) * Real.log s)) ∧
    Tendsto (fun lam : ℝ ↦
        gammaPDFReal (2 / 5) (1 / 10) lam / (lam ^ (-1 + 2 / 5 : ℝ) * Real.exp (-(1 / 10) * lam)))
      atTop (𝓝 ((1 / 10 : ℝ) ^ (2 / 5 : ℝ) / Real.Gamma (2 / 5))) ∧
    Tendsto (fun lam : ℝ ↦
        gammaPDFReal (4 * ν₀ / (ω + 1)) ε lam /
          (lam ^ (-1 + 4 * ν₀ / (ω + 1)) * Real.exp (-ε * lam)))
      atTop (𝓝 (ε ^ (4 * ν₀ / (ω + 1)) / Real.Gamma (4 * ν₀ / (ω + 1)))) := by
  have hα : doubleExpAlpha (1 / 2) (1 / 2) 1 3 = 2 := by rw [doubleExpAlpha_def]; norm_num
  have hβ₂ : doubleExpCritEigLarge (1 / 2) (1 / 2) 1 3 = 2 / 3 := by
    rw [doubleExpCritEigLarge_def]; norm_num
  have hdiag := doubleExpCritEigMat_inv_mul_H_mul (n₁ := (1 / 2 : ℝ)) (n₂ := 1 / 2) (τ₁ := 1)
    (τ₂ := 3) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hβ₂] at hdiag
  have hlog := tendsto_criticalLogQ_div_log (n₁ := (1 / 2 : ℝ)) (n₂ := 1 / 2) (τ₁ := 1) (τ₂ := 3)
    (ν₀ := ν₀) (ω := ω) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hω
  have hcgf := tendsto_cgf_gammaMeasure_sub_log_critical (n₁ := (1 / 2 : ℝ)) (n₂ := 1 / 2)
    (τ₁ := 1) (τ₂ := 3) (ν₀ := ν₀) (ω := ω) (s := s)
    one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hν₀ hω hs
  have ha_simp : ∀ x : ℝ, 2 * x * 2 / (ω + 1) = 4 * x / (ω + 1) := fun x ↦ by ring
  have htaub_num : Tendsto (fun lam : ℝ ↦
      gammaPDFReal (2 / 5) (1 / 10) lam / (lam ^ (-1 + 2 / 5 : ℝ) * Real.exp (-(1 / 10) * lam)))
      atTop (𝓝 ((1 / 10 : ℝ) ^ (2 / 5 : ℝ) / Real.Gamma (2 / 5))) := by
    have h0 := tendsto_critical_density_gammaMeasure_tauberian (n₁ := (1 / 2 : ℝ)) (n₂ := 1 / 2)
      (τ₁ := 1) (τ₂ := 3) (ν₀ := 1 / 5) (ω := 1) (ε := 1 / 10)
      one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one
      (by norm_num)
    rw [doubleExpAlpha_def] at h0
    rwa [show 2 * (1 / 5 : ℝ) * (1 * (1 / 2) + 3 * (1 / 2)) / (1 + 1) = 2 / 5 by norm_num] at h0
  have htaub := tendsto_critical_density_gammaMeasure_tauberian (n₁ := (1 / 2 : ℝ)) (n₂ := 1 / 2)
    (τ₁ := 1) (τ₂ := 3) (ν₀ := ν₀) (ω := ω) (ε := ε)
    one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hν₀ hω hε
  rw [hα, ha_simp ν₀] at htaub
  refine ⟨hα, hβ₂, hdiag, ?_, ?_, htaub_num, htaub⟩
  · rw [hα] at hlog; simpa [ha_simp ν₀] using hlog
  · rw [hα] at hcgf; simpa [ha_simp ν₀] using hcgf

/-- Concrete non-degenerate subcritical witness at `(τ₁, τ₂) = (1, 3)` and
`(n₁, n₂) = (1/2, 2/5)` (`n = 9/10 < 1`). -/
theorem section4b_subcritical_witness (ν₀ s : ℝ) :
    (doubleExpMatrixH (1 / 2) (2 / 5) 1 3).det = 1 / 30 ∧
    0 < doubleExpEigSmall (1 / 2) (2 / 5) 1 3 ∧
    doubleExpEigSmall (1 / 2) (2 / 5) 1 3 < doubleExpEigLarge (1 / 2) (2 / 5) 1 3 ∧
    (doubleExpEigMat (1 / 2) (2 / 5) 1 3)⁻¹ * doubleExpMatrixH (1 / 2) (2 / 5) 1 3 *
        doubleExpEigMat (1 / 2) (2 / 5) 1 3 =
      Matrix.diagonal ![doubleExpEigSmall (1 / 2) (2 / 5) 1 3,
        doubleExpEigLarge (1 / 2) (2 / 5) 1 3] ∧
    -ν₀ * s - ν₀ * (doubleExpVecK (1 / 2) (2 / 5) 1 3 ⬝ᵥ
        ((doubleExpMatrixH (1 / 2) (2 / 5) 1 3)⁻¹ *ᵥ ![s, s])) = -(10 * ν₀) * s := by
  have heval := diagonal_subcritical_eval (n₁ := (1 / 2 : ℝ)) (n₂ := 2 / 5) (τ₁ := 1) (τ₂ := 3)
    one_pos (by norm_num) (by norm_num) ν₀ s
  rw [show ν₀ / (1 - (1 / 2 + 2 / 5 : ℝ)) = 10 * ν₀ by ring] at heval
  exact ⟨by rw [det_doubleExpMatrixH]; norm_num,
    doubleExpEigSmall_pos one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    doubleExpEigSmall_lt_doubleExpEigLarge one_pos (by norm_num) (by norm_num) (by norm_num),
    doubleExpEigMat_inv_mul_doubleExpMatrixH_mul_doubleExpEigMat
      one_pos (by norm_num) (by norm_num) (by norm_num), heval⟩

/-- **Source discrepancy counterexample (Section 3.B.a, `20230501.v2.2.tex`, line 564)**: disproves
the printed ordering $\beta_1 \ge \beta_2$ whenever $\tau_1, \tau_2 > 0$ and $n_1, n_2 > 0$ (and at
criticality $n_1 + n_2 = 1$, line 635), with Section 4.b witnesses; see
`Papers/arxiv-2301.06726/README.md`. -/
theorem doubleExp_eigenvalue_ordering_counterexample :
    (∀ {n₁ n₂ τ₁ τ₂ : ℝ}, 0 < τ₁ → 0 < τ₂ → 0 < n₁ → 0 < n₂ →
      doubleExpEigSmall n₁ n₂ τ₁ τ₂ < doubleExpEigLarge n₁ n₂ τ₁ τ₂ ∧
      ¬ (doubleExpEigLarge n₁ n₂ τ₁ τ₂ ≤ doubleExpEigSmall n₁ n₂ τ₁ τ₂)) ∧
    (∀ {n₁ n₂ τ₁ τ₂ : ℝ}, 0 < τ₁ → 0 < τ₂ → 0 ≤ n₁ → 0 ≤ n₂ → n₁ + n₂ = 1 →
      doubleExpEigSmall n₁ n₂ τ₁ τ₂ = 0 ∧
      doubleExpEigLarge n₁ n₂ τ₁ τ₂ = doubleExpCritEigLarge n₁ n₂ τ₁ τ₂ ∧
      0 < doubleExpCritEigLarge n₁ n₂ τ₁ τ₂ ∧ ¬ (doubleExpCritEigLarge n₁ n₂ τ₁ τ₂ ≤ 0)) ∧
    ¬ (doubleExpEigLarge (1 / 2) (2 / 5) 1 3 ≤ doubleExpEigSmall (1 / 2) (2 / 5) 1 3) ∧
    (doubleExpEigSmall (1 / 2) (1 / 2) 1 3 = 0 ∧
      doubleExpEigLarge (1 / 2) (1 / 2) 1 3 = 2 / 3 ∧ ¬ ((2 / 3 : ℝ) ≤ 0)) := by
  refine ⟨fun hτ₁ hτ₂ hn₁ hn₂ ↦
      ⟨doubleExpEigSmall_lt_doubleExpEigLarge hτ₁ hτ₂ hn₁ hn₂,
        not_le.mpr (doubleExpEigSmall_lt_doubleExpEigLarge hτ₁ hτ₂ hn₁ hn₂)⟩,
    fun hτ₁ hτ₂ hn₁ hn₂ hsum ↦
      ⟨doubleExpEigSmall_critical hτ₁ hτ₂ hn₁ hn₂ hsum,
        doubleExpEigLarge_critical hτ₁ hτ₂ hn₁ hn₂ hsum,
        doubleExpCritEigLarge_pos hτ₁ hτ₂ hn₁ hn₂ hsum,
        not_le.mpr (doubleExpCritEigLarge_pos hτ₁ hτ₂ hn₁ hn₂ hsum)⟩,
    not_le.mpr (doubleExpEigSmall_lt_doubleExpEigLarge
      one_pos (by norm_num) (by norm_num) (by norm_num)),
    ⟨doubleExpEigSmall_critical one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      (doubleExpEigLarge_critical one_pos (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).trans (by rw [doubleExpCritEigLarge_def]; norm_num), by norm_num⟩⟩

end GammaScalingAndTauberian

end Papers.arxiv_2301_06726.HawkesNBD

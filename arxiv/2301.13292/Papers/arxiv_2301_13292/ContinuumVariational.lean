module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On the structure of
   entropy solutions to the Riemann problem for a degenerate nonlinear parabolic equation",
   arXiv:2301.13292, https://arxiv.org/abs/2301.13292, DOI:
   https://doi.org/10.1007/s10884-024-10361-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13292.EntropyFunctional
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Continuum Variational Limit, Euler–Lagrange Equation, and Remark 1

Formalizes Remark 1 (`NonltDiff.tex`, lines 399–425) of E. Yu.
Panov, *On the structure of entropy solutions to the Riemann problem for a degenerate nonlinear
parabolic equation* (arXiv:2301.13292), under standard Lean axioms. Remark 2 is
formalized in `Papers.arxiv_2301_13292.ConservationLawLimit`.

## Main declarations

- `riemannEntropyAlt`, `riemannEntropyAlt_eq_div`, `strictConvexOn_riemannEntropyAlt`,
  `isMinOn_riemannEntropyAlt_iff`: Remark 1 alternative discrete entropy `E_1`.
- `continuumEntropyRaw`, `continuumEntropy`, `log_gaussianPDFReal_zero_one_mul`,
  `continuumEntropyRaw_eq_continuumEntropy_add`, `erratum_L410_counterexample`: Remark 1
  continuum functionals and the exact `(1 / 2) * Real.log (2 * Real.pi) * ∫ a^2`
  offset arising from the omitted normalizing constant in line 410 of `NonltDiff.tex`.
- `meshEntropyAlt`, `cdf_div_mesh_eq_gaussianPDFReal_mul_deriv`,
  `tendsto_meshEntropyAlt_of_mesh_tendsto`, `uniformPartition`, `tendsto_meshEntropyAlt_uniform`,
  `tendsto_riemannEntropyAlt_uniform_zero`: mean-value identity and mesh-to-continuum Riemann-sum
  convergence as mesh width tends to `0`.
- `continuumAdmissible`, `continuumAffineAdmissible`, `convexOn_continuumEntropy`,
  `continuumEntropy_strictConvex_lt`, `strictConvexOn_continuumEntropy`: strict convexity of `J`.
- `continuumEntropy_hasDerivAt_variation`, `eulerLagrange_iff_continuumEntropy_critical`,
  `eulerLagrange_Icc_iff_continuumEntropy_critical`, `hasDerivAt_inverse_of_left_inv`,
  `inverse_ode_iff_eulerLagrange`: first variation, Euler–Lagrange equation, and
  equivalence with `(a^2 u')' = (v - ξ) u'`.

## Source correspondence

`NonltDiff.tex` (Remark 1, lines 399–425):
- Alternative entropy `\label{E1}`: `riemannEntropyAlt`, `riemannEntropyAlt_eq_div`.
- Continuum limit and `\label{var}`: `meshEntropyAlt`, `tendsto_meshEntropyAlt_uniform`,
  `continuumEntropyRaw`, `continuumEntropy`.
- Strict convexity, and inverse ODE: `strictConvexOn_continuumEntropy`,
  `eulerLagrange_iff_continuumEntropy_critical`, `inverse_ode_iff_eulerLagrange`.

## Formalization Notes

In `NonltDiff.tex` line 410, Panov writes
`ln(F'((ξ(u) - v(u)) / a(u)) * ξ'(u)) = -(ξ(u) - v(u))^2 / (2 * a(u)^2) + ln ξ'(u)`,
omitting `-(1 / 2) * ln (2 * π)` coming from the standard Gaussian density `F'(z)` defined in
line 137. Consequently, the unsimplified integral `continuumEntropyRaw` (line 406) differs from
`continuumEntropy` (`\label{var}`, line 414) by `+(1 / 2) * Real.log (2 * Real.pi) * ∫ a^2`,
witnessed by `erratum_L410_counterexample`. Because this offset is independent of `ξ`, strict
convexity and the Euler–Lagrange equation remain unaffected.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13292

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ContDiff

/-! ### 1. Alternative discrete entropy `E_1` (`\label{E1}`, Remark 1) -/

section AlternativeDiscreteEntropy

/-- Alternative discrete entropy `E_1(ξ)`, obtained by adding the constant
`∑_{a_k > 0} a_k^2 * (u_{k+1} - u_k) * log((u_{k+1} - u_k) / a_k)` to `riemannEntropy`. -/
def riemannEntropyAlt {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ) (vVal aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) : ℝ :=
  riemannEntropy hn uNode vVal aVal ξ +
    ∑ k : Fin n, if 0 < aVal k then
      aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) *
        Real.log ((uNode k.succ - uNode k.castSucc) / aVal k)
    else 0

/-- Defining formula for `riemannEntropyAlt`. -/
theorem riemannEntropyAlt_def {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ) :
    riemannEntropyAlt hn uNode vVal aVal ξ =
      riemannEntropy hn uNode vVal aVal ξ +
        ∑ k : Fin n, if 0 < aVal k then
          aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) *
            Real.log ((uNode k.succ - uNode k.castSucc) / aVal k)
        else 0 := by
  rw [riemannEntropyAlt]

private lemma cdf_sub_div_pos_of_mem_diffOpenSet {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannDiffOpenSet hn aVal)
    {k : Fin n} (ha : 0 < aVal k) (v : ℝ) :
    0 < extGaussCDF ((riemannBreak hn aVal ξ (k.val + 1) - v) / aVal k) -
      extGaussCDF ((riemannBreak hn aVal ξ k.val - v) / aVal k) := by
  refine cdf_sub_div_pos_of_lt ha ?_
  rcases eq_or_ne k.val 0 with hk0 | hk0
  · rw [hk0, riemannBreak_zero]
    by_cases hd : 0 < riemannDim hn aVal
    · rw [riemannBreak_succ hn aVal ξ hd]; exact EReal.bot_lt_coe _
    · have hd0 : riemannDim hn aVal = 0 := Nat.eq_zero_of_not_pos hd
      rw [show (0 + 1 : ℕ) = riemannDim hn aVal + 1 by omega, riemannBreak_succ_dim]
      exact bot_lt_top
  · by_cases hkd : k.val < riemannDim hn aVal
    · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hi1 : i + 1 < riemannDim hn aVal := by omega
      have hgap := (mem_riemannDiffOpenSet_iff hn aVal ξ).mp hξ i hi1
        (by convert ha using 2; exact Fin.ext hi.symm)
      have hpred : k.val - 1 < riemannDim hn aVal := by omega
      rw [show k.val = (k.val - 1) + 1 by omega, riemannBreak_succ hn aVal ξ hpred,
        show (k.val - 1) + 1 + 1 = k.val + 1 by omega, riemannBreak_succ hn aVal ξ hkd,
        EReal.coe_lt_coe_iff]
      simpa [Fin.ext_iff, hi] using hgap
    · have hk_eq : k.val = riemannDim hn aVal :=
        le_antisymm (fin_le_riemannDim hn aVal k) (le_of_not_gt hkd)
      rw [hk_eq, riemannBreak_succ_dim]
      exact riemannBreak_lt_top hn aVal ξ (hk_eq ▸ le_rfl)

/-- Quotient form of `riemannEntropyAlt` on `riemannDiffOpenSet`. -/
theorem riemannEntropyAlt_eq_div {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannDiffOpenSet hn aVal) :
    riemannEntropyAlt hn uNode vVal aVal ξ =
      -(∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 0 < aVal k),
          aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) *
            Real.log ((extGaussCDF ((riemannBreak hn aVal ξ (k.val + 1) - vVal k) / aVal k) -
              extGaussCDF ((riemannBreak hn aVal ξ k.val - vVal k) / aVal k)) /
              ((uNode k.succ - uNode k.castSucc) / aVal k))) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ aVal k ≤ 0),
          (uNode k.succ - uNode k.castSucc) *
            ((riemannBreak hn aVal ξ (k.val + 1)).toReal - vVal k) ^ 2 := by
  rw [riemannEntropyAlt_def, riemannEntropy_eq_extGaussCDF, ← Finset.sum_add_distrib]
  have hterm : ∀ k : Fin n,
      (if 0 < aVal k then
        -aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) *
          Real.log (extGaussCDF ((riemannBreak hn aVal ξ (k.val + 1) - vVal k) / aVal k) -
            extGaussCDF ((riemannBreak hn aVal ξ k.val - vVal k) / aVal k))
      else (1 / 2 : ℝ) * (uNode k.succ - uNode k.castSucc) *
        ((riemannBreak hn aVal ξ (k.val + 1)).toReal - vVal k) ^ 2) +
      (if 0 < aVal k then
        aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) *
          Real.log ((uNode k.succ - uNode k.castSucc) / aVal k)
      else 0) =
      (if 0 < aVal k then
        -(aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) *
          Real.log ((extGaussCDF ((riemannBreak hn aVal ξ (k.val + 1) - vVal k) / aVal k) -
            extGaussCDF ((riemannBreak hn aVal ξ k.val - vVal k) / aVal k)) /
            ((uNode k.succ - uNode k.castSucc) / aVal k)))
      else 0) +
      (if aVal k ≤ 0 then
        (1 / 2 : ℝ) * ((uNode k.succ - uNode k.castSucc) *
          ((riemannBreak hn aVal ξ (k.val + 1)).toReal - vVal k) ^ 2)
      else 0) := by
    intro k
    by_cases ha : 0 < aVal k
    · have hpos1 := cdf_sub_div_pos_of_mem_diffOpenSet hξ ha (vVal k)
      have hpos2 : 0 < (uNode k.succ - uNode k.castSucc) / aVal k :=
        div_pos (sub_pos.mpr (hu_mono k.castSucc_lt_succ)) ha
      simp only [ha, ↓reduceIte, not_le.mpr ha, add_zero, Real.log_div hpos1.ne' hpos2.ne']
      ring
    · have ha' : aVal k ≤ 0 := not_lt.mp ha
      simp only [ha, ↓reduceIte, ha', add_zero, zero_add]
      ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases ha : 0 < aVal k <;> simp [ha]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases ha : aVal k ≤ 0 <;> simp [ha]

/-- `riemannEntropyAlt` is strictly convex on `riemannCone` (`Ω`). -/
theorem strictConvexOn_riemannEntropyAlt {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal aVal : Fin n → ℝ) :
    StrictConvexOn ℝ (riemannCone hn aVal) (riemannEntropyAlt hn uNode vVal aVal) := by
  have hfun : riemannEntropyAlt hn uNode vVal aVal =
      (riemannEntropy hn uNode vVal aVal + fun _ ↦
        ∑ k : Fin n, if 0 < aVal k then
          aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) *
            Real.log ((uNode k.succ - uNode k.castSucc) / aVal k)
        else 0) := funext fun ξ ↦ riemannEntropyAlt_def hn uNode vVal aVal ξ
  rw [hfun]
  exact (strictConvexOn_riemannEntropy hu_mono vVal aVal).add_const _

/-- Minimizing `riemannEntropyAlt` on any set `s` is equivalent to minimizing `riemannEntropy`. -/
theorem isMinOn_riemannEntropyAlt_iff {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (s : Set (Fin (riemannDim hn aVal) → ℝ))
    (ξ : Fin (riemannDim hn aVal) → ℝ) :
    IsMinOn (riemannEntropyAlt hn uNode vVal aVal) s ξ ↔
      IsMinOn (riemannEntropy hn uNode vVal aVal) s ξ := by
  simp only [IsMinOn, IsMinFilter, eventually_principal, riemannEntropyAlt_def,
    add_le_add_iff_right]

/-- Existence and uniqueness of the minimizer of `riemannEntropyAlt` on `riemannCone` (`Ω`). -/
theorem existsUnique_isMinOn_riemannEntropyAlt {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ha_nonneg : ∀ k, 0 ≤ aVal k) :
    ∃! ξ₀ ∈ riemannCone hn aVal,
      IsMinOn (riemannEntropyAlt hn uNode vVal aVal) (riemannCone hn aVal) ξ₀ := by
  simpa only [isMinOn_riemannEntropyAlt_iff] using
    existsUnique_isMinOn_riemannEntropy hu_mono vVal ha_nonneg

end AlternativeDiscreteEntropy

/-! ### 2. Continuum functionals and the line 410 normalization offset -/

section ContinuumFunctionals

/-- Unsimplified continuum functional `J` from `NonltDiff.tex:406` retaining the standard Gaussian
density `gaussianPDFReal 0 1`. -/
def continuumEntropyRaw (α β : ℝ) (v a ξ : ℝ → ℝ) : ℝ :=
  -(∫ u in α..β, if 0 < a u then
      a u ^ 2 * Real.log (gaussianPDFReal 0 1 ((ξ u - v u) / a u) * deriv ξ u)
    else 0) +
    (1 / 2 : ℝ) * ∫ u in α..β, if a u = 0 then (ξ u - v u) ^ 2 else 0

/-- Defining formula for `continuumEntropyRaw`. -/
theorem continuumEntropyRaw_def (α β : ℝ) (v a ξ : ℝ → ℝ) :
    continuumEntropyRaw α β v a ξ =
      -(∫ u in α..β, if 0 < a u then
          a u ^ 2 * Real.log (gaussianPDFReal 0 1 ((ξ u - v u) / a u) * deriv ξ u)
        else 0) +
        (1 / 2 : ℝ) * ∫ u in α..β, if a u = 0 then (ξ u - v u) ^ 2 else 0 := by
  rw [continuumEntropyRaw]

/-- Simplified continuum variational functional `J(ξ)` from `NonltDiff.tex:414`. -/
def continuumEntropy (α β : ℝ) (v a ξ : ℝ → ℝ) : ℝ :=
  ∫ u in α..β, ((ξ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ u))

/-- Defining formula for `continuumEntropy`. -/
theorem continuumEntropy_def (α β : ℝ) (v a ξ : ℝ → ℝ) :
    continuumEntropy α β v a ξ =
      ∫ u in α..β, ((ξ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ u)) := by
  rw [continuumEntropy]

/-- Exact logarithm identity for `F'(z) * d = gaussianPDFReal 0 1 z * d` (`0 < d`), showing the
`-(1 / 2) * Real.log (2 * Real.pi)` term omitted in `NonltDiff.tex:410`. -/
theorem log_gaussianPDFReal_zero_one_mul (z : ℝ) {d : ℝ} (hd : 0 < d) :
    Real.log (gaussianPDFReal 0 1 z * d) =
      -(z ^ 2 / 2) - (1 / 2 : ℝ) * Real.log (2 * Real.pi) + Real.log d := by
  have hpdf : 0 < gaussianPDFReal 0 1 z := gaussianPDFReal_pos 0 1 z one_ne_zero
  rw [Real.log_mul hpdf.ne' hd.ne', TauCeti.Probability.gaussianPDFReal_zero_one]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr hpi).ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt hpi.le, Real.log_exp]
  ring

private lemma differentiableAt_of_deriv_pos {ξ : ℝ → ℝ} {u : ℝ} (hpos : 0 < deriv ξ u) :
    DifferentiableAt ℝ ξ u := by
  by_contra hnd
  exact hpos.ne' (deriv_zero_of_not_differentiableAt hnd)

private lemma continuousOn_deriv_of_contDiffOn_pos {α β : ℝ} (hαβ : α < β) {ξ : ℝ → ℝ}
    (hξ : ContDiffOn ℝ 1 ξ (Set.Icc α β)) (hξ_pos : ∀ u ∈ Set.Icc α β, 0 < deriv ξ u) :
    ContinuousOn (deriv ξ) (Set.Icc α β) := by
  have heq : Set.EqOn (deriv ξ) (derivWithin ξ (Set.Icc α β)) (Set.Icc α β) := fun u hu ↦
    ((differentiableAt_of_deriv_pos (hξ_pos u hu)).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hαβ u hu)).symm
  exact (hξ.continuousOn_derivWithin (uniqueDiffOn_Icc hαβ) le_rfl).congr heq

private lemma measurableSet_Icc_inter_preimage_Ioi {α β : ℝ} {a : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc α β)) :
    MeasurableSet (Set.Icc α β ∩ a ⁻¹' Set.Ioi 0) := by
  have hopen : IsOpen ((Set.Icc α β).domRestrict a ⁻¹' Set.Ioi 0) :=
    isOpen_Ioi.preimage (continuousOn_iff_continuous_domRestrict.mp ha)
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hopen
  have heq : Set.Icc α β ∩ a ⁻¹' Set.Ioi 0 = Set.Icc α β ∩ U := by
    ext u; constructor
    · rintro ⟨hu, hau⟩; refine ⟨hu, ?_⟩
      change (⟨u, hu⟩ : Set.Icc α β) ∈ Subtype.val ⁻¹' U; rw [hU_eq]; exact hau
    · rintro ⟨hu, huU⟩; refine ⟨hu, ?_⟩
      change (⟨u, hu⟩ : Set.Icc α β) ∈ (Set.Icc α β).domRestrict a ⁻¹' Set.Ioi 0
      rw [← hU_eq]; exact huU
  rw [heq]; exact measurableSet_Icc.inter hU_open.measurableSet

private lemma measurableSet_Icc_inter_preimage_zero {α β : ℝ} {a : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc α β)) :
    MeasurableSet (Set.Icc α β ∩ a ⁻¹' {0}) := by
  have hclosed : IsClosed ((Set.Icc α β).domRestrict a ⁻¹' {0}) :=
    isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp ha)
  obtain ⟨F, hF_closed, hF_eq⟩ := isClosed_induced_iff.mp hclosed
  have heq : Set.Icc α β ∩ a ⁻¹' {0} = Set.Icc α β ∩ F := by
    ext u; constructor
    · rintro ⟨hu, hau⟩; refine ⟨hu, ?_⟩
      change (⟨u, hu⟩ : Set.Icc α β) ∈ Subtype.val ⁻¹' F; rw [hF_eq]; exact hau
    · rintro ⟨hu, huF⟩; refine ⟨hu, ?_⟩
      change (⟨u, hu⟩ : Set.Icc α β) ∈ (Set.Icc α β).domRestrict a ⁻¹' {0}
      rw [← hF_eq]; exact huF
  rw [heq]; exact measurableSet_Icc.inter hF_closed.measurableSet

/-- Set-integral representation of `continuumEntropyRaw` matching `NonltDiff.tex:406`. -/
theorem continuumEntropyRaw_eq_setIntegral {α β : ℝ} (hαβ : α ≤ β) {v a ξ : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc α β)) :
    continuumEntropyRaw α β v a ξ =
      -(∫ u in {u ∈ Set.Icc α β | 0 < a u},
          a u ^ 2 * Real.log (gaussianPDFReal 0 1 ((ξ u - v u) / a u) * deriv ξ u)) +
        (1 / 2 : ℝ) * ∫ u in {u ∈ Set.Icc α β | a u = 0}, (ξ u - v u) ^ 2 := by
  rw [continuumEntropyRaw_def, intervalIntegral.integral_of_le hαβ,
    intervalIntegral.integral_of_le hαβ, ← integral_Icc_eq_integral_Ioc]
  have hm1 : MeasurableSet (Set.Icc α β ∩ a ⁻¹' Set.Ioi 0) :=
    measurableSet_Icc_inter_preimage_Ioi ha
  have hm2 : MeasurableSet (Set.Icc α β ∩ a ⁻¹' {0}) :=
    measurableSet_Icc_inter_preimage_zero ha
  have h1 : (∫ u in Set.Icc α β, if 0 < a u then
        a u ^ 2 * Real.log (gaussianPDFReal 0 1 ((ξ u - v u) / a u) * deriv ξ u) else 0) =
      ∫ u in {u ∈ Set.Icc α β | 0 < a u},
        a u ^ 2 * Real.log (gaussianPDFReal 0 1 ((ξ u - v u) / a u) * deriv ξ u) := by
    rw [show {u ∈ Set.Icc α β | 0 < a u} = Set.Icc α β ∩ a ⁻¹' Set.Ioi 0 from rfl,
      ← integral_indicator hm1, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [Set.indicator_apply]
    by_cases hu : u ∈ Set.Icc α β <;> by_cases hau : 0 < a u <;> simp [hu, hau]
  have h2 : (∫ u in Set.Icc α β, if a u = 0 then (ξ u - v u) ^ 2 else 0) =
      ∫ u in {u ∈ Set.Icc α β | a u = 0}, (ξ u - v u) ^ 2 := by
    rw [show {u ∈ Set.Icc α β | a u = 0} = Set.Icc α β ∩ a ⁻¹' {0} from rfl,
      ← integral_indicator hm2, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [Set.indicator_apply]
    by_cases hu : u ∈ Set.Icc α β <;> by_cases hau : a u = 0 <;> simp [hu, hau]
  simp_rw [← integral_Icc_eq_integral_Ioc] at *
  rw [h1, h2]

/-- Exact relation between `continuumEntropyRaw` (`NonltDiff.tex:406`) and `continuumEntropy`
(`\label{var}`, `NonltDiff.tex:414`), exhibiting the `(1 / 2) * Real.log (2 * Real.pi) * ∫ a^2`
offset arising from the Gaussian normalizing factor omitted in line 410. -/
theorem continuumEntropyRaw_eq_continuumEntropy_add {α β : ℝ} (hαβ : α ≤ β) {v a ξ : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc α β)) (ha : ContinuousOn a (Set.Icc α β))
    (ha_nn : ∀ u ∈ Set.Icc α β, 0 ≤ a u) (hξ : ContDiffOn ℝ 1 ξ (Set.Icc α β))
    (hξ_pos : ∀ u ∈ Set.Icc α β, 0 < deriv ξ u) :
    continuumEntropyRaw α β v a ξ =
      continuumEntropy α β v a ξ + (1 / 2 : ℝ) * Real.log (2 * Real.pi) * ∫ u in α..β, a u ^ 2 := by
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · simp [continuumEntropyRaw_def, continuumEntropy_def]
  have hξ_cont : ContinuousOn ξ (Set.Icc α β) := hξ.continuousOn
  have hξ'_cont : ContinuousOn (deriv ξ) (Set.Icc α β) :=
    continuousOn_deriv_of_contDiffOn_pos hlt hξ hξ_pos
  have hlog_cont : ContinuousOn (fun u ↦ Real.log (deriv ξ u)) (Set.Icc α β) :=
    hξ'_cont.log fun u hu ↦ (hξ_pos u hu).ne'
  let g1 : ℝ → ℝ := fun u ↦ -(ξ u - v u) ^ 2 / 2 -
    (1 / 2 : ℝ) * Real.log (2 * Real.pi) * a u ^ 2 + a u ^ 2 * Real.log (deriv ξ u)
  have hg1_cont : ContinuousOn g1 (Set.Icc α β) :=
    ((((hξ_cont.sub hv).pow 2).neg.div_const 2).sub
      (continuousOn_const.mul (ha.pow 2))).add ((ha.pow 2).mul hlog_cont)
  have hg2_cont : ContinuousOn (fun u ↦ (1 / 2 : ℝ) * (ξ u - v u) ^ 2) (Set.Icc α β) :=
    continuousOn_const.mul ((hξ_cont.sub hv).pow 2)
  let f1 : ℝ → ℝ := fun u ↦ if 0 < a u then
    a u ^ 2 * Real.log (gaussianPDFReal 0 1 ((ξ u - v u) / a u) * deriv ξ u) else 0
  let f2 : ℝ → ℝ := fun u ↦ if a u = 0 then (ξ u - v u) ^ 2 else 0
  have hf1_eq : Set.EqOn f1 (Set.indicator (Set.Icc α β ∩ a ⁻¹' Set.Ioi 0) g1) (Set.Icc α β) := by
    intro u hu; by_cases hau : 0 < a u
    · rw [Set.indicator_of_mem (Set.mem_inter hu hau)]; dsimp only [f1, g1]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hau h,
        log_gaussianPDFReal_zero_one_mul _ (hξ_pos u hu)]
      field_simp [hau.ne']
    · have hnm : u ∉ Set.Icc α β ∩ a ⁻¹' Set.Ioi 0 := fun h ↦ hau h.2
      rw [Set.indicator_of_notMem hnm]; dsimp only [f1]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hau]
  have hf2_eq : Set.EqOn (fun u ↦ (1 / 2 : ℝ) * f2 u)
      (Set.indicator (Set.Icc α β ∩ a ⁻¹' {0}) fun u ↦ (1 / 2 : ℝ) * (ξ u - v u) ^ 2)
      (Set.Icc α β) := by
    intro u hu; by_cases hau : a u = 0
    · rw [Set.indicator_of_mem (Set.mem_inter hu hau)]; dsimp only [f2]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hau h]
    · have hnm : u ∉ Set.Icc α β ∩ a ⁻¹' {0} := fun h ↦ hau h.2
      rw [Set.indicator_of_notMem hnm]; dsimp only [f2]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hau, mul_zero]
  have hint1 : IntervalIntegrable f1 volume α β := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ]
    exact ((hg1_cont.integrableOn_Icc.indicator (measurableSet_Icc_inter_preimage_Ioi ha)).mono_set
      Ioc_subset_Icc_self).congr_fun (fun u hu ↦ (hf1_eq (Ioc_subset_Icc_self hu)).symm)
      measurableSet_Ioc
  have hint2 : IntervalIntegrable (fun u ↦ (1 / 2 : ℝ) * f2 u) volume α β := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ]
    exact ((hg2_cont.integrableOn_Icc.indicator (measurableSet_Icc_inter_preimage_zero ha)).mono_set
      Ioc_subset_Icc_self).congr_fun (fun u hu ↦ (hf2_eq (Ioc_subset_Icc_self hu)).symm)
      measurableSet_Ioc
  have hcomb : ∀ u ∈ Set.Icc α β, -f1 u + (1 / 2 : ℝ) * f2 u =
      ((ξ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ u)) +
        (1 / 2 : ℝ) * Real.log (2 * Real.pi) * a u ^ 2 := by
    intro u hu; rcases (ha_nn u hu).lt_or_eq with hau | hau
    · have hf1 := hf1_eq hu; rw [Set.indicator_of_mem (Set.mem_inter hu hau)] at hf1
      dsimp only [f2, g1] at hf1 ⊢
      rw [hf1, ite_eq_right_iff.mpr fun h ↦ absurd h hau.ne', mul_zero, add_zero]; ring
    · have ha0 : a u = 0 := hau.symm; have hf1 := hf1_eq hu
      have hnm : u ∉ Set.Icc α β ∩ a ⁻¹' Set.Ioi 0 := fun h ↦ by
        have hpos : 0 < a u := h.2; linarith
      rw [Set.indicator_of_notMem hnm] at hf1
      dsimp only [f2]; rw [hf1, neg_zero, zero_add, ite_eq_left_iff.mpr fun h ↦ absurd ha0 h, ha0]
      ring
  have hintJ : IntervalIntegrable
      (fun u ↦ (ξ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ u)) volume α β :=
    ((((hξ_cont.sub hv).pow 2).div_const 2).sub
      ((ha.pow 2).mul hlog_cont)).intervalIntegrable_of_Icc hαβ
  have hintA : IntervalIntegrable (fun u ↦ (1 / 2 : ℝ) * Real.log (2 * Real.pi) * a u ^ 2)
      volume α β := (continuousOn_const.mul (ha.pow 2)).intervalIntegrable_of_Icc hαβ
  rw [continuumEntropyRaw_def, continuumEntropy_def]
  change -(∫ u in α..β, f1 u) + (1 / 2 : ℝ) * ∫ u in α..β, f2 u = _
  rw [← intervalIntegral.integral_const_mul (1 / 2 : ℝ) f2, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_add (f := fun u ↦ -f1 u) (g := fun u ↦ (1 / 2 : ℝ) * f2 u)
      hint1.neg hint2]
  have hcongr : ∫ u in α..β, (-f1 u + (1 / 2 : ℝ) * f2 u) =
      ∫ u in α..β, (((ξ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ u)) +
        (1 / 2 : ℝ) * Real.log (2 * Real.pi) * a u ^ 2) :=
    intervalIntegral.integral_congr fun u hu ↦ by rw [Set.uIcc_of_le hαβ] at hu; exact hcomb u hu
  rw [hcongr, intervalIntegral.integral_add hintJ hintA, intervalIntegral.integral_const_mul]

/-- Explicit counterexample witnessing the `NonltDiff.tex:410` erratum: for `α = 0`, `β = 1`,
`v ≡ 0`, `a ≡ 1`, `ξ = id`, `continuumEntropyRaw` and `continuumEntropy` differ
by `(1 / 2) * Real.log (2 * Real.pi) > 0`. -/
theorem erratum_L410_counterexample :
    continuumEntropyRaw 0 1 (fun _ ↦ 0) (fun _ ↦ 1) id -
      continuumEntropy 0 1 (fun _ ↦ 0) (fun _ ↦ 1) id = (1 / 2 : ℝ) * Real.log (2 * Real.pi) ∧
    continuumEntropyRaw 0 1 (fun _ ↦ 0) (fun _ ↦ 1) id ≠
      continuumEntropy 0 1 (fun _ ↦ 0) (fun _ ↦ 1) id := by
  have heq := continuumEntropyRaw_eq_continuumEntropy_add (α := 0) (β := 1) zero_le_one
    (v := fun _ ↦ 0) (a := fun _ ↦ 1) (ξ := id) continuousOn_const continuousOn_const
    (fun _ _ ↦ zero_le_one) contDiff_id.contDiffOn (fun u _ ↦ by simp)
  rw [show ∫ _ in (0 : ℝ)..1, (1 : ℝ) ^ 2 = 1 by simp, mul_one] at heq
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) * Real.log (2 * Real.pi) :=
    mul_pos one_half_pos (Real.log_pos (by linarith [Real.two_le_pi]))
  exact ⟨by linarith, by linarith⟩

end ContinuumFunctionals

/-! ### 3. Mean-value identity and mesh-to-continuum limit (`L404–406`) -/

section MeshContinuumLimit

/-- Finite-cell discrete alternative entropy `E_1` on a partition `uNode : Fin (n + 1) → ℝ` with
sampled breakpoints `ξNode : Fin (n + 1) → ℝ`, velocity `vVal`, and diffusion `aVal`. -/
def meshEntropyAlt {n : ℕ} (uNode ξNode : Fin (n + 1) → ℝ) (vVal aVal : Fin n → ℝ) : ℝ :=
  -(∑ k : Fin n, if 0 < aVal k then
      aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) *
        Real.log ((cdf (gaussianReal 0 1) ((ξNode k.succ - vVal k) / aVal k) -
          cdf (gaussianReal 0 1) ((ξNode k.castSucc - vVal k) / aVal k)) /
          ((uNode k.succ - uNode k.castSucc) / aVal k))
    else 0) +
    (1 / 2 : ℝ) * ∑ k : Fin n, if aVal k ≤ 0 then
      (uNode k.succ - uNode k.castSucc) * (ξNode k.succ - vVal k) ^ 2
    else 0

/-- Defining formula for `meshEntropyAlt`. -/
theorem meshEntropyAlt_def {n : ℕ} (uNode ξNode : Fin (n + 1) → ℝ) (vVal aVal : Fin n → ℝ) :
    meshEntropyAlt uNode ξNode vVal aVal =
      -(∑ k : Fin n, if 0 < aVal k then
          aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) *
            Real.log ((cdf (gaussianReal 0 1) ((ξNode k.succ - vVal k) / aVal k) -
              cdf (gaussianReal 0 1) ((ξNode k.castSucc - vVal k) / aVal k)) /
              ((uNode k.succ - uNode k.castSucc) / aVal k))
        else 0) +
        (1 / 2 : ℝ) * ∑ k : Fin n, if aVal k ≤ 0 then
          (uNode k.succ - uNode k.castSucc) * (ξNode k.succ - vVal k) ^ 2
        else 0 := by
  rw [meshEntropyAlt]

/-- Mean-value theorem cell identity (`L404–406`): for each cell `[u_k, u_{k+1}]` with `0 < a_k`,
there exists `c ∈ (u_k, u_{k+1})` equating the discrete `E_1` difference quotient to
`gaussianPDFReal 0 1 ((ξ c - v_k) / a_k) * deriv ξ c`. -/
theorem cdf_div_mesh_eq_gaussianPDFReal_mul_deriv {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal aVal : Fin n → ℝ) {ξ : ℝ → ℝ}
    (_hξ : ContDiffOn ℝ 1 ξ (Set.Icc (uNode 0) (uNode (Fin.last n))))
    (hξ_pos : ∀ u ∈ Set.Icc (uNode 0) (uNode (Fin.last n)), 0 < deriv ξ u)
    {k : Fin n} (ha : 0 < aVal k) :
    ∃ c ∈ Set.Ioo (uNode k.castSucc) (uNode k.succ),
      (cdf (gaussianReal 0 1) ((ξ (uNode k.succ) - vVal k) / aVal k) -
          cdf (gaussianReal 0 1) ((ξ (uNode k.castSucc) - vVal k) / aVal k)) /
        ((uNode k.succ - uNode k.castSucc) / aVal k) =
        gaussianPDFReal 0 1 ((ξ c - vVal k) / aVal k) * deriv ξ c := by
  let g : ℝ → ℝ := fun u ↦ cdf (gaussianReal 0 1) ((ξ u - vVal k) / aVal k)
  let g' : ℝ → ℝ := fun u ↦
    gaussianPDFReal 0 1 ((ξ u - vVal k) / aVal k) * (deriv ξ u / aVal k)
  have hsub : Set.Icc (uNode k.castSucc) (uNode k.succ) ⊆
      Set.Icc (uNode 0) (uNode (Fin.last n)) := fun u hu ↦
    ⟨(hu_mono.monotone (Fin.zero_le k.castSucc)).trans hu.1,
      hu.2.trans (hu_mono.monotone (Fin.le_last k.succ))⟩
  have hderiv : ∀ u ∈ Set.Icc (uNode k.castSucc) (uNode k.succ), HasDerivAt g (g' u) u := by
    intro u hu
    have hdiff_ξ := differentiableAt_of_deriv_pos (hξ_pos u (hsub hu))
    have hinner : HasDerivAt (fun s ↦ (ξ s - vVal k) / aVal k) (deriv ξ u / aVal k) u :=
      (hdiff_ξ.hasDerivAt.sub_const (vVal k)).div_const (aVal k)
    exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
      ((ξ u - vVal k) / aVal k)).comp u hinner
  have hcont : ContinuousOn g (Set.Icc (uNode k.castSucc) (uNode k.succ)) := fun u hu ↦
    (hderiv u hu).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' (hu_mono k.castSucc_lt_succ) hcont
    (fun u hu ↦ hderiv u (Set.Ioo_subset_Icc_self hu))
  refine ⟨c, hc, ?_⟩
  have heq : (g (uNode k.succ) - g (uNode k.castSucc)) /
      ((uNode k.succ - uNode k.castSucc) / aVal k) = aVal k * g' c := by
    rw [div_div_eq_mul_div, mul_comm _ (aVal k), mul_div_assoc, ← hslope]
  dsimp only [g, g'] at heq ⊢
  rw [heq]; field_simp [ha.ne']

/-- Rewriting `meshEntropyAlt` as a tagged Riemann sum on a partition with `0 ≤ a` on `[α, β]`. -/
theorem meshEntropyAlt_eq_riemannSum_of_nonneg {n : ℕ} {α β : ℝ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (h0 : uNode 0 = α) (hlast : uNode (Fin.last n) = β)
    {tNode : Fin n → ℝ} (ht : ∀ k, tNode k ∈ Set.Icc (uNode k.castSucc) (uNode k.succ))
    {v a ξ : ℝ → ℝ} (ha_nn : ∀ u ∈ Set.Icc α β, 0 ≤ a u)
    (hξ : ContDiffOn ℝ 1 ξ (Set.Icc α β)) (hξ_pos : ∀ u ∈ Set.Icc α β, 0 < deriv ξ u) :
    ∃ dNode : Fin n → ℝ, (∀ k, dNode k ∈ Set.Icc (uNode k.castSucc) (uNode k.succ)) ∧
      meshEntropyAlt uNode (fun k ↦ ξ (uNode k)) (fun k ↦ v (tNode k)) (fun k ↦ a (tNode k)) =
        ∑ k : Fin n, (uNode k.succ - uNode k.castSucc) *
          ((ξ (dNode k) - v (tNode k)) ^ 2 / 2 - a (tNode k) ^ 2 * Real.log (deriv ξ (dNode k)) +
            (1 / 2 : ℝ) * Real.log (2 * Real.pi) * a (tNode k) ^ 2) := by
  have hIcc : Set.Icc (uNode 0) (uNode (Fin.last n)) = Set.Icc α β := by rw [h0, hlast]
  have ht_Icc : ∀ k, tNode k ∈ Set.Icc α β := fun k ↦ hIcc ▸
    ⟨(hu_mono.monotone (Fin.zero_le k.castSucc)).trans (ht k).1,
      (ht k).2.trans (hu_mono.monotone (Fin.le_last k.succ))⟩
  have hmvt : ∀ k : Fin n, ∃ d ∈ Set.Icc (uNode k.castSucc) (uNode k.succ),
      -(if 0 < a (tNode k) then
          a (tNode k) ^ 2 * (uNode k.succ - uNode k.castSucc) *
            Real.log ((cdf (gaussianReal 0 1) ((ξ (uNode k.succ) - v (tNode k)) / a (tNode k)) -
              cdf (gaussianReal 0 1) ((ξ (uNode k.castSucc) - v (tNode k)) / a (tNode k))) /
              ((uNode k.succ - uNode k.castSucc) / a (tNode k)))
        else 0) +
      (1 / 2 : ℝ) * (if a (tNode k) ≤ 0 then
        (uNode k.succ - uNode k.castSucc) * (ξ (uNode k.succ) - v (tNode k)) ^ 2
      else 0) =
      (uNode k.succ - uNode k.castSucc) *
        ((ξ d - v (tNode k)) ^ 2 / 2 - a (tNode k) ^ 2 * Real.log (deriv ξ d) +
          (1 / 2 : ℝ) * Real.log (2 * Real.pi) * a (tNode k) ^ 2) := by
    intro k
    by_cases ha : 0 < a (tNode k)
    · obtain ⟨c, hc, hslope⟩ := cdf_div_mesh_eq_gaussianPDFReal_mul_deriv hu_mono
        (fun k ↦ v (tNode k)) (fun k ↦ a (tNode k)) (hIcc.symm ▸ hξ) (hIcc.symm ▸ hξ_pos) ha
      refine ⟨c, Set.Ioo_subset_Icc_self hc, ?_⟩
      have hc_Icc : c ∈ Set.Icc α β := hIcc ▸
        ⟨(hu_mono.monotone (Fin.zero_le k.castSucc)).trans hc.1.le,
          hc.2.le.trans (hu_mono.monotone (Fin.le_last k.succ))⟩
      rw [ite_eq_left ha, ite_eq_right (not_le.mpr ha), hslope,
        log_gaussianPDFReal_zero_one_mul _ (hξ_pos c hc_Icc)]
      field_simp [ha.ne']
      ring
    · have ha0 : a (tNode k) = 0 := le_antisymm (not_lt.mp ha) (ha_nn (tNode k) (ht_Icc k))
      refine ⟨uNode k.succ, ⟨hu_mono.monotone k.castSucc_le_succ, le_rfl⟩, ?_⟩
      rw [ite_eq_right ha, ite_eq_left ha0.le, ha0]
      ring
  choose dNode hd_mem hd_eq using hmvt
  refine ⟨dNode, hd_mem, ?_⟩
  rw [meshEntropyAlt_def, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ hd_eq k

private lemma continuousOn_abs_bound {α β : ℝ} (hαβ : α < β) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc α β)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Set.Icc α β, |f u| ≤ M := by
  obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn ⟨α, le_rfl, hαβ.le⟩ hf.abs
  exact ⟨|f u₀|, abs_nonneg _, fun u hu ↦ hu₀ hu⟩

private lemma intervalIntegral_partition_eq {n : ℕ} {α β : ℝ} {uNode : Fin (n + 1) → ℝ}
    (hmono : StrictMono uNode) (h0 : uNode 0 = α) (hlast : uNode (Fin.last n) = β)
    {G : ℝ → ℝ} (hG : IntervalIntegrable G volume α β) :
    ∫ u in α..β, G u = ∑ k : Fin n, ∫ u in uNode k.castSucc..uNode k.succ, G u := by
  let τ : ℕ → ℝ := fun k ↦ if hk : k ≤ n then uNode ⟨k, Nat.lt_succ_of_le hk⟩ else β
  have hτ_le : ∀ k ≤ n, τ k ∈ Set.Icc α β := fun k hk ↦ by
    dsimp only [τ]; split_ifs
    exact ⟨h0 ▸ hmono.monotone (Fin.zero_le _), hlast ▸ hmono.monotone (Fin.le_last _)⟩
  have hsub : ∀ k < n, IntervalIntegrable G volume (τ k) (τ (k + 1)) := fun k hk ↦ by
    refine hG.mono_set ?_
    have hk_le : k ≤ n := hk.le
    have h1 := hτ_le k hk_le
    have h2 := hτ_le (k + 1) hk
    have hle : τ k ≤ τ (k + 1) := by
      dsimp only [τ]; split_ifs <;>
        first | exact hmono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k)) | omega
    rw [Set.uIcc_of_le hle, Set.uIcc_of_le (h1.1.trans (hle.trans h2.2))]
    exact Set.Icc_subset_Icc h1.1 h2.2
  have hadj := intervalIntegral.sum_integral_adjacent_intervals hsub
  rw [show τ 0 = α by simp [τ, h0],
    show τ n = β by simp [τ, show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl,
      hlast]] at hadj
  have hcongr : ∑ k : Fin n, ∫ u in uNode k.castSucc..uNode k.succ, G u =
      ∑ k : Fin n, ∫ u in τ k.val..τ (k.val + 1), G u := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [τ]; split_ifs <;> first | rfl | omega
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun k ↦ ∫ u in τ k..τ (k + 1), G u), hadj]

private lemma sum_mesh_widths {n : ℕ} {uNode : Fin (n + 1) → ℝ} :
    ∑ k : Fin n, (uNode k.succ - uNode k.castSucc) = uNode (Fin.last n) - uNode 0 := by
  let f : ℕ → ℝ := fun k ↦ if hk : k ≤ n then uNode ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  have hcongr : ∑ k : Fin n, (uNode k.succ - uNode k.castSucc) =
      ∑ k : Fin n, (f (k.val + 1) - f k.val) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]; split_ifs <;> first | rfl | omega
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun k ↦ f (k + 1) - f k), Finset.sum_range_sub f n]
  simp [f, Fin.last]

/-- General mesh convergence of `meshEntropyAlt` to `continuumEntropyRaw` (`NonltDiff.tex:404–406`)
for any filter of partitions whose mesh width tends to `0`. -/
theorem tendsto_meshEntropyAlt_of_mesh_tendsto {ι : Type*} {l : Filter ι} {α β : ℝ}
    (hαβ : α < β) {v a ξ : ℝ → ℝ} (hv : ContinuousOn v (Set.Icc α β))
    (ha : ContinuousOn a (Set.Icc α β)) (ha_nn : ∀ u ∈ Set.Icc α β, 0 ≤ a u)
    (hξ : ContDiffOn ℝ 1 ξ (Set.Icc α β)) (hξ_pos : ∀ u ∈ Set.Icc α β, 0 < deriv ξ u)
    {N : ι → ℕ} {uNode : ∀ i, Fin (N i + 1) → ℝ} {tNode : ∀ i, Fin (N i) → ℝ}
    (hmono : ∀ i, StrictMono (uNode i)) (h0 : ∀ i, uNode i 0 = α)
    (hlast : ∀ i, uNode i (Fin.last (N i)) = β)
    (ht : ∀ i (k : Fin (N i)), tNode i k ∈ Set.Icc (uNode i k.castSucc) (uNode i k.succ))
    {δ : ι → ℝ} (hmesh : ∀ i (k : Fin (N i)), uNode i k.succ - uNode i k.castSucc ≤ δ i)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun i ↦ meshEntropyAlt (uNode i) (fun k ↦ ξ (uNode i k))
      (fun k ↦ v (tNode i k)) (fun k ↦ a (tNode i k))) l
      (𝓝 (continuumEntropyRaw α β v a ξ)) := by
  rw [continuumEntropyRaw_eq_continuumEntropy_add hαβ.le hv ha ha_nn hξ hξ_pos,
    continuumEntropy_def, ← intervalIntegral.integral_const_mul]
  have hξ_cont : ContinuousOn ξ (Set.Icc α β) := hξ.continuousOn
  have hξ'_cont : ContinuousOn (deriv ξ) (Set.Icc α β) :=
    continuousOn_deriv_of_contDiffOn_pos hαβ hξ hξ_pos
  have hlog_cont : ContinuousOn (fun u ↦ Real.log (deriv ξ u)) (Set.Icc α β) :=
    hξ'_cont.log fun u hu ↦ (hξ_pos u hu).ne'
  have hintJ : IntervalIntegrable
      (fun u ↦ (ξ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ u)) volume α β :=
    ((((hξ_cont.sub hv).pow 2).div_const 2).sub
      ((ha.pow 2).mul hlog_cont)).intervalIntegrable_of_Icc hαβ.le
  have hintA : IntervalIntegrable (fun u ↦ (1 / 2 : ℝ) * Real.log (2 * Real.pi) * a u ^ 2)
      volume α β :=
    (continuousOn_const.mul (ha.pow 2)).intervalIntegrable_of_Icc hαβ.le
  rw [← intervalIntegral.integral_add hintJ hintA]
  set G : ℝ → ℝ := fun u ↦ ((ξ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ u)) +
    (1 / 2 : ℝ) * Real.log (2 * Real.pi) * a u ^ 2
  have hG_int : IntervalIntegrable G volume α β := hintJ.add hintA
  obtain ⟨Mξ, hMξ0, hMξ⟩ := continuousOn_abs_bound hαβ hξ_cont
  obtain ⟨Mv, hMv0, hMv⟩ := continuousOn_abs_bound hαβ hv
  obtain ⟨Ma, hMa0, hMa⟩ := continuousOn_abs_bound hαβ ha
  obtain ⟨Ml, hMl0, hMl⟩ := continuousOn_abs_bound hαβ hlog_cont
  let C : ℝ := 2 * (Mξ + Mv) + 2 * Ma * Ml + Ma ^ 2 + |Real.log (2 * Real.pi)| * Ma + 1
  have hC : 0 < C := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / (2 * (β - α) * C)
  have hη : 0 < η := by positivity
  obtain ⟨d₁, hd₁, huc_ξ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hξ_cont) η hη
  obtain ⟨d₂, hd₂, huc_v⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hv) η hη
  obtain ⟨d₃, hd₃, huc_a⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous ha) η hη
  obtain ⟨d₄, hd₄, huc_l⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hlog_cont) η hη
  let d : ℝ := min (min d₁ d₂) (min d₃ d₄)
  have hd : 0 < d := lt_min (lt_min hd₁ hd₂) (lt_min hd₃ hd₄)
  filter_upwards [hδ.eventually (gt_mem_nhds hd)] with i hi
  obtain ⟨dNode, hd_mem, hsum_eq⟩ := meshEntropyAlt_eq_riemannSum_of_nonneg (hmono i) (h0 i)
    (hlast i) (ht i) ha_nn hξ hξ_pos
  have hpart := intervalIntegral_partition_eq (hmono i) (h0 i) (hlast i) hG_int
  have hIcc_cell : ∀ k : Fin (N i), Set.Icc (uNode i k.castSucc) (uNode i k.succ) ⊆ Set.Icc α β :=
    fun k u hu ↦ ⟨h0 i ▸ ((hmono i).monotone (Fin.zero_le _)).trans hu.1,
      hlast i ▸ hu.2.trans ((hmono i).monotone (Fin.le_last _))⟩
  have herr_cell : ∀ k : Fin (N i),
      ‖(uNode i k.succ - uNode i k.castSucc) *
        ((ξ (dNode k) - v (tNode i k)) ^ 2 / 2 - a (tNode i k) ^ 2 * Real.log (deriv ξ (dNode k)) +
          (1 / 2 : ℝ) * Real.log (2 * Real.pi) * a (tNode i k) ^ 2) -
        ∫ u in uNode i k.castSucc..uNode i k.succ, G u‖ ≤
      (C * η) * (uNode i k.succ - uNode i k.castSucc) := by
    intro k
    let c_k : ℝ := (ξ (dNode k) - v (tNode i k)) ^ 2 / 2 -
      a (tNode i k) ^ 2 * Real.log (deriv ξ (dNode k)) +
      (1 / 2 : ℝ) * Real.log (2 * Real.pi) * a (tNode i k) ^ 2
    have hle_k : uNode i k.castSucc ≤ uNode i k.succ := (hmono i).monotone k.castSucc_le_succ
    have hG_k : IntervalIntegrable G volume (uNode i k.castSucc) (uNode i k.succ) :=
      hG_int.mono_set (by rw [Set.uIcc_of_le hle_k, Set.uIcc_of_le hαβ.le]; exact hIcc_cell k)
    rw [show (uNode i k.succ - uNode i k.castSucc) * c_k =
        ∫ _ in uNode i k.castSucc..uNode i k.succ, c_k by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm],
      ← intervalIntegral.integral_sub intervalIntegrable_const hG_k]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * η) fun u hu ↦ ?_).trans
      (by rw [abs_of_nonneg (sub_nonneg.mpr hle_k), mul_comm])
    rw [Set.uIoc_of_le hle_k] at hu
    have hu_Icc : u ∈ Set.Icc (uNode i k.castSucc) (uNode i k.succ) := Ioc_subset_Icc_self hu
    have hu_αβ : u ∈ Set.Icc α β := hIcc_cell k hu_Icc
    have hd_αβ : dNode k ∈ Set.Icc α β := hIcc_cell k (hd_mem k)
    have ht_αβ : tNode i k ∈ Set.Icc α β := hIcc_cell k (ht i k)
    have hdist_d : dist (dNode k) u < d := by
      rw [Real.dist_eq, abs_lt]; have := (hmesh i k).trans_lt hi
      constructor <;> linarith [(hd_mem k).1, (hd_mem k).2, hu_Icc.1, hu_Icc.2]
    have hdist_t : dist (tNode i k) u < d := by
      rw [Real.dist_eq, abs_lt]; have := (hmesh i k).trans_lt hi
      constructor <;> linarith [(ht i k).1, (ht i k).2, hu_Icc.1, hu_Icc.2]
    have hd1 := huc_ξ _ hd_αβ _ hu_αβ
      (hdist_d.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hd2 := huc_v _ ht_αβ _ hu_αβ
      (hdist_t.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hd3 := huc_a _ ht_αβ _ hu_αβ
      (hdist_t.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hd4 := huc_l _ hd_αβ _ hu_αβ
      (hdist_d.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq] at hd1 hd2 hd3 hd4
    have hbd1 : |(ξ (dNode k) - v (tNode i k)) ^ 2 / 2 - (ξ u - v u) ^ 2 / 2| ≤
        2 * (Mξ + Mv) * η := by
      rw [show (ξ (dNode k) - v (tNode i k)) ^ 2 / 2 - (ξ u - v u) ^ 2 / 2 =
          ((ξ (dNode k) - ξ u) - (v (tNode i k) - v u)) *
            ((ξ (dNode k) - v (tNode i k)) + (ξ u - v u)) / 2 by ring, abs_div, abs_mul, abs_two]
      have hA : |(ξ (dNode k) - ξ u) - (v (tNode i k) - v u)| ≤ 2 * η :=
        (abs_sub _ _).trans (by linarith)
      have hB1 := abs_sub (ξ (dNode k)) (v (tNode i k))
      have hB2 := abs_sub (ξ u) (v u)
      have hB : |(ξ (dNode k) - v (tNode i k)) + (ξ u - v u)| ≤ 2 * (Mξ + Mv) :=
        (abs_add_le _ _).trans (by linarith [hMξ _ hd_αβ, hMv _ ht_αβ, hMξ _ hu_αβ, hMv _ hu_αβ])
      linarith [mul_le_mul hA hB (abs_nonneg _) (by positivity)]
    have hbd_asq : |a (tNode i k) ^ 2 - a u ^ 2| ≤ 2 * Ma * η := by
      rw [show a (tNode i k) ^ 2 - a u ^ 2 = (a (tNode i k) - a u) * (a (tNode i k) + a u) by ring,
        abs_mul]
      have hsum_a : |a (tNode i k) + a u| ≤ 2 * Ma :=
        (abs_add_le _ _).trans (by linarith [hMa _ ht_αβ, hMa _ hu_αβ])
      exact (mul_le_mul hd3.le hsum_a (abs_nonneg _) hη.le).trans_eq (by ring)
    have hbd2 : |a (tNode i k) ^ 2 * Real.log (deriv ξ (dNode k)) -
        a u ^ 2 * Real.log (deriv ξ u)| ≤ (2 * Ma * Ml + Ma ^ 2) * η := by
      rw [show a (tNode i k) ^ 2 * Real.log (deriv ξ (dNode k)) - a u ^ 2 * Real.log (deriv ξ u) =
          (a (tNode i k) ^ 2 - a u ^ 2) * Real.log (deriv ξ (dNode k)) +
            a u ^ 2 * (Real.log (deriv ξ (dNode k)) - Real.log (deriv ξ u)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_sq]
      have ha2 : a u ^ 2 ≤ Ma ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hMa0]; exact hMa _ hu_αβ)
      linarith [mul_le_mul hbd_asq (hMl _ hd_αβ) (abs_nonneg _) (by positivity),
        mul_le_mul ha2 hd4.le (abs_nonneg _) (sq_nonneg _)]
    have hbd3 : |(1 / 2 : ℝ) * Real.log (2 * Real.pi) * a (tNode i k) ^ 2 -
        (1 / 2 : ℝ) * Real.log (2 * Real.pi) * a u ^ 2| ≤ |Real.log (2 * Real.pi)| * Ma * η := by
      rw [← mul_sub, abs_mul, abs_mul, abs_of_pos one_half_pos]
      linarith [mul_le_mul_of_nonneg_left hbd_asq (by positivity : 0 ≤ (1 / 2 : ℝ) *
        |Real.log (2 * Real.pi)|)]
    rw [Real.norm_eq_abs]
    have htri : |c_k - G u| ≤ |(ξ (dNode k) - v (tNode i k)) ^ 2 / 2 - (ξ u - v u) ^ 2 / 2| +
        |a (tNode i k) ^ 2 * Real.log (deriv ξ (dNode k)) - a u ^ 2 * Real.log (deriv ξ u)| +
        |(1 / 2 : ℝ) * Real.log (2 * Real.pi) * a (tNode i k) ^ 2 -
          (1 / 2 : ℝ) * Real.log (2 * Real.pi) * a u ^ 2| := by
      rw [show c_k - G u =
          ((ξ (dNode k) - v (tNode i k)) ^ 2 / 2 - (ξ u - v u) ^ 2 / 2) -
            (a (tNode i k) ^ 2 * Real.log (deriv ξ (dNode k)) - a u ^ 2 * Real.log (deriv ξ u)) +
            ((1 / 2 : ℝ) * Real.log (2 * Real.pi) * a (tNode i k) ^ 2 -
              (1 / 2 : ℝ) * Real.log (2 * Real.pi) * a u ^ 2) by dsimp only [c_k, G]; ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    refine htri.trans (by dsimp only [C]; nlinarith [hη])
  rw [hsum_eq, hpart, Real.dist_eq, ← Real.norm_eq_abs, ← Finset.sum_sub_distrib]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ herr_cell k)).trans_lt ?_
  rw [← Finset.mul_sum, sum_mesh_widths, h0 i, hlast i]
  have hprod : C * η * (β - α) = ε / 2 := by
    dsimp only [η]; field_simp [(sub_pos.mpr hαβ).ne', hC.ne']
  linarith

/-- Uniform partition of `[α, β]` into `n` equal subintervals (`n + 1` nodes). -/
def uniformPartition (α β : ℝ) (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  α + (k.val : ℝ) * ((β - α) / (n : ℝ))

/-- Defining formula for `uniformPartition`. -/
theorem uniformPartition_def (α β : ℝ) (n : ℕ) (k : Fin (n + 1)) :
    uniformPartition α β n k = α + (k.val : ℝ) * ((β - α) / (n : ℝ)) := by
  rw [uniformPartition]

/-- Initial node of `uniformPartition` equals `α`. -/
@[simp] theorem uniformPartition_zero (α β : ℝ) (n : ℕ) :
    uniformPartition α β n 0 = α := by
  simp [uniformPartition_def]

/-- Terminal node of `uniformPartition` equals `β` when `0 < n`. -/
@[simp] theorem uniformPartition_last (α β : ℝ) {n : ℕ} (hn : 0 < n) :
    uniformPartition α β n (Fin.last n) = β := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [uniformPartition_def]; field_simp [hn0]; ring

/-- `uniformPartition α β n` is strictly increasing when `α < β` and `0 < n`. -/
theorem strictMono_uniformPartition {α β : ℝ} (hαβ : α < β) {n : ℕ} (hn : 0 < n) :
    StrictMono (uniformPartition α β n) := by
  intro i j hij
  have hstep : 0 < (β - α) / (n : ℝ) := div_pos (sub_pos.mpr hαβ) (Nat.cast_pos.mpr hn)
  simp only [uniformPartition_def]
  gcongr
  exact hij

/-- Uniform-mesh convergence of `meshEntropyAlt` to `continuumEntropyRaw` (`NonltDiff.tex:404–406`)
and hence to `continuumEntropy + (1 / 2) * Real.log (2 * Real.pi) * ∫ a^2`. -/
theorem tendsto_meshEntropyAlt_uniform {α β : ℝ} (hαβ : α < β) {v a ξ : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc α β)) (ha : ContinuousOn a (Set.Icc α β))
    (ha_nn : ∀ u ∈ Set.Icc α β, 0 ≤ a u) (hξ : ContDiffOn ℝ 1 ξ (Set.Icc α β))
    (hξ_pos : ∀ u ∈ Set.Icc α β, 0 < deriv ξ u) :
    Tendsto (fun m : ℕ ↦
      let u := uniformPartition α β (m + 1)
      meshEntropyAlt u (fun k ↦ ξ (u k)) (fun k ↦ v (u k.castSucc)) (fun k ↦ a (u k.castSucc)))
      atTop (𝓝 (continuumEntropyRaw α β v a ξ)) := by
  refine tendsto_meshEntropyAlt_of_mesh_tendsto hαβ hv ha ha_nn hξ hξ_pos
    (N := fun m ↦ m + 1) (uNode := fun m ↦ uniformPartition α β (m + 1))
    (tNode := fun m k ↦ uniformPartition α β (m + 1) k.castSucc)
    (fun m ↦ strictMono_uniformPartition hαβ (Nat.succ_pos m))
    (fun m ↦ uniformPartition_zero α β (m + 1))
    (fun m ↦ uniformPartition_last α β (Nat.succ_pos m))
    (fun m k ↦ ⟨le_rfl, (strictMono_uniformPartition hαβ (Nat.succ_pos m)).monotone
      k.castSucc_le_succ⟩)
    (δ := fun m : ℕ ↦ (β - α) / ((m + 1 : ℕ) : ℝ))
    (fun m k ↦ by
      simp only [uniformPartition_def, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      linarith)
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))

/-- Zero-diffusion uniform-mesh convergence for `riemannEntropyAlt` directly to
`continuumEntropy`, since `riemannDim = n` and all cells are finite quadratic. -/
theorem tendsto_riemannEntropyAlt_uniform_zero {α β : ℝ} (hαβ : α < β) {v a ξ : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc α β)) (_ha0 : ∀ u ∈ Set.Icc α β, a u = 0)
    (hξ : ContDiffOn ℝ 1 ξ (Set.Icc α β)) (hξ_pos : ∀ u ∈ Set.Icc α β, 0 < deriv ξ u) :
    Tendsto (fun m : ℕ ↦
      let u := uniformPartition α β (m + 1)
      let aVal : Fin (m + 1) → ℝ := fun _ ↦ 0
      let ξVec : Fin (riemannDim (Nat.succ_pos m) aVal) → ℝ := fun i ↦
        ξ (u ⟨i.val + 1, Nat.succ_lt_succ (i.isLt.trans_le (riemannDim_le _ _))⟩)
      riemannEntropyAlt (Nat.succ_pos m) u (fun k ↦ v (u k.castSucc)) aVal ξVec)
      atTop (𝓝 (continuumEntropy α β v (fun _ ↦ 0) ξ)) := by
  have ha_cont : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc α β) := continuousOn_const
  have hraw : continuumEntropyRaw α β v (fun _ ↦ 0) ξ = continuumEntropy α β v (fun _ ↦ 0) ξ := by
    rw [continuumEntropyRaw_eq_continuumEntropy_add hαβ.le hv ha_cont (fun _ _ ↦ le_rfl) hξ hξ_pos]
    simp
  rw [← hraw]
  refine (tendsto_meshEntropyAlt_uniform hαβ hv ha_cont (fun _ _ ↦ le_rfl) hξ hξ_pos).congr
    fun m ↦ ?_
  dsimp only
  rw [meshEntropyAlt_def, riemannEntropyAlt_def, riemannEntropy_def]
  simp only [lt_irrefl, ↓reduceIte, Finset.sum_const_zero, neg_zero, zero_add, add_zero, le_refl]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [riemannEntropyTerm_of_nonpos _ _ _ _ le_rfl]
  dsimp only
  have hidx : ∀ h : k.val + 1 < m + 1 + 1,
      (⟨k.val + 1, h⟩ : Fin (m + 1 + 1)) = k.succ := fun _ ↦ Fin.ext rfl
  rw [hidx _]
  ring

end MeshContinuumLimit

/-! ### 4. Strict convexity, Euler–Lagrange, and inverse ODE -/

section StrictConvexityAndEulerLagrange

/-- Admissible `C^1` strictly increasing functions on `[α, β]`. -/
def continuumAdmissible (α β : ℝ) : Set (ℝ → ℝ) :=
  {ξ | ContDiffOn ℝ 1 ξ (Set.Icc α β) ∧ ∀ u ∈ Set.Icc α β, 0 < deriv ξ u}

/-- Defining formula for `continuumAdmissible`. -/
theorem continuumAdmissible_def (α β : ℝ) :
    continuumAdmissible α β =
      {ξ | ContDiffOn ℝ 1 ξ (Set.Icc α β) ∧ ∀ u ∈ Set.Icc α β, 0 < deriv ξ u} := by
  rw [continuumAdmissible]

/-- Membership characterization for `continuumAdmissible`. -/
@[simp] theorem mem_continuumAdmissible_iff (α β : ℝ) (ξ : ℝ → ℝ) :
    ξ ∈ continuumAdmissible α β ↔
      ContDiffOn ℝ 1 ξ (Set.Icc α β) ∧ ∀ u ∈ Set.Icc α β, 0 < deriv ξ u := by
  rw [continuumAdmissible_def, Set.mem_ofPred_eq]

/-- Admissible `C^1` functions on `[α, β]` extended affinely outside `[α, β]` (identifying elements
uniquely by their values on `[α, β]`, so `StrictConvexOn` holds literally). -/
def continuumAffineAdmissible (α β : ℝ) : Set (ℝ → ℝ) :=
  {ξ ∈ continuumAdmissible α β |
    (∀ u < α, ξ u = ξ α + deriv ξ α * (u - α)) ∧
      (∀ u > β, ξ u = ξ β + deriv ξ β * (u - β))}

/-- Defining formula for `continuumAffineAdmissible`. -/
theorem continuumAffineAdmissible_def (α β : ℝ) :
    continuumAffineAdmissible α β =
      {ξ ∈ continuumAdmissible α β |
        (∀ u < α, ξ u = ξ α + deriv ξ α * (u - α)) ∧
          (∀ u > β, ξ u = ξ β + deriv ξ β * (u - β))} := by
  rw [continuumAffineAdmissible]

/-- Membership characterization for `continuumAffineAdmissible`. -/
@[simp] theorem mem_continuumAffineAdmissible_iff (α β : ℝ) (ξ : ℝ → ℝ) :
    ξ ∈ continuumAffineAdmissible α β ↔
      (ContDiffOn ℝ 1 ξ (Set.Icc α β) ∧ ∀ u ∈ Set.Icc α β, 0 < deriv ξ u) ∧
        (∀ u < α, ξ u = ξ α + deriv ξ α * (u - α)) ∧
          (∀ u > β, ξ u = ξ β + deriv ξ β * (u - β)) := by
  rw [continuumAffineAdmissible_def, Set.mem_ofPred_eq, mem_continuumAdmissible_iff]

private lemma deriv_add_smul {ξ₁ ξ₂ : ℝ → ℝ} {u : ℝ} (t₁ t₂ : ℝ)
    (h₁ : 0 < deriv ξ₁ u) (h₂ : 0 < deriv ξ₂ u) :
    deriv (t₁ • ξ₁ + t₂ • ξ₂) u = t₁ * deriv ξ₁ u + t₂ * deriv ξ₂ u := by
  have hd1 := (differentiableAt_of_deriv_pos h₁).hasDerivAt.const_mul t₁
  have hd2 := (differentiableAt_of_deriv_pos h₂).hasDerivAt.const_mul t₂
  rw [show t₁ • ξ₁ + t₂ • ξ₂ = fun y ↦ t₁ * ξ₁ y + t₂ * ξ₂ y from
    funext fun y ↦ by simp [smul_eq_mul]]
  exact (hd1.add hd2).deriv

/-- The admissible cone `continuumAdmissible α β` is convex. -/
theorem convex_continuumAdmissible {α β : ℝ} (_hαβ : α ≤ β) :
    Convex ℝ (continuumAdmissible α β) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ t₁ t₂ ht₁ ht₂ ht12
  rw [mem_continuumAdmissible_iff] at hξ₁ hξ₂ ⊢
  refine ⟨(hξ₁.1.const_smul t₁).add (hξ₂.1.const_smul t₂), fun u hu ↦ ?_⟩
  rw [deriv_add_smul t₁ t₂ (hξ₁.2 u hu) (hξ₂.2 u hu)]
  rcases ht₁.eq_or_lt with rfl | ht1p
  · rw [zero_add] at ht12; subst ht12; simpa using hξ₂.2 u hu
  · linarith [mul_pos ht1p (hξ₁.2 u hu), mul_nonneg ht₂ (hξ₂.2 u hu).le]

/-- `continuumAffineAdmissible α β` is convex and nonempty (witnessed by `id`). -/
theorem convex_continuumAffineAdmissible {α β : ℝ} (hαβ : α ≤ β) :
    Convex ℝ (continuumAffineAdmissible α β) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ t₁ t₂ ht₁ ht₂ ht12
  rw [mem_continuumAffineAdmissible_iff] at hξ₁ hξ₂ ⊢
  refine ⟨convex_continuumAdmissible hαβ hξ₁.1 hξ₂.1 ht₁ ht₂ ht12, ?_, ?_⟩
  · intro u hu
    have hderiv := deriv_add_smul t₁ t₂ (hξ₁.1.2 α ⟨le_rfl, hαβ⟩) (hξ₂.1.2 α ⟨le_rfl, hαβ⟩)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hderiv]
    rw [hξ₁.2.1 u hu, hξ₂.2.1 u hu]; ring
  · intro u hu
    have hderiv := deriv_add_smul t₁ t₂ (hξ₁.1.2 β ⟨hαβ, le_rfl⟩) (hξ₂.1.2 β ⟨hαβ, le_rfl⟩)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hderiv]
    rw [hξ₁.2.2 u hu, hξ₂.2.2 u hu]; ring

/-- The identity `id` belongs to `continuumAffineAdmissible α β`. -/
theorem id_mem_continuumAffineAdmissible (α β : ℝ) :
    id ∈ continuumAffineAdmissible α β := by
  rw [mem_continuumAffineAdmissible_iff]
  refine ⟨⟨contDiff_id.contDiffOn, fun u _ ↦ by simp⟩, fun u _ ↦ by simp, fun u _ ↦ by simp⟩

private lemma continuumEntropy_convex_integrand_le {α β : ℝ} (hαβ : α < β) {v a ξ₁ ξ₂ : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc α β)) (ha : ContinuousOn a (Set.Icc α β))
    (hξ₁ : ξ₁ ∈ continuumAdmissible α β) (hξ₂ : ξ₂ ∈ continuumAdmissible α β)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht12 : t₁ + t₂ = 1) :
    let ξ := t₁ • ξ₁ + t₂ • ξ₂
    (∀ u ∈ Set.Icc α β,
      ((ξ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ u)) ≤
        t₁ * ((ξ₁ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ₁ u)) +
          t₂ * ((ξ₂ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ₂ u))) ∧
      (ContinuousOn (fun u ↦ (ξ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ u)) (Set.Icc α β) ∧
        ContinuousOn (fun u ↦ (ξ₁ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ₁ u))
          (Set.Icc α β) ∧
        ContinuousOn (fun u ↦ (ξ₂ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ₂ u))
          (Set.Icc α β)) := by
  have hξ := convex_continuumAdmissible hαβ.le hξ₁ hξ₂ ht₁ ht₂ ht12
  rw [mem_continuumAdmissible_iff] at hξ₁ hξ₂ hξ
  have hcont : ∀ (η : ℝ → ℝ), ContDiffOn ℝ 1 η (Set.Icc α β) →
      (∀ u ∈ Set.Icc α β, 0 < deriv η u) →
      ContinuousOn (fun u ↦ (η u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv η u))
        (Set.Icc α β) := fun η hη1 hηp ↦
    (((hη1.continuousOn.sub hv).pow 2).div_const 2).sub
      ((ha.pow 2).mul ((continuousOn_deriv_of_contDiffOn_pos hαβ hη1 hηp).log
        fun u hu ↦ (hηp u hu).ne'))
  refine ⟨fun u hu ↦ ?_, hcont _ hξ.1 hξ.2, hcont _ hξ₁.1 hξ₁.2, hcont _ hξ₂.1 hξ₂.2⟩
  have hquad : ((t₁ • ξ₁ + t₂ • ξ₂) u - v u) ^ 2 / 2 ≤
      t₁ * ((ξ₁ u - v u) ^ 2 / 2) + t₂ * ((ξ₂ u - v u) ^ 2 / 2) := by
    have hsub : t₁ * ((ξ₁ u - v u) ^ 2 / 2) + t₂ * ((ξ₂ u - v u) ^ 2 / 2) -
        (t₁ * ξ₁ u + t₂ * ξ₂ u - v u) ^ 2 / 2 =
        t₁ * t₂ / 2 * (ξ₁ u - ξ₂ u) ^ 2 := by rw [show t₂ = 1 - t₁ by linarith]; ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_nonneg (div_nonneg (mul_nonneg ht₁ ht₂) zero_le_two) (sq_nonneg (ξ₁ u - ξ₂ u))]
  have hlog : t₁ * Real.log (deriv ξ₁ u) + t₂ * Real.log (deriv ξ₂ u) ≤
      Real.log (deriv (t₁ • ξ₁ + t₂ • ξ₂) u) := by
    rw [deriv_add_smul t₁ t₂ (hξ₁.2 u hu) (hξ₂.2 u hu)]
    exact strictConcaveOn_log_Ioi.concaveOn.2 (hξ₁.2 u hu) (hξ₂.2 u hu) ht₁ ht₂ ht12
  have hlog_a := mul_le_mul_of_nonneg_left hlog (sq_nonneg (a u))
  linarith

/-- Convexity of `continuumEntropy` on `continuumAdmissible α β`. -/
theorem convexOn_continuumEntropy {α β : ℝ} (hαβ : α ≤ β) {v a : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc α β)) (ha : ContinuousOn a (Set.Icc α β)) :
    ConvexOn ℝ (continuumAdmissible α β) (continuumEntropy α β v a) := by
  refine ⟨convex_continuumAdmissible hαβ, fun ξ₁ hξ₁ ξ₂ hξ₂ t₁ t₂ ht₁ ht₂ ht12 ↦ ?_⟩
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · simp [continuumEntropy_def]
  obtain ⟨hle, hc, hc1, hc2⟩ :=
    continuumEntropy_convex_integrand_le hlt hv ha hξ₁ hξ₂ ht₁ ht₂ ht12
  have hi : IntervalIntegrable _ volume α β := hc.intervalIntegrable_of_Icc hlt.le
  have hi1 : IntervalIntegrable _ volume α β := (hc1.const_mul t₁).intervalIntegrable_of_Icc hlt.le
  have hi2 : IntervalIntegrable _ volume α β := (hc2.const_mul t₂).intervalIntegrable_of_Icc hlt.le
  simp only [continuumEntropy_def, smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul t₁, ← intervalIntegral.integral_const_mul t₂,
    ← intervalIntegral.integral_add hi1 hi2]
  exact intervalIntegral.integral_mono_on hlt.le hi (hi1.add hi2) hle

/-- Strict convexity of `continuumEntropy` on `continuumAdmissible α β` for any
two functions differing somewhere on `[α, β]`. -/
theorem continuumEntropy_strictConvex_lt {α β : ℝ} (hαβ : α < β) {v a ξ₁ ξ₂ : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc α β)) (ha : ContinuousOn a (Set.Icc α β))
    (hξ₁ : ξ₁ ∈ continuumAdmissible α β) (hξ₂ : ξ₂ ∈ continuumAdmissible α β)
    (hne : ¬ Set.EqOn ξ₁ ξ₂ (Set.Icc α β)) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (ht12 : t₁ + t₂ = 1) :
    continuumEntropy α β v a (t₁ • ξ₁ + t₂ • ξ₂) <
      t₁ * continuumEntropy α β v a ξ₁ + t₂ * continuumEntropy α β v a ξ₂ := by
  have ⟨u₀, hu₀, hu₀_ne'⟩ : ∃ u₀ ∈ Set.Icc α β, ξ₁ u₀ ≠ ξ₂ u₀ := by
    by_contra! h; exact hne h
  obtain ⟨hle, hc, hc1, hc2⟩ :=
    continuumEntropy_convex_integrand_le hαβ hv ha hξ₁ hξ₂ ht₁.le ht₂.le ht12
  let ξ := t₁ • ξ₁ + t₂ • ξ₂
  let diff : ℝ → ℝ := fun u ↦
    (t₁ * ((ξ₁ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ₁ u)) +
      t₂ * ((ξ₂ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ₂ u))) -
      ((ξ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ u))
  have hdiff_cont : ContinuousOn diff (Set.Icc α β) :=
    ((hc1.const_mul t₁).add (hc2.const_mul t₂)).sub hc
  have hdiff_nn : ∀ u ∈ Set.Icc α β, 0 ≤ diff u := fun u hu ↦ sub_nonneg.mpr (hle u hu)
  have hdiff_u0 : 0 < diff u₀ := by
    have hξ₁_m := hξ₁; have hξ₂_m := hξ₂; have hξ_m := convex_continuumAdmissible hαβ.le hξ₁ hξ₂
      ht₁.le ht₂.le ht12
    rw [mem_continuumAdmissible_iff] at hξ₁_m hξ₂_m hξ_m
    have hquad_lt : (ξ u₀ - v u₀) ^ 2 / 2 <
        t₁ * ((ξ₁ u₀ - v u₀) ^ 2 / 2) + t₂ * ((ξ₂ u₀ - v u₀) ^ 2 / 2) := by
      have hid : t₁ * ((ξ₁ u₀ - v u₀) ^ 2 / 2) + t₂ * ((ξ₂ u₀ - v u₀) ^ 2 / 2) -
          (ξ u₀ - v u₀) ^ 2 / 2 = t₁ * t₂ / 2 * (ξ₁ u₀ - ξ₂ u₀) ^ 2 := by
        dsimp only [ξ]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [show t₂ = 1 - t₁ by linarith]; ring
      have hpos : 0 < t₁ * t₂ / 2 * (ξ₁ u₀ - ξ₂ u₀) ^ 2 :=
        mul_pos (div_pos (mul_pos ht₁ ht₂) two_pos) (sq_pos_of_ne_zero (sub_ne_zero.mpr hu₀_ne'))
      linarith
    have hlog : t₁ * Real.log (deriv ξ₁ u₀) + t₂ * Real.log (deriv ξ₂ u₀) ≤
        Real.log (deriv ξ u₀) := by
      dsimp only [ξ]; rw [deriv_add_smul t₁ t₂ (hξ₁_m.2 u₀ hu₀) (hξ₂_m.2 u₀ hu₀)]
      exact strictConcaveOn_log_Ioi.concaveOn.2 (hξ₁_m.2 u₀ hu₀) (hξ₂_m.2 u₀ hu₀)
        ht₁.le ht₂.le ht12
    have hlog_a := mul_le_mul_of_nonneg_left hlog (sq_nonneg (a u₀))
    dsimp only [diff]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hdiff_cont u₀ hu₀ (diff u₀ / 2) (by linarith)
  let c : ℝ := max α (u₀ - δ)
  let d : ℝ := min β (u₀ + δ)
  have hcd : c < d := by
    dsimp only [c, d]
    refine lt_min (max_lt hαβ (by linarith [hu₀.2])) (max_lt (by linarith [hu₀.1]) (by linarith))
  have hcα : α ≤ c := le_max_left α (u₀ - δ)
  have hdβ : d ≤ β := min_le_left β (u₀ + δ)
  have hsub_cd : Set.Icc c d ⊆ Set.Icc α β := fun u hu ↦ ⟨hcα.trans hu.1, hu.2.trans hdβ⟩
  have hpos_cd : ∀ u ∈ Set.Ioo c d, 0 < diff u := by
    intro u hu
    have hu_Icc : u ∈ Set.Icc α β := hsub_cd (Ioo_subset_Icc_self hu)
    have hdist : dist u u₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1, le_max_right α (u₀ - δ)],
        by linarith [hu.2, min_le_right β (u₀ + δ)]⟩
    have hdiff_lt := hball u hu_Icc hdist
    rw [Real.dist_eq, abs_lt] at hdiff_lt
    linarith
  have hmono : ∫ u in Set.Ioo c d, diff u ≤ ∫ u in Set.Ioo α β, diff u :=
    setIntegral_mono_set (hdiff_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ hdiff_nn u (Ioo_subset_Icc_self hu))
      (Eventually.of_forall (Set.Ioo_subset_Ioo hcα hdβ))
  have hpos_int : 0 < ∫ u in α..β, diff u := by
    rw [intervalIntegral.integral_of_le hαβ.le, integral_Ioc_eq_integral_Ioo]
    have h2 : 0 < ∫ u in Set.Ioo c d, diff u := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd.le]
      exact intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hdiff_cont.mono hsub_cd).intervalIntegrable_of_Icc hcd.le) hpos_cd hcd
    exact h2.trans_le hmono
  have hi : IntervalIntegrable _ volume α β := hc.intervalIntegrable_of_Icc hαβ.le
  have hic1 : IntervalIntegrable _ volume α β := (hc1.const_mul t₁).intervalIntegrable_of_Icc hαβ.le
  have hic2 : IntervalIntegrable _ volume α β := (hc2.const_mul t₂).intervalIntegrable_of_Icc hαβ.le
  rw [continuumEntropy_def, continuumEntropy_def, continuumEntropy_def,
    ← intervalIntegral.integral_const_mul t₁, ← intervalIntegral.integral_const_mul t₂]
  have hdiff_eq : ∫ u in α..β, diff u =
      ((∫ u in α..β, t₁ * ((ξ₁ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ₁ u))) +
        ∫ u in α..β, t₂ * ((ξ₂ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ₂ u))) -
        ∫ u in α..β, ((ξ u - v u) ^ 2 / 2 - a u ^ 2 * Real.log (deriv ξ u)) := by
    rw [← intervalIntegral.integral_add hic1 hic2,
      ← intervalIntegral.integral_sub (hic1.add hic2) hi]
  linarith

/-- Literal `StrictConvexOn` of `continuumEntropy` on
`continuumAffineAdmissible`. -/
theorem strictConvexOn_continuumEntropy {α β : ℝ} (hαβ : α < β) {v a : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc α β)) (ha : ContinuousOn a (Set.Icc α β)) :
    StrictConvexOn ℝ (continuumAffineAdmissible α β) (continuumEntropy α β v a) := by
  refine ⟨convex_continuumAffineAdmissible hαβ.le, fun ξ₁ hξ₁ ξ₂ hξ₂ hne t₁ t₂ ht₁ ht₂ ht12 ↦ ?_⟩
  rw [mem_continuumAffineAdmissible_iff] at hξ₁ hξ₂
  have hne_Icc : ¬ Set.EqOn ξ₁ ξ₂ (Set.Icc α β) := by
    intro heq; apply hne; ext u
    have hder_eq : ∀ s (hs : s ∈ Set.Icc α β), deriv ξ₁ s = deriv ξ₂ s := fun s hs ↦ by
      have hd1 := ((differentiableAt_of_deriv_pos
        (hξ₁.1.2 s hs)).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hαβ s hs))
      have hd2 := ((differentiableAt_of_deriv_pos
        (hξ₂.1.2 s hs)).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hαβ s hs))
      rw [← hd1, ← hd2]; exact derivWithin_congr heq (heq hs)
    rcases lt_trichotomy u α with huα | rfl | huα
    · rw [hξ₁.2.1 u huα, hξ₂.2.1 u huα, heq ⟨le_rfl, hαβ.le⟩, hder_eq α ⟨le_rfl, hαβ.le⟩]
    · exact heq ⟨le_rfl, hαβ.le⟩
    · rcases le_or_gt u β with huβ | huβ
      · exact heq ⟨huα.le, huβ⟩
      · rw [hξ₁.2.2 u huβ, hξ₂.2.2 u huβ, heq ⟨hαβ.le, le_rfl⟩, hder_eq β ⟨hαβ.le, le_rfl⟩]
  exact continuumEntropy_strictConvex_lt hαβ hv ha hξ₁.1 hξ₂.1 hne_Icc ht₁ ht₂ ht12

/-- First variation of `continuumEntropy` along a `C^1` perturbation `η`. -/
theorem continuumEntropy_hasDerivAt_variation {α β : ℝ} (hαβ : α < β) {v a ξ η : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc α β)) (ha : ContinuousOn a (Set.Icc α β))
    (hξ : ContDiffOn ℝ 1 ξ (Set.Icc α β)) (hξ_pos : ∀ u ∈ Set.Icc α β, 0 < deriv ξ u)
    (hη : ContDiffOn ℝ 1 η (Set.Icc α β)) :
    HasDerivAt (fun t : ℝ ↦ continuumEntropy α β v a (ξ + t • η))
      (∫ u in α..β,
        ((ξ u - v u) * η u - a u ^ 2 / deriv ξ u * derivWithin η (Set.Icc α β) u)) 0 := by
  have hξ_cont : ContinuousOn ξ (Set.Icc α β) := hξ.continuousOn
  have hξ'_cont : ContinuousOn (deriv ξ) (Set.Icc α β) :=
    continuousOn_deriv_of_contDiffOn_pos hαβ hξ hξ_pos
  have hη_cont : ContinuousOn η (Set.Icc α β) := hη.continuousOn
  have hη'_cont : ContinuousOn (derivWithin η (Set.Icc α β)) (Set.Icc α β) :=
    hη.continuousOn_derivWithin (uniqueDiffOn_Icc hαβ) le_rfl
  obtain ⟨uₘ, huₘ, huₘ_min⟩ := isCompact_Icc.exists_isMinOn ⟨α, le_rfl, hαβ.le⟩ hξ'_cont
  let m : ℝ := deriv ξ uₘ
  have hm : 0 < m := hξ_pos uₘ huₘ
  obtain ⟨Mη, hMη0, hMη⟩ := continuousOn_abs_bound hαβ hη_cont
  obtain ⟨Mη', hMη'0, hMη'⟩ := continuousOn_abs_bound hαβ hη'_cont
  obtain ⟨Mξ, hMξ0, hMξ⟩ := continuousOn_abs_bound hαβ hξ_cont
  obtain ⟨Mv, hMv0, hMv⟩ := continuousOn_abs_bound hαβ hv
  obtain ⟨Ma, hMa0, hMa⟩ := continuousOn_abs_bound hαβ ha
  let r : ℝ := m / (2 * (Mη' + 1))
  have hr : 0 < r := by positivity
  let F : ℝ → ℝ → ℝ := fun t u ↦
    (ξ u + t * η u - v u) ^ 2 / 2 -
      a u ^ 2 * Real.log (deriv ξ u + t * derivWithin η (Set.Icc α β) u)
  let F' : ℝ → ℝ → ℝ := fun t u ↦
    (ξ u + t * η u - v u) * η u -
      a u ^ 2 * derivWithin η (Set.Icc α β) u / (deriv ξ u + t * derivWithin η (Set.Icc α β) u)
  have hden_pos : ∀ t ∈ Metric.ball (0 : ℝ) r, ∀ u ∈ Set.Icc α β,
      m / 2 ≤ deriv ξ u + t * derivWithin η (Set.Icc α β) u := by
    intro t ht u hu
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have hmul : |t * derivWithin η (Set.Icc α β) u| ≤ m / 2 := by
      rw [abs_mul]
      have hle : |t| * |derivWithin η (Set.Icc α β) u| ≤ r * Mη' :=
        mul_le_mul ht.le (hMη' u hu) (abs_nonneg _) hr.le
      refine hle.trans ?_
      dsimp only [r]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith [show m ≤ deriv ξ u from huₘ_min hu, (abs_le.mp hmul).1]
  let μ : Measure ℝ := volume.restrict (Set.Ioo α β)
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun t ht ↦ ?_
    have hFc : ContinuousOn (F t) (Set.Icc α β) :=
      (((hξ_cont.add (continuousOn_const.mul hη_cont)).sub hv).pow 2 |>.div_const 2).sub
        ((ha.pow 2).mul ((hξ'_cont.add (continuousOn_const.mul hη'_cont)).log
          fun u hu ↦ (lt_of_lt_of_le (by linarith) (hden_pos t ht u hu)).ne'))
    exact (hFc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hF_int : Integrable (F 0) μ := by
    have hF0c : ContinuousOn (F 0) (Set.Icc α β) :=
      (((hξ_cont.sub hv).pow 2).div_const 2).sub
        ((ha.pow 2).mul (hξ'_cont.log fun u hu ↦ (hξ_pos u hu).ne')) |>.congr
        fun u _ ↦ by simp [F]
    exact hF0c.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    have hF'0c : ContinuousOn (F' 0) (Set.Icc α β) :=
      (((hξ_cont.sub hv).mul hη_cont).sub
        (((ha.pow 2).mul hη'_cont).div hξ'_cont fun u hu ↦ (hξ_pos u hu).ne')).congr
        fun u _ ↦ by simp [F']
    exact (hF'0c.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  let B : ℝ := (Mξ + r * Mη + Mv) * Mη + Ma ^ 2 * Mη' / (m / 2)
  have hB_int : Integrable (fun _ : ℝ ↦ B) μ := integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hbound : ∀ᵐ u ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) r, ‖F' t u‖ ≤ B := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu t ht ↦ ?_
    have hu_Icc : u ∈ Set.Icc α β := Ioo_subset_Icc_self hu
    have hden : m / 2 ≤ deriv ξ u + t * derivWithin η (Set.Icc α β) u := hden_pos t ht u hu_Icc
    have hden_pos' : 0 < deriv ξ u + t * derivWithin η (Set.Icc α β) u := by linarith
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have hlin : |ξ u + t * η u - v u| ≤ Mξ + r * Mη + Mv :=
      (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hMξ u hu_Icc)
        (by rw [abs_mul]; exact mul_le_mul ht.le (hMη u hu_Icc) (abs_nonneg _) hr.le)))
        (hMv u hu_Icc))
    have h1 := mul_le_mul hlin (hMη u hu_Icc) (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h1
    have ha2 : a u ^ 2 ≤ Ma ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hMa0]; exact hMa u hu_Icc)
    have h2 : |a u ^ 2 * derivWithin η (Set.Icc α β) u /
        (deriv ξ u + t * derivWithin η (Set.Icc α β) u)| ≤ Ma ^ 2 * Mη' / (m / 2) := by
      rw [abs_div, abs_mul, abs_sq, abs_of_pos hden_pos']
      exact div_le_div₀ (by positivity)
        (mul_le_mul ha2 (hMη' u hu_Icc) (abs_nonneg _) (sq_nonneg _)) (by positivity) hden
    rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hdiff : ∀ᵐ u ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun s ↦ F s u) (F' t u) t := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu t ht ↦ ?_
    have hden_pos' : 0 < deriv ξ u + t * derivWithin η (Set.Icc α β) u :=
      lt_of_lt_of_le (by linarith) (hden_pos t ht u (Ioo_subset_Icc_self hu))
    have hd1 : HasDerivAt (fun s : ℝ ↦ (ξ u + s * η u - v u) ^ 2 / 2)
        ((ξ u + t * η u - v u) * η u) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ ξ u + s * η u - v u) (η u) t := by
        simpa using (((hasDerivAt_id t).mul_const (η u)).const_add (ξ u)).sub_const (v u)
      simpa [div_eq_mul_inv] using ((hlin.pow 2).div_const 2).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦
        a u ^ 2 * Real.log (deriv ξ u + s * derivWithin η (Set.Icc α β) u))
        (a u ^ 2 * derivWithin η (Set.Icc α β) u /
          (deriv ξ u + t * derivWithin η (Set.Icc α β) u)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ deriv ξ u + s * derivWithin η (Set.Icc α β) u)
          (derivWithin η (Set.Icc α β) u) t := by
        simpa using ((hasDerivAt_id t).mul_const _).const_add (deriv ξ u)
      simpa [mul_div_assoc] using (hlin.log hden_pos'.ne').const_mul (a u ^ 2)
    exact hd1.sub hd2
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hr)
    hF_meas hF_int hF'_meas hbound hB_int hdiff).2
  have hEq : (fun t : ℝ ↦ ∫ u, F t u ∂μ) = fun t : ℝ ↦ continuumEntropy α β v a (ξ + t • η) := by
    ext t
    rw [continuumEntropy_def, intervalIntegral.integral_of_le hαβ.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hdξ := (differentiableAt_of_deriv_pos (hξ_pos u (Ioo_subset_Icc_self hu))).hasDerivAt
    have hdη := ((hη.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds hu.1 hu.2)).hasDerivAt
    have hfun : ξ + t • η = ξ + fun y ↦ t * η y := funext fun y ↦ by simp [smul_eq_mul]
    have hder : deriv (ξ + t • η) u = deriv ξ u + t * derivWithin η (Set.Icc α β) u := by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2), hfun]
      exact (hdξ.add (hdη.const_mul t)).deriv
    simp [F, hder]
  have hDerivEq : (∫ u, F' 0 u ∂μ) = ∫ u in α..β,
      ((ξ u - v u) * η u - a u ^ 2 / deriv ξ u * derivWithin η (Set.Icc α β) u) := by
    rw [intervalIntegral.integral_of_le hαβ.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by simp [F']; ring
  rw [hEq, hDerivEq] at hmain
  exact hmain

private lemma continuumEntropy_variation_eq_eulerLagrange {α β : ℝ} (hαβ : α < β)
    {v a ξ η : ℝ → ℝ} (hv : ContinuousOn v (Set.Icc α β))
    (ha : ContDiffOn ℝ 1 a (Set.Icc α β)) (hξ : ContDiffOn ℝ 2 ξ (Set.Icc α β))
    (hξ_pos : ∀ u ∈ Set.Icc α β, 0 < deriv ξ u) (hη : ContDiffOn ℝ 1 η (Set.Icc α β))
    (hηα : η α = 0) (hηβ : η β = 0) :
    let q : ℝ → ℝ := fun s ↦ a s ^ 2 / derivWithin ξ (Set.Icc α β) s
    HasDerivAt (fun t : ℝ ↦ continuumEntropy α β v a (ξ + t • η))
      (∫ u in α..β, (ξ u - v u + derivWithin q (Set.Icc α β) u) * η u) 0 ∧
      ContinuousOn (fun u ↦ ξ u - v u + derivWithin q (Set.Icc α β) u) (Set.Icc α β) ∧
      (∀ u ∈ Set.Ioo α β,
        derivWithin q (Set.Icc α β) u = deriv (fun s ↦ a s ^ 2 / deriv ξ s) u) := by
  have hξ'_eq : Set.EqOn (deriv ξ) (derivWithin ξ (Set.Icc α β)) (Set.Icc α β) := fun u hu ↦
    ((differentiableAt_of_deriv_pos (hξ_pos u hu)).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hαβ u hu)).symm
  have hξ'_cd : ContDiffOn ℝ 1 (derivWithin ξ (Set.Icc α β)) (Set.Icc α β) :=
    hξ.derivWithin (uniqueDiffOn_Icc hαβ) (by norm_num)
  let q : ℝ → ℝ := fun s ↦ a s ^ 2 / derivWithin ξ (Set.Icc α β) s
  have hq_cd : ContDiffOn ℝ 1 q (Set.Icc α β) :=
    (ha.pow 2).div hξ'_cd fun u hu ↦ by rw [← hξ'_eq hu]; exact (hξ_pos u hu).ne'
  have hq'_cont : ContinuousOn (derivWithin q (Set.Icc α β)) (Set.Icc α β) :=
    hq_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hαβ) le_rfl
  have hη'_cont : ContinuousOn (derivWithin η (Set.Icc α β)) (Set.Icc α β) :=
    hη.continuousOn_derivWithin (uniqueDiffOn_Icc hαβ) le_rfl
  let F : ℝ → ℝ := fun u ↦ -(q u * η u)
  let F' : ℝ → ℝ := fun u ↦
    -(derivWithin q (Set.Icc α β) u * η u + q u * derivWithin η (Set.Icc α β) u)
  have hibp : ∫ u in α..β, F' u = 0 := by
    have hder : ∀ u ∈ Set.Ioo α β, HasDerivAt F (F' u) u := fun u hu ↦ by
      have hmem := Icc_mem_nhds hu.1 hu.2
      have hqd := ((hq_cd.differentiableOn one_ne_zero).differentiableAt
        hmem).hasDerivAt.congr_deriv (derivWithin_of_mem_nhds hmem).symm
      have hηd := ((hη.differentiableOn one_ne_zero).differentiableAt
        hmem).hasDerivAt.congr_deriv (derivWithin_of_mem_nhds hmem).symm
      exact (hqd.mul hηd).neg
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hαβ.le
      (hq_cd.continuousOn.mul hη.continuousOn).neg hder
      (((hq'_cont.mul hη.continuousOn).add
        (hq_cd.continuousOn.mul hη'_cont)).neg.intervalIntegrable_of_Icc hαβ.le)
    simpa [F, hηα, hηβ] using hsub
  have hg_cont : ContinuousOn (fun u ↦ ξ u - v u + derivWithin q (Set.Icc α β) u) (Set.Icc α β) :=
    (hξ.continuousOn.sub hv).add hq'_cont
  have hG₂_int : IntervalIntegrable
      (fun u ↦ (ξ u - v u + derivWithin q (Set.Icc α β) u) * η u) volume α β :=
    (hg_cont.mul hη.continuousOn).intervalIntegrable_of_Icc hαβ.le
  have hF'_int : IntervalIntegrable F' volume α β :=
    ((hq'_cont.mul hη.continuousOn).add
      (hq_cd.continuousOn.mul hη'_cont)).neg.intervalIntegrable_of_Icc hαβ.le
  have hvar := continuumEntropy_hasDerivAt_variation hαβ hv ha.continuousOn
    (hξ.of_le (by norm_num)) hξ_pos hη
  have heq : ∫ u in α..β,
      ((ξ u - v u) * η u - a u ^ 2 / deriv ξ u * derivWithin η (Set.Icc α β) u) =
      ∫ u in α..β, (ξ u - v u + derivWithin q (Set.Icc α β) u) * η u := by
    have hcongr : ∫ u in α..β,
        ((ξ u - v u) * η u - a u ^ 2 / deriv ξ u * derivWithin η (Set.Icc α β) u) =
        ∫ u in α..β, ((ξ u - v u + derivWithin q (Set.Icc α β) u) * η u + F' u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hαβ.le] at hu
      dsimp only [F', q]; rw [← hξ'_eq hu]; ring
    rw [hcongr, intervalIntegral.integral_add hG₂_int hF'_int, hibp, add_zero]
  refine ⟨heq ▸ hvar, hg_cont, fun u hu ↦ ?_⟩
  have hev : q =ᶠ[𝓝 u] fun s ↦ a s ^ 2 / deriv ξ s := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
    dsimp only [q]; rw [← hξ'_eq (Ioo_subset_Icc_self hs)]
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2), hev.deriv_eq]

/-- Equivalence between the Euler–Lagrange ODE (`\label{EL}`, `NonltDiff.tex:418`) on `(α, β)`
and vanishing of the first variation along all `C^1` perturbations vanishing at `α` and `β`. -/
theorem eulerLagrange_iff_continuumEntropy_critical {α β : ℝ} (hαβ : α < β) {v a ξ : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc α β)) (ha : ContDiffOn ℝ 1 a (Set.Icc α β))
    (hξ : ContDiffOn ℝ 2 ξ (Set.Icc α β)) (hξ_pos : ∀ u ∈ Set.Icc α β, 0 < deriv ξ u) :
    (∀ u ∈ Set.Ioo α β, ξ u - v u + deriv (fun s ↦ a s ^ 2 / deriv ξ s) u = 0) ↔
      ∀ η : ℝ → ℝ, ContDiffOn ℝ 1 η (Set.Icc α β) → η α = 0 → η β = 0 →
        HasDerivAt (fun t : ℝ ↦ continuumEntropy α β v a (ξ + t • η)) 0 0 := by
  constructor
  · intro hel η hη hηα hηβ
    obtain ⟨hvar, _, heq_der⟩ :=
      continuumEntropy_variation_eq_eulerLagrange hαβ hv ha hξ hξ_pos hη hηα hηβ
    have hz : ∫ u in α..β,
        (ξ u - v u + derivWithin (fun s ↦ a s ^ 2 / derivWithin ξ (Set.Icc α β) s)
          (Set.Icc α β) u) * η u = 0 := by
      rw [intervalIntegral.integral_of_le hαβ.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        rw [heq_der u hu, hel u hu, zero_mul]
    exact hz ▸ hvar
  · intro hcrit u₀ hu₀
    by_contra hne
    obtain ⟨_, hg_cont, heq_der⟩ := continuumEntropy_variation_eq_eulerLagrange hαβ hv ha hξ
      hξ_pos contDiffOn_const rfl rfl
    let g : ℝ → ℝ := fun u ↦ ξ u - v u +
      derivWithin (fun s ↦ a s ^ 2 / derivWithin ξ (Set.Icc α β) s) (Set.Icc α β) u
    have hg0 : g u₀ ≠ 0 := by dsimp only [g]; rwa [heq_der u₀ hu₀]
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hg_cont u₀ (Ioo_subset_Icc_self hu₀)
      (|g u₀| / 2) (by positivity)
    let R : ℝ := min δ (min (u₀ - α) (β - u₀))
    have hR : 0 < R := lt_min hδ (lt_min (sub_pos.mpr hu₀.1) (sub_pos.mpr hu₀.2))
    let b : ContDiffBump u₀ := ⟨R / 2, R, by positivity, by linarith⟩
    have hbα : b α = 0 := b.zero_of_le_dist (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hu₀.1)]
      exact (min_le_right _ _).trans (min_le_left _ _))
    have hbβ : b β = 0 := b.zero_of_le_dist (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu₀.2)]
      exact (min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hvar, _, _⟩ := continuumEntropy_variation_eq_eulerLagrange hαβ hv ha hξ hξ_pos
      b.contDiff.contDiffOn hbα hbβ
    have hint0 : ∫ u in α..β, g u * b u = 0 :=
      hvar.unique (hcrit b b.contDiff.contDiffOn hbα hbβ)
    let h : ℝ → ℝ := fun u ↦ g u₀ * (g u * b u)
    have hh_int0 : ∫ u in Set.Ioo α β, h u = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hαβ.le]
      dsimp only [h]; rw [intervalIntegral.integral_const_mul, hint0, mul_zero]
    have hgg : ∀ u ∈ Set.Icc α β, dist u u₀ < R → 0 < g u₀ * g u := fun u hu hdist ↦ by
      have hball' := hball u hu (hdist.trans_le (min_le_left _ _))
      rw [Real.dist_eq, abs_lt] at hball'
      rcases lt_or_gt_of_ne hg0 with hneg | hpos <;>
        [rw [abs_of_neg hneg] at hball'; rw [abs_of_pos hpos] at hball'] <;> nlinarith
    have hh_nn : ∀ u ∈ Set.Icc α β, 0 ≤ h u := fun u hu ↦ by
      dsimp only [h]
      by_cases hdist : dist u u₀ < R
      · rw [← mul_assoc]; exact mul_nonneg (hgg u hu hdist).le b.nonneg
      · rw [b.zero_of_le_dist (not_lt.mp hdist), mul_zero, mul_zero]
    have hRα : R ≤ u₀ - α := (min_le_right _ _).trans (min_le_left _ _)
    have hRβ : R ≤ β - u₀ := (min_le_right _ _).trans (min_le_right _ _)
    have hcα : α ≤ u₀ - R / 2 := by linarith
    have hcd : u₀ - R / 2 < u₀ + R / 2 := by linarith
    have hdβ : u₀ + R / 2 ≤ β := by linarith
    have hh_cont : ContinuousOn h (Set.Icc α β) :=
      continuousOn_const.mul (hg_cont.mul b.continuous.continuousOn)
    have hmono : ∫ u in Set.Ioo (u₀ - R / 2) (u₀ + R / 2), h u ≤ ∫ u in Set.Ioo α β, h u :=
      setIntegral_mono_set (hh_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ hh_nn u (Ioo_subset_Icc_self hu))
        (Eventually.of_forall (Set.Ioo_subset_Ioo hcα hdβ))
    have hpos_cd : 0 < ∫ u in Set.Ioo (u₀ - R / 2) (u₀ + R / 2), h u := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd.le]
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hh_cont.mono (Set.Icc_subset_Icc hcα hdβ)).intervalIntegrable_of_Icc hcd.le)
        (fun u hu ↦ ?_) hcd
      have hdist : dist u u₀ < R := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
      have hcb : u ∈ Metric.closedBall u₀ b.rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        change -(R / 2) ≤ u - u₀ ∧ u - u₀ ≤ R / 2
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      dsimp only [h]; rw [b.one_of_mem_closedBall hcb, mul_one]
      exact hgg u ⟨hcα.trans hu.1.le, hu.2.le.trans hdβ⟩ hdist
    linarith

/-- Closed-interval Euler–Lagrange equivalence when `a` is `C^1` and `ξ` is `C^2`
on an open neighborhood `U` of `[α, β]`. -/
theorem eulerLagrange_Icc_iff_continuumEntropy_critical {α β : ℝ} (hαβ : α < β) {U : Set ℝ}
    (hU_open : IsOpen U) (hU_sub : Set.Icc α β ⊆ U) {v a ξ : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc α β)) (ha : ContDiffOn ℝ 1 a U) (hξ : ContDiffOn ℝ 2 ξ U)
    (hξ_pos : ∀ u ∈ Set.Icc α β, 0 < deriv ξ u) :
    (∀ u ∈ Set.Icc α β, ξ u - v u + deriv (fun s ↦ a s ^ 2 / deriv ξ s) u = 0) ↔
      ∀ η : ℝ → ℝ, ContDiffOn ℝ 1 η (Set.Icc α β) → η α = 0 → η β = 0 →
        HasDerivAt (fun t : ℝ ↦ continuumEntropy α β v a (ξ + t • η)) 0 0 := by
  rw [← eulerLagrange_iff_continuumEntropy_critical hαβ hv (ha.mono hU_sub)
    (hξ.mono hU_sub) hξ_pos]
  refine ⟨fun h u hu ↦ h u (Ioo_subset_Icc_self hu), fun hIoo u hu ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ ξ s - v s + deriv (fun y ↦ a y ^ 2 / deriv ξ y) s
  have hq'_cont : ContinuousOn (deriv (fun s ↦ a s ^ 2 / deriv ξ s)) (Set.Icc α β) := fun s hs ↦
    ((((ha.contDiffAt (hU_open.mem_nhds (hU_sub hs))).pow 2).div
      ((hξ.contDiffAt (hU_open.mem_nhds (hU_sub hs))).derivWithin (m := 1) (by norm_num))
      (hξ_pos s hs).ne').derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc α β) := ((hξ.mono hU_sub).continuousOn.sub hv).add hq'_cont
  have : (𝓝[Set.Ioo α β] u).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hαβ.ne ▸ hu)
  exact tendsto_nhds_unique ((hg_cont u hu).mono Ioo_subset_Icc_self)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hIoo x hx).symm))

/-- Derivative of a local left inverse `u` of `ξ` (`u' = 1 / ξ'(u)`, `NonltDiff.tex:420`). -/
theorem hasDerivAt_inverse_of_left_inv {ξ u : ℝ → ℝ} {x₀ ξ' : ℝ}
    (hu : ContinuousAt u x₀) (hξ : HasDerivAt ξ ξ' (u x₀)) (hξ' : ξ' ≠ 0)
    (hinv : ∀ᶠ x in 𝓝 x₀, ξ (u x) = x) :
    HasDerivAt u ξ'⁻¹ x₀ :=
  hξ.of_local_left_inverse hu hξ' hinv

/-- Equivalence between the Euler–Lagrange ODE (`\label{EL}`, `NonltDiff.tex:418`) and the
self-similar PDE `(a^2(u) u')' = (v(u) - ξ) u'` (`NonltDiff.tex:422`) for a local inverse `u`
of `ξ`. -/
theorem inverse_ode_iff_eulerLagrange {ξ u a v : ℝ → ℝ} {x₀ : ℝ}
    (ha : ContDiffAt ℝ 1 a (u x₀)) (hξ : ContDiffAt ℝ 2 ξ (u x₀))
    (hξ_pos : 0 < deriv ξ (u x₀)) (hu : ∀ᶠ x in 𝓝 x₀, ContinuousAt u x)
    (hinv : ∀ᶠ x in 𝓝 x₀, ξ (u x) = x) :
    ξ (u x₀) - v (u x₀) + deriv (fun s ↦ a s ^ 2 / deriv ξ s) (u x₀) = 0 ↔
      deriv (fun x ↦ a (u x) ^ 2 * deriv u x) x₀ = (v (u x₀) - x₀) * deriv u x₀ := by
  have hinv0 : ξ (u x₀) = x₀ := hinv.self_of_nhds
  have hξ1 : ContDiffAt ℝ 1 (deriv ξ) (u x₀) := hξ.derivWithin (by norm_num)
  have hq_cd : ContDiffAt ℝ 1 (fun s ↦ a s ^ 2 / deriv ξ s) (u x₀) :=
    (ha.pow 2).div hξ1 hξ_pos.ne'
  have hu_x0 : HasDerivAt u (deriv ξ (u x₀))⁻¹ x₀ :=
    hasDerivAt_inverse_of_left_inv hu.self_of_nhds
      (hξ.differentiableAt (by norm_num)).hasDerivAt hξ_pos.ne' hinv
  have hev_ξ : ∀ᶠ y in 𝓝 (u x₀), ContDiffAt ℝ 2 ξ y ∧ 0 < deriv ξ y :=
    (hξ.eventually (by simp)).and (hξ1.continuousAt.eventually (Ioi_mem_nhds hξ_pos))
  have hev_der : (fun x ↦ a (u x) ^ 2 * deriv u x) =ᶠ[𝓝 x₀]
      (fun x ↦ a (u x) ^ 2 / deriv ξ (u x)) := by
    filter_upwards [hu, eventually_eventually_nhds.mpr hinv,
      hu.self_of_nhds.eventually hev_ξ] with x huc hxinv ⟨hxξ, hxpos⟩
    have hux := hasDerivAt_inverse_of_left_inv huc
      (hxξ.differentiableAt (by norm_num)).hasDerivAt hxpos.ne' hxinv
    rw [hux.deriv, div_eq_mul_inv]
  have hchain : deriv (fun x ↦ a (u x) ^ 2 * deriv u x) x₀ =
      deriv (fun s ↦ a s ^ 2 / deriv ξ s) (u x₀) * deriv u x₀ := by
    rw [hev_der.deriv_eq]
    have hcomp := (hq_cd.differentiableAt one_ne_zero).hasDerivAt.comp x₀ hu_x0
    change HasDerivAt (fun x ↦ a (u x) ^ 2 / deriv ξ (u x)) _ x₀ at hcomp
    rw [hcomp.deriv, hu_x0.deriv]
  have hdu_pos : 0 < deriv u x₀ := by rw [hu_x0.deriv]; exact inv_pos.mpr hξ_pos
  rw [hchain, hinv0]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_right_cancel₀ hdu_pos.ne' (by linarith)⟩

end StrictConvexityAndEulerLagrange

end Papers.arxiv_2301_13292

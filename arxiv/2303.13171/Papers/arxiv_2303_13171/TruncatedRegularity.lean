module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stępień, "Adaptive step-size control
   for global approximation of SDEs driven by countably dimensional Wiener process",
   arXiv:2303.13171 (v1), https://arxiv.org/abs/2303.13171. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13171.TruncatedSDE

import PaperLib.Probability.VariationalSPDE.CylindricalAlgebra
import PaperLib.Probability.VariationalSPDE.CylindricalBdg
import PaperLib.Probability.VariationalSPDE.CylindricalDensity
import PaperLib.Probability.VariationalSPDE.CylindricalGrid
import PaperLib.Probability.VariationalSPDE.CylindricalIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Fourth-Moment Increment Bounds and Taylor Estimates for Truncated SDEs

This module establishes the fourth-moment regularity of the truncated Wiener integral and truncated
SDE solution together with elementary interval-Jensen and $C^{1,1}$ Taylor estimates used in the
proof of Proposition 2 of Łukasz Stępień, *Adaptive step-size control for
global approximation of SDEs driven by countably dimensional Wiener process* (`arXiv:2303.13171`,
submitted 2023-03-23) under standard Lean axioms:

1. **Interval-Jensen and $C^{1,1}$ Taylor bounds**: `sq_intervalIntegral_le` and
   `DriftHypotheses.abs_sub_deriv_mul_le_sq`.
2. **Gaussian fourth-moment bound for `wienerInt` increments**: deterministic uniform-grid step
   approximants have centered Gaussian laws (`ProbabilityTheory.gaussianReal`), yielding via Fatou's
   lemma `memLp_four_wienerInt_sub` and `integral_pow_four_wienerInt_sub_le`.
3. **Continuous sup-moment and $L^p$ (`2 ≤ p`) regularity of `truncSol` and `sol`**: proves
   `hasContinuousSupMoment_truncSol`, the uniform $O((s - u)^2)$ fourth-moment increment bound
   `integral_pow_four_truncSol_sub_le`, and the arbitrary-exponent `2 ≤ p` generalizations
   `integral_rpow_truncSol_sub_le` and `integral_rpow_sol_sub_le`.

## Main declarations

* `Papers.arxiv_2303_13171.sq_intervalIntegral_le`,
  `Papers.arxiv_2303_13171.DriftHypotheses.abs_sub_deriv_mul_le_sq`: interval Cauchy–Schwarz and
  $C^{1,1}$ drift Taylor remainder bounds.
* `Papers.arxiv_2303_13171.memLp_four_wienerInt_sub`,
  `Papers.arxiv_2303_13171.integral_pow_four_wienerInt_sub_le`: fourth-moment increment bounds
  for `wienerInt`.
* `Papers.arxiv_2303_13171.hasContinuousSupMoment_truncSol`,
  `Papers.arxiv_2303_13171.integral_pow_four_truncSol_sub_le`,
  `Papers.arxiv_2303_13171.integral_rpow_truncSol_sub_le`,
  `Papers.arxiv_2303_13171.integral_rpow_sol_sub_le`: continuous $L^2$ sup-moment and
  uniform $L^p$ (`p = 4` and arbitrary `2 ≤ p`) increment bounds for `truncSol` and `sol`.

## Source correspondence

* `main.tex` (`arXiv:2303.13171v1`, submitted 2023-03-23):
  * Appendix proof of Proposition 2 and Lemma 1 (`[PPMSLS]`):
    `DriftHypotheses.abs_sub_deriv_mul_le_sq`, `integral_pow_four_wienerInt_sub_le`,
    `integral_pow_four_truncSol_sub_le`, `integral_rpow_truncSol_sub_le`,
    `integral_rpow_sol_sub_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2303_13171

/-! ### Section 1: Elementary convexity, interval-Jensen, and Taylor helpers -/

section AnalyticHelpers

/-- Separability of `SeqL2` (`ℓ²(ℝ)`), constructed from finite rational combinations of
`seqBasis`. -/
noncomputable scoped instance instSeparableSpaceSeqL2' :
    TopologicalSpace.SeparableSpace SeqL2 := by
  refine ⟨Set.range (fun p : Σ M : ℕ, (Fin M → ℚ) ↦
    ∑ i : Fin p.1, (p.2 i : ℝ) • seqBasis i.1), Set.countable_range _, ?_⟩
  rw [Metric.dense_iff]
  intro v ε hε
  obtain ⟨N, hN⟩ := tendsto_atTop_nhds.mp (seqBasis.hasSum_repr v).tendsto_sum_nat
    (Metric.ball v (ε / 2)) (Metric.mem_ball_self (half_pos hε)) Metric.isOpen_ball
  let M : ℕ := max N 1
  have hM : N ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hball1 : dist (∑ i ∈ Finset.range M, seqBasis.repr v i • seqBasis i) v < ε / 2 :=
    Metric.mem_ball.mp (hN M hM)
  have hex : ∀ i : Fin M, ∃ q : ℚ, |seqBasis.repr v i.1 - (q : ℝ)| < ε / (2 * (M : ℝ)) := by
    intro i
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (sub_lt_self (seqBasis.repr v i.1) (show 0 < ε / (2 * (M : ℝ)) by positivity))
    refine ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hex
  refine ⟨∑ i : Fin M, (q i : ℝ) • seqBasis i.1, ?_, ⟨⟨M, q⟩, rfl⟩⟩
  rw [Metric.mem_ball]
  have hsum_eq : ∑ i ∈ Finset.range M, seqBasis.repr v i • seqBasis i =
      ∑ i : Fin M, seqBasis.repr v i.1 • seqBasis i.1 := by
    rw [← Fin.sum_univ_eq_sum_range]
  have hdiff : dist (∑ i : Fin M, (q i : ℝ) • seqBasis i.1)
      (∑ i ∈ Finset.range M, seqBasis.repr v i • seqBasis i) < ε / 2 := by
    rw [hsum_eq, dist_eq_norm, ← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin M, ((q i : ℝ) • seqBasis i.1 - seqBasis.repr v i.1 • seqBasis i.1)‖
        ≤ ∑ i : Fin M, ‖(q i : ℝ) • seqBasis i.1 - seqBasis.repr v i.1 • seqBasis i.1‖ :=
          norm_sum_le _ _
      _ = ∑ i : Fin M, |seqBasis.repr v i.1 - (q i : ℝ)| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm,
            seqBasis.orthonormal.1 i.1, mul_one]
      _ < ∑ _ : Fin M, (ε / (2 * (M : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ ↦ hq i
      _ = (M : ℝ) * (ε / (2 * (M : ℝ))) := by simp
      _ = ε / 2 := by field_simp
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- Pointwise bound `|f s.toNNReal| ≤ sSup ((fun u : ℝ≥0 ↦ |f u|) '' Iic ⟨T, hT⟩)` for continuous
paths on `[0, T]`. -/
theorem sSup_abs_Iic_le {T : ℝ} (hT : 0 ≤ T) {f : ℝ≥0 → ℝ}
    (hf : ContinuousOn (fun s : ℝ ↦ f s.toNNReal) (Icc 0 T)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    |f s.toNNReal| ≤ sSup ((fun u : ℝ≥0 ↦ |f u|) '' Iic ⟨T, hT⟩) := by
  have hcont : ContinuousOn f (Iic ⟨T, hT⟩) := by
    have hcomp : f = (fun r : ℝ ↦ f r.toNNReal) ∘ ((↑) : ℝ≥0 → ℝ) := by
      ext u; simp
    rw [hcomp]
    exact hf.comp continuous_subtype_val.continuousOn fun u hu ↦
      ⟨NNReal.coe_nonneg u, NNReal.coe_le_coe.mpr hu⟩
  exact abs_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2) hcont

/-- Nonnegativity of `sSup ((fun t : ℝ≥0 ↦ |g (t : ℝ)|) '' Iic ⟨T, hT⟩)` for continuous paths on
`[0, T]`. -/
theorem zero_le_sSup_abs_Iic {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) :
    0 ≤ sSup ((fun t : ℝ≥0 ↦ |g (t : ℝ)|) '' Iic ⟨T, hT⟩) := by
  have hcont : ContinuousOn (fun t : ℝ≥0 ↦ g (t : ℝ)) (Iic ⟨T, hT⟩) :=
    hg.comp continuous_subtype_val.continuousOn fun u hu ↦
      ⟨NNReal.coe_nonneg u, NNReal.coe_le_coe.mpr hu⟩
  exact (abs_nonneg _).trans (abs_le_sSup_image_Iic (t := 0) (NNReal.coe_nonneg _) hcont)

private lemma add_pow_four_le (x y : ℝ) : (x + y) ^ 4 ≤ 8 * x ^ 4 + 8 * y ^ 4 := by
  have h1 : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have h2 : (x + y) ^ 4 ≤ (2 * x ^ 2 + 2 * y ^ 2) ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg (x + y)) h1 2
    linarith [show ((x + y) ^ 2) ^ 2 = (x + y) ^ 4 by ring]
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]

/-- Interval Cauchy–Schwarz inequality `(∫_u^v f)^2 ≤ (v - u) ∫_u^v f^2` for continuous `f`. -/
theorem sq_intervalIntegral_le {u v : ℝ} (huv : u ≤ v) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc u v)) :
    (∫ s in u..v, f s) ^ 2 ≤ (v - u) * ∫ s in u..v, (f s) ^ 2 := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hpos : 0 < v - u := sub_pos.mpr hlt
    let c : ℝ := (∫ s in u..v, f s) / (v - u)
    have hf_int : IntervalIntegrable f volume u v := hf.intervalIntegrable_of_Icc huv
    have hf2_int : IntervalIntegrable (fun s ↦ (f s) ^ 2) volume u v :=
      (hf.pow 2).intervalIntegrable_of_Icc huv
    have hnn : 0 ≤ ∫ s in u..v, (f s - c) ^ 2 :=
      intervalIntegral.integral_nonneg huv fun s _ ↦ sq_nonneg _
    have hexp : (fun s ↦ (f s - c) ^ 2) =
        fun s ↦ (f s) ^ 2 - 2 * c * f s + c ^ 2 := by ext s; ring
    have hi1 : IntervalIntegrable (fun s ↦ (f s) ^ 2 - 2 * c * f s) volume u v :=
      hf2_int.sub (hf_int.const_mul (2 * c))
    rw [hexp, intervalIntegral.integral_add hi1 intervalIntegrable_const,
      intervalIntegral.integral_sub hf2_int (hf_int.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
    have hmul := mul_le_mul_of_nonneg_left hnn hpos.le
    have hne : v - u ≠ 0 := hpos.ne'
    have hsimp : (v - u) * ((∫ s in u..v, f s ^ 2) - 2 * c * (∫ s in u..v, f s) +
        (v - u) * c ^ 2) = (v - u) * (∫ s in u..v, f s ^ 2) - (∫ s in u..v, f s) ^ 2 := by
      dsimp only [c]; field_simp [hne]; ring
    linarith

private lemma pow_four_intervalIntegral_le {u v : ℝ} (huv : u ≤ v) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc u v)) :
    (∫ s in u..v, f s) ^ 4 ≤ (v - u) ^ 3 * ∫ s in u..v, (f s) ^ 4 := by
  have h1 := sq_intervalIntegral_le huv hf
  have h2 := sq_intervalIntegral_le huv (f := fun s ↦ (f s) ^ 2) (hf.pow 2)
  have hsq1 : ((∫ s in u..v, f s) ^ 2) ^ 2 ≤ ((v - u) * ∫ s in u..v, (f s) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  have hvu : 0 ≤ (v - u) ^ 2 := sq_nonneg _
  have hpow4 : (fun s ↦ ((f s) ^ 2) ^ 2) = fun s ↦ (f s) ^ 4 := by ext s; ring
  rw [hpow4] at h2
  calc (∫ s in u..v, f s) ^ 4
      = ((∫ s in u..v, f s) ^ 2) ^ 2 := by ring
    _ ≤ ((v - u) * ∫ s in u..v, (f s) ^ 2) ^ 2 := hsq1
    _ = (v - u) ^ 2 * (∫ s in u..v, (f s) ^ 2) ^ 2 := by ring
    _ ≤ (v - u) ^ 2 * ((v - u) * ∫ s in u..v, (f s) ^ 4) := mul_le_mul_of_nonneg_left h2 hvu
    _ = (v - u) ^ 3 * ∫ s in u..v, (f s) ^ 4 := by ring

/-- First-order $C^{1,1}$ Taylor remainder bound
`|a(t, y) - a(t, x) - ∂_x a(t, x)(y - x)| ≤ C₁(y - x)^2` under `(A4)`. -/
theorem DriftHypotheses.abs_sub_deriv_mul_le_sq {T C₁ : ℝ} {a : ℝ → ℝ → ℝ}
    (ha : DriftHypotheses T C₁ a) {t : ℝ} (ht : t ∈ Icc 0 T) (x y : ℝ) :
    |a t y - a t x - deriv (a t) x * (y - x)| ≤ C₁ * (y - x) ^ 2 := by
  let h : ℝ → ℝ := fun z ↦ a t z - deriv (a t) x * (z - x)
  have hdiff (z : ℝ) : HasDerivAt h (deriv (a t) z - deriv (a t) x) z := by
    have hd1 : HasDerivAt (a t) (deriv (a t) z) z :=
      ((ha.contDiff_x t ht).differentiable (by decide) z).hasDerivAt
    have hd2 : HasDerivAt (fun w ↦ deriv (a t) x * (w - x)) (deriv (a t) x) z := by
      simpa using ((hasDerivAt_id z).sub_const x).const_mul (deriv (a t) x)
    exact hd1.sub hd2
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (s := uIcc x y) (C := C₁ * |y - x|)
    (fun z _ ↦ (hdiff z).differentiableAt)
    (fun z hz ↦ by
      rw [(hdiff z).deriv, Real.norm_eq_abs]
      have hzx : |z - x| ≤ |y - x| := by
        rcases le_total x y with hxy | hyx
        · rw [uIcc_of_le hxy] at hz
          rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr hxy)]
          linarith [hz.2]
        · rw [uIcc_of_ge hyx] at hz
          rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (sub_nonpos.mpr hyx)]
          linarith [hz.1]
      exact (ha.a4 t ht z x).trans (mul_le_mul_of_nonneg_left hzx ha.pos_C₁.le))
    (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  have hsub : h y - h x = a t y - a t x - deriv (a t) x * (y - x) := by dsimp only [h]; ring
  rw [hsub, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc |a t y - a t x - deriv (a t) x * (y - x)|
      ≤ C₁ * |y - x| * |y - x| := hmvt
    _ = C₁ * |y - x| ^ 2 := by ring
    _ = C₁ * (y - x) ^ 2 := by rw [sq_abs]

end AnalyticHelpers

/-! ### Section 2: Centered Gaussian fourth-moment bound for `wienerInt` increments -/

section GaussianFourthMoment

private lemma hasLaw_zero_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] :
    HasLaw (fun _ : Ω ↦ (0 : ℝ)) (gaussianReal 0 0) P := by
  refine ⟨aemeasurable_const, ?_⟩
  rw [gaussianReal_zero_var, Measure.map_const, measure_univ, one_smul]

private lemma hasLaw_gaussianReal_finset_sum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0}
    (s : Finset ℕ) (hmeas : ∀ m, Measurable (f m)) (hind : iIndepFun f P)
    (hlaw : ∀ m ∈ s, HasLaw (f m) (gaussianReal 0 (v m)) P) :
    HasLaw (fun ω ↦ ∑ m ∈ s, f m ω) (gaussianReal 0 (∑ m ∈ s, v m)) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasLaw_zero_gaussianReal P
  | insert a s ha ih =>
    have hdisj : Disjoint ({a} : Finset ℕ) s := Finset.disjoint_singleton_left.mpr ha
    have hind_fs := hind.indepFun_finset ({a} : Finset ℕ) s hdisj hmeas
    let φ₁ : (({a} : Finset ℕ) → ℝ) → ℝ := fun g ↦ g ⟨a, Finset.mem_singleton_self a⟩
    let φ₂ : (s → ℝ) → ℝ := fun g ↦ ∑ x : s, g x
    have hφ₁ : Measurable φ₁ := measurable_pi_apply _
    have hφ₂ : Measurable φ₂ := Finset.measurable_sum _ fun x _ ↦ measurable_pi_apply x
    have hind_ab : IndepFun (f a) (fun ω ↦ ∑ m ∈ s, f m ω) P := by
      have hc := hind_fs.comp hφ₁ hφ₂
      have heq₂ : (φ₂ ∘ fun ω (x : s) ↦ f x.1 ω) = fun ω ↦ ∑ m ∈ s, f m ω := by
        ext ω
        dsimp only [Function.comp_apply, φ₂]
        exact Finset.sum_coe_sort s (fun m ↦ f m ω)
      rwa [heq₂] at hc
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_ab
      (hlaw a (Finset.mem_insert_self a s))
      (ih fun m hm ↦ hlaw m (Finset.mem_insert_of_mem hm))
    rw [zero_add] at hmap
    have hsum : HasLaw (f a + fun ω ↦ ∑ m ∈ s, f m ω)
        (gaussianReal 0 (v a + ∑ m ∈ s, v m)) P :=
      ⟨(hlaw a (Finset.mem_insert_self a s)).aemeasurable.add
        (ih fun m hm ↦ hlaw m (Finset.mem_insert_of_mem hm)).aemeasurable, hmap⟩
    have hfn : (fun ω ↦ ∑ m ∈ insert a s, f m ω) =
        f a + fun ω ↦ ∑ m ∈ s, f m ω := by
      ext ω; simp [Finset.sum_insert ha]
    rwa [hfn, Finset.sum_insert ha]

private lemma hasLaw_elem_sub_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) (c : ℕ → ℕ → ℝ) (M n : ℕ)
    {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Iic n)) {u s : ℝ≥0} (_hus : u ≤ s) :
    ∃ V : ℝ≥0, HasLaw
      (fun ω ↦ ∑ i ∈ Finset.range n, ∑ m ∈ Finset.range M,
        c i m * (W m (max u (min (τ (i + 1)) s)) ω - W m (max u (min (τ i) s)) ω))
      (gaussianReal 0 V) P := by
  have := hW.isProbabilityMeasure
  let a : ℕ → ℝ≥0 := fun i ↦ max u (min (τ i) s)
  let b : ℕ → ℝ≥0 := fun i ↦ max u (min (τ (i + 1)) s)
  have hab (i : ℕ) (hi : i < n) : a i ≤ b i :=
    max_le_max_left u (min_le_min_right s
      (hτ (mem_Iic.mpr hi.le) (mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.le_succ i)))
  have hba (i k : ℕ) (hik : i < k) (hk : k ≤ n) : b i ≤ a k :=
    max_le_max_left u (min_le_min_right s
      (hτ (mem_Iic.mpr ((Nat.succ_le_of_lt hik).trans hk)) (mem_Iic.mpr hk)
        (Nat.succ_le_of_lt hik)))
  let Z : ℕ → Ω → ℝ := fun i ω ↦ ∑ m ∈ Finset.range M, c i m * (W m (b i) ω - W m (a i) ω)
  have hZ_law (i : ℕ) (hi : i < n) : ∃ v : ℝ≥0, HasLaw (Z i) (gaussianReal 0 v) P := by
    let v_m : ℕ → ℝ≥0 := fun m ↦ ⟨(c i m) ^ 2, sq_nonneg _⟩ * (b i - a i)
    refine ⟨∑ m ∈ Finset.range M, v_m m, ?_⟩
    let fm : ℕ → Ω → ℝ := fun m ω ↦ c i m * (W m (b i) ω - W m (a i) ω)
    have hfm_meas (m : ℕ) : Measurable (fm m) :=
      measurable_const.mul
        (((hW.isCylindricalPreBrownian.adapted m (b i)).mono (ℱ.le _) le_rfl).sub
          ((hW.isCylindricalPreBrownian.adapted m (a i)).mono (ℱ.le _) le_rfl))
    have hfm_ind : iIndepFun fm P :=
      hW.iIndepFun.comp
        (fun m (g : ℝ≥0 → ℝ) ↦ c i m * (g (b i) - g (a i)))
        (fun m ↦ measurable_const.mul ((measurable_pi_apply (b i)).sub (measurable_pi_apply (a i))))
    have hfm_law (m : ℕ) (_ : m ∈ Finset.range M) : HasLaw (fm m) (gaussianReal 0 (v_m m)) P := by
      have hw := (hW.isBrownianReal m).toIsPreBrownianReal.hasLaw_sub_of_le (hab i hi)
      dsimp only [fm, v_m]
      convert gaussianReal_const_mul hw (c i m) using 2
      · rw [mul_zero]
      · rfl
    exact hasLaw_gaussianReal_finset_sum (Finset.range M) hfm_meas hfm_ind hfm_law
  suffices hrec : ∀ k ≤ n,
      StronglyMeasurable[ℱ (a k)] (fun ω ↦ ∑ i ∈ Finset.range k, Z i ω) ∧
      ∃ V : ℝ≥0, HasLaw (fun ω ↦ ∑ i ∈ Finset.range k, Z i ω) (gaussianReal 0 V) P from
    (hrec n le_rfl).2
  intro k hk
  induction k with
  | zero =>
    refine ⟨by simp [stronglyMeasurable_const], 0, ?_⟩
    simpa using hasLaw_zero_gaussianReal P
  | succ k ih =>
    obtain ⟨hS_sm, V_k, hS_law⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨v_k, hv_k⟩ := hZ_law k (Nat.lt_of_succ_le hk)
    let S_k : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range k, Z i ω
    have hZ_sm_b : StronglyMeasurable[ℱ (b k)] (Z k) := by
      refine Finset.stronglyMeasurable_fun_sum (Finset.range M) fun m _ ↦ ?_
      refine StronglyMeasurable.const_mul ?_ (c k m)
      exact ((hW.isCylindricalPreBrownian.stronglyAdapted m (b k)).sub
        ((hW.isCylindricalPreBrownian.stronglyAdapted m (a k)).mono (ℱ.mono (hab k
          (Nat.lt_of_succ_le hk)))))
    have hbk_le : b k ≤ a (k + 1) := hba k (k + 1) (Nat.lt_succ_self k) hk
    have hak_le : a k ≤ a (k + 1) := (hab k (Nat.lt_of_succ_le hk)).trans hbk_le
    have hsum_fn : (fun ω ↦ ∑ i ∈ Finset.range (k + 1), Z i ω) = S_k + Z k := by
      ext ω; simp [S_k, Finset.sum_range_succ]
    refine ⟨?_, V_k + v_k, ?_⟩
    · rw [hsum_fn]
      exact (hS_sm.mono (ℱ.mono hak_le)).add (hZ_sm_b.mono (ℱ.mono hbk_le))
    · have hind_SZ : IndepFun S_k (Z k) P := by
        have hind_pi :=
          (hW.isCylindricalPreBrownian.indep_pi_sub (hab k (Nat.lt_of_succ_le hk))).symm
        let φ : (ℕ → ℝ) → ℝ := fun g ↦ ∑ m ∈ Finset.range M, c k m * g m
        have hφ : Measurable φ :=
          Finset.measurable_sum _ fun m _ ↦ measurable_const.mul (measurable_pi_apply m)
        have hZ_comp : Z k = φ ∘ fun ω m ↦ W m (b k) ω - W m (a k) ω := rfl
        rw [IndepFun_iff_Indep]
        refine indep_of_indep_of_le_left
          (indep_of_indep_of_le_right hind_pi ?_) hS_sm.measurable.comap_le
        rw [hZ_comp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hφ.comap_le
      have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_SZ hS_law hv_k
      rw [zero_add] at hmap
      have hadd : HasLaw (S_k + Z k) (gaussianReal 0 (V_k + v_k)) P :=
        ⟨hS_law.aemeasurable.add hv_k.aemeasurable, hmap⟩
      rwa [hsum_fn]

private lemma integral_pow_four_eq_three_sq_of_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G : Ω → ℝ} {V : ℝ≥0} (hG : HasLaw G (gaussianReal 0 V) P) :
    ∫ ω, (G ω) ^ 4 ∂P = 3 * (∫ ω, (G ω) ^ 2 ∂P) ^ 2 := by
  have h2 : ∫ ω, (G ω) ^ 2 ∂P = (V : ℝ) := by
    have hc := hG.integral_comp (f := fun x : ℝ ↦ x ^ 2)
      ((continuous_pow 2).measurable.aestronglyMeasurable)
    dsimp only [Function.comp_def] at hc
    rw [hc, integral_sq_gaussianReal]
    ring
  have h4 : ∫ ω, (G ω) ^ 4 ∂P = 3 * (V : ℝ) ^ 2 := by
    have hc := hG.integral_comp (f := fun x : ℝ ↦ (x - 0) ^ 4)
      (((continuous_id.sub continuous_const).pow 4).measurable.aestronglyMeasurable)
    dsimp only [Function.comp_def] at hc
    simpa [sub_zero] using hc.trans (integral_sub_pow_four_gaussianReal 0 V)
  rw [h4, h2]

/-- Fourth-moment `L^4(P)` membership for increments of `wienerInt` on `[0, T]`. -/
theorem memLp_four_wienerInt_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) (M : ℕ) {u s : ℝ} (hu : 0 ≤ u) (hus : u ≤ s)
    (hs : s ≤ T) :
    MemLp (fun ω ↦ wienerInt ℱ W P T σ M s.toNNReal ω -
      wienerInt ℱ W P T σ M u.toNNReal ω) 4 P ∧
      ∫ ω, |wienerInt ℱ W P T σ M s.toNNReal ω -
        wienerInt ℱ W P T σ M u.toNNReal ω| ^ 4 ∂P ≤
        3 * ((C₂ * (1 + T)) ^ 2 * (s - u)) ^ 2 := by
  have := hW.isProbabilityMeasure
  have hI := isCylindricalHSWienerIntegral_wienerInt hW hσ M
  let u₀ : ℝ≥0 := u.toNNReal
  let s₀ : ℝ≥0 := s.toNNReal
  let T₀ : ℝ≥0 := ⟨T, hσ.pos_T.le⟩
  have hu₀s₀ : u₀ ≤ s₀ := Real.toNNReal_le_toNNReal hus
  have hs₀T : s₀ ≤ T₀ := Real.toNNReal_le_iff_le_coe.mpr hs
  have hu₀T : u₀ ≤ T₀ := hu₀s₀.trans hs₀T
  let ΔI : Ω → ℝ := fun ω ↦ wienerInt ℱ W P T σ M s₀ ω - wienerInt ℱ W P T σ M u₀ ω
  have hΔI_mem2 : MemLp ΔI 2 P :=
    (hI.hasContinuousSupMoment.memLp_eval hs₀T).sub (hI.hasContinuousSupMoment.memLp_eval hu₀T)
  let nSeq : ℕ → ℕ := fun N ↦ N + 1
  let FSeq : ℕ → Finset ℕ := fun _ ↦ Finset.range M
  let τSeq : ℕ → ℕ → ℝ≥0 := fun N i ↦ ((i : ℝ) * T / (N + 1 : ℝ)).toNNReal
  let ΨSeq : ℕ → ℕ → Ω → (SeqL2 →L[ℝ] ℝ) := fun N i ω ↦ diffOp M σ (τSeq N i) ω
  have hτ_mono (N : ℕ) : MonotoneOn (τSeq N) (Iic (nSeq N)) := fun i _ j _ hij ↦ by
    apply Real.toNNReal_le_toNNReal
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hσ.pos_T.le) (by positivity)
  have hΨ_const (N i k : ℕ) :
      (fun ω : Ω ↦ ΨSeq N i ω (seqBasis k)) = fun _ ↦ (projL2 M (σ (τSeq N i : ℝ)) : SeqL2) k := by
    ext ω; dsimp only [ΨSeq]; rw [diffOp_apply_seqBasis, projL2_apply]
  have hΨ_sm (N : ℕ) (i : ℕ) (_ : i < nSeq N) (k : ℕ) (_ : k ∈ FSeq N) :
      StronglyMeasurable[ℱ (τSeq N i)] (fun ω ↦ ΨSeq N i ω (seqBasis k)) := by
    rw [hΨ_const]; exact stronglyMeasurable_const
  have hΨ_mem (N : ℕ) (i : ℕ) (_ : i < nSeq N) (k : ℕ) (_ : k ∈ FSeq N) :
      MemLp (fun ω ↦ ΨSeq N i ω (seqBasis k)) 2 P := by
    rw [hΨ_const]; exact memLp_const _
  have hstep_eq (N : ℕ) (r : ℝ) (hr : r ∈ Ioc 0 T) (ω : Ω) :
      ∃ i < N + 1, r ∈ Ioc (τSeq N i : ℝ) (τSeq N (i + 1) : ℝ) ∧
        hsStepApprox seqBasis (Finset.range M) (τSeq N) (ΨSeq N) (N + 1) r ω =
          diffOp M σ (τSeq N i) ω := by
    have hNpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    let q : ℝ := r * (N + 1 : ℝ) / T
    have hq_pos : 0 < q := div_pos (mul_pos hr.1 hNpos) hσ.pos_T
    have hq_le : q ≤ (N + 1 : ℝ) := by
      dsimp only [q]
      rw [div_le_iff₀ hσ.pos_T, mul_comm (N + 1 : ℝ) T]
      exact mul_le_mul_of_nonneg_right hr.2 hNpos.le
    let i₀ : ℕ := min N (Nat.ceil q - 1)
    have hi₀_lt : i₀ < N + 1 := Nat.lt_succ_of_le (min_le_left _ _)
    have hceil_pos : 1 ≤ Nat.ceil q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq_pos).ne'
    have hceil_le : Nat.ceil q ≤ N + 1 := Nat.ceil_le.mpr (by exact_mod_cast hq_le)
    have hi₀_eq : i₀ = Nat.ceil q - 1 := min_eq_right (by omega)
    have hτ_coe (j : ℕ) : (τSeq N j : ℝ) = (j : ℝ) * T / (N + 1 : ℝ) :=
      Real.coe_toNNReal _ (by positivity [hσ.pos_T.le])
    have hr_mem : r ∈ Ioc (τSeq N i₀ : ℝ) (τSeq N (i₀ + 1) : ℝ) := by
      rw [mem_Ioc, hτ_coe, hτ_coe]
      have h1 : (i₀ : ℝ) < q := by
        have hlt : ((Nat.ceil q - 1 : ℕ) : ℝ) < q := by
          have := Nat.ceil_lt_add_one hq_pos.le
          have hcast : ((Nat.ceil q - 1 : ℕ) : ℝ) = (Nat.ceil q : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) hceil_pos
          linarith
        rwa [hi₀_eq]
      have h2 : q ≤ ((i₀ + 1 : ℕ) : ℝ) := by
        have hsucc : i₀ + 1 = Nat.ceil q := by omega
        rw [hsucc]; exact Nat.le_ceil q
      constructor
      · have hm := mul_lt_mul_of_pos_right h1 hσ.pos_T
        have hdiv := (div_lt_div_iff_of_pos_right hNpos).mpr hm
        have hqT : q * T / (N + 1 : ℝ) = r := by
          dsimp only [q]; field_simp [hσ.pos_T.ne', hNpos.ne']
        linarith
      · have hm := mul_le_mul_of_nonneg_right h2 hσ.pos_T.le
        have hdiv := div_le_div_of_nonneg_right hm hNpos.le
        have hqT : q * T / (N + 1 : ℝ) = r := by
          dsimp only [q]; field_simp [hσ.pos_T.ne', hNpos.ne']
        linarith
    refine ⟨i₀, hi₀_lt, hr_mem, ?_⟩
    rw [hsStepApprox_def, Finset.sum_eq_single i₀]
    · rw [Set.indicator_of_mem hr_mem]
      refine clm_eq_of_hilbertBasis seqBasis fun k ↦ ?_
      rw [finiteRank_apply_hilbertBasis]
      by_cases hk : k ∈ Finset.range M
      · simp [hk, ΨSeq]
      · have hk' : ¬ k < M := mt Finset.mem_range.mpr hk
        rw [ite_eq_right hk, diffOp_apply_seqBasis, ite_eq_right hk']
    · intro j hj hne
      have hj_lt : j < N + 1 := Finset.mem_range.mp hj
      have hnot : r ∉ Ioc (τSeq N j : ℝ) (τSeq N (j + 1) : ℝ) := by
        intro hrj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle := hτ_mono N (mem_Iic.mpr (Nat.succ_le_of_lt hj_lt))
            (mem_Iic.mpr hi₀_lt.le) (Nat.succ_le_of_lt hlt)
          exact hr_mem.1.not_ge (hrj.2.trans (NNReal.coe_le_coe.mpr hle))
        · have hle := hτ_mono N (mem_Iic.mpr (Nat.succ_le_of_lt hi₀_lt))
            (mem_Iic.mpr hj_lt.le) (Nat.succ_le_of_lt hgt)
          exact hrj.1.not_ge (hr_mem.2.trans (NNReal.coe_le_coe.mpr hle))
      exact Set.indicator_of_notMem hnot _
    · intro hnot; exact absurd (Finset.mem_range.mpr hi₀_lt) hnot
  have hlim_T : Tendsto (fun N ↦ ∫ ω, (∫ r in Icc (0 : ℝ) T₀,
      (diffOp M σ r.toNNReal ω -
        hsStepApprox seqBasis (FSeq N) (τSeq N) (ΨSeq N) (nSeq N) r ω).hilbertSchmidtNorm ^ 2)
        ∂P) atTop (𝓝 0) := by
    have hzero : Tendsto (fun N : ℕ ↦ (C₂ * (T / (N + 1 : ℝ))) ^ 2 * T) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun N : ℕ ↦ T / (N + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using ((hdiv.const_mul C₂).pow 2).mul_const T
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) (fun N ↦ ?_) hzero
    obtain ⟨hd_ae, hd_int⟩ := integrable_hs_sub_step_norm_sq seqBasis T₀
      hI.isStronglyProgressiveOn (fun q hq ω ↦ hI.isHilbertSchmidt hq ω)
      hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
      (hτ_mono N) (hΨ_sm N) (hΨ_mem N)
    refine (integral_mono_ae hd_int
      (integrable_const ((C₂ * (T / (N + 1 : ℝ))) ^ 2 * T)) ?_).trans_eq (by simp)
    filter_upwards [hd_ae] with ω hω
    change IntegrableOn _ (Icc (0 : ℝ) T) at hω
    have hIoc_eq : ∫ r in Icc (0 : ℝ) T₀,
        (diffOp M σ r.toNNReal ω -
          hsStepApprox seqBasis (FSeq N) (τSeq N) (ΨSeq N) (nSeq N) r ω).hilbertSchmidtNorm ^ 2 =
        ∫ r in Ioc (0 : ℝ) T,
          (diffOp M σ r.toNNReal ω -
            hsStepApprox seqBasis (FSeq N) (τSeq N) (ΨSeq N) (nSeq N) r ω).hilbertSchmidtNorm
              ^ 2 := by
      change ∫ r in Icc (0 : ℝ) T, _ = _
      exact integral_Icc_eq_integral_Ioc
    rw [hIoc_eq]
    refine (setIntegral_mono_on (hω.mono_set Ioc_subset_Icc_self)
      (integrableOn_const (C := (C₂ * (T / (N + 1 : ℝ))) ^ 2) (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun r hr ↦ ?_).trans_eq ?_
    · obtain ⟨i₀, hi₀_lt, hr_i₀, hS_eq⟩ := hstep_eq N r hr ω
      rw [hS_eq]
      have hτ_mem : (τSeq N i₀ : ℝ) ∈ Icc 0 T := by
        rw [Real.coe_toNNReal _ (by positivity [hσ.pos_T.le])]
        refine ⟨by positivity [hσ.pos_T.le], ?_⟩
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < N + 1)]
        have hi₀_le : (i₀ : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast hi₀_lt.le
        linarith [mul_le_mul_of_nonneg_right hi₀_le hσ.pos_T.le]
      have hhs_sub : (diffOp M σ r.toNNReal ω - diffOp M σ (τSeq N i₀) ω).hilbertSchmidtNorm ≤
          C₂ * (T / (N + 1 : ℝ)) := by
        have hdiff_eq : (diffOp M σ r.toNNReal ω - diffOp M σ (τSeq N i₀) ω).hilbertSchmidtNorm =
            ‖projL2 M (σ r) - projL2 M (σ (τSeq N i₀ : ℝ))‖ := by
          have heq_op : diffOp M σ r.toNNReal ω - diffOp M σ (τSeq N i₀) ω =
              innerSL ℝ (projL2 M (σ r) - projL2 M (σ (τSeq N i₀ : ℝ))) := by
            ext v
            simp [Real.coe_toNNReal r hr.1.le]
          rw [heq_op, hilbertSchmidtNorm_innerSL]
        rw [hdiff_eq]
        have hr_le : r - (τSeq N i₀ : ℝ) ≤ T / (N + 1 : ℝ) := by
          have h1 := hr_i₀.2
          rw [Real.coe_toNNReal _ (by positivity [hσ.pos_T.le])] at h1
          rw [Real.coe_toNNReal _ (by positivity [hσ.pos_T.le])]
          push_cast at h1
          have hsplit : ((i₀ : ℝ) + 1) * T / (N + 1 : ℝ) - (i₀ : ℝ) * T / (N + 1 : ℝ) =
              T / (N + 1 : ℝ) := by ring
          linarith
        calc ‖projL2 M (σ r) - projL2 M (σ (τSeq N i₀ : ℝ))‖
            ≤ ‖σ r - σ (τSeq N i₀ : ℝ)‖ := norm_projL2_sub_projL2_le M _ _
          _ ≤ C₂ * |r - (τSeq N i₀ : ℝ)| := hσ.s2 r ⟨hr.1.le, hr.2⟩ _ hτ_mem
          _ = C₂ * (r - (τSeq N i₀ : ℝ)) := by rw [abs_of_nonneg (sub_nonneg.mpr hr_i₀.1.le)]
          _ ≤ C₂ * (T / (N + 1 : ℝ)) := mul_le_mul_of_nonneg_left hr_le hσ.pos_C₂.le
      exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hhs_sub 2
    · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hσ.pos_T.le, sub_zero,
        mul_comm]
  have hlim_q {q : ℝ≥0} (hq : q ≤ T₀) :
      Tendsto (fun N ↦ ∫ ω,
        ‖cylindricalElemIntegral seqBasis W (fun i ↦ min (τSeq N i) q) (ΨSeq N) (FSeq N) (nSeq N)
          ω - wienerInt ℱ W P T σ M q ω‖ ^ 2 ∂P) atTop (𝓝 0) :=
    hI.tendsto_elemIntegral hq hτ_mono hΨ_sm hΨ_mem
      (squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
          setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
        (fun N ↦ integral_hs_diff_Icc_le seqBasis T₀ hI.isStronglyProgressiveOn
          (fun v hv ω ↦ hI.isHilbertSchmidt hv ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
          hI.integrable_integral_hilbertSchmidtNorm_sq (hτ_mono N) (hΨ_sm N) (hΨ_mem N) hq)
        hlim_T)
  let G : ℕ → Ω → ℝ := fun N ω ↦
    cylindricalElemIntegral seqBasis W (fun i ↦ min (τSeq N i) s₀) (ΨSeq N) (FSeq N) (nSeq N) ω -
    cylindricalElemIntegral seqBasis W (fun i ↦ min (τSeq N i) u₀) (ΨSeq N) (FSeq N) (nSeq N) ω
  have hG_mem2 (N : ℕ) : MemLp (G N) 2 P :=
    (memLp_cylindricalElemIntegral_min hW.isCylindricalPreBrownian seqBasis (hτ_mono N)
      (hΨ_sm N) (hΨ_mem N) s₀).sub
    (memLp_cylindricalElemIntegral_min hW.isCylindricalPreBrownian seqBasis (hτ_mono N)
      (hΨ_sm N) (hΨ_mem N) u₀)
  have hG_L2 : Tendsto (fun N ↦ ∫ ω, ‖G N ω - ΔI ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have hrhs0 : Tendsto (fun N ↦
        2 * ∫ ω, ‖cylindricalElemIntegral seqBasis W (fun i ↦ min (τSeq N i) s₀) (ΨSeq N)
          (FSeq N) (nSeq N) ω - wienerInt ℱ W P T σ M s₀ ω‖ ^ 2 ∂P +
        2 * ∫ ω, ‖cylindricalElemIntegral seqBasis W (fun i ↦ min (τSeq N i) u₀) (ΨSeq N)
          (FSeq N) (nSeq N) ω - wienerInt ℱ W P T σ M u₀ ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
      have h := ((hlim_q hs₀T).const_mul 2).add ((hlim_q hu₀T).const_mul 2)
      rwa [mul_zero, add_zero] at h
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ ?_) hrhs0
    let f1 (ω : Ω) : ℝ :=
      ‖cylindricalElemIntegral seqBasis W (fun i ↦ min (τSeq N i) s₀) (ΨSeq N) (FSeq N)
        (nSeq N) ω - wienerInt ℱ W P T σ M s₀ ω‖ ^ 2
    let f2 (ω : Ω) : ℝ :=
      ‖cylindricalElemIntegral seqBasis W (fun i ↦ min (τSeq N i) u₀) (ΨSeq N) (FSeq N)
        (nSeq N) ω - wienerInt ℱ W P T σ M u₀ ω‖ ^ 2
    have hi1 : Integrable f1 P :=
      ((memLp_cylindricalElemIntegral_min hW.isCylindricalPreBrownian seqBasis (hτ_mono N)
        (hΨ_sm N) (hΨ_mem N) s₀).sub (hI.hasContinuousSupMoment.memLp_eval hs₀T)).norm.integrable_sq
    have hi2 : Integrable f2 P :=
      ((memLp_cylindricalElemIntegral_min hW.isCylindricalPreBrownian seqBasis (hτ_mono N)
        (hΨ_sm N) (hΨ_mem N) u₀).sub (hI.hasContinuousSupMoment.memLp_eval hu₀T)).norm.integrable_sq
    have hi0 : Integrable (fun ω ↦ ‖G N ω - ΔI ω‖ ^ 2) P :=
      ((hG_mem2 N).sub hΔI_mem2).norm.integrable_sq
    refine (integral_mono hi0 ((hi1.const_mul 2).add (hi2.const_mul 2)) fun ω ↦ ?_).trans_eq ?_
    · dsimp only [G, ΔI, f1, f2, Pi.add_apply]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
      set a₁ := cylindricalElemIntegral seqBasis W (fun i ↦ min (τSeq N i) s₀) (ΨSeq N) (FSeq N)
        (nSeq N) ω - wienerInt ℱ W P T σ M s₀ ω
      set a₂ := cylindricalElemIntegral seqBasis W (fun i ↦ min (τSeq N i) u₀) (ΨSeq N) (FSeq N)
        (nSeq N) ω - wienerInt ℱ W P T σ M u₀ ω
      nlinarith [sq_nonneg (a₁ + a₂)]
    · dsimp only [Pi.add_apply]
      rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul, integral_const_mul]
  have hG_law (N : ℕ) : ∃ V : ℝ≥0, HasLaw (G N) (gaussianReal 0 V) P := by
    obtain ⟨V, hV⟩ := hasLaw_elem_sub_gaussianReal hW (fun i m ↦ σ (τSeq N i : ℝ) m)
      M (N + 1) (hτ_mono N) hu₀s₀
    refine ⟨V, ?_⟩
    have heq : G N = fun ω ↦ ∑ i ∈ Finset.range (N + 1), ∑ m ∈ Finset.range M,
        σ (τSeq N i : ℝ) m *
          (W m (max u₀ (min (τSeq N (i + 1)) s₀)) ω - W m (max u₀ (min (τSeq N i) s₀)) ω) := by
      ext ω
      simp only [G, cylindricalElemIntegral_apply, ← Finset.sum_sub_distrib, FSeq, nSeq]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun m hm ↦ ?_
      have hi_lt : i < N + 1 := Finset.mem_range.mp hi
      have hm_lt : m < M := Finset.mem_range.mp hm
      have hstep : τSeq N i ≤ τSeq N (i + 1) :=
        hτ_mono N (mem_Iic.mpr hi_lt.le) (mem_Iic.mpr (Nat.succ_le_of_lt hi_lt))
          (Nat.le_succ i)
      have hψ : ΨSeq N i ω (seqBasis m) = σ (τSeq N i : ℝ) m := by
        dsimp only [ΨSeq]; rw [diffOp_apply_seqBasis, ite_eq_left hm_lt]
      rw [hψ, smul_eq_mul, smul_eq_mul, ← sub_mul, mul_comm _ (σ (τSeq N i : ℝ) m),
        sub_min_eq_sub_max_min (f := fun q ↦ W m q ω) hstep hu₀s₀]
    rwa [heq]
  have hG_pow4 (N : ℕ) : ∫ ω, (G N ω) ^ 4 ∂P = 3 * (∫ ω, (G N ω) ^ 2 ∂P) ^ 2 := by
    obtain ⟨V, hV⟩ := hG_law N
    exact integral_pow_four_eq_three_sq_of_gaussian hV
  have hG_int4 (N : ℕ) : Integrable (fun ω ↦ (G N ω) ^ 4) P := by
    obtain ⟨V, hV⟩ := hG_law N
    have hmem4 : MemLp (G N) 4 P := hV.memLp (memLp_id_gaussianReal 4)
    refine (hmem4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs]
    calc |G N ω| ^ 4 = (|G N ω| ^ 2) ^ 2 := by ring
      _ = ((G N ω) ^ 2) ^ 2 := by rw [sq_abs]
      _ = (G N ω) ^ 4 := by ring
  have hG_sq_lim : Tendsto (fun N ↦ ∫ ω, (G N ω) ^ 2 ∂P) atTop (𝓝 (∫ ω, (ΔI ω) ^ 2 ∂P)) := by
    have h := tendsto_setIntegral_norm_sq_of_tendsto_L2 hG_mem2 hΔI_mem2 hG_L2 (A := univ)
    simpa [Measure.restrict_univ, Real.norm_eq_abs, sq_abs] using h
  have heLp_lim : Tendsto (fun N ↦ eLpNorm (G N - ΔI) 2 P) atTop (𝓝 0) := by
    have htoReal : Tendsto (fun N ↦ (eLpNorm (G N - ΔI) 2 P).toReal) atTop (𝓝 0) := by
      have hsq : (fun N ↦ (eLpNorm (G N - ΔI) 2 P).toReal ^ 2) =
          fun N ↦ ∫ ω, ‖G N ω - ΔI ω‖ ^ 2 ∂P := by
        ext N
        exact (integral_norm_sq_eq_toReal_eLpNorm_sq ((hG_mem2 N).sub hΔI_mem2)).symm
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hG_L2
      rw [Real.sqrt_zero, ← hsq] at hsqrt
      exact hsqrt.congr fun N ↦ Real.sqrt_sq ENNReal.toReal_nonneg
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hε' : 0 < (min ε 1).toReal :=
      ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' (lt_of_le_of_lt (min_le_right _ _)
        ENNReal.one_lt_top).ne
    filter_upwards [(htoReal.eventually (Iio_mem_nhds hε'))] with N hN
    have hfin : eLpNorm (G N - ΔI) 2 P ≠ ⊤ := ((hG_mem2 N).sub hΔI_mem2).eLpNorm_ne_top
    have hle : eLpNorm (G N - ΔI) 2 P ≤ min ε 1 :=
      (ENNReal.toReal_le_toReal hfin
        (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne).mp hN.le
    exact hle.trans (min_le_left _ _)
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      heLp_lim).exists_seq_tendsto_ae
  have hfatou : ∫⁻ ω, ENNReal.ofReal (|ΔI ω| ^ 4) ∂P ≤
      ENNReal.ofReal (3 * (∫ ω, (ΔI ω) ^ 2 ∂P) ^ 2) := by
    have hae_eq : ∀ᵐ ω ∂P, ENNReal.ofReal (|ΔI ω| ^ 4) =
        liminf (fun k ↦ ENNReal.ofReal ((G (ns k) ω) ^ 4)) atTop := by
      filter_upwards [hns_ae] with ω hω
      have hcont : Continuous (fun x : ℝ ↦ ENNReal.ofReal (x ^ 4)) :=
        ENNReal.continuous_ofReal.comp (continuous_pow 4)
      have ht := (hcont.tendsto (ΔI ω)).comp hω
      have hpow : |ΔI ω| ^ 4 = (ΔI ω) ^ 4 := by
        calc |ΔI ω| ^ 4 = (|ΔI ω| ^ 2) ^ 2 := by ring
          _ = ((ΔI ω) ^ 2) ^ 2 := by rw [sq_abs]
          _ = (ΔI ω) ^ 4 := by ring
      rw [hpow]
      exact ht.liminf_eq.symm
    rw [lintegral_congr_ae hae_eq]
    have hmeas_k (k : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal ((G (ns k) ω) ^ 4)) P :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((hG_mem2 (ns k)).aestronglyMeasurable.aemeasurable.pow_const 4)
    calc ∫⁻ ω, liminf (fun k ↦ ENNReal.ofReal ((G (ns k) ω) ^ 4)) atTop ∂P
        ≤ liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal ((G (ns k) ω) ^ 4) ∂P) atTop :=
          lintegral_liminf_le' hmeas_k
      _ = ENNReal.ofReal (3 * (∫ ω, (ΔI ω) ^ 2 ∂P) ^ 2) := by
          have heq_k (k : ℕ) : ∫⁻ ω, ENNReal.ofReal ((G (ns k) ω) ^ 4) ∂P =
              ENNReal.ofReal (3 * (∫ ω, (G (ns k) ω) ^ 2 ∂P) ^ 2) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hG_int4 (ns k))
              (Eventually.of_forall fun _ ↦ by positivity), hG_pow4 (ns k)]
          simp_rw [heq_k]
          exact ((ENNReal.continuous_ofReal.tendsto _).comp
            (((hG_sq_lim.comp hns_mono.tendsto_atTop).pow 2).const_mul 3)).liminf_eq
  have hint4 : Integrable (fun ω ↦ |ΔI ω| ^ 4) P := by
    refine ⟨hΔI_mem2.aestronglyMeasurable.norm.pow 4, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal (by positivity : 0 ≤ |ΔI _| ^ 4)]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  have hmem4 : MemLp ΔI 4 P := by
    refine (memLp_norm_rpow_iff hΔI_mem2.aestronglyMeasurable
      (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp ?_
    rw [ENNReal.div_self (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top,
      memLp_one_iff_integrable]
    refine hint4.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have h4 : (4 : ℝ≥0∞).toReal = (4 : ℕ) := by norm_num
    rw [h4, Real.rpow_natCast, Real.norm_eq_abs]
  refine ⟨hmem4, ?_⟩
  have hle1 : ∫ ω, |ΔI ω| ^ 4 ∂P ≤ 3 * (∫ ω, (ΔI ω) ^ 2 ∂P) ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal hint4 (Eventually.of_forall fun _ ↦ by positivity)]
    exact hfatou
  have hle2 : ∫ ω, (ΔI ω) ^ 2 ∂P ≤ (C₂ * (1 + T)) ^ 2 * (s - u) :=
    integral_sq_wienerInt_sub_le hW hσ M hu hus hs
  have hnn : 0 ≤ ∫ ω, (ΔI ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  exact hle1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle2 2) (by norm_num))

/-- Fourth-moment `O((s - u)^2)` bound for increments of `wienerInt` on `[0, T]`. -/
theorem integral_pow_four_wienerInt_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) (M : ℕ) {u s : ℝ} (hu : 0 ≤ u) (hus : u ≤ s)
    (hs : s ≤ T) :
    ∫ ω, |wienerInt ℱ W P T σ M s.toNNReal ω -
      wienerInt ℱ W P T σ M u.toNNReal ω| ^ 4 ∂P ≤
      3 * ((C₂ * (1 + T)) ^ 2 * (s - u)) ^ 2 :=
  (memLp_four_wienerInt_sub hW hσ M hu hus hs).2

end GaussianFourthMoment

/-! ### Section 3: Continuous sup-moment and fourth-moment increment bound for `truncSol` -/

section TruncSolFourthMoment

/-- Continuous $L^2$ running-supremum regularity (`HasContinuousSupMoment`) on `[0, T]` for
`truncSol`. -/
theorem hasContinuousSupMoment_truncSol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) (M : ℕ) :
    HasContinuousSupMoment ℱ P ⟨T, hσ.pos_T.le⟩ 2
      (fun t ω ↦ truncSol ℱ W P T a σ x₀ M (t : ℝ) ω) := by
  have := hW.isProbabilityMeasure
  let T₀ : ℝ≥0 := ⟨T, hσ.pos_T.le⟩
  have hcont (ω : Ω) :
      ContinuousOn (fun t : ℝ≥0 ↦ truncSol ℱ W P T a σ x₀ M (t : ℝ) ω) (Set.Iic T₀) :=
    (continuousOn_truncSol hW ha hσ x₀ M ω).comp continuous_subtype_val.continuousOn
      fun q hq ↦ ⟨NNReal.coe_nonneg q, NNReal.coe_le_coe.mpr hq⟩
  refine ⟨fun t ht ↦ ?_, hcont, ?_⟩
  · have hsm := stronglyMeasurable_truncSol hW ha hσ x₀ M (NNReal.coe_nonneg t)
      (NNReal.coe_le_coe.mpr ht)
    rwa [Real.toNNReal_coe] at hsm
  · have hSW := (integral_sq_sSup_wienerInt_le hW hσ M).1
    let A₀ : ℝ := (|x₀| + C₁ * T) * Real.exp (C₁ * T)
    let B₀ : ℝ := Real.exp (C₁ * T)
    have hsm_sup := measurable_sSup_norm_image_Iic (T := T₀)
      (fun t ht ↦ by
        have h := stronglyMeasurable_truncSol hW ha hσ x₀ M (NNReal.coe_nonneg t)
          (NNReal.coe_le_coe.mpr ht)
        rw [Real.toNNReal_coe] at h; exact h.mono (ℱ.le t))
      hcont
    refine ((memLp_const A₀).add (hSW.const_mul B₀)).mono' hsm_sup.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have h0 : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖truncSol ℱ W P T a σ x₀ M (t : ℝ) ω‖) ''
        Iic ⟨T, hσ.pos_T.le⟩) := by
      simpa [Real.norm_eq_abs] using
        zero_le_sSup_abs_Iic hσ.pos_T.le (continuousOn_truncSol hW ha hσ x₀ M ω)
    rw [Real.norm_of_nonneg h0]
    refine csSup_le ⟨‖truncSol ℱ W P T a σ x₀ M ((0 : ℝ≥0) : ℝ) ω‖,
      (0 : ℝ≥0), mem_Iic.mpr (Subtype.mk_le_mk.mpr hσ.pos_T.le), rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    change ‖truncSol ℱ W P T a σ x₀ M (t : ℝ) ω‖ ≤
      A₀ + B₀ * sSup ((fun v : ℝ≥0 ↦ |wienerInt ℱ W P T σ M v ω|) '' Iic ⟨T, hσ.pos_T.le⟩)
    rw [Real.norm_eq_abs]
    have hw_bd : ∀ q ∈ Icc 0 T,
        |wienerInt ℱ W P T σ M q.toNNReal ω -
          wienerInt ℱ W P T σ M (0 : ℝ).toNNReal ω| ≤
          sSup ((fun v : ℝ≥0 ↦ |wienerInt ℱ W P T σ M v ω|) '' Iic ⟨T, hσ.pos_T.le⟩) := by
      intro q hq; rw [Real.toNNReal_zero, wienerInt_zero, sub_zero]
      exact sSup_abs_Iic_le (f := fun v : ℝ≥0 ↦ wienerInt ℱ W P T σ M v ω)
        hσ.pos_T.le (continuousOn_wienerInt hW hσ M ω) hq
    have hfl := abs_timeDepAdditiveFlow_le ha.pos_T.le ha.cont_uncurry ha.a2 ha.a3
      (continuousOn_wienerInt hW hσ M ω) hw_bd x₀
      ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
    have hexp := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) ha.pos_C₁.le)
    have hnn : 0 ≤ |x₀| + C₁ * T + sSup ((fun v : ℝ≥0 ↦
        |wienerInt ℱ W P T σ M v ω|) '' Iic ⟨T, hσ.pos_T.le⟩) := by
      have := (abs_nonneg _).trans (hw_bd 0 ⟨le_rfl, ha.pos_T.le⟩)
      positivity [ha.pos_C₁.le, ha.pos_T.le]
    rw [truncSol_def]
    calc |timeDepAdditiveFlow T a (fun s ↦ wienerInt ℱ W P T σ M s.toNNReal ω) x₀ (t : ℝ)|
        ≤ _ * Real.exp (C₁ * (t : ℝ)) := hfl
      _ ≤ _ * Real.exp (C₁ * T) := mul_le_mul_of_nonneg_left hexp hnn
      _ = A₀ + B₀ * _ := by dsimp only [A₀, B₀]; ring

private lemma abs_truncSol_le_integral_wienerInt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) (M : ℕ) {r : ℝ} (hr : r ∈ Icc 0 T) (ω : Ω) :
    |truncSol ℱ W P T a σ x₀ M r ω| ≤
      (|x₀| + C₁ * T + C₁ * ∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω|) *
        Real.exp (C₁ * T) + |wienerInt ℱ W P T σ M r.toNNReal ω| := by
  let X (q : ℝ) : ℝ := truncSol ℱ W P T a σ x₀ M q ω
  let I (q : ℝ) : ℝ := wienerInt ℱ W P T σ M q.toNNReal ω
  let D (q : ℝ) : ℝ := X q - I q
  have hsol := solvesTimeDepAdditiveEqOn_truncSol hW ha hσ x₀ M ω
  have hI_cont : ContinuousOn I (Icc 0 T) := continuousOn_wienerInt hW hσ M ω
  have hD_cont : ContinuousOn (fun q ↦ |D q|) (Icc 0 T) := (hsol.1.sub hI_cont).abs
  let C₀ : ℝ := |x₀| + C₁ * T + C₁ * ∫ q in (0 : ℝ)..T, |I q|
  have hD_gron : |D r| ≤ C₀ * Real.exp (C₁ * r) := by
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral (a := 0) (b := T) (c := C₀) (K := C₁)
      hD_cont ha.pos_C₁.le (fun u hu ↦ ?_) r hr
    · simpa using hgr
    · have hDu : D u = x₀ + ∫ q in (0 : ℝ)..u, a q (X q) := by
        have hu_eq := hsol.2 u hu
        dsimp only at hu_eq
        rw [Real.toNNReal_zero, wienerInt_zero, sub_zero] at hu_eq
        dsimp only [D, X, I]
        linarith
      have hsub_u : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc_right hu.2
      have hi_rhs : IntervalIntegrable (fun q ↦ C₁ * (1 + |I q|) + C₁ * |D q|) volume 0 u :=
        ((((continuousOn_const.add hI_cont.abs).mono hsub_u).const_mul C₁).add
          ((hD_cont.mono hsub_u).const_mul C₁)).intervalIntegrable_of_Icc hu.1
      have hint_le : |∫ q in (0 : ℝ)..u, a q (X q)| ≤
          ∫ q in (0 : ℝ)..u, (C₁ * (1 + |I q|) + C₁ * |D q|) := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le hu.1 (.of_forall fun q hq ↦ ?_) hi_rhs
        have hqT : q ∈ Icc 0 T := ⟨hq.1.le, hq.2.trans hu.2⟩
        rw [Real.norm_eq_abs]
        have hx_le : |X q| ≤ |I q| + |D q| := by
          have : X q = I q + D q := by dsimp only [D]; ring
          rw [this]; exact abs_add_le _ _
        calc |a q (X q)| ≤ C₁ * (1 + |X q|) := ha.abs_le hqT _
          _ ≤ C₁ * (1 + (|I q| + |D q|)) :=
              mul_le_mul_of_nonneg_left (by linarith) ha.pos_C₁.le
          _ = C₁ * (1 + |I q|) + C₁ * |D q| := by ring
      have hsplit_rhs : ∫ q in (0 : ℝ)..u, (C₁ * (1 + |I q|) + C₁ * |D q|) =
          C₁ * u + C₁ * (∫ q in (0 : ℝ)..u, |I q|) + C₁ * ∫ q in (0 : ℝ)..u, |D q| := by
        have h1 : IntervalIntegrable (fun q ↦ C₁ * (1 + |I q|)) volume 0 u :=
          (((continuousOn_const.add hI_cont.abs).mono hsub_u).const_mul C₁
            ).intervalIntegrable_of_Icc hu.1
        have h2 : IntervalIntegrable (fun q ↦ C₁ * |D q|) volume 0 u :=
          ((hD_cont.mono hsub_u).const_mul C₁).intervalIntegrable_of_Icc hu.1
        have h4 : IntervalIntegrable (fun q ↦ |I q|) volume 0 u :=
          (hI_cont.abs.mono hsub_u).intervalIntegrable_of_Icc hu.1
        rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_add
            intervalIntegrable_const h4, intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hIu_le : ∫ q in (0 : ℝ)..u, |I q| ≤ ∫ q in (0 : ℝ)..T, |I q| :=
        intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hI_cont.abs.intervalIntegrable_of_Icc ha.pos_T.le)
      have htri : |D u| ≤ |x₀| + |∫ q in (0 : ℝ)..u, a q (X q)| := by
        rw [hDu]; exact abs_add_le _ _
      have huT : C₁ * u ≤ C₁ * T := mul_le_mul_of_nonneg_left hu.2 ha.pos_C₁.le
      have hIT : C₁ * (∫ q in (0 : ℝ)..u, |I q|) ≤ C₁ * ∫ q in (0 : ℝ)..T, |I q| :=
        mul_le_mul_of_nonneg_left hIu_le ha.pos_C₁.le
      dsimp only [C₀]
      linarith
  have hC₀_nn : 0 ≤ C₀ := by
    have hInn : 0 ≤ ∫ q in (0 : ℝ)..T, |I q| :=
      intervalIntegral.integral_nonneg ha.pos_T.le fun _ _ ↦ abs_nonneg _
    dsimp only [C₀]
    positivity [ha.pos_C₁.le, ha.pos_T.le]
  have hexp : Real.exp (C₁ * r) ≤ Real.exp (C₁ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 ha.pos_C₁.le)
  have hmul_exp : C₀ * Real.exp (C₁ * r) ≤ C₀ * Real.exp (C₁ * T) :=
    mul_le_mul_of_nonneg_left hexp hC₀_nn
  calc |X r| = |D r + I r| := by dsimp only [D]; ring_nf
    _ ≤ |D r| + |I r| := abs_add_le _ _
    _ ≤ C₀ * Real.exp (C₁ * T) + |I r| := by linarith

/-- Uniform fourth-moment `O((s - u)^2)` increment bound for `truncSol` on `[0, T]`, independent of
`M : ℕ`. -/
theorem integral_pow_four_truncSol_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) :
    ∃ K₄ : ℝ, 0 < K₄ ∧ ∀ M : ℕ, ∀ u ∈ Icc 0 T, ∀ s ∈ Icc 0 T, u ≤ s →
      Integrable (fun ω ↦ |truncSol ℱ W P T a σ x₀ M s ω -
        truncSol ℱ W P T a σ x₀ M u ω| ^ 4) P ∧
      ∫ ω, |truncSol ℱ W P T a σ x₀ M s ω - truncSol ℱ W P T a σ x₀ M u ω| ^ 4 ∂P ≤
        K₄ * (s - u) ^ 2 := by
  have := hW.isProbabilityMeasure
  let B_W4 : ℝ := 3 * ((C₂ * (1 + T)) ^ 2 * T) ^ 2
  let B_X4 : ℝ := 8 * (8 * (|x₀| + C₁ * T) ^ 4 + 8 * C₁ ^ 4 * T ^ 4 * B_W4) *
      Real.exp (4 * C₁ * T) + 8 * B_W4
  let K₄ : ℝ := max 1 (8 * C₁ ^ 4 * T ^ 2 * (8 + 8 * B_X4) + 24 * (C₂ * (1 + T)) ^ 4)
  refine ⟨K₄, by positivity, fun M u hu s hs hus ↦ ?_⟩
  have hI_int4 (r : ℝ) (hr : r ∈ Icc 0 T) :
      Integrable (fun ω ↦ |wienerInt ℱ W P T σ M r.toNNReal ω| ^ 4) P ∧
        ∫ ω, |wienerInt ℱ W P T σ M r.toNNReal ω| ^ 4 ∂P ≤ B_W4 := by
    obtain ⟨hmem, hbd⟩ := memLp_four_wienerInt_sub hW hσ M le_rfl hr.1 hr.2
    simp only [Real.toNNReal_zero, wienerInt_zero, sub_zero] at hmem hbd
    have hint : Integrable (fun ω ↦ |wienerInt ℱ W P T σ M r.toNNReal ω| ^ 4) P := by
      simpa [Real.norm_eq_abs] using hmem.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
    refine ⟨hint, hbd.trans ?_⟩
    dsimp only [B_W4]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity [hr.1])
        (mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)) 2) (by norm_num)
  let μT := volume.restrict (Ioc 0 T)
  have : IsFiniteMeasure μT := ⟨by simp [μT, Real.volume_Ioc]⟩
  have hI_prod_int4 : Integrable (fun p : Ω × ℝ ↦ |wienerInt ℱ W P T σ M p.2.toNNReal p.1| ^ 4)
      (P.prod μT) := by
    have hI_cs := (isCylindricalHSWienerIntegral_wienerInt hW hσ M).hasContinuousSupMoment
    have hsm_ind :=
      (hI_cs.isStronglyProgressiveOn.stronglyMeasurable_indicator_Icc.comp_measurable
        measurable_swap).norm.pow 4
    have hmeas_p : AEStronglyMeasurable
        (fun p : Ω × ℝ ↦ |wienerInt ℱ W P T σ M p.2.toNNReal p.1| ^ 4) (P.prod μT) := by
      refine hsm_ind.aestronglyMeasurable.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
        with p hp
      have hpT : p.2 ∈ Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0) := ⟨hp.1.le, hp.2⟩
      change ‖(Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0)).indicator
          (fun s : ℝ ↦ wienerInt ℱ W P T σ M s.toNNReal p.1) p.2‖ ^ 4 =
        |wienerInt ℱ W P T σ M p.2.toNNReal p.1| ^ 4
      rw [Set.indicator_of_mem hpT, Real.norm_eq_abs]
    rw [integrable_prod_iff' hmeas_p]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (hI_int4 r (Ioc_subset_Icc_self hr)).1
    · refine (integrable_const B_W4).mono' ?_ ?_
      · refine (hsm_ind.integral_prod_left' (μ := P)).aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hrT : r ∈ Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0) := ⟨hr.1.le, hr.2⟩
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        change ‖(Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0)).indicator
            (fun s : ℝ ↦ wienerInt ℱ W P T σ M s.toNNReal ω) r‖ ^ 4 =
          ‖|wienerInt ℱ W P T σ M r.toNNReal ω| ^ 4‖
        rw [Set.indicator_of_mem hrT, Real.norm_eq_abs,
          Real.norm_of_nonneg (by positivity : 0 ≤ |wienerInt ℱ W P T σ M r.toNNReal ω| ^ 4)]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        simp_rw [Real.norm_of_nonneg
          (by positivity : (0 : ℝ) ≤ |wienerInt ℱ W P T σ M r.toNNReal _| ^ 4)]
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
        exact (hI_int4 r (Ioc_subset_Icc_self hr)).2
  have hJ_int : Integrable (fun ω ↦ ∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω| ^ 4)
      P := by
    refine hI_prod_int4.integral_prod_left.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [μT]
    rw [← intervalIntegral.integral_of_le ha.pos_T.le]
  have hJ_bd : ∫ ω, (∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω| ^ 4) ∂P ≤
      T * B_W4 := by
    have hswap := (integral_prod _ hI_prod_int4).symm.trans (integral_prod_symm _ hI_prod_int4)
    have hlhs : (∫ ω, (∫ q, |wienerInt ℱ W P T σ M q.toNNReal ω| ^ 4 ∂μT) ∂P) =
        ∫ ω, (∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω| ^ 4) ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only [μT]; rw [← intervalIntegral.integral_of_le ha.pos_T.le])
    rw [← hlhs, hswap]
    calc ∫ q, (∫ ω, |wienerInt ℱ W P T σ M q.toNNReal ω| ^ 4 ∂P) ∂μT
        ≤ ∫ _ : ℝ, B_W4 ∂μT := by
          refine integral_mono_ae hI_prod_int4.integral_prod_right (integrable_const B_W4) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
          exact (hI_int4 q (Ioc_subset_Icc_self hq)).2
      _ = T * B_W4 := by
          simp [μT, Real.volume_real_Ioc_of_le ha.pos_T.le]
  have hX_int4 (r : ℝ) (hr : r ∈ Icc 0 T) :
      Integrable (fun ω ↦ |truncSol ℱ W P T a σ x₀ M r ω| ^ 4) P ∧
        ∫ ω, |truncSol ℱ W P T a σ x₀ M r ω| ^ 4 ∂P ≤ B_X4 := by
    have hX_aesm : AEStronglyMeasurable (fun ω ↦ |truncSol ℱ W P T a σ x₀ M r ω| ^ 4) P :=
      (((stronglyMeasurable_truncSol hW ha hσ x₀ M hr.1 hr.2).mono
        (ℱ.le r.toNNReal)).norm.pow 4).aestronglyMeasurable
    let dom (ω : Ω) : ℝ :=
      8 * (8 * (|x₀| + C₁ * T) ^ 4 +
        8 * C₁ ^ 4 * T ^ 3 * ∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω| ^ 4) *
          Real.exp (4 * C₁ * T) +
      8 * |wienerInt ℱ W P T σ M r.toNNReal ω| ^ 4
    have hdom_int : Integrable dom P := by
      refine ((((integrable_const (8 * (|x₀| + C₁ * T) ^ 4)).add
        (hJ_int.const_mul (8 * C₁ ^ 4 * T ^ 3))).const_mul 8).mul_const
          (Real.exp (4 * C₁ * T))).add ((hI_int4 r hr).1.const_mul 8)
    have hpt (ω : Ω) : |truncSol ℱ W P T a σ x₀ M r ω| ^ 4 ≤ dom ω := by
      have h1 := abs_truncSol_le_integral_wienerInt hW ha hσ x₀ M hr ω
      have hpow1 := pow_le_pow_left₀ (abs_nonneg _) h1 4
      have h2 := add_pow_four_le
        ((|x₀| + C₁ * T + C₁ * ∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω|) *
          Real.exp (C₁ * T))
        |wienerInt ℱ W P T σ M r.toNNReal ω|
      have hexp4 : (Real.exp (C₁ * T)) ^ 4 = Real.exp (4 * C₁ * T) := by
        rw [← Real.exp_nat_mul]; ring_nf
      have h3 := add_pow_four_le (|x₀| + C₁ * T)
        (C₁ * ∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω|)
      have hjens := pow_four_intervalIntegral_le ha.pos_T.le
        (continuousOn_wienerInt hW hσ M ω).abs
      have hpow_int : (C₁ * ∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω|) ^ 4 ≤
          C₁ ^ 4 * T ^ 3 * ∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω| ^ 4 := by
        calc (C₁ * ∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω|) ^ 4
            = C₁ ^ 4 * (∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω|) ^ 4 := by ring
          _ ≤ C₁ ^ 4 * ((T - 0) ^ 3 *
              ∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω| ^ 4) :=
              mul_le_mul_of_nonneg_left hjens (by positivity)
          _ = C₁ ^ 4 * T ^ 3 * ∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω| ^ 4 := by
              ring
      have hmul_exp : ((|x₀| + C₁ * T +
            C₁ * ∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω|) *
            Real.exp (C₁ * T)) ^ 4 =
          (|x₀| + C₁ * T + C₁ * ∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω|) ^ 4 *
            Real.exp (4 * C₁ * T) := by
        rw [mul_pow, hexp4]
      dsimp only [dom]
      nlinarith [Real.exp_pos (4 * C₁ * T)]
    have hX_i : Integrable (fun ω ↦ |truncSol ℱ W P T a σ x₀ M r ω| ^ 4) P :=
      hdom_int.mono' hX_aesm (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hpt ω)
    refine ⟨hX_i, (integral_mono hX_i hdom_int hpt).trans ?_⟩
    have hd1 : Integrable (fun ω ↦ 8 * (8 * (|x₀| + C₁ * T) ^ 4 +
        8 * C₁ ^ 4 * T ^ 3 * ∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω| ^ 4) *
        Real.exp (4 * C₁ * T)) P :=
      (((integrable_const _).add (hJ_int.const_mul _)).const_mul 8).mul_const _
    have hd2 : Integrable (fun ω ↦ 8 * |wienerInt ℱ W P T σ M r.toNNReal ω| ^ 4) P :=
      (hI_int4 r hr).1.const_mul 8
    dsimp only [dom]
    rw [integral_add hd1 hd2, integral_mul_const]
    have hd1' : ∫ ω, 8 * (8 * (|x₀| + C₁ * T) ^ 4 +
        8 * C₁ ^ 4 * T ^ 3 * ∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω| ^ 4) ∂P =
        8 * (8 * (|x₀| + C₁ * T) ^ 4 +
          8 * C₁ ^ 4 * T ^ 3 * ∫ ω, (∫ q in (0 : ℝ)..T,
            |wienerInt ℱ W P T σ M q.toNNReal ω| ^ 4) ∂P) := by
      have heq : (fun ω ↦ 8 * (8 * (|x₀| + C₁ * T) ^ 4 +
          8 * C₁ ^ 4 * T ^ 3 * ∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω| ^ 4)) =
          fun ω ↦ 64 * (|x₀| + C₁ * T) ^ 4 +
            64 * C₁ ^ 4 * T ^ 3 * ∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω| ^ 4 := by
        ext ω; ring
      rw [heq, integral_add (integrable_const _) (hJ_int.const_mul _),
        integral_const, integral_const_mul]
      simp; ring
    rw [hd1', integral_const_mul]
    have hIr := (hI_int4 r hr).2
    have hJ' : 8 * C₁ ^ 4 * T ^ 3 *
          (∫ ω, (∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω| ^ 4) ∂P) ≤
        8 * C₁ ^ 4 * T ^ 4 * B_W4 := by
      calc 8 * C₁ ^ 4 * T ^ 3 *
              (∫ ω, (∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω| ^ 4) ∂P)
          ≤ 8 * C₁ ^ 4 * T ^ 3 * (T * B_W4) :=
            mul_le_mul_of_nonneg_left hJ_bd (by positivity [ha.pos_T.le])
        _ = 8 * C₁ ^ 4 * T ^ 4 * B_W4 := by ring
    have hexp_le := mul_le_mul_of_nonneg_right
      (show 8 * (8 * (|x₀| + C₁ * T) ^ 4 +
          8 * C₁ ^ 4 * T ^ 3 *
            (∫ ω, (∫ q in (0 : ℝ)..T, |wienerInt ℱ W P T σ M q.toNNReal ω| ^ 4) ∂P)) ≤
        8 * (8 * (|x₀| + C₁ * T) ^ 4 + 8 * C₁ ^ 4 * T ^ 4 * B_W4) by linarith)
      (Real.exp_nonneg (4 * C₁ * T))
    dsimp only [B_X4]
    linarith
  let μus := volume.restrict (Ioc u s)
  have : IsFiniteMeasure μus := ⟨by simp [μus, Real.volume_Ioc]⟩
  have hX_prod_us : Integrable (fun p : Ω × ℝ ↦ |truncSol ℱ W P T a σ x₀ M p.2 p.1| ^ 4)
      (P.prod μus) := by
    have hprog := (hasContinuousSupMoment_truncSol hW ha hσ x₀ M).isStronglyProgressiveOn
    have hsm_ind :=
      (hprog.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap).norm.pow 4
    have hmeas_X : AEStronglyMeasurable
        (fun p : Ω × ℝ ↦ |truncSol ℱ W P T a σ x₀ M p.2 p.1| ^ 4) (P.prod μus) := by
      refine hsm_ind.aestronglyMeasurable.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
        with p hp
      have hpT : p.2 ∈ Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0) :=
        ⟨hu.1.trans hp.1.le, hp.2.trans hs.2⟩
      change ‖(Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0)).indicator
          (fun q : ℝ ↦ truncSol ℱ W P T a σ x₀ M (q.toNNReal : ℝ) p.1) p.2‖ ^ 4 =
        |truncSol ℱ W P T a σ x₀ M p.2 p.1| ^ 4
      rw [Set.indicator_of_mem hpT, Real.coe_toNNReal p.2 hpT.1, Real.norm_eq_abs]
    rw [integrable_prod_iff' hmeas_X]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (hX_int4 r ⟨hu.1.trans hr.1.le, hr.2.trans hs.2⟩).1
    · refine (integrable_const B_X4).mono' ?_ ?_
      · refine (hsm_ind.integral_prod_left' (μ := P)).aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hrT : r ∈ Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0) :=
          ⟨hu.1.trans hr.1.le, hr.2.trans hs.2⟩
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        change ‖(Icc (0 : ℝ) (⟨T, hσ.pos_T.le⟩ : ℝ≥0)).indicator
            (fun q : ℝ ↦ truncSol ℱ W P T a σ x₀ M (q.toNNReal : ℝ) ω) r‖ ^ 4 =
          ‖|truncSol ℱ W P T a σ x₀ M r ω| ^ 4‖
        rw [Set.indicator_of_mem hrT, Real.coe_toNNReal r hrT.1, Real.norm_eq_abs,
          Real.norm_of_nonneg (by positivity : 0 ≤ |truncSol ℱ W P T a σ x₀ M r ω| ^ 4)]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        simp_rw [Real.norm_of_nonneg
          (by positivity : (0 : ℝ) ≤ |truncSol ℱ W P T a σ x₀ M r _| ^ 4)]
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
        exact (hX_int4 r ⟨hu.1.trans hr.1.le, hr.2.trans hs.2⟩).2
  have hJus_int : Integrable (fun ω ↦ ∫ r in u..s, |truncSol ℱ W P T a σ x₀ M r ω| ^ 4) P :=
    hX_prod_us.integral_prod_left.congr (Eventually.of_forall fun ω ↦ by
      dsimp only [μus]; rw [← intervalIntegral.integral_of_le hus])
  have hJus_bd : ∫ ω, (∫ r in u..s, |truncSol ℱ W P T a σ x₀ M r ω| ^ 4) ∂P ≤
      (s - u) * B_X4 := by
    have hswap := (integral_prod _ hX_prod_us).symm.trans (integral_prod_symm _ hX_prod_us)
    have hlhs : (∫ ω, (∫ r, |truncSol ℱ W P T a σ x₀ M r ω| ^ 4 ∂μus) ∂P) =
        ∫ ω, (∫ r in u..s, |truncSol ℱ W P T a σ x₀ M r ω| ^ 4) ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only [μus]; rw [← intervalIntegral.integral_of_le hus])
    rw [← hlhs, hswap]
    calc ∫ r, (∫ ω, |truncSol ℱ W P T a σ x₀ M r ω| ^ 4 ∂P) ∂μus
        ≤ ∫ _ : ℝ, B_X4 ∂μus := by
          refine integral_mono_ae hX_prod_us.integral_prod_right (integrable_const B_X4) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact (hX_int4 r ⟨hu.1.trans hr.1.le, hr.2.trans hs.2⟩).2
      _ = (s - u) * B_X4 := by
          simp [μus, Real.volume_real_Ioc_of_le hus]
  obtain ⟨hΔW_mem, hΔW_bd⟩ := memLp_four_wienerInt_sub hW hσ M hu.1 hus hs.2
  have hΔW_int : Integrable (fun ω ↦ |wienerInt ℱ W P T σ M s.toNNReal ω -
      wienerInt ℱ W P T σ M u.toNNReal ω| ^ 4) P := by
    simpa [Real.norm_eq_abs] using hΔW_mem.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  let dom_inc (ω : Ω) : ℝ :=
    8 * C₁ ^ 4 * (s - u) ^ 3 *
      (8 * (s - u) + 8 * ∫ r in u..s, |truncSol ℱ W P T a σ x₀ M r ω| ^ 4) +
    8 * |wienerInt ℱ W P T σ M s.toNNReal ω - wienerInt ℱ W P T σ M u.toNNReal ω| ^ 4
  have hdom_inc_int : Integrable dom_inc P :=
    (((integrable_const (8 * (s - u))).add (hJus_int.const_mul 8)).const_mul
      (8 * C₁ ^ 4 * (s - u) ^ 3)).add (hΔW_int.const_mul 8)
  have hpt_inc (ω : Ω) :
      |truncSol ℱ W P T a σ x₀ M s ω - truncSol ℱ W P T a σ x₀ M u ω| ^ 4 ≤ dom_inc ω := by
    have hsol := solvesTimeDepAdditiveEqOn_truncSol hW ha hσ x₀ M ω
    have hc_a : ContinuousOn (fun r ↦ a r (truncSol ℱ W P T a σ x₀ M r ω)) (Icc 0 T) :=
      ha.cont_uncurry.comp (continuousOn_id.prodMk hsol.1) fun _ hr ↦ ⟨hr, mem_univ _⟩
    have hi0u : IntervalIntegrable (fun r ↦ a r (truncSol ℱ W P T a σ x₀ M r ω)) volume 0 u :=
      (hc_a.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1
    have hius : IntervalIntegrable (fun r ↦ a r (truncSol ℱ W P T a σ x₀ M r ω)) volume u s :=
      (hc_a.mono (Icc_subset_Icc hu.1 hs.2)).intervalIntegrable_of_Icc hus
    have hsplit : (∫ r in (0 : ℝ)..s, a r (truncSol ℱ W P T a σ x₀ M r ω)) -
        (∫ r in (0 : ℝ)..u, a r (truncSol ℱ W P T a σ x₀ M r ω)) =
        ∫ r in u..s, a r (truncSol ℱ W P T a σ x₀ M r ω) :=
      sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals hi0u hius).symm
    have hdiff_eq : truncSol ℱ W P T a σ x₀ M s ω - truncSol ℱ W P T a σ x₀ M u ω =
        (∫ r in u..s, a r (truncSol ℱ W P T a σ x₀ M r ω)) +
          (wienerInt ℱ W P T σ M s.toNNReal ω - wienerInt ℱ W P T σ M u.toNNReal ω) := by
      have hs_eq := hsol.2 s hs
      have hu_eq := hsol.2 u hu
      dsimp only at hs_eq hu_eq
      rw [hs_eq, hu_eq]; linarith [hsplit]
    have hdr_int : IntervalIntegrable
        (fun r ↦ C₁ * (1 + |truncSol ℱ W P T a σ x₀ M r ω|)) volume u s :=
      (((continuousOn_const.add hsol.1.abs).mono
        (Icc_subset_Icc hu.1 hs.2)).const_mul C₁).intervalIntegrable_of_Icc hus
    have hdr_le : |∫ r in u..s, a r (truncSol ℱ W P T a σ x₀ M r ω)| ≤
        C₁ * ∫ r in u..s, (1 + |truncSol ℱ W P T a σ x₀ M r ω|) := by
      rw [← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le hus (.of_forall fun r hr ↦ ?_) hdr_int
      rw [Real.norm_eq_abs]
      exact ha.abs_le ⟨hu.1.trans hr.1.le, hr.2.trans hs.2⟩ _
    have hjens := pow_four_intervalIntegral_le hus
      (f := fun r ↦ 1 + |truncSol ℱ W P T a σ x₀ M r ω|)
      (((continuousOn_const (c := (1 : ℝ))).add hsol.1.abs).mono (Icc_subset_Icc hu.1 hs.2))
    have hint_pow4 : ∫ r in u..s, (1 + |truncSol ℱ W P T a σ x₀ M r ω|) ^ 4 ≤
        8 * (s - u) + 8 * ∫ r in u..s, |truncSol ℱ W P T a σ x₀ M r ω| ^ 4 := by
      have hi_l : IntervalIntegrable (fun r ↦ (1 + |truncSol ℱ W P T a σ x₀ M r ω|) ^ 4)
          volume u s :=
        (((continuousOn_const.add hsol.1.abs).pow 4).mono
          (Icc_subset_Icc hu.1 hs.2)).intervalIntegrable_of_Icc hus
      have hi_r1 : IntervalIntegrable (fun _ : ℝ ↦ (8 : ℝ)) volume u s := intervalIntegrable_const
      have hi_r2 : IntervalIntegrable (fun r ↦ 8 * |truncSol ℱ W P T a σ x₀ M r ω| ^ 4)
          volume u s :=
        (((hsol.1.abs.pow 4).mono (Icc_subset_Icc hu.1 hs.2)).const_mul 8
          ).intervalIntegrable_of_Icc hus
      refine (intervalIntegral.integral_mono_on hus hi_l (hi_r1.add hi_r2) fun r _ ↦ by
        linarith [add_pow_four_le 1 |truncSol ℱ W P T a σ x₀ M r ω|]).trans_eq ?_
      rw [intervalIntegral.integral_add hi_r1 hi_r2, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, smul_eq_mul]
      ring
    have hdr4 : (∫ r in u..s, a r (truncSol ℱ W P T a σ x₀ M r ω)) ^ 4 ≤
        C₁ ^ 4 * (s - u) ^ 3 *
          (8 * (s - u) + 8 * ∫ r in u..s, |truncSol ℱ W P T a σ x₀ M r ω| ^ 4) := by
      have hp1 : |∫ r in u..s, a r (truncSol ℱ W P T a σ x₀ M r ω)| ^ 4 ≤
          (C₁ * ∫ r in u..s, (1 + |truncSol ℱ W P T a σ x₀ M r ω|)) ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg _) hdr_le 4
      have hsqa : |∫ r in u..s, a r (truncSol ℱ W P T a σ x₀ M r ω)| ^ 4 =
          (∫ r in u..s, a r (truncSol ℱ W P T a σ x₀ M r ω)) ^ 4 := by
        calc |∫ r in u..s, a r (truncSol ℱ W P T a σ x₀ M r ω)| ^ 4
            = (|∫ r in u..s, a r (truncSol ℱ W P T a σ x₀ M r ω)| ^ 2) ^ 2 := by ring
          _ = ((∫ r in u..s, a r (truncSol ℱ W P T a σ x₀ M r ω)) ^ 2) ^ 2 := by rw [sq_abs]
          _ = (∫ r in u..s, a r (truncSol ℱ W P T a σ x₀ M r ω)) ^ 4 := by ring
      rw [hsqa] at hp1
      have hsu3 : 0 ≤ C₁ ^ 4 * (s - u) ^ 3 := by positivity [sub_nonneg.mpr hus]
      calc (∫ r in u..s, a r (truncSol ℱ W P T a σ x₀ M r ω)) ^ 4
          ≤ C₁ ^ 4 * (∫ r in u..s, (1 + |truncSol ℱ W P T a σ x₀ M r ω|)) ^ 4 := by
            linarith [show (C₁ * ∫ r in u..s, (1 + |truncSol ℱ W P T a σ x₀ M r ω|)) ^ 4 =
              C₁ ^ 4 * (∫ r in u..s, (1 + |truncSol ℱ W P T a σ x₀ M r ω|)) ^ 4 by ring]
        _ ≤ C₁ ^ 4 * ((s - u) ^ 3 *
            ∫ r in u..s, (1 + |truncSol ℱ W P T a σ x₀ M r ω|) ^ 4) :=
            mul_le_mul_of_nonneg_left hjens (by positivity)
        _ = C₁ ^ 4 * (s - u) ^ 3 *
            ∫ r in u..s, (1 + |truncSol ℱ W P T a σ x₀ M r ω|) ^ 4 := by ring
        _ ≤ C₁ ^ 4 * (s - u) ^ 3 *
            (8 * (s - u) + 8 * ∫ r in u..s, |truncSol ℱ W P T a σ x₀ M r ω| ^ 4) :=
            mul_le_mul_of_nonneg_left hint_pow4 hsu3
    have habs4 : |truncSol ℱ W P T a σ x₀ M s ω - truncSol ℱ W P T a σ x₀ M u ω| ^ 4 =
        (truncSol ℱ W P T a σ x₀ M s ω - truncSol ℱ W P T a σ x₀ M u ω) ^ 4 := by
      calc |truncSol ℱ W P T a σ x₀ M s ω - truncSol ℱ W P T a σ x₀ M u ω| ^ 4
          = (|truncSol ℱ W P T a σ x₀ M s ω - truncSol ℱ W P T a σ x₀ M u ω| ^ 2) ^ 2 := by ring
        _ = ((truncSol ℱ W P T a σ x₀ M s ω - truncSol ℱ W P T a σ x₀ M u ω) ^ 2) ^ 2 := by
            rw [sq_abs]
        _ = (truncSol ℱ W P T a σ x₀ M s ω - truncSol ℱ W P T a σ x₀ M u ω) ^ 4 := by ring
    have hw4 : (wienerInt ℱ W P T σ M s.toNNReal ω - wienerInt ℱ W P T σ M u.toNNReal ω) ^ 4 =
        |wienerInt ℱ W P T σ M s.toNNReal ω - wienerInt ℱ W P T σ M u.toNNReal ω| ^ 4 := by
      calc (wienerInt ℱ W P T σ M s.toNNReal ω - wienerInt ℱ W P T σ M u.toNNReal ω) ^ 4
          = ((wienerInt ℱ W P T σ M s.toNNReal ω -
              wienerInt ℱ W P T σ M u.toNNReal ω) ^ 2) ^ 2 := by ring
        _ = (|wienerInt ℱ W P T σ M s.toNNReal ω -
              wienerInt ℱ W P T σ M u.toNNReal ω| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |wienerInt ℱ W P T σ M s.toNNReal ω -
              wienerInt ℱ W P T σ M u.toNNReal ω| ^ 4 := by ring
    rw [habs4, hdiff_eq]
    have hadd4 := add_pow_four_le (∫ r in u..s, a r (truncSol ℱ W P T a σ x₀ M r ω))
      (wienerInt ℱ W P T σ M s.toNNReal ω - wienerInt ℱ W P T σ M u.toNNReal ω)
    dsimp only [dom_inc]
    linarith
  have hinc_aesm : AEStronglyMeasurable
      (fun ω ↦ |truncSol ℱ W P T a σ x₀ M s ω - truncSol ℱ W P T a σ x₀ M u ω| ^ 4) P :=
    ((((stronglyMeasurable_truncSol hW ha hσ x₀ M hs.1 hs.2).mono (ℱ.le s.toNNReal)).sub
      ((stronglyMeasurable_truncSol hW ha hσ x₀ M hu.1 hu.2).mono
        (ℱ.le u.toNNReal))).norm.pow 4).aestronglyMeasurable
  have hinc_int : Integrable
      (fun ω ↦ |truncSol ℱ W P T a σ x₀ M s ω - truncSol ℱ W P T a σ x₀ M u ω| ^ 4) P :=
    hdom_inc_int.mono' hinc_aesm (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt_inc ω)
  refine ⟨hinc_int, (integral_mono hinc_int hdom_inc_int hpt_inc).trans ?_⟩
  have hd1 : Integrable (fun ω ↦ 8 * C₁ ^ 4 * (s - u) ^ 3 *
      (8 * (s - u) + 8 * ∫ r in u..s, |truncSol ℱ W P T a σ x₀ M r ω| ^ 4)) P :=
    ((integrable_const (8 * (s - u))).add (hJus_int.const_mul 8)).const_mul _
  dsimp only [dom_inc]
  rw [integral_add hd1 (hΔW_int.const_mul 8), integral_const_mul,
    integral_add (integrable_const _) (hJus_int.const_mul 8), integral_const,
    integral_const_mul, integral_const_mul]
  simp only [probReal_univ, one_smul]
  have hsu0 : 0 ≤ s - u := sub_nonneg.mpr hus
  have hsuT : s - u ≤ T := by linarith [hu.1, hs.2]
  have hsu4 : (s - u) ^ 3 * (s - u) ≤ T ^ 2 * (s - u) ^ 2 := by
    have : (s - u) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hsu0 hsuT 2
    nlinarith [sq_nonneg (s - u)]
  have h1 : 8 * C₁ ^ 4 * (s - u) ^ 3 *
      (8 * (s - u) + 8 * ∫ ω, (∫ r in u..s, |truncSol ℱ W P T a σ x₀ M r ω| ^ 4) ∂P) ≤
      8 * C₁ ^ 4 * T ^ 2 * (8 + 8 * B_X4) * (s - u) ^ 2 := by
    have hle_j : 8 * (s - u) + 8 * ∫ ω, (∫ r in u..s, |truncSol ℱ W P T a σ x₀ M r ω| ^ 4) ∂P ≤
        (8 + 8 * B_X4) * (s - u) := by linarith [hJus_bd]
    have hB_nn : 0 ≤ 8 + 8 * B_X4 := by
      have : 0 ≤ B_X4 := by dsimp only [B_X4, B_W4]; positivity [ha.pos_T.le]
      linarith
    calc 8 * C₁ ^ 4 * (s - u) ^ 3 *
            (8 * (s - u) + 8 * ∫ ω, (∫ r in u..s, |truncSol ℱ W P T a σ x₀ M r ω| ^ 4) ∂P)
        ≤ 8 * C₁ ^ 4 * (s - u) ^ 3 * ((8 + 8 * B_X4) * (s - u)) :=
          mul_le_mul_of_nonneg_left hle_j (by positivity)
      _ = 8 * C₁ ^ 4 * (8 + 8 * B_X4) * ((s - u) ^ 3 * (s - u)) := by ring
      _ ≤ 8 * C₁ ^ 4 * (8 + 8 * B_X4) * (T ^ 2 * (s - u) ^ 2) :=
          mul_le_mul_of_nonneg_left hsu4 (by positivity)
      _ = 8 * C₁ ^ 4 * T ^ 2 * (8 + 8 * B_X4) * (s - u) ^ 2 := by ring
  have h2 : 8 * ∫ ω, |wienerInt ℱ W P T σ M s.toNNReal ω -
      wienerInt ℱ W P T σ M u.toNNReal ω| ^ 4 ∂P ≤
      24 * (C₂ * (1 + T)) ^ 4 * (s - u) ^ 2 := by
    have hrew : 8 * (3 * ((C₂ * (1 + T)) ^ 2 * (s - u)) ^ 2) =
        24 * (C₂ * (1 + T)) ^ 4 * (s - u) ^ 2 := by ring
    linarith [mul_le_mul_of_nonneg_left hΔW_bd (by norm_num : (0 : ℝ) ≤ 8)]
  have hK : 8 * C₁ ^ 4 * T ^ 2 * (8 + 8 * B_X4) + 24 * (C₂ * (1 + T)) ^ 4 ≤ K₄ :=
    le_max_right _ _
  calc _ ≤ (8 * C₁ ^ 4 * T ^ 2 * (8 + 8 * B_X4) + 24 * (C₂ * (1 + T)) ^ 4) * (s - u) ^ 2 := by
        linarith
    _ ≤ K₄ * (s - u) ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg _)

/-- General `L^p` (`2 ≤ p`, `[PPMSLS]` Lemma 1) uniform `O((s - u)^(p/2))` increment bound for
`truncSol` on `[0, T]`, independent of `M : ℕ` and `δ`. -/
theorem integral_rpow_truncSol_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) {p : ℝ} (hp : 2 ≤ p) :
    ∃ K_p : ℝ, 0 < K_p ∧ ∀ M : ℕ, ∀ u ∈ Icc 0 T, ∀ s ∈ Icc 0 T, u ≤ s →
      Integrable (fun ω ↦ |truncSol ℱ W P T a σ x₀ M s ω -
        truncSol ℱ W P T a σ x₀ M u ω| ^ p) P ∧
      ∫ ω, |truncSol ℱ W P T a σ x₀ M s ω - truncSol ℱ W P T a σ x₀ M u ω| ^ p ∂P ≤
        K_p * (s - u) ^ (p / 2) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨K_p, hK_pos, hK⟩ := lemma_sol_regularity_trunc_lp hW ha hσ x₀ hp
  refine ⟨K_p, hK_pos, fun M u hu s hs hus ↦ ⟨?_, ?_⟩⟩
  · have hmem := (memLp_truncSol_lp hW ha hσ x₀ M hp1 hs).sub
      (memLp_truncSol_lp hW ha hσ x₀ M hp1 hu)
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  · simpa [abs_of_nonneg (sub_nonneg.mpr hus)] using hK M u hu s hs

/-- General `L^p` (`2 ≤ p`, `[PPMSLS]` Lemma 1) `O((s - u)^(p/2))` increment bound for `sol` on
`[0, T]`. -/
theorem integral_rpow_sol_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) {p : ℝ} (hp : 2 ≤ p) :
    ∃ K_p : ℝ, 0 < K_p ∧ ∀ u ∈ Icc 0 T, ∀ s ∈ Icc 0 T, u ≤ s →
      Integrable (fun ω ↦ |sol ℱ W P T a σ x₀ s ω - sol ℱ W P T a σ x₀ u ω| ^ p) P ∧
      ∫ ω, |sol ℱ W P T a σ x₀ s ω - sol ℱ W P T a σ x₀ u ω| ^ p ∂P ≤
        K_p * (s - u) ^ (p / 2) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨K_p, hK_pos, hK⟩ := lemma_sol_regularity_inf_lp hW ha hσ x₀ hp
  refine ⟨K_p, hK_pos, fun u hu s hs hus ↦ ⟨?_, ?_⟩⟩
  · have hmem := (memLp_sol_lp hW ha hσ x₀ hp1 hs).sub (memLp_sol_lp hW ha hσ x₀ hp1 hu)
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  · simpa [abs_of_nonneg (sub_nonneg.mpr hus)] using hK u hu s hs

end TruncSolFourthMoment

end Papers.arxiv_2303_13171

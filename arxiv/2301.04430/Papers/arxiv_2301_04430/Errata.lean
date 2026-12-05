module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parikshit Hegde, Gustavo de Veciana, Aryan
   Mokhtari, "Network Adaptive Federated Learning: Congestion and Lossy Compression",
   arXiv:2301.04430 (v1), https://arxiv.org/abs/2301.04430. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04430.FluidTail

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.Order.OrderClosed

/-!
# Counterexamples and Errata Disproofs for NAC-FL in `arXiv:2301.04430v1`

Formal counterexamples demonstrating the exact gaps in the NAC-FL and FFW statements and proofs of
`arXiv:2301.04430v1` (documented in `README.md#formalization-notes`), constructed on genuine
canonical carriers and
satisfying all standing hypotheses of each source statement under standard Lean axioms.

## Main declarations

- **Assumption 3 non-strictness (`ass:comm_delay` vs. 1C1NS/MCMNS)**:
  `erratum_commDelay_strictness_1c1ns`.
- **Assumption 5 radial condition insufficiency (`ass:unique_stationary` vs. MCMNS)**:
  `erratum_radialUniqueStationary_mcmns`.
- **Upper-frontier extreme points without chord bound (`prop:mcmns_equiv`)**:
  `erratum_mcmns_equiv_without_chord`.
- **Appendix B CMT unbounded-tail continuity gap (`th:asympt_opt` proof)**:
  `erratum_asympt_opt_unbounded_tail_cmt`.

## Source correspondence

- `ass:comm_delay` (`main.tex` L387–390), `prop:constr_det_pol_opt` (L1674–1688),
  `prop:1c1ns_equiv` (L1703–1717), `prop:mcmns_det_opt` (L1938–1954),
  `prop:opt_delay_convexity` (L1966–2017): `erratum_commDelay_strictness_1c1ns`.
- `ass:unique_stationary` (L617–624), `prop:unique_stationary` (L1119–1126),
  `prop:mcmns_quasiconv` (L2032–2057), `prop:mcmns_t_local_eq_global` (L2123–2156):
  `erratum_radialUniqueStationary_mcmns`.
- `prop:mcmns_equiv` (`main.tex` L2060–2074): `erratum_mcmns_equiv_without_chord`.
- `th:asympt_opt` Appendix B CMT proof step (`main.tex` L1194–1205):
  `erratum_asympt_opt_unbounded_tail_cmt` (while full unbounded-tail `th:asympt_opt` is proved
  directly in `FluidTail.lean` via `nacfl_asymptotic_optimality`).

## Formalization notes

All theorems in this module explicitly exhibit counterexamples to the unrepaired NAC-FL/FFW
statements and proof steps in `arXiv:2301.04430v1`; see `README.md#formalization-notes`,
`ErrataFedCOM.lean`, and
`ErrataStationary.lean`.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_04430

open Finset Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

/-! ### Shared Witness Helpers -/

private lemma errorSuffStatAssump_ten :
    ErrorSuffStatAssump 1 1 (euclideanClientNorm 1) (fun q ↦ q + 10) where
  hm := Nat.zero_lt_one
  hq_max := zero_lt_one
  hN := monotoneNorm_euclideanClientNorm 1
  h_pos := by norm_num
  h_cont := continuousOn_id.add continuousOn_const
  h_mono := fun x _ y _ hxy ↦ by dsimp only; linarith

private lemma markovNetworkAssump_fin1 :
    MarkovNetworkAssump (Fin 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) := by
  have hsto : ProbabilityTheory.IsStochasticMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    ProbabilityTheory.isStochasticMatrix_one
  have hprim : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsPrimitive :=
    ⟨hsto.nonneg, 1, Nat.zero_lt_one, fun i j ↦ by
      fin_cases i; fin_cases j; simp⟩
  obtain ⟨hirred, haper⟩ := (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp hprim
  refine ⟨inferInstance, hsto, hirred, haper, ⟨fun _ ↦ zero_le_one, by simp⟩, ?_⟩
  rw [isStationaryMeasure_iff]
  ext v; fin_cases v; simp

private lemma markovNetworkAssump_fin2 :
    MarkovNetworkAssump (Fin 2) Matrix.flipChainFinTwo (fun _ ↦ 1 / 2) := by
  have hsto := Matrix.isStochasticMatrix_flipChainFinTwo
  have hprim : (Matrix.flipChainFinTwo).IsPrimitive :=
    ⟨hsto.nonneg, 1, Nat.zero_lt_one, fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.flipChainFinTwo_apply]⟩
  obtain ⟨hirred, haper⟩ := (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp hprim
  refine ⟨inferInstance, hsto, hirred, haper,
    ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩, ?_⟩
  rw [isStationaryMeasure_iff]
  ext v
  fin_cases v <;>
    norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.flipChainFinTwo_apply]

private lemma euclideanClientNorm_fin1_eq {x : Fin 1 → ℝ} (hx : 0 ≤ x 0) :
    euclideanClientNorm 1 x = x 0 := by
  rw [euclideanClientNorm_eq_sqrt_sum, Fin.sum_univ_one, Real.sqrt_sq hx]

private lemma scalarInv_one_add_ten {y : ℝ} (hy : y ∈ Set.Icc (10 : ℝ) 11) :
    scalarInv 1 (fun q ↦ q + 10) y = y - 10 := by
  have hmem : y - 10 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h := scalarInv_apply_self (q_max := 1) (h := fun q ↦ q + 10)
    zero_le_one (fun x _ y _ hxy ↦ by dsimp only; linarith) hmem
  simpa using h

private lemma rVecSet_ten_mem {r : Fin 1 → ℝ}
    (hr : r ∈ RVecSet 1 (fun q ↦ q + 10) 1) : r 0 ∈ Set.Icc (10 : ℝ) 11 := by
  have h' := hr 0
  dsimp only at h'
  exact ⟨by linarith [h'.1], by linarith [h'.2]⟩

private lemma rMin_ten_fin1 : rMin (euclideanClientNorm 1) (fun q ↦ q + 10) = 10 := by
  rw [rMin_def, euclideanClientNorm_fin1_eq (by norm_num)]; norm_num

private lemma rMax_ten_fin1 : rMax (euclideanClientNorm 1) (fun q ↦ q + 10) 1 = 11 := by
  rw [rMax_def, euclideanClientNorm_fin1_eq (by norm_num)]; norm_num

private lemma convex_halfSpace_pairDot (u : ℝ × ℝ) (c : ℝ) :
    Convex ℝ {v : ℝ × ℝ | c ≤ pairDot u v} := by
  intro x hx y hy a b ha hb hab
  change c ≤ pairDot u (a • x + b • y)
  rw [pairDot_add_right, pairDot_smul_right, pairDot_smul_right]
  change c ≤ pairDot u x at hx
  change c ≤ pairDot u y at hy
  calc c = (a + b) * c := by rw [hab, one_mul]
    _ = a * c + b * c := by ring
    _ ≤ a * pairDot u x + b * pairDot u y :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private lemma strictConvexOn_quad_rVecSet (a b c : ℝ) (hc : 0 < c) :
    StrictConvexOn ℝ (RVecSet 1 (fun q ↦ q + 10) 1)
      (fun r ↦ a + b * (r 0 - 10) + c * (r 0 - 10) ^ 2) := by
  refine ⟨convex_rVecSet 1 (fun q ↦ q + 10) 1, fun r₁ _ r₂ _ hne u v hu hv huv ↦ ?_⟩
  have hne0 : r₁ 0 ≠ r₂ 0 :=
    fun h0 ↦ hne (funext fun j ↦ by rw [Fin.eq_zero j]; exact h0)
  have hpos : 0 < u * v * c * (r₁ 0 - r₂ 0) ^ 2 :=
    mul_pos (mul_pos (mul_pos hu hv) hc) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne0))
  have hid : u * (a + b * (r₁ 0 - 10) + c * (r₁ 0 - 10) ^ 2) +
      v * (a + b * (r₂ 0 - 10) + c * (r₂ 0 - 10) ^ 2) -
      (a + b * (u * r₁ 0 + v * r₂ 0 - 10) + c * (u * r₁ 0 + v * r₂ 0 - 10) ^ 2) =
      u * v * c * (r₁ 0 - r₂ 0) ^ 2 := by
    rw [show v = 1 - u by linarith]
    ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change _ < u * _ + v * _
  linarith

private lemma tildeT_fin2_c2_and_radial (a₀ b₀ c₀ a₁ b₁ c₁ : ℝ)
    (d_dur : (Fin 1 → ℝ) → Fin 2 → ℝ)
    (hd0 : ∀ q : Fin 1 → ℝ, d_dur q 0 = a₀ + b₀ * q 0 + c₀ * q 0 ^ 2)
    (hd1 : ∀ q : Fin 1 → ℝ, d_dur q 1 = a₁ + b₁ * q 0 + c₁ * q 0 ^ 2)
    (hrad_pos : ∀ x y : ℝ, x ∈ Set.Icc (10 : ℝ) 11 → y ∈ Set.Icc (10 : ℝ) 11 →
      0 < (a₀ + b₀ * (x - 10) + c₀ * (x - 10) ^ 2 +
            (a₁ + b₁ * (y - 10) + c₁ * (y - 10) ^ 2)) +
          x * (b₀ + 2 * c₀ * (x - 10)) + y * (b₁ + 2 * c₁ * (y - 10))) :
    ContDiffOn ℝ 2 (tildeT (euclideanClientNorm 1) (fun q ↦ q + 10) 1 d_dur (fun _ ↦ 1 / 2))
        (RPolicyBox (Fin 2) 1 (fun q ↦ q + 10) 1) ∧
      RadialUniqueStationaryAssump (Fin 2) 1 1 (euclideanClientNorm 1) (fun q ↦ q + 10) d_dur
        (fun _ ↦ 1 / 2) := by
  let h : ℝ → ℝ := fun q ↦ q + 10
  let N := euclideanClientNorm 1
  let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let S := RPolicyBox (Fin 2) 1 h 1
  let c0 : (Fin 2 → Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 1 → ℝ) 0)
  let c1 : (Fin 2 → Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 1 → ℝ) 1)
  let P₀ : ℝ → ℝ := fun x ↦ a₀ + b₀ * (x - 10) + c₀ * (x - 10) ^ 2
  let P₁ : ℝ → ℝ := fun y ↦ a₁ + b₁ * (y - 10) + c₁ * (y - 10) ^ 2
  let P₀' : ℝ → ℝ := fun x ↦ b₀ + 2 * c₀ * (x - 10)
  let P₁' : ℝ → ℝ := fun y ↦ b₁ + 2 * c₁ * (y - 10)
  let F : (Fin 2 → Fin 1 → ℝ) → ℝ := fun r ↦
    (1 / 4 : ℝ) * ((c0 r + c1 r) * (P₀ (c0 r) + P₁ (c1 r)))
  have heq : Set.EqOn (tildeT N h 1 d_dur μ) F S := fun r hr ↦ by
    have hr0 : r 0 0 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hr 0 0; dsimp only [h] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hr1 : r 1 0 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hr 1 0; dsimp only [h] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    rw [tildeT_eq_on_rPolicyBox errorSuffStatAssump_ten d_dur μ hr, Fin.sum_univ_two,
      Fin.sum_univ_two]
    rw [euclideanClientNorm_fin1_eq (by linarith [hr0.1]),
      euclideanClientNorm_fin1_eq (by linarith [hr1.1])]
    rw [hd0, hd1, vecInv_apply, vecInv_apply, scalarInv_one_add_ten hr0,
      scalarInv_one_add_ten hr1]
    dsimp only [F, P₀, P₁, c0, c1, μ]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    ring
  have hF_c2 : ContDiff ℝ 2 F := by
    have hP0 : ContDiff ℝ 2 (fun r ↦ P₀ (c0 r)) :=
      (contDiff_const.add (contDiff_const.mul (c0.contDiff.sub contDiff_const))).add
        (contDiff_const.mul ((c0.contDiff.sub contDiff_const).pow 2))
    have hP1 : ContDiff ℝ 2 (fun r ↦ P₁ (c1 r)) :=
      (contDiff_const.add (contDiff_const.mul (c1.contDiff.sub contDiff_const))).add
        (contDiff_const.mul ((c1.contDiff.sub contDiff_const).pow 2))
    exact contDiff_const.mul ((c0.contDiff.add c1.contDiff).mul (hP0.add hP1))
  let g (r : Fin 2 → Fin 1 → ℝ) : (Fin 2 → Fin 1 → ℝ) →L[ℝ] ℝ :=
    (1 / 4 : ℝ) • ((P₀ (c0 r) + P₁ (c1 r)) • (c0 + c1) +
      (c0 r + c1 r) • (P₀' (c0 r) • c0 + P₁' (c1 r) • c1))
  have hderiv : ∀ r ∈ S, HasFDerivAt F (g r) r := fun r _ ↦ by
    have h0sub : HasFDerivAt (fun w ↦ c0 w - 10) c0 r := c0.hasFDerivAt.sub_const (10 : ℝ)
    have h1sub : HasFDerivAt (fun w ↦ c1 w - 10) c1 r := c1.hasFDerivAt.sub_const (10 : ℝ)
    have h0sq : HasFDerivAt (fun w ↦ (c0 w - 10) ^ 2) ((2 * (c0 r - 10)) • c0) r := by
      have h := h0sub.pow 2
      simpa [pow_one] using h
    have h1sq : HasFDerivAt (fun w ↦ (c1 w - 10) ^ 2) ((2 * (c1 r - 10)) • c1) r := by
      have h := h1sub.pow 2
      simpa [pow_one] using h
    have hP0_d : HasFDerivAt (fun w ↦ P₀ (c0 w)) (P₀' (c0 r) • c0) r := by
      have h := ((hasFDerivAt_const a₀ r).add (h0sub.const_mul b₀)).add (h0sq.const_mul c₀)
      refine h.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul, zero_add, P₀']
      ring
    have hP1_d : HasFDerivAt (fun w ↦ P₁ (c1 w)) (P₁' (c1 r) • c1) r := by
      have h := ((hasFDerivAt_const a₁ r).add (h1sub.const_mul b₁)).add (h1sq.const_mul c₁)
      refine h.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul, zero_add, P₁']
      ring
    have hmul := (c0 + c1).hasFDerivAt.mul (hP0_d.add hP1_d)
    have htot := hmul.const_mul (1 / 4 : ℝ)
    refine htot.congr_fderiv ?_
    ext v
    simp only [g, smul_apply, add_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hne : ∀ r ∈ S, g r r ≠ 0 := fun r hr ↦ by
    have hr0 : r 0 0 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hr 0 0; dsimp only [h] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hr1 : r 1 0 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hr 1 0; dsimp only [h] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hsum : 0 < c0 r + c1 r := by
      dsimp only [c0, c1]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
      linarith [hr0.1, hr1.1]
    have hinner := hrad_pos (c0 r) (c1 r) hr0 hr1
    have hval : g r r = (1 / 4 : ℝ) * ((c0 r + c1 r) *
        ((P₀ (c0 r) + P₁ (c1 r)) + c0 r * P₀' (c0 r) + c1 r * P₁' (c1 r))) := by
      simp only [g, smul_apply, add_apply, smul_eq_mul]
      ring
    rw [hval]
    have hpos_val : 0 < (1 / 4 : ℝ) * ((c0 r + c1 r) *
        ((P₀ (c0 r) + P₁ (c1 r)) + c0 r * P₀' (c0 r) + c1 r * P₁' (c1 r))) :=
      mul_pos (by norm_num) (mul_pos hsum hinner)
    exact hpos_val.ne'
  refine ⟨hF_c2.contDiffOn.congr heq, ?_⟩
  exact radialUniqueStationaryAssump_of_fderiv_ne_zero (by norm_num : h 0 < h 1) heq hderiv hne

/-! ### 1. Assumption 3 (`ass:comm_delay`) Non-Strictness Counterexample -/

/-- Counterexample showing that Assumption 3 (`CommDelayAssump`, non-strict convexity and
non-strict coordinatewise monotonicity) is insufficient for the strict conclusions claimed in
`prop:constr_det_pol_opt` (`main.tex` L1674–1688), `prop:1c1ns_equiv` (L1703–1717),
`prop:mcmns_det_opt` (L1938–1954), and `prop:opt_delay_convexity` (L1966–2017): all standing
assumptions (including `ContDiffOn ℝ 2 tildeT`, `RadialUniqueStationaryAssump`, and
`StrictPseudoconvexStationaryAssump`) hold on a 1C1NS instance, yet `optDelayCurve` is affine (not
strictly convex), `(21 / 2, optDelayCurve (21 / 2))` is a non-extreme point of `convFeasibleSet`,
and a non-constant stochastic policy ties the constrained deterministic optimum. -/
theorem erratum_commDelay_strictness_1c1ns :
    ∃ (q_max : ℝ) (N : (Fin 1 → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin 1 → ℝ) → Fin 1 → ℝ)
      (M : Matrix (Fin 1) (Fin 1) ℝ) (μ : Fin 1 → ℝ),
      ErrorSuffStatAssump 1 q_max N h ∧
      CommDelayAssump 1 q_max h d_dur ∧
      MarkovNetworkAssump (Fin 1) M μ ∧
      ContDiffOn ℝ 2 (tildeT N h q_max d_dur μ) (RPolicyBox (Fin 1) 1 h q_max) ∧
      RadialUniqueStationaryAssump (Fin 1) 1 q_max N h d_dur μ ∧
      StrictPseudoconvexStationaryAssump (Fin 1) 1 q_max N h d_dur μ ∧
      ¬ StrictConvexOn ℝ (Set.Icc (rMin N h) (rMax N h q_max)) (optDelayCurve q_max N h d_dur μ) ∧
      ((21 / 2, optDelayCurve q_max N h d_dur μ (21 / 2)) ∈ convFeasibleSet q_max N h d_dur μ ∧
        (21 / 2, optDelayCurve q_max N h d_dur μ (21 / 2)) ∉
          (convFeasibleSet q_max N h d_dur μ).extremePoints ℝ) ∧
      ∃ P : Measure (Fin 1 → Fin 1 → ℝ),
        IsProbabilityMeasure P ∧
        P {π | IsStationaryPolicy q_max π} = 1 ∧
        ∫ π', tildeR N h μ π' ∂P = 21 / 2 ∧
        (∀ rv₀ : Fin 1 → Fin 1 → ℝ,
          ¬ ((fun π' c ↦ vecMap h (π' c)) =ᵐ[P] Function.const _ rv₀)) ∧
        ∀ π : Fin 1 → Fin 1 → ℝ, IsStationaryPolicy q_max π → tildeR N h μ π = 21 / 2 →
          ¬ (tildeD d_dur μ π < ∫ π', tildeD d_dur μ π' ∂P) ∧
          ¬ (tildeR N h μ π * tildeD d_dur μ π <
            (∫ π', tildeR N h μ π' ∂P) * (∫ π', tildeD d_dur μ π' ∂P)) := by
  let q_max : ℝ := 1
  let N := euclideanClientNorm 1
  let h : ℝ → ℝ := fun q ↦ q + 10
  let d_dur : (Fin 1 → ℝ) → Fin 1 → ℝ := fun q _ ↦ 20 - q 0
  let M : Matrix (Fin 1) (Fin 1) ℝ := 1
  let μ : Fin 1 → ℝ := fun _ ↦ 1
  have hass := errorSuffStatAssump_ten
  have hM := markovNetworkAssump_fin1
  have hN1 : ∀ v : Fin 1 → ℝ, N v = |v 0| := fun v ↦ by
    dsimp only [N]
    rw [euclideanClientNorm_eq_sqrt_sum, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
  have hd_form (c : Fin 1) {r : Fin 1 → ℝ} (hr : r ∈ RVecSet 1 h q_max) :
      d_dur (vecInv q_max h r) c = 30 - r 0 := by
    have hr0 : r 0 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hr 0; dsimp only [h, q_max] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    dsimp only [d_dur]
    rw [vecInv_apply, scalarInv_one_add_ten hr0]
    ring
  have hd : CommDelayAssump 1 q_max h d_dur := by
    refine ⟨⟨19, 20, by norm_num, by norm_num, fun q hq _ ↦ ?_⟩, fun _ ↦ ?_, fun _ ↦ ?_,
        fun c r₁ hr₁ r₂ hr₂ hle ↦ ?_⟩
    · have hq0 := (mem_compVecSet_iff.mp hq) 0
      dsimp only [d_dur]
      exact ⟨by linarith [hq0.2], by linarith [hq0.1]⟩
    · dsimp only [d_dur]
      exact (continuous_const.sub (continuous_apply 0)).continuousOn
    · refine ⟨convex_rVecSet 1 h q_max, fun r₁ hr₁ r₂ hr₂ a b ha hb hab ↦ ?_⟩
      have hmid : a • r₁ + b • r₂ ∈ RVecSet 1 h q_max :=
        (convex_rVecSet 1 h q_max) hr₁ hr₂ ha hb hab
      dsimp only
      rw [hd_form 0 hr₁, hd_form 0 hr₂, hd_form 0 hmid]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    · rw [hd_form c hr₁, hd_form c hr₂]
      linarith [hle 0]
  let c00 : (Fin 1 → Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 1 → ℝ) 0)
  let F : (Fin 1 → Fin 1 → ℝ) → ℝ := fun r ↦ c00 r * (30 - c00 r)
  let gF (r : Fin 1 → Fin 1 → ℝ) : (Fin 1 → Fin 1 → ℝ) →L[ℝ] ℝ :=
    (30 - 2 * c00 r) • c00
  have heq : Set.EqOn (tildeT N h q_max d_dur μ) F (RPolicyBox (Fin 1) 1 h q_max) := fun r hr ↦ by
    have hr0 : r 0 0 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hr 0 0
      dsimp only [h, q_max] at h'
      exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    rw [tildeT_eq_on_rPolicyBox hass d_dur μ hr, Fin.sum_univ_one, Fin.sum_univ_one]
    rw [euclideanClientNorm_fin1_eq (by linarith [hr0.1]), hd_form 0 (hr 0)]
    dsimp only [F, c00, μ]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, one_mul]
  have hF_c2 : ContDiff ℝ 2 F :=
    c00.contDiff.mul (contDiff_const.sub c00.contDiff)
  have hC2 : ContDiffOn ℝ 2 (tildeT N h q_max d_dur μ) (RPolicyBox (Fin 1) 1 h q_max) :=
    hF_c2.contDiffOn.congr heq
  have hderiv : ∀ r ∈ RPolicyBox (Fin 1) 1 h q_max, HasFDerivAt F (gF r) r := fun r _ ↦ by
    have hsub : HasFDerivAt (fun w ↦ 30 - c00 w) (-c00) r := c00.hasFDerivAt.const_sub 30
    have hmul := c00.hasFDerivAt.mul hsub
    refine hmul.congr_fderiv ?_
    ext v
    simp only [gF, add_apply, neg_apply, smul_apply, smul_eq_mul]
    ring
  have hne : ∀ r ∈ RPolicyBox (Fin 1) 1 h q_max, gF r r ≠ 0 := fun r hr ↦ by
    have hr0 : r 0 0 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hr 0 0
      dsimp only [h, q_max] at h'
      exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hc : c00 r ∈ Set.Icc (10 : ℝ) 11 := by simpa [c00] using hr0
    have hpos : 0 < c00 r * (30 - 2 * c00 r) := by nlinarith [hc.1, hc.2]
    change (30 - 2 * c00 r) * c00 r ≠ 0
    linarith
  have hrad : RadialUniqueStationaryAssump (Fin 1) 1 q_max N h d_dur μ :=
    radialUniqueStationaryAssump_of_fderiv_ne_zero (by norm_num [h]) heq hderiv hne
  have hstat : StrictPseudoconvexStationaryAssump (Fin 1) 1 q_max N h d_dur μ :=
    strictPseudoconvexStationaryAssump_of_radial_1c1ns hass hC2 hrad
  have hrmin : rMin N h = 10 := rMin_ten_fin1
  have hrmax : rMax N h q_max = 11 := rMax_ten_fin1
  have hcurve {r : ℝ} (hr : r ∈ Set.Icc (10 : ℝ) 11) :
      optDelayCurve q_max N h d_dur μ r = 30 - r := by
    rw [optDelayCurve_subsingleton hass hN1 (0 : Fin 1) rfl
      ⟨by linarith [hr.1], by linarith [hr.2]⟩]
    dsimp only [d_dur]
    rw [scalarInv_one_add_ten hr]
    ring
  have hnot_scvx : ¬ StrictConvexOn ℝ (Set.Icc (rMin N h) (rMax N h q_max))
      (optDelayCurve q_max N h d_dur μ) := fun hsc ↦ by
    have hlt := hsc.2 (by rw [hrmin, hrmax]; norm_num : (10 : ℝ) ∈ Set.Icc _ _)
      (by rw [hrmin, hrmax]; norm_num : (11 : ℝ) ∈ Set.Icc _ _) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlt
    rw [show (1 / 2 : ℝ) * 10 + (1 / 2 : ℝ) * 11 = 21 / 2 by ring,
      hcurve (by norm_num), hcurve (by norm_num), hcurve (by norm_num)] at hlt
    norm_num at hlt
  let π₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let π₁ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hπ₀ : IsStationaryPolicy q_max π₀ := fun _ _ ↦ by norm_num [π₀, q_max]
  have hπ₁ : IsStationaryPolicy q_max π₁ := fun _ _ ↦ by norm_num [π₁, q_max]
  have hp₀_eq : (tildeR N h μ π₀, tildeD d_dur μ π₀) = (10, 20) := by
    ext
    · rw [tildeR_apply, Fin.sum_univ_one]
      dsimp only [μ, N, h, π₀]
      rw [one_mul, euclideanClientNorm_fin1_eq (by norm_num), vecMap_apply]; norm_num
    · rw [tildeD_apply, Fin.sum_univ_one]; simp [π₀, d_dur, μ]
  have hp₁_eq : (tildeR N h μ π₁, tildeD d_dur μ π₁) = (11, 19) := by
    ext
    · rw [tildeR_apply, Fin.sum_univ_one]
      dsimp only [μ, N, h, π₁]
      rw [one_mul, euclideanClientNorm_fin1_eq (by norm_num), vecMap_apply]; norm_num
    · rw [tildeD_apply, Fin.sum_univ_one]; simp [π₁, d_dur, μ]; norm_num
  have hp₀_mem : ((10 : ℝ), (20 : ℝ)) ∈ convFeasibleSet q_max N h d_dur μ :=
    subset_convFeasibleSet _ _ _ _ _ ⟨π₀, hπ₀, hp₀_eq.symm⟩
  have hp₁_mem : ((11 : ℝ), (19 : ℝ)) ∈ convFeasibleSet q_max N h d_dur μ :=
    subset_convFeasibleSet _ _ _ _ _ ⟨π₁, hπ₁, hp₁_eq.symm⟩
  have hmid_val : optDelayCurve q_max N h d_dur μ (21 / 2) = 39 / 2 := by
    rw [hcurve (by norm_num)]; norm_num
  have hmid_mem : (21 / 2, optDelayCurve q_max N h d_dur μ (21 / 2)) ∈
      convFeasibleSet q_max N h d_dur μ := by
    refine subset_convFeasibleSet _ _ _ _ _ (optDelayCurve_mem_feasibleSet hass hd hM ?_)
    rw [hrmin, hrmax]; norm_num
  have hmid_not_ext : (21 / 2, optDelayCurve q_max N h d_dur μ (21 / 2)) ∉
      (convFeasibleSet q_max N h d_dur μ).extremePoints ℝ := fun hext ↦ by
    have hseg : (21 / 2, optDelayCurve q_max N h d_dur μ (21 / 2)) ∈
        openSegment ℝ ((10 : ℝ), (20 : ℝ)) ((11 : ℝ), (19 : ℝ)) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [hmid_val]; ext <;> simp <;> norm_num
    have heq0 := hext.2 hp₀_mem hp₁_mem hseg
    have h1 : (10 : ℝ) = 21 / 2 := congrArg Prod.fst heq0
    norm_num at h1
  let P : Measure (Fin 1 → Fin 1 → ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac π₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac π₁
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  have hP_supp : P {π | IsStationaryPolicy q_max π} = 1 := by
    simp only [P, add_apply, smul_apply, smul_eq_mul, mul_one,
      Measure.dirac_apply_of_mem (a := π₀) (s := {π | IsStationaryPolicy q_max π}) hπ₀,
      Measure.dirac_apply_of_mem (a := π₁) (s := {π | IsStationaryPolicy q_max π}) hπ₁]
    exact ENNReal.add_halves 1
  have hint_fn (f : (Fin 1 → Fin 1 → ℝ) → ℝ) :
      ∫ π', f π' ∂P = (1 / 2 : ℝ) * f π₀ + (1 / 2 : ℝ) * f π₁ := by
    have hi₀ : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac π₀) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hi₁ : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac π₁) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [integral_add_measure hi₀ hi₁, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    simp [smul_eq_mul]
  have hPR : ∫ π', tildeR N h μ π' ∂P = 21 / 2 := by
    have hp0 : tildeR N h μ π₀ = 10 := by simpa using congrArg Prod.fst hp₀_eq
    have hp1 : tildeR N h μ π₁ = 11 := by simpa using congrArg Prod.fst hp₁_eq
    rw [hint_fn, hp0, hp1]; norm_num
  have hPD : ∫ π', tildeD d_dur μ π' ∂P = 39 / 2 := by
    have hp0 : tildeD d_dur μ π₀ = 20 := by simpa using congrArg Prod.snd hp₀_eq
    have hp1 : tildeD d_dur μ π₁ = 19 := by simpa using congrArg Prod.snd hp₁_eq
    rw [hint_fn, hp0, hp1]; norm_num
  have hnot_const : ∀ rv₀ : Fin 1 → Fin 1 → ℝ,
      ¬ ((fun π' c ↦ vecMap h (π' c)) =ᵐ[P] Function.const _ rv₀) := fun rv₀ hae ↦ by
    rw [Filter.EventuallyEq, ae_iff] at hae
    dsimp only [Function.const] at hae
    have hpt (π' : Fin 1 → Fin 1 → ℝ) (hpos : (0 : ℝ≥0∞) < P {π'}) :
        (fun c ↦ vecMap h (π' c)) = rv₀ := by
      by_contra hneq
      have hle : P {π'} ≤ P {π | (fun c ↦ vecMap h (π c)) ≠ rv₀} :=
        measure_mono (Set.singleton_subset_iff.mpr hneq)
      rw [hae, nonpos_iff_eq_zero] at hle
      exact hpos.ne' hle
    have h0_pos : (0 : ℝ≥0∞) < P {π₀} := by
      dsimp only [P]
      rw [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton π₀),
        smul_eq_mul, mul_one]
      exact lt_of_lt_of_le (by simp) le_self_add
    have h1_pos : (0 : ℝ≥0∞) < P {π₁} := by
      simp only [P, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton π₁),
        smul_eq_mul, mul_one]
      exact lt_of_lt_of_le (by simp) le_add_self
    have hv0 := congrFun (congrFun (hpt π₀ h0_pos) 0) 0
    have hv1 := congrFun (congrFun (hpt π₁ h1_pos) 0) 0
    simp only [vecMap_apply, π₀, π₁, h] at hv0 hv1
    linarith
  refine ⟨q_max, N, h, d_dur, M, μ, hass, hd, hM, hC2, hrad, hstat, hnot_scvx,
    ⟨hmid_mem, hmid_not_ext⟩, P, hP_prob, hP_supp, hPR, hnot_const, fun π hπ hR ↦ ?_⟩
  have hπ0 : 0 ≤ h (π 0 0) := (hass.h_pos.trans_le (hass.vecMap_mem_rVecSet (hπ 0) 0).1).le
  have hR_eq : π 0 0 + 10 = 21 / 2 := by
    rw [tildeR_apply, Fin.sum_univ_one] at hR
    dsimp only [μ, N, h] at hR
    rw [one_mul, euclideanClientNorm_fin1_eq (by dsimp; exact hπ0), vecMap_apply] at hR
    exact hR
  have hD_eq : tildeD d_dur μ π = 39 / 2 := by
    rw [tildeD_apply, Fin.sum_univ_one]
    dsimp only [d_dur, μ]; linarith
  rw [hR, hD_eq, hPR, hPD]
  constructor <;> norm_num

/-! ### 2. Assumption 5 (`ass:unique_stationary`) Insufficiency in MCMNS -/

/-- Counterexample showing that the literal radial condition `RadialUniqueStationaryAssump`
(Assumption 5, `main.tex` L617–624) does not imply strict quasiconvexity of `tildeT` or
`optWctCurve` (`prop:mcmns_quasiconv`, L2032–2057), nor uniqueness of the one-sided derivative
stationary point (`prop:mcmns_t_local_eq_global`, L2123–2156), nor uniqueness of the FFW fixed
point (`prop:unique_stationary`, L1119–1126) in the MCMNS setting (`C = Fin 2`, `m = 1`). -/
theorem erratum_radialUniqueStationary_mcmns :
    ∃ (q_max : ℝ) (N : (Fin 1 → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin 1 → ℝ) → Fin 2 → ℝ)
      (M : Matrix (Fin 2) (Fin 2) ℝ) (μ : Fin 2 → ℝ),
      ErrorSuffStatAssump 1 q_max N h ∧
      StrictCommDelayAssump 1 q_max h d_dur ∧
      MarkovNetworkAssump (Fin 2) M μ ∧
      ContDiffOn ℝ 2 (tildeT N h q_max d_dur μ) (RPolicyBox (Fin 2) 1 h q_max) ∧
      RadialUniqueStationaryAssump (Fin 2) 1 q_max N h d_dur μ ∧
      (∃ x₁ x₂ : ℝ × ℝ, x₁ ≠ x₂ ∧
        IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ) x₁ ∧
        IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ) x₂) ∧
      (∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧
        r₁ ∈ Set.Icc (rMin N h) (rMax N h q_max) ∧
        r₂ ∈ Set.Icc (rMin N h) (rMax N h q_max) ∧
        (optWctLeftDeriv q_max N h d_dur μ r₁ ≤ 0 ∧
          0 ≤ optWctRightDeriv q_max N h d_dur μ r₁) ∧
        (optWctLeftDeriv q_max N h d_dur μ r₂ ≤ 0 ∧
          0 ≤ optWctRightDeriv q_max N h d_dur μ r₂)) ∧
      ¬ StrictQuasiconvexOn ℝ (RPolicyBox (Fin 2) 1 h q_max) (tildeT N h q_max d_dur μ) ∧
      ¬ StrictQuasiconvexOn ℝ (Set.Icc (rMin N h) (rMax N h q_max))
          (optWctCurve q_max N h d_dur μ) := by
  let q_max : ℝ := 1
  let N := euclideanClientNorm 1
  let h : ℝ → ℝ := fun q ↦ q + 10
  let d_dur : (Fin 1 → ℝ) → Fin 2 → ℝ := fun q c ↦
    if c = 0 then (151 / 10 : ℝ) - q 0 + q 0 ^ 2 / 100
    else 5 - q 0 / 10 + q 0 ^ 2 / 100
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.flipChainFinTwo
  let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hass := errorSuffStatAssump_ten
  have hM := markovNetworkAssump_fin2
  have hd_form (c : Fin 2) {r : Fin 1 → ℝ} (hr : r ∈ RVecSet 1 h q_max) :
      d_dur (vecInv q_max h r) c =
        if c = 0 then (151 / 10 : ℝ) - (r 0 - 10) + (r 0 - 10) ^ 2 / 100
        else 5 - (r 0 - 10) / 10 + (r 0 - 10) ^ 2 / 100 := by
    have hr0 : r 0 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hr 0; dsimp only [h, q_max] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    dsimp only [d_dur]
    rw [vecInv_apply, scalarInv_one_add_ten hr0]
  have hd : StrictCommDelayAssump 1 q_max h d_dur := by
    refine StrictCommDelayAssump.mk' ⟨4, 16, by norm_num, by norm_num, fun q hq c ↦ ?_⟩ ?_ ?_ ?_
    · have hq0 := (mem_compVecSet_iff.mp hq) 0
      dsimp only [d_dur]
      split_ifs <;> exact ⟨by nlinarith [hq0.1, hq0.2], by nlinarith [hq0.1, hq0.2]⟩
    · intro c
      by_cases hc : c = 0
      · simp only [d_dur, hc, ↓reduceIte]
        exact ((continuous_const.sub (continuous_apply 0)).add
          (((continuous_apply 0).pow 2).div_const 100)).continuousOn
      · simp only [d_dur, hc, ↓reduceIte]
        exact ((continuous_const.sub ((continuous_apply 0).div_const 10)).add
          (((continuous_apply 0).pow 2).div_const 100)).continuousOn
    · intro c
      fin_cases c
      · have hsc := strictConvexOn_quad_rVecSet (151 / 10) (-1) (1 / 100) (by norm_num)
        refine hsc.congr fun r hr ↦ ?_
        change _ = d_dur (vecInv q_max h r) 0
        simp only [hd_form 0 hr, ↓reduceIte]; ring
      · have hsc := strictConvexOn_quad_rVecSet 5 (-1 / 10) (1 / 100) (by norm_num)
        refine hsc.congr fun r hr ↦ ?_
        change _ = d_dur (vecInv q_max h r) 1
        simp only [hd_form 1 hr, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte]; ring
    · intro c r₁ hr₁ r₂ hr₂ hle hne
      have hr₁0 : r₁ 0 ∈ Set.Icc (10 : ℝ) 11 := rVecSet_ten_mem hr₁
      have hr₂0 : r₂ 0 ∈ Set.Icc (10 : ℝ) 11 := rVecSet_ten_mem hr₂
      have hne0 : r₁ 0 ≠ r₂ 0 :=
        fun h0 ↦ hne (funext fun j ↦ by rw [Fin.eq_zero j]; exact h0)
      have hlt0 : r₁ 0 < r₂ 0 := lt_of_le_of_ne (hle 0) hne0
      rw [hd_form c hr₁, hd_form c hr₂]
      split_ifs <;> nlinarith [hr₁0.1, hr₁0.2, hr₂0.1, hr₂0.2, hlt0]
  obtain ⟨hC2, hrad⟩ := tildeT_fin2_c2_and_radial (151 / 10) (-1) (1 / 100) 5 (-1 / 10) (1 / 100)
    d_dur (fun q ↦ by simp [d_dur]; ring)
    (fun q ↦ by
      have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
      simp [d_dur, h10]; ring)
    fun x y hx hy ↦ by
      nlinarith [hx.1, hx.2, hy.1, hy.2, sq_nonneg (x - 10), sq_nonneg (y - 10)]
  have hfeq {π : Fin 2 → Fin 1 → ℝ} (hπ : IsStationaryPolicy q_max π) :
      tildeR N h μ π = 10 + (π 0 0 + π 1 0) / 2 ∧
      tildeD d_dur μ π =
        (201 / 10 - π 0 0 + π 0 0 ^ 2 / 100 - π 1 0 / 10 + π 1 0 ^ 2 / 100) / 2 := by
    have h00 := hπ 0 0
    have h10 := hπ 1 0
    have hneq : ((1 : Fin 2) = 0) ↔ False := by decide
    constructor
    · dsimp only [N]
      rw [tildeR_apply, Fin.sum_univ_two,
        euclideanClientNorm_fin1_eq (by simp only [vecMap_apply]; dsimp only [h]; linarith [h00.1]),
        euclideanClientNorm_fin1_eq (by simp only [vecMap_apply]; dsimp only [h]; linarith [h10.1])]
      simp only [vecMap_apply]; dsimp only [h, μ]; ring
    · rw [tildeD_apply, Fin.sum_univ_two]
      dsimp only [d_dur, μ]; simp only [hneq, ↓reduceIte]; ring
  let π₁ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
  let π₂ : Fin 2 → Fin 1 → ℝ := fun c _ ↦ if c = 0 then 1 else 0
  have hπ₁ : IsStationaryPolicy q_max π₁ := fun _ _ ↦ by norm_num [π₁, q_max]
  have hπ₂ : IsStationaryPolicy q_max π₂ := fun c _ ↦ by fin_cases c <;> norm_num [π₂, q_max]
  let x₁ : ℝ × ℝ := (10, 201 / 20)
  let x₂ : ℝ × ℝ := (21 / 2, 1911 / 200)
  have hx₁_eq : (tildeR N h μ π₁, tildeD d_dur μ π₁) = x₁ := by
    obtain ⟨h1, h2⟩ := hfeq hπ₁
    ext <;> [rw [h1]; rw [h2]] <;> norm_num [π₁, x₁]
  have hx₂_eq : (tildeR N h μ π₂, tildeD d_dur μ π₂) = x₂ := by
    obtain ⟨h1, h2⟩ := hfeq hπ₂
    have hneq : ((1 : Fin 2) = 0) ↔ False := by decide
    ext <;> [rw [h1]; rw [h2]] <;> simp [π₂, hneq, x₂] <;> norm_num
  have hfp₁ : IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ) x₁ := by
    refine ⟨subset_convFeasibleSet _ _ _ _ _ ⟨π₁, hπ₁, hx₁_eq.symm⟩, ?_⟩
    have hsub : convFeasibleSet q_max N h d_dur μ ⊆
        {v : ℝ × ℝ | pairDot (gradProdObj x₁) x₁ ≤ pairDot (gradProdObj x₁) v} := by
      refine convexHull_min ?_ (convex_halfSpace_pairDot (gradProdObj x₁) _)
      rintro _ ⟨π, hπ, rfl⟩
      obtain ⟨hR, hD⟩ := hfeq hπ
      have h00 := hπ 0 0
      have h10 := hπ 1 0
      simp only [Set.mem_ofPred_eq, pairDot_apply, gradProdObj_apply, x₁]
      rw [hR, hD]
      nlinarith [h00.1, h00.2, h10.1, h10.2, sq_nonneg (π 0 0), sq_nonneg (π 1 0)]
    exact fun v hv ↦ hsub hv
  have hfp₂ : IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ) x₂ := by
    refine ⟨subset_convFeasibleSet _ _ _ _ _ ⟨π₂, hπ₂, hx₂_eq.symm⟩, ?_⟩
    have hsub : convFeasibleSet q_max N h d_dur μ ⊆
        {v : ℝ × ℝ | pairDot (gradProdObj x₂) x₂ ≤ pairDot (gradProdObj x₂) v} := by
      refine convexHull_min ?_ (convex_halfSpace_pairDot (gradProdObj x₂) _)
      rintro _ ⟨π, hπ, rfl⟩
      obtain ⟨hR, hD⟩ := hfeq hπ
      have h00 := hπ 0 0
      have h10 := hπ 1 0
      set δ₀ := 1 - π 0 0
      set δ₁ := π 1 0
      have hδ₀ : 0 ≤ δ₀ := sub_nonneg.mpr h00.2
      have hδ₁ : 0 ≤ δ₁ := h10.1
      have hπ0_eq : π 0 0 = 1 - δ₀ := by dsimp [δ₀]; ring
      simp only [Set.mem_ofPred_eq, pairDot_apply, gradProdObj_apply, x₂]
      rw [hR, hD, hπ0_eq]
      nlinarith [sq_nonneg δ₀, sq_nonneg δ₁, hδ₀, hδ₁]
    exact fun v hv ↦ hsub hv
  have hx₁₂_ne : x₁ ≠ x₂ := fun heq ↦ by
    have h1 := congrArg Prod.fst heq; norm_num [x₁, x₂] at h1
  have hrmin : rMin N h = 10 := rMin_ten_fin1
  have hrmax : rMax N h q_max = 11 := rMax_ten_fin1
  have hr₁_Icc : (10 : ℝ) ∈ Set.Icc (rMin N h) (rMax N h q_max) := by
    rw [hrmin, hrmax]; norm_num
  have hr₂_Icc : (21 / 2 : ℝ) ∈ Set.Icc (rMin N h) (rMax N h q_max) := by
    rw [hrmin, hrmax]; norm_num
  have hderiv₁ : optWctLeftDeriv q_max N h d_dur μ 10 ≤ 0 ∧
      0 ≤ optWctRightDeriv q_max N h d_dur μ 10 := by
    rw [← isFFWFixedPoint_optDelayCurve_iff hass hd.commDelay hM hr₁_Icc]
    have h1 : x₁ = (10, optDelayCurve q_max N h d_dur μ 10) := by
      have hfp_eq := (eq_optDelayCurve_of_isFFWFixedPoint hass hd.commDelay hM hfp₁).2
      dsimp only [x₁] at hfp_eq ⊢
      exact hfp_eq
    rwa [← h1]
  have hderiv₂ : optWctLeftDeriv q_max N h d_dur μ (21 / 2) ≤ 0 ∧
      0 ≤ optWctRightDeriv q_max N h d_dur μ (21 / 2) := by
    rw [← isFFWFixedPoint_optDelayCurve_iff hass hd.commDelay hM hr₂_Icc]
    have h2 : x₂ = (21 / 2, optDelayCurve q_max N h d_dur μ (21 / 2)) := by
      have hfp_eq := (eq_optDelayCurve_of_isFFWFixedPoint hass hd.commDelay hM hfp₂).2
      dsimp only [x₂] at hfp_eq ⊢
      exact hfp_eq
    rwa [← h2]
  have hnot_sq_T : ¬ StrictQuasiconvexOn ℝ (RPolicyBox (Fin 2) 1 h q_max)
      (tildeT N h q_max d_dur μ) := fun hsq ↦ by
    let rv₁ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 10
    let rv₂ : Fin 2 → Fin 1 → ℝ := fun c _ ↦ if c = 0 then 11 else 10
    have hrv₁ : rv₁ ∈ RPolicyBox (Fin 2) 1 h q_max := fun _ _ ↦ by norm_num [rv₁, h, q_max]
    have hrv₂ : rv₂ ∈ RPolicyBox (Fin 2) 1 h q_max := fun c _ ↦ by
      fin_cases c <;> norm_num [rv₂, h, q_max]
    have hrv_ne : rv₁ ≠ rv₂ := fun heq ↦ by
      have h0 := congrFun (congrFun heq 0) 0; norm_num [rv₁, rv₂] at h0
    have hlt := hsq.2 hrv₁ hrv₂ hrv_ne (by norm_num : (0 : ℝ) < 49 / 50)
      (by norm_num : (0 : ℝ) < 1 / 50) (by norm_num)
    have hmid_box : ((49 / 50 : ℝ) • rv₁ + (1 / 50 : ℝ) • rv₂) ∈
        RPolicyBox (Fin 2) 1 h q_max :=
      (convex_rPolicyBox (Fin 2) 1 h q_max) hrv₁ hrv₂ (by norm_num) (by norm_num) (by norm_num)
    have hT_eval {rv : Fin 2 → Fin 1 → ℝ} (hrv : rv ∈ RPolicyBox (Fin 2) 1 h q_max) :
        tildeT N h q_max d_dur μ rv =
          (1 / 4 : ℝ) * ((rv 0 0 + rv 1 0) *
            ((151 / 10 - (rv 0 0 - 10) + (rv 0 0 - 10) ^ 2 / 100) +
             (5 - (rv 1 0 - 10) / 10 + (rv 1 0 - 10) ^ 2 / 100))) := by
      have hr0 : rv 0 0 ∈ Set.Icc (10 : ℝ) 11 := rVecSet_ten_mem (hrv 0)
      have hr1 : rv 1 0 ∈ Set.Icc (10 : ℝ) 11 := rVecSet_ten_mem (hrv 1)
      dsimp only [N]
      rw [tildeT_eq_on_rPolicyBox hass d_dur μ hrv, Fin.sum_univ_two, Fin.sum_univ_two,
        euclideanClientNorm_fin1_eq (by linarith [hr0.1]),
        euclideanClientNorm_fin1_eq (by linarith [hr1.1]), hd_form 0 (hrv 0), hd_form 1 (hrv 1)]
      have hneq : ((1 : Fin 2) = 0) ↔ False := by decide
      simp only [hneq, ↓reduceIte, μ]
      ring
    rw [hT_eval hmid_box, hT_eval hrv₁, hT_eval hrv₂] at hlt
    have hval1 : ((49 / 50 : ℝ) • rv₁ + (1 / 50 : ℝ) • rv₂) 0 0 = 501 / 50 := by
      simp [rv₁, rv₂]; norm_num
    have hval2 : ((49 / 50 : ℝ) • rv₁ + (1 / 50 : ℝ) • rv₂) 1 0 = 10 := by
      simp [rv₁, rv₂]; norm_num
    have hneq : ((1 : Fin 2) = 0) ↔ False := by decide
    rw [hval1, hval2] at hlt
    simp only [rv₁, rv₂, hneq, ↓reduceIte] at hlt
    norm_num at hlt
  have hnot_sq_t : ¬ StrictQuasiconvexOn ℝ (Set.Icc (rMin N h) (rMax N h q_max))
      (optWctCurve q_max N h d_dur μ) := fun hsq ↦ by
    have hlt := hsq.2 hr₁_Icc hr₂_Icc (by norm_num) (by norm_num : (0 : ℝ) < 49 / 50)
      (by norm_num : (0 : ℝ) < 1 / 50) (by norm_num)
    simp only [smul_eq_mul] at hlt
    have h10_le : optWctCurve q_max N h d_dur μ 10 ≤ 201 / 2 := by
      have hd_le := optDelayCurve_le_tildeD (N := N) hd.commDelay hM hπ₁
      have hx1_1 : tildeR N h μ π₁ = 10 := by simpa [x₁] using congrArg Prod.fst hx₁_eq
      have hx1_2 : tildeD d_dur μ π₁ = 201 / 20 := by simpa [x₁] using congrArg Prod.snd hx₁_eq
      rw [hx1_1, hx1_2] at hd_le
      rw [optWctCurve_apply]; linarith
    have h105_le : optWctCurve q_max N h d_dur μ (21 / 2) ≤ 40131 / 400 := by
      have hd_le := optDelayCurve_le_tildeD (N := N) hd.commDelay hM hπ₂
      have hx2_1 : tildeR N h μ π₂ = 21 / 2 := by simpa [x₂] using congrArg Prod.fst hx₂_eq
      have hx2_2 : tildeD d_dur μ π₂ = 1911 / 200 := by simpa [x₂] using congrArg Prod.snd hx₂_eq
      rw [hx2_1, hx2_2] at hd_le
      rw [optWctCurve_apply]; linarith
    have hmid_Icc : (1001 / 100 : ℝ) ∈ Set.Icc (rMin N h) (rMax N h q_max) := by
      rw [hrmin, hrmax]; norm_num
    obtain ⟨πm, hπm, hRm, hDm⟩ := exists_policy_optDelayCurve hass hd.commDelay hM hmid_Icc
    obtain ⟨hRm_eq, hDm_eq⟩ := hfeq hπm
    have hm0 := hπm 0 0
    have hm1 := hπm 1 0
    have hsum_u : πm 0 0 + πm 1 0 = 1 / 50 := by linarith [hRm, hRm_eq]
    have hDm_ge : 251 / 25 ≤ optDelayCurve q_max N h d_dur μ (1001 / 100) := by
      rw [← hDm, hDm_eq]
      nlinarith [hm0.1, hm1.1, sq_nonneg (πm 0 0), sq_nonneg (πm 1 0)]
    have h1001_ge : 251251 / 2500 ≤ optWctCurve q_max N h d_dur μ (1001 / 100) := by
      rw [optWctCurve_apply]; nlinarith
    rw [show (49 / 50 : ℝ) * 10 + (1 / 50 : ℝ) * (21 / 2) = 1001 / 100 by norm_num] at hlt
    have hmax_le : max (optWctCurve q_max N h d_dur μ 10)
        (optWctCurve q_max N h d_dur μ (21 / 2)) ≤ 201 / 2 :=
      max_le h10_le (by linarith)
    linarith
  exact ⟨q_max, N, h, d_dur, M, μ, hass, hd, hM, hC2, hrad,
    ⟨x₁, x₂, hx₁₂_ne, hfp₁, hfp₂⟩,
    ⟨10, 21 / 2, by norm_num, hr₁_Icc, hr₂_Icc, hderiv₁, hderiv₂⟩,
    hnot_sq_T, hnot_sq_t⟩

/-! ### 3. Failure of `prop:mcmns_equiv` Without the Chord Hypothesis -/

private def mcmnsChordDelay (q : Fin 1 → ℝ) (c : Fin 2) : ℝ :=
  if c = 0 then 90 - 3 * q 0 + q 0 ^ 2 else 10 - (11 / 10 : ℝ) * q 0 + q 0 ^ 2 / 2

private lemma mcmnsChordDelay_vecInv (c : Fin 2) {r : Fin 1 → ℝ}
    (hr : r ∈ RVecSet 1 (fun q ↦ q + 10) 1) :
    mcmnsChordDelay (vecInv 1 (fun q ↦ q + 10) r) c =
      if c = 0 then 90 - 3 * (r 0 - 10) + (r 0 - 10) ^ 2
      else 10 - (11 / 10 : ℝ) * (r 0 - 10) + (r 0 - 10) ^ 2 / 2 := by
  dsimp only [mcmnsChordDelay]
  rw [vecInv_apply, scalarInv_one_add_ten (rVecSet_ten_mem hr)]

private lemma strictCommDelay_mcmnsChord :
    StrictCommDelayAssump 1 1 (fun q ↦ q + 10) mcmnsChordDelay := by
  refine StrictCommDelayAssump.mk' ⟨9, 90, by norm_num, by norm_num, fun q hq c ↦ ?_⟩ ?_ ?_ ?_
  · have hq0 := (mem_compVecSet_iff.mp hq) 0
    dsimp only [mcmnsChordDelay]
    split_ifs <;> exact ⟨by nlinarith [hq0.1, hq0.2], by nlinarith [hq0.1, hq0.2]⟩
  · intro c
    by_cases hc : c = 0
    · simp only [mcmnsChordDelay, hc, ↓reduceIte]
      exact ((continuous_const.sub (continuous_const.mul (continuous_apply 0))).add
        ((continuous_apply 0).pow 2)).continuousOn
    · simp only [mcmnsChordDelay, hc, ↓reduceIte]
      exact ((continuous_const.sub (continuous_const.mul (continuous_apply 0))).add
        (((continuous_apply 0).pow 2).div_const 2)).continuousOn
  · intro c
    fin_cases c
    · have hsc := strictConvexOn_quad_rVecSet 90 (-3) 1 one_pos
      refine hsc.congr fun r hr ↦ ?_
      change _ = mcmnsChordDelay (vecInv 1 (fun q ↦ q + 10) r) 0
      simp only [mcmnsChordDelay_vecInv 0 hr, ↓reduceIte]; ring
    · have hsc := strictConvexOn_quad_rVecSet 10 (-11 / 10) (1 / 2) (by norm_num)
      refine hsc.congr fun r hr ↦ ?_
      change _ = mcmnsChordDelay (vecInv 1 (fun q ↦ q + 10) r) 1
      simp only [mcmnsChordDelay_vecInv 1 hr, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte]
      ring
  · intro c r₁ hr₁ r₂ hr₂ hle hne
    have hr₁0 := rVecSet_ten_mem hr₁
    have hr₂0 := rVecSet_ten_mem hr₂
    have hne0 : r₁ 0 ≠ r₂ 0 :=
      fun h0 ↦ hne (funext fun j ↦ by rw [Fin.eq_zero j]; exact h0)
    have hlt0 : r₁ 0 < r₂ 0 := lt_of_le_of_ne (hle 0) hne0
    rw [mcmnsChordDelay_vecInv c hr₁, mcmnsChordDelay_vecInv c hr₂]
    split_ifs <;> nlinarith [hr₁0.1, hr₁0.2, hr₂0.1, hr₂0.2, hlt0]

private lemma tilde_eq_mcmnsChord {π : Fin 2 → Fin 1 → ℝ} (hπ : IsStationaryPolicy 1 π) :
    tildeR (euclideanClientNorm 1) (fun q ↦ q + 10) (fun _ ↦ 1 / 2) π =
        10 + (π 0 0 + π 1 0) / 2 ∧
      tildeD mcmnsChordDelay (fun _ ↦ 1 / 2) π =
        (100 - 3 * π 0 0 + π 0 0 ^ 2 - (11 / 10 : ℝ) * π 1 0 + π 1 0 ^ 2 / 2) / 2 := by
  have h00 := hπ 0 0
  have h10 := hπ 1 0
  have hneq : ((1 : Fin 2) = 0) ↔ False := by decide
  constructor
  · rw [tildeR_apply, Fin.sum_univ_two,
      euclideanClientNorm_fin1_eq (by simp only [vecMap_apply]; linarith [h00.1]),
      euclideanClientNorm_fin1_eq (by simp only [vecMap_apply]; linarith [h10.1])]
    simp only [vecMap_apply]; ring
  · rw [tildeD_apply, Fin.sum_univ_two]
    dsimp only [mcmnsChordDelay]; simp only [hneq, ↓reduceIte]; ring

private lemma strictConvexOn_tildeT_mcmnsChord :
    StrictConvexOn ℝ (RPolicyBox (Fin 2) 1 (fun q ↦ q + 10) 1)
      (tildeT (euclideanClientNorm 1) (fun q ↦ q + 10) 1 mcmnsChordDelay (fun _ ↦ 1 / 2)) := by
  let h : ℝ → ℝ := fun q ↦ q + 10
  let N := euclideanClientNorm 1
  let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  refine ⟨convex_rPolicyBox (Fin 2) 1 h 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hmid : a • x + b • y ∈ RPolicyBox (Fin 2) 1 h 1 :=
    (convex_rPolicyBox (Fin 2) 1 h 1) hx hy ha.le hb.le hab
  have hT_eq {r : Fin 2 → Fin 1 → ℝ} (hr : r ∈ RPolicyBox (Fin 2) 1 h 1) :
      tildeT N h 1 mcmnsChordDelay μ r =
        (1 / 4 : ℝ) * ((20 + (r 0 0 - 10) + (r 1 0 - 10)) *
          (100 - 3 * (r 0 0 - 10) + (r 0 0 - 10) ^ 2 -
            (11 / 10 : ℝ) * (r 1 0 - 10) + (r 1 0 - 10) ^ 2 / 2)) := by
    have hr0 := rVecSet_ten_mem (hr 0)
    have hr1 := rVecSet_ten_mem (hr 1)
    rw [tildeT_eq_on_rPolicyBox errorSuffStatAssump_ten mcmnsChordDelay μ hr, Fin.sum_univ_two,
      Fin.sum_univ_two, euclideanClientNorm_fin1_eq (by linarith [hr0.1]),
      euclideanClientNorm_fin1_eq (by linarith [hr1.1]), mcmnsChordDelay_vecInv 0 (hr 0),
      mcmnsChordDelay_vecInv 1 (hr 1)]
    have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    simp only [h10, ↓reduceIte, μ]; ring
  rw [hT_eq hx, hT_eq hy, hT_eq hmid]
  set u₀ := x 0 0 - 10; set u₁ := x 1 0 - 10
  set w₀ := y 0 0 - 10; set w₁ := y 1 0 - 10
  have hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := rVecSet_ten_mem (hx 0); exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := rVecSet_ten_mem (hx 1); exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hw₀ : w₀ ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := rVecSet_ten_mem (hy 0); exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hw₁ : w₁ ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := rVecSet_ten_mem (hy 1); exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hne_uw : 0 < (u₀ - w₀) ^ 2 + (u₁ - w₁) ^ 2 := by
    by_contra! hle
    have h0 : u₀ - w₀ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u₁ - w₁)])
    have h1 : u₁ - w₁ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u₀ - w₀)])
    have h00 : x 0 0 = y 0 0 := by linarith [h0]
    have h10 : x 1 0 = y 1 0 := by linarith [h1]
    exact hxy (funext fun c ↦ funext fun j ↦ by
      fin_cases c <;> rw [Fin.eq_zero j]
      · exact h00
      · exact h10)
  set t : ℝ := (1 + a) / 3
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  set m₀ : ℝ := (1 - t) * w₀ + t * u₀
  set m₁ : ℝ := (1 - t) * w₁ + t * u₁
  have hm₀ : m₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hw₀.1, hu₀.1, ht.1, ht.2], by nlinarith [hw₀.2, hu₀.2, ht.1, ht.2]⟩
  have hm₁ : m₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hw₁.1, hu₁.1, ht.1, ht.2], by nlinarith [hw₁.2, hu₁.2, ht.1, ht.2]⟩
  set d₀ := u₀ - w₀; set d₁ := u₁ - w₁
  set G00 : ℝ := 34 + 6 * m₀ + 2 * m₁
  set G11 : ℝ := 178 / 10 + m₀ + 3 * m₁
  set G01 : ℝ := -41 / 10 + 2 * m₀ + m₁
  have hG00 : 34 ≤ G00 := by dsimp [G00]; linarith [hm₀.1, hm₁.1]
  have hG11 : 178 / 10 ≤ G11 := by dsimp [G11]; linarith [hm₀.1, hm₁.1]
  have hG01_abs : |2 * G01| ≤ 82 / 10 := by
    rw [abs_le]; dsimp [G01]; constructor <;> linarith [hm₀.1, hm₀.2, hm₁.1, hm₁.2]
  have hcross : -(41 / 10) * (d₀ ^ 2 + d₁ ^ 2) ≤ 2 * G01 * d₀ * d₁ := by
    have h1 : |2 * G01 * d₀ * d₁| ≤ (82 / 10) * |d₀ * d₁| := by
      rw [mul_assoc (2 * G01), abs_mul]
      exact mul_le_mul_of_nonneg_right hG01_abs (abs_nonneg _)
    have h2 : 2 * |d₀ * d₁| ≤ d₀ ^ 2 + d₁ ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|d₀| - |d₁|), sq_abs d₀, sq_abs d₁]
    linarith only [neg_le_abs (2 * G01 * d₀ * d₁), h1, h2]
  have hQ : 0 < G00 * d₀ ^ 2 + 2 * G01 * d₀ * d₁ + G11 * d₁ ^ 2 := by
    have hdiag : 34 * d₀ ^ 2 + (178 / 10) * d₁ ^ 2 ≤ G00 * d₀ ^ 2 + G11 * d₁ ^ 2 := by
      nlinarith only [sq_nonneg d₀, sq_nonneg d₁, hG00, hG11]
    linarith only [hdiag, hcross, hne_uw, sq_nonneg d₀, sq_nonneg d₁]
  have hcubic : a * ((20 + u₀ + u₁) *
        (100 - 3 * u₀ + u₀ ^ 2 - (11 / 10 : ℝ) * u₁ + u₁ ^ 2 / 2)) +
      b * ((20 + w₀ + w₁) *
        (100 - 3 * w₀ + w₀ ^ 2 - (11 / 10 : ℝ) * w₁ + w₁ ^ 2 / 2)) -
      ((20 + ((a * x 0 0 + b * y 0 0) - 10) + ((a * x 1 0 + b * y 1 0) - 10)) *
        (100 - 3 * ((a * x 0 0 + b * y 0 0) - 10) + ((a * x 0 0 + b * y 0 0) - 10) ^ 2 -
          (11 / 10 : ℝ) * ((a * x 1 0 + b * y 1 0) - 10) +
          ((a * x 1 0 + b * y 1 0) - 10) ^ 2 / 2)) =
      (a * b / 2) * (G00 * d₀ ^ 2 + 2 * G01 * d₀ * d₁ + G11 * d₁ ^ 2) := by
    have hb_eq : b = 1 - a := by linarith only [hab]
    have hx00 : x 0 0 = u₀ + 10 := by dsimp [u₀]; ring
    have hx10 : x 1 0 = u₁ + 10 := by dsimp [u₁]; ring
    have hy00 : y 0 0 = w₀ + 10 := by dsimp [w₀]; ring
    have hy10 : y 1 0 = w₁ + 10 := by dsimp [w₁]; ring
    rw [hb_eq, hx00, hx10, hy00, hy10]
    dsimp only [G00, G11, G01, d₀, d₁, m₀, m₁, t]
    ring
  have habQ : 0 < (a * b / 2) * (G00 * d₀ ^ 2 + 2 * G01 * d₀ * d₁ + G11 * d₁ ^ 2) :=
    mul_pos (div_pos (mul_pos ha hb) two_pos) hQ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change _ < a * ((1 / 4 : ℝ) * _) + b * ((1 / 4 : ℝ) * _)
  linarith only [hcubic, habQ]

private lemma mem_extremePoints_mcmnsChord :
    ((21 / 2 : ℝ), (497 / 10 : ℝ)) ∈
      (convFeasibleSet 1 (euclideanClientNorm 1) (fun q ↦ q + 10)
        mcmnsChordDelay (fun _ ↦ 1 / 2)).extremePoints ℝ := by
  let h : ℝ → ℝ := fun q ↦ q + 10
  let N := euclideanClientNorm 1
  let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let z : ℝ × ℝ := (21 / 2, 497 / 10)
  let πz : Fin 2 → Fin 1 → ℝ := fun c _ ↦ if c = 0 then 0 else 1
  have hπz : IsStationaryPolicy 1 πz := fun c _ ↦ by
    fin_cases c <;> simp [πz]
  have hz_mem : z ∈ convFeasibleSet 1 N h mcmnsChordDelay μ := by
    refine subset_convFeasibleSet _ _ _ _ _ ⟨πz, hπz, ?_⟩
    obtain ⟨h1, h2⟩ := tilde_eq_mcmnsChord hπz
    have hneq : ((1 : Fin 2) = 0) ↔ False := by decide
    ext <;> [rw [h1]; rw [h2]] <;> simp [πz, hneq, z] <;> norm_num
  let L : (ℝ × ℝ) → ℝ := fun p ↦ (13 / 10 : ℝ) * p.1 + p.2
  have hconv_sub (g : (ℝ × ℝ) → ℝ) (hg_aff : ∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
      g (a • x + b • y) = a * g x + b * g y)
      (hfeas : ∀ p ∈ feasibleSet 1 N h mcmnsChordDelay μ, g p ≤ 0) :
      ∀ p ∈ convFeasibleSet 1 N h mcmnsChordDelay μ, g p ≤ 0 := by
    suffices hsub : convFeasibleSet 1 N h mcmnsChordDelay μ ⊆ {p : ℝ × ℝ | g p ≤ 0} from
      fun p hp ↦ hsub hp
    refine convexHull_min hfeas ?_
    intro x hx y hy a b ha hb hab
    change g (a • x + b • y) ≤ 0
    rw [hg_aff x y a b hab]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
  have hfeas_ineq : ∀ p ∈ feasibleSet 1 N h mcmnsChordDelay μ,
      p.1 - z.1 ≤ (10 / 7 : ℝ) * (L z - L p) ∧ z.1 - p.1 ≤ (10 / 7 : ℝ) * (L z - L p) ∧
      p.2 - z.2 ≤ (30 / 7 : ℝ) * (L z - L p) ∧ z.2 - p.2 ≤ (30 / 7 : ℝ) * (L z - L p) := by
    rintro _ ⟨π, hπ, rfl⟩
    obtain ⟨hR, hD⟩ := tilde_eq_mcmnsChord hπ
    have h00 := hπ 0 0
    have h10 := hπ 1 0
    set u := π 0 0
    set δ := 1 - π 1 0
    have hu0 : 0 ≤ u := h00.1
    have hu1 : u ≤ 1 := h00.2
    have hδ0 : 0 ≤ δ := sub_nonneg.mpr h10.2
    have hδ1 : δ ≤ 1 := by linarith only [h10.1]
    have hπ1_eq : π 1 0 = 1 - δ := by dsimp [δ]; ring
    have hp1 : tildeR N h μ π - z.1 = (u - δ) / 2 := by
      rw [hR, hπ1_eq]; dsimp [z]; ring
    have hp2 : tildeD mcmnsChordDelay μ π - z.2 = (-3 * u + u ^ 2 + δ / 10 + δ ^ 2 / 2) / 2 := by
      rw [hD, hπ1_eq]; dsimp [z]; ring
    have hL_diff : L z - L (tildeR N h μ π, tildeD mcmnsChordDelay μ π) =
        ((17 / 10 - u) * u + (6 / 5 - δ / 2) * δ) / 2 := by
      have heq1 : L z - L (tildeR N h μ π, tildeD mcmnsChordDelay μ π) =
          -(13 / 10) * (tildeR N h μ π - z.1) - (tildeD mcmnsChordDelay μ π - z.2) := by
        dsimp [L]; ring
      rw [heq1, hp1, hp2]; ring
    have hL_ge : (7 / 20 : ℝ) * (u + δ) ≤
        L z - L (tildeR N h μ π, tildeD mcmnsChordDelay μ π) := by
      rw [hL_diff]; nlinarith only [hu0, hu1, hδ0, hδ1]
    have h1_ub : tildeR N h μ π - z.1 ≤ (u + δ) / 2 := by rw [hp1]; linarith only [hδ0]
    have h1_lb : z.1 - tildeR N h μ π ≤ (u + δ) / 2 := by
      rw [show z.1 - tildeR N h μ π = -(tildeR N h μ π - z.1) by ring, hp1]
      linarith only [hu0]
    have h2_ub : tildeD mcmnsChordDelay μ π - z.2 ≤ (3 / 2 : ℝ) * (u + δ) := by
      rw [hp2]; nlinarith only [hu0, hu1, hδ0, hδ1]
    have h2_lb : z.2 - tildeD mcmnsChordDelay μ π ≤ (3 / 2 : ℝ) * (u + δ) := by
      rw [show z.2 - tildeD mcmnsChordDelay μ π = -(tildeD mcmnsChordDelay μ π - z.2) by ring, hp2]
      nlinarith only [hu0, hu1, hδ0, hδ1]
    refine ⟨by linarith only [h1_ub, hL_ge], by linarith only [h1_lb, hL_ge],
      by linarith only [h2_ub, hL_ge], by linarith only [h2_lb, hL_ge]⟩
  have hhalf_bounds : ∀ p ∈ convFeasibleSet 1 N h mcmnsChordDelay μ,
      p.1 - z.1 ≤ (10 / 7 : ℝ) * (L z - L p) ∧ z.1 - p.1 ≤ (10 / 7 : ℝ) * (L z - L p) ∧
      p.2 - z.2 ≤ (30 / 7 : ℝ) * (L z - L p) ∧ z.2 - p.2 ≤ (30 / 7 : ℝ) * (L z - L p) := by
    intro p hp
    have hb1 := hconv_sub (fun q ↦ q.1 - z.1 - (10 / 7 : ℝ) * (L z - L q)) (fun x y a b hab ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, L]
      rw [show b = 1 - a by linarith only [hab]]; ring)
      (fun q hq ↦ sub_nonpos.mpr (hfeas_ineq q hq).1) p hp
    have hb2 := hconv_sub (fun q ↦ z.1 - q.1 - (10 / 7 : ℝ) * (L z - L q)) (fun x y a b hab ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, L]
      rw [show b = 1 - a by linarith only [hab]]; ring)
      (fun q hq ↦ sub_nonpos.mpr (hfeas_ineq q hq).2.1) p hp
    have hb3 := hconv_sub (fun q ↦ q.2 - z.2 - (30 / 7 : ℝ) * (L z - L q)) (fun x y a b hab ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, L]
      rw [show b = 1 - a by linarith only [hab]]; ring)
      (fun q hq ↦ sub_nonpos.mpr (hfeas_ineq q hq).2.2.1) p hp
    have hb4 := hconv_sub (fun q ↦ z.2 - q.2 - (30 / 7 : ℝ) * (L z - L q)) (fun x y a b hab ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, L]
      rw [show b = 1 - a by linarith only [hab]]; ring)
      (fun q hq ↦ sub_nonpos.mpr (hfeas_ineq q hq).2.2.2) p hp
    exact ⟨sub_nonpos.mp hb1, sub_nonpos.mp hb2, sub_nonpos.mp hb3, sub_nonpos.mp hb4⟩
  refine mem_extremePoints_iff_left.mpr ⟨hz_mem, fun x hx y hy ⟨a, b, ha, hb, hab, hseg⟩ ↦ ?_⟩
  have hx_b := hhalf_bounds x hx
  have hy_b := hhalf_bounds y hy
  have hLx_le : L x ≤ L z := by
    have h0 : 0 ≤ (10 / 7 : ℝ) * (L z - L x) := by linarith only [hx_b.1, hx_b.2.1]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h0 (by norm_num))
  have hLy_le : L y ≤ L z := by
    have h0 : 0 ≤ (10 / 7 : ℝ) * (L z - L y) := by linarith only [hy_b.1, hy_b.2.1]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h0 (by norm_num))
  have hL_seg : a * (L z - L x) + b * (L z - L y) = 0 := by
    have h1 : a * x.1 + b * y.1 = z.1 := congrArg Prod.fst hseg
    have h2 : a * x.2 + b * y.2 = z.2 := congrArg Prod.snd hseg
    dsimp only [L]
    linear_combination -(13 / 10 : ℝ) * h1 - h2 + (13 / 10 * z.1 + z.2) * hab
  have hLx_eq : L x = L z := by
    have ha_nn : 0 ≤ a * (L z - L x) := mul_nonneg ha.le (sub_nonneg.mpr hLx_le)
    have hb_nn : 0 ≤ b * (L z - L y) := mul_nonneg hb.le (sub_nonneg.mpr hLy_le)
    have ha_zero : a * (L z - L x) = 0 := by linarith only [hL_seg, ha_nn, hb_nn]
    exact (eq_of_sub_eq_zero ((mul_eq_zero.mp ha_zero).resolve_left ha.ne')).symm
  simp only [hLx_eq, sub_self, mul_zero] at hx_b
  change x = z
  exact Prod.ext (by linarith only [hx_b.1, hx_b.2.1]) (by linarith only [hx_b.2.2.1, hx_b.2.2.2])

/-- Counterexample refuting the unconditional 5-way equivalence `prop:mcmns_equiv`
(`main.tex` L2060–2074) when the upper-chord bound `hchord` fails: even when all standing
assumptions, `StrictCommDelayAssump`, `ContDiffOn ℝ 2 tildeT`, `RadialUniqueStationaryAssump`,
`StrictConvexOn ℝ (RPolicyBox ...) tildeT`, and `StrictPseudoconvexStationaryAssump` all hold, an
upper-boundary extreme point `z = (21 / 2, 497 / 10)` of `convFeasibleSet` satisfies V (`z ∈
extremePoints`), yet violates I, II (`(104 / 105) • z ∈ convFeasibleSet`), III, IV, and the
upper-chord bound `z.2 ≤ optDelayChord z.1`. -/
theorem erratum_mcmns_equiv_without_chord :
    ∃ (q_max : ℝ) (N : (Fin 1 → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin 1 → ℝ) → Fin 2 → ℝ)
      (M : Matrix (Fin 2) (Fin 2) ℝ) (μ : Fin 2 → ℝ) (z : ℝ × ℝ),
      ErrorSuffStatAssump 1 q_max N h ∧
      StrictCommDelayAssump 1 q_max h d_dur ∧
      MarkovNetworkAssump (Fin 2) M μ ∧
      ContDiffOn ℝ 2 (tildeT N h q_max d_dur μ) (RPolicyBox (Fin 2) 1 h q_max) ∧
      RadialUniqueStationaryAssump (Fin 2) 1 q_max N h d_dur μ ∧
      StrictConvexOn ℝ (RPolicyBox (Fin 2) 1 h q_max) (tildeT N h q_max d_dur μ) ∧
      StrictPseudoconvexStationaryAssump (Fin 2) 1 q_max N h d_dur μ ∧
      z ∈ (convFeasibleSet q_max N h d_dur μ).extremePoints ℝ ∧
      (¬ ∃ r ∈ Set.Icc (rMin N h) (rMax N h q_max),
        z = (r, optDelayCurve q_max N h d_dur μ r)) ∧
      (∃ α ∈ Set.Ioo (0 : ℝ) 1, α • z ∈ convFeasibleSet q_max N h d_dur μ) ∧
      (¬ ∀ d', (z.1, d') ∈ convFeasibleSet q_max N h d_dur μ → z.2 ≤ d') ∧
      (¬ ∀ d', (z.1, d') ∈ convFeasibleSet q_max N h d_dur μ → z.1 * z.2 ≤ z.1 * d') ∧
      optDelayChord q_max N h d_dur μ z.1 < z.2 := by
  let q_max : ℝ := 1
  let N := euclideanClientNorm 1
  let h : ℝ → ℝ := fun q ↦ q + 10
  let d_dur := mcmnsChordDelay
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.flipChainFinTwo
  let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let z : ℝ × ℝ := (21 / 2, 497 / 10)
  have hass := errorSuffStatAssump_ten
  have hd := strictCommDelay_mcmnsChord
  have hM := markovNetworkAssump_fin2
  obtain ⟨hC2, hrad⟩ := tildeT_fin2_c2_and_radial 90 (-3) 1 10 (-11 / 10) (1 / 2)
    d_dur (fun q ↦ by simp [d_dur, mcmnsChordDelay]; ring)
    (fun q ↦ by
      have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
      simp [d_dur, mcmnsChordDelay, h10]; ring)
    fun x y hx hy ↦ by
      nlinarith [hx.1, hx.2, hy.1, hy.2, sq_nonneg (x - 10), sq_nonneg (y - 10)]
  have hT_scvx := strictConvexOn_tildeT_mcmnsChord
  have hstat := StrictPseudoconvexStationaryAssump.of_strictConvexOn hT_scvx
  have hz_ext := mem_extremePoints_mcmnsChord
  let π_low : Fin 2 → Fin 1 → ℝ := fun c _ ↦ if c = 0 then 1 else 0
  let π_A : Fin 2 → Fin 1 → ℝ := fun c _ ↦ if c = 0 then 4 / 5 else 0
  let π_B : Fin 2 → Fin 1 → ℝ := fun c _ ↦ if c = 0 then 0 else 4 / 5
  have hπ_low : IsStationaryPolicy q_max π_low := fun c _ ↦ by
    fin_cases c <;> simp [π_low, q_max]
  have hπ_A : IsStationaryPolicy q_max π_A := fun c _ ↦ by
    fin_cases c <;> norm_num [π_A, q_max]
  have hπ_B : IsStationaryPolicy q_max π_B := fun c _ ↦ by
    fin_cases c <;> norm_num [π_B, q_max]
  have hlow_mem : (21 / 2, 49) ∈ convFeasibleSet q_max N h d_dur μ := by
    refine subset_convFeasibleSet _ _ _ _ _ ⟨π_low, hπ_low, ?_⟩
    obtain ⟨h1, h2⟩ := tilde_eq_mcmnsChord hπ_low
    have hneq : ((1 : Fin 2) = 0) ↔ False := by decide
    ext <;> [rw [h1]; rw [h2]] <;> simp [π_low, hneq] <;> norm_num
  have hA_mem : (52 / 5, 1228 / 25) ∈ convFeasibleSet q_max N h d_dur μ := by
    refine subset_convFeasibleSet _ _ _ _ _ ⟨π_A, hπ_A, ?_⟩
    obtain ⟨h1, h2⟩ := tilde_eq_mcmnsChord hπ_A
    have hneq : ((1 : Fin 2) = 0) ↔ False := by decide
    ext <;> [rw [h1]; rw [h2]] <;> simp [π_A, hneq] <;> norm_num
  have hB_mem : (52 / 5, 1243 / 25) ∈ convFeasibleSet q_max N h d_dur μ := by
    refine subset_convFeasibleSet _ _ _ _ _ ⟨π_B, hπ_B, ?_⟩
    obtain ⟨h1, h2⟩ := tilde_eq_mcmnsChord hπ_B
    have hneq : ((1 : Fin 2) = 0) ↔ False := by decide
    ext <;> [rw [h1]; rw [h2]] <;> simp [π_B, hneq] <;> norm_num
  have hnot_I : ¬ ∃ r ∈ Set.Icc (rMin N h) (rMax N h q_max),
      z = (r, optDelayCurve q_max N h d_dur μ r) := by
    rintro ⟨r, _, hzeq⟩
    have hr_eq : r = 21 / 2 := (congrArg Prod.fst hzeq).symm
    have hlow_d := optDelayCurve_le_of_mem_convFeasibleSet hass hd.commDelay hM hlow_mem
    have hz_d : optDelayCurve q_max N h d_dur μ (21 / 2) = 497 / 10 := by
      simpa [z, hr_eq] using (congrArg Prod.snd hzeq).symm
    dsimp only at hlow_d
    linarith only [hlow_d, hz_d]
  have hnot_II : ∃ α ∈ Set.Ioo (0 : ℝ) 1, α • z ∈ convFeasibleSet q_max N h d_dur μ := by
    refine ⟨104 / 105, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hcomb : (104 / 105 : ℝ) • z =
        (37 / 45 : ℝ) • (52 / 5, 1228 / 25) + (8 / 45 : ℝ) • (52 / 5, 1243 / 25) := by
      ext <;> simp [z] <;> norm_num
    rw [hcomb]
    exact (convex_convFeasibleSet q_max N h d_dur μ) hA_mem hB_mem
      (by norm_num) (by norm_num) (by norm_num)
  have hnot_III : ¬ ∀ d', (z.1, d') ∈ convFeasibleSet q_max N h d_dur μ → z.2 ≤ d' := fun hall ↦ by
    have hle := hall 49 hlow_mem
    dsimp only [z] at hle; norm_num at hle
  have hnot_IV : ¬ ∀ d', (z.1, d') ∈ convFeasibleSet q_max N h d_dur μ → z.1 * z.2 ≤ z.1 * d' :=
    fun hall ↦ by
      have hle := hall 49 hlow_mem
      dsimp only [z] at hle; norm_num at hle
  have hchord_lt : optDelayChord q_max N h d_dur μ z.1 < z.2 := by
    have hrmin : rMin N h = 10 := rMin_ten_fin1
    have hrmax : rMax N h q_max = 11 := rMax_ten_fin1
    let π_min : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
    let π_max : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    have hπ_min : IsStationaryPolicy q_max π_min := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
    have hπ_max : IsStationaryPolicy q_max π_max := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
    have hmin_le : optDelayCurve q_max N h d_dur μ (rMin N h) ≤ 50 := by
      obtain ⟨hR, hD⟩ := tilde_eq_mcmnsChord hπ_min
      have hd_le := optDelayCurve_le_tildeD (N := N) hd.commDelay hM hπ_min
      have hR_eq : tildeR N h μ π_min = rMin N h := by rw [hrmin, hR]; norm_num [π_min]
      have hD_eq : tildeD d_dur μ π_min = 50 := by rw [hD]; norm_num [π_min]
      rw [hR_eq, hD_eq] at hd_le
      exact hd_le
    have hmax_le : optDelayCurve q_max N h d_dur μ (rMax N h q_max) ≤ 487 / 10 := by
      obtain ⟨hR, hD⟩ := tilde_eq_mcmnsChord hπ_max
      have hd_le := optDelayCurve_le_tildeD (N := N) hd.commDelay hM hπ_max
      have hR_eq : tildeR N h μ π_max = rMax N h q_max := by rw [hrmax, hR]; norm_num [π_max]
      have hD_eq : tildeD d_dur μ π_max = 487 / 10 := by rw [hD]; norm_num [π_max]
      rw [hR_eq, hD_eq] at hd_le
      exact hd_le
    rw [hrmin] at hmin_le
    rw [hrmax] at hmax_le
    rw [optDelayChord_def, hrmin, hrmax]
    dsimp only [z]
    linarith only [hmin_le, hmax_le]
  exact ⟨q_max, N, h, d_dur, M, μ, z, hass, hd, hM, hC2, hrad, hT_scvx, hstat,
    hz_ext, hnot_I, hnot_II, hnot_III, hnot_IV, hchord_lt⟩

/-! ### 4. Appendix B CMT Continuity Failure in `th:asympt_opt` -/

/-- Counterexample showing that compact-horizon uniform convergence of continuous trajectories
inside the invariant box (as obtained from `prop:fluid_limit`) does not control the unbounded tail
`sup_{s > s_th} pairNorm (y k s - x_star)` invoked via Billingsley's Continuous Mapping Theorem in
the Appendix B proof of `th:asympt_opt` (`main.tex` L1194–1205). The full unbounded-tail claim
`th:asympt_opt` itself holds and is proved directly without this CMT step in
`FluidTail.lean` (`nacfl_asymptotic_optimality`). -/
theorem erratum_asympt_opt_unbounded_tail_cmt :
    ∃ (q_max : ℝ) (N : (Fin 1 → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin 1 → ℝ) → Fin 2 → ℝ)
      (M : Matrix (Fin 2) (Fin 2) ℝ) (μ : Fin 2 → ℝ) (x₀ : ℝ × ℝ)
      (K_box : Set (ℝ × ℝ)) (x : ℝ → ℝ × ℝ) (y : ℕ → ℝ → ℝ × ℝ) (ρ₀ : ℝ),
      ErrorSuffStatAssump 1 q_max N h ∧
      StrictCommDelayAssump 1 q_max h d_dur ∧
      MarkovNetworkAssump (Fin 2) M μ ∧
      StrictPseudoconvexStationaryAssump (Fin 2) 1 q_max N h d_dur μ ∧
      0 < x₀.1 ∧ 0 < x₀.2 ∧
      x₀ ∈ K_box ∧ convFeasibleSet q_max N h d_dur μ ⊆ K_box ∧
      IsFFWTrajectory q_max N h d_dur μ x₀ x (fun s ↦ ffwTarget q_max N h d_dur μ (x s)) ∧
      Tendsto x atTop (𝓝 (ffwStationaryPoint q_max N h d_dur μ)) ∧
      0 < ρ₀ ∧
      (∀ k : ℕ, Continuous (y k) ∧ y k 0 = x₀ ∧ ∀ s ≥ 0, y k s ∈ K_box) ∧
      (∀ T > 0, Tendsto (fun k ↦ ⨆ s ∈ Set.Icc 0 T, pairNorm (y k s - x s)) atTop (𝓝 0)) ∧
      (∀ s_th > 0, ∀ k : ℕ, ∃ s > s_th,
        ρ₀ < pairNorm (y k s - ffwStationaryPoint q_max N h d_dur μ)) := by
  obtain ⟨q_max, N, h, d_dur, M, μ, x₀, hass, hd, hM, hstat, hx₀1, hx₀2, _, _⟩ :=
    exists_nacfl_nonvacuous_instance
  obtain ⟨x, htraj⟩ := exists_isFFWTrajectory hass hd hM ⟨hx₀1, hx₀2⟩
  have hx_tend := tendsto_isFFWTrajectory_ffwStationaryPoint hass hd hM hstat ⟨hx₀1, hx₀2⟩ htraj
  obtain ⟨d_min, d_max, _, _, hdb⟩ := hd.commDelay.bounded_pos
  set r_lo := min x₀.1 (rMin N h)
  set r_hi := max x₀.1 (rMax N h q_max)
  set d_lo := min x₀.2 d_min
  set d_hi := max x₀.2 d_max
  let K_box : Set (ℝ × ℝ) := Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi
  have hK_conv : Convex ℝ K_box := (convex_Icc r_lo r_hi).prod (convex_Icc d_lo d_hi)
  have hx₀_box : x₀ ∈ K_box :=
    ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_left _ _, le_max_left _ _⟩⟩
  have hcf_box : convFeasibleSet q_max N h d_dur μ ⊆ K_box := by
    refine convexHull_min (fun _ hmem ↦ ?_) hK_conv
    rcases hmem with ⟨π, hπ, rfl⟩
    have hsum {lo hi : ℝ} {g : Fin 2 → ℝ} (hg : ∀ c, g c ∈ Set.Icc lo hi) :
        (∑ c : Fin 2, μ c * g c) ∈ Set.Icc lo hi :=
      ⟨(one_mul lo).symm.trans_le <| hM.sum_mu ▸ (Finset.sum_mul _ _ lo).trans_le
        (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hg c).1 (hM.mu_nonneg c)),
       (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hg c).2 (hM.mu_nonneg c)).trans_eq
        ((Finset.sum_mul _ _ hi).symm.trans (by rw [hM.sum_mu, one_mul]))⟩
    exact ⟨hsum fun c ↦ ⟨(min_le_right _ _).trans (hass.norm_vecMap_mem_Icc (hπ c)).1,
        (hass.norm_vecMap_mem_Icc (hπ c)).2.trans (le_max_right _ _)⟩,
      hsum fun c ↦ ⟨(min_le_right _ _).trans (hdb (π c) (hπ c) c).1,
        (hdb (π c) (hπ c) c).2.trans (le_max_right _ _)⟩⟩
  have hx_box : ∀ s ≥ 0, x s ∈ K_box := fun s hs ↦
    isFFWTrajectory_mem_box hass hM (min_le_right _ _) (le_max_right _ _)
      (fun q hq c ↦ ⟨(min_le_right _ _).trans (hdb q hq c).1,
        (hdb q hq c).2.trans (le_max_right _ _)⟩) hx₀_box htraj hs
  let π₀ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
  let π₁ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ q_max
  have hπ₀ : IsStationaryPolicy q_max π₀ := fun _ _ ↦ ⟨le_rfl, hass.hq_max.le⟩
  have hπ₁ : IsStationaryPolicy q_max π₁ := fun _ _ ↦ ⟨hass.hq_max.le, le_rfl⟩
  let p₀ : ℝ × ℝ := (tildeR N h μ π₀, tildeD d_dur μ π₀)
  let p₁ : ℝ × ℝ := (tildeR N h μ π₁, tildeD d_dur μ π₁)
  have hp₀ : p₀ ∈ convFeasibleSet q_max N h d_dur μ :=
    subset_convFeasibleSet _ _ _ _ _ ⟨π₀, hπ₀, rfl⟩
  have hp₁ : p₁ ∈ convFeasibleSet q_max N h d_dur μ :=
    subset_convFeasibleSet _ _ _ _ _ ⟨π₁, hπ₁, rfl⟩
  have hp_ne : p₀ ≠ p₁ := fun heq ↦ hass.rMin_lt_rMax.ne <| by
    have hR0 : p₀.1 = rMin N h := by
      dsimp only [p₀]
      rw [tildeR_apply]
      have hc : ∀ c : Fin 2, vecMap h (π₀ c) = fun _ ↦ h 0 := fun c ↦ by
        ext j; simp [vecMap_apply, π₀]
      simp_rw [hc, ← rMin_def, ← Finset.sum_mul, hM.sum_mu, one_mul]
    have hR1 : p₁.1 = rMax N h q_max := by
      dsimp only [p₁]
      rw [tildeR_apply]
      have hc : ∀ c : Fin 2, vecMap h (π₁ c) = fun _ ↦ h q_max := fun c ↦ by
        ext j; simp [vecMap_apply, π₁]
      simp_rw [hc, ← rMax_def, ← Finset.sum_mul, hM.sum_mu, one_mul]
    rw [← hR0, ← hR1]
    exact congrArg Prod.fst heq
  set x_star := ffwStationaryPoint q_max N h d_dur μ
  let p_far : ℝ × ℝ := if p₀ = x_star then p₁ else p₀
  have hp_far_cf : p_far ∈ convFeasibleSet q_max N h d_dur μ := by
    dsimp only [p_far]; split_ifs <;> assumption
  have hp_far_box : p_far ∈ K_box := hcf_box hp_far_cf
  have hp_far_ne : p_far ≠ x_star := by
    dsimp only [p_far]; split_ifs with h0
    · rw [← h0]; exact hp_ne.symm
    · exact h0
  set ρ₀ : ℝ := pairNorm (p_far - x_star) / 2
  have hρ₀_pos : 0 < ρ₀ := by
    have hpos : 0 < pairNorm (p_far - x_star) :=
      lt_of_le_of_ne (pairNorm_nonneg _) fun h0 ↦
        hp_far_ne (sub_eq_zero.mp (pairNorm_eq_zero_iff.mp h0.symm))
    exact div_pos hpos two_pos
  have htraj' := isFFWTrajectory_iff.mp htraj
  have hx_cont_Ici : ContinuousOn x (Set.Ici 0) := fun s hs ↦
    ((htraj'.2 s hs).1).continuousAt.continuousWithinAt
  let x_ext (s : ℝ) : ℝ × ℝ := x (max 0 s)
  have hx_ext_cont : Continuous x_ext :=
    hx_cont_Ici.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left 0 _
  let y (k : ℕ) (s : ℝ) : ℝ × ℝ :=
    if s ≤ (k : ℝ) + 1 then x_ext s
    else if s ≤ (k : ℝ) + 2 then
      (1 - (s - ((k : ℝ) + 1))) • x_ext ((k : ℝ) + 1) + (s - ((k : ℝ) + 1)) • p_far
    else p_far
  have hy_props : ∀ k : ℕ, Continuous (y k) ∧ y k 0 = x₀ ∧ ∀ s ≥ 0, y k s ∈ K_box := fun k ↦ by
    let tail : ℝ → ℝ × ℝ := fun s ↦
      if s ≤ (k : ℝ) + 2 then
        (1 - (s - ((k : ℝ) + 1))) • x_ext ((k : ℝ) + 1) + (s - ((k : ℝ) + 1)) • p_far
      else p_far
    have hseg_cont : Continuous (fun s : ℝ ↦
        (1 - (s - ((k : ℝ) + 1))) • x_ext ((k : ℝ) + 1) + (s - ((k : ℝ) + 1)) • p_far) :=
      ((continuous_const.sub (continuous_id.sub continuous_const)).smul continuous_const).add
        ((continuous_id.sub continuous_const).smul continuous_const)
    have htail_cont : Continuous tail :=
      hseg_cont.if_le continuous_const continuous_id continuous_const fun s hs ↦ by
        rw [hs, show ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 by ring, sub_self, zero_smul, zero_add,
          one_smul]
    have hy_cont : Continuous (y k) :=
      hx_ext_cont.if_le htail_cont continuous_id continuous_const fun s hs ↦ by
        have hle2 : (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
        simp only [hs, hle2, ↓reduceIte, sub_self, sub_zero, one_smul, zero_smul, add_zero]
    have hy0 : y k 0 = x₀ := by
      have h01 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      simp only [y, x_ext, h01, ↓reduceIte, max_eq_right le_rfl, htraj'.1]
    refine ⟨hy_cont, hy0, fun s hs ↦ ?_⟩
    dsimp only [y]
    split_ifs with h1 h2
    · dsimp only [x_ext]; rw [max_eq_right hs]; exact hx_box s hs
    · have hk1_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      have hx_mem : x_ext ((k : ℝ) + 1) ∈ K_box := by
        dsimp only [x_ext]; rw [max_eq_right hk1_nn]; exact hx_box _ hk1_nn
      exact hK_conv hx_mem hp_far_box (by linarith) (by linarith) (by ring)
    · exact hp_far_box
  have hy_unif : ∀ T > 0,
      Tendsto (fun k ↦ ⨆ s ∈ Set.Icc 0 T, pairNorm (y k s - x s)) atTop (𝓝 0) := by
    intro T _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈T⌉₊] with k hk
    have hT_le : T ≤ (k : ℝ) + 1 :=
      (Nat.le_ceil T).trans (le_trans (Nat.cast_le.mpr hk) (by linarith))
    symm
    have hzero_s (s : ℝ) : (⨆ (_ : s ∈ Set.Icc 0 T), pairNorm (y k s - x s)) = 0 := by
      by_cases hs : s ∈ Set.Icc 0 T
      · have hle : s ≤ (k : ℝ) + 1 := hs.2.trans hT_le
        have hy_eq : y k s = x s := by
          simp only [y, x_ext, hle, ↓reduceIte, max_eq_right hs.1]
        rw [ciSup_pos hs, hy_eq, sub_self, pairNorm_zero]
      · have : IsEmpty (s ∈ Set.Icc 0 T) := ⟨hs⟩
        exact Real.iSup_of_isEmpty _
    simp_rw [hzero_s]
    exact ciSup_const
  have hy_tail : ∀ s_th > 0, ∀ k : ℕ, ∃ s > s_th, ρ₀ < pairNorm (y k s - x_star) := by
    intro s_th _ k
    refine ⟨max (s_th + 1) ((k : ℝ) + 3), lt_of_lt_of_le (lt_add_one s_th) (le_max_left _ _), ?_⟩
    have h1 : ¬ max (s_th + 1) ((k : ℝ) + 3) ≤ (k : ℝ) + 1 :=
      not_le_of_gt (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    have h2 : ¬ max (s_th + 1) ((k : ℝ) + 3) ≤ (k : ℝ) + 2 :=
      not_le_of_gt (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    simp only [y, h1, h2, ↓reduceIte]
    dsimp only [ρ₀] at hρ₀_pos ⊢
    linarith only [hρ₀_pos]
  exact ⟨q_max, N, h, d_dur, M, μ, x₀, K_box, x, y, ρ₀, hass, hd, hM, hstat, hx₀1, hx₀2,
    hx₀_box, hcf_box, htraj, hx_tend, hρ₀_pos, hy_props, hy_unif, hy_tail⟩

end Papers.arxiv_2301_04430

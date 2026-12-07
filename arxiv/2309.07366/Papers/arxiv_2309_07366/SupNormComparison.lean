/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas T. Pfeffer, J. Darby Smith, William
   Severa, "Induced Distributions from Generalized Unfair Dice", arXiv:2309.07366 (v2),
   https://arxiv.org/abs/2309.07366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2309_07366.Defs
public import Papers.arxiv_2309_07366.SingleDie

/-!
# Sup-Norm Comparison with the Uniform Distribution

This module formalizes the sup-norm contraction analysis of `arXiv:2309.07366v2` (*Induced
Distributions from Generalized Unfair Dice* by Douglas T. Pfeffer, J. Darby Smith, and William
Severa), proved under standard Lean axioms.

## Main declarations

* `dieRecOpSub`, `dieIter`, `dieCdfUnit`, `dieRecOp_dieCdfUnit`: restriction of the piecewise-affine
  recursion operator to `boundaryUnitSet`, its iterates from the identity map, and the fixed-point
  property of the induced cumulative distribution function on `[0, 1]`.
* `lemma_contraction_piecewise`, `lemma_contraction_norm_le`, `lemma_contraction`: contraction
  estimate with Lipschitz constant `pMax p` on `boundaryUnitSet`.
* `dieRecOp_unique_fixedPoint`, `tendsto_iterate_dieRecOp`, `theorem_uniformcomp_tendsto`,
  `theorem_uniformcomp_bound`, `theorem_uniformcomp`: Banach fixed-point convergence of iterates
  and explicit sup-norm comparison bound against the uniform distribution.
* `exists_not_continuous_dieOperatorFun`, `exists_not_contracting_of_pMax_eq_one`: counterexamples
  demonstrating the necessity of the boundary conditions `f 0 = 0 ∧ f 1 = 1` and the non-degeneracy
  condition `HasSubunitWeights p` (`pMax p < 1`).

## Source correspondence

* `_e_comparisons.tex`

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_07366

open Filter Set
open scoped Topology unitInterval

/-! ### Restriction of the Recursion Operator, Iterates, and CDF on `[0, 1]` -/

section OperatorAndIterates

private lemma exists_fin_mem_Icc_div {q : ℕ} (hq : 0 < q) (x : I) :
    ∃ k : Fin q, (x : ℝ) ∈ Set.Icc ((k : ℝ) / q) (((k : ℝ) + 1) / q) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rcases eq_or_lt_of_le x.2.2 with hx1 | hx1
  · refine ⟨⟨q - 1, Nat.sub_one_lt hq.ne'⟩, ?_, ?_⟩
    · rw [hx1, Nat.cast_sub hq, Nat.cast_one, div_le_one hqR]
      linarith
    · rw [hx1, Nat.cast_sub hq, Nat.cast_one, sub_add_cancel, div_self hqR.ne']
  · have hqx0 : 0 ≤ (q : ℝ) * (x : ℝ) := mul_nonneg hqR.le x.2.1
    have hfl_lt : ⌊(q : ℝ) * (x : ℝ)⌋₊ < q := by
      rw [Nat.floor_lt hqx0]
      calc
        (q : ℝ) * (x : ℝ) < (q : ℝ) * 1 := mul_lt_mul_of_pos_left hx1 hqR
        _ = (q : ℝ) := mul_one _
    refine ⟨⟨⌊(q : ℝ) * (x : ℝ)⌋₊, hfl_lt⟩, ?_, ?_⟩
    · rw [div_le_iff₀' hqR]
      exact Nat.floor_le hqx0
    · rw [le_div_iff₀' hqR]
      exact (Nat.lt_floor_add_one ((q : ℝ) * (x : ℝ))).le

/-- Restriction of the piecewise-affine recursion operator `dieRecOp hq p` to the complete subtype
`boundaryUnitSet = {f ∈ C(I, ℝ) | f 0 = 0 ∧ f 1 = 1}`. -/
noncomputable def dieRecOpSub {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) :
    boundaryUnitSet → boundaryUnitSet :=
  fun f ↦ ⟨dieRecOp hq p f.1, mapsTo_dieRecOp hq p f.2⟩

/-- Definitional expansion of `dieRecOpSub`. -/
theorem dieRecOpSub_def {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) :
    dieRecOpSub hq p = fun f ↦ ⟨dieRecOp hq p f.1, mapsTo_dieRecOp hq p f.2⟩ :=
  (rfl)

/-- Coercion of `dieRecOpSub hq p f` to `C(I, ℝ)`. -/
@[simp]
theorem coe_dieRecOpSub {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) (f : boundaryUnitSet) :
    ((dieRecOpSub hq p f : boundaryUnitSet) : C(I, ℝ)) = dieRecOp hq p (f : C(I, ℝ)) :=
  (rfl)

/-- Iterating `dieRecOpSub hq p` commutes with coercion to `C(I, ℝ)`. -/
@[simp]
theorem coe_iterate_dieRecOpSub {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) (n : ℕ)
    (f : boundaryUnitSet) :
    (((dieRecOpSub hq p)^[n] f : boundaryUnitSet) : C(I, ℝ)) =
      (dieRecOp hq p)^[n] (f : C(I, ℝ)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, coe_dieRecOpSub]

/-- Sequence of iterates `f_n = T^n f_0` starting from the identity map `unitIdentityMap`. -/
noncomputable def dieIter {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) (n : ℕ) : C(I, ℝ) :=
  (dieRecOp hq p)^[n] unitIdentityMap

/-- Definitional expansion of `dieIter`. -/
theorem dieIter_def {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) :
    dieIter hq p = fun n ↦ (dieRecOp hq p)^[n] unitIdentityMap :=
  (rfl)

/-- The zeroth iterate `dieIter hq p 0` is `unitIdentityMap`. -/
@[simp]
theorem dieIter_zero {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) :
    dieIter hq p 0 = unitIdentityMap :=
  (rfl)

/-- Successor recurrence `dieIter hq p (n + 1) = dieRecOp hq p (dieIter hq p n)`. -/
@[simp]
theorem dieIter_succ {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) (n : ℕ) :
    dieIter hq p (n + 1) = dieRecOp hq p (dieIter hq p n) := by
  rw [dieIter_def]
  exact Function.iterate_succ_apply' (dieRecOp hq p) n unitIdentityMap

/-- Every iterate `dieIter hq p n` belongs to `boundaryUnitSet`. -/
theorem dieIter_mem_boundaryUnitSet {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) (n : ℕ) :
    dieIter hq p n ∈ boundaryUnitSet := by
  induction n with
  | zero => exact unitIdentityMap_mem_boundaryUnitSet
  | succ n ih =>
    rw [dieIter_succ]
    exact mapsTo_dieRecOp hq p ih

/-- Restriction of the continuous cumulative distribution function `dieCdf p` to the unit interval
`I = [0, 1]`. -/
noncomputable def dieCdfUnit {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) : C(I, ℝ) :=
  ⟨fun x : I ↦ dieCdf p x, (continuous_dieCdf hq p hp).comp continuous_subtype_val⟩

/-- Definitional expansion of `dieCdfUnit`. -/
theorem dieCdfUnit_def {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) (hp : HasSubunitWeights p) :
    dieCdfUnit hq p hp =
      ⟨fun x : I ↦ dieCdf p x, (continuous_dieCdf hq p hp).comp continuous_subtype_val⟩ :=
  (rfl)

/-- Pointwise evaluation of `dieCdfUnit`. -/
@[simp]
theorem dieCdfUnit_apply {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) (hp : HasSubunitWeights p)
    (x : I) :
    dieCdfUnit hq p hp x = dieCdf p x :=
  (rfl)

/-- Under `HasSubunitWeights p`, `dieCdfUnit hq p hp` belongs to `boundaryUnitSet`. -/
theorem dieCdfUnit_mem_boundaryUnitSet {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) :
    dieCdfUnit hq p hp ∈ boundaryUnitSet := by
  rw [mem_boundaryUnitSet_iff, dieCdfUnit_apply, dieCdfUnit_apply,
    Set.Icc.coe_zero, Set.Icc.coe_one]
  exact ⟨dieCdf_zero hq p hp, dieCdf_one p⟩

/-- Extending `dieCdfUnit hq p hp` by constants outside `[0, 1]` recovers `dieCdf p` on all of
`ℝ`. -/
theorem unitExtend_dieCdfUnit {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) :
    unitExtend (dieCdfUnit hq p hp) = dieCdf p := by
  funext x
  rw [unitExtend_def]
  by_cases hx0 : x < 0
  · rw [Set.IccExtend_of_le_left zero_le_one _ hx0.le, dieCdfUnit_apply]
    dsimp only
    rw [dieCdf_zero hq p hp, dieCdf_of_lt_zero p hx0]
  · by_cases hx1 : 1 ≤ x
    · rw [Set.IccExtend_of_right_le zero_le_one _ hx1, dieCdfUnit_apply]
      dsimp only
      rw [dieCdf_one p, dieCdf_of_one_le p hx1]
    · have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨not_lt.mp hx0, (not_le.mp hx1).le⟩
      rw [Set.IccExtend_of_mem zero_le_one _ hx, dieCdfUnit_apply]

/-- The induced CDF `dieCdfUnit hq p hp` is a fixed point of the recursion operator
`dieRecOp hq p`. -/
theorem dieRecOp_dieCdfUnit {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) (hp : HasSubunitWeights p) :
    dieRecOp hq p (dieCdfUnit hq p hp) = dieCdfUnit hq p hp := by
  ext x
  obtain ⟨k, hx⟩ := exists_fin_mem_Icc_div (by omega : 0 < q) x
  rw [dieRecOp_apply_on_Icc hq p (dieCdfUnit_mem_boundaryUnitSet hq p hp) k hx,
    unitExtend_dieCdfUnit hq p hp, dieCdfUnit_apply]
  exact (dieCdf_recursion (by omega : 0 < q) p k hx).symm

end OperatorAndIterates

/-! ### Contraction Property -/

section ContractionLemma

/-- On the `k`-th rank-one subinterval `[k / q, (k + 1) / q]`, the recursion operator contracts
differences of functions in `boundaryUnitSet` by at most `(p k).toReal`. -/
theorem lemma_contraction_piecewise {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    {f g : C(I, ℝ)} (hf : f ∈ boundaryUnitSet) (hg : g ∈ boundaryUnitSet)
    (k : Fin q) {x : I} (hx : (x : ℝ) ∈ Set.Icc ((k : ℝ) / q) (((k : ℝ) + 1) / q)) :
    |dieRecOp hq p f x - dieRecOp hq p g x| ≤ (p k).toReal * ‖f - g‖ := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hy0 : 0 ≤ (q : ℝ) * (x : ℝ) - (k : ℝ) := by
    linarith [(div_le_iff₀' hqR).mp hx.1]
  have hy1 : (q : ℝ) * (x : ℝ) - (k : ℝ) ≤ 1 := by
    linarith [(le_div_iff₀' hqR).mp hx.2]
  let y : I := ⟨(q : ℝ) * (x : ℝ) - (k : ℝ), hy0, hy1⟩
  rw [dieRecOp_apply_on_Icc hq p hf k hx, dieRecOp_apply_on_Icc hq p hg k hx,
    add_sub_add_left_eq_sub, ← mul_sub]
  have hfy : unitExtend f ((q : ℝ) * (x : ℝ) - (k : ℝ)) = f y := unitExtend_coe f y
  have hgy : unitExtend g ((q : ℝ) * (x : ℝ) - (k : ℝ)) = g y := unitExtend_coe g y
  rw [hfy, hgy, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hpt : |f y - g y| ≤ ‖f - g‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f - g) y
  exact mul_le_mul_of_nonneg_left hpt ENNReal.toReal_nonneg

/-- For all `f, g ∈ boundaryUnitSet`, `‖dieRecOp hq p f - dieRecOp hq p g‖ ≤ pMax p * ‖f - g‖`. -/
theorem lemma_contraction_norm_le {q : ℕ} [NeZero q] (hq : 1 < q) (p : PMF (Fin q))
    {f g : C(I, ℝ)} (hf : f ∈ boundaryUnitSet) (hg : g ∈ boundaryUnitSet) :
    ‖dieRecOp hq p f - dieRecOp hq p g‖ ≤ pMax p * ‖f - g‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (pMax_nonneg p) (norm_nonneg _))).mpr fun x ↦ ?_
  obtain ⟨k, hx⟩ := exists_fin_mem_Icc_div (by omega : 0 < q) x
  have hpiece := lemma_contraction_piecewise hq p hf hg k hx
  calc
    ‖(dieRecOp hq p f - dieRecOp hq p g) x‖ = |dieRecOp hq p f x - dieRecOp hq p g x| := by
      simp [Real.norm_eq_abs]
    _ ≤ (p k).toReal * ‖f - g‖ := hpiece
    _ ≤ pMax p * ‖f - g‖ := mul_le_mul_of_nonneg_right (le_pMax p k) (norm_nonneg _)

/-- Under `HasSubunitWeights p`, `dieRecOpSub hq p` is a contraction on `boundaryUnitSet` with
constant `pMax p < 1`. -/
theorem lemma_contraction {q : ℕ} [NeZero q] (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) :
    ContractingWith ⟨pMax p, pMax_nonneg p⟩ (dieRecOpSub hq p) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  · exact_mod_cast (pMax_lt_one_iff p).mpr hp
  · rw [Subtype.dist_eq, Subtype.dist_eq, coe_dieRecOpSub, coe_dieRecOpSub, dist_eq_norm,
      dist_eq_norm]
    exact lemma_contraction_norm_le hq p f.2 g.2

end ContractionLemma

/-! ### Convergence and Sup-Norm Comparison -/

section UniformComparisonTheorem

/-- Uniqueness of the fixed point of `dieRecOp hq p` on `boundaryUnitSet`: under
`HasSubunitWeights p`, `dieCdfUnit hq p hp` is the unique fixed point. -/
theorem dieRecOp_unique_fixedPoint {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) :
    ∀ f ∈ boundaryUnitSet, dieRecOp hq p f = f ↔ f = dieCdfUnit hq p hp := by
  have : NeZero q := ⟨by omega⟩
  intro f hf
  refine ⟨fun hfix ↦ ?_, fun heq ↦ heq ▸ dieRecOp_dieCdfUnit hq p hp⟩
  have hc := lemma_contraction hq p hp
  have hf_pt : Function.IsFixedPt (dieRecOpSub hq p) ⟨f, hf⟩ := Subtype.ext hfix
  have hF_pt : Function.IsFixedPt (dieRecOpSub hq p)
      ⟨dieCdfUnit hq p hp, dieCdfUnit_mem_boundaryUnitSet hq p hp⟩ :=
    Subtype.ext (dieRecOp_dieCdfUnit hq p hp)
  exact congrArg Subtype.val (hc.fixedPoint_unique' hf_pt hF_pt)

/-- Banach fixed-point convergence from any initial function `f₀ ∈ boundaryUnitSet`: the iterates
`(dieRecOp hq p)^[n] f₀` converge uniformly on `[0, 1]` to `dieCdfUnit hq p hp`. -/
theorem tendsto_iterate_dieRecOp {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) {f₀ : C(I, ℝ)} (hf₀ : f₀ ∈ boundaryUnitSet) :
    Tendsto (fun n ↦ (dieRecOp hq p)^[n] f₀) atTop (𝓝 (dieCdfUnit hq p hp)) := by
  have : NeZero q := ⟨by omega⟩
  have : CompleteSpace boundaryUnitSet := isComplete_boundaryUnitSet.completeSpace_coe
  have : Nonempty boundaryUnitSet := ⟨⟨f₀, hf₀⟩⟩
  have hc := lemma_contraction hq p hp
  let Fsub : boundaryUnitSet := ⟨dieCdfUnit hq p hp, dieCdfUnit_mem_boundaryUnitSet hq p hp⟩
  have hF_pt : Function.IsFixedPt (dieRecOpSub hq p) Fsub :=
    Subtype.ext (dieRecOp_dieCdfUnit hq p hp)
  have hfix_eq : hc.fixedPoint (dieRecOpSub hq p) = Fsub := (hc.fixedPoint_unique hF_pt).symm
  have htend_sub : Tendsto (fun n ↦ (dieRecOpSub hq p)^[n] ⟨f₀, hf₀⟩) atTop (𝓝 Fsub) := by
    simpa [hfix_eq] using hc.tendsto_iterate_fixedPoint ⟨f₀, hf₀⟩
  simpa [Function.comp_def, coe_iterate_dieRecOpSub, Fsub] using
    (continuous_subtype_val.tendsto Fsub).comp htend_sub

/-- Under `HasSubunitWeights p`, the iterates `dieIter hq p n` starting from the identity map
converge in sup-norm to `dieCdfUnit hq p hp`. -/
theorem theorem_uniformcomp_tendsto {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) :
    Tendsto (dieIter hq p) atTop (𝓝 (dieCdfUnit hq p hp)) :=
  tendsto_iterate_dieRecOp hq p hp unitIdentityMap_mem_boundaryUnitSet

/-- Under `HasSubunitWeights p`, the sup-norm distance between `unitIdentityMap` and
`dieCdfUnit hq p hp` is bounded by `(1 / (1 - pMax p)) * ‖unitIdentityMap - dieIter hq p 1‖`. -/
theorem theorem_uniformcomp_bound {q : ℕ} [NeZero q] (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) :
    ‖unitIdentityMap - dieCdfUnit hq p hp‖ ≤
      (1 / (1 - pMax p)) * ‖unitIdentityMap - dieIter hq p 1‖ := by
  have hc := lemma_contraction hq p hp
  let x₀ : boundaryUnitSet := ⟨unitIdentityMap, unitIdentityMap_mem_boundaryUnitSet⟩
  let Fsub : boundaryUnitSet := ⟨dieCdfUnit hq p hp, dieCdfUnit_mem_boundaryUnitSet hq p hp⟩
  have hF_pt : Function.IsFixedPt (dieRecOpSub hq p) Fsub :=
    Subtype.ext (dieRecOp_dieCdfUnit hq p hp)
  have hdist := hc.dist_le_of_fixedPoint x₀ hF_pt
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_dieRecOpSub, dist_eq_norm, dist_eq_norm] at hdist
  change ‖unitIdentityMap - dieCdfUnit hq p hp‖ ≤
      ‖unitIdentityMap - dieRecOp hq p unitIdentityMap‖ / (1 - pMax p) at hdist
  have h1 : dieIter hq p 1 = dieRecOp hq p unitIdentityMap := by
    rw [dieIter_succ, dieIter_zero]
  rw [h1, one_div, ← div_eq_inv_mul]
  exact hdist

/-- Uniform convergence of `dieIter hq p` to `dieCdfUnit hq p hp` together with the explicit
sup-norm comparison bound against the uniform distribution. -/
theorem theorem_uniformcomp {q : ℕ} [NeZero q] (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) :
    Tendsto (dieIter hq p) atTop (𝓝 (dieCdfUnit hq p hp)) ∧
      ‖unitIdentityMap - dieCdfUnit hq p hp‖ ≤
        (1 / (1 - pMax p)) * ‖unitIdentityMap - dieIter hq p 1‖ :=
  ⟨theorem_uniformcomp_tendsto hq p hp, theorem_uniformcomp_bound hq p hp⟩

end UniformComparisonTheorem

/-! ### Errata Counterexamples -/

section ErrataCounterexamples

/-- Counterexample showing that `dieOperatorFun` does not map every continuous function on
`[0, 1]` to a continuous function without the boundary conditions `f 0 = 0 ∧ f 1 = 1`: for the
fair coin `uniformDiePMF 2` and `f ≡ 0`, the two branches at `x = 1 / 2` disagree (`0 ≠ 1 / 2`)
and `dieOperatorFun (uniformDiePMF 2) f` is discontinuous on `[0, 1]`. -/
theorem exists_not_continuous_dieOperatorFun :
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧
      ¬ ContinuousOn (dieOperatorFun (uniformDiePMF 2) f) (Set.Icc 0 1) ∧
      (uniformDiePMF 2 0).toReal * f 1 ≠
        (uniformDiePMF 2 0).toReal + (uniformDiePMF 2 1).toReal * f 0 := by
  refine ⟨fun _ : ℝ ↦ (0 : ℝ), continuousOn_const, ?_, ?_⟩
  · intro hcont
    let p : PMF (Fin 2) := uniformDiePMF 2
    let u : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) - 1 / (2 * ((n : ℝ) + 2))
    have hu_mem : ∀ n : ℕ, u n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 2)) := by positivity
      have hdiv_le : 1 / (2 * ((n : ℝ) + 2)) ≤ (1 / 2 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact ⟨by simp only [u]; linarith, by simp only [u]; linarith⟩
    have hu_val : ∀ n : ℕ, dieOperatorFun p (fun _ ↦ 0) (u n) = 0 := fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 2)) := by positivity
      have hu0 : 0 ≤ u n := (hu_mem n).1
      have hu_lt_half : u n < 1 / 2 := by simp only [u]; linarith
      have hu_lt1 : ¬ (1 : ℝ) ≤ u n := by linarith
      have h2u_lt1 : (2 : ℝ) * u n < 1 := by linarith
      have hfl : ⌊(2 : ℝ) * u n⌋₊ = 0 :=
        Nat.floor_eq_zero.mpr h2u_lt1
      have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j.1 < 0) = ∅ := by decide
      rw [dieOperatorFun_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu0),
        ite_eq_right_iff.mpr fun h ↦ absurd h hu_lt1]
      dsimp only
      rw [Nat.cast_ofNat, hfl, hfilt, Finset.sum_empty, zero_add]
      split_ifs <;> simp
    have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have hhalf_val : dieOperatorFun p (fun _ ↦ 0) (1 / 2) = 1 / 2 := by
      have hfl : ⌊(2 : ℝ) * (1 / 2 : ℝ)⌋₊ = 1 := by
        rw [show (2 : ℝ) * (1 / 2 : ℝ) = (1 : ℕ) by norm_num]
        exact Nat.floor_natCast 1
      have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j.1 < 1) = {0} := by decide
      rw [dieOperatorFun_def,
        ite_eq_right_iff.mpr fun h ↦ by linarith,
        ite_eq_right_iff.mpr fun h ↦ by linarith]
      dsimp only
      rw [Nat.cast_ofNat, hfl, hfilt, Finset.sum_singleton]
      split_ifs
      · simp [p, toReal_uniformDiePMF]
      · omega
    have hu_tend : Tendsto u atTop (𝓝[Set.Icc (0 : ℝ) 1] (1 / 2 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall hu_mem⟩
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
        simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
        ring_nf
      have hinv : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
        simpa using h1.const_mul (1 / 2 : ℝ)
      have hsub := tendsto_const_nhds (x := (1 / 2 : ℝ)) |>.sub hinv
      rw [sub_zero] at hsub
      refine hsub.congr fun n ↦ ?_
      simp only [u]
      have hn : ((n : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hn]
    have hlim := (hcont (1 / 2) hhalf_mem).tendsto.comp hu_tend
    have hlim0 : Tendsto (fun n ↦ dieOperatorFun p (fun _ ↦ 0) (u n)) atTop (𝓝 0) := by
      simp_rw [hu_val]
      exact tendsto_const_nhds
    have heq := tendsto_nhds_unique hlim0 hlim
    rw [hhalf_val] at heq
    norm_num at heq
  · simp [toReal_uniformDiePMF]

/-- Counterexample showing that strict contraction and fixed-point existence fail when
`pMax p = 1`: for the degenerate coin `p = PMF.pure 0`, `pMax p = 1`, `dieRecOp` acts
isometrically on distinct functions in `boundaryUnitSet`, and `dieRecOp` has no fixed point in
`boundaryUnitSet`. -/
theorem exists_not_contracting_of_pMax_eq_one :
    ∃ p : PMF (Fin 2), pMax p = 1 ∧
      (∃ f g : C(I, ℝ), f ∈ boundaryUnitSet ∧ g ∈ boundaryUnitSet ∧ f ≠ g ∧
        ‖dieRecOp Nat.one_lt_two p f - dieRecOp Nat.one_lt_two p g‖ = ‖f - g‖) ∧
      ¬ ∃ f ∈ boundaryUnitSet, dieRecOp Nat.one_lt_two p f = f := by
  let p : PMF (Fin 2) := PMF.pure 0
  have hp0 : (p 0).toReal = 1 := by simp [p]
  have hp1 : (p 1).toReal = 0 := by simp [p]
  have hpMax : pMax p = 1 :=
    le_antisymm (pMax_le_one p) (hp0 ▸ le_pMax p 0)
  have hOp_left : ∀ {f : C(I, ℝ)}, f ∈ boundaryUnitSet → ∀ x : I, (x : ℝ) ≤ 1 / 2 →
      dieRecOp Nat.one_lt_two p f x = unitExtend f (2 * (x : ℝ)) := by
    intro f hf x hx
    have hmem : (x : ℝ) ∈ Set.Icc (((0 : Fin 2) : ℝ) / (2 : ℕ))
        ((((0 : Fin 2) : ℝ) + 1) / (2 : ℕ)) := by
      simpa using And.intro x.2.1 hx
    have h := dieRecOp_apply_on_Icc Nat.one_lt_two p hf (0 : Fin 2) hmem
    have hfilt : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by decide
    rw [hfilt] at h
    simpa [hp0] using h
  have hOp_right : ∀ {f : C(I, ℝ)}, f ∈ boundaryUnitSet → ∀ x : I, 1 / 2 ≤ (x : ℝ) →
      dieRecOp Nat.one_lt_two p f x = 1 := by
    intro f hf x hx
    have hmem : (x : ℝ) ∈ Set.Icc (((1 : Fin 2) : ℝ) / (2 : ℕ))
        ((((1 : Fin 2) : ℝ) + 1) / (2 : ℕ)) := by
      refine ⟨?_, ?_⟩
      · simpa using hx
      · have h1 : (((1 : Fin 2) : ℝ) + 1) / ((2 : ℕ) : ℝ) = 1 := by norm_num
        rw [h1]
        exact x.2.2
    have h := dieRecOp_apply_on_Icc Nat.one_lt_two p hf (1 : Fin 2) hmem
    have hfilt : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
    rw [hfilt] at h
    simpa [hp0, hp1] using h
  refine ⟨p, hpMax, ?_, ?_⟩
  · let g : C(I, ℝ) := ⟨fun x : I ↦ (x : ℝ) ^ 2, continuous_subtype_val.pow 2⟩
    have hg_mem : g ∈ boundaryUnitSet := by
      rw [mem_boundaryUnitSet_iff]
      simp [g]
    have hne : unitIdentityMap ≠ g := by
      intro heq
      have hhalf := DFunLike.congr_fun heq ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
      simp [g] at hhalf
      norm_num at hhalf
    refine ⟨unitIdentityMap, g, unitIdentityMap_mem_boundaryUnitSet, hg_mem, hne, ?_⟩
    refine le_antisymm ?_ ?_
    · simpa [hpMax] using
        lemma_contraction_norm_le Nat.one_lt_two p unitIdentityMap_mem_boundaryUnitSet hg_mem
    · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y ↦ ?_
      let x : I := ⟨(y : ℝ) / 2, by linarith [y.2.1], by linarith [y.2.2]⟩
      have hx_le : (x : ℝ) ≤ 1 / 2 := by
        change (y : ℝ) / 2 ≤ 1 / 2
        linarith [y.2.2]
      have h2x : (2 : ℝ) * (x : ℝ) = (y : ℝ) := by
        change (2 : ℝ) * ((y : ℝ) / 2) = (y : ℝ)
        ring
      have hTx : dieRecOp Nat.one_lt_two p unitIdentityMap x = unitIdentityMap y := by
        rw [hOp_left unitIdentityMap_mem_boundaryUnitSet x hx_le, h2x, unitExtend_coe]
      have hTg : dieRecOp Nat.one_lt_two p g x = g y := by
        rw [hOp_left hg_mem x hx_le, h2x, unitExtend_coe]
      calc
        ‖(unitIdentityMap - g) y‖ = ‖(dieRecOp Nat.one_lt_two p unitIdentityMap -
            dieRecOp Nat.one_lt_two p g) x‖ := by
          simp [hTx, hTg]
        _ ≤ ‖dieRecOp Nat.one_lt_two p unitIdentityMap - dieRecOp Nat.one_lt_two p g‖ :=
          ContinuousMap.norm_coe_le_norm _ x
  · rintro ⟨f, hf, hfix⟩
    let a : ℕ → I := fun n ↦
      ⟨(1 / 2 : ℝ) ^ (n + 1), by positivity,
        pow_le_one₀ (by norm_num) (by norm_num)⟩
    have hfa : ∀ n : ℕ, f (a n) = 1 := fun n ↦ by
      induction n with
      | zero =>
        have hhalf : (1 / 2 : ℝ) ≤ (a 0 : ℝ) := by simp [a]
        have h := DFunLike.congr_fun hfix (a 0)
        rw [hOp_right hf (a 0) hhalf] at h
        exact h.symm
      | succ n ih =>
        have hle : (a (n + 1) : ℝ) ≤ 1 / 2 := by
          change (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 2
          calc
            (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) := pow_succ _ _
            _ ≤ 1 * (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
            _ = 1 / 2 := one_mul _
        have h2a : (2 : ℝ) * (a (n + 1) : ℝ) = (a n : ℝ) := by
          change (2 : ℝ) * (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ (n + 1)
          rw [pow_succ']
          ring
        have h := DFunLike.congr_fun hfix (a (n + 1))
        rw [hOp_left hf (a (n + 1)) hle, h2a, unitExtend_coe, ih] at h
        exact h.symm
    have ha_tend : Tendsto a atTop (𝓝 (0 : I)) := by
      rw [tendsto_subtype_rng]
      simpa [a, Function.comp_def] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
    have hlim_f : Tendsto (fun n ↦ f (a n)) atTop (𝓝 (f 0)) :=
      (f.continuous.tendsto 0).comp ha_tend
    have hlim_1 : Tendsto (fun n ↦ f (a n)) atTop (𝓝 1) := by
      simp_rw [hfa]
      exact tendsto_const_nhds
    have heq := tendsto_nhds_unique hlim_1 hlim_f
    rw [(mem_boundaryUnitSet_iff.mp hf).1] at heq
    norm_num at heq

end ErrataCounterexamples

end Papers.arxiv_2309_07366

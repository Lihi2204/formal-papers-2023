module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Jorba-Cuscó, Ruth I. Oliva-Zúniga,
   Josep Sardanyés, Daniel Pérez-Palau, "Dispersal-enhanced resilience in two-patch
   metapopulations: origin's instability type matters", arXiv:2308.01364 (v1),
   https://arxiv.org/abs/2308.01364, DOI: https://doi.org/10.1007/s12064-023-00411-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Bendixson
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2308_01364.Defs
import Mathlib.Algebra.Polynomial.Roots

/-!
# Equilibrium Count, Infinite-Dispersal Limit, and Origin Bifurcation (`arXiv:2308.01364v1`)

This module formalizes the equilibrium reduction, multiplicity, perfect-mixing limit, and origin
stability bifurcation analysis for the dimensionless two-patch logistic metapopulation ODE studied
by Marc Jorba-Cuscó, Ruth I. Oliva-Zúniga, Josep Sardanyés, and Daniel Pérez-Palau
(`arXiv:2308.01364v1`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_01364.mem_equilibriumSet_zero_disp_iff`,
  `ncard_equilibriumSet_zero_disp`, `mem_equilibriumSet_iff_eqQuartic`,
  `bijOn_isolatedPatch2_equilibriumSet`, `eqQuarticRootEquiv`: zero-dispersal equilibrium
  classification and quartic root bijection for nonzero dispersal.
- `Papers.arxiv_2308_01364.equilibriumSet_finite`, `ncard_equilibriumSet_mem`,
  `exists_ncard_equilibriumSet_eq_two`, `exists_ncard_equilibriumSet_eq_three`,
  `exists_ncard_equilibriumSet_eq_four`: finiteness of `equilibriumSet r k D`, sharp cardinality
  bound `{2, 3, 4}`, and positive-parameter witnesses attaining `2`, `3`, and `4`.
- `Papers.arxiv_2308_01364.tendstoUniformlyOn_eqQuarticEval`,
  `limitQuadraticEval_eq_zero_iff`: uniform convergence of the equilibrium quartic on compact
  sets as `D → ∞` and roots of the limiting quadratic (`rmk:lc`).
- `Papers.arxiv_2308_01364.rootMultiplicity_zero_eqQuartic_eq_one_iff`,
  `rootMultiplicity_zero_eqQuartic_ge_two_iff`, `rootMultiplicity_zero_eqQuartic_eq_two_iff`,
  `rootMultiplicity_zero_eqQuartic_eq_three_iff`: exact root multiplicity of `0` in `eqQuartic`.
- `Papers.arxiv_2308_01364.trace_originJacobian`, `det_originJacobian`,
  `charpoly_originJacobian_roots`, `originEigPlus_pos`, `originEigMinus_pos_iff`,
  `origin_repelling_node_iff`, `origin_saddle_iff`, `origin_saddle_localManifolds`,
  `lem_ori_sign_counterexample_source`, `lem_ori_sign_counterexample_saddle`: spectral and
  nonlinear bifurcation of the origin together with counterexamples to the inverted `r ≷ D/(1-D)`
  inequality direction in the compiled text.
- `Papers.arxiv_2308_01364.originJacobian_mulVec_originUnstableEigvec`,
  `originUnstableEigvec_mem_openQuadrant`, `originUnstableEigvec_slope_bounds`,
  `originUnstableEigvec_eventually_mem_posNullclineRegion`: unstable eigenvector of `J(0, 0)` and
  entry of its positive ray into `ℐ⁺ ∩ (0, ∞)²`.

## Source correspondence

- `eq:ailla`, `eq:quartic`, `lem:nueq` (`def_arXive.tex:163-191`):
  `mem_equilibriumSet_zero_disp_iff`, `mem_equilibriumSet_iff_eqQuartic`,
  `bijOn_isolatedPatch2_equilibriumSet`, `equilibriumSet_finite`, `ncard_equilibriumSet_mem`
- `rmk:lc` (`def_arXive.tex:207-213`): `tendstoUniformlyOn_eqQuarticEval`,
  `limitQuadraticEval_eq_zero_iff`
- `rmk:mult` (`def_arXive.tex:232-236`): `rootMultiplicity_zero_eqQuartic_eq_one_iff`,
  `rootMultiplicity_zero_eqQuartic_ge_two_iff`, `rootMultiplicity_zero_eqQuartic_eq_two_iff`,
  `rootMultiplicity_zero_eqQuartic_eq_three_iff`
- `lem:ori` (`def_arXive.tex:238-259`): `trace_originJacobian`, `det_originJacobian`,
  `charpoly_originJacobian_roots`, `originEigPlus_pos`, `originEigMinus_pos_iff`,
  `origin_repelling_node_iff`, `origin_saddle_iff`, `origin_saddle_localManifolds`
- `rmk:vepini` (`def_arXive.tex:349-360`): `originJacobian_mulVec_originUnstableEigvec`,
  `originUnstableEigvec_mem_openQuadrant`, `originUnstableEigvec_slope_bounds`,
  `originUnstableEigvec_eventually_mem_posNullclineRegion`

## Formalization Notes

In `def_arXive.tex:238-254`, solving `D = r / (1 + r)` for `r = D / (1 - D)`
inverts the inequality direction: the origin is a repelling node (`λ_- > 0`) for
`D < r / (1 + r)` (equivalently `D < 1 ∧ D / (1 - D) < r`) and a saddle (`λ_- < 0`,
`det J(0, 0) < 0`) for `r / (1 + r) < D` (equivalently `r < D / (1 - D)` when `D < 1`). See
`lem_ori_sign_counterexample_source`, `lem_ori_sign_counterexample_saddle`, and
`README.md#formalization-notes` §1.
-/

public section

open Filter Matrix Polynomial Set Topology
open scoped NNReal Polynomial

namespace Papers.arxiv_2308_01364

/-! ### 1. Zero-Dispersal Equilibria and Quartic Reduction -/

/-- At zero dispersal `D = 0` with `r > 0` and `k > 0`, the equilibrium points are precisely
`(0, 0)`, `(1, 0)`, `(0, k)`, and `(1, k)`. -/
theorem mem_equilibriumSet_zero_disp_iff {r k : ℝ} (hr : 0 < r) (hk : 0 < k) {p : ℝ × ℝ} :
    p ∈ equilibriumSet r k 0 ↔ p = (0, 0) ∨ p = (1, 0) ∨ p = (0, k) ∨ p = (1, k) := by
  rw [mem_equilibriumSet_iff, Prod.ext_iff, metapopField_fst, metapopField_snd]
  simp only [zero_mul, add_zero]
  have h1 : p.1 * (1 - p.1) = 0 ↔ p.1 = 0 ∨ p.1 = 1 := by
    rw [mul_eq_zero, sub_eq_zero]
    exact or_congr_right eq_comm
  have h2 : r * p.2 * (1 - p.2 / k) = 0 ↔ p.2 = 0 ∨ p.2 = k := by
    rw [mul_assoc, mul_eq_zero, or_iff_right hr.ne', mul_eq_zero, sub_eq_zero,
      eq_div_iff hk.ne', one_mul]
    exact or_congr_right eq_comm
  rw [h1, h2]
  rcases p with ⟨x₁, x₂⟩
  simp only [Prod.mk.injEq]
  tauto

/-- Explicit four-point representation of `equilibriumSet r k 0` for `r > 0` and `k > 0`. -/
theorem equilibriumSet_zero_disp {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    equilibriumSet r k 0 = {(0, 0), (1, 0), (0, k), (1, k)} := by
  ext p
  rw [mem_equilibriumSet_zero_disp_iff hr hk]
  simp only [mem_insert_iff, mem_singleton_iff]

/-- At zero dispersal `D = 0`, `metapopField r k 0` has exactly `4` equilibria for `r > 0` and
`k > 0`. -/
theorem ncard_equilibriumSet_zero_disp {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    (equilibriumSet r k 0).ncard = 4 := by
  rw [equilibriumSet_zero_disp hr hk]
  have hk0 : (0 : ℝ) ≠ k := hk.ne
  rw [ncard_insert_of_notMem (by simp [hk0]), ncard_insert_of_notMem (by simp [hk0]),
    ncard_insert_of_notMem (by simp), ncard_singleton]

/-- For `k ≠ 0` and `D ≠ 0`, `p = (x₁, x₂)` is an equilibrium of `metapopField r k D` if and only
if `x₂ = isolatedPatch2 D x₁` and `x₁` is a root of `eqQuarticEval r k D`. -/
theorem mem_equilibriumSet_iff_eqQuartic {r k D : ℝ} (hk : k ≠ 0) (hD : D ≠ 0) {p : ℝ × ℝ} :
    p ∈ equilibriumSet r k D ↔ p.2 = isolatedPatch2 D p.1 ∧ eqQuarticEval r k D p.1 = 0 := by
  rw [mem_equilibriumSet_iff, Prod.ext_iff, metapopField_fst, metapopField_snd,
    isolatedPatch2_apply, eqQuarticEval_def]
  have h1 : p.1 * (1 - p.1) + D * (p.2 - p.1) = 0 ↔
      p.2 = p.1 ^ 2 / D + (D - 1) / D * p.1 := by
    have hid : p.1 * (1 - p.1) + D * (p.2 - p.1) =
        D * (p.2 - (p.1 ^ 2 / D + (D - 1) / D * p.1)) := by
      field_simp [hD]
      ring
    rw [hid, mul_eq_zero, or_iff_right hD, sub_eq_zero]
  refine ⟨fun ⟨heq1, heq2⟩ ↦ ?_, fun ⟨hp2, hq⟩ ↦ ⟨h1.mpr hp2, ?_⟩⟩
  · have hp2 : p.2 = p.1 ^ 2 / D + (D - 1) / D * p.1 := h1.mp heq1
    refine ⟨hp2, ?_⟩
    rw [hp2] at heq2
    have hid2 : -(r / k) / D ^ 2 * p.1 ^ 4 - 2 * (r / k) * (D - 1) / D ^ 2 * p.1 ^ 3 +
          (r / D - r / k * (D - 1) ^ 2 / D ^ 2 - 1) * p.1 ^ 2 + (1 + r - r / D) * p.1 =
        r * (p.1 ^ 2 / D + (D - 1) / D * p.1) *
          (1 - (p.1 ^ 2 / D + (D - 1) / D * p.1) / k) +
          D * (p.1 - (p.1 ^ 2 / D + (D - 1) / D * p.1)) := by
      field_simp [hk, hD]
      ring
    exact hid2.trans heq2
  · rw [hp2]
    have hid2 : r * (p.1 ^ 2 / D + (D - 1) / D * p.1) *
          (1 - (p.1 ^ 2 / D + (D - 1) / D * p.1) / k) +
          D * (p.1 - (p.1 ^ 2 / D + (D - 1) / D * p.1)) =
        -(r / k) / D ^ 2 * p.1 ^ 4 - 2 * (r / k) * (D - 1) / D ^ 2 * p.1 ^ 3 +
          (r / D - r / k * (D - 1) ^ 2 / D ^ 2 - 1) * p.1 ^ 2 + (1 + r - r / D) * p.1 := by
      field_simp [hk, hD]
      ring
    exact hid2.trans hq

/-- For `k ≠ 0` and `D ≠ 0`, `x₁ ↦ (x₁, isolatedPatch2 D x₁)` maps the real roots of
`eqQuartic r k D` bijectively onto `equilibriumSet r k D`. -/
theorem bijOn_isolatedPatch2_equilibriumSet {r k D : ℝ} (hk : k ≠ 0) (hD : D ≠ 0) :
    BijOn (fun x₁ : ℝ ↦ (x₁, isolatedPatch2 D x₁))
      {x₁ : ℝ | (eqQuartic r k D).IsRoot x₁} (equilibriumSet r k D) := by
  refine ⟨fun x₁ hx₁ ↦ ?_, fun x₁ _ y₁ _ hxy ↦ congrArg Prod.fst hxy, fun p hp ↦ ?_⟩
  · rw [mem_equilibriumSet_iff_eqQuartic hk hD]
    rw [mem_ofPred_eq, Polynomial.IsRoot.def, eval_eqQuartic] at hx₁
    exact ⟨rfl, hx₁⟩
  · obtain ⟨hp2, hq⟩ := (mem_equilibriumSet_iff_eqQuartic hk hD).mp hp
    refine ⟨p.1, ?_, Prod.ext rfl hp2.symm⟩
    rw [mem_ofPred_eq, Polynomial.IsRoot.def, eval_eqQuartic]
    exact hq

/-- Equivalence between the real roots of `eqQuartic r k D` and `equilibriumSet r k D` for
`k ≠ 0` and `D ≠ 0`. -/
noncomputable def eqQuarticRootEquiv {r k D : ℝ} (hk : k ≠ 0) (hD : D ≠ 0) :
    {x₁ : ℝ // (eqQuartic r k D).IsRoot x₁} ≃ equilibriumSet r k D where
  toFun x := ⟨(x.1, isolatedPatch2 D x.1),
    (bijOn_isolatedPatch2_equilibriumSet hk hD).mapsTo x.2⟩
  invFun p := ⟨p.1.1, by
    rw [Polynomial.IsRoot.def, eval_eqQuartic]
    exact ((mem_equilibriumSet_iff_eqQuartic hk hD).mp p.2).2⟩
  left_inv x := Subtype.ext rfl
  right_inv p := Subtype.ext <| Prod.ext rfl
    ((mem_equilibriumSet_iff_eqQuartic hk hD).mp p.2).1.symm

/-- Forward evaluation of `eqQuarticRootEquiv`. -/
@[simp] theorem eqQuarticRootEquiv_apply {r k D : ℝ} (hk : k ≠ 0) (hD : D ≠ 0)
    (x : {x₁ : ℝ // (eqQuartic r k D).IsRoot x₁}) :
    (eqQuarticRootEquiv hk hD x : ℝ × ℝ) = (x.1, isolatedPatch2 D x.1) := by rfl

/-- Inverse evaluation of `eqQuarticRootEquiv`. -/
@[simp] theorem eqQuarticRootEquiv_symm_apply {r k D : ℝ} (hk : k ≠ 0) (hD : D ≠ 0)
    (p : equilibriumSet r k D) :
    ((eqQuarticRootEquiv hk hD).symm p : ℝ) = p.1.1 := by rfl

/-! ### 2. Number of Equilibrium Points -/

private lemma coeff_eqQuartic_zero (r k D : ℝ) : (eqQuartic r k D).coeff 0 = 0 := by
  rw [eqQuartic_def]
  simp

private lemma coeff_eqQuartic_one (r k D : ℝ) :
    (eqQuartic r k D).coeff 1 = 1 + r - r / D := by
  rw [eqQuartic_def]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_one]
  norm_num

private lemma coeff_eqQuartic_two (r k D : ℝ) :
    (eqQuartic r k D).coeff 2 = r / D - (r / k) * (D - 1) ^ 2 / D ^ 2 - 1 := by
  rw [eqQuartic_def]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  norm_num

private lemma coeff_eqQuartic_three (r k D : ℝ) :
    (eqQuartic r k D).coeff 3 = -(2 * (r / k) * (D - 1)) / D ^ 2 := by
  rw [eqQuartic_def]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  norm_num

private lemma coeff_eqQuartic_four (r k D : ℝ) :
    (eqQuartic r k D).coeff 4 = -(r / k) / D ^ 2 := by
  rw [eqQuartic_def]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  norm_num

private lemma eqQuartic_ne_zero {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : D ≠ 0) :
    eqQuartic r k D ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 4) h0
  rw [coeff_eqQuartic_four, coeff_zero] at hc
  have hneg : -(r / k) / D ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hr hk)) (sq_pos_of_ne_zero hD)
  exact hneg.ne hc

private lemma natDegree_eqQuartic {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : D ≠ 0) :
    (eqQuartic r k D).natDegree = 4 := by
  have ha4 : -(r / k) / D ^ 2 ≠ 0 :=
    (div_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hr hk)) (sq_pos_of_ne_zero hD)).ne
  rw [eqQuartic_def, add_assoc, add_assoc]
  have hd4 : (C (-(r / k) / D ^ 2) * X ^ 4).natDegree = 4 :=
    natDegree_C_mul_X_pow 4 _ ha4
  have hrest : (C (-(2 * (r / k) * (D - 1)) / D ^ 2) * X ^ 3 +
      (C (r / D - r / k * (D - 1) ^ 2 / D ^ 2 - 1) * X ^ 2 +
        C (1 + r - r / D) * X)).natDegree ≤ 3 := by
    refine (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ 3) ?_)
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_X_pow_le _ 2).trans (by omega))
      ?_)
    rw [← pow_one X]
    exact (natDegree_C_mul_X_pow_le _ 1).trans (by omega)
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
  exact hd4

private lemma exists_real_root_cubic_of_neg {a b c d : ℝ} (ha : a < 0) :
    ∃ x : ℝ, a * x ^ 3 + b * x ^ 2 + c * x + d = 0 := by
  let S : ℝ := |b| + |c| + |d| + 1
  have hS : 1 ≤ S := by dsimp [S]; linarith [abs_nonneg b, abs_nonneg c, abs_nonneg d]
  have hpos : 0 < -a := neg_pos.mpr ha
  let M : ℝ := S / (-a) + 1
  have hM1 : 1 ≤ M := by
    dsimp [M]
    linarith [div_nonneg (by linarith : 0 ≤ S) hpos.le]
  have haM : S ≤ (-a) * M := by
    calc S = (-a) * (S / (-a)) := (mul_div_cancel₀ S hpos.ne').symm
      _ ≤ (-a) * M := by dsimp [M]; nlinarith
  have hbound : ∀ x : ℝ, |x| = M → |b * x ^ 2 + c * x + d| ≤ (|b| + |c| + |d|) * M ^ 2 := by
    intro x hx
    have hx2 : x ^ 2 = M ^ 2 := by rw [← sq_abs, hx]
    have hM_sq : M ≤ M ^ 2 := by nlinarith
    have h1_sq : 1 ≤ M ^ 2 := by nlinarith
    have habs1 : |b * x ^ 2 + c * x + d| ≤ |b * x ^ 2 + c * x| + |d| := abs_add_le _ _
    have habs2 : |b * x ^ 2 + c * x| ≤ |b * x ^ 2| + |c * x| := abs_add_le _ _
    rw [abs_mul, abs_pow, hx, abs_mul, hx] at habs2
    nlinarith [abs_nonneg b, abs_nonneg c, abs_nonneg d]
  let f : ℝ → ℝ := fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d
  have hf_negM : 0 ≤ f (-M) := by
    have hb := (abs_le.mp (hbound (-M) (by rw [abs_neg, abs_of_pos (by linarith)]))).1
    have hcube : a * (-M) ^ 3 = (-a) * M * M ^ 2 := by ring
    dsimp [f]
    rw [hcube]
    have hmul : S * M ^ 2 ≤ (-a) * M * M ^ 2 := mul_le_mul_of_nonneg_right haM (sq_nonneg M)
    dsimp [S] at hmul
    linarith [sq_nonneg M]
  have hf_M : f M ≤ 0 := by
    have hb := (abs_le.mp (hbound M (abs_of_pos (by linarith)))).2
    have hcube : a * M ^ 3 = -((-a) * M * M ^ 2) := by ring
    dsimp [f]
    rw [hcube]
    have hmul : S * M ^ 2 ≤ (-a) * M * M ^ 2 := mul_le_mul_of_nonneg_right haM (sq_nonneg M)
    dsimp [S] at hmul
    linarith [sq_nonneg M]
  have hle : -M ≤ M := by linarith
  have hcont : ContinuousOn f (uIcc (-M) M) := by dsimp [f]; fun_prop
  obtain ⟨x, _, hx⟩ := intermediate_value_uIcc hcont (mem_uIcc.mpr (Or.inr ⟨hf_M, hf_negM⟩))
  exact ⟨x, hx⟩

/-- For `r > 0`, `k > 0`, and `D ≠ 0`, the cubic factor `eqCubicFactor r k D` of `eqQuartic r k D`
always admits at least one real root. -/
theorem exists_isRoot_eqCubicFactor {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : D ≠ 0) :
    ∃ x₁ : ℝ, (eqCubicFactor r k D).IsRoot x₁ := by
  have ha : -(r / k) / D ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hr hk)) (sq_pos_of_ne_zero hD)
  obtain ⟨x₁, hx₁⟩ := exists_real_root_cubic_of_neg
    (b := -(2 * (r / k) * (D - 1)) / D ^ 2)
    (c := r / D - (r / k) * (D - 1) ^ 2 / D ^ 2 - 1)
    (d := 1 + r - r / D) ha
  refine ⟨x₁, ?_⟩
  rw [Polynomial.IsRoot.def, eqCubicFactor_def]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  exact hx₁

private lemma roots_set_eq_finset {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : D ≠ 0) :
    {x₁ : ℝ | (eqQuartic r k D).IsRoot x₁} = ↑((eqQuartic r k D).roots.toFinset) := by
  ext x₁
  simp [Polynomial.mem_roots (eqQuartic_ne_zero hr hk hD)]

/-- For all `r > 0`, `k > 0`, and `D : ℝ`, the set of equilibria `equilibriumSet r k D` is
finite. -/
theorem equilibriumSet_finite {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (D : ℝ) :
    (equilibriumSet r k D).Finite := by
  by_cases hD : D = 0
  · subst hD
    rw [equilibriumSet_zero_disp hr hk]
    exact (((finite_singleton _).insert _).insert _).insert _
  · rw [← (bijOn_isolatedPatch2_equilibriumSet hk.ne' hD).image_eq,
      roots_set_eq_finset hr hk hD]
    exact ((eqQuartic r k D).roots.toFinset.finite_toSet).image _

/-- For all `r > 0`, `k > 0`, and `D : ℝ`, `metapopField r k D` has `2`, `3`, or `4` distinct
equilibrium points in `ℝ × ℝ`. -/
theorem ncard_equilibriumSet_mem {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (D : ℝ) :
    (equilibriumSet r k D).ncard ∈ ({2, 3, 4} : Set ℕ) := by
  by_cases hD : D = 0
  · subst hD
    rw [ncard_equilibriumSet_zero_disp hr hk]
    simp
  · have hfin : (equilibriumSet r k D).Finite := equilibriumSet_finite hr hk D
    have hupper : (equilibriumSet r k D).ncard ≤ 4 := by
      rw [← (bijOn_isolatedPatch2_equilibriumSet hk.ne' hD).image_eq,
        ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
        roots_set_eq_finset hr hk hD, ncard_coe_finset]
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans (natDegree_eqQuartic hr hk hD).le)
    have hlower : 2 ≤ (equilibriumSet r k D).ncard := by
      rcases lt_or_ge D 0 with hDneg | hDnonneg
      · obtain ⟨x₁, hx₁⟩ := exists_isRoot_eqCubicFactor hr hk hD
        have hx₁_ne : x₁ ≠ 0 := by
          intro hx0
          rw [Polynomial.IsRoot.def, hx0, eqCubicFactor_def] at hx₁
          simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hx₁
          have hrd : r / D < 0 := div_neg_of_pos_of_neg hr hDneg
          linarith
        let q : ℝ × ℝ := (x₁, isolatedPatch2 D x₁)
        have hq_mem : q ∈ equilibriumSet r k D := by
          refine (bijOn_isolatedPatch2_equilibriumSet hk.ne' hD).mapsTo ?_
          rw [mem_ofPred_eq, Polynomial.IsRoot.def, eqQuartic_eq_X_mul_eqCubicFactor,
            eval_mul, eval_X, hx₁.eq_zero, mul_zero]
        have hsub : ({originEq, q} : Set (ℝ × ℝ)) ⊆ equilibriumSet r k D := by
          intro z hz
          rcases mem_insert_iff.mp hz with rfl | hz'
          · exact originEq_mem_equilibriumSet r k D
          · rw [mem_singleton_iff.mp hz']; exact hq_mem
        have hne : originEq ≠ q := fun h ↦ hx₁_ne (by simpa [originEq_fst] using
          (congrArg Prod.fst h).symm)
        calc 2 = ({originEq, q} : Set (ℝ × ℝ)).ncard := by
              rw [ncard_insert_of_notMem (by simpa using hne), ncard_singleton]
          _ ≤ (equilibriumSet r k D).ncard := ncard_le_ncard hsub hfin
      · have hp_mem : coexistenceEq r k D ∈ equilibriumSet r k D := by
          rw [mem_equilibriumSet_iff]
          exact metapopField_coexistenceEq hr hk hDnonneg
        have hp_pos : 0 < (coexistenceEq r k D).1 := coexistenceEq_fst_pos hr hk hDnonneg
        have hne : originEq ≠ coexistenceEq r k D := fun h ↦
          hp_pos.ne (by simpa [originEq_fst] using congrArg Prod.fst h)
        have hsub : ({originEq, coexistenceEq r k D} : Set (ℝ × ℝ)) ⊆ equilibriumSet r k D := by
          intro z hz
          rcases mem_insert_iff.mp hz with rfl | hz'
          · exact originEq_mem_equilibriumSet r k D
          · rw [mem_singleton_iff.mp hz']; exact hp_mem
        calc 2 = ({originEq, coexistenceEq r k D} : Set (ℝ × ℝ)).ncard := by
              rw [ncard_insert_of_notMem (by simpa using hne), ncard_singleton]
          _ ≤ (equilibriumSet r k D).ncard := ncard_le_ncard hsub hfin
    simp only [mem_insert_iff, mem_singleton_iff]
    omega

/-- Concrete positive parameters `(r, k, D) = (1, 1, 1)` realizing exactly `2` equilibria. -/
theorem exists_ncard_equilibriumSet_eq_two :
    ∃ r > 0, ∃ k > 0, ∃ D > 0, (equilibriumSet r k D).ncard = 2 := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, ?_⟩
  rw [← (bijOn_isolatedPatch2_equilibriumSet one_ne_zero one_ne_zero).image_eq,
    ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)]
  have hset : {x₁ : ℝ | (eqQuartic 1 1 1).IsRoot x₁} = {0, 1} := by
    ext x₁
    simp only [mem_ofPred_eq, Polynomial.IsRoot.def, eval_eqQuartic, eqQuarticEval_def,
      mem_insert_iff, mem_singleton_iff]
    have hfac : -(1 / 1) / 1 ^ 2 * x₁ ^ 4 - 2 * (1 / 1) * (1 - 1) / 1 ^ 2 * x₁ ^ 3 +
        (1 / 1 - 1 / 1 * (1 - 1) ^ 2 / 1 ^ 2 - 1) * x₁ ^ 2 + (1 + 1 - 1 / 1) * x₁ =
        -x₁ * (x₁ - 1) * ((x₁ + 1 / 2) ^ 2 + 3 / 4) := by ring
    rw [hfac]
    have hpos : (x₁ + 1 / 2) ^ 2 + 3 / 4 ≠ 0 := by positivity
    rw [mul_eq_zero, or_iff_left hpos, mul_eq_zero, neg_eq_zero, sub_eq_zero]
  rw [hset, ncard_insert_of_notMem (by norm_num), ncard_singleton]

/-- Concrete positive parameters `(r, k, D) = (1, 4, 1 / 2)` realizing exactly `3` equilibria. -/
theorem exists_ncard_equilibriumSet_eq_three :
    ∃ r > 0, ∃ k > 0, ∃ D > 0, (equilibriumSet r k D).ncard = 3 := by
  refine ⟨1, zero_lt_one, 4, by norm_num, 1 / 2, by norm_num, ?_⟩
  rw [← (bijOn_isolatedPatch2_equilibriumSet (by norm_num) (by norm_num)).image_eq,
    ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)]
  have hset : {x₁ : ℝ | (eqQuartic 1 4 (1 / 2)).IsRoot x₁} = {0, 3 / 2, -1 / 2} := by
    ext x₁
    simp only [mem_ofPred_eq, Polynomial.IsRoot.def, eval_eqQuartic, eqQuarticEval_def,
      mem_insert_iff, mem_singleton_iff]
    have hfac : -(1 / 4) / (1 / 2) ^ 2 * x₁ ^ 4 -
        2 * (1 / 4) * (1 / 2 - 1) / (1 / 2) ^ 2 * x₁ ^ 3 +
        (1 / (1 / 2) - 1 / 4 * (1 / 2 - 1) ^ 2 / (1 / 2) ^ 2 - 1) * x₁ ^ 2 +
        (1 + 1 - 1 / (1 / 2)) * x₁ =
        -(x₁ ^ 2 * (x₁ - 3 / 2) * (x₁ - (-1 / 2))) := by ring
    rw [hfac, neg_eq_zero, mul_eq_zero, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero,
      or_assoc]
  rw [hset, ncard_insert_of_notMem (by norm_num), ncard_insert_of_notMem (by norm_num),
    ncard_singleton]

/-- Concrete positive parameters `(r, k, D) = (1, 1, 3 / 10)` realizing exactly `4` equilibria. -/
theorem exists_ncard_equilibriumSet_eq_four :
    ∃ r > 0, ∃ k > 0, ∃ D > 0, (equilibriumSet r k D).ncard = 4 := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, 3 / 10, by norm_num, ?_⟩
  rw [← (bijOn_isolatedPatch2_equilibriumSet one_ne_zero (by norm_num)).image_eq,
    ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)]
  have hset : {x₁ : ℝ | (eqQuartic 1 1 (3 / 10)).IsRoot x₁} = {0, 1, 3 / 5, -1 / 5} := by
    ext x₁
    simp only [mem_ofPred_eq, Polynomial.IsRoot.def, eval_eqQuartic, eqQuarticEval_def,
      mem_insert_iff, mem_singleton_iff]
    have hfac : -(1 / 1) / (3 / 10) ^ 2 * x₁ ^ 4 -
        2 * (1 / 1) * (3 / 10 - 1) / (3 / 10) ^ 2 * x₁ ^ 3 +
        (1 / (3 / 10) - 1 / 1 * (3 / 10 - 1) ^ 2 / (3 / 10) ^ 2 - 1) * x₁ ^ 2 +
        (1 + 1 - 1 / (3 / 10)) * x₁ =
        -(100 / 9 : ℝ) * x₁ * (x₁ - 1) * (x₁ - 3 / 5) * (x₁ - (-1 / 5)) := by ring
    rw [hfac, mul_eq_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero]
    simp only [sub_eq_zero]
    constructor
    · rintro ((((h0 | h1) | h2) | h3) | h4)
      · norm_num at h0
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  rw [hset, ncard_insert_of_notMem (by norm_num), ncard_insert_of_notMem (by norm_num),
    ncard_insert_of_notMem (by norm_num), ncard_singleton]

/-! ### 3. Infinite-Dispersal Polynomial Limit (`D → ∞`) -/

/-- On any bounded subset `K ⊆ ℝ`, `eqQuarticEval r k D` converges uniformly to
`limitQuadraticEval r k` as `D → ∞`. -/
theorem tendstoUniformlyOn_eqQuarticEval_of_isBounded (r k : ℝ) {K : Set ℝ}
    (hK : Bornology.IsBounded K) :
    TendstoUniformlyOn (fun D x₁ ↦ eqQuarticEval r k D x₁) (limitQuadraticEval r k) atTop K := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : ℝ)
  let B : ℝ := max R 1
  have hB1 : 1 ≤ B := le_max_right R 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  let α : ℝ := r / k
  let C : ℝ := (2 * |α| + |r + 2 * α| + |r| + 4 * |α|) * B ^ 4 + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop (max 1 (C / ε + 1))] with D hD x₁ hx₁
  have hD1 : 1 ≤ D := (le_max_left 1 _).trans hD
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hDC : C / ε < D :=
    lt_of_lt_of_le (by linarith : C / ε < C / ε + 1) ((le_max_right 1 _).trans hD)
  have hx_le : |x₁| ≤ B := by
    have hmem := hR hx₁
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left R 1)
  have hB4 : B ≤ B ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hB1 (by omega : 1 ≤ 4)
  have hx1_4 : |x₁| ≤ B ^ 4 := hx_le.trans hB4
  have hx2_4 : |x₁| ^ 2 ≤ B ^ 4 :=
    (pow_le_pow_left₀ (abs_nonneg x₁) hx_le 2).trans (pow_le_pow_right₀ hB1 (by omega))
  have hx3_4 : |x₁| ^ 3 ≤ B ^ 4 :=
    (pow_le_pow_left₀ (abs_nonneg x₁) hx_le 3).trans (pow_le_pow_right₀ hB1 (by omega))
  have hx4_4 : |x₁| ^ 4 ≤ B ^ 4 := pow_le_pow_left₀ (abs_nonneg x₁) hx_le 4
  rw [Real.dist_eq, eqQuarticEval_def, limitQuadraticEval_def]
  have hid : -(r / k + 1) * x₁ ^ 2 + (1 + r) * x₁ -
      (-(r / k) / D ^ 2 * x₁ ^ 4 - 2 * (r / k) * (D - 1) / D ^ 2 * x₁ ^ 3 +
        (r / D - r / k * (D - 1) ^ 2 / D ^ 2 - 1) * x₁ ^ 2 + (1 + r - r / D) * x₁) =
      (2 * α * x₁ ^ 3 - (r + 2 * α) * x₁ ^ 2 + r * x₁) / D +
        (α * x₁ ^ 4 - 2 * α * x₁ ^ 3 + α * x₁ ^ 2) / D ^ 2 := by
    dsimp [α]
    field_simp [hD_pos.ne']
    ring
  rw [hid]
  have hnum1 : |2 * α * x₁ ^ 3 - (r + 2 * α) * x₁ ^ 2 + r * x₁| ≤
      (2 * |α| + |r + 2 * α| + |r|) * B ^ 4 := by
    have ha := abs_add_le (2 * α * x₁ ^ 3 - (r + 2 * α) * x₁ ^ 2) (r * x₁)
    have hb := abs_sub (2 * α * x₁ ^ 3) ((r + 2 * α) * x₁ ^ 2)
    rw [abs_mul, abs_mul, abs_two, abs_pow, abs_mul, abs_pow] at hb
    rw [abs_mul] at ha
    nlinarith [abs_nonneg α, abs_nonneg (r + 2 * α), abs_nonneg r]
  have hnum2 : |α * x₁ ^ 4 - 2 * α * x₁ ^ 3 + α * x₁ ^ 2| ≤ 4 * |α| * B ^ 4 := by
    have ha := abs_add_le (α * x₁ ^ 4 - 2 * α * x₁ ^ 3) (α * x₁ ^ 2)
    have hb := abs_sub (α * x₁ ^ 4) (2 * α * x₁ ^ 3)
    rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_two, abs_pow] at hb
    rw [abs_mul, abs_pow] at ha
    nlinarith [abs_nonneg α]
  have hDsq : D ≤ D ^ 2 := by nlinarith
  have hsum : |(2 * α * x₁ ^ 3 - (r + 2 * α) * x₁ ^ 2 + r * x₁) / D +
      (α * x₁ ^ 4 - 2 * α * x₁ ^ 3 + α * x₁ ^ 2) / D ^ 2| < C / D := by
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_div, abs_of_pos hD_pos, abs_div, abs_of_pos (sq_pos_of_pos hD_pos)]
    have h2le : |α * x₁ ^ 4 - 2 * α * x₁ ^ 3 + α * x₁ ^ 2| / D ^ 2 ≤
        4 * |α| * B ^ 4 / D := by
      calc |α * x₁ ^ 4 - 2 * α * x₁ ^ 3 + α * x₁ ^ 2| / D ^ 2
        _ ≤ 4 * |α| * B ^ 4 / D ^ 2 := div_le_div_of_nonneg_right hnum2 (sq_nonneg D)
        _ ≤ 4 * |α| * B ^ 4 / D :=
            div_le_div_of_nonneg_left (by positivity) hD_pos hDsq
    have h1le : |2 * α * x₁ ^ 3 - (r + 2 * α) * x₁ ^ 2 + r * x₁| / D ≤
        (2 * |α| + |r + 2 * α| + |r|) * B ^ 4 / D :=
      div_le_div_of_nonneg_right hnum1 hD_pos.le
    calc |2 * α * x₁ ^ 3 - (r + 2 * α) * x₁ ^ 2 + r * x₁| / D +
          |α * x₁ ^ 4 - 2 * α * x₁ ^ 3 + α * x₁ ^ 2| / D ^ 2
      _ ≤ ((2 * |α| + |r + 2 * α| + |r| + 4 * |α|) * B ^ 4) / D := by
          linarith [show (2 * |α| + |r + 2 * α| + |r|) * B ^ 4 / D + 4 * |α| * B ^ 4 / D =
              (2 * |α| + |r + 2 * α| + |r| + 4 * |α|) * B ^ 4 / D by ring]
      _ < C / D := by dsimp [C]; exact div_lt_div_of_pos_right (by linarith) hD_pos
  exact hsum.trans ((div_lt_iff₀ hD_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hDC))

/-- On any compact set `K ⊆ ℝ`, `eqQuarticEval r k D` converges uniformly to
`limitQuadraticEval r k` as `D → ∞`. -/
theorem tendstoUniformlyOn_eqQuarticEval (r k : ℝ) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun D x₁ ↦ eqQuarticEval r k D x₁) (limitQuadraticEval r k) atTop K :=
  tendstoUniformlyOn_eqQuarticEval_of_isBounded r k hK.isBounded

/-- Algebraic equivalence `(k + k r) / (r + k) = (1 + r) / (r / k + 1)` for `r > 0` and `k > 0`. -/
theorem limitCoexistenceCoord_eq_div {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    limitCoexistenceCoord r k = (1 + r) / (r / k + 1) := by
  rw [limitCoexistenceCoord_def]
  have hrk : r + k ≠ 0 := (add_pos hr hk).ne'
  have hdiv : r / k + 1 ≠ 0 := (add_pos (div_pos hr hk) zero_lt_one).ne'
  field_simp [hk.ne', hrk, hdiv]

/-- For `r > 0` and `k > 0`, the roots of `limitQuadraticEval r k` are `0` and
`limitCoexistenceCoord r k`. -/
theorem limitQuadraticEval_eq_zero_iff {r k : ℝ} (hr : 0 < r) (hk : 0 < k) {x₁ : ℝ} :
    limitQuadraticEval r k x₁ = 0 ↔ x₁ = 0 ∨ x₁ = limitCoexistenceCoord r k := by
  rw [limitQuadraticEval_def, limitCoexistenceCoord_eq_div hr hk]
  dsimp only
  have hpos : 0 < r / k + 1 := add_pos (div_pos hr hk) zero_lt_one
  have hfac : -(r / k + 1) * x₁ ^ 2 + (1 + r) * x₁ =
      x₁ * (-(r / k + 1) * x₁ + (1 + r)) := by ring
  rw [hfac, mul_eq_zero]
  refine or_congr_right ?_
  constructor
  · intro h
    rw [eq_div_iff hpos.ne']
    linarith
  · intro hx
    have hne : r / k + 1 ≠ 0 := hpos.ne'
    rw [hx]
    field_simp
    ring

/-! ### 4. Multiplicity of Zero as a Quartic Root -/

private lemma le_rootMultiplicity_zero_eqQuartic_iff {r k D : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hD : D ≠ 0) (m : ℕ) :
    m ≤ (eqQuartic r k D).rootMultiplicity 0 ↔
      ∀ d < m, (eqQuartic r k D).coeff d = 0 := by
  cases m with
  | zero => simp
  | succ n =>
    have hp0 := eqQuartic_ne_zero hr hk hD
    rw [Nat.succ_le_iff, ← not_le, Polynomial.rootMultiplicity_le_iff hp0 0 n, not_not,
      Polynomial.C_0, sub_zero, Polynomial.X_pow_dvd_iff]

/-- Equivalence between the dispersal threshold `D = r / (1 + r)` and `D ≠ 1 ∧ r = D / (1 - D)` for
`r > 0`. -/
theorem eq_originThreshold_iff {r D : ℝ} (hr : 0 < r) :
    D = r / (1 + r) ↔ D ≠ 1 ∧ r = D / (1 - D) := by
  have h1r : 0 < 1 + r := by linarith
  constructor
  · rintro rfl
    have hne1 : r / (1 + r) ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq h1r.ne'] at h
      linarith
    refine ⟨hne1, ?_⟩
    have hsub : 1 - r / (1 + r) = 1 / (1 + r) := by field_simp [h1r.ne']; ring
    rw [hsub]
    field_simp [h1r.ne']
  · rintro ⟨hne1, hrD⟩
    have hsub : 1 - D ≠ 0 := sub_ne_zero.mpr hne1.symm
    rw [hrD]
    have hden : 1 + D / (1 - D) = 1 / (1 - D) := by field_simp [hsub]; ring
    rw [hden]
    field_simp [hsub]

/-- For `r > 0`, `k > 0`, and `D ≠ 0`, `0` has multiplicity `1` in `eqQuartic r k D` if and only if
`D ≠ r / (1 + r)`. -/
theorem rootMultiplicity_zero_eqQuartic_eq_one_iff {r k D : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hD : D ≠ 0) :
    (eqQuartic r k D).rootMultiplicity 0 = 1 ↔ D ≠ r / (1 + r) := by
  have hge1 : 1 ≤ (eqQuartic r k D).rootMultiplicity 0 := by
    rw [le_rootMultiplicity_zero_eqQuartic_iff hr hk hD 1]
    intro d hd
    obtain rfl : d = 0 := by omega
    exact coeff_eqQuartic_zero r k D
  have hge2 : 2 ≤ (eqQuartic r k D).rootMultiplicity 0 ↔ D = r / (1 + r) := by
    rw [le_rootMultiplicity_zero_eqQuartic_iff hr hk hD 2]
    constructor
    · intro h
      have hc1 := h 1 (by omega)
      rw [coeff_eqQuartic_one] at hc1
      have h1r : 0 < 1 + r := by linarith
      rw [eq_div_iff h1r.ne']
      have : r / D = 1 + r := by linarith
      have hmul := (eq_div_iff hD).mp this.symm
      linarith
    · intro hD_eq d hd
      interval_cases d
      · exact coeff_eqQuartic_zero r k D
      · rw [coeff_eqQuartic_one, hD_eq]
        have h1r : 0 < 1 + r := by linarith
        field_simp [hr.ne', h1r.ne']
        ring
  constructor
  · intro h1 hD_eq
    have := hge2.mpr hD_eq
    omega
  · intro hne
    have : ¬ 2 ≤ (eqQuartic r k D).rootMultiplicity 0 := mt hge2.mp hne
    omega

/-- For `r > 0`, `k > 0`, and `D ≠ 0`, `0` has multiplicity at least `2` in `eqQuartic r k D` if
and only if `D = r / (1 + r)`. -/
theorem rootMultiplicity_zero_eqQuartic_ge_two_iff {r k D : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hD : D ≠ 0) :
    2 ≤ (eqQuartic r k D).rootMultiplicity 0 ↔ D = r / (1 + r) := by
  have hge1 : 1 ≤ (eqQuartic r k D).rootMultiplicity 0 := by
    rw [le_rootMultiplicity_zero_eqQuartic_iff hr hk hD 1]
    intro d hd
    obtain rfl : d = 0 := by omega
    exact coeff_eqQuartic_zero r k D
  have h1 := rootMultiplicity_zero_eqQuartic_eq_one_iff hr hk hD
  constructor
  · intro h2
    by_contra hne
    have := h1.mpr hne
    omega
  · intro heq
    by_contra hlt
    push Not at hlt
    exact (h1.mp (by omega)) heq

private lemma coeff_two_eq_zero_at_threshold {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    (eqQuartic r k (r / (1 + r))).coeff 2 = 0 ↔ k = 1 / r ^ 2 := by
  have h1r : 0 < 1 + r := by linarith
  rw [coeff_eqQuartic_two]
  have hid : r / (r / (1 + r)) -
      r / k * (r / (1 + r) - 1) ^ 2 / (r / (1 + r)) ^ 2 - 1 =
      (k * r ^ 2 - 1) / (k * r) := by
    field_simp [hr.ne', hk.ne', h1r.ne']
    ring
  rw [hid, div_eq_zero_iff, or_iff_left (mul_pos hk hr).ne', sub_eq_zero]
  constructor
  · intro h
    rw [eq_div_iff (sq_pos_of_pos hr).ne']
    exact h
  · intro h
    rw [h]
    field_simp [hr.ne']

private lemma coeff_three_ne_zero_at_threshold {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    (eqQuartic r k (r / (1 + r))).coeff 3 ≠ 0 := by
  have h1r : 0 < 1 + r := by linarith
  rw [coeff_eqQuartic_three]
  have hid : -(2 * (r / k) * (r / (1 + r) - 1)) / (r / (1 + r)) ^ 2 =
      2 * (1 + r) / (k * r) := by
    field_simp [hr.ne', hk.ne', h1r.ne']
    ring
  rw [hid]
  positivity

/-- For `r > 0`, `k > 0`, and `D ≠ 0`, `0` has multiplicity `2` in `eqQuartic r k D` if and only if
`D ≠ 1`, `r = D / (1 - D)`, and `k ≠ 1 / r ^ 2`. -/
theorem rootMultiplicity_zero_eqQuartic_eq_two_iff {r k D : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hD : D ≠ 0) :
    (eqQuartic r k D).rootMultiplicity 0 = 2 ↔ D ≠ 1 ∧ r = D / (1 - D) ∧ k ≠ 1 / r ^ 2 := by
  have h2 := rootMultiplicity_zero_eqQuartic_ge_two_iff hr hk hD
  have h3 := le_rootMultiplicity_zero_eqQuartic_iff hr hk hD 3
  constructor
  · intro hm2
    have hD_eq : D = r / (1 + r) := h2.mp (by omega)
    obtain ⟨hne1, hrD⟩ := (eq_originThreshold_iff hr).mp hD_eq
    refine ⟨hne1, hrD, fun hk_eq ↦ ?_⟩
    have hc2 : (eqQuartic r k D).coeff 2 = 0 := by
      rw [hD_eq]
      exact (coeff_two_eq_zero_at_threshold hr hk).mpr hk_eq
    have hge3 : 3 ≤ (eqQuartic r k D).rootMultiplicity 0 := by
      rw [h3]
      intro d hd
      interval_cases d
      · exact coeff_eqQuartic_zero r k D
      · exact (le_rootMultiplicity_zero_eqQuartic_iff hr hk hD 2).mp (h2.mpr hD_eq) 1 (by omega)
      · exact hc2
    omega
  · rintro ⟨hne1, hrD, hkne⟩
    have hD_eq : D = r / (1 + r) := (eq_originThreshold_iff hr).mpr ⟨hne1, hrD⟩
    have hge2 : 2 ≤ (eqQuartic r k D).rootMultiplicity 0 := h2.mpr hD_eq
    have hn3 : ¬ 3 ≤ (eqQuartic r k D).rootMultiplicity 0 := by
      rw [h3]
      intro hall
      have hc2 := hall 2 (by omega)
      rw [hD_eq, coeff_two_eq_zero_at_threshold hr hk] at hc2
      exact hkne hc2
    omega

/-- For `r > 0`, `k > 0`, and `D ≠ 0`, `0` has multiplicity `3` in `eqQuartic r k D` if and only if
`D ≠ 1`, `r = D / (1 - D)`, and `k = 1 / r ^ 2`. -/
theorem rootMultiplicity_zero_eqQuartic_eq_three_iff {r k D : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hD : D ≠ 0) :
    (eqQuartic r k D).rootMultiplicity 0 = 3 ↔ D ≠ 1 ∧ r = D / (1 - D) ∧ k = 1 / r ^ 2 := by
  have h2 := rootMultiplicity_zero_eqQuartic_ge_two_iff hr hk hD
  have h3 := le_rootMultiplicity_zero_eqQuartic_iff hr hk hD 3
  have h4 := le_rootMultiplicity_zero_eqQuartic_iff hr hk hD 4
  constructor
  · intro hm3
    have hD_eq : D = r / (1 + r) := h2.mp (by omega)
    obtain ⟨hne1, hrD⟩ := (eq_originThreshold_iff hr).mp hD_eq
    have hc2 := (h3.mp (by omega)) 2 (by omega)
    rw [hD_eq, coeff_two_eq_zero_at_threshold hr hk] at hc2
    exact ⟨hne1, hrD, hc2⟩
  · rintro ⟨hne1, hrD, hkeq⟩
    have hD_eq : D = r / (1 + r) := (eq_originThreshold_iff hr).mpr ⟨hne1, hrD⟩
    have hge3 : 3 ≤ (eqQuartic r k D).rootMultiplicity 0 := by
      rw [h3]
      intro d hd
      interval_cases d
      · exact coeff_eqQuartic_zero r k D
      · exact (le_rootMultiplicity_zero_eqQuartic_iff hr hk hD 2).mp (h2.mpr hD_eq) 1 (by omega)
      · rw [hD_eq]; exact (coeff_two_eq_zero_at_threshold hr hk).mpr hkeq
    have hn4 : ¬ 4 ≤ (eqQuartic r k D).rootMultiplicity 0 := by
      rw [h4]
      intro hall
      have hc3 := hall 3 (by omega)
      rw [hD_eq] at hc3
      exact coeff_three_ne_zero_at_threshold hr hk hc3
    omega

/-! ### 5. Bifurcation of the Origin and Source Statement Counterexamples -/

/-- Trace of the Jacobian matrix `originJacobian r D` at the origin. -/
theorem trace_originJacobian (r D : ℝ) : (originJacobian r D).trace = 1 - 2 * D + r := by
  rw [Matrix.trace_fin_two, originJacobian_zero_zero, originJacobian_one_one]
  ring

/-- Determinant of the Jacobian matrix `originJacobian r D` at the origin. -/
theorem det_originJacobian (r D : ℝ) : (originJacobian r D).det = r - D - D * r := by
  rw [Matrix.det_fin_two, originJacobian_zero_zero, originJacobian_zero_one,
    originJacobian_one_zero, originJacobian_one_one]
  ring

private lemma originEig_sum (r D : ℝ) :
    originEigPlus r D + originEigMinus r D = 1 - 2 * D + r := by
  rw [originEigPlus_def, originEigMinus_def]
  ring

private lemma originEig_mul (r D : ℝ) :
    originEigPlus r D * originEigMinus r D = r - D - D * r := by
  rw [originEigPlus_def, originEigMinus_def]
  have hsq : Real.sqrt (4 * D ^ 2 + (1 - r) ^ 2) ^ 2 = 4 * D ^ 2 + (1 - r) ^ 2 :=
    Real.sq_sqrt (by positivity)
  calc (1 - 2 * D + r + Real.sqrt (4 * D ^ 2 + (1 - r) ^ 2)) / 2 *
        ((1 - 2 * D + r - Real.sqrt (4 * D ^ 2 + (1 - r) ^ 2)) / 2)
    _ = ((1 - 2 * D + r) ^ 2 - Real.sqrt (4 * D ^ 2 + (1 - r) ^ 2) ^ 2) / 4 := by ring
    _ = r - D - D * r := by rw [hsq]; ring

/-- Planar characteristic roots of `originJacobian r D` are `originEigPlus r D` and
`originEigMinus r D`. -/
theorem isPlanarCharRoot_originJacobian_iff (r D : ℝ) (μ : ℂ) :
    ODE.IsPlanarCharRoot (1 - D) D D (r - D) μ ↔
      μ = (originEigPlus r D : ℂ) ∨ μ = (originEigMinus r D : ℂ) := by
  rw [ODE.isPlanarCharRoot_iff]
  have hsum : (1 - D + (r - D) : ℝ) = originEigPlus r D + originEigMinus r D := by
    rw [originEig_sum]; ring
  have hdet : ((1 - D) * (r - D) - D * D : ℝ) = originEigPlus r D * originEigMinus r D := by
    rw [originEig_mul]; ring
  rw [hsum, hdet]
  push_cast
  have hfac : μ ^ 2 - ((originEigPlus r D : ℂ) + (originEigMinus r D : ℂ)) * μ +
      (originEigPlus r D : ℂ) * (originEigMinus r D : ℂ) =
      (μ - (originEigPlus r D : ℂ)) * (μ - (originEigMinus r D : ℂ)) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Complex roots of the characteristic polynomial of `originJacobian r D` are `originEigPlus r D`
and `originEigMinus r D`. -/
theorem charpoly_originJacobian_roots (r D : ℝ) (μ : ℂ) :
    ((originJacobian r D).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = (originEigPlus r D : ℂ) ∨ μ = (originEigMinus r D : ℂ) := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, originJacobian_zero_zero, originJacobian_zero_one,
    originJacobian_one_zero, originJacobian_one_one]
  exact isPlanarCharRoot_originJacobian_iff r D μ

/-- Ordering `originEigMinus r D ≤ originEigPlus r D` of the origin eigenvalues. -/
theorem originEigMinus_le_originEigPlus (r D : ℝ) :
    originEigMinus r D ≤ originEigPlus r D := by
  rw [originEigMinus_def, originEigPlus_def]
  linarith [Real.sqrt_nonneg (4 * D ^ 2 + (1 - r) ^ 2)]

/-- For `r > 0` and every `D : ℝ`, the larger eigenvalue `originEigPlus r D` of `J(0, 0)` is
strictly positive. -/
theorem originEigPlus_pos {r : ℝ} (hr : 0 < r) (D : ℝ) : 0 < originEigPlus r D := by
  rw [originEigPlus_def]
  rcases lt_or_ge (2 * D - 1 - r) 0 with hlt | hge
  · linarith [Real.sqrt_nonneg (4 * D ^ 2 + (1 - r) ^ 2)]
  · have hsq : (2 * D - 1 - r) ^ 2 < 4 * D ^ 2 + (1 - r) ^ 2 := by
      have hid : 4 * D ^ 2 + (1 - r) ^ 2 - (2 * D - 1 - r) ^ 2 =
          2 * (2 * D - 1 - r) * (1 + r) + 2 * (1 + r ^ 2) := by ring
      nlinarith [sq_nonneg r]
    have hlt_sqrt : 2 * D - 1 - r < Real.sqrt (4 * D ^ 2 + (1 - r) ^ 2) := by
      rw [← Real.sqrt_sq hge]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    linarith

/-- For `r > 0`, `0 < originEigMinus r D` holds if and only if `D < r / (1 + r)`. -/
theorem originEigMinus_pos_iff {r : ℝ} (hr : 0 < r) (D : ℝ) :
    0 < originEigMinus r D ↔ D < r / (1 + r) := by
  have hp := originEigPlus_pos hr D
  have h1r : 0 < 1 + r := by linarith
  rw [← mul_pos_iff_of_pos_left hp, originEig_mul, lt_div_iff₀ h1r]
  constructor <;> intro h <;> nlinarith

/-- For `r > 0`, `originEigMinus r D < 0` holds if and only if `r / (1 + r) < D`. -/
theorem originEigMinus_neg_iff {r : ℝ} (hr : 0 < r) (D : ℝ) :
    originEigMinus r D < 0 ↔ r / (1 + r) < D := by
  have hp := originEigPlus_pos hr D
  have h1r : 0 < 1 + r := by linarith
  have hmul : originEigPlus r D * originEigMinus r D < 0 ↔ originEigMinus r D < 0 :=
    ⟨fun h ↦ neg_of_mul_neg_right h hp.le, mul_neg_of_pos_of_neg hp⟩
  rw [← hmul, originEig_mul, div_lt_iff₀ h1r]
  constructor <;> intro h <;> nlinarith

/-- Equivalence between `D < r / (1 + r)` and `D < 1 ∧ D / (1 - D) < r` for `r > 0`. -/
theorem dispersal_lt_originThreshold_iff {r : ℝ} (hr : 0 < r) (D : ℝ) :
    D < r / (1 + r) ↔ D < 1 ∧ D / (1 - D) < r := by
  have h1r : 0 < 1 + r := by linarith
  constructor
  · intro hD
    have hD1 : D < 1 := hD.trans ((div_lt_one h1r).mpr (by linarith))
    refine ⟨hD1, (div_lt_iff₀ (sub_pos.mpr hD1)).mpr ?_⟩
    have := (lt_div_iff₀ h1r).mp hD
    nlinarith
  · rintro ⟨hD1, hrD⟩
    rw [lt_div_iff₀ h1r]
    have := (div_lt_iff₀ (sub_pos.mpr hD1)).mp hrD
    nlinarith

private lemma not_isLyapunovStable_of_neg_isLocallyAsymptoticallyStable {f : ℝ × ℝ → ℝ × ℝ}
    (hlip : LocallyLipschitzOn univ (fun p ↦ -f p))
    (hback : ODE.IsLocallyAsymptoticallyStable (fun p ↦ -f p) (0, 0)) :
    ¬ ODE.IsLyapunovStable f (0, 0) := by
  intro hstab
  obtain ⟨hback_stab, δ_b, hδ_b, hattr⟩ := hback
  obtain ⟨δ₁, hδ₁, htrap₁⟩ := hback_stab.2 1 zero_lt_one
  let r₀ : ℝ := min (δ_b / 2) (min (δ₁ / 2) (1 / 2))
  have hr₀ : 0 < r₀ := lt_min (half_pos hδ_b) (lt_min (half_pos hδ₁) (by norm_num))
  let p₀ : ℝ × ℝ := (r₀, 0)
  have hp₀_norm : ‖p₀‖ = r₀ := by
    change max |r₀| |(0 : ℝ)| = r₀
    rw [abs_of_pos hr₀, abs_zero, max_eq_left hr₀.le]
  have hp₀_sub : ‖p₀ - (0, 0)‖ = r₀ := by
    rw [show p₀ - (0, 0) = p₀ from sub_zero p₀]
    exact hp₀_norm
  obtain ⟨y, hy_sol, _⟩ := ODE.exists_globalForwardODESol_of_compact_trap
    isOpen_univ hlip (isCompact_closedBall (0 : ℝ × ℝ) 1) (subset_univ _)
    (by rw [Metric.mem_closedBall, dist_zero_right, hp₀_norm]
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num)))
    (fun T hT y hy t ht ↦ by
      have hlt := htrap₁ T hT y (by rw [hy.apply_zero]; exact hy)
        (by rw [hy.apply_zero, hp₀_sub]
            exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁)) t ht
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [show y t - (0, 0) = y t from sub_zero (y t)] at hlt
      exact hlt.le)
  have hy_tend := hattr y (by rw [hy_sol.apply_zero]; exact hy_sol)
    (by rw [hy_sol.apply_zero, hp₀_sub]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_b))
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 r₀ hr₀
  have hev := hy_tend.eventually (Metric.ball_mem_nhds (0, 0) hδ)
  obtain ⟨T, hT_ball, hT_ge⟩ := (hev.and (eventually_ge_atTop (0 : ℝ))).exists
  rw [dist_eq_norm] at hT_ball
  let x : ℝ → ℝ × ℝ := fun t ↦ y (T - t)
  have hx_sol : ODE.IsLocalForwardODESol f univ (x 0) T x := by
    refine ⟨hT_ge, rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hy_restr := (hy_sol.restrict_Icc hT_ge).hasDerivWithinAt
      (t := T - t) ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
    have hinner := ((hasDerivAt_id t).const_sub T).hasDerivWithinAt (s := Icc 0 T)
    have hmaps : MapsTo (fun u : ℝ ↦ T - u) (Icc 0 T) (Icc 0 T) :=
      fun u hu ↦ ⟨sub_nonneg.mpr hu.2, sub_le_self T hu.1⟩
    exact (hy_restr.scomp t hinner hmaps).congr_deriv (by simp [x])
  have hlt := hδ_stab T hT_ge x hx_sol (by simpa [x] using hT_ball) T ⟨hT_ge, le_rfl⟩
  have hxT : x T = p₀ := by simp [x, hy_sol.apply_zero]
  rw [hxT, hp₀_sub] at hlt
  exact lt_irrefl r₀ hlt

/-- **Repelling-node characterization of the origin** (repairing the inverted inequality direction
in `def_arXive.tex:238-254`): for `r > 0`, both eigenvalues of `J(0, 0)` are strictly positive,
`(0, 0)` is locally asymptotically stable in backward time, and `(0, 0)` is Lyapunov unstable in
forward time if and only if `D < r / (1 + r)`. -/
theorem origin_repelling_node_iff (k : ℝ) {r D : ℝ} (hr : 0 < r) :
    (0 < originEigMinus r D ∧ 0 < originEigPlus r D ∧
      ODE.IsLocallyAsymptoticallyStable (fun p ↦ -metapopField r k D p) (0, 0) ∧
      ¬ ODE.IsLyapunovStable (metapopField r k D) (0, 0)) ↔ D < r / (1 + r) := by
  refine ⟨fun h ↦ (originEigMinus_pos_iff hr D).mp h.1, fun hD ↦ ?_⟩
  have hminus : 0 < originEigMinus r D := (originEigMinus_pos_iff hr D).mpr hD
  have hplus : 0 < originEigPlus r D := originEigPlus_pos hr D
  have hfderiv : HasFDerivAt (fun p ↦ -metapopField r k D p)
      (ODE.prodMatrixCLM (-originJacobian r D)) (0, 0) := by
    refine (hasFDerivAt_metapopField_origin r k D).neg.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p ↦ ?_
    ext <;> simp [ODE.prodMatrixCLM_apply] <;> ring
  have htr : (-originJacobian r D).trace < 0 := by
    rw [Matrix.trace_neg, trace_originJacobian, ← originEig_sum]
    linarith
  have hdet : 0 < (-originJacobian r D).det := by
    rw [Matrix.det_fin_two, Matrix.neg_apply, Matrix.neg_apply, Matrix.neg_apply, Matrix.neg_apply]
    have heq : -(originJacobian r D 0 0) * -(originJacobian r D 1 1) -
        -(originJacobian r D 0 1) * -(originJacobian r D 1 0) = (originJacobian r D).det := by
      rw [Matrix.det_fin_two]; ring
    rw [heq, det_originJacobian, ← originEig_mul]
    exact mul_pos hplus hminus
  have hback : ODE.IsLocallyAsymptoticallyStable (fun p ↦ -metapopField r k D p) (0, 0) :=
    ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz (by simp) hfderiv htr hdet
  have hlip : LocallyLipschitzOn univ (fun p ↦ -metapopField r k D p) :=
    ((contDiff_metapopField r k D).neg.of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).locallyLipschitz.locallyLipschitzOn
  exact ⟨hminus, hplus, hback, not_isLyapunovStable_of_neg_isLocallyAsymptoticallyStable hlip hback⟩

/-- Growth-rate form `D < 1 ∧ D / (1 - D) < r` of the origin repelling-node characterization. -/
theorem origin_repelling_node_div_iff (k : ℝ) {r D : ℝ} (hr : 0 < r) :
    (0 < originEigMinus r D ∧ 0 < originEigPlus r D ∧
      ODE.IsLocallyAsymptoticallyStable (fun p ↦ -metapopField r k D p) (0, 0) ∧
      ¬ ODE.IsLyapunovStable (metapopField r k D) (0, 0)) ↔ D < 1 ∧ D / (1 - D) < r :=
  (origin_repelling_node_iff k hr).trans (dispersal_lt_originThreshold_iff hr D)

/-- When `r / (1 + r) < D`, the origin is a hyperbolic planar saddle of `metapopField r k D`
admitting `C^n` local stable and unstable manifold graphs and nontrivial stable/unstable
trajectories for every `n ≥ 1`. -/
theorem origin_saddle_localManifolds (k : ℝ) {r D : ℝ} (hr : 0 < r) (hD : r / (1 + r) < D)
    {n : ℕ} (hn : 1 ≤ n) :
    let A := ODE.prodMatrixCLM (originJacobian r D)
    ∃ P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      IsIdempotentElem P ∧ Commute A P ∧
      P ≠ 0 ∧ ContinuousLinearMap.id ℝ (ℝ × ℝ) - P ≠ 0 ∧
      (∃ K α : ℝ≥0, 0 < K ∧ 0 < α ∧
        (∀ t : ℝ, 0 ≤ t → ∀ v : ℝ × ℝ,
          ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
        (∀ t : ℝ, t ≤ 0 → ∀ v : ℝ × ℝ,
          ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)) ∧
      (∃ r₀ > 0, ∃ ρ > 0, ∃ g : (ℝ × ℝ) → (ℝ × ℝ), ∃ C : ℝ≥0,
        LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ Metric.closedBall (0 : ℝ × ℝ) ρ, ContDiffAt ℝ n g z) ∧
        (∀ z, P (g z) = 0) ∧ (∀ z, g (P z) = g z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ,
            IsIntegralCurveOn y (fun _ w ↦ metapopField r k D ((0, 0) + w)) (Ici 0) ∧
            y 0 = z ∧ MapsTo y (Ici 0) (Metric.closedBall 0 r₀)) ∧ ‖P z‖ ≤ ρ} =
          (fun z ↦ z + g z) '' (Set.range P ∩ Metric.closedBall 0 ρ)) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ metapopField r k D w) (Ici 0) ∧
        y 0 ≠ (0, 0) ∧ Tendsto y atTop (𝓝 (0, 0))) ∧
      (∃ r₀ > 0, ∃ ρ > 0, ∃ g : (ℝ × ℝ) → (ℝ × ℝ), ∃ C : ℝ≥0,
        LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ Metric.closedBall (0 : ℝ × ℝ) ρ, ContDiffAt ℝ n g z) ∧
        (∀ z, (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) (g z) = 0) ∧
        (∀ z, g ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) z) = g z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ,
            IsIntegralCurveOn y (fun _ w ↦ metapopField r k D ((0, 0) + w)) (Iic 0) ∧
            y 0 = z ∧ MapsTo y (Iic 0) (Metric.closedBall 0 r₀)) ∧ ‖z - P z‖ ≤ ρ} =
          (fun z ↦ z + g z) ''
            (Set.range (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) ∩ Metric.closedBall 0 ρ)) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ metapopField r k D w) (Iic 0) ∧
        y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0))) := by
  have hminus : originEigMinus r D < 0 := (originEigMinus_neg_iff hr D).mpr hD
  have hplus : 0 < originEigPlus r D := originEigPlus_pos hr D
  have hdet_neg : (originJacobian r D).det < 0 := by
    rw [det_originJacobian, ← originEig_mul]
    exact mul_neg_of_pos_of_neg hplus hminus
  have hV : ContDiffAt ℝ n (metapopField r k D) (0, 0) :=
    ((contDiff_metapopField r k D).of_le (by simp : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt
  refine ODE.exists_planar_saddle_localManifolds_of_det_neg hn hV (metapopField_zero r k D)
    (hasFDerivAt_metapopField_origin r k D) ?_
  simpa [ODE.prodMatrixCLM_apply, Matrix.det_fin_two] using hdet_neg

/-- **Hyperbolic saddle characterization of the origin** (repairing the inverted inequality
direction in `def_arXive.tex:238-254`): for `r > 0`, `J(0, 0)` has eigenvalues of opposite sign
(`det J(0, 0) < 0`) and `(0, 0)` is Lyapunov unstable with nontrivial forward-stable and
backward-unstable trajectories if and only if `r / (1 + r) < D`. -/
theorem origin_saddle_iff (k : ℝ) {r D : ℝ} (hr : 0 < r) :
    (originEigMinus r D < 0 ∧ 0 < originEigPlus r D ∧ (originJacobian r D).det < 0 ∧
      ¬ ODE.IsLyapunovStable (metapopField r k D) (0, 0) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ metapopField r k D w) (Ici 0) ∧
        y 0 ≠ (0, 0) ∧ Tendsto y atTop (𝓝 (0, 0))) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ metapopField r k D w) (Iic 0) ∧
        y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0)))) ↔ r / (1 + r) < D := by
  refine ⟨fun h ↦ (originEigMinus_neg_iff hr D).mp h.1, fun hD ↦ ?_⟩
  have hminus : originEigMinus r D < 0 := (originEigMinus_neg_iff hr D).mpr hD
  have hplus : 0 < originEigPlus r D := originEigPlus_pos hr D
  have hdet : (originJacobian r D).det < 0 := by
    rw [det_originJacobian, ← originEig_mul]
    exact mul_neg_of_pos_of_neg hplus hminus
  have hc1 : ContDiffAt ℝ 1 (metapopField r k D) (0, 0) :=
    ((contDiff_metapopField r k D).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt
  have hinstab : ¬ ODE.IsLyapunovStable (metapopField r k D) (0, 0) :=
    ODE.not_isLyapunovStable_of_contDiffAt_det_neg (metapopField_zero r k D) hc1
      (hasFDerivAt_metapopField_origin r k D) hdet
  obtain ⟨_, _, _, _, _, _, _, hstab_curve, _, hunstab_curve⟩ :=
    origin_saddle_localManifolds k hr hD (n := 1) le_rfl
  exact ⟨hminus, hplus, hdet, hinstab, hstab_curve, hunstab_curve⟩

/-- Source-statement counterexample (`README.md#formalization-notes` §1): at
`(r, k, D) = (2, 1, 1 / 3)`, all standing
positivity bounds (`r > 0`, `k > 0`, `0 < D < 1`) and `r > D / (1 - D)` hold, yet both eigenvalues
of `J(0, 0)` are strictly positive (`(7 ± √13) / 6 > 0`) and `(0, 0)` is a repelling node in
backward time rather than a saddle. -/
theorem lem_ori_sign_counterexample_source :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 1 ∧
      (1 / 3 : ℝ) / (1 - 1 / 3) < 2 ∧
      originEigMinus 2 (1 / 3) = (7 - Real.sqrt 13) / 6 ∧
      originEigPlus 2 (1 / 3) = (7 + Real.sqrt 13) / 6 ∧
      0 < originEigMinus 2 (1 / 3) ∧ 0 < originEigPlus 2 (1 / 3) ∧
      (originJacobian 2 (1 / 3)).det = 1 ∧
      ODE.IsLocallyAsymptoticallyStable (fun p ↦ -metapopField 2 1 (1 / 3) p) (0, 0) := by
  have hsqrt : Real.sqrt (4 * (1 / 3 : ℝ) ^ 2 + (1 - 2) ^ 2) = Real.sqrt 13 / 3 := by
    have hnum : (4 * (1 / 3 : ℝ) ^ 2 + (1 - 2) ^ 2) = 13 / 3 ^ 2 := by norm_num
    rw [hnum, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hem : originEigMinus 2 (1 / 3) = (7 - Real.sqrt 13) / 6 := by
    rw [originEigMinus_def, hsqrt]; ring
  have hep : originEigPlus 2 (1 / 3) = (7 + Real.sqrt 13) / 6 := by
    rw [originEigPlus_def, hsqrt]; ring
  have hrep := (origin_repelling_node_iff 1 (r := 2) (D := 1 / 3) (by norm_num)).mpr (by norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hem, hep, hrep.1,
    hrep.2.1, ?_, hrep.2.2.1⟩
  rw [det_originJacobian]; norm_num

/-- Source-statement counterexample (`README.md#formalization-notes` §1): at
`(r, k, D) = (1 / 4, 1, 1 / 2)`, all
standing positivity bounds (`r > 0`, `k > 0`, `0 < D < 1`) and `r < D / (1 - D)` hold, yet
`det J(0, 0) = -3 / 8 < 0` and `λ_- < 0 < λ_+`, so `(0, 0)` is a hyperbolic saddle (unstable in
both forward and backward time) rather than a repelling node. -/
theorem lem_ori_sign_counterexample_saddle :
    (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (1 / 4 : ℝ) < (1 / 2) / (1 - 1 / 2) ∧
      (originJacobian (1 / 4) (1 / 2)).det = -3 / 8 ∧
      originEigMinus (1 / 4) (1 / 2) < 0 ∧ 0 < originEigPlus (1 / 4) (1 / 2) ∧
      ¬ ODE.IsLyapunovStable (metapopField (1 / 4) 1 (1 / 2)) (0, 0) ∧
      ¬ ODE.IsLocallyAsymptoticallyStable (fun p ↦ -metapopField (1 / 4) 1 (1 / 2) p) (0, 0) := by
  have hsad := (origin_saddle_iff 1 (r := 1 / 4) (D := 1 / 2) (by norm_num)).mpr (by norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, hsad.1, hsad.2.1,
    hsad.2.2.2.1, fun hback ↦ ?_⟩
  · rw [det_originJacobian]; norm_num
  · have hrep := origin_repelling_node_iff 1 (r := 1 / 4) (D := 1 / 2) (by norm_num)
    have hfderiv : HasFDerivAt (fun p ↦ -metapopField (1 / 4) 1 (1 / 2) p)
        (ODE.prodMatrixCLM (-originJacobian (1 / 4) (1 / 2))) (0, 0) := by
      refine (hasFDerivAt_metapopField_origin (1 / 4) 1 (1 / 2)).neg.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun p ↦ ?_
      ext <;> simp [ODE.prodMatrixCLM_apply] <;> ring
    have hc1 : ContDiffAt ℝ 1 (fun p ↦ -metapopField (1 / 4) 1 (1 / 2) p) (0, 0) :=
      ((contDiff_metapopField (1 / 4) 1 (1 / 2)).neg.of_le
        (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt
    have hdet_neg : (-originJacobian (1 / 4) (1 / 2)).det < 0 := by
      rw [Matrix.det_fin_two, Matrix.neg_apply, Matrix.neg_apply, Matrix.neg_apply,
        Matrix.neg_apply, originJacobian_zero_zero, originJacobian_zero_one,
        originJacobian_one_zero, originJacobian_one_one]
      norm_num
    exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg (by simp) hc1 hfderiv hdet_neg
      hback.isLyapunovStable

/-! ### 6. Unstable Eigenvector of the Origin and Entry into `ℐ⁺` -/

/-- For `D ≠ 0`, `originUnstableEigvec r D` is an eigenvector of `originJacobian r D` with
eigenvalue `originEigPlus r D`. -/
theorem originJacobian_mulVec_originUnstableEigvec (r : ℝ) {D : ℝ} (hD : D ≠ 0) :
    ODE.prodMatrixCLM (originJacobian r D) (originUnstableEigvec r D) =
      originEigPlus r D • originUnstableEigvec r D := by
  have hcomm : 4 * D ^ 2 + (1 - r) ^ 2 = (1 - r) ^ 2 + 4 * D ^ 2 := add_comm _ _
  have hsq : Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2) ^ 2 = (1 - r) ^ 2 + 4 * D ^ 2 :=
    Real.sq_sqrt (by positivity)
  ext
  · simp only [ODE.prodMatrixCLM_apply, originJacobian_zero_zero, originJacobian_zero_one,
      originUnstableEigvec_fst, originUnstableEigvec_snd, Prod.smul_fst, smul_eq_mul,
      originEigPlus_def, hcomm]
    have hlhs : (1 - D) * ((1 - r + Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2)) / (2 * D)) + D * 1 =
        ((1 - D) * (1 - r + Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2)) + 2 * D ^ 2) * 2 / (4 * D) := by
      field_simp [hD]; ring
    have hrhs : (1 - 2 * D + r + Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2)) / 2 *
        ((1 - r + Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2)) / (2 * D)) =
        ((1 - 2 * D + r) * (1 - r + Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2)) +
          (1 - r) * Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2) +
          Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2) ^ 2) / (4 * D) := by
      field_simp [hD]; ring
    rw [hlhs, hrhs, hsq]
    ring
  · simp only [ODE.prodMatrixCLM_apply, originJacobian_one_zero, originJacobian_one_one,
      originUnstableEigvec_fst, originUnstableEigvec_snd, Prod.smul_snd, smul_eq_mul,
      originEigPlus_def, hcomm]
    field_simp [hD]
    ring

/-- For `D > 0`, `originUnstableEigvec r D` lies strictly inside the open first quadrant
`(0, ∞) × (0, ∞)`. -/
theorem originUnstableEigvec_mem_openQuadrant (r : ℝ) {D : ℝ} (hD : 0 < D) :
    originUnstableEigvec r D ∈ openQuadrant := by
  rw [mem_openQuadrant_iff, originUnstableEigvec_fst, originUnstableEigvec_snd]
  refine ⟨?_, zero_lt_one⟩
  have hlt : |r - 1| < Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_pos_of_pos hD])
  have hnum : 0 < 1 - r + Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2) := by
    linarith [le_abs_self (r - 1)]
  exact div_pos hnum (by positivity)

private lemma originUnstableEigvec_slope_eq (r : ℝ) {D : ℝ} (hD : 0 < D) :
    2 * D / (1 - r + Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2)) =
      (r - 1 + Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2)) / (2 * D) := by
  have hpos : 0 < 1 - r + Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2) := by
    have hv := (mem_openQuadrant_iff.mp (originUnstableEigvec_mem_openQuadrant r hD)).1
    rw [originUnstableEigvec_fst, div_pos_iff_of_pos_right (by positivity)] at hv
    exact hv
  rw [div_eq_div_iff hpos.ne' (by positivity)]
  have hsq : Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2) ^ 2 = (1 - r) ^ 2 + 4 * D ^ 2 :=
    Real.sq_sqrt (by positivity)
  linear_combination -hsq

/-- For `r > 0` and `D > 0`, the slope `2 D / (1 - r + √((1 - r)² + 4 D²))` of
`originUnstableEigvec r D` is strictly greater than the vertical-nullcline origin slope
`(D - 1) / D`. -/
theorem originUnstableEigvec_slope_lower {r D : ℝ} (hr : 0 < r) (hD : 0 < D) :
    (D - 1) / D < 2 * D / (1 - r + Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2)) := by
  rw [originUnstableEigvec_slope_eq r hD, div_lt_div_iff₀ hD (by positivity)]
  have hgoal : 2 * D - r - 1 < Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2) := by
    rcases lt_or_ge (2 * D - r - 1) 0 with hneg | hnonneg
    · linarith [Real.sqrt_nonneg ((1 - r) ^ 2 + 4 * D ^ 2)]
    · rw [← Real.sqrt_sq hnonneg]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      have hid : (1 - r) ^ 2 + 4 * D ^ 2 - (2 * D - r - 1) ^ 2 =
          2 * (2 * D - r - 1) * (1 + r) + 2 * (1 + r ^ 2) := by
        ring
      have h1r : 0 ≤ 1 + r := by linarith
      nlinarith [sq_nonneg r]
  nlinarith

/-- For `0 < r < D`, the slope of `originUnstableEigvec r D` lies strictly between the vertical
and horizontal nullcline slopes `(D - 1) / D` and `D / (D - r)` at the origin. -/
theorem originUnstableEigvec_slope_bounds {r D : ℝ} (hr : 0 < r) (hrD : r < D) :
    (D - 1) / D < 2 * D / (1 - r + Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2)) ∧
      2 * D / (1 - r + Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2)) < D / (D - r) := by
  have hD : 0 < D := hr.trans hrD
  have hsub : 0 < D - r := sub_pos.mpr hrD
  refine ⟨originUnstableEigvec_slope_lower hr hD, ?_⟩
  rw [originUnstableEigvec_slope_eq r hD, div_lt_div_iff₀ (by positivity) hsub]
  have hrhs_pos : 0 < 2 * D ^ 2 - (r - 1) * (D - r) := by
    have : 2 * D ^ 2 - (r - 1) * (D - r) = D * (2 * D - r) + r ^ 2 + (D - r) := by ring
    nlinarith [sq_pos_of_pos hr]
  have hlt : (D - r) * Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2) < 2 * D ^ 2 - (r - 1) * (D - r) := by
    have hlhs_nonneg : 0 ≤ (D - r) * Real.sqrt ((1 - r) ^ 2 + 4 * D ^ 2) :=
      mul_nonneg hsub.le (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hlhs_nonneg, ← Real.sqrt_sq hrhs_pos.le]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hid : (2 * D ^ 2 - (r - 1) * (D - r)) ^ 2 -
        (D - r) ^ 2 * ((1 - r) ^ 2 + 4 * D ^ 2) = 4 * D ^ 2 * (D - r + r * D) := by ring
    nlinarith [sq_pos_of_pos hD, mul_pos hr hD]
  linarith

/-- For `r > 0`, `k > 0`, and `D > 0`, a positive initial segment `(0, s₀]` of the ray generated by
`originUnstableEigvec r D` lies inside `posNullclineRegion r k D ∩ openQuadrant`. -/
theorem originUnstableEigvec_eventually_mem_posNullclineRegion {r k D : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hD : 0 < D) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s ∈ Ioc 0 s₀,
      s • originUnstableEigvec r D ∈ posNullclineRegion r k D ∩ openQuadrant := by
  let v₁ : ℝ := (originUnstableEigvec r D).1
  have hv₁ : 0 < v₁ := (mem_openQuadrant_iff.mp (originUnstableEigvec_mem_openQuadrant r hD)).1
  have hlam : 0 < originEigPlus r D := originEigPlus_pos hr D
  have heig := originJacobian_mulVec_originUnstableEigvec r hD.ne'
  have heig1 : (1 - D) * v₁ + D = originEigPlus r D * v₁ := by
    simpa [ODE.prodMatrixCLM_apply, v₁] using congrArg Prod.fst heig
  have heig2 : D * v₁ + (r - D) = originEigPlus r D := by
    simpa [ODE.prodMatrixCLM_apply, v₁] using congrArg Prod.snd heig
  let s₀ : ℝ := min (originEigPlus r D / v₁) (k * originEigPlus r D / r)
  have hs₀ : 0 < s₀ := lt_min (div_pos hlam hv₁) (div_pos (mul_pos hk hlam) hr)
  refine ⟨s₀, hs₀, fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := hs.1
  have hs1 : s ≤ originEigPlus r D / v₁ := hs.2.trans (min_le_left _ _)
  have hs2 : s ≤ k * originEigPlus r D / r := hs.2.trans (min_le_right _ _)
  have hp_fst : (s • originUnstableEigvec r D).1 = s * v₁ := rfl
  have hp_snd : (s • originUnstableEigvec r D).2 = s := by simp
  refine ⟨?_, ?_⟩
  · rw [mem_posNullclineRegion_iff, hp_fst, hp_snd, vertNullcline_apply, horizNullcline_apply]
    refine ⟨⟨?_, ?_⟩, (mul_pos hs_pos hv₁).le, hs_pos.le⟩
    · rw [div_le_iff₀ hD]
      have hmul : s * v₁ ≤ originEigPlus r D := (le_div_iff₀ hv₁).mp hs1
      have hmul2 : s * v₁ ^ 2 ≤ originEigPlus r D * v₁ := by
        nlinarith [mul_le_mul_of_nonneg_right hmul hv₁.le]
      nlinarith [mul_le_mul_of_nonneg_left hmul2 hs_pos.le]
    · rw [div_le_iff₀ hD]
      have hmul : r / k * s ≤ originEigPlus r D := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hk]
        have := (le_div_iff₀ hr).mp hs2
        linarith
      have hmul2 : r / k * s ^ 2 ≤ originEigPlus r D * s := by
        nlinarith [mul_le_mul_of_nonneg_right hmul hs_pos.le]
      nlinarith
  · rw [mem_openQuadrant_iff, hp_fst, hp_snd]
    exact ⟨mul_pos hs_pos hv₁, hs_pos⟩

end Papers.arxiv_2308_01364

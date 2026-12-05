module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Deb, A. K. Das, "On sparse solution of
   tensor complementarity problem", arXiv:2304.11986 (v1), https://arxiv.org/abs/2304.11986.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11986.GradientAndLowerBound
public import Papers.arxiv_2304_11986.StationarityAndBounds

import Papers.arxiv_2304_11986.ZTensorSparse

/-!
# Verification of Source Discrepancies and Non-Vacuity Witnesses in `arXiv:2304.11986v1`

Constructive counterexamples verifying the mathematical necessity of the errata repairs in
Theorems 3.6 and 3.8 of `arXiv:2304.11986v1` (*On sparse solution of tensor complementarity
problem*, R. Deb and A. K. Das, 2023), together with the `p → 0⁺` divergence of `‖u‖_p` and
concrete non-degenerate non-vacuity witnesses for Theorem 3.2 and Theorems 3.6, 3.8, and 3.9.
See `Papers/arxiv_2304_11986/README.md` (`## Formalization Notes`) for details. (The Example 3.1
erratum `q_3 = 1` vs. `q_3 = 2` is verified in `Papers.arxiv_2304_11986.ZTensorSparse`.)

## Main declarations

* `lpNorm_tendsto_atTop_two`: verifies that `‖u‖_p = (∑ |u_j|^p)^{1/p} → +∞` as `p → 0⁺` for
  `u = (1, 1)^T` (showing `‖u‖_p` does not converge to `‖u‖_0` as `p → 0⁺`).
* `errataThm36Tensor`, `errataThm36Q`, `errata_thm36_localMinimizer_exceeds_bound`: explicit
  2-variable order-3 TCP whose solution set is `{(0, 1)^T}` (`B = 1`), showing that a non-global
  local minimizer `y*` of `regObj (1/2) 4` exceeds `n^{1/p - 1/2} B = 2^{3/2}` in Euclidean norm
  (confirming why Theorem 3.6 requires global minimization as in `main.tex:410`).
* `errataThm38Tensor`, `errataThm38Q`, `errata_thm38_omitted_sqrt_f0_fails`: explicit symmetric
  2-variable order-2 TCP satisfying all hypotheses of Theorem 3.8 (`main.tex:465-467`, including
  the uniform local-minimizer bound `μ = 101`), showing that omitting `√(f(u_0))` from the
  denominator of `L` yields `L_omitted > 50` while a local minimizer `u*` has `u*_1 ≠ 0` and
  `|u*_1| < L_omitted` (confirming why the `√(f(u_0))` factor from `main.tex:508` is essential).
* `nonvacuityZTensor`, `nonvacuityZQ`, `nonvacuity_zTensor_sparse`: concrete non-diagonal
  `Z`-tensor in `T_{2,2}` with multiple feasible points and a nonzero componentwise least element
  solving `TCP(q, 𝒜)` sparsely (Theorem 3.2).
* `nonvacuityRegTensor`, `nonvacuityRegQ`, `nonvacuity_regularized_bounds`,
  `nonvacuity_regThreshold_zero_globalMinimizer`: concrete non-trivial symmetric tensor in `T_{2,2}`
  and parameters `(q, u₀, p, t, μ, B)` jointly satisfying the hypotheses of Theorems 3.6, 3.8, and
  3.9.

## Source correspondence

* `main.tex` (`arXiv:2304.11986v1`):
  - Section 2 (`main.tex:255`, `Papers/arxiv_2304_11986/README.md`,
    `## Formalization Notes`): `lpNorm_tendsto_atTop_two`.
  - Section 3, Theorem 3.2 (`main.tex:300-305`): `nonvacuity_zTensor_sparse`.
  - Section 3, Theorems 3.5–3.6 (`main.tex:386-417`): `errata_thm36_localMinimizer_exceeds_bound`,
    `nonvacuity_regularized_bounds`.
  - Section 3, Theorem 3.8 (`main.tex:465-467` vs. `main.tex:508`):
    `errata_thm38_omitted_sqrt_f0_fails`, `nonvacuity_regularized_bounds`.
  - Section 3, Theorem 3.9 (`main.tex:522-544`): `nonvacuity_regThreshold_zero_globalMinimizer`.
-/

namespace Papers.arxiv_2304_11986

public section

section ErrataDefinitions

/-- Auxiliary tensor in `T_{3,2}` for the Theorem 3.6 local-minimizer counterexample:
`(𝒜 u^2)_0 = -u_0^2 - 100 u_1^2`, `(𝒜 u^2)_1 = u_1^2`. -/
def errataThm36Tensor : Hypermatrix 3 (Fin 2) ℝ :=
  fun α ↦
    match α 0, α 1, α 2 with
    | 0, 0, 0 => -1
    | 0, 1, 1 => -100
    | 1, 1, 1 => 1
    | _, _, _ => 0

/-- Definitional expansion of `errataThm36Tensor`. -/
theorem errataThm36Tensor_def :
    errataThm36Tensor = fun α : Fin 3 → Fin 2 ↦
      match α 0, α 1, α 2 with
      | 0, 0, 0 => -1
      | 0, 1, 1 => -100
      | 1, 1, 1 => 1
      | _, _, _ => 0 := by
  unfold errataThm36Tensor; rfl

/-- Offset vector `q = (100, -1)^T` for the Theorem 3.6 local-minimizer counterexample. -/
def errataThm36Q : Fin 2 → ℝ := ![100, -1]

/-- Definitional expansion of `errataThm36Q`. -/
theorem errataThm36Q_def : errataThm36Q = (![100, -1] : Fin 2 → ℝ) := by
  unfold errataThm36Q; rfl

/-- Auxiliary matrix in `T_{2,2}` for the Theorem 3.8 denominator counterexample:
`diag(1, 20)`. -/
def errataThm38Tensor : Hypermatrix 2 (Fin 2) ℝ :=
  fun α ↦
    match α 0, α 1 with
    | 0, 0 => 1
    | 1, 1 => 20
    | _, _ => 0

/-- Definitional expansion of `errataThm38Tensor`. -/
theorem errataThm38Tensor_def :
    errataThm38Tensor = fun α : Fin 2 → Fin 2 ↦
      match α 0, α 1 with
      | 0, 0 => 1
      | 1, 1 => 20
      | _, _ => 0 := by
  unfold errataThm38Tensor; rfl

/-- Offset vector `q = (-100, -40)^T` for the Theorem 3.8 denominator counterexample. -/
def errataThm38Q : Fin 2 → ℝ := ![-100, -40]

/-- Definitional expansion of `errataThm38Q`. -/
theorem errataThm38Q_def : errataThm38Q = (![-100, -40] : Fin 2 → ℝ) := by
  unfold errataThm38Q; rfl

/-- Non-trivial `2 × 2` off-diagonal `Z`-tensor `[[1, -1], [0, 0]]` in `T_{2,2}` for the
Theorem 3.2 non-vacuity witness. -/
def nonvacuityZTensor : Hypermatrix 2 (Fin 2) ℝ :=
  fun α ↦
    match α 0, α 1 with
    | 0, 0 => 1
    | 0, 1 => -1
    | _, _ => 0

/-- Definitional expansion of `nonvacuityZTensor`. -/
theorem nonvacuityZTensor_def :
    nonvacuityZTensor = fun α : Fin 2 → Fin 2 ↦
      match α 0, α 1 with
      | 0, 0 => 1
      | 0, 1 => -1
      | _, _ => 0 := by
  unfold nonvacuityZTensor; rfl

/-- Offset vector `q = (-1, 0)^T` for the Theorem 3.2 non-vacuity witness. -/
def nonvacuityZQ : Fin 2 → ℝ := ![-1, 0]

/-- Definitional expansion of `nonvacuityZQ`. -/
theorem nonvacuityZQ_def : nonvacuityZQ = (![-1, 0] : Fin 2 → ℝ) := by
  unfold nonvacuityZQ; rfl

/-- Non-trivial symmetric tensor `diag(2, 1)` in `T_{2,2}` for the Theorems 3.6, 3.8, and 3.9
non-vacuity witnesses. -/
def nonvacuityRegTensor : Hypermatrix 2 (Fin 2) ℝ :=
  fun α ↦
    match α 0, α 1 with
    | 0, 0 => 2
    | 1, 1 => 1
    | _, _ => 0

/-- Definitional expansion of `nonvacuityRegTensor`. -/
theorem nonvacuityRegTensor_def :
    nonvacuityRegTensor = fun α : Fin 2 → Fin 2 ↦
      match α 0, α 1 with
      | 0, 0 => 2
      | 1, 1 => 1
      | _, _ => 0 := by
  unfold nonvacuityRegTensor; rfl

/-- Offset vector `q = (-4, 1)^T` for the Theorems 3.6, 3.8, and 3.9 non-vacuity witnesses. -/
def nonvacuityRegQ : Fin 2 → ℝ := ![-4, 1]

/-- Definitional expansion of `nonvacuityRegQ`. -/
theorem nonvacuityRegQ_def : nonvacuityRegQ = (![-4, 1] : Fin 2 → ℝ) := by
  unfold nonvacuityRegQ; rfl

end ErrataDefinitions

end

section PrivateHelpers

/-- Order-`2` contraction formula on `Fin 2`. -/
private lemma fin2_order2_contract (T : Hypermatrix 2 (Fin 2) ℝ) (u : Fin 2 → ℝ) (i : Fin 2) :
    Hypermatrix.contract T u i = ∑ j : Fin 2, T ![i, j] * u j := by
  rw [Hypermatrix.contract_apply_succ,
    ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : Fin.cons i ((Equiv.funUnique (Fin 1) (Fin 2)).symm j) = ![i, j] := by
    ext idx
    fin_cases idx <;> rfl
  rw [hidx, Fintype.prod_unique]
  rfl

/-- Coordinate expansion of `tcpMap errataThm36Tensor errataThm36Q`. -/
private lemma errataThm36_tcpMap_apply (u : Fin 2 → ℝ) :
    tcpMap errataThm36Tensor errataThm36Q u 0 = -u 0 ^ 2 - 100 * u 1 ^ 2 + 100 ∧
      tcpMap errataThm36Tensor errataThm36Q u 1 = u 1 ^ 2 - 1 := by
  have hcontract : ∀ i : Fin 2,
      Hypermatrix.contract errataThm36Tensor u i =
        ∑ j : Fin 2, ∑ l : Fin 2, errataThm36Tensor ![i, j, l] * (u j * u l) := by
    intro i
    rw [Hypermatrix.contract_apply_succ, ← Equiv.sum_comp Hypermatrix.equivCons,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hidx : Fin.cons i (Hypermatrix.equivCons (j, (Equiv.funUnique (Fin 1) (Fin 2)).symm l)) =
        ![i, j, l] := by
      ext idx
      fin_cases idx <;> rfl
    rw [hidx, Fin.prod_univ_two]
    rfl
  constructor
  · rw [tcpMap_apply, tensorMulVec_eq_contract, hcontract 0]
    simp only [Fin.sum_univ_two, errataThm36Tensor, errataThm36Q, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    ring
  · rw [tcpMap_apply, tensorMulVec_eq_contract, hcontract 1]
    simp only [Fin.sum_univ_two, errataThm36Tensor, errataThm36Q, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    ring

/-- Coordinate expansion of `tcpMap errataThm38Tensor errataThm38Q`. -/
private lemma errataThm38_tcpMap_apply (u : Fin 2 → ℝ) :
    tcpMap errataThm38Tensor errataThm38Q u 0 = u 0 - 100 ∧
      tcpMap errataThm38Tensor errataThm38Q u 1 = 20 * u 1 - 40 := by
  constructor
  · rw [tcpMap_apply, tensorMulVec_eq_contract, fin2_order2_contract]
    simp only [Fin.sum_univ_two, errataThm38Tensor, errataThm38Q, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
    ring
  · rw [tcpMap_apply, tensorMulVec_eq_contract, fin2_order2_contract]
    simp only [Fin.sum_univ_two, errataThm38Tensor, errataThm38Q, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
    ring

/-- Coordinate expansion of `tcpMap nonvacuityZTensor nonvacuityZQ`. -/
private lemma nonvacuityZ_tcpMap_apply (u : Fin 2 → ℝ) :
    tcpMap nonvacuityZTensor nonvacuityZQ u 0 = u 0 - u 1 - 1 ∧
      tcpMap nonvacuityZTensor nonvacuityZQ u 1 = 0 := by
  constructor
  · rw [tcpMap_apply, tensorMulVec_eq_contract, fin2_order2_contract]
    simp only [Fin.sum_univ_two, nonvacuityZTensor, nonvacuityZQ, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
    ring
  · rw [tcpMap_apply, tensorMulVec_eq_contract, fin2_order2_contract]
    simp only [Fin.sum_univ_two, nonvacuityZTensor, nonvacuityZQ, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num

/-- Coordinate expansion of `tcpMap nonvacuityRegTensor nonvacuityRegQ`. -/
private lemma nonvacuityReg_tcpMap_apply (u : Fin 2 → ℝ) :
    tcpMap nonvacuityRegTensor nonvacuityRegQ u 0 = 2 * u 0 - 4 ∧
      tcpMap nonvacuityRegTensor nonvacuityRegQ u 1 = u 1 + 1 := by
  constructor
  · rw [tcpMap_apply, tensorMulVec_eq_contract, fin2_order2_contract]
    simp only [Fin.sum_univ_two, nonvacuityRegTensor, nonvacuityRegQ, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
    ring
  · rw [tcpMap_apply, tensorMulVec_eq_contract, fin2_order2_contract]
    simp only [Fin.sum_univ_two, nonvacuityRegTensor, nonvacuityRegQ, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num

/-- Any diagonal order-`2` tensor on `Fin 2` is symmetric. -/
private lemma diag_isSymmetric {A : Hypermatrix 2 (Fin 2) ℝ}
    (hdiag : ∀ i j : Fin 2, i ≠ j → A ![i, j] = 0) : A.IsSymmetric := by
  intro σ α
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  by_cases heq : α 0 = α 1
  · have hconst : ∀ k : Fin 2, α k = α 0 := fun k ↦ by fin_cases k <;> simp [heq]
    have hEq : α ∘ σ = α := funext fun k ↦ by simp [hconst]
    rw [hEq]
  · have hα : α = ![α 0, α 1] := by ext k; fin_cases k <;> rfl
    have hcomp : α ∘ σ = ![α (σ 0), α (σ 1)] := by ext k; fin_cases k <;> rfl
    have hne : α (σ 0) ≠ α (σ 1) := by
      have hσ : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      rcases hfin2 (σ 0) with h0 | h0 <;> rcases hfin2 (σ 1) with h1 | h1
      · exact absurd (h0.trans h1.symm) hσ
      · simpa [h0, h1] using heq
      · simpa [h0, h1] using Ne.symm heq
      · exact absurd (h0.trans h1.symm) hσ
    conv_lhs => rw [hcomp]
    conv_rhs => rw [hα]
    rw [hdiag _ _ hne, hdiag _ _ heq]

/-- Coordinate evaluation of `tcpMap` for a diagonal order-`2` tensor on `Fin 2`. -/
private lemma diag_tcpMap_apply {A : Hypermatrix 2 (Fin 2) ℝ}
    (hdiag : ∀ i j : Fin 2, i ≠ j → A ![i, j] = 0) (q u : Fin 2 → ℝ) (i : Fin 2) :
    tcpMap A q u i = A ![i, i] * u i + q i := by
  rw [tcpMap_apply, tensorMulVec_eq_contract, fin2_order2_contract, Fin.sum_univ_two]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; rw [hdiag 0 1 (by decide), zero_mul, add_zero]
  · simp only [Fin.mk_one, Fin.isValue]; rw [hdiag 1 0 (by decide), zero_mul, zero_add]

/-- Coordinate evaluation of `gradPsiFB` for a diagonal order-`2` tensor on `Fin 2`. -/
private lemma diag_gradPsiFB_apply {A : Hypermatrix 2 (Fin 2) ℝ}
    (hdiag : ∀ i j : Fin 2, i ≠ j → A ![i, j] = 0) (q u : Fin 2 → ℝ) (i : Fin 2) :
    gradPsiFB 0 0 A q u i =
      (fbGradV 0 A q u i + A ![i, i] * fbGradZ 0 A q u i) *
        Complementarity.fischerBurmeister (u i) (tcpMap A q u i) := by
  have hcm : ∀ j : Fin 2, contractMat A u j i = A ![j, i] := by
    intro j
    rw [contractMat_apply_add_two (k := 0)]
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one]
    congr 1
  rw [gradPsiFB_def, Fin.sum_univ_two, hcm 0, hcm 1]
  simp only [Nat.cast_ofNat, Complementarity.fischerBurmeisterVec_apply]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; rw [hdiag 1 0 (by decide)]; ring
  · simp only [Fin.mk_one, Fin.isValue]; rw [hdiag 0 1 (by decide)]; ring

/-- For any diagonal order-`2` tensor `A` on `Fin 2` with positive diagonal entries and any
`p > 0`, `t > 0`, every local minimizer `u` of `regObj p t A q` satisfies `0 ≤ u i`, and
`A ![i, i] * u i + q i ≤ 0` whenever `u i ≠ 0`. -/
private lemma diag_localMinimizer_nonneg_and_le {A : Hypermatrix 2 (Fin 2) ℝ}
    (hdiag : ∀ i j : Fin 2, i ≠ j → A ![i, j] = 0)
    (hpos : ∀ i : Fin 2, 0 < A ![i, i])
    {p t : ℝ} (hp : 0 < p) (ht : 0 < t) {q u : Fin 2 → ℝ}
    (hloc : IsLocalMinimizer (regObj p t A q) u) (i : Fin 2) :
    0 ≤ u i ∧ (u i ≠ 0 → A ![i, i] * u i + q i ≤ 0) := by
  have hsemi : IsSemiSymmetric (r := 1) A :=
    isSemiSymmetric_of_isSymmetric (diag_isSymmetric hdiag)
  set d : ℝ := A ![i, i]
  have hd : 0 < d := hpos i
  set a : ℝ := u i
  set b : ℝ := tcpMap A q u i
  have hb_eq : b = d * a + q i := diag_tcpMap_apply hdiag q u i
  rcases lt_trichotomy a 0 with ha_neg | ha_zero | ha_pos
  · exfalso
    have hi_ne : u i ≠ 0 := ha_neg.ne
    have hstat :=
      gradPsiFB_add_reg_eq_zero_of_isLocalMinimizer_of_ne_zero (r' := 0) hsemi hloc hi_ne
    rw [diag_gradPsiFB_apply hdiag q u i, fbGradV_apply, fbGradZ_apply, fbScalarDerivA_def,
      fbScalarDerivB_def, Complementarity.fischerBurmeister_def] at hstat
    have hstat' :
        ((if a = 0 ∧ b = 0 then (0 : ℝ) - 1 else a / Real.sqrt (a ^ 2 + b ^ 2) - 1) +
            d * (if a = 0 ∧ b = 0 then (0 : ℝ) - 1 else b / Real.sqrt (a ^ 2 + b ^ 2) - 1)) *
          (Real.sqrt (a ^ 2 + b ^ 2) - (a + b)) +
          t * p * |a| ^ (p - 1) * (if 0 < a then (1 : ℝ) else -1) = 0 := hstat
    have hne : ¬ (a = 0 ∧ b = 0) := fun h ↦ hi_ne h.1
    simp only [hne, ↓reduceIte, not_lt.mpr ha_neg.le] at hstat'
    set s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have ha_div : a / s < 0 := div_neg_of_neg_of_pos ha_neg hs_pos
    have hb_le_s : b ≤ s := by
      refine (le_abs_self b).trans ?_
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hb_div : b / s ≤ 1 := (div_le_one hs_pos).mpr hb_le_s
    have hcoeff_neg : a / s - 1 + d * (b / s - 1) < 0 := by nlinarith
    have hfb_pos : 0 < s - (a + b) := by
      by_cases hab : a + b ≤ 0
      · linarith
      · push Not at hab
        have hb_pos : 0 < b := by linarith
        have hlt : a + b < s := Real.lt_sqrt_of_sq_lt (by nlinarith)
        linarith
    have hprod_neg : (a / s - 1 + d * (b / s - 1)) * (s - (a + b)) < 0 :=
      mul_neg_of_neg_of_pos hcoeff_neg hfb_pos
    have hreg_pos : 0 < t * p * |a| ^ (p - 1) :=
      mul_pos (mul_pos ht hp) (Real.rpow_pos_of_pos (abs_pos.mpr hi_ne) _)
    linarith
  · exact ⟨ha_zero.ge, fun h ↦ absurd ha_zero h⟩
  · refine ⟨ha_pos.le, fun _ ↦ ?_⟩
    by_contra hb_gt
    push Not at hb_gt
    have hb_pos : 0 < b := hb_eq ▸ hb_gt
    have hi_ne : u i ≠ 0 := ha_pos.ne'
    have hstat :=
      gradPsiFB_add_reg_eq_zero_of_isLocalMinimizer_of_ne_zero (r' := 0) hsemi hloc hi_ne
    rw [diag_gradPsiFB_apply hdiag q u i, fbGradV_apply, fbGradZ_apply, fbScalarDerivA_def,
      fbScalarDerivB_def, Complementarity.fischerBurmeister_def] at hstat
    have hstat' :
        ((if a = 0 ∧ b = 0 then (0 : ℝ) - 1 else a / Real.sqrt (a ^ 2 + b ^ 2) - 1) +
            d * (if a = 0 ∧ b = 0 then (0 : ℝ) - 1 else b / Real.sqrt (a ^ 2 + b ^ 2) - 1)) *
          (Real.sqrt (a ^ 2 + b ^ 2) - (a + b)) +
          t * p * |a| ^ (p - 1) * (if 0 < a then (1 : ℝ) else -1) = 0 := hstat
    have hne : ¬ (a = 0 ∧ b = 0) := fun h ↦ hi_ne h.1
    simp only [hne, ↓reduceIte, ha_pos] at hstat'
    set s : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have ha_div : a / s < 1 := (div_lt_one hs_pos).mpr (Real.lt_sqrt_of_sq_lt (by nlinarith))
    have hb_div : b / s < 1 := (div_lt_one hs_pos).mpr (Real.lt_sqrt_of_sq_lt (by nlinarith))
    have hcoeff_neg : a / s - 1 + d * (b / s - 1) < 0 := by nlinarith
    have hfb_neg : s - (a + b) < 0 := by
      have hlt : s < a + b := (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
      linarith
    have hprod_pos : 0 < (a / s - 1 + d * (b / s - 1)) * (s - (a + b)) :=
      mul_pos_of_neg_of_neg hcoeff_neg hfb_neg
    have hreg_pos : 0 < t * p * |a| ^ (p - 1) :=
      mul_pos (mul_pos ht hp) (Real.rpow_pos_of_pos (abs_pos.mpr hi_ne) _)
    linarith

/-- Symmetry of `nonvacuityRegTensor`. -/
private lemma nonvacuityRegTensor_isSymmetric : nonvacuityRegTensor.IsSymmetric :=
  diag_isSymmetric fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [nonvacuityRegTensor]

/-- Symmetry of `errataThm38Tensor`. -/
private lemma errataThm38Tensor_isSymmetric : errataThm38Tensor.IsSymmetric :=
  diag_isSymmetric fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [errataThm38Tensor]

/-- Uniform Euclidean norm bound `‖u‖₂ ≤ 5` for every local minimizer `u` of
`regObj p t nonvacuityRegTensor nonvacuityRegQ` with `p > 0` and `t > 0`. -/
private lemma nonvacuityReg_localMinimizer_norm_le {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    {u : Fin 2 → ℝ}
    (hloc : IsLocalMinimizer (regObj p t nonvacuityRegTensor nonvacuityRegQ) u) :
    ‖WithLp.toLp 2 u‖ ≤ 5 := by
  have hdiag : ∀ i j : Fin 2, i ≠ j → nonvacuityRegTensor ![i, j] = 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [nonvacuityRegTensor]
  have hpos : ∀ i : Fin 2, 0 < nonvacuityRegTensor ![i, i] := fun i ↦ by
    fin_cases i <;> simp [nonvacuityRegTensor]
  obtain ⟨hu0_nn, hu0_le_imp⟩ := diag_localMinimizer_nonneg_and_le hdiag hpos hp ht hloc 0
  obtain ⟨hu1_nn, hu1_le_imp⟩ := diag_localMinimizer_nonneg_and_le hdiag hpos hp ht hloc 1
  have hu0_le : u 0 ≤ 2 := by
    by_cases h0 : u 0 = 0
    · linarith
    · have hle := hu0_le_imp h0
      have hd0 : nonvacuityRegTensor ![0, 0] = 2 := rfl
      have hq0 : nonvacuityRegQ 0 = -4 := rfl
      rw [hd0, hq0] at hle
      linarith
  have hu1_eq : u 1 = 0 := by
    by_contra h1
    have hle := hu1_le_imp h1
    have hd1 : nonvacuityRegTensor ![1, 1] = 1 := rfl
    have hq1 : nonvacuityRegQ 1 = 1 := rfl
    rw [hd1, hq1] at hle
    linarith
  rw [euclideanNorm_le_iff_sum_sq_le (by norm_num), Fin.sum_univ_two, hu1_eq]
  nlinarith

/-- Uniform Euclidean norm bound `‖u‖₂ ≤ 101` for every local minimizer `u` of
`regObj p t errataThm38Tensor errataThm38Q` with `p > 0` and `t > 0`. -/
private lemma errataThm38_localMinimizer_norm_le {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    {u : Fin 2 → ℝ}
    (hloc : IsLocalMinimizer (regObj p t errataThm38Tensor errataThm38Q) u) :
    ‖WithLp.toLp 2 u‖ ≤ 101 := by
  have hdiag : ∀ i j : Fin 2, i ≠ j → errataThm38Tensor ![i, j] = 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [errataThm38Tensor]
  have hpos : ∀ i : Fin 2, 0 < errataThm38Tensor ![i, i] := fun i ↦ by
    fin_cases i <;> simp [errataThm38Tensor]
  obtain ⟨hu0_nn, hu0_le_imp⟩ := diag_localMinimizer_nonneg_and_le hdiag hpos hp ht hloc 0
  obtain ⟨hu1_nn, hu1_le_imp⟩ := diag_localMinimizer_nonneg_and_le hdiag hpos hp ht hloc 1
  have hu0_le : u 0 ≤ 100 := by
    by_cases h0 : u 0 = 0
    · linarith
    · have hle := hu0_le_imp h0
      have hd0 : errataThm38Tensor ![0, 0] = 1 := rfl
      have hq0 : errataThm38Q 0 = -100 := rfl
      rw [hd0, hq0] at hle
      linarith
  have hu1_le : u 1 ≤ 2 := by
    by_cases h1 : u 1 = 0
    · linarith
    · have hle := hu1_le_imp h1
      have hd1 : errataThm38Tensor ![1, 1] = 20 := rfl
      have hq1 : errataThm38Q 1 = -40 := rfl
      rw [hd1, hq1] at hle
      linarith
  rw [euclideanNorm_le_iff_sum_sq_le (by norm_num), Fin.sum_univ_two]
  nlinarith

end PrivateHelpers

public section

section ErrataAndNonVacuityTheorems

/-- For `u = (1, 1)^T`, the `ℓ_p` quasi-norm `(∑ |u_j|^p)^{1/p} = 2^{1/p}` diverges to `+∞` as
`p → 0⁺` (illustrating that `‖u‖_p` does not converge to `‖u‖_0` as `p → 0⁺`; see
`Papers/arxiv_2304_11986/README.md`, `## Formalization Notes`). -/
theorem lpNorm_tendsto_atTop_two :
    Filter.Tendsto (fun p : ℝ ↦ (lpPowNorm p (![1, 1] : Fin 2 → ℝ)) ^ ((1 : ℝ) / p))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_ge (max b 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_right b 1).trans hN)
  have hinv_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_pos
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hinv_pos), self_mem_nhdsWithin] with p hp_lt
    hp_pos
  have hp0 : 0 < p := Set.mem_Ioi.mp hp_pos
  have hp_lt' : p < 1 / (N : ℝ) := Set.mem_Iio.mp hp_lt
  have hN_le_inv : (N : ℝ) ≤ (1 : ℝ) / p := by
    have hmul : p * (N : ℝ) < 1 := (lt_div_iff₀ hN_pos).mp hp_lt'
    exact (le_div_iff₀ hp0).mpr (by linarith)
  have hlp : lpPowNorm p (![1, 1] : Fin 2 → ℝ) = 2 := by
    rw [lpPowNorm_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_one, Real.one_rpow]
    norm_num
  rw [hlp]
  have hb_le_N : b ≤ (N : ℝ) := (le_max_left b 1).trans hN
  have hN_le_pow : (N : ℝ) ≤ (2 : ℝ) ^ (N : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  exact (hb_le_N.trans hN_le_pow).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hN_le_inv)

/-- **Erratum verification for Theorem 3.6 (`main.tex:386-417`)**:
`SOL(q, 𝒜) = {(0, 1)^T}` is bounded in Euclidean norm by `B = 1` (so `n^{1/p - 1/2} B = 2^{3/2}`
for `n = 2, p = 1/2`), yet `regObj (1/2) 4 errataThm36Tensor errataThm36Q` admits a non-global
local minimizer `y*` with `n^{1/p - 1/2} B < ‖WithLp.toLp 2 y*‖`. -/
theorem errata_thm36_localMinimizer_exceeds_bound :
    (Complementarity.tcpSolutionSet errataThm36Tensor errataThm36Q).Nonempty ∧
      (∀ u ∈ Complementarity.tcpSolutionSet errataThm36Tensor errataThm36Q,
        ‖WithLp.toLp 2 u‖ ≤ 1) ∧
      ∃ yStar : Fin 2 → ℝ,
        IsLocalMinimizer (regObj (1 / 2) 4 errataThm36Tensor errataThm36Q) yStar ∧
          (Fintype.card (Fin 2) : ℝ) ^ ((1 : ℝ) / (1 / 2) - (1 : ℝ) / 2) * (1 : ℝ) <
            ‖WithLp.toLp 2 yStar‖ := by
  have hsol_char : ∀ u : Fin 2 → ℝ,
      u ∈ Complementarity.tcpSolutionSet errataThm36Tensor errataThm36Q ↔ u 0 = 0 ∧ u 1 = 1 := by
    intro u
    rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff, Fin.forall_fin_two,
      Fin.forall_fin_two, Fin.forall_fin_two]
    obtain ⟨h0, h1⟩ := errataThm36_tcpMap_apply u
    change (0 ≤ u 0 ∧ 0 ≤ u 1) ∧
      (0 ≤ tcpMap errataThm36Tensor errataThm36Q u 0 ∧
        0 ≤ tcpMap errataThm36Tensor errataThm36Q u 1) ∧
      (u 0 * tcpMap errataThm36Tensor errataThm36Q u 0 = 0 ∧
        u 1 * tcpMap errataThm36Tensor errataThm36Q u 1 = 0) ↔ u 0 = 0 ∧ u 1 = 1
    rw [h0, h1]
    constructor
    · rintro ⟨⟨hu0, hu1⟩, ⟨hf0, hf1⟩, ⟨hc0, hc1⟩⟩
      have hu1_eq : u 1 = 1 := by
        rcases mul_eq_zero.mp hc1 with hz | hz
        · exfalso
          rw [hz] at hf1
          norm_num at hf1
        · nlinarith
      rw [hu1_eq] at hf0 hc0
      have hu0_eq : u 0 = 0 := by
        rcases mul_eq_zero.mp hc0 with hz | hz
        · exact hz
        · nlinarith
      exact ⟨hu0_eq, hu1_eq⟩
    · rintro ⟨hu0, hu1⟩
      rw [hu0, hu1]
      norm_num
  have hsol_ne : (Complementarity.tcpSolutionSet errataThm36Tensor errataThm36Q).Nonempty :=
    ⟨![0, 1], (hsol_char ![0, 1]).mpr ⟨rfl, rfl⟩⟩
  have hsol_bnd :
      ∀ u ∈ Complementarity.tcpSolutionSet errataThm36Tensor errataThm36Q,
        ‖WithLp.toLp 2 u‖ ≤ 1 := by
    intro u hu
    rw [euclideanNorm_le_iff_sum_sq_le zero_le_one]
    obtain ⟨h0, h1⟩ := (hsol_char u).mp hu
    simp [Fin.sum_univ_two, h0, h1]
  let K : Set (Fin 2 → ℝ) :=
    Set.pi Set.univ fun i : Fin 2 ↦
      if i = 0 then Set.Icc (9 : ℝ) 11 else Set.Icc (-(1 / 16 : ℝ)) (1 / 16)
  have hK_compact : IsCompact K := by
    refine isCompact_univ_pi fun i ↦ ?_
    split_ifs <;> exact isCompact_Icc
  let c : Fin 2 → ℝ := ![10, 0]
  have hc_mem : c ∈ K := by
    refine Set.mem_univ_pi.mpr fun i ↦ ?_
    fin_cases i
    · simp [c]
      norm_num
    · simp [c]
  obtain ⟨yStar, hy_mem, hy_min⟩ :=
    hK_compact.exists_isMinOn ⟨c, hc_mem⟩
      (continuous_regObj (by norm_num : (0 : ℝ) < 1 / 2)
        4 errataThm36Tensor errataThm36Q).continuousOn
  have hc_val : regObj (1 / 2) 4 errataThm36Tensor errataThm36Q c < 14.7 := by
    have hmap_c := errataThm36_tcpMap_apply c
    have hc0 : c 0 = 10 := rfl
    have hc1 : c 1 = 0 := rfl
    have hpsi : psiFB errataThm36Tensor errataThm36Q c = 2 := by
      rw [psiFB_def, Fin.sum_univ_two, hmap_c.1, hmap_c.2, hc0, hc1]
      simp only [Complementarity.fischerBurmeister_def]
      norm_num
      have hs100 : Real.sqrt 100 = 10 := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
        norm_num
      rw [hs100]
      norm_num
    have hlp : lpPowNorm (1 / 2) c = Real.sqrt 10 := by
      rw [lpPowNorm_def, Fin.sum_univ_two, hc0, hc1]
      simp [Real.sqrt_eq_rpow]
    have hsqrt10 : Real.sqrt 10 < 3.17 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [regObj_def, hpsi, hlp]
    linarith
  have hbdry_gt : ∀ u ∈ K,
      (u 0 = 9 ∨ u 0 = 11 ∨ u 1 = 1 / 16 ∨ u 1 = -(1 / 16)) →
      14.7 < regObj (1 / 2) 4 errataThm36Tensor errataThm36Q u := by
    intro u hu hface
    have hu0_mem := Set.mem_univ_pi.mp hu 0
    have hu1_mem := Set.mem_univ_pi.mp hu 1
    simp only [Fin.isValue, ↓reduceIte, Set.mem_Icc, one_ne_zero] at hu0_mem hu1_mem
    obtain ⟨hmap0, hmap1⟩ := errataThm36_tcpMap_apply u
    have hpsi_nonneg : 0 ≤ psiFB errataThm36Tensor errataThm36Q u :=
      psiFB_nonneg errataThm36Tensor errataThm36Q u
    have hlp_nonneg : 0 ≤ lpPowNorm (1 / 2) u := lpPowNorm_nonneg (1 / 2) u
    rcases hface with hu0_9 | hu0_11 | hu1_pos | hu1_neg
    · have hb0_ge : 18 ≤ tcpMap errataThm36Tensor errataThm36Q u 0 := by
        rw [hmap0, hu0_9]
        nlinarith [hu1_mem.1, hu1_mem.2]
      have hfb0_le :
          Complementarity.fischerBurmeister (u 0) (tcpMap errataThm36Tensor errataThm36Q u 0) ≤
            -6 := by
        rw [Complementarity.fischerBurmeister_def, hu0_9]
        set b := tcpMap errataThm36Tensor errataThm36Q u 0
        have hsq_le : Real.sqrt (9 ^ 2 + b ^ 2) ≤ b + 3 := by
          rw [Real.sqrt_le_left (by linarith)]
          nlinarith
        linarith
      have hpsi_ge : 18 ≤ psiFB errataThm36Tensor errataThm36Q u := by
        rw [psiFB_def, Fin.sum_univ_two]
        have hsq1 :
            0 ≤ Complementarity.fischerBurmeister (u 1)
              (tcpMap errataThm36Tensor errataThm36Q u 1) ^ 2 := sq_nonneg _
        nlinarith
      rw [regObj_def]
      linarith
    · have hb0_le : tcpMap errataThm36Tensor errataThm36Q u 0 ≤ -21 := by
        rw [hmap0, hu0_11]
        nlinarith [sq_nonneg (u 1)]
      have hfb0_ge :
          21 ≤ Complementarity.fischerBurmeister (u 0)
            (tcpMap errataThm36Tensor errataThm36Q u 0) := by
        rw [Complementarity.fischerBurmeister_def, hu0_11]
        have hsq : 11 ≤ Real.sqrt (11 ^ 2 + tcpMap errataThm36Tensor errataThm36Q u 0 ^ 2) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          nlinarith [sq_nonneg (tcpMap errataThm36Tensor errataThm36Q u 0)]
        linarith
      have hpsi_ge : 200 ≤ psiFB errataThm36Tensor errataThm36Q u := by
        rw [psiFB_def, Fin.sum_univ_two]
        have hsq1 :
            0 ≤ Complementarity.fischerBurmeister (u 1)
              (tcpMap errataThm36Tensor errataThm36Q u 1) ^ 2 := sq_nonneg _
        nlinarith
      rw [regObj_def]
      linarith
    · have hb1_eq : tcpMap errataThm36Tensor errataThm36Q u 1 = -(255 / 256) := by
        rw [hmap1, hu1_pos]
        norm_num
      have hfb1_ge :
          1.9 ≤ Complementarity.fischerBurmeister (u 1)
            (tcpMap errataThm36Tensor errataThm36Q u 1) := by
        rw [Complementarity.fischerBurmeister_def, hu1_pos, hb1_eq]
        have hsq : 255 / 256 ≤ Real.sqrt ((1 / 16 : ℝ) ^ 2 + (-(255 / 256 : ℝ)) ^ 2) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          norm_num
        linarith
      have hpsi_ge : 1.8 ≤ psiFB errataThm36Tensor errataThm36Q u := by
        rw [psiFB_def, Fin.sum_univ_two]
        have hsq0 :
            0 ≤ Complementarity.fischerBurmeister (u 0)
              (tcpMap errataThm36Tensor errataThm36Q u 0) ^ 2 := sq_nonneg _
        nlinarith
      have hlp_ge : 3.25 ≤ lpPowNorm (1 / 2) u := by
        rw [lpPowNorm_def, Fin.sum_univ_two, hu1_pos, abs_of_nonneg (by linarith : 0 ≤ u 0),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        have hs0 : 3 ≤ Real.sqrt (u 0) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]
          linarith
        have hs1 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
          rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
          norm_num
        linarith
      rw [regObj_def]
      linarith
    · have hb1_eq : tcpMap errataThm36Tensor errataThm36Q u 1 = -(255 / 256) := by
        rw [hmap1, hu1_neg]
        norm_num
      have hfb1_ge :
          2 ≤ Complementarity.fischerBurmeister (u 1)
            (tcpMap errataThm36Tensor errataThm36Q u 1) := by
        rw [Complementarity.fischerBurmeister_def, hu1_neg, hb1_eq]
        have hsq : 255 / 256 ≤ Real.sqrt ((-(1 / 16 : ℝ)) ^ 2 + (-(255 / 256 : ℝ)) ^ 2) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          norm_num
        linarith
      have hpsi_ge : 2 ≤ psiFB errataThm36Tensor errataThm36Q u := by
        rw [psiFB_def, Fin.sum_univ_two]
        have hsq0 :
            0 ≤ Complementarity.fischerBurmeister (u 0)
              (tcpMap errataThm36Tensor errataThm36Q u 0) ^ 2 := sq_nonneg _
        nlinarith
      have hlp_ge : 3.25 ≤ lpPowNorm (1 / 2) u := by
        rw [lpPowNorm_def, Fin.sum_univ_two, hu1_neg, abs_of_nonneg (by linarith : 0 ≤ u 0),
          abs_of_neg (by norm_num : (-(1 / 16 : ℝ)) < 0), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        have hs0 : 3 ≤ Real.sqrt (u 0) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]
          linarith
        have hs1 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
          rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
          norm_num
        linarith
      rw [regObj_def]
      linarith
  have hy_le_c : regObj (1 / 2) 4 errataThm36Tensor errataThm36Q yStar ≤
      regObj (1 / 2) 4 errataThm36Tensor errataThm36Q c := hy_min hc_mem
  have hy0_mem := Set.mem_univ_pi.mp hy_mem 0
  have hy1_mem := Set.mem_univ_pi.mp hy_mem 1
  simp only [Fin.isValue, ↓reduceIte, Set.mem_Icc, one_ne_zero] at hy0_mem hy1_mem
  have hy0_gt : 9 < yStar 0 := lt_of_le_of_ne hy0_mem.1 fun h ↦ by
    linarith [hbdry_gt yStar hy_mem (Or.inl h.symm)]
  have hy0_lt : yStar 0 < 11 := lt_of_le_of_ne hy0_mem.2 fun h ↦ by
    linarith [hbdry_gt yStar hy_mem (Or.inr (Or.inl h))]
  have hy1_gt : -(1 / 16 : ℝ) < yStar 1 := lt_of_le_of_ne hy1_mem.1 fun h ↦ by
    linarith [hbdry_gt yStar hy_mem (Or.inr (Or.inr (Or.inr h.symm)))]
  have hy1_lt : yStar 1 < 1 / 16 := lt_of_le_of_ne hy1_mem.2 fun h ↦ by
    linarith [hbdry_gt yStar hy_mem (Or.inr (Or.inr (Or.inl h)))]
  let δ : ℝ :=
    min (min (yStar 0 - 9) (11 - yStar 0)) (min (yStar 1 - (-(1 / 16))) (1 / 16 - yStar 1))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (sub_pos.mpr hy0_gt) (sub_pos.mpr hy0_lt))
      (lt_min (sub_pos.mpr hy1_gt) (sub_pos.mpr hy1_lt))
  have hy_loc : IsLocalMinimizer (regObj (1 / 2) 4 errataThm36Tensor errataThm36Q) yStar := by
    rw [isLocalMinimizer_iff_exists_box]
    refine ⟨δ, hδ_pos, fun v hv ↦ hy_min ?_⟩
    refine Set.mem_univ_pi.mpr fun i ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Set.mem_Icc]
      have hv0 := abs_le.mp (hv 0)
      have hδ1 : δ ≤ yStar 0 - 9 := (min_le_left _ _).trans (min_le_left _ _)
      have hδ2 : δ ≤ 11 - yStar 0 := (min_le_left _ _).trans (min_le_right _ _)
      constructor <;> linarith
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Set.mem_Icc]
      have hv1 := abs_le.mp (hv 1)
      have hδ1 : δ ≤ yStar 1 - (-(1 / 16)) := (min_le_right _ _).trans (min_le_left _ _)
      have hδ2 : δ ≤ 1 / 16 - yStar 1 := (min_le_right _ _).trans (min_le_right _ _)
      constructor <;> linarith
  have hBBar_sq_lt :
      ((Fintype.card (Fin 2) : ℝ) ^ ((1 : ℝ) / (1 / 2) - (1 : ℝ) / 2) * (1 : ℝ)) ^ 2 <
        ‖WithLp.toLp 2 yStar‖ ^ 2 := by
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    have hexp : (1 : ℝ) / (1 / 2 : ℝ) - (1 : ℝ) / 2 = 3 / 2 := by norm_num
    rw [hcard, hexp, mul_one, ← Real.rpow_two (2 ^ ((3 : ℝ) / 2)), ← Real.rpow_mul (by norm_num),
      sq_euclideanNorm_eq_sum_sq]
    have hpow : (2 : ℝ) ^ ((3 : ℝ) / 2 * 2) = 8 := by norm_num
    rw [hpow, Fin.sum_univ_two]
    nlinarith [sq_nonneg (yStar 1)]
  exact ⟨hsol_ne, hsol_bnd, yStar, hy_loc,
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hBBar_sq_lt⟩

/-- **Erratum verification for Theorem 3.8 (`main.tex:465-467` vs. `main.tex:508`)**:
`errataThm38Tensor` is symmetric and every local minimizer of
`regObj (1/2) 1000 errataThm38Tensor errataThm38Q` has Euclidean norm at most `μ = 101`, yet
omitting `√(f(u₀))` from the denominator of `L` (`main.tex:467`) yields `L_omitted > 50` while a
local minimizer `u* = (0, x*)^T` satisfies `regObj ... u* ≤ regObj ... (0, 1)^T`, `u* 1 ≠ 0`, and
`|u* 1| < L_omitted` (where `f(0, 1) > 20000 > 1`). -/
theorem errata_thm38_omitted_sqrt_f0_fails :
    errataThm38Tensor.IsSymmetric ∧
      ∃ (uStar u₀ : Fin 2 → ℝ) (mu : ℝ),
        0 < mu ∧
        (∀ u : Fin 2 → ℝ,
          IsLocalMinimizer (regObj (1 / 2) 1000 errataThm38Tensor errataThm38Q) u →
            ‖WithLp.toLp 2 u‖ ≤ mu) ∧
        IsLocalMinimizer (regObj (1 / 2) 1000 errataThm38Tensor errataThm38Q) uStar ∧
        regObj (1 / 2) 1000 errataThm38Tensor errataThm38Q uStar ≤
          regObj (1 / 2) 1000 errataThm38Tensor errataThm38Q u₀ ∧
        uStar 1 ≠ 0 ∧
        |uStar 1| <
          (1000 * (1 / 2 : ℝ) /
            (2 * Real.sqrt 2 *
              (1 + ((2 : ℝ) - 1) * tensorFrobNorm errataThm38Tensor * mu ^ (2 - 2)))) ^
            ((1 : ℝ) / (1 - (1 / 2 : ℝ))) := by
  let g₁ : ℝ → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * Complementarity.fischerBurmeister x (20 * x - 40) ^ 2 +
      1000 * |x| ^ (1 / 2 : ℝ)
  have hg₁_cont : Continuous g₁ := by
    have h1 :
        Continuous fun x : ℝ ↦
          (1 / 2 : ℝ) * Complementarity.fischerBurmeister x (20 * x - 40) ^ 2 :=
      continuous_const.mul ((Complementarity.continuous_fischerBurmeister.comp
        (continuous_id.prodMk ((continuous_const.mul continuous_id).sub continuous_const))).pow 2)
    have h2 : Continuous fun x : ℝ ↦ 1000 * |x| ^ (1 / 2 : ℝ) := by
      have hsq : Continuous fun x : ℝ ↦ 1000 * Real.sqrt |x| :=
        continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)
      convert hsq using 2 with x
      rw [Real.sqrt_eq_rpow]
    exact h1.add h2
  have hK1_compact : IsCompact (Set.Icc (1 / 4 : ℝ) 4) := isCompact_Icc
  obtain ⟨xStar, hx_mem, hx_min⟩ :=
    hK1_compact.exists_isMinOn ⟨1, by norm_num⟩ hg₁_cont.continuousOn
  have hg₁_one : g₁ 1 < 1765 := by
    dsimp only [g₁]
    have hfb : Complementarity.fischerBurmeister 1 (20 * 1 - 40) = Real.sqrt 401 + 19 := by
      rw [Complementarity.fischerBurmeister_def]
      norm_num
    have hsq : Real.sqrt 401 < 20.03 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hrp : |(1 : ℝ)| ^ (1 / 2 : ℝ) = 1 := by norm_num
    rw [hfb, hrp]
    nlinarith [Real.sqrt_nonneg 401]
  have hg₁_quarter : 1765 < g₁ (1 / 4) := by
    dsimp only [g₁]
    have hfb : 69 < Complementarity.fischerBurmeister (1 / 4) (20 * (1 / 4) - 40) := by
      rw [Complementarity.fischerBurmeister_def]
      have hsq : 35 ≤ Real.sqrt ((1 / 4 : ℝ) ^ 2 + (20 * (1 / 4) - 40) ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        norm_num
      linarith
    have hrp : 0 ≤ |(1 / 4 : ℝ)| ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    nlinarith
  have hg₁_four : 1765 < g₁ 4 := by
    dsimp only [g₁]
    have hfb_nonneg :
        0 ≤ (1 / 2 : ℝ) * Complementarity.fischerBurmeister 4 (20 * 4 - 40) ^ 2 := by positivity
    have hrp : |(4 : ℝ)| ^ (1 / 2 : ℝ) = 2 := by
      rw [abs_of_pos (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
      norm_num
    rw [hrp]
    linarith
  have hx_le_one : g₁ xStar ≤ g₁ 1 := hx_min (by norm_num)
  have hx_gt : 1 / 4 < xStar := lt_of_le_of_ne hx_mem.1 fun h ↦ by linarith [h ▸ hg₁_quarter]
  have hx_lt : xStar < 4 := lt_of_le_of_ne hx_mem.2 fun h ↦ by linarith [h ▸ hg₁_four]
  let uStar : Fin 2 → ℝ := ![0, xStar]
  let u₀ : Fin 2 → ℝ := ![0, 1]
  have hobj_split : ∀ y : ℝ,
      regObj (1 / 2) 1000 errataThm38Tensor errataThm38Q ![0, y] = 20000 + g₁ y := by
    intro y
    obtain ⟨h0, h1⟩ := errataThm38_tcpMap_apply ![0, y]
    rw [regObj_def, psiFB_def, lpPowNorm_def, Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, abs_zero]
    have hz : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    have hfb0 : (1 / 2 : ℝ) * Complementarity.fischerBurmeister 0 (-100) ^ 2 = 20000 := by
      rw [Complementarity.fischerBurmeister_def]
      have hs100 : Real.sqrt ((0 : ℝ) ^ 2 + (-100 : ℝ) ^ 2) = 100 := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
        norm_num
      rw [hs100]
      norm_num
    rw [hz]
    dsimp only [g₁]
    linarith
  have hobj_le :
      regObj (1 / 2) 1000 errataThm38Tensor errataThm38Q uStar ≤
        regObj (1 / 2) 1000 errataThm38Tensor errataThm38Q u₀ := by
    dsimp only [uStar, u₀]
    rw [hobj_split xStar, hobj_split 1]
    linarith
  let δ : ℝ := min (min (xStar - 1 / 4) (4 - xStar)) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (sub_pos.mpr hx_gt) (sub_pos.mpr hx_lt)) (by norm_num)
  have hu_loc : IsLocalMinimizer (regObj (1 / 2) 1000 errataThm38Tensor errataThm38Q) uStar := by
    rw [isLocalMinimizer_iff_exists_box]
    refine ⟨δ, hδ_pos, fun v hv ↦ ?_⟩
    have hv0 := abs_le.mp (hv 0)
    have hv1 := abs_le.mp (hv 1)
    have hδ1 : δ ≤ xStar - 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ 4 - xStar := (min_le_left _ _).trans (min_le_right _ _)
    have hδ3 : δ ≤ 1 / 2 := min_le_right _ _
    have hu0_eq : uStar 0 = 0 := rfl
    have hu1_eq : uStar 1 = xStar := rfl
    have hv0_abs : |v 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hv1_mem : v 1 ∈ Set.Icc (1 / 4 : ℝ) 4 := ⟨by linarith, by linarith⟩
    obtain ⟨hm0, hm1⟩ := errataThm38_tcpMap_apply v
    have hcoord0_ge :
        20000 ≤
          (1 / 2 : ℝ) *
              Complementarity.fischerBurmeister (v 0)
                (tcpMap errataThm38Tensor errataThm38Q v 0) ^ 2 +
            1000 * |v 0| ^ (1 / 2 : ℝ) := by
      have hfb0_ge :
          200 - 3 * |v 0| ≤
            Complementarity.fischerBurmeister (v 0) (tcpMap errataThm38Tensor errataThm38Q v 0)
              := by
        rw [Complementarity.fischerBurmeister_def, hm0]
        have hsq : 100 - |v 0| ≤ Real.sqrt (v 0 ^ 2 + (v 0 - 100) ^ 2) := by
          rw [Real.le_sqrt (by linarith) (by positivity)]
          nlinarith [sq_abs (v 0), le_abs_self (v 0)]
        have hlin : v 0 + (v 0 - 100) ≤ 2 * |v 0| - 100 := by
          linarith [le_abs_self (v 0)]
        linarith
      have hfb0_sq :
          20000 - 600 * |v 0| ≤
            (1 / 2 : ℝ) *
              Complementarity.fischerBurmeister (v 0)
                (tcpMap errataThm38Tensor errataThm38Q v 0) ^ 2 := by
        have hnonneg : 0 ≤ 200 - 3 * |v 0| := by linarith
        nlinarith [sq_nonneg
          (Complementarity.fischerBurmeister (v 0) (tcpMap errataThm38Tensor errataThm38Q v 0) -
            (200 - 3 * |v 0|)),
          sq_nonneg |v 0|]
      have hlp0_ge : |v 0| ≤ |v 0| ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        have hsq_le : |v 0| ^ 2 ≤ |v 0| := by nlinarith [abs_nonneg (v 0)]
        exact (Real.le_sqrt (abs_nonneg _) (abs_nonneg _)).mpr hsq_le
      linarith [abs_nonneg (v 0)]
    have hval_v : 20000 + g₁ (v 1) ≤ regObj (1 / 2) 1000 errataThm38Tensor errataThm38Q v := by
      rw [regObj_def, psiFB_def, lpPowNorm_def, Fin.sum_univ_two, Fin.sum_univ_two, hm1]
      dsimp only [g₁]
      linarith
    have hu_eq : regObj (1 / 2) 1000 errataThm38Tensor errataThm38Q uStar = 20000 + g₁ xStar :=
      hobj_split xStar
    have hgx : g₁ xStar ≤ g₁ (v 1) := hx_min hv1_mem
    linarith
  have hfrob_le : tensorFrobNorm errataThm38Tensor ≤ 21 := by
    rw [tensorFrobNorm_def, Real.sqrt_le_left (by norm_num)]
    have hsum : ∑ α : Fin 2 → Fin 2, errataThm38Tensor α ^ 2 = 401 := by
      rw [← Equiv.sum_comp Hypermatrix.equivCons, Fintype.sum_prod_type]
      have hrow : ∀ i : Fin 2,
          (∑ k : Fin 1 → Fin 2, errataThm38Tensor (Hypermatrix.equivCons (i, k)) ^ 2) =
            ∑ j : Fin 2, errataThm38Tensor ![i, j] ^ 2 := by
        intro i
        rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : Hypermatrix.equivCons (i, (Equiv.funUnique (Fin 1) (Fin 2)).symm j) =
            ![i, j] := by
          ext idx
          fin_cases idx <;> rfl
        rw [hidx]
      simp_rw [hrow]
      simp only [Fin.sum_univ_two, errataThm38Tensor, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hsum]
    norm_num
  have hL_gt :
      (50 : ℝ) <
        (1000 * (1 / 2 : ℝ) /
          (2 * Real.sqrt 2 *
            (1 + ((2 : ℝ) - 1) * tensorFrobNorm errataThm38Tensor * (101 : ℝ) ^ (2 - 2)))) ^
          ((1 : ℝ) / (1 - (1 / 2 : ℝ))) := by
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hden_pos : 0 < 2 * Real.sqrt 2 *
        (1 + ((2 : ℝ) - 1) * tensorFrobNorm errataThm38Tensor * (101 : ℝ) ^ (2 - 2)) := by
      have := tensorFrobNorm_nonneg errataThm38Tensor
      positivity
    have hden_le : 2 * Real.sqrt 2 *
        (1 + ((2 : ℝ) - 1) * tensorFrobNorm errataThm38Tensor * (101 : ℝ) ^ (2 - 2)) ≤ 66 := by
      simp only [Nat.sub_self, pow_zero, mul_one]
      nlinarith [tensorFrobNorm_nonneg errataThm38Tensor]
    have hquot : (500 : ℝ) / 66 ≤
        1000 * (1 / 2 : ℝ) /
          (2 * Real.sqrt 2 *
            (1 + ((2 : ℝ) - 1) * tensorFrobNorm errataThm38Tensor * (101 : ℝ) ^ (2 - 2))) := by
      rw [div_le_div_iff₀ (by norm_num) hden_pos]
      have hnum : (1000 : ℝ) * (1 / 2 : ℝ) = 500 := by norm_num
      rw [hnum]
      nlinarith [hden_le]
    have hexp : (1 : ℝ) / (1 - (1 / 2 : ℝ)) = 2 := by norm_num
    rw [hexp, Real.rpow_two]
    nlinarith
  have hmu_bnd :
      ∀ u : Fin 2 → ℝ,
        IsLocalMinimizer (regObj (1 / 2) 1000 errataThm38Tensor errataThm38Q) u →
        ‖WithLp.toLp 2 u‖ ≤ 101 :=
    fun _ hloc ↦ errataThm38_localMinimizer_norm_le (by norm_num) (by norm_num) hloc
  have huStar1 : uStar 1 = xStar := rfl
  refine ⟨errataThm38Tensor_isSymmetric, uStar, u₀, 101, by norm_num, hmu_bnd, hu_loc, hobj_le,
    ?_, ?_⟩
  · rw [huStar1]
    linarith
  · rw [huStar1, abs_of_pos (by linarith)]
    linarith

/-- **Non-vacuity witness for Theorem 3.2 (`zTensor_leastElement_isSparseSolution`)**:
Exhibits a concrete non-diagonal `Z`-tensor `A ∈ T_{2,2}` (`nonvacuityZTensor`), offset
`q = (-1, 0)^T`, multiple distinct feasible points in `FEA(q, 𝒜)`, and a nonzero componentwise
least element `u* = (1, 0)^T` that is a sparse solution of `TCP(q, 𝒜)`. -/
theorem nonvacuity_zTensor_sparse :
    ∃ (A : Hypermatrix 2 (Fin 2) ℝ) (q uStar v : Fin 2 → ℝ),
      A.IsZTensor ∧
      A ![0, 1] ≠ 0 ∧
      uStar ∈ Complementarity.tcpFeasibleSet A q ∧
      v ∈ Complementarity.tcpFeasibleSet A q ∧
      uStar ≠ v ∧
      IsLeastElement (Complementarity.tcpFeasibleSet A q) uStar ∧
      IsSparseSolution A q uStar ∧
      uStar ≠ 0 := by
  have hZ : nonvacuityZTensor.IsZTensor := by
    rw [Hypermatrix.isZTensor_iff]
    intro idx hnot
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases hfin2 (idx 0) with h0 | h0 <;> rcases hfin2 (idx 1) with h1 | h1
    · exact absurd (fun j k ↦ by fin_cases j <;> fin_cases k <;> simp [h0, h1]) hnot
    · simp [nonvacuityZTensor, h0, h1]
    · simp [nonvacuityZTensor, h0, h1]
    · exact absurd (fun j k ↦ by fin_cases j <;> fin_cases k <;> simp [h0, h1]) hnot
  have hoff : nonvacuityZTensor ![0, 1] ≠ 0 := by
    simp [nonvacuityZTensor]
  let uStar : Fin 2 → ℝ := ![1, 0]
  let v : Fin 2 → ℝ := ![2, 1]
  have huStar_feas : uStar ∈ Complementarity.tcpFeasibleSet nonvacuityZTensor nonvacuityZQ := by
    rw [Complementarity.mem_tcpFeasibleSet, Fin.forall_fin_two, Fin.forall_fin_two]
    obtain ⟨h0, h1⟩ := nonvacuityZ_tcpMap_apply uStar
    change (0 ≤ uStar 0 ∧ 0 ≤ uStar 1) ∧
      0 ≤ tcpMap nonvacuityZTensor nonvacuityZQ uStar 0 ∧
      0 ≤ tcpMap nonvacuityZTensor nonvacuityZQ uStar 1
    rw [h0, h1]
    simp [uStar]
  have hv_feas : v ∈ Complementarity.tcpFeasibleSet nonvacuityZTensor nonvacuityZQ := by
    rw [Complementarity.mem_tcpFeasibleSet, Fin.forall_fin_two, Fin.forall_fin_two]
    obtain ⟨h0, h1⟩ := nonvacuityZ_tcpMap_apply v
    change (0 ≤ v 0 ∧ 0 ≤ v 1) ∧
      0 ≤ tcpMap nonvacuityZTensor nonvacuityZQ v 0 ∧
      0 ≤ tcpMap nonvacuityZTensor nonvacuityZQ v 1
    rw [h0, h1]
    simp [v]
    norm_num
  have hne_uv : uStar ≠ v := by
    intro h
    have h0 := congrFun h 0
    simp [uStar, v] at h0
  have hleast :
      IsLeastElement (Complementarity.tcpFeasibleSet nonvacuityZTensor nonvacuityZQ) uStar := by
    refine ⟨huStar_feas, fun w hw i ↦ ?_⟩
    rw [Complementarity.mem_tcpFeasibleSet, Fin.forall_fin_two, Fin.forall_fin_two] at hw
    obtain ⟨h0, _⟩ := nonvacuityZ_tcpMap_apply w
    have hw0 : 0 ≤ w 0 := hw.1.1
    have hw1 : 0 ≤ w 1 := hw.1.2
    have hmap0 : 0 ≤ w 0 - w 1 - 1 := by
      have := hw.2.1
      change 0 ≤ tcpMap nonvacuityZTensor nonvacuityZQ w 0 at this
      rw [h0] at this
      exact this
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, uStar, Matrix.cons_val_zero]
      linarith
    · simp only [Fin.mk_one, Fin.isValue, uStar, Matrix.cons_val_one]
      exact hw1
  have huStar_ne : uStar ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [uStar] at h0
  exact ⟨nonvacuityZTensor, nonvacuityZQ, uStar, v, hZ, hoff, huStar_feas, hv_feas, hne_uv,
    hleast, zTensor_leastElement_isSparseSolution hZ hleast, huStar_ne⟩

/-- **Non-vacuity witness for Theorems 3.6 and 3.8**:
Exhibits concrete non-trivial `(A, q, u₀, u*, p, t, μ, B)` in `T_{2,2}` (`nonvacuityRegTensor`,
`nonvacuityRegQ`) with `A` symmetric and nonzero, `0 < p < 1`, `t > 0`, `B > 0`, `μ > 0`,
`SOL(q, 𝒜)` nonempty and bounded in Euclidean norm by `B`, uniform local-minimizer Euclidean
norm bound `μ`, and a nonzero global (hence local) minimizer `u*` of `regObj p t A q` with
`f(u*) ≤ f(u₀)`. -/
theorem nonvacuity_regularized_bounds :
    ∃ (A : Hypermatrix 2 (Fin 2) ℝ) (q u₀ uStar : Fin 2 → ℝ) (p t mu B : ℝ),
      A.IsSymmetric ∧
      A ≠ 0 ∧
      0 < p ∧ p < 1 ∧
      0 < t ∧
      0 < B ∧
      0 < mu ∧
      (Complementarity.tcpSolutionSet A q).Nonempty ∧
      (∀ u ∈ Complementarity.tcpSolutionSet A q, ‖WithLp.toLp 2 u‖ ≤ B) ∧
      (∀ u : Fin 2 → ℝ, IsLocalMinimizer (regObj p t A q) u → ‖WithLp.toLp 2 u‖ ≤ mu) ∧
      IsGlobalMinimizer (regObj p t A q) uStar ∧
      IsLocalMinimizer (regObj p t A q) uStar ∧
      regObj p t A q uStar ≤ regObj p t A q u₀ ∧
      uStar ≠ 0 := by
  have hA_ne : nonvacuityRegTensor ≠ 0 := by
    intro h
    have h00 := congrFun h ![0, 0]
    simp [nonvacuityRegTensor] at h00
  let u₀ : Fin 2 → ℝ := ![2, 0]
  have hu₀_sol : u₀ ∈ Complementarity.tcpSolutionSet nonvacuityRegTensor nonvacuityRegQ := by
    rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff, Fin.forall_fin_two,
      Fin.forall_fin_two, Fin.forall_fin_two]
    obtain ⟨h0, h1⟩ := nonvacuityReg_tcpMap_apply u₀
    change (0 ≤ u₀ 0 ∧ 0 ≤ u₀ 1) ∧
      (0 ≤ tcpMap nonvacuityRegTensor nonvacuityRegQ u₀ 0 ∧
        0 ≤ tcpMap nonvacuityRegTensor nonvacuityRegQ u₀ 1) ∧
      (u₀ 0 * tcpMap nonvacuityRegTensor nonvacuityRegQ u₀ 0 = 0 ∧
        u₀ 1 * tcpMap nonvacuityRegTensor nonvacuityRegQ u₀ 1 = 0)
    rw [h0, h1]
    simp [u₀]
    norm_num
  have hsol_bnd :
      ∀ u ∈ Complementarity.tcpSolutionSet nonvacuityRegTensor nonvacuityRegQ,
        ‖WithLp.toLp 2 u‖ ≤ 2 := by
    intro u hu
    rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff, Fin.forall_fin_two,
      Fin.forall_fin_two, Fin.forall_fin_two] at hu
    obtain ⟨h0, h1⟩ := nonvacuityReg_tcpMap_apply u
    have hu0_nn : 0 ≤ u 0 := hu.1.1
    have hu1_nn : 0 ≤ u 1 := hu.1.2
    have hmap0 : 0 ≤ 2 * u 0 - 4 := by
      have := hu.2.1.1
      change 0 ≤ tcpMap nonvacuityRegTensor nonvacuityRegQ u 0 at this
      rw [h0] at this
      exact this
    have hc0 : u 0 * (2 * u 0 - 4) = 0 := by
      have := hu.2.2.1
      change u 0 * tcpMap nonvacuityRegTensor nonvacuityRegQ u 0 = 0 at this
      rw [h0] at this
      exact this
    have hc1 : u 1 * (u 1 + 1) = 0 := by
      have := hu.2.2.2
      change u 1 * tcpMap nonvacuityRegTensor nonvacuityRegQ u 1 = 0 at this
      rw [h1] at this
      exact this
    have hu1_eq : u 1 = 0 := by
      rcases mul_eq_zero.mp hc1 with hz | hz
      · exact hz
      · linarith
    have hu0_le : u 0 ≤ 2 := by
      rcases mul_eq_zero.mp hc0 with hz | hz
      · linarith
      · linarith
    rw [euclideanNorm_le_iff_sum_sq_le (by norm_num), Fin.sum_univ_two, hu1_eq]
    nlinarith
  have hmu_bnd :
      ∀ u : Fin 2 → ℝ,
        IsLocalMinimizer (regObj (1 / 2) (1 / 4) nonvacuityRegTensor nonvacuityRegQ) u →
        ‖WithLp.toLp 2 u‖ ≤ 5 :=
    fun _ hloc ↦ nonvacuityReg_localMinimizer_norm_le (by norm_num) (by norm_num) hloc
  set c : ℝ := regObj (1 / 2) (1 / 4) nonvacuityRegTensor nonvacuityRegQ 0
  have hc_nonneg : 0 ≤ c :=
    regObj_nonneg (1 / 2) (by norm_num) nonvacuityRegTensor nonvacuityRegQ 0
  let R : ℝ := ((c + 1) / (1 / 4 : ℝ)) ^ ((1 : ℝ) / (1 / 2 : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  let K : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-R) R
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h0_mem : (0 : Fin 2 → ℝ) ∈ K :=
    Set.mem_univ_pi.mpr fun _ ↦ ⟨by simp [neg_nonpos.mpr hR_pos.le], by simp [hR_pos.le]⟩
  obtain ⟨uStar, _, huStar_min⟩ :=
    hK_compact.exists_isMinOn ⟨0, h0_mem⟩
      (continuous_regObj (by norm_num : (0 : ℝ) < 1 / 2) (1 / 4)
        nonvacuityRegTensor nonvacuityRegQ).continuousOn
  have huStar_glob :
      IsGlobalMinimizer (regObj (1 / 2) (1 / 4) nonvacuityRegTensor nonvacuityRegQ) uStar := by
    intro v _
    by_cases hvK : v ∈ K
    · exact huStar_min hvK
    · have hgt : c + 1 < regObj (1 / 2) (1 / 4) nonvacuityRegTensor nonvacuityRegQ v :=
        regObj_gt_of_not_mem_box (by norm_num) (by norm_num) hc_nonneg
          nonvacuityRegTensor nonvacuityRegQ v hvK
      have hle0 : regObj (1 / 2) (1 / 4) nonvacuityRegTensor nonvacuityRegQ uStar ≤ c :=
        huStar_min h0_mem
      exact le_of_lt (hle0.trans_lt ((lt_add_one c).trans hgt))
  have huStar_loc :
      IsLocalMinimizer (regObj (1 / 2) (1 / 4) nonvacuityRegTensor nonvacuityRegQ) uStar :=
    huStar_glob.isLocalMin Filter.univ_mem
  have huStar_le_u₀ :
      regObj (1 / 2) (1 / 4) nonvacuityRegTensor nonvacuityRegQ uStar ≤
        regObj (1 / 2) (1 / 4) nonvacuityRegTensor nonvacuityRegQ u₀ :=
    huStar_glob (Set.mem_univ u₀)
  have huStar_ne : uStar ≠ 0 := by
    intro h0
    have hval_u₀ :
        regObj (1 / 2) (1 / 4) nonvacuityRegTensor nonvacuityRegQ u₀ < 1 := by
      rw [regObj_eq_of_mem_tcpSolutionSet (1 / 2) (1 / 4) hu₀_sol, lpPowNorm_def,
        Fin.sum_univ_two]
      simp only [u₀, Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero]
      have hz : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
      have h2 : |(2 : ℝ)| ^ (1 / 2 : ℝ) = Real.sqrt 2 := by
        rw [abs_of_pos (by norm_num), Real.sqrt_eq_rpow]
      have hsqrt2 : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      rw [hz, h2]
      linarith
    have hval_0 :
        regObj (1 / 2) (1 / 4) nonvacuityRegTensor nonvacuityRegQ 0 = 32 := by
      rw [regObj_zero (by norm_num : 2 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2) (1 / 4)
        nonvacuityRegTensor nonvacuityRegQ, sq_euclideanNorm_eq_sum_sq, Fin.sum_univ_two]
      simp [nonvacuityRegQ]
      norm_num
    rw [h0, hval_0] at huStar_le_u₀
    linarith
  exact ⟨nonvacuityRegTensor, nonvacuityRegQ, u₀, uStar, 1 / 2, 1 / 4, 5, 2,
    nonvacuityRegTensor_isSymmetric, hA_ne, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ⟨u₀, hu₀_sol⟩, hsol_bnd, hmu_bnd, huStar_glob, huStar_loc, huStar_le_u₀,
    huStar_ne⟩

/-- **Non-vacuity witness for Theorem 3.9**
(`zero_existsUnique_isGlobalMinimizer_of_ge_regThreshold_one`): exhibits concrete non-trivial
`(A, q, u₀, p, t, μ)` in `T_{2,2}` (`nonvacuityRegTensor`, `nonvacuityRegQ`) with `A` symmetric
and nonzero, `0 < p < 1`, `μ > 0`, and
`t ≥ regThreshold p 2 (tensorFrobNorm A) μ (regObj p t A q u₀) 1 > 0`, concluding that `0` is the
unique global minimizer of `regObj p t A q`. -/
theorem nonvacuity_regThreshold_zero_globalMinimizer :
    ∃ (A : Hypermatrix 2 (Fin 2) ℝ) (q u₀ : Fin 2 → ℝ) (p t mu : ℝ),
      A.IsSymmetric ∧
      A ≠ 0 ∧
      0 < p ∧ p < 1 ∧
      0 < t ∧
      0 < mu ∧
      (∀ u : Fin 2 → ℝ, IsLocalMinimizer (regObj p t A q) u → ‖WithLp.toLp 2 u‖ ≤ mu) ∧
      regThreshold p 2 (tensorFrobNorm A) mu (regObj p t A q u₀) 1 ≤ t ∧
      IsGlobalMinimizer (regObj p t A q) 0 ∧
      ∀ uStar : Fin 2 → ℝ, IsGlobalMinimizer (regObj p t A q) uStar → uStar = 0 := by
  have hA_ne : nonvacuityRegTensor ≠ 0 := by
    intro h
    have h00 := congrFun h ![0, 0]
    simp [nonvacuityRegTensor] at h00
  have hsemi : IsSemiSymmetric (r := 1) nonvacuityRegTensor :=
    isSemiSymmetric_of_isSymmetric nonvacuityRegTensor_isSymmetric
  let u₀ : Fin 2 → ℝ := 0
  let p : ℝ := 1 / 2
  let mu : ℝ := 5
  let t : ℝ := regThreshold p 2 (tensorFrobNorm nonvacuityRegTensor) mu
    (regObj p 1 nonvacuityRegTensor nonvacuityRegQ u₀) 1
  have hobj_indep : ∀ s : ℝ,
      regObj p s nonvacuityRegTensor nonvacuityRegQ u₀ =
        regObj p 1 nonvacuityRegTensor nonvacuityRegQ u₀ := by
    intro s
    dsimp only [u₀, p]
    rw [regObj_zero (by norm_num : 2 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2) s,
      regObj_zero (by norm_num : 2 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2) 1]
  have hf0_pos : 0 < regObj p 1 nonvacuityRegTensor nonvacuityRegQ u₀ := by
    dsimp only [u₀, p]
    rw [regObj_zero (by norm_num : 2 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2) 1,
      sq_euclideanNorm_eq_sum_sq, Fin.sum_univ_two]
    simp [nonvacuityRegQ]
  have ht_pos : 0 < t :=
    regThreshold_pos (by norm_num : 2 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (tensorFrobNorm_nonneg _) (by norm_num : (0 : ℝ) ≤ 5) hf0_pos le_rfl
  have hmu_bnd :
      ∀ u : Fin 2 → ℝ,
        IsLocalMinimizer (regObj p t nonvacuityRegTensor nonvacuityRegQ) u →
        ‖WithLp.toLp 2 u‖ ≤ mu :=
    fun _ hloc ↦ nonvacuityReg_localMinimizer_norm_le (by norm_num) ht_pos hloc
  have ht_ge :
      regThreshold p 2 (tensorFrobNorm nonvacuityRegTensor) mu
        (regObj p t nonvacuityRegTensor nonvacuityRegQ u₀) 1 ≤ t := by
    rw [hobj_indep t]
  have huniq :=
    zero_existsUnique_isGlobalMinimizer_of_ge_regThreshold_one (u0 := u₀) (by norm_num)
      (by norm_num) ht_pos hsemi hmu_bnd ht_ge
  exact ⟨nonvacuityRegTensor, nonvacuityRegQ, u₀, p, t, mu,
    nonvacuityRegTensor_isSymmetric, hA_ne, by norm_num, by norm_num, ht_pos, by norm_num,
    hmu_bnd, ht_ge, huniq.1, huniq.2⟩

end ErrataAndNonVacuityTheorems

end

end Papers.arxiv_2304_11986

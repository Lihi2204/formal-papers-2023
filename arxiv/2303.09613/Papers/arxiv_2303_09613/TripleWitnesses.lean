module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stepwise global error
   control in Euler's method using the DP853 triple and the Taylor remainder term",
   arXiv:2303.09613 (v1), https://arxiv.org/abs/2303.09613v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09613.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherTree
public import PaperLib.NumericalAnalysis.TimeIntegration.SDIRK

/-!
# Concrete Embedded Runge–Kutta Triple Witnesses

Concrete embedded Runge–Kutta triple witnesses on `EmbeddedRKTriple s`
(`NumericalAnalysis.EmbeddedButcherSet s 3`), proving 12-stage DP853 weight-sparsity,
explicitness, node consistency, order separation across `(1, 2, 2)`, `(3, 3, 3)`, `(3, 4, 4)`,
and `(3, 5, 5)`, and closed-form real Dahlquist stability polynomials.
-/

public section

namespace Papers.arxiv_2303_09613

open scoped Matrix

/-! ### Private Algebraic, Order, and Stability Helpers -/

private lemma fin12_sum_eq {α : Type*} [AddCommMonoid α] (f : Fin 12 → α) :
    (∑ i : Fin 12, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [show (Finset.univ : Finset (Fin 12)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, add_assoc]

private lemma sum_weights_mul_matrix_mul_nodes {s : ℕ} (T : ButcherTableau s) :
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j) =
      ∑ i : Fin s, T.weights i * (T.matrix *ᵥ T.nodes) i :=
  Finset.sum_congr rfl fun i _ ↦ by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private lemma stabilityFunction_eq_of_stages12 {T : ButcherTableau 12} (hT : T.IsExplicit)
    (z : ℂ) (Y : Fin 12 → ℂ) (hY : T.stabilityPencil z *ᵥ Y = 1) :
    T.stabilityFunction z =
      1 + z * ((T.weights 0 : ℂ) * Y 0 + (T.weights 1 : ℂ) * Y 1 +
        (T.weights 2 : ℂ) * Y 2 + (T.weights 3 : ℂ) * Y 3 +
        (T.weights 4 : ℂ) * Y 4 + (T.weights 5 : ℂ) * Y 5 +
        (T.weights 6 : ℂ) * Y 6 + (T.weights 7 : ℂ) * Y 7 +
        (T.weights 8 : ℂ) * Y 8 + (T.weights 9 : ℂ) * Y 9 +
        (T.weights 10 : ℂ) * Y 10 + (T.weights 11 : ℂ) * Y 11) := by
  have htri : (T.stabilityPencil z).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    simp [ButcherTableau.stabilityPencil_apply, Matrix.one_apply_ne hij'.ne, hT i j hij'.le]
  have hdet : (T.stabilityPencil z).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ htri]
    exact Finset.prod_eq_one fun i _ ↦ by
      simp [ButcherTableau.stabilityPencil_apply, Matrix.one_apply_eq, hT i i le_rfl]
  have hu : IsUnit (T.stabilityPencil z).det := by rw [hdet]; exact isUnit_one
  have hinv : (T.stabilityPencil z)⁻¹ *ᵥ 1 = Y := by
    rw [← hY, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  rw [T.stabilityFunction_of_isUnit hu, hinv, dotProduct, fin12_sum_eq]
  simp only [ButcherTableau.complexWeights_apply]

private lemma isOrderFour_of_isOrder_four {s : ℕ} {T : ButcherTableau s}
    (hnc : T.IsNodeConsistent) (h4 : T.IsOrder 4) : T.IsOrderFour := by
  rw [ButcherTableau.isOrderFour_iff]
  rcases (ButcherTableau.isOrder_four_iff hnc).mp h4 with ⟨h3, hc3, htb, hfork, hchain⟩
  refine ⟨h3, hc3, ?_, ?_, ?_⟩ <;> [rw [← hfork]; rw [← htb]; rw [← hchain]] <;>
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private lemma isOrder_four_of_hasAdjointOrderOne {s : ℕ} {T : ButcherTableau s}
    (hnc : T.IsNodeConsistent) (hD : T.HasAdjointOrderOne) (h1 : T.IsOrderOne)
    (hc2 : (∑ i : Fin s, T.weights i * T.nodes i ^ 2) = 1 / 3)
    (hc3 : (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4)
    (hfork : (∑ i : Fin s, T.weights i * T.nodes i * (T.matrix *ᵥ T.nodes) i) = 1 / 8) :
    T.IsOrder 4 :=
  hD.isOrder_four_of_isOrderThree hnc
    (hD.isOrderThree_of_isOrderTwo (hD.isOrderTwo_of_isOrderOne hnc h1) hc2) hc3 hfork

private lemma kutta12_isOrderThree {T : ButcherTableau 12}
    (hw : ∀ i : Fin 12, T.weights i =
      match i.1 with | 0 => 1 / 6 | 8 => 2 / 3 | 11 => 1 / 6 | _ => 0)
    (hc0 : T.nodes 0 = 0) (hc8 : T.nodes 8 = 1 / 2) (hc11 : T.nodes 11 = 1)
    (hAc0 : (T.matrix *ᵥ T.nodes) 0 = 0) (hAc8 : (T.matrix *ᵥ T.nodes) 8 = 0)
    (hAc11 : (T.matrix *ᵥ T.nodes) 11 = 1) : T.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  have hsum : ∀ f : Fin 12 → ℝ,
      (∑ i : Fin 12, T.weights i * f i) = (1 / 6) * f 0 + (2 / 3) * f 8 + (1 / 6) * f 11 := by
    intro f; rw [fin12_sum_eq]; simp_rw [hw]; norm_num
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [fin12_sum_eq]; simp_rw [hw]; norm_num
  · rw [hsum T.nodes, hc0, hc8, hc11]; norm_num
  · rw [hsum (fun i ↦ T.nodes i ^ 2), hc0, hc8, hc11]; norm_num
  · rw [sum_weights_mul_matrix_mul_nodes, hsum (T.matrix *ᵥ T.nodes), hAc0, hAc8, hAc11]; norm_num

private lemma kutta12_not_isOrderFour {T : ButcherTableau 12}
    (hw : ∀ i : Fin 12, T.weights i =
      match i.1 with | 0 => 1 / 6 | 8 => 2 / 3 | 11 => 1 / 6 | _ => 0)
    (h0 : (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) 0 = 0)
    (h8 : (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) 8 = 0)
    (h11 : (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) 11 = 0) : ¬ T.IsOrderFour := by
  intro h
  have h4 := (ButcherTableau.isOrderFour_iff.mp h).2.2.2.2
  have hmul : (∑ i : Fin 12, ∑ j : Fin 12, ∑ k : Fin 12,
      T.weights i * T.matrix i j * T.matrix j k * T.nodes k) =
      ∑ i : Fin 12, T.weights i * (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) i :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hmul, fin12_sum_eq] at h4; simp_rw [hw] at h4; norm_num [h0, h8, h11] at h4

/-! ### 2-Stage Heun–Euler Triple of Orders `(1, 2, 2)` -/

section HeunEulerTriple

/-- Explicit 2-stage node-consistent Heun–Euler embedded triple of orders `(1, 2, 2)`. -/
@[expose] noncomputable def heunEulerTriple : EmbeddedRKTriple 2 :=
  ⟨Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => 1 | _, _ => 0,
   ![fun i ↦ match i.1 with | 0 => 1 | _ => 0, fun _ ↦ 1 / 2, fun _ ↦ 1 / 2],
   fun i ↦ match i.1 with | 0 => 0 | _ => 1⟩

/-- Matrix entry formula for `heunEulerTriple`. -/
@[simp, grind =] lemma heunEulerTriple_matrix_apply (i j : Fin 2) :
    heunEulerTriple.matrix i j = match i.1, j.1 with | 1, 0 => 1 | _, _ => 0 := rfl
/-- Lower-order weight formula for `heunEulerTriple`. -/
@[simp, grind =] lemma heunEulerTriple_weightsLow_apply (i : Fin 2) :
    heunEulerTriple.weightsLow i = match i.1 with | 0 => 1 | _ => 0 := rfl
/-- Higher-order weight formula for `heunEulerTriple`. -/
@[simp, grind =] lemma heunEulerTriple_weightsHigh_apply (i : Fin 2) :
    heunEulerTriple.weightsHigh i = 1 / 2 := rfl
/-- Very-high-order weight formula for `heunEulerTriple`. -/
@[simp, grind =] lemma heunEulerTriple_weightsVeryHigh_apply (i : Fin 2) :
    heunEulerTriple.weightsVeryHigh i = 1 / 2 := rfl
/-- Node formula for `heunEulerTriple`. -/
@[simp, grind =] lemma heunEulerTriple_nodes_apply (i : Fin 2) :
    heunEulerTriple.nodes i = match i.1 with | 0 => 0 | _ => 1 := rfl

/-- `heunEulerTriple` is explicit. -/
theorem heunEulerTriple_isExplicit : heunEulerTriple.IsExplicit := by
  intro i j hij; have hij' : i.1 ≤ j.1 := hij
  simp only [heunEulerTriple_matrix_apply]; split <;> first | rfl | omega
/-- Explicitness of `heunEulerTriple.toLowTableau`. -/
theorem heunEulerTriple_toLowTableau_isExplicit : heunEulerTriple.toLowTableau.IsExplicit :=
  heunEulerTriple_isExplicit.toButcherTableau 0
/-- Explicitness of `heunEulerTriple.toHighTableau`. -/
theorem heunEulerTriple_toHighTableau_isExplicit : heunEulerTriple.toHighTableau.IsExplicit :=
  heunEulerTriple_isExplicit.toButcherTableau 1
/-- Explicitness of `heunEulerTriple.toVeryHighTableau`. -/
theorem heunEulerTriple_toVeryHighTableau_isExplicit :
    heunEulerTriple.toVeryHighTableau.IsExplicit := heunEulerTriple_isExplicit.toButcherTableau 2
/-- `heunEulerTriple` is node-consistent. -/
theorem heunEulerTriple_isNodeConsistent : heunEulerTriple.IsNodeConsistent := by
  intro i; rw [Fin.sum_univ_two]; fin_cases i <;> simp
/-- Node consistency of `heunEulerTriple.toLowTableau`. -/
theorem heunEulerTriple_toLowTableau_isNodeConsistent :
    heunEulerTriple.toLowTableau.IsNodeConsistent :=
  heunEulerTriple_isNodeConsistent.toButcherTableau 0
/-- Node consistency of `heunEulerTriple.toHighTableau`. -/
theorem heunEulerTriple_toHighTableau_isNodeConsistent :
    heunEulerTriple.toHighTableau.IsNodeConsistent :=
  heunEulerTriple_isNodeConsistent.toButcherTableau 1
/-- Node consistency of `heunEulerTriple.toVeryHighTableau`. -/
theorem heunEulerTriple_toVeryHighTableau_isNodeConsistent :
    heunEulerTriple.toVeryHighTableau.IsNodeConsistent :=
  heunEulerTriple_isNodeConsistent.toButcherTableau 2
/-- `heunEulerTriple.toLowTableau` has order 1. -/
theorem heunEulerTriple_toLowTableau_isOrderOne : heunEulerTriple.toLowTableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_two]; simp
/-- `heunEulerTriple.toLowTableau` does not have order 2. -/
theorem not_heunEulerTriple_toLowTableau_isOrderTwo :
    ¬ heunEulerTriple.toLowTableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff]; norm_num [Fin.sum_univ_two]
/-- `heunEulerTriple.toHighTableau` has order 2. -/
theorem heunEulerTriple_toHighTableau_isOrderTwo : heunEulerTriple.toHighTableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]; norm_num [Fin.sum_univ_two]
/-- `heunEulerTriple.toVeryHighTableau` has order 2. -/
theorem heunEulerTriple_toVeryHighTableau_isOrderTwo :
    heunEulerTriple.toVeryHighTableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]; norm_num [Fin.sum_univ_two]

end HeunEulerTriple

/-! ### 12-Stage DP853-Sparse Triple of Orders `(3, 3, 3)` -/

section Sparse12Triple

/-- 12-stage explicit node-consistent DP853-sparse triple of orders `(3, 3, 3)` placing
Kutta RK3 on `{0, 8, 11}`, Shu–Osher RK3 on `{0, 5, 6}`, and Heun RK3 on `{0, 7, 9}`. -/
@[expose] noncomputable def sparse12Triple : EmbeddedRKTriple 12 :=
  ⟨Matrix.of fun i j ↦ match i.1, j.1 with
     | 5, 0 => 1 | 6, 0 => 1 / 4 | 6, 5 => 1 / 4 | 7, 0 => 1 / 3 | 8, 0 => 1 / 2
     | 9, 7 => 2 / 3 | 11, 0 => -1 | 11, 8 => 2 | _, _ => 0,
   ![fun i ↦ match i.1 with | 0 => 1 / 6 | 8 => 2 / 3 | 11 => 1 / 6 | _ => 0,
     fun i ↦ match i.1 with | 0 => 1 / 6 | 5 => 1 / 6 | 6 => 2 / 3 | _ => 0,
     fun i ↦ match i.1 with | 0 => 1 / 4 | 9 => 3 / 4 | _ => 0],
   fun i ↦ match i.1 with
     | 5 => 1 | 6 => 1 / 2 | 7 => 1 / 3 | 8 => 1 / 2 | 9 => 2 / 3 | 11 => 1 | _ => 0⟩

/-- Matrix entry formula for `sparse12Triple`. -/
@[simp, grind =] lemma sparse12Triple_matrix_apply (i j : Fin 12) :
    sparse12Triple.matrix i j = match i.1, j.1 with
      | 5, 0 => 1 | 6, 0 => 1 / 4 | 6, 5 => 1 / 4 | 7, 0 => 1 / 3 | 8, 0 => 1 / 2
      | 9, 7 => 2 / 3 | 11, 0 => -1 | 11, 8 => 2 | _, _ => 0 := rfl
/-- Lower-order weight formula for `sparse12Triple`. -/
@[simp, grind =] lemma sparse12Triple_weightsLow_apply (i : Fin 12) :
    sparse12Triple.weightsLow i = match i.1 with
      | 0 => 1 / 6 | 8 => 2 / 3 | 11 => 1 / 6 | _ => 0 := rfl
/-- Higher-order weight formula for `sparse12Triple`. -/
@[simp, grind =] lemma sparse12Triple_weightsHigh_apply (i : Fin 12) :
    sparse12Triple.weightsHigh i = match i.1 with
      | 0 => 1 / 6 | 5 => 1 / 6 | 6 => 2 / 3 | _ => 0 := rfl
/-- Very-high-order weight formula for `sparse12Triple`. -/
@[simp, grind =] lemma sparse12Triple_weightsVeryHigh_apply (i : Fin 12) :
    sparse12Triple.weightsVeryHigh i =
      match i.1 with | 0 => 1 / 4 | 9 => 3 / 4 | _ => 0 := rfl
/-- Node formula for `sparse12Triple`. -/
@[simp, grind =] lemma sparse12Triple_nodes_apply (i : Fin 12) :
    sparse12Triple.nodes i = match i.1 with
      | 5 => 1 | 6 => 1 / 2 | 7 => 1 / 3 | 8 => 1 / 2 | 9 => 2 / 3 | 11 => 1 | _ => 0 := rfl

/-- `sparse12Triple` satisfies the 12-stage DP853 weight-sparsity pattern. -/
theorem sparse12Triple_isDP853WeightSparsity : sparse12Triple.IsDP853WeightSparsity := by
  intro q; fin_cases q <;> simp
/-- `sparse12Triple` is explicit. -/
theorem sparse12Triple_isExplicit : sparse12Triple.IsExplicit := by
  intro i j hij; have hij' : i.1 ≤ j.1 := hij
  simp only [sparse12Triple_matrix_apply]; split <;> first | rfl | omega
/-- Explicitness of `sparse12Triple.toLowTableau`. -/
theorem sparse12Triple_toLowTableau_isExplicit : sparse12Triple.toLowTableau.IsExplicit :=
  sparse12Triple_isExplicit.toButcherTableau 0
/-- Explicitness of `sparse12Triple.toHighTableau`. -/
theorem sparse12Triple_toHighTableau_isExplicit : sparse12Triple.toHighTableau.IsExplicit :=
  sparse12Triple_isExplicit.toButcherTableau 1
/-- Explicitness of `sparse12Triple.toVeryHighTableau`. -/
theorem sparse12Triple_toVeryHighTableau_isExplicit :
    sparse12Triple.toVeryHighTableau.IsExplicit := sparse12Triple_isExplicit.toButcherTableau 2
/-- `sparse12Triple` is node-consistent. -/
theorem sparse12Triple_isNodeConsistent : sparse12Triple.IsNodeConsistent := by
  intro i; rw [fin12_sum_eq]
  fin_cases i <;> (simp only [sparse12Triple_nodes_apply, sparse12Triple_matrix_apply]; norm_num)
/-- Node consistency of `sparse12Triple.toLowTableau`. -/
theorem sparse12Triple_toLowTableau_isNodeConsistent :
    sparse12Triple.toLowTableau.IsNodeConsistent :=
  sparse12Triple_isNodeConsistent.toButcherTableau 0
/-- Node consistency of `sparse12Triple.toHighTableau`. -/
theorem sparse12Triple_toHighTableau_isNodeConsistent :
    sparse12Triple.toHighTableau.IsNodeConsistent :=
  sparse12Triple_isNodeConsistent.toButcherTableau 1
/-- Node consistency of `sparse12Triple.toVeryHighTableau`. -/
theorem sparse12Triple_toVeryHighTableau_isNodeConsistent :
    sparse12Triple.toVeryHighTableau.IsNodeConsistent :=
  sparse12Triple_isNodeConsistent.toButcherTableau 2

private lemma sparse12Triple_mulVec_eq (v : Fin 12 → ℝ) (i : Fin 12) :
    (sparse12Triple.matrix *ᵥ v) i = match i.1 with
      | 5 => v 0 | 6 => (1 / 4 : ℝ) * v 0 + (1 / 4 : ℝ) * v 5 | 7 => (1 / 3 : ℝ) * v 0
      | 8 => (1 / 2 : ℝ) * v 0 | 9 => (2 / 3 : ℝ) * v 7 | 11 => (-1 : ℝ) * v 0 + 2 * v 8
      | _ => 0 := by
  rw [Matrix.mulVec, dotProduct, fin12_sum_eq]
  fin_cases i <;> (simp only [sparse12Triple_matrix_apply]; norm_num)

private lemma sparse12Triple_isOrderThree_of (w : Fin 12 → ℝ)
    (h1 : ∑ i : Fin 12, w i = 1) (h2 : ∑ i : Fin 12, w i * sparse12Triple.nodes i = 1 / 2)
    (h3 : ∑ i : Fin 12, w i * sparse12Triple.nodes i ^ 2 = 1 / 3)
    (h4 : ∑ i : Fin 12, w i * (sparse12Triple.matrix *ᵥ sparse12Triple.nodes) i = 1 / 6) :
    (⟨sparse12Triple.matrix, w, sparse12Triple.nodes⟩ : ButcherTableau 12).IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  exact ⟨⟨h1, h2⟩, h3, (sum_weights_mul_matrix_mul_nodes _).trans h4⟩

/-- `sparse12Triple.toLowTableau` has order 3. -/
theorem sparse12Triple_toLowTableau_isOrderThree : sparse12Triple.toLowTableau.IsOrderThree :=
  kutta12_isOrderThree (fun _ ↦ rfl) rfl rfl rfl (by simp [sparse12Triple_mulVec_eq])
    (by simp [sparse12Triple_mulVec_eq]) (by simp [sparse12Triple_mulVec_eq])
/-- `sparse12Triple.toHighTableau` has order 3. -/
theorem sparse12Triple_toHighTableau_isOrderThree :
    sparse12Triple.toHighTableau.IsOrderThree := by
  refine sparse12Triple_isOrderThree_of sparse12Triple.weightsHigh ?_ ?_ ?_ ?_ <;>
    (rw [fin12_sum_eq]; simp [sparse12Triple_mulVec_eq]; norm_num)
/-- `sparse12Triple.toVeryHighTableau` has order 3. -/
theorem sparse12Triple_toVeryHighTableau_isOrderThree :
    sparse12Triple.toVeryHighTableau.IsOrderThree := by
  refine sparse12Triple_isOrderThree_of sparse12Triple.weightsVeryHigh ?_ ?_ ?_ ?_ <;>
    (rw [fin12_sum_eq]; simp [sparse12Triple_mulVec_eq]; norm_num)

private noncomputable def sparse12DahlquistStages (z : ℂ) : Fin 12 → ℂ := fun i ↦
  match i.1 with
  | 5 => 1 + z | 6 => 1 + z / 2 + z ^ 2 / 4 | 7 => 1 + z / 3
  | 8 => 1 + z / 2 | 9 => 1 + 2 * z / 3 + 2 * z ^ 2 / 9 | 11 => 1 + z + z ^ 2 | _ => 1

private lemma sparse12Triple_stabilityPencil_mulVec (i₀ : Fin 3) (z : ℂ) :
    (sparse12Triple.toButcherTableau i₀).stabilityPencil z *ᵥ sparse12DahlquistStages z = 1 := by
  ext i
  rw [Matrix.mulVec, dotProduct, fin12_sum_eq]
  simp only [ButcherTableau.stabilityPencil_apply,
    NumericalAnalysis.EmbeddedButcherSet.toButcherTableau_matrix,
    Matrix.one_apply, Pi.one_apply]
  fin_cases i <;> simp [sparse12DahlquistStages] <;> ring

/-- Real Dahlquist stability polynomials of all three embedded tableaus of `sparse12Triple`. -/
theorem sparse12Triple_explicitStabilityReal_eq (z : ℝ) :
    (sparse12Triple.toLowTableau.stabilityFunction (z : ℂ)).re =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 ∧
      (sparse12Triple.toHighTableau.stabilityFunction (z : ℂ)).re =
        1 + z + z ^ 2 / 2 + z ^ 3 / 6 ∧
      (sparse12Triple.toVeryHighTableau.stabilityFunction (z : ℂ)).re =
        1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
  have hL : sparse12Triple.toLowTableau.stabilityFunction (z : ℂ) =
      1 + (z : ℂ) + (z : ℂ) ^ 2 / 2 + (z : ℂ) ^ 3 / 6 := by
    rw [stabilityFunction_eq_of_stages12 sparse12Triple_toLowTableau_isExplicit _ _
      (sparse12Triple_stabilityPencil_mulVec 0 _), EmbeddedRKTriple.toLowTableau_weights]
    simp [sparse12DahlquistStages]; ring
  have hH : sparse12Triple.toHighTableau.stabilityFunction (z : ℂ) =
      1 + (z : ℂ) + (z : ℂ) ^ 2 / 2 + (z : ℂ) ^ 3 / 6 := by
    rw [stabilityFunction_eq_of_stages12 sparse12Triple_toHighTableau_isExplicit _ _
      (sparse12Triple_stabilityPencil_mulVec 1 _), EmbeddedRKTriple.toHighTableau_weights]
    simp [sparse12DahlquistStages]; ring
  have hV : sparse12Triple.toVeryHighTableau.stabilityFunction (z : ℂ) =
      1 + (z : ℂ) + (z : ℂ) ^ 2 / 2 + (z : ℂ) ^ 3 / 6 := by
    rw [stabilityFunction_eq_of_stages12 sparse12Triple_toVeryHighTableau_isExplicit _ _
      (sparse12Triple_stabilityPencil_mulVec 2 _), EmbeddedRKTriple.toVeryHighTableau_weights]
    simp [sparse12DahlquistStages]; ring
  refine ⟨?_, ?_, ?_⟩
  · have hL' := congrArg Complex.re hL; norm_cast at hL'
  · have hH' := congrArg Complex.re hH; norm_cast at hH'
  · have hV' := congrArg Complex.re hV; norm_cast at hV'

end Sparse12Triple

/-! ### 12-Stage DP853-Sparse Triple of Orders `(3, 4, 4)` -/

section Sparse12Order34Triple

/-- Order-separated 12-stage explicit node-consistent DP853-sparse triple of orders `(3, 4, 4)`,
placing Kutta RK3 on `{0, 8, 11}` and classical RK4 on `{0, 5, 6, 7}`. -/
@[expose] noncomputable def sparse12Order34Triple : EmbeddedRKTriple 12 :=
  ⟨Matrix.of fun i j ↦ match i.1, j.1 with
     | 5, 0 => 1 / 2 | 6, 5 => 1 / 2 | 7, 6 => 1
     | 8, 0 => 1 / 2 | 11, 0 => -1 | 11, 8 => 2 | _, _ => 0,
   ![fun i ↦ match i.1 with | 0 => 1 / 6 | 8 => 2 / 3 | 11 => 1 / 6 | _ => 0,
     fun i ↦ match i.1 with | 0 => 1 / 6 | 5 => 1 / 3 | 6 => 1 / 3 | 7 => 1 / 6 | _ => 0,
     fun i ↦ match i.1 with | 0 => 1 / 6 | 5 => 1 / 3 | 6 => 1 / 3 | 7 => 1 / 6 | _ => 0],
   fun i ↦ match i.1 with
     | 5 => 1 / 2 | 6 => 1 / 2 | 7 => 1 | 8 => 1 / 2 | 11 => 1 | _ => 0⟩

/-- Matrix entry formula for `sparse12Order34Triple`. -/
@[simp, grind =] lemma sparse12Order34Triple_matrix_apply (i j : Fin 12) :
    sparse12Order34Triple.matrix i j = match i.1, j.1 with
      | 5, 0 => 1 / 2 | 6, 5 => 1 / 2 | 7, 6 => 1
      | 8, 0 => 1 / 2 | 11, 0 => -1 | 11, 8 => 2 | _, _ => 0 := rfl
/-- Lower-order weight formula for `sparse12Order34Triple`. -/
@[simp, grind =] lemma sparse12Order34Triple_weightsLow_apply (i : Fin 12) :
    sparse12Order34Triple.weightsLow i = match i.1 with
      | 0 => 1 / 6 | 8 => 2 / 3 | 11 => 1 / 6 | _ => 0 := rfl
/-- Higher-order weight formula for `sparse12Order34Triple`. -/
@[simp, grind =] lemma sparse12Order34Triple_weightsHigh_apply (i : Fin 12) :
    sparse12Order34Triple.weightsHigh i = match i.1 with
      | 0 => 1 / 6 | 5 => 1 / 3 | 6 => 1 / 3 | 7 => 1 / 6 | _ => 0 := rfl
/-- Very-high-order weight formula for `sparse12Order34Triple`. -/
@[simp, grind =] lemma sparse12Order34Triple_weightsVeryHigh_apply (i : Fin 12) :
    sparse12Order34Triple.weightsVeryHigh i = match i.1 with
      | 0 => 1 / 6 | 5 => 1 / 3 | 6 => 1 / 3 | 7 => 1 / 6 | _ => 0 := rfl
/-- Node formula for `sparse12Order34Triple`. -/
@[simp, grind =] lemma sparse12Order34Triple_nodes_apply (i : Fin 12) :
    sparse12Order34Triple.nodes i = match i.1 with
      | 5 => 1 / 2 | 6 => 1 / 2 | 7 => 1 | 8 => 1 / 2 | 11 => 1 | _ => 0 := rfl

/-- `sparse12Order34Triple` satisfies the 12-stage DP853 weight-sparsity pattern. -/
theorem sparse12Order34Triple_isDP853WeightSparsity :
    sparse12Order34Triple.IsDP853WeightSparsity := by
  intro q; fin_cases q <;> simp
/-- `sparse12Order34Triple` is explicit. -/
theorem sparse12Order34Triple_isExplicit : sparse12Order34Triple.IsExplicit := by
  intro i j hij; have hij' : i.1 ≤ j.1 := hij
  simp only [sparse12Order34Triple_matrix_apply]; split <;> first | rfl | omega
/-- Explicitness of `sparse12Order34Triple.toLowTableau`. -/
theorem sparse12Order34Triple_toLowTableau_isExplicit :
    sparse12Order34Triple.toLowTableau.IsExplicit :=
  sparse12Order34Triple_isExplicit.toButcherTableau 0
/-- Explicitness of `sparse12Order34Triple.toHighTableau`. -/
theorem sparse12Order34Triple_toHighTableau_isExplicit :
    sparse12Order34Triple.toHighTableau.IsExplicit :=
  sparse12Order34Triple_isExplicit.toButcherTableau 1
/-- Explicitness of `sparse12Order34Triple.toVeryHighTableau`. -/
theorem sparse12Order34Triple_toVeryHighTableau_isExplicit :
    sparse12Order34Triple.toVeryHighTableau.IsExplicit :=
  sparse12Order34Triple_isExplicit.toButcherTableau 2
/-- `sparse12Order34Triple` is node-consistent. -/
theorem sparse12Order34Triple_isNodeConsistent : sparse12Order34Triple.IsNodeConsistent := by
  intro i; rw [fin12_sum_eq]
  fin_cases i <;>
    (simp only [sparse12Order34Triple_nodes_apply, sparse12Order34Triple_matrix_apply]; norm_num)
/-- Node consistency of `sparse12Order34Triple.toLowTableau`. -/
theorem sparse12Order34Triple_toLowTableau_isNodeConsistent :
    sparse12Order34Triple.toLowTableau.IsNodeConsistent :=
  sparse12Order34Triple_isNodeConsistent.toButcherTableau 0
/-- Node consistency of `sparse12Order34Triple.toHighTableau`. -/
theorem sparse12Order34Triple_toHighTableau_isNodeConsistent :
    sparse12Order34Triple.toHighTableau.IsNodeConsistent :=
  sparse12Order34Triple_isNodeConsistent.toButcherTableau 1
/-- Node consistency of `sparse12Order34Triple.toVeryHighTableau`. -/
theorem sparse12Order34Triple_toVeryHighTableau_isNodeConsistent :
    sparse12Order34Triple.toVeryHighTableau.IsNodeConsistent :=
  sparse12Order34Triple_isNodeConsistent.toButcherTableau 2

private lemma sparse12Order34Triple_mulVec_eq (v : Fin 12 → ℝ) (i : Fin 12) :
    (sparse12Order34Triple.matrix *ᵥ v) i = match i.1 with
      | 5 => (1 / 2 : ℝ) * v 0 | 6 => (1 / 2 : ℝ) * v 5 | 7 => v 6
      | 8 => (1 / 2 : ℝ) * v 0 | 11 => (-1 : ℝ) * v 0 + 2 * v 8 | _ => 0 := by
  rw [Matrix.mulVec, dotProduct, fin12_sum_eq]
  fin_cases i <;> (simp only [sparse12Order34Triple_matrix_apply]; norm_num)

/-- `sparse12Order34Triple.toLowTableau` has order 3. -/
theorem sparse12Order34Triple_toLowTableau_isOrderThree :
    sparse12Order34Triple.toLowTableau.IsOrderThree :=
  kutta12_isOrderThree (fun _ ↦ rfl) rfl rfl rfl (by simp [sparse12Order34Triple_mulVec_eq])
    (by simp [sparse12Order34Triple_mulVec_eq]) (by simp [sparse12Order34Triple_mulVec_eq])
/-- `sparse12Order34Triple.toLowTableau` does not have order 4. -/
theorem not_sparse12Order34Triple_toLowTableau_isOrderFour :
    ¬ sparse12Order34Triple.toLowTableau.IsOrderFour :=
  kutta12_not_isOrderFour (fun _ ↦ rfl) (by simp [sparse12Order34Triple_mulVec_eq])
    (by simp [sparse12Order34Triple_mulVec_eq]) (by simp [sparse12Order34Triple_mulVec_eq])

/-- `sparse12Order34Triple.toHighTableau` satisfies all classical order-4 Butcher conditions. -/
theorem sparse12Order34Triple_toHighTableau_isOrderFour :
    sparse12Order34Triple.toHighTableau.IsOrderFour := by
  have hnc := sparse12Order34Triple_toHighTableau_isNodeConsistent
  have hD : sparse12Order34Triple.toHighTableau.HasAdjointOrderOne := fun j ↦ by
    rw [EmbeddedRKTriple.toHighTableau_weights, EmbeddedRKTriple.toHighTableau_matrix,
      EmbeddedRKTriple.toHighTableau_nodes, fin12_sum_eq]
    fin_cases j <;>
      (simp only [sparse12Order34Triple_weightsHigh_apply, sparse12Order34Triple_matrix_apply,
        sparse12Order34Triple_nodes_apply]; norm_num)
  have h1 : sparse12Order34Triple.toHighTableau.IsOrderOne := by
    rw [ButcherTableau.isOrderOne_iff, fin12_sum_eq]; simp; norm_num
  exact isOrderFour_of_isOrder_four hnc (isOrder_four_of_hasAdjointOrderOne hnc hD h1
    (by rw [fin12_sum_eq]; simp; norm_num) (by rw [fin12_sum_eq]; simp; norm_num)
    (by rw [fin12_sum_eq]; simp [sparse12Order34Triple_mulVec_eq]; norm_num))

/-- `sparse12Order34Triple.toVeryHighTableau` satisfies all classical order-4 conditions. -/
theorem sparse12Order34Triple_toVeryHighTableau_isOrderFour :
    sparse12Order34Triple.toVeryHighTableau.IsOrderFour :=
  sparse12Order34Triple_toHighTableau_isOrderFour

private noncomputable def sparse12Order34DahlquistStages (z : ℂ) : Fin 12 → ℂ := fun i ↦
  match i.1 with
  | 5 => 1 + z / 2 | 6 => 1 + z / 2 + z ^ 2 / 4 | 7 => 1 + z + z ^ 2 / 2 + z ^ 3 / 4
  | 8 => 1 + z / 2 | 11 => 1 + z + z ^ 2 | _ => 1

private lemma sparse12Order34Triple_stabilityPencil_mulVec (i₀ : Fin 3) (z : ℂ) :
    (sparse12Order34Triple.toButcherTableau i₀).stabilityPencil z *ᵥ
      sparse12Order34DahlquistStages z = 1 := by
  ext i
  rw [Matrix.mulVec, dotProduct, fin12_sum_eq]
  simp only [ButcherTableau.stabilityPencil_apply,
    NumericalAnalysis.EmbeddedButcherSet.toButcherTableau_matrix,
    Matrix.one_apply, Pi.one_apply]
  fin_cases i <;> simp [sparse12Order34DahlquistStages] <;> ring

/-- Real Dahlquist stability polynomials of all three tableaus of `sparse12Order34Triple`. -/
theorem sparse12Order34Triple_explicitStabilityReal_eq (z : ℝ) :
    (sparse12Order34Triple.toLowTableau.stabilityFunction (z : ℂ)).re =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 ∧
      (sparse12Order34Triple.toHighTableau.stabilityFunction (z : ℂ)).re =
        1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 ∧
      (sparse12Order34Triple.toVeryHighTableau.stabilityFunction (z : ℂ)).re =
        1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := by
  have hL : sparse12Order34Triple.toLowTableau.stabilityFunction (z : ℂ) =
      1 + (z : ℂ) + (z : ℂ) ^ 2 / 2 + (z : ℂ) ^ 3 / 6 := by
    rw [stabilityFunction_eq_of_stages12 sparse12Order34Triple_toLowTableau_isExplicit _ _
      (sparse12Order34Triple_stabilityPencil_mulVec 0 _), EmbeddedRKTriple.toLowTableau_weights]
    simp [sparse12Order34DahlquistStages]; ring
  have hH : sparse12Order34Triple.toHighTableau.stabilityFunction (z : ℂ) =
      1 + (z : ℂ) + (z : ℂ) ^ 2 / 2 + (z : ℂ) ^ 3 / 6 + (z : ℂ) ^ 4 / 24 := by
    rw [stabilityFunction_eq_of_stages12 sparse12Order34Triple_toHighTableau_isExplicit _ _
      (sparse12Order34Triple_stabilityPencil_mulVec 1 _), EmbeddedRKTriple.toHighTableau_weights]
    simp [sparse12Order34DahlquistStages]; ring
  have hV : sparse12Order34Triple.toVeryHighTableau.stabilityFunction (z : ℂ) =
      1 + (z : ℂ) + (z : ℂ) ^ 2 / 2 + (z : ℂ) ^ 3 / 6 + (z : ℂ) ^ 4 / 24 := hH
  refine ⟨?_, ?_, ?_⟩
  · have hL' := congrArg Complex.re hL; norm_cast at hL'
  · have hH' := congrArg Complex.re hH; norm_cast at hH'
  · have hV' := congrArg Complex.re hV; norm_cast at hV'

end Sparse12Order34Triple

/-! ### 12-Stage DP853-Sparse Triple of Orders `(3, 5, 5)` -/

section Sparse12Order35Triple

/-- Order-separated 12-stage explicit node-consistent DP853-sparse triple of orders `(3, 5, 5)`,
placing Kutta RK3 on `{0, 8, 11}` and Butcher's 1964 6-stage order-5 rule on
`{0, 5, 6, 7, 9, 10}`. -/
@[expose] noncomputable def sparse12Order35Triple : EmbeddedRKTriple 12 :=
  ⟨Matrix.of fun i j ↦ match i.1, j.1 with
     | 5, 0 => 1 / 4 | 6, 0 => 1 / 8 | 6, 5 => 1 / 8 | 7, 5 => -1 / 2 | 7, 6 => 1
     | 8, 0 => 1 / 2 | 9, 0 => 3 / 16 | 9, 7 => 9 / 16 | 10, 0 => -3 / 7 | 10, 5 => 2 / 7
     | 10, 6 => 12 / 7 | 10, 7 => -12 / 7 | 10, 9 => 8 / 7 | 11, 0 => -1 | 11, 8 => 2
     | _, _ => 0,
   ![fun i ↦ match i.1 with | 0 => 1 / 6 | 8 => 2 / 3 | 11 => 1 / 6 | _ => 0,
     fun i ↦ match i.1 with
       | 0 => 7 / 90 | 6 => 32 / 90 | 7 => 12 / 90 | 9 => 32 / 90 | 10 => 7 / 90 | _ => 0,
     fun i ↦ match i.1 with
       | 0 => 7 / 90 | 6 => 32 / 90 | 7 => 12 / 90 | 9 => 32 / 90 | 10 => 7 / 90 | _ => 0],
   fun i ↦ match i.1 with
     | 5 => 1 / 4 | 6 => 1 / 4 | 7 => 1 / 2 | 8 => 1 / 2 | 9 => 3 / 4 | 10 => 1 | 11 => 1
     | _ => 0⟩

/-- Matrix entry formula for `sparse12Order35Triple`. -/
@[simp, grind =] lemma sparse12Order35Triple_matrix_apply (i j : Fin 12) :
    sparse12Order35Triple.matrix i j = match i.1, j.1 with
      | 5, 0 => 1 / 4 | 6, 0 => 1 / 8 | 6, 5 => 1 / 8 | 7, 5 => -1 / 2 | 7, 6 => 1
      | 8, 0 => 1 / 2 | 9, 0 => 3 / 16 | 9, 7 => 9 / 16 | 10, 0 => -3 / 7 | 10, 5 => 2 / 7
      | 10, 6 => 12 / 7 | 10, 7 => -12 / 7 | 10, 9 => 8 / 7 | 11, 0 => -1 | 11, 8 => 2
      | _, _ => 0 := rfl
/-- Lower-order weight formula for `sparse12Order35Triple`. -/
@[simp, grind =] lemma sparse12Order35Triple_weightsLow_apply (i : Fin 12) :
    sparse12Order35Triple.weightsLow i = match i.1 with
      | 0 => 1 / 6 | 8 => 2 / 3 | 11 => 1 / 6 | _ => 0 := rfl
/-- Higher-order weight formula for `sparse12Order35Triple`. -/
@[simp, grind =] lemma sparse12Order35Triple_weightsHigh_apply (i : Fin 12) :
    sparse12Order35Triple.weightsHigh i = match i.1 with
      | 0 => 7 / 90 | 6 => 32 / 90 | 7 => 12 / 90 | 9 => 32 / 90 | 10 => 7 / 90 | _ => 0 := rfl
/-- Very-high-order weight formula for `sparse12Order35Triple`. -/
@[simp, grind =] lemma sparse12Order35Triple_weightsVeryHigh_apply (i : Fin 12) :
    sparse12Order35Triple.weightsVeryHigh i = match i.1 with
      | 0 => 7 / 90 | 6 => 32 / 90 | 7 => 12 / 90 | 9 => 32 / 90 | 10 => 7 / 90 | _ => 0 := rfl
/-- Node formula for `sparse12Order35Triple`. -/
@[simp, grind =] lemma sparse12Order35Triple_nodes_apply (i : Fin 12) :
    sparse12Order35Triple.nodes i = match i.1 with
      | 5 => 1 / 4 | 6 => 1 / 4 | 7 => 1 / 2 | 8 => 1 / 2 | 9 => 3 / 4 | 10 => 1 | 11 => 1
      | _ => 0 := rfl

/-- `sparse12Order35Triple` satisfies the 12-stage DP853 weight-sparsity pattern. -/
theorem sparse12Order35Triple_isDP853WeightSparsity :
    sparse12Order35Triple.IsDP853WeightSparsity := by
  intro q; fin_cases q <;> simp
/-- `sparse12Order35Triple` is explicit. -/
theorem sparse12Order35Triple_isExplicit : sparse12Order35Triple.IsExplicit := by
  intro i j hij; have hij' : i.1 ≤ j.1 := hij
  simp only [sparse12Order35Triple_matrix_apply]; split <;> first | rfl | omega
/-- Explicitness of `sparse12Order35Triple.toLowTableau`. -/
theorem sparse12Order35Triple_toLowTableau_isExplicit :
    sparse12Order35Triple.toLowTableau.IsExplicit :=
  sparse12Order35Triple_isExplicit.toButcherTableau 0
/-- Explicitness of `sparse12Order35Triple.toHighTableau`. -/
theorem sparse12Order35Triple_toHighTableau_isExplicit :
    sparse12Order35Triple.toHighTableau.IsExplicit :=
  sparse12Order35Triple_isExplicit.toButcherTableau 1
/-- Explicitness of `sparse12Order35Triple.toVeryHighTableau`. -/
theorem sparse12Order35Triple_toVeryHighTableau_isExplicit :
    sparse12Order35Triple.toVeryHighTableau.IsExplicit :=
  sparse12Order35Triple_isExplicit.toButcherTableau 2
/-- `sparse12Order35Triple` is node-consistent. -/
theorem sparse12Order35Triple_isNodeConsistent : sparse12Order35Triple.IsNodeConsistent := by
  intro i; rw [fin12_sum_eq]
  fin_cases i <;>
    (simp only [sparse12Order35Triple_nodes_apply, sparse12Order35Triple_matrix_apply]; norm_num)
/-- Node consistency of `sparse12Order35Triple.toLowTableau`. -/
theorem sparse12Order35Triple_toLowTableau_isNodeConsistent :
    sparse12Order35Triple.toLowTableau.IsNodeConsistent :=
  sparse12Order35Triple_isNodeConsistent.toButcherTableau 0
/-- Node consistency of `sparse12Order35Triple.toHighTableau`. -/
theorem sparse12Order35Triple_toHighTableau_isNodeConsistent :
    sparse12Order35Triple.toHighTableau.IsNodeConsistent :=
  sparse12Order35Triple_isNodeConsistent.toButcherTableau 1
/-- Node consistency of `sparse12Order35Triple.toVeryHighTableau`. -/
theorem sparse12Order35Triple_toVeryHighTableau_isNodeConsistent :
    sparse12Order35Triple.toVeryHighTableau.IsNodeConsistent :=
  sparse12Order35Triple_isNodeConsistent.toButcherTableau 2

private lemma sparse12Order35Triple_mulVec_eq (v : Fin 12 → ℝ) (i : Fin 12) :
    (sparse12Order35Triple.matrix *ᵥ v) i = match i.1 with
      | 5 => (1 / 4 : ℝ) * v 0 | 6 => (1 / 8 : ℝ) * v 0 + (1 / 8 : ℝ) * v 5
      | 7 => (-1 / 2 : ℝ) * v 5 + v 6 | 8 => (1 / 2 : ℝ) * v 0
      | 9 => (3 / 16 : ℝ) * v 0 + (9 / 16 : ℝ) * v 7
      | 10 => (-3 / 7 : ℝ) * v 0 + (2 / 7 : ℝ) * v 5 + (12 / 7 : ℝ) * v 6 +
          (-12 / 7 : ℝ) * v 7 + (8 / 7 : ℝ) * v 9
      | 11 => (-1 : ℝ) * v 0 + 2 * v 8 | _ => 0 := by
  rw [Matrix.mulVec, dotProduct, fin12_sum_eq]
  fin_cases i <;> (simp only [sparse12Order35Triple_matrix_apply]; norm_num)

private lemma sparse12Order35Triple_high_sum (f : Fin 12 → ℝ) :
    (∑ i : Fin 12, sparse12Order35Triple.weightsHigh i * f i) =
      (7 / 90 : ℝ) * f 0 + (32 / 90 : ℝ) * f 6 + (12 / 90 : ℝ) * f 7 +
        (32 / 90 : ℝ) * f 9 + (7 / 90 : ℝ) * f 10 := by
  rw [fin12_sum_eq]; simp

/-- `sparse12Order35Triple.toLowTableau` has order 3. -/
theorem sparse12Order35Triple_toLowTableau_isOrderThree :
    sparse12Order35Triple.toLowTableau.IsOrderThree :=
  kutta12_isOrderThree (fun _ ↦ rfl) rfl rfl rfl (by simp [sparse12Order35Triple_mulVec_eq])
    (by simp [sparse12Order35Triple_mulVec_eq]) (by simp [sparse12Order35Triple_mulVec_eq])
/-- `sparse12Order35Triple.toLowTableau` does not have order 4. -/
theorem not_sparse12Order35Triple_toLowTableau_isOrderFour :
    ¬ sparse12Order35Triple.toLowTableau.IsOrderFour :=
  kutta12_not_isOrderFour (fun _ ↦ rfl) (by simp [sparse12Order35Triple_mulVec_eq])
    (by simp [sparse12Order35Triple_mulVec_eq]) (by simp [sparse12Order35Triple_mulVec_eq])

private lemma sparse12Order35Triple_toHighTableau_isOrder_four :
    sparse12Order35Triple.toHighTableau.IsOrder 4 := by
  have hnc := sparse12Order35Triple_toHighTableau_isNodeConsistent
  have hD : sparse12Order35Triple.toHighTableau.HasAdjointOrderOne := fun j ↦ by
    rw [EmbeddedRKTriple.toHighTableau_weights, EmbeddedRKTriple.toHighTableau_matrix,
      EmbeddedRKTriple.toHighTableau_nodes, fin12_sum_eq]
    fin_cases j <;>
      (simp only [sparse12Order35Triple_weightsHigh_apply, sparse12Order35Triple_matrix_apply,
        sparse12Order35Triple_nodes_apply]; norm_num)
  have h1 : sparse12Order35Triple.toHighTableau.IsOrderOne := by
    rw [ButcherTableau.isOrderOne_iff, fin12_sum_eq]; simp; norm_num
  refine isOrder_four_of_hasAdjointOrderOne hnc hD h1 ?_ ?_ ?_ <;>
    (simp only [EmbeddedRKTriple.toHighTableau_weights, EmbeddedRKTriple.toHighTableau_nodes,
      EmbeddedRKTriple.toHighTableau_matrix, mul_assoc]
     rw [sparse12Order35Triple_high_sum]
     simp [-Matrix.mulVec_mulVec, sparse12Order35Triple_mulVec_eq]; norm_num)

/-- `sparse12Order35Triple.toHighTableau` satisfies all classical order-4 conditions. -/
theorem sparse12Order35Triple_toHighTableau_isOrderFour :
    sparse12Order35Triple.toHighTableau.IsOrderFour :=
  isOrderFour_of_isOrder_four sparse12Order35Triple_toHighTableau_isNodeConsistent
    sparse12Order35Triple_toHighTableau_isOrder_four
/-- `sparse12Order35Triple.toVeryHighTableau` satisfies all classical order-4 conditions. -/
theorem sparse12Order35Triple_toVeryHighTableau_isOrderFour :
    sparse12Order35Triple.toVeryHighTableau.IsOrderFour :=
  sparse12Order35Triple_toHighTableau_isOrderFour

private lemma sparse12Order35Triple_mulVec_nodes (i : Fin 12) :
    (sparse12Order35Triple.matrix *ᵥ sparse12Order35Triple.nodes) i = match i.1 with
      | 5 => 0 | 6 => (1 / 32 : ℝ) | 7 => (1 / 8 : ℝ) | 8 => 0
      | 9 => (9 / 32 : ℝ) | 10 => (1 / 2 : ℝ) | 11 => 1 | _ => 0 := by
  rw [sparse12Order35Triple_mulVec_eq]
  fin_cases i <;> simp <;> norm_num

private lemma sparse12Order35Triple_mulVec_sq (i : Fin 12) :
    (sparse12Order35Triple.matrix *ᵥ fun j ↦ sparse12Order35Triple.nodes j ^ 2) i = match i.1 with
      | 5 => 0 | 6 => (1 / 128 : ℝ) | 7 => (1 / 32 : ℝ) | 8 => 0
      | 9 => (9 / 64 : ℝ) | 10 => (19 / 56 : ℝ) | 11 => 1 / 2 | _ => 0 := by
  rw [sparse12Order35Triple_mulVec_eq]
  fin_cases i <;> simp <;> norm_num

private lemma sparse12Order35Triple_mulVec_fork (i : Fin 12) :
    (sparse12Order35Triple.matrix *ᵥ fun j ↦
      sparse12Order35Triple.nodes j *
        (sparse12Order35Triple.matrix *ᵥ sparse12Order35Triple.nodes) j) i = match i.1 with
      | 5 => 0 | 6 => 0 | 7 => (1 / 128 : ℝ) | 8 => 0
      | 9 => (9 / 256 : ℝ) | 10 => (33 / 224 : ℝ) | 11 => 0 | _ => 0 := by
  rw [sparse12Order35Triple_mulVec_eq]
  fin_cases i <;> simp [sparse12Order35Triple_mulVec_nodes] <;> norm_num

private lemma sparse12Order35Triple_mulVec_cube (i : Fin 12) :
    (sparse12Order35Triple.matrix *ᵥ fun j ↦ sparse12Order35Triple.nodes j ^ 3) i = match i.1 with
      | 5 => 0 | 6 => (1 / 512 : ℝ) | 7 => (1 / 128 : ℝ) | 8 => 0
      | 9 => (9 / 128 : ℝ) | 10 => (67 / 224 : ℝ) | 11 => 1 / 4 | _ => 0 := by
  rw [sparse12Order35Triple_mulVec_eq]
  fin_cases i <;> simp <;> norm_num

private lemma sparse12Order35Triple_mulVec_tall3 (i : Fin 12) :
    (sparse12Order35Triple.matrix *ᵥ
      (sparse12Order35Triple.matrix *ᵥ sparse12Order35Triple.nodes)) i = match i.1 with
      | 5 => 0 | 6 => 0 | 7 => (1 / 32 : ℝ) | 8 => 0
      | 9 => (9 / 128 : ℝ) | 10 => (9 / 56 : ℝ) | 11 => 0 | _ => 0 := by
  rw [sparse12Order35Triple_mulVec_eq]
  fin_cases i <;> simp [sparse12Order35Triple_mulVec_nodes] <;> norm_num

private lemma sparse12Order35Triple_mulVec_tall2Bushy2 (i : Fin 12) :
    (sparse12Order35Triple.matrix *ᵥ
      (sparse12Order35Triple.matrix *ᵥ fun j ↦ sparse12Order35Triple.nodes j ^ 2)) i =
      match i.1 with
      | 5 => 0 | 6 => 0 | 7 => (1 / 128 : ℝ) | 8 => 0
      | 9 => (9 / 512 : ℝ) | 10 => (27 / 224 : ℝ) | 11 => 0 | _ => 0 := by
  rw [sparse12Order35Triple_mulVec_eq]
  fin_cases i <;> simp only [sparse12Order35Triple_mulVec_sq] <;> norm_num

private lemma sparse12Order35Triple_mulVec_tall4 (i : Fin 12) :
    (sparse12Order35Triple.matrix *ᵥ (sparse12Order35Triple.matrix *ᵥ
      (sparse12Order35Triple.matrix *ᵥ sparse12Order35Triple.nodes))) i = match i.1 with
      | 9 => (9 / 512 : ℝ) | 10 => (3 / 112 : ℝ) | _ => 0 := by
  rw [sparse12Order35Triple_mulVec_eq]
  fin_cases i <;> simp [sparse12Order35Triple_mulVec_tall3] <;> norm_num

/-- `sparse12Order35Triple.toHighTableau` has Butcher-tree order `5`. -/
theorem sparse12Order35Triple_toHighTableau_isOrder_five :
    sparse12Order35Triple.toHighTableau.IsOrder 5 := by
  rw [ButcherTableau.isOrder_five_iff sparse12Order35Triple_toHighTableau_isNodeConsistent]
  simp only [EmbeddedRKTriple.toHighTableau_weights, EmbeddedRKTriple.toHighTableau_nodes,
    EmbeddedRKTriple.toHighTableau_matrix]
  refine ⟨sparse12Order35Triple_toHighTableau_isOrder_four, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sparse12Order35Triple_high_sum]; simp; norm_num
  · simp only [mul_assoc]; rw [sparse12Order35Triple_high_sum]
    simp [sparse12Order35Triple_mulVec_nodes]; norm_num
  · rw [sparse12Order35Triple_high_sum]; simp [sparse12Order35Triple_mulVec_nodes]; norm_num
  · simp only [mul_assoc]; rw [sparse12Order35Triple_high_sum]
    simp only [sparse12Order35Triple_mulVec_sq]; simp; norm_num
  · simp only [mul_assoc]; rw [sparse12Order35Triple_high_sum]
    simp [sparse12Order35Triple_mulVec_tall3]; norm_num
  · rw [sparse12Order35Triple_high_sum]
    simp only [sparse12Order35Triple_mulVec_cube]; simp; norm_num
  · rw [sparse12Order35Triple_high_sum]
    simp only [sparse12Order35Triple_mulVec_fork]; simp; norm_num
  · rw [sparse12Order35Triple_high_sum]
    simp only [sparse12Order35Triple_mulVec_tall2Bushy2]; simp; norm_num
  · rw [sparse12Order35Triple_high_sum]
    simp only [sparse12Order35Triple_mulVec_tall4]; simp; norm_num

/-- `sparse12Order35Triple.toVeryHighTableau` has Butcher-tree order `5`. -/
theorem sparse12Order35Triple_toVeryHighTableau_isOrder_five :
    sparse12Order35Triple.toVeryHighTableau.IsOrder 5 :=
  sparse12Order35Triple_toHighTableau_isOrder_five

private noncomputable def sparse12Order35DahlquistStages (z : ℂ) : Fin 12 → ℂ := fun i ↦
  match i.1 with
  | 5 => 1 + z / 4
  | 6 => 1 + z / 4 + z ^ 2 / 32
  | 7 => 1 + z / 2 + z ^ 2 / 8 + z ^ 3 / 32
  | 8 => 1 + z / 2
  | 9 => 1 + 3 * z / 4 + 9 * z ^ 2 / 32 + 9 * z ^ 3 / 128 + 9 * z ^ 4 / 512
  | 10 => 1 + z + z ^ 2 / 2 + 9 * z ^ 3 / 56 + 3 * z ^ 4 / 112 + 9 * z ^ 5 / 448
  | 11 => 1 + z + z ^ 2
  | _ => 1

private lemma sparse12Order35Triple_stabilityPencil_mulVec (i₀ : Fin 3) (z : ℂ) :
    (sparse12Order35Triple.toButcherTableau i₀).stabilityPencil z *ᵥ
      sparse12Order35DahlquistStages z = 1 := by
  ext i
  rw [Matrix.mulVec, dotProduct, fin12_sum_eq]
  simp only [ButcherTableau.stabilityPencil_apply,
    NumericalAnalysis.EmbeddedButcherSet.toButcherTableau_matrix,
    Matrix.one_apply, Pi.one_apply]
  fin_cases i <;> simp [sparse12Order35DahlquistStages] <;> ring

/-- Real Dahlquist stability polynomials of all three tableaus of `sparse12Order35Triple`. -/
theorem sparse12Order35Triple_explicitStabilityReal_eq (z : ℝ) :
    (sparse12Order35Triple.toLowTableau.stabilityFunction (z : ℂ)).re =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 ∧
      (sparse12Order35Triple.toHighTableau.stabilityFunction (z : ℂ)).re =
        1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 + z ^ 6 / 640 ∧
      (sparse12Order35Triple.toVeryHighTableau.stabilityFunction (z : ℂ)).re =
        1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 + z ^ 6 / 640 := by
  have hL : sparse12Order35Triple.toLowTableau.stabilityFunction (z : ℂ) =
      1 + (z : ℂ) + (z : ℂ) ^ 2 / 2 + (z : ℂ) ^ 3 / 6 := by
    rw [stabilityFunction_eq_of_stages12 sparse12Order35Triple_toLowTableau_isExplicit _ _
      (sparse12Order35Triple_stabilityPencil_mulVec 0 _), EmbeddedRKTriple.toLowTableau_weights]
    simp [sparse12Order35DahlquistStages]; ring
  have hH : sparse12Order35Triple.toHighTableau.stabilityFunction (z : ℂ) =
      1 + (z : ℂ) + (z : ℂ) ^ 2 / 2 + (z : ℂ) ^ 3 / 6 + (z : ℂ) ^ 4 / 24 +
        (z : ℂ) ^ 5 / 120 + (z : ℂ) ^ 6 / 640 := by
    rw [stabilityFunction_eq_of_stages12 sparse12Order35Triple_toHighTableau_isExplicit _ _
      (sparse12Order35Triple_stabilityPencil_mulVec 1 _), EmbeddedRKTriple.toHighTableau_weights]
    simp [sparse12Order35DahlquistStages]; ring
  have hV : sparse12Order35Triple.toVeryHighTableau.stabilityFunction (z : ℂ) =
      1 + (z : ℂ) + (z : ℂ) ^ 2 / 2 + (z : ℂ) ^ 3 / 6 + (z : ℂ) ^ 4 / 24 +
        (z : ℂ) ^ 5 / 120 + (z : ℂ) ^ 6 / 640 := hH
  refine ⟨?_, ?_, ?_⟩
  · have hL' := congrArg Complex.re hL; norm_cast at hL'
  · have hH' := congrArg Complex.re hH; norm_cast at hH'
  · have hV' := congrArg Complex.re hV; norm_cast at hV'

end Sparse12Order35Triple

end Papers.arxiv_2303_09613

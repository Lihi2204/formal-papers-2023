module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Głowacki, Leon Loveridge, James
   Waldron, "Quantum Reference Frames on Finite Homogeneous Spaces", arXiv:2302.05354 (v1),
   https://arxiv.org/abs/2302.05354. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05354.Relativisation

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Covariant POVM Relativisation and Crossed-Product Structure

This module formalizes Remarks 2 and 3 of Section 3, Subsection 3.1 (*The $\yen$ map on a
homogeneous space*) of *Quantum Reference Frames on Finite Homogeneous Spaces*
(`arXiv:2302.05354v1`) by Jan Głowacki, Leon Loveridge, and James Waldron, under standard Lean
axioms.

## Main declarations

* `yenPOVMOp`, `yenPOVM`, `yenPOVM_one`, `yenPOVM_canonicalProj`, `yenPOVMCP`,
  `yenPOVM_completelyPositive`, `exists_covariantPOVM_not_injective_not_map_mul`:
  **Remark 2** generalising $\yen_x$ to a covariant POVM $E$ on an arbitrary reference Hilbert
  space $\mathcal{H}_{\mathcal{R}}$, proving unitality and complete positivity, and exhibiting a
  concrete covariant POVM for which both injectivity and multiplicativity fail.
* `rightRegularRep`, `commute_frameRep_rightRegularRep`, `rightRegularRep_mem_invariantSubalgebra`,
  `mapL_one_rightRegularRep_mem_invariantSubalgebra`, `yen_one_covariant_rightRegular`,
  `untwistUnitary`, `untwistUnitary_conj_diagTensorRep`, `untwistUnitary_conj_yen_one`,
  `invariantTensorSelfEquiv`, `invariantTensorSelfEquiv_yen_one`,
  `invariantRightFactorStarAlgEquiv`, `invariantTensorFactorEquiv`,
  `invariantTensorFactorEquiv_yen_one`:
  **Remark 3** establishing the crossed-product covariance relation of $\yen_1$ with the right
  regular representation on $X = G$, the untwisting isomorphism
  $(B(\mathcal{H}_{\mathcal{S}}) \otimes B(L^2(G)))^G \simeq_{\star}
  (B(\mathcal{H}_{\mathcal{S}}) \otimes B(L^2(G)))^{1 \otimes G}$, and the tensor-product
  factorisation
  $(B(\mathcal{H}_{\mathcal{S}}) \otimes B(L^2(G)))^G \simeq_{\star}
  B(\mathcal{H}_{\mathcal{S}}) \otimes_{\mathbb{C}} B(L^2(G))^G$ sending $\yen_1(A)$ to
  $A \otimes \mathbb{I}$.

## Source correspondence

* `file.tex` (`arXiv:2302.05354v1`), Section 3.1:
  - Remark 2 (`file.tex`, lines 468–475): `yenPOVM`, `yenPOVM_one`, `yenPOVMCP`,
    `yenPOVM_completelyPositive`, `exists_covariantPOVM_not_injective_not_map_mul`.
  - Remark 3 (`file.tex`, lines 477–481): `rightRegularRep`, `yen_one_covariant_rightRegular`,
    `untwistUnitary`, `invariantTensorSelfEquiv`, `invariantTensorSelfEquiv_yen_one`,
    `invariantRightFactorStarAlgEquiv`, `invariantTensorFactorEquiv`,
    `invariantTensorFactorEquiv_yen_one`.
-/

public section

open scoped ComplexConjugate ComplexOrder CStarAlgebra InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2302_05354

/-! ### Remark 2: Generalisation to Covariant POVMs and Complete Positivity -/

section YenPOVM

variable {G H_S H_R X : Type*} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
  [Fintype X]
  [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [CompleteSpace H_S]
  [NormedAddCommGroup H_R] [InnerProductSpace ℂ H_R] [CompleteSpace H_R]

/-- Raw operator `yenPOVMOp U_S E x A ∈ B(H_S ⊗ H_R)` for an operator-valued map
`E : X → B(H_R)`. -/
noncomputable def yenPOVMOp (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (E : X → (H_R →L[ℂ] H_R)) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    HilbertTensor ℂ H_S H_R →L[ℂ] HilbertTensor ℂ H_S H_R :=
  ∑ q : G ⧸ MulAction.stabilizer G x,
    Quotient.liftOn' q
      (fun g => HilbertTensor.mapL (conjAction U_S g A.1) (E (g • x)))
      (fun g₁ g₂ hrel => by
        have hmem : g₁⁻¹ * g₂ ∈ MulAction.stabilizer G x := QuotientGroup.leftRel_apply.mp hrel
        have hsmul : g₁ • x = g₂ • x := by
          have h1 : (g₁⁻¹ * g₂) • x = x := hmem
          rw [mul_smul, inv_smul_eq_iff] at h1
          exact h1.symm
        rw [conjAction_eq_of_smul_eq U_S x A.2 hsmul, hsmul])

omit [CompleteSpace H_R] in
/-- Orbit-sum representation of `yenPOVMOp` along any section `s : X → G` with `s y • x = y`. -/
theorem yenPOVMOp_eq_sum_orbit (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (E : X → (H_R →L[ℂ] H_R)) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x))
    (s : X → G) (hs : ∀ y : X, s y • x = y) :
    yenPOVMOp U_S E x A =
      ∑ y : X, HilbertTensor.mapL (conjAction U_S (s y) A.1) (E y) := by
  unfold yenPOVMOp
  refine Fintype.sum_equiv (cosetEquiv G x) _ _ fun q => ?_
  induction q using Quotient.inductionOn' with
  | h g =>
    change HilbertTensor.mapL (conjAction U_S g A.1) (E (g • x)) =
      HilbertTensor.mapL (conjAction U_S (s (g • x)) A.1) (E (g • x))
    rw [conjAction_eq_of_smul_eq U_S x A.2 (hs (g • x)).symm]

/-- `G`-invariance of `yenPOVMOp U_S E x A` under the diagonal action `U_S ⊗ U_R`. -/
theorem yenPOVMOp_mem_invariantSubalgebra (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (U_R : G →* unitary (H_R →L[ℂ] H_R)) {E : X → (H_R →L[ℂ] H_R)}
    (hE : IsCovariantPOVM U_R E) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    yenPOVMOp U_S E x A ∈ invariantSubalgebra (diagTensorRepGen U_S U_R) ⊤ := by
  rw [mem_invariantSubalgebra_iff]
  intro k _
  let s : X → G := fun y => (MulAction.exists_smul_eq G x y).choose
  have hs : ∀ y : X, s y • x = y := fun y => (MulAction.exists_smul_eq G x y).choose_spec
  rw [yenPOVMOp_eq_sum_orbit U_S E x A s hs, map_sum]
  have hterm : ∀ y : X,
      conjAction (diagTensorRepGen U_S U_R) k
        (HilbertTensor.mapL (conjAction U_S (s y) A.1) (E y)) =
      HilbertTensor.mapL (conjAction U_S (s (k • y)) A.1) (E (k • y)) := by
    intro y
    rw [conjAction_diagTensorRepGen_mapL, hE.2 k y]
    congr 1
    have hsmul : (k * s y) • x = s (k • y) • x := by rw [mul_smul, hs y, hs (k • y)]
    rw [← conjAction_eq_of_smul_eq U_S x A.2 hsmul]
    change (conjAction U_S k) ((conjAction U_S (s y)) A.1) = (conjAction U_S (k * s y)) A.1
    rw [map_mul]
    rfl
  simp_rw [hterm]
  exact Equiv.sum_comp (MulAction.toPerm k)
    (fun y => HilbertTensor.mapL (conjAction U_S (s y) A.1) (E y))

/-- The generalised relativisation map
`yenPOVM : B(H_S)^{G_x} →ₗ[ℂ] (B(H_S) ⊗ B(H_R))^G` attached to a covariant POVM `E` on `X`. -/
noncomputable def yenPOVM (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (U_R : G →* unitary (H_R →L[ℂ] H_R)) {E : X → (H_R →L[ℂ] H_R)}
    (hE : IsCovariantPOVM U_R E) (x : X) :
    invariantSubalgebra U_S (MulAction.stabilizer G x) →ₗ[ℂ]
      invariantSubalgebra (diagTensorRepGen U_S U_R) ⊤ where
  toFun A := ⟨yenPOVMOp U_S E x A, yenPOVMOp_mem_invariantSubalgebra U_S U_R hE x A⟩
  map_add' A B := by
    apply Subtype.ext
    let s : X → G := fun y => (MulAction.exists_smul_eq G x y).choose
    have hs : ∀ y : X, s y • x = y := fun y => (MulAction.exists_smul_eq G x y).choose_spec
    change yenPOVMOp U_S E x (A + B) = yenPOVMOp U_S E x A + yenPOVMOp U_S E x B
    rw [yenPOVMOp_eq_sum_orbit U_S E x (A + B) s hs,
      yenPOVMOp_eq_sum_orbit U_S E x A s hs,
      yenPOVMOp_eq_sum_orbit U_S E x B s hs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hadd : (A + B).1 = A.1 + B.1 := rfl
    rw [hadd, map_add, HilbertTensor.mapL_add_left]
  map_smul' c A := by
    apply Subtype.ext
    let s : X → G := fun y => (MulAction.exists_smul_eq G x y).choose
    have hs : ∀ y : X, s y • x = y := fun y => (MulAction.exists_smul_eq G x y).choose_spec
    change yenPOVMOp U_S E x (c • A) = c • yenPOVMOp U_S E x A
    rw [yenPOVMOp_eq_sum_orbit U_S E x (c • A) s hs,
      yenPOVMOp_eq_sum_orbit U_S E x A s hs, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsmul : (c • A).1 = c • A.1 := rfl
    rw [hsmul, map_smul, HilbertTensor.mapL_smul_left]

@[simp]
theorem yenPOVM_coe (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (U_R : G →* unitary (H_R →L[ℂ] H_R)) {E : X → (H_R →L[ℂ] H_R)}
    (hE : IsCovariantPOVM U_R E) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    (yenPOVM U_S U_R hE x A).1 = yenPOVMOp U_S E x A := by
  unfold yenPOVM; rfl

/-- `yenPOVM` is unital (`yen^E_x(1) = 1`). -/
theorem yenPOVM_one (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (U_R : G →* unitary (H_R →L[ℂ] H_R)) {E : X → (H_R →L[ℂ] H_R)}
    (hE : IsCovariantPOVM U_R E) (x : X) :
    yenPOVM U_S U_R hE x 1 = 1 := by
  apply Subtype.ext
  let s : X → G := fun y => (MulAction.exists_smul_eq G x y).choose
  have hs : ∀ y : X, s y • x = y := fun y => (MulAction.exists_smul_eq G x y).choose_spec
  rw [yenPOVM_coe, yenPOVMOp_eq_sum_orbit U_S E x 1 s hs, OneMemClass.coe_one]
  have h1 : ∀ y : X,
      HilbertTensor.mapL (conjAction U_S (s y) (1 : H_S →L[ℂ] H_S)) (E y) =
      HilbertTensor.mapL 1 (E y) := fun y => by rw [map_one]
  simp_rw [h1]
  have hsum : (∑ y : X, HilbertTensor.mapL (1 : H_S →L[ℂ] H_S) (E y)) =
      HilbertTensor.mapL 1 (∑ y : X, E y) := by
    induction (Finset.univ : Finset X) using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, HilbertTensor.mapL_add_right, ih]
  rw [hsum, hE.1.sum_eq_one, HilbertTensor.mapL_one_one]; rfl

/-- When `E = canonicalProj` on `L²(X)`, `yenPOVM` agrees with `yen`. -/
theorem yenPOVM_canonicalProj [DecidableEq X] (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    yenPOVM U_S (frameRep (G := G) (X := X)) isCovariantPOVM_canonicalProj x A =
      yen U_S x A := by
  apply Subtype.ext
  let s : X → G := fun y => (MulAction.exists_smul_eq G x y).choose
  have hs : ∀ y : X, s y • x = y := fun y => (MulAction.exists_smul_eq G x y).choose_spec
  rw [yenPOVM_coe, yen_coe, yenPOVMOp_eq_sum_orbit U_S _ x A s hs,
    yenOp_eq_sum_orbit U_S x A s hs]

private lemma conjugate_star_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) (d : A) :
    0 ≤ star d * a * d := by
  have hsq : star (CFC.sqrt a) * CFC.sqrt a = a := by
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)).star_eq, CFC.sqrt_mul_sqrt_self a]
  calc
    0 ≤ star (CFC.sqrt a * d) * (CFC.sqrt a * d) := star_mul_self_nonneg _
    _ = star d * (star (CFC.sqrt a) * CFC.sqrt a) * d := by
          rw [star_mul]; simp only [mul_assoc]
    _ = star d * a * d := by rw [hsq]

/-- `yenPOVM` is completely positive (`CompletelyPositiveMap`). -/
noncomputable def yenPOVMCP (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (U_R : G →* unitary (H_R →L[ℂ] H_R)) {E : X → (H_R →L[ℂ] H_R)}
    (hE : IsCovariantPOVM U_R E) (x : X) :
    invariantSubalgebra U_S (MulAction.stabilizer G x) →CP
      invariantSubalgebra (diagTensorRepGen U_S U_R) ⊤ where
  toLinearMap := yenPOVM U_S U_R hE x
  map_cstarMatrix_nonneg' k M hM := by
    let H := MulAction.stabilizer G x
    let B := HilbertTensor ℂ H_S H_R →L[ℂ] HilbertTensor ℂ H_S H_R
    let S_inv := invariantSubalgebra (diagTensorRepGen U_S U_R) ⊤
    let κ : S_inv →⋆ₐ[ℂ] B :=
      { toFun := Subtype.val
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl
        map_star' := fun _ => rfl }
    let κ_mat : CStarMatrix (Fin k) (Fin k) S_inv →⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) B :=
      { toFun := fun P => CStarMatrix.ofMatrix (Matrix.of fun i j => κ (P i j))
        map_one' := by
          apply CStarMatrix.ext; intro i j
          change κ ((1 : Matrix (Fin k) (Fin k) S_inv) i j) = (1 : Matrix (Fin k) (Fin k) B) i j
          simp [Matrix.one_apply]
        map_mul' := fun P Q => by
          apply CStarMatrix.ext; intro i j
          simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.mul_apply,
            map_sum, map_mul]
        map_zero' := by
          apply CStarMatrix.ext; intro i j
          simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.zero_apply]
        map_add' := fun P Q => by
          apply CStarMatrix.ext; intro i j
          simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.add_apply]
        commutes' := fun c => by
          apply CStarMatrix.ext; intro i j
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.smul_apply,
            CStarMatrix.one_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply]
          by_cases hij : i = j <;> simp [hij, κ]
        map_star' := fun P => by
          apply CStarMatrix.ext; intro i j
          rw [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.star_apply,
            CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
          rfl }
    have hκ_inj : Function.Injective κ_mat := by
      intro P Q hPQ
      apply CStarMatrix.ext; intro i j
      exact Subtype.ext (congr_fun (congr_fun hPQ i) j)
    rw [← NonUnitalStarAlgHom.map_le_map_iff κ_mat hκ_inj, map_zero]
    let π : invariantSubalgebra U_S H →⋆ₐ[ℂ] B :=
      { toFun := fun a => HilbertTensor.mapL a.1 1
        map_one' := HilbertTensor.mapL_one_one
        map_mul' := fun a b => by
          change HilbertTensor.mapL (a.1 * b.1) ((1 : H_R →L[ℂ] H_R) * 1) =
            HilbertTensor.mapL a.1 1 * HilbertTensor.mapL b.1 1
          rw [← HilbertTensor.mapL_mul, mul_one]
        map_zero' := by simp
        map_add' := fun a b => HilbertTensor.mapL_add_left a.1 b.1 1
        commutes' := fun c => by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
          change HilbertTensor.mapL (c • (1 : H_S →L[ℂ] H_S)) 1 = c • (1 : B)
          rw [HilbertTensor.mapL_smul_left, HilbertTensor.mapL_one_one]
        map_star' := fun a => by
          change HilbertTensor.mapL (star a.1) 1 = star (HilbertTensor.mapL a.1 1)
          rw [HilbertTensor.star_mapL, star_one] }
    have hπM : 0 ≤ M.map π :=
      CompletelyPositiveMapClass.map_cstarMatrix_nonneg' π k M hM
    let s : X → G := fun y => (MulAction.exists_smul_eq G x y).choose
    have hs : ∀ y : X, s y • x = y := fun y => (MulAction.exists_smul_eq G x y).choose_spec
    let R : X → (H_R →L[ℂ] H_R) := fun y => CFC.sqrt (E y)
    have hR_sq : ∀ y : X, star (R y) * R y = E y := fun y => by
      rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (E y))).star_eq,
        CFC.sqrt_mul_sqrt_self (E y) (hE.1.nonneg y)]
    let V : X → B := fun y => HilbertTensor.mapL (star (U_S (s y)).1) (R y)
    let D : X → CStarMatrix (Fin k) (Fin k) B := fun y =>
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k => V y)
    have hdecomp : κ_mat (M.map (yenPOVM U_S U_R hE x)) =
        ∑ y : X, star (D y) * (M.map π) * D y := by
      apply CStarMatrix.ext; intro i j
      have hlhs : κ_mat (M.map (yenPOVM U_S U_R hE x)) i j =
          yenPOVMOp U_S E x (M i j) := by
        simp only [κ_mat, κ, CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.map_apply,
          StarAlgHom.coe_mk, yenPOVM_coe]
      rw [hlhs, yenPOVMOp_eq_sum_orbit U_S E x (M i j) s hs]
      have hentry : ∀ (s' : Finset X) (f : X → CStarMatrix (Fin k) (Fin k) B),
          (∑ y ∈ s', f y) i j = ∑ y ∈ s', f y i j := by
        intro s' f
        induction s' using Finset.cons_induction with
        | empty => rfl
        | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, CStarMatrix.add_apply, ih]
      rw [hentry]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hmul_entry : (star (D y) * (M.map π) * D y) i j =
          star (V y) * HilbertTensor.mapL (M i j).1 1 * V y := by
        change (∑ r : Fin k, (∑ q : Fin k, star (D y q i) * (M.map π) q r) * D y r j) = _
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single i]
          · have hDii : D y i i = V y := Matrix.diagonal_apply_eq _ i
            have hDjj : D y j j = V y := Matrix.diagonal_apply_eq _ j
            rw [hDii, hDjj]; rfl
          · intro q _ hqi
            have hDqi : D y q i = 0 := Matrix.diagonal_apply_ne _ hqi
            rw [hDqi, star_zero, zero_mul]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro r _ hrj
          have hDrj : D y r j = 0 := Matrix.diagonal_apply_ne _ hrj
          rw [hDrj, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hmul_entry]
      have hstarV : star (V y) = HilbertTensor.mapL (U_S (s y)).1 (star (R y)) := by
        dsimp only [V]
        rw [HilbertTensor.star_mapL, star_star]
      rw [hstarV, ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, mul_one, hR_sq y]
      rfl
    rw [hdecomp]
    exact Finset.sum_nonneg fun y _ => conjugate_star_nonneg hπM (D y)

/-- `yenPOVM` preserves matrix positivity at every matrix level `k`. -/
theorem yenPOVM_completelyPositive (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (U_R : G →* unitary (H_R →L[ℂ] H_R)) {E : X → (H_R →L[ℂ] H_R)}
    (hE : IsCovariantPOVM U_R E) (x : X) (k : ℕ)
    (M : CStarMatrix (Fin k) (Fin k) (invariantSubalgebra U_S (MulAction.stabilizer G x)))
    (hM : 0 ≤ M) :
    0 ≤ M.map (yenPOVM U_S U_R hE x) :=
  (yenPOVMCP U_S U_R hE x).map_cstarMatrix_nonneg' k M hM

end YenPOVM

local instance instIsPretransitivePermBool :
    MulAction.IsPretransitive (Equiv.Perm Bool) Bool :=
  ⟨fun x y => ⟨Equiv.swap x y, Equiv.swap_apply_left x y⟩⟩

/-- For an unsharp covariant POVM `E`:
1. With trivial system `H_S = ℂ` (`U_S = 1`) and `S_2 = Equiv.Perm Bool` acting on `Bool` via
   `E(b) = (1/2) • 1`, `yenPOVM` is **not multiplicative** (`yenPOVM(1 * 1)` would require `E` to
   be sharp on projections, and concretely on `H_S = l2Space Bool` with `P₀ * P₁ = 0` we have
   `yenPOVM(P₀ * P₁) = 0 ≠ (1/4) • 1 = yenPOVM(P₀) * yenPOVM(P₁)`);
2. On the same `S_2`-action on `Bool` with `H_S = l2Space Bool` (`U_S = frameRep`) and
   `E(b) = (1/2) • 1`, `yenPOVM` is **neither injective nor multiplicative**. -/
theorem exists_covariantPOVM_not_injective_not_map_mul :
    ∃ (E : Bool → (l2Space Bool →L[ℂ] l2Space Bool))
      (hE : IsCovariantPOVM (frameRep (G := Equiv.Perm Bool) (X := Bool)) E),
      let U : Equiv.Perm Bool →* unitary (l2Space Bool →L[ℂ] l2Space Bool) :=
        frameRep (G := Equiv.Perm Bool) (X := Bool)
      ¬ Function.Injective (yenPOVM U U hE false) ∧
      ∃ A B : invariantSubalgebra U (MulAction.stabilizer (Equiv.Perm Bool) false),
        yenPOVM U U hE false (A * B) ≠
          yenPOVM U U hE false A * yenPOVM U U hE false B := by
  let U : Equiv.Perm Bool →* unitary (l2Space Bool →L[ℂ] l2Space Bool) :=
    frameRep (G := Equiv.Perm Bool) (X := Bool)
  let E : Bool → (l2Space Bool →L[ℂ] l2Space Bool) := fun _ => maxMixedState Bool
  have hE : IsCovariantPOVM U E := by
    refine ⟨⟨fun _ => maxMixedState_nonneg Bool, ?_⟩, fun g _ => ?_⟩
    · ext v b
      simp [E, maxMixedState_def]
    · dsimp only [E]
      rw [maxMixedState_def, map_smul, map_one]
  have hstab : ∀ h ∈ MulAction.stabilizer (Equiv.Perm Bool) false,
      h = (1 : Equiv.Perm Bool) := by
    intro h hh
    have hf : h false = false := hh
    ext b
    cases b with
    | false => exact hf
    | true =>
      by_contra hnt
      have ht : h true = false := by
        cases htb : h true with
        | false => rfl
        | true => exact absurd htb hnt
      exact Bool.false_ne_true (h.injective (hf.trans ht.symm))
  let P₀ : invariantSubalgebra U (MulAction.stabilizer (Equiv.Perm Bool) false) :=
    ⟨canonicalProj false, fun h hh => by rw [hstab h hh, map_one]; rfl⟩
  let P₁ : invariantSubalgebra U (MulAction.stabilizer (Equiv.Perm Bool) false) :=
    ⟨canonicalProj true, fun h hh => by rw [hstab h hh, map_one]; rfl⟩
  let sec : Bool → Equiv.Perm Bool := fun b => if b then Equiv.swap false true else 1
  have hsec : ∀ b : Bool, sec b • false = b := by
    intro b; cases b <;> rfl
  have hsec_false : sec false = 1 := rfl
  have hyenP₀ : yenPOVMOp U E false P₀ = ((2 : ℝ)⁻¹ : ℂ) • 1 := by
    rw [yenPOVMOp_eq_sum_orbit U E false P₀ sec hsec, Fintype.sum_bool]
    have htrue : conjAction U (sec true) P₀.1 = canonicalProj true := by
      dsimp only [U, sec, P₀]
      rw [conjAction_apply_comp, covariant_canonicalProj]
      rfl
    have hfalse : conjAction U (sec false) P₀.1 = canonicalProj false := by
      rw [hsec_false, map_one]
      rfl
    rw [htrue, hfalse, ← HilbertTensor.mapL_add_left]
    have hsumP : canonicalProj true + canonicalProj false =
        (1 : l2Space Bool →L[ℂ] l2Space Bool) := by
      simpa [Fintype.sum_bool] using (sum_canonicalProj Bool)
    dsimp only [E]
    rw [hsumP, maxMixedState_def, Fintype.card_bool, Nat.cast_ofNat,
      HilbertTensor.mapL_smul_right, HilbertTensor.mapL_one_one]
  have hyenP₁ : yenPOVMOp U E false P₁ = ((2 : ℝ)⁻¹ : ℂ) • 1 := by
    rw [yenPOVMOp_eq_sum_orbit U E false P₁ sec hsec, Fintype.sum_bool]
    have htrue : conjAction U (sec true) P₁.1 = canonicalProj false := by
      dsimp only [U, sec, P₁]
      rw [conjAction_apply_comp, covariant_canonicalProj]
      rfl
    have hfalse : conjAction U (sec false) P₁.1 = canonicalProj true := by
      rw [hsec_false, map_one]
      rfl
    rw [htrue, hfalse, add_comm (HilbertTensor.mapL _ _), ← HilbertTensor.mapL_add_left]
    have hsumP : canonicalProj true + canonicalProj false =
        (1 : l2Space Bool →L[ℂ] l2Space Bool) := by
      simpa [Fintype.sum_bool] using (sum_canonicalProj Bool)
    dsimp only [E]
    rw [hsumP, maxMixedState_def, Fintype.card_bool, Nat.cast_ofNat,
      HilbertTensor.mapL_smul_right, HilbertTensor.mapL_one_one]
  have hyen0 : yenPOVMOp U E false 0 = 0 := by
    rw [yenPOVMOp_eq_sum_orbit U E false 0 sec hsec, Fintype.sum_bool]
    change HilbertTensor.mapL (conjAction U (sec true) 0) (E true) +
      HilbertTensor.mapL (conjAction U (sec false) 0) (E false) = 0
    rw [map_zero, map_zero, HilbertTensor.mapL_zero_left, add_zero]
  have hmul0 : P₀ * P₁ = 0 :=
    Subtype.ext (canonicalProj_mul_of_ne Bool.false_ne_true)
  refine ⟨E, hE, ?_, P₀, P₁, ?_⟩
  · intro hinj
    have heq : yenPOVM U U hE false P₀ = yenPOVM U U hE false P₁ :=
      Subtype.ext (hyenP₀.trans hyenP₁.symm)
    have hPeq : P₀ = P₁ := hinj heq
    have hval := DFunLike.congr_fun (congr_arg Subtype.val hPeq) (basisVec false)
    change canonicalProj false (basisVec false) = canonicalProj true (basisVec false) at hval
    have h1 : canonicalProj false (basisVec false) = basisVec false := by
      rw [canonicalProj_def, pureProj_apply_self]
    have h2 : canonicalProj true (basisVec false) = 0 := by
      rw [canonicalProj_apply, basisVec_apply]
      simp
    rw [h1, h2] at hval
    exact basisVec_ne_zero false hval
  · intro hmul
    have hval1 : (yenPOVM U U hE false (P₀ * P₁)).1 = 0 := by
      rw [hmul0, yenPOVM_coe]
      exact hyen0
    have hval2 : (yenPOVM U U hE false P₀ * yenPOVM U U hE false P₁).1 =
        ((2 : ℝ)⁻¹ : ℂ) • (((2 : ℝ)⁻¹ : ℂ) •
          (1 : HilbertTensor ℂ (l2Space Bool) (l2Space Bool) →L[ℂ]
            HilbertTensor ℂ (l2Space Bool) (l2Space Bool))) := by
      change (yenPOVM U U hE false P₀).1 * (yenPOVM U U hE false P₁).1 = _
      rw [yenPOVM_coe, yenPOVM_coe, hyenP₀, hyenP₁, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, mul_one]
    have h0eq : (0 : HilbertTensor ℂ (l2Space Bool) (l2Space Bool) →L[ℂ]
        HilbertTensor ℂ (l2Space Bool) (l2Space Bool)) =
        ((2 : ℝ)⁻¹ : ℂ) • (((2 : ℝ)⁻¹ : ℂ) • 1) := by
      rw [← hval1, hmul, hval2]
    have hn := congrArg Norm.norm h0eq
    rw [norm_zero, norm_smul, norm_smul, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hn
    have hnz : ‖(1 : HilbertTensor ℂ (l2Space Bool) (l2Space Bool) →L[ℂ]
        HilbertTensor ℂ (l2Space Bool) (l2Space Bool))‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      intro h10
      have heval := DFunLike.congr_fun h10 (HilbertTensor.tmul ℂ (basisVec false) (basisVec false))
      change HilbertTensor.tmul ℂ (basisVec false) (basisVec false) = 0 at heval
      have htnz : ‖HilbertTensor.tmul ℂ (basisVec false) (basisVec false)‖ = 1 := by
        rw [HilbertTensor.norm_tmul, norm_basisVec, mul_one]
      rw [heval, norm_zero] at htnz
      exact zero_ne_one htnz
    have hmul_zero : (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * ‖(1 :
        HilbertTensor ℂ (l2Space Bool) (l2Space Bool) →L[ℂ]
          HilbertTensor ℂ (l2Space Bool) (l2Space Bool))‖) = 0 := hn.symm
    rcases mul_eq_zero.mp hmul_zero with h2 | hrest
    · norm_num at h2
    · rcases mul_eq_zero.mp hrest with h2 | h10
      · norm_num at h2
      · exact hnz h10

/-! ### Remark 3: Crossed-Product Covariance and Untwisting Isomorphism for `X = G` -/

section Remark3GroupCase

variable {G H_S : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [CompleteSpace H_S]

private lemma sum_mapL_canonicalProj' {K Y : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [Fintype Y] [DecidableEq Y] (A : K →L[ℂ] K) :
    (∑ y : Y, HilbertTensor.mapL A (canonicalProj y)) =
      HilbertTensor.mapL A (1 : l2Space Y →L[ℂ] l2Space Y) := by
  have hsum : (∑ y : Y, HilbertTensor.mapL A (canonicalProj y)) =
      HilbertTensor.mapL A (∑ y : Y, canonicalProj y) := by
    induction (Finset.univ : Finset Y) using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, HilbertTensor.mapL_add_right, ih]
  rw [hsum, sum_canonicalProj]

/-- The right regular unitary representation `ρ_R : G →* U(B(L²(G)))` defined by
`(ρ_R(g) f)(k) = f(k * g)`. -/
noncomputable def rightRegularRep : G →* unitary (l2Space G →L[ℂ] l2Space G) where
  toFun g := Unitary.linearIsometryEquiv.symm
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulRight g).symm)
  map_one' := by ext f k; simp
  map_mul' g h := by ext f k; simp [mul_assoc]

@[simp]
theorem rightRegularRep_apply (g : G) (f : l2Space G) (k : G) :
    (rightRegularRep g).1 f k = f (k * g) := by
  unfold rightRegularRep; rfl

@[simp]
theorem rightRegularRep_basisVec [DecidableEq G] (g k : G) :
    (rightRegularRep g).1 (basisVec k) = basisVec (k * g⁻¹) := by
  ext m
  simp only [rightRegularRep_apply, basisVec_apply]
  by_cases hm : m = k * g⁻¹
  · subst hm; simp
  · have hm' : m * g ≠ k := fun h => hm (eq_mul_inv_iff_mul_eq.mpr h)
    simp [hm, hm']

/-- The right regular representation commutes with the left regular representation `frameRep`. -/
theorem commute_frameRep_rightRegularRep (h g : G) :
    Commute (frameRep (G := G) (X := G) h).1 (rightRegularRep g).1 := by
  ext f k
  simp [mul_assoc]

/-- `1 ⊗ ρ_R(g)` is `G`-invariant under the diagonal left regular action `U_S ⊗ U_R`. -/
theorem mapL_one_rightRegularRep_mem_invariantSubalgebra
    (U_S : G →* unitary (H_S →L[ℂ] H_S)) (g : G) :
    HilbertTensor.mapL (1 : H_S →L[ℂ] H_S) (rightRegularRep g).1 ∈
      invariantSubalgebra (diagTensorRep (X := G) U_S) ⊤ := by
  rw [mem_invariantSubalgebra_iff]
  intro h _
  rw [conjAction_diagTensorRepGen_mapL, map_one]
  congr 1
  rw [conjAction_apply, (commute_frameRep_rightRegularRep h g).eq, mul_assoc,
    ← Unitary.coe_star, Unitary.coe_mul_star_self, mul_one]

/-- Crossed-product covariance relation
`(1 ⊗ ρ_R(g)) yen_1(A) (1 ⊗ ρ_R(g))* = yen_1(U_S(g) A U_S(g)*)` on `X = G`. -/
theorem yen_one_covariant_rightRegular [DecidableEq G]
    (U_S : G →* unitary (H_S →L[ℂ] H_S)) (g : G) (A : H_S →L[ℂ] H_S) :
    HilbertTensor.mapL (1 : H_S →L[ℂ] H_S) (rightRegularRep g).1 *
      yenOp U_S (1 : G) ⟨A, fun h hh => by
        have hh1 : h = 1 := by simpa using MulAction.mem_stabilizer_iff.mp hh
        rw [hh1, map_one]; rfl⟩ *
      star (HilbertTensor.mapL (1 : H_S →L[ℂ] H_S) (rightRegularRep g).1) =
    yenOp U_S (1 : G) ⟨conjAction U_S g A, fun h hh => by
      have hh1 : h = 1 := by simpa using MulAction.mem_stabilizer_iff.mp hh
      rw [hh1, map_one]; rfl⟩ := by
  let A₀ : invariantSubalgebra U_S (MulAction.stabilizer G (1 : G)) :=
    ⟨A, fun h hh => by
      have hh1 : h = 1 := by simpa using MulAction.mem_stabilizer_iff.mp hh
      rw [hh1, map_one]; rfl⟩
  let Ag₀ : invariantSubalgebra U_S (MulAction.stabilizer G (1 : G)) :=
    ⟨conjAction U_S g A, fun h hh => by
      have hh1 : h = 1 := by simpa using MulAction.mem_stabilizer_iff.mp hh
      rw [hh1, map_one]; rfl⟩
  have hs : ∀ k : G, k • (1 : G) = k := fun k => mul_one k
  rw [yenOp_eq_sum_orbit U_S (1 : G) A₀ (fun k => k) hs,
    yenOp_eq_sum_orbit U_S (1 : G) Ag₀ (fun k => k) hs,
    HilbertTensor.star_mapL, star_one, Finset.mul_sum]
  simp_rw [Finset.sum_mul, ← HilbertTensor.mapL_mul, one_mul, mul_one]
  refine (Equiv.sum_comp (Equiv.mulRight g) _).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  have hproj : (rightRegularRep g).1 * canonicalProj (k * g) * star (rightRegularRep g).1 =
      canonicalProj k := by
    have h1 := conj_pureProj (rightRegularRep g) (basisVec (k * g))
    simp only [← ContinuousLinearMap.mul_def, ← mul_assoc] at h1
    rw [canonicalProj_def, h1, rightRegularRep_basisVec, mul_inv_cancel_right, canonicalProj_def]
  change HilbertTensor.mapL (conjAction U_S (k * g) A₀.1)
      ((rightRegularRep g).1 * canonicalProj (k * g) * star (rightRegularRep g).1) =
    HilbertTensor.mapL (conjAction U_S k Ag₀.1) (canonicalProj k)
  rw [hproj]
  congr 1
  change (conjAction U_S (k * g)) A = (conjAction U_S k) ((conjAction U_S g) A)
  rw [map_mul]
  rfl

/-- The untwisting unitary `W : H_S ⊗ L²(G) ≃ₗᵢ[ℂ] H_S ⊗ L²(G)` sending
`φ ⊗ δ_k ↦ U_S(k)* φ ⊗ δ_k`. -/
noncomputable def untwistUnitary [DecidableEq G] (U_S : G →* unitary (H_S →L[ℂ] H_S)) :
    unitary (HilbertTensor ℂ H_S (l2Space G) →L[ℂ] HilbertTensor ℂ H_S (l2Space G)) :=
  ⟨∑ k : G, HilbertTensor.mapL (star (U_S k).1) (canonicalProj k),
    Unitary.mem_iff.mpr
      ⟨by
        rw [star_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hdiag : ∀ k : G,
            (∑ m : G, star (HilbertTensor.mapL (star (U_S k).1) (canonicalProj k)) *
              HilbertTensor.mapL (star (U_S m).1) (canonicalProj m)) =
            HilbertTensor.mapL 1 (canonicalProj k) := by
          intro k
          have hproj_sa : star (canonicalProj k) = canonicalProj k :=
            (isSelfAdjoint_pureProj (basisVec k)).star_eq
          rw [Finset.sum_eq_single k]
          · rw [HilbertTensor.star_mapL, star_star, hproj_sa, ← HilbertTensor.mapL_mul,
              ← Unitary.coe_star, Unitary.coe_mul_star_self, canonicalProj_idem]
          · intro m _ hmk
            rw [HilbertTensor.star_mapL, hproj_sa, ← HilbertTensor.mapL_mul,
              canonicalProj_mul_of_ne (Ne.symm hmk), HilbertTensor.mapL_zero_right]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        simp_rw [hdiag]
        rw [sum_mapL_canonicalProj', HilbertTensor.mapL_one_one],
       by
        rw [star_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hdiag : ∀ k : G,
            (∑ m : G, HilbertTensor.mapL (star (U_S k).1) (canonicalProj k) *
              star (HilbertTensor.mapL (star (U_S m).1) (canonicalProj m))) =
            HilbertTensor.mapL 1 (canonicalProj k) := by
          intro k
          rw [Finset.sum_eq_single k]
          · have hproj_sa : star (canonicalProj k) = canonicalProj k :=
              (isSelfAdjoint_pureProj (basisVec k)).star_eq
            have hu : star (U_S k).1 * (U_S k).1 = 1 :=
              congrArg Subtype.val (Unitary.star_mul_self (U_S k))
            rw [HilbertTensor.star_mapL, star_star, hproj_sa, ← HilbertTensor.mapL_mul,
              hu, canonicalProj_idem]
          · intro m _ hkm
            have hproj_sa : star (canonicalProj m) = canonicalProj m :=
              (isSelfAdjoint_pureProj (basisVec m)).star_eq
            rw [HilbertTensor.star_mapL, hproj_sa, ← HilbertTensor.mapL_mul,
              canonicalProj_mul_of_ne (Ne.symm hkm), HilbertTensor.mapL_zero_right]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        simp_rw [hdiag]
        rw [sum_mapL_canonicalProj', HilbertTensor.mapL_one_one]⟩⟩

/-- Conjugation by `untwistUnitary` intertwines `U_S(h) ⊗ U_R(h)` with `1 ⊗ U_R(h)`. -/
theorem untwistUnitary_conj_diagTensorRep [DecidableEq G]
    (U_S : G →* unitary (H_S →L[ℂ] H_S)) (h : G) :
    (untwistUnitary U_S).1 * (diagTensorRep (X := G) U_S h).1 * star (untwistUnitary U_S).1 =
      HilbertTensor.mapL (1 : H_S →L[ℂ] H_S) (frameRep (G := G) (X := G) h).1 := by
  have huntwist : (untwistUnitary U_S).1 =
      ∑ k : G, HilbertTensor.mapL (star (U_S k).1) (canonicalProj k) := by
    unfold untwistUnitary; rfl
  rw [huntwist, diagTensorRepGen_apply, star_sum, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ k : G,
      (∑ m : G,
        HilbertTensor.mapL (star (U_S k).1) (canonicalProj k) *
          HilbertTensor.mapL (U_S h).1 (frameRep h).1 *
          star (HilbertTensor.mapL (star (U_S m).1) (canonicalProj m))) =
      HilbertTensor.mapL 1 ((frameRep h).1 * canonicalProj (h⁻¹ * k)) := by
    intro k
    have hfk : canonicalProj k * (frameRep h).1 = (frameRep h).1 * canonicalProj (h⁻¹ * k) := by
      have hcov := covariant_canonicalProj (G := G) h (h⁻¹ * k)
      have hsmul : h • (h⁻¹ * k) = k := mul_inv_cancel_left h k
      rw [hsmul] at hcov
      simp only [← ContinuousLinearMap.mul_def] at hcov
      have hu : star (frameRep (G := G) (X := G) h).1 * (frameRep h).1 = 1 :=
        congrArg Subtype.val (Unitary.star_mul_self (frameRep (G := G) (X := G) h))
      calc
        canonicalProj k * (frameRep h).1
            = ((frameRep h).1 * (canonicalProj (h⁻¹ * k) * star (frameRep h).1)) *
                (frameRep h).1 := by rw [hcov]
        _ = (frameRep h).1 * canonicalProj (h⁻¹ * k) *
              (star (frameRep h).1 * (frameRep h).1) := by simp only [mul_assoc]
        _ = (frameRep h).1 * canonicalProj (h⁻¹ * k) := by rw [hu, mul_one]
    rw [Finset.sum_eq_single (h⁻¹ * k)]
    · have hproj_sa : star (canonicalProj (h⁻¹ * k)) = canonicalProj (h⁻¹ * k) :=
        (isSelfAdjoint_pureProj (basisVec (h⁻¹ * k))).star_eq
      rw [HilbertTensor.star_mapL, star_star, hproj_sa, ← HilbertTensor.mapL_mul,
        ← HilbertTensor.mapL_mul, hfk, mul_assoc ((frameRep h).1), canonicalProj_idem]
      congr 1
      have h2 : star (U_S k).1 * (U_S k).1 = 1 :=
        congrArg Subtype.val (Unitary.star_mul_self (U_S k))
      rw [mul_assoc (star (U_S k).1), ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel_left, h2]
    · intro m _ hm
      have hproj_sa : star (canonicalProj m) = canonicalProj m :=
        (isSelfAdjoint_pureProj (basisVec m)).star_eq
      rw [HilbertTensor.star_mapL, hproj_sa, ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul,
        hfk, mul_assoc ((frameRep h).1), canonicalProj_mul_of_ne (Ne.symm hm), mul_zero,
        HilbertTensor.mapL_zero_right]
    · intro hk; exact absurd (Finset.mem_univ (h⁻¹ * k)) hk
  simp_rw [hterm]
  have hsum : (∑ k : G,
      HilbertTensor.mapL (1 : H_S →L[ℂ] H_S) ((frameRep h).1 * canonicalProj (h⁻¹ * k))) =
      HilbertTensor.mapL 1 ((frameRep h).1 * ∑ k : G, canonicalProj (h⁻¹ * k)) := by
    induction (Finset.univ : Finset G) using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ih, ← HilbertTensor.mapL_add_right, mul_add]
  have hsum_proj : (∑ k : G, canonicalProj (h⁻¹ * k)) = ∑ k : G, canonicalProj k :=
    Equiv.sum_comp (Equiv.mulLeft h⁻¹) canonicalProj
  rw [hsum, hsum_proj, sum_canonicalProj, mul_one]

/-- Conjugation by `untwistUnitary` sends `yen_1(A)` to `A ⊗ 1`. -/
theorem untwistUnitary_conj_yen_one [DecidableEq G]
    (U_S : G →* unitary (H_S →L[ℂ] H_S)) (A : H_S →L[ℂ] H_S) :
    (untwistUnitary U_S).1 *
      yenOp U_S (1 : G) ⟨A, fun h hh => by
        have hh1 : h = 1 := by simpa using MulAction.mem_stabilizer_iff.mp hh
        rw [hh1, map_one]; rfl⟩ *
      star (untwistUnitary U_S).1 =
    HilbertTensor.mapL A (1 : l2Space G →L[ℂ] l2Space G) := by
  let A₀ : invariantSubalgebra U_S (MulAction.stabilizer G (1 : G)) :=
    ⟨A, fun h hh => by
      have hh1 : h = 1 := by simpa using MulAction.mem_stabilizer_iff.mp hh
      rw [hh1, map_one]; rfl⟩
  have huntwist : (untwistUnitary U_S).1 =
      ∑ k : G, HilbertTensor.mapL (star (U_S k).1) (canonicalProj k) := by
    unfold untwistUnitary; rfl
  have hs : ∀ k : G, k • (1 : G) = k := fun k => mul_one k
  rw [huntwist, yenOp_eq_sum_orbit U_S (1 : G) A₀ (fun k => k) hs, star_sum, Finset.sum_mul]
  have h1 : ∀ k : G,
      (HilbertTensor.mapL (star (U_S k).1) (canonicalProj k) *
        ∑ m : G, HilbertTensor.mapL (conjAction U_S m A₀.1) (canonicalProj m)) =
      HilbertTensor.mapL (A * star (U_S k).1) (canonicalProj k) := by
    intro k
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · have h2 : star (U_S k).1 * (U_S k).1 = 1 :=
        congrArg Subtype.val (Unitary.star_mul_self (U_S k))
      have hA₀ : A₀.1 = A := rfl
      rw [← HilbertTensor.mapL_mul, canonicalProj_idem, hA₀, conjAction_apply,
        ← mul_assoc, ← mul_assoc, h2, one_mul]
    · intro m _ hmk
      rw [← HilbertTensor.mapL_mul, canonicalProj_mul_of_ne (Ne.symm hmk),
        HilbertTensor.mapL_zero_right]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  refine (congrArg (· * ∑ n : G, star (HilbertTensor.mapL (star (U_S n).1) (canonicalProj n)))
    (Finset.sum_congr rfl fun k _ => h1 k)).trans ?_
  rw [Finset.sum_mul]
  have h2 : ∀ k : G,
      (HilbertTensor.mapL (A * star (U_S k).1) (canonicalProj k) *
        ∑ n : G, star (HilbertTensor.mapL (star (U_S n).1) (canonicalProj n))) =
      HilbertTensor.mapL A (canonicalProj k) := by
    intro k
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · have hproj_sa : star (canonicalProj k) = canonicalProj k :=
        (isSelfAdjoint_pureProj (basisVec k)).star_eq
      have hu : star (U_S k).1 * (U_S k).1 = 1 :=
        congrArg Subtype.val (Unitary.star_mul_self (U_S k))
      rw [HilbertTensor.star_mapL, star_star, hproj_sa, ← HilbertTensor.mapL_mul,
        canonicalProj_idem, mul_assoc, hu, mul_one]
    · intro n _ hnk
      have hproj_sa : star (canonicalProj n) = canonicalProj n :=
        (isSelfAdjoint_pureProj (basisVec n)).star_eq
      rw [HilbertTensor.star_mapL, hproj_sa, ← HilbertTensor.mapL_mul,
        canonicalProj_mul_of_ne (Ne.symm hnk), HilbertTensor.mapL_zero_right]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  exact (Finset.sum_congr rfl fun k _ => h2 k).trans (sum_mapL_canonicalProj' A)

/-- Unital `⋆`-algebra isomorphism
`(B(H_S) ⊗ B(L²(G)))^G ≃⋆ₐ[ℂ] (B(H_S) ⊗ B(L²(G)))^{1 ⊗ G}` via conjugation by `untwistUnitary`,
intertwining `yen_1(A)` with `A ⊗ 1`. -/
noncomputable def invariantTensorSelfEquiv [DecidableEq G]
    (U_S : G →* unitary (H_S →L[ℂ] H_S)) :
    invariantSubalgebra (diagTensorRep (X := G) U_S) ⊤ ≃⋆ₐ[ℂ]
      invariantSubalgebra (diagTensorRepGen (1 : G →* unitary (H_S →L[ℂ] H_S))
        (frameRep (G := G) (X := G))) ⊤ :=
  conjUnitaryEquivInvariant _ _ ⊤ ⊤ (untwistUnitary U_S)
    (fun h _ => ⟨h, trivial, by
      simpa [diagTensorRepGen_apply] using untwistUnitary_conj_diagTensorRep U_S h⟩)
    (fun h _ => ⟨h, trivial, by
      simpa [diagTensorRepGen_apply] using untwistUnitary_conj_diagTensorRep U_S h⟩)

/-- Under `invariantTensorSelfEquiv`, `yen_1(A)` maps to `A ⊗ 1`. -/
theorem invariantTensorSelfEquiv_yen_one [DecidableEq G]
    (U_S : G →* unitary (H_S →L[ℂ] H_S)) (A : H_S →L[ℂ] H_S) :
    (invariantTensorSelfEquiv U_S
      ⟨yenOp U_S (1 : G) ⟨A, fun h hh => by
        have hh1 : h = 1 := by simpa using MulAction.mem_stabilizer_iff.mp hh
        rw [hh1, map_one]; rfl⟩,
       yenOp_mem_invariantSubalgebra U_S (1 : G) _⟩).1 =
      HilbertTensor.mapL A (1 : l2Space G →L[ℂ] l2Space G) := by
  rw [invariantTensorSelfEquiv, conjUnitaryEquivInvariant_apply]
  exact untwistUnitary_conj_yen_one U_S A

private noncomputable def starAlgHomOfBilin {A₁ A₂ A₃ : Type*}
    [Ring A₁] [Algebra ℂ A₁] [StarRing A₁] [StarModule ℂ A₁]
    [Ring A₂] [Algebra ℂ A₂] [StarRing A₂] [StarModule ℂ A₂]
    [Ring A₃] [Algebra ℂ A₃] [StarRing A₃]
    (mBilin : A₁ →ₗ[ℂ] A₂ →ₗ[ℂ] A₃)
    (hone : mBilin 1 1 = 1)
    (hmul : ∀ a₁ a₂ b₁ b₂, mBilin (a₁ * a₂) (b₁ * b₂) = mBilin a₁ b₁ * mBilin a₂ b₂)
    (hstar : ∀ a b, mBilin (star a) (star b) = star (mBilin a b)) :
    A₁ ⊗[ℂ] A₂ →⋆ₐ[ℂ] A₃ where
  toFun := TensorProduct.lift mBilin
  map_one' := by
    rw [Algebra.TensorProduct.one_def, TensorProduct.lift.tmul, hone]
  map_mul' u v := by
    induction u using TensorProduct.inductionOn with
    | tmul a₁ b₁ =>
      induction v using TensorProduct.inductionOn with
      | tmul a₂ b₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.lift.tmul,
          TensorProduct.lift.tmul, TensorProduct.lift.tmul, hmul]
      | add v₁ v₂ ih₁ ih₂ =>
        rw [mul_add, map_add, map_add, mul_add, ih₁, ih₂]
    | add u₁ u₂ ih₁ ih₂ =>
      rw [add_mul, map_add, map_add, add_mul, ih₁, ih₂]
  map_zero' := map_zero (TensorProduct.lift mBilin)
  map_add' := map_add (TensorProduct.lift mBilin)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      map_smul, Algebra.TensorProduct.one_def, TensorProduct.lift.tmul, hone]
  map_star' u := by
    induction u using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.star_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul, hstar]
    | add u₁ u₂ ih₁ ih₂ =>
      rw [star_add, map_add, map_add, star_add, ih₁, ih₂]

/-- Each right regular unitary `ρ_R(g)` lies in the left-regular invariant subalgebra
`B(L²(G))^G`. -/
theorem rightRegularRep_mem_invariantSubalgebra (g : G) :
    (rightRegularRep g).1 ∈ invariantSubalgebra (frameRep (G := G) (X := G)) ⊤ := by
  rw [mem_invariantSubalgebra_iff_commute]
  intro h _
  exact commute_frameRep_rightRegularRep h g

private lemma mapL_mem_invariant_one_frameRep (A : H_S →L[ℂ] H_S)
    (B : invariantSubalgebra (frameRep (G := G) (X := G)) ⊤) :
    HilbertTensor.mapL A B.1 ∈
      invariantSubalgebra (diagTensorRepGen (1 : G →* unitary (H_S →L[ℂ] H_S))
        (frameRep (G := G) (X := G))) ⊤ := by
  rw [mem_invariantSubalgebra_iff]
  intro h _
  rw [conjAction_diagTensorRepGen_mapL, B.2 h trivial]
  have h1 : conjAction (1 : G →* unitary (H_S →L[ℂ] H_S)) h A = A := by
    rw [conjAction_apply, MonoidHom.one_apply, Submonoid.coe_one, star_one, one_mul, mul_one]
  rw [h1]

private noncomputable def invariantRightFactorBilin :
    (H_S →L[ℂ] H_S) →ₗ[ℂ]
      invariantSubalgebra (frameRep (G := G) (X := G)) ⊤ →ₗ[ℂ]
      invariantSubalgebra (diagTensorRepGen (1 : G →* unitary (H_S →L[ℂ] H_S))
        (frameRep (G := G) (X := G))) ⊤ where
  toFun A :=
    { toFun := fun B => ⟨HilbertTensor.mapL A B.1, mapL_mem_invariant_one_frameRep A B⟩
      map_add' := fun B₁ B₂ => Subtype.ext (HilbertTensor.mapL_add_right A B₁.1 B₂.1)
      map_smul' := fun c B => Subtype.ext (HilbertTensor.mapL_smul_right c A B.1) }
  map_add' A₁ A₂ := by
    ext B : 1
    exact Subtype.ext (HilbertTensor.mapL_add_left A₁ A₂ B.1)
  map_smul' c A := by
    ext B : 1
    exact Subtype.ext (HilbertTensor.mapL_smul_left c A B.1)

private noncomputable def invariantRightFactorStarAlgHom :
    (H_S →L[ℂ] H_S) ⊗[ℂ] invariantSubalgebra (frameRep (G := G) (X := G)) ⊤ →⋆ₐ[ℂ]
      invariantSubalgebra (diagTensorRepGen (1 : G →* unitary (H_S →L[ℂ] H_S))
        (frameRep (G := G) (X := G))) ⊤ :=
  starAlgHomOfBilin invariantRightFactorBilin
    (Subtype.ext HilbertTensor.mapL_one_one)
    (fun A₁ A₂ B₁ B₂ => Subtype.ext (HilbertTensor.mapL_mul A₁ A₂ B₁.1 B₂.1))
    (fun A B => Subtype.ext (HilbertTensor.star_mapL A B.1).symm)

private lemma invariantRightFactorStarAlgHom_tmul_val (A : H_S →L[ℂ] H_S)
    (B : invariantSubalgebra (frameRep (G := G) (X := G)) ⊤) :
    (invariantRightFactorStarAlgHom (A ⊗ₜ[ℂ] B)).1 = HilbertTensor.mapL A B.1 := by
  unfold invariantRightFactorStarAlgHom starAlgHomOfBilin invariantRightFactorBilin
  rfl

private lemma rightRegularRep_eq_sum_ketBra [DecidableEq G] (k : G) :
    (rightRegularRep k).1 = ∑ y : G, ketBra (basisVec y) (basisVec (y * k)) := by
  refine ContinuousLinearMap.ext fun w => PiLp.ext fun z => ?_
  simp only [sum_apply, ketBra_apply, inner_basisVec_left, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, basisVec_apply, smul_eq_mul, rightRegularRep_apply]
  rw [Finset.sum_eq_single z]
  · simp
  · intro y _ hyz
    simp [hyz.symm]
  · intro hz; exact absurd (Finset.mem_univ z) hz

private lemma inner_unitary_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (u : unitary (K →L[ℂ] K)) (v₁ v₂ : K) :
    ⟪u.1 v₁, u.1 v₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ := by
  have hu : star u.1 ∘L u.1 = 1 := congrArg Subtype.val (Unitary.star_mul_self u)
  rw [ContinuousLinearMap.star_eq_adjoint] at hu
  calc
    ⟪u.1 v₁, u.1 v₂⟫_ℂ = ⟪v₁, u.1.adjoint (u.1 v₂)⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right u.1 v₁ (u.1 v₂)).symm
    _ = ⟪v₁, (u.1.adjoint ∘L u.1) v₂⟫_ℂ := rfl
    _ = ⟪v₁, v₂⟫_ℂ := by rw [hu, one_apply_eq_self]

private lemma eq_sum_rightRegularRep_of_mem_invariantSubalgebra [DecidableEq G]
    (B : invariantSubalgebra (frameRep (G := G) (X := G)) ⊤) :
    B.1 = ∑ k : G, ⟪basisVec (1 : G), B.1 (basisVec k)⟫_ℂ • (rightRegularRep k).1 := by
  refine ContinuousLinearMap.ext fun w => PiLp.ext fun y => ?_
  simp only [sum_apply, smul_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, rightRegularRep_apply]
  have hreind : (∑ k : G, ⟪basisVec (1 : G), B.1 (basisVec k)⟫_ℂ * w (y * k)) =
      ∑ z : G, ⟪basisVec (1 : G), B.1 (basisVec (y⁻¹ * z))⟫_ℂ * w z := by
    have h1 : (∑ k : G, ⟪basisVec (1 : G), B.1 (basisVec k)⟫_ℂ * w (y * k)) =
        ∑ k : G, ⟪basisVec (1 : G), B.1 (basisVec (y⁻¹ * (y * k)))⟫_ℂ * w (y * k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inv_mul_cancel_left]
    rw [h1]
    exact Equiv.sum_comp (Equiv.mulLeft y)
      (fun z => ⟪basisVec (1 : G), B.1 (basisVec (y⁻¹ * z))⟫_ℂ * w z)
  rw [hreind]
  have hmat : ∀ z : G,
      ⟪basisVec (1 : G), B.1 (basisVec (y⁻¹ * z))⟫_ℂ = ⟪basisVec y, B.1 (basisVec z)⟫_ℂ := by
    intro z
    have hcomm := DFunLike.congr_fun
      ((mem_invariantSubalgebra_iff_commute.mp B.2 y trivial).eq) (basisVec (y⁻¹ * z))
    simp only [mul_apply_eq_comp, frameRep_basisVec, smul_eq_mul, mul_inv_cancel_left] at hcomm
    have hby : (frameRep (G := G) (X := G) y).1 (basisVec (1 : G)) = basisVec y := by
      rw [frameRep_basisVec, smul_eq_mul, mul_one]
    calc
      ⟪basisVec (1 : G), B.1 (basisVec (y⁻¹ * z))⟫_ℂ
          = ⟪(frameRep (G := G) (X := G) y).1 (basisVec (1 : G)),
              (frameRep (G := G) (X := G) y).1 (B.1 (basisVec (y⁻¹ * z)))⟫_ℂ :=
            (inner_unitary_apply (frameRep (G := G) (X := G) y) _ _).symm
      _ = ⟪basisVec y, B.1 (basisVec z)⟫_ℂ := by rw [hby, hcomm]
  simp_rw [hmat]
  have hw : w = ∑ z : G, w z • basisVec z := by
    simpa only [inner_basisVec_left] using (sum_smul_basisVec w).symm
  calc
    B.1 w y = ⟪basisVec y, B.1 w⟫_ℂ := (inner_basisVec_left y (B.1 w)).symm
    _ = ⟪basisVec y, B.1 (∑ z : G, w z • basisVec z)⟫_ℂ := by conv_lhs => rw [hw]
    _ = ∑ z : G, ⟪basisVec y, B.1 (basisVec z)⟫_ℂ * w z := by
      simp only [map_sum, map_smul, inner_sum, inner_smul_right]
      exact Finset.sum_congr rfl fun z _ => mul_comm _ _

private lemma rightSlice_invariant_one_frameRep [DecidableEq G]
    (T : invariantSubalgebra (diagTensorRepGen (1 : G →* unitary (H_S →L[ℂ] H_S))
      (frameRep (G := G) (X := G))) ⊤)
    (y z : G) :
    HilbertTensor.rightSlice (basisVec y) (basisVec z) T.1 =
      HilbertTensor.rightSlice (basisVec (1 : G)) (basisVec (y⁻¹ * z)) T.1 := by
  rw [HilbertTensor.eq_rightSlice_iff]
  intro ξ η
  rw [HilbertTensor.inner_rightSlice_apply]
  let U := diagTensorRepGen (1 : G →* unitary (H_S →L[ℂ] H_S)) (frameRep (G := G) (X := G)) y
  have hcomm := DFunLike.congr_fun ((mem_invariantSubalgebra_iff_commute.mp T.2 y trivial).eq)
    (HilbertTensor.tmul ℂ η (basisVec (y⁻¹ * z)))
  simp only [mul_apply_eq_comp] at hcomm
  have hU1 : U.1 (HilbertTensor.tmul ℂ ξ (basisVec (1 : G))) =
      HilbertTensor.tmul ℂ ξ (basisVec y) := by
    change HilbertTensor.mapL (1 : H_S →L[ℂ] H_S) (frameRep (G := G) (X := G) y).1
      (HilbertTensor.tmul ℂ ξ (basisVec (1 : G))) = _
    rw [HilbertTensor.mapL_tmul, one_apply_eq_self, frameRep_basisVec, smul_eq_mul, mul_one]
  have hU2 : U.1 (HilbertTensor.tmul ℂ η (basisVec (y⁻¹ * z))) =
      HilbertTensor.tmul ℂ η (basisVec z) := by
    change HilbertTensor.mapL (1 : H_S →L[ℂ] H_S) (frameRep (G := G) (X := G) y).1
      (HilbertTensor.tmul ℂ η (basisVec (y⁻¹ * z))) = _
    rw [HilbertTensor.mapL_tmul, one_apply_eq_self, frameRep_basisVec, smul_eq_mul,
      mul_inv_cancel_left]
  have hTU : U.1 (T.1 (HilbertTensor.tmul ℂ η (basisVec (y⁻¹ * z)))) =
      T.1 (HilbertTensor.tmul ℂ η (basisVec z)) := by
    calc
      U.1 (T.1 (HilbertTensor.tmul ℂ η (basisVec (y⁻¹ * z))))
          = T.1 (U.1 (HilbertTensor.tmul ℂ η (basisVec (y⁻¹ * z)))) := hcomm
      _ = T.1 (HilbertTensor.tmul ℂ η (basisVec z)) := by rw [hU2]
  calc
    ⟪HilbertTensor.tmul ℂ ξ (basisVec y), T.1 (HilbertTensor.tmul ℂ η (basisVec z))⟫_ℂ
        = ⟪U.1 (HilbertTensor.tmul ℂ ξ (basisVec (1 : G))),
            U.1 (T.1 (HilbertTensor.tmul ℂ η (basisVec (y⁻¹ * z))))⟫_ℂ := by rw [hU1, hTU]
    _ = ⟪HilbertTensor.tmul ℂ ξ (basisVec (1 : G)),
          T.1 (HilbertTensor.tmul ℂ η (basisVec (y⁻¹ * z)))⟫_ℂ :=
        inner_unitary_apply U _ _

private theorem invariantRightFactorStarAlgHom_bijective :
    Function.Bijective (invariantRightFactorStarAlgHom (G := G) (H_S := H_S)) := by
  classical
  let A₁ := H_S →L[ℂ] H_S
  let A₂ := invariantSubalgebra (frameRep (G := G) (X := G)) ⊤
  let A₃ := invariantSubalgebra (diagTensorRepGen (1 : G →* unitary (H_S →L[ℂ] H_S))
    (frameRep (G := G) (X := G))) ⊤
  let L : A₁ ⊗[ℂ] A₂ →ₗ[ℂ] A₃ := invariantRightFactorStarAlgHom.toAlgHom.toLinearMap
  let sliceSub : G → (A₃ →ₗ[ℂ] A₁) := fun k =>
    { toFun := fun T => HilbertTensor.rightSlice (basisVec (1 : G)) (basisVec k) T.1
      map_add' := fun T₁ T₂ => HilbertTensor.rightSlice_add _ _ T₁.1 T₂.1
      map_smul' := fun c T => HilbertTensor.rightSlice_smul c _ _ T.1 }
  let rOp : G → A₂ := fun k => ⟨(rightRegularRep k).1, rightRegularRep_mem_invariantSubalgebra k⟩
  let invMap : A₃ →ₗ[ℂ] A₁ ⊗[ℂ] A₂ :=
    ∑ k : G, (TensorProduct.mk ℂ A₁ A₂).flip (rOp k) ∘ₗ sliceSub k
  have hcomp_id : invMap.comp L = LinearMap.id := by
    refine TensorProduct.ext' fun A B => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, invMap, LinearMap.sum_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply, sliceSub, LinearMap.coe_mk, AddHom.coe_mk]
    have hL : (L (A ⊗ₜ[ℂ] B)).1 = HilbertTensor.mapL A B.1 :=
      invariantRightFactorStarAlgHom_tmul_val A B
    simp_rw [hL, HilbertTensor.rightSlice_mapL, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
    congr 1
    apply Subtype.ext
    have hval : ∀ (s : Finset G) (f : G → A₂), (∑ k ∈ s, f k).1 = ∑ k ∈ s, (f k).1 := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a t _ ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
    rw [hval]
    exact (eq_sum_rightRegularRep_of_mem_invariantSubalgebra B).symm
  have hleft : ∀ u, invMap (L u) = u := fun u => LinearMap.congr_fun hcomp_id u
  have hright : ∀ T : A₃, L (invMap T) = T := by
    intro T
    apply Subtype.ext
    simp only [invMap, LinearMap.sum_apply, map_sum L, LinearMap.comp_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    have hval : ∀ (s : Finset G) (f : G → A₃), (∑ k ∈ s, f k).1 = ∑ k ∈ s, (f k).1 := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a t _ ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
    rw [hval]
    have hterm : ∀ k : G,
        (L (sliceSub k T ⊗ₜ[ℂ] rOp k)).1 =
        ∑ y : G, HilbertTensor.mapL
          (HilbertTensor.rightSlice (basisVec (1 : G)) (basisVec k) T.1)
          (ketBra (basisVec y) (basisVec (y * k))) := by
      intro k
      rw [show (L (sliceSub k T ⊗ₜ[ℂ] rOp k)).1 =
        HilbertTensor.mapL (sliceSub k T) (rOp k).1 from
        invariantRightFactorStarAlgHom_tmul_val _ _]
      change HilbertTensor.mapL
          (HilbertTensor.rightSlice (basisVec (1 : G)) (basisVec k) T.1)
          (rightRegularRep k).1 = _
      rw [rightRegularRep_eq_sum_ketBra]
      induction (Finset.univ : Finset G) using Finset.cons_induction with
      | empty => simp
      | cons a t _ ih => rw [Finset.sum_cons, Finset.sum_cons, HilbertTensor.mapL_add_right, ih]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hrow : ∀ y : G,
        (∑ k : G, HilbertTensor.mapL
          (HilbertTensor.rightSlice (basisVec (1 : G)) (basisVec k) T.1)
          (ketBra (basisVec y) (basisVec (y * k)))) =
        ∑ z : G, HilbertTensor.mapL
          (HilbertTensor.rightSlice (basisVec y) (basisVec z) T.1)
          (ketBra (basisVec y) (basisVec z)) := by
      intro y
      have h1 : (∑ k : G, HilbertTensor.mapL
          (HilbertTensor.rightSlice (basisVec (1 : G)) (basisVec k) T.1)
          (ketBra (basisVec y) (basisVec (y * k)))) =
        ∑ k : G, HilbertTensor.mapL
          (HilbertTensor.rightSlice (basisVec y) (basisVec (y * k)) T.1)
          (ketBra (basisVec y) (basisVec (y * k))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [rightSlice_invariant_one_frameRep T y (y * k), inv_mul_cancel_left]
      rw [h1]
      exact Equiv.sum_comp (Equiv.mulLeft y)
        (fun z => HilbertTensor.mapL
          (HilbertTensor.rightSlice (basisVec y) (basisVec z) T.1)
          (ketBra (basisVec y) (basisVec z)))
    simp_rw [hrow]
    exact hilbertTensorOp_eq_sum_mapL T.1
  exact Function.bijective_iff_has_inverse.mpr ⟨invMap, hleft, hright⟩

/-- Unital `⋆`-algebra isomorphism
`B(H_S) ⊗[ℂ] B(L²(G))^G ≃⋆ₐ[ℂ] (B(H_S) ⊗ B(L²(G)))^{1 ⊗ G}` expanding invariant second-factor
operators in the right-regular basis `(ρ_R(k))_{k ∈ G}`. -/
noncomputable def invariantRightFactorStarAlgEquiv :
    (H_S →L[ℂ] H_S) ⊗[ℂ] invariantSubalgebra (frameRep (G := G) (X := G)) ⊤ ≃⋆ₐ[ℂ]
      invariantSubalgebra (diagTensorRepGen (1 : G →* unitary (H_S →L[ℂ] H_S))
        (frameRep (G := G) (X := G))) ⊤ :=
  StarAlgEquiv.ofBijective invariantRightFactorStarAlgHom
    invariantRightFactorStarAlgHom_bijective

@[simp]
theorem invariantRightFactorStarAlgEquiv_tmul (A : H_S →L[ℂ] H_S)
    (B : invariantSubalgebra (frameRep (G := G) (X := G)) ⊤) :
    (invariantRightFactorStarAlgEquiv (A ⊗ₜ[ℂ] B)).1 = HilbertTensor.mapL A B.1 := by
  rw [invariantRightFactorStarAlgEquiv, StarAlgEquiv.coe_ofBijective]
  exact invariantRightFactorStarAlgHom_tmul_val A B

private lemma starAlgEquiv_trans_symm_eq {R A B C : Type*} [CommSemiring R]
    [Semiring A] [Semiring B] [Semiring C] [Algebra R A] [Algebra R B] [Algebra R C]
    [Star A] [Star B] [Star C]
    (e₁ : A ≃⋆ₐ[R] B) (e₂ : C ≃⋆ₐ[R] B) {a : A} {c : C} (h : e₂ c = e₁ a) :
    (e₁.trans e₂.symm) a = c := by
  change e₂.symm (e₁ a) = c
  rw [← h, e₂.symm_apply_apply]

/-- Unital `⋆`-algebra isomorphism
`(B(H_S) ⊗ B(L²(G)))^G ≃⋆ₐ[ℂ] B(H_S) ⊗[ℂ] B(L²(G))^G` factoring the algebra of invariants on
`X = G` into the system algebra tensored with the invariant algebra of `L²(G)`. -/
noncomputable def invariantTensorFactorEquiv [DecidableEq G]
    (U_S : G →* unitary (H_S →L[ℂ] H_S)) :
    invariantSubalgebra (diagTensorRep (X := G) U_S) ⊤ ≃⋆ₐ[ℂ]
      (H_S →L[ℂ] H_S) ⊗[ℂ] invariantSubalgebra (frameRep (G := G) (X := G)) ⊤ :=
  (invariantTensorSelfEquiv U_S).trans invariantRightFactorStarAlgEquiv.symm

/-- Under `invariantTensorFactorEquiv`, `yen_1(A)` maps to `A ⊗ₜ[ℂ] 1`. -/
theorem invariantTensorFactorEquiv_yen_one [DecidableEq G]
    (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (A : invariantSubalgebra U_S (MulAction.stabilizer G (1 : G))) :
    invariantTensorFactorEquiv U_S (yen U_S (1 : G) A) = A.1 ⊗ₜ[ℂ] 1 := by
  refine starAlgEquiv_trans_symm_eq (invariantTensorSelfEquiv U_S)
    invariantRightFactorStarAlgEquiv ?_
  apply Subtype.ext
  rw [invariantRightFactorStarAlgEquiv_tmul, OneMemClass.coe_one]
  have hA : yen U_S (1 : G) A =
      ⟨yenOp U_S (1 : G) ⟨A.1, fun h hh => by
        have hh1 : h = 1 := by simpa using MulAction.mem_stabilizer_iff.mp hh
        rw [hh1, map_one]; rfl⟩,
       yenOp_mem_invariantSubalgebra U_S (1 : G) _⟩ :=
    Subtype.ext (congrArg (yenOp U_S (1 : G)) (Subtype.ext rfl))
  rw [hA, invariantTensorSelfEquiv_yen_one]

end Remark3GroupCase

end Papers.arxiv_2302_05354

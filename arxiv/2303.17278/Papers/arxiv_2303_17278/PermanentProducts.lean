module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna A. Taranenko, "Products of
   multidimensional matrices, stochastic matrices, and permanents", arXiv:2303.17278,
   https://arxiv.org/abs/2303.17278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17278.Operations
public import Papers.arxiv_2303_17278.Designs
public import PaperLib.LinearAlgebra.Permanent.KroneckerBounds
import Papers.arxiv_2303_17278.PermanentProductsAux1
import Papers.arxiv_2303_17278.PermanentProductsAux2

/-!
# Permanents of Products of Multidimensional Matrices

Formalization of Conjecture 1, Proposition 12, and Section 4
(`\label{perprodsec}`: Theorems 7–11, Corollary 1, Proposition 16, and Remarks 1–5) of
A. A. Taranenko, *Products of multidimensional matrices, stochastic matrices, and permanents*
(`arXiv:2303.17278`), built on `Hypermatrix`, `IsKStochastic` / `IsPolystochastic`,
`Matrix.pow_permanent_mul_pow_permanent_le_permanent_kronecker`, and
`Matrix.permanent_kronecker_le_factorial_mul` under standard Lean axioms.

## Main declarations

* `PolystochasticConjecture`, `polystochastic_permanent_pos_of_dim_two`,
  `polystochastic_permanent_pos_of_order_one`, `exists_polystochastic_permanent_eq_zero_three_two`:
  Conjecture 1 and its unconditional base-case and parity-sharpness witnesses.
* `permanent_outerProd`, `exists_hypermatrix_permanent_eq_mul`: Theorem 7
  (`(outerProd A B).permanent = n! * (A.permanent * B.permanent)`) and Proposition 16.
* `brualdi_kroneckerProd_two_bounds`, `remark1_kroneckerProd_lower_bound_counterexample`,
  `remark2_kroneckerProd_upper_bound_counterexample`: Brualdi's two-sided Kronecker permanent
  bounds for `d = 2` (Theorem 8) and the `3`-dimensional counterexamples (Remarks 1 and 2).
* `permanent_kroneckerProd_ge_general`, `permanent_kroneckerProd_ge`,
  `theorem9_nonneg_counterexample`: sharp multidimensional Kronecker permanent lower bound and
  counterexample to the unrescaled form for general nonnegative hypermatrices (Theorem 9).
* `permanent_project_ge`, `remark3_project_permanent_pos_of_zero`,
  `remark4_item1_contract_permanent_pos_of_zero`, `remark4_item2_contract_permanent_zero_of_pos`:
  monotonicity of permanents under projection (Theorem 10) and Remarks 3–4.
* `permanent_dotProd_ge`, `quasigroupTransversalCount_comp_ge`, `permanent_circleProd_ge`,
  `remark5_dotProd_permanent_pos_of_zero`: supermultiplicativity under dot product (Theorem 11),
  transversal-count inequality for quasigroup composition (Proposition 12), circle-product
  inequality (Corollary 1), and Remark 5.
-/

@[expose] public section

namespace Papers.arxiv_2303_17278

open Hypermatrix

/-! ### Conjecture 1 and unconditional base cases -/

section Conjecture1

/-- **Conjecture 1**: the permanent of every polystochastic real hypermatrix
of dimension `d ≥ 2` and order `n ≥ 1` with `n` odd or `d` even is strictly positive. -/
abbrev PolystochasticConjecture : Prop :=
  Hypermatrix.PolystochasticPermanentConjecture

/-- Base case `d = 2` of Conjecture 1 via Hall's Marriage Theorem on doubly stochastic matrices. -/
theorem polystochastic_permanent_pos_of_dim_two {n : ℕ}
    {A : Hypermatrix 2 (Fin n) ℝ} (hA : A.IsPolystochastic) : 0 < A.permanent :=
  Hypermatrix.permanent_pos_of_isPolystochastic_two hA

/-- Base case `n = 1` of Conjecture 1: every order-`1` polystochastic hypermatrix has positive
permanent. -/
theorem polystochastic_permanent_pos_of_order_one {d : ℕ}
    {A : Hypermatrix d (Fin 1) ℝ} (hA : A.IsPolystochastic) : 0 < A.permanent :=
  Hypermatrix.permanent_pos_of_isPolystochastic_order_one hA

/-- Parity sharpness (`d = 3`, `n = 2`): there exists a `3`-dimensional polystochastic hypermatrix
of order `2` with permanent `0`. -/
theorem exists_polystochastic_permanent_eq_zero_three_two :
    ∃ A : Hypermatrix 3 (Fin 2) ℝ, A.IsPolystochastic ∧ A.permanent = 0 :=
  Hypermatrix.exists_isPolystochastic_permanent_eq_zero_fin_three_two

end Conjecture1

/-! ### Section 4.1: Outer product permanent (Theorem 7 and Proposition 16) -/

section OuterProductPermanent

/-- **Theorem 7**: for a `d₁`-dimensional matrix `A` and a
`d₂`-dimensional matrix `B` of order `n` (`1 ≤ d₁`, `1 ≤ d₂`),
`(outerProd A B).permanent = n! * (A.permanent * B.permanent)`. -/
theorem permanent_outerProd {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R) :
    (outerProd A B).permanent = (n.factorial : R) * (A.permanent * B.permanent) := by
  classical
  let proj₁ : (Fin (d₁ + d₂) → Fin n) → (Fin d₁ → Fin n) := fun γ i ↦ γ (Fin.castAdd d₂ i)
  let proj₂ : (Fin (d₁ + d₂) → Fin n) → (Fin d₂ → Fin n) := fun γ j ↦ γ (Fin.natAdd d₁ j)
  let S := (diagonals d₁ n ×ˢ diagonals d₂ n) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n)))
  let hmemD (x : S) := Finset.mem_product.mp (Finset.mem_product.mp x.2).1
  have hsumS :
      ∑ x ∈ S.attach,
        ∏ γ ∈ combineOuterDiag x.1.1.1
          (mem_diagonals_iff.mp (hmemD x).1)
          x.1.1.2
          (mem_diagonals_iff.mp (hmemD x).2)
          x.1.2,
          outerProd A B γ =
      (n.factorial : R) * (A.permanent * B.permanent) := by
    simp_rw [prod_combineOuterDiag]
    rw [Finset.sum_attach S fun x ↦ (∏ α ∈ x.1.1, A α) * (∏ β ∈ x.1.2, B β)]
    rw [Finset.sum_product, Finset.sum_product_right]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, permanent_def]
    rw [Finset.sum_comm, Finset.sum_mul_sum]
  rw [permanent_def (outerProd A B), ← hsumS]
  symm
  refine Finset.sum_bij (fun x _ ↦ combineOuterDiag x.1.1.1
    (mem_diagonals_iff.mp (hmemD x).1)
    x.1.1.2 (mem_diagonals_iff.mp (hmemD x).2)
    x.1.2)
    ?_ ?_ ?_ ?_
  · intro x _
    exact mem_diagonals_iff.mpr
      (combineOuterDiag_isDiagonal _ (mem_diagonals_iff.mp (hmemD x).1) _
        (mem_diagonals_iff.mp (hmemD x).2) x.1.2)
  · intro x₁ _ x₂ _ heq
    have hx₁' := hmemD x₁
    have hx₂' := hmemD x₂
    have hD₁ : x₁.1.1.1 = x₂.1.1.1 := by
      have h := congrArg (Finset.image proj₁) heq
      rwa [image_projLeft_combineOuterDiag, image_projLeft_combineOuterDiag] at h
    have hD₂ : x₁.1.1.2 = x₂.1.1.2 := by
      have h := congrArg (Finset.image proj₂) heq
      rwa [image_projRight_combineOuterDiag, image_projRight_combineOuterDiag] at h
    rcases x₁ with ⟨⟨⟨D₁, D₂⟩, σ₁⟩, hx₁mem⟩
    rcases x₂ with ⟨⟨⟨D₁', D₂'⟩, σ₂⟩, hx₂mem⟩
    dsimp only at hD₁ hD₂ heq
    subst hD₁ hD₂
    simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and]
    let e₁ : Fin n ≃ D₁ :=
      (D₁.equivFinOfCardEq ((isDiagonal_iff D₁).mp (mem_diagonals_iff.mp hx₁'.1)).1).symm
    let e₂ : Fin n ≃ D₂ :=
      (D₂.equivFinOfCardEq ((isDiagonal_iff D₂).mp (mem_diagonals_iff.mp hx₁'.2)).1).symm
    refine Equiv.ext fun i ↦ ?_
    have hmem : concatIdx (e₁ i).1 (e₂ (σ₁ i)).1 ∈
        combineOuterDiag D₁ (mem_diagonals_iff.mp hx₂'.1) D₂ (mem_diagonals_iff.mp hx₂'.2) σ₂ := by
      rw [← heq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rcases Finset.mem_image.mp hmem with ⟨j, -, hj⟩
    have hij : i = j := e₁.injective (Subtype.ext (funext fun a ↦ by
      have h := congrFun hj.symm (Fin.castAdd d₂ a)
      simpa [e₁, concatIdx_apply_castAdd] using h))
    subst hij
    exact e₂.injective (Subtype.ext (funext fun b ↦ by
      have h := congrFun hj.symm (Fin.natAdd d₁ b)
      simpa [e₂, concatIdx_apply_natAdd] using h))
  · intro D hD
    rcases (isDiagonal_iff D).mp (mem_diagonals_iff.mp hD) with ⟨hcard, hdiff⟩
    have hinj₁ : Set.InjOn proj₁ D := by
      intro γ₁ hγ₁ γ₂ hγ₂ h12
      by_contra hne
      exact hdiff γ₁ hγ₁ γ₂ hγ₂ hne (Fin.castAdd d₂ ⟨0, hd₁⟩) (congrFun h12 ⟨0, hd₁⟩)
    have hinj₂ : Set.InjOn proj₂ D := by
      intro γ₁ hγ₁ γ₂ hγ₂ h12
      by_contra hne
      exact hdiff γ₁ hγ₁ γ₂ hγ₂ hne (Fin.natAdd d₁ ⟨0, hd₂⟩) (congrFun h12 ⟨0, hd₂⟩)
    let D₁ : Finset (Fin d₁ → Fin n) := D.image proj₁
    let D₂ : Finset (Fin d₂ → Fin n) := D.image proj₂
    have hD₁ : IsDiagonal D₁ := (isDiagonal_iff D₁).mpr ⟨by
      rw [Finset.card_image_of_injOn hinj₁, hcard], fun α₁ hα₁ α₂ hα₂ hne a ↦ by
        rcases Finset.mem_image.mp hα₁ with ⟨γ₁, hγ₁, rfl⟩
        rcases Finset.mem_image.mp hα₂ with ⟨γ₂, hγ₂, rfl⟩
        exact hdiff γ₁ hγ₁ γ₂ hγ₂ (fun h ↦ hne (by subst h; rfl)) (Fin.castAdd d₂ a)⟩
    have hD₂ : IsDiagonal D₂ := (isDiagonal_iff D₂).mpr ⟨by
      rw [Finset.card_image_of_injOn hinj₂, hcard], fun β₁ hβ₁ β₂ hβ₂ hne b ↦ by
        rcases Finset.mem_image.mp hβ₁ with ⟨γ₁, hγ₁, rfl⟩
        rcases Finset.mem_image.mp hβ₂ with ⟨γ₂, hγ₂, rfl⟩
        exact hdiff γ₁ hγ₁ γ₂ hγ₂ (fun h ↦ hne (by subst h; rfl)) (Fin.natAdd d₁ b)⟩
    let e₁ : Fin n ≃ D₁ := (D₁.equivFinOfCardEq ((isDiagonal_iff D₁).mp hD₁).1).symm
    let e₂ : Fin n ≃ D₂ := (D₂.equivFinOfCardEq ((isDiagonal_iff D₂).mp hD₂).1).symm
    have hex : ∀ i : Fin n, ∃ γ ∈ D, proj₁ γ = (e₁ i).1 := fun i ↦
      Finset.mem_image.mp (e₁ i).2
    let lift : Fin n → (Fin (d₁ + d₂) → Fin n) := fun i ↦ Classical.choose (hex i)
    have hlift_mem (i : Fin n) : lift i ∈ D := (Classical.choose_spec (hex i)).1
    have hlift_p1 (i : Fin n) : proj₁ (lift i) = (e₁ i).1 := (Classical.choose_spec (hex i)).2
    have hlift_inj : Function.Injective lift := fun i j h ↦
      e₁.injective (Subtype.ext (by rw [← hlift_p1 i, ← hlift_p1 j, h]))
    let f : Fin n → Fin n := fun i ↦
      e₂.symm ⟨proj₂ (lift i), Finset.mem_image_of_mem proj₂ (hlift_mem i)⟩
    have hfinj : Function.Injective f := by
      intro i j h
      have hp2 : proj₂ (lift i) = proj₂ (lift j) :=
        congrArg Subtype.val (e₂.symm.injective h)
      exact hlift_inj (hinj₂ (hlift_mem i) (hlift_mem j) hp2)
    let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hfinj)
    have hxmem : ((D₁, D₂), σ) ∈ S := Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨mem_diagonals_iff.mpr hD₁, mem_diagonals_iff.mpr hD₂⟩, Finset.mem_univ σ⟩
    refine ⟨⟨((D₁, D₂), σ), hxmem⟩, Finset.mem_univ _, ?_⟩
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro γ hγ
      rcases Finset.mem_image.mp hγ with ⟨i, -, rfl⟩
      have hconcat : concatIdx (e₁ i).1 (e₂ (σ i)).1 = lift i := by
        have hp2 : (e₂ (σ i)).1 = proj₂ (lift i) :=
          congrArg Subtype.val (e₂.apply_symm_apply _)
        rw [← hlift_p1 i, hp2]
        funext k
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
        · simp [proj₁]
        · simp [proj₂]
      rw [hconcat]
      exact hlift_mem i
    · rw [hcard, ((isDiagonal_iff _).mp (combineOuterDiag_isDiagonal D₁ hD₁ D₂ hD₂ σ)).1]
  · intro _ _; rfl

/-- **Proposition 16**: for `1 ≤ d₁`, `1 ≤ d₂`, and matrices `A : Hypermatrix d₁ (Fin n) R`,
`B : Hypermatrix d₂ (Fin n) R`, there exists a `(d₁ + d₂ - 1)`-dimensional matrix `C` of
order `n` with `C.permanent = A.permanent * B.permanent`. -/
theorem exists_hypermatrix_permanent_eq_mul {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R) :
    ∃ C : Hypermatrix (d₁ + d₂ - 1) (Fin n) R, C.permanent = A.permanent * B.permanent := by
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le' hd₁
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le' hd₂
  let C₀ : Hypermatrix ((m₁ + m₂) + 1) (Fin n) R := fun γ ↦
    A (Fin.cons (γ 0) (fun a : Fin m₁ ↦ γ (Fin.castAdd m₂ a).succ)) *
      B (Fin.cons (γ 0) (fun b : Fin m₂ ↦ γ (Fin.natAdd m₁ b).succ))
  have hC₀ : C₀.permanent = A.permanent * B.permanent := by
    rw [permanent_succ_eq_sum_perm, permanent_succ_eq_sum_perm, permanent_succ_eq_sum_perm,
      Finset.sum_mul_sum]
    let e : (Fin m₁ → Equiv.Perm (Fin n)) × (Fin m₂ → Equiv.Perm (Fin n)) ≃
        (Fin (m₁ + m₂) → Equiv.Perm (Fin n)) :=
      { toFun := fun p k ↦ Fin.addCases p.1 p.2 k
        invFun := fun τ ↦ (fun a ↦ τ (Fin.castAdd m₂ a), fun b ↦ τ (Fin.natAdd m₁ b))
        left_inv := fun p ↦ Prod.ext (funext fun a ↦ by simp) (funext fun b ↦ by simp)
        right_inv := fun τ ↦ funext fun k ↦ Fin.addCases (fun a ↦ by simp) (fun b ↦ by simp) k }
    have hsum_e :
        (∑ p : (Fin m₁ → Equiv.Perm (Fin n)) × (Fin m₂ → Equiv.Perm (Fin n)),
          ∏ i : Fin n, C₀ (Fin.cons i fun k ↦ (e p k) i)) =
        ∑ τ : Fin (m₁ + m₂) → Equiv.Perm (Fin n),
          ∏ i : Fin n, C₀ (Fin.cons i fun k ↦ (τ k) i) :=
      Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    rw [← hsum_e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [C₀, e]
  have hdim : (m₁ + 1) + (m₂ + 1) - 1 = (m₁ + m₂) + 1 := by omega
  refine ⟨fun γ ↦ C₀ (γ ∘ finCongr hdim.symm), ?_⟩
  rw [permanent_finCongr hdim.symm C₀, hC₀]

end OuterProductPermanent

/-! ### Section 4.2: Kronecker product permanents (Theorem 8, Remarks 1–2, Theorem 9) -/

section KroneckerProductPermanent

/-- **Theorem 8** (Brualdi 1966): for orders `n₁` and `n₂`, there exists a constant `K ≥ 1`
depending only on `n₁` and `n₂` (specifically `K = (n₁ * n₂)!`) such that for all nonnegative
`2`-dimensional matrices `A` of order `n₁` and `B` of order `n₂`,
`A.permanent ^ n₂ * B.permanent ^ n₁ ≤ (kroneckerProd A B).permanent` and
`(kroneckerProd A B).permanent ≤ K * (A.permanent ^ n₂ * B.permanent ^ n₁)`. -/
theorem brualdi_kroneckerProd_two_bounds (n₁ n₂ : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (A : Hypermatrix 2 (Fin n₁) ℝ) (B : Hypermatrix 2 (Fin n₂) ℝ),
        A.IsNonneg → B.IsNonneg →
          A.permanent ^ n₂ * B.permanent ^ n₁ ≤ (kroneckerProd A B).permanent ∧
          (kroneckerProd A B).permanent ≤ K * (A.permanent ^ n₂ * B.permanent ^ n₁) := by
  open scoped Kronecker in
  refine ⟨((n₁ * n₂).factorial : ℝ), Nat.one_le_cast.mpr (Nat.factorial_pos _), ?_⟩
  intro A B hA hB
  let MA : Matrix (Fin n₁) (Fin n₁) ℝ := Matrix.of fun i j ↦ A ![i, j]
  let MB : Matrix (Fin n₂) (Fin n₂) ℝ := Matrix.of fun i j ↦ B ![i, j]
  have hMA : ∀ i j, 0 ≤ MA i j := fun i j ↦ (isNonneg_iff A).mp hA ![i, j]
  have hMB : ∀ i j, 0 ≤ MB i j := fun i j ↦ (isNonneg_iff B).mp hB ![i, j]
  have hlow := Matrix.pow_permanent_mul_pow_permanent_le_permanent_kronecker hMA hMB
  have hhigh := Matrix.permanent_kronecker_le_factorial_mul hMA hMB
  have hA_eq : A.permanent = MA.permanent := permanent_two_eq_matrix_permanent A
  have hB_eq : B.permanent = MB.permanent := permanent_two_eq_matrix_permanent B
  have hAB_eq : (kroneckerProd A B).permanent = (MA ⊗ₖ MB).permanent := by
    rw [permanent_two_eq_matrix_permanent]
    have hre : (MA ⊗ₖ MB).reindex finProdFinEquiv finProdFinEquiv =
        Matrix.of fun p q : Fin (n₁ * n₂) ↦ kroneckerProd A B ![p, q] := by
      ext p q
      simp only [MA, MB, Matrix.reindex_apply, kroneckerProd_apply, Matrix.of_apply]
      refine congrArg₂ (· * ·) (congrArg A ?_) (congrArg B ?_)
      · funext k; fin_cases k <;> rfl
      · funext k; fin_cases k <;> rfl
    rw [← hre, Matrix.permanent_reindex]
  refine ⟨?_, ?_⟩
  · rwa [hA_eq, hB_eq, hAB_eq]
  · rwa [hA_eq, hB_eq, hAB_eq]

/-- **Remark 1**: there exists a nonnegative `3`-dimensional `(0, 1)`-matrix `A` of order `n = 3`
with `A.permanent = 2`, `A.permanent ^ (2 * 3) = 64`, and `(kroneckerProd A A).permanent = 40 < 64`,
showing that Brualdi's lower bound fails in dimension `3`. -/
theorem remark1_kroneckerProd_lower_bound_counterexample :
    ∃ A : Hypermatrix 3 (Fin 3) ℝ,
      A.IsNonneg ∧ A.permanent = 2 ∧
      A.permanent ^ (2 * 3) = 64 ∧
      (kroneckerProd A A).permanent = 40 ∧
      (kroneckerProd A A).permanent < A.permanent ^ (2 * 3) := by
  let A : Hypermatrix 3 (Fin 3) ℝ := fun α ↦ (remark1MatNat α : ℝ)
  have h01 : IsZeroOne remark1MatNat := isZeroOne_remark1MatNat
  have hAper : A.permanent = 2 := by
    have hnat : remark1MatNat.permanent = 2 := by
      rw [permanent_three_eq_count01Ext remark1MatNat h01
        (fun b r c ↦ remark1Slice b r c == 1) (fun b r c ↦ by simp [remark1MatNat_apply])]
      decide +kernel
    have hcast := permanent_cast_nat_real remark1MatNat
    rw [hnat] at hcast
    simpa [A] using hcast.symm
  have hAAper : (kroneckerProd A A).permanent = 40 := by
    have hnat : (kroneckerProd remark1MatNat remark1MatNat).permanent = 40 := by
      rw [permanent_three_eq_count01Ext _ (h01.kroneckerProd h01) remark1Step remark1Step_iff]
      decide +kernel
    have hcast := permanent_cast_nat_real (kroneckerProd remark1MatNat remark1MatNat)
    rw [hnat] at hcast
    have heq : (fun α ↦ ((kroneckerProd remark1MatNat remark1MatNat) α : ℝ)) =
        kroneckerProd A A := funext fun α ↦ by
      simp [A, kroneckerProd_apply, Nat.cast_mul]
    rw [heq] at hcast
    simpa using hcast.symm
  refine ⟨A, (isNonneg_iff A).mpr fun α ↦ Nat.cast_nonneg _, hAper, ?_, hAAper, ?_⟩
  · rw [hAper]; norm_num
  · rw [hAper, hAAper]; norm_num

/-- **Remark 2**: there exist nonnegative `3`-dimensional `(0, 1)`-matrices `A, B` of order `2`
with `A.permanent = 4` and `B.permanent = 0`, yet `(kroneckerProd A B).permanent = 64 > 0`,
showing that Brualdi's upper bound fails in dimension `3`. -/
theorem remark2_kroneckerProd_upper_bound_counterexample :
    ∃ A B : Hypermatrix 3 (Fin 2) ℝ,
      A.IsNonneg ∧ B.IsNonneg ∧
      A.permanent = 4 ∧ B.permanent = 0 ∧
      (kroneckerProd A B).permanent = 64 ∧
      0 < (kroneckerProd A B).permanent := by
  let A : Hypermatrix 3 (Fin 2) ℝ := allOnesTensor 3 (Fin 2)
  let B : Hypermatrix 3 (Fin 2) ℝ := fun α ↦ (remark2BMatNat α : ℝ)
  have hB01 : IsZeroOne remark2BMatNat := isZeroOne_remark2BMatNat
  have hAper : A.permanent = 4 := by
    rw [permanent_allOnesTensor_succ 2 2 ℝ]
    norm_num
  have hBper : B.permanent = 0 := by
    have hnat : remark2BMatNat.permanent = 0 := by
      rw [permanent_three_eq_count01Ext remark2BMatNat hB01
        (fun b r c ↦ remark2BMatNat ![b, r, c] == 1) (fun _ _ _ ↦ beq_iff_eq)]
      decide +kernel
    have hcast := permanent_cast_nat_real remark2BMatNat
    rw [hnat] at hcast
    simpa [B] using hcast.symm
  have hABper : (kroneckerProd A B).permanent = 64 := by
    let ANat : Hypermatrix 3 (Fin 2) ℕ := allOnesTensor 3 (Fin 2)
    have hANat01 : IsZeroOne ANat := fun _ ↦ Or.inr rfl
    have hnat : (kroneckerProd ANat remark2BMatNat).permanent = 64 := by
      rw [permanent_three_eq_count01Ext _ (hANat01.kroneckerProd hB01)
        remark2Step (fun _ _ _ ↦ beq_iff_eq)]
      decide +kernel
    have hcast := permanent_cast_nat_real (kroneckerProd ANat remark2BMatNat)
    rw [hnat] at hcast
    have heq : (fun α ↦ ((kroneckerProd ANat remark2BMatNat) α : ℝ)) = kroneckerProd A B :=
      funext fun α ↦ by simp [A, B, ANat, kroneckerProd_apply, allOnesTensor_apply]
    rw [heq] at hcast
    simpa using hcast.symm
  refine ⟨A, B, isNonneg_allOnesTensor 3 (Fin 2),
    (isNonneg_iff B).mpr fun α ↦ Nat.cast_nonneg _, hAper, hBper, hABper, ?_⟩
  rw [hABper]; norm_num

/-- **Theorem 9 (general nonnegative form)**: for `1 ≤ d`, `1 ≤ n₁`, `1 ≤ n₂`, and nonnegative
`d`-dimensional real hypermatrices `A` of order `n₁` and `B` of order `n₂`,
`(∑ D ∈ diagonals d n₁, (∏ α ∈ D, A α) ^ n₂) * B.permanent ^ n₁ +`
`A.permanent ^ n₂ * (∑ D ∈ diagonals d n₂, (∏ β ∈ D, B β) ^ n₁) -`
`(∑ D ∈ diagonals d n₁, (∏ α ∈ D, A α) ^ n₂) * (∑ D ∈ diagonals d n₂, (∏ β ∈ D, B β) ^ n₁) ≤`
`(kroneckerProd A B).permanent`. -/
theorem permanent_kroneckerProd_ge_general {d n₁ n₂ : ℕ}
    (hd : 1 ≤ d) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {A : Hypermatrix d (Fin n₁) ℝ} {B : Hypermatrix d (Fin n₂) ℝ}
    (hA : A.IsNonneg) (hB : B.IsNonneg) :
    (∑ D ∈ diagonals d n₁, (∏ α ∈ D, A α) ^ n₂) * B.permanent ^ n₁ +
      A.permanent ^ n₂ * (∑ D ∈ diagonals d n₂, (∏ β ∈ D, B β) ^ n₁) -
      (∑ D ∈ diagonals d n₁, (∏ α ∈ D, A α) ^ n₂) *
        (∑ D ∈ diagonals d n₂, (∏ β ∈ D, B β) ^ n₁) ≤
      (kroneckerProd A B).permanent :=
  kronDiag_inclusion_exclusion_le hd hn₁ hn₂ A B fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ mul_nonneg ((isNonneg_iff A).mp hA _) ((isNonneg_iff B).mp hB _)

/-- **Theorem 9 (`(0, 1)`-hypermatrix form)**: for `1 ≤ d`, `1 ≤ n₁`, `1 ≤ n₂`, and
`(0, 1)`-hypermatrices `A` of order `n₁` and `B` of order `n₂` over `ℝ`,
`A.permanent * B.permanent ^ n₁ + A.permanent ^ n₂ * B.permanent - A.permanent * B.permanent ≤`
`(kroneckerProd A B).permanent`. -/
theorem permanent_kroneckerProd_ge {d n₁ n₂ : ℕ}
    (hd : 1 ≤ d) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {A : Hypermatrix d (Fin n₁) ℝ} {B : Hypermatrix d (Fin n₂) ℝ}
    (hA : IsZeroOne A) (hB : IsZeroOne B) :
    A.permanent * B.permanent ^ n₁ + A.permanent ^ n₂ * B.permanent -
      A.permanent * B.permanent ≤ (kroneckerProd A B).permanent := by
  have hpow01 : ∀ {m k : ℕ} {M : Hypermatrix d (Fin m) ℝ},
      IsZeroOne M → 1 ≤ k →
      (∑ D ∈ diagonals d m, (∏ α ∈ D, M α) ^ k) = M.permanent := by
    intro m k M hM hk
    rw [permanent_def]
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    clear hD
    have hprod01 : (∏ α ∈ D, M α) = 0 ∨ (∏ α ∈ D, M α) = 1 := by
      induction D using Finset.induction_on with
      | empty => exact Or.inr (Finset.prod_empty)
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        rcases hM a with h | h <;> rcases ih with h' | h' <;> simp [h, h']
    rcases hprod01 with h0 | h1
    · rw [h0, zero_pow (by omega)]
    · rw [h1, one_pow]
  have h := permanent_kroneckerProd_ge_general hd hn₁ hn₂ hA.isNonneg hB.isNonneg
  rwa [hpow01 hA hn₂, hpow01 hB hn₁] at h

/-- **Counterexample to Theorem 9 for general nonnegative matrices**: for `d = 2, n₁ = 2, n₂ = 2`,
`A = diag(1/2, 1/2)` and `B = diag(2, 2)` are nonnegative with
`(kroneckerProd A B).permanent < A.permanent * B.permanent ^ 2 +`
`A.permanent ^ 2 * B.permanent - A.permanent * B.permanent`. -/
theorem theorem9_nonneg_counterexample :
    ∃ A B : Hypermatrix 2 (Fin 2) ℝ,
      A.IsNonneg ∧ B.IsNonneg ∧
      (kroneckerProd A B).permanent <
        A.permanent * B.permanent ^ 2 + A.permanent ^ 2 * B.permanent -
          A.permanent * B.permanent := by
  let U : Hypermatrix 2 (Fin 2) ℝ := unitTensor 2 (Fin 2)
  let A : Hypermatrix 2 (Fin 2) ℝ := (1 / 2 : ℝ) • U
  let B : Hypermatrix 2 (Fin 2) ℝ := (2 : ℝ) • U
  have hU : U.permanent = 1 := by
    let UNat : Hypermatrix 2 (Fin 2) ℕ := unitTensor 2 (Fin 2)
    have hnat : UNat.permanent = 1 := by
      rw [permanent_succ_eq_sum_perm]; decide
    have hcast := permanent_cast_nat_real UNat
    rw [hnat] at hcast
    have heq : (fun α ↦ (UNat α : ℝ)) = U := funext fun α ↦ by
      simp only [UNat, U, unitTensor_apply]; split_ifs <;> simp
    rw [heq] at hcast; simpa using hcast.symm
  have hA : A.permanent = 1 / 4 := by
    rw [permanent_smul, hU]; norm_num
  have hB : B.permanent = 4 := by
    rw [permanent_smul, hU]; norm_num
  have hAB : (kroneckerProd A B).permanent = 1 := by
    have heq : kroneckerProd A B = unitTensor 2 (Fin (2 * 2)) := by
      funext α
      by_cases h1 : ∀ j : Fin 2, (finProdFinEquiv.symm (α j)).1 = (finProdFinEquiv.symm (α 0)).1
      · by_cases h2 : ∀ j : Fin 2, (finProdFinEquiv.symm (α j)).2 = (finProdFinEquiv.symm (α 0)).2
        · have hall : ∀ j : Fin 2, α j = α 0 := fun j ↦ finProdFinEquiv.symm.injective
            (Prod.ext (h1 j) (h2 j))
          simp [A, B, U, kroneckerProd_apply, h1, h2, hall]
        · have nhall : ¬∀ j : Fin 2, α j = α 0 := fun hall ↦ h2 fun j ↦ by rw [hall j]
          simp [A, B, U, kroneckerProd_apply, h1, h2, nhall]
      · have nhall : ¬∀ j : Fin 2, α j = α 0 := fun hall ↦ h1 fun j ↦ by rw [hall j]
        simp [A, B, U, kroneckerProd_apply, h1, nhall]
    rw [heq, permanent_succ_eq_sum_perm]
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ Equiv.refl (Fin 4))]
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      simp
    · intro σ _ hne
      obtain ⟨w, hj⟩ := Function.ne_iff.mp hne
      obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hj
      rw [Subsingleton.elim w 0] at hi
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [unitTensor_apply_of_pos (by decide : 0 < 2),
        ite_eq_right_iff, one_ne_zero, imp_false]
      intro hall
      exact hi (by simpa using hall ⟨1, by omega⟩)
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨A, B, (isNonneg_iff A).mpr fun α ↦ by
    simp only [A, U, Pi.smul_apply, smul_eq_mul, unitTensor_apply]; split_ifs <;> norm_num,
    (isNonneg_iff B).mpr fun α ↦ by
    simp only [B, U, Pi.smul_apply, smul_eq_mul, unitTensor_apply]; split_ifs <;> norm_num, ?_⟩
  rw [hA, hB, hAB]; norm_num

end KroneckerProductPermanent

/-! ### Section 4.3: Permanents of projections and contractions (Theorem 10, Remarks 3–4) -/

section ProjectionAndContractionPermanent

/-- **Theorem 10**: for a nonnegative `d`-dimensional matrix `A` of order `n` and a coordinate
subset `S : Finset (Fin d)` with `S.card < d`, `A.permanent ≤ (project S A).permanent`. -/
theorem permanent_project_ge {d n : ℕ} {R : Type*}
    [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (S : Finset (Fin d)) (hS : S.card < d)
    {A : Hypermatrix d (Fin n) R} (hA : A.IsNonneg) :
    A.permanent ≤ (project S A).permanent := by
  classical
  let projS (α : Fin d → Fin n) : Fin (d - S.card) → Fin n :=
    fun m ↦ α (complOrderIso S m).1
  let m₀ : Fin (d - S.card) := ⟨0, by omega⟩
  have hproj_inj : ∀ D ∈ diagonals d n, Set.InjOn projS D := by
    intro D hD α₁ hα₁ α₂ hα₂ heq
    by_contra hne
    exact ((isDiagonal_iff D).mp (mem_diagonals_iff.mp hD)).2 α₁ hα₁ α₂ hα₂ hne
      (complOrderIso S m₀).1 (congrFun heq m₀)
  have hproj_diag : ∀ D ∈ diagonals d n, D.image projS ∈ diagonals (d - S.card) n := by
    intro D hD
    rcases (isDiagonal_iff D).mp (mem_diagonals_iff.mp hD) with ⟨hcard, hdiff⟩
    refine mem_diagonals_iff.mpr ((isDiagonal_iff _).mpr ⟨?_, ?_⟩)
    · rw [Finset.card_image_of_injOn (hproj_inj D hD), hcard]
    · intro γ₁ hγ₁ γ₂ hγ₂ hne m
      rcases Finset.mem_image.mp hγ₁ with ⟨α₁, hα₁, rfl⟩
      rcases Finset.mem_image.mp hγ₂ with ⟨α₂, hα₂, rfl⟩
      exact hdiff α₁ hα₁ α₂ hα₂ (fun h ↦ hne (by subst h; rfl)) (complOrderIso S m).1
  let liftVal (D : Finset (Fin d → Fin n)) (γ : Fin (d - S.card) → Fin n) : Fin d → Fin n :=
    if h : ∃ α ∈ D, projS α = γ then Classical.choose h else fun _ ↦ ⟨0, by
      have : Nonempty (Fin (d - S.card) → Fin n) := ⟨γ⟩
      exact Fin.pos (γ m₀)⟩
  have hlift_spec : ∀ {D : Finset (Fin d → Fin n)} {γ : Fin (d - S.card) → Fin n},
      γ ∈ D.image projS → liftVal D γ ∈ D ∧ projS (liftVal D γ) = γ := by
    intro D γ hγ
    have hex : ∃ α ∈ D, projS α = γ := Finset.mem_image.mp hγ
    simpa [liftVal, hex] using Classical.choose_spec hex
  let liftX (D : Finset (Fin d → Fin n)) (γ : Fin (d - S.card) → Fin n) : S → Fin n :=
    fun s ↦ liftVal D γ s.1
  have hsplit_lift : ∀ {D : Finset (Fin d → Fin n)} {γ : Fin (d - S.card) → Fin n},
      γ ∈ D.image projS → splitInsert S (liftX D γ) γ = liftVal D γ := by
    intro D γ hγ; funext k
    by_cases hk : k ∈ S
    · simp [liftX, hk]
    · calc splitInsert S (liftX D γ) γ k
          = γ ((complOrderIso S).symm ⟨k, mem_complFinset_iff.mpr hk⟩) :=
            splitInsert_apply_of_notMem S _ _ hk
        _ = projS (liftVal D γ) ((complOrderIso S).symm ⟨k, mem_complFinset_iff.mpr hk⟩) :=
            congrFun (hlift_spec hγ).2.symm _
        _ = liftVal D γ k := by
            dsimp [projS]; rw [complOrderIso_symm_val S hk]
  rw [permanent_def A, permanent_def (project S A)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun D ↦ D.image projS) hproj_diag]
  refine Finset.sum_le_sum fun D' hD' ↦ ?_
  simp only [project_apply]
  rw [← Finset.prod_coe_sort D' (fun γ ↦ ∑ x : S → Fin n, A (splitInsert S x γ)),
    Fintype.prod_sum]
  refine Finset.sum_le_sum_of_injOn (fun D (γ : D') ↦ liftX D γ.1)
    ?_ (fun _ _ ↦ Finset.mem_univ _)
    ?_ (fun f _ _ ↦ Finset.prod_nonneg fun γ _ ↦ (isNonneg_iff A).mp hA _)
  · intro D₁ hD₁ D₂ hD₂ hfx
    rcases Finset.mem_filter.mp hD₁ with ⟨hD₁_diag, hD₁_img⟩
    rcases Finset.mem_filter.mp hD₂ with ⟨hD₂_diag, hD₂_img⟩
    have hrec : ∀ (D : Finset (Fin d → Fin n)),
        D ∈ diagonals d n → D.image projS = D' →
        D = Finset.univ.image fun γ : D' ↦ splitInsert S (liftX D γ.1) γ.1 := by
      intro D hDd hDi; ext α
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hα
        have hγ : projS α ∈ D.image projS := Finset.mem_image_of_mem projS hα
        refine ⟨⟨projS α, hDi ▸ hγ⟩, ?_⟩
        rw [hsplit_lift hγ]
        exact hproj_inj D hDd (hlift_spec hγ).1 hα (hlift_spec hγ).2
      · rintro ⟨γ, rfl⟩
        have hγ : γ.1 ∈ D.image projS := hDi.symm ▸ γ.2
        rw [hsplit_lift hγ]
        exact (hlift_spec hγ).1
    rw [hrec D₁ hD₁_diag hD₁_img, hrec D₂ hD₂_diag hD₂_img]
    congr 1; funext γ
    have hfxγ := congrFun hfx γ
    dsimp only at hfxγ
    rw [hfxγ]
  · intro D hD
    rcases Finset.mem_filter.mp hD with ⟨hD_diag, hD_img⟩
    refine le_of_eq ((Finset.prod_bij (fun (γ : D') _ ↦ liftVal D γ.1)
      (fun γ _ ↦ (hlift_spec (hD_img.symm ▸ γ.2)).1)
      (fun γ₁ _ γ₂ _ heq ↦ Subtype.ext
        ((hlift_spec (hD_img.symm ▸ γ₁.2)).2.symm.trans
          ((congrArg projS heq).trans (hlift_spec (hD_img.symm ▸ γ₂.2)).2)))
      (fun α hα ↦ ⟨⟨projS α, hD_img ▸ Finset.mem_image_of_mem projS hα⟩, Finset.mem_univ _,
        hproj_inj D hD_diag (hlift_spec (Finset.mem_image_of_mem projS hα)).1 hα
          (hlift_spec (Finset.mem_image_of_mem projS hα)).2⟩)
      (fun γ _ ↦ congrArg A (hsplit_lift (hD_img.symm ▸ γ.2)))).symm)

/-- **Remark 3**: for `2 ≤ d` and `2 ≤ n`, the hyperplane indicator
`A α = if α 0 = 0 then 1 else 0` is nonnegative with `A.permanent = 0` and
`(project {0} A).permanent = (n.factorial : ℝ) ^ (d - 2) > 0`. -/
theorem remark3_project_permanent_pos_of_zero {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    ∃ A : Hypermatrix d (Fin n) ℝ,
      A.IsNonneg ∧ A.permanent = 0 ∧
      (project ({⟨0, by omega⟩} : Finset (Fin d)) A).permanent =
        (n.factorial : ℝ) ^ (d - 2) ∧
      0 < (project ({⟨0, by omega⟩} : Finset (Fin d)) A).permanent := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  let A := hyperplaneZeroMat d n (by omega) (by omega)
  have hproj_eq : project ({i₀} : Finset (Fin d)) A =
      allOnesTensor (d - ({i₀} : Finset (Fin d)).card) (Fin n) := by
    funext β
    rw [project_apply, allOnesTensor_apply]
    let e : (({i₀} : Finset (Fin d)) → Fin n) ≃ Fin n :=
      Equiv.funUnique ({i₀} : Finset (Fin d)) (Fin n)
    rw [Fintype.sum_equiv e (fun x ↦ A (splitInsert {i₀} x β))
      (fun k : Fin n ↦ if k = j₀ then (1 : ℝ) else 0)
      (fun x ↦ by
        have hmem0 : (⟨0, by omega⟩ : Fin d) ∈ ({i₀} : Finset (Fin d)) :=
          Finset.mem_singleton_self i₀
        dsimp only [e, Equiv.funUnique_apply, A]
        rw [hyperplaneZeroMat_apply, splitInsert_apply_of_mem {i₀} x β hmem0]
        rw [Subsingleton.elim (⟨⟨0, by omega⟩, hmem0⟩ : ↥({i₀} : Finset (Fin d))) default]
        rfl)]
    simp
  have hdim : d - ({i₀} : Finset (Fin d)).card = (d - 2) + 1 := by simp; omega
  have hper : (project ({i₀} : Finset (Fin d)) A).permanent = (n.factorial : ℝ) ^ (d - 2) := by
    rw [hproj_eq]
    have h1 : (allOnesTensor (d - ({i₀} : Finset (Fin d)).card) (Fin n) :
        Hypermatrix _ (Fin n) ℝ) =
        fun γ ↦ (allOnesTensor ((d - 2) + 1) (Fin n) : Hypermatrix _ (Fin n) ℝ)
          (γ ∘ finCongr hdim.symm) := funext fun _ ↦ rfl
    rw [h1, permanent_finCongr hdim.symm, permanent_allOnesTensor_succ (d - 2) n ℝ]
  refine ⟨A, isNonneg_hyperplaneZeroMat d n (by omega) (by omega),
    permanent_hyperplaneZeroMat_eq_zero d n (by omega) hn, hper, ?_⟩
  rw [hper]
  exact pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (d - 2)

/-- **Remark 4 (item 1)**: for `3 ≤ d`, `2 ≤ n`, and `S : Finset (Fin d)` with `2 ≤ S.card` and
`S.card < d`, choosing `i₀ ∈ S`, the hyperplane indicator `A α = if α i₀ = 0 then 1 else 0` is
nonnegative with `A.permanent = 0` and
`(contract S A).permanent = (n.factorial : ℝ) ^ (d - S.card - 1) > 0`. -/
theorem remark4_item1_contract_permanent_pos_of_zero {d n : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n)
    (S : Finset (Fin d)) (hS2 : 2 ≤ S.card) (hSd : S.card < d) :
    ∃ A : Hypermatrix d (Fin n) ℝ,
      A.IsNonneg ∧ A.permanent = 0 ∧
      (contract S A).permanent = (n.factorial : ℝ) ^ (d - S.card - 1) ∧
      0 < (contract S A).permanent := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let σ : Equiv.Perm (Fin d) := Equiv.swap ⟨0, by omega⟩ i₀
  let A₀ := hyperplaneZeroMat d n (by omega) (by omega)
  let A : Hypermatrix d (Fin n) ℝ := fun α ↦ A₀ (α ∘ σ)
  have hAper : A.permanent = 0 := by
    rw [permanent_eq_of_perm_coords A₀ σ, permanent_hyperplaneZeroMat_eq_zero d n (by omega) hn]
  have hcon_eq : contract S A = allOnesTensor (d - S.card) (Fin n) := by
    funext β
    rw [contract_apply, allOnesTensor_apply]
    simp [A, A₀, hyperplaneZeroMat_apply, σ, hi₀]
  have hdim : d - S.card = (d - S.card - 1) + 1 := by omega
  have hper : (contract S A).permanent = (n.factorial : ℝ) ^ (d - S.card - 1) := by
    rw [hcon_eq]
    have h1 : (allOnesTensor (d - S.card) (Fin n) : Hypermatrix _ (Fin n) ℝ) =
        fun γ ↦ (allOnesTensor ((d - S.card - 1) + 1) (Fin n) : Hypermatrix _ (Fin n) ℝ)
          (γ ∘ finCongr hdim.symm) := funext fun _ ↦ rfl
    rw [h1, permanent_finCongr hdim.symm, permanent_allOnesTensor_succ (d - S.card - 1) n ℝ]
  refine ⟨A, (isNonneg_iff A).mpr fun α ↦
    (isNonneg_iff A₀).mp (isNonneg_hyperplaneZeroMat d n (by omega) (by omega)) (α ∘ σ),
    hAper, hper, ?_⟩
  rw [hper]
  exact pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (d - S.card - 1)

/-- **Remark 4 (item 2)**: for `2 ≤ d`, `2 ≤ n`, and `S : Finset (Fin d)` with `2 ≤ S.card`,
there exists a nonnegative `d`-dimensional `(0, 1)`-matrix `A` of order `n` with
`A.permanent = 1 > 0`, `contract S A = 0`, and `(contract S A).permanent = 0`. -/
theorem remark4_item2_contract_permanent_zero_of_pos {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (S : Finset (Fin d)) (hS2 : 2 ≤ S.card) :
    ∃ A : Hypermatrix d (Fin n) ℝ,
      A.IsNonneg ∧ A.permanent = 1 ∧ 0 < A.permanent ∧
      contract S A = 0 ∧ (contract S A).permanent = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ d)
  have : NeZero n := ⟨by omega⟩
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
  let A₀ : Hypermatrix (m + 1) (Fin n) ℝ :=
    fun α ↦ if ∀ k : Fin (m + 1), k ≠ 0 → α k = α 0 + 1 then 1 else 0
  let A : Hypermatrix (m + 1) (Fin n) ℝ := fun α ↦ A₀ (α ∘ σ)
  have hA₀per : A₀.permanent = 1 := by
    rw [permanent_succ_eq_sum_perm]
    let σ₀ : Fin m → Equiv.Perm (Fin n) := fun _ ↦ Equiv.addRight 1
    rw [Finset.sum_eq_single σ₀]
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      simp only [A₀, ite_eq_left_iff, zero_ne_one, imp_false, Classical.not_not]
      intro k hk
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk
      simp [σ₀]
    · intro τ _ hne
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hj
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [A₀, ite_eq_right_iff, one_ne_zero, imp_false]
      intro hall
      exact hi (by simpa [σ₀] using hall j.succ (Fin.succ_ne_zero j))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAper : A.permanent = 1 := by
    rw [permanent_eq_of_perm_coords A₀ σ, hA₀per]
  have hcon0 : contract S A = 0 := by
    obtain ⟨s₁, hs₁S, hs₁ne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) i₀
    funext β
    rw [contract_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [A, A₀, ite_eq_right_iff, one_ne_zero, imp_false]
    intro hall
    have hk₁ : σ.symm s₁ ≠ 0 := fun h ↦ hs₁ne (by
      have := congrArg σ h
      simpa [σ] using this)
    have h1 := hall (σ.symm s₁) hk₁
    simp only [Function.comp_apply, Equiv.apply_symm_apply, σ, Equiv.swap_apply_left] at h1
    rw [splitInsert_apply_of_mem S _ _ hi₀, splitInsert_apply_of_mem S _ _ hs₁S] at h1
    have h01 : (0 : Fin n) = 1 := by simpa using congrArg (fun x : Fin n ↦ x - i) h1
    have hval := congrArg Fin.val h01
    simp at hval
    omega
  refine ⟨A, (isNonneg_iff A).mpr fun α ↦ by dsimp [A, A₀]; split_ifs <;> norm_num,
    hAper, by rw [hAper]; exact zero_lt_one, hcon0, ?_⟩
  rw [hcon0, permanent_zero_of_pos (by omega : 1 ≤ n)]

end ProjectionAndContractionPermanent

/-! ### Section 4.4: Permanents of dot and circle products (Theorem 11, Proposition 12,
Corollary 1, Remark 5) -/

section DotAndCircleProductPermanent

/-- **Theorem 11**: for `1 ≤ d₁`, `1 ≤ d₂`, `3 ≤ d₁ + d₂` (so `1 ≤ d₁ + d₂ - 2`), and
nonnegative `d₁`-dimensional matrix `A` and `d₂`-dimensional matrix `B` of order `n`,
`A.permanent * B.permanent ≤ (dotProd A B).permanent`. -/
theorem permanent_dotProd_ge {d₁ d₂ n : ℕ} {R : Type*}
    [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd : 3 ≤ d₁ + d₂)
    {A : Hypermatrix d₁ (Fin n) R} {B : Hypermatrix d₂ (Fin n) R}
    (hA : A.IsNonneg) (hB : B.IsNonneg) :
    A.permanent * B.permanent ≤ (dotProd A B).permanent := by
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le' hd₁
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le' hd₂
  exact dotDiag_fiber_sum_le (by omega) hA hB

/-- **Proposition 12**: for `1 ≤ d₁`, `1 ≤ d₂`, and operations `f` of arity `d₁` and
`g` of arity `d₂` on `Fin n` (in particular, multiary quasigroups),
`quasigroupTransversalCount f * quasigroupTransversalCount g ≤`
`quasigroupTransversalCount (quasigroupComp hd₁ f g)`. -/
theorem quasigroupTransversalCount_comp_ge {d₁ d₂ n : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (f : (Fin d₁ → Fin n) → Fin n) (g : (Fin d₂ → Fin n) → Fin n) :
    quasigroupTransversalCount f * quasigroupTransversalCount g ≤
      quasigroupTransversalCount (quasigroupComp hd₁ f g) := by
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le' hd₁
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le' hd₂
  have hdim : (m₁ + 1 - 1 + (m₂ + 1)) + 1 = (m₁ + 1 + 1) + (m₂ + 1 + 1) - 2 := by omega
  have hperm_eq : quasigroupPerm (R := ℝ) (quasigroupComp hd₁ f g) =
      fun γ ↦ dotProd (quasigroupPerm (R := ℝ) f) (quasigroupPerm (R := ℝ) g)
        (γ ∘ finCongr hdim.symm) := by
    funext γ
    let u : Fin (m₁ + 1) → Fin n := fun i ↦ γ ⟨i.1, by omega⟩
    let v : Fin (m₂ + 1) → Fin n := fun j ↦ γ ⟨m₁ + 1 + j.1, by omega⟩
    have hγ_eq : γ ∘ finCongr hdim.symm = Fin.append u v ∘ finCongr (by omega) := by
      funext l
      simp only [Function.comp_apply, finCongr_apply]
      by_cases hlt : l.1 < m₁ + 1
      · have hl : Fin.cast (by omega : (m₁ + 1 + 1) + (m₂ + 1 + 1) - 2 = (m₁ + 1) + (m₂ + 1)) l =
            Fin.castAdd (m₂ + 1) ⟨l.1, hlt⟩ := Fin.ext rfl
        rw [hl, Fin.append_left]; rfl
      · have hl : Fin.cast (by omega : (m₁ + 1 + 1) + (m₂ + 1 + 1) - 2 = (m₁ + 1) + (m₂ + 1)) l =
            Fin.natAdd (m₁ + 1) ⟨l.1 - (m₁ + 1), by omega⟩ := by
          ext; simp; omega
        rw [hl, Fin.append_right]; dsimp [v]; congr 1; ext; simp; omega
    rw [hγ_eq, dotProd_apply]
    simp only [quasigroupPerm_apply, quasigroupComp_apply]
    have hv_eq : (fun j : Fin (m₂ + 1) ↦ Fin.tail γ (Fin.natAdd (m₁ + 1 - 1) j)) = v := by
      funext j
      simp only [Nat.add_one_sub_one, Fin.tail, v]
      have hidx : (Fin.natAdd m₁ j).succ = ⟨m₁ + 1 + j.1, by omega⟩ := by
        ext; simp; omega
      exact congrArg γ hidx
    have hcomp_eq : compArg hd₁ g (Fin.tail γ) = Fin.snoc (Fin.tail u) (g v) := by
      change (fun k ↦ (Fin.snoc (fun i : Fin (m₁ + 1 - 1) ↦ Fin.tail γ (Fin.castAdd (m₂ + 1) i))
        (g (fun j : Fin (m₂ + 1) ↦ Fin.tail γ (Fin.natAdd (m₁ + 1 - 1) j))) :
          Fin (m₁ + 1 - 1 + 1) → Fin n) (k.cast (Nat.sub_add_cancel hd₁).symm)) =
        Fin.snoc (Fin.tail u) (g v)
      rw [hv_eq]
      funext k
      generalize hm : k.cast (Nat.sub_add_cancel hd₁).symm = m
      refine Fin.lastCases (fun hm' ↦ ?_) (fun i hm' ↦ ?_) m hm
      · have hk : k = Fin.last m₁ := by
          have := congrArg (Fin.cast (Nat.sub_add_cancel hd₁)) hm'; simpa using this
        subst hk; simp
      · have hk : k = i.castSucc := by
          have := congrArg (Fin.cast (Nat.sub_add_cancel hd₁)) hm'; simpa using this
        subst hk; simp only [Fin.snoc_castSucc, Fin.tail, u]
        exact congrArg γ (Fin.ext rfl)
    simp only [hcomp_eq]
    rw [Finset.sum_eq_single (g v)]
    · have hu0 : (Fin.snoc (α := fun _ ↦ Fin n) u (g v)) 0 = γ 0 := by
        simp [Fin.snoc, u]
      have hutail : Fin.tail (Fin.snoc (α := fun _ ↦ Fin n) u (g v)) =
          Fin.snoc (α := fun _ ↦ Fin n) (Fin.tail u) (g v) := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [Fin.tail, Fin.snoc]
        · simp only [Fin.tail]
          have hj : j.castSucc.succ = j.succ.castSucc := rfl
          rw [hj, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
      simp [hu0, hutail]
    · intro k _ hne
      have hk0 : (Fin.cons (α := fun _ ↦ Fin n) k v) 0 = k := rfl
      have hktail : Fin.tail (Fin.cons (α := fun _ ↦ Fin n) k v) = v := rfl
      simp [hk0, hktail, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul,
    quasigroupTransversalCount_eq_permanent_real,
    quasigroupTransversalCount_eq_permanent_real,
    quasigroupTransversalCount_eq_permanent_real,
    hperm_eq, permanent_finCongr hdim.symm]
  exact permanent_dotProd_ge (by omega) (by omega) (by omega)
    (fun α ↦ by rw [quasigroupPerm_apply]; split_ifs <;> norm_num)
    (fun β ↦ by rw [quasigroupPerm_apply]; split_ifs <;> norm_num)

/-- **Corollary 1**: for `1 ≤ d₁`, `1 ≤ d₂`, and nonnegative `d₁`-dimensional matrix `A` and
`d₂`-dimensional matrix `B` of order `n`,
`A.permanent * B.permanent ^ (d₁ - 1) ≤ (circleProd A B).permanent`. -/
theorem permanent_circleProd_ge {d₁ d₂ n : ℕ} {R : Type*}
    [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {A : Hypermatrix d₁ (Fin n) R} {B : Hypermatrix d₂ (Fin n) R}
    (hA : A.IsNonneg) (hB : B.IsNonneg) :
    A.permanent * B.permanent ^ (d₁ - 1) ≤ (circleProd A B).permanent := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hd₁
  rcases Nat.eq_or_lt_of_le hd₂ with hd₂_one | hd₂_ge2
  · subst hd₂_one
    simp only [Nat.add_sub_cancel]
    rw [circleProd_succ_succ, permanent_one_eq_prod (generalMulTensor A B),
      permanent_succ_eq_sum_perm A, permanent_one_eq_prod B, Finset.sum_mul]
    have hterm : ∀ i : Fin n,
        generalMulTensor A B (fun _ : Fin 1 ↦ i) =
          ∑ m : Fin r → Fin n, A (Fin.cons i m) * ∏ j : Fin r, B (fun _ ↦ m j) := by
      intro i
      simp only [generalMulTensor_apply, generalMul_def]
      refine Finset.sum_congr rfl fun m _ ↦ congrArg (A (Fin.cons i m) * ·) ?_
      refine Finset.prod_congr rfl fun j _ ↦ congrArg B ?_
      funext l; rw [Fin.eq_zero l]; rfl
    simp_rw [hterm]
    rw [Fintype.prod_sum]
    let emb : (Fin r → Equiv.Perm (Fin n)) → (Fin n → Fin r → Fin n) := fun σ i j ↦ σ j i
    refine Finset.sum_le_sum_of_injOn emb
      (fun σ₁ _ σ₂ _ h ↦ funext fun j ↦ Equiv.ext fun i ↦ congrFun (congrFun h i) j)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun σ _ ↦ ?_)
      (fun U _ _ ↦ Finset.prod_nonneg fun i _ ↦
        mul_nonneg ((isNonneg_iff A).mp hA _)
          (Finset.prod_nonneg fun j _ ↦ (isNonneg_iff B).mp hB _))
    dsimp only [emb]
    rw [Finset.prod_mul_distrib, Finset.prod_comm]
    refine le_of_eq (congrArg ((∏ i : Fin n, A (Fin.cons i fun j ↦ σ j i)) * ·) ?_)
    have hperm_prod : ∀ j : Fin r,
        (∏ i : Fin n, B (fun _ ↦ σ j i)) = ∏ k : Fin n, B (fun _ ↦ k) :=
      fun j ↦ Equiv.prod_comp (σ j) (fun k ↦ B (fun _ ↦ k))
    simp_rw [hperm_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hd₂_ge2)
    simp only [Nat.add_sub_cancel]
    have hm : 1 ≤ m + 1 := by omega
    have hind : ∀ (k : ℕ) (hk : k ≤ r) (A₀ : Hypermatrix (r + 1) (Fin n) R),
        A₀.IsNonneg →
        A₀.permanent * B.permanent ^ k ≤ (partialCircle r (m + 1) k hk A₀ B).permanent := by
      intro k
      induction k with
      | zero =>
        intro hk A₀ _
        rw [pow_zero, mul_one]
        have h0 : partialCircle r (m + 1) 0 hk A₀ B =
            fun γ ↦ A₀ (γ ∘ finCongr (by omega)) := by
          funext γ
          rw [partialCircle_apply, Finset.sum_eq_single Fin.elim0]
          · have hemp : (∏ j : Fin 0, B (Fin.cons (Fin.elim0 j)
                (fun l : Fin (m + 1) ↦
                  γ (Fin.castAdd (r - 0) (finProdFinEquiv (j, l))).succ))) = 1 :=
              Finset.prod_eq_one fun j _ ↦ Fin.elim0 j
            rw [hemp, mul_one]
            congr 1; funext s
            refine Fin.cases rfl (fun j ↦ ?_) s
            simp only [Fin.cons_succ, Function.comp_apply, finCongr_apply]
            have hj : Fin.cast (by omega : r = 0 + (r - 0)) j = Fin.natAdd 0 j := by ext; simp
            rw [hj, Fin.append_right]
            exact congrArg γ (Fin.ext (by simp))
          · intro u _ hu; exact absurd (Subsingleton.elim u Fin.elim0) hu
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h0, permanent_finCongr (by omega)]
      | succ k ih =>
        intro hk A₀ hA₀
        have hk_lt : k < r := by omega
        have hmul : (k + 1) * (m + 1) = k * (m + 1) + (m + 1) := Nat.succ_mul k (m + 1)
        let A₁ : Hypermatrix (r + 1) (Fin n) R :=
          fun α ↦ A₀ (α ∘ (cycleTailPerm r (by omega)).symm)
        have hA₁_nonneg : A₁.IsNonneg := (isNonneg_iff A₁).mpr fun α ↦ (isNonneg_iff A₀).mp hA₀ _
        have hA₁_per : A₀.permanent = A₁.permanent :=
          (permanent_eq_of_perm_coords A₀ (cycleTailPerm r (by omega)).symm).symm
        have hnonneg_k : (partialCircle r (m + 1) k (by omega) A₁ B).IsNonneg :=
          (isNonneg_iff _).mpr fun γ ↦ Finset.sum_nonneg fun u _ ↦
            mul_nonneg ((isNonneg_iff A₁).mp hA₁_nonneg _)
              (Finset.prod_nonneg fun j _ ↦ (isNonneg_iff B).mp hB _)
        generalize hDk_def : dotProd (partialCircle r (m + 1) k (by omega) A₁ B) B = Dk
        generalize hDk'_def :
          (fun γ ↦ Dk (γ ∘ finCongr (by omega)) :
            Hypermatrix ((k + 1) * (m + 1) + (r - (k + 1)) + 1) (Fin n) R) = Dk'
        calc A₀.permanent * B.permanent ^ (k + 1)
            = (A₁.permanent * B.permanent ^ k) * B.permanent := by
                rw [hA₁_per, pow_succ, mul_assoc]
          _ ≤ (partialCircle r (m + 1) k (by omega) A₁ B).permanent * B.permanent :=
              mul_le_mul_of_nonneg_right (ih (by omega) A₁ hA₁_nonneg) (permanent_nonneg hB)
          _ ≤ Dk.permanent := by
              rw [← hDk_def]
              exact permanent_dotProd_ge (by omega) (by omega) (by omega) hnonneg_k hB
          _ = permanent Dk' := by
              have hDk : Dk = fun δ ↦ Dk' (δ ∘ finCongr (by omega)) := funext fun δ ↦ by
                rw [← hDk'_def]; dsimp only; congr 1
              rw [hDk, permanent_finCongr (by omega)]
          _ = (partialCircle r (m + 1) (k + 1) hk A₀ B).permanent := by
              have hstep := partialCircle_succ_eq_dotProd_perm r (m + 1) k hk_lt hm A₁ B
              have hA₁_inv : (fun α ↦ A₁ (α ∘ cycleTailPerm r (by omega))) = A₀ := by
                funext α; dsimp [A₁]; congr 1; funext x; simp
              rw [hA₁_inv] at hstep
              rw [hstep]
              have heq_perm :
                  (fun γ ↦ dotProd (partialCircle r (m + 1) k (by omega) A₁ B) B
                    (γ ∘ (partialCircleStepPerm r (m + 1) k hk_lt).symm ∘ finCongr (by omega))) =
                  fun γ ↦ Dk' (γ ∘ (partialCircleStepPerm r (m + 1) k hk_lt).symm) :=
                funext fun γ ↦ by rw [← hDk'_def, ← hDk_def]; dsimp only; congr 1
              rw [heq_perm]
              exact (permanent_eq_of_perm_coords Dk'
                (partialCircleStepPerm r (m + 1) k hk_lt).symm).symm
    have hdim_final : (r + 1 - 1) * (m + 2 - 1) + 1 = r * (m + 1) + (r - r) + 1 := by simp
    have hfinal : circleProd A B =
        fun γ ↦ partialCircle r (m + 1) r (le_refl r) A B (γ ∘ finCongr hdim_final.symm) := by
      funext γ
      rw [circleProd_apply (by omega : 1 ≤ r + 1) (by omega : 1 ≤ m + 2)]
      simp only [partialCircle_apply, Function.comp_apply, finCongr_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1; congr 1; funext s
      refine Fin.cases rfl (fun j ↦ ?_) s
      simp only [Function.comp_apply, finCongr_apply, Fin.cons_succ]
      have hc : Fin.cast (by omega : r + 1 - 1 + 1 = r + 1) j.succ =
          (Fin.cast (by omega : r + 1 - 1 = r) j).succ := Fin.ext rfl
      rw [hc, Fin.cons_succ]
      have hj : Fin.cast (by omega : r = r + (r - r)) j = Fin.castAdd (r - r) j := Fin.ext rfl
      rw [hj, Fin.append_left]
      exact congrArg u (Fin.ext rfl)
    rw [hfinal, permanent_finCongr hdim_final.symm]
    exact hind r (le_refl r) A hA

/-- **Remark 5**: for `2 ≤ n`, the `2`-dimensional `(0, 1)`-matrices
`A ![i, j] = if j = 0 then 1 else 0` and `B ![i, j] = if i = 0 then 1 else 0` are nonnegative with
`A.permanent = 0`, `B.permanent = 0`, and `(dotProd A B).permanent = (n.factorial : ℝ) > 0`. -/
theorem remark5_dotProd_permanent_pos_of_zero {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Hypermatrix 2 (Fin n) ℝ,
      A.IsNonneg ∧ B.IsNonneg ∧
      A.permanent = 0 ∧ B.permanent = 0 ∧
      (dotProd A B).permanent = (n.factorial : ℝ) ∧
      0 < (dotProd A B).permanent := by
  have : NeZero n := ⟨by omega⟩
  let A : Hypermatrix 2 (Fin n) ℝ := fun α ↦ if α 1 = 0 then 1 else 0
  let B : Hypermatrix 2 (Fin n) ℝ := fun β ↦ if β 0 = 0 then 1 else 0
  have hAper : A.permanent = 0 := by
    rw [permanent_succ_eq_sum_perm]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    obtain ⟨i, hi⟩ := (σ 0).surjective 1
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [A, ite_eq_right_iff, one_ne_zero, imp_false]
    intro h
    have h1 : (Fin.cons i (fun k : Fin 1 ↦ (σ k) i) : Fin 2 → Fin n) 1 = (σ 0) i := rfl
    rw [h1, hi] at h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  have hBper : B.permanent = 0 := by
    rw [permanent_succ_eq_sum_perm]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : Fin n)) ?_
    simp only [B, Fin.cons_zero, ite_eq_right_iff, one_ne_zero, imp_false]
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  have hdot_eq : dotProd A B = allOnesTensor (2 + 2 - 2) (Fin n) := by
    funext γ
    have hγ : γ = Fin.append (fun _ : Fin 1 ↦ γ 0) (fun _ : Fin 1 ↦ γ 1) ∘ finCongr rfl := by
      funext l; fin_cases l <;> rfl
    rw [hγ, dotProd_apply, allOnesTensor_apply]
    rw [Finset.sum_eq_single (0 : Fin n)]
    · simp [A, B, Fin.snoc]
    · intro k _ hk; simp [A, B, Fin.snoc, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdim : 2 + 2 - 2 = 1 + 1 := rfl
  have hdot_per : (dotProd A B).permanent = (n.factorial : ℝ) := by
    rw [hdot_eq]
    have h1 : (allOnesTensor (2 + 2 - 2) (Fin n) : Hypermatrix _ (Fin n) ℝ) =
        fun δ ↦ (allOnesTensor (1 + 1) (Fin n) : Hypermatrix _ (Fin n) ℝ)
          (δ ∘ finCongr hdim.symm) := funext fun _ ↦ rfl
    rw [h1, permanent_finCongr hdim.symm, permanent_allOnesTensor_succ 1 n ℝ, pow_one]
  refine ⟨A, B,
    (isNonneg_iff A).mpr fun α ↦ by dsimp [A]; split_ifs <;> norm_num,
    (isNonneg_iff B).mpr fun β ↦ by dsimp [B]; split_ifs <;> norm_num,
    hAper, hBper, hdot_per, ?_⟩
  rw [hdot_per]
  exact Nat.cast_pos.mpr (Nat.factorial_pos n)

end DotAndCircleProductPermanent

end Papers.arxiv_2303_17278

module

public import Papers.arxiv_2307_00961.Cohomology

import Mathlib.Tactic.Abel

/-!
# General Degree-`n` Cohomology Complex for 3-Hom-Leibniz Algebras and Embedding Tensors

Completes Section 3 of *Embedding tensors on 3-Hom-Lie algebras* (`arXiv:2307.00961v1`) by:

1. Proving `ThreeHomLeibnizRep.not_coboundary1_alternating_general`: a 1-dimensional
   counterexample showing that for general (non-skew-symmetric) 3-Hom-Leibniz algebras and
   representations, the degree-`1` coboundary `δ f` does not vanish on `(x, x, z)` and thus does
   not factor through `⋀[K]^2 L →ₗ[K] L →ₗ[K] V` (explaining why `Cochain2` and general
   3-Hom-Leibniz cochains `TensorCochainN` use `L ⊗[K] L` rather than `⋀[K]^2 L`).
2. Constructing the full cochain complex `(⊕_{n ≥ 1} C^n_{3HLei}(L, V), δ)` on `TensorCochainN`
   for every 3-Hom-Leibniz algebra representation `M`, proving `δ ∘ δ = 0` in all degrees
   (`tensorCoboundaryN_comp_tensorCoboundaryN`), and defining `Z^n_{3HLei}`, `B^n_{3HLei}`, and
   `H^n_{3HLei}` for all `n ≥ 1`.
3. Providing the tensor-product pair-algebra and pair-action infrastructure (`pairTwist`,
   `pairBracket`, `pairAct`, `pairL`, `pairMR`) used in `TensorCoboundarySquare.lean`,
   `TensorCohomology.lean`, and `EmbeddingTensorCohomology.lean`.
-/

public section

namespace Papers.arxiv_2307_00961

open scoped TensorProduct

universe u v w

/-! ### Counterexample: general 3-Hom-Leibniz coboundaries need not be alternating -/

namespace ThreeHomLeibnizRep

/-- For a general (non-skew-symmetric) 3-Hom-Leibniz algebra and representation, `δ f` can be
nonzero on a diagonal input `(x, x, z)`, so `C²_{3HLei}(L, V)` cannot be restricted to
`⋀[K]^2 L →ₗ[K] L →ₗ[K] V` in general. -/
theorem not_coboundary1_alternating_general :
    ∃ (A : ThreeHomLeibnizAlgebra ℚ ℚ) (M : ThreeHomLeibnizRep A ℚ)
      (f : M.Cochain1) (x z : ℚ), (M.coboundary1 f).1 x x z ≠ 0 := by
  let A : ThreeHomLeibnizAlgebra ℚ ℚ :=
    { bracket := 0
      twist := LinearMap.id
      map_bracket := fun _ _ _ ↦ rfl
      homLeibnizJacobi := fun _ _ _ _ _ ↦ by simp }
  let lAction : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (x * y) • LinearMap.id
          map_add' := fun y₁ y₂ ↦ by
            apply LinearMap.ext; intro u
            simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
              smul_eq_mul, mul_add, add_mul]
          map_smul' := fun c y ↦ by
            apply LinearMap.ext; intro u
            simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.id_coe, id_eq,
              smul_eq_mul, mul_assoc, mul_left_comm] }
      map_add' := fun x₁ x₂ ↦ by
        apply LinearMap.ext; intro y; apply LinearMap.ext; intro u
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          LinearMap.id_coe, id_eq, smul_eq_mul, add_mul]
      map_smul' := fun c x ↦ by
        apply LinearMap.ext; intro y; apply LinearMap.ext; intro u
        simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.id_coe, id_eq, smul_eq_mul, mul_assoc] }
  let M : ThreeHomLeibnizRep A ℚ :=
    { l := lAction
      m := 0
      r := 0
      twist := LinearMap.id
      l_twist := fun _ _ _ ↦ rfl
      m_twist := fun _ _ _ ↦ rfl
      r_twist := fun _ _ _ ↦ rfl
      eq_3_1 := fun a b x y u ↦ by
        simp only [A, lAction, LinearMap.zero_apply, LinearMap.id_coe, id_eq, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, zero_mul, mul_zero, add_zero, zero_add]
        simp only [mul_assoc, mul_left_comm]
      eq_3_2 := fun _ _ _ _ _ ↦ by simp [A]
      eq_3_3 := fun _ _ _ _ _ ↦ by simp [A]
      eq_3_4 := fun _ _ _ _ _ ↦ by simp [A]
      eq_3_5 := fun _ _ _ _ _ ↦ by simp [A] }
  let f : M.Cochain1 := ⟨LinearMap.id, (M.mem_cochain1_iff _).mpr fun _ ↦ rfl⟩
  refine ⟨A, M, f, 1, 1, ?_⟩
  simp [M, f, A, lAction]

end ThreeHomLeibnizRep

/-! ### `Fin.removeNth` and `Fin.succAbove` combinatorics helpers -/

section FinHelpers

/-- Sign parity identity for the swapping involution `(i, j) ↦ (i.succAbove j, j.predAbove i)`. -/
lemma neg_one_pow_succAbove_predAbove {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    ((-1 : ℤ) ^ ((i.succAbove j).1 + (j.predAbove i).1)) =
      -((-1 : ℤ) ^ (i.1 + j.1)) := by
  by_cases h : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    have hsum : (j.castSucc).1 + (i.pred (Fin.ne_zero_of_lt h)).1 + 1 = i.1 + j.1 := by
      simp only [Fin.val_castSucc, Fin.val_pred]
      omega
    rw [← hsum, pow_succ, mul_neg_one, neg_neg]
  · have hle : i ≤ j.castSucc := Fin.not_lt.mp h
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.predAbove_of_le_castSucc _ _ hle]
    have hne : i ≠ Fin.last (n + 1) :=
      Fin.ne_of_lt (lt_of_le_of_lt hle (Fin.castSucc_lt_last j))
    have hsum : (j.succ).1 + (i.castPred hne).1 = i.1 + j.1 + 1 := by
      simp only [Fin.val_succ, Fin.coe_castPred]
      omega
    rw [hsum, pow_succ, mul_neg_one]

/-- Collapse a double sum over `Fin (n + 2) × Fin (n + 1)` into pairs with
`p.1 < p.1.succAbove p.2`. -/
lemma sum_fin_pair_eq_sum_lt {M : Type*} [AddCommGroup M] {n : ℕ}
    (F : Fin (n + 2) → Fin (n + 1) → M) :
    (∑ i : Fin (n + 2), ∑ j : Fin (n + 1), F i j) =
      ∑ p : Fin (n + 2) × Fin (n + 1),
        if p.1 < p.1.succAbove p.2 then F p.1 p.2 + F (p.1.succAbove p.2) (p.2.predAbove p.1)
        else 0 := by
  have h1 :
      (∑ i : Fin (n + 2), ∑ j : Fin (n + 1), F i j) =
        (∑ p : Fin (n + 2) × Fin (n + 1), if p.1 < p.1.succAbove p.2 then F p.1 p.2 else 0) +
        (∑ p : Fin (n + 2) × Fin (n + 1), if p.1.succAbove p.2 < p.1 then F p.1 p.2 else 0) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases Fin.lt_or_lt_of_ne (Fin.succAbove_ne p.1 p.2).symm with hlt | hlt
    · simp [hlt, Fin.lt_asymm hlt]
    · simp [hlt, Fin.lt_asymm hlt]
  have h2 :
      (∑ p : Fin (n + 2) × Fin (n + 1), if p.1.succAbove p.2 < p.1 then F p.1 p.2 else 0) =
        ∑ p : Fin (n + 2) × Fin (n + 1),
          if p.1 < p.1.succAbove p.2 then F (p.1.succAbove p.2) (p.2.predAbove p.1) else 0 := by
    refine Finset.sum_nbij'
      (fun p ↦ (p.1.succAbove p.2, p.2.predAbove p.1))
      (fun p ↦ (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro p _; exact Finset.mem_univ _
    · intro p _; ext <;> simp [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
    · intro p _; ext <;> simp [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
    · intro p _
      dsimp only
      rw [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

/-- Vanishing of a double sum skew-symmetric under `(i, j) ↦ (i.succAbove j, j.predAbove i)`. -/
lemma sum_fin_pair_eq_zero_of_skew {M : Type*} [AddCommGroup M] {n : ℕ}
    (F : Fin (n + 2) → Fin (n + 1) → M)
    (hskew : ∀ i j, F (i.succAbove j) (j.predAbove i) = -F i j) :
    (∑ i : Fin (n + 2), ∑ j : Fin (n + 1), F i j) = 0 := by
  rw [sum_fin_pair_eq_sum_lt]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  split_ifs
  · rw [hskew, add_neg_cancel]
  · rfl

/-- Interaction between `Fin.removeNth` and `Function.update` at `j.succAbove k`. -/
lemma removeNth_update_succAbove {α : Type*} {m : ℕ} (j : Fin (m + 1)) (k : Fin m)
    (v : Fin (m + 1) → α) (a : α) :
    j.removeNth (Function.update v (j.succAbove k) a) = Function.update (j.removeNth v) k a := by
  ext i
  simp only [Fin.removeNth_apply, Function.update_apply]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik, (Fin.succAbove_right_injective).ne hik]

/-- `Fin.removeNth` drops updates at the removed index. -/
lemma removeNth_update_self {α : Type*} {m : ℕ} (j : Fin (m + 1))
    (v : Fin (m + 1) → α) (a : α) :
    j.removeNth (Function.update v j a) = j.removeNth v := by
  ext i
  simp [Fin.removeNth_apply]

/-- For `j < k`, `j.succAbove (k.pred _) = k`. -/
lemma succAbove_pred_of_lt {n : ℕ} {j k : Fin (n + 1)} (hjk : j < k) :
    j.succAbove (k.pred (Fin.ne_zero_of_lt hjk)) = k := by
  rw [Fin.succAbove_of_le_castSucc]
  · exact Fin.succ_pred k _
  · rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_pred]
    have : j.1 < k.1 := hjk
    omega

/-- Double-insertion symmetry for `Fin.succAbove` and `Fin.predAbove`. -/
lemma succAbove_succAbove_eq {m : ℕ} (i : Fin (m + 2)) (j : Fin (m + 1)) (k : Fin m) :
    i.succAbove (j.succAbove k) = (i.succAbove j).succAbove ((j.predAbove i).succAbove k) := by
  by_cases hji : j.castSucc < i
  · rw [Fin.predAbove_of_castSucc_lt _ _ hji, Fin.succAbove_of_castSucc_lt _ _ hji]
    by_cases hkj : k.castSucc < j
    · rw [Fin.succAbove_of_castSucc_lt _ _ hkj]
      have h1 : (k.castSucc).castSucc < i := lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hkj) hji
      rw [Fin.succAbove_of_castSucc_lt _ _ h1]
      have h2 : k.castSucc < i.pred (Fin.ne_zero_of_lt hji) := by
        rw [Fin.lt_def, Fin.val_castSucc, Fin.val_pred]
        have : k.1 < j.1 := hkj
        have : j.1 < i.1 := hji
        omega
      rw [Fin.succAbove_of_castSucc_lt _ _ h2]
      have h3 : (k.castSucc).castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hkj
      rw [Fin.succAbove_of_castSucc_lt _ _ h3]
    · have hjk : j ≤ k.castSucc := Fin.not_lt.mp hkj
      rw [Fin.succAbove_of_le_castSucc _ _ hjk]
      by_cases hki : k.succ.castSucc < i
      · rw [Fin.succAbove_of_castSucc_lt _ _ hki]
        have hklt : k.castSucc < i.pred (Fin.ne_zero_of_lt hji) := by
          rw [Fin.lt_def, Fin.val_castSucc, Fin.val_pred]
          have : k.1 + 1 < i.1 := hki
          omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hklt, Fin.succAbove_of_le_castSucc]
        · apply Fin.ext; simp only [Fin.val_castSucc, Fin.val_succ]
        · rw [Fin.le_def]; simp only [Fin.val_castSucc]
          have : j.1 ≤ k.1 := hjk
          omega
      · have hik : i ≤ k.succ.castSucc := Fin.not_lt.mp hki
        have h2 : i.pred (Fin.ne_zero_of_lt hji) ≤ k.castSucc := by
          rw [Fin.le_def, Fin.val_castSucc, Fin.val_pred]
          have : ¬ k.1 + 1 < i.1 := by simpa [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] using hki
          omega
        rw [Fin.succAbove_of_le_castSucc _ _ hik, Fin.succAbove_of_le_castSucc _ _ h2]
        rw [Fin.succAbove_of_le_castSucc]
        rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_succ]
        have : j.1 ≤ k.1 := hjk
        omega
  · have hij : i ≤ j.castSucc := Fin.not_lt.mp hji
    rw [Fin.predAbove_of_le_castSucc _ _ hij, Fin.succAbove_of_le_castSucc _ _ hij]
    have hne : i ≠ Fin.last (m + 1) := Fin.ne_of_lt (lt_of_le_of_lt hij (Fin.castSucc_lt_last j))
    by_cases hkj : k.castSucc < j
    · rw [Fin.succAbove_of_castSucc_lt _ _ hkj]
      by_cases hki : (k.castSucc).castSucc < i
      · rw [Fin.succAbove_of_castSucc_lt _ _ hki]
        have h1 : k.castSucc < i.castPred hne := by
          rw [Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred]
          exact hki
        rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt]
        rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc, Fin.val_succ]
        have : k.1 < j.1 := hkj
        omega
      · have hik : i ≤ (k.castSucc).castSucc := Fin.not_lt.mp hki
        rw [Fin.succAbove_of_le_castSucc _ _ hik]
        have h1 : i.castPred hne ≤ k.castSucc := by
          rw [Fin.le_def, Fin.val_castSucc, Fin.coe_castPred]
          exact hik
        rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_castSucc_lt]
        · apply Fin.ext; simp only [Fin.val_castSucc, Fin.val_succ]
        · rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_succ]
          have : k.1 < j.1 := hkj
          omega
    · have hjk : j ≤ k.castSucc := Fin.not_lt.mp hkj
      rw [Fin.succAbove_of_le_castSucc _ _ hjk]
      have hik : i ≤ k.succ.castSucc :=
        le_trans hij (Fin.castSucc_le_castSucc_iff.mpr (le_trans hjk (Fin.castSucc_le_succ k)))
      rw [Fin.succAbove_of_le_castSucc _ _ hik]
      have h1 : i.castPred hne ≤ k.castSucc := by
        rw [Fin.le_def, Fin.val_castSucc, Fin.coe_castPred]
        exact le_trans hij (Fin.castSucc_le_castSucc_iff.mpr hjk)
      rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc]
      rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_succ]
      have : j.1 ≤ k.1 := hjk
      omega

/-- Double-removal symmetry for `Fin.removeNth`. -/
lemma removeNth_removeNth_swap {α : Type*} {m : ℕ} (i : Fin (m + 2)) (j : Fin (m + 1))
    (v : Fin (m + 2) → α) :
    j.removeNth (i.removeNth v) = (j.predAbove i).removeNth ((i.succAbove j).removeNth v) := by
  ext k
  simp only [Fin.removeNth_apply]
  exact congrArg v (succAbove_succAbove_eq i j k)

end FinHelpers

/-! ### Pair-tensor operators and the Hom-Leibniz structure on `L ⊗[K] L` -/

section PairTensorOps

variable {K : Type u} {L : Type v} {V : Type w} [CommRing K]
  [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]

/-- The pair-twist map `α̃ = α ⊗ α : L ⊗[K] L →ₗ[K] L ⊗[K] L`. -/
noncomputable def ThreeHomLeibnizAlgebra.pairTwist (A : ThreeHomLeibnizAlgebra K L) :
    (L ⊗[K] L) →ₗ[K] (L ⊗[K] L) :=
  TensorProduct.map A.twist A.twist

@[simp]
lemma ThreeHomLeibnizAlgebra.pairTwist_tmul (A : ThreeHomLeibnizAlgebra K L) (x y : L) :
    A.pairTwist (x ⊗ₜ[K] y) = (A.twist x) ⊗ₜ[K] (A.twist y) := by
  rw [show A.pairTwist = TensorProduct.map A.twist A.twist from rfl, TensorProduct.map_tmul]

lemma ThreeHomLeibnizAlgebra.pairTwist_pow_tmul (A : ThreeHomLeibnizAlgebra K L) (n : ℕ)
    (x y : L) :
    (A.pairTwist ^ n) (x ⊗ₜ[K] y) = ((A.twist ^ n) x) ⊗ₜ[K] ((A.twist ^ n) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', mul_apply_eq_comp, ih, A.pairTwist_tmul]

/-- The pair bracket `[x₁ ⊗ y₁, x₂ ⊗ y₂]' = α(x₂) ⊗ [x₁, y₁, y₂] + [x₁, y₁, x₂] ⊗ α(y₂)` on
`L ⊗[K] L`. -/
noncomputable def ThreeHomLeibnizAlgebra.pairBracket (A : ThreeHomLeibnizAlgebra K L) :
    (L ⊗[K] L) →ₗ[K] (L ⊗[K] L) →ₗ[K] (L ⊗[K] L) :=
  TensorProduct.lift
    { toFun := fun x₁ ↦
        { toFun := fun y₁ ↦
            TensorProduct.lift
              { toFun := fun x₂ ↦
                  { toFun := fun y₂ ↦
                      (A.twist x₂) ⊗ₜ[K] (A.bracket x₁ y₁ y₂) +
                        (A.bracket x₁ y₁ x₂) ⊗ₜ[K] (A.twist y₂)
                    map_add' := fun a b ↦ by
                      simp only [map_add, TensorProduct.tmul_add]; abel
                    map_smul' := fun c a ↦ by
                      simp only [map_smul, TensorProduct.tmul_smul, RingHom.id_apply, smul_add] }
                map_add' := fun a b ↦ by
                  ext y₂
                  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
                    TensorProduct.add_tmul]
                  abel
                map_smul' := fun c a ↦ by
                  ext y₂
                  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
                    RingHom.id_apply, map_smul, TensorProduct.smul_tmul', smul_add] }
          map_add' := fun a b ↦
            TensorProduct.ext' fun x₂ y₂ ↦ by
              simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.coe_mk,
                AddHom.coe_mk, map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
              abel
          map_smul' := fun c a ↦
            TensorProduct.ext' fun x₂ y₂ ↦ by
              simp only [LinearMap.smul_apply, RingHom.id_apply, TensorProduct.lift.tmul,
                LinearMap.coe_mk, AddHom.coe_mk, map_smul, TensorProduct.tmul_smul,
                TensorProduct.smul_tmul', smul_add] }
      map_add' := fun a b ↦ by
        apply LinearMap.ext; intro y₁
        exact TensorProduct.ext' fun x₂ y₂ ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
            TensorProduct.lift.tmul, map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
          abel
      map_smul' := fun c a ↦ by
        apply LinearMap.ext; intro y₁
        exact TensorProduct.ext' fun x₂ y₂ ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            TensorProduct.lift.tmul, map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            smul_add] }

@[simp]
lemma ThreeHomLeibnizAlgebra.pairBracket_tmul (A : ThreeHomLeibnizAlgebra K L)
    (x₁ y₁ x₂ y₂ : L) :
    A.pairBracket (x₁ ⊗ₜ[K] y₁) (x₂ ⊗ₜ[K] y₂) =
      (A.twist x₂) ⊗ₜ[K] (A.bracket x₁ y₁ y₂) +
        (A.bracket x₁ y₁ x₂) ⊗ₜ[K] (A.twist y₂) := by
  dsimp only [ThreeHomLeibnizAlgebra.pairBracket]
  rw [TensorProduct.lift.tmul]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [TensorProduct.lift.tmul]
  exact (rfl : (A.twist x₂) ⊗ₜ[K] (A.bracket x₁ y₁ y₂) +
    (A.bracket x₁ y₁ x₂) ⊗ₜ[K] (A.twist y₂) = _)

lemma ThreeHomLeibnizAlgebra.pairTwist_pairBracket (A : ThreeHomLeibnizAlgebra K L)
    (p q : L ⊗[K] L) :
    A.pairTwist (A.pairBracket p q) = A.pairBracket (A.pairTwist p) (A.pairTwist q) := by
  induction p using TensorProduct.inductionOn with
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, LinearMap.add_apply, hp₁, hp₂]
  | tmul x₁ y₁ =>
    induction q using TensorProduct.inductionOn with
    | add q₁ q₂ hq₁ hq₂ => simp only [map_add, hq₁, hq₂]
    | tmul x₂ y₂ =>
      simp only [pairBracket_tmul, pairTwist_tmul, map_add, A.map_bracket]

private lemma tensor_pair_induction
    {P : (L ⊗[K] L) → (L ⊗[K] L) → Prop}
    (haddL : ∀ a₁ a₂ b, P a₁ b → P a₂ b → P (a₁ + a₂) b)
    (haddR : ∀ a b₁ b₂, P a b₁ → P a b₂ → P a (b₁ + b₂))
    (ht : ∀ x₁ y₁ x₂ y₂ : L, P (x₁ ⊗ₜ[K] y₁) (x₂ ⊗ₜ[K] y₂))
    (a b : L ⊗[K] L) : P a b := by
  induction a using TensorProduct.inductionOn with
  | add a₁ a₂ ha₁ ha₂ => exact haddL a₁ a₂ b ha₁ ha₂
  | tmul x₁ y₁ =>
    induction b using TensorProduct.inductionOn with
    | add b₁ b₂ hb₁ hb₂ => exact haddR _ b₁ b₂ hb₁ hb₂
    | tmul x₂ y₂ => exact ht x₁ y₁ x₂ y₂

lemma ThreeHomLeibnizAlgebra.pairBracket_homLeibniz (A : ThreeHomLeibnizAlgebra K L)
    (a b c : L ⊗[K] L) :
    A.pairBracket (A.pairTwist a) (A.pairBracket b c) =
      A.pairBracket (A.pairBracket a b) (A.pairTwist c) +
        A.pairBracket (A.pairTwist b) (A.pairBracket a c) := by
  induction c using TensorProduct.inductionOn with
  | add c₁ c₂ hc₁ hc₂ =>
    simp only [map_add, hc₁, hc₂]; abel
  | tmul x₃ y₃ =>
    refine tensor_pair_induction (K := K) (L := L)
      (P := fun a b ↦ A.pairBracket (A.pairTwist a) (A.pairBracket b (x₃ ⊗ₜ[K] y₃)) =
        A.pairBracket (A.pairBracket a b) (A.pairTwist (x₃ ⊗ₜ[K] y₃)) +
          A.pairBracket (A.pairTwist b) (A.pairBracket a (x₃ ⊗ₜ[K] y₃)))
      (fun a₁ a₂ b h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel)
      (fun a b₁ b₂ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel)
      (fun x₁ y₁ x₂ y₂ ↦ by
        simp only [pairTwist_tmul, pairBracket_tmul, map_add, LinearMap.add_apply,
          A.map_bracket, A.homLeibnizJacobi x₁ y₁ x₂ y₂ x₃,
          A.homLeibnizJacobi x₁ y₁ x₂ y₂ y₃, TensorProduct.add_tmul, TensorProduct.tmul_add]
        abel) a b

/-- The pair action `x ⊗ y ↦ (z ↦ [x, y, z]_L)` on `L ⊗[K] L`. -/
noncomputable def ThreeHomLeibnizAlgebra.pairAct (A : ThreeHomLeibnizAlgebra K L) :
    (L ⊗[K] L) →ₗ[K] (L →ₗ[K] L) :=
  TensorProduct.lift A.bracket

@[simp]
lemma ThreeHomLeibnizAlgebra.pairAct_tmul (A : ThreeHomLeibnizAlgebra K L) (x y z : L) :
    A.pairAct (x ⊗ₜ[K] y) z = A.bracket x y z := by
  rw [show A.pairAct = TensorProduct.lift A.bracket from rfl, TensorProduct.lift.tmul]

lemma ThreeHomLeibnizAlgebra.twist_pairAct (A : ThreeHomLeibnizAlgebra K L)
    (p : L ⊗[K] L) (z : L) :
    A.twist (A.pairAct p z) = A.pairAct (A.pairTwist p) (A.twist z) := by
  induction p using TensorProduct.inductionOn with
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, LinearMap.add_apply, hp₁, hp₂]
  | tmul x y => simp only [pairAct_tmul, pairTwist_tmul, A.map_bracket]

lemma ThreeHomLeibnizAlgebra.pairAct_homLeibniz (A : ThreeHomLeibnizAlgebra K L)
    (a b : L ⊗[K] L) (z : L) :
    A.pairAct (A.pairTwist a) (A.pairAct b z) =
      A.pairAct (A.pairBracket a b) (A.twist z) + A.pairAct (A.pairTwist b) (A.pairAct a z) :=
  tensor_pair_induction (K := K) (L := L)
    (P := fun a b ↦ A.pairAct (A.pairTwist a) (A.pairAct b z) =
      A.pairAct (A.pairBracket a b) (A.twist z) + A.pairAct (A.pairTwist b) (A.pairAct a z))
    (fun a₁ a₂ b h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel)
    (fun a b₁ b₂ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel)
    (fun x₁ y₁ x₂ y₂ ↦ by
      simp only [pairTwist_tmul, pairAct_tmul, pairBracket_tmul, map_add, LinearMap.add_apply,
        A.homLeibnizJacobi x₁ y₁ x₂ y₂ z]
      abel) a b

/-- The pair left representation action `x ⊗ y ↦ l(x, y, ·)` on `L ⊗[K] L`. -/
noncomputable def ThreeHomLeibnizRep.pairL {A : ThreeHomLeibnizAlgebra K L}
    (M : ThreeHomLeibnizRep A V) : (L ⊗[K] L) →ₗ[K] (V →ₗ[K] V) :=
  TensorProduct.lift M.l

@[simp]
lemma ThreeHomLeibnizRep.pairL_tmul {A : ThreeHomLeibnizAlgebra K L}
    (M : ThreeHomLeibnizRep A V) (x y : L) (u : V) :
    M.pairL (x ⊗ₜ[K] y) u = M.l x y u := by
  simp [pairL]

lemma ThreeHomLeibnizRep.twist_pairL {A : ThreeHomLeibnizAlgebra K L}
    (M : ThreeHomLeibnizRep A V) (p : L ⊗[K] L) (u : V) :
    M.twist (M.pairL p u) = M.pairL (A.pairTwist p) (M.twist u) := by
  induction p using TensorProduct.inductionOn with
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, LinearMap.add_apply, hp₁, hp₂]
  | tmul x y => simp only [pairL_tmul, ThreeHomLeibnizAlgebra.pairTwist_tmul, M.l_twist]

lemma ThreeHomLeibnizRep.pairL_homLeibniz {A : ThreeHomLeibnizAlgebra K L}
    (M : ThreeHomLeibnizRep A V) (a b : L ⊗[K] L) (u : V) :
    M.pairL (A.pairTwist a) (M.pairL b u) =
      M.pairL (A.pairBracket a b) (M.twist u) + M.pairL (A.pairTwist b) (M.pairL a u) :=
  tensor_pair_induction (K := K) (L := L)
    (P := fun a b ↦ M.pairL (A.pairTwist a) (M.pairL b u) =
      M.pairL (A.pairBracket a b) (M.twist u) + M.pairL (A.pairTwist b) (M.pairL a u))
    (fun a₁ a₂ b h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel)
    (fun a b₁ b₂ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel)
    (fun x₁ y₁ x₂ y₂ ↦ by
      simp only [ThreeHomLeibnizAlgebra.pairTwist_tmul, pairL_tmul,
        ThreeHomLeibnizAlgebra.pairBracket_tmul, map_add, LinearMap.add_apply]
      rw [← M.eq_3_1 x₁ y₁ x₂ y₂ u]
      abel) a b

/-- The pair `(m, r)` boundary operator at twist power `n`:
`pairMR n (x ⊗ y) g z = m(αⁿ x, g y, αⁿ z) + r(g x, αⁿ y, αⁿ z)`. -/
noncomputable def ThreeHomLeibnizRep.pairMR {A : ThreeHomLeibnizAlgebra K L}
    (M : ThreeHomLeibnizRep A V) (n : ℕ) :
    (L ⊗[K] L) →ₗ[K] (L →ₗ[K] V) →ₗ[K] (L →ₗ[K] V) :=
  TensorProduct.lift
    { toFun := fun x ↦
        { toFun := fun y ↦
            { toFun := fun g ↦
                { toFun := fun z ↦
                    M.m ((A.twist ^ n) x) (g y) ((A.twist ^ n) z) +
                      M.r (g x) ((A.twist ^ n) y) ((A.twist ^ n) z)
                  map_add' := fun z₁ z₂ ↦ by simp only [map_add]; abel
                  map_smul' := fun c z ↦ by
                    simp only [map_smul, RingHom.id_apply, smul_add] }
              map_add' := fun g₁ g₂ ↦ by
                ext z
                simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
                abel
              map_smul' := fun c g ↦ by
                ext z
                simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
                  RingHom.id_apply, map_smul, smul_add] }
          map_add' := fun y₁ y₂ ↦ by
            ext g z
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
            abel
          map_smul' := fun c y ↦ by
            ext g z
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              map_smul, smul_add] }
      map_add' := fun x₁ x₂ ↦ by
        ext y g z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
        abel
      map_smul' := fun c x ↦ by
        ext y g z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          map_smul, smul_add] }

@[simp]
lemma ThreeHomLeibnizRep.pairMR_tmul {A : ThreeHomLeibnizAlgebra K L}
    (M : ThreeHomLeibnizRep A V) (n : ℕ) (x y : L) (g : L →ₗ[K] V) (z : L) :
    M.pairMR n (x ⊗ₜ[K] y) g z =
      M.m ((A.twist ^ n) x) (g y) ((A.twist ^ n) z) +
        M.r (g x) ((A.twist ^ n) y) ((A.twist ^ n) z) := by
  simp [pairMR]

lemma ThreeHomLeibnizRep.twist_pairMR {A : ThreeHomLeibnizAlgebra K L}
    (M : ThreeHomLeibnizRep A V) (n : ℕ) (p : L ⊗[K] L)
    {g g' : L →ₗ[K] V} (hg : ∀ w, M.twist (g w) = g' (A.twist w)) (z : L) :
    M.twist (M.pairMR n p g z) = M.pairMR n (A.pairTwist p) g' (A.twist z) := by
  induction p using TensorProduct.inductionOn with
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, LinearMap.add_apply, hp₁, hp₂]
  | tmul x y =>
    simp only [pairMR_tmul, ThreeHomLeibnizAlgebra.pairTwist_tmul, map_add,
      ← M.m_twist, ← M.r_twist, hg]
    have hpow : ∀ w : L, A.twist ((A.twist ^ n) w) = (A.twist ^ n) (A.twist w) := fun w ↦ by
      rw [← mul_apply_eq_comp A.twist (A.twist ^ n) w, ← pow_succ', pow_succ,
        mul_apply_eq_comp (A.twist ^ n) A.twist w]
    simp only [hpow]

lemma ThreeHomLeibnizRep.pairL_pairMR_eq {A : ThreeHomLeibnizAlgebra K L}
    (M : ThreeHomLeibnizRep A V) (n : ℕ) (a b : L ⊗[K] L)
    {g g' : L →ₗ[K] V} (hg : ∀ w, M.twist (g w) = g' (A.twist w)) (z : L) :
    M.pairL ((A.pairTwist ^ (n + 1)) a) (M.pairMR n b g z) -
        M.pairMR (n + 1) b ((M.pairL ((A.pairTwist ^ n) a)).comp g) z =
      (M.pairMR n (A.pairBracket a b) g' (A.twist z) -
          M.pairMR (n + 1) b (g'.comp (A.pairAct a)) z) +
        M.pairMR n (A.pairTwist b) g' (A.pairAct a z) := by
  induction a using TensorProduct.inductionOn with
  | add a₁ a₂ ha₁ ha₂ =>
    have hcomp1 : (M.pairL ((A.pairTwist ^ n) (a₁ + a₂))).comp g =
        (M.pairL ((A.pairTwist ^ n) a₁)).comp g +
          (M.pairL ((A.pairTwist ^ n) a₂)).comp g := by
      ext w; simp
    have hcomp2 : g'.comp (A.pairAct (a₁ + a₂)) =
        g'.comp (A.pairAct a₁) + g'.comp (A.pairAct a₂) := by
      ext w; simp
    rw [hcomp1, hcomp2]
    simp only [map_add, LinearMap.add_apply]
    have hsum := congrArg₂ (· + ·) ha₁ ha₂
    abel_nf at hsum ⊢
    exact hsum
  | tmul x₁ y₁ =>
    induction b using TensorProduct.inductionOn with
    | add b₁ b₂ hb₁ hb₂ =>
      simp only [map_add, LinearMap.add_apply]
      have hsum := congrArg₂ (· + ·) hb₁ hb₂
      abel_nf at hsum ⊢
      exact hsum
    | tmul x₂ y₂ =>
      have hpow : ∀ k : ℕ, ∀ w : L, (A.twist ^ (k + 1)) w = A.twist ((A.twist ^ k) w) := by
        intro k w; rw [pow_succ', mul_apply_eq_comp]
      have hcomm : ∀ k : ℕ, ∀ w : L, (A.twist ^ k) (A.twist w) = A.twist ((A.twist ^ k) w) := by
        intro k w; rw [← hpow, pow_succ, mul_apply_eq_comp]
      have hbrpow : ∀ k : ℕ, ∀ p q r : L,
          (A.twist ^ k) (A.bracket p q r) =
            A.bracket ((A.twist ^ k) p) ((A.twist ^ k) q) ((A.twist ^ k) r) := by
        intro k p q r
        induction k with
        | zero => simp
        | succ k ih =>
          simp only [hpow k, ih, A.map_bracket]
      simp only [ThreeHomLeibnizAlgebra.pairTwist_pow_tmul, pairL_tmul, pairMR_tmul,
        ThreeHomLeibnizAlgebra.pairBracket_tmul, ThreeHomLeibnizAlgebra.pairTwist_tmul,
        ThreeHomLeibnizAlgebra.pairAct_tmul, map_add, LinearMap.add_apply, LinearMap.comp_apply,
        hpow n x₁, hpow n y₁, hpow n x₂, hpow n y₂, hpow n z, hcomm n, hbrpow n]
      have hm := M.eq_3_2 ((A.twist ^ n) x₁) ((A.twist ^ n) y₁) ((A.twist ^ n) x₂)
        ((A.twist ^ n) z) (g y₂)
      have hr := M.eq_3_3 ((A.twist ^ n) x₁) ((A.twist ^ n) y₁) ((A.twist ^ n) y₂)
        ((A.twist ^ n) z) (g x₂)
      simp only [hg] at hm hr
      rw [← hm, ← hr]
      abel

lemma ThreeHomLeibnizRep.pairMR_pairMR_eq {A : ThreeHomLeibnizAlgebra K L}
    (M : ThreeHomLeibnizRep A V) (n : ℕ) (a b : L ⊗[K] L)
    {h h' : L →ₗ[K] V} (hh : ∀ w, M.twist (h w) = h' (A.twist w)) (z : L) :
    M.pairMR (n + 1) b (M.pairMR n a h) z +
        M.pairL ((A.pairTwist ^ (n + 1)) b) (M.pairMR n a h z) =
      M.pairMR n (A.pairTwist a) h' (A.pairAct b z) := by
  induction a using TensorProduct.inductionOn with
  | add a₁ a₂ ha₁ ha₂ =>
    simp only [map_add, LinearMap.add_apply] at ha₁ ha₂ ⊢
    rw [← ha₁, ← ha₂]
    abel
  | tmul x₁ y₁ =>
    induction b using TensorProduct.inductionOn with
    | add b₁ b₂ hb₁ hb₂ =>
      simp only [map_add, LinearMap.add_apply] at hb₁ hb₂ ⊢
      rw [← hb₁, ← hb₂]
      abel
    | tmul x₂ y₂ =>
      have hpow : ∀ k : ℕ, ∀ w : L, (A.twist ^ (k + 1)) w = A.twist ((A.twist ^ k) w) := by
        intro k w; rw [pow_succ', mul_apply_eq_comp]
      have hcomm : ∀ k : ℕ, ∀ w : L, (A.twist ^ k) (A.twist w) = A.twist ((A.twist ^ k) w) := by
        intro k w; rw [← hpow, pow_succ, mul_apply_eq_comp]
      have hbrpow : ∀ k : ℕ, ∀ p q r : L,
          (A.twist ^ k) (A.bracket p q r) =
            A.bracket ((A.twist ^ k) p) ((A.twist ^ k) q) ((A.twist ^ k) r) := by
        intro k p q r
        induction k with
        | zero => simp
        | succ k ih =>
          simp only [hpow k, ih, A.map_bracket]
      simp only [ThreeHomLeibnizAlgebra.pairTwist_pow_tmul, pairMR_tmul, pairL_tmul,
        ThreeHomLeibnizAlgebra.pairTwist_tmul, ThreeHomLeibnizAlgebra.pairAct_tmul,
        map_add, LinearMap.add_apply, hpow n, hcomm n, hbrpow n]
      have hm := M.eq_3_4 ((A.twist ^ n) x₁) ((A.twist ^ n) x₂) ((A.twist ^ n) y₂)
        ((A.twist ^ n) z) (h y₁)
      have hr := M.eq_3_5 ((A.twist ^ n) y₁) ((A.twist ^ n) x₂) ((A.twist ^ n) y₂)
        ((A.twist ^ n) z) (h x₁)
      simp only [hh] at hm hr
      calc
        (M.m (A.twist ((A.twist ^ n) x₂)) (M.m ((A.twist ^ n) x₁) (h y₁) ((A.twist ^ n) y₂))
              (A.twist ((A.twist ^ n) z)) +
            M.m (A.twist ((A.twist ^ n) x₂)) (M.r (h x₁) ((A.twist ^ n) y₁) ((A.twist ^ n) y₂))
              (A.twist ((A.twist ^ n) z))) +
          (M.r (M.m ((A.twist ^ n) x₁) (h y₁) ((A.twist ^ n) x₂)) (A.twist ((A.twist ^ n) y₂))
              (A.twist ((A.twist ^ n) z)) +
            M.r (M.r (h x₁) ((A.twist ^ n) y₁) ((A.twist ^ n) x₂)) (A.twist ((A.twist ^ n) y₂))
              (A.twist ((A.twist ^ n) z))) +
          (M.l (A.twist ((A.twist ^ n) x₂)) (A.twist ((A.twist ^ n) y₂))
              (M.m ((A.twist ^ n) x₁) (h y₁) ((A.twist ^ n) z)) +
            M.l (A.twist ((A.twist ^ n) x₂)) (A.twist ((A.twist ^ n) y₂))
              (M.r (h x₁) ((A.twist ^ n) y₁) ((A.twist ^ n) z)))
            = (M.r (M.m ((A.twist ^ n) x₁) (h y₁) ((A.twist ^ n) x₂)) (A.twist ((A.twist ^ n) y₂))
                (A.twist ((A.twist ^ n) z)) +
              M.m (A.twist ((A.twist ^ n) x₂)) (M.m ((A.twist ^ n) x₁) (h y₁) ((A.twist ^ n) y₂))
                (A.twist ((A.twist ^ n) z)) +
              M.l (A.twist ((A.twist ^ n) x₂)) (A.twist ((A.twist ^ n) y₂))
                (M.m ((A.twist ^ n) x₁) (h y₁) ((A.twist ^ n) z))) +
              (M.r (M.r (h x₁) ((A.twist ^ n) y₁) ((A.twist ^ n) x₂)) (A.twist ((A.twist ^ n) y₂))
                (A.twist ((A.twist ^ n) z)) +
              M.m (A.twist ((A.twist ^ n) x₂)) (M.r (h x₁) ((A.twist ^ n) y₁) ((A.twist ^ n) y₂))
                (A.twist ((A.twist ^ n) z)) +
              M.l (A.twist ((A.twist ^ n) x₂)) (A.twist ((A.twist ^ n) y₂))
                (M.r (h x₁) ((A.twist ^ n) y₁) ((A.twist ^ n) z))) := by abel
        _ = _ := by rw [hm, hr]

end PairTensorOps

/-! ### General `n`-cochains `TensorCochainN` and coboundary `tensorCoboundaryN` -/

namespace ThreeHomLeibnizRep

variable {K : Type u} {L : Type v} {V : Type w} [CommRing K]
  [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]
  {A : ThreeHomLeibnizAlgebra K L}

/-- General `(n + 1)`-cochains `C^{n+1}_{3HLei}(L, V)` (`n + 1 ≥ 1`) for an arbitrary
3-Hom-Leibniz algebra representation, modeled as multilinear maps on `n` tensor-pair slots
`L ⊗[K] L` plus one `L`-argument commuting with `(α̃^{⊗ n} ⊗ α)` and `β`. -/
noncomputable def TensorCochainN (M : ThreeHomLeibnizRep A V) (n : ℕ) :
    Submodule K (MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V)) where
  carrier :=
    {f | ∀ (p : Fin n → L ⊗[K] L) (z : L),
      M.twist (f p z) = f (fun i ↦ A.pairTwist (p i)) (A.twist z)}
  add_mem' {f g} hf hg p z := by simp [hf p z, hg p z]
  zero_mem' p z := by simp
  smul_mem' c {f} hf p z := by simp [hf p z]

lemma mem_tensorCochainN_iff (M : ThreeHomLeibnizRep A V) (n : ℕ)
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V)) :
    f ∈ M.TensorCochainN n ↔
      ∀ (p : Fin n → L ⊗[K] L) (z : L),
        M.twist (f p z) = f (fun i ↦ A.pairTwist (p i)) (A.twist z) := Iff.rfl

/-- Canonical linear equivalence `TensorCochainN 0 ≃ₗ[K] Cochain1`. -/
noncomputable def tensorCochainNZeroEquiv (M : ThreeHomLeibnizRep A V) :
    M.TensorCochainN 0 ≃ₗ[K] M.Cochain1 where
  toFun f := ⟨f.1 Fin.elim0, (M.mem_cochain1_iff _).mpr fun x ↦ by
    have h := f.2 Fin.elim0 x
    have h0 : (fun i : Fin 0 ↦ A.pairTwist (Fin.elim0 i)) = Fin.elim0 := by
      ext i; exact Fin.elim0 i
    rw [h0] at h; exact h⟩
  invFun f :=
    ⟨{ toFun := fun _ ↦ f.1
       map_update_add' := fun _ i ↦ Fin.elim0 i
       map_update_smul' := fun _ i ↦ Fin.elim0 i },
     fun _ z ↦ (M.mem_cochain1_iff f.1).mp f.2 z⟩
  left_inv f := by
    ext p z
    have hp : p = Fin.elim0 := by ext i; exact Fin.elim0 i
    subst hp; rfl
  right_inv f := by ext x; rfl
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

/-- Canonical linear equivalence `TensorCochainN 1 ≃ₗ[K] Cochain2`. -/
noncomputable def tensorCochainNOneEquiv (M : ThreeHomLeibnizRep A V) :
    M.TensorCochainN 1 ≃ₗ[K] M.Cochain2 where
  toFun f :=
    ⟨{ toFun := fun x ↦
        { toFun := fun y ↦ f.1 (fun _ ↦ x ⊗ₜ[K] y)
          map_add' := fun y₁ y₂ ↦ by
            have h := f.1.map_update_add (fun _ ↦ x ⊗ₜ[K] y₁) 0 (x ⊗ₜ[K] y₁) (x ⊗ₜ[K] y₂)
            have h1 : Function.update (fun _ : Fin 1 ↦ x ⊗ₜ[K] y₁) 0
                (x ⊗ₜ[K] y₁ + x ⊗ₜ[K] y₂) = fun _ ↦ x ⊗ₜ[K] (y₁ + y₂) := by
              ext i; fin_cases i; simp [TensorProduct.tmul_add]
            have h2 : Function.update (fun _ : Fin 1 ↦ x ⊗ₜ[K] y₁) 0 (x ⊗ₜ[K] y₁) =
                fun _ ↦ x ⊗ₜ[K] y₁ := by ext i; fin_cases i; rfl
            have h3 : Function.update (fun _ : Fin 1 ↦ x ⊗ₜ[K] y₁) 0 (x ⊗ₜ[K] y₂) =
                fun _ ↦ x ⊗ₜ[K] y₂ := by ext i; fin_cases i; rfl
            rw [h1, h2, h3] at h; exact h
          map_smul' := fun c y ↦ by
            have h := f.1.map_update_smul (fun _ ↦ x ⊗ₜ[K] y) 0 c (x ⊗ₜ[K] y)
            have h1 : Function.update (fun _ : Fin 1 ↦ x ⊗ₜ[K] y) 0 (c • (x ⊗ₜ[K] y)) =
                fun _ ↦ x ⊗ₜ[K] (c • y) := by
              ext i; fin_cases i; simp [TensorProduct.tmul_smul]
            have h2 : Function.update (fun _ : Fin 1 ↦ x ⊗ₜ[K] y) 0 (x ⊗ₜ[K] y) =
                fun _ ↦ x ⊗ₜ[K] y := by ext i; fin_cases i; rfl
            rw [h1, h2] at h; exact h }
       map_add' := fun x₁ x₂ ↦ by
         ext y z
         have h := f.1.map_update_add (fun _ ↦ x₁ ⊗ₜ[K] y) 0 (x₁ ⊗ₜ[K] y) (x₂ ⊗ₜ[K] y)
         have h1 : Function.update (fun _ : Fin 1 ↦ x₁ ⊗ₜ[K] y) 0
             (x₁ ⊗ₜ[K] y + x₂ ⊗ₜ[K] y) = fun _ ↦ (x₁ + x₂) ⊗ₜ[K] y := by
           ext i; fin_cases i; simp [TensorProduct.add_tmul]
         have h2 : Function.update (fun _ : Fin 1 ↦ x₁ ⊗ₜ[K] y) 0 (x₁ ⊗ₜ[K] y) =
             fun _ ↦ x₁ ⊗ₜ[K] y := by ext i; fin_cases i; rfl
         have h3 : Function.update (fun _ : Fin 1 ↦ x₁ ⊗ₜ[K] y) 0 (x₂ ⊗ₜ[K] y) =
             fun _ ↦ x₂ ⊗ₜ[K] y := by ext i; fin_cases i; rfl
         rw [h1, h2, h3] at h
         exact LinearMap.congr_fun h z
       map_smul' := fun c x ↦ by
         ext y z
         have h := f.1.map_update_smul (fun _ ↦ x ⊗ₜ[K] y) 0 c (x ⊗ₜ[K] y)
         have h1 : Function.update (fun _ : Fin 1 ↦ x ⊗ₜ[K] y) 0 (c • (x ⊗ₜ[K] y)) =
             fun _ ↦ (c • x) ⊗ₜ[K] y := by
           ext i; fin_cases i; simp [TensorProduct.smul_tmul']
         have h2 : Function.update (fun _ : Fin 1 ↦ x ⊗ₜ[K] y) 0 (x ⊗ₜ[K] y) =
             fun _ ↦ x ⊗ₜ[K] y := by ext i; fin_cases i; rfl
         rw [h1, h2] at h
         exact LinearMap.congr_fun h z },
     (M.mem_cochain2_iff _).mpr fun x y z ↦ f.2 (fun _ ↦ x ⊗ₜ[K] y) z⟩
  invFun f :=
    ⟨{ toFun := fun p ↦ TensorProduct.lift f.1 (p 0)
       map_update_add' := fun p i a b ↦ by
         obtain rfl : i = 0 := Subsingleton.elim i 0
         simp only [Function.update_self, map_add]
       map_update_smul' := fun p i c a ↦ by
         obtain rfl : i = 0 := Subsingleton.elim i 0
         simp only [Function.update_self, map_smul, RingHom.id_apply] },
     fun p z ↦ by
       suffices h : ∀ q : L ⊗[K] L,
           M.twist (TensorProduct.lift f.1 q z) =
             TensorProduct.lift f.1 (A.pairTwist q) (A.twist z) from h (p 0)
       intro q
       induction q using TensorProduct.inductionOn with
       | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
       | tmul x y =>
         simp only [TensorProduct.lift.tmul, ThreeHomLeibnizAlgebra.pairTwist_tmul]
         exact (M.mem_cochain2_iff f.1).mp f.2 x y z⟩
  left_inv f := by
    ext p z
    have hp : p = fun _ ↦ p 0 := by ext i; fin_cases i; rfl
    rw [hp]
    suffices h : ∀ q : L ⊗[K] L,
        TensorProduct.lift
          { toFun := fun x ↦
              { toFun := fun y ↦ f.1 (fun _ ↦ x ⊗ₜ[K] y)
                map_add' := fun y₁ y₂ ↦ by
                  have hadd := f.1.map_update_add (fun _ ↦ x ⊗ₜ[K] y₁) 0
                    (x ⊗ₜ[K] y₁) (x ⊗ₜ[K] y₂)
                  have h1 : Function.update (fun _ : Fin 1 ↦ x ⊗ₜ[K] y₁) 0
                      (x ⊗ₜ[K] y₁ + x ⊗ₜ[K] y₂) = fun _ ↦ x ⊗ₜ[K] (y₁ + y₂) := by
                    ext i; fin_cases i; simp [TensorProduct.tmul_add]
                  have h2 : Function.update (fun _ : Fin 1 ↦ x ⊗ₜ[K] y₁) 0 (x ⊗ₜ[K] y₁) =
                      fun _ ↦ x ⊗ₜ[K] y₁ := by ext i; fin_cases i; rfl
                  have h3 : Function.update (fun _ : Fin 1 ↦ x ⊗ₜ[K] y₁) 0 (x ⊗ₜ[K] y₂) =
                      fun _ ↦ x ⊗ₜ[K] y₂ := by ext i; fin_cases i; rfl
                  rw [h1, h2, h3] at hadd; exact hadd
                map_smul' := fun c y ↦ by
                  have hsmul := f.1.map_update_smul (fun _ ↦ x ⊗ₜ[K] y) 0 c (x ⊗ₜ[K] y)
                  have h1 : Function.update (fun _ : Fin 1 ↦ x ⊗ₜ[K] y) 0 (c • (x ⊗ₜ[K] y)) =
                      fun _ ↦ x ⊗ₜ[K] (c • y) := by
                    ext i; fin_cases i; simp [TensorProduct.tmul_smul]
                  have h2 : Function.update (fun _ : Fin 1 ↦ x ⊗ₜ[K] y) 0 (x ⊗ₜ[K] y) =
                      fun _ ↦ x ⊗ₜ[K] y := by ext i; fin_cases i; rfl
                  rw [h1, h2] at hsmul; exact hsmul }
            map_add' := fun x₁ x₂ ↦ by
              ext y z'
              have hadd := f.1.map_update_add (fun _ ↦ x₁ ⊗ₜ[K] y) 0 (x₁ ⊗ₜ[K] y) (x₂ ⊗ₜ[K] y)
              have h1 : Function.update (fun _ : Fin 1 ↦ x₁ ⊗ₜ[K] y) 0
                  (x₁ ⊗ₜ[K] y + x₂ ⊗ₜ[K] y) = fun _ ↦ (x₁ + x₂) ⊗ₜ[K] y := by
                ext i; fin_cases i; simp [TensorProduct.add_tmul]
              have h2 : Function.update (fun _ : Fin 1 ↦ x₁ ⊗ₜ[K] y) 0 (x₁ ⊗ₜ[K] y) =
                  fun _ ↦ x₁ ⊗ₜ[K] y := by ext i; fin_cases i; rfl
              have h3 : Function.update (fun _ : Fin 1 ↦ x₁ ⊗ₜ[K] y) 0 (x₂ ⊗ₜ[K] y) =
                  fun _ ↦ x₂ ⊗ₜ[K] y := by ext i; fin_cases i; rfl
              rw [h1, h2, h3] at hadd
              exact LinearMap.congr_fun hadd z'
            map_smul' := fun c x ↦ by
              ext y z'
              have hsmul := f.1.map_update_smul (fun _ ↦ x ⊗ₜ[K] y) 0 c (x ⊗ₜ[K] y)
              have h1 : Function.update (fun _ : Fin 1 ↦ x ⊗ₜ[K] y) 0 (c • (x ⊗ₜ[K] y)) =
                  fun _ ↦ (c • x) ⊗ₜ[K] y := by
                ext i; fin_cases i; simp [TensorProduct.smul_tmul']
              have h2 : Function.update (fun _ : Fin 1 ↦ x ⊗ₜ[K] y) 0 (x ⊗ₜ[K] y) =
                  fun _ ↦ x ⊗ₜ[K] y := by ext i; fin_cases i; rfl
              rw [h1, h2] at hsmul
              exact LinearMap.congr_fun hsmul z' } q z =
          f.1 (fun _ ↦ q) z from h (p 0)
    intro q
    induction q using TensorProduct.inductionOn with
    | add u v hu hv =>
      have hadd := f.1.map_update_add (fun _ ↦ u) 0 u v
      have h1 : Function.update (fun _ : Fin 1 ↦ u) 0 (u + v) = fun _ ↦ u + v := by
        ext i; fin_cases i; rfl
      have h2 : Function.update (fun _ : Fin 1 ↦ u) 0 u = fun _ ↦ u := by
        ext i; fin_cases i; rfl
      have h3 : Function.update (fun _ : Fin 1 ↦ u) 0 v = fun _ ↦ v := by
        ext i; fin_cases i; rfl
      rw [h1, h2, h3] at hadd
      simp only [map_add, LinearMap.add_apply] at hu hv ⊢
      rw [hu, hv, hadd, LinearMap.add_apply]
    | tmul x y => simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
  right_inv f := by ext x y z; simp [TensorProduct.lift.tmul]
  map_add' _ _ := by ext x y z; rfl
  map_smul' _ _ := by ext x y z; rfl

/-! ### General degree-`n` coboundary `tensorCoboundaryN` and `δ² = 0` -/

private noncomputable def tensorCoboundaryTerm1 (_M : ThreeHomLeibnizRep A V) (n : ℕ)
    (j k : Fin (n + 1)) (hjk : j < k)
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V)) :
    MultilinearMap (RingHom.id K) (fun _ : Fin (n + 1) ↦ L ⊗[K] L) (L →ₗ[K] V) :=
  let k' : Fin n := k.pred (Fin.ne_zero_of_lt hjk)
  have hk' : j.succAbove k' = k := succAbove_pred_of_lt hjk
  { toFun := fun p ↦
      ((-1 : ℤ) ^ (j.1 + 1)) •
        ((f (Function.update (fun i ↦ A.pairTwist (p (j.succAbove i))) k'
            (A.pairBracket (p j) (p k)))).comp A.twist)
    map_update_add' := fun p m a b ↦ by
      by_cases hmj : m = j
      · have hbase : ∀ x : L ⊗[K] L,
            Function.update (fun i ↦ A.pairTwist ((Function.update p m x) (j.succAbove i)))
                k' (A.pairBracket ((Function.update p m x) j) ((Function.update p m x) k)) =
              Function.update (fun i ↦ A.pairTwist (p (j.succAbove i))) k'
                (A.pairBracket x (p k)) := by
          intro x; ext i
          by_cases hik : i = k'
          · subst hik
            simp only [Function.update_self, hmj, Function.update_of_ne (ne_of_gt hjk)]
          · simp only [Function.update_of_ne hik, hmj,
              Function.update_of_ne (Fin.succAbove_ne j i)]
        rw [hbase (a + b), hbase a, hbase b]
        simp only [map_add, LinearMap.add_apply, MultilinearMap.map_update_add]
        ext z
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply, smul_add]
      · by_cases hmk : m = k
        · have hbase : ∀ x : L ⊗[K] L,
              Function.update (fun i ↦ A.pairTwist ((Function.update p m x) (j.succAbove i)))
                  k' (A.pairBracket ((Function.update p m x) j) ((Function.update p m x) k)) =
                Function.update (fun i ↦ A.pairTwist (p (j.succAbove i))) k'
                  (A.pairBracket (p j) x) := by
            intro x; ext i
            by_cases hik : i = k'
            · subst hik
              simp only [Function.update_self, hmk, Function.update_of_ne (ne_of_lt hjk)]
            · have hne : j.succAbove i ≠ m := by
                intro h
                apply hik
                exact Fin.succAbove_right_injective (h.trans (hmk.trans hk'.symm))
              simp only [Function.update_of_ne hik, Function.update_of_ne hne]
          rw [hbase (a + b), hbase a, hbase b]
          simp only [map_add, MultilinearMap.map_update_add]
          ext z
          simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply, smul_add]
        · obtain ⟨m', hm'⟩ := Fin.exists_succAbove_eq hmj
          have hm'k' : m' ≠ k' := by
            intro h; apply hmk; rw [← hm', h, hk']
          have hbase : ∀ x : L ⊗[K] L,
              Function.update (fun i ↦ A.pairTwist ((Function.update p m x) (j.succAbove i)))
                  k' (A.pairBracket ((Function.update p m x) j) ((Function.update p m x) k)) =
                Function.update
                  (Function.update (fun i ↦ A.pairTwist (p (j.succAbove i))) k'
                    (A.pairBracket (p j) (p k)))
                  m' (A.pairTwist x) := by
            intro x; ext i
            by_cases hik : i = k'
            · subst hik
              simp only [Function.update_self, Function.update_of_ne hm'k'.symm,
                Function.update_of_ne (Ne.symm hmj), Function.update_of_ne (Ne.symm hmk)]
            · by_cases him : i = m'
              · subst him
                simp only [Function.update_of_ne hik, Function.update_self, hm']
              · have hne : j.succAbove i ≠ m := by
                  intro h; apply him; exact Fin.succAbove_right_injective (h.trans hm'.symm)
                simp only [Function.update_of_ne hik, Function.update_of_ne him,
                  Function.update_of_ne hne]
          rw [hbase (a + b), hbase a, hbase b]
          simp only [map_add, MultilinearMap.map_update_add]
          ext z
          simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply, smul_add]
    map_update_smul' := fun p m c a ↦ by
      by_cases hmj : m = j
      · have hbase : ∀ x : L ⊗[K] L,
            Function.update (fun i ↦ A.pairTwist ((Function.update p m x) (j.succAbove i)))
                k' (A.pairBracket ((Function.update p m x) j) ((Function.update p m x) k)) =
              Function.update (fun i ↦ A.pairTwist (p (j.succAbove i))) k'
                (A.pairBracket x (p k)) := by
          intro x; ext i
          by_cases hik : i = k'
          · subst hik
            simp only [Function.update_self, hmj, Function.update_of_ne (ne_of_gt hjk)]
          · simp only [Function.update_of_ne hik, hmj,
              Function.update_of_ne (Fin.succAbove_ne j i)]
        rw [hbase (c • a), hbase a]
        simp only [map_smul, LinearMap.smul_apply, MultilinearMap.map_update_smul,
          RingHom.id_apply]
        ext z
        simp only [LinearMap.smul_apply, LinearMap.comp_apply]
        exact smul_comm _ c _
      · by_cases hmk : m = k
        · have hbase : ∀ x : L ⊗[K] L,
              Function.update (fun i ↦ A.pairTwist ((Function.update p m x) (j.succAbove i)))
                  k' (A.pairBracket ((Function.update p m x) j) ((Function.update p m x) k)) =
                Function.update (fun i ↦ A.pairTwist (p (j.succAbove i))) k'
                  (A.pairBracket (p j) x) := by
            intro x; ext i
            by_cases hik : i = k'
            · subst hik
              simp only [Function.update_self, hmk, Function.update_of_ne (ne_of_lt hjk)]
            · have hne : j.succAbove i ≠ m := by
                intro h; apply hik
                exact Fin.succAbove_right_injective (h.trans (hmk.trans hk'.symm))
              simp only [Function.update_of_ne hik, Function.update_of_ne hne]
          rw [hbase (c • a), hbase a]
          simp only [map_smul, MultilinearMap.map_update_smul, RingHom.id_apply]
          ext z
          simp only [LinearMap.smul_apply, LinearMap.comp_apply]
          exact smul_comm _ c _
        · obtain ⟨m', hm'⟩ := Fin.exists_succAbove_eq hmj
          have hm'k' : m' ≠ k' := by
            intro h; apply hmk; rw [← hm', h, hk']
          have hbase : ∀ x : L ⊗[K] L,
              Function.update (fun i ↦ A.pairTwist ((Function.update p m x) (j.succAbove i)))
                  k' (A.pairBracket ((Function.update p m x) j) ((Function.update p m x) k)) =
                Function.update
                  (Function.update (fun i ↦ A.pairTwist (p (j.succAbove i))) k'
                    (A.pairBracket (p j) (p k)))
                  m' (A.pairTwist x) := by
            intro x; ext i
            by_cases hik : i = k'
            · subst hik
              simp only [Function.update_self, Function.update_of_ne hm'k'.symm,
                Function.update_of_ne (Ne.symm hmj), Function.update_of_ne (Ne.symm hmk)]
            · by_cases him : i = m'
              · subst him
                simp only [Function.update_of_ne hik, Function.update_self, hm']
              · have hne : j.succAbove i ≠ m := by
                  intro h; apply him; exact Fin.succAbove_right_injective (h.trans hm'.symm)
                simp only [Function.update_of_ne hik, Function.update_of_ne him,
                  Function.update_of_ne hne]
          rw [hbase (c • a), hbase a]
          simp only [map_smul, MultilinearMap.map_update_smul, RingHom.id_apply]
          ext z
          simp only [LinearMap.smul_apply, LinearMap.comp_apply]
          exact smul_comm _ c _ }

private noncomputable def tensorCoboundaryTerm2 (_M : ThreeHomLeibnizRep A V) (n : ℕ)
    (j : Fin (n + 1))
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V)) :
    MultilinearMap (RingHom.id K) (fun _ : Fin (n + 1) ↦ L ⊗[K] L) (L →ₗ[K] V) where
  toFun p :=
    ((-1 : ℤ) ^ (j.1 + 1)) •
      ((f (fun i ↦ A.pairTwist (p (j.succAbove i)))).comp (A.pairAct (p j)))
  map_update_add' p m a b := by
    by_cases hmj : m = j
    · have harg : ∀ x : L ⊗[K] L,
          (fun i ↦ A.pairTwist ((Function.update p m x) (j.succAbove i))) =
            fun i ↦ A.pairTwist (p (j.succAbove i)) := by
        intro x; ext i; simp only [hmj, Function.update_of_ne (Fin.succAbove_ne j i)]
      rw [harg (a + b), harg a, harg b]
      ext z
      simp only [hmj, Function.update_self, map_add, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, smul_add]
    · obtain ⟨m', hm'⟩ := Fin.exists_succAbove_eq hmj
      have harg : ∀ x : L ⊗[K] L,
          (fun i ↦ A.pairTwist ((Function.update p m x) (j.succAbove i))) =
            Function.update (fun i ↦ A.pairTwist (p (j.succAbove i))) m' (A.pairTwist x) := by
        intro x; ext i
        by_cases him : i = m'
        · subst him; simp only [hm', Function.update_self]
        · have hne : j.succAbove i ≠ m := by
            intro h; apply him; exact Fin.succAbove_right_injective (h.trans hm'.symm)
          simp only [Function.update_of_ne him, Function.update_of_ne hne]
      rw [harg (a + b), harg a, harg b]
      simp only [Function.update_of_ne (Ne.symm hmj), map_add, MultilinearMap.map_update_add]
      ext z
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply, smul_add]
  map_update_smul' p m c a := by
    by_cases hmj : m = j
    · have harg : ∀ x : L ⊗[K] L,
          (fun i ↦ A.pairTwist ((Function.update p m x) (j.succAbove i))) =
            fun i ↦ A.pairTwist (p (j.succAbove i)) := by
        intro x; ext i; simp only [hmj, Function.update_of_ne (Fin.succAbove_ne j i)]
      rw [harg (c • a), harg a]
      ext z
      simp only [hmj, Function.update_self, map_smul, LinearMap.smul_apply, LinearMap.comp_apply,
        RingHom.id_apply]
      exact smul_comm _ c _
    · obtain ⟨m', hm'⟩ := Fin.exists_succAbove_eq hmj
      have harg : ∀ x : L ⊗[K] L,
          (fun i ↦ A.pairTwist ((Function.update p m x) (j.succAbove i))) =
            Function.update (fun i ↦ A.pairTwist (p (j.succAbove i))) m' (A.pairTwist x) := by
        intro x; ext i
        by_cases him : i = m'
        · subst him; simp only [hm', Function.update_self]
        · have hne : j.succAbove i ≠ m := by
            intro h; apply him; exact Fin.succAbove_right_injective (h.trans hm'.symm)
          simp only [Function.update_of_ne him, Function.update_of_ne hne]
      rw [harg (c • a), harg a]
      simp only [Function.update_of_ne (Ne.symm hmj), map_smul, MultilinearMap.map_update_smul,
        RingHom.id_apply]
      ext z
      simp only [LinearMap.smul_apply, LinearMap.comp_apply]
      exact smul_comm _ c _

private noncomputable def tensorCoboundaryTerm3 (M : ThreeHomLeibnizRep A V) (n : ℕ)
    (j : Fin (n + 1))
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V)) :
    MultilinearMap (RingHom.id K) (fun _ : Fin (n + 1) ↦ L ⊗[K] L) (L →ₗ[K] V) where
  toFun p :=
    ((-1 : ℤ) ^ (j.1 + 2)) •
      ((M.pairL ((A.pairTwist ^ n) (p j))).comp (f (j.removeNth p)))
  map_update_add' p m a b := by
    by_cases hmj : m = j
    · have harg : ∀ x : L ⊗[K] L, j.removeNth (Function.update p m x) = j.removeNth p := by
        intro x; ext i
        simp only [Fin.removeNth_apply, hmj, Function.update_of_ne (Fin.succAbove_ne j i)]
      rw [harg (a + b), harg a, harg b]
      ext z
      simp only [hmj, Function.update_self, map_add, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, smul_add]
    · obtain ⟨m', hm'⟩ := Fin.exists_succAbove_eq hmj
      have harg : ∀ x : L ⊗[K] L,
          j.removeNth (Function.update p m x) = Function.update (j.removeNth p) m' x := by
        intro x; ext i
        by_cases him : i = m'
        · subst him; simp only [Fin.removeNth_apply, hm', Function.update_self]
        · have hne : j.succAbove i ≠ m := by
            intro h; apply him; exact Fin.succAbove_right_injective (h.trans hm'.symm)
          simp only [Fin.removeNth_apply, Function.update_of_ne him, Function.update_of_ne hne]
      rw [harg (a + b), harg a, harg b]
      simp only [Function.update_of_ne (Ne.symm hmj), MultilinearMap.map_update_add]
      ext z
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        smul_add]
  map_update_smul' p m c a := by
    by_cases hmj : m = j
    · have harg : ∀ x : L ⊗[K] L, j.removeNth (Function.update p m x) = j.removeNth p := by
        intro x; ext i
        simp only [Fin.removeNth_apply, hmj, Function.update_of_ne (Fin.succAbove_ne j i)]
      rw [harg (c • a), harg a]
      ext z
      simp only [hmj, Function.update_self, map_smul, LinearMap.smul_apply, LinearMap.comp_apply,
        RingHom.id_apply]
      exact smul_comm _ c _
    · obtain ⟨m', hm'⟩ := Fin.exists_succAbove_eq hmj
      have harg : ∀ x : L ⊗[K] L,
          j.removeNth (Function.update p m x) = Function.update (j.removeNth p) m' x := by
        intro x; ext i
        by_cases him : i = m'
        · subst him; simp only [Fin.removeNth_apply, hm', Function.update_self]
        · have hne : j.succAbove i ≠ m := by
            intro h; apply him; exact Fin.succAbove_right_injective (h.trans hm'.symm)
          simp only [Fin.removeNth_apply, Function.update_of_ne him, Function.update_of_ne hne]
      rw [harg (c • a), harg a]
      simp only [Function.update_of_ne (Ne.symm hmj), MultilinearMap.map_update_smul]
      ext z
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, RingHom.id_apply]
      exact smul_comm _ c _

private noncomputable def tensorCoboundaryTerm4 (M : ThreeHomLeibnizRep A V) (n : ℕ)
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V)) :
    MultilinearMap (RingHom.id K) (fun _ : Fin (n + 1) ↦ L ⊗[K] L) (L →ₗ[K] V) where
  toFun p :=
    ((-1 : ℤ) ^ (n + 2)) •
      M.pairMR n (p (Fin.last n)) (f (fun i : Fin n ↦ p i.castSucc))
  map_update_add' p m a b := by
    by_cases hml : m = Fin.last n
    · have harg : ∀ x : L ⊗[K] L,
          (fun i : Fin n ↦ (Function.update p m x) i.castSucc) =
            fun i : Fin n ↦ p i.castSucc := by
        intro x; ext i; exact Function.update_of_ne (hml ▸ (Fin.castSucc_lt_last i).ne) _ _
      rw [harg (a + b), harg a, harg b]
      ext z
      simp only [hml, Function.update_self, map_add, LinearMap.add_apply, LinearMap.smul_apply,
        smul_add]
    · let m' : Fin n := m.castPred hml
      have harg : ∀ x : L ⊗[K] L,
          (fun i : Fin n ↦ (Function.update p m x) i.castSucc) =
            Function.update (fun i : Fin n ↦ p i.castSucc) m' x := by
        intro x; ext i
        by_cases him : i = m'
        · subst him; simp only [m', Fin.castSucc_castPred, Function.update_self]
        · have hne : i.castSucc ≠ m := by
            intro h; apply him
            exact Fin.castSucc_injective n (h.trans (Fin.castSucc_castPred m hml).symm)
          simp only [Function.update_of_ne him, Function.update_of_ne hne]
      rw [harg (a + b), harg a, harg b]
      simp only [Function.update_of_ne (Ne.symm hml), MultilinearMap.map_update_add]
      ext z
      simp only [map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_add]
  map_update_smul' p m c a := by
    by_cases hml : m = Fin.last n
    · have harg : ∀ x : L ⊗[K] L,
          (fun i : Fin n ↦ (Function.update p m x) i.castSucc) =
            fun i : Fin n ↦ p i.castSucc := by
        intro x; ext i; exact Function.update_of_ne (hml ▸ (Fin.castSucc_lt_last i).ne) _ _
      rw [harg (c • a), harg a]
      ext z
      simp only [hml, Function.update_self, map_smul, LinearMap.smul_apply, RingHom.id_apply]
      exact smul_comm _ c _
    · let m' : Fin n := m.castPred hml
      have harg : ∀ x : L ⊗[K] L,
          (fun i : Fin n ↦ (Function.update p m x) i.castSucc) =
            Function.update (fun i : Fin n ↦ p i.castSucc) m' x := by
        intro x; ext i
        by_cases him : i = m'
        · subst him; simp only [m', Fin.castSucc_castPred, Function.update_self]
        · have hne : i.castSucc ≠ m := by
            intro h; apply him
            exact Fin.castSucc_injective n (h.trans (Fin.castSucc_castPred m hml).symm)
          simp only [Function.update_of_ne him, Function.update_of_ne hne]
      rw [harg (c • a), harg a]
      simp only [Function.update_of_ne (Ne.symm hml), MultilinearMap.map_update_smul]
      ext z
      simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]
      exact smul_comm _ c _

private noncomputable def tensorCoboundaryRaw (M : ThreeHomLeibnizRep A V) (n : ℕ)
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V)) :
    MultilinearMap (RingHom.id K) (fun _ : Fin (n + 1) ↦ L ⊗[K] L) (L →ₗ[K] V) :=
  (∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
      if hjk : j < k then M.tensorCoboundaryTerm1 n j k hjk f else 0) +
    (∑ j : Fin (n + 1), M.tensorCoboundaryTerm2 n j f) +
    (∑ j : Fin (n + 1), M.tensorCoboundaryTerm3 n j f) +
    M.tensorCoboundaryTerm4 n f

private lemma tensorCoboundaryRaw_apply (M : ThreeHomLeibnizRep A V) (n : ℕ)
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V))
    (p : Fin (n + 1) → L ⊗[K] L) (z : L) :
    M.tensorCoboundaryRaw n f p z =
      (∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        if hjk : j < k then
          ((-1 : ℤ) ^ (j.1 + 1)) •
            f (Function.update (fun i ↦ A.pairTwist (p (j.succAbove i)))
                (k.pred (Fin.ne_zero_of_lt hjk)) (A.pairBracket (p j) (p k))) (A.twist z)
        else 0) +
      (∑ j : Fin (n + 1),
        ((-1 : ℤ) ^ (j.1 + 1)) •
          f (fun i ↦ A.pairTwist (p (j.succAbove i))) (A.pairAct (p j) z)) +
      (∑ j : Fin (n + 1),
        ((-1 : ℤ) ^ (j.1 + 2)) •
          M.pairL ((A.pairTwist ^ n) (p j)) (f (j.removeNth p) z)) +
      ((-1 : ℤ) ^ (n + 2)) •
        M.pairMR n (p (Fin.last n)) (f (fun i : Fin n ↦ p i.castSucc)) z := by
  simp only [tensorCoboundaryRaw, _root_.add_apply, _root_.sum_apply, LinearMap.add_apply,
    LinearMap.sum_apply, tensorCoboundaryTerm2, tensorCoboundaryTerm3, tensorCoboundaryTerm4,
    MultilinearMap.coe_mk]
  congr 1
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hjk : j < k <;> simp [hjk, tensorCoboundaryTerm1]

private lemma tensorCoboundaryRaw_add (M : ThreeHomLeibnizRep A V) (n : ℕ)
    (f g : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V)) :
    M.tensorCoboundaryRaw n (f + g) =
      M.tensorCoboundaryRaw n f + M.tensorCoboundaryRaw n g := by
  ext p z
  simp only [tensorCoboundaryRaw_apply, _root_.add_apply, LinearMap.add_apply,
    map_add, smul_add, Finset.sum_add_distrib]
  have h1 :
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        if hxy : x < y then
          ((-1 : ℤ) ^ (x.1 + 1)) •
            f (Function.update (fun i ↦ A.pairTwist (p (x.succAbove i)))
                (y.pred (Fin.ne_zero_of_lt hxy)) (A.pairBracket (p x) (p y))) (A.twist z) +
          ((-1 : ℤ) ^ (x.1 + 1)) •
            g (Function.update (fun i ↦ A.pairTwist (p (x.succAbove i)))
                (y.pred (Fin.ne_zero_of_lt hxy)) (A.pairBracket (p x) (p y))) (A.twist z)
        else 0) =
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        if hxy : x < y then
          ((-1 : ℤ) ^ (x.1 + 1)) •
            f (Function.update (fun i ↦ A.pairTwist (p (x.succAbove i)))
                (y.pred (Fin.ne_zero_of_lt hxy)) (A.pairBracket (p x) (p y))) (A.twist z)
        else 0) +
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        if hxy : x < y then
          ((-1 : ℤ) ^ (x.1 + 1)) •
            g (Function.update (fun i ↦ A.pairTwist (p (x.succAbove i)))
                (y.pred (Fin.ne_zero_of_lt hxy)) (A.pairBracket (p x) (p y))) (A.twist z)
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x < y <;> simp [hxy]
  rw [h1]
  abel

private lemma tensorCoboundaryRaw_smul (M : ThreeHomLeibnizRep A V) (n : ℕ) (c : K)
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V)) :
    M.tensorCoboundaryRaw n (c • f) = c • M.tensorCoboundaryRaw n f := by
  ext p z
  simp only [tensorCoboundaryRaw_apply, _root_.smul_apply, LinearMap.smul_apply,
    map_smul, smul_add, Finset.smul_sum]
  congr 1
  · congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hxy : x < y
        · simp only [hxy, ↓reduceDIte]
          exact smul_comm _ c _
        · simp only [hxy, ↓reduceDIte, smul_zero]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        exact smul_comm _ c _
    · refine Finset.sum_congr rfl fun x _ ↦ smul_comm _ c _
  · exact smul_comm _ c _

private lemma tensorCoboundaryRaw_mem (M : ThreeHomLeibnizRep A V) (n : ℕ)
    {f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V)}
    (hf : f ∈ M.TensorCochainN n) :
    M.tensorCoboundaryRaw n f ∈ M.TensorCochainN (n + 1) := by
  intro p z
  simp only [tensorCoboundaryRaw_apply, map_add, map_sum, map_zsmul]
  congr 1
  · congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hjk : j < k
        · simp only [hjk, ↓reduceDIte, map_zsmul]
          congr 1
          rw [hf]
          congr 1
          refine congrArg (fun q ↦ f q) ?_
          ext i
          by_cases hik : i = k.pred (Fin.ne_zero_of_lt hjk)
          · subst hik
            simp only [Function.update_self, ThreeHomLeibnizAlgebra.pairTwist_pairBracket]
          · simp only [Function.update_of_ne hik]
        · simp [hjk]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hf, ThreeHomLeibnizAlgebra.twist_pairAct]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [M.twist_pairL, hf]
      have hpow : ∀ w : L ⊗[K] L,
          A.pairTwist ((A.pairTwist ^ n) w) = (A.pairTwist ^ n) (A.pairTwist w) :=
        fun w ↦ by
          rw [← mul_apply_eq_comp A.pairTwist (A.pairTwist ^ n) w, ← pow_succ', pow_succ,
            mul_apply_eq_comp (A.pairTwist ^ n) A.pairTwist w]
      rw [hpow (p j)]
      rfl
  · congr 1
    exact M.twist_pairMR n (p (Fin.last n)) (fun w ↦ hf (fun i ↦ p i.castSucc) w) z

/-- The degree-`(n + 1)` coboundary operator `δ : C^{n+1}_{3HLei}(L, V) →ₗ C^{n+2}_{3HLei}(L, V)`
on general 3-Hom-Leibniz tensor cochains. -/
noncomputable def tensorCoboundaryN (M : ThreeHomLeibnizRep A V) (n : ℕ) :
    M.TensorCochainN n →ₗ[K] M.TensorCochainN (n + 1) where
  toFun f := ⟨M.tensorCoboundaryRaw n f.1, M.tensorCoboundaryRaw_mem n f.2⟩
  map_add' f g := Subtype.ext (M.tensorCoboundaryRaw_add n f.1 g.1)
  map_smul' c f := Subtype.ext (M.tensorCoboundaryRaw_smul n c f.1)

lemma tensorCoboundaryN_apply (M : ThreeHomLeibnizRep A V) (n : ℕ)
    (f : M.TensorCochainN n) (p : Fin (n + 1) → L ⊗[K] L) (z : L) :
    (M.tensorCoboundaryN n f).1 p z =
      (∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        if hjk : j < k then
          ((-1 : ℤ) ^ (j.1 + 1)) •
            f.1 (Function.update (fun i ↦ A.pairTwist (p (j.succAbove i)))
                (k.pred (Fin.ne_zero_of_lt hjk)) (A.pairBracket (p j) (p k))) (A.twist z)
        else 0) +
      (∑ j : Fin (n + 1),
        ((-1 : ℤ) ^ (j.1 + 1)) •
          f.1 (fun i ↦ A.pairTwist (p (j.succAbove i))) (A.pairAct (p j) z)) +
      (∑ j : Fin (n + 1),
        ((-1 : ℤ) ^ (j.1 + 2)) •
          M.pairL ((A.pairTwist ^ n) (p j)) (f.1 (j.removeNth p) z)) +
      ((-1 : ℤ) ^ (n + 2)) •
        M.pairMR n (p (Fin.last n)) (f.1 (fun i : Fin n ↦ p i.castSucc)) z :=
  M.tensorCoboundaryRaw_apply n f.1 p z

/-- Under `tensorCochainNZeroEquiv` and `tensorCochainNOneEquiv`, `tensorCoboundaryN 0` agrees
with `coboundary1`. -/
lemma tensorCoboundaryN_zero_eq (M : ThreeHomLeibnizRep A V) (f : M.TensorCochainN 0) :
    M.tensorCochainNOneEquiv (M.tensorCoboundaryN 0 f) =
      M.coboundary1 (M.tensorCochainNZeroEquiv f) := by
  ext x y z
  have hempty : ∀ q : Fin 0 → L ⊗[K] L, q = Fin.elim0 := fun q ↦ funext fun i ↦ Fin.elim0 i
  simp only [tensorCochainNOneEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    tensorCoboundaryN_apply, Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    not_lt_zero, ↓reduceDIte, Finset.sum_singleton, Finset.sum_const_zero, zero_add,
    Fin.val_eq_zero, pow_one, neg_smul, one_smul, ThreeHomLeibnizAlgebra.pairAct_tmul,
    even_two, Even.neg_pow, one_pow, pow_zero, pairMR_tmul, smul_add, coboundary1_apply,
    tensorCochainNZeroEquiv, hempty]
  abel

end ThreeHomLeibnizRep

end Papers.arxiv_2307_00961


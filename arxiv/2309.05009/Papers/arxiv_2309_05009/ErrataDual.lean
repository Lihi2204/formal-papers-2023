module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "Dual of the Hopf Algebra
   Consisting of the Adjacency Matrices", arXiv:2309.05009 (v1),
   https://arxiv.org/abs/2309.05009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05009/README.md.
-/

public import Papers.arxiv_2309_05009.ErrataHopfLit
public import Papers.arxiv_2309_05009.InsertionBialgebra

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Source Discrepancies in Section 4 (`arXiv:2309.05009v1`, Dual Coproduct and Product)

Formalizes standard-Lean-axioms-only counterexamples for the Section 4.1–4.2 discrepancies of
Zhou Mai (`arXiv:2309.05009v1`):

7.  **Proposition 4.1 / Equation (4.2)** (`main.tex`:3214–3228): unweighted subset formula
    overcounts repeated connected components (`2 ≠ 1` on `K₂ ⊕ K₂` at `f_{K₂} ⊗ f_{K₂}` in
    `erratum_prop_4_1_eq_4_2_K2_sq`).
8a. **Proposition 4.2 / Equation (4.4)** (`main.tex`:3330–3388): omitting automorphism counts
    `|Aut(-)|` gives `1 ≠ 2` at `{K₂ ⊕ K₂}` and `4 ≠ 2` at `{P₃}` in `f_{K₂} * f_{K₂}`
    (`erratum_prop_4_2_eq_4_4_K2`).
8b. **Theorem 4.1 / Equation (4.5)** (`main.tex`:3393–3503): omitting `|Aut(-)|` gives `1 ≠ 3` at
    `{K₂ ⊕ K₂ ⊕ K₂}` in `f_{K₂ ⊕ K₂} * f_{K₂}` (`erratum_thm_4_1_eq_4_5_K2_sq`).
8c. **Proposition 4.3 / Equation (4.8)** (`main.tex`:3963–3981): the unscaled linear map
    `{M} ↦ f_{\{M\}}` fails multiplicativity (`1 ≠ 2` at `{K₂} * {K₂}` on `{K₂ ⊕ K₂}`) and is
    not an algebra homomorphism (`erratum_prop_4_3_eq_4_8_unscaled_not_mul`).
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators TensorProduct

/-! ### Exact automorphism counts for `K₂`, `P₃`, `K₂ ⊕ K₂`, and `K₂ ⊕ K₂ ⊕ K₂` -/

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private noncomputable def adjK2AutEquiv : SymMat.Aut adjK2 ≃ Equiv.Perm (Fin 2) where
  toFun φ := φ.toEquiv
  invFun π := ⟨π, fun i j ↦ by simp [adjK2_mat, π.injective.ne_iff]⟩
  left_inv φ := by ext x; rfl
  right_inv π := by ext x; rfl

lemma adjK2_autCard : adjK2.autCard = 2 := by
  rw [← card_matrixIso_eq_autCard ⟨MatrixIso.refl adjK2⟩, Fintype.card_congr adjK2AutEquiv,
    Fintype.card_perm, Fintype.card_fin]
  decide

@[simp]
lemma classK2_autCard : classK2.autCard = 2 := by
  rw [classK2_def, AdjClass.autCard_ofSymMat, adjK2_autCard]

lemma pow_classK2_autCard {k : ℕ} (hk : 1 ≤ k) :
    (classK2 ^ k).autCard = Nat.factorial k * 2 ^ k := by
  classical
  let cK2 : ConnClass := ⟨classK2, classK2_isConn⟩
  have hμ : Multiplicative.toAdd (AdjClass.decompMulEquiv (classK2 ^ k)) =
      Finsupp.single cK2 k := by
    change Multiplicative.toAdd (AdjClass.decompMulEquiv (cK2.1 ^ k)) = _
    rw [map_pow, toAdd_pow, cK2.2.decompMulEquiv_apply, toAdd_ofAdd, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  have hsupp : (Multiplicative.toAdd (AdjClass.decompMulEquiv (classK2 ^ k))).support =
      {cK2} := by
    rw [hμ]
    ext a
    simp [show k ≠ 0 by omega]
  have h := autCard_eq_prod_factorial (classK2 ^ k)
  dsimp only at h
  rw [h, hsupp, Finset.prod_singleton, hμ, Finsupp.single_eq_same]
  change Nat.factorial k * classK2.autCard ^ k = Nat.factorial k * 2 ^ k
  rw [classK2_autCard]

lemma classK2_sq_autCard : (classK2 * classK2).autCard = 8 := by
  have h := pow_classK2_autCard (k := 2) (by omega)
  rw [pow_two] at h
  exact h.trans (by decide)

lemma classK2_cube_autCard : (classK2 * classK2 * classK2).autCard = 48 := by
  have h := pow_classK2_autCard (k := 3) (by omega)
  rw [pow_succ, pow_two] at h
  exact h.trans (by decide)

private def adjP3Swap : SymMat.Aut adjP3 where
  toEquiv := Equiv.swap 0 2
  map_mat i j := by
    fin_cases i <;> fin_cases j <;> (simp only [adjP3_mat]; decide)

private lemma adjP3_aut_fix_one (φ : SymMat.Aut adjP3) : φ.toEquiv 1 = 1 := by
  have hdeg : (∑ j : Fin 3, adjP3.mat 1 j) = ∑ j : Fin 3, adjP3.mat (φ.toEquiv 1) j := by
    calc (∑ j : Fin 3, adjP3.mat 1 j)
        = ∑ j : Fin 3, adjP3.mat (φ.toEquiv 1) (φ.toEquiv j) :=
          Finset.sum_congr rfl fun j _ ↦ φ.map_mat 1 j
      _ = ∑ j : Fin 3, adjP3.mat (φ.toEquiv 1) j :=
          Fintype.sum_equiv φ.toEquiv _ _ fun _ ↦ rfl
  have h0 : (∑ j : Fin 3, adjP3.mat 0 j) = 1 := by simp only [adjP3_mat]; decide
  have h1 : (∑ j : Fin 3, adjP3.mat 1 j) = 2 := by simp only [adjP3_mat]; decide
  have h2 : (∑ j : Fin 3, adjP3.mat 2 j) = 1 := by simp only [adjP3_mat]; decide
  rw [h1] at hdeg
  rcases fin3_cases (φ.toEquiv 1) with hv | hv | hv
  · rw [hv, h0] at hdeg; omega
  · exact hv
  · rw [hv, h2] at hdeg; omega

private lemma adjP3_aut_cases (φ : SymMat.Aut adjP3) :
    φ = MatrixIso.refl adjP3 ∨ φ = adjP3Swap := by
  have h1 := adjP3_aut_fix_one φ
  have hv0 : φ.toEquiv 0 = 0 ∨ φ.toEquiv 0 = 2 := by
    rcases fin3_cases (φ.toEquiv 0) with h | h | h
    · exact Or.inl h
    · exact absurd (φ.toEquiv.injective (h.trans h1.symm)) (by decide)
    · exact Or.inr h
  rcases hv0 with h0 | h0
  · left
    apply MatrixIso.ext
    apply Equiv.ext
    intro x
    rcases fin3_cases x with rfl | rfl | rfl
    · simp [h0]
    · simp [h1]
    · rcases fin3_cases (φ.toEquiv 2) with h2 | h2 | h2
      · exact absurd (φ.toEquiv.injective (h2.trans h0.symm)) (by decide)
      · exact absurd (φ.toEquiv.injective (h2.trans h1.symm)) (by decide)
      · simp [h2]
  · right
    apply MatrixIso.ext
    apply Equiv.ext
    intro x
    rcases fin3_cases x with rfl | rfl | rfl
    · exact h0.trans (by decide : (2 : Fin 3) = (Equiv.swap 0 2) 0)
    · exact h1.trans (by decide : (1 : Fin 3) = (Equiv.swap 0 2) 1)
    · rcases fin3_cases (φ.toEquiv 2) with h2 | h2 | h2
      · exact h2.trans (by decide : (0 : Fin 3) = (Equiv.swap 0 2) 2)
      · exact absurd (φ.toEquiv.injective (h2.trans h1.symm)) (by decide)
      · exact absurd (φ.toEquiv.injective (h2.trans h0.symm)) (by decide)

private noncomputable def adjP3AutEquiv : SymMat.Aut adjP3 ≃ Bool where
  toFun φ := decide (φ.toEquiv 0 = 0)
  invFun b := if b then MatrixIso.refl adjP3 else adjP3Swap
  left_inv φ := by
    rcases adjP3_aut_cases φ with rfl | rfl
    · simp
    · simp [adjP3Swap]
  right_inv b := by
    cases b
    · simp [adjP3Swap]
    · simp

lemma adjP3_autCard : adjP3.autCard = 2 := by
  rw [← card_matrixIso_eq_autCard ⟨MatrixIso.refl adjP3⟩, Fintype.card_congr adjP3AutEquiv,
    Fintype.card_bool]

@[simp]
lemma classP3_autCard : classP3.autCard = 2 := by
  rw [classP3_def, AdjClass.autCard_ofSymMat, adjP3_autCard]

/-! ### 7. Proposition 4.1 / Eq. (4.2) (`main.tex`:3214–3228): repeated components -/

/-- Literal Equation (4.2) subset formula (`main.tex`:3220–3225) for `x = ∏_{i ∈ Fin k} c i`. -/
noncomputable def prop41LitComul {k : ℕ} (c : Fin k → ConnClass) : HAdjDual ⊗[ℂ] HAdjDual :=
  let x : AdjClass := ∏ i : Fin k, (c i).1
  dualBasis x ⊗ₜ[ℂ] (1 : HAdjDual) + (1 : HAdjDual) ⊗ₜ[ℂ] dualBasis x +
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).filter
        (fun I ↦ I ≠ ∅ ∧ I ≠ (Finset.univ : Finset (Fin k))),
      dualBasis (∏ i ∈ I, (c i).1) ⊗ₜ[ℂ] dualBasis (∏ i ∈ Iᶜ, (c i).1)

/-- Erratum 7 (Proposition 4.1 / Equation (4.2), `main.tex`:3214–3228): on `K₂ ⊕ K₂`, the
unweighted proper-subset sum has coefficient `2` at `f_{K₂} ⊗ f_{K₂}` whereas the true coproduct
`Coalgebra.comul (dualBasis (classK2 * classK2))` has coefficient `1`. -/
theorem erratum_prop_4_1_eq_4_2_K2_sq :
    let c : Fin 2 → ConnClass := fun _ ↦ ⟨classK2, classK2_isConn⟩
    let e := HAdj.single classK2 1 ⊗ₜ[ℂ] HAdj.single classK2 1
    prop41LitComul c ≠ Coalgebra.comul (R := ℂ) (dualBasis (classK2 * classK2)) ∧
      dualPairTensor (prop41LitComul c) e = 2 ∧
      dualPairTensor (Coalgebra.comul (R := ℂ) (dualBasis (classK2 * classK2))) e = 1 := by
  classical
  intro c e
  have hx : (∏ i : Fin 2, (c i).1) = classK2 * classK2 := by
    rw [Fin.prod_univ_two]
  have hP : ((Finset.univ : Finset (Finset (Fin 2))).filter
      (fun I ↦ I ≠ ∅ ∧ I ≠ (Finset.univ : Finset (Fin 2)))) = {{0}, {1}} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hne, hnu⟩ ↦ ?_, ?_⟩
    · by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
      · exact (hnu (Finset.eq_univ_iff_forall.mpr fun j ↦ by
          fin_cases j <;> assumption)).elim
      · left; ext j; fin_cases j <;> simp [h0, h1]
      · right; ext j; fin_cases j <;> simp [h0, h1]
      · exact (hne (Finset.eq_empty_iff_forall_notMem.mpr fun j ↦ by
          fin_cases j <;> simp [h0, h1])).elim
    · rintro (rfl | rfl) <;> refine ⟨?_, ?_⟩ <;> simp [Finset.ext_iff]
  have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by ext j; fin_cases j <;> simp
  have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by ext j; fin_cases j <;> simp
  have hLHS : dualPairTensor (prop41LitComul c) e = 2 := by
    dsimp only [prop41LitComul, e]
    rw [hx, hP, Finset.sum_pair (fun h ↦ by simpa using Finset.ext_iff.mp h 0), hc0, hc1,
      map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, LinearMap.add_apply]
    dsimp only [c]
    simp only [Finset.prod_singleton, dualPairTensor_tmul_apply, one_eq_dualBasis_one,
      dualPair_dualBasis_single, classK2_ne_one.symm, ↓reduceIte, mul_zero, zero_mul, add_zero,
      zero_add]
    norm_num
  have hRHS : dualPairTensor (Coalgebra.comul (R := ℂ) (dualBasis (classK2 * classK2))) e = 1 := by
    dsimp only [e]
    rw [dualPairTensor_comul, HAdj.single_mul_single, one_mul, dualPair_dualBasis_single]
    simp
  refine ⟨fun hEq ↦ ?_, hLHS, hRHS⟩
  have hval := congrArg (fun t ↦ dualPairTensor t e) hEq
  rw [hLHS, hRHS] at hval
  norm_num at hval

/-! ### 8a. Proposition 4.2 / Eq. (4.4) (`main.tex`:3330–3388): missing `|Aut(-)|` weights -/

/-- Literal Equation (4.4) product formula (`main.tex`:3336–3338) without automorphism counts. -/
noncomputable def prop42LitMul {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (M : SymMat V) (N : SymMat W) (hM : M.NoIsolated) (hN : N.IsConn) : HAdjDual :=
  (∑ v₀ : V, ∑ ι : SingleDecompMap (W := W) M v₀,
    dualBasis (AdjClass.ofSymMat (M.insertSingle N v₀ ι)
      (SymMat.noIsolated_insertSingle hM hN.noIsolated v₀ ι))) +
  dualBasis (AdjClass.ofSymMat M hM * AdjClass.ofSymMat N hN.noIsolated)

private lemma adjK2_other_unique (v₀ : Fin 2) :
    ∀ u : {u : Fin 2 // u ≠ v₀}, u = ⟨1 - v₀, by fin_cases v₀ <;> decide⟩ := by
  rintro ⟨u, hu⟩
  apply Subtype.ext
  rcases fin2_cases v₀ with rfl | rfl <;> rcases fin2_cases u with rfl | rfl
  · exact (hu rfl).elim
  · rfl
  · rfl
  · exact (hu rfl).elim

private noncomputable def singleDecompAdjK2Equiv (v₀ : Fin 2) :
    SingleDecompMap (W := Fin 2) adjK2 v₀ ≃ Bool :=
  let u₀ : {u : Fin 2 // u ≠ v₀} := ⟨1 - v₀, by fin_cases v₀ <;> decide⟩
  { toFun := fun ι ↦ decide (ι.split u₀ 0 = 1)
    invFun := fun b ↦
      { split := fun _ w ↦ if b then (if w = 0 then 1 else 0) else (if w = 1 then 1 else 0)
        sum_split := fun u ↦ by
          have hu : adjK2.mat u.1 v₀ = 1 := by
            rcases u with ⟨u, hu⟩
            rcases fin2_cases v₀ with rfl | rfl <;> rcases fin2_cases u with rfl | rfl
            · exact (hu rfl).elim
            · simp [adjK2_mat]
            · simp [adjK2_mat]
            · exact (hu rfl).elim
          rw [hu]
          cases b <;> simp }
    left_inv := fun ι ↦ by
      ext u w
      obtain rfl : u = u₀ := adjK2_other_unique v₀ u
      have hsum : ι.split u₀ 0 + ι.split u₀ 1 = 1 := by
        have hs := ι.sum_split u₀
        rw [Fin.sum_univ_two] at hs
        have hu : adjK2.mat u₀.1 v₀ = 1 := by fin_cases v₀ <;> simp [u₀, adjK2_mat]
        omega
      rcases (by omega : ι.split u₀ 0 = 1 ∧ ι.split u₀ 1 = 0 ∨
          ι.split u₀ 0 = 0 ∧ ι.split u₀ 1 = 1) with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        fin_cases w <;> simp [h0, h1]
    right_inv := fun b ↦ by cases b <;> simp }

private lemma card_singleDecompAdjK2 (v₀ : Fin 2) :
    Fintype.card (SingleDecompMap (W := Fin 2) adjK2 v₀) = 2 := by
  rw [Fintype.card_congr (singleDecompAdjK2Equiv v₀), Fintype.card_bool]

private lemma adjK2_insertSingle_class (v₀ : Fin 2)
    (ι : SingleDecompMap (W := Fin 2) adjK2 v₀) :
    AdjClass.ofSymMat (adjK2.insertSingle adjK2 v₀ ι)
      (SymMat.noIsolated_insertSingle adjK2_isConn.noIsolated adjK2_isConn.noIsolated v₀ ι) =
      classP3 := by
  let u₀ : {u : Fin 2 // u ≠ v₀} := ⟨1 - v₀, by fin_cases v₀ <;> decide⟩
  have hsum : ι.split u₀ 0 + ι.split u₀ 1 = 1 := by
    have hs := ι.sum_split u₀
    rw [Fin.sum_univ_two] at hs
    have hu : adjK2.mat u₀.1 v₀ = 1 := by fin_cases v₀ <;> simp [u₀, adjK2_mat]
    omega
  rw [classP3_def, AdjClass.ofSymMat_eq_iff]
  have hcard : ∀ x : SingleInsertVert (Fin 2) (Fin 2) v₀,
      x = Sum.inr u₀ ∨ x = Sum.inl 0 ∨ x = Sum.inl 1 := fun x ↦ by
    cases x with
    | inl w => fin_cases w <;> simp
    | inr u => left; exact congrArg Sum.inr (adjK2_other_unique v₀ u)
  have hcard' : ∀ x : SingleInsertVert (Fin 2) (Fin 2) v₀,
      x = Sum.inr u₀ ∨ x = Sum.inl 1 ∨ x = Sum.inl 0 := fun x ↦ by
    rcases hcard x with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  rcases (by omega : ι.split u₀ 0 = 1 ∧ ι.split u₀ 1 = 0 ∨
      ι.split u₀ 0 = 0 ∧ ι.split u₀ 1 = 1) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨isoAdjP3_of_three (Sum.inr u₀) (Sum.inl 0) (Sum.inl 1)
      Sum.inr_ne_inl (fun h ↦ by cases h) Sum.inr_ne_inl hcard
      (by simpa using h0) (by simp [adjK2_mat]) (by simpa using h1)⟩
  · exact ⟨isoAdjP3_of_three (Sum.inr u₀) (Sum.inl 1) (Sum.inl 0)
      Sum.inr_ne_inl (fun h ↦ by cases h) Sum.inr_ne_inl hcard'
      (by simpa using h1) (by simp [adjK2_mat]) (by simpa using h0)⟩

private lemma adjK2_insertSingle_autCard (v₀ : Fin 2)
    (ι : SingleDecompMap (W := Fin 2) adjK2 v₀) :
    (adjK2.insertSingle adjK2 v₀ ι).autCard = 2 := by
  rw [← AdjClass.autCard_ofSymMat (adjK2.insertSingle adjK2 v₀ ι)
      (SymMat.noIsolated_insertSingle adjK2_isConn.noIsolated adjK2_isConn.noIsolated v₀ ι),
    adjK2_insertSingle_class, classP3_autCard]

/-- Erratum 8a (Proposition 4.2 / Equation (4.4), `main.tex`:3330–3388): for `M = N = K₂`, the
true dual product `f_{K₂} * f_{K₂}` has coefficient `|Aut(K₂ ⊕ K₂)| / |Aut(K₂)|^2 = 8 / 4 = 2` on
`f_{K₂ ⊕ K₂}` and `4 * |Aut(P₃)| / |Aut(K₂)|^2 = 4 * 2 / 4 = 2` on `f_{P₃}`, whereas literal Eq.
(4.4) gives `1` and `4` respectively. -/
theorem erratum_prop_4_2_eq_4_4_K2 :
    let lhs := prop42LitMul adjK2 adjK2 adjK2_isConn.noIsolated adjK2_isConn
    let rhs := dualBasis classK2 * dualBasis classK2
    lhs ≠ rhs ∧
      lhs.coeff (classK2 * classK2) = 1 ∧ rhs.coeff (classK2 * classK2) = 2 ∧
      lhs.coeff classP3 = 4 ∧ rhs.coeff classP3 = 2 := by
  intro lhs rhs
  have hK2 : AdjClass.ofSymMat adjK2 adjK2_isConn.noIsolated = classK2 := classK2_def.symm
  have hRHS : rhs =
      (((2 : ℂ) / (2 * 2)) • dualBasis classP3 + ((2 : ℂ) / (2 * 2)) • dualBasis classP3) +
      (((2 : ℂ) / (2 * 2)) • dualBasis classP3 + ((2 : ℂ) / (2 * 2)) • dualBasis classP3) +
      ((8 : ℂ) / (2 * 2)) • dualBasis (classK2 * classK2) := by
    have h42 := prop_4_2_dual_mul_single adjK2_isConn.noIsolated adjK2_isConn
    dsimp only at h42
    rw [hK2] at h42
    change rhs = _ at h42
    rw [h42, classK2_sq_autCard, classK2_autCard]
    simp_rw [adjK2_insertSingle_autCard, adjK2_insertSingle_class]
    simp only [Finset.sum_const, Finset.card_univ, card_singleDecompAdjK2, Fintype.card_fin,
      two_smul]
    push_cast
    norm_num
  have hLHS : lhs =
      (dualBasis classP3 + dualBasis classP3) + (dualBasis classP3 + dualBasis classP3) +
      dualBasis (classK2 * classK2) := by
    dsimp only [lhs, prop42LitMul]
    rw [hK2]
    simp_rw [adjK2_insertSingle_class]
    simp only [Finset.sum_const, Finset.card_univ, card_singleDecompAdjK2, Fintype.card_fin,
      two_smul]
  have hLsq : lhs.coeff (classK2 * classK2) = 1 := by
    rw [hLHS]
    simp [classP3_ne_classK2_sq]
  have hRsq : rhs.coeff (classK2 * classK2) = 2 := by
    rw [hRHS]
    simp only [HAdjDual.coeff_add, HAdjDual.coeff_smul, HAdjDual.coeff_dualBasis,
      classP3_ne_classK2_sq, ↓reduceIte, mul_zero, add_zero, mul_one]
    norm_num
  have hLP3 : lhs.coeff classP3 = 4 := by
    rw [hLHS]
    simp only [HAdjDual.coeff_add, HAdjDual.coeff_dualBasis, ↓reduceIte,
      classP3_ne_classK2_sq.symm, add_zero]
    norm_num
  have hRP3 : rhs.coeff classP3 = 2 := by
    rw [hRHS]
    simp only [HAdjDual.coeff_add, HAdjDual.coeff_smul, HAdjDual.coeff_dualBasis, ↓reduceIte,
      classP3_ne_classK2_sq.symm, mul_one, mul_zero, add_zero]
    norm_num
  refine ⟨fun h ↦ ?_, hLsq, hRsq, hLP3, hRP3⟩
  have hc := congrArg (fun f : HAdjDual ↦ f.coeff (classK2 * classK2)) h
  rw [hLsq, hRsq] at hc
  norm_num at hc

/-! ### 8b. Theorem 4.1 / Eq. (4.5) (`main.tex`:3393–3503): missing `|Aut(-)|` weights -/

/-- Literal Equation (4.5) product formula (`main.tex`:3397–3412) without automorphism counts. -/
noncomputable def thm41LitMul {S_N V_M : Type*} [Fintype S_N] [DecidableEq S_N]
    [Fintype V_M] [DecidableEq V_M] {W_N : S_N → Type*} [∀ j, Fintype (W_N j)]
    (N_fam : ∀ j, SymMat (W_N j)) (M : SymMat V_M)
    (hN : ∀ j, (N_fam j).IsConn) (hM : M.NoIsolated) : HAdjDual :=
  let hN_no : ∀ j, (N_fam j).NoIsolated := fun j ↦ (hN j).noIsolated
  let x := AdjClass.ofSymMat (SymMat.sigmaSum N_fam)
    ((SymMat.noIsolated_sigmaSum_iff N_fam).mpr hN_no)
  let y := AdjClass.ofSymMat M hM
  (∑ Λ ∈ (Finset.univ : Finset (Finset S_N)).filter Finset.Nonempty,
    ∑ pos : ↥Λ ↪ V_M, ∑ ι : MultiDecompMap M (fun j : ↥Λ ↦ W_N j.1) pos,
      dualBasis (insertSlotClass hN_no hM ⟨Λ, pos, ι⟩)) +
  dualBasis (x * y)

private lemma coeff_dual_K2_sq_mul_K2_at_cube :
    (dualBasis (classK2 * classK2) * dualBasis classK2).coeff
      (classK2 * classK2 * classK2) = 3 := by
  let e1 : HAdj := HAdj.single classK2 1
  let e2 : HAdj := HAdj.single (classK2 * classK2) 1
  let e3 : HAdj := HAdj.single (classK2 * classK2 * classK2) 1
  have he2 : e1 * e1 = e2 := by
    dsimp only [e1, e2]
    rw [HAdj.single_mul_single, one_mul]
  have he3 : e1 * e1 * e1 = e3 := by
    dsimp only [e1, e3]
    rw [HAdj.single_mul_single, HAdj.single_mul_single, one_mul, one_mul]
  have he23 : e2 * e1 = e3 := by rw [← he2]; exact he3
  have hc1 : comulAdjAlgHom e1 = e1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] e1 := comul_classK2.1
  have hc3 : Coalgebra.comul (R := ℂ) e3 =
      e3 ⊗ₜ[ℂ] 1 + (e2 ⊗ₜ[ℂ] e1 + e2 ⊗ₜ[ℂ] e1 + e2 ⊗ₜ[ℂ] e1) +
        (e1 ⊗ₜ[ℂ] e2 + e1 ⊗ₜ[ℂ] e2 + e1 ⊗ₜ[ℂ] e2) + 1 ⊗ₜ[ℂ] e3 := by
    rw [hadj_comul_def, AlgHom.toLinearMap_apply, ← he3, map_mul, map_mul, hc1]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, he2, he23]
    abel
  rw [coeff_mul, hc3]
  dsimp only [e1, e2, e3]
  simp only [map_add, dualPairTensor_tmul_apply, ← HAdj.single_one_one, dualPair_dualBasis_single,
    classK2_ne_one, classK2_sq_ne_one, classK2_sq_ne_classK2, classK2_sq_ne_classK2.symm,
    classK2_cube_ne_classK2.symm, classK2_cube_ne_classK2_sq.symm, ↓reduceIte, mul_zero, mul_one,
    add_zero, zero_add]
  norm_num

private lemma insertSlotClass_K2_pair_ne_cube (Λ : Finset (Fin 2)) (hΛ : Λ.Nonempty)
    (pos : ↥Λ ↪ Fin 2) (ι : MultiDecompMap adjK2 (fun _ : ↥Λ ↦ Fin 2) pos) :
    insertSlotClass (N_fam := fun _ : Fin 2 ↦ adjK2)
      (fun _ ↦ adjK2_isConn.noIsolated) adjK2_isConn.noIsolated ⟨Λ, pos, ι⟩ ≠
      classK2 * classK2 * classK2 := by
  classical
  have hSig : AdjClass.ofSymMat (SymMat.sigmaSum (fun _ : Fin 2 ↦ adjK2))
      ((SymMat.noIsolated_sigmaSum_iff _).mpr fun _ ↦ adjK2_isConn.noIsolated) =
      classK2 * classK2 := by
    rw [AdjClass.ofSymMat_sigmaSum (fun _ : Fin 2 ↦ adjK2) (fun _ ↦ adjK2_isConn.noIsolated),
      Fin.prod_univ_two, ← classK2_def]
  have hK2 : AdjClass.ofSymMat adjK2 adjK2_isConn.noIsolated = classK2 := classK2_def.symm
  have h41 := thm_4_1_dual_mul (N_fam := fun _ : Fin 2 ↦ adjK2) (M := adjK2)
    (fun _ ↦ adjK2_isConn) adjK2_isConn.noIsolated
  dsimp only at h41
  rw [hSig, hK2] at h41
  have hcoeff := congrArg (fun f : HAdjDual ↦ f.coeff (classK2 * classK2 * classK2)) h41
  rw [coeff_dual_K2_sq_mul_K2_at_cube, HAdjDual.coeff_add, HAdjDual.coeff_sum,
    HAdjDual.coeff_smul, HAdjDual.coeff_dualBasis, classK2_cube_autCard, classK2_sq_autCard,
    classK2_autCard] at hcoeff
  simp only [↓reduceIte, mul_one] at hcoeff
  have htail : (((48 : ℕ) : ℂ) / ((8 * 2 : ℕ) : ℂ)) = 3 := by norm_num
  rw [htail] at hcoeff
  have hsum0 : (∑ x ∈ (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty,
      (∑ p : ↥x ↪ Fin 2, ∑ j : MultiDecompMap adjK2 (fun _ : ↥x ↦ Fin 2) p,
        (((insertSlotClass (N_fam := fun _ : Fin 2 ↦ adjK2)
            (fun _ ↦ adjK2_isConn.noIsolated) adjK2_isConn.noIsolated ⟨x, p, j⟩).autCard :
              ℂ) / ((8 * 2 : ℕ) : ℂ)) •
          dualBasis (insertSlotClass (N_fam := fun _ : Fin 2 ↦ adjK2)
            (fun _ ↦ adjK2_isConn.noIsolated) adjK2_isConn.noIsolated ⟨x, p, j⟩)).coeff
        (classK2 * classK2 * classK2)) = 0 :=
    add_eq_right.mp hcoeff.symm
  have hrewrite :
      (∑ x ∈ (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty,
        (∑ p : ↥x ↪ Fin 2, ∑ j : MultiDecompMap adjK2 (fun _ : ↥x ↦ Fin 2) p,
          (((insertSlotClass (N_fam := fun _ : Fin 2 ↦ adjK2)
              (fun _ ↦ adjK2_isConn.noIsolated) adjK2_isConn.noIsolated ⟨x, p, j⟩).autCard :
                ℂ) / ((8 * 2 : ℕ) : ℂ)) •
            dualBasis (insertSlotClass (N_fam := fun _ : Fin 2 ↦ adjK2)
              (fun _ ↦ adjK2_isConn.noIsolated) adjK2_isConn.noIsolated ⟨x, p, j⟩)).coeff
          (classK2 * classK2 * classK2)) =
      (((∑ x ∈ (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty,
          ∑ p : ↥x ↪ Fin 2, ∑ j : MultiDecompMap adjK2 (fun _ : ↥x ↦ Fin 2) p,
            if insertSlotClass (N_fam := fun _ : Fin 2 ↦ adjK2)
                (fun _ ↦ adjK2_isConn.noIsolated) adjK2_isConn.noIsolated ⟨x, p, j⟩ =
                classK2 * classK2 * classK2
            then (insertSlotClass (N_fam := fun _ : Fin 2 ↦ adjK2)
                (fun _ ↦ adjK2_isConn.noIsolated) adjK2_isConn.noIsolated ⟨x, p, j⟩).autCard
            else 0 : ℕ) : ℂ) / 16) := by
    symm
    push_cast
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [HAdjDual.coeff_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [HAdjDual.coeff_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [HAdjDual.coeff_smul, HAdjDual.coeff_dualBasis]
    split_ifs <;> simp
  rw [hrewrite, div_eq_zero_iff] at hsum0
  have hnat : (∑ x ∈ (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty,
      ∑ p : ↥x ↪ Fin 2, ∑ j : MultiDecompMap adjK2 (fun _ : ↥x ↦ Fin 2) p,
        if insertSlotClass (N_fam := fun _ : Fin 2 ↦ adjK2)
            (fun _ ↦ adjK2_isConn.noIsolated) adjK2_isConn.noIsolated ⟨x, p, j⟩ =
            classK2 * classK2 * classK2
        then (insertSlotClass (N_fam := fun _ : Fin 2 ↦ adjK2)
            (fun _ ↦ adjK2_isConn.noIsolated) adjK2_isConn.noIsolated ⟨x, p, j⟩).autCard
        else 0) = 0 := by
    rcases hsum0 with h | h
    · exact Nat.cast_eq_zero.mp h
    · norm_num at h
  have hx := Finset.sum_eq_zero_iff.mp hnat Λ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΛ⟩)
  have hp := Finset.sum_eq_zero_iff.mp hx pos (Finset.mem_univ _)
  have hj := Finset.sum_eq_zero_iff.mp hp ι (Finset.mem_univ _)
  intro hEq
  simp only [hEq, ↓reduceIte] at hj
  exact (AdjClass.autCard_pos _).ne' hj

/-- Erratum 8b (Theorem 4.1 / Equation (4.5), `main.tex`:3393–3503): for `N = K₂ ⊕ K₂` and
`M = K₂`, the true dual product `f_{K₂ ⊕ K₂} * f_{K₂}` has coefficient
`|Aut(K₂ ⊕ K₂ ⊕ K₂)| / (|Aut(K₂ ⊕ K₂)| * |Aut(K₂)|) = 48 / (8 * 2) = 3` at `f_{K₂ ⊕ K₂ ⊕ K₂}`,
whereas literal Eq. (4.5) gives `1`. -/
theorem erratum_thm_4_1_eq_4_5_K2_sq :
    let lhs := thm41LitMul (fun _ : Fin 2 ↦ adjK2) adjK2 (fun _ ↦ adjK2_isConn)
      adjK2_isConn.noIsolated
    let rhs := dualBasis (classK2 * classK2) * dualBasis classK2
    lhs ≠ rhs ∧
      lhs.coeff (classK2 * classK2 * classK2) = 1 ∧
      rhs.coeff (classK2 * classK2 * classK2) = 3 := by
  classical
  intro lhs rhs
  have hSig : AdjClass.ofSymMat (SymMat.sigmaSum (fun _ : Fin 2 ↦ adjK2))
      ((SymMat.noIsolated_sigmaSum_iff _).mpr fun _ ↦ adjK2_isConn.noIsolated) =
      classK2 * classK2 := by
    rw [AdjClass.ofSymMat_sigmaSum (fun _ : Fin 2 ↦ adjK2) (fun _ ↦ adjK2_isConn.noIsolated),
      Fin.prod_univ_two, ← classK2_def]
  have hK2 : AdjClass.ofSymMat adjK2 adjK2_isConn.noIsolated = classK2 := classK2_def.symm
  have hLHS : lhs.coeff (classK2 * classK2 * classK2) = 1 := by
    dsimp only [lhs, thm41LitMul]
    rw [hSig, hK2, HAdjDual.coeff_add, HAdjDual.coeff_sum]
    have hsum0 : ∑ Λ ∈ (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty,
        (∑ pos : ↥Λ ↪ Fin 2, ∑ ι : MultiDecompMap adjK2 (fun _ : ↥Λ ↦ Fin 2) pos,
          dualBasis (insertSlotClass (N_fam := fun _ : Fin 2 ↦ adjK2)
            (fun _ ↦ adjK2_isConn.noIsolated) adjK2_isConn.noIsolated ⟨Λ, pos, ι⟩)).coeff
          (classK2 * classK2 * classK2) = 0 := by
      refine Finset.sum_eq_zero fun Λ hΛ ↦ ?_
      rw [HAdjDual.coeff_sum]
      refine Finset.sum_eq_zero fun pos _ ↦ ?_
      rw [HAdjDual.coeff_sum]
      refine Finset.sum_eq_zero fun ι _ ↦ ?_
      rw [HAdjDual.coeff_dualBasis]
      simp [insertSlotClass_K2_pair_ne_cube Λ (Finset.mem_filter.mp hΛ).2 pos ι]
    rw [hsum0, zero_add, HAdjDual.coeff_dualBasis]
    simp
  have hRHS : rhs.coeff (classK2 * classK2 * classK2) = 3 := coeff_dual_K2_sq_mul_K2_at_cube
  refine ⟨fun h ↦ ?_, hLHS, hRHS⟩
  have hc := congrArg (fun f : HAdjDual ↦ f.coeff (classK2 * classK2 * classK2)) h
  rw [hLHS, hRHS] at hc
  norm_num at hc

/-! ### 8c. Proposition 4.3 / Eq. (4.8) (`main.tex`:3963–3981): not multiplicative -/

/-- Literal Equation (4.8) unscaled `ℂ`-linear isomorphism `HAdjInsert →ₗ[ℂ] HAdjDual`
(`main.tex`:3967–3972), sending `{M} ↦ f_{\{M\}}` and `{0} ↦ η`. -/
noncomputable def prop43LitMap : HAdjInsert →ₗ[ℂ] HAdjDual :=
  hadjInsertBasis.constr ℂ fun x ↦ dualBasis x

@[simp]
lemma prop43LitMap_single (x : AdjClass) :
    prop43LitMap (HAdjInsert.single x 1) = dualBasis x := by
  rw [← hadjInsertBasis_apply x, prop43LitMap, Module.Basis.constr_basis]

private lemma prop43LitMap_coeff (a : HAdjInsert) (z : AdjClass) :
    (prop43LitMap a).coeff z = a.toHAdj.coeff z := by
  let φ₁ : HAdjInsert →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ (prop43LitMap u).coeff z
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp }
  let φ₂ : HAdjInsert →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ u.toHAdj.coeff z
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp }
  have hEq : φ₁ = φ₂ := hadjInsert_linearMap_ext fun x ↦ by
    simp only [φ₁, φ₂, LinearMap.coe_mk, AddHom.coe_mk, prop43LitMap_single,
      HAdjDual.coeff_dualBasis, HAdjInsert.toHAdj_single, HAdj.coeff_single]
    by_cases hxz : x = z
    · subst hxz; simp
    · simp [hxz]
  exact LinearMap.congr_fun hEq a

private lemma hadj_coeff_sum_apply {ι : Type*} (s : Finset ι) (f : ι → HAdj) (x : AdjClass) :
    (∑ i ∈ s, f i).coeff x = ∑ i ∈ s, (f i).coeff x :=
  map_sum (Finsupp.lapply x ∘ₗ HAdj.coeffLinearEquiv.toLinearMap) f s

/-- Erratum 8c (Proposition 4.3 / Equation (4.8), `main.tex`:3963–3981): the unscaled linear map
`ℳ_lit : {M} ↦ f_{\{M\}}` satisfies `ℳ_lit({K₂} * {K₂}) ≠ ℳ_lit({K₂}) * ℳ_lit({K₂})`
(`1 ≠ 2` on `{K₂ ⊕ K₂}`), so no `ℂ`-algebra homomorphism can send `{M} ↦ f_{\{M\}}` for all
`M`. -/
theorem erratum_prop_4_3_eq_4_8_unscaled_not_mul :
    let eK2 : HAdjInsert := HAdjInsert.single classK2 1
    prop43LitMap (eK2 * eK2) ≠ prop43LitMap eK2 * prop43LitMap eK2 ∧
      (prop43LitMap (eK2 * eK2)).coeff (classK2 * classK2) = 1 ∧
      (prop43LitMap eK2 * prop43LitMap eK2).coeff (classK2 * classK2) = 2 ∧
      ¬ ∃ φ : HAdjInsert →ₐ[ℂ] HAdjDual,
          ∀ x : AdjClass, φ (HAdjInsert.single x 1) = dualBasis x := by
  intro eK2
  have hK2 : AdjClass.ofSymMat adjK2 adjK2_isConn.noIsolated = classK2 := classK2_def.symm
  have hmul : (eK2 * eK2).toHAdj.coeff (classK2 * classK2) = 1 := by
    have h46 := def_4_1_eq_4_6_single adjK2_isConn.noIsolated adjK2_isConn
    dsimp only at h46
    rw [hK2] at h46
    rw [HAdjInsert.toHAdj_mul, HAdjInsert.toHAdj_single, h46, HAdj.coeff_add, Finsupp.coe_add,
      Pi.add_apply, hadj_coeff_sum_apply]
    have hsum0 : ∑ v₀ : Fin 2, (∑ ι : SingleDecompMap (W := Fin 2) adjK2 v₀,
        HAdj.single (AdjClass.ofSymMat (adjK2.insertSingle adjK2 v₀ ι)
          (SymMat.noIsolated_insertSingle adjK2_isConn.noIsolated adjK2_isConn.noIsolated
            v₀ ι)) 1).coeff (classK2 * classK2) = 0 := by
      refine Finset.sum_eq_zero fun v₀ _ ↦ ?_
      rw [hadj_coeff_sum_apply]
      refine Finset.sum_eq_zero fun ι _ ↦ ?_
      rw [HAdj.coeff_single, adjK2_insertSingle_class v₀ ι]
      exact Finsupp.single_eq_of_ne classP3_ne_classK2_sq.symm
    rw [hsum0, zero_add, HAdj.coeff_single, Finsupp.single_eq_same]
  have hL : (prop43LitMap (eK2 * eK2)).coeff (classK2 * classK2) = 1 := by
    rw [prop43LitMap_coeff, hmul]
  have hR : (prop43LitMap eK2 * prop43LitMap eK2).coeff (classK2 * classK2) = 2 := by
    rw [prop43LitMap_single]
    exact erratum_prop_4_2_eq_4_4_K2.2.2.1
  refine ⟨fun h ↦ ?_, hL, hR, ?_⟩
  · have hc := congrArg (fun f : HAdjDual ↦ f.coeff (classK2 * classK2)) h
    rw [hL, hR] at hc
    norm_num at hc
  · rintro ⟨φ, hφ⟩
    have hmulφ : φ (eK2 * eK2) = φ eK2 * φ eK2 := map_mul φ eK2 eK2
    have hLφ : φ (eK2 * eK2) = prop43LitMap (eK2 * eK2) := by
      conv_lhs => rw [← (eK2 * eK2).sum_single, map_sum]
      conv_rhs => rw [← (eK2 * eK2).sum_single, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_smul, map_smul, hφ x, prop43LitMap_single]
    have hRφ : φ eK2 * φ eK2 = prop43LitMap eK2 * prop43LitMap eK2 := by
      rw [hφ classK2, prop43LitMap_single]
    have hc := congrArg (fun f : HAdjDual ↦ f.coeff (classK2 * classK2))
      (hLφ.symm.trans (hmulφ.trans hRφ))
    rw [hL, hR] at hc
    norm_num at hc

end Papers.arxiv_2309_05009

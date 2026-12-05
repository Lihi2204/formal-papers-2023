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

public import Papers.arxiv_2309_05009.InsertionHopf

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Insertion Multiplication `HAdjInsert`, Repaired Dual Product, and Algebra Isomorphism

Formalizes the first half of Section 4.2 (`main.tex`, lines
3322–3981) of Zhou Mai (`arXiv:2309.05009v1`):

- `scaledDualEquivLinear`: canonical `ℂ`-linear isomorphism `HAdj ≃ₗ[ℂ] HAdjDual` sending
  `{M} ↦ |Aut(M)| • f_{\{M\}}`.
- `adm_card_mul_eq_insert_card_mul`: exact `ℕ` orbit-stabilizer identity extracted from
  `admPartitionInsertEquiv`, giving `(x.autCard * y.autCard) * #{P | blocks=x, quot=y} =
  z.autCard * #{(Λ, pos, ι) | class = z}`.
- `prop_4_2_dual_mul_single` and `thm_4_1_dual_mul`: repaired Proposition 4.2 (Eq. (4.4)) and
  Theorem 4.1 (Eq. (4.5)) weighted by automorphism counts `|Aut(-)|`.
- `HAdjInsert`, `insertMul`, `def_4_1_eq_4_6_single`, `def_4_1_eq_4_6`,
  `insertSlotSum_wellDefined_of_iso`, `thm_4_2_insertMul_assoc`, and `prop_4_3_scaledDualEquiv`:
  the unital associative algebra `(HAdjInsert, •, {0})`, well-definedness, associativity
  (Eq. (4.7)), and the canonical `ℂ`-algebra isomorphism `scaledDualEquiv : HAdjInsert ≃ₐ[ℂ]
  HAdjDual` (repaired Proposition 4.3 / Eq. (4.8)).

## Formalization Notes

1. Proposition 4.2 / Equation (4.4) (`main.tex`:3330–3388), Theorem 4.1 / Equation (4.5)
   (`main.tex`:3393–3503), and Proposition 4.3 / Equation (4.8) (`main.tex`:3963–3981) omit
   automorphism counts `|Aut(-)|`. Counterexamples are formalized in `ErrataDual.lean`, and
   exact `|Aut(-)|`-weighted versions are established here.
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators

/-! ### Automorphism-scaled linear isomorphism `HAdj ≃ₗ[ℂ] HAdjDual` -/

private noncomputable def scaledDualLinear : HAdj →ₗ[ℂ] HAdjDual :=
  hadjBasis.constr ℂ fun x ↦ (x.autCard : ℂ) • dualBasis x

private noncomputable def scaledDualLinearInv : HAdjDual →ₗ[ℂ] HAdj :=
  hadjDualBasis.constr ℂ fun x ↦ ((x.autCard : ℂ)⁻¹) • HAdj.single x 1

private lemma autCard_cast_ne_zero (x : AdjClass) : (x.autCard : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr x.autCard_pos.ne'

/-- Canonical `ℂ`-linear isomorphism `HAdj ≃ₗ[ℂ] HAdjDual` sending `{M} ↦ |Aut(M)| • f_{\{M\}}`. -/
noncomputable def scaledDualEquivLinear : HAdj ≃ₗ[ℂ] HAdjDual :=
  LinearEquiv.ofLinearMap scaledDualLinear scaledDualLinearInv
    (hadjDual_linearMap_ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, scaledDualLinearInv, scaledDualLinear]
      rw [← hadjDualBasis_apply x, Module.Basis.constr_basis, map_smul, hadjDualBasis_apply,
        ← hadjBasis_apply x, Module.Basis.constr_basis, smul_smul,
        inv_mul_cancel₀ (autCard_cast_ne_zero x), one_smul])
    (hadj_linearMap_ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, scaledDualLinear, scaledDualLinearInv]
      rw [← hadjBasis_apply x, Module.Basis.constr_basis, map_smul, hadjBasis_apply,
        ← hadjDualBasis_apply x, Module.Basis.constr_basis, smul_smul,
        mul_inv_cancel₀ (autCard_cast_ne_zero x), one_smul])

@[simp]
theorem scaledDualEquivLinear_single (x : AdjClass) (c : ℂ) :
    scaledDualEquivLinear (HAdj.single x c) = (c * (x.autCard : ℂ)) • dualBasis x := by
  have h1 : HAdj.single x c = c • HAdj.single x 1 := by rw [HAdj.smul_single, mul_one]
  rw [h1]
  change scaledDualLinear (c • HAdj.single x 1) = _
  rw [map_smul, ← hadjBasis_apply x, scaledDualLinear, Module.Basis.constr_basis, smul_smul]

@[simp]
theorem scaledDualEquivLinear_symm_dualBasis (x : AdjClass) :
    scaledDualEquivLinear.symm (dualBasis x) = ((x.autCard : ℂ)⁻¹) • HAdj.single x 1 := by
  change scaledDualLinearInv (dualBasis x) = _
  rw [← hadjDualBasis_apply x, scaledDualLinearInv, Module.Basis.constr_basis]

theorem dualBasis_eq_scaledDualEquivLinear (x : AdjClass) :
    dualBasis x = scaledDualEquivLinear (((x.autCard : ℂ)⁻¹) • HAdj.single x 1) := by
  rw [map_smul, scaledDualEquivLinear_single, one_mul, smul_smul,
    inv_mul_cancel₀ (autCard_cast_ne_zero x), one_smul]

@[simp]
theorem scaledDualEquivLinear_one : scaledDualEquivLinear (1 : HAdj) = (1 : HAdjDual) := by
  rw [HAdj.one_def, scaledDualEquivLinear_single, AdjClass.autCard_one]
  simp

/-! ### Orbit-stabilizer pairing identity from `admPartitionInsertEquiv` -/

/-- Insertion slot `(Λ, pos, ι)` parameterizing multi-vertex insertions of `N_fam` into `M`. -/
abbrev InsertSlot {S_N V_M : Type*}
    (W_N : S_N → Type*) [∀ j, Fintype (W_N j)] (M : SymMat V_M) : Type _ :=
  Σ (Λ : Finset S_N) (pos : ↥Λ ↪ V_M), MultiDecompMap M (fun j : ↥Λ ↦ W_N j.1) pos

noncomputable instance InsertSlot.instFintype {S_N V_M : Type*} [Fintype S_N]
    [Fintype V_M] (W_N : S_N → Type*) [∀ j, Fintype (W_N j)] (M : SymMat V_M) :
    Fintype (InsertSlot W_N M) :=
  inferInstanceAs (Fintype (Σ (Λ : Finset S_N) (pos : ↥Λ ↪ V_M),
    MultiDecompMap M (fun j : ↥Λ ↦ W_N j.1) pos))

/-- Matrix `(N)_{Λᶜ} ⊕ ((N)_Λ ↪_{(pos, ι)} M)` attached to an insertion slot `s`. -/
noncomputable def insertSlotMat {S_N V_M : Type*}
    {W_N : S_N → Type*} [∀ j, Fintype (W_N j)]
    (N_fam : ∀ j, SymMat (W_N j)) {M : SymMat V_M} (s : InsertSlot W_N M) :
    SymMat ((Σ j : {j : S_N // j ∉ s.1}, W_N j.1) ⊕
      MultiInsertVert V_M (fun j : ↥s.1 ↦ W_N j.1) s.2.1) :=
  (SymMat.sigmaSum fun j : {j : S_N // j ∉ s.1} ↦ N_fam j.1).sum
    (M.insertMulti (fun j : ↥s.1 ↦ N_fam j.1) s.2.1 s.2.2)

lemma insertSlotMat_noIsolated {S_N V_M : Type*}
    {W_N : S_N → Type*} [∀ j, Fintype (W_N j)]
    {N_fam : ∀ j, SymMat (W_N j)} {M : SymMat V_M}
    (hN : ∀ j, (N_fam j).NoIsolated) (hM : M.NoIsolated) (s : InsertSlot W_N M) :
    (insertSlotMat N_fam s).NoIsolated :=
  (SymMat.noIsolated_sum_iff _ _).mpr
    ⟨(SymMat.noIsolated_sigmaSum_iff _).mpr fun j ↦ hN j.1,
     SymMat.noIsolated_insertMulti hM (fun j ↦ hN j.1) s.2.1 s.2.2⟩

/-- Isomorphism class in `AdjClass` of `insertSlotMat N_fam s`. -/
noncomputable def insertSlotClass {S_N V_M : Type*} [Fintype S_N] [DecidableEq S_N]
    [Fintype V_M] [DecidableEq V_M] {W_N : S_N → Type*} [∀ j, Fintype (W_N j)]
    {N_fam : ∀ j, SymMat (W_N j)} {M : SymMat V_M}
    (hN : ∀ j, (N_fam j).NoIsolated) (hM : M.NoIsolated) (s : InsertSlot W_N M) :
    AdjClass :=
  AdjClass.ofSymMat (insertSlotMat N_fam s) (insertSlotMat_noIsolated hN hM s)

/-- Insertion-product sum in `HAdj` over all multi-vertex insertion slots `(Λ, pos, ι)`. -/
noncomputable def insertSlotSum {S_N V_M : Type*} [Fintype S_N] [DecidableEq S_N]
    [Fintype V_M] [DecidableEq V_M] {W_N : S_N → Type*} [∀ j, Fintype (W_N j)]
    {N_fam : ∀ j, SymMat (W_N j)} {M : SymMat V_M}
    (hN : ∀ j, (N_fam j).NoIsolated) (hM : M.NoIsolated) : HAdj :=
  ∑ s : InsertSlot W_N M, HAdj.single (insertSlotClass hN hM s) 1

private lemma card_matrixIso_of_classes {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (A : SymMat V₁) (B : SymMat V₂) (hA : A.NoIsolated) (hB : B.NoIsolated) :
    Fintype.card (MatrixIso A B) =
      @ite ℕ (AdjClass.ofSymMat A hA = AdjClass.ofSymMat B hB) (Classical.propDecidable _)
        (AdjClass.ofSymMat B hB).autCard 0 := by
  classical
  by_cases h : AdjClass.ofSymMat A hA = AdjClass.ofSymMat B hB
  · simp only [h, ↓reduceIte]
    rw [card_matrixIso_eq_autCard (AdjClass.ofSymMat_eq_iff.mp h), AdjClass.autCard_ofSymMat]
  · simp only [h, ↓reduceIte, Fintype.card_eq_zero_iff]
    exact ⟨fun e ↦ h (AdjClass.ofSymMat_eq_iff.mpr ⟨e⟩)⟩

private lemma card_matrixIso_of_classes_fst {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (A : SymMat V₁) (B : SymMat V₂) (hA : A.NoIsolated) (hB : B.NoIsolated) :
    Fintype.card (MatrixIso A B) =
      @ite ℕ (AdjClass.ofSymMat A hA = AdjClass.ofSymMat B hB) (Classical.propDecidable _)
        (AdjClass.ofSymMat A hA).autCard 0 := by
  rw [card_matrixIso_of_classes A B hA hB]
  by_cases h : AdjClass.ofSymMat A hA = AdjClass.ofSymMat B hB <;> simp [h]

private lemma admBlocksClass_eq_ofSymMat_sigmaSum {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SymMat V) (P : PartialPartition (Finset.univ : Finset V)) (hP : Q.IsAdm P) :
    Q.admBlocksClass P hP =
      AdjClass.ofSymMat (SymMat.sigmaSum fun B : P.parts ↦ Q.submat B.1)
        ((SymMat.noIsolated_sigmaSum_iff _).mpr fun B ↦
          ((SymMat.isAdm_iff Q P).mp hP B.1 B.2).noIsolated) := by
  rw [AdjClass.ofSymMat_sigmaSum, SymMat.admBlocksClass_def]

/-- Exact `ℕ` orbit-stabilizer identity from `admPartitionInsertEquiv`:
`(|Aut(N)| * |Aut(M)|) * #{P ∈ Adm(Q) | blocks(P) = {N}, Q // P = {M}} =
  |Aut(Q)| * #{(Λ, pos, ι) | Q(Λ, pos, ι) ≃ Q}`. -/
theorem adm_card_mul_eq_insert_card_mul {S_N V_M V_Q : Type*} [Fintype S_N] [DecidableEq S_N]
    [Fintype V_M] [DecidableEq V_M] [Fintype V_Q] [DecidableEq V_Q]
    {W_N : S_N → Type*} [∀ j, Fintype (W_N j)]
    {N_fam : ∀ j, SymMat (W_N j)} {M : SymMat V_M} {Q : SymMat V_Q}
    (hN : ∀ j, (N_fam j).IsConn) (hM : M.NoIsolated) (hQ : Q.NoIsolated) :
    let hN_no : ∀ j, (N_fam j).NoIsolated := fun j ↦ (hN j).noIsolated
    let hSig : (SymMat.sigmaSum N_fam).NoIsolated :=
      (SymMat.noIsolated_sigmaSum_iff N_fam).mpr hN_no
    let x := AdjClass.ofSymMat (SymMat.sigmaSum N_fam) hSig
    let y := AdjClass.ofSymMat M hM
    let z := AdjClass.ofSymMat Q hQ
    (x.autCard * y.autCard) *
      (@Finset.filter Q.admFinset (fun P : Q.admFinset ↦
        Q.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2) = x ∧
          Q.admQuotClass P.1 = y) (Classical.decPred _) Q.admFinset.attach).card =
      z.autCard *
        (@Finset.filter (InsertSlot W_N M) (fun s : InsertSlot W_N M ↦
          insertSlotClass hN_no hM s = z) (Classical.decPred _) Finset.univ).card := by
  classical
  intro hN_no hSig x y z
  have hcard : Fintype.card (AdmFactorTriple Q N_fam M) =
      Fintype.card (InsertFactorTuple Q N_fam M) :=
    Fintype.card_congr (admPartitionInsertEquiv hN hM hQ)
  have eAdm : AdmFactorTriple Q N_fam M ≃
      Σ P : Q.admFinset,
        MatrixIso (SymMat.sigmaSum fun B : P.1.parts ↦ Q.submat B.1) (SymMat.sigmaSum N_fam) ×
        MatrixIso (Q.contractAdm P.1) M :=
    { toFun := fun t ↦ ⟨t.P, t.φ_N, t.φ_M⟩, invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have eIns : InsertFactorTuple Q N_fam M ≃
      Σ s : InsertSlot W_N M, MatrixIso Q (insertSlotMat N_fam s) :=
    { toFun := fun t ↦ ⟨⟨t.Λ, t.pos, t.ι⟩, t.φ_Q⟩, invFun := fun p ↦ ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hL : Fintype.card (AdmFactorTriple Q N_fam M) =
      (x.autCard * y.autCard) *
        (@Finset.filter Q.admFinset (fun P : Q.admFinset ↦
          Q.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2) = x ∧
            Q.admQuotClass P.1 = y) (Classical.decPred _) Q.admFinset.attach).card := by
    rw [Fintype.card_congr eAdm, Fintype.card_sigma, ← Finset.univ_eq_attach]
    have hterm : ∀ P : Q.admFinset,
        Fintype.card
          (MatrixIso (SymMat.sigmaSum fun B : P.1.parts ↦ Q.submat B.1) (SymMat.sigmaSum N_fam) ×
            MatrixIso (Q.contractAdm P.1) M) =
        if Q.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2) = x ∧ Q.admQuotClass P.1 = y then
          x.autCard * y.autCard
        else 0 := fun P ↦ by
      have hP := SymMat.mem_admFinset_iff.mp P.2
      have hB : (SymMat.sigmaSum fun B : P.1.parts ↦ Q.submat B.1).NoIsolated :=
        (SymMat.noIsolated_sigmaSum_iff _).mpr fun B ↦
          ((SymMat.isAdm_iff Q P.1).mp hP B.1 B.2).noIsolated
      rw [Fintype.card_prod, card_matrixIso_of_classes _ _ hB hSig,
        card_matrixIso_of_classes _ _ (Q.contractAdm_noIsolated P.1) hM,
        ← admBlocksClass_eq_ofSymMat_sigmaSum Q P.1 hP, ← SymMat.admQuotClass_def]
      dsimp only [x, y]
      by_cases h1 : Q.admBlocksClass P.1 hP = AdjClass.ofSymMat (SymMat.sigmaSum N_fam) hSig
      · by_cases h2 : Q.admQuotClass P.1 = AdjClass.ofSymMat M hM
        · simp only [h1, h2, ite_true, and_self]
        · simp only [h1, h2, ite_true, ite_false, true_and, mul_zero]
      · simp only [h1, ite_false, false_and, zero_mul]
    rw [Finset.sum_congr rfl fun P _ ↦ hterm P, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_comm]
    congr 2; ext P; simp
  have hR : Fintype.card (InsertFactorTuple Q N_fam M) =
      z.autCard *
        (@Finset.filter (InsertSlot W_N M) (fun s : InsertSlot W_N M ↦
          insertSlotClass hN_no hM s = z) (Classical.decPred _) Finset.univ).card := by
    rw [Fintype.card_congr eIns, Fintype.card_sigma]
    have hterm : ∀ s : InsertSlot W_N M,
        Fintype.card (MatrixIso Q (insertSlotMat N_fam s)) =
          if insertSlotClass hN_no hM s = z then z.autCard else 0 := fun s ↦ by
      rw [card_matrixIso_of_classes_fst Q (insertSlotMat N_fam s) hQ
        (insertSlotMat_noIsolated hN_no hM s)]
      have hs : AdjClass.ofSymMat (insertSlotMat N_fam s) (insertSlotMat_noIsolated hN_no hM s) =
          insertSlotClass hN_no hM s := rfl
      dsimp only [z]
      by_cases h : insertSlotClass hN_no hM s = AdjClass.ofSymMat Q hQ
      · simp [hs, h]
      · simp [hs, h, Ne.symm h]
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_comm]
    congr 2; ext s; simp
  exact hL.symm.trans (hcard.trans hR)

/-- Core pairing equation: `scaledDualEquivLinear` maps `insertSlotSum N_fam M` to the convolution
product `scaledDualEquivLinear {N} * scaledDualEquivLinear {M}` in `HAdjDual`. -/
theorem scaledDualEquivLinear_insertSlotSum {S_N V_M : Type*} [Fintype S_N] [DecidableEq S_N]
    [Fintype V_M] [DecidableEq V_M] {W_N : S_N → Type*} [∀ j, Fintype (W_N j)]
    {N_fam : ∀ j, SymMat (W_N j)} {M : SymMat V_M}
    (hN : ∀ j, (N_fam j).IsConn) (hM : M.NoIsolated) :
    let hN_no : ∀ j, (N_fam j).NoIsolated := fun j ↦ (hN j).noIsolated
    let x := AdjClass.ofSymMat (SymMat.sigmaSum N_fam)
      ((SymMat.noIsolated_sigmaSum_iff N_fam).mpr hN_no)
    let y := AdjClass.ofSymMat M hM
    scaledDualEquivLinear (insertSlotSum hN_no hM) =
      scaledDualEquivLinear (HAdj.single x 1) * scaledDualEquivLinear (HAdj.single y 1) := by
  classical
  intro hN_no x y
  apply HAdjDual.ext_coeff
  intro z
  obtain ⟨_, Q, hQ, rfl⟩ := AdjClass.exists_rep z
  rw [insertSlotSum, map_sum, HAdjDual.coeff_sum]
  have hLHS : (∑ s : InsertSlot W_N M,
      (scaledDualEquivLinear (HAdj.single (insertSlotClass hN_no hM s) 1)).coeff
        (AdjClass.ofSymMat Q hQ)) =
      ((AdjClass.ofSymMat Q hQ).autCard : ℂ) *
        (((@Finset.filter (InsertSlot W_N M) (fun s : InsertSlot W_N M ↦
          insertSlotClass hN_no hM s = AdjClass.ofSymMat Q hQ)
          (Classical.decPred _) Finset.univ).card : ℕ) : ℂ) := by
    have hterm : ∀ s : InsertSlot W_N M,
        (scaledDualEquivLinear (HAdj.single (insertSlotClass hN_no hM s) 1)).coeff
          (AdjClass.ofSymMat Q hQ) =
        if insertSlotClass hN_no hM s = AdjClass.ofSymMat Q hQ then
          ((AdjClass.ofSymMat Q hQ).autCard : ℂ)
        else 0 := fun s ↦ by
      rw [scaledDualEquivLinear_single, one_mul, HAdjDual.coeff_smul, HAdjDual.coeff_dualBasis]
      by_cases h : insertSlotClass hN_no hM s = AdjClass.ofSymMat Q hQ <;> simp [h]
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2; congr 1; ext s; simp
  have hRHS :
      (scaledDualEquivLinear (HAdj.single x 1) *
          scaledDualEquivLinear (HAdj.single y 1)).coeff (AdjClass.ofSymMat Q hQ) =
      ((x.autCard * y.autCard : ℕ) : ℂ) *
        (((@Finset.filter Q.admFinset (fun P : Q.admFinset ↦
          Q.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2) = x ∧
            Q.admQuotClass P.1 = y) (Classical.decPred _) Q.admFinset.attach).card : ℕ) : ℂ) := by
    rw [scaledDualEquivLinear_single, scaledDualEquivLinear_single, one_mul, one_mul,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, HAdjDual.coeff_smul, HAdjDual.coeff_smul,
      coeff_mul_ofSymMat]
    have hterm : ∀ P ∈ Q.admFinset.attach,
        (dualBasis x).coeff (Q.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2)) *
          (dualBasis y).coeff (Q.admQuotClass P.1) =
        if Q.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2) = x ∧
            Q.admQuotClass P.1 = y then (1 : ℂ) else 0 := fun P _ ↦ by
      simp only [HAdjDual.coeff_dualBasis, eq_comm (a := x), eq_comm (a := y)]
      by_cases h1 : Q.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2) = x <;>
        by_cases h2 : Q.admQuotClass P.1 = y <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_mul, mul_assoc]
    congr 3; congr 1; ext P; simp
  rw [hLHS, hRHS]
  exact_mod_cast (adm_card_mul_eq_insert_card_mul hN hM hQ).symm

/-! ### Repaired Proposition 4.2 (Eq. (4.4)) and Theorem 4.1 (Eq. (4.5)) -/

private noncomputable def unitInsertEmptyIso {V_M W : Type*} [Fintype W]
    (N : SymMat W) (M : SymMat V_M) (pos : ↥(∅ : Finset Unit) ↪ V_M)
    (ι : MultiDecompMap M (fun _ : ↥(∅ : Finset Unit) ↦ W) pos) :
    MatrixIso (insertSlotMat (fun _ : Unit ↦ N) ⟨∅, pos, ι⟩) (N.sum M) :=
  let eL : MatrixIso (SymMat.sigmaSum fun j : {j : Unit // j ∉ (∅ : Finset Unit)} ↦ N) N :=
    { toEquiv :=
        { toFun := fun p ↦ p.2
          invFun := fun w ↦ ⟨⟨(), Finset.notMem_empty ()⟩, w⟩
          left_inv := fun ⟨⟨⟨⟩, _⟩, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_mat := fun ⟨⟨a₁, _⟩, w₁⟩ ⟨⟨a₂, _⟩, w₂⟩ ↦ by
        obtain rfl : a₁ = a₂ := Subsingleton.elim a₁ a₂
        simp }
  let _ : IsEmpty ↥(∅ : Finset Unit) := ⟨fun j ↦ Finset.notMem_empty j.1 j.2⟩
  MatrixIso.sumCongr eL (M.insertMultiEmptyIso _ pos ι)

private def unitMultiToSingleDecomp {V_M W : Type*} [Fintype W] (M : SymMat V_M)
    (pos : ↥(Finset.univ : Finset Unit) ↪ V_M)
    (ι : MultiDecompMap M (fun _ : ↥(Finset.univ : Finset Unit) ↦ W) pos) :
    SingleDecompMap (W := W) M (pos ⟨(), Finset.mem_univ ()⟩) where
  split u w := ι.splitExt ⟨(), Finset.mem_univ ()⟩
    ⟨u.1, fun t h ↦ u.2 (h.trans (congrArg pos (Subsingleton.elim t _)))⟩ w
  sum_split u := (ι.sum_splitExt ⟨(), Finset.mem_univ ()⟩ _).trans
    (M.mat_symm u.1 (pos ⟨(), Finset.mem_univ ()⟩))

private def unitMultiDecompEquiv {V_M W : Type*} [Fintype W] (M : SymMat V_M)
    (pos : ↥(Finset.univ : Finset Unit) ↪ V_M) :
    MultiDecompMap M (fun _ : ↥(Finset.univ : Finset Unit) ↦ W) pos ≃
      SingleDecompMap (W := W) M (pos ⟨(), Finset.mem_univ ()⟩) where
  toFun := unitMultiToSingleDecomp M pos
  invFun ι₀ :=
    { splitExt := fun _ u w ↦ ι₀.split ⟨u.1, u.2 ⟨(), Finset.mem_univ ()⟩⟩ w
      sum_splitExt := fun ⟨⟨⟩, _⟩ u ↦
        (ι₀.sum_split ⟨u.1, u.2 ⟨(), Finset.mem_univ ()⟩⟩).trans
          (M.mat_symm (pos ⟨(), Finset.mem_univ ()⟩) u.1)
      splitCross := fun _ _ _ _ ↦ 0, symm_splitCross := fun _ _ _ _ ↦ rfl
      sum_splitCross := fun a b ↦ by obtain rfl : a = b := Subsingleton.elim a b; simp }
  left_inv ι := by
    ext a
    · rfl
    · rename_i b w₁ w₂
      obtain rfl : a = b := Subsingleton.elim a b
      exact (ι.splitCross_self a w₁ w₂).symm
  right_inv _ := rfl

private noncomputable def unitInsertFullIso {V_M W : Type*} [Fintype W]
    (N : SymMat W) (M : SymMat V_M) (pos : ↥(Finset.univ : Finset Unit) ↪ V_M)
    (ι : MultiDecompMap M (fun _ : ↥(Finset.univ : Finset Unit) ↦ W) pos) :
    MatrixIso (insertSlotMat (fun _ : Unit ↦ N) ⟨Finset.univ, pos, ι⟩)
      (M.insertSingle N (pos ⟨(), Finset.mem_univ ()⟩) (unitMultiToSingleDecomp M pos ι)) :=
  let v₀ := pos ⟨(), Finset.mem_univ ()⟩
  let _ : IsEmpty {j : Unit // j ∉ (Finset.univ : Finset Unit)} :=
    ⟨fun j ↦ j.2 (Finset.mem_univ j.1)⟩
  let eEmpty : MatrixIso
      ((SymMat.sigmaSum fun j : {j : Unit // j ∉ (Finset.univ : Finset Unit)} ↦ N).sum
        (M.insertMulti (fun _ : ↥(Finset.univ : Finset Unit) ↦ N) pos ι))
      (M.insertMulti (fun _ : ↥(Finset.univ : Finset Unit) ↦ N) pos ι) :=
    { toEquiv := Equiv.emptySum _ _
      map_mat := fun x y ↦ by
        rcases x with ⟨j, _⟩ | x
        · exact isEmptyElim j
        · rcases y with ⟨k, _⟩ | y
          · exact isEmptyElim k
          · rfl }
  let eV : MultiInsertVert V_M (fun _ : ↥(Finset.univ : Finset Unit) ↦ W) pos ≃
      SingleInsertVert V_M W v₀ :=
    Equiv.sumCongr
      { toFun := fun p ↦ p.2, invFun := fun w ↦ ⟨⟨(), Finset.mem_univ ()⟩, w⟩,
        left_inv := fun ⟨⟨⟨⟩, _⟩, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
      { toFun := fun u ↦ ⟨u.1, u.2 ⟨(), Finset.mem_univ ()⟩⟩
        invFun := fun u ↦ ⟨u.1, fun t ↦ (Subsingleton.elim t ⟨(), Finset.mem_univ ()⟩).symm ▸ u.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  eEmpty.trans
    { toEquiv := eV
      map_mat := fun x y ↦ by
        rcases x with ⟨⟨⟨⟩, _⟩, w₁⟩ | u₁ <;>
          rcases y with ⟨⟨⟨⟩, _⟩, w₂⟩ | u₂ <;> simp [eV, unitMultiToSingleDecomp] }

private lemma unitInsertFull_adjClass {V_M W : Type*} [Fintype V_M] [DecidableEq V_M] [Fintype W]
    (N : SymMat W) (M : SymMat V_M) (hN : N.IsConn) (hM : M.NoIsolated)
    (pos : ↥(Finset.univ : Finset Unit) ↪ V_M)
    (ι : MultiDecompMap M (fun _ : ↥(Finset.univ : Finset Unit) ↦ W) pos) :
    insertSlotClass (N_fam := fun _ : Unit ↦ N) (fun _ ↦ hN.noIsolated) hM
        ⟨Finset.univ, pos, ι⟩ =
      AdjClass.ofSymMat
        (M.insertSingle N (pos ⟨(), Finset.mem_univ ()⟩) (unitMultiToSingleDecomp M pos ι))
        (SymMat.noIsolated_insertSingle hM hN.noIsolated _ _) := by
  dsimp only [insertSlotClass]
  exact AdjClass.ofSymMat_eq_iff.mpr ⟨unitInsertFullIso N M pos ι⟩

private lemma insertSlotSum_unit {V_M W : Type*} [Fintype V_M] [DecidableEq V_M] [Fintype W]
    {N : SymMat W} {M : SymMat V_M} (hN : N.IsConn) (hM : M.NoIsolated) :
    insertSlotSum (S_N := Unit) (W_N := fun _ ↦ W) (N_fam := fun _ ↦ N)
        (fun _ ↦ hN.noIsolated) hM =
      (∑ v₀ : V_M, ∑ ι : SingleDecompMap (W := W) M v₀,
        HAdj.single (AdjClass.ofSymMat (M.insertSingle N v₀ ι)
          (SymMat.noIsolated_insertSingle hM hN.noIsolated v₀ ι)) 1) +
      HAdj.single (AdjClass.ofSymMat N hN.noIsolated * AdjClass.ofSymMat M hM) 1 := by
  classical
  have hPart : (Finset.univ : Finset (Finset Unit)) = {Finset.univ, ∅} := by
    ext Λ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h : () ∈ Λ
    · left; ext u; simp [h]
    · right; ext u; simp [h]
  have hne : (Finset.univ : Finset Unit) ≠ ∅ := Finset.univ_nonempty.ne_empty
  rw [insertSlotSum, Fintype.sum_sigma, hPart, Finset.sum_pair hne]
  congr 1
  · let ePos : (↥(Finset.univ : Finset Unit) ↪ V_M) ≃ V_M :=
      { toFun := fun pos ↦ pos ⟨(), Finset.mem_univ ()⟩
        invFun := fun v₀ ↦ ⟨fun _ ↦ v₀, fun _ _ _ ↦ Subsingleton.elim _ _⟩
        left_inv := fun pos ↦ by ext ⟨⟨⟩, _⟩; rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_sigma]
    refine Fintype.sum_equiv ePos _ _ fun pos ↦ ?_
    refine Fintype.sum_equiv (unitMultiDecompEquiv M pos) _ _ fun ι ↦ ?_
    rw [unitInsertFull_adjClass N M hN hM pos ι]
    rfl
  · have : IsEmpty ↥(∅ : Finset Unit) := ⟨fun j ↦ Finset.notMem_empty j.1 j.2⟩
    let pos₀ : ↥(∅ : Finset Unit) ↪ V_M := ⟨fun j ↦ isEmptyElim j, fun j ↦ isEmptyElim j⟩
    have huPos : ∀ p : ↥(∅ : Finset Unit) ↪ V_M, p = pos₀ := fun p ↦ by
      ext j; exact isEmptyElim j
    let _ : Unique (↥(∅ : Finset Unit) ↪ V_M) := ⟨⟨pos₀⟩, huPos⟩
    rw [Fintype.sum_sigma, Fintype.sum_unique, Fintype.sum_unique]
    exact congrArg (HAdj.single · 1) <| by
      dsimp only [insertSlotClass]
      exact (AdjClass.ofSymMat_eq_iff.mpr ⟨unitInsertEmptyIso N M default default⟩).trans
        (AdjClass.ofSymMat_sum N M hN.noIsolated hM)

/-- Repaired Proposition 4.2 (`main.tex` lines 3330–3340, Eq. (4.4)) in `HAdjDual`: for
connected `N` and non-isolated (in particular connected) `M`, the product `f_{\{N\}} * f_{\{M\}}`
carries the exact automorphism weight `|Aut(Q)| / (|Aut(N)| * |Aut(M)|)` on each insertion term
and `|Aut(M ⊕ N)| / (|Aut(N)| * |Aut(M)|)` on `f_{\{M\} ⊕ \{N\}}`. -/
theorem prop_4_2_dual_mul_single {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    {M : SymMat V} {N : SymMat W} (hM : M.NoIsolated) (hN : N.IsConn) :
    let x := AdjClass.ofSymMat N hN.noIsolated
    let y := AdjClass.ofSymMat M hM
    dualBasis x * dualBasis y =
      (∑ v₀ : V, ∑ ι : SingleDecompMap (W := W) M v₀,
        (((M.insertSingle N v₀ ι).autCard : ℂ) / ((x.autCard * y.autCard : ℕ) : ℂ)) •
          dualBasis (AdjClass.ofSymMat (M.insertSingle N v₀ ι)
            (SymMat.noIsolated_insertSingle hM hN.noIsolated v₀ ι))) +
      (((y * x).autCard : ℂ) / ((x.autCard * y.autCard : ℕ) : ℂ)) • dualBasis (y * x) := by
  classical
  intro x y
  let N_fam : Unit → SymMat W := fun _ ↦ N
  have hSig : (SymMat.sigmaSum N_fam).NoIsolated :=
    (SymMat.noIsolated_sigmaSum_iff N_fam).mpr fun _ ↦ hN.noIsolated
  have hxEq : AdjClass.ofSymMat (SymMat.sigmaSum N_fam) hSig = x := by
    rw [AdjClass.ofSymMat_sigmaSum _ (fun _ ↦ hN.noIsolated)]; simp [x]
  have hPair := scaledDualEquivLinear_insertSlotSum (N_fam := N_fam) (fun _ ↦ hN) hM
  dsimp only at hPair
  conv_lhs at hPair => rw [insertSlotSum_unit hN hM, map_add, map_sum,
    scaledDualEquivLinear_single, one_mul]
  conv_rhs at hPair => rw [hxEq, scaledDualEquivLinear_single, scaledDualEquivLinear_single,
    one_mul, one_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [show AdjClass.ofSymMat M hM = y from rfl] at hPair
  have hScale : ((x.autCard : ℂ) * (y.autCard : ℂ))⁻¹ •
      (((x.autCard : ℂ) * (y.autCard : ℂ)) • (dualBasis x * dualBasis y)) =
      dualBasis x * dualBasis y := by
    rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero (autCard_cast_ne_zero x) (autCard_cast_ne_zero y)),
      one_smul]
  rw [← hScale, ← hPair, smul_add, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    rw [scaledDualEquivLinear_single, one_mul, smul_smul,
      AdjClass.autCard_ofSymMat (M.insertSingle N v₀ ι) _, Nat.cast_mul, div_eq_inv_mul]
  · rw [smul_smul, mul_comm x y, Nat.cast_mul, div_eq_inv_mul]

private noncomputable def sigmaInsertEmptyIso {S_N V_M : Type*} [DecidableEq S_N]
    {W_N : S_N → Type*} [∀ j, Fintype (W_N j)] (N_fam : ∀ j, SymMat (W_N j)) (M : SymMat V_M)
    (pos : ↥(∅ : Finset S_N) ↪ V_M)
    (ι : MultiDecompMap M (fun j : ↥(∅ : Finset S_N) ↦ W_N j.1) pos) :
    MatrixIso (insertSlotMat N_fam ⟨∅, pos, ι⟩) ((SymMat.sigmaSum N_fam).sum M) :=
  let eL : MatrixIso (SymMat.sigmaSum fun j : {j : S_N // j ∉ (∅ : Finset S_N)} ↦ N_fam j.1)
      (SymMat.sigmaSum N_fam) :=
    { toEquiv :=
        { toFun := fun ⟨j, w⟩ ↦ ⟨j.1, w⟩
          invFun := fun ⟨j, w⟩ ↦ ⟨⟨j, Finset.notMem_empty j⟩, w⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      map_mat := fun ⟨⟨a₁, _⟩, w₁⟩ ⟨⟨a₂, _⟩, w₂⟩ ↦ by
        by_cases h : a₁ = a₂
        · subst h; simp
        · simp [SymMat.sigmaSum_mat_ne, h] }
  let _ : IsEmpty ↥(∅ : Finset S_N) := ⟨fun j ↦ Finset.notMem_empty j.1 j.2⟩
  MatrixIso.sumCongr eL (M.insertMultiEmptyIso _ pos ι)

private lemma insertSlotSum_split {S_N V_M : Type*} [Fintype S_N] [DecidableEq S_N]
    [Fintype V_M] [DecidableEq V_M] {W_N : S_N → Type*} [∀ j, Fintype (W_N j)]
    {N_fam : ∀ j, SymMat (W_N j)} {M : SymMat V_M}
    (hN : ∀ j, (N_fam j).NoIsolated) (hM : M.NoIsolated) :
    let hSig := (SymMat.noIsolated_sigmaSum_iff N_fam).mpr hN
    let x := AdjClass.ofSymMat (SymMat.sigmaSum N_fam) hSig
    let y := AdjClass.ofSymMat M hM
    insertSlotSum hN hM =
      (∑ Λ ∈ (Finset.univ : Finset (Finset S_N)).filter Finset.Nonempty,
        ∑ pos : ↥Λ ↪ V_M, ∑ ι : MultiDecompMap M (fun j : ↥Λ ↦ W_N j.1) pos,
          HAdj.single (insertSlotClass hN hM ⟨Λ, pos, ι⟩) 1) +
      HAdj.single (x * y) 1 := by
  classical
  intro hSig x y
  have hPart : (Finset.univ : Finset (Finset S_N)) =
      insert ∅ ((Finset.univ : Finset (Finset S_N)).filter Finset.Nonempty) := by
    ext Λ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and]
    rw [Finset.nonempty_iff_ne_empty]; tauto
  have hnot : (∅ : Finset S_N) ∉ (Finset.univ : Finset (Finset S_N)).filter Finset.Nonempty := by
    simp
  conv_lhs => rw [insertSlotSum, Fintype.sum_sigma, hPart, Finset.sum_insert hnot, add_comm]
  congr 1
  · simp_rw [Fintype.sum_sigma]
  · have : IsEmpty ↥(∅ : Finset S_N) := ⟨fun j ↦ Finset.notMem_empty j.1 j.2⟩
    let pos₀ : ↥(∅ : Finset S_N) ↪ V_M := ⟨fun j ↦ isEmptyElim j, fun j ↦ isEmptyElim j⟩
    have huPos : ∀ p : ↥(∅ : Finset S_N) ↪ V_M, p = pos₀ := fun p ↦ by
      ext j; exact isEmptyElim j
    let _ : Unique (↥(∅ : Finset S_N) ↪ V_M) := ⟨⟨pos₀⟩, huPos⟩
    rw [Fintype.sum_sigma, Fintype.sum_unique, Fintype.sum_unique]
    exact congrArg (HAdj.single · 1) <| by
      dsimp only [insertSlotClass]
      exact (AdjClass.ofSymMat_eq_iff.mpr ⟨sigmaInsertEmptyIso N_fam M default default⟩).trans
        (AdjClass.ofSymMat_sum (SymMat.sigmaSum N_fam) M hSig hM)

/-- Repaired Theorem 4.1 (`main.tex` lines 3393–3503, Eq. (4.5)): exact `|Aut(-)|`-weighted
formula for `dualBasis x * dualBasis y` in `HAdjDual` via multi-vertex insertions of `N_fam` into
`M`. -/
theorem thm_4_1_dual_mul {S_N V_M : Type*} [Fintype S_N] [DecidableEq S_N]
    [Fintype V_M] [DecidableEq V_M] {W_N : S_N → Type*} [∀ j, Fintype (W_N j)]
    {N_fam : ∀ j, SymMat (W_N j)} {M : SymMat V_M}
    (hN : ∀ j, (N_fam j).IsConn) (hM : M.NoIsolated) :
    let hN_no : ∀ j, (N_fam j).NoIsolated := fun j ↦ (hN j).noIsolated
    let hSig := (SymMat.noIsolated_sigmaSum_iff N_fam).mpr hN_no
    let x := AdjClass.ofSymMat (SymMat.sigmaSum N_fam) hSig
    let y := AdjClass.ofSymMat M hM
    dualBasis x * dualBasis y =
      (∑ Λ ∈ (Finset.univ : Finset (Finset S_N)).filter Finset.Nonempty,
        ∑ pos : ↥Λ ↪ V_M, ∑ ι : MultiDecompMap M (fun j : ↥Λ ↦ W_N j.1) pos,
          (((insertSlotClass hN_no hM ⟨Λ, pos, ι⟩).autCard : ℂ) /
              ((x.autCard * y.autCard : ℕ) : ℂ)) •
            dualBasis (insertSlotClass hN_no hM ⟨Λ, pos, ι⟩)) +
      (((x * y).autCard : ℂ) / ((x.autCard * y.autCard : ℕ) : ℂ)) • dualBasis (x * y) := by
  classical
  intro hN_no hSig x y
  have hPair := scaledDualEquivLinear_insertSlotSum (N_fam := N_fam) hN hM
  dsimp only at hPair
  conv_lhs at hPair =>
    rw [insertSlotSum_split hN_no hM, map_add, map_sum, scaledDualEquivLinear_single, one_mul]
  conv_rhs at hPair =>
    rw [scaledDualEquivLinear_single, scaledDualEquivLinear_single, one_mul, one_mul,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [show AdjClass.ofSymMat (SymMat.sigmaSum N_fam)
        ((SymMat.noIsolated_sigmaSum_iff N_fam).mpr hN_no) = x from rfl,
      show AdjClass.ofSymMat M hM = y from rfl] at hPair
  have hScale : ((x.autCard : ℂ) * (y.autCard : ℂ))⁻¹ •
      (((x.autCard : ℂ) * (y.autCard : ℂ)) • (dualBasis x * dualBasis y)) =
      dualBasis x * dualBasis y := by
    rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero (autCard_cast_ne_zero x) (autCard_cast_ne_zero y)),
      one_smul]
  rw [← hScale, ← hPair, smul_add, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun Λ _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun pos _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    rw [scaledDualEquivLinear_single, one_mul, smul_smul, Nat.cast_mul, div_eq_inv_mul]
  · rw [smul_smul, Nat.cast_mul, div_eq_inv_mul]

/-! ### Insertion multiplication `•`, `HAdjInsert`, Theorem 4.2, and Proposition 4.3 -/

/-- The insertion multiplication `•` (`main.tex` Def. 4.1, Eq. (4.6)) transported from `HAdjDual`
along `scaledDualEquivLinear`. -/
noncomputable def insertMul (a b : HAdj) : HAdj :=
  scaledDualEquivLinear.symm (scaledDualEquivLinear a * scaledDualEquivLinear b)

lemma insertMul_def (a b : HAdj) :
    insertMul a b =
      scaledDualEquivLinear.symm (scaledDualEquivLinear a * scaledDualEquivLinear b) := by rfl

lemma insertMul_add_left (a b c : HAdj) : insertMul (a + b) c = insertMul a c + insertMul b c := by
  simp [insertMul, add_mul]

lemma insertMul_add_right (a b c : HAdj) : insertMul a (b + c) = insertMul a b + insertMul a c := by
  simp [insertMul, mul_add]

lemma insertMul_smul_left (r : ℂ) (a b : HAdj) : insertMul (r • a) b = r • insertMul a b := by
  simp [insertMul]

lemma insertMul_smul_right (r : ℂ) (a b : HAdj) : insertMul a (r • b) = r • insertMul a b := by
  simp [insertMul]

@[simp] theorem one_insertMul (a : HAdj) : insertMul (1 : HAdj) a = a := by simp [insertMul]
@[simp] theorem insertMul_one (a : HAdj) : insertMul a (1 : HAdj) = a := by simp [insertMul]

/-- Theorem 4.2 (`main.tex` lines 3535–3951, Eq. (4.7)): insertion multiplication `•` on `HAdj`
is associative. -/
theorem thm_4_2_insertMul_assoc (a b c : HAdj) :
    insertMul (insertMul a b) c = insertMul a (insertMul b c) := by
  simp [insertMul, mul_assoc]

/-- Definition 4.1 (`main.tex` Eq. (4.6)) in raw slot-sum form for any connected family `N_fam`
and non-isolated `M`: `insertMul {N} {M}` equals `insertSlotSum N_fam M`. -/
theorem def_4_1_eq_insertSlotSum {S_N V_M : Type*} [Fintype S_N] [DecidableEq S_N]
    [Fintype V_M] [DecidableEq V_M] {W_N : S_N → Type*} [∀ j, Fintype (W_N j)]
    {N_fam : ∀ j, SymMat (W_N j)} {M : SymMat V_M}
    (hN : ∀ j, (N_fam j).IsConn) (hM : M.NoIsolated) :
    let hN_no : ∀ j, (N_fam j).NoIsolated := fun j ↦ (hN j).noIsolated
    let x := AdjClass.ofSymMat (SymMat.sigmaSum N_fam)
      ((SymMat.noIsolated_sigmaSum_iff N_fam).mpr hN_no)
    let y := AdjClass.ofSymMat M hM
    insertMul (HAdj.single x 1) (HAdj.single y 1) = insertSlotSum hN_no hM := by
  intro hN_no x y
  apply scaledDualEquivLinear.injective
  rw [insertMul, scaledDualEquivLinear.apply_symm_apply]
  exact (scaledDualEquivLinear_insertSlotSum hN hM).symm

/-- Explicit Definition 4.1 (`main.tex` Eq. (4.6)): `{N} • {M}` expands as the unweighted sum over
all nonempty subsets `Λ ⊆ S_N`, injective insertion positions `pos : ↥Λ ↪ V_M`, and decomposing
maps `ι` plus the disjoint union `{N} ⊕ {M}`. -/
theorem def_4_1_eq_4_6 {S_N V_M : Type*} [Fintype S_N] [DecidableEq S_N]
    [Fintype V_M] [DecidableEq V_M] {W_N : S_N → Type*} [∀ j, Fintype (W_N j)]
    {N_fam : ∀ j, SymMat (W_N j)} {M : SymMat V_M}
    (hN : ∀ j, (N_fam j).IsConn) (hM : M.NoIsolated) :
    let hN_no : ∀ j, (N_fam j).NoIsolated := fun j ↦ (hN j).noIsolated
    let x := AdjClass.ofSymMat (SymMat.sigmaSum N_fam)
      ((SymMat.noIsolated_sigmaSum_iff N_fam).mpr hN_no)
    let y := AdjClass.ofSymMat M hM
    insertMul (HAdj.single x 1) (HAdj.single y 1) =
      (∑ Λ ∈ (Finset.univ : Finset (Finset S_N)).filter Finset.Nonempty,
        ∑ pos : ↥Λ ↪ V_M, ∑ ι : MultiDecompMap M (fun j : ↥Λ ↦ W_N j.1) pos,
          HAdj.single (insertSlotClass hN_no hM ⟨Λ, pos, ι⟩) 1) +
      HAdj.single (x * y) 1 := by
  intro hN_no x y
  exact (def_4_1_eq_insertSlotSum hN hM).trans (insertSlotSum_split hN_no hM)

/-- Single-component case of Definition 4.1 (`main.tex` Eq. (4.6)): for connected `N` and `M`,
`{N} • {M} = ∑_{v₀, ι} {N ↪_{(v₀, ι)} M} + {N ⊕ M}`. -/
theorem def_4_1_eq_4_6_single {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    {M : SymMat V} {N : SymMat W} (hM : M.NoIsolated) (hN : N.IsConn) :
    let x := AdjClass.ofSymMat N hN.noIsolated
    let y := AdjClass.ofSymMat M hM
    insertMul (HAdj.single x 1) (HAdj.single y 1) =
      (∑ v₀ : V, ∑ ι : SingleDecompMap (W := W) M v₀,
        HAdj.single (AdjClass.ofSymMat (M.insertSingle N v₀ ι)
          (SymMat.noIsolated_insertSingle hM hN.noIsolated v₀ ι)) 1) +
      HAdj.single (x * y) 1 := by
  intro x y
  let N_fam : Unit → SymMat W := fun _ ↦ N
  have hSig : (SymMat.sigmaSum N_fam).NoIsolated :=
    (SymMat.noIsolated_sigmaSum_iff N_fam).mpr fun _ ↦ hN.noIsolated
  have hxEq : AdjClass.ofSymMat (SymMat.sigmaSum N_fam) hSig = x := by
    rw [AdjClass.ofSymMat_sigmaSum _ (fun _ ↦ hN.noIsolated)]; simp [x]
  have h := def_4_1_eq_insertSlotSum (N_fam := N_fam) (fun _ ↦ hN) hM
  dsimp only at h
  rw [hxEq, insertSlotSum_unit hN hM] at h
  exact h

/-- Well-definedness of Definition 4.1 (`insertSlotSum`) independent of matrix representatives and
component orderings. -/
theorem insertSlotSum_wellDefined_of_iso {S₁ S₂ V₁ V₂ : Type*} [Fintype S₁] [DecidableEq S₁]
    [Fintype S₂] [DecidableEq S₂] [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {W₁ : S₁ → Type*} {W₂ : S₂ → Type*} [∀ j, Fintype (W₁ j)] [∀ j, Fintype (W₂ j)]
    {N₁ : ∀ j, SymMat (W₁ j)} {N₂ : ∀ j, SymMat (W₂ j)} {M₁ : SymMat V₁} {M₂ : SymMat V₂}
    (hN₁ : ∀ j, (N₁ j).IsConn) (hN₂ : ∀ j, (N₂ j).IsConn)
    (hM₁ : M₁.NoIsolated) (hM₂ : M₂.NoIsolated)
    (eN : MatrixIso (SymMat.sigmaSum N₁) (SymMat.sigmaSum N₂)) (eM : MatrixIso M₁ M₂) :
    insertSlotSum (fun j ↦ (hN₁ j).noIsolated) hM₁ =
      insertSlotSum (fun j ↦ (hN₂ j).noIsolated) hM₂ := by
  have hx : AdjClass.ofSymMat (SymMat.sigmaSum N₁)
      ((SymMat.noIsolated_sigmaSum_iff N₁).mpr fun j ↦ (hN₁ j).noIsolated) =
      AdjClass.ofSymMat (SymMat.sigmaSum N₂)
      ((SymMat.noIsolated_sigmaSum_iff N₂).mpr fun j ↦ (hN₂ j).noIsolated) :=
    AdjClass.ofSymMat_eq_iff.mpr ⟨eN⟩
  have hy : AdjClass.ofSymMat M₁ hM₁ = AdjClass.ofSymMat M₂ hM₂ :=
    AdjClass.ofSymMat_eq_iff.mpr ⟨eM⟩
  rw [← def_4_1_eq_insertSlotSum hN₁ hM₁, ← def_4_1_eq_insertSlotSum hN₂ hM₂, hx, hy]

/-- Carrier `(ℋ_{adj}, •, {0})` equipping the underlying vector space of `HAdj` with the
insertion multiplication `•` (`main.tex` Def. 4.1, lines 3508–3529 & 3962–3963). -/
@[ext]
structure HAdjInsert : Type where
  /-- Underlying vector in `HAdj`. -/
  toHAdj : HAdj

/-- Ring structure on `HAdjInsert` given by `•` (`insertMul`) and unit `{0}`. -/
noncomputable instance instRingHAdjInsert : Ring HAdjInsert :=
  { zero := ⟨0⟩
    add := fun a b ↦ ⟨a.toHAdj + b.toHAdj⟩
    neg := fun a ↦ ⟨-a.toHAdj⟩
    sub := fun a b ↦ ⟨a.toHAdj - b.toHAdj⟩
    nsmul := fun n a ↦ ⟨n • a.toHAdj⟩
    zsmul := fun z a ↦ ⟨z • a.toHAdj⟩
    add_assoc := fun _ _ _ ↦ HAdjInsert.ext (add_assoc _ _ _)
    zero_add := fun _ ↦ HAdjInsert.ext (zero_add _)
    add_zero := fun _ ↦ HAdjInsert.ext (add_zero _)
    nsmul_zero := fun _ ↦ HAdjInsert.ext (zero_nsmul _)
    nsmul_succ := fun _ _ ↦ HAdjInsert.ext (succ_nsmul _ _)
    add_comm := fun _ _ ↦ HAdjInsert.ext (add_comm _ _)
    sub_eq_add_neg := fun _ _ ↦ HAdjInsert.ext (sub_eq_add_neg _ _)
    zsmul_zero' := fun _ ↦ HAdjInsert.ext (zero_zsmul _)
    zsmul_succ' := fun _ _ ↦ HAdjInsert.ext (SubNegMonoid.zsmul_succ' _ _)
    zsmul_neg' := fun _ _ ↦ HAdjInsert.ext (SubNegMonoid.zsmul_neg' _ _)
    neg_add_cancel := fun _ ↦ HAdjInsert.ext (neg_add_cancel _)
    one := ⟨1⟩
    mul := fun a b ↦ ⟨insertMul a.toHAdj b.toHAdj⟩
    npow := @npowRec HAdjInsert ⟨⟨1⟩⟩ ⟨fun a b ↦ ⟨insertMul a.toHAdj b.toHAdj⟩⟩
    natCast := fun n ↦ ⟨(n : ℂ) • (1 : HAdj)⟩
    intCast := fun z ↦ ⟨(z : ℂ) • (1 : HAdj)⟩
    natCast_zero := HAdjInsert.ext (by change ((0 : ℕ) : ℂ) • _ = 0; simp)
    natCast_succ := fun n ↦ HAdjInsert.ext (by
      change ((n + 1 : ℕ) : ℂ) • _ = _; push_cast; rw [add_smul, one_smul]; rfl)
    intCast_ofNat := fun n ↦ HAdjInsert.ext (by change ((n : ℤ) : ℂ) • _ = (n : ℂ) • _; simp)
    intCast_negSucc := fun n ↦ HAdjInsert.ext (by
      change ((Int.negSucc n : ℤ) : ℂ) • (1 : HAdj) = -(((n + 1 : ℕ) : ℂ) • (1 : HAdj))
      exact eq_neg_of_add_eq_zero_left (by
        rw [← add_smul, Int.cast_negSucc, neg_add_cancel, zero_smul]))
    mul_assoc := fun a b c ↦ HAdjInsert.ext (thm_4_2_insertMul_assoc a.toHAdj b.toHAdj c.toHAdj)
    one_mul := fun a ↦ HAdjInsert.ext (one_insertMul a.toHAdj)
    mul_one := fun a ↦ HAdjInsert.ext (insertMul_one a.toHAdj)
    zero_mul := fun _ ↦ HAdjInsert.ext (by
      change insertMul 0 _ = 0; rw [insertMul_def, map_zero, zero_mul, map_zero])
    mul_zero := fun _ ↦ HAdjInsert.ext (by
      change insertMul _ 0 = 0; rw [insertMul_def, map_zero, mul_zero, map_zero])
    left_distrib := fun a b c ↦ HAdjInsert.ext (insertMul_add_right a.toHAdj b.toHAdj c.toHAdj)
    right_distrib := fun a b c ↦ HAdjInsert.ext (insertMul_add_left a.toHAdj b.toHAdj c.toHAdj)
    npow_zero := fun _ ↦ rfl
    npow_succ := fun _ _ ↦ rfl }

/-- Unital associative `ℂ`-algebra structure on `HAdjInsert`. -/
noncomputable instance instAlgebraHAdjInsert : Algebra ℂ HAdjInsert where
  smul c a := ⟨c • a.toHAdj⟩
  algebraMap :=
    { toFun := fun c ↦ ⟨c • (1 : HAdj)⟩
      map_one' := HAdjInsert.ext (by change (1 : ℂ) • (1 : HAdj) = 1; exact one_smul _ _)
      map_mul' c₁ c₂ := HAdjInsert.ext (by
        change (c₁ * c₂) • (1 : HAdj) = insertMul (c₁ • 1) (c₂ • 1)
        rw [insertMul_smul_left, insertMul_smul_right, one_insertMul, smul_smul])
      map_zero' := HAdjInsert.ext (by change (0 : ℂ) • (1 : HAdj) = 0; exact zero_smul _ _)
      map_add' c₁ c₂ := HAdjInsert.ext (by
        change (c₁ + c₂) • (1 : HAdj) = c₁ • 1 + c₂ • 1; exact add_smul _ _ _) }
  commutes' c a := HAdjInsert.ext (by
    change insertMul (c • 1) a.toHAdj = insertMul a.toHAdj (c • 1)
    rw [insertMul_smul_left, insertMul_smul_right, one_insertMul, insertMul_one])
  smul_def' c a := HAdjInsert.ext (by
    change c • a.toHAdj = insertMul (c • 1) a.toHAdj
    rw [insertMul_smul_left, one_insertMul])

/-- Canonical `ℂ`-linear equivalence `HAdjInsert ≃ₗ[ℂ] HAdj`. -/
@[expose] noncomputable def HAdjInsert.linearEquivHAdj : HAdjInsert ≃ₗ[ℂ] HAdj where
  toFun := HAdjInsert.toHAdj; invFun := HAdjInsert.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma HAdjInsert.toHAdj_injective : Function.Injective HAdjInsert.toHAdj :=
  HAdjInsert.linearEquivHAdj.injective

/-- Basis element `{x}` in `HAdjInsert`. -/
@[expose] noncomputable def HAdjInsert.single (x : AdjClass) (c : ℂ) : HAdjInsert :=
  ⟨HAdj.single x c⟩

/-- Linear basis of `HAdjInsert` indexed by `AdjClass`. -/
noncomputable def hadjInsertBasis : Module.Basis AdjClass ℂ HAdjInsert :=
  hadjBasis.map HAdjInsert.linearEquivHAdj.symm

@[simp]
theorem hadjInsertBasis_apply (x : AdjClass) : hadjInsertBasis x = HAdjInsert.single x 1 := by
  simp [hadjInsertBasis, HAdjInsert.single, HAdjInsert.linearEquivHAdj]

@[simp]
theorem hadjInsertBasis_repr_apply (a : HAdjInsert) (x : AdjClass) :
    hadjInsertBasis.repr a x = a.toHAdj.coeff x := by
  classical
  have hcoord : hadjInsertBasis.coord x ∘ₗ HAdjInsert.linearEquivHAdj.symm.toLinearMap =
      Finsupp.lapply x ∘ₗ HAdj.coeffLinearEquiv.toLinearMap := by
    refine hadj_linearMap_ext fun y ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply,
      HAdj.coeffLinearEquiv_apply, HAdj.coeff_single, Finsupp.single_apply]
    change hadjInsertBasis.coord x (HAdjInsert.single y 1) = _
    rw [← hadjInsertBasis_apply y, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, eq_comm]
  exact LinearMap.congr_fun hcoord a.toHAdj

@[simp] theorem HAdjInsert.toHAdj_zero : (0 : HAdjInsert).toHAdj = 0 := by rfl
@[simp] theorem HAdjInsert.toHAdj_one : (1 : HAdjInsert).toHAdj = 1 := by rfl
@[simp] theorem HAdjInsert.toHAdj_single (x : AdjClass) (c : ℂ) :
    (HAdjInsert.single x c).toHAdj = HAdj.single x c := rfl
@[simp] theorem HAdjInsert.toHAdj_add (a b : HAdjInsert) :
    (a + b).toHAdj = a.toHAdj + b.toHAdj := by rfl
@[simp] theorem HAdjInsert.toHAdj_sub (a b : HAdjInsert) :
    (a - b).toHAdj = a.toHAdj - b.toHAdj := by rfl
@[simp] theorem HAdjInsert.toHAdj_neg (a : HAdjInsert) : (-a).toHAdj = -a.toHAdj := by rfl
@[simp] theorem HAdjInsert.toHAdj_smul (c : ℂ) (a : HAdjInsert) :
    (c • a).toHAdj = c • a.toHAdj := by rfl
@[simp] theorem HAdjInsert.toHAdj_mul (a b : HAdjInsert) :
    (a * b).toHAdj = insertMul a.toHAdj b.toHAdj := by rfl
@[simp] theorem HAdjInsert.toHAdj_sum {ι : Type*} (s : Finset ι) (F : ι → HAdjInsert) :
    (∑ i ∈ s, F i).toHAdj = ∑ i ∈ s, (F i).toHAdj :=
  map_sum HAdjInsert.linearEquivHAdj F s

@[simp]
theorem HAdjInsert.single_one_one : HAdjInsert.single (1 : AdjClass) 1 = (1 : HAdjInsert) :=
  HAdjInsert.ext HAdj.single_one_one

theorem HAdjInsert.smul_single (c d : ℂ) (x : AdjClass) :
    c • HAdjInsert.single x d = HAdjInsert.single x (c * d) :=
  HAdjInsert.ext (HAdj.smul_single c d x)

theorem hadjInsert_linearMap_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : HAdjInsert →ₗ[ℂ] M}
    (h : ∀ x : AdjClass, f (HAdjInsert.single x 1) = g (HAdjInsert.single x 1)) : f = g :=
  hadjInsertBasis.ext fun x ↦ by simpa [hadjInsertBasis_apply] using h x

theorem HAdjInsert.sum_single (a : HAdjInsert) :
    (∑ x ∈ a.toHAdj.support, a.toHAdj.coeff x • HAdjInsert.single x 1) = a :=
  HAdjInsert.toHAdj_injective <| by rw [HAdjInsert.toHAdj_sum]; exact a.toHAdj.sum_single

noncomputable instance instNontrivialHAdjInsert : Nontrivial HAdjInsert :=
  ⟨⟨1, 0, fun h ↦ by have := congrArg HAdjInsert.toHAdj h; simp at this⟩⟩

/-- Repaired Proposition 4.3 (`main.tex` lines 3963–3981, Eq. (4.8)): the automorphism-scaled map
`{M} ↦ |Aut(M)| • f_{\{M\}}` is a `ℂ`-algebra isomorphism `HAdjInsert ≃ₐ[ℂ] HAdjDual`. -/
noncomputable def scaledDualEquiv : HAdjInsert ≃ₐ[ℂ] HAdjDual where
  toFun a := scaledDualEquivLinear a.toHAdj
  invFun f := ⟨scaledDualEquivLinear.symm f⟩
  left_inv a := HAdjInsert.ext (scaledDualEquivLinear.left_inv a.toHAdj)
  right_inv f := scaledDualEquivLinear.right_inv f
  map_mul' a b := by
    change scaledDualEquivLinear (insertMul a.toHAdj b.toHAdj) =
      scaledDualEquivLinear a.toHAdj * scaledDualEquivLinear b.toHAdj
    rw [insertMul_def, scaledDualEquivLinear.apply_symm_apply]
  map_add' a b := by
    change scaledDualEquivLinear (a.toHAdj + b.toHAdj) =
      scaledDualEquivLinear a.toHAdj + scaledDualEquivLinear b.toHAdj
    exact map_add _ _ _
  commutes' c := by
    change scaledDualEquivLinear (c • (1 : HAdj)) = algebraMap ℂ HAdjDual c
    rw [map_smul, scaledDualEquivLinear_one, Algebra.algebraMap_eq_smul_one]

/-- Pointwise evaluation of `scaledDualEquiv` on `{M}` (`main.tex` Eq. (4.8), repaired by
`|Aut(M)|`). -/
@[simp]
theorem prop_4_3_scaledDualEquiv_single (x : AdjClass) :
    scaledDualEquiv (HAdjInsert.single x 1) = (x.autCard : ℂ) • dualBasis x := by
  change scaledDualEquivLinear (HAdj.single x 1) = _
  rw [scaledDualEquivLinear_single, one_mul]

@[simp]
theorem scaledDualEquiv_symm_dualBasis (x : AdjClass) :
    scaledDualEquiv.symm (dualBasis x) = ((x.autCard : ℂ)⁻¹) • HAdjInsert.single x 1 :=
  HAdjInsert.ext (scaledDualEquivLinear_symm_dualBasis x)

theorem prop_4_3_scaledDualEquiv_eq_toHAdj (a : HAdjInsert) :
    scaledDualEquiv a = scaledDualEquivLinear a.toHAdj := by rfl

end Papers.arxiv_2309_05009

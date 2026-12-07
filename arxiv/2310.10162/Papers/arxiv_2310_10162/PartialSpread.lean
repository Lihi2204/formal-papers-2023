module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Polujan, Enes Pasalic, Sadmir
   Kudin, Fengrong Zhang, "Bent functions satisfying the dual bent condition and permutations
   with the $(\mathcal{A}_m)$ property", arXiv:2310.10162, https://arxiv.org/abs/2310.10162.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10162.Defs
public import Papers.arxiv_2310_10162.PartialSpreadBase

import Papers.arxiv_2310_10162.PartialSpreadHelper
import Papers.arxiv_2310_10162.PartialSpreadPrep
import Papers.arxiv_2310_10162.PartialSpreadSubspace
import Papers.arxiv_2310_10162.PartialSpreadDimZero
import Papers.arxiv_2310_10162.PartialSpreadDims
import Papers.arxiv_2310_10162.PartialSpreadChunk0
import Papers.arxiv_2310_10162.PartialSpreadChunk1
import Papers.arxiv_2310_10162.PartialSpreadChunk2
import Papers.arxiv_2310_10162.PartialSpreadChunk3
import Papers.arxiv_2310_10162.PartialSpreadChunk4
import Papers.arxiv_2310_10162.PartialSpreadChunk5
import Papers.arxiv_2310_10162.PartialSpreadChunk6
import Papers.arxiv_2310_10162.PartialSpreadChunk7
import Mathlib.Data.Nat.Bitwise
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Dillon's Partial-Spread Class $\mathcal{PS}^{\#}$ and Example 3 Non-Membership

This module defines Dillon's partial-spread families and completed partial-spread class
$\mathcal{PS}^{\#}$ on $\mathbb{F}_2^{2m}$, and proves that the 8-variable bent function of
Section 4.2, Example 3 of `arXiv:2310.10162v1` (`ex45ANF` / `ex45PrintedANF`) lies outside
$\mathcal{PS}^{\#}$.

## Main declarations

- `Papers.arxiv_2310_10162.IsPartialSpreadFamily`: pairwise trivially intersecting
  $m$-dimensional subspaces in $\mathbb{F}_2^{2m}$.
- `Papers.arxiv_2310_10162.psMinusClass`, `Papers.arxiv_2310_10162.psPlusClass`,
  `Papers.arxiv_2310_10162.psClass`, `Papers.arxiv_2310_10162.psCompletedClass`:
  $\mathcal{PS}^-$, $\mathcal{PS}^+$, $\mathcal{PS}$, and $\mathcal{PS}^{\#}$.
- `Papers.arxiv_2310_10162.isEAEquivalent_concat4_maioranaMcFarlandField_basis`: basis-change
  extended-affine equivalence for 4-concatenations of `maioranaMcFarlandField`.
- `Papers.arxiv_2310_10162.not_mem_psCompletedClass_of_eq_ex45ANF`: proof that Example 3's
  40-monomial bent function is not in $\mathcal{PS}^{\#}$.
-/

public section

namespace Papers.arxiv_2310_10162

open BooleanFunction Finset

/-! ### 1. Dillon's Partial-Spread Classes $\mathcal{PS}^-, \mathcal{PS}^+, \mathcal{PS}^{\#}$ -/

section PartialSpreadDefs

/-- A partial spread family of order $N$ in $\mathbb{F}_2^{2m}$: $N$ pairwise trivially
intersecting $m$-dimensional $\mathbb{F}_2$-subspaces of $\mathbb{F}_2^{2m}$. -/
@[expose]
def IsPartialSpreadFamily {m N : ℕ}
    (E : Fin N → Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) : Prop :=
  (∀ i, Module.finrank (ZMod 2) (E i) = m) ∧ (∀ i j, i ≠ j → E i ⊓ E j = ⊥)

/-- Definitional unfolding of `IsPartialSpreadFamily`. -/
lemma isPartialSpreadFamily_def {m N : ℕ}
    (E : Fin N → Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) :
    IsPartialSpreadFamily E =
      ((∀ i, Module.finrank (ZMod 2) (E i) = m) ∧ (∀ i j, i ≠ j → E i ⊓ E j = ⊥)) := rfl

/-- Dillon's partial spread class $\mathcal{PS}^- \subseteq \mathcal{B}_{2m}$ ($m \ge 1$). -/
@[expose]
def psMinusClass (m : ℕ) : Set ((Fin (2 * m) → ZMod 2) → ZMod 2) :=
  {g | ∃ _ : 1 ≤ m,
    ∃ E : Fin (2 ^ (m - 1)) → Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
      IsPartialSpreadFamily E ∧
      ∀ x : Fin (2 * m) → ZMod 2, g x = 1 ↔ x ≠ 0 ∧ ∃ i, x ∈ E i}

/-- Definitional unfolding of `psMinusClass`. -/
lemma psMinusClass_def (m : ℕ) :
    psMinusClass m =
      {g | ∃ _ : 1 ≤ m,
        ∃ E : Fin (2 ^ (m - 1)) → Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
          IsPartialSpreadFamily E ∧
          ∀ x : Fin (2 * m) → ZMod 2, g x = 1 ↔ x ≠ 0 ∧ ∃ i, x ∈ E i} := rfl

@[simp, grind =]
lemma mem_psMinusClass_iff {m : ℕ} (hm : 1 ≤ m) {g : (Fin (2 * m) → ZMod 2) → ZMod 2} :
    g ∈ psMinusClass m ↔
      ∃ E : Fin (2 ^ (m - 1)) → Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        IsPartialSpreadFamily E ∧
        ∀ x : Fin (2 * m) → ZMod 2, g x = 1 ↔ x ≠ 0 ∧ ∃ i, x ∈ E i :=
  ⟨fun ⟨_, E, hE, hg⟩ ↦ ⟨E, hE, hg⟩, fun ⟨E, hE, hg⟩ ↦ ⟨hm, E, hE, hg⟩⟩

/-- Dillon's partial spread class $\mathcal{PS}^+ \subseteq \mathcal{B}_{2m}$ ($m \ge 1$). -/
@[expose]
def psPlusClass (m : ℕ) : Set ((Fin (2 * m) → ZMod 2) → ZMod 2) :=
  {g | ∃ _ : 1 ≤ m,
    ∃ E : Fin (2 ^ (m - 1) + 1) → Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
      IsPartialSpreadFamily E ∧
      ∀ x : Fin (2 * m) → ZMod 2, g x = 1 ↔ ∃ i, x ∈ E i}

/-- Definitional unfolding of `psPlusClass`. -/
lemma psPlusClass_def (m : ℕ) :
    psPlusClass m =
      {g | ∃ _ : 1 ≤ m,
        ∃ E : Fin (2 ^ (m - 1) + 1) → Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
          IsPartialSpreadFamily E ∧
          ∀ x : Fin (2 * m) → ZMod 2, g x = 1 ↔ ∃ i, x ∈ E i} := rfl

@[simp, grind =]
lemma mem_psPlusClass_iff {m : ℕ} (hm : 1 ≤ m) {g : (Fin (2 * m) → ZMod 2) → ZMod 2} :
    g ∈ psPlusClass m ↔
      ∃ E : Fin (2 ^ (m - 1) + 1) → Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        IsPartialSpreadFamily E ∧
        ∀ x : Fin (2 * m) → ZMod 2, g x = 1 ↔ ∃ i, x ∈ E i :=
  ⟨fun ⟨_, E, hE, hg⟩ ↦ ⟨E, hE, hg⟩, fun ⟨E, hE, hg⟩ ↦ ⟨hm, E, hE, hg⟩⟩

/-- Dillon's partial spread class $\mathcal{PS} = \mathcal{PS}^- \cup \mathcal{PS}^+$. -/
@[expose]
def psClass (m : ℕ) : Set ((Fin (2 * m) → ZMod 2) → ZMod 2) :=
  psMinusClass m ∪ psPlusClass m

/-- Definitional unfolding of `psClass`. -/
lemma psClass_def (m : ℕ) : psClass m = (psMinusClass m ∪ psPlusClass m) := rfl

@[simp, grind =]
lemma mem_psClass_iff {m : ℕ} {g : (Fin (2 * m) → ZMod 2) → ZMod 2} :
    g ∈ psClass m ↔ g ∈ psMinusClass m ∨ g ∈ psPlusClass m := Iff.rfl

/-- Completed partial spread class $\mathcal{PS}^{\#} := (\mathcal{PS})^{\#}$. -/
@[expose]
def psCompletedClass (m : ℕ) : Set ((Fin (2 * m) → ZMod 2) → ZMod 2) :=
  eaClosure (psClass m)

/-- Definitional unfolding of `psCompletedClass`. -/
lemma psCompletedClass_def (m : ℕ) : psCompletedClass m = eaClosure (psClass m) := rfl

lemma mem_psCompletedClass_iff_exists_isEAEquivalent {m : ℕ}
    {f : (Fin (2 * m) → ZMod 2) → ZMod 2} :
    f ∈ psCompletedClass m ↔ ∃ g ∈ psClass m, IsEAEquivalent g f := Iff.rfl

end PartialSpreadDefs

/-! ### 2. Basis-Change EA Equivalence Helper -/

/-- Changing the vector-space basis of $F$ yields an extended-affine equivalent 4-concatenation of
`maioranaMcFarlandField` functions. -/
lemma isEAEquivalent_concat4_maioranaMcFarlandField_basis {m : ℕ} {F : Type*} [Field F]
    [Algebra (ZMod 2) F] (B₁ B₂ : Module.Basis (Fin m) (ZMod 2) F)
    (π₁ π₂ π₃ π₄ : Equiv.Perm F) (h₁ h₂ h₃ h₄ : F → ZMod 2) :
    IsEAEquivalent
      (concat4 (maioranaMcFarlandField B₁ π₁ h₁) (maioranaMcFarlandField B₁ π₂ h₂)
        (maioranaMcFarlandField B₁ π₃ h₃) (maioranaMcFarlandField B₁ π₄ h₄))
      (concat4 (maioranaMcFarlandField B₂ π₁ h₁) (maioranaMcFarlandField B₂ π₂ h₂)
        (maioranaMcFarlandField B₂ π₃ h₃) (maioranaMcFarlandField B₂ π₄ h₄)) := by
  let T : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) := B₂.equivFun.symm.trans B₁.equivFun
  have hT : ∀ u : Fin m → ZMod 2, B₁.equivFun.symm (T u) = B₂.equivFun.symm u := fun u ↦ by
    simp [T]
  let L₂m : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2) :=
    { toFun := fun z ↦
        equalBlockEquiv m (T ((equalBlockEquiv m).symm z).1, T ((equalBlockEquiv m).symm z).2)
      map_add' := fun u v ↦ by
        rw [map_add, Prod.fst_add, Prod.snd_add, map_add, map_add, ← Prod.mk_add_mk, map_add]
      map_smul' := fun c u ↦ by
        rw [map_smul, Prod.smul_fst, Prod.smul_snd, map_smul, map_smul, ← Prod.smul_mk, map_smul]
        rfl
      invFun := fun z ↦
        equalBlockEquiv m
          (T.symm ((equalBlockEquiv m).symm z).1, T.symm ((equalBlockEquiv m).symm z).2)
      left_inv := fun z ↦ by
        simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, Prod.mk.eta]
      right_inv := fun z ↦ by
        simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, Prod.mk.eta] }
  let L : (Fin (2 * m + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m + 2) → ZMod 2) :=
    { toFun := fun z ↦
        (splitLastTwo (2 * m)).symm (L₂m (splitLastTwo (2 * m) z).1, (splitLastTwo (2 * m) z).2)
      map_add' := fun u v ↦ by
        rw [map_add, Prod.fst_add, Prod.snd_add, map_add, ← Prod.mk_add_mk, map_add]
      map_smul' := fun c u ↦ by
        rw [map_smul, Prod.smul_fst, Prod.smul_snd, map_smul, ← Prod.smul_mk, map_smul]; rfl
      invFun := fun z ↦
        (splitLastTwo (2 * m)).symm
          (L₂m.symm (splitLastTwo (2 * m) z).1, (splitLastTwo (2 * m) z).2)
      left_inv := fun z ↦ by
        simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, Prod.mk.eta]
      right_inv := fun z ↦ by
        simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, Prod.mk.eta] }
  rw [isEAEquivalent_iff]
  refine ⟨L, 0, 0, 0, fun z ↦ ?_⟩
  have hS : splitLastTwo (2 * m) (L z) =
      (L₂m (splitLastTwo (2 * m) z).1, (splitLastTwo (2 * m) z).2) :=
    (splitLastTwo (2 * m)).apply_symm_apply _
  have hmm : ∀ (π : Equiv.Perm F) (h : F → ZMod 2) (u : Fin (2 * m) → ZMod 2),
      maioranaMcFarlandField B₁ π h (L₂m u) = maioranaMcFarlandField B₂ π h u := fun π h u ↦ by
    have hL2 : (equalBlockEquiv m).symm (L₂m u) =
        (T ((equalBlockEquiv m).symm u).1, T ((equalBlockEquiv m).symm u).2) :=
      (equalBlockEquiv m).symm_apply_apply _
    rw [maioranaMcFarlandField_def, maioranaMcFarlandField_def, hL2, hT, hT]
  simp only [add_zero, zero_dotProduct]
  rw [concat4_def, concat4_def, hS]
  dsimp only
  rw [hmm, hmm, hmm, hmm]

/-! ### 3. Partial-Spread Walsh Value at Zero and EA Reduction -/

section PartialSpreadWalsh

private lemma ps_nonzero_finset_card {N : ℕ}
    {E : Fin N → Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hE : IsPartialSpreadFamily (m := 4) E) :
    let _inst : ∀ i, DecidablePred (fun y : Fin 8 → ZMod 2 ↦ y ∈ E i ∧ y ≠ 0) :=
      fun _ ↦ Classical.decPred _
    ((Finset.univ : Finset (Fin N)).biUnion
      (fun i ↦ Finset.univ.filter (fun y : Fin 8 → ZMod 2 ↦ y ∈ E i ∧ y ≠ 0))).card =
      N * 15 := by
  classical
  let T : Fin N → Finset (Fin 8 → ZMod 2) :=
    fun i ↦ Finset.univ.filter (fun y : Fin 8 → ZMod 2 ↦ y ∈ E i ∧ y ≠ 0)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N)) T := fun i _ j _ hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro y hyi hyj
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hyi hyj
    have hbot : y ∈ E i ⊓ E j := ⟨hyi.1, hyj.1⟩
    rw [hE.2 i j hij, Submodule.mem_bot] at hbot
    exact hyi.2 hbot
  have hcardT : ∀ i : Fin N, (T i).card = 15 := fun i ↦ by
    have hins : insert (0 : Fin 8 → ZMod 2) (T i) = Finset.univ.filter (· ∈ E i) := by
      ext y
      simp only [Finset.mem_insert, T, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨hy, _⟩)
        · exact (E i).zero_mem
        · exact hy
      · intro hy
        by_cases hy0 : y = 0
        · exact Or.inl hy0
        · exact Or.inr ⟨hy, hy0⟩
    have hnot : (0 : Fin 8 → ZMod 2) ∉ T i := by simp [T]
    have hc := congrArg Finset.card hins
    rw [Finset.card_insert_of_notMem hnot, finrank_zmod2_subspace_card (E i), hE.1 i] at hc
    omega
  convert Finset.card_biUnion (fun i _ j _ hij ↦ hdisj (Finset.mem_univ i) (Finset.mem_univ j) hij)
  simp [hcardT]

private lemma walshHadamardInt_zero_of_mem_psMinusClass
    {g : (Fin 8 → ZMod 2) → ZMod 2} (hg : g ∈ psMinusClass 4) :
    walshHadamardInt g 0 = 16 := by
  classical
  rw [mem_psMinusClass_iff (by omega)] at hg
  obtain ⟨E, hE, hgE⟩ := hg
  have hnorm : hammingNorm (fun y ↦ g y + dotProduct 0 y) =
      (Finset.univ.filter (fun y : Fin 8 → ZMod 2 ↦ g y = 1)).card := by
    simp only [hammingNorm, zero_dotProduct, add_zero]
    congr 1; ext y
    rcases zmod2_cases (g y) with h | h <;> simp [h]
  have hfilt : Finset.univ.filter (fun y : Fin 8 → ZMod 2 ↦ g y = 1) =
      (Finset.univ : Finset (Fin 8)).biUnion
        (fun i ↦ Finset.univ.filter (fun y : Fin 8 → ZMod 2 ↦ y ∈ E i ∧ y ≠ 0)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hgE y]
    exact ⟨fun ⟨hy0, i, hi⟩ ↦ ⟨i, hi, hy0⟩, fun ⟨i, hi, hy0⟩ ↦ ⟨hy0, i, hi⟩⟩
  have hcard : (Finset.univ.filter (fun y : Fin 8 → ZMod 2 ↦ g y = 1)).card = 8 * 15 := by
    rw [hfilt]; convert ps_nonzero_finset_card hE
  rw [walshHadamardInt_eq_two_pow_sub_two_mul_hammingNorm, hnorm, hcard]
  norm_num

private lemma walshHadamardInt_zero_of_mem_psPlusClass
    {g : (Fin 8 → ZMod 2) → ZMod 2} (hg : g ∈ psPlusClass 4) :
    walshHadamardInt g 0 = -16 := by
  classical
  rw [mem_psPlusClass_iff (by omega)] at hg
  obtain ⟨E, hE, hgE⟩ := hg
  have hnorm : hammingNorm (fun y ↦ g y + dotProduct 0 y) =
      (Finset.univ.filter (fun y : Fin 8 → ZMod 2 ↦ g y = 1)).card := by
    simp only [hammingNorm, zero_dotProduct, add_zero]
    congr 1; ext y
    rcases zmod2_cases (g y) with h | h <;> simp [h]
  have hfilt : Finset.univ.filter (fun y : Fin 8 → ZMod 2 ↦ g y = 1) =
      insert 0 ((Finset.univ : Finset (Fin 9)).biUnion
        (fun i ↦ Finset.univ.filter (fun y : Fin 8 → ZMod 2 ↦ y ∈ E i ∧ y ≠ 0))) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_biUnion, hgE y]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · exact Or.inr ⟨i, hi, hy0⟩
    · rintro (rfl | ⟨i, hi, _⟩)
      · exact ⟨0, (E 0).zero_mem⟩
      · exact ⟨i, hi⟩
  have hnot0 : (0 : Fin 8 → ZMod 2) ∉ (Finset.univ : Finset (Fin 9)).biUnion
      (fun i ↦ Finset.univ.filter (fun y : Fin 8 → ZMod 2 ↦ y ∈ E i ∧ y ≠ 0)) := by
    simp
  have hcard : (Finset.univ.filter (fun y : Fin 8 → ZMod 2 ↦ g y = 1)).card = 1 + 9 * 15 := by
    rw [hfilt, Finset.card_insert_of_notMem hnot0, add_comm]
    congr 1; convert ps_nonzero_finset_card hE
  rw [walshHadamardInt_eq_two_pow_sub_two_mul_hammingNorm, hnorm, hcard]
  norm_num

private lemma isPartialSpreadFamily_comap {m N : ℕ}
    (A : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2))
    {E : Fin N → Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)}
    (hE : IsPartialSpreadFamily E) :
    IsPartialSpreadFamily (fun i ↦ (E i).comap A.toLinearMap) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hmap : ((E i).comap A.toLinearMap).map A.toLinearMap = E i :=
      Submodule.map_comap_eq_self (by simp)
    have hfr := LinearEquiv.finrank_map_eq A ((E i).comap A.toLinearMap)
    change Module.finrank (ZMod 2) (((E i).comap A.toLinearMap).map A.toLinearMap) =
      Module.finrank (ZMod 2) ((E i).comap A.toLinearMap) at hfr
    rw [hmap] at hfr
    rw [← hfr, hE.1 i]
  · ext x
    simp only [Submodule.mem_inf, Submodule.mem_comap, LinearEquiv.coe_coe, Submodule.mem_bot]
    constructor
    · intro hx
      have hbot : A x ∈ E i ⊓ E j := hx
      rw [hE.2 i j hij, Submodule.mem_bot] at hbot
      exact A.injective (by simpa using hbot)
    · rintro rfl
      simp

private lemma whNeg_bit_eq_of_sign (c0 u : Fin 8 → ZMod 2)
    (hW : walshHadamardInt ex45ANF c0 = zmod2SignInt (ex45ANF u + dotProduct c0 u) * 16) :
    ((whNegMaskVal >>> vecToNat c0) &&& 1) =
      (ex45ANF u).val ^^^ parity8 (vecToNat c0 &&& vecToNat u) := by
  rw [walshHadamardInt_ex45ANF c0] at hW
  have hdot : dotProduct c0 u = ((parity8 (vecToNat c0 &&& vecToNat u) : ℕ) : ZMod 2) :=
    dotProduct_eq_parity8 c0 u
  have hpar : parity8 (vecToNat c0 &&& vecToNat u) < 2 := by
    rw [parity8_def]; exact and_one_lt_two _
  have hfu_lt : (ex45ANF u).val < 2 := zmod2_val_lt _
  have hbit : (whNegMaskVal >>> vecToNat c0) &&& 1 = 0 ∨
      (whNegMaskVal >>> vecToNat c0) &&& 1 = 1 := by
    have := and_one_lt_two (whNegMaskVal >>> vecToNat c0); omega
  have hsum : ex45ANF u + dotProduct c0 u =
      (((ex45ANF u).val ^^^ parity8 (vecToNat c0 &&& vecToNat u) : ℕ) : ZMod 2) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (ex45ANF u), hdot]
    exact (zmod2_nat_xor _ _ hfu_lt hpar).symm
  have hxor_lt : (ex45ANF u).val ^^^ parity8 (vecToNat c0 &&& vecToNat u) < 2 :=
    nat_xor_lt_two hfu_lt hpar
  rw [hsum] at hW
  rcases hbit with hb | hb
  · rw [hb] at hW ⊢
    by_cases hx0 : (ex45ANF u).val ^^^ parity8 (vecToNat c0 &&& vecToNat u) = 0
    · exact hx0.symm
    · have hx1 : (ex45ANF u).val ^^^ parity8 (vecToNat c0 &&& vecToNat u) = 1 := by omega
      rw [hx1] at hW; norm_num [zmod2SignInt] at hW
  · rw [hb] at hW ⊢
    by_cases hx0 : (ex45ANF u).val ^^^ parity8 (vecToNat c0 &&& vecToNat u) = 0
    · rw [hx0] at hW; norm_num [zmod2SignInt] at hW
    · have hx1 : (ex45ANF u).val ^^^ parity8 (vecToNat c0 &&& vecToNat u) = 1 := by omega
      exact hx1.symm

private lemma whNeg_bit_eq_of_ea_psMinus {g : (Fin 8 → ZMod 2) → ZMod 2}
    (hg : g ∈ psMinusClass 4)
    (A : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2))
    (b c0 : Fin 8 → ZMod 2) (d : ZMod 2)
    (hEq : ∀ x, ex45ANF x = g (A x + b) + dotProduct c0 x + d) :
    ((whNegMaskVal >>> vecToNat c0) &&& 1) =
      (ex45ANF (A.symm b)).val ^^^ parity8 (vecToNat c0 &&& vecToNat (A.symm b)) := by
  have hg0 : g 0 = 0 := by
    rw [mem_psMinusClass_iff (by omega)] at hg
    obtain ⟨_, _, hgE⟩ := hg
    rcases zmod2_cases (g 0) with h0 | h1
    · exact h0
    · exfalso; exact ((hgE 0).mp h1).1 rfl
  set u := A.symm b
  have hAu : A u + b = 0 := by
    dsimp [u]; rw [A.apply_symm_apply, zmod2_vec_add_self]
  have hfu : ex45ANF u = dotProduct c0 u + d := by
    rw [hEq u, hAu, hg0, zero_add]
  have hd : d = ex45ANF u + dotProduct c0 u := by
    have : ∀ x y : ZMod 2, y = x + y + x := by decide
    rw [hfu]; exact this (dotProduct c0 u) d
  refine whNeg_bit_eq_of_sign c0 u ?_
  have hfun : ex45ANF = fun x ↦ g (A x + b) + dotProduct c0 x + d := funext hEq
  conv_lhs =>
    rw [hfun, walshHadamardInt_comp_linearEquiv_add g A b c0 d c0,
      zmod2_vec_add_self c0, map_zero, zero_dotProduct, zero_add,
      walshHadamardInt_zero_of_mem_psMinusClass hg, hd]

private lemma whNeg_bit_eq_of_ea_psPlus {g : (Fin 8 → ZMod 2) → ZMod 2}
    (hg : g ∈ psPlusClass 4)
    (A : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2))
    (b c0 : Fin 8 → ZMod 2) (d : ZMod 2)
    (hEq : ∀ x, ex45ANF x = g (A x + b) + dotProduct c0 x + d) :
    ((whNegMaskVal >>> vecToNat c0) &&& 1) =
      (ex45ANF (A.symm b)).val ^^^ parity8 (vecToNat c0 &&& vecToNat (A.symm b)) := by
  have hg0 : g 0 = 1 := by
    rw [mem_psPlusClass_iff (by omega)] at hg
    obtain ⟨E, _, hgE⟩ := hg
    exact (hgE 0).mpr ⟨0, (E 0).zero_mem⟩
  set u := A.symm b
  have hAu : A u + b = 0 := by
    dsimp [u]; rw [A.apply_symm_apply, zmod2_vec_add_self]
  have hfu : ex45ANF u = 1 + dotProduct c0 u + d := by
    rw [hEq u, hAu, hg0]
  have hd : d = 1 + ex45ANF u + dotProduct c0 u := by
    have : ∀ x y : ZMod 2, y = 1 + (1 + x + y) + x := by decide
    rw [hfu]; exact this (dotProduct c0 u) d
  refine whNeg_bit_eq_of_sign c0 u ?_
  have hfun : ex45ANF = fun x ↦ g (A x + b) + dotProduct c0 x + d := funext hEq
  conv_lhs =>
    rw [hfun, walshHadamardInt_comp_linearEquiv_add g A b c0 d c0,
      zmod2_vec_add_self c0, map_zero, zero_dotProduct, zero_add,
      walshHadamardInt_zero_of_mem_psPlusClass hg, hd,
      show (1 : ZMod 2) + ex45ANF u + dotProduct c0 u = (ex45ANF u + dotProduct c0 u) + 1 by ring,
      zmod2SignInt_add, show zmod2SignInt 1 = -1 from rfl]
  ring

end PartialSpreadWalsh

/-! ### 4. Kernel Tables and Four-Point Affine Bridges -/

section AffineFourPoint

private lemma checkUwAll_lt32 {uw : ℕ} (huw : uw < 32) : checkUwAll uw = true := by
  interval_cases uw
  · exact chunk0_ok.1
  · exact chunk0_ok.2.1
  · exact chunk0_ok.2.2.1
  · exact chunk0_ok.2.2.2
  · exact chunk1_ok.1
  · exact chunk1_ok.2.1
  · exact chunk1_ok.2.2.1
  · exact chunk1_ok.2.2.2
  · exact chunk2_ok.1
  · exact chunk2_ok.2.1
  · exact chunk2_ok.2.2.1
  · exact chunk2_ok.2.2.2
  · exact chunk3_ok.1
  · exact chunk3_ok.2.1
  · exact chunk3_ok.2.2.1
  · exact chunk3_ok.2.2.2
  · exact chunk4_ok.1
  · exact chunk4_ok.2.1
  · exact chunk4_ok.2.2.1
  · exact chunk4_ok.2.2.2
  · exact chunk5_ok.1
  · exact chunk5_ok.2.1
  · exact chunk5_ok.2.2.1
  · exact chunk5_ok.2.2.2
  · exact chunk6_ok.1
  · exact chunk6_ok.2.1
  · exact chunk6_ok.2.2.1
  · exact chunk6_ok.2.2.2
  · exact chunk7_ok.1
  · exact chunk7_ok.2.1
  · exact chunk7_ok.2.2.1
  · exact chunk7_ok.2.2.2

private lemma ex45ANF_val_eq_fFast (u : Fin 8 → ZMod 2) :
    (ex45ANF u).val = fFast (vecToNat (split35 u).1) (vecToNat (split35 u).2) := by
  have hu : ex45ANF u =
      (fFast (vecToNat (split35 u).1) (vecToNat (split35 u).2) : ZMod 2) := by
    conv_lhs => rw [← split35.symm_apply_apply u, ex45ANF_eq_fFast]
  rw [hu, ZMod.val_natCast, Nat.mod_eq_of_lt (fFast_lt_two _ _)]

private lemma psMinus_affProp {g : (Fin 8 → ZMod 2) → ZMod 2}
    {E : Fin 8 → Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hgE : ∀ x : Fin 8 → ZMod 2, g x = 1 ↔ x ≠ 0 ∧ ∃ i, x ∈ E i)
    (A : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2))
    (b c0 : Fin 8 → ZMod 2) (d : ZMod 2)
    (hEq : ∀ x, ex45ANF x = g (A x + b) + dotProduct c0 x + d) (i : Fin 8) :
    PsAffProp 1 (A.symm b) c0 ((E i).comap A.toLinearMap) := by
  set u := A.symm b
  have hAu : A u + b = 0 := by dsimp [u]; rw [A.apply_symm_apply, zmod2_vec_add_self]
  have hg0 : g 0 = 0 := by
    rcases zmod2_cases (g 0) with h0 | h1
    · exact h0
    · exfalso; exact ((hgE 0).mp h1).1 rfl
  have hfu : ex45ANF u = dotProduct c0 u + d := by rw [hEq u, hAu, hg0, zero_add]
  intro v hv hv0
  have hAv0 : A v ≠ 0 := fun h ↦ hv0 (A.injective (by simpa using h))
  have hAvE : A v ∈ E i := hv
  have hg1 : g (A (u + v) + b) = 1 := by
    rw [map_add, add_assoc, add_comm (A v) b, ← add_assoc, hAu, zero_add]
    exact (hgE (A v)).mpr ⟨hAv0, i, hAvE⟩
  rw [hEq (u + v), hg1, hfu, dotProduct_add]
  have hid : ∀ x y z : ZMod 2, (1 + (x + y) + z) + (x + z) + 1 = y := by decide
  exact hid (dotProduct c0 u) (dotProduct c0 v) d

private lemma psPlus_aff_all {g : (Fin 8 → ZMod 2) → ZMod 2}
    {E : Fin 9 → Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hgE : ∀ x : Fin 8 → ZMod 2, g x = 1 ↔ ∃ i, x ∈ E i)
    (A : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2))
    (b c0 : Fin 8 → ZMod 2) (d : ZMod 2)
    (hEq : ∀ x, ex45ANF x = g (A x + b) + dotProduct c0 x + d) (i : Fin 9) :
    ∀ v ∈ (E i).comap A.toLinearMap,
      ex45ANF (A.symm b + v) + ex45ANF (A.symm b) = dotProduct c0 v := by
  set u := A.symm b
  have hAu : A u + b = 0 := by dsimp [u]; rw [A.apply_symm_apply, zmod2_vec_add_self]
  have hg0 : g 0 = 1 := (hgE 0).mpr ⟨0, (E 0).zero_mem⟩
  have hfu : ex45ANF u = 1 + dotProduct c0 u + d := by rw [hEq u, hAu, hg0]
  intro v hv
  have hAvE : A v ∈ E i := hv
  have hg1 : g (A (u + v) + b) = 1 := by
    rw [map_add, add_assoc, add_comm (A v) b, ← add_assoc, hAu, zero_add]
    exact (hgE (A v)).mpr ⟨i, hAvE⟩
  rw [hEq (u + v), hg1, hfu, dotProduct_add]
  have hid : ∀ x y z : ZMod 2, (1 + (x + y) + z) + (1 + x + z) = y := by decide
  exact hid (dotProduct c0 u) (dotProduct c0 v) d

private lemma psPlus_affProp {g : (Fin 8 → ZMod 2) → ZMod 2}
    {E : Fin 9 → Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hgE : ∀ x : Fin 8 → ZMod 2, g x = 1 ↔ ∃ i, x ∈ E i)
    (A : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2))
    (b c0 : Fin 8 → ZMod 2) (d : ZMod 2)
    (hEq : ∀ x, ex45ANF x = g (A x + b) + dotProduct c0 x + d) (i : Fin 9) :
    PsAffProp (0 : ZMod 2) (A.symm b) c0 ((E i).comap A.toLinearMap) := by
  intro v hv _
  rw [add_zero]
  exact psPlus_aff_all hgE A b c0 d hEq i v hv

private lemma card_le_length_of_inj_mem {I α : Type*} [Fintype I] {xs : List α}
    {f : I → α} (hinj : Function.Injective f) (hmem : ∀ i, f i ∈ xs) :
    Fintype.card I ≤ xs.length := by
  classical
  have hsub : (Finset.univ.image f).card ≤ xs.toFinset.card :=
    Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ ↦ List.mem_toFinset.mpr (hmem i))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at hsub
  exact hsub.trans (List.toFinset_card_le xs)

private lemma dim0_cands_inj_mask {N : ℕ}
    {W : Fin N → Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hdisj : ∀ i j : Fin N, i ≠ j → W i ⊓ W j = ⊥)
    {u c0 : Fin 8 → ZMod 2} {fu : ℕ}
    (cList : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hdecB0 : ∀ a : Fin 32, (hyperData a.1).2.2.2.2.2.2.1 < 32)
    (hmem0 : ∀ i : {i : Fin N // Module.finrank (ZMod 2) ↥(W i ⊓ subU0) = 0},
      ∃ alpha j0 j1 j2 j3 b0 l0 l1 l2 l3 p0 p1 p2 p3,
        alpha < 32 ∧ b0 ≠ 0 ∧ b0 = (hyperData alpha).2.2.2.2.2.2.1 ∧
        split35.symm (natToVec 3 l0, natToVec 5 b0) ∈ W i.1 ∧
        (alpha, j0, j1, j2, j3, l0, l1, l2, l3, p0, p1, p2, p3) ∈ cList ∧
        (candCMask (vecToNat u) fu alpha j0 j1 j2 j3 l0 l1 l2 l3 p0 p1 p2 p3).testBit
          (vecToNat c0) = true) :
    let msList := cList.map fun (alpha, j0, j1, j2, j3, l0, l1, l2, l3, p0, p1, p2, p3) ↦
      candCMask (vecToNat u) fu alpha j0 j1 j2 j3 l0 l1 l2 l3 p0 p1 p2 p3
    ∃ idx : {i : Fin N // Module.finrank (ZMod 2) ↥(W i ⊓ subU0) = 0} → Fin cList.length,
      Function.Injective idx ∧
      ∀ i, (msList[(idx i).1]' (by simp [msList])).testBit (vecToNat c0) = true := by
  classical
  intro msList
  have hex : ∀ i : {i : Fin N // Module.finrank (ZMod 2) ↥(W i ⊓ subU0) = 0},
      ∃ k : Fin cList.length,
        (msList[k.1]' (by simp [msList])).testBit (vecToNat c0) = true ∧
        cList[k.1].1 < 32 ∧
        ∃ b0 : ℕ, b0 ≠ 0 ∧ b0 = (hyperData cList[k.1].1).2.2.2.2.2.2.1 ∧
          split35.symm (natToVec 3 cList[k.1].2.2.2.2.2.1, natToVec 5 b0) ∈ W i.1 := by
    intro i
    obtain ⟨alpha, j0, j1, j2, j3, b0, l0, l1, l2, l3, p0, p1, p2, p3,
      ha32, hb0_ne, hb0_eq, hv_mem, hmem, hbit⟩ := hmem0 i
    obtain ⟨k, hkl, hk⟩ := List.mem_iff_getElem.mp hmem
    have htk1 : cList[k].1 = alpha := congrArg Prod.fst hk
    have htk6 : cList[k].2.2.2.2.2.1 = l0 := congrArg (fun t ↦ t.2.2.2.2.2.1) hk
    refine ⟨⟨k, hkl⟩, ?_, ?_, b0, hb0_ne, ?_, ?_⟩
    · simp only [msList, List.getElem_map]
      have htk := congrArg (fun t ↦ candCMask (vecToNat u) fu t.1 t.2.1 t.2.2.1 t.2.2.2.1
        t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.1
        t.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2.1
        t.2.2.2.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2.2.2) hk
      dsimp only at htk
      rwa [htk]
    · change cList[k].1 < 32; rwa [htk1]
    · change b0 = (hyperData cList[k].1).2.2.2.2.2.2.1; rwa [htk1]
    · change split35.symm (natToVec 3 cList[k].2.2.2.2.2.1, natToVec 5 b0) ∈ W i.1
      rwa [htk6]
  refine ⟨fun i ↦ Classical.choose (hex i), fun i j hij ↦ ?_,
    fun i ↦ (Classical.choose_spec (hex i)).1⟩
  obtain ⟨_, hk32, b0, hb0_ne, hb0_eq, hvi⟩ := Classical.choose_spec (hex i)
  obtain ⟨_, _, b0', _, hb0'_eq, hvj⟩ := Classical.choose_spec (hex j)
  dsimp only at hij
  rw [← hij, ← hb0_eq] at hb0'_eq
  rw [hb0'_eq] at hvj
  rw [← hij] at hvj
  set k := Classical.choose (hex i)
  set v := split35.symm (natToVec 3 cList[k.1].2.2.2.2.2.1, natToVec 5 b0)
  have hb_lt : b0 < 32 := by rw [hb0_eq]; exact hdecB0 ⟨cList[k.1].1, hk32⟩
  have hv_ne : v ≠ 0 := fun h ↦ hb0_ne (by
    rw [split35_symm_eq_zero_iff] at h
    exact (natToVec_eq_zero_iff hb_lt).mp h.2)
  have hbot : v ∈ W i.1 ⊓ W j.1 := ⟨hvi, hvj⟩
  by_contra hne
  have hij' : i.1 ≠ j.1 := fun h ↦ hne (Subtype.ext h)
  rw [hdisj i.1 j.1 hij', Submodule.mem_bot] at hbot
  exact hv_ne hbot

private lemma dim1_cands_inj_mask
    {W : Fin 8 → Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hdisj : ∀ i j : Fin 8, i ≠ j → W i ⊓ W j = ⊥)
    {u c0 : Fin 8 → ZMod 2} {fu : ℕ}
    (cands : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hmem1 : ∀ i : {i : Fin 8 // Module.finrank (ZMod 2) ↥(W i ⊓ subU0) = 1},
      ∃ ax z1 z2 z3 w1 w2 w3 p0 p1 p2 q0 q1 phi_ax phi1 phi2 phi3,
        0 < ax ∧ ax < 8 ∧ split35.symm (natToVec 3 ax, 0) ∈ W i.1 ∧
        (ax, z1, z2, z3, w1, w2, w3, p0, p1, p2, q0, q1, phi_ax, phi1, phi2, phi3) ∈ cands ∧
        (dim1CMaskExact (vecToNat u) fu ax z1 z2 z3 w1 w2 w3 p0 p1 p2 q0 q1
          phi_ax phi1 phi2 phi3).testBit (vecToNat c0) = true) :
    let cMasks := cands.map fun (ax, z1, z2, z3, w1, w2, w3, p0, p1, p2, q0, q1,
        pa, p1', p2', p3') ↦
      dim1CMaskExact (vecToNat u) fu ax z1 z2 z3 w1 w2 w3 p0 p1 p2 q0 q1 pa p1' p2' p3'
    ∃ idx1 : {i : Fin 8 // Module.finrank (ZMod 2) ↥(W i ⊓ subU0) = 1} → Fin cands.length,
      Function.Injective idx1 ∧
      ∀ i, (cMasks[(idx1 i).1]' (by simp [cMasks])).testBit (vecToNat c0) = true := by
  classical
  intro cMasks
  have hex1 : ∀ i : {i : Fin 8 // Module.finrank (ZMod 2) ↥(W i ⊓ subU0) = 1},
      ∃ k : Fin cands.length,
        0 < cands[k.1].1 ∧ cands[k.1].1 < 8 ∧
        split35.symm (natToVec 3 cands[k.1].1, 0) ∈ W i.1 ∧
        (cMasks[k.1]' (by simp [cMasks])).testBit (vecToNat c0) = true := by
    intro i
    obtain ⟨ax, z1, z2, z3, w1, w2, w3, p0, p1, p2, q0, q1, phi_ax, phi1, phi2, phi3,
      hax0, hax8, hv_mem, hmem, hbit⟩ := hmem1 i
    obtain ⟨k, hkl, hk⟩ := List.mem_iff_getElem.mp hmem
    have htk1 : cands[k].1 = ax := congrArg Prod.fst hk
    refine ⟨⟨k, hkl⟩, by change 0 < cands[k].1; rwa [htk1], by change cands[k].1 < 8; rwa [htk1],
      by change split35.symm (natToVec 3 cands[k].1, 0) ∈ W i.1; rwa [htk1], ?_⟩
    simp only [cMasks, List.getElem_map]
    have htk := congrArg (fun t ↦ dim1CMaskExact (vecToNat u) fu t.1 t.2.1 t.2.2.1
      t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.1
      t.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2.1
      t.2.2.2.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2.2.2.1
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) hk
    dsimp only at htk
    rwa [htk]
  refine ⟨fun i ↦ Classical.choose (hex1 i), fun i j hij ↦ ?_,
    fun i ↦ (Classical.choose_spec (hex1 i)).2.2.2⟩
  obtain ⟨hax0, hax8, hvi, _⟩ := Classical.choose_spec (hex1 i)
  obtain ⟨_, _, hvj, _⟩ := Classical.choose_spec (hex1 j)
  dsimp only at hij
  rw [← hij] at hvj
  set k := Classical.choose (hex1 i)
  set v := split35.symm (natToVec 3 cands[k.1].1, 0)
  have hv_ne : v ≠ 0 := fun h ↦ Nat.ne_of_gt hax0 (by
    rw [split35_symm_eq_zero_iff] at h
    exact (natToVec_eq_zero_iff hax8).mp h.1)
  have hbot : v ∈ W i.1 ⊓ W j.1 := ⟨hvi, hvj⟩
  by_contra hne
  have hij' : i.1 ≠ j.1 := fun h ↦ hne (Subtype.ext h)
  rw [hdisj i.1 j.1 hij', Submodule.mem_bot] at hbot
  exact hv_ne hbot

/-- The 40-monomial 8-variable bent function `ex45ANF` of Example 3 (`arXiv:2310.10162v1`)
and every extended-affine equivalent function `f` lie outside Dillon's completed
partial-spread class $\mathcal{PS}^{\#}$. -/
theorem not_mem_psCompletedClass_of_eq_ex45ANF
    {f : (Fin 8 → ZMod 2) → ZMod 2} (hf : IsEAEquivalent f ex45ANF) :
    f ∉ psCompletedClass 4 := by
  classical
  rintro ⟨g, hg_ps, hgf⟩
  obtain ⟨A, b, c0, d, hEq⟩ := isEAEquivalent_iff.mp (hgf.trans hf)
  set u := A.symm b
  set ux := vecToNat (split35 u).1
  set uw := vecToNat (split35 u).2
  set fu := fFast ux uw
  have hux_lt : ux < 8 := vecToNat_lt _
  have huw_lt : uw < 32 := vecToNat_lt _
  have huN_eq : ux ||| (uw <<< 3) = vecToNat u := by
    dsimp only [ux, uw]
    conv_rhs => rw [← split35.symm_apply_apply u, ← Prod.mk.eta (p := split35 u),
      vecToNat_split35_symm]
  have hdecB0 : ∀ a : Fin 32, (hyperData a.1).2.2.2.2.2.2.1 < 32 := by decide
  have hcheck := checkUwAll_lt32 huw_lt
  rw [checkUwAll_def, Bool.and_eq_true] at hcheck
  obtain ⟨hgraph, hdim1m⟩ := hcheck
  have hgraph_ux := allNat_iff.mp hgraph ux hux_lt
  dsimp only at hgraph_ux
  rw [huN_eq] at hgraph_ux
  let hypers := forNat 31 (fun a0 acc ↦ prepHyper uw (a0 + 1) :: acc) []
  let getCands (deltaN : ℕ) :=
    let dMask := if deltaN == 1 then 0xfffff else 0
    hypers.foldl (fun acc (alpha, j0, j1, j2, j3, b0, b1, b2, b3, rrefMasks,
        nulls, kerVecs, rBase, m0, m1, m2) ↦
      let rVec := rBase ^^^ dMask ^^^
        (if (ux &&& 1) != 0 then m0 else 0) ^^^
        (if (ux &&& 2) != 0 then m1 else 0) ^^^
        (if (ux &&& 4) != 0 then m2 else 0)
      if nulls.any (fun nm ↦ parity20 (rVec &&& nm) != 0) then acc
      else
        (enumSolsFast rrefMasks kerVecs rVec).foldl (fun acc2 xm ↦
          let l0 := xm &&& 7; let l1 := (xm >>> 3) &&& 7
          let l2 := (xm >>> 6) &&& 7; let l3 := (xm >>> 9) &&& 7
          let phi0 := fFast (ux ^^^ l0) (uw ^^^ b0) ^^^ fu ^^^ deltaN
          let phi1 := fFast (ux ^^^ l1) (uw ^^^ b1) ^^^ fu ^^^ deltaN
          let phi2 := fFast (ux ^^^ l2) (uw ^^^ b2) ^^^ fu ^^^ deltaN
          let phi3 := fFast (ux ^^^ l3) (uw ^^^ b3) ^^^ fu ^^^ deltaN
          if chk15 ux uw fu deltaN b0 b1 b2 b3 l0 l1 l2 l3 phi0 phi1 phi2 phi3 then
            (alpha, j0, j1, j2, j3, l0, l1, l2, l3, phi0, phi1, phi2, phi3) :: acc2
          else acc2) acc) []
  let cMinus := getCands 1
  let msMinus := cMinus.map fun (alpha, j0, j1, j2, j3, l0, l1, l2, l3, p0, p1, p2, p3) ↦
    candCMask (vecToNat u) fu alpha j0 j1 j2 j3 l0 l1 l2 l3 p0 p1 p2 p3
  have hmax2 : checkMax2 msMinus 0 0 = true := by
    by_contra h
    have hf : (!checkMax2 msMinus 0 0) = true := by rw [Bool.eq_false_iff.mpr h]; rfl
    change (if (!checkMax2 msMinus 0 0) = true then false else _) = true at hgraph_ux
    simp only [hf, ↓reduceIte] at hgraph_ux
    exact Bool.false_ne_true hgraph_ux
  rcases mem_psClass_iff.mp hg_ps with hgMinus | hgPlus
  · have hwh : ((whNegMaskVal >>> vecToNat c0) &&& 1) =
        fu ^^^ parity8 (vecToNat c0 &&& vecToNat u) := by
      have h := whNeg_bit_eq_of_ea_psMinus hgMinus A b c0 d hEq
      rwa [ex45ANF_val_eq_fFast] at h
    obtain ⟨E, hE, hgE⟩ := (mem_psMinusClass_iff (by omega)).mp hgMinus
    let W : Fin 8 → Submodule (ZMod 2) (Fin 8 → ZMod 2) := fun i ↦ (E i).comap A.toLinearMap
    have hW := isPartialSpreadFamily_comap A hE
    have hAff : ∀ i, PsAffProp 1 u c0 (W i) := fun i ↦ psMinus_affProp hgE A b c0 d hEq i
    have hdim_lt2 : ∀ i : Fin 8, Module.finrank (ZMod 2) ↥(W i ⊓ subU0) < 2 := fun i ↦ by
      by_contra h
      exact dim_ge_two_minus_absurd (by omega) (hAff i)
    let I0 := {i : Fin 8 // Module.finrank (ZMod 2) ↥(W i ⊓ subU0) = 0}
    let I1 := {i : Fin 8 // Module.finrank (ZMod 2) ↥(W i ⊓ subU0) = 1}
    have hpart : Fintype.card I0 + Fintype.card I1 = 8 := by
      have hcard_eq := Fintype.card_sum (α := I0) (β := I1)
      have hbij : Fintype.card (I0 ⊕ I1) = Fintype.card (Fin 8) := by
        refine Fintype.card_of_bijective
          (f := (Sum.elim Subtype.val Subtype.val : I0 ⊕ I1 → Fin 8)) ⟨?_, ?_⟩
        · rintro (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩) h
          · simp only [Sum.elim_inl] at h; exact congrArg Sum.inl (Subtype.ext h)
          · simp only [Sum.elim_inl, Sum.elim_inr] at h; subst h; omega
          · simp only [Sum.elim_inl, Sum.elim_inr] at h; subst h; omega
          · simp only [Sum.elim_inr] at h; exact congrArg Sum.inr (Subtype.ext h)
        · intro i
          have h2 := hdim_lt2 i
          by_cases h0 : Module.finrank (ZMod 2) ↥(W i ⊓ subU0) = 0
          · exact ⟨Sum.inl ⟨i, h0⟩, rfl⟩
          · exact ⟨Sum.inr ⟨i, by omega⟩, rfl⟩
      rw [hbij, Fintype.card_fin] at hcard_eq
      exact hcard_eq.symm
    have hdim0_card : Fintype.card I0 ≤ 2 := by
      obtain ⟨idx0, hinj0, hbit0⟩ := dim0_cands_inj_mask hW.2 cMinus hdecB0 fun i ↦ by
        obtain ⟨alpha, j0, j1, j2, j3, b0, l0, l1, l2, l3, p0, p1, p2, p3,
          _, ha32, hb0_ne, hb0_eq, hv_mem, hmem, hbit⟩ :=
          dim0_cand_mem (deltaN := 1) (by decide) (hW.1 i.1) i.2 (hAff i.1) hwh
        exact ⟨alpha, j0, j1, j2, j3, b0, l0, l1, l2, l3, p0, p1, p2, p3,
          ha32, hb0_ne, hb0_eq, hv_mem, hmem, hbit⟩
      let idx' : I0 → Fin msMinus.length := fun i ↦
        Fin.cast (List.length_map _).symm (idx0 i)
      have hinj' : Function.Injective idx' := fun i j hij ↦
        hinj0 (Fin.ext (by simpa [idx'] using congrArg Fin.val hij))
      exact (card_le_of_inj_mask idx' hinj' hbit0).trans (checkMax2_bound hmax2)
    have hdim1_card : Fintype.card I1 ≤ 1 := by
      by_cases hI1 : IsEmpty I1
      · rw [Fintype.card_eq_zero]; omega
      · rw [not_isEmpty_iff] at hI1
        obtain ⟨i_wit⟩ := hI1
        have hc1 := dim1_minus_cand_mem (hW.1 i_wit.1) i_wit.2 (hAff i_wit.1) hwh
        dsimp only at hc1
        let cands3 := forNat 7 (fun ax0 acc ↦
          let ax := ax0 + 1
          let zMask := forNat 32 (fun w m ↦
            if dot3 ax (getPi (uw ^^^ w) ^^^ getPi uw) != 0 then m ||| (1 <<< w) else m) 0
          sub3List.foldl (fun a (p0, p1, p2, q0, q1, w1, w2, w3, sm) ↦
            if (zMask &&& sm) == sm then (ax, p0, p1, p2, q0, q1, w1, w2, w3) :: a else a) acc)
          []
        have hcands3_ne : cands3 ≠ [] := hc1.1
        have hc3_empty : cands3.isEmpty = false := by
          cases hc : cands3 with
          | nil => exact absurd hc hcands3_ne
          | cons _ _ => rfl
        rw [checkDim1MinusUw_def] at hdim1m
        change (if cands3.isEmpty then true else allNat 8 fun ux_ ↦ _) = true at hdim1m
        simp only [hc3_empty, Bool.false_eq_true, ↓reduceIte] at hdim1m
        have hdim1m_ux := allNat_iff.mp hdim1m ux hux_lt
        rw [huN_eq] at hdim1m_ux
        let cands := cands3.foldl (fun acc (ax, p0, p1, p2, q0, q1, w1, w2, w3) ↦
          let pbit := if (ax &&& 1) != 0 then 1 else if (ax &&& 2) != 0 then 2 else 4
          let reps := forNat 8 (fun x l ↦ if (x &&& pbit) == 0 then x :: l else l) []
          let phi_ax := fFast (ux ^^^ ax) uw ^^^ fu ^^^ 1
          reps.foldl (fun acc1 l1 ↦
            let z1 := l1 ||| (w1 <<< 3); let f_z1 := fFast (ux ^^^ l1) (uw ^^^ w1)
            reps.foldl (fun acc2 l2 ↦
              let z2 := l2 ||| (w2 <<< 3); let f_z2 := fFast (ux ^^^ l2) (uw ^^^ w2)
              if (fu ^^^ f_z1 ^^^ f_z2 ^^^
                  fFast (ux ^^^ l1 ^^^ l2) (uw ^^^ w1 ^^^ w2)) != 1 then acc2
              else
                reps.foldl (fun acc3 l3 ↦
                  let z3 := l3 ||| (w3 <<< 3); let f_z3 := fFast (ux ^^^ l3) (uw ^^^ w3)
                  if (fu ^^^ f_z1 ^^^ f_z3 ^^^
                      fFast (ux ^^^ l1 ^^^ l3) (uw ^^^ w1 ^^^ w3)) != 1 then acc3
                  else if (fu ^^^ f_z2 ^^^ f_z3 ^^^
                      fFast (ux ^^^ l2 ^^^ l3) (uw ^^^ w2 ^^^ w3)) != 1 then acc3
                  else
                    let phi1 := f_z1 ^^^ fu ^^^ 1; let phi2 := f_z2 ^^^ fu ^^^ 1
                    let phi3 := f_z3 ^^^ fu ^^^ 1
                    let ok := allNat 15 fun m0 ↦
                      let m := m0 + 1
                      let lx := (if (m &&& 1) != 0 then ax else 0) ^^^
                                (if (m &&& 2) != 0 then l1 else 0) ^^^
                                (if (m &&& 4) != 0 then l2 else 0) ^^^
                                (if (m &&& 8) != 0 then l3 else 0)
                      let bw := (if (m &&& 2) != 0 then w1 else 0) ^^^
                                (if (m &&& 4) != 0 then w2 else 0) ^^^
                                (if (m &&& 8) != 0 then w3 else 0)
                      let ep := (if (m &&& 1) != 0 then phi_ax else 0) ^^^
                                (if (m &&& 2) != 0 then phi1 else 0) ^^^
                                (if (m &&& 4) != 0 then phi2 else 0) ^^^
                                (if (m &&& 8) != 0 then phi3 else 0)
                      (fFast (ux ^^^ lx) (uw ^^^ bw) ^^^ fu ^^^ 1) == ep
                    if ok then
                      (ax, z1, z2, z3, w1, w2, w3, p0, p1, p2, q0, q1,
                        phi_ax, phi1, phi2, phi3) :: acc3
                    else acc3) acc2) acc1) acc) []
        let cMasks := cands.map fun (ax, z1, z2, z3, w1, w2, w3, p0, p1, p2, q0, q1,
            pa, p1', p2', p3') ↦
          dim1CMaskExact (vecToNat u) fu ax z1 z2 z3 w1 w2 w3 p0 p1 p2 q0 q1 pa p1' p2' p3'
        obtain ⟨idx1, hk1_inj, hbit1⟩ := dim1_cands_inj_mask hW.2 cands fun i ↦ by
          obtain ⟨_, ax, z1, z2, z3, w1, w2, w3, p0, p1, p2, q0, q1, phi_ax, phi1, phi2, phi3,
            hax0, hax8, hv_mem, hmem, hbit⟩ :=
            dim1_minus_cand_mem (hW.1 i.1) i.2 (hAff i.1) hwh
          exact ⟨ax, z1, z2, z3, w1, w2, w3, p0, p1, p2, q0, q1, phi_ax, phi1, phi2, phi3,
            hax0, hax8, hv_mem, hmem, hbit⟩
        by_cases hlen : cands.length ≤ 1
        · have hle := card_le_length_of_inj_mem (xs := List.finRange cands.length)
            hk1_inj (fun i ↦ List.mem_finRange _)
          rw [List.length_finRange] at hle
          exact hle.trans hlen
        · change (if cands.length ≤ 1 then true else chkMax1 cMasks 0) = true at hdim1m_ux
          simp only [hlen, ↓reduceIte] at hdim1m_ux
          let idx1' : I1 → Fin cMasks.length := fun i ↦
            Fin.cast (List.length_map _).symm (idx1 i)
          have hinj1 : Function.Injective idx1' := fun i j hij ↦
            hk1_inj (Fin.ext (by simpa [idx1'] using congrArg Fin.val hij))
          exact (card_le_of_inj_mask idx1' hinj1 hbit1).trans (chkMax1_bound hdim1m_ux)
    omega
  · have hwh : ((whNegMaskVal >>> vecToNat c0) &&& 1) =
        fu ^^^ parity8 (vecToNat c0 &&& vecToNat u) := by
      have h := whNeg_bit_eq_of_ea_psPlus hgPlus A b c0 d hEq
      rwa [ex45ANF_val_eq_fFast] at h
    obtain ⟨E, hE, hgE⟩ := (mem_psPlusClass_iff (by omega)).mp hgPlus
    let W : Fin 9 → Submodule (ZMod 2) (Fin 8 → ZMod 2) := fun i ↦ (E i).comap A.toLinearMap
    have hW := isPartialSpreadFamily_comap A hE
    have hAll : ∀ i v, v ∈ W i → ex45ANF (u + v) + ex45ANF u = dotProduct c0 v :=
      fun i ↦ psPlus_aff_all hgE A b c0 d hEq i
    have hAff : ∀ i, PsAffProp (0 : ZMod 2) u c0 (W i) :=
      fun i ↦ psPlus_affProp hgE A b c0 d hEq i
    have hdim03 : ∀ i : Fin 9,
        Module.finrank (ZMod 2) ↥(W i ⊓ subU0) = 0 ∨
        Module.finrank (ZMod 2) ↥(W i ⊓ subU0) = 3 := fun i ↦ by
      have hle := finrank_inf_subU0_le_three (W i)
      by_contra h
      push Not at h
      have hne1 : Module.finrank (ZMod 2) ↥(W i ⊓ subU0) ≠ 1 :=
        fun h1 ↦ dim1_plus_absurd (hW.1 i) h1 (hAll i)
      have hne2 : Module.finrank (ZMod 2) ↥(W i ⊓ subU0) ≠ 2 :=
        fun h2 ↦ dim2_plus_absurd (hW.1 i) h2 (hAll i)
      omega
    let I0 := {i : Fin 9 // Module.finrank (ZMod 2) ↥(W i ⊓ subU0) = 0}
    let I3 := {i : Fin 9 // Module.finrank (ZMod 2) ↥(W i ⊓ subU0) = 3}
    have hpart : Fintype.card I0 + Fintype.card I3 = 9 := by
      have hcard_eq := Fintype.card_sum (α := I0) (β := I3)
      have hbij : Fintype.card (I0 ⊕ I3) = Fintype.card (Fin 9) := by
        refine Fintype.card_of_bijective
          (f := (Sum.elim Subtype.val Subtype.val : I0 ⊕ I3 → Fin 9)) ⟨?_, ?_⟩
        · rintro (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩) h
          · simp only [Sum.elim_inl] at h; exact congrArg Sum.inl (Subtype.ext h)
          · simp only [Sum.elim_inl, Sum.elim_inr] at h; subst h; omega
          · simp only [Sum.elim_inl, Sum.elim_inr] at h; subst h; omega
          · simp only [Sum.elim_inr] at h; exact congrArg Sum.inr (Subtype.ext h)
        · intro i
          rcases hdim03 i with h0 | h3
          · exact ⟨Sum.inl ⟨i, h0⟩, rfl⟩
          · exact ⟨Sum.inr ⟨i, h3⟩, rfl⟩
      rw [hbij, Fintype.card_fin] at hcard_eq
      exact hcard_eq.symm
    have hdim3_card : Fintype.card I3 ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b ↦ Subtype.ext (dim3_unique_in_ps E hE.2 A a.2 b.2)
    let cPlus := getCands 0
    let msPlus := cPlus.map fun (alpha, j0, j1, j2, j3, l0, l1, l2, l3, p0, p1, p2, p3) ↦
      candCMask (vecToNat u) fu alpha j0 j1 j2 j3 l0 l1 l2 l3 p0 p1 p2 p3
    let d3m := dim3AnyMask (vecToNat u) fu ux uw
    let msAll := if d3m != 0 then d3m :: msPlus else msPlus
    have hnotMax : (!checkMax2 msMinus 0 0) = false := by
      rw [hmax2]; rfl
    change (if (!checkMax2 msMinus 0 0) = true then false
      else if cPlus.length + (if d3m != 0 then 1 else 0) ≤ 8 then true
      else checkMax8 msAll 0 0 0 0) = true at hgraph_ux
    simp only [hnotMax, Bool.false_eq_true, ↓reduceIte] at hgraph_ux
    obtain ⟨idx0, hk0_inj, hbit0⟩ := dim0_cands_inj_mask hW.2 cPlus hdecB0 fun i ↦ by
      obtain ⟨alpha, j0, j1, j2, j3, b0, l0, l1, l2, l3, p0, p1, p2, p3,
        _, ha32, hb0_ne, hb0_eq, hv_mem, hmem, hbit⟩ :=
        dim0_cand_mem (deltaN := 0) (by decide) (hW.1 i.1) i.2 (hAff i.1) hwh
      exact ⟨alpha, j0, j1, j2, j3, b0, l0, l1, l2, l3, p0, p1, p2, p3,
        ha32, hb0_ne, hb0_eq, hv_mem, hmem, hbit⟩
    have hd3_of_i3 : ∀ i : I3, d3m.testBit (vecToNat c0) = true ∧ (d3m != 0) = true := fun i ↦ by
      have hbit := dim3_plus_cand (hW.1 i.1) i.2 (hAll i.1) hwh
      refine ⟨hbit, bne_iff_ne.mpr fun h0 ↦ ?_⟩
      change d3m = 0 at h0
      change d3m.testBit (vecToNat c0) = true at hbit
      rw [h0, Nat.zero_testBit] at hbit
      exact Bool.false_ne_true hbit
    by_cases hlen : cPlus.length + (if d3m != 0 then 1 else 0) ≤ 8
    · have h0_le : Fintype.card I0 ≤ cPlus.length := by
        have h := card_le_length_of_inj_mem (xs := List.finRange cPlus.length) hk0_inj
          (fun i ↦ List.mem_finRange _)
        rw [List.length_finRange] at h
        exact h
      have h3_le : Fintype.card I3 ≤ if d3m != 0 then 1 else 0 := by
        by_cases hI3 : IsEmpty I3
        · rw [Fintype.card_eq_zero]; exact Nat.zero_le _
        · rw [not_isEmpty_iff] at hI3
          obtain ⟨i3⟩ := hI3
          have hd3_ne := (hd3_of_i3 i3).2
          simpa [hd3_ne] using hdim3_card
      omega
    · simp only [hlen, ↓reduceIte] at hgraph_ux
      by_cases hd3 : (d3m != 0) = true
      · have hms_eq : msAll = d3m :: msPlus := by dsimp [msAll]; simp [hd3]
        let idxAll : I0 ⊕ I3 → Fin msAll.length
          | Sum.inl i => Fin.cast (by simp [hms_eq, msPlus]) (Fin.succ (idx0 i))
          | Sum.inr _ =>
            Fin.cast (by simp [hms_eq, Nat.add_comm])
              (⟨0, by omega⟩ : Fin (1 + msPlus.length))
        have hinjAll : Function.Injective idxAll := by
          rintro (i | i) (j | j) hij
          · have hv := congrArg Fin.val hij
            dsimp only [idxAll] at hv
            exact congrArg Sum.inl (hk0_inj (Fin.ext (Nat.succ_inj.mp hv)))
          · have hv := congrArg Fin.val hij
            dsimp only [idxAll] at hv
            exact absurd hv (Nat.succ_ne_zero _)
          · have hv := congrArg Fin.val hij
            dsimp only [idxAll] at hv
            exact absurd hv.symm (Nat.succ_ne_zero _)
          · exact congrArg Sum.inr (Fintype.card_le_one_iff.mp hdim3_card i j)
        have hbitAll : ∀ x, (msAll[idxAll x]).testBit (vecToNat c0) = true := by
          rintro (i | i)
          · simp only [hms_eq]; exact hbit0 i
          · simp only [hms_eq]; exact (hd3_of_i3 i).1
        have hcardAll := (card_le_of_inj_mask idxAll hinjAll hbitAll).trans
          (checkMax8_bound hgraph_ux)
        rw [Fintype.card_sum] at hcardAll
        omega
      · have hI3_empty : IsEmpty I3 := ⟨fun i3 ↦ hd3 (hd3_of_i3 i3).2⟩
        have hcard3 : Fintype.card I3 = 0 := Fintype.card_eq_zero
        have hms_eq : msAll = msPlus := by dsimp [msAll]; simp [hd3]
        let idx0' : I0 → Fin msAll.length := fun i ↦
          Fin.cast (by simp [hms_eq, msPlus]) (idx0 i)
        have hinj0' : Function.Injective idx0' := fun i j hij ↦
          hk0_inj (Fin.ext (by simpa [idx0'] using congrArg Fin.val hij))
        have hbit0' : ∀ i : I0, (msAll[idx0' i]).testBit (vecToNat c0) = true := fun i ↦ by
          simp only [hms_eq]
          exact hbit0 i
        have hcard0 := (card_le_of_inj_mask idx0' hinj0' hbit0').trans (checkMax8_bound hgraph_ux)
        omega

end AffineFourPoint

end Papers.arxiv_2310_10162

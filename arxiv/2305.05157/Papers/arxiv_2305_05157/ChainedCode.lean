module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Langton, Netanel Raviv, "A Generalized
   Covering Algorithm for Chained Codes", arXiv:2305.05157 (v1),
   https://arxiv.org/abs/2305.05157. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.Order.Prod.Lex.Basic

/-!
# Chained Codes and Chained Generator Matrices

This module formalizes the chain condition for linear codes, chained generator matrices, and
their existence up to coordinate permutation (Definitions 4–5 and Remark 1 of Langton and Raviv,
`arXiv:2305.05157v1`).

## Main declarations

* `Papers.«arxiv-2305.05157».IsChainedCode`: the chain condition requiring $k = \dim C$ linearly
  independent codewords whose prefix support unions attain $d_1(C), \dots, d_k(C)$.
* `Papers.«arxiv-2305.05157».IsChainedGeneratorMatrix`: generator matrix $\Gamma$ realizing the
  generalized Hamming weight hierarchy with each row $r$ supported on
  $\{0, \dots, d_{r+1}(C) - 1\}$.
* `Papers.«arxiv-2305.05157».IsChainedGeneratorMatrix.biUnion_support_eq`: exact initial support
  union $\{j : \mathrm{Fin}\, n \mid j < d_{r+1}(C)\}$.
* `Papers.«arxiv-2305.05157».IsChainedGeneratorMatrix.apply_ne_zero`: nonvanishing of active block
  entries $d_r(C) \le j < d_{r+1}(C)$.
* `Papers.«arxiv-2305.05157».exists_equiv_isChainedGeneratorMatrix`: every chained code admits a
  chained generator matrix up to coordinate permutation.

## Source correspondence

* `conference_101719.tex` (`arXiv:2305.05157v1`, Section 2.2):
  * `\label{chaincondition}`: `IsChainedCode`, `isChainedCode_def`.
  * `\label{matrixchaincondition}`: `IsChainedGeneratorMatrix`, `isChainedGeneratorMatrix_def`,
    `IsChainedGeneratorMatrix.isChainedCode`, `IsChainedGeneratorMatrix.biUnion_support_eq`,
    `IsChainedGeneratorMatrix.apply_ne_zero`.
  * `\label{remark:permuteEntries}`: `exists_equiv_isChainedGeneratorMatrix`.
-/

@[expose] public section

open Finset Function Matrix Set Submodule TauCeti
open scoped BigOperators

namespace Papers.arxiv_2305_05157

section ChainedDefinitions

variable {F ι : Type*} [Field F]

/-- An $[n, k]$ linear code $C \le (\iota \to F)$ satisfies the **chain condition**
(`IsChainedCode`) if there exist $k = \mathrm{finrank}_F(C)$ linearly independent codewords
$c_0, \dots, c_{k-1} \in C$ such that
$d_{r+1}(C) = \lvert \bigcup_{i \le r} \mathrm{supp}(c_i) \rvert$ for every $r < k$. -/
def IsChainedCode (C : LinearCode F ι) : Prop :=
  ∃ c : Fin (Module.finrank F C) → C,
    LinearIndependent F (fun i ↦ (c i : ι → F)) ∧
      ∀ r : Fin (Module.finrank F C),
        generalizedHammingWeight C (r.1 + 1) =
          (⋃ i ≤ r, Function.support (c i : ι → F)).ncard

/-- Defining formula for `IsChainedCode`. -/
theorem isChainedCode_def (C : LinearCode F ι) :
    IsChainedCode C =
      ∃ c : Fin (Module.finrank F C) → C,
        LinearIndependent F (fun i ↦ (c i : ι → F)) ∧
          ∀ r : Fin (Module.finrank F C),
            generalizedHammingWeight C (r.1 + 1) =
              (⋃ i ≤ r, Function.support (c i : ι → F)).ncard :=
  rfl

/-- For a chained code `C : LinearCode F (Fin n)` of dimension `k = Module.finrank F C`, a matrix
`Γ : Matrix (Fin k) (Fin n) F` is a **chained generator matrix** if it is a generator matrix of `C`
with linearly independent rows whose prefix support unions realize $d_1(C), \dots, d_k(C)$ and whose
$r$-th row vanishes on all coordinates $j \ge d_{r+1}(C)$. -/
def IsChainedGeneratorMatrix {n : ℕ} (C : LinearCode F (Fin n))
    (Γ : Matrix (Fin (Module.finrank F C)) (Fin n) F) : Prop :=
  C.IsGeneratorMatrix Γ ∧
    LinearIndependent F Γ.row ∧
    (∀ r : Fin (Module.finrank F C),
      generalizedHammingWeight C (r.1 + 1) =
        (⋃ i ≤ r, Function.support (Γ.row i)).ncard) ∧
    (∀ (r : Fin (Module.finrank F C)) (j : Fin n),
      generalizedHammingWeight C (r.1 + 1) ≤ j.1 → Γ r j = 0)

/-- Defining formula for `IsChainedGeneratorMatrix`. -/
theorem isChainedGeneratorMatrix_def {n : ℕ} (C : LinearCode F (Fin n))
    (Γ : Matrix (Fin (Module.finrank F C)) (Fin n) F) :
    IsChainedGeneratorMatrix C Γ =
      (C.IsGeneratorMatrix Γ ∧
        LinearIndependent F Γ.row ∧
        (∀ r : Fin (Module.finrank F C),
          generalizedHammingWeight C (r.1 + 1) =
            (⋃ i ≤ r, Function.support (Γ.row i)).ncard) ∧
        (∀ (r : Fin (Module.finrank F C)) (j : Fin n),
          generalizedHammingWeight C (r.1 + 1) ≤ j.1 → Γ r j = 0)) :=
  rfl

/-- Any code possessing a chained generator matrix satisfies `IsChainedCode`. -/
theorem IsChainedGeneratorMatrix.isChainedCode {n : ℕ} {C : LinearCode F (Fin n)}
    {Γ : Matrix (Fin (Module.finrank F C)) (Fin n) F} (hΓ : IsChainedGeneratorMatrix C Γ) :
    IsChainedCode C := by
  rcases hΓ with ⟨hgen, hli, hghw, _⟩
  rw [LinearCode.isGeneratorMatrix_def] at hgen
  refine ⟨fun i ↦ ⟨Γ.row i, ?_⟩, hli, hghw⟩
  have hmem := Γ.row_mem_generatedBy i
  exact Eq.subst (motive := fun S : LinearCode F (Fin n) ↦ Γ.row i ∈ S) hgen hmem

/-- In a chained generator matrix `Γ`, the union of supports of the first `r + 1` rows equals the
exact initial coordinate interval `{j : Fin n | j.1 < d_{r+1}(C)}`. -/
theorem IsChainedGeneratorMatrix.biUnion_support_eq {n : ℕ} {C : LinearCode F (Fin n)}
    {Γ : Matrix (Fin (Module.finrank F C)) (Fin n) F} (hΓ : IsChainedGeneratorMatrix C Γ)
    (r : Fin (Module.finrank F C)) :
    (⋃ i ≤ r, Function.support (Γ.row i)) =
      {j : Fin n | j.1 < generalizedHammingWeight C (r.1 + 1)} := by
  rcases hΓ with ⟨_, _, hghw, hzero⟩
  have hd_le : generalizedHammingWeight C (r.1 + 1) ≤ n := by
    simpa using generalizedHammingWeight_le_card C (by omega : r.1 + 1 ≤ Module.finrank F C)
  have hsub : (⋃ i ≤ r, Function.support (Γ.row i)) ⊆
      {j : Fin n | j.1 < generalizedHammingWeight C (r.1 + 1)} := by
    intro j hj
    rcases Set.mem_iUnion.mp hj with ⟨i, hj⟩
    rcases Set.mem_iUnion.mp hj with ⟨hir, hsupp⟩
    rw [Set.mem_ofPred_eq]
    by_contra hge
    push Not at hge
    have hdi : generalizedHammingWeight C (i.1 + 1) ≤ generalizedHammingWeight C (r.1 + 1) := by
      rcases eq_or_lt_of_le (Fin.le_iff_val_le_val.mp hir) with heq | hlt
      · simp [heq]
      · exact (generalizedHammingWeight_strictMonoOn C (by omega)
          (by omega : r.1 + 1 ≤ Module.finrank F C)).le
    exact hsupp (hzero i j (hdi.trans hge))
  have hcard : ({j : Fin n | j.1 < generalizedHammingWeight C (r.1 + 1)} : Set (Fin n)).ncard =
      generalizedHammingWeight C (r.1 + 1) := by
    classical
    rw [Set.ncard_eq_toFinset_card']
    have hfin : ({j : Fin n | j.1 < generalizedHammingWeight C (r.1 + 1)} : Set (Fin n)).toFinset =
        Finset.univ.filter fun j : Fin n ↦ j.1 < generalizedHammingWeight C (r.1 + 1) := by
      ext j
      simp
    rw [hfin]
    have himg : (Finset.univ.filter fun j : Fin n ↦ j.1 < generalizedHammingWeight C (r.1 + 1)) =
        (Finset.range (generalizedHammingWeight C (r.1 + 1))).attach.image
          fun m ↦ ⟨m.1, lt_of_lt_of_le (Finset.mem_range.mp m.2) hd_le⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Fin.ext_iff]
      exact ⟨fun hj ↦ ⟨⟨j.1, Finset.mem_range.mpr hj⟩, rfl⟩,
        fun ⟨m, hm⟩ ↦ hm ▸ Finset.mem_range.mp m.2⟩
    rw [himg, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (Fin.ext_iff.mp hab)
  have hle_card : (⋃ i ≤ r, Function.support (Γ.row i)).ncard =
      ({j : Fin n | j.1 < generalizedHammingWeight C (r.1 + 1)} : Set (Fin n)).ncard := by
    rw [hcard, ← hghw r]
  exact Set.eq_of_subset_of_ncard_le hsub hle_card.ge

/-- Every entry `Γ r j` in the active block `d_r(C) ≤ j.1 < d_{r+1}(C)` of a chained generator
matrix is nonzero. -/
theorem IsChainedGeneratorMatrix.apply_ne_zero {n : ℕ} {C : LinearCode F (Fin n)}
    {Γ : Matrix (Fin (Module.finrank F C)) (Fin n) F} (hΓ : IsChainedGeneratorMatrix C Γ)
    (r : Fin (Module.finrank F C)) (j : Fin n)
    (hlo : generalizedHammingWeight C r.1 ≤ j.1)
    (hhi : j.1 < generalizedHammingWeight C (r.1 + 1)) :
    Γ r j ≠ 0 := by
  have hj_mem : j ∈ ⋃ i ≤ r, Function.support (Γ.row i) := by
    rw [hΓ.biUnion_support_eq r]
    exact hhi
  rcases Set.mem_iUnion.mp hj_mem with ⟨i, hj_i⟩
  rcases Set.mem_iUnion.mp hj_i with ⟨hir, hsupp⟩
  rcases eq_or_lt_of_le (Fin.le_iff_val_le_val.mp hir) with heq | hlt
  · have hir_eq : i = r := Fin.ext heq
    subst hir_eq
    exact hsupp
  · exfalso
    have hdi : generalizedHammingWeight C (i.1 + 1) ≤ generalizedHammingWeight C r.1 := by
      rcases eq_or_lt_of_le (by omega : i.1 + 1 ≤ r.1) with heq1 | hlt1
      · simp [heq1]
      · exact (generalizedHammingWeight_strictMonoOn C hlt1
          (by omega : r.1 ≤ Module.finrank F C)).le
    exact hsupp (hΓ.2.2.2 i j (hdi.trans hlo))

/-- Reindexing coordinates by an equivalence preserves generalized Hamming weights. -/
theorem generalizedHammingWeight_reindex {ι κ : Type*} [Finite ι] [Finite κ]
    (C : LinearCode F ι) (e : κ ≃ ι) (r : ℕ) :
    generalizedHammingWeight (TauCeti.reindex C e) r = generalizedHammingWeight C r := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  simp only [generalizedHammingWeight_def]
  congr 1
  ext w
  constructor
  · rintro ⟨D, hDC, hdim, hsupp⟩
    let D₀ : LinearCode F ι := TauCeti.reindex D e.symm
    refine ⟨D₀, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_reindex.mp hx with ⟨y, hyD, hyx⟩
      rcases mem_reindex.mp (hDC hyD) with ⟨z, hzC, hzy⟩
      have heq : x = z := by
        funext i
        rw [← hyx i, ← hzy (e.symm i), Equiv.apply_symm_apply]
      rwa [heq]
    · exact (finrank_reindex D e.symm).trans hdim
    · rw [← hsupp]
      have hset : subcodeSupport D₀ = e '' subcodeSupport D := by
        ext i
        simp only [D₀, mem_subcodeSupport, mem_reindex, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, hyx⟩, hne⟩
          refine ⟨e.symm i, ⟨y, hy, fun h0 ↦ hne (by rw [← hyx i, h0])⟩,
            Equiv.apply_symm_apply e i⟩
        · rintro ⟨j, ⟨y, hy, hne⟩, rfl⟩
          exact ⟨fun m ↦ y (e.symm m), ⟨y, hy, fun _ ↦ rfl⟩, by simpa using hne⟩
      rw [hset]
      exact Set.ncard_image_of_injective _ e.injective
  · rintro ⟨D₀, hD₀C, hdim, hsupp⟩
    refine ⟨TauCeti.reindex D₀ e, reindex_mono hD₀C e,
      (finrank_reindex D₀ e).trans hdim, ?_⟩
    rw [← hsupp]
    have hset : subcodeSupport (TauCeti.reindex D₀ e) = e.symm '' subcodeSupport D₀ := by
      ext j
      simp only [mem_subcodeSupport, mem_reindex, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, hyx⟩, hne⟩
        refine ⟨e j, ⟨y, hy, fun h0 ↦ hne (by rw [← hyx j, h0])⟩,
          Equiv.symm_apply_apply e j⟩
      · rintro ⟨i, ⟨y, hy, hne⟩, rfl⟩
        exact ⟨fun m ↦ y (e m), ⟨y, hy, fun _ ↦ rfl⟩, by simpa using hne⟩
    rw [hset]
    exact Set.ncard_image_of_injective _ e.symm.injective

/-- **Existence of chained generator matrix up to coordinate permutation (Remark 1)**: every
chained code `C : LinearCode F (Fin n)` admits a coordinate permutation `σ : Fin n ≃ Fin n` such
that `TauCeti.reindex C σ` has a chained generator matrix. -/
theorem exists_equiv_isChainedGeneratorMatrix {n : ℕ} {C : LinearCode F (Fin n)}
    (hC : IsChainedCode C) :
    ∃ (σ : Fin n ≃ Fin n)
      (Γ : Matrix (Fin (Module.finrank F (TauCeti.reindex C σ))) (Fin n) F),
      IsChainedGeneratorMatrix (TauCeti.reindex C σ) Γ := by
  classical
  rcases hC with ⟨c, hli, hghw⟩
  let k := Module.finrank F C
  let S : ℕ → Finset (Fin n) := fun m ↦
    if hm : 0 < m ∧ m ≤ k then
      (⋃ i ≤ (⟨m - 1, by omega⟩ : Fin k), Function.support (c i : Fin n → F)).toFinset
    else
      ∅
  have hS_card : ∀ m ≤ k, (S m).card = generalizedHammingWeight C m := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp [S]
    · simp only [S, hm0, hm, and_self, ↓reduceDIte, ← Set.ncard_eq_toFinset_card']
      have h1 : m - 1 + 1 = m := by omega
      have h := hghw ⟨m - 1, by omega⟩
      have h' : generalizedHammingWeight C m =
          (⋃ i ≤ (⟨m - 1, by omega⟩ : Fin k), Function.support (c i : Fin n → F)).ncard := by
        simpa [h1] using h
      exact h'.symm
  have hS_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → m₂ ≤ k → S m₁ ⊆ S m₂ := by
    intro m₁ m₂ hm₁₂ hm₂
    rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁0
    · simp [S]
    · simp only [S, hm₁0, hm₂, show m₁ ≤ k by omega, show 0 < m₂ by omega, and_self, ↓reduceDIte,
        Set.subset_toFinset, Set.coe_toFinset]
      intro j hj
      rcases Set.mem_iUnion.mp hj with ⟨i, hj⟩
      rcases Set.mem_iUnion.mp hj with ⟨hi1, hsupp⟩
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨?_, hsupp⟩⟩
      have hi1' : i.1 ≤ m₁ - 1 := Fin.le_iff_val_le_val.mp hi1
      exact Fin.le_iff_val_le_val.mpr (by dsimp; omega)
  let stage : Fin n → ℕ := fun x ↦
    if hx : x ∈ S k then (Finset.Icc 1 k).filter (fun m ↦ x ∈ S m) |>.min'
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
        have hpos : 0 < k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          simp [S, hk0'] at hx
        omega, le_rfl⟩, hx⟩⟩
    else k + 1
  have hmem_S_iff_stage_le : ∀ (x : Fin n) {m : ℕ}, m ≤ k → (x ∈ S m ↔ stage x ≤ m) := by
    intro x m hm
    by_cases hxk : x ∈ S k
    · have hne : ((Finset.Icc 1 k).filter (fun r ↦ x ∈ S r)).Nonempty := by
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, le_rfl⟩, hxk⟩⟩
        by_contra hk0
        have hk0' : k = 0 := by omega
        simp [S, hk0'] at hxk
      constructor
      · intro hxm
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · simp [S] at hxm
        · have hmem_f : m ∈ (Finset.Icc 1 k).filter (fun r ↦ x ∈ S r) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm0, hm⟩, hxm⟩
          have hmin := Finset.min'_le _ _ hmem_f
          simpa [stage, hxk] using hmin
      · intro hst
        have hmin_mem := Finset.min'_mem ((Finset.Icc 1 k).filter (fun r ↦ x ∈ S r)) hne
        have hx_min := (Finset.mem_filter.mp hmin_mem).2
        have hle : stage x ≤ m := hst
        simp only [stage, hxk, ↓reduceDIte] at hle
        exact hS_mono hle hm hx_min
    · have hxm_not : x ∉ S m := fun hxm ↦ hxk (hS_mono hm le_rfl hxm)
      simp [stage, hxk, hxm_not]
      omega
  let key : Fin n → ℕ ×ₗ Fin n := fun x ↦ toLex (stage x, x)
  have hkey_inj : Function.Injective key := fun x y h ↦ by
    have h' : (stage x, x) = (stage y, y) := by simpa [key] using h
    exact (Prod.mk.inj h').2
  let T : Finset (ℕ ×ₗ Fin n) := Finset.univ.image key
  have hT_card : T.card = n := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, Fintype.card_fin]
  let e_ord : Fin n ≃o T := T.orderIsoOfFin hT_card
  let e_img : Fin n ≃ T :=
    { toFun := fun x ↦ ⟨key x, Finset.mem_image_of_mem key (Finset.mem_univ x)⟩
      invFun := fun t ↦ (ofLex t.1).2
      left_inv := fun x ↦ rfl
      right_inv := fun t ↦ by
        rcases Finset.mem_image.mp t.2 with ⟨x, _, hx⟩
        ext
        simp [← hx, key] }
  let σ : Fin n ≃ Fin n := e_ord.toEquiv.trans e_img.symm
  have hkey_σ : ∀ a : Fin n, key (σ a) = (e_ord a).1 := fun a ↦ by
    have h1 := Equiv.apply_symm_apply e_img (e_ord a)
    exact congrArg Subtype.val h1
  have hmono_stage : ∀ {a b : Fin n}, a ≤ b → stage (σ a) ≤ stage (σ b) := by
    intro a b hab
    have hle : e_ord a ≤ e_ord b := e_ord.monotone hab
    have hle' : key (σ a) ≤ key (σ b) := by
      simpa [hkey_σ] using Subtype.coe_le_coe.mpr hle
    rcases Prod.lex_iff.mp hle' with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hσ_mem_iff : ∀ (m : ℕ) (hm : m ≤ k) (j : Fin n),
      σ j ∈ S m ↔ j.1 < generalizedHammingWeight C m := by
    intro m hm j
    rw [hmem_S_iff_stage_le _ hm, ← hS_card m hm]
    have hcard_eq : (S m).card = (Finset.univ.filter fun x : Fin n ↦ stage x ≤ m).card := by
      congr 1
      ext x
      simp [hmem_S_iff_stage_le x hm]
    rw [hcard_eq]
    have hbij : (Finset.univ.filter fun a : Fin n ↦ stage (σ a) ≤ m).card =
        (Finset.univ.filter fun x : Fin n ↦ stage x ≤ m).card := by
      refine Finset.card_bij (fun a _ ↦ σ a) (fun a ha ↦ by simpa using ha)
        (fun a₁ _ a₂ _ h ↦ σ.injective h) (fun x hx ↦ ?_)
      refine ⟨σ.symm x, ?_, by simp⟩
      simpa using hx
    constructor
    · intro hst
      have hsub_fin : (Finset.univ.filter fun a : Fin n ↦ a ≤ j) ⊆
          Finset.univ.filter fun a : Fin n ↦ stage (σ a) ≤ m := by
        intro a ha
        have haj : a ≤ j := (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmono_stage haj).trans hst⟩
      have hle := Finset.card_le_card hsub_fin
      have hcard_le : (Finset.univ.filter fun a : Fin n ↦ a ≤ j).card = j.1 + 1 := by
        have himg : (Finset.univ.filter fun a : Fin n ↦ a ≤ j) =
            (Finset.range (j.1 + 1)).attach.image
              fun u ↦ ⟨u.1, lt_of_lt_of_le (Finset.mem_range.mp u.2) (Nat.succ_le_of_lt j.2)⟩ := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Fin.ext_iff, Fin.le_iff_val_le_val]
          exact ⟨fun ha ↦ ⟨⟨a.1, Finset.mem_range.mpr (Nat.lt_succ_of_le ha)⟩, rfl⟩,
            fun ⟨u, hu⟩ ↦ hu ▸ Nat.le_of_lt_succ (Finset.mem_range.mp u.2)⟩
        rw [himg, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          exact Subtype.ext (Fin.ext_iff.mp hab)
      rw [hcard_le, hbij] at hle
      omega
    · intro hjlt
      by_contra hgt
      push Not at hgt
      have hsub_fin : (Finset.univ.filter fun a : Fin n ↦ stage (σ a) ≤ m) ⊆
          Finset.univ.filter fun a : Fin n ↦ a.1 < j.1 := by
        intro a ha
        have ha_le : stage (σ a) ≤ m := (Finset.mem_filter.mp ha).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        push Not at hge
        have hst := hmono_stage (Fin.le_iff_val_le_val.mpr hge)
        omega
      have hle := Finset.card_le_card hsub_fin
      have hcard_lt : (Finset.univ.filter fun a : Fin n ↦ a.1 < j.1).card = j.1 := by
        have himg : (Finset.univ.filter fun a : Fin n ↦ a.1 < j.1) =
            (Finset.range j.1).attach.image
              fun u ↦ ⟨u.1, lt_trans (Finset.mem_range.mp u.2) j.2⟩ := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Fin.ext_iff]
          exact ⟨fun ha ↦ ⟨⟨a.1, Finset.mem_range.mpr ha⟩, rfl⟩,
            fun ⟨u, hu⟩ ↦ hu ▸ Finset.mem_range.mp u.2⟩
        rw [himg, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          exact Subtype.ext (Fin.ext_iff.mp hab)
      rw [hbij, hcard_lt] at hle
      omega
  have hdim_eq : Module.finrank F (TauCeti.reindex C σ) = k := finrank_reindex C σ
  let Γ : Matrix (Fin (Module.finrank F (TauCeti.reindex C σ))) (Fin n) F :=
    Matrix.of fun r j ↦ (c (r.cast hdim_eq) : Fin n → F) (σ j)
  have hli_Γ : LinearIndependent F Γ.row := by
    have hcomp : Γ.row =
        (LinearMap.funLeft F F σ) ∘ (fun i : Fin k ↦ (c i : Fin n → F)) ∘
          (fun r : Fin (Module.finrank F (TauCeti.reindex C σ)) ↦ r.cast hdim_eq) := by
      ext r j
      rfl
    rw [hcomp]
    have hli1 : LinearIndependent F
        ((LinearMap.funLeft F F σ) ∘ (fun i : Fin k ↦ (c i : Fin n → F))) :=
      hli.map' (LinearEquiv.funCongrLeft F F σ).toLinearMap (LinearEquiv.ker _)
    exact hli1.comp _ (Fin.cast_injective hdim_eq)
  refine ⟨σ, Γ, ?_, hli_Γ, ?_, ?_⟩
  · rw [LinearCode.isGeneratorMatrix_def]
    have hle_span : Γ.generatedBy ≤ TauCeti.reindex C σ := by
      rw [Matrix.generatedBy_le_iff]
      intro r
      exact mem_reindex.mpr
        ⟨(c (r.cast hdim_eq) : Fin n → F), (c (r.cast hdim_eq)).2, fun _ ↦ rfl⟩
    refine Submodule.eq_of_le_of_finrank_eq hle_span ?_
    rw [Matrix.finrank_generatedBy, Γ.rank_eq_finrank_span_row, finrank_span_eq_card hli_Γ,
      Fintype.card_fin]
  · intro r
    rw [generalizedHammingWeight_reindex]
    have h1 : (r.1 + 1) = (r.cast hdim_eq).1 + 1 := rfl
    rw [h1, hghw (r.cast hdim_eq)]
    have hset : (⋃ i ≤ r, Function.support (Γ.row i)) =
        σ.symm '' (⋃ i ≤ r.cast hdim_eq, Function.support (c i : Fin n → F)) := by
      ext j
      simp only [Set.mem_iUnion, Function.mem_support, Set.mem_image]
      constructor
      · rintro ⟨i, hir, hne⟩
        refine ⟨σ j, ⟨i.cast hdim_eq,
          Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hir), hne⟩,
          Equiv.symm_apply_apply σ j⟩
      · rintro ⟨x, ⟨i, hir, hne⟩, rfl⟩
        exact ⟨i.cast hdim_eq.symm, Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hir),
          by dsimp [Γ]; simpa using hne⟩
    rw [hset]
    exact (Set.ncard_image_of_injective _ σ.symm.injective).symm
  · intro r j hge
    rw [generalizedHammingWeight_reindex] at hge
    by_contra hne
    have hj_S : σ j ∈ S (r.1 + 1) := by
      have hr_lt : r.1 + 1 ≤ k := by
        have := r.2
        omega
      simp only [S, Nat.zero_lt_succ, hr_lt, and_self, ↓reduceDIte, Set.mem_toFinset]
      refine Set.mem_iUnion.mpr ⟨r.cast hdim_eq, Set.mem_iUnion.mpr ⟨le_rfl, ?_⟩⟩
      exact hne
    have hj_lt := (hσ_mem_iff (r.1 + 1) (by have := r.2; omega) j).mp hj_S
    omega

end ChainedDefinitions

end Papers.arxiv_2305_05157

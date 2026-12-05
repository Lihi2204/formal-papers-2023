module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangying Chen, "An Axiomatization of
   Matroids and Oriented Matroids as Conditional Independence Models", arXiv:2303.06668,
   https://arxiv.org/abs/2303.06668, DOI: https://doi.org/10.1137/23m1558653. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06668.GaussianCI

/-!
# Gaussoid Inference Claims, Direct-Sum Closure, and Isomorphism Invariance

This module establishes the structural conditional-independence preliminaries for Section 4 of Chen
(`arXiv:2303.06668`, lines 352–362):

1. Claims 1–3 (`gaussoid_claim1`, `gaussoid_claim2`, `gaussoid_claim3`, paper lines 356–360) and
   the resulting conditioning-set invariance (`gaussoid_indep_iff_indep_of_finite`, paper line 362)
   in matroid CI-structures satisfying the gaussoid axioms `(Int)` and `(Comp)`.
2. Closure of each gaussoid axiom `(SG)`, `(Int)`, `(Comp)`, `(WT)` and of `CIStructure.IsGaussoid`
   under disjoint sum (`CIStructure.IsGaussoid.disjointSum`, paper line 352), together with its
   specialization to matroid direct sums (`isGaussoid_matroidCI_disjointSum`).
3. Invariance of `(matroidCI M).IsGaussoid` under matroid isomorphisms
   (`isGaussoid_matroidCI_of_isIso`, `isGaussoid_matroidCI_iff_of_isIso`) and injective ground-set
   embeddings (`isIso_mapEmbedding`, `isGaussoid_matroidCI_mapEmbedding`).

## Main declarations

- `Papers.«arxiv-2303.06668».gaussoid_claim1`,
  `Papers.«arxiv-2303.06668».gaussoid_claim2`,
  `Papers.«arxiv-2303.06668».gaussoid_claim3`,
  `Papers.«arxiv-2303.06668».gaussoid_indep_of_finite_iff_indep_empty`,
  `Papers.«arxiv-2303.06668».gaussoid_indep_iff_indep_of_finite`:
  Claims 1–3 of Section 4 and conditioning-set invariance on finite subsets.
- `Papers.«arxiv-2303.06668».CIStructure.IsSemiGraphoid.disjointSum`,
  `Papers.«arxiv-2303.06668».CIStructure.SatisfiesInt.disjointSum`,
  `Papers.«arxiv-2303.06668».CIStructure.SatisfiesComp.disjointSum`,
  `Papers.«arxiv-2303.06668».CIStructure.SatisfiesWT.disjointSum`,
  `Papers.«arxiv-2303.06668».CIStructure.IsGaussoid.disjointSum`,
  `Papers.«arxiv-2303.06668».isGaussoid_matroidCI_disjointSum`:
  direct-sum closure of gaussoids and gaussoid matroids.
- `Papers.«arxiv-2303.06668».matroidCI_indep_iff_of_iso`,
  `Papers.«arxiv-2303.06668».isGaussoid_matroidCI_of_isIso`,
  `Papers.«arxiv-2303.06668».isGaussoid_matroidCI_iff_of_isIso`,
  `Papers.«arxiv-2303.06668».isIso_mapEmbedding`,
  `Papers.«arxiv-2303.06668».isGaussoid_matroidCI_mapEmbedding`:
  transport of `(matroidCI M).IsGaussoid` along matroid isomorphisms and embeddings.

## Source correspondence

In `matroidci.tex`:

- Section 4 (lines 352–362): `gaussoid_claim1`, `gaussoid_claim2`, `gaussoid_claim3`,
  `gaussoid_indep_iff_indep_of_finite`, `CIStructure.IsGaussoid.disjointSum`,
  `isGaussoid_matroidCI_of_isIso`.

## Formalization notes

In `matroidci.tex` line 360 (Proof of Claim 3), the text prints
`$j\indep \ell |j$` (an invalid CI-statement with `j` in both the left pair and conditioning set)
where `$j\indep \ell |i$` is intended from `(MCI)` applied to `$i\depend j|$`; `gaussoid_claim3`
formalizes the intended deduction via `𝒢.Indep j l {i}`.
-/

public section

open Set Matroid

namespace Papers.arxiv_2303_06668

/-! ### 1. Section 4 Inference Rules (Claims 1–3) -/

section Claims

variable {α : Type*}

/-- **Section 4, Claim 1** (paper line 356): in any CI-structure satisfying `(MCI)`, `(SG)`, and
`(Int)`, dependence is preserved under adding a conditioning element:
`i ⊥⊥/ j | K ⇒ i ⊥⊥/ j | lK`. -/
theorem gaussoid_claim1 {𝒢 : CIStructure α} (hMat : 𝒢.IsMatroidCI) (hInt : 𝒢.SatisfiesInt)
    {i j l : α} {K : Set α}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hiE : i ∈ 𝒢.ground) (hjE : j ∈ 𝒢.ground) (hlE : l ∈ 𝒢.ground)
    (hKE : K ⊆ 𝒢.ground) (hiK : i ∉ K) (hjK : j ∉ K) (hlK : l ∉ K)
    (hdep : 𝒢.Dep i j K) : 𝒢.Dep i j (insert l K) := by
  have hil_jK : 𝒢.Indep i l (insert j K) := by
    simpa using hMat.2 hij hil hjl hiE hjE hlE hKE (empty_subset _) disjoint_bot_right
      hiK hjK hlK (notMem_empty _) (notMem_empty _) (notMem_empty _) hdep
  have hjl_iK : 𝒢.Indep j l (insert i K) := by
    simpa using hMat.2 hij.symm hjl hil hjE hiE hlE hKE (empty_subset _) disjoint_bot_right
      hjK hiK hlK (notMem_empty _) (notMem_empty _) (notMem_empty _)
      ((𝒢.dep_comm i j K).mp hdep)
  have hil_K : 𝒢.Indep i l K :=
    (𝒢.indep_comm l i K).mp
      (hInt hil.symm hjl.symm hij hlE hiE hjE hKE hlK hiK hjK
        ((𝒢.indep_comm i l _).mp hil_jK) ((𝒢.indep_comm j l _).mp hjl_iK)).1
  refine ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hij, hiE, hjE, insert_subset hlE hKE,
    by simp [hil, hiK], by simp [hjl, hjK]⟩, fun hij_lK ↦ ?_⟩
  exact hdep.2 (hMat.1 hil hij hjl.symm hiE hlE hjE hKE hiK hlK hjK hil_K hij_lK).1

/-- **Section 4, Claim 2** (paper line 358): in any CI-structure satisfying `(MCI)`, `(SG)`, and
`(Comp)`, dependence is preserved under removing a conditioning element:
`i ⊥⊥/ j | lK ⇒ i ⊥⊥/ j | K`. -/
theorem gaussoid_claim2 {𝒢 : CIStructure α} (hMat : 𝒢.IsMatroidCI) (hComp : 𝒢.SatisfiesComp)
    {i j l : α} {K : Set α}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hiE : i ∈ 𝒢.ground) (hjE : j ∈ 𝒢.ground) (hlE : l ∈ 𝒢.ground)
    (hKE : K ⊆ 𝒢.ground) (hiK : i ∉ K) (hjK : j ∉ K) (hlK : l ∉ K)
    (hdep : 𝒢.Dep i j (insert l K)) : 𝒢.Dep i j K := by
  have hil_K : 𝒢.Indep i l K := by
    have hor := (CIStructure.satisfiesMCI_iff_or 𝒢).mp hMat.2
      hil hij hjl.symm hiE hlE hjE hKE (empty_subset _) disjoint_bot_right
      hiK hlK hjK (notMem_empty _) (notMem_empty _) (notMem_empty _)
    rw [union_empty] at hor
    exact hor.resolve_right hdep.2
  refine ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hij, hiE, hjE, hKE, hiK, hjK⟩, fun hij_K ↦ ?_⟩
  have hil_jK : 𝒢.Indep i l (insert j K) :=
    (hComp hij hil hjl hiE hjE hlE hKE hiK hjK hlK hij_K hil_K).2
  exact hdep.2 (hMat.1 hij hil hjl hiE hjE hlE hKE hiK hjK hlK hij_K hil_jK).2

/-- **Section 4, Claim 3** (paper line 360): in any CI-structure satisfying `(MCI)` and `(Int)`,
if `i ⊥⊥/ j | ∅` then `i ⊥⊥ l | ∅` for every third element `l ≠ i, j`. -/
theorem gaussoid_claim3 {𝒢 : CIStructure α} (hMat : 𝒢.IsMatroidCI) (hInt : 𝒢.SatisfiesInt)
    {i j l : α} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hiE : i ∈ 𝒢.ground) (hjE : j ∈ 𝒢.ground) (hlE : l ∈ 𝒢.ground)
    (hdep : 𝒢.Dep i j ∅) : 𝒢.Indep i l ∅ := by
  have hil_j : 𝒢.Indep i l (insert j ∅) := by
    simpa using hMat.2 hij hil hjl hiE hjE hlE (empty_subset _) (empty_subset _) disjoint_bot_left
      (notMem_empty _) (notMem_empty _) (notMem_empty _)
      (notMem_empty _) (notMem_empty _) (notMem_empty _) hdep
  have hjl_i : 𝒢.Indep j l (insert i ∅) := by
    simpa using hMat.2 hij.symm hjl hil hjE hiE hlE (empty_subset _) (empty_subset _)
      disjoint_bot_left (notMem_empty _) (notMem_empty _) (notMem_empty _)
      (notMem_empty _) (notMem_empty _) (notMem_empty _) ((𝒢.dep_comm i j ∅).mp hdep)
  exact (𝒢.indep_comm l i ∅).mp
    (hInt hil.symm hjl.symm hij hlE hiE hjE (empty_subset _) (notMem_empty _) (notMem_empty _)
      (notMem_empty _) ((𝒢.indep_comm i l _).mp hil_j) ((𝒢.indep_comm j l _).mp hjl_i)).1

/-- Combining Claims 1 and 2: in any CI-structure satisfying `(MCI)`, `(SG)`, `(Int)`, and
`(Comp)`, conditional independence is invariant under inserting a single conditioning element
`l ∈ E \ ({i, j} ∪ K)`. -/
theorem gaussoid_indep_insert_iff {𝒢 : CIStructure α} (hMat : 𝒢.IsMatroidCI)
    (hInt : 𝒢.SatisfiesInt) (hComp : 𝒢.SatisfiesComp)
    {i j l : α} {K : Set α}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hiE : i ∈ 𝒢.ground) (hjE : j ∈ 𝒢.ground) (hlE : l ∈ 𝒢.ground)
    (hKE : K ⊆ 𝒢.ground) (hiK : i ∉ K) (hjK : j ∉ K) (hlK : l ∉ K) :
    𝒢.Indep i j (insert l K) ↔ 𝒢.Indep i j K := by
  have hmemK : CIStatement.mkStmt i j K ∈ ciStatements 𝒢.ground :=
    mem_ciStatements_mkStmt_iff.mpr ⟨hij, hiE, hjE, hKE, hiK, hjK⟩
  have hmemlK : CIStatement.mkStmt i j (insert l K) ∈ ciStatements 𝒢.ground :=
    mem_ciStatements_mkStmt_iff.mpr ⟨hij, hiE, hjE, insert_subset hlE hKE,
      by simp [hil, hiK], by simp [hjl, hjK]⟩
  constructor
  · intro hij_lK
    by_contra hnotK
    exact (gaussoid_claim1 hMat hInt hij hil hjl hiE hjE hlE hKE hiK hjK hlK ⟨hmemK, hnotK⟩).2
      hij_lK
  · intro hij_K
    by_contra hnotlK
    exact (gaussoid_claim2 hMat hComp hij hil hjl hiE hjE hlE hKE hiK hjK hlK ⟨hmemlK, hnotlK⟩).2
      hij_K

/-- By induction on a finite conditioning set `K`, Claims 1 and 2 imply `i ⊥⊥ j | K ↔ i ⊥⊥ j | ∅`
whenever `K ⊆ E \ {i, j}` is finite (paper line 362). -/
theorem gaussoid_indep_of_finite_iff_indep_empty {𝒢 : CIStructure α} (hMat : 𝒢.IsMatroidCI)
    (hInt : 𝒢.SatisfiesInt) (hComp : 𝒢.SatisfiesComp)
    {i j : α} {K : Set α} (hKfin : K.Finite)
    (hij : i ≠ j) (hiE : i ∈ 𝒢.ground) (hjE : j ∈ 𝒢.ground)
    (hKE : K ⊆ 𝒢.ground) (hiK : i ∉ K) (hjK : j ∉ K) :
    𝒢.Indep i j K ↔ 𝒢.Indep i j ∅ := by
  classical
  rw [← hKfin.coe_toFinset] at hKE hiK hjK ⊢
  generalize hKfin.toFinset = L at hKE hiK hjK ⊢
  induction L using Finset.induction_on with
  | empty => simp
  | @insert l L' hlL' ih =>
    rw [Finset.coe_insert] at hKE hiK hjK ⊢
    have hlE : l ∈ 𝒢.ground := hKE (mem_insert l _)
    have hL'E : (L' : Set α) ⊆ 𝒢.ground := (subset_insert l _).trans hKE
    have hil : i ≠ l := by rintro rfl; exact hiK (mem_insert i _)
    have hjl : j ≠ l := by rintro rfl; exact hjK (mem_insert j _)
    have hiL' : i ∉ (L' : Set α) := fun h ↦ hiK (mem_insert_of_mem l h)
    have hjL' : j ∉ (L' : Set α) := fun h ↦ hjK (mem_insert_of_mem l h)
    exact (gaussoid_indep_insert_iff hMat hInt hComp hij hil hjl hiE hjE hlE hL'E hiL' hjL'
      (by simpa using hlL')).trans (ih hL'E hiL' hjL')

/-- **Conditioning-set invariance** (paper line 362): in any CI-structure satisfying `(MCI)`,
`(SG)`, `(Int)`, and `(Comp)`, for any two finite subsets `K, K' ⊆ E \ {i, j}` we have
`i ⊥⊥ j | K ↔ i ⊥⊥ j | K'`. -/
theorem gaussoid_indep_iff_indep_of_finite {𝒢 : CIStructure α} (hMat : 𝒢.IsMatroidCI)
    (hInt : 𝒢.SatisfiesInt) (hComp : 𝒢.SatisfiesComp)
    {i j : α} {K K' : Set α} (hKfin : K.Finite) (hK'fin : K'.Finite)
    (hij : i ≠ j) (hiE : i ∈ 𝒢.ground) (hjE : j ∈ 𝒢.ground)
    (hKE : K ⊆ 𝒢.ground) (hiK : i ∉ K) (hjK : j ∉ K)
    (hK'E : K' ⊆ 𝒢.ground) (hiK' : i ∉ K') (hjK' : j ∉ K') :
    𝒢.Indep i j K ↔ 𝒢.Indep i j K' :=
  (gaussoid_indep_of_finite_iff_indep_empty hMat hInt hComp hKfin hij hiE hjE hKE hiK hjK).trans
    (gaussoid_indep_of_finite_iff_indep_empty hMat hInt hComp hK'fin hij hiE hjE hK'E hiK'
      hjK').symm

end Claims

/-! ### 2. Direct-Sum Closure of Gaussoids -/

section DisjointSum

variable {α : Type*}

private lemma insert_inter_of_mem {x : α} {E S : Set α} (hx : x ∈ E) :
    insert x S ∩ E = insert x (S ∩ E) := by
  ext z
  simp only [mem_inter_iff, mem_insert_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun h ↦ Or.inr ⟨h, h2⟩),
    fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ hx⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩

private lemma insert_inter_of_notMem {x : α} {E S : Set α} (hx : x ∉ E) :
    insert x S ∩ E = S ∩ E := by
  ext z
  simp only [mem_inter_iff, mem_insert_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ (hx (h ▸ h2)).elim) (fun h ↦ ⟨h, h2⟩),
    fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩

private lemma disjointSum_indep_of_left {𝒢₁ 𝒢₂ : CIStructure α}
    (hd : Disjoint 𝒢₁.ground 𝒢₂.ground) {a b : α} {S : Set α}
    (ha : a ∈ 𝒢₁.ground) (hb : b ∈ 𝒢₁.ground)
    (h : (𝒢₁.disjointSum 𝒢₂ hd).Indep a b S) :
    𝒢₁.Indep a b (S ∩ 𝒢₁.ground) := by
  rw [CIStructure.disjointSum_indep_iff] at h
  rcases h.2 with ⟨_, hb2⟩ | ⟨ha2, _⟩ | ⟨_, _, h1⟩ | ⟨ha2, _⟩
  · exact (disjoint_left.mp hd hb hb2).elim
  · exact (disjoint_left.mp hd ha ha2).elim
  · exact h1
  · exact (disjoint_left.mp hd ha ha2).elim

private lemma disjointSum_indep_of_right {𝒢₁ 𝒢₂ : CIStructure α}
    (hd : Disjoint 𝒢₁.ground 𝒢₂.ground) {a b : α} {S : Set α}
    (ha : a ∈ 𝒢₂.ground) (hb : b ∈ 𝒢₂.ground)
    (h : (𝒢₁.disjointSum 𝒢₂ hd).Indep a b S) :
    𝒢₂.Indep a b (S ∩ 𝒢₂.ground) := by
  rw [CIStructure.disjointSum_indep_iff] at h
  rcases h.2 with ⟨ha1, _⟩ | ⟨_, hb1⟩ | ⟨ha1, _⟩ | ⟨_, _, h2⟩
  · exact (disjoint_right.mp hd ha ha1).elim
  · exact (disjoint_right.mp hd hb hb1).elim
  · exact (disjoint_right.mp hd ha ha1).elim
  · exact h2

private lemma disjointSum_indep_left {𝒢₁ 𝒢₂ : CIStructure α}
    (hd : Disjoint 𝒢₁.ground 𝒢₂.ground) {a b : α} {S : Set α}
    (hab : a ≠ b) (ha : a ∈ 𝒢₁.ground) (hb : b ∈ 𝒢₁.ground)
    (hS : S ⊆ 𝒢₁.ground ∪ 𝒢₂.ground) (haS : a ∉ S) (hbS : b ∉ S)
    (h : 𝒢₁.Indep a b (S ∩ 𝒢₁.ground)) :
    (𝒢₁.disjointSum 𝒢₂ hd).Indep a b S := by
  rw [CIStructure.disjointSum_indep_iff]
  exact ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hab, Or.inl ha, Or.inl hb, hS, haS, hbS⟩,
    Or.inr (Or.inr (Or.inl ⟨ha, hb, h⟩))⟩

private lemma disjointSum_indep_right {𝒢₁ 𝒢₂ : CIStructure α}
    (hd : Disjoint 𝒢₁.ground 𝒢₂.ground) {a b : α} {S : Set α}
    (hab : a ≠ b) (ha : a ∈ 𝒢₂.ground) (hb : b ∈ 𝒢₂.ground)
    (hS : S ⊆ 𝒢₁.ground ∪ 𝒢₂.ground) (haS : a ∉ S) (hbS : b ∉ S)
    (h : 𝒢₂.Indep a b (S ∩ 𝒢₂.ground)) :
    (𝒢₁.disjointSum 𝒢₂ hd).Indep a b S := by
  rw [CIStructure.disjointSum_indep_iff]
  exact ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hab, Or.inr ha, Or.inr hb, hS, haS, hbS⟩,
    Or.inr (Or.inr (Or.inr ⟨ha, hb, h⟩))⟩

private lemma disjointSum_indep_cross_left {𝒢₁ 𝒢₂ : CIStructure α}
    (hd : Disjoint 𝒢₁.ground 𝒢₂.ground) {a b : α} {S : Set α}
    (ha : a ∈ 𝒢₁.ground) (hb : b ∈ 𝒢₂.ground)
    (hS : S ⊆ 𝒢₁.ground ∪ 𝒢₂.ground) (haS : a ∉ S) (hbS : b ∉ S) :
    (𝒢₁.disjointSum 𝒢₂ hd).Indep a b S := by
  have hab : a ≠ b := fun h ↦ disjoint_left.mp hd ha (h ▸ hb)
  rw [CIStructure.disjointSum_indep_iff]
  exact ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hab, Or.inl ha, Or.inr hb, hS, haS, hbS⟩,
    Or.inl ⟨ha, hb⟩⟩

private lemma disjointSum_indep_cross_right {𝒢₁ 𝒢₂ : CIStructure α}
    (hd : Disjoint 𝒢₁.ground 𝒢₂.ground) {a b : α} {S : Set α}
    (ha : a ∈ 𝒢₂.ground) (hb : b ∈ 𝒢₁.ground)
    (hS : S ⊆ 𝒢₁.ground ∪ 𝒢₂.ground) (haS : a ∉ S) (hbS : b ∉ S) :
    (𝒢₁.disjointSum 𝒢₂ hd).Indep a b S := by
  have hab : a ≠ b := fun h ↦ disjoint_right.mp hd ha (h ▸ hb)
  rw [CIStructure.disjointSum_indep_iff]
  exact ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hab, Or.inr ha, Or.inl hb, hS, haS, hbS⟩,
    Or.inr (Or.inl ⟨ha, hb⟩)⟩

/-- The semigraphoid axiom `(SG)` is closed under `CIStructure.disjointSum`. -/
theorem CIStructure.IsSemiGraphoid.disjointSum {𝒢₁ 𝒢₂ : CIStructure α}
    (hd : Disjoint 𝒢₁.ground 𝒢₂.ground) (h₁ : 𝒢₁.IsSemiGraphoid) (h₂ : 𝒢₂.IsSemiGraphoid) :
    (𝒢₁.disjointSum 𝒢₂ hd).IsSemiGraphoid := by
  intro i j l K hij hil hjl hi hj hl hK hiK hjK hlK h12 h13
  have hlK_sub : insert l K ⊆ 𝒢₁.ground ∪ 𝒢₂.ground := insert_subset hl hK
  have hi_lK : i ∉ insert l K := by simp [hil, hiK]
  have hj_lK : j ∉ insert l K := by simp [hjl, hjK]
  rcases hi with hi1 | hi2 <;> rcases hj with hj1 | hj2 <;> rcases hl with hl1 | hl2
  · have h12' := disjointSum_indep_of_left hd hi1 hj1 h12
    have h13' : 𝒢₁.Indep i l (insert j (K ∩ 𝒢₁.ground)) := by
      simpa [insert_inter_of_mem hj1] using disjointSum_indep_of_left hd hi1 hl1 h13
    have hSG := h₁ hij hil hjl hi1 hj1 hl1 inter_subset_right
      (fun h ↦ hiK h.1) (fun h ↦ hjK h.1) (fun h ↦ hlK h.1) h12' h13'
    exact ⟨disjointSum_indep_left hd hil hi1 hl1 hK hiK hlK hSG.1,
      disjointSum_indep_left hd hij hi1 hj1 hlK_sub hi_lK hj_lK
        (by simpa [insert_inter_of_mem hl1] using hSG.2)⟩
  · refine ⟨disjointSum_indep_cross_left hd hi1 hl2 hK hiK hlK,
      disjointSum_indep_left hd hij hi1 hj1 hlK_sub hi_lK hj_lK ?_⟩
    rw [insert_inter_of_notMem (disjoint_right.mp hd hl2)]
    exact disjointSum_indep_of_left hd hi1 hj1 h12
  · refine ⟨disjointSum_indep_left hd hil hi1 hl1 hK hiK hlK ?_,
      disjointSum_indep_cross_left hd hi1 hj2 hlK_sub hi_lK hj_lK⟩
    have h13' := disjointSum_indep_of_left hd hi1 hl1 h13
    rwa [insert_inter_of_notMem (disjoint_right.mp hd hj2)] at h13'
  · exact ⟨disjointSum_indep_cross_left hd hi1 hl2 hK hiK hlK,
      disjointSum_indep_cross_left hd hi1 hj2 hlK_sub hi_lK hj_lK⟩
  · exact ⟨disjointSum_indep_cross_right hd hi2 hl1 hK hiK hlK,
      disjointSum_indep_cross_right hd hi2 hj1 hlK_sub hi_lK hj_lK⟩
  · refine ⟨disjointSum_indep_right hd hil hi2 hl2 hK hiK hlK ?_,
      disjointSum_indep_cross_right hd hi2 hj1 hlK_sub hi_lK hj_lK⟩
    have h13' := disjointSum_indep_of_right hd hi2 hl2 h13
    rwa [insert_inter_of_notMem (disjoint_left.mp hd hj1)] at h13'
  · refine ⟨disjointSum_indep_cross_right hd hi2 hl1 hK hiK hlK,
      disjointSum_indep_right hd hij hi2 hj2 hlK_sub hi_lK hj_lK ?_⟩
    rw [insert_inter_of_notMem (disjoint_left.mp hd hl1)]
    exact disjointSum_indep_of_right hd hi2 hj2 h12
  · have h12' := disjointSum_indep_of_right hd hi2 hj2 h12
    have h13' : 𝒢₂.Indep i l (insert j (K ∩ 𝒢₂.ground)) := by
      simpa [insert_inter_of_mem hj2] using disjointSum_indep_of_right hd hi2 hl2 h13
    have hSG := h₂ hij hil hjl hi2 hj2 hl2 inter_subset_right
      (fun h ↦ hiK h.1) (fun h ↦ hjK h.1) (fun h ↦ hlK h.1) h12' h13'
    exact ⟨disjointSum_indep_right hd hil hi2 hl2 hK hiK hlK hSG.1,
      disjointSum_indep_right hd hij hi2 hj2 hlK_sub hi_lK hj_lK
        (by simpa [insert_inter_of_mem hl2] using hSG.2)⟩

/-- The intersection axiom `(Int)` is closed under `CIStructure.disjointSum`. -/
theorem CIStructure.SatisfiesInt.disjointSum {𝒢₁ 𝒢₂ : CIStructure α}
    (hd : Disjoint 𝒢₁.ground 𝒢₂.ground) (h₁ : 𝒢₁.SatisfiesInt) (h₂ : 𝒢₂.SatisfiesInt) :
    (𝒢₁.disjointSum 𝒢₂ hd).SatisfiesInt := by
  intro i j k L hij hik hjk hi hj hk hL hiL hjL hkL h12 h13
  rcases hi with hi1 | hi2 <;> rcases hj with hj1 | hj2 <;> rcases hk with hk1 | hk2
  · have h12' : 𝒢₁.Indep i j (insert k (L ∩ 𝒢₁.ground)) := by
      simpa [insert_inter_of_mem hk1] using disjointSum_indep_of_left hd hi1 hj1 h12
    have h13' : 𝒢₁.Indep i k (insert j (L ∩ 𝒢₁.ground)) := by
      simpa [insert_inter_of_mem hj1] using disjointSum_indep_of_left hd hi1 hk1 h13
    have hInt := h₁ hij hik hjk hi1 hj1 hk1 inter_subset_right
      (fun h ↦ hiL h.1) (fun h ↦ hjL h.1) (fun h ↦ hkL h.1) h12' h13'
    exact ⟨disjointSum_indep_left hd hij hi1 hj1 hL hiL hjL hInt.1,
      disjointSum_indep_left hd hik hi1 hk1 hL hiL hkL hInt.2⟩
  · refine ⟨disjointSum_indep_left hd hij hi1 hj1 hL hiL hjL ?_,
      disjointSum_indep_cross_left hd hi1 hk2 hL hiL hkL⟩
    have h12' := disjointSum_indep_of_left hd hi1 hj1 h12
    rwa [insert_inter_of_notMem (disjoint_right.mp hd hk2)] at h12'
  · refine ⟨disjointSum_indep_cross_left hd hi1 hj2 hL hiL hjL,
      disjointSum_indep_left hd hik hi1 hk1 hL hiL hkL ?_⟩
    have h13' := disjointSum_indep_of_left hd hi1 hk1 h13
    rwa [insert_inter_of_notMem (disjoint_right.mp hd hj2)] at h13'
  · exact ⟨disjointSum_indep_cross_left hd hi1 hj2 hL hiL hjL,
      disjointSum_indep_cross_left hd hi1 hk2 hL hiL hkL⟩
  · exact ⟨disjointSum_indep_cross_right hd hi2 hj1 hL hiL hjL,
      disjointSum_indep_cross_right hd hi2 hk1 hL hiL hkL⟩
  · refine ⟨disjointSum_indep_cross_right hd hi2 hj1 hL hiL hjL,
      disjointSum_indep_right hd hik hi2 hk2 hL hiL hkL ?_⟩
    have h13' := disjointSum_indep_of_right hd hi2 hk2 h13
    rwa [insert_inter_of_notMem (disjoint_left.mp hd hj1)] at h13'
  · refine ⟨disjointSum_indep_right hd hij hi2 hj2 hL hiL hjL ?_,
      disjointSum_indep_cross_right hd hi2 hk1 hL hiL hkL⟩
    have h12' := disjointSum_indep_of_right hd hi2 hj2 h12
    rwa [insert_inter_of_notMem (disjoint_left.mp hd hk1)] at h12'
  · have h12' : 𝒢₂.Indep i j (insert k (L ∩ 𝒢₂.ground)) := by
      simpa [insert_inter_of_mem hk2] using disjointSum_indep_of_right hd hi2 hj2 h12
    have h13' : 𝒢₂.Indep i k (insert j (L ∩ 𝒢₂.ground)) := by
      simpa [insert_inter_of_mem hj2] using disjointSum_indep_of_right hd hi2 hk2 h13
    have hInt := h₂ hij hik hjk hi2 hj2 hk2 inter_subset_right
      (fun h ↦ hiL h.1) (fun h ↦ hjL h.1) (fun h ↦ hkL h.1) h12' h13'
    exact ⟨disjointSum_indep_right hd hij hi2 hj2 hL hiL hjL hInt.1,
      disjointSum_indep_right hd hik hi2 hk2 hL hiL hkL hInt.2⟩

/-- The composition axiom `(Comp)` is closed under `CIStructure.disjointSum`. -/
theorem CIStructure.SatisfiesComp.disjointSum {𝒢₁ 𝒢₂ : CIStructure α}
    (hd : Disjoint 𝒢₁.ground 𝒢₂.ground) (h₁ : 𝒢₁.SatisfiesComp) (h₂ : 𝒢₂.SatisfiesComp) :
    (𝒢₁.disjointSum 𝒢₂ hd).SatisfiesComp := by
  intro i j k L hij hik hjk hi hj hk hL hiL hjL hkL h12 h13
  have hkL_sub : insert k L ⊆ 𝒢₁.ground ∪ 𝒢₂.ground := insert_subset hk hL
  have hjL_sub : insert j L ⊆ 𝒢₁.ground ∪ 𝒢₂.ground := insert_subset hj hL
  have hi_kL : i ∉ insert k L := by simp [hik, hiL]
  have hj_kL : j ∉ insert k L := by simp [hjk, hjL]
  have hi_jL : i ∉ insert j L := by simp [hij, hiL]
  have hk_jL : k ∉ insert j L := by simp [hjk.symm, hkL]
  rcases hi with hi1 | hi2 <;> rcases hj with hj1 | hj2 <;> rcases hk with hk1 | hk2
  · have h12' := disjointSum_indep_of_left hd hi1 hj1 h12
    have h13' := disjointSum_indep_of_left hd hi1 hk1 h13
    have hComp := h₁ hij hik hjk hi1 hj1 hk1 inter_subset_right
      (fun h ↦ hiL h.1) (fun h ↦ hjL h.1) (fun h ↦ hkL h.1) h12' h13'
    exact ⟨disjointSum_indep_left hd hij hi1 hj1 hkL_sub hi_kL hj_kL
        (by simpa [insert_inter_of_mem hk1] using hComp.1),
      disjointSum_indep_left hd hik hi1 hk1 hjL_sub hi_jL hk_jL
        (by simpa [insert_inter_of_mem hj1] using hComp.2)⟩
  · refine ⟨disjointSum_indep_left hd hij hi1 hj1 hkL_sub hi_kL hj_kL ?_,
      disjointSum_indep_cross_left hd hi1 hk2 hjL_sub hi_jL hk_jL⟩
    rw [insert_inter_of_notMem (disjoint_right.mp hd hk2)]
    exact disjointSum_indep_of_left hd hi1 hj1 h12
  · refine ⟨disjointSum_indep_cross_left hd hi1 hj2 hkL_sub hi_kL hj_kL,
      disjointSum_indep_left hd hik hi1 hk1 hjL_sub hi_jL hk_jL ?_⟩
    rw [insert_inter_of_notMem (disjoint_right.mp hd hj2)]
    exact disjointSum_indep_of_left hd hi1 hk1 h13
  · exact ⟨disjointSum_indep_cross_left hd hi1 hj2 hkL_sub hi_kL hj_kL,
      disjointSum_indep_cross_left hd hi1 hk2 hjL_sub hi_jL hk_jL⟩
  · exact ⟨disjointSum_indep_cross_right hd hi2 hj1 hkL_sub hi_kL hj_kL,
      disjointSum_indep_cross_right hd hi2 hk1 hjL_sub hi_jL hk_jL⟩
  · refine ⟨disjointSum_indep_cross_right hd hi2 hj1 hkL_sub hi_kL hj_kL,
      disjointSum_indep_right hd hik hi2 hk2 hjL_sub hi_jL hk_jL ?_⟩
    rw [insert_inter_of_notMem (disjoint_left.mp hd hj1)]
    exact disjointSum_indep_of_right hd hi2 hk2 h13
  · refine ⟨disjointSum_indep_right hd hij hi2 hj2 hkL_sub hi_kL hj_kL ?_,
      disjointSum_indep_cross_right hd hi2 hk1 hjL_sub hi_jL hk_jL⟩
    rw [insert_inter_of_notMem (disjoint_left.mp hd hk1)]
    exact disjointSum_indep_of_right hd hi2 hj2 h12
  · have h12' := disjointSum_indep_of_right hd hi2 hj2 h12
    have h13' := disjointSum_indep_of_right hd hi2 hk2 h13
    have hComp := h₂ hij hik hjk hi2 hj2 hk2 inter_subset_right
      (fun h ↦ hiL h.1) (fun h ↦ hjL h.1) (fun h ↦ hkL h.1) h12' h13'
    exact ⟨disjointSum_indep_right hd hij hi2 hj2 hkL_sub hi_kL hj_kL
        (by simpa [insert_inter_of_mem hk2] using hComp.1),
      disjointSum_indep_right hd hik hi2 hk2 hjL_sub hi_jL hk_jL
        (by simpa [insert_inter_of_mem hj2] using hComp.2)⟩

/-- The weak transitivity axiom `(WT)` is closed under `CIStructure.disjointSum`. -/
theorem CIStructure.SatisfiesWT.disjointSum {𝒢₁ 𝒢₂ : CIStructure α}
    (hd : Disjoint 𝒢₁.ground 𝒢₂.ground) (h₁ : 𝒢₁.SatisfiesWT) (h₂ : 𝒢₂.SatisfiesWT) :
    (𝒢₁.disjointSum 𝒢₂ hd).SatisfiesWT := by
  intro i j k L hij hik hjk hi hj hk hL hiL hjL hkL h1 h2
  rcases hi with hi1 | hi2 <;> rcases hj with hj1 | hj2 <;> rcases hk with hk1 | hk2
  · have h1' := disjointSum_indep_of_left hd hi1 hj1 h1
    have h2' : 𝒢₁.Indep i j (insert k (L ∩ 𝒢₁.ground)) := by
      simpa [insert_inter_of_mem hk1] using disjointSum_indep_of_left hd hi1 hj1 h2
    rcases h₁ hij hik hjk hi1 hj1 hk1 inter_subset_right
      (fun h ↦ hiL h.1) (fun h ↦ hjL h.1) (fun h ↦ hkL h.1) h1' h2' with hik' | hjk'
    · exact Or.inl (disjointSum_indep_left hd hik hi1 hk1 hL hiL hkL hik')
    · exact Or.inr (disjointSum_indep_left hd hjk hj1 hk1 hL hjL hkL hjk')
  · exact Or.inl (disjointSum_indep_cross_left hd hi1 hk2 hL hiL hkL)
  · exact Or.inr (disjointSum_indep_cross_right hd hj2 hk1 hL hjL hkL)
  · exact Or.inl (disjointSum_indep_cross_left hd hi1 hk2 hL hiL hkL)
  · exact Or.inl (disjointSum_indep_cross_right hd hi2 hk1 hL hiL hkL)
  · exact Or.inr (disjointSum_indep_cross_left hd hj1 hk2 hL hjL hkL)
  · exact Or.inl (disjointSum_indep_cross_right hd hi2 hk1 hL hiL hkL)
  · have h1' := disjointSum_indep_of_right hd hi2 hj2 h1
    have h2' : 𝒢₂.Indep i j (insert k (L ∩ 𝒢₂.ground)) := by
      simpa [insert_inter_of_mem hk2] using disjointSum_indep_of_right hd hi2 hj2 h2
    rcases h₂ hij hik hjk hi2 hj2 hk2 inter_subset_right
      (fun h ↦ hiL h.1) (fun h ↦ hjL h.1) (fun h ↦ hkL h.1) h1' h2' with hik' | hjk'
    · exact Or.inl (disjointSum_indep_right hd hik hi2 hk2 hL hiL hkL hik')
    · exact Or.inr (disjointSum_indep_right hd hjk hj2 hk2 hL hjL hkL hjk')

/-- **Direct-sum closure of gaussoids** (paper line 352): the direct sum `𝒢₁ ⊕ 𝒢₂` of two
gaussoids on disjoint ground sets is a gaussoid. -/
theorem CIStructure.IsGaussoid.disjointSum {𝒢₁ 𝒢₂ : CIStructure α}
    (hd : Disjoint 𝒢₁.ground 𝒢₂.ground) (h₁ : 𝒢₁.IsGaussoid) (h₂ : 𝒢₂.IsGaussoid) :
    (𝒢₁.disjointSum 𝒢₂ hd).IsGaussoid :=
  ⟨h₁.1.disjointSum hd h₂.1, h₁.2.1.disjointSum hd h₂.2.1,
    h₁.2.2.1.disjointSum hd h₂.2.2.1, h₁.2.2.2.disjointSum hd h₂.2.2.2⟩

/-- For finite-rank matroids `M₁, M₂` on disjoint ground sets whose CI-structures are gaussoids,
`matroidCI (M₁.disjointSum M₂ hd)` is a gaussoid. -/
theorem isGaussoid_matroidCI_disjointSum {M₁ M₂ : Matroid α} [RankFinite M₁] [RankFinite M₂]
    (hd : Disjoint M₁.E M₂.E) (h₁ : (matroidCI M₁).IsGaussoid) (h₂ : (matroidCI M₂).IsGaussoid) :
    (matroidCI (M₁.disjointSum M₂ hd)).IsGaussoid := by
  rw [matroidCI_disjointSum]
  exact h₁.disjointSum hd h₂

end DisjointSum

/-! ### 3. Isomorphism and Embedding Invariance of Gaussoid Matroids -/

section MatroidIso

private lemma iso_image_singleton {β γ : Type*} {M : Matroid β} {N : Matroid γ}
    (e : M.Iso N) {x : β} (hx : x ∈ M.E) :
    e.image {x} = {(e.toEquiv ⟨x, hx⟩ : γ)} := by
  ext y
  simp only [Iso.image_def, mem_image, mem_preimage, mem_singleton_iff, Subtype.exists]
  exact ⟨fun ⟨_, _, ⟨_, _, rfl, hab⟩, rfl⟩ ↦ congr_arg Subtype.val hab.symm,
    fun h ↦ h ▸ ⟨_, (e.toEquiv ⟨x, hx⟩).2, ⟨x, hx, rfl, rfl⟩, rfl⟩⟩

private lemma iso_image_insert {β γ : Type*} {M : Matroid β} {N : Matroid γ}
    (e : M.Iso N) {x : β} (hx : x ∈ M.E) (X : Set β) :
    e.image (insert x X) = insert (e.toEquiv ⟨x, hx⟩ : γ) (e.image X) := by
  rw [← singleton_union, e.image_union, iso_image_singleton e hx, singleton_union]

private lemma iso_mem_image_equiv_iff {β γ : Type*} {M : Matroid β} {N : Matroid γ}
    (e : M.Iso N) {x : β} (hx : x ∈ M.E) {S : Set β} (hS : S ⊆ M.E) :
    (e.toEquiv ⟨x, hx⟩ : γ) ∈ e.image S ↔ x ∈ S := by
  rw [← singleton_subset_iff, ← iso_image_singleton e hx]
  refine ⟨fun h ↦ ?_, fun h ↦ e.image_mono (singleton_subset_iff.mpr h)⟩
  have h' := e.symm.image_mono h
  rwa [e.symm_image_image (singleton_subset_iff.mpr hx), e.symm_image_image hS,
    singleton_subset_iff] at h'

private lemma iso_ne_of_ne {β γ : Type*} {M : Matroid β} {N : Matroid γ}
    (e : M.Iso N) {i j : β} (hi : i ∈ M.E) (hj : j ∈ M.E) (hij : i ≠ j) :
    (e.toEquiv ⟨i, hi⟩ : γ) ≠ (e.toEquiv ⟨j, hj⟩ : γ) := by
  intro h
  exact hij (congr_arg Subtype.val (e.toEquiv.injective (Subtype.ext h)))

/-- Transport of elementary conditional independence in `matroidCI` along a bundled matroid
isomorphism `e : M.Iso N`. -/
theorem matroidCI_indep_iff_of_iso {β γ : Type*} {M : Matroid β} {N : Matroid γ}
    (e : M.Iso N) (i j : γ) (K : Set γ) :
    (matroidCI N).Indep i j K ↔
      ∃ (hi : i ∈ N.E) (hj : j ∈ N.E) (_ : K ⊆ N.E),
        (matroidCI M).Indep (e.symm.toEquiv ⟨i, hi⟩).1 (e.symm.toEquiv ⟨j, hj⟩).1
          (e.symm.image K) := by
  rw [matroidCI_indep_iff, mem_ciStatements_mkStmt_iff]
  constructor
  · rintro ⟨⟨hij, hiN, hjN, hKN, hiK, hjK⟩, hrk⟩
    refine ⟨hiN, hjN, hKN, ?_⟩
    rw [matroidCI_indep_iff, mem_ciStatements_mkStmt_iff]
    refine ⟨⟨iso_ne_of_ne e.symm hiN hjN hij, (e.symm.toEquiv ⟨i, hiN⟩).2,
      (e.symm.toEquiv ⟨j, hjN⟩).2, e.symm.image_subset_ground K,
      fun h ↦ hiK ((iso_mem_image_equiv_iff e.symm hiN hKN).mp h),
      fun h ↦ hjK ((iso_mem_image_equiv_iff e.symm hjN hKN).mp h)⟩, ?_⟩
    rw [← e.symm.rk_image (insert_subset hiN hKN), ← e.symm.rk_image (insert_subset hjN hKN),
      ← e.symm.rk_image (insert_subset hiN (insert_subset hjN hKN)), ← e.symm.rk_image hKN,
      iso_image_insert e.symm hiN K, iso_image_insert e.symm hjN K,
      iso_image_insert e.symm hiN (insert j K), iso_image_insert e.symm hjN K] at hrk
    exact hrk
  · rintro ⟨hiN, hjN, hKN, hm⟩
    rw [matroidCI_indep_iff, mem_ciStatements_mkStmt_iff] at hm
    rcases hm with ⟨⟨hij', _, _, _, hi'K, hj'K⟩, hrk⟩
    have hij : i ≠ j := fun h ↦ hij' (by subst h; rfl)
    have hiK : i ∉ K := fun h ↦ hi'K ((iso_mem_image_equiv_iff e.symm hiN hKN).mpr h)
    have hjK : j ∉ K := fun h ↦ hj'K ((iso_mem_image_equiv_iff e.symm hjN hKN).mpr h)
    refine ⟨⟨hij, hiN, hjN, hKN, hiK, hjK⟩, ?_⟩
    rw [← e.symm.rk_image (insert_subset hiN hKN), ← e.symm.rk_image (insert_subset hjN hKN),
      ← e.symm.rk_image (insert_subset hiN (insert_subset hjN hKN)), ← e.symm.rk_image hKN,
      iso_image_insert e.symm hiN K, iso_image_insert e.symm hjN K,
      iso_image_insert e.symm hiN (insert j K), iso_image_insert e.symm hjN K]
    exact hrk

/-- Invariance of `(matroidCI M).IsGaussoid` along a matroid isomorphism `M.IsIso N`. -/
theorem isGaussoid_matroidCI_of_isIso {β γ : Type*} {M : Matroid β} {N : Matroid γ}
    (hIso : M.IsIso N) (hG : (matroidCI M).IsGaussoid) : (matroidCI N).IsGaussoid := by
  obtain ⟨e⟩ := hIso
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j l K hij hil hjl hi hj hl hK hiK hjK hlK h12 h13
    obtain ⟨_, _, _, h12'⟩ := (matroidCI_indep_iff_of_iso e i j K).mp h12
    obtain ⟨_, _, _, h13'⟩ := (matroidCI_indep_iff_of_iso e i l (insert j K)).mp h13
    rw [iso_image_insert e.symm hj K] at h13'
    have hSG := hG.1 (iso_ne_of_ne e.symm hi hj hij) (iso_ne_of_ne e.symm hi hl hil)
      (iso_ne_of_ne e.symm hj hl hjl)
      (e.symm.toEquiv ⟨i, hi⟩).2 (e.symm.toEquiv ⟨j, hj⟩).2 (e.symm.toEquiv ⟨l, hl⟩).2
      (e.symm.image_subset_ground K)
      (fun h ↦ hiK ((iso_mem_image_equiv_iff e.symm hi hK).mp h))
      (fun h ↦ hjK ((iso_mem_image_equiv_iff e.symm hj hK).mp h))
      (fun h ↦ hlK ((iso_mem_image_equiv_iff e.symm hl hK).mp h)) h12' h13'
    refine ⟨(matroidCI_indep_iff_of_iso e i l K).mpr ⟨hi, hl, hK, hSG.1⟩,
      (matroidCI_indep_iff_of_iso e i j (insert l K)).mpr ⟨hi, hj, insert_subset hl hK, ?_⟩⟩
    rw [iso_image_insert e.symm hl K]
    exact hSG.2
  · intro i j k L hij hik hjk hi hj hk hL hiL hjL hkL h12 h13
    obtain ⟨_, _, _, h12'⟩ := (matroidCI_indep_iff_of_iso e i j (insert k L)).mp h12
    obtain ⟨_, _, _, h13'⟩ := (matroidCI_indep_iff_of_iso e i k (insert j L)).mp h13
    rw [iso_image_insert e.symm hk L] at h12'
    rw [iso_image_insert e.symm hj L] at h13'
    have hInt := hG.2.1 (iso_ne_of_ne e.symm hi hj hij) (iso_ne_of_ne e.symm hi hk hik)
      (iso_ne_of_ne e.symm hj hk hjk)
      (e.symm.toEquiv ⟨i, hi⟩).2 (e.symm.toEquiv ⟨j, hj⟩).2 (e.symm.toEquiv ⟨k, hk⟩).2
      (e.symm.image_subset_ground L)
      (fun h ↦ hiL ((iso_mem_image_equiv_iff e.symm hi hL).mp h))
      (fun h ↦ hjL ((iso_mem_image_equiv_iff e.symm hj hL).mp h))
      (fun h ↦ hkL ((iso_mem_image_equiv_iff e.symm hk hL).mp h)) h12' h13'
    exact ⟨(matroidCI_indep_iff_of_iso e i j L).mpr ⟨hi, hj, hL, hInt.1⟩,
      (matroidCI_indep_iff_of_iso e i k L).mpr ⟨hi, hk, hL, hInt.2⟩⟩
  · intro i j k L hij hik hjk hi hj hk hL hiL hjL hkL h12 h13
    obtain ⟨_, _, _, h12'⟩ := (matroidCI_indep_iff_of_iso e i j L).mp h12
    obtain ⟨_, _, _, h13'⟩ := (matroidCI_indep_iff_of_iso e i k L).mp h13
    have hComp := hG.2.2.1 (iso_ne_of_ne e.symm hi hj hij) (iso_ne_of_ne e.symm hi hk hik)
      (iso_ne_of_ne e.symm hj hk hjk)
      (e.symm.toEquiv ⟨i, hi⟩).2 (e.symm.toEquiv ⟨j, hj⟩).2 (e.symm.toEquiv ⟨k, hk⟩).2
      (e.symm.image_subset_ground L)
      (fun h ↦ hiL ((iso_mem_image_equiv_iff e.symm hi hL).mp h))
      (fun h ↦ hjL ((iso_mem_image_equiv_iff e.symm hj hL).mp h))
      (fun h ↦ hkL ((iso_mem_image_equiv_iff e.symm hk hL).mp h)) h12' h13'
    refine ⟨(matroidCI_indep_iff_of_iso e i j (insert k L)).mpr ⟨hi, hj, insert_subset hk hL, ?_⟩,
      (matroidCI_indep_iff_of_iso e i k (insert j L)).mpr ⟨hi, hk, insert_subset hj hL, ?_⟩⟩
    · rw [iso_image_insert e.symm hk L]; exact hComp.1
    · rw [iso_image_insert e.symm hj L]; exact hComp.2
  · intro i j k L hij hik hjk hi hj hk hL hiL hjL hkL h1 h2
    obtain ⟨_, _, _, h1'⟩ := (matroidCI_indep_iff_of_iso e i j L).mp h1
    obtain ⟨_, _, _, h2'⟩ := (matroidCI_indep_iff_of_iso e i j (insert k L)).mp h2
    rw [iso_image_insert e.symm hk L] at h2'
    rcases hG.2.2.2 (iso_ne_of_ne e.symm hi hj hij) (iso_ne_of_ne e.symm hi hk hik)
      (iso_ne_of_ne e.symm hj hk hjk)
      (e.symm.toEquiv ⟨i, hi⟩).2 (e.symm.toEquiv ⟨j, hj⟩).2 (e.symm.toEquiv ⟨k, hk⟩).2
      (e.symm.image_subset_ground L)
      (fun h ↦ hiL ((iso_mem_image_equiv_iff e.symm hi hL).mp h))
      (fun h ↦ hjL ((iso_mem_image_equiv_iff e.symm hj hL).mp h))
      (fun h ↦ hkL ((iso_mem_image_equiv_iff e.symm hk hL).mp h)) h1' h2' with hik' | hjk'
    · exact Or.inl ((matroidCI_indep_iff_of_iso e i k L).mpr ⟨hi, hk, hL, hik'⟩)
    · exact Or.inr ((matroidCI_indep_iff_of_iso e j k L).mpr ⟨hj, hk, hL, hjk'⟩)

/-- Isomorphic matroids have simultaneously gaussoid or non-gaussoid CI-structures. -/
theorem isGaussoid_matroidCI_iff_of_isIso {β γ : Type*} {M : Matroid β} {N : Matroid γ}
    (hIso : M.IsIso N) : (matroidCI M).IsGaussoid ↔ (matroidCI N).IsGaussoid :=
  ⟨isGaussoid_matroidCI_of_isIso hIso, isGaussoid_matroidCI_of_isIso hIso.symm⟩

/-- Every matroid `M` is isomorphic to its image `M.mapEmbedding f` along an embedding `f : β ↪ γ`.
-/
theorem isIso_mapEmbedding {β γ : Type*} (M : Matroid β) (f : β ↪ γ) :
    M.IsIso (M.mapEmbedding f) := by
  have hmem : ∀ x : M.E, f x.1 ∈ (M.mapEmbedding f).E := fun x ↦ by
    rw [Matroid.mapEmbedding_ground_eq]
    exact mem_image_of_mem f x.2
  have hex : ∀ z ∈ (M.mapEmbedding f).E, ∃ x ∈ M.E, f x = z := fun z hz ↦ by
    rwa [Matroid.mapEmbedding_ground_eq] at hz
  let g : M.E ≃ (M.mapEmbedding f).E :=
    { toFun := fun x ↦ ⟨f x.1, hmem x⟩
      invFun := fun y ↦ ⟨(hex y.1 y.2).choose, (hex y.1 y.2).choose_spec.1⟩
      left_inv := fun x ↦ Subtype.ext (f.injective (hex (f x.1) (hmem x)).choose_spec.2)
      right_inv := fun y ↦ Subtype.ext (hex y.1 y.2).choose_spec.2 }
  refine ⟨Matroid.Iso.ofForallIndep g fun I ↦ ?_⟩
  rw [Matroid.mapEmbedding_indep_iff]
  have himg : Subtype.val '' (g '' I) = f '' (Subtype.val '' I) := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
      exact ⟨x.1, ⟨x, hxI, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
      exact ⟨g x, ⟨x, hxI, rfl⟩, rfl⟩
  rw [himg, f.injective.preimage_image]
  exact ⟨fun hI ↦ ⟨hI, image_subset_range f _⟩, fun h ↦ h.1⟩

/-- Mapping a matroid along an embedding `f : β ↪ γ` preserves `IsGaussoid` of its CI-structure. -/
theorem isGaussoid_matroidCI_mapEmbedding {β γ : Type*} {M : Matroid β} (f : β ↪ γ)
    (hG : (matroidCI M).IsGaussoid) : (matroidCI (M.mapEmbedding f)).IsGaussoid :=
  isGaussoid_matroidCI_of_isIso (isIso_mapEmbedding M f) hG

end MatroidIso

end Papers.arxiv_2303_06668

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

public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Probability.GraphicalModel.Graphoid
public import Mathlib.Data.Sym.Sym2

/-!
# Conditional Independence Structures, Axioms `(SG)` and `(MCI)`, and Matroid Operations

This module defines elementary conditional independence (CI) statements `(ij|K)` in Matúš
notation using `Sym2 α` and `Set α`, conditional independence structures `𝒢 ⊆ 𝒜_E`, the
semigraphoid axiom `(SG)`, the matroid conditional independence axiom `(MCI)`, the embedding
`matroidCI M` (`[[M]]`) of a matroid into CI-structures, and deletion, contraction, duality,
direct sum, and minor operations together with their compatibility with matroid operations.

## Main declarations

- `Papers.«arxiv-2303.06668».CIStatement`, `Papers.«arxiv-2303.06668».CIStatement.mkStmt`,
  `Papers.«arxiv-2303.06668».ciStatements`, `Papers.«arxiv-2303.06668».CIStructure`,
  `Papers.«arxiv-2303.06668».CIStructure.Indep`, `Papers.«arxiv-2303.06668».CIStructure.Dep`:
  elementary CI-statements `(ij|K)`, the ambient set `𝒜_E`, and CI-structures on a ground set `E`.
- `Papers.«arxiv-2303.06668».CIStructure.IsSemiGraphoid`,
  `Papers.«arxiv-2303.06668».CIStructure.toBlockRel`,
  `Papers.«arxiv-2303.06668».CIStructure.isSemiGraphoid_of_toBlockRel`,
  `Papers.«arxiv-2303.06668».CIStructure.SatisfiesMCI`,
  `Papers.«arxiv-2303.06668».CIStructure.IsMatroidCI`:
  axioms `(SG)` and `(MCI)` and the bridge from `ProbabilityTheory.IsSemiGraphoid`.
- `Papers.«arxiv-2303.06668».matroidCI`,
  `Papers.«arxiv-2303.06668».matroidCI_dep_iff_rk`,
  `Papers.«arxiv-2303.06668».matroidCI_isMatroidCI`:
  the CI-structure `[[M]]` associated to a matroid `M` and verification of `(SG)` and `(MCI)`.
- `Papers.«arxiv-2303.06668».CIStructure.delete`,
  `Papers.«arxiv-2303.06668».CIStructure.contract`,
  `Papers.«arxiv-2303.06668».CIStructure.dual`,
  `Papers.«arxiv-2303.06668».CIStructure.disjointSum`,
  `Papers.«arxiv-2303.06668».CIStructure.IsMinor`,
  `Papers.«arxiv-2303.06668».matroidCI_delete`,
  `Papers.«arxiv-2303.06668».matroidCI_contract`,
  `Papers.«arxiv-2303.06668».matroidCI_dual`,
  `Papers.«arxiv-2303.06668».matroidCI_disjointSum`,
  `Papers.«arxiv-2303.06668».CIStructure.IsMatroidCI.isMinor`:
  CI-structure operations, compatibility with matroid deletion, contraction, duality, and disjoint
  sum, and minor-closedness of matroid CI-structures.

## Source correspondence

In `matroidci.tex`:

- Section 1 (lines 38–46): `CIStatement`, `ciStatements`, `CIStructure`, `CIStructure.Indep`,
  `CIStructure.Dep`, `CIStructure.IsSemiGraphoid`.
- Section 2 (lines 77–80, 96–112, 157–159): `matroidCI`, `CIStructure.SatisfiesMCI`,
  `CIStructure.IsMatroidCI`, `matroidCI_dep_iff_rk`, `matroidCI_isMatroidCI`.
- Section 2 (lines 197–208): `CIStructure.delete`, `CIStructure.contract`, `CIStructure.dual`,
  `CIStructure.disjointSum`, `CIStructure.IsMinor`, `matroidCI_delete`, `matroidCI_contract`,
  `matroidCI_dual`, `matroidCI_disjointSum`, `CIStructure.IsMatroidCI.isMinor`.
-/

@[expose] public section

open Set Matroid

namespace Papers.arxiv_2303_06668

/-! ### 1. Elementary CI-Statements and CI-Structures -/

section Basic

variable {α : Type*}

/-- An elementary conditional independence statement `(ij|K)` in Matúš notation, consisting of an
unordered pair `pair = s(i, j) : Sym2 α` and a conditioning set `cond = K : Set α`. -/
@[ext]
structure CIStatement (α : Type*) where
  /-- The unordered pair `{i, j}` of elements in `(ij|K)`. -/
  pair : Sym2 α
  /-- The conditioning set `K` in `(ij|K)`. -/
  cond : Set α

/-- Constructs the elementary CI-statement `(ij|K)` from `i`, `j`, and `K`. -/
def CIStatement.mkStmt (i j : α) (K : Set α) : CIStatement α :=
  ⟨s(i, j), K⟩

/-- Definitional equality for `CIStatement.mkStmt`. -/
lemma CIStatement.mkStmt_def (i j : α) (K : Set α) :
    CIStatement.mkStmt i j K = ⟨s(i, j), K⟩ := rfl

@[simp]
lemma CIStatement.mkStmt_pair (i j : α) (K : Set α) :
    (CIStatement.mkStmt i j K).pair = s(i, j) := rfl

@[simp]
lemma CIStatement.mkStmt_cond (i j : α) (K : Set α) :
    (CIStatement.mkStmt i j K).cond = K := rfl

/-- Exchangeability of `i` and `j` in the Matúš notation `(ij|K)`. -/
lemma CIStatement.mkStmt_comm (i j : α) (K : Set α) :
    CIStatement.mkStmt i j K = CIStatement.mkStmt j i K := by
  simp [CIStatement.mkStmt, Sym2.eq_swap]

/-- The ambient set `𝒜_E := {(ij|K) : K ⊆ E, i ≠ j ∈ E \ K}` of elementary CI-statements on
ground set `E`. -/
def ciStatements (E : Set α) : Set (CIStatement α) :=
  {s | ∃ i j : α, i ≠ j ∧ i ∈ E \ s.cond ∧ j ∈ E \ s.cond ∧ s.cond ⊆ E ∧ s.pair = s(i, j)}

/-- Unfolded definition of `ciStatements`. -/
lemma ciStatements_def (E : Set α) :
    ciStatements E =
      {s | ∃ i j : α, i ≠ j ∧ i ∈ E \ s.cond ∧ j ∈ E \ s.cond ∧ s.cond ⊆ E ∧ s.pair = s(i, j)} :=
  rfl

/-- Membership characterization for `CIStatement.mkStmt i j K ∈ ciStatements E`. -/
@[simp]
lemma mem_ciStatements_mkStmt_iff {E : Set α} {i j : α} {K : Set α} :
    CIStatement.mkStmt i j K ∈ ciStatements E ↔
      i ≠ j ∧ i ∈ E ∧ j ∈ E ∧ K ⊆ E ∧ i ∉ K ∧ j ∉ K := by
  simp only [ciStatements, mem_ofPred_eq, CIStatement.mkStmt_cond, CIStatement.mkStmt_pair,
    mem_sdiff]
  constructor
  · rintro ⟨a, b, hab, ⟨haE, haK⟩, ⟨hbE, hbK⟩, hKE, hpair⟩
    rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hab, haE, hbE, hKE, haK, hbK⟩
    · exact ⟨hab.symm, hbE, haE, hKE, hbK, haK⟩
  · rintro ⟨hij, hiE, hjE, hKE, hiK, hjK⟩
    exact ⟨i, j, hij, ⟨hiE, hiK⟩, ⟨hjE, hjK⟩, hKE, rfl⟩

/-- Every statement in `ciStatements E` has `s.cond ⊆ E`. -/
lemma cond_subset_of_mem_ciStatements {E : Set α} {s : CIStatement α}
    (hs : s ∈ ciStatements E) : s.cond ⊆ E := by
  rcases hs with ⟨_, _, _, _, _, hKE, _⟩
  exact hKE

/-- Monotonicity of `ciStatements` with respect to ground-set inclusion. -/
lemma ciStatements_mono {E F : Set α} (hEF : E ⊆ F) : ciStatements E ⊆ ciStatements F := by
  rintro s ⟨i, j, hij, hi, hj, hKE, hpair⟩
  exact ⟨i, j, hij, ⟨hEF hi.1, hi.2⟩, ⟨hEF hj.1, hj.2⟩, hKE.trans hEF, hpair⟩

/-- A conditional independence structure (CI-structure) `𝒢 ⊆ 𝒜_E` on a ground set `E`. -/
@[ext]
structure CIStructure (α : Type*) where
  /-- The ground set `E`. -/
  ground : Set α
  /-- The subset `𝒢 ⊆ 𝒜_E` of conditional independence statements. -/
  carrier : Set (CIStatement α)
  /-- Every statement in `carrier` belongs to `ciStatements ground`. -/
  subset_ciStatements : carrier ⊆ ciStatements ground

/-- Conditional independence `i ⊥⊥ j | K` in `𝒢`, meaning `(ij|K) ∈ 𝒢`. -/
def CIStructure.Indep (𝒢 : CIStructure α) (i j : α) (K : Set α) : Prop :=
  CIStatement.mkStmt i j K ∈ 𝒢.carrier

/-- Unfolded definition of `CIStructure.Indep`. -/
lemma CIStructure.indep_def (𝒢 : CIStructure α) (i j : α) (K : Set α) :
    𝒢.Indep i j K = (CIStatement.mkStmt i j K ∈ 𝒢.carrier) := rfl

/-- Every `𝒢.Indep i j K` implies `CIStatement.mkStmt i j K ∈ ciStatements 𝒢.ground`. -/
lemma CIStructure.Indep.mem_ciStatements {𝒢 : CIStructure α} {i j : α} {K : Set α}
    (h : 𝒢.Indep i j K) : CIStatement.mkStmt i j K ∈ ciStatements 𝒢.ground :=
  𝒢.subset_ciStatements h

/-- Symmetry `i ⊥⊥ j | K ↔ j ⊥⊥ i | K` of elementary conditional independence. -/
lemma CIStructure.indep_comm (𝒢 : CIStructure α) (i j : α) (K : Set α) :
    𝒢.Indep i j K ↔ 𝒢.Indep j i K := by
  simp [CIStructure.Indep, CIStatement.mkStmt_comm]

/-- Conditional dependence `i ⊥⊥/ j | K` in `𝒢`, meaning `(ij|K) ∈ 𝒜_E \ 𝒢`. -/
def CIStructure.Dep (𝒢 : CIStructure α) (i j : α) (K : Set α) : Prop :=
  CIStatement.mkStmt i j K ∈ ciStatements 𝒢.ground \ 𝒢.carrier

/-- Unfolded definition of `CIStructure.Dep`. -/
lemma CIStructure.dep_def (𝒢 : CIStructure α) (i j : α) (K : Set α) :
    𝒢.Dep i j K = (CIStatement.mkStmt i j K ∈ ciStatements 𝒢.ground \ 𝒢.carrier) := rfl

@[simp]
lemma CIStructure.dep_iff (𝒢 : CIStructure α) {i j : α} {K : Set α} :
    𝒢.Dep i j K ↔ CIStatement.mkStmt i j K ∈ ciStatements 𝒢.ground ∧ ¬ 𝒢.Indep i j K :=
  Iff.rfl

/-- Symmetry `i ⊥⊥/ j | K ↔ j ⊥⊥/ i | K` of elementary conditional dependence. -/
lemma CIStructure.dep_comm (𝒢 : CIStructure α) (i j : α) (K : Set α) :
    𝒢.Dep i j K ↔ 𝒢.Dep j i K := by
  simp [CIStructure.Dep, CIStatement.mkStmt_comm]

/-- Two CI-structures with the same ground set and the same `Indep` relation are equal. -/
theorem CIStructure.ext_indep {𝒢₁ 𝒢₂ : CIStructure α} (hground : 𝒢₁.ground = 𝒢₂.ground)
    (hindep : ∀ i j K, 𝒢₁.Indep i j K ↔ 𝒢₂.Indep i j K) : 𝒢₁ = 𝒢₂ := by
  ext1
  · exact hground
  · ext s
    constructor
    · intro hs
      obtain ⟨i, j, _, _, _, _, hpair⟩ := 𝒢₁.subset_ciStatements hs
      have hmk : s = CIStatement.mkStmt i j s.cond := by
        cases s
        simp only [CIStatement.mkStmt, CIStatement.mk.injEq] at hpair ⊢
        exact ⟨hpair, trivial⟩
      rw [hmk] at hs ⊢
      exact (hindep i j s.cond).mp hs
    · intro hs
      obtain ⟨i, j, _, _, _, _, hpair⟩ := 𝒢₂.subset_ciStatements hs
      have hmk : s = CIStatement.mkStmt i j s.cond := by
        cases s
        simp only [CIStatement.mkStmt, CIStatement.mk.injEq] at hpair ⊢
        exact ⟨hpair, trivial⟩
      rw [hmk] at hs ⊢
      exact (hindep i j s.cond).mpr hs

end Basic

/-! ### 2. Semigraphoids `(SG)` and Matroid CI-Structures `(MCI)` -/

section Axioms

variable {α : Type*}

/-- The semigraphoid axiom `(SG)` for a CI-structure `𝒢`:
`i ⊥⊥ j | K ∧ i ⊥⊥ l | jK ⇒ i ⊥⊥ l | K ∧ i ⊥⊥ j | lK` for distinct `i, j, l ∈ E \ K` and
`K ⊆ E`. -/
def CIStructure.IsSemiGraphoid (𝒢 : CIStructure α) : Prop :=
  ∀ ⦃i j l : α⦄ ⦃K : Set α⦄,
    i ≠ j → i ≠ l → j ≠ l →
    i ∈ 𝒢.ground → j ∈ 𝒢.ground → l ∈ 𝒢.ground →
    K ⊆ 𝒢.ground → i ∉ K → j ∉ K → l ∉ K →
    𝒢.Indep i j K → 𝒢.Indep i l (insert j K) →
    𝒢.Indep i l K ∧ 𝒢.Indep i j (insert l K)

/-- Unfolded definition of `CIStructure.IsSemiGraphoid`. -/
lemma CIStructure.isSemiGraphoid_def (𝒢 : CIStructure α) :
    𝒢.IsSemiGraphoid =
      (∀ ⦃i j l : α⦄ ⦃K : Set α⦄,
        i ≠ j → i ≠ l → j ≠ l →
        i ∈ 𝒢.ground → j ∈ 𝒢.ground → l ∈ 𝒢.ground →
        K ⊆ 𝒢.ground → i ∉ K → j ∉ K → l ∉ K →
        𝒢.Indep i j K → 𝒢.Indep i l (insert j K) →
        𝒢.Indep i l K ∧ 𝒢.Indep i j (insert l K)) := rfl

/-- The block conditional independence relation on subsets `A, B, C : Set α` induced by a
CI-structure `𝒢`, asserting pairwise disjointness and `𝒢.Indep i j C` for all `i ∈ A, j ∈ B`. -/
def CIStructure.toBlockRel (𝒢 : CIStructure α) (A B C : Set α) : Prop :=
  Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ ∀ i ∈ A, ∀ j ∈ B, 𝒢.Indep i j C

/-- Unfolded definition of `CIStructure.toBlockRel`. -/
lemma CIStructure.toBlockRel_def (𝒢 : CIStructure α) (A B C : Set α) :
    𝒢.toBlockRel A B C =
      (Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ ∀ i ∈ A, ∀ j ∈ B, 𝒢.Indep i j C) := rfl

/-- Bridge from `ProbabilityTheory.IsSemiGraphoid`: whenever the block relation `𝒢.toBlockRel`
is a semigraphoid in the sense of `ProbabilityTheory.IsSemiGraphoid`, `𝒢` satisfies `(SG)`. -/
theorem CIStructure.isSemiGraphoid_of_toBlockRel {𝒢 : CIStructure α}
    (hSG : ProbabilityTheory.IsSemiGraphoid 𝒢.toBlockRel) : 𝒢.IsSemiGraphoid := by
  intro i j l K hij hil hjl hiE hjE hlE hKE hiK hjK hlK hijK hiljK
  have h1 : 𝒢.toBlockRel {i} {j} K := by
    refine ⟨disjoint_singleton.mpr hij, disjoint_singleton_left.mpr hiK,
      disjoint_singleton_left.mpr hjK, ?_⟩
    rintro a rfl b rfl
    exact hijK
  have h2 : 𝒢.toBlockRel {i} {l} ({j} ∪ K) := by
    refine ⟨disjoint_singleton.mpr hil, disjoint_singleton_left.mpr ?_,
      disjoint_singleton_left.mpr ?_, ?_⟩
    · simp [hij, hiK]
    · simp [hjl.symm, hlK]
    · rintro a rfl b rfl
      simpa [singleton_union] using hiljK
  have hcontr := hSG.contraction h1 h2
  have hweak := hSG.weak_union hcontr
  have hdecomp := hSG.decomp (B := {l}) (D := {j}) (union_comm {j} {l} ▸ hcontr)
  refine ⟨hdecomp.2.2.2 i rfl l rfl, ?_⟩
  simpa [union_comm K {l}, singleton_union] using hweak.2.2.2 i rfl j rfl

/-- The matroid conditional independence axiom `(MCI)`:
`i ⊥⊥/ j | K ⇒ i ⊥⊥ l | jKL` for distinct `i, j, l ∈ E \ (K ∪ L)` and disjoint `K, L ⊆ E`. -/
def CIStructure.SatisfiesMCI (𝒢 : CIStructure α) : Prop :=
  ∀ ⦃i j l : α⦄ ⦃K L : Set α⦄,
    i ≠ j → i ≠ l → j ≠ l →
    i ∈ 𝒢.ground → j ∈ 𝒢.ground → l ∈ 𝒢.ground →
    K ⊆ 𝒢.ground → L ⊆ 𝒢.ground → Disjoint K L →
    i ∉ K → j ∉ K → l ∉ K →
    i ∉ L → j ∉ L → l ∉ L →
    𝒢.Dep i j K → 𝒢.Indep i l (insert j (K ∪ L))

/-- Unfolded definition of `CIStructure.SatisfiesMCI`. -/
lemma CIStructure.satisfiesMCI_def (𝒢 : CIStructure α) :
    𝒢.SatisfiesMCI =
      (∀ ⦃i j l : α⦄ ⦃K L : Set α⦄,
        i ≠ j → i ≠ l → j ≠ l →
        i ∈ 𝒢.ground → j ∈ 𝒢.ground → l ∈ 𝒢.ground →
        K ⊆ 𝒢.ground → L ⊆ 𝒢.ground → Disjoint K L →
        i ∉ K → j ∉ K → l ∉ K →
        i ∉ L → j ∉ L → l ∉ L →
        𝒢.Dep i j K → 𝒢.Indep i l (insert j (K ∪ L))) := rfl

/-- Equivalent disjunction form of `(MCI)` (paper line 158):
`i ⊥⊥ j | K ∨ i ⊥⊥ l | jKL` for all disjoint `i, j, l, K, L ⊆ E`. -/
theorem CIStructure.satisfiesMCI_iff_or (𝒢 : CIStructure α) :
    𝒢.SatisfiesMCI ↔
      ∀ ⦃i j l : α⦄ ⦃K L : Set α⦄,
        i ≠ j → i ≠ l → j ≠ l →
        i ∈ 𝒢.ground → j ∈ 𝒢.ground → l ∈ 𝒢.ground →
        K ⊆ 𝒢.ground → L ⊆ 𝒢.ground → Disjoint K L →
        i ∉ K → j ∉ K → l ∉ K →
        i ∉ L → j ∉ L → l ∉ L →
        𝒢.Indep i j K ∨ 𝒢.Indep i l (insert j (K ∪ L)) := by
  refine ⟨fun h i j l K L hij hil hjl hiE hjE hlE hKE hLE hKL hiK hjK hlK hiL hjL hlL ↦ ?_,
    fun h i j l K L hij hil hjl hiE hjE hlE hKE hLE hKL hiK hjK hlK hiL hjL hlL hdep ↦ ?_⟩
  · by_cases hind : 𝒢.Indep i j K
    · exact Or.inl hind
    · refine Or.inr (h hij hil hjl hiE hjE hlE hKE hLE hKL hiK hjK hlK hiL hjL hlL ?_)
      exact ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hij, hiE, hjE, hKE, hiK, hjK⟩, hind⟩
  · exact (h hij hil hjl hiE hjE hlE hKE hLE hKL hiK hjK hlK hiL hjL hlL).resolve_left hdep.2

/-- A CI-structure satisfies the matroid CI axioms if it satisfies both `(SG)` and `(MCI)`. -/
def CIStructure.IsMatroidCI (𝒢 : CIStructure α) : Prop :=
  𝒢.IsSemiGraphoid ∧ 𝒢.SatisfiesMCI

/-- Unfolded definition of `CIStructure.IsMatroidCI`. -/
lemma CIStructure.isMatroidCI_def (𝒢 : CIStructure α) :
    𝒢.IsMatroidCI = (𝒢.IsSemiGraphoid ∧ 𝒢.SatisfiesMCI) := rfl

end Axioms

/-! ### 3. The CI-Structure `[[M]]` of a Matroid -/

section MatroidEmbedding

variable {α : Type*}

/-- The conditional independence structure `[[M]]` associated to a matroid `M : Matroid α`,
defined as `{(ij|K) ∈ 𝒜_{M.E} : r(iK) + r(jK) = r(ijK) + r(K)}`. -/
noncomputable def matroidCI (M : Matroid α) : CIStructure α where
  ground := M.E
  carrier := {s ∈ ciStatements M.E |
    ∀ i j : α, s.pair = s(i, j) →
      M.rk (insert i s.cond) + M.rk (insert j s.cond) =
        M.rk (insert i (insert j s.cond)) + M.rk s.cond}
  subset_ciStatements _ hs := hs.1

/-- Ground set of `matroidCI M`. -/
@[simp]
lemma matroidCI_ground (M : Matroid α) : (matroidCI M).ground = M.E := rfl

/-- Characterization of conditional independence `i ⊥⊥ j | K` in `matroidCI M`. -/
@[simp]
lemma matroidCI_indep_iff (M : Matroid α) (i j : α) (K : Set α) :
    (matroidCI M).Indep i j K ↔
      CIStatement.mkStmt i j K ∈ ciStatements M.E ∧
        M.rk (insert i K) + M.rk (insert j K) = M.rk (insert i (insert j K)) + M.rk K := by
  simp only [CIStructure.Indep, matroidCI, mem_ofPred_eq, CIStatement.mkStmt_pair,
    CIStatement.mkStmt_cond]
  refine ⟨fun ⟨hs, h⟩ ↦ ⟨hs, h i j rfl⟩, fun ⟨hs, h⟩ ↦ ⟨hs, fun a b hp ↦ ?_⟩⟩
  rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · rw [add_comm (M.rk (insert j K)), insert_comm j i K]
    exact h

/-- Rank-equality characterization of conditional dependence `(ij|K) ∉ [[M]]` (paper lines
108–110): `i ⊥⊥/ j | K` iff `r(iK) = r(jK) = r(ijK) = r(K) + 1`. -/
theorem matroidCI_dep_iff_rk (M : Matroid α) [RankFinite M] (i j : α) (K : Set α) :
    (matroidCI M).Dep i j K ↔
      CIStatement.mkStmt i j K ∈ ciStatements M.E ∧
        M.rk (insert i K) = M.rk K + 1 ∧
        M.rk (insert j K) = M.rk K + 1 ∧
        M.rk (insert i (insert j K)) = M.rk K + 1 := by
  rw [CIStructure.dep_iff, matroidCI_ground, matroidCI_indep_iff]
  constructor
  · rintro ⟨hs, hnot⟩
    refine ⟨hs, ?_⟩
    have hne : M.rk (insert i K) + M.rk (insert j K) ≠
        M.rk (insert i (insert j K)) + M.rk K := fun heq ↦ hnot ⟨hs, heq⟩
    have hi_lo : M.rk K ≤ M.rk (insert i K) := M.rk_mono (subset_insert i K)
    have hi_hi : M.rk (insert i K) ≤ M.rk K + 1 := rk_insert_le (M.isRkFinite_set K) i
    have hj_lo : M.rk K ≤ M.rk (insert j K) := M.rk_mono (subset_insert j K)
    have hj_hi : M.rk (insert j K) ≤ M.rk K + 1 := rk_insert_le (M.isRkFinite_set K) j
    have hij_lo₁ : M.rk (insert i K) ≤ M.rk (insert i (insert j K)) :=
      M.rk_mono (insert_subset_insert (subset_insert j K))
    have hij_lo₂ : M.rk (insert j K) ≤ M.rk (insert i (insert j K)) :=
      M.rk_mono (subset_insert i (insert j K))
    have hij_hi : M.rk (insert i (insert j K)) ≤ M.rk (insert j K) + 1 :=
      rk_insert_le (M.isRkFinite_set (insert j K)) i
    have hsub := M.rk_submod (insert i K) (insert j K)
    have hinter : K ⊆ insert i K ∩ insert j K :=
      subset_inter (subset_insert i K) (subset_insert j K)
    have hunion : insert i K ∪ insert j K = insert i (insert j K) := by
      ext x; simp only [mem_union, mem_insert_iff]; tauto
    rw [hunion] at hsub
    have hK_le : M.rk K ≤ M.rk (insert i K ∩ insert j K) := M.rk_mono hinter
    omega
  · rintro ⟨hs, hi, hj, hij⟩
    exact ⟨hs, fun ⟨_, heq⟩ ↦ by omega⟩

/-- Every matroid CI-structure `[[M]]` satisfies the semigraphoid axiom `(SG)`. -/
theorem isSemiGraphoid_matroidCI (M : Matroid α) [RankFinite M] :
    (matroidCI M).IsSemiGraphoid := by
  intro i j l K hij hil hjl hiE hjE hlE hKE hiK hjK hlK hijK hiljK
  simp only [matroidCI_indep_iff] at hijK hiljK ⊢
  rcases hijK with ⟨_, h1⟩
  rcases hiljK with ⟨_, h2⟩
  have hsub₁ := M.rk_submod (insert i (insert l K)) (insert l (insert j K))
  have hinter₁ : insert l K ⊆ insert i (insert l K) ∩ insert l (insert j K) :=
    subset_inter (subset_insert i _) (insert_subset_insert (subset_insert j K))
  have hunion₁ :
      insert i (insert l K) ∪ insert l (insert j K) = insert i (insert l (insert j K)) := by
    ext x; simp only [mem_union, mem_insert_iff]; tauto
  rw [hunion₁] at hsub₁
  have hmono₁ : M.rk (insert l K) ≤ M.rk (insert i (insert l K) ∩ insert l (insert j K)) :=
    M.rk_mono hinter₁
  have hsub₂ := M.rk_submod (insert i K) (insert l K)
  have hinter₂ : K ⊆ insert i K ∩ insert l K :=
    subset_inter (subset_insert i K) (subset_insert l K)
  have hunion₂ : insert i K ∪ insert l K = insert i (insert l K) := by
    ext x; simp only [mem_union, mem_insert_iff]; tauto
  rw [hunion₂] at hsub₂
  have hmono₂ : M.rk K ≤ M.rk (insert i K ∩ insert l K) := M.rk_mono hinter₂
  have hsub₃ := M.rk_submod (insert l K) (insert j K)
  have hinter₃ : K ⊆ insert l K ∩ insert j K :=
    subset_inter (subset_insert l K) (subset_insert j K)
  have hunion₃ : insert l K ∪ insert j K = insert l (insert j K) := by
    ext x; simp only [mem_union, mem_insert_iff]; tauto
  rw [hunion₃] at hsub₃
  have hmono₃ : M.rk K ≤ M.rk (insert l K ∩ insert j K) := M.rk_mono hinter₃
  have hm_ij_ilj : M.rk (insert i (insert j K)) ≤ M.rk (insert i (insert l (insert j K))) :=
    M.rk_mono (insert_subset_insert (subset_insert l _))
  have hm_j_ij : M.rk (insert j K) ≤ M.rk (insert i (insert j K)) :=
    M.rk_mono (subset_insert i _)
  have hm_K_j : M.rk K ≤ M.rk (insert j K) := M.rk_mono (subset_insert j K)
  have hm_l_lj : M.rk (insert l K) ≤ M.rk (insert l (insert j K)) :=
    M.rk_mono (insert_subset_insert (subset_insert j K))
  refine ⟨⟨mem_ciStatements_mkStmt_iff.mpr ⟨hil, hiE, hlE, hKE, hiK, hlK⟩, by omega⟩,
    ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hij, hiE, hjE, insert_subset hlE hKE,
      by simp [hil, hiK], by simp [hjl, hjK]⟩, ?_⟩⟩
  rw [insert_comm j l K]
  omega

/-- Every matroid CI-structure `[[M]]` satisfies `(MCI)`. -/
theorem satisfiesMCI_matroidCI (M : Matroid α) [RankFinite M] :
    (matroidCI M).SatisfiesMCI := by
  intro i j l K L hij hil hjl hiE hjE hlE hKE hLE hKL hiK hjK hlK hiL hjL hlL hdep
  rw [matroidCI_dep_iff_rk] at hdep
  rcases hdep with ⟨_, hiK_eq, hjK_eq, hijK_eq⟩
  rw [matroidCI_indep_iff]
  refine ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hil, hiE, hlE, insert_subset hjE (union_subset hKE hLE),
    by simp [hij, hiK, hiL], by simp [hjl.symm, hlK, hlL]⟩, ?_⟩
  let A := insert i (insert j K)
  let B := insert j (K ∪ L)
  have hsub := M.rk_submod A B
  have hinter : insert j K ⊆ A ∩ B := by
    intro x hx
    simp only [A, B, mem_inter_iff, mem_insert_iff, mem_union] at hx ⊢
    rcases hx with rfl | hxK
    · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
    · exact ⟨Or.inr (Or.inr hxK), Or.inr (Or.inl hxK)⟩
  have hunion : A ∪ B = insert i (insert j (K ∪ L)) := by
    ext x; simp only [A, B, mem_union, mem_insert_iff]; tauto
  rw [hunion] at hsub
  have hmono_inter : M.rk (insert j K) ≤ M.rk (A ∩ B) := M.rk_mono hinter
  have hmono_union : M.rk (insert j (K ∪ L)) ≤ M.rk (insert i (insert j (K ∪ L))) :=
    M.rk_mono (subset_insert i (insert j (K ∪ L)))
  have hA_eq : M.rk A = M.rk K + 1 := hijK_eq
  have hB_eq : M.rk B = M.rk (insert j (K ∪ L)) := rfl
  have h_eq : M.rk (insert i (insert j (K ∪ L))) = M.rk (insert j (K ∪ L)) := by omega
  have h_ins_l : M.rk (insert i (insert l (insert j (K ∪ L)))) =
      M.rk (insert l (insert j (K ∪ L))) := by
    have hsub' := M.rk_submod (insert i (insert j (K ∪ L))) (insert l (insert j (K ∪ L)))
    have hinter' : insert j (K ∪ L) ⊆
        insert i (insert j (K ∪ L)) ∩ insert l (insert j (K ∪ L)) :=
      subset_inter (subset_insert i _) (subset_insert l _)
    have hunion' : insert i (insert j (K ∪ L)) ∪ insert l (insert j (K ∪ L)) =
        insert i (insert l (insert j (K ∪ L))) := by
      ext x; simp only [mem_union, mem_insert_iff]; tauto
    rw [hunion'] at hsub'
    have hmono' : M.rk (insert j (K ∪ L)) ≤
        M.rk (insert i (insert j (K ∪ L)) ∩ insert l (insert j (K ∪ L))) := M.rk_mono hinter'
    have hmono'' : M.rk (insert l (insert j (K ∪ L))) ≤
        M.rk (insert i (insert l (insert j (K ∪ L)))) :=
      M.rk_mono (subset_insert i _)
    omega
  omega

/-- Every matroid CI-structure `[[M]]` satisfies both `(SG)` and `(MCI)`. -/
theorem matroidCI_isMatroidCI (M : Matroid α) [RankFinite M] :
    (matroidCI M).IsMatroidCI :=
  ⟨isSemiGraphoid_matroidCI M, satisfiesMCI_matroidCI M⟩

end MatroidEmbedding

/-! ### 4. Deletion, Contraction, Duality, Direct Sum, and Minors -/

section Operations

variable {α : Type*}

/-- Deletion `𝒢 \ A := {(ij|K) ∈ 𝒢 : ijK ⊆ E \ A}` of a subset `A` from a CI-structure `𝒢`. -/
def CIStructure.delete (𝒢 : CIStructure α) (A : Set α) : CIStructure α where
  ground := 𝒢.ground \ A
  carrier := 𝒢.carrier ∩ ciStatements (𝒢.ground \ A)
  subset_ciStatements := inter_subset_right

@[simp]
lemma CIStructure.delete_ground (𝒢 : CIStructure α) (A : Set α) :
    (𝒢.delete A).ground = 𝒢.ground \ A := rfl

@[simp]
lemma CIStructure.delete_indep_iff (𝒢 : CIStructure α) (A : Set α) (i j : α) (K : Set α) :
    (𝒢.delete A).Indep i j K ↔
      𝒢.Indep i j K ∧ CIStatement.mkStmt i j K ∈ ciStatements (𝒢.ground \ A) := Iff.rfl

/-- Contraction `𝒢 / A := {(ij|K) ∈ 𝒜_{E \ A} : (ij|K ∪ (A ∩ E)) ∈ 𝒢}` of a subset `A` from a
CI-structure `𝒢`. -/
def CIStructure.contract (𝒢 : CIStructure α) (A : Set α) : CIStructure α where
  ground := 𝒢.ground \ A
  carrier := {s ∈ ciStatements (𝒢.ground \ A) |
    (⟨s.pair, s.cond ∪ (A ∩ 𝒢.ground)⟩ : CIStatement α) ∈ 𝒢.carrier}
  subset_ciStatements _ hs := hs.1

@[simp]
lemma CIStructure.contract_ground (𝒢 : CIStructure α) (A : Set α) :
    (𝒢.contract A).ground = 𝒢.ground \ A := rfl

@[simp]
lemma CIStructure.contract_indep_iff (𝒢 : CIStructure α) (A : Set α) (i j : α) (K : Set α) :
    (𝒢.contract A).Indep i j K ↔
      CIStatement.mkStmt i j K ∈ ciStatements (𝒢.ground \ A) ∧
        𝒢.Indep i j (K ∪ (A ∩ 𝒢.ground)) := Iff.rfl

/-- Dual `𝒢* := {(ij|E \ ijK) : (ij|K) ∈ 𝒢}` of a CI-structure `𝒢`. -/
def CIStructure.dual (𝒢 : CIStructure α) : CIStructure α where
  ground := 𝒢.ground
  carrier := {s ∈ ciStatements 𝒢.ground |
    ∃ i j : α, s.pair = s(i, j) ∧
      CIStatement.mkStmt i j (𝒢.ground \ insert i (insert j s.cond)) ∈ 𝒢.carrier}
  subset_ciStatements _ hs := hs.1

@[simp]
lemma CIStructure.dual_ground (𝒢 : CIStructure α) : 𝒢.dual.ground = 𝒢.ground := rfl

@[simp]
lemma CIStructure.dual_indep_iff (𝒢 : CIStructure α) (i j : α) (K : Set α) :
    𝒢.dual.Indep i j K ↔
      CIStatement.mkStmt i j K ∈ ciStatements 𝒢.ground ∧
        𝒢.Indep i j (𝒢.ground \ insert i (insert j K)) := by
  simp only [CIStructure.Indep, CIStructure.dual, mem_ofPred_eq, CIStatement.mkStmt_pair,
    CIStatement.mkStmt_cond]
  refine ⟨fun ⟨hs, a, b, hp, h⟩ ↦ ⟨hs, ?_⟩, fun ⟨hs, h⟩ ↦ ⟨hs, i, j, rfl, h⟩⟩
  rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · rw [insert_comm j i K, CIStatement.mkStmt_comm] at h
    exact h

/-- Direct sum `𝒢₁ ⊕ 𝒢₂` of two CI-structures on disjoint ground sets `E₁` and `E₂`
(paper lines 203–206). -/
def CIStructure.disjointSum (𝒢₁ 𝒢₂ : CIStructure α) (_hd : Disjoint 𝒢₁.ground 𝒢₂.ground) :
    CIStructure α where
  ground := 𝒢₁.ground ∪ 𝒢₂.ground
  carrier := {s ∈ ciStatements (𝒢₁.ground ∪ 𝒢₂.ground) |
    ∃ i j : α, s.pair = s(i, j) ∧
      ((i ∈ 𝒢₁.ground ∧ j ∈ 𝒢₂.ground) ∨
       (i ∈ 𝒢₂.ground ∧ j ∈ 𝒢₁.ground) ∨
       (i ∈ 𝒢₁.ground ∧ j ∈ 𝒢₁.ground ∧ 𝒢₁.Indep i j (s.cond ∩ 𝒢₁.ground)) ∨
       (i ∈ 𝒢₂.ground ∧ j ∈ 𝒢₂.ground ∧ 𝒢₂.Indep i j (s.cond ∩ 𝒢₂.ground)))}
  subset_ciStatements _ hs := hs.1

@[simp]
lemma CIStructure.disjointSum_ground (𝒢₁ 𝒢₂ : CIStructure α) (hd : Disjoint 𝒢₁.ground 𝒢₂.ground) :
    (𝒢₁.disjointSum 𝒢₂ hd).ground = 𝒢₁.ground ∪ 𝒢₂.ground := rfl

@[simp]
lemma CIStructure.disjointSum_indep_iff (𝒢₁ 𝒢₂ : CIStructure α)
    (hd : Disjoint 𝒢₁.ground 𝒢₂.ground) (i j : α) (K : Set α) :
    (𝒢₁.disjointSum 𝒢₂ hd).Indep i j K ↔
      CIStatement.mkStmt i j K ∈ ciStatements (𝒢₁.ground ∪ 𝒢₂.ground) ∧
        ((i ∈ 𝒢₁.ground ∧ j ∈ 𝒢₂.ground) ∨
         (i ∈ 𝒢₂.ground ∧ j ∈ 𝒢₁.ground) ∨
         (i ∈ 𝒢₁.ground ∧ j ∈ 𝒢₁.ground ∧ 𝒢₁.Indep i j (K ∩ 𝒢₁.ground)) ∨
         (i ∈ 𝒢₂.ground ∧ j ∈ 𝒢₂.ground ∧ 𝒢₂.Indep i j (K ∩ 𝒢₂.ground))) := by
  simp only [CIStructure.Indep, CIStructure.disjointSum, mem_ofPred_eq, CIStatement.mkStmt_pair,
    CIStatement.mkStmt_cond]
  refine ⟨fun ⟨hs, a, b, hp, h⟩ ↦ ⟨hs, ?_⟩, fun ⟨hs, h⟩ ↦ ⟨hs, i, j, rfl, h⟩⟩
  rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · rcases h with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl ⟨h1.2, h1.1⟩)
    · exact Or.inl ⟨h2.2, h2.1⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h3.2.1, h3.1, (𝒢₁.indep_comm j i _).mp h3.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h4.2.1, h4.1, (𝒢₂.indep_comm j i _).mp h4.2.2⟩))

/-- `𝒢'` is a minor of `𝒢` if it can be obtained from `𝒢` by a finite sequence of deletions
and contractions (paper line 202). -/
inductive CIStructure.IsMinor : CIStructure α → CIStructure α → Prop
  | refl (𝒢 : CIStructure α) : CIStructure.IsMinor 𝒢 𝒢
  | delete {𝒢₁ 𝒢₂ : CIStructure α} (h : CIStructure.IsMinor 𝒢₁ 𝒢₂) (A : Set α) :
      CIStructure.IsMinor (𝒢₁.delete A) 𝒢₂
  | contract {𝒢₁ 𝒢₂ : CIStructure α} (h : CIStructure.IsMinor 𝒢₁ 𝒢₂) (A : Set α) :
      CIStructure.IsMinor (𝒢₁.contract A) 𝒢₂

/-- Compatibility of `matroidCI` with deletion: `[[M \ A]] = [[M]] \ A` (paper line 208). -/
theorem matroidCI_delete (M : Matroid α) (A : Set α) :
    matroidCI (M ＼ A) = (matroidCI M).delete A := by
  refine CIStructure.ext_indep rfl fun i j K ↦ ?_
  rw [matroidCI_indep_iff, CIStructure.delete_indep_iff, matroidCI_indep_iff, delete_ground]
  simp only [delete_rk_eq, mem_ciStatements_mkStmt_iff]
  refine ⟨fun ⟨⟨hij, hi, hj, hKE, hiK, hjK⟩, hrk⟩ ↦ ?_,
    fun ⟨⟨⟨hij, hiE, hjE, hKE, hiK, hjK⟩, hrk⟩, ⟨_, hi, hj, hKEA, _, _⟩⟩ ↦ ?_⟩
  · have hKA : Disjoint K A := disjoint_right.mpr fun x hxA hxK ↦ (hKE hxK).2 hxA
    have hiA : i ∉ A := hi.2
    have hjA : j ∉ A := hj.2
    have h1 : insert i K \ A = insert i K := sdiff_eq_left.mpr (disjoint_insert_left.mpr ⟨hiA, hKA⟩)
    have h2 : insert j K \ A = insert j K := sdiff_eq_left.mpr (disjoint_insert_left.mpr ⟨hjA, hKA⟩)
    have h3 : insert i (insert j K) \ A = insert i (insert j K) :=
      sdiff_eq_left.mpr (disjoint_insert_left.mpr ⟨hiA, disjoint_insert_left.mpr ⟨hjA, hKA⟩⟩)
    have h4 : K \ A = K := sdiff_eq_left.mpr hKA
    rw [h1, h2, h3, h4] at hrk
    exact ⟨⟨⟨hij, hi.1, hj.1, hKE.trans sdiff_subset, hiK, hjK⟩, hrk⟩,
      ⟨hij, hi, hj, hKE, hiK, hjK⟩⟩
  · have hKA : Disjoint K A := disjoint_right.mpr fun x hxA hxK ↦ (hKEA hxK).2 hxA
    have hiA : i ∉ A := hi.2
    have hjA : j ∉ A := hj.2
    have h1 : insert i K \ A = insert i K := sdiff_eq_left.mpr (disjoint_insert_left.mpr ⟨hiA, hKA⟩)
    have h2 : insert j K \ A = insert j K := sdiff_eq_left.mpr (disjoint_insert_left.mpr ⟨hjA, hKA⟩)
    have h3 : insert i (insert j K) \ A = insert i (insert j K) :=
      sdiff_eq_left.mpr (disjoint_insert_left.mpr ⟨hiA, disjoint_insert_left.mpr ⟨hjA, hKA⟩⟩)
    have h4 : K \ A = K := sdiff_eq_left.mpr hKA
    rw [h1, h2, h3, h4]
    exact ⟨⟨hij, hi, hj, hKEA, hiK, hjK⟩, hrk⟩

/-- Compatibility of `matroidCI` with contraction: `[[M / A]] = [[M]] / A` (paper line 208). -/
theorem matroidCI_contract (M : Matroid α) [RankFinite M] (A : Set α) :
    matroidCI (M ／ A) = (matroidCI M).contract A := by
  refine CIStructure.ext_indep rfl fun i j K ↦ ?_
  rw [matroidCI_indep_iff, CIStructure.contract_indep_iff, matroidCI_indep_iff, contract_ground,
    matroidCI_ground]
  have h1 := M.contract_rk_add_rk_eq A (insert i K)
  have h2 := M.contract_rk_add_rk_eq A (insert j K)
  have h3 := M.contract_rk_add_rk_eq A (insert i (insert j K))
  have h4 := M.contract_rk_add_rk_eq A K
  have hAE : ∀ S : Set α, M.rk (S ∪ A) = M.rk (S ∪ (A ∩ M.E)) := fun S ↦ by
    rw [← M.rk_inter_ground (S ∪ A), ← M.rk_inter_ground (S ∪ (A ∩ M.E))]
    congr 1; ext x; simp only [mem_inter_iff, mem_union]; tauto
  rw [hAE] at h1 h2 h3 h4
  have hu1 : insert i K ∪ (A ∩ M.E) = insert i (K ∪ (A ∩ M.E)) := insert_union
  have hu2 : insert j K ∪ (A ∩ M.E) = insert j (K ∪ (A ∩ M.E)) := insert_union
  have hu3 : insert i (insert j K) ∪ (A ∩ M.E) = insert i (insert j (K ∪ (A ∩ M.E))) := by
    rw [insert_union, insert_union]
  rw [hu1] at h1; rw [hu2] at h2; rw [hu3] at h3
  simp only [mem_ciStatements_mkStmt_iff]
  constructor
  · rintro ⟨⟨hij, hi, hj, hKE, hiK, hjK⟩, hrk⟩
    refine ⟨⟨hij, hi, hj, hKE, hiK, hjK⟩,
      ⟨hij, hi.1, hj.1, union_subset (hKE.trans sdiff_subset) inter_subset_right,
        by simp [hiK, hi.2], by simp [hjK, hj.2]⟩, by omega⟩
  · rintro ⟨⟨hij, hi, hj, hKE, hiK, hjK⟩, _, hrk⟩
    exact ⟨⟨hij, hi, hj, hKE, hiK, hjK⟩, by omega⟩

/-- Compatibility of `matroidCI` with duality: `[[M*]] = [[M]]*` (paper line 208). -/
theorem matroidCI_dual (M : Matroid α) [M.Finite] :
    matroidCI (M✶) = (matroidCI M).dual := by
  refine CIStructure.ext_indep rfl fun i j K ↦ ?_
  rw [matroidCI_indep_iff, CIStructure.dual_indep_iff, matroidCI_indep_iff, dual_ground,
    matroidCI_ground]
  simp only [mem_ciStatements_mkStmt_iff]
  constructor
  · rintro ⟨⟨hij, hiE, hjE, hKE, hiK, hjK⟩, hrk⟩
    have h_iK : insert i K ⊆ M.E := insert_subset hiE hKE
    have h_jK : insert j K ⊆ M.E := insert_subset hjE hKE
    have h_ijK : insert i (insert j K) ⊆ M.E := insert_subset hiE h_jK
    have hd1 := M.dual_rk_add_rank h_iK
    have hd2 := M.dual_rk_add_rank h_jK
    have hd3 := M.dual_rk_add_rank h_ijK
    have hd4 := M.dual_rk_add_rank hKE
    have hc1 : (insert i K).ncard = K.ncard + 1 :=
      ncard_insert_of_notMem hiK (M.set_finite K hKE)
    have hc2 : (insert j K).ncard = K.ncard + 1 :=
      ncard_insert_of_notMem hjK (M.set_finite K hKE)
    have hc3 : (insert i (insert j K)).ncard = K.ncard + 2 := by
      rw [ncard_insert_of_notMem (by simp [hij, hiK])
        ((M.set_finite K hKE).insert j), hc2]
    have hs1 : M.E \ insert i K = insert j (M.E \ insert i (insert j K)) := by
      ext x; simp only [mem_sdiff, mem_insert_iff]
      refine ⟨fun ⟨hxE, hx⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_ne x j with rfl | hxj
        · exact Or.inl rfl
        · exact Or.inr ⟨hxE, by tauto⟩
      · rcases h with rfl | ⟨hxE, hx⟩
        · exact ⟨hjE, by simp [hij.symm, hjK]⟩
        · exact ⟨hxE, by tauto⟩
    have hs2 : M.E \ insert j K = insert i (M.E \ insert i (insert j K)) := by
      ext x; simp only [mem_sdiff, mem_insert_iff]
      refine ⟨fun ⟨hxE, hx⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_ne x i with rfl | hxi
        · exact Or.inl rfl
        · exact Or.inr ⟨hxE, by tauto⟩
      · rcases h with rfl | ⟨hxE, hx⟩
        · exact ⟨hiE, by simp [hij, hiK]⟩
        · exact ⟨hxE, by tauto⟩
    have hs4 : M.E \ K = insert i (insert j (M.E \ insert i (insert j K))) := by
      ext x; simp only [mem_sdiff, mem_insert_iff]
      refine ⟨fun ⟨hxE, hxK⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_ne x i with rfl | hxi
        · exact Or.inl rfl
        · rcases eq_or_ne x j with rfl | hxj
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨hxE, by tauto⟩)
      · rcases h with rfl | rfl | ⟨hxE, hx⟩
        · exact ⟨hiE, hiK⟩
        · exact ⟨hjE, hjK⟩
        · exact ⟨hxE, fun hxK ↦ hx (Or.inr (Or.inr hxK))⟩
    rw [hs1] at hd1; rw [hs2] at hd2; rw [hs4] at hd4
    refine ⟨⟨hij, hiE, hjE, hKE, hiK, hjK⟩,
      ⟨hij, hiE, hjE, sdiff_subset, by simp, by simp⟩, by omega⟩
  · rintro ⟨⟨hij, hiE, hjE, hKE, hiK, hjK⟩, _, hrk⟩
    have h_iK : insert i K ⊆ M.E := insert_subset hiE hKE
    have h_jK : insert j K ⊆ M.E := insert_subset hjE hKE
    have h_ijK : insert i (insert j K) ⊆ M.E := insert_subset hiE h_jK
    have hd1 := M.dual_rk_add_rank h_iK
    have hd2 := M.dual_rk_add_rank h_jK
    have hd3 := M.dual_rk_add_rank h_ijK
    have hd4 := M.dual_rk_add_rank hKE
    have hc1 : (insert i K).ncard = K.ncard + 1 :=
      ncard_insert_of_notMem hiK (M.set_finite K hKE)
    have hc2 : (insert j K).ncard = K.ncard + 1 :=
      ncard_insert_of_notMem hjK (M.set_finite K hKE)
    have hc3 : (insert i (insert j K)).ncard = K.ncard + 2 := by
      rw [ncard_insert_of_notMem (by simp [hij, hiK])
        ((M.set_finite K hKE).insert j), hc2]
    have hs1 : M.E \ insert i K = insert j (M.E \ insert i (insert j K)) := by
      ext x; simp only [mem_sdiff, mem_insert_iff]
      refine ⟨fun ⟨hxE, hx⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_ne x j with rfl | hxj
        · exact Or.inl rfl
        · exact Or.inr ⟨hxE, by tauto⟩
      · rcases h with rfl | ⟨hxE, hx⟩
        · exact ⟨hjE, by simp [hij.symm, hjK]⟩
        · exact ⟨hxE, by tauto⟩
    have hs2 : M.E \ insert j K = insert i (M.E \ insert i (insert j K)) := by
      ext x; simp only [mem_sdiff, mem_insert_iff]
      refine ⟨fun ⟨hxE, hx⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_ne x i with rfl | hxi
        · exact Or.inl rfl
        · exact Or.inr ⟨hxE, by tauto⟩
      · rcases h with rfl | ⟨hxE, hx⟩
        · exact ⟨hiE, by simp [hij, hiK]⟩
        · exact ⟨hxE, by tauto⟩
    have hs4 : M.E \ K = insert i (insert j (M.E \ insert i (insert j K))) := by
      ext x; simp only [mem_sdiff, mem_insert_iff]
      refine ⟨fun ⟨hxE, hxK⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_ne x i with rfl | hxi
        · exact Or.inl rfl
        · rcases eq_or_ne x j with rfl | hxj
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨hxE, by tauto⟩)
      · rcases h with rfl | rfl | ⟨hxE, hx⟩
        · exact ⟨hiE, hiK⟩
        · exact ⟨hjE, hjK⟩
        · exact ⟨hxE, fun hxK ↦ hx (Or.inr (Or.inr hxK))⟩
    rw [hs1] at hd1; rw [hs2] at hd2; rw [hs4] at hd4
    exact ⟨⟨hij, hiE, hjE, hKE, hiK, hjK⟩, by omega⟩

/-- Compatibility of `matroidCI` with direct sum: `[[M₁ ⊕ M₂]] = [[M₁]] ⊕ [[M₂]]`
(paper line 208). -/
theorem matroidCI_disjointSum (M₁ M₂ : Matroid α) [RankFinite M₁] [RankFinite M₂]
    (hd : Disjoint M₁.E M₂.E) :
    matroidCI (M₁.disjointSum M₂ hd) = (matroidCI M₁).disjointSum (matroidCI M₂) hd := by
  have hd' : Disjoint (matroidCI M₁).ground (matroidCI M₂).ground := hd
  change matroidCI (M₁.disjointSum M₂ hd) = (matroidCI M₁).disjointSum (matroidCI M₂) hd'
  refine CIStructure.ext_indep disjointSum_ground_eq fun i j K ↦ ?_
  rw [matroidCI_indep_iff, CIStructure.disjointSum_indep_iff, matroidCI_indep_iff,
    matroidCI_indep_iff, matroidCI_ground, matroidCI_ground, disjointSum_ground_eq]
  have h1 := M₁.disjointSum_rk hd (M₁.isRkFinite_set (insert i K)) (M₂.isRkFinite_set (insert i K))
  have h2 := M₁.disjointSum_rk hd (M₁.isRkFinite_set (insert j K)) (M₂.isRkFinite_set (insert j K))
  have h3 := M₁.disjointSum_rk hd (M₁.isRkFinite_set (insert i (insert j K)))
    (M₂.isRkFinite_set (insert i (insert j K)))
  have h4 := M₁.disjointSum_rk hd (M₁.isRkFinite_set K) (M₂.isRkFinite_set K)
  rw [h1, h2, h3, h4]
  have hrk1 : ∀ S : Set α, M₁.rk S = M₁.rk (S ∩ M₁.E) := fun S ↦ (M₁.rk_inter_ground S).symm
  have hrk2 : ∀ S : Set α, M₂.rk S = M₂.rk (S ∩ M₂.E) := fun S ↦ (M₂.rk_inter_ground S).symm
  simp only [mem_ciStatements_mkStmt_iff]
  have h_ins_mem : ∀ {x : α} {E : Set α} {S : Set α},
      x ∈ E → insert x S ∩ E = insert x (S ∩ E) := by
    intro x E S hx
    ext z; simp only [mem_inter_iff, mem_insert_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr ⟨h, h2⟩),
      fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ hx⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
  have h_ins_notMem : ∀ {x : α} {E : Set α} {S : Set α}, x ∉ E → insert x S ∩ E = S ∩ E := by
    intro x E S hx
    ext z; simp only [mem_inter_iff, mem_insert_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ (hx (h ▸ h2)).elim) (fun h ↦ ⟨h, h2⟩),
      fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
  constructor
  · rintro ⟨⟨hij, hi, hj, hKE, hiK, hjK⟩, hrk⟩
    refine ⟨⟨hij, hi, hj, hKE, hiK, hjK⟩, ?_⟩
    rcases hi with hi1 | hi2 <;> rcases hj with hj1 | hj2
    · right; right; left
      refine ⟨hi1, hj1, ⟨hij, hi1, hj1, inter_subset_right,
        fun h ↦ hiK h.1, fun h ↦ hjK h.1⟩, ?_⟩
      have hi2 : i ∉ M₂.E := disjoint_left.mp hd hi1
      have hj2 : j ∉ M₂.E := disjoint_left.mp hd hj1
      rw [hrk1 (insert i K), hrk1 (insert j K), hrk1 (insert i (insert j K)), hrk1 K,
        hrk2 (insert i K), hrk2 (insert j K), hrk2 (insert i (insert j K)), hrk2 K,
        h_ins_mem hi1, h_ins_mem hj1, h_ins_mem hi1, h_ins_mem hj1,
        h_ins_notMem hi2, h_ins_notMem hj2, h_ins_notMem hi2, h_ins_notMem hj2] at hrk
      omega
    · exact Or.inl ⟨hi1, hj2⟩
    · exact Or.inr (Or.inl ⟨hi2, hj1⟩)
    · right; right; right
      refine ⟨hi2, hj2, ⟨hij, hi2, hj2, inter_subset_right,
        fun h ↦ hiK h.1, fun h ↦ hjK h.1⟩, ?_⟩
      have hi1 : i ∉ M₁.E := disjoint_right.mp hd hi2
      have hj1 : j ∉ M₁.E := disjoint_right.mp hd hj2
      rw [hrk1 (insert i K), hrk1 (insert j K), hrk1 (insert i (insert j K)), hrk1 K,
        hrk2 (insert i K), hrk2 (insert j K), hrk2 (insert i (insert j K)), hrk2 K,
        h_ins_notMem hi1, h_ins_notMem hj1, h_ins_notMem hi1, h_ins_notMem hj1,
        h_ins_mem hi2, h_ins_mem hj2, h_ins_mem hi2, h_ins_mem hj2] at hrk
      omega
  · rintro ⟨⟨hij, hi, hj, hKE, hiK, hjK⟩, hcases⟩
    refine ⟨⟨hij, hi, hj, hKE, hiK, hjK⟩, ?_⟩
    rcases hcases with ⟨hi1, hj2⟩ | ⟨hi2, hj1⟩ | ⟨hi1, hj1, _, hrk⟩ | ⟨hi2, hj2, _, hrk⟩
    · have hi2 : i ∉ M₂.E := disjoint_left.mp hd hi1
      have hj1 : j ∉ M₁.E := disjoint_right.mp hd hj2
      rw [hrk1 (insert i K), hrk1 (insert j K), hrk1 (insert i (insert j K)), hrk1 K,
        hrk2 (insert i K), hrk2 (insert j K), hrk2 (insert i (insert j K)), hrk2 K,
        h_ins_mem hi1, h_ins_notMem hj1, h_ins_mem hi1, h_ins_notMem hj1,
        h_ins_notMem hi2, h_ins_mem hj2, h_ins_notMem hi2, h_ins_mem hj2]
      omega
    · have hi1 : i ∉ M₁.E := disjoint_right.mp hd hi2
      have hj2 : j ∉ M₂.E := disjoint_left.mp hd hj1
      rw [hrk1 (insert i K), hrk1 (insert j K), hrk1 (insert i (insert j K)), hrk1 K,
        hrk2 (insert i K), hrk2 (insert j K), hrk2 (insert i (insert j K)), hrk2 K,
        h_ins_notMem hi1, h_ins_mem hj1, h_ins_notMem hi1, h_ins_mem hj1,
        h_ins_mem hi2, h_ins_notMem hj2, h_ins_mem hi2, h_ins_notMem hj2]
      omega
    · have hi2 : i ∉ M₂.E := disjoint_left.mp hd hi1
      have hj2 : j ∉ M₂.E := disjoint_left.mp hd hj1
      rw [hrk1 (insert i K), hrk1 (insert j K), hrk1 (insert i (insert j K)), hrk1 K,
        hrk2 (insert i K), hrk2 (insert j K), hrk2 (insert i (insert j K)), hrk2 K,
        h_ins_mem hi1, h_ins_mem hj1, h_ins_mem hi1, h_ins_mem hj1,
        h_ins_notMem hi2, h_ins_notMem hj2, h_ins_notMem hi2, h_ins_notMem hj2]
      omega
    · have hi1 : i ∉ M₁.E := disjoint_right.mp hd hi2
      have hj1 : j ∉ M₁.E := disjoint_right.mp hd hj2
      rw [hrk1 (insert i K), hrk1 (insert j K), hrk1 (insert i (insert j K)), hrk1 K,
        hrk2 (insert i K), hrk2 (insert j K), hrk2 (insert i (insert j K)), hrk2 K,
        h_ins_notMem hi1, h_ins_notMem hj1, h_ins_notMem hi1, h_ins_notMem hj1,
        h_ins_mem hi2, h_ins_mem hj2, h_ins_mem hi2, h_ins_mem hj2]
      omega

/-- Deletion preserves `(SG)` and `(MCI)`. -/
theorem CIStructure.IsMatroidCI.delete {𝒢 : CIStructure α} (h : 𝒢.IsMatroidCI) (A : Set α) :
    (𝒢.delete A).IsMatroidCI := by
  refine ⟨fun i j l K hij hil hjl hi hj hl hK hiK hjK hlK h1 h2 ↦ ?_,
    fun i j l K L hij hil hjl hi hj hl hK hL hKL hiK hjK hlK hiL hjL hlL hdep ↦ ?_⟩
  · have hSG := h.1 hij hil hjl hi.1 hj.1 hl.1 (hK.trans sdiff_subset) hiK hjK hlK h1.1 h2.1
    exact ⟨⟨hSG.1, mem_ciStatements_mkStmt_iff.mpr ⟨hil, hi, hl, hK, hiK, hlK⟩⟩,
      ⟨hSG.2, mem_ciStatements_mkStmt_iff.mpr
        ⟨hij, hi, hj, insert_subset hl hK, by simp [hil, hiK], by simp [hjl, hjK]⟩⟩⟩
  · have hdep' : 𝒢.Dep i j K :=
      ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hij, hi.1, hj.1, hK.trans sdiff_subset, hiK, hjK⟩,
        fun hind ↦ hdep.2 ⟨hind, mem_ciStatements_mkStmt_iff.mpr ⟨hij, hi, hj, hK, hiK, hjK⟩⟩⟩
    exact ⟨h.2 hij hil hjl hi.1 hj.1 hl.1 (hK.trans sdiff_subset) (hL.trans sdiff_subset) hKL
      hiK hjK hlK hiL hjL hlL hdep',
      mem_ciStatements_mkStmt_iff.mpr ⟨hil, hi, hl, insert_subset hj (union_subset hK hL),
        by simp [hij, hiK, hiL], by simp [hjl.symm, hlK, hlL]⟩⟩

/-- Contraction preserves `(SG)` and `(MCI)`. -/
theorem CIStructure.IsMatroidCI.contract {𝒢 : CIStructure α} (h : 𝒢.IsMatroidCI) (A : Set α) :
    (𝒢.contract A).IsMatroidCI := by
  refine ⟨fun i j l K hij hil hjl hi hj hl hK hiK hjK hlK h1 h2 ↦ ?_,
    fun i j l K L hij hil hjl hi hj hl hK hL hKL hiK hjK hlK hiL hjL hlL hdep ↦ ?_⟩
  · have h1' : 𝒢.Indep i j (K ∪ (A ∩ 𝒢.ground)) := h1.2
    have h2' : 𝒢.Indep i l (insert j (K ∪ (A ∩ 𝒢.ground))) := by
      have h2_raw := h2.2
      simp only [CIStructure.Indep, CIStatement.mkStmt] at h2_raw ⊢
      simpa [insert_union] using h2_raw
    have hSG := h.1 hij hil hjl hi.1 hj.1 hl.1
      (union_subset (hK.trans sdiff_subset) inter_subset_right)
      (by simp [hiK, hi.2]) (by simp [hjK, hj.2]) (by simp [hlK, hl.2]) h1' h2'
    refine ⟨⟨mem_ciStatements_mkStmt_iff.mpr ⟨hil, hi, hl, hK, hiK, hlK⟩, hSG.1⟩,
      ⟨mem_ciStatements_mkStmt_iff.mpr
        ⟨hij, hi, hj, insert_subset hl hK, by simp [hil, hiK], by simp [hjl, hjK]⟩, ?_⟩⟩
    have hSG2 := hSG.2
    simp only [CIStructure.Indep, CIStatement.mkStmt] at hSG2 ⊢
    simpa [insert_union] using hSG2
  · have hdep' : 𝒢.Dep i j (K ∪ (A ∩ 𝒢.ground)) := by
      refine ⟨mem_ciStatements_mkStmt_iff.mpr
        ⟨hij, hi.1, hj.1, union_subset (hK.trans sdiff_subset) inter_subset_right,
          by simp [hiK, hi.2], by simp [hjK, hj.2]⟩, fun hind ↦ ?_⟩
      exact hdep.2 ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hij, hi, hj, hK, hiK, hjK⟩, hind⟩
    have hMCI := h.2 hij hil hjl hi.1 hj.1 hl.1
      (union_subset (hK.trans sdiff_subset) inter_subset_right) (hL.trans sdiff_subset)
      (disjoint_union_left.mpr ⟨hKL, disjoint_left.mpr fun _ hxAE hxL ↦ (hL hxL).2 hxAE.1⟩)
      (by simp [hiK, hi.2]) (by simp [hjK, hj.2]) (by simp [hlK, hl.2])
      hiL hjL hlL hdep'
    refine ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hil, hi, hl, insert_subset hj (union_subset hK hL),
      by simp [hij, hiK, hiL], by simp [hjl.symm, hlK, hlL]⟩, ?_⟩
    simp only [CIStructure.Indep, CIStatement.mkStmt] at hMCI ⊢
    simpa [insert_union, union_assoc, union_left_comm, union_comm] using hMCI

/-- Any minor of a CI-structure satisfying `(SG)` and `(MCI)` also satisfies `(SG)` and `(MCI)`. -/
theorem CIStructure.IsMatroidCI.isMinor {𝒢' 𝒢 : CIStructure α} (hm : 𝒢'.IsMinor 𝒢)
    (h : 𝒢.IsMatroidCI) : 𝒢'.IsMatroidCI := by
  induction hm with
  | refl => exact h
  | delete _ A ih => exact (ih h).delete A
  | contract _ A ih => exact (ih h).contract A

end Operations

end Papers.arxiv_2303_06668

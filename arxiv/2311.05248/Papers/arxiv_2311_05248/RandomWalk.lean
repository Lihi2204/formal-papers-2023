module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianjin Li, "A General Space of Belief
   Updates for Model Misspecification in Bayesian Networks", arXiv:2311.05248 (v1),
   https://arxiv.org/abs/2311.05248. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05248.RandomWalkMerge

/-!
# Random Walk Step 2(b): Module Splitting and Unified Well-Definedness

This module formalizes Definition 6 Step 2(b) (`\label{randomwalk}`, `main.tex:376-385`) and the
split half (together with the combined statement) of Proposition `\label{decisionwelldefined}`
(`main.tex:399-401, 417-418`) of Tianjin Li, *A General Space of Belief Updates for Model
Misspecification in Bayesian Networks* (`arXiv:2311.05248v1`).

## Main declarations

- `Papers.«arxiv-2311.05248».splitPartition`, `Papers.«arxiv-2311.05248».splitMap`,
  `Papers.«arxiv-2311.05248».splitDigraph`,
  `Papers.«arxiv-2311.05248».isDirectedModuleGraph_splitDigraph`:
  splitting a module `K` into two nonempty disjoint sub-blocks `K₁, K₂` and orienting the
  split module graph `G_M'`.
- `Papers.«arxiv-2311.05248».split_ranks_adjacent_of_both_mem`,
  `Papers.«arxiv-2311.05248».split_ranks_preserved_of_one_mem`:
  adjacency (`r, r+1`) when `θ` lies in both split modules and rank preservation otherwise.
- `Papers.«arxiv-2311.05248».splitParamDecision`,
  `Papers.«arxiv-2311.05248».splitCutWalkPoint`,
  `Papers.«arxiv-2311.05248».decisionwelldefined_split`,
  `Papers.«arxiv-2311.05248».decisionwelldefined`.
- `Papers.«arxiv-2311.05248».step2b_literal_counterexample_zero`,
  `Papers.«arxiv-2311.05248».step2b_literal_counterexample_neighbor`:
  counterexamples for literal Step 2(b)(1)(b) (`main.tex:381`).

## Source correspondence

- `main.tex` (`arXiv:2311.05248v1`):
  - Definition 6 Step 2(b) (`main.tex:376-385`): `splitPartition`, `splitDigraph`,
    `splitParamDecision`
  - Proposition (`\label{decisionwelldefined}`, `main.tex:399-401, 417-418`):
    `decisionwelldefined_split`, `decisionwelldefined`

## Formalization notes

Step 2(b)(1)(b) (`main.tex:381`) instructs setting `M_i ∈ T_θ'`, `M_j ∈ C_θ'`, and choosing
`M_j`'s unique neighbor randomly without requiring `S'(M_i) < S'(M_j)` or selecting `M_j`'s
neighbor from vertices in `T_θ'` with strictly smaller rank under `S'`, and Step 2(b) omits how
`x_θ` (`keepIdx`) shifts across the inserted index. `step2b_literal_counterexample_zero` and
`step2b_literal_counterexample_neighbor` prove both literal edge failures, while
`splitParamDecision` orders the pair `(first, second)` by `S'` and restricts `1(b)` neighbors
to earlier vertices in `T_θ'`.
-/

public section

namespace Papers.arxiv_2311_05248

section SplitIndices

/-- Order-preserving injection `Fin m ↪ Fin (m + 1)` shifting indices `> r` up by `1` to insert a
slot at `r.1 + 1`. -/
def splitShift {m : ℕ} (r : Fin m) (j : Fin m) : Fin (m + 1) :=
  if h : j.1 ≤ r.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩

theorem splitShift_strictMono {m : ℕ} (r : Fin m) : StrictMono (splitShift r) := by
  intro a b hab
  dsimp only [splitShift]
  split_ifs <;> exact Fin.lt_def.mpr (by dsimp only; omega)

theorem splitShift_zero {m : ℕ} [NeZero m] (r : Fin m) : splitShift r 0 = 0 := by
  dsimp only [splitShift]
  simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]
  rfl

theorem splitShift_self {m : ℕ} (r : Fin m) :
    splitShift r r = ⟨r.1, by omega⟩ := by
  dsimp only [splitShift]
  simp only [le_refl, ↓reduceDIte]

theorem splitShift_ne_succ {m : ℕ} (r : Fin m) (j : Fin m) :
    (splitShift r j).1 ≠ r.1 + 1 := by
  dsimp only [splitShift]
  split_ifs <;> dsimp only <;> omega

theorem contractIdx_splitShift {m : ℕ} (r : Fin m) (j : Fin m) :
    contractIdx r.1 (by omega : r.1 + 1 < m + 1) (splitShift r j) = j := by
  by_cases hle : j.1 ≤ r.1
  · have hss : splitShift r j = ⟨j.1, by omega⟩ := by
      dsimp only [splitShift]; rw [dite_eq_left hle]
    rw [hss, contractIdx_def, dite_eq_left (by change j.1 ≤ r.1; exact hle)]
    exact Fin.ext rfl
  · have hss : splitShift r j = ⟨j.1 + 1, by omega⟩ := by
      dsimp only [splitShift]; rw [dite_eq_right hle]
    rw [hss, contractIdx_def, dite_eq_right (by change ¬ j.1 + 1 ≤ r.1; omega)]
    exact Fin.ext (by change j.1 + 1 - 1 = j.1; omega)

theorem splitShift_contractIdx_of_ne {m : ℕ} (r : Fin m) {u : Fin (m + 1)} (hu : u.1 ≠ r.1 + 1) :
    splitShift r (contractIdx r.1 (by omega : r.1 + 1 < m + 1) u) = u := by
  by_cases hle : u.1 ≤ r.1
  · have hc : contractIdx r.1 (by omega : r.1 + 1 < m + 1) u = ⟨u.1, by omega⟩ := by
      rw [contractIdx_def, dite_eq_left hle]
    rw [hc]; dsimp only [splitShift]
    rw [dite_eq_left hle]
  · have hc : contractIdx r.1 (by omega : r.1 + 1 < m + 1) u = ⟨u.1 - 1, by omega⟩ := by
      rw [contractIdx_def, dite_eq_right hle]
    rw [hc]; dsimp only [splitShift]
    rw [dite_eq_right (by omega)]
    exact Fin.ext (by change u.1 - 1 + 1 = u.1; omega)

end SplitIndices

section StepTwoSplit

variable {V : Type*} [DecidableEq V]

/-- **Split partition** (`main.tex:376`): splits block `K : P.parts` into two nonempty disjoint
sub-blocks `K₁` and `K₂` satisfying `K₁ ∪ K₂ = K.1`. -/
def splitPartition {X : Finset V} (P : Finpartition X) (K : P.parts) {K₁ K₂ : Finset V}
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1) :
    Finpartition X :=
  Finpartition.ofExistsUnique (insert K₁ (insert K₂ (P.parts.erase K.1)))
    (fun C hC ↦ by
      rcases Finset.mem_insert.mp hC with rfl | hC
      · exact Finset.Subset.trans (Finset.subset_union_left.trans_eq hunion) (P.le K.2)
      · rcases Finset.mem_insert.mp hC with rfl | hC
        · exact Finset.Subset.trans (Finset.subset_union_right.trans_eq hunion) (P.le K.2)
        · exact P.le (Finset.erase_subset _ _ hC))
    (fun x hx ↦ by
      obtain ⟨C, hCp, hxC⟩ := P.exists_mem hx
      by_cases hCK : C = K.1
      · have hxU : x ∈ K₁ ∪ K₂ := hunion ▸ (hCK ▸ hxC)
        rcases Finset.mem_union.mp hxU with hx1 | hx2
        · refine ⟨K₁, ⟨Finset.mem_insert_self _ _, hx1⟩, fun D ⟨hD, hxD⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp hD with rfl | hD
          · rfl
          · rcases Finset.mem_insert.mp hD with rfl | hD
            · exact absurd hxD (Finset.disjoint_left.mp hdisj hx1)
            · have hDK : D ≠ K.1 := Finset.ne_of_mem_erase hD
              have hxK : x ∈ K.1 := hunion ▸ Finset.mem_union_left K₂ hx1
              exact absurd hxD (Finset.disjoint_left.mp
                (P.disjoint K.2 (Finset.erase_subset _ _ hD) hDK.symm) hxK)
        · refine ⟨K₂, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hx2⟩,
              fun D ⟨hD, hxD⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp hD with rfl | hD
          · exact absurd hxD (Finset.disjoint_right.mp hdisj hx2)
          · rcases Finset.mem_insert.mp hD with rfl | hD
            · rfl
            · have hDK : D ≠ K.1 := Finset.ne_of_mem_erase hD
              have hxK : x ∈ K.1 := hunion ▸ Finset.mem_union_right K₁ hx2
              exact absurd hxD (Finset.disjoint_left.mp
                (P.disjoint K.2 (Finset.erase_subset _ _ hD) hDK.symm) hxK)
      · refine ⟨C, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hCK, hCp⟩)), hxC⟩, fun D ⟨hD, hxD⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp hD with rfl | hD
        · have hxK : x ∈ K.1 := hunion ▸ Finset.mem_union_left K₂ hxD
          exact absurd hxK (Finset.disjoint_left.mp (P.disjoint hCp K.2 hCK) hxC)
        · rcases Finset.mem_insert.mp hD with rfl | hD
          · have hxK : x ∈ K.1 := hunion ▸ Finset.mem_union_right K₁ hxD
            exact absurd hxK (Finset.disjoint_left.mp (P.disjoint hCp K.2 hCK) hxC)
          · exact P.eq_of_mem_parts (Finset.erase_subset _ _ hD) hCp hxD hxC)
    (fun h ↦ by
      rcases Finset.mem_insert.mp h with heq | h
      · exact hK₁.ne_empty heq.symm
      · rcases Finset.mem_insert.mp h with heq | h
        · exact hK₂.ne_empty heq.symm
        · exact P.empty_notMem_parts (Finset.erase_subset _ _ h))

@[simp] theorem splitPartition_parts {X : Finset V} (P : Finpartition X) (K : P.parts)
    {K₁ K₂ : Finset V} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1) :
    (splitPartition P K hK₁ hK₂ hdisj hunion).parts =
      insert K₁ (insert K₂ (P.parts.erase K.1)) := by rfl

/-- First sub-block `K₁` inside `splitPartition`. -/
def splitBlockLeft {X : Finset V} (P : Finpartition X) (K : P.parts) {K₁ K₂ : Finset V}
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1) :
    (splitPartition P K hK₁ hK₂ hdisj hunion).parts :=
  ⟨K₁, by simp⟩

/-- Second sub-block `K₂` inside `splitPartition`. -/
def splitBlockRight {X : Finset V} (P : Finpartition X) (K : P.parts) {K₁ K₂ : Finset V}
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1) :
    (splitPartition P K hK₁ hK₂ hdisj hunion).parts :=
  ⟨K₂, by simp⟩

@[simp] theorem splitBlockLeft_val {X : Finset V} (P : Finpartition X) (K : P.parts)
    {K₁ K₂ : Finset V} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1) :
    (splitBlockLeft P K hK₁ hK₂ hdisj hunion).1 = K₁ := by rfl

@[simp] theorem splitBlockRight_val {X : Finset V} (P : Finpartition X) (K : P.parts)
    {K₁ K₂ : Finset V} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1) :
    (splitBlockRight P K hK₁ hK₂ hdisj hunion).1 = K₂ := by rfl

theorem splitBlockLeft_ne_right {X : Finset V} (P : Finpartition X) (K : P.parts) {K₁ K₂ : Finset V}
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1) :
    splitBlockLeft P K hK₁ hK₂ hdisj hunion ≠ splitBlockRight P K hK₁ hK₂ hdisj hunion := by
  intro heq
  obtain ⟨a, ha⟩ := hK₁
  have hval : K₁ = K₂ := congrArg Subtype.val heq
  exact Finset.disjoint_left.mp hdisj ha (hval ▸ ha)

/-- Natural projection `(splitPartition ...).parts → P.parts` collapsing `K₁` and `K₂` back to `K`.
-/
def splitMap {X : Finset V} (P : Finpartition X) (K : P.parts) {K₁ K₂ : Finset V}
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1)
    (U : (splitPartition P K hK₁ hK₂ hdisj hunion).parts) : P.parts :=
  if h : U = splitBlockLeft P K hK₁ hK₂ hdisj hunion ∨
      U = splitBlockRight P K hK₁ hK₂ hdisj hunion then K
  else
    ⟨U.1, by
      have hU : U.1 ∈ insert K₁ (insert K₂ (P.parts.erase K.1)) := U.2
      rw [Finset.mem_insert, Finset.mem_insert] at hU
      rcases hU with h1 | h2 | h3
      · exact absurd (Subtype.ext h1) fun h' ↦ h (Or.inl h')
      · exact absurd (Subtype.ext h2) fun h' ↦ h (Or.inr h')
      · exact Finset.erase_subset _ _ h3⟩

@[simp] theorem splitMap_left {X : Finset V} (P : Finpartition X) (K : P.parts) {K₁ K₂ : Finset V}
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1) :
    splitMap P K hK₁ hK₂ hdisj hunion (splitBlockLeft P K hK₁ hK₂ hdisj hunion) = K := by
  simp [splitMap]

@[simp] theorem splitMap_right {X : Finset V} (P : Finpartition X) (K : P.parts) {K₁ K₂ : Finset V}
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1) :
    splitMap P K hK₁ hK₂ hdisj hunion (splitBlockRight P K hK₁ hK₂ hdisj hunion) = K := by
  simp [splitMap]

theorem splitMap_of_ne {X : Finset V} (P : Finpartition X) (K : P.parts) {K₁ K₂ : Finset V}
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1)
    {U : (splitPartition P K hK₁ hK₂ hdisj hunion).parts}
    (hU1 : U ≠ splitBlockLeft P K hK₁ hK₂ hdisj hunion)
    (hU2 : U ≠ splitBlockRight P K hK₁ hK₂ hdisj hunion) :
    (splitMap P K hK₁ hK₂ hdisj hunion U).1 = U.1 := by
  dsimp only [splitMap]
  have h : ¬ (U = splitBlockLeft P K hK₁ hK₂ hdisj hunion ∨
      U = splitBlockRight P K hK₁ hK₂ hdisj hunion) := fun h' ↦ h'.elim hU1 hU2
  simp only [dite_eq_right h]

theorem splitMap_ne_of_ne {X : Finset V} (P : Finpartition X) (K : P.parts) {K₁ K₂ : Finset V}
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1)
    {U : (splitPartition P K hK₁ hK₂ hdisj hunion).parts}
    (hU1 : U ≠ splitBlockLeft P K hK₁ hK₂ hdisj hunion)
    (hU2 : U ≠ splitBlockRight P K hK₁ hK₂ hdisj hunion) :
    splitMap P K hK₁ hK₂ hdisj hunion U ≠ K := by
  intro heq
  have h1 : U.1 ∈ insert K₁ (insert K₂ (P.parts.erase K.1)) := U.2
  rw [Finset.mem_insert, Finset.mem_insert] at h1
  rcases h1 with hL | hR | hE
  · exact hU1 (Subtype.ext hL)
  · exact hU2 (Subtype.ext hR)
  · have hUK : U.1 ≠ K.1 := Finset.ne_of_mem_erase hE
    have hval := congrArg Subtype.val heq
    rw [splitMap_of_ne P K hK₁ hK₂ hdisj hunion hU1 hU2] at hval
    exact hUK hval

theorem splitMap_injOn {X : Finset V} (P : Finpartition X) (K : P.parts) {K₁ K₂ : Finset V}
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1)
    {U₁ U₂ : (splitPartition P K hK₁ hK₂ hdisj hunion).parts}
    (h : splitMap P K hK₁ hK₂ hdisj hunion U₁ = splitMap P K hK₁ hK₂ hdisj hunion U₂) :
    U₁ = U₂ ∨
      (U₁ = splitBlockLeft P K hK₁ hK₂ hdisj hunion ∧
        U₂ = splitBlockRight P K hK₁ hK₂ hdisj hunion) ∨
      (U₁ = splitBlockRight P K hK₁ hK₂ hdisj hunion ∧
        U₂ = splitBlockLeft P K hK₁ hK₂ hdisj hunion) := by
  by_cases h1 : U₁ = splitBlockLeft P K hK₁ hK₂ hdisj hunion ∨
      U₁ = splitBlockRight P K hK₁ hK₂ hdisj hunion <;>
    by_cases h2 : U₂ = splitBlockLeft P K hK₁ hK₂ hdisj hunion ∨
      U₂ = splitBlockRight P K hK₁ hK₂ hdisj hunion
  · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl rfl
  · rw [not_or] at h2
    have hK : splitMap P K hK₁ hK₂ hdisj hunion U₁ = K := by
      rcases h1 with rfl | rfl <;> simp
    rw [hK] at h
    exact absurd h.symm (splitMap_ne_of_ne P K hK₁ hK₂ hdisj hunion h2.1 h2.2)
  · rw [not_or] at h1
    have hK : splitMap P K hK₁ hK₂ hdisj hunion U₂ = K := by
      rcases h2 with rfl | rfl <;> simp
    rw [hK] at h
    exact absurd h (splitMap_ne_of_ne P K hK₁ hK₂ hdisj hunion h1.1 h1.2)
  · rw [not_or] at h1 h2
    have hval := congrArg Subtype.val h
    rw [splitMap_of_ne P K hK₁ hK₂ hdisj hunion h1.1 h1.2,
      splitMap_of_ne P K hK₁ hK₂ hdisj hunion h2.1 h2.2] at hval
    exact Or.inl (Subtype.ext hval)

theorem exists_splitMap_eq_of_ne {X : Finset V} (P : Finpartition X) (K : P.parts)
    {K₁ K₂ : Finset V} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1) {C : P.parts} (hCK : C ≠ K) :
    ∃ U : (splitPartition P K hK₁ hK₂ hdisj hunion).parts,
      U ≠ splitBlockLeft P K hK₁ hK₂ hdisj hunion ∧
      U ≠ splitBlockRight P K hK₁ hK₂ hdisj hunion ∧
      splitMap P K hK₁ hK₂ hdisj hunion U = C := by
  have hCK' : C.1 ≠ K.1 := Subtype.val_injective.ne hCK
  let U : (splitPartition P K hK₁ hK₂ hdisj hunion).parts :=
    ⟨C.1, by simp [Finset.mem_erase, hCK', C.2]⟩
  have hU1 : U ≠ splitBlockLeft P K hK₁ hK₂ hdisj hunion := fun heq ↦ by
    obtain ⟨a, ha⟩ := hK₁
    have haC : a ∈ C.1 := (congrArg Subtype.val heq).symm ▸ ha
    have haK : a ∈ K.1 := hunion ▸ Finset.mem_union_left K₂ ha
    exact Finset.disjoint_left.mp (P.disjoint C.2 K.2 hCK') haC haK
  have hU2 : U ≠ splitBlockRight P K hK₁ hK₂ hdisj hunion := fun heq ↦ by
    obtain ⟨a, ha⟩ := hK₂
    have haC : a ∈ C.1 := (congrArg Subtype.val heq).symm ▸ ha
    have haK : a ∈ K.1 := hunion ▸ Finset.mem_union_right K₁ ha
    exact Finset.disjoint_left.mp (P.disjoint C.2 K.2 hCK') haC haK
  refine ⟨U, hU1, hU2, Subtype.ext ?_⟩
  exact splitMap_of_ne P K hK₁ hK₂ hdisj hunion hU1 hU2

theorem moduleVertices_split_union (D : Digraph V) {X : Finset V} (P : Finpartition X)
    (K : P.parts) {K₁ K₂ : Finset V} (hunion : K₁ ∪ K₂ = K.1) :
    moduleVertices D X K.1 = moduleVertices D X K₁ ∪ moduleVertices D X K₂ := by
  rw [← hunion, moduleVertices_union]

theorem moduleVertices_splitMap_subset (D : Digraph V) {X : Finset V} (P : Finpartition X)
    (K : P.parts) {K₁ K₂ : Finset V} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1)
    (U : (splitPartition P K hK₁ hK₂ hdisj hunion).parts) :
    moduleVertices D X U.1 ⊆ moduleVertices D X (splitMap P K hK₁ hK₂ hdisj hunion U).1 := by
  by_cases h1 : U = splitBlockLeft P K hK₁ hK₂ hdisj hunion
  · subst h1
    rw [splitMap_left, moduleVertices_split_union D P K hunion]
    exact Set.subset_union_left
  · by_cases h2 : U = splitBlockRight P K hK₁ hK₂ hdisj hunion
    · subst h2
      rw [splitMap_right, moduleVertices_split_union D P K hunion]
      exact Set.subset_union_right
    · rw [splitMap_of_ne P K hK₁ hK₂ hdisj hunion h1 h2]

/-- **Split directed module graph** (`main.tex:376`): inherits edge directions from `G_M` for
every intersecting pair whose projections in `P` differ, and orients any intersection edge between
`K₁` and `K₂` according to `leftBeforeRight`. -/
def splitDigraph (D : Digraph V) (X : Finset V) (P : Finpartition X) (G_M : Digraph P.parts)
    (K : P.parts) {K₁ K₂ : Finset V} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1) (leftBeforeRight : Bool) :
    Digraph (splitPartition P K hK₁ hK₂ hdisj hunion).parts where
  Adj U W :=
    (undirectedModuleGraph D X (splitPartition P K hK₁ hK₂ hdisj hunion)).Adj U W ∧
      ((U = splitBlockLeft P K hK₁ hK₂ hdisj hunion ∧
          W = splitBlockRight P K hK₁ hK₂ hdisj hunion ∧ leftBeforeRight = true) ∨
        (U = splitBlockRight P K hK₁ hK₂ hdisj hunion ∧
          W = splitBlockLeft P K hK₁ hK₂ hdisj hunion ∧ leftBeforeRight = false) ∨
        (splitMap P K hK₁ hK₂ hdisj hunion U ≠ splitMap P K hK₁ hK₂ hdisj hunion W ∧
          G_M.Adj (splitMap P K hK₁ hK₂ hdisj hunion U)
            (splitMap P K hK₁ hK₂ hdisj hunion W)))

theorem splitDigraph_adj (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (G_M : Digraph P.parts) (K : P.parts) {K₁ K₂ : Finset V}
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) (hdisj : Disjoint K₁ K₂)
    (hunion : K₁ ∪ K₂ = K.1) (leftBeforeRight : Bool)
    (U W : (splitPartition P K hK₁ hK₂ hdisj hunion).parts) :
    (splitDigraph D X P G_M K hK₁ hK₂ hdisj hunion leftBeforeRight).Adj U W ↔
      (undirectedModuleGraph D X (splitPartition P K hK₁ hK₂ hdisj hunion)).Adj U W ∧
        ((U = splitBlockLeft P K hK₁ hK₂ hdisj hunion ∧
            W = splitBlockRight P K hK₁ hK₂ hdisj hunion ∧ leftBeforeRight = true) ∨
          (U = splitBlockRight P K hK₁ hK₂ hdisj hunion ∧
            W = splitBlockLeft P K hK₁ hK₂ hdisj hunion ∧ leftBeforeRight = false) ∨
          (splitMap P K hK₁ hK₂ hdisj hunion U ≠ splitMap P K hK₁ hK₂ hdisj hunion W ∧
            G_M.Adj (splitMap P K hK₁ hK₂ hdisj hunion U)
              (splitMap P K hK₁ hK₂ hdisj hunion W))) := by rfl

/-- Any `splitDigraph` admitting a topological ordering `S'` (`main.tex:376`) is a valid directed
module graph for `splitPartition`. -/
theorem isDirectedModuleGraph_splitDigraph {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {G_M : Digraph P.parts} (hGM : IsDirectedModuleGraph D X P G_M)
    {K : P.parts} {K₁ K₂ : Finset V} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1) (leftBeforeRight : Bool)
    {S' : Fin (Fintype.card (splitPartition P K hK₁ hK₂ hdisj hunion).parts) ≃
      (splitPartition P K hK₁ hK₂ hdisj hunion).parts}
    (hS' : (splitDigraph D X P G_M K hK₁ hK₂ hdisj hunion leftBeforeRight).IsTopologicalOrdering
      S') :
    IsDirectedModuleGraph D X (splitPartition P K hK₁ hK₂ hdisj hunion)
      (splitDigraph D X P G_M K hK₁ hK₂ hdisj hunion leftBeforeRight) := by
  let P' := splitPartition P K hK₁ hK₂ hdisj hunion
  let G_M' := splitDigraph D X P G_M K hK₁ hK₂ hdisj hunion leftBeforeRight
  have hL : G_M'.IsLoopless := fun U hU ↦
    (undirectedModuleGraph D X P').loopless.irrefl U hU.1
  have hacyc : G_M'.IsAcyclic :=
    (hL.isAcyclic_iff_exists_isTopologicalOrdering).mpr ⟨S', hS'⟩
  rcases (isDirectedModuleGraph_iff D X P).mp hGM with ⟨horient, -⟩
  rw [isDirectedModuleGraph_iff]
  refine ⟨?_, hacyc⟩
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext U W
    simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false]
    rintro ⟨hUW, hWU⟩
    exact hacyc U (.trans (.single hUW) (.single hWU))
  · ext U W
    simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
    constructor
    · rintro (hUW | hWU)
      · exact hUW.1
      · exact hWU.1.symm
    · intro hUW
      have hne_UW : U ≠ W := hUW.ne
      by_cases hmap : splitMap P K hK₁ hK₂ hdisj hunion U =
          splitMap P K hK₁ hK₂ hdisj hunion W
      · rcases splitMap_injOn P K hK₁ hK₂ hdisj hunion hmap with heq | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd heq hne_UW
        · cases leftBeforeRight
          · exact Or.inr ⟨hUW.symm, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
          · exact Or.inl ⟨hUW, Or.inl ⟨rfl, rfl, rfl⟩⟩
        · cases leftBeforeRight
          · exact Or.inl ⟨hUW, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
          · exact Or.inr ⟨hUW.symm, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · have hH : (undirectedModuleGraph D X P).Adj
            (splitMap P K hK₁ hK₂ hdisj hunion U) (splitMap P K hK₁ hK₂ hdisj hunion W) := by
          rw [undirectedModuleGraph_adj] at hUW ⊢
          obtain ⟨v, hvU, hvW⟩ := Set.not_disjoint_iff.mp hUW.2
          exact ⟨hmap, Set.not_disjoint_iff.mpr ⟨v,
            moduleVertices_splitMap_subset D P K hK₁ hK₂ hdisj hunion U hvU,
            moduleVertices_splitMap_subset D P K hK₁ hK₂ hdisj hunion W hvW⟩⟩
        rcases horient.adj_or_adj_of_adj hH with hdir | hdir
        · exact Or.inl ⟨hUW, Or.inr (Or.inr ⟨hmap, hdir⟩)⟩
        · exact Or.inr ⟨hUW.symm, Or.inr (Or.inr ⟨Ne.symm hmap, hdir⟩)⟩

/-- **Split rank-preservation when `θ` belongs to both `K₁` and `K₂`** (`main.tex:418`):
`K₁` and `K₂` occupy adjacent ranks `r` and `r + 1` in `S'` (ordered by `S'` into
`(first, second)`), where `r` is `K`'s rank in `P`, and `splitMap` sends `paramModuleAt'` back to
`paramModuleAt` via `contractIdx r`. -/
theorem split_ranks_adjacent_of_both_mem {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {G_M : Digraph P.parts} (hGM : IsDirectedModuleGraph D X P G_M)
    {S : Fin (Fintype.card P.parts) ≃ P.parts} (hS : G_M.IsTopologicalOrdering S)
    {K : P.parts} {K₁ K₂ : Finset V} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1) (leftBeforeRight : Bool)
    {S' : Fin (Fintype.card (splitPartition P K hK₁ hK₂ hdisj hunion).parts) ≃
      (splitPartition P K hK₁ hK₂ hdisj hunion).parts}
    (hS' : (splitDigraph D X P G_M K hK₁ hK₂ hdisj hunion leftBeforeRight).IsTopologicalOrdering S')
    {θ : V} (hθ₁ : θ ∈ moduleVertices D X K₁) (hθ₂ : θ ∈ moduleVertices D X K₂) :
    let P' := splitPartition P K hK₁ hK₂ hdisj hunion
    let hθK : K ∈ moduleSetOfParam D X P θ :=
      mem_moduleSetOfParam_iff.mpr ((moduleVertices_split_union D P K hunion) ▸ Or.inl hθ₁)
    let r := (paramModuleRank D X P S θ hθK).1
    let first := if S'.symm (splitBlockLeft P K hK₁ hK₂ hdisj hunion) <
        S'.symm (splitBlockRight P K hK₁ hK₂ hdisj hunion)
      then splitBlockLeft P K hK₁ hK₂ hdisj hunion
      else splitBlockRight P K hK₁ hK₂ hdisj hunion
    let second := if S'.symm (splitBlockLeft P K hK₁ hK₂ hdisj hunion) <
        S'.symm (splitBlockRight P K hK₁ hK₂ hdisj hunion)
      then splitBlockRight P K hK₁ hK₂ hdisj hunion
      else splitBlockLeft P K hK₁ hK₂ hdisj hunion
    ∃ hm' : (moduleSetOfParam D X P θ).card + 1 = (moduleSetOfParam D X P' θ).card,
      paramModuleAt D X P' S' θ ⟨r, by
        have := (paramModuleRank D X P S θ hθK).isLt; omega⟩ = first ∧
      paramModuleAt D X P' S' θ ⟨r + 1, by
        have := (paramModuleRank D X P S θ hθK).isLt; omega⟩ = second ∧
      ∀ j : Fin (moduleSetOfParam D X P θ).card,
        splitMap P K hK₁ hK₂ hdisj hunion
          (paramModuleAt D X P' S' θ (Fin.cast hm' (splitShift
            (paramModuleRank D X P S θ hθK) j))) =
          paramModuleAt D X P S θ j := by
  classical
  let P' := splitPartition P K hK₁ hK₂ hdisj hunion
  let G_M' := splitDigraph D X P G_M K hK₁ hK₂ hdisj hunion leftBeforeRight
  have hGM' := isDirectedModuleGraph_splitDigraph hGM hK₁ hK₂ hdisj hunion leftBeforeRight hS'
  have hθK : K ∈ moduleSetOfParam D X P θ :=
    mem_moduleSetOfParam_iff.mpr ((moduleVertices_split_union D P K hunion) ▸ Or.inl hθ₁)
  let m := (moduleSetOfParam D X P θ).card
  let r₀ := paramModuleRank D X P S θ hθK
  let r := r₀.1
  let L := splitBlockLeft P K hK₁ hK₂ hdisj hunion
  let R := splitBlockRight P K hK₁ hK₂ hdisj hunion
  have hLR : L ≠ R := splitBlockLeft_ne_right P K hK₁ hK₂ hdisj hunion
  let first := if S'.symm L < S'.symm R then L else R
  let second := if S'.symm L < S'.symm R then R else L
  have hfirst_lt : S'.symm first < S'.symm second := by
    dsimp only [first, second]
    rcases lt_or_gt_of_ne (S'.symm.injective.ne hLR) with h | h
    · simp only [h, ↓reduceIte]
    · simp only [not_lt_of_gt h, ↓reduceIte]; exact h
  have hfirst_mem : first ∈ moduleSetOfParam D X P' θ := by
    dsimp only [first]; split_ifs
    · exact mem_moduleSetOfParam_iff.mpr hθ₁
    · exact mem_moduleSetOfParam_iff.mpr hθ₂
  have hsecond_mem : second ∈ moduleSetOfParam D X P' θ := by
    dsimp only [second]; split_ifs
    · exact mem_moduleSetOfParam_iff.mpr hθ₂
    · exact mem_moduleSetOfParam_iff.mpr hθ₁
  have hsplit_first : splitMap P K hK₁ hK₂ hdisj hunion first = K := by
    dsimp only [first]; split_ifs <;> simp [L, R]
  have hsplit_second : splitMap P K hK₁ hK₂ hdisj hunion second = K := by
    dsimp only [second]; split_ifs <;> simp [L, R]
  have hCK : ∀ (u : Fin (m + 1)), u.1 ≠ r → u.1 ≠ r + 1 →
      paramModuleAt D X P S θ (contractIdx r (by omega : r + 1 < m + 1) u) ≠ K := by
    intro u h1 h2 heq
    let i := contractIdx r (by omega : r + 1 < m + 1) u
    have hir0 : i = r₀ := paramModuleAt_injective D X P S θ
      (heq.trans (paramModuleAt_paramModuleRank hθK).symm)
    have hval : i.1 = r := congrArg Fin.val hir0
    dsimp only [i] at hval
    rw [contractIdx_def] at hval
    by_cases hle : u.1 ≤ r
    · rw [dite_eq_left hle] at hval
      exact h1 hval
    · rw [dite_eq_right hle] at hval
      have hu_r1 : u.1 - 1 = r := hval
      exact h2 (by omega)
  let f : Fin (m + 1) → P'.parts := fun u ↦
    if h1 : u.1 = r then first
    else if h2 : u.1 = r + 1 then second
    else (exists_splitMap_eq_of_ne P K hK₁ hK₂ hdisj hunion (hCK u h1 h2)).choose
  have hf_split : ∀ u : Fin (m + 1),
      splitMap P K hK₁ hK₂ hdisj hunion (f u) =
        paramModuleAt D X P S θ (contractIdx r (by omega : r + 1 < m + 1) u) := by
    intro u
    dsimp only [f]
    by_cases h1 : u.1 = r
    · rw [dite_eq_left h1]
      have hc : contractIdx r (by omega : r + 1 < m + 1) u = r₀ := by
        rw [contractIdx_def, dite_eq_left (by omega)]; exact Fin.ext h1
      rw [hc, paramModuleAt_paramModuleRank, hsplit_first]
    · by_cases h2 : u.1 = r + 1
      · rw [dite_eq_right h1, dite_eq_left h2]
        have hc : contractIdx r (by omega : r + 1 < m + 1) u = r₀ := by
          rw [contractIdx_def, dite_eq_right (by omega)]
          exact Fin.ext (by change u.1 - 1 = r₀.1; omega)
        rw [hc, paramModuleAt_paramModuleRank, hsplit_second]
      · rw [dite_eq_right h1, dite_eq_right h2]
        exact ((exists_splitMap_eq_of_ne P K hK₁ hK₂ hdisj hunion (hCK u h1 h2)).choose_spec).2.2
  have hf_mem : ∀ u, f u ∈ moduleSetOfParam D X P' θ := by
    intro u
    dsimp only [f]
    by_cases h1 : u.1 = r
    · rw [dite_eq_left h1]; exact hfirst_mem
    · by_cases h2 : u.1 = r + 1
      · rw [dite_eq_right h1, dite_eq_left h2]; exact hsecond_mem
      · rw [dite_eq_right h1, dite_eq_right h2]
        have hsp := (exists_splitMap_eq_of_ne P K hK₁ hK₂ hdisj hunion (hCK u h1 h2)).choose_spec
        rw [mem_moduleSetOfParam_iff, ← splitMap_of_ne P K hK₁ hK₂ hdisj hunion hsp.1 hsp.2.1,
          hsp.2.2]
        exact mem_moduleSetOfParam_iff.mp (paramModuleAt_mem D X P S θ _)
  have hf_surj : ∀ U ∈ moduleSetOfParam D X P' θ, ∃ u : Fin (m + 1), f u = U := by
    intro U hU
    by_cases hUL : U = L
    · subst hUL
      by_cases hlt : S'.symm L < S'.symm R
      · refine ⟨⟨r, by omega⟩, ?_⟩
        dsimp only [f, first]; rw [dite_eq_left rfl]; simp only [hlt, ↓reduceIte]
      · refine ⟨⟨r + 1, by omega⟩, ?_⟩
        dsimp only [f, second]
        rw [dite_eq_right (by change r + 1 ≠ r; omega), dite_eq_left rfl]
        simp only [hlt, ↓reduceIte]
    · by_cases hUR : U = R
      · subst hUR
        by_cases hlt : S'.symm L < S'.symm R
        · refine ⟨⟨r + 1, by omega⟩, ?_⟩
          dsimp only [f, second]
          rw [dite_eq_right (by change r + 1 ≠ r; omega), dite_eq_left rfl]
          simp only [hlt, ↓reduceIte]
        · refine ⟨⟨r, by omega⟩, ?_⟩
          dsimp only [f, first]; rw [dite_eq_left rfl]; simp only [hlt, ↓reduceIte]
      · have hC : splitMap P K hK₁ hK₂ hdisj hunion U ∈ moduleSetOfParam D X P θ := by
          rw [mem_moduleSetOfParam_iff, splitMap_of_ne P K hK₁ hK₂ hdisj hunion hUL hUR]
          exact mem_moduleSetOfParam_iff.mp hU
        let i := paramModuleRank D X P S θ hC
        have hi_ne : i ≠ r₀ := fun heq ↦ by
          have h1 := congrArg (paramModuleAt D X P S θ) heq
          rw [paramModuleAt_paramModuleRank, paramModuleAt_paramModuleRank] at h1
          exact splitMap_ne_of_ne P K hK₁ hK₂ hdisj hunion hUL hUR h1
        let u : Fin (m + 1) := if i.1 < r then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
        have hi_val : i.1 ≠ r := fun h ↦ hi_ne (Fin.ext h)
        have hu1 : u.1 ≠ r := by
          dsimp only [u]; by_cases hlt : i.1 < r
          · simp only [hlt, ↓reduceIte]; exact hi_val
          · simp only [hlt, ↓reduceIte]; omega
        have hu2 : u.1 ≠ r + 1 := by
          dsimp only [u]; by_cases hlt : i.1 < r
          · simp only [hlt, ↓reduceIte]; omega
          · simp only [hlt, ↓reduceIte]; omega
        have hcu : contractIdx r (by omega : r + 1 < m + 1) u = i := by
          dsimp only [u]; rw [contractIdx_def]
          by_cases hlt : i.1 < r
          · have hle : (⟨i.1, by omega⟩ : Fin (m + 1)).1 ≤ r := hlt.le
            simp only [hlt, ↓reduceIte, hle]
            exact Fin.ext rfl
          · have hge : ¬ (⟨i.1 + 1, by omega⟩ : Fin (m + 1)).1 ≤ r := by
              change ¬ i.1 + 1 ≤ r; omega
            simp only [hlt, ↓reduceIte, hge]
            exact Fin.ext (by change i.1 + 1 - 1 = i.1; omega)
        refine ⟨u, ?_⟩
        have hf_eq := hf_split u
        rw [hcu, paramModuleAt_paramModuleRank] at hf_eq
        rcases splitMap_injOn P K hK₁ hK₂ hdisj hunion hf_eq with h | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h
        · exfalso; dsimp only [f] at h1
          rw [dite_eq_right hu1, dite_eq_right hu2] at h1
          exact ((exists_splitMap_eq_of_ne P K hK₁ hK₂ hdisj hunion
            (hCK u hu1 hu2)).choose_spec).1 h1
        · exfalso; dsimp only [f] at h1
          rw [dite_eq_right hu1, dite_eq_right hu2] at h1
          exact ((exists_splitMap_eq_of_ne P K hK₁ hK₂ hdisj hunion
            (hCK u hu1 hu2)).choose_spec).2.1 h1
  have hf_mono : ∀ ⦃u v : Fin (m + 1)⦄, u < v → S'.symm (f u) < S'.symm (f v) := by
    intro u v huv
    let cu := contractIdx r (by omega : r + 1 < m + 1) u
    let cv := contractIdx r (by omega : r + 1 < m + 1) v
    by_cases heq : cu = cv
    · have hu_v : u.1 = r ∧ v.1 = r + 1 := by
        rcases (contractIdx_eq_iff r (by omega : r + 1 < m + 1) u v).mp heq with h | h | h
        · exact absurd h (ne_of_lt huv)
        · exact h
        · exact absurd (Fin.lt_def.mp huv) (by omega)
      have hfu : f u = first := by dsimp only [f]; rw [dite_eq_left hu_v.1]
      have hfv : f v = second := by
        dsimp only [f]; rw [dite_eq_right (by rw [hu_v.2]; omega), dite_eq_left hu_v.2]
      rw [hfu, hfv]
      exact hfirst_lt
    · have hclt : cu < cv := lt_of_le_of_ne (contractIdx_monotone _ _ (le_of_lt huv)) heq
      have hadjGM : G_M.Adj (splitMap P K hK₁ hK₂ hdisj hunion (f u))
          (splitMap P K hK₁ hK₂ hdisj hunion (f v)) := by
        rw [hf_split u, hf_split v]
        exact adj_paramModuleAt_of_lt hGM hS hclt
      have hmap_ne : splitMap P K hK₁ hK₂ hdisj hunion (f u) ≠
          splitMap P K hK₁ hK₂ hdisj hunion (f v) := by
        rw [hf_split u, hf_split v]
        exact (paramModuleAt_injective D X P S θ).ne (ne_of_lt hclt)
      have hH' : (undirectedModuleGraph D X P').Adj (f u) (f v) :=
        undirectedModuleGraph_isClique_moduleSetOfParam D X P' θ (hf_mem u) (hf_mem v)
          (fun h ↦ hmap_ne (congrArg _ h))
      have hadj' : G_M'.Adj (f u) (f v) := ⟨hH', Or.inr (Or.inr ⟨hmap_ne, hadjGM⟩)⟩
      exact ((isDirectedModuleGraph_iff D X P').mp hGM').2.isTopologicalOrdering_iff_adj_imp_lt.mp
        hS' hadj'
  obtain ⟨hm', hpat⟩ := paramModuleAt_eq_of_bij_strictMono S' f hf_mem hf_surj hf_mono
  refine ⟨hm', ?_, ?_, ?_⟩
  · have hcast : (⟨r, by rw [← hm']; exact Nat.lt_succ_of_lt r₀.isLt⟩ :
        Fin (moduleSetOfParam D X P' θ).card) = Fin.cast hm' ⟨r, by omega⟩ := Fin.ext rfl
    rw [hcast, hpat]
    dsimp only [f]; rw [dite_eq_left rfl]
  · have hcast : (⟨r + 1, by rw [← hm']; exact Nat.succ_lt_succ r₀.isLt⟩ :
        Fin (moduleSetOfParam D X P' θ).card) = Fin.cast hm' ⟨r + 1, by omega⟩ := Fin.ext rfl
    rw [hcast, hpat]
    dsimp only [f]; rw [dite_eq_right (by change r + 1 ≠ r; omega), dite_eq_left rfl]
  · intro j
    rw [hpat (splitShift r₀ j), hf_split, contractIdx_splitShift]

/-- **Split rank-preservation when `θ` belongs to at most one of `K₁, K₂`** (`main.tex:418`):
`moduleSetOfParam` cardinality and module rank ordering are preserved identically by `splitMap`. -/
theorem split_ranks_preserved_of_one_mem {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {G_M : Digraph P.parts} (hGM : IsDirectedModuleGraph D X P G_M)
    {S : Fin (Fintype.card P.parts) ≃ P.parts} (hS : G_M.IsTopologicalOrdering S)
    {K : P.parts} {K₁ K₂ : Finset V} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1) (leftBeforeRight : Bool)
    {S' : Fin (Fintype.card (splitPartition P K hK₁ hK₂ hdisj hunion).parts) ≃
      (splitPartition P K hK₁ hK₂ hdisj hunion).parts}
    (hS' : (splitDigraph D X P G_M K hK₁ hK₂ hdisj hunion leftBeforeRight).IsTopologicalOrdering S')
    {θ : V} (hnot : ¬ (θ ∈ moduleVertices D X K₁ ∧ θ ∈ moduleVertices D X K₂)) :
    let P' := splitPartition P K hK₁ hK₂ hdisj hunion
    ∃ hm' : (moduleSetOfParam D X P θ).card = (moduleSetOfParam D X P' θ).card,
      ∀ i : Fin (moduleSetOfParam D X P θ).card,
        splitMap P K hK₁ hK₂ hdisj hunion (paramModuleAt D X P' S' θ (Fin.cast hm' i)) =
          paramModuleAt D X P S θ i := by
  classical
  let P' := splitPartition P K hK₁ hK₂ hdisj hunion
  let G_M' := splitDigraph D X P G_M K hK₁ hK₂ hdisj hunion leftBeforeRight
  have hGM' := isDirectedModuleGraph_splitDigraph hGM hK₁ hK₂ hdisj hunion leftBeforeRight hS'
  let f : Fin (moduleSetOfParam D X P θ).card → P'.parts := fun i ↦
    let C := paramModuleAt D X P S θ i
    if hCK : C = K then
      if θ ∈ moduleVertices D X K₁ then splitBlockLeft P K hK₁ hK₂ hdisj hunion
      else splitBlockRight P K hK₁ hK₂ hdisj hunion
    else (exists_splitMap_eq_of_ne P K hK₁ hK₂ hdisj hunion hCK).choose
  have hf_split : ∀ i, splitMap P K hK₁ hK₂ hdisj hunion (f i) = paramModuleAt D X P S θ i := by
    intro i; dsimp only [f]
    split_ifs with hCK
    · rw [splitMap_left, hCK]
    · rw [splitMap_right, hCK]
    · exact ((exists_splitMap_eq_of_ne P K hK₁ hK₂ hdisj hunion hCK).choose_spec).2.2
  have hf_mem : ∀ i, f i ∈ moduleSetOfParam D X P' θ := by
    intro i; dsimp only [f]
    have hCM : θ ∈ moduleVertices D X (paramModuleAt D X P S θ i).1 :=
      mem_moduleSetOfParam_iff.mp (paramModuleAt_mem D X P S θ i)
    split_ifs with hCK h1
    · exact mem_moduleSetOfParam_iff.mpr h1
    · have hCK' : paramModuleAt D X P S θ i = K := hCK
      rw [hCK', moduleVertices_split_union D P K hunion] at hCM
      exact mem_moduleSetOfParam_iff.mpr (hCM.resolve_left h1)
    · have hsp := (exists_splitMap_eq_of_ne P K hK₁ hK₂ hdisj hunion hCK).choose_spec
      rw [mem_moduleSetOfParam_iff, ← splitMap_of_ne P K hK₁ hK₂ hdisj hunion hsp.1 hsp.2.1,
        hsp.2.2]
      exact hCM
  have hf_surj : ∀ U ∈ moduleSetOfParam D X P' θ, ∃ i, f i = U := by
    intro U hU
    have hUM : θ ∈ moduleVertices D X U.1 := mem_moduleSetOfParam_iff.mp hU
    have hSM : splitMap P K hK₁ hK₂ hdisj hunion U ∈ moduleSetOfParam D X P θ :=
      mem_moduleSetOfParam_iff.mpr
        (moduleVertices_splitMap_subset D P K hK₁ hK₂ hdisj hunion U hUM)
    let i := paramModuleRank D X P S θ hSM
    refine ⟨i, ?_⟩
    have hsp : splitMap P K hK₁ hK₂ hdisj hunion (f i) =
        splitMap P K hK₁ hK₂ hdisj hunion U := by
      rw [hf_split, paramModuleAt_paramModuleRank]
    rcases splitMap_injOn P K hK₁ hK₂ hdisj hunion hsp with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · exfalso
      have h1M := mem_moduleSetOfParam_iff.mp (hf_mem i)
      rw [h1] at h1M
      rw [h2] at hUM
      exact hnot ⟨h1M, hUM⟩
    · exfalso
      have h1M := mem_moduleSetOfParam_iff.mp (hf_mem i)
      rw [h1] at h1M
      rw [h2] at hUM
      exact hnot ⟨hUM, h1M⟩
  have hf_mono : ∀ ⦃i j : Fin (moduleSetOfParam D X P θ).card⦄,
      i < j → S'.symm (f i) < S'.symm (f j) := by
    intro i j hij
    have hmap_ne : splitMap P K hK₁ hK₂ hdisj hunion (f i) ≠
        splitMap P K hK₁ hK₂ hdisj hunion (f j) := by
      rw [hf_split, hf_split]
      exact (paramModuleAt_injective D X P S θ).ne (ne_of_lt hij)
    have hadjGM : G_M.Adj (splitMap P K hK₁ hK₂ hdisj hunion (f i))
        (splitMap P K hK₁ hK₂ hdisj hunion (f j)) := by
      rw [hf_split, hf_split]
      exact adj_paramModuleAt_of_lt hGM hS hij
    have hH' : (undirectedModuleGraph D X P').Adj (f i) (f j) :=
      undirectedModuleGraph_isClique_moduleSetOfParam D X P' θ (hf_mem i) (hf_mem j)
        (fun h ↦ hmap_ne (congrArg _ h))
    have hadj' : G_M'.Adj (f i) (f j) := ⟨hH', Or.inr (Or.inr ⟨hmap_ne, hadjGM⟩)⟩
    exact ((isDirectedModuleGraph_iff D X P').mp hGM').2.isTopologicalOrdering_iff_adj_imp_lt.mp
      hS' hadj'
  obtain ⟨hm', hpat⟩ := paramModuleAt_eq_of_bij_strictMono S' f hf_mem hf_surj hf_mono
  refine ⟨hm', fun i ↦ ?_⟩
  rw [hpat i, hf_split]

/-- **Step 2(b)(1)(b) literal counterexample 1 (index order `S'(M_j) < S'(M_i)` at `r=0`)**:
placing `M_j` at rank `0` into `C_θ'` violates `0 ∈ T_θ'`, and connecting `M_j` (`0`) to `M_i` (`1`)
violates `neighbor_lt` (`1 < 0`). -/
theorem step2b_literal_counterexample_zero :
    (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) ∧ ¬ (1 : Fin 2) < 0 := by
  decide

/-- **Step 2(b)(1)(b) literal counterexample 2 (unrestricted neighbor in `T_θ'`)**:
when splitting rank `r = 0` in `T = {0, 1}` into `M_i = 0 ∈ T_θ'`, `M_j = 1 ∈ C_θ'`, and
`T_θ' = {0, 2}`, randomly selecting neighbor `2 ∈ T_θ'` violates `neighbor_lt` (`2 < 1`). -/
theorem step2b_literal_counterexample_neighbor :
    (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) ∧ ¬ (2 : Fin 3) < 1 := by
  decide

/-- **Step 2(b) repaired decision modification** (`main.tex:377-385`): splits rank `r : Fin m`
into adjacent ranks `(r.1, r.1 + 1) : Fin (m + 1)` cleanly covering Case 1(a) (`T → T × T`),
repaired Case 1(b) (`T → T × C` with `parent1b < r + 1`), and Case 2 (`C → C × C` with
`parent2 < r`), while updating `keepIdx` via `splitShift`. -/
noncomputable def splitParamDecision {m : ℕ} [NeZero m] (d : ParamDecision m) (r : Fin m)
    (mode1a : Bool) (wireSecond : Fin m → Bool) (keepSecond : Bool) (firstKeepsOld : Bool)
    (parent1b : Fin (m + 1)) (parent2 : Fin m) : ParamDecision (m + 1) :=
  if hrT : r ∈ d.updateVerts then
    if mode1a then
      let T' : Finset (Fin (m + 1)) :=
        insert ⟨r.1 + 1, by omega⟩ (d.updateVerts.image (splitShift r))
      let h0' : (0 : Fin (m + 1)) ∈ T' :=
        Finset.mem_insert_of_mem (splitShift_zero r ▸ Finset.mem_image_of_mem _ d.zero_mem)
      let keep' : Fin (m + 1) :=
        if d.keepIdx = r ∧ keepSecond then ⟨r.1 + 1, by omega⟩ else splitShift r d.keepIdx
      let hkeep' : keep' ∈ T' := by
        dsimp only [keep']; split_ifs
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ d.keepIdx_mem)
      mkParamDecision T' h0' keep' hkeep' fun u hu ↦ by
        have hu_ne1 : u.1 ≠ r.1 + 1 := fun h ↦ Finset.mem_compl.mp hu
          (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
        let a := contractIdx r.1 (by omega : r.1 + 1 < m + 1) u
        have hau : splitShift r a = u := splitShift_contractIdx_of_ne r hu_ne1
        have haC : a ∈ d.condVerts := by
          rw [d.condVerts_eq_compl, Finset.mem_compl]
          intro hmem
          apply Finset.mem_compl.mp hu
          exact Finset.mem_insert_of_mem (hau ▸ Finset.mem_image_of_mem _ hmem)
        let s := (d.condSource haC).1.1
        have hsT : s ∈ d.updateVerts := (d.condSource haC).1.2
        have hslt : s < a := (d.condSource haC).2
        by_cases hsr : s = r
        · by_cases hw : wireSecond a
          · have hr1_lt : ⟨r.1 + 1, by omega⟩ < u := by
              have hlt' : splitShift r s < splitShift r a := splitShift_strictMono r hslt
              rw [hau, hsr, splitShift_self] at hlt'
              exact Fin.lt_def.mpr (by
                have hlt'' : r.1 < u.1 := Fin.lt_def.mp hlt'
                change r.1 + 1 < u.1; omega)
            exact ⟨⟨r.1 + 1, by omega⟩, Finset.mem_insert_self _ _, hr1_lt⟩
          · have hs_lt : splitShift r s < u := by
              rw [← hau]; exact splitShift_strictMono r hslt
            exact ⟨splitShift r s, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hsT), hs_lt⟩
        · have hs_lt : splitShift r s < u := by
            rw [← hau]; exact splitShift_strictMono r hslt
          exact ⟨splitShift r s, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hsT), hs_lt⟩
    else
      let T' : Finset (Fin (m + 1)) := d.updateVerts.image (splitShift r)
      let h0' : (0 : Fin (m + 1)) ∈ T' :=
        splitShift_zero r ▸ Finset.mem_image_of_mem _ d.zero_mem
      let keep' : Fin (m + 1) := splitShift r d.keepIdx
      let hkeep' : keep' ∈ T' := Finset.mem_image_of_mem _ d.keepIdx_mem
      mkParamDecision T' h0' keep' hkeep' fun u hu ↦ by
        by_cases hu_eq : u.1 = r.1 + 1
        · by_cases hp : parent1b ∈ T' ∧ parent1b.1 < r.1 + 1
          · exact ⟨parent1b, hp.1, Fin.lt_def.mpr (by omega)⟩
          · refine ⟨⟨r.1, by omega⟩, ?_, Fin.lt_def.mpr (by change r.1 < u.1; omega)⟩
            exact splitShift_self r ▸ Finset.mem_image_of_mem _ hrT
        · let a := contractIdx r.1 (by omega : r.1 + 1 < m + 1) u
          have hau : splitShift r a = u := splitShift_contractIdx_of_ne r hu_eq
          have haC : a ∈ d.condVerts := by
            rw [d.condVerts_eq_compl, Finset.mem_compl]
            intro hmem
            apply Finset.mem_compl.mp hu
            exact hau ▸ Finset.mem_image_of_mem _ hmem
          let s := (d.condSource haC).1.1
          have hsT : s ∈ d.updateVerts := (d.condSource haC).1.2
          have hslt : splitShift r s < u := by
            rw [← hau]; exact splitShift_strictMono r (d.condSource haC).2
          exact ⟨splitShift r s, Finset.mem_image_of_mem _ hsT, hslt⟩
  else
    have hrC : r ∈ d.condVerts := by rw [d.condVerts_eq_compl, Finset.mem_compl]; exact hrT
    let s₀ := (d.condSource hrC).1.1
    have hs₀T : s₀ ∈ d.updateVerts := (d.condSource hrC).1.2
    have hs₀_lt : s₀ < r := (d.condSource hrC).2
    let T' : Finset (Fin (m + 1)) := d.updateVerts.image (splitShift r)
    let h0' : (0 : Fin (m + 1)) ∈ T' :=
      splitShift_zero r ▸ Finset.mem_image_of_mem _ d.zero_mem
    let keep' : Fin (m + 1) := splitShift r d.keepIdx
    let hkeep' : keep' ∈ T' := Finset.mem_image_of_mem _ d.keepIdx_mem
    mkParamDecision T' h0' keep' hkeep' fun u hu ↦ by
      by_cases hu0 : u.1 = r.1
      · let choice := if firstKeepsOld then s₀
          else if h2 : parent2 ∈ d.updateVerts ∧ parent2 < r then parent2 else s₀
        have hcT : choice ∈ d.updateVerts := by
          dsimp only [choice]; split_ifs with hf h2
          · exact hs₀T
          · exact h2.1
          · exact hs₀T
        have hclt : choice < r := by
          dsimp only [choice]; split_ifs with hf h2
          · exact hs₀_lt
          · exact h2.2
          · exact hs₀_lt
        have hlt_u : splitShift r choice < u := by
          have h1 : splitShift r choice < splitShift r r := splitShift_strictMono r hclt
          rw [splitShift_self] at h1
          exact Fin.lt_def.mpr (by
            have h1' : (splitShift r choice).1 < r.1 := Fin.lt_def.mp h1
            omega)
        exact ⟨splitShift r choice, Finset.mem_image_of_mem _ hcT, hlt_u⟩
      · by_cases hu1 : u.1 = r.1 + 1
        · let choice := if !firstKeepsOld then s₀
            else if h2 : parent2 ∈ d.updateVerts ∧ parent2 < r then parent2 else s₀
          have hcT : choice ∈ d.updateVerts := by
            dsimp only [choice]; split_ifs with hf h2
            · exact hs₀T
            · exact h2.1
            · exact hs₀T
          have hclt : choice < r := by
            dsimp only [choice]; split_ifs with hf h2
            · exact hs₀_lt
            · exact h2.2
            · exact hs₀_lt
          have hlt_u : splitShift r choice < u := by
            have h1 : splitShift r choice < splitShift r r := splitShift_strictMono r hclt
            rw [splitShift_self] at h1
            exact Fin.lt_def.mpr (by
              have h1' : (splitShift r choice).1 < r.1 := Fin.lt_def.mp h1
              omega)
          exact ⟨splitShift r choice, Finset.mem_image_of_mem _ hcT, hlt_u⟩
        · let a := contractIdx r.1 (by omega : r.1 + 1 < m + 1) u
          have hau : splitShift r a = u := splitShift_contractIdx_of_ne r hu1
          have haC : a ∈ d.condVerts := by
            rw [d.condVerts_eq_compl, Finset.mem_compl]
            intro hmem
            apply Finset.mem_compl.mp hu
            exact hau ▸ Finset.mem_image_of_mem _ hmem
          let s := (d.condSource haC).1.1
          have hsT : s ∈ d.updateVerts := (d.condSource haC).1.2
          have hslt : splitShift r s < u := by
            rw [← hau]; exact splitShift_strictMono r (d.condSource haC).2
          exact ⟨splitShift r s, Finset.mem_image_of_mem _ hsT, hslt⟩

private def castSplitDecisionByCard {m n : ℕ} [NeZero m] [NeZero n] (h : m = n)
    (d : ParamDecision m) : ParamDecision n := by
  subst h; exact d

/-- **Split decision set** (`main.tex:377-385`): modifies `d` via `splitParamDecision` for
every `θ` appearing in both `K₁` and `K₂`, and preserves `d` unchanged otherwise. -/
noncomputable def splitDecisionSet {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {G_M : Digraph P.parts} (hGM : IsDirectedModuleGraph D X P G_M)
    {S : Fin (Fintype.card P.parts) ≃ P.parts} (hS : G_M.IsTopologicalOrdering S)
    {K : P.parts} {K₁ K₂ : Finset V} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1) (leftBeforeRight : Bool)
    {S' : Fin (Fintype.card (splitPartition P K hK₁ hK₂ hdisj hunion).parts) ≃
      (splitPartition P K hK₁ hK₂ hdisj hunion).parts}
    (hS' : (splitDigraph D X P G_M K hK₁ hK₂ hdisj hunion leftBeforeRight).IsTopologicalOrdering S')
    (𝒟 : DecisionSet D X P)
    (mode1a : V → Bool) (wireSecond : ∀ θ, Fin (moduleSetOfParam D X P θ).card → Bool)
    (keepSecond firstKeepsOld : V → Bool)
    (parent1b : ∀ θ, Fin ((moduleSetOfParam D X P θ).card + 1))
    (parent2 : ∀ θ, Fin (max (moduleSetOfParam D X P θ).card 1)) :
    DecisionSet D X (splitPartition P K hK₁ hK₂ hdisj hunion) := by
  classical
  exact fun θ hθX hne' ↦
    if hboth : θ ∈ moduleVertices D X K₁ ∧ θ ∈ moduleVertices D X K₂ then
      have hθK : K ∈ moduleSetOfParam D X P θ :=
        mem_moduleSetOfParam_iff.mpr ((moduleVertices_split_union D P K hunion) ▸ Or.inl hboth.1)
      let _ : NeZero (moduleSetOfParam D X P θ).card := moduleSetOfParam_neZero_of_mem
        (mem_moduleSetOfParam_iff.mp hθK)
      let r := paramModuleRank D X P S θ hθK
      let hm' := (split_ranks_adjacent_of_both_mem hGM hS hK₁ hK₂ hdisj hunion leftBeforeRight
        hS' hboth.1 hboth.2).choose
      castSplitDecisionByCard hm'
        (splitParamDecision (𝒟 θ hθX) r (mode1a θ) (wireSecond θ) (keepSecond θ)
          (firstKeepsOld θ) (parent1b θ)
          (Fin.cast (Nat.max_eq_left (Finset.card_pos.mpr ⟨K, hθK⟩)) (parent2 θ)))
    else
      let _ : NeZero (moduleSetOfParam D X P θ).card := by
        have hpos : 0 < (moduleSetOfParam D X (splitPartition P K hK₁ hK₂ hdisj hunion) θ).card :=
          Nat.pos_of_ne_zero hne'.out
        obtain ⟨U, hU⟩ := Finset.card_pos.mp hpos
        have hUM : θ ∈ moduleVertices D X U.1 := mem_moduleSetOfParam_iff.mp hU
        have hSM := moduleVertices_splitMap_subset D P K hK₁ hK₂ hdisj hunion U hUM
        exact moduleSetOfParam_neZero_of_mem hSM
      let hm' := (split_ranks_preserved_of_one_mem hGM hS hK₁ hK₂ hdisj hunion leftBeforeRight
        hS' hboth).choose
      castSplitDecisionByCard hm' (𝒟 θ hθX)

end StepTwoSplit

section StepTwoSplitWalk

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Step 2(b) walk transition** (`main.tex:376-385`): given a compatible topological ordering `S'`
of `splitDigraph`, produces the new `CutWalkPoint` on `splitPartition`. -/
noncomputable def splitCutWalkPoint {D : Digraph V} {X : Finset V} (s : CutWalkPoint D X)
    (K : s.partition.parts) {K₁ K₂ : Finset V} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1) (leftBeforeRight : Bool)
    (S' : Fin (Fintype.card (splitPartition s.partition K hK₁ hK₂ hdisj hunion).parts) ≃
      (splitPartition s.partition K hK₁ hK₂ hdisj hunion).parts)
    (hS' : (splitDigraph D X s.partition s.dirGraph K hK₁ hK₂ hdisj hunion
      leftBeforeRight).IsTopologicalOrdering S')
    (mode1a : V → Bool) (wireSecond : ∀ θ, Fin (moduleSetOfParam D X s.partition θ).card → Bool)
    (keepSecond firstKeepsOld : V → Bool)
    (parent1b : ∀ θ, Fin ((moduleSetOfParam D X s.partition θ).card + 1))
    (parent2 : ∀ θ, Fin (max (moduleSetOfParam D X s.partition θ).card 1)) : CutWalkPoint D X where
  partition := splitPartition s.partition K hK₁ hK₂ hdisj hunion
  dirGraph := splitDigraph D X s.partition s.dirGraph K hK₁ hK₂ hdisj hunion leftBeforeRight
  isDirected := isDirectedModuleGraph_splitDigraph s.isDirected hK₁ hK₂ hdisj hunion
    leftBeforeRight hS'
  ordering := S'
  isTopological := hS'
  decisionSet := splitDecisionSet s.isDirected s.isTopological hK₁ hK₂ hdisj hunion
    leftBeforeRight hS' s.decisionSet mode1a wireSecond keepSecond firstKeepsOld parent1b parent2

@[simp] theorem splitCutWalkPoint_partition {D : Digraph V} {X : Finset V}
    (s : CutWalkPoint D X) (K : s.partition.parts) {K₁ K₂ : Finset V}
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) (hdisj : Disjoint K₁ K₂)
    (hunion : K₁ ∪ K₂ = K.1) (leftBeforeRight : Bool)
    (S' : Fin (Fintype.card (splitPartition s.partition K hK₁ hK₂ hdisj hunion).parts) ≃
      (splitPartition s.partition K hK₁ hK₂ hdisj hunion).parts)
    (hS' : (splitDigraph D X s.partition s.dirGraph K hK₁ hK₂ hdisj hunion
      leftBeforeRight).IsTopologicalOrdering S')
    (mode1a : V → Bool) (wireSecond : ∀ θ, Fin (moduleSetOfParam D X s.partition θ).card → Bool)
    (keepSecond firstKeepsOld : V → Bool)
    (parent1b : ∀ θ, Fin ((moduleSetOfParam D X s.partition θ).card + 1))
    (parent2 : ∀ θ, Fin (max (moduleSetOfParam D X s.partition θ).card 1)) :
    (splitCutWalkPoint s K hK₁ hK₂ hdisj hunion leftBeforeRight S' hS' mode1a wireSecond
      keepSecond firstKeepsOld parent1b parent2).partition =
      splitPartition s.partition K hK₁ hK₂ hdisj hunion := by rfl

/-- **Proposition (`\label{decisionwelldefined}`, Step 2(b) part)** (`main.tex:399-401, 418`):
splitting a module with a compatible topological ordering `S'` yields a valid posterior in
`CutPosteriorSpace D X (splitPartition ...) (splitDigraph ...)`. -/
theorem decisionwelldefined_split {D : Digraph V} {X : Finset V} (s : CutWalkPoint D X)
    (K : s.partition.parts) {K₁ K₂ : Finset V} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1) (leftBeforeRight : Bool)
    (S' : Fin (Fintype.card (splitPartition s.partition K hK₁ hK₂ hdisj hunion).parts) ≃
      (splitPartition s.partition K hK₁ hK₂ hdisj hunion).parts)
    (hS' : (splitDigraph D X s.partition s.dirGraph K hK₁ hK₂ hdisj hunion
      leftBeforeRight).IsTopologicalOrdering S')
    (mode1a : V → Bool) (wireSecond : ∀ θ, Fin (moduleSetOfParam D X s.partition θ).card → Bool)
    (keepSecond firstKeepsOld : V → Bool)
    (parent1b : ∀ θ, Fin ((moduleSetOfParam D X s.partition θ).card + 1))
    (parent2 : ∀ θ, Fin (max (moduleSetOfParam D X s.partition θ).card 1)) :
    let s' := splitCutWalkPoint s K hK₁ hK₂ hdisj hunion leftBeforeRight S' hS'
      mode1a wireSecond keepSecond firstKeepsOld parent1b parent2
    s'.posterior ∈ CutPosteriorSpace D X s'.partition s'.dirGraph ∧
      cutPosteriorFactors D X (splitPartition s.partition K hK₁ hK₂ hdisj hunion) S'
        (splitDecisionSet s.isDirected s.isTopological hK₁ hK₂ hdisj hunion leftBeforeRight hS'
          s.decisionSet mode1a wireSecond keepSecond firstKeepsOld parent1b parent2) ∈
        CutPosteriorSpace D X (splitPartition s.partition K hK₁ hK₂ hdisj hunion)
          (splitDigraph D X s.partition s.dirGraph K hK₁ hK₂ hdisj hunion leftBeforeRight) :=
  ⟨(splitCutWalkPoint s K hK₁ hK₂ hdisj hunion leftBeforeRight S' hS'
      mode1a wireSecond keepSecond firstKeepsOld parent1b parent2).posterior_mem,
    mem_cutPosteriorSpace_iff.mpr ⟨S', _, hS', rfl⟩⟩

/-- **Combined Proposition (`\label{decisionwelldefined}`, `main.tex:399-401`)**:
both Step 2(a) merging (`decisionwelldefined_merge`) and Step 2(b) splitting
(`decisionwelldefined_split`) produce valid walk points `(G_M', S', \mathcal{D}')` giving a
posterior in the corresponding `CutPosteriorSpace`. -/
theorem decisionwelldefined {D : Digraph V} {X : Finset V} (s : CutWalkPoint D X) :
    (∀ {A B : s.partition.parts} (hne : A ≠ B)
      (hacyc : (contractDigraph s.dirGraph hne).IsAcyclic)
      (S' : Fin (Fintype.card (mergePartition s.partition hne).parts) ≃
        (mergePartition s.partition hne).parts)
      (hS' : (contractDigraph s.dirGraph hne).IsTopologicalOrdering S')
      (keepFirst : V → Bool),
      let s' := mergeCutWalkPoint s hne hacyc S' hS' keepFirst
      s'.posterior ∈ CutPosteriorSpace D X s'.partition s'.dirGraph ∧
        cutPosteriorFactors D X (mergePartition s.partition hne) S'
          (mergeDecisionSet s.isDirected s.isTopological hne hacyc s.decisionSet keepFirst) ∈
          CutPosteriorSpace D X (mergePartition s.partition hne)
            (contractDigraph s.dirGraph hne)) ∧
    (∀ (K : s.partition.parts) {K₁ K₂ : Finset V} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
      (hdisj : Disjoint K₁ K₂) (hunion : K₁ ∪ K₂ = K.1) (leftBeforeRight : Bool)
      (S' : Fin (Fintype.card (splitPartition s.partition K hK₁ hK₂ hdisj hunion).parts) ≃
        (splitPartition s.partition K hK₁ hK₂ hdisj hunion).parts)
      (hS' : (splitDigraph D X s.partition s.dirGraph K hK₁ hK₂ hdisj hunion
        leftBeforeRight).IsTopologicalOrdering S')
      (mode1a : V → Bool) (wireSecond : ∀ θ, Fin (moduleSetOfParam D X s.partition θ).card → Bool)
      (keepSecond firstKeepsOld : V → Bool)
      (parent1b : ∀ θ, Fin ((moduleSetOfParam D X s.partition θ).card + 1))
      (parent2 : ∀ θ, Fin (max (moduleSetOfParam D X s.partition θ).card 1)),
      let s' := splitCutWalkPoint s K hK₁ hK₂ hdisj hunion leftBeforeRight S' hS'
        mode1a wireSecond keepSecond firstKeepsOld parent1b parent2
      s'.posterior ∈ CutPosteriorSpace D X s'.partition s'.dirGraph ∧
        cutPosteriorFactors D X (splitPartition s.partition K hK₁ hK₂ hdisj hunion) S'
          (splitDecisionSet s.isDirected s.isTopological hK₁ hK₂ hdisj hunion leftBeforeRight hS'
            s.decisionSet mode1a wireSecond keepSecond firstKeepsOld parent1b parent2) ∈
          CutPosteriorSpace D X (splitPartition s.partition K hK₁ hK₂ hdisj hunion)
            (splitDigraph D X s.partition s.dirGraph K hK₁ hK₂ hdisj hunion leftBeforeRight)) :=
  ⟨fun {_A _B} hne hacyc S' hS' keepFirst ↦ decisionwelldefined_merge s hne hacyc S' hS' keepFirst,
   fun K {_K₁ _K₂} hK₁ hK₂ hdisj hunion leftBeforeRight S' hS' mode1a wireSecond keepSecond
     firstKeepsOld parent1b parent2 ↦
     decisionwelldefined_split s K hK₁ hK₂ hdisj hunion leftBeforeRight S' hS' mode1a wireSecond
       keepSecond firstKeepsOld parent1b parent2⟩

end StepTwoSplitWalk

end Papers.arxiv_2311_05248

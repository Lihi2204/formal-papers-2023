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

public import Papers.arxiv_2311_05248.RandomWalkStep1

/-!
# Random Walk Step 2(a): Module Merging and Well-Definedness

This module formalizes Definition 6 Step 2(a) (`\label{randomwalk}`, `main.tex:369-375`) and the
merge half of Proposition `\label{decisionwelldefined}` (`main.tex:399-401, 417`) of Tianjin Li,
*A General Space of Belief Updates for Model Misspecification in Bayesian Networks*
(`arXiv:2311.05248v1`). Module splitting (Step 2(b)) is formalized in
`Papers.«arxiv-2311.05248».RandomWalk`.

## Main declarations

- `Papers.«arxiv-2311.05248».mkParamDecision`,
  `Papers.«arxiv-2311.05248».paramModuleAt_eq_of_bij_strictMono`: decision builder and strict
  order characterization for `paramModuleAt`.
- `Papers.«arxiv-2311.05248».mergePartition`, `Papers.«arxiv-2311.05248».mergeMap`,
  `Papers.«arxiv-2311.05248».contractDigraph`,
  `Papers.«arxiv-2311.05248».isDirectedModuleGraph_contractDigraph`: merging two adjacent modules
  and contracting the directed module graph `G_M`.
- `Papers.«arxiv-2311.05248».merge_ranks_adjacent_of_both_mem`,
  `Papers.«arxiv-2311.05248».merge_ranks_preserved_of_not_both`: rank adjacency (`r, r+1`) and
  single-module rank preservation (`main.tex:417`).
- `Papers.«arxiv-2311.05248».mergeParamDecision`,
  `Papers.«arxiv-2311.05248».mergeCutWalkPoint`,
  `Papers.«arxiv-2311.05248».decisionwelldefined_merge`,
  `Papers.«arxiv-2311.05248».step2a_literal_keepIdx_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2311.05248v1`):
  - Definition 6 Step 2(a) (`main.tex:369-375`): `mergePartition`, `contractDigraph`,
    `mergeParamDecision`
  - Proposition (`\label{decisionwelldefined}`, `main.tex:399-401, 417`):
    `decisionwelldefined_merge`

## Formalization notes

Step 2(a) (`main.tex:371-375`) specifies how `D_θ` is modified into `D_θ'` across the three cases
(`T × T`, `C × C`, `T × C`) and concludes *"Keeping other decisions the same"* without specifying
how `x_θ` (`keepIdx`) shifts when indices collapse or when Case 3 removes a `C`-vertex whose
partner in `T` holds `x_θ`. `step2a_literal_keepIdx_counterexample` proves that an unshifted
`keepIdx` can fall out of bounds, while `mergeParamDecision` repairs this by mapping `keepIdx`
through `contractIdx`.
-/

public section

namespace Papers.arxiv_2311_05248

section SharedDecisionAndOrderTools

/-- Construct a `ParamDecision m` directly from `T : Finset (Fin m)` (`0 ∈ T`), `keep ∈ T`, and a
strictly earlier parent in `T` for every vertex `i ∈ Tᶜ`. -/
def mkParamDecision {m : ℕ} [NeZero m] (T : Finset (Fin m)) (h0 : (0 : Fin m) ∈ T)
    (keep : Fin m) (hkeep : keep ∈ T)
    (parent : ∀ i : Fin m, i ∈ Tᶜ → {j : Fin m // j ∈ T ∧ j < i}) : ParamDecision m where
  graph :=
    { Adj := fun a b ↦
        (∃ ha : a ∈ Tᶜ, (parent a ha).1 = b) ∨ (∃ hb : b ∈ Tᶜ, (parent b hb).1 = a)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun a h ↦ by
        rcases h with ⟨ha, heq⟩ | ⟨ha, heq⟩
        · exact Finset.mem_compl.mp ha (heq ▸ (parent a ha).2.1)
        · exact Finset.mem_compl.mp ha (heq ▸ (parent a ha).2.1)⟩ }
  updateVerts := T
  condVerts := Tᶜ
  keepIdx := keep
  isBipartiteWith :=
    { disjoint := by rw [Finset.coe_compl]; exact disjoint_compl_right
      mem_of_adj := fun {a b} hab ↦ by
        rcases hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
        · exact Or.inr ⟨ha, (parent a ha).2.1⟩
        · exact Or.inl ⟨(parent b hb).2.1, hb⟩ }
  disjoint_verts := disjoint_compl_right
  union_eq_univ := Finset.union_compl T
  zero_mem := h0
  keepIdx_mem := hkeep
  unique_neighbor := fun i hi ↦ by
    refine ⟨(parent i hi).1, Or.inl ⟨hi, rfl⟩, fun w hw ↦ ?_⟩
    rcases hw with ⟨_, rfl⟩ | ⟨hwC, hwi⟩
    · rfl
    · exact absurd (hwi ▸ (parent w hwC).2.1) (Finset.mem_compl.mp hi)
  neighbor_lt := fun i hi w hw ↦ by
    rcases hw with ⟨_, rfl⟩ | ⟨hwC, hwi⟩
    · exact (parent i hi).2.2
    · exact absurd (hwi ▸ (parent w hwC).2.1) (Finset.mem_compl.mp hi)

@[simp] theorem mkParamDecision_updateVerts {m : ℕ} [NeZero m] (T : Finset (Fin m))
    (h0 : (0 : Fin m) ∈ T) (keep : Fin m) (hkeep : keep ∈ T)
    (parent : ∀ i : Fin m, i ∈ Tᶜ → {j : Fin m // j ∈ T ∧ j < i}) :
    (mkParamDecision T h0 keep hkeep parent).updateVerts = T := by rfl

theorem mkParamDecision_condVerts {m : ℕ} [NeZero m] (T : Finset (Fin m))
    (h0 : (0 : Fin m) ∈ T) (keep : Fin m) (hkeep : keep ∈ T)
    (parent : ∀ i : Fin m, i ∈ Tᶜ → {j : Fin m // j ∈ T ∧ j < i}) :
    (mkParamDecision T h0 keep hkeep parent).condVerts = Tᶜ := by rfl

@[simp] theorem mkParamDecision_keepIdx {m : ℕ} [NeZero m] (T : Finset (Fin m))
    (h0 : (0 : Fin m) ∈ T) (keep : Fin m) (hkeep : keep ∈ T)
    (parent : ∀ i : Fin m, i ∈ Tᶜ → {j : Fin m // j ∈ T ∧ j < i}) :
    (mkParamDecision T h0 keep hkeep parent).keepIdx = keep := by rfl

private lemma strictMono_equiv_eq_id {n : ℕ} (σ : Fin n ≃ Fin n)
    (hσ : ∀ ⦃i j : Fin n⦄, i < j → σ i < σ j) (i : Fin n) : σ i = i := by
  have hle : ∀ (τ : Fin n ≃ Fin n), (∀ ⦃a b : Fin n⦄, a < b → τ a < τ b) →
      ∀ k (hk : k < n), k ≤ (τ ⟨k, hk⟩ : ℕ) := by
    intro τ hτ k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hlt : τ ⟨k, hk'⟩ < τ ⟨k + 1, hk⟩ := hτ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk') hlt)
  have hsymm : ∀ ⦃a b : Fin n⦄, a < b → σ.symm a < σ.symm b := by
    intro a b hab
    by_contra hnot
    rw [not_lt] at hnot
    rcases lt_or_eq_of_le hnot with hlt | heq
    · have h1 := hσ hlt
      simp only [Equiv.apply_symm_apply] at h1
      exact absurd h1 (not_lt_of_gt hab)
    · have h1 := σ.symm.injective heq
      subst h1
      exact lt_irrefl _ hab
  have h1 : (i : ℕ) ≤ (σ i : ℕ) := hle σ hσ i.1 i.2
  have h2 : (σ i : ℕ) ≤ (σ.symm (σ i) : ℕ) := hle σ.symm hsymm (σ i).1 (σ i).2
  rw [σ.symm_apply_apply] at h2
  exact Fin.ext (le_antisymm h2 h1)

/-- Any strictly `S.symm`-monotone enumeration `f : Fin k → P.parts` surjecting onto
`moduleSetOfParam D X P θ` forces `k = (moduleSetOfParam D X P θ).card` and coincides with
`paramModuleAt D X P S θ`. -/
theorem paramModuleAt_eq_of_bij_strictMono {V : Type*} [DecidableEq V]
    {D : Digraph V} {X : Finset V} {P : Finpartition X}
    (S : Fin (Fintype.card P.parts) ≃ P.parts) {θ : V} {k : ℕ} (f : Fin k → P.parts)
    (hmem : ∀ i : Fin k, f i ∈ moduleSetOfParam D X P θ)
    (hsurj : ∀ B ∈ moduleSetOfParam D X P θ, ∃ i : Fin k, f i = B)
    (hmono : ∀ ⦃i j : Fin k⦄, i < j → S.symm (f i) < S.symm (f j)) :
    ∃ hk : k = (moduleSetOfParam D X P θ).card,
      ∀ i : Fin k, paramModuleAt D X P S θ (Fin.cast hk i) = f i := by
  let m := (moduleSetOfParam D X P θ).card
  let g : Fin k → Fin m := fun i ↦ paramModuleRank D X P S θ (hmem i)
  have hg_mono : ∀ ⦃i j : Fin k⦄, i < j → g i < g j := by
    intro i j hij
    have hlt : S.symm (f i) < S.symm (f j) := hmono hij
    have h1 : f i = paramModuleAt D X P S θ (g i) := (paramModuleAt_paramModuleRank (hmem i)).symm
    have h2 : f j = paramModuleAt D X P S θ (g j) := (paramModuleAt_paramModuleRank (hmem j)).symm
    rw [h1, h2] at hlt
    exact (paramModuleAt_strictMono D X P S θ).mpr hlt
  have hg_inj : Function.Injective g := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (ne_of_lt (hg_mono hlt))
    · rfl
    · exact absurd hij.symm (ne_of_lt (hg_mono hgt))
  have hg_surj : Function.Surjective g := by
    intro y
    obtain ⟨i, hi⟩ := hsurj (paramModuleAt D X P S θ y) (paramModuleAt_mem D X P S θ y)
    refine ⟨i, paramModuleAt_injective D X P S θ ?_⟩
    exact (paramModuleAt_paramModuleRank (hmem i)).trans hi
  let e : Fin k ≃ Fin m := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
  have hk : k = m := by simpa [Fintype.card_fin] using Fintype.card_congr e
  refine ⟨hk, fun i ↦ ?_⟩
  let τ : Fin m ≃ Fin m := (Fin.castOrderIso hk).toEquiv.symm.trans e
  have hτ : ∀ ⦃a b : Fin m⦄, a < b → τ a < τ b := by
    intro a b hab
    exact hg_mono ((Fin.castOrderIso hk).symm.lt_iff_lt.mpr hab)
  have hid := strictMono_equiv_eq_id τ hτ (Fin.cast hk i)
  have hgi : g i = τ (Fin.cast hk i) := by
    dsimp only [τ, Equiv.trans_apply, OrderIso.toEquiv_symm]
    change e ((Fin.castOrderIso hk).symm (Fin.castOrderIso hk i)) = e i
    rw [OrderIso.symm_apply_apply]
  have hcast : g i = Fin.cast hk i := hgi.trans hid
  rw [← hcast]
  exact paramModuleAt_paramModuleRank (hmem i)

/-- Index contraction mapping `{r, r + 1} ⊆ Fin m` to `r : Fin (m - 1)`. -/
def contractIdx {m : ℕ} (r : ℕ) (hr : r + 1 < m) (i : Fin m) : Fin (m - 1) :=
  if h : i.1 ≤ r then ⟨i.1, by omega⟩ else ⟨i.1 - 1, by omega⟩

/-- Definitional unfolding of `contractIdx`. -/
lemma contractIdx_def {m : ℕ} (r : ℕ) (hr : r + 1 < m) (i : Fin m) :
    contractIdx r hr i =
      if _h : i.1 ≤ r then ⟨i.1, by omega⟩ else ⟨i.1 - 1, by omega⟩ := by rfl

/-- Right inverse to `contractIdx` away from the contracted slot `r`. -/
def uncontractIdx {m : ℕ} (r : ℕ) (hr : r + 1 < m) (u : Fin (m - 1)) (_hu : u.1 ≠ r) : Fin m :=
  if h : u.1 < r then ⟨u.1, by omega⟩ else ⟨u.1 + 1, by omega⟩

/-- Order-preserving embedding `Fin (m - 1) ↪ Fin m` skipping `drop : Fin m`. -/
def skipIdx {m : ℕ} (drop : Fin m) (u : Fin (m - 1)) : Fin m :=
  if h : u.1 < drop.1 then ⟨u.1, by omega⟩ else ⟨u.1 + 1, by omega⟩

theorem contractIdx_monotone {m : ℕ} (r : ℕ) (hr : r + 1 < m) :
    Monotone (contractIdx r hr) := by
  intro a b hab
  dsimp only [contractIdx]
  split_ifs <;> exact Fin.le_def.mpr (by dsimp only; omega)

theorem contractIdx_uncontractIdx {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (u : Fin (m - 1)) (hu : u.1 ≠ r) :
    contractIdx r hr (uncontractIdx r hr u hu) = u := by
  dsimp only [uncontractIdx, contractIdx]
  by_cases hlt : u.1 < r
  · rw [dite_eq_left hlt, dite_eq_left (by exact le_of_lt hlt)]
  · have hge : ¬ (⟨u.1 + 1, by omega⟩ : Fin m).1 ≤ r := by
      change ¬ u.1 + 1 ≤ r; omega
    rw [dite_eq_right hlt, dite_eq_right hge]
    exact Fin.ext (by change u.1 + 1 - 1 = u.1; omega)

theorem contractIdx_eq_iff {m : ℕ} (r : ℕ) (hr : r + 1 < m) (i j : Fin m) :
    contractIdx r hr i = contractIdx r hr j ↔
      i = j ∨ (i.1 = r ∧ j.1 = r + 1) ∨ (i.1 = r + 1 ∧ j.1 = r) := by
  dsimp only [contractIdx]
  constructor
  · intro heq
    have hval := congrArg Fin.val heq
    split_ifs at hval <;> dsimp only at hval <;>
      first | exact Or.inl (Fin.ext (by omega)) |
        exact Or.inr (Or.inl ⟨by omega, by omega⟩) |
        exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rintro (rfl | ⟨hi, hj⟩ | ⟨hi, hj⟩)
    · rfl
    · split_ifs <;> exact Fin.ext (by dsimp only; omega)
    · split_ifs <;> exact Fin.ext (by dsimp only; omega)

theorem skipIdx_strictMono {m : ℕ} (drop : Fin m) : StrictMono (skipIdx drop) := by
  intro a b hab
  dsimp only [skipIdx]
  split_ifs <;> exact Fin.lt_def.mpr (by dsimp only; omega)

theorem skipIdx_ne {m : ℕ} (drop : Fin m) (u : Fin (m - 1)) : skipIdx drop u ≠ drop := by
  dsimp only [skipIdx]
  split_ifs <;> exact Fin.ext_iff.not.mpr (by dsimp only; omega)

end SharedDecisionAndOrderTools

section StepTwoMerge

variable {V : Type*} [DecidableEq V]

/-- **Merged partition** (`main.tex:369`): combines distinct blocks `A, B : P.parts` into
`A.1 ∪ B.1` while keeping every other block unchanged. -/
def mergePartition {X : Finset V} (P : Finpartition X) {A B : P.parts} (_hne : A ≠ B) :
    Finpartition X :=
  Finpartition.ofExistsUnique (insert (A.1 ∪ B.1) ((P.parts.erase A.1).erase B.1))
    (fun C hC ↦ by
      rcases Finset.mem_insert.mp hC with rfl | hC'
      · exact Finset.union_subset (P.le A.2) (P.le B.2)
      · exact P.le (Finset.erase_subset _ _ (Finset.erase_subset _ _ hC')))
    (fun x hx ↦ by
      obtain ⟨C, hCp, hxC⟩ := P.exists_mem hx
      by_cases hCA : C = A.1
      · refine ⟨A.1 ∪ B.1, ⟨Finset.mem_insert_self _ _,
          Finset.mem_union_left B.1 (hCA ▸ hxC)⟩, fun D ⟨hD, hxD⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp hD with rfl | hD'
        · rfl
        · have hDp := Finset.erase_subset _ _ (Finset.erase_subset _ _ hD')
          have hDA : D ≠ A.1 := Finset.ne_of_mem_erase (Finset.erase_subset _ _ hD')
          exact absurd hxD (Finset.disjoint_left.mp (P.disjoint A.2 hDp hDA.symm) (hCA ▸ hxC))
      · by_cases hCB : C = B.1
        · refine ⟨A.1 ∪ B.1, ⟨Finset.mem_insert_self _ _,
            Finset.mem_union_right A.1 (hCB ▸ hxC)⟩, fun D ⟨hD, hxD⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp hD with rfl | hD'
          · rfl
          · have hDp := Finset.erase_subset _ _ (Finset.erase_subset _ _ hD')
            have hDB : D ≠ B.1 := Finset.ne_of_mem_erase hD'
            exact absurd hxD (Finset.disjoint_left.mp (P.disjoint B.2 hDp hDB.symm) (hCB ▸ hxC))
        · refine ⟨C, ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨hCB, Finset.mem_erase.mpr ⟨hCA, hCp⟩⟩), hxC⟩, fun D ⟨hD, hxD⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp hD with rfl | hD'
          · rcases Finset.mem_union.mp hxD with hxA | hxB
            · exact absurd hxA (Finset.disjoint_left.mp (P.disjoint hCp A.2 hCA) hxC)
            · exact absurd hxB (Finset.disjoint_left.mp (P.disjoint hCp B.2 hCB) hxC)
          · have hDp := Finset.erase_subset _ _ (Finset.erase_subset _ _ hD')
            exact P.eq_of_mem_parts hDp hCp hxD hxC)
    (fun h ↦ by
      rcases Finset.mem_insert.mp h with heq | h'
      · obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts A.2
        have ha' : a ∈ (∅ : Finset V) := heq ▸ Finset.mem_union_left B.1 ha
        exact Finset.notMem_empty _ ha'
      · exact P.empty_notMem_parts (Finset.erase_subset _ _ (Finset.erase_subset _ _ h')))

@[simp] theorem mergePartition_parts {X : Finset V} (P : Finpartition X) {A B : P.parts}
    (hne : A ≠ B) :
    (mergePartition P hne).parts = insert (A.1 ∪ B.1) ((P.parts.erase A.1).erase B.1) := by
  rfl

/-- The newly merged block `A.1 ∪ B.1` inside `(mergePartition P hne).parts`. -/
def mergeMergedBlock {X : Finset V} (P : Finpartition X) {A B : P.parts} (hne : A ≠ B) :
    (mergePartition P hne).parts :=
  ⟨A.1 ∪ B.1, by simp⟩

/-- Natural surjection `P.parts → (mergePartition P hne).parts` mapping `A` and `B` to
`mergeMergedBlock` and fixing all other blocks. -/
def mergeMap {X : Finset V} (P : Finpartition X) {A B : P.parts} (hne : A ≠ B)
    (C : P.parts) : (mergePartition P hne).parts :=
  if h : C = A ∨ C = B then mergeMergedBlock P hne
  else
    ⟨C.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨fun hCB ↦ h (Or.inr (Subtype.ext hCB)),
        Finset.mem_erase.mpr ⟨fun hCA ↦ h (Or.inl (Subtype.ext hCA)), C.2⟩⟩)⟩

@[simp] theorem mergeMap_fst {X : Finset V} (P : Finpartition X) {A B : P.parts} (hne : A ≠ B) :
    mergeMap P hne A = mergeMergedBlock P hne := by
  simp [mergeMap]

@[simp] theorem mergeMap_snd {X : Finset V} (P : Finpartition X) {A B : P.parts} (hne : A ≠ B) :
    mergeMap P hne B = mergeMergedBlock P hne := by
  simp [mergeMap]

theorem mergeMap_of_ne {X : Finset V} (P : Finpartition X) {A B C : P.parts} (hne : A ≠ B)
    (hCA : C ≠ A) (hCB : C ≠ B) :
    (mergeMap P hne C).1 = C.1 := by
  dsimp only [mergeMap]
  have h : ¬ (C = A ∨ C = B) := fun h' ↦ h'.elim hCA hCB
  simp only [dite_eq_right h]

theorem mergeMap_ne_merged {X : Finset V} (P : Finpartition X) {A B C : P.parts} (hne : A ≠ B)
    (hCA : C ≠ A) (hCB : C ≠ B) :
    mergeMap P hne C ≠ mergeMergedBlock P hne := by
  intro heq
  have h1 := congrArg Subtype.val heq
  rw [mergeMap_of_ne P hne hCA hCB] at h1
  dsimp only [mergeMergedBlock] at h1
  obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts A.2
  have haC : a ∈ C.1 := h1 ▸ Finset.mem_union_left B.1 ha
  exact Finset.disjoint_left.mp (P.disjoint C.2 A.2 (Subtype.val_injective.ne hCA)) haC ha

theorem mergeMap_injOn {X : Finset V} (P : Finpartition X) {A B : P.parts} (hne : A ≠ B) :
    ∀ {C₁ C₂ : P.parts}, mergeMap P hne C₁ = mergeMap P hne C₂ →
      C₁ = C₂ ∨ (C₁ = A ∧ C₂ = B) ∨ (C₁ = B ∧ C₂ = A) := by
  intro C₁ C₂ heq
  by_cases h1 : C₁ = A ∨ C₁ = B <;> by_cases h2 : C₂ = A ∨ C₂ = B
  · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl rfl
  · rw [not_or] at h2
    have hm1 : mergeMap P hne C₁ = mergeMergedBlock P hne := by
      rcases h1 with rfl | rfl <;> simp
    rw [hm1] at heq
    exact absurd heq.symm (mergeMap_ne_merged P hne h2.1 h2.2)
  · rw [not_or] at h1
    have hm2 : mergeMap P hne C₂ = mergeMergedBlock P hne := by
      rcases h2 with rfl | rfl <;> simp
    rw [hm2] at heq
    exact absurd heq (mergeMap_ne_merged P hne h1.1 h1.2)
  · rw [not_or] at h1 h2
    have hval := congrArg Subtype.val heq
    rw [mergeMap_of_ne P hne h1.1 h1.2, mergeMap_of_ne P hne h2.1 h2.2] at hval
    exact Or.inl (Subtype.ext hval)

theorem exists_mergeMap_eq {X : Finset V} (P : Finpartition X) {A B : P.parts} (hne : A ≠ B)
    (U : (mergePartition P hne).parts) :
    ∃ C : P.parts, mergeMap P hne C = U := by
  have hU : U.1 ∈ insert (A.1 ∪ B.1) ((P.parts.erase A.1).erase B.1) := U.2
  rw [Finset.mem_insert] at hU
  rcases hU with hU | hU
  · exact ⟨A, Subtype.ext (by simp [mergeMergedBlock, hU])⟩
  · have hUp := Finset.erase_subset _ _ (Finset.erase_subset _ _ hU)
    have hUB : U.1 ≠ B.1 := Finset.ne_of_mem_erase hU
    have hUA : U.1 ≠ A.1 := Finset.ne_of_mem_erase (Finset.erase_subset _ _ hU)
    refine ⟨⟨U.1, hUp⟩, Subtype.ext ?_⟩
    exact mergeMap_of_ne P hne (fun h ↦ hUA (congrArg Subtype.val h))
      (fun h ↦ hUB (congrArg Subtype.val h))

theorem moduleVertices_mergeMergedBlock (D : Digraph V) {X : Finset V} (P : Finpartition X)
    {A B : P.parts} (hne : A ≠ B) :
    moduleVertices D X (mergeMergedBlock P hne).1 =
      moduleVertices D X A.1 ∪ moduleVertices D X B.1 :=
  moduleVertices_union D X A.1 B.1

theorem mem_moduleSetOfParam_mergeMap_of_ne {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {A B C : P.parts} (hne : A ≠ B) (hCA : C ≠ A) (hCB : C ≠ B) {θ : V} :
    mergeMap P hne C ∈ moduleSetOfParam D X (mergePartition P hne) θ ↔
      C ∈ moduleSetOfParam D X P θ := by
  rw [mem_moduleSetOfParam_iff, mem_moduleSetOfParam_iff, mergeMap_of_ne P hne hCA hCB]

theorem mem_moduleSetOfParam_merged_iff {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {A B : P.parts} (hne : A ≠ B) {θ : V} :
    mergeMergedBlock P hne ∈ moduleSetOfParam D X (mergePartition P hne) θ ↔
      A ∈ moduleSetOfParam D X P θ ∨ B ∈ moduleSetOfParam D X P θ := by
  simp only [mem_moduleSetOfParam_iff]
  rw [moduleVertices_mergeMergedBlock, Set.mem_union]

/-- **Contracted directed module graph** (`main.tex:369`): induces directed edges between distinct
blocks of `mergePartition P hne` from edges between their preimages in `G_M`. -/
def contractDigraph {X : Finset V} {P : Finpartition X} (G_M : Digraph P.parts)
    {A B : P.parts} (hne : A ≠ B) : Digraph (mergePartition P hne).parts where
  Adj U V := U ≠ V ∧ ∃ C₁ C₂ : P.parts,
    mergeMap P hne C₁ = U ∧ mergeMap P hne C₂ = V ∧ G_M.Adj C₁ C₂

/-- Whenever `contractDigraph G_M hne` is acyclic (`main.tex:369`), it is a valid directed module
graph for `mergePartition P hne`. -/
theorem isDirectedModuleGraph_contractDigraph {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {G_M : Digraph P.parts} (hGM : IsDirectedModuleGraph D X P G_M)
    {A B : P.parts} (hne : A ≠ B) (hacyc : (contractDigraph G_M hne).IsAcyclic) :
    IsDirectedModuleGraph D X (mergePartition P hne) (contractDigraph G_M hne) := by
  rcases (isDirectedModuleGraph_iff D X P).mp hGM with ⟨horient, -⟩
  rw [isDirectedModuleGraph_iff]
  refine ⟨?_, hacyc⟩
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext U V
    simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false]
    rintro ⟨hUV, hVU⟩
    exact hacyc U (.trans (.single hUV) (.single hVU))
  · ext U V
    simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
    constructor
    · rintro (⟨hUV, C₁, C₂, rfl, rfl, hadj⟩ | ⟨hVU, C₁, C₂, rfl, rfl, hadj⟩)
      · have hH := horient.adj_of_adj hadj
        rw [undirectedModuleGraph_adj] at hH ⊢
        obtain ⟨v, hv1, hv2⟩ := Set.not_disjoint_iff.mp hH.2
        refine ⟨hUV, Set.not_disjoint_iff.mpr ⟨v, ?_, ?_⟩⟩
        · by_cases h : C₁ = A ∨ C₁ = B
          · rcases h with rfl | rfl <;> simp [moduleVertices_mergeMergedBlock, hv1]
          · rw [not_or] at h; rwa [mergeMap_of_ne P hne h.1 h.2]
        · by_cases h : C₂ = A ∨ C₂ = B
          · rcases h with rfl | rfl <;> simp [moduleVertices_mergeMergedBlock, hv2]
          · rw [not_or] at h; rwa [mergeMap_of_ne P hne h.1 h.2]
      · have hH := horient.adj_of_adj hadj
        rw [undirectedModuleGraph_adj] at hH ⊢
        obtain ⟨v, hv1, hv2⟩ := Set.not_disjoint_iff.mp hH.2
        refine ⟨hVU.symm, Set.not_disjoint_iff.mpr ⟨v, ?_, ?_⟩⟩
        · by_cases h : C₂ = A ∨ C₂ = B
          · rcases h with rfl | rfl <;> simp [moduleVertices_mergeMergedBlock, hv2]
          · rw [not_or] at h; rwa [mergeMap_of_ne P hne h.1 h.2]
        · by_cases h : C₁ = A ∨ C₁ = B
          · rcases h with rfl | rfl <;> simp [moduleVertices_mergeMergedBlock, hv1]
          · rw [not_or] at h; rwa [mergeMap_of_ne P hne h.1 h.2]
    · intro hUV
      rw [undirectedModuleGraph_adj] at hUV
      obtain ⟨v, hvU, hvV⟩ := Set.not_disjoint_iff.mp hUV.2
      have hex : ∀ W : (mergePartition P hne).parts, v ∈ moduleVertices D X W.1 →
          ∃ C : P.parts, mergeMap P hne C = W ∧ v ∈ moduleVertices D X C.1 := by
        intro W hvW
        obtain ⟨C₀, rfl⟩ := exists_mergeMap_eq P hne W
        by_cases hC : C₀ = A ∨ C₀ = B
        · have hM : mergeMap P hne C₀ = mergeMergedBlock P hne := by
            rcases hC with rfl | rfl <;> simp
          rw [hM, moduleVertices_mergeMergedBlock] at hvW
          rcases hvW with hvA | hvB
          · exact ⟨A, by simp [hM], hvA⟩
          · exact ⟨B, by simp [hM], hvB⟩
        · rw [not_or] at hC
          rw [mergeMap_of_ne P hne hC.1 hC.2] at hvW
          exact ⟨C₀, rfl, hvW⟩
      obtain ⟨C₁, hC₁, hv1⟩ := hex U hvU
      obtain ⟨C₂, hC₂, hv2⟩ := hex V hvV
      have hCne : C₁ ≠ C₂ := fun h ↦ hUV.1 (by rw [← hC₁, ← hC₂, h])
      have hH : (undirectedModuleGraph D X P).Adj C₁ C₂ :=
        (undirectedModuleGraph_adj D X P).mpr ⟨hCne, Set.not_disjoint_iff.mpr ⟨v, hv1, hv2⟩⟩
      rcases horient.adj_or_adj_of_adj hH with h12 | h21
      · exact Or.inl ⟨hUV.1, C₁, C₂, hC₁, hC₂, h12⟩
      · exact Or.inr ⟨hUV.1.symm, C₂, C₁, hC₂, hC₁, h21⟩

/-- **Merge rank-preservation when `θ` belongs to both `A` and `B`** (`main.tex:417`):
acyclicity of `contractDigraph` forces `A` and `B` to occupy adjacent ranks `r₀` and `r₀ + 1`,
and any topological ordering `S'` of `contractDigraph` maps `paramModuleAt S θ i` to
`paramModuleAt' (contractIdx r₀ hr i)` via `mergeMap`. -/
theorem merge_ranks_adjacent_of_both_mem {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {G_M : Digraph P.parts} (hGM : IsDirectedModuleGraph D X P G_M)
    {S : Fin (Fintype.card P.parts) ≃ P.parts} (hS : G_M.IsTopologicalOrdering S)
    {A B : P.parts} (hne : A ≠ B) (hacyc : (contractDigraph G_M hne).IsAcyclic)
    {S' : Fin (Fintype.card (mergePartition P hne).parts) ≃ (mergePartition P hne).parts}
    (hS' : (contractDigraph G_M hne).IsTopologicalOrdering S')
    {θ : V} (hA : A ∈ moduleSetOfParam D X P θ) (hB : B ∈ moduleSetOfParam D X P θ) :
    let m := (moduleSetOfParam D X P θ).card
    let r₀ := min (paramModuleRank D X P S θ hA).1 (paramModuleRank D X P S θ hB).1
    let r₁ := max (paramModuleRank D X P S θ hA).1 (paramModuleRank D X P S θ hB).1
    ∃ (hr : r₀ + 1 < m) (hm' : m - 1 = (moduleSetOfParam D X (mergePartition P hne) θ).card),
      r₁ = r₀ + 1 ∧
      ∀ i : Fin m,
        paramModuleAt D X (mergePartition P hne) S' θ
          (Fin.cast hm' (contractIdx r₀ hr i)) =
          mergeMap P hne (paramModuleAt D X P S θ i) := by
  classical
  let m := (moduleSetOfParam D X P θ).card
  let rA := paramModuleRank D X P S θ hA
  let rB := paramModuleRank D X P S θ hB
  let r₀ := min rA.1 rB.1
  let r₁ := max rA.1 rB.1
  have hrAB : rA ≠ rB := fun h ↦ hne (by
    have h1 := congrArg (paramModuleAt D X P S θ) h
    dsimp only [rA, rB] at h1
    rw [paramModuleAt_paramModuleRank hA, paramModuleAt_paramModuleRank hB] at h1
    exact h1)
  have hval_ne : rA.1 ≠ rB.1 := fun h ↦ hrAB (Fin.ext h)
  have hr₀_lt_r₁ : r₀ < r₁ := by omega
  have hr₁_lt_m : r₁ < m := by
    have hA' := rA.isLt; have hB' := rB.isLt; dsimp only [r₁, m]; omega
  have hno_between : ∀ k : Fin m, r₀ < k.1 → k.1 < r₁ → False := by
    intro k hk0 hk1
    let C := paramModuleAt D X P S θ k
    have hCA : C ≠ A := fun h ↦ by
      have hkA : k = rA := paramModuleAt_injective D X P S θ (h.trans
        (paramModuleAt_paramModuleRank hA).symm)
      rw [hkA] at hk0 hk1; dsimp only [r₀, r₁] at hk0 hk1; omega
    have hCB : C ≠ B := fun h ↦ by
      have hkB : k = rB := paramModuleAt_injective D X P S θ (h.trans
        (paramModuleAt_paramModuleRank hB).symm)
      rw [hkB] at hk0 hk1; dsimp only [r₀, r₁] at hk0 hk1; omega
    have hMC_ne : mergeMap P hne C ≠ mergeMergedBlock P hne :=
      mergeMap_ne_merged P hne hCA hCB
    rcases lt_or_gt_of_ne hval_ne with hlt | hlt
    · have hr₀A : r₀ = rA.1 := min_eq_left (le_of_lt hlt)
      have hr₁B : r₁ = rB.1 := max_eq_right (le_of_lt hlt)
      have hAtA : paramModuleAt D X P S θ rA = A := paramModuleAt_paramModuleRank hA
      have hAtB : paramModuleAt D X P S θ rB = B := paramModuleAt_paramModuleRank hB
      have hadj1 : G_M.Adj A C := by
        rw [← hAtA]
        exact adj_paramModuleAt_of_lt hGM hS (show rA < k from Fin.lt_def.mpr (hr₀A ▸ hk0))
      have hadj2 : G_M.Adj C B := by
        rw [← hAtB]
        exact adj_paramModuleAt_of_lt hGM hS (show k < rB from Fin.lt_def.mpr (hr₁B ▸ hk1))
      have hc1 : (contractDigraph G_M hne).Adj (mergeMergedBlock P hne) (mergeMap P hne C) :=
        ⟨hMC_ne.symm, A, C, mergeMap_fst P hne, rfl, hadj1⟩
      have hc2 : (contractDigraph G_M hne).Adj (mergeMap P hne C) (mergeMergedBlock P hne) :=
        ⟨hMC_ne, C, B, rfl, mergeMap_snd P hne, hadj2⟩
      exact hacyc _ (.trans (.single hc1) (.single hc2))
    · have hr₀B : r₀ = rB.1 := min_eq_right (le_of_lt hlt)
      have hr₁A : r₁ = rA.1 := max_eq_left (le_of_lt hlt)
      have hAtA : paramModuleAt D X P S θ rA = A := paramModuleAt_paramModuleRank hA
      have hAtB : paramModuleAt D X P S θ rB = B := paramModuleAt_paramModuleRank hB
      have hadj1 : G_M.Adj B C := by
        rw [← hAtB]
        exact adj_paramModuleAt_of_lt hGM hS (show rB < k from Fin.lt_def.mpr (hr₀B ▸ hk0))
      have hadj2 : G_M.Adj C A := by
        rw [← hAtA]
        exact adj_paramModuleAt_of_lt hGM hS (show k < rA from Fin.lt_def.mpr (hr₁A ▸ hk1))
      have hc1 : (contractDigraph G_M hne).Adj (mergeMergedBlock P hne) (mergeMap P hne C) :=
        ⟨hMC_ne.symm, B, C, mergeMap_snd P hne, rfl, hadj1⟩
      have hc2 : (contractDigraph G_M hne).Adj (mergeMap P hne C) (mergeMergedBlock P hne) :=
        ⟨hMC_ne, C, A, rfl, mergeMap_fst P hne, hadj2⟩
      exact hacyc _ (.trans (.single hc1) (.single hc2))
  have hr₁_eq : r₁ = r₀ + 1 := by
    by_contra hne_succ
    have hlt : r₀ + 1 < r₁ := by omega
    exact hno_between ⟨r₀ + 1, by omega⟩ (by simp) (by simpa using hlt)
  have hr : r₀ + 1 < m := hr₁_eq ▸ hr₁_lt_m
  let drop : Fin m := ⟨r₁, hr₁_lt_m⟩
  let f : Fin (m - 1) → (mergePartition P hne).parts :=
    fun u ↦ mergeMap P hne (paramModuleAt D X P S θ (skipIdx drop u))
  have hf_mem : ∀ u : Fin (m - 1), f u ∈ moduleSetOfParam D X (mergePartition P hne) θ := by
    intro u
    let C := paramModuleAt D X P S θ (skipIdx drop u)
    have hCM : C ∈ moduleSetOfParam D X P θ := paramModuleAt_mem D X P S θ _
    by_cases hC : C = A ∨ C = B
    · have hmC : mergeMap P hne C = mergeMergedBlock P hne := by
        rcases hC with hC | hC <;> simp [hC]
      have hfin : mergeMap P hne C ∈ moduleSetOfParam D X (mergePartition P hne) θ := by
        rw [hmC, mem_moduleSetOfParam_merged_iff]
        exact Or.inl hA
      exact hfin
    · rw [not_or] at hC
      exact (mem_moduleSetOfParam_mergeMap_of_ne hne hC.1 hC.2).mpr hCM
  have hf_surj : ∀ U ∈ moduleSetOfParam D X (mergePartition P hne) θ,
      ∃ u : Fin (m - 1), f u = U := by
    intro U hU
    obtain ⟨C, rfl⟩ := exists_mergeMap_eq P hne U
    by_cases hC : C = A ∨ C = B
    · have hmC : mergeMap P hne C = mergeMergedBlock P hne := by
        rcases hC with rfl | rfl <;> simp
      let u₀ : Fin (m - 1) := ⟨r₀, by omega⟩
      refine ⟨u₀, ?_⟩
      have hskip : skipIdx drop u₀ = ⟨r₀, by omega⟩ := by
        dsimp only [skipIdx, drop, u₀]
        simp only [dite_eq_left hr₀_lt_r₁]
      have hC₀ : paramModuleAt D X P S θ (skipIdx drop u₀) = A ∨
          paramModuleAt D X P S θ (skipIdx drop u₀) = B := by
        rw [hskip]
        rcases lt_or_gt_of_ne hval_ne with hlt | hlt
        · left
          have h1 : (⟨r₀, by omega⟩ : Fin m) = rA := Fin.ext (min_eq_left (le_of_lt hlt))
          rw [h1]; exact paramModuleAt_paramModuleRank hA
        · right
          have h1 : (⟨r₀, by omega⟩ : Fin m) = rB := Fin.ext (min_eq_right (le_of_lt hlt))
          rw [h1]; exact paramModuleAt_paramModuleRank hB
      dsimp only [f]
      rw [hmC]
      rcases hC₀ with heq | heq <;> rw [heq] <;> simp
    · rw [not_or] at hC
      rw [mem_moduleSetOfParam_mergeMap_of_ne hne hC.1 hC.2] at hU
      let rC := paramModuleRank D X P S θ hU
      have hne_drop : rC ≠ drop := fun h ↦ by
        have heq := congrArg (paramModuleAt D X P S θ) h
        rw [paramModuleAt_paramModuleRank] at heq
        rcases lt_or_gt_of_ne hval_ne with hlt | hlt
        · have hB' : drop = rB := Fin.ext (max_eq_right (le_of_lt hlt))
          rw [hB', paramModuleAt_paramModuleRank] at heq
          exact hC.2 heq
        · have hA' : drop = rA := Fin.ext (max_eq_left (le_of_lt hlt))
          rw [hA', paramModuleAt_paramModuleRank] at heq
          exact hC.1 heq
      let uC : Fin (m - 1) :=
        if h : rC.1 < drop.1 then ⟨rC.1, by omega⟩ else ⟨rC.1 - 1, by omega⟩
      have hskipC : skipIdx drop uC = rC := by
        dsimp only [uC, skipIdx]
        have hne_val : rC.1 ≠ drop.1 := fun h ↦ hne_drop (Fin.ext h)
        by_cases hlt : rC.1 < drop.1
        · rw [dite_eq_left hlt, dite_eq_left
            (show (⟨rC.1, by omega⟩ : Fin (m - 1)).1 < drop.1 from hlt)]
        · have hgt : drop.1 < rC.1 := lt_of_le_of_ne (not_lt.mp hlt) hne_val.symm
          have hnot : ¬ (⟨rC.1 - 1, by omega⟩ : Fin (m - 1)).1 < drop.1 := by
            change ¬ rC.1 - 1 < drop.1; omega
          rw [dite_eq_right hlt, dite_eq_right hnot]
          exact Fin.ext (by change rC.1 - 1 + 1 = rC.1; omega)
      refine ⟨uC, ?_⟩
      dsimp only [f]
      rw [hskipC, paramModuleAt_paramModuleRank]
  have hf_mono : ∀ ⦃u v : Fin (m - 1)⦄, u < v → S'.symm (f u) < S'.symm (f v) := by
    intro u v huv
    have hlt_skip : skipIdx drop u < skipIdx drop v := skipIdx_strictMono drop huv
    have hadjGM : G_M.Adj (paramModuleAt D X P S θ (skipIdx drop u))
        (paramModuleAt D X P S θ (skipIdx drop v)) :=
      adj_paramModuleAt_of_lt hGM hS hlt_skip
    have hne_uv : f u ≠ f v := by
      intro heq
      rcases mergeMap_injOn P hne heq with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (paramModuleAt_injective D X P S θ h1) (ne_of_lt hlt_skip)
      · have h2' : skipIdx drop v = rB := paramModuleAt_injective D X P S θ
          (h2.trans (paramModuleAt_paramModuleRank hB).symm)
        have h1' : skipIdx drop u = rA := paramModuleAt_injective D X P S θ
          (h1.trans (paramModuleAt_paramModuleRank hA).symm)
        rcases lt_or_gt_of_ne hval_ne with hlt | hlt
        · exact skipIdx_ne drop v (h2'.trans (Fin.ext (max_eq_right (le_of_lt hlt)).symm))
        · exact skipIdx_ne drop u (h1'.trans (Fin.ext (max_eq_left (le_of_lt hlt)).symm))
      · have h2' : skipIdx drop v = rA := paramModuleAt_injective D X P S θ
          (h2.trans (paramModuleAt_paramModuleRank hA).symm)
        have h1' : skipIdx drop u = rB := paramModuleAt_injective D X P S θ
          (h1.trans (paramModuleAt_paramModuleRank hB).symm)
        rcases lt_or_gt_of_ne hval_ne with hlt | hlt
        · exact skipIdx_ne drop u (h1'.trans (Fin.ext (max_eq_right (le_of_lt hlt)).symm))
        · exact skipIdx_ne drop v (h2'.trans (Fin.ext (max_eq_left (le_of_lt hlt)).symm))
    have hc : (contractDigraph G_M hne).Adj (f u) (f v) :=
      ⟨hne_uv, _, _, rfl, rfl, hadjGM⟩
    exact (hacyc.isTopologicalOrdering_iff_adj_imp_lt.mp hS') hc
  obtain ⟨hm', hpat⟩ := paramModuleAt_eq_of_bij_strictMono S' f hf_mem hf_surj hf_mono
  refine ⟨hr, hm', hr₁_eq, fun i ↦ ?_⟩
  rw [hpat (contractIdx r₀ hr i)]
  dsimp only [f]
  have hi_eq : mergeMap P hne (paramModuleAt D X P S θ (skipIdx drop (contractIdx r₀ hr i))) =
      mergeMap P hne (paramModuleAt D X P S θ i) := by
    have hr₀_lt_m : r₀ < m := by omega
    by_cases hir1 : i.1 = r₁
    · have hc_eq : contractIdx r₀ hr i = ⟨r₀, by omega⟩ := by
        dsimp only [contractIdx]
        rw [dite_eq_right (by omega : ¬ i.1 ≤ r₀)]
        exact Fin.ext (by dsimp only; omega)
      have hskip : skipIdx drop (contractIdx r₀ hr i) = ⟨r₀, hr₀_lt_m⟩ := by
        rw [hc_eq]; dsimp only [skipIdx, drop]; simp only [dite_eq_left hr₀_lt_r₁]
      rw [hskip]
      rcases lt_or_gt_of_ne hval_ne with hlt | hlt
      · have hiB : i = rB := Fin.ext (hir1.trans (max_eq_right (le_of_lt hlt)))
        have hr0A : (⟨r₀, hr₀_lt_m⟩ : Fin m) = rA := Fin.ext (min_eq_left (le_of_lt hlt))
        have hAt_i : paramModuleAt D X P S θ i = B := by
          rw [hiB]; exact paramModuleAt_paramModuleRank hB
        have hAt_r0 : paramModuleAt D X P S θ ⟨r₀, hr₀_lt_m⟩ = A := by
          rw [hr0A]; exact paramModuleAt_paramModuleRank hA
        rw [hAt_r0, hAt_i, mergeMap_fst, mergeMap_snd]
      · have hiA : i = rA := Fin.ext (hir1.trans (max_eq_left (le_of_lt hlt)))
        have hr0B : (⟨r₀, hr₀_lt_m⟩ : Fin m) = rB := Fin.ext (min_eq_right (le_of_lt hlt))
        have hAt_i : paramModuleAt D X P S θ i = A := by
          rw [hiA]; exact paramModuleAt_paramModuleRank hA
        have hAt_r0 : paramModuleAt D X P S θ ⟨r₀, hr₀_lt_m⟩ = B := by
          rw [hr0B]; exact paramModuleAt_paramModuleRank hB
        rw [hAt_r0, hAt_i, mergeMap_fst, mergeMap_snd]
    · have hskip : skipIdx drop (contractIdx r₀ hr i) = i := by
        dsimp only [skipIdx, contractIdx, drop]
        by_cases hle : i.1 ≤ r₀
        · have hlt : (⟨i.1, by omega⟩ : Fin (m - 1)).1 < r₁ := by
            change i.1 < r₁; omega
          rw [dite_eq_left hle, dite_eq_left hlt]
        · have hge : ¬ (⟨i.1 - 1, by omega⟩ : Fin (m - 1)).1 < r₁ := by
            change ¬ i.1 - 1 < r₁; omega
          rw [dite_eq_right hle, dite_eq_right hge]
          exact Fin.ext (by change i.1 - 1 + 1 = i.1; omega)
      rw [hskip]
  exact hi_eq

/-- **Merge rank-preservation when `θ` belongs to at most one of `A, B`** (`main.tex:417`):
the cardinality of `moduleSetOfParam` and the relative order of modules containing `θ` are
preserved identically by `mergeMap`. -/
theorem merge_ranks_preserved_of_not_both {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {G_M : Digraph P.parts} (hGM : IsDirectedModuleGraph D X P G_M)
    {S : Fin (Fintype.card P.parts) ≃ P.parts} (hS : G_M.IsTopologicalOrdering S)
    {A B : P.parts} (hne : A ≠ B) (hacyc : (contractDigraph G_M hne).IsAcyclic)
    {S' : Fin (Fintype.card (mergePartition P hne).parts) ≃ (mergePartition P hne).parts}
    (hS' : (contractDigraph G_M hne).IsTopologicalOrdering S')
    {θ : V} (hnot : ¬ (A ∈ moduleSetOfParam D X P θ ∧ B ∈ moduleSetOfParam D X P θ)) :
    ∃ hm' : (moduleSetOfParam D X P θ).card =
        (moduleSetOfParam D X (mergePartition P hne) θ).card,
      ∀ i : Fin (moduleSetOfParam D X P θ).card,
        paramModuleAt D X (mergePartition P hne) S' θ (Fin.cast hm' i) =
          mergeMap P hne (paramModuleAt D X P S θ i) := by
  let f : Fin (moduleSetOfParam D X P θ).card → (mergePartition P hne).parts :=
    fun i ↦ mergeMap P hne (paramModuleAt D X P S θ i)
  have hf_mem : ∀ i, f i ∈ moduleSetOfParam D X (mergePartition P hne) θ := by
    intro i
    let C := paramModuleAt D X P S θ i
    have hCM : C ∈ moduleSetOfParam D X P θ := paramModuleAt_mem D X P S θ i
    by_cases hC : C = A ∨ C = B
    · have hmC : mergeMap P hne C = mergeMergedBlock P hne := by
        rcases hC with hC | hC <;> simp [hC]
      have hAB : A ∈ moduleSetOfParam D X P θ ∨ B ∈ moduleSetOfParam D X P θ := by
        rcases hC with hC | hC
        · exact Or.inl (hC ▸ hCM)
        · exact Or.inr (hC ▸ hCM)
      have : mergeMap P hne C ∈ moduleSetOfParam D X (mergePartition P hne) θ := by
        rw [hmC, mem_moduleSetOfParam_merged_iff]
        exact hAB
      exact this
    · rw [not_or] at hC
      exact (mem_moduleSetOfParam_mergeMap_of_ne hne hC.1 hC.2).mpr hCM
  have hf_surj : ∀ U ∈ moduleSetOfParam D X (mergePartition P hne) θ, ∃ i, f i = U := by
    intro U hU
    obtain ⟨C, rfl⟩ := exists_mergeMap_eq P hne U
    by_cases hC : C = A ∨ C = B
    · have hmC : mergeMap P hne C = mergeMergedBlock P hne := by
        rcases hC with rfl | rfl <;> simp
      rw [hmC, mem_moduleSetOfParam_merged_iff] at hU
      rcases hU with hA | hB
      · refine ⟨paramModuleRank D X P S θ hA, ?_⟩
        dsimp only [f]
        rw [paramModuleAt_paramModuleRank, mergeMap_fst, hmC]
      · refine ⟨paramModuleRank D X P S θ hB, ?_⟩
        dsimp only [f]
        rw [paramModuleAt_paramModuleRank, mergeMap_snd, hmC]
    · rw [not_or] at hC
      rw [mem_moduleSetOfParam_mergeMap_of_ne hne hC.1 hC.2] at hU
      refine ⟨paramModuleRank D X P S θ hU, ?_⟩
      dsimp only [f]
      rw [paramModuleAt_paramModuleRank]
  have hf_mono : ∀ ⦃i j : Fin (moduleSetOfParam D X P θ).card⦄,
      i < j → S'.symm (f i) < S'.symm (f j) := by
    intro i j hij
    have hadjGM : G_M.Adj (paramModuleAt D X P S θ i) (paramModuleAt D X P S θ j) :=
      adj_paramModuleAt_of_lt hGM hS hij
    have hne_ij : f i ≠ f j := by
      intro heq
      rcases mergeMap_injOn P hne heq with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (paramModuleAt_injective D X P S θ h1) (ne_of_lt hij)
      · exact hnot ⟨h1 ▸ paramModuleAt_mem D X P S θ i, h2 ▸ paramModuleAt_mem D X P S θ j⟩
      · exact hnot ⟨h2 ▸ paramModuleAt_mem D X P S θ j, h1 ▸ paramModuleAt_mem D X P S θ i⟩
    have hc : (contractDigraph G_M hne).Adj (f i) (f j) :=
      ⟨hne_ij, _, _, rfl, rfl, hadjGM⟩
    exact (hacyc.isTopologicalOrdering_iff_adj_imp_lt.mp hS') hc
  exact paramModuleAt_eq_of_bij_strictMono S' f hf_mem hf_surj hf_mono

/-- **Step 2(a) literal `keepIdx` counterexample** (`main.tex:373-375`):
merging positions `{1, 2}` of a `3`-module parameter decision (Case 3: `1 ∈ C_θ`, `2 ∈ T_θ`)
when `keepIdx = 2` shrinks the module index domain to `Fin 2`. Leaving `keepIdx` unshifted at
index `2` is out of bounds (`¬ 2 < 3 - 1`), so `keepIdx` must be updated via `contractIdx`. -/
theorem step2a_literal_keepIdx_counterexample :
    let T : Finset (Fin 3) := {0, 2}
    let d : ParamDecision 3 := mkParamDecision T (by decide) 2 (by decide)
      (fun i hi ↦ ⟨0, by decide, by
        have hi1 : i = 1 := by fin_cases i <;> revert hi <;> decide
        subst hi1; decide⟩)
    d.keepIdx.1 = 2 ∧ ¬ d.keepIdx.1 < 3 - 1 ∧
      (contractIdx 1 (by decide : 1 + 1 < 3) d.keepIdx) ∈
        d.updateVerts.image (contractIdx 1 (by decide : 1 + 1 < 3)) := by
  intro T d
  refine ⟨by simp [d, mkParamDecision_keepIdx], by simp [d, mkParamDecision_keepIdx],
    Finset.mem_image_of_mem _ (by simp [d, T, mkParamDecision_updateVerts])⟩

/-- **Step 2(a) repaired decision modification** (`main.tex:371-375`): merges adjacent ranks
`r` and `r + 1` of `d : ParamDecision m` into rank `r : Fin (m - 1)`, unifying Cases (1) `T × T`,
(2) `C × C` (resolving ties via `keepFirst`), and (3) `T × C` / `C × T`, and updating `keepIdx` via
`contractIdx r hr`. -/
noncomputable def mergeParamDecision {m : ℕ} [NeZero m] [NeZero (m - 1)]
    (d : ParamDecision m) (r : ℕ) (hr : r + 1 < m) (keepFirst : Bool) : ParamDecision (m - 1) :=
  let r₀ : Fin m := ⟨r, by omega⟩
  let r₁ : Fin m := ⟨r + 1, hr⟩
  let T' : Finset (Fin (m - 1)) := d.updateVerts.image (contractIdx r hr)
  let h0' : (0 : Fin (m - 1)) ∈ T' := by
    have h0_eq : contractIdx r hr (0 : Fin m) = (0 : Fin (m - 1)) := by
      dsimp only [contractIdx]; simp
    exact h0_eq ▸ Finset.mem_image_of_mem _ d.zero_mem
  let keep' : Fin (m - 1) := contractIdx r hr d.keepIdx
  let hkeep' : keep' ∈ T' := Finset.mem_image_of_mem _ d.keepIdx_mem
  mkParamDecision T' h0' keep' hkeep' fun u hu ↦ by
    by_cases hur : u.1 = r
    · have hr₀C : r₀ ∈ d.condVerts := by
        rw [d.condVerts_eq_compl, Finset.mem_compl]
        intro hmem
        apply Finset.mem_compl.mp hu
        have heq : contractIdx r hr r₀ = u := by
          dsimp only [contractIdx, r₀]
          simp only [le_refl, ↓reduceDIte]
          exact Fin.ext hur.symm
        exact heq ▸ Finset.mem_image_of_mem _ hmem
      have hr₁C : r₁ ∈ d.condVerts := by
        rw [d.condVerts_eq_compl, Finset.mem_compl]
        intro hmem
        apply Finset.mem_compl.mp hu
        have heq : contractIdx r hr r₁ = u := by
          dsimp only [contractIdx, r₁]
          rw [dite_eq_right (by omega : ¬ r + 1 ≤ r)]
          exact Fin.ext (by dsimp only; omega)
        exact heq ▸ Finset.mem_image_of_mem _ hmem
      let s₀ := (d.condSource hr₀C).1.1
      let s₁ := (d.condSource hr₁C).1.1
      let s := if keepFirst then s₀ else s₁
      have hsT : s ∈ d.updateVerts := by
        dsimp only [s]; split_ifs
        · exact (d.condSource hr₀C).1.2
        · exact (d.condSource hr₁C).1.2
      have hslt : s.1 < r := by
        dsimp only [s]; split_ifs
        · exact Fin.lt_def.mp (d.condSource hr₀C).2
        · have hs₁_lt : s₁.1 < r + 1 := Fin.lt_def.mp (d.condSource hr₁C).2
          have hs₁_ne : s₁ ≠ r₀ := fun h ↦
            Finset.disjoint_left.mp d.disjoint_verts (h ▸ (d.condSource hr₁C).1.2) hr₀C
          have hs₁_val : s₁.1 ≠ r := fun h ↦ hs₁_ne (Fin.ext h)
          omega
      have hc_lt : contractIdx r hr s < u := by
        dsimp only [contractIdx]
        rw [dite_eq_left (le_of_lt hslt)]
        exact Fin.lt_def.mpr (by dsimp only; omega)
      exact ⟨contractIdx r hr s, Finset.mem_image_of_mem _ hsT, hc_lt⟩
    · let a := uncontractIdx r hr u hur
      have ha_eq : contractIdx r hr a = u := contractIdx_uncontractIdx r hr u hur
      have haC : a ∈ d.condVerts := by
        rw [d.condVerts_eq_compl, Finset.mem_compl]
        intro hmem
        apply Finset.mem_compl.mp hu
        exact ha_eq ▸ Finset.mem_image_of_mem _ hmem
      let s := (d.condSource haC).1.1
      have hsT : s ∈ d.updateVerts := (d.condSource haC).1.2
      have hslt : s < a := (d.condSource haC).2
      have hc_ne : contractIdx r hr s ≠ u := by
        intro heq
        rw [← ha_eq, contractIdx_eq_iff] at heq
        rcases heq with heq_sa | ⟨_, ha1⟩ | ⟨_, ha0⟩
        · exact Finset.disjoint_left.mp d.disjoint_verts (heq_sa ▸ hsT) haC
        · have hcu : (contractIdx r hr a).1 = r := by
            dsimp only [contractIdx]
            rw [dite_eq_right (by omega : ¬ a.1 ≤ r)]
            dsimp only; omega
          rw [ha_eq] at hcu
          exact hur hcu
        · have hcu : (contractIdx r hr a).1 = r := by
            dsimp only [contractIdx]
            rw [dite_eq_left (by omega : a.1 ≤ r)]
            exact ha0
          rw [ha_eq] at hcu
          exact hur hcu
      have hc_le : contractIdx r hr s ≤ u :=
        ha_eq ▸ contractIdx_monotone r hr (le_of_lt hslt)
      exact ⟨contractIdx r hr s, Finset.mem_image_of_mem _ hsT, lt_of_le_of_ne hc_le hc_ne⟩

private def castParamDecisionByCard {m n : ℕ} [NeZero m] [NeZero n] (h : m = n)
    (d : ParamDecision m) : ParamDecision n := by
  subst h; exact d

/-- **Merged decision set** (`main.tex:371-375`): updates `d` via `mergeParamDecision` for every
`θ` appearing in both `A` and `B`, and transports `d` unchanged via rank preservation otherwise. -/
noncomputable def mergeDecisionSet {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {G_M : Digraph P.parts} (hGM : IsDirectedModuleGraph D X P G_M)
    {S : Fin (Fintype.card P.parts) ≃ P.parts} (hS : G_M.IsTopologicalOrdering S)
    {A B : P.parts} (hne : A ≠ B) (hacyc : (contractDigraph G_M hne).IsAcyclic)
    (𝒟 : DecisionSet D X P) (keepFirst : V → Bool) :
    DecisionSet D X (mergePartition P hne) :=
  fun θ hθX hne' ↦
    if hboth : A ∈ moduleSetOfParam D X P θ ∧ B ∈ moduleSetOfParam D X P θ then
      let _ : NeZero (moduleSetOfParam D X P θ).card :=
        ⟨Nat.ne_of_gt (Finset.card_pos.mpr ⟨A, hboth.1⟩)⟩
      let S' := (hacyc.exists_isTopologicalOrdering).choose
      let hS' := (hacyc.exists_isTopologicalOrdering).choose_spec
      let h := merge_ranks_adjacent_of_both_mem hGM hS hne hacyc hS' hboth.1 hboth.2
      let hr : min (paramModuleRank D X P S θ hboth.1).1
          (paramModuleRank D X P S θ hboth.2).1 + 1 < (moduleSetOfParam D X P θ).card := h.choose
      let _ : NeZero ((moduleSetOfParam D X P θ).card - 1) := ⟨by omega⟩
      let hm' : (moduleSetOfParam D X P θ).card - 1 =
          (moduleSetOfParam D X (mergePartition P hne) θ).card := h.choose_spec.choose
      castParamDecisionByCard hm'
        (mergeParamDecision (𝒟 θ hθX) _ hr (keepFirst θ))
    else
      let _ : NeZero (moduleSetOfParam D X P θ).card := by
        have hpos : 0 < (moduleSetOfParam D X (mergePartition P hne) θ).card :=
          Nat.pos_of_ne_zero hne'.out
        obtain ⟨U, hU⟩ := Finset.card_pos.mp hpos
        obtain ⟨C, rfl⟩ := exists_mergeMap_eq P hne U
        by_cases hC : C = A ∨ C = B
        · have hmC : mergeMap P hne C = mergeMergedBlock P hne := by
            rcases hC with rfl | rfl <;> simp
          rw [hmC, mem_moduleSetOfParam_merged_iff] at hU
          rcases hU with hA | hB
          · exact ⟨Nat.ne_of_gt (Finset.card_pos.mpr ⟨A, hA⟩)⟩
          · exact ⟨Nat.ne_of_gt (Finset.card_pos.mpr ⟨B, hB⟩)⟩
        · rw [not_or] at hC
          rw [mem_moduleSetOfParam_mergeMap_of_ne hne hC.1 hC.2] at hU
          exact ⟨Nat.ne_of_gt (Finset.card_pos.mpr ⟨C, hU⟩)⟩
      let S' := (hacyc.exists_isTopologicalOrdering).choose
      let hS' := (hacyc.exists_isTopologicalOrdering).choose_spec
      let hm' := (merge_ranks_preserved_of_not_both hGM hS hne hacyc hS' hboth).choose
      castParamDecisionByCard hm' (𝒟 θ hθX)

end StepTwoMerge

section StepTwoMergeWalk

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Step 2(a) walk transition** (`main.tex:369-375`): given a valid contraction `hacyc`, produces
the new walk point on `mergePartition P hne` with any compatible topological ordering `S'`. -/
noncomputable def mergeCutWalkPoint {D : Digraph V} {X : Finset V} (s : CutWalkPoint D X)
    {A B : s.partition.parts} (hne : A ≠ B)
    (hacyc : (contractDigraph s.dirGraph hne).IsAcyclic)
    (S' : Fin (Fintype.card (mergePartition s.partition hne).parts) ≃
      (mergePartition s.partition hne).parts)
    (hS' : (contractDigraph s.dirGraph hne).IsTopologicalOrdering S')
    (keepFirst : V → Bool) : CutWalkPoint D X where
  partition := mergePartition s.partition hne
  dirGraph := contractDigraph s.dirGraph hne
  isDirected := isDirectedModuleGraph_contractDigraph s.isDirected hne hacyc
  ordering := S'
  isTopological := hS'
  decisionSet := mergeDecisionSet s.isDirected s.isTopological hne hacyc s.decisionSet keepFirst

@[simp] theorem mergeCutWalkPoint_partition {D : Digraph V} {X : Finset V}
    (s : CutWalkPoint D X) {A B : s.partition.parts} (hne : A ≠ B)
    (hacyc : (contractDigraph s.dirGraph hne).IsAcyclic)
    (S' : Fin (Fintype.card (mergePartition s.partition hne).parts) ≃
      (mergePartition s.partition hne).parts)
    (hS' : (contractDigraph s.dirGraph hne).IsTopologicalOrdering S')
    (keepFirst : V → Bool) :
    (mergeCutWalkPoint s hne hacyc S' hS' keepFirst).partition =
      mergePartition s.partition hne := by rfl

/-- **Proposition (`\label{decisionwelldefined}`, Step 2(a) part)** (`main.tex:399-401, 417`):
merging two adjacent modules with an acyclic contracted module graph yields a valid posterior in
`CutPosteriorSpace D X (mergePartition P hne) (contractDigraph G_M hne)`. -/
theorem decisionwelldefined_merge {D : Digraph V} {X : Finset V} (s : CutWalkPoint D X)
    {A B : s.partition.parts} (hne : A ≠ B)
    (hacyc : (contractDigraph s.dirGraph hne).IsAcyclic)
    (S' : Fin (Fintype.card (mergePartition s.partition hne).parts) ≃
      (mergePartition s.partition hne).parts)
    (hS' : (contractDigraph s.dirGraph hne).IsTopologicalOrdering S')
    (keepFirst : V → Bool) :
    let s' := mergeCutWalkPoint s hne hacyc S' hS' keepFirst
    s'.posterior ∈ CutPosteriorSpace D X s'.partition s'.dirGraph ∧
      cutPosteriorFactors D X (mergePartition s.partition hne) S'
        (mergeDecisionSet s.isDirected s.isTopological hne hacyc s.decisionSet keepFirst) ∈
        CutPosteriorSpace D X (mergePartition s.partition hne)
          (contractDigraph s.dirGraph hne) :=
  ⟨(mergeCutWalkPoint s hne hacyc S' hS' keepFirst).posterior_mem,
    mem_cutPosteriorSpace_iff.mpr ⟨S', _, hS', rfl⟩⟩

end StepTwoMergeWalk

end Papers.arxiv_2311_05248

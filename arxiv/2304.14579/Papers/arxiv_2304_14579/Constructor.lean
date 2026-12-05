module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Trygub, "Full Characterization of
   Color Degree Sequences in Complete Graphs Without Tricolored Triangles", arXiv:2304.14579,
   https://arxiv.org/abs/2304.14579. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14579.Setup
import PaperLib.Combinatorics.EdgeColoring.GallaiColoring
import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Vertex-Duplication Constructor (`arXiv:2304.14579`)

Formalizes the vertex-duplication constructor (Lemma 5.1) from Section 5 of Anton Trygub's
paper *Full Characterization of Color Degree Sequences in Complete Graphs Without Tricolored
Triangles* (`arXiv:2304.14579`), together with the monochromatic base construction and the `n = 1`
boundary counterexample for the first bullet of Lemma 5.1.

## Main declarations

- `Papers.arxiv_2304_14579.duplicateSeq`,
  `Papers.arxiv_2304_14579.duplicateSeq_def`
- `Papers.arxiv_2304_14579.isValidColorDegreeSeq_duplicate_same`
  (Lemma 5.1, first bullet, with the sharp condition `2 ≤ n`)
- `Papers.arxiv_2304_14579.isValidColorDegreeSeq_duplicate_succ`
  (Lemma 5.1, second bullet)
- `Papers.arxiv_2304_14579.isValidColorDegreeSeq_const_one`
- `Papers.arxiv_2304_14579.erratum_constructor_fin1_counterexample`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.14579v1`):
- Lemma 5.1 (L393–L411): `isValidColorDegreeSeq_duplicate_same` and
  `isValidColorDegreeSeq_duplicate_succ`

## Formalization notes

The first bullet of Lemma 5.1 (L393–L397) requires `2 ≤ n` (equivalently `1 ≤ d v`), as
witnessed at `n = 1` by `erratum_constructor_fin1_counterexample`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_14579

open SimpleGraph

section VertexDuplication

/-- Duplicates entry `v` of a sequence `d : Fin n → ℕ`, replacing `d v` by two adjacent entries
both equal to `d v + δ`. -/
def duplicateSeq {n : ℕ} (d : Fin n → ℕ) (v : Fin n) (δ : ℕ) : Fin (n + 1) → ℕ :=
  fun i ↦
    if h : i.1 < v.1 then d ⟨i.1, by omega⟩
    else if i.1 ≤ v.1 + 1 then d v + δ
    else d ⟨i.1 - 1, by omega⟩

/-- Definitional expansion of `duplicateSeq`. -/
lemma duplicateSeq_def {n : ℕ} (d : Fin n → ℕ) (v : Fin n) (δ : ℕ) (i : Fin (n + 1)) :
    duplicateSeq d v δ i =
      if h : i.1 < v.1 then d ⟨i.1, by omega⟩
      else if i.1 ≤ v.1 + 1 then d v + δ
      else d ⟨i.1 - 1, by omega⟩ := by rfl

private def dupProj {n : ℕ} (v : Fin n) (i : Fin (n + 1)) : Fin n :=
  if h : i.1 ≤ v.1 then ⟨i.1, by omega⟩ else ⟨i.1 - 1, by omega⟩

private lemma dupProj_surjective {n : ℕ} (v : Fin n) : Function.Surjective (dupProj v) := by
  intro j
  by_cases h : j.1 ≤ v.1
  · refine ⟨⟨j.1, by omega⟩, ?_⟩
    simp [dupProj, h]
  · refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
    have hnot : ¬ (j.1 + 1 ≤ v.1) := by omega
    simp [dupProj, hnot]

private lemma dupProj_eq_iff {n : ℕ} {v : Fin n} {i j : Fin (n + 1)} (hij : i ≠ j) :
    dupProj v i = dupProj v j ↔
      (i.1 = v.1 ∧ j.1 = v.1 + 1) ∨ (i.1 = v.1 + 1 ∧ j.1 = v.1) := by
  constructor
  · intro heq
    have hval := congrArg Fin.val heq
    have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    by_cases hi : i.1 ≤ v.1 <;> by_cases hj : j.1 ≤ v.1
    · simp only [dupProj, dite_eq_left, hi, hj] at hval
      exact absurd hval hne
    · simp only [dupProj, dite_eq_left, hi, dite_eq_right, hj, not_false_eq_true] at hval
      left; omega
    · simp only [dupProj, dite_eq_right, hi, not_false_eq_true, dite_eq_left, hj] at hval
      right; omega
    · simp only [dupProj, dite_eq_right, hi, hj, not_false_eq_true] at hval
      omega
  · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · have hi' : i.1 ≤ v.1 := by omega
      have hj' : ¬ j.1 ≤ v.1 := by omega
      ext
      simp only [dupProj, dite_eq_left, hi', dite_eq_right, hj', not_false_eq_true]
      omega
    · have hi' : ¬ i.1 ≤ v.1 := by omega
      have hj' : j.1 ≤ v.1 := by omega
      ext
      simp only [dupProj, dite_eq_right, hi', not_false_eq_true, dite_eq_left, hj']
      omega

private lemma dupProj_eq_v_iff {n : ℕ} {v : Fin n} {i : Fin (n + 1)} :
    dupProj v i = v ↔ i.1 = v.1 ∨ i.1 = v.1 + 1 := by
  constructor
  · intro heq
    have hval := congrArg Fin.val heq
    by_cases hi : i.1 ≤ v.1
    · simp only [dupProj, dite_eq_left, hi] at hval
      exact Or.inl hval
    · simp only [dupProj, dite_eq_right, hi, not_false_eq_true] at hval
      right; omega
  · rintro (hi | hi)
    · have hi' : i.1 ≤ v.1 := by omega
      ext
      simp only [dupProj, dite_eq_left, hi']
      exact hi
    · have hi' : ¬ i.1 ≤ v.1 := by omega
      ext
      simp only [dupProj, dite_eq_right, hi', not_false_eq_true]
      omega

private def duplicateColoring {n : ℕ} (C : TopEdgeLabeling (Fin n) ℕ)
    (v : Fin n) (c₀ : ℕ) : TopEdgeLabeling (Fin (n + 1)) ℕ :=
  EdgeLabeling.mk
    (fun i j _ ↦ if h : dupProj v i = dupProj v j then c₀ else C.get (dupProj v i) (dupProj v j) h)
    (fun i j _ ↦ by
      by_cases h : dupProj v j = dupProj v i
      · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h.symm)]
      · have h' : dupProj v i ≠ dupProj v j := fun heq ↦ h heq.symm
        simp only [dite_eq_right, h, h', not_false_eq_true]
        exact EdgeLabeling.get_comm (dupProj v i) (dupProj v j) h)

private lemma duplicateColoring_isGallai {n : ℕ} {C : TopEdgeLabeling (Fin n) ℕ}
    (hC : C.IsGallaiColoring) (v : Fin n) (c₀ : ℕ) :
    (duplicateColoring C v c₀).IsGallaiColoring := by
  rw [TopEdgeLabeling.isGallaiColoring_iff]
  intro i j k hij hjk hki
  simp only [duplicateColoring, EdgeLabeling.get_mk]
  by_cases h1 : dupProj v i = dupProj v j
  · have h2 : dupProj v j ≠ dupProj v k := by
      intro hjk_eq
      rcases (dupProj_eq_iff hij).mp h1 with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
      rcases (dupProj_eq_iff hjk).mp hjk_eq with ⟨hj', hk⟩ | ⟨hj', hk⟩ <;>
      have := Fin.val_ne_of_ne hki <;> omega
    have h3 : dupProj v k ≠ dupProj v i := by rw [h1]; exact h2.symm
    right; left
    simp only [dite_eq_right, h2, h3, not_false_eq_true]
    rw [EdgeLabeling.get_comm (dupProj v i) (dupProj v k) h3]
    congr 1
    exact h1.symm
  · by_cases h2 : dupProj v j = dupProj v k
    · have h3 : dupProj v k ≠ dupProj v i := by rw [← h2]; exact fun h ↦ h1 h.symm
      right; right
      simp only [dite_eq_right, h1, h3, not_false_eq_true]
      rw [EdgeLabeling.get_comm (dupProj v i) (dupProj v k) h3]
      congr 1
      exact h2.symm
    · by_cases h3 : dupProj v k = dupProj v i
      · left
        simp only [dite_eq_right, h1, h2, not_false_eq_true]
        rw [EdgeLabeling.get_comm (dupProj v k) (dupProj v j) h2]
        congr 1
        exact h3.symm
      · simp only [dite_eq_right, h1, h2, h3, not_false_eq_true]
        exact TopEdgeLabeling.isGallaiColoring_iff.mp hC h1 h2 h3

private lemma duplicateColoring_incidentColorSet_ne {n : ℕ} (C : TopEdgeLabeling (Fin n) ℕ)
    (v : Fin n) (c₀ : ℕ) {i : Fin (n + 1)} (hi : dupProj v i ≠ v) :
    (duplicateColoring C v c₀).incidentColorSet i = C.incidentColorSet (dupProj v i) := by
  ext c
  simp only [EdgeLabeling.mem_incidentColorSet_iff, top_adj]
  constructor
  · rintro ⟨j, hij, rfl⟩
    have hp : dupProj v i ≠ dupProj v j := by
      intro heq
      rcases (dupProj_eq_iff hij).mp heq with ⟨hi', _⟩ | ⟨hi', _⟩
      · exact hi (dupProj_eq_v_iff.mpr (Or.inl hi'))
      · exact hi (dupProj_eq_v_iff.mpr (Or.inr hi'))
    refine ⟨dupProj v j, hp, ?_⟩
    simp [duplicateColoring, EdgeLabeling.get_mk, hp]
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨j, rfl⟩ := dupProj_surjective v u
    have hij : i ≠ j := fun h ↦ hu (congrArg (dupProj v) h)
    refine ⟨j, hij, ?_⟩
    simp [duplicateColoring, EdgeLabeling.get_mk, hu]

private lemma duplicateColoring_incidentColorSet_eq {n : ℕ} (C : TopEdgeLabeling (Fin n) ℕ)
    (v : Fin n) (c₀ : ℕ) {i : Fin (n + 1)} (hi : dupProj v i = v) :
    (duplicateColoring C v c₀).incidentColorSet i = insert c₀ (C.incidentColorSet v) := by
  ext c
  simp only [EdgeLabeling.mem_incidentColorSet_iff, top_adj, Set.mem_insert_iff]
  constructor
  · rintro ⟨j, hij, rfl⟩
    by_cases hp : dupProj v i = dupProj v j
    · left
      simp [duplicateColoring, EdgeLabeling.get_mk, hp]
    · right
      have hvj : v ≠ dupProj v j := fun h ↦ hp (hi.trans h)
      refine ⟨dupProj v j, hvj, ?_⟩
      simp only [duplicateColoring, EdgeLabeling.get_mk, dite_eq_right, hp, not_false_eq_true]
      have hEq : ∀ (a b : Fin n) (hab : a ≠ b) (h' : v ≠ b), a = v →
          C.get v b h' = C.get a b hab := by
        rintro _ b hab h' rfl; rfl
      exact hEq (dupProj v i) (dupProj v j) hp hvj hi
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · rcases dupProj_eq_v_iff.mp hi with hi0 | hi1
      · let j : Fin (n + 1) := ⟨v.1 + 1, by omega⟩
        have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; simp [j] at this; omega
        have hp : dupProj v i = dupProj v j :=
          hi.trans (dupProj_eq_v_iff.mpr (Or.inr rfl)).symm
        refine ⟨j, hij, ?_⟩
        simp [duplicateColoring, EdgeLabeling.get_mk, hp]
      · let j : Fin (n + 1) := ⟨v.1, by omega⟩
        have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; simp [j] at this; omega
        have hp : dupProj v i = dupProj v j :=
          hi.trans (dupProj_eq_v_iff.mpr (Or.inl rfl)).symm
        refine ⟨j, hij, ?_⟩
        simp [duplicateColoring, EdgeLabeling.get_mk, hp]
    · obtain ⟨j, rfl⟩ := dupProj_surjective v u
      have hp : dupProj v i ≠ dupProj v j := by rw [hi]; exact hu
      have hij : i ≠ j := fun h ↦ hp (congrArg (dupProj v) h)
      refine ⟨j, hij, ?_⟩
      simp only [duplicateColoring, EdgeLabeling.get_mk, dite_eq_right, hp, not_false_eq_true]
      have hEq : ∀ (a b : Fin n) (hab : a ≠ b) (h' : v ≠ b), a = v →
          C.get a b hab = C.get v b h' := by
        rintro _ b hab h' rfl; rfl
      exact hEq (dupProj v i) (dupProj v j) hp hu hi

/-- **Vertex-Duplication Constructor, First Bullet** (Lemma 5.1, repaired with sharp
condition `2 ≤ n`): if `d : Fin n → ℕ` is a valid color degree sequence for `Kₙ` with `n ≥ 2`,
then duplicating entry `v` with the same color degree `d v` yields a valid color degree sequence
for `K_{n+1}`. -/
theorem isValidColorDegreeSeq_duplicate_same {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (hd : IsValidColorDegreeSeq d) (v : Fin n) :
    IsValidColorDegreeSeq (duplicateSeq d v 0) := by
  obtain ⟨C, hC, hdeg⟩ := isValidColorDegreeSeq_iff.mp hd
  have hpos : 0 < C.colorDegree v := colorDegree_pos_of_two_le (by simpa using hn) C v
  have hne : (C.incidentColorSet v).Nonempty :=
    (Set.ncard_pos (C.finite_incidentColorSet_of_finite v)).mp
      (by rwa [← EdgeLabeling.colorDegree_def])
  obtain ⟨c₀, hc₀⟩ := hne
  rw [isValidColorDegreeSeq_iff]
  refine ⟨duplicateColoring C v c₀, duplicateColoring_isGallai hC v c₀, fun i ↦ ?_⟩
  by_cases hi : dupProj v i = v
  · rw [EdgeLabeling.colorDegree_def, duplicateColoring_incidentColorSet_eq C v c₀ hi,
      Set.insert_eq_of_mem hc₀, ← EdgeLabeling.colorDegree_def, hdeg v]
    rcases dupProj_eq_v_iff.mp hi with hi0 | hi1 <;>
    · simp only [duplicateSeq_def, add_zero]
      have h1 : ¬ i.1 < v.1 := by omega
      have h2 : i.1 ≤ v.1 + 1 := by omega
      simp [h1, h2]
  · rw [EdgeLabeling.colorDegree_def, duplicateColoring_incidentColorSet_ne C v c₀ hi,
      ← EdgeLabeling.colorDegree_def, hdeg (dupProj v i)]
    have hnot : ¬ (i.1 = v.1 ∨ i.1 = v.1 + 1) := fun h ↦ hi (dupProj_eq_v_iff.mpr h)
    by_cases hlt : i.1 < v.1
    · have hle : i.1 ≤ v.1 := by omega
      simp [duplicateSeq_def, dupProj, hlt, hle]
    · have hgt : ¬ i.1 ≤ v.1 + 1 := by omega
      have hgt0 : ¬ i.1 ≤ v.1 := by omega
      simp [duplicateSeq_def, dupProj, hlt, hgt, hgt0]

/-- **Vertex-Duplication Constructor, Second Bullet** (Lemma 5.1): if `d : Fin n → ℕ` is a
valid color degree sequence for `Kₙ`, then duplicating entry `v` with color degree `d v + 1` yields
a valid color degree sequence for `K_{n+1}`. -/
theorem isValidColorDegreeSeq_duplicate_succ {n : ℕ} {d : Fin n → ℕ}
    (hd : IsValidColorDegreeSeq d) (v : Fin n) :
    IsValidColorDegreeSeq (duplicateSeq d v 1) := by
  classical
  obtain ⟨C, hC, hdeg⟩ := isValidColorDegreeSeq_iff.mp hd
  have hfin : (C.incidentColorSet v).Finite := C.finite_incidentColorSet_of_finite v
  obtain ⟨c₀, hc₀⟩ := Infinite.exists_notMem_finset hfin.toFinset
  have hc₀_not : c₀ ∉ C.incidentColorSet v := fun h ↦ hc₀ (hfin.mem_toFinset.mpr h)
  rw [isValidColorDegreeSeq_iff]
  refine ⟨duplicateColoring C v c₀, duplicateColoring_isGallai hC v c₀, fun i ↦ ?_⟩
  by_cases hi : dupProj v i = v
  · rw [EdgeLabeling.colorDegree_def, duplicateColoring_incidentColorSet_eq C v c₀ hi,
      Set.ncard_insert_of_notMem hc₀_not hfin, ← EdgeLabeling.colorDegree_def, hdeg v]
    rcases dupProj_eq_v_iff.mp hi with hi0 | hi1 <;>
    · simp only [duplicateSeq_def]
      have h1 : ¬ i.1 < v.1 := by omega
      have h2 : i.1 ≤ v.1 + 1 := by omega
      simp [h1, h2]
  · rw [EdgeLabeling.colorDegree_def, duplicateColoring_incidentColorSet_ne C v c₀ hi,
      ← EdgeLabeling.colorDegree_def, hdeg (dupProj v i)]
    have hnot : ¬ (i.1 = v.1 ∨ i.1 = v.1 + 1) := fun h ↦ hi (dupProj_eq_v_iff.mpr h)
    by_cases hlt : i.1 < v.1
    · have hle : i.1 ≤ v.1 := by omega
      simp [duplicateSeq_def, dupProj, hlt, hle]
    · have hgt : ¬ i.1 ≤ v.1 + 1 := by omega
      have hgt0 : ¬ i.1 ≤ v.1 := by omega
      simp [duplicateSeq_def, dupProj, hlt, hgt, hgt0]

/-- For every `n ≥ 2`, the all-ones sequence `(1, ..., 1)` is realized by a monochromatic Gallai
coloring of `Kₙ`. -/
theorem isValidColorDegreeSeq_const_one {n : ℕ} (hn : 2 ≤ n) :
    IsValidColorDegreeSeq (fun _ : Fin n ↦ 1) := by
  let C : TopEdgeLabeling (Fin n) ℕ :=
    EdgeLabeling.mk (fun _ _ _ ↦ 0) (fun _ _ _ ↦ rfl)
  rw [isValidColorDegreeSeq_iff]
  refine ⟨C, TopEdgeLabeling.isGallaiColoring_const (c := 0) (fun _ _ _ ↦ rfl), fun i ↦ ?_⟩
  have hset : C.incidentColorSet i = {0} := by
    ext c
    simp only [EdgeLabeling.mem_incidentColorSet_iff, top_adj, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl
      have hnt : Nontrivial (Fin n) :=
        Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
      obtain ⟨j, hji⟩ := exists_ne i
      exact ⟨j, hji.symm, rfl⟩
  rw [EdgeLabeling.colorDegree_def, hset, Set.ncard_singleton]

/-- **Counterexample for Lemma 5.1 (first bullet) at `n = 1`**: the sequence `(0)` is a
valid color degree sequence for `K₁`, whereas duplicating vertex `0` with unchanged degree
produces `(0, 0)`, which is not a valid color degree sequence for `K₂`. -/
theorem erratum_constructor_fin1_counterexample :
    IsValidColorDegreeSeq (![0] : Fin 1 → ℕ) ∧
      ¬ IsValidColorDegreeSeq (duplicateSeq (![0] : Fin 1 → ℕ) 0 0) := by
  constructor
  · let C : TopEdgeLabeling (Fin 1) ℕ :=
      EdgeLabeling.mk (fun _ _ _ ↦ 0) (fun _ _ _ ↦ rfl)
    rw [isValidColorDegreeSeq_iff]
    refine ⟨C, TopEdgeLabeling.isGallaiColoring_const (c := 0) (fun _ _ _ ↦ rfl), fun i ↦ ?_⟩
    fin_cases i
    dsimp only
    change C.colorDegree 0 = (![0] : Fin 1 → ℕ) 0
    have hset : C.incidentColorSet 0 = ∅ := by
      ext c
      simp only [EdgeLabeling.mem_incidentColorSet_iff, top_adj, Set.mem_empty_iff_false,
        iff_false, not_exists]
      intro u hu
      exact absurd (Subsingleton.elim 0 u) hu
    rw [EdgeLabeling.colorDegree_def, hset, Set.ncard_empty]
    rfl
  · intro h
    obtain ⟨C, _, hdeg⟩ := isValidColorDegreeSeq_iff.mp h
    have hpos := colorDegree_pos_of_two_le (show 2 ≤ Fintype.card (Fin 2) by simp) C 0
    have h0 : duplicateSeq (![0] : Fin 1 → ℕ) 0 0 0 = 0 := by simp [duplicateSeq_def]
    have := hdeg 0
    omega

end VertexDuplication

end Papers.arxiv_2304_14579

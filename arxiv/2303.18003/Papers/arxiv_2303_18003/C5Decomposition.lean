module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiao Ju, Shenwei Huang, "Near Optimal
   Colourability on Hereditary Graph Families", arXiv:2303.18003,
   https://arxiv.org/abs/2303.18003, DOI: https://doi.org/10.1016/j.tcs.2024.114465. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.NearOptimal
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph
public import Papers.arxiv_2303_18003.Antihole

import Mathlib.Data.ZMod.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Induced `C₅` Decomposition and Case 1 of Theorem 8 (`arXiv:2303.18003`)

Formalization of the induced `5`-cycle structural decomposition, Claims 1–7
(`\label{clm:whole}`–`\label{clm:neighbourhoodclique}`), and Case 1 of Theorem 8
(`\label{clm:case1_bd}`–`\label{clm:case1_partsc5free}`) from Ju and Huang (`arXiv:2303.18003v2`,
`main.tex` lines 370–497).

## Formalization notes

Case 1 (`chromaticNumber_eq_cliqueNum_case1`) invokes the Strong Perfect Graph Theorem
(`PaperLib.SimpleGraph.IsBerge.isPerfect_of_finite`, cited as Theorem 4 `\label{thm:SPGT}`).
-/

@[expose] public section

namespace Papers.arxiv_2303_18003

open SimpleGraph

/-! ### 1. Induced `C₅` Decomposition and Dihedral Symmetry -/

section C5Setup

variable {V : Type*} {G : SimpleGraph V}

/-- Canonical equivalence `ZMod 5 ≃ Fin 5` for modular index arithmetic on `cycleGraph 5`. -/
def cycleGraphFiveZModEquiv : ZMod 5 ≃ Fin 5 where
  toFun i := ⟨i.val, i.val_lt⟩
  invFun i := (i.val : ZMod 5)
  left_inv i := ZMod.natCast_zmod_val i
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

@[simp] theorem cycleGraphFiveZModEquiv_adj_iff (i j : ZMod 5) :
    (cycleGraph 5).Adj (cycleGraphFiveZModEquiv i) (cycleGraphFiveZModEquiv j) ↔
      j = i + 1 ∨ j = i - 1 := by
  change cycleGraphFiveZModEquiv j ∈ (cycleGraph 5).neighborSet (cycleGraphFiveZModEquiv i) ↔ _
  rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert i j; decide

/-- Indexing the vertices of an induced `5`-cycle `q : cycleGraph 5 ↪g G` by `ZMod 5`. -/
def qZMod (q : cycleGraph 5 ↪g G) (i : ZMod 5) : V :=
  q (cycleGraphFiveZModEquiv i)

theorem qZMod_injective (q : cycleGraph 5 ↪g G) : Function.Injective (qZMod q) :=
  q.injective.comp cycleGraphFiveZModEquiv.injective

@[simp] theorem qZMod_inj_iff (q : cycleGraph 5 ↪g G) {i j : ZMod 5} :
    qZMod q i = qZMod q j ↔ i = j :=
  (qZMod_injective q).eq_iff

@[simp] theorem qZMod_adj_iff (q : cycleGraph 5 ↪g G) (i j : ZMod 5) :
    G.Adj (qZMod q i) (qZMod q j) ↔ j = i + 1 ∨ j = i - 1 :=
  q.map_adj_iff.trans (cycleGraphFiveZModEquiv_adj_iff i j)

/-- Vertex set `Q` of an induced `5`-cycle `q : cycleGraph 5 ↪g G`. -/
def qRange (q : cycleGraph 5 ↪g G) : Set V := Set.range (qZMod q)

theorem qRange_eq_range (q : cycleGraph 5 ↪g G) : qRange q = Set.range q := by
  ext u
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨cycleGraphFiveZModEquiv i, hi⟩,
    fun ⟨x, hx⟩ ↦ ⟨cycleGraphFiveZModEquiv.symm x, by simp [qZMod, hx]⟩⟩

theorem qZMod_mem_qRange (q : cycleGraph 5 ↪g G) (i : ZMod 5) : qZMod q i ∈ qRange q := ⟨i, rfl⟩

/-- `Aᵢ`: vertices outside `Q` whose neighborhood in `Q` is `{q(i - 1), q(i + 1)}`. -/
def partA (q : cycleGraph 5 ↪g G) (i : ZMod 5) : Set V :=
  {u | u ∉ qRange q ∧ ∀ j : ZMod 5, G.Adj u (qZMod q j) ↔ j = i - 1 ∨ j = i + 1}

/-- `Bᵢ`: vertices outside `Q` whose neighborhood in `Q` is `{q(i), q(i - 2), q(i + 2)}`. -/
def partB (q : cycleGraph 5 ↪g G) (i : ZMod 5) : Set V :=
  {u | u ∉ qRange q ∧ ∀ j : ZMod 5, G.Adj u (qZMod q j) ↔ j = i ∨ j = i - 2 ∨ j = i + 2}

/-- `Dᵢ`: vertices outside `Q` adjacent to every vertex of `Q` except `q(i)`. -/
def partD (q : cycleGraph 5 ↪g G) (i : ZMod 5) : Set V :=
  {u | u ∉ qRange q ∧ ∀ j : ZMod 5, G.Adj u (qZMod q j) ↔ j ≠ i}

/-- `F`: vertices outside `Q` complete to `Q`. -/
def partF (q : cycleGraph 5 ↪g G) : Set V :=
  {u | u ∉ qRange q ∧ ∀ j : ZMod 5, G.Adj u (qZMod q j)}

/-- `Z`: vertices outside `Q` anti-complete to `Q`. -/
def partZ (q : cycleGraph 5 ↪g G) : Set V :=
  {u | u ∉ qRange q ∧ ∀ j : ZMod 5, ¬ G.Adj u (qZMod q j)}

/-- `A = ⋃ i, Aᵢ`. -/
def unionA (q : cycleGraph 5 ↪g G) : Set V := ⋃ i : ZMod 5, partA q i
/-- `B = ⋃ i, Bᵢ`. -/
def unionB (q : cycleGraph 5 ↪g G) : Set V := ⋃ i : ZMod 5, partB q i
/-- `D = ⋃ i, Dᵢ`. -/
def unionD (q : cycleGraph 5 ↪g G) : Set V := ⋃ i : ZMod 5, partD q i
/-- `Sᵢ = Aᵢ ∪ {q(i)}`. -/
def partS (q : cycleGraph 5 ↪g G) (i : ZMod 5) : Set V := partA q i ∪ {qZMod q i}
/-- `S = ⋃ i, Sᵢ = A ∪ Q`. -/
def unionS (q : cycleGraph 5 ↪g G) : Set V := ⋃ i : ZMod 5, partS q i

lemma unionS_def (q : cycleGraph 5 ↪g G) : unionS q = ⋃ i : ZMod 5, partS q i := rfl

/-- Dihedral re-indexing of an induced `5`-cycle (`i ↦ ±i + shift` in `ZMod 5`). -/
def dihedralCycleFiveEmbedding (q : cycleGraph 5 ↪g G) (refl : Bool) (shift : ZMod 5) :
    cycleGraph 5 ↪g G where
  toEmbedding :=
    ⟨fun x ↦ qZMod q ((if refl then -cycleGraphFiveZModEquiv.symm x
        else cycleGraphFiveZModEquiv.symm x) + shift),
     fun x y h ↦ by
       have h1 := add_right_cancel ((qZMod_injective q) h)
       have h2 : cycleGraphFiveZModEquiv.symm x = cycleGraphFiveZModEquiv.symm y := by
         cases refl <;> simp_all
       exact cycleGraphFiveZModEquiv.symm.injective h2⟩
  map_rel_iff' {x y} := by
    change G.Adj (qZMod q _) (qZMod q _) ↔ (cycleGraph 5).Adj x y
    rw [qZMod_adj_iff, ← cycleGraphFiveZModEquiv.apply_symm_apply x,
      ← cycleGraphFiveZModEquiv.apply_symm_apply y, cycleGraphFiveZModEquiv_adj_iff]
    generalize cycleGraphFiveZModEquiv.symm x = a
    generalize cycleGraphFiveZModEquiv.symm y = b
    revert refl shift a b
    decide

private lemma dihedral_surj (refl : Bool) (shift y : ZMod 5) :
    ∃ k : ZMod 5, (if refl then -k else k) + shift = y :=
  ⟨if refl then -(y - shift) else y - shift, by cases refl <;> simp⟩

@[simp] theorem qZMod_dihedralCycleFiveEmbedding (q : cycleGraph 5 ↪g G) (refl : Bool)
    (shift i : ZMod 5) :
    qZMod (dihedralCycleFiveEmbedding q refl shift) i =
      qZMod q ((if refl then -i else i) + shift) := by
  simp [qZMod, dihedralCycleFiveEmbedding]

@[simp] theorem qRange_dihedralCycleFiveEmbedding (q : cycleGraph 5 ↪g G) (refl : Bool)
    (shift : ZMod 5) :
    qRange (dihedralCycleFiveEmbedding q refl shift) = qRange q := by
  ext u; simp only [qRange, Set.mem_range, qZMod_dihedralCycleFiveEmbedding]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨j, hj⟩ ↦
    let ⟨i, hi⟩ := dihedral_surj refl shift j; ⟨i, hi ▸ hj⟩⟩

private lemma dihedral_a_iff (refl : Bool) (shift k i : ZMod 5) :
    ((if refl then -k else k) + shift = (if refl then -i else i) + shift - 1 ∨
     (if refl then -k else k) + shift = (if refl then -i else i) + shift + 1) ↔
      (k = i - 1 ∨ k = i + 1) := by revert refl shift k i; decide

private lemma dihedral_b_iff (refl : Bool) (shift k i : ZMod 5) :
    ((if refl then -k else k) + shift = (if refl then -i else i) + shift ∨
     (if refl then -k else k) + shift = (if refl then -i else i) + shift - 2 ∨
     (if refl then -k else k) + shift = (if refl then -i else i) + shift + 2) ↔
      (k = i ∨ k = i - 2 ∨ k = i + 2) := by revert refl shift k i; decide

private lemma dihedral_d_iff (refl : Bool) (shift k i : ZMod 5) :
    ((if refl then -k else k) + shift ≠ (if refl then -i else i) + shift) ↔ k ≠ i := by
  revert refl shift k i; decide

@[simp] theorem partA_dihedralCycleFiveEmbedding (q : cycleGraph 5 ↪g G) (refl : Bool)
    (shift i : ZMod 5) :
    partA (dihedralCycleFiveEmbedding q refl shift) i =
      partA q ((if refl then -i else i) + shift) := by
  ext u; simp only [partA, Set.mem_ofPred_eq, qRange_dihedralCycleFiveEmbedding,
    qZMod_dihedralCycleFiveEmbedding]
  refine and_congr_right fun _ ↦ ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨k, hk⟩ := dihedral_surj refl shift j; rw [← hk, h k, dihedral_a_iff]
  · rw [h ((if refl then -j else j) + shift), dihedral_a_iff]

@[simp] theorem partB_dihedralCycleFiveEmbedding (q : cycleGraph 5 ↪g G) (refl : Bool)
    (shift i : ZMod 5) :
    partB (dihedralCycleFiveEmbedding q refl shift) i =
      partB q ((if refl then -i else i) + shift) := by
  ext u; simp only [partB, Set.mem_ofPred_eq, qRange_dihedralCycleFiveEmbedding,
    qZMod_dihedralCycleFiveEmbedding]
  refine and_congr_right fun _ ↦ ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨k, hk⟩ := dihedral_surj refl shift j; rw [← hk, h k, dihedral_b_iff]
  · rw [h ((if refl then -j else j) + shift), dihedral_b_iff]

@[simp] theorem partD_dihedralCycleFiveEmbedding (q : cycleGraph 5 ↪g G) (refl : Bool)
    (shift i : ZMod 5) :
    partD (dihedralCycleFiveEmbedding q refl shift) i =
      partD q ((if refl then -i else i) + shift) := by
  ext u; simp only [partD, Set.mem_ofPred_eq, qRange_dihedralCycleFiveEmbedding,
    qZMod_dihedralCycleFiveEmbedding]
  refine and_congr_right fun _ ↦ ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨k, hk⟩ := dihedral_surj refl shift j; rw [← hk, h k, dihedral_d_iff]
  · rw [h ((if refl then -j else j) + shift), dihedral_d_iff]

@[simp] theorem partF_dihedralCycleFiveEmbedding (q : cycleGraph 5 ↪g G) (refl : Bool)
    (shift : ZMod 5) :
    partF (dihedralCycleFiveEmbedding q refl shift) = partF q := by
  ext u; simp only [partF, Set.mem_ofPred_eq, qRange_dihedralCycleFiveEmbedding,
    qZMod_dihedralCycleFiveEmbedding]
  exact and_congr_right fun _ ↦ ⟨fun h j ↦ let ⟨k, hk⟩ := dihedral_surj refl shift j; hk ▸ h k,
    fun h k ↦ h _⟩

@[simp] theorem partZ_dihedralCycleFiveEmbedding (q : cycleGraph 5 ↪g G) (refl : Bool)
    (shift : ZMod 5) :
    partZ (dihedralCycleFiveEmbedding q refl shift) = partZ q := by
  ext u; simp only [partZ, Set.mem_ofPred_eq, qRange_dihedralCycleFiveEmbedding,
    qZMod_dihedralCycleFiveEmbedding]
  exact and_congr_right fun _ ↦ ⟨fun h j ↦ let ⟨k, hk⟩ := dihedral_surj refl shift j; hk ▸ h k,
    fun h k ↦ h _⟩

@[simp] theorem partS_dihedralCycleFiveEmbedding (q : cycleGraph 5 ↪g G) (refl : Bool)
    (shift i : ZMod 5) :
    partS (dihedralCycleFiveEmbedding q refl shift) i =
      partS q ((if refl then -i else i) + shift) := by simp [partS]

@[simp] theorem unionD_dihedralCycleFiveEmbedding (q : cycleGraph 5 ↪g G) (refl : Bool)
    (shift : ZMod 5) :
    unionD (dihedralCycleFiveEmbedding q refl shift) = unionD q := by
  ext u; simp only [unionD, Set.mem_iUnion, partD_dihedralCycleFiveEmbedding]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨j, hj⟩ ↦
    let ⟨i, hi⟩ := dihedral_surj refl shift j; ⟨i, hi ▸ hj⟩⟩

end C5Setup

/-! ### 2. General Structural Claims (`\label{clm:whole}`–`\label{clm:neighbourhoodclique}`) -/

section GeneralClaims

variable {V : Type*} {G : SimpleGraph V}

/-- Exhaustive case split on `ZMod 5`. -/
theorem zmod5_eq_cases (j : ZMod 5) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
  revert j; decide

private lemma zmod5_lookup_eq (b₀ b₁ b₂ b₃ b₄ : Bool) :
    let f : ZMod 5 → Bool := fun j ↦
      if j = 0 then b₀ else if j = 1 then b₁ else if j = 2 then b₂ else if j = 3 then b₃ else b₄
    f 0 = b₀ ∧ f 1 = b₁ ∧ f 2 = b₂ ∧ f 3 = b₃ ∧ f 4 = b₄ := by
  revert b₀ b₁ b₂ b₃ b₄; decide

private lemma zmod5_lookup_apply (g : ZMod 5 → Bool) (j : ZMod 5) :
    (if j = 0 then g 0 else if j = 1 then g 1 else if j = 2 then g 2
      else if j = 3 then g 3 else g 4) = g j := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := zmod5_lookup_eq (g 0) (g 1) (g 2) (g 3) (g 4)
  rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
  exacts [h0, h1, h2, h3, h4]

private lemma zmod5_bool_cases (b₀ b₁ b₂ b₃ b₄ : Bool) :
    let f : ZMod 5 → Bool := fun j ↦
      if j = 0 then b₀ else if j = 1 then b₁ else if j = 2 then b₂ else if j = 3 then b₃ else b₄
    (∃ a c d : ZMod 5, f a = true ∧ (d = c + 1 ∨ d = c - 1) ∧ f c = false ∧ f d = false ∧
      ¬ (c = a + 1 ∨ c = a - 1) ∧ ¬ (d = a + 1 ∨ d = a - 1)) ∨
    (∃ i : ZMod 5, ∀ j : ZMod 5, f j = true ↔ j = i - 1 ∨ j = i + 1) ∨
    (∃ i : ZMod 5, ∀ j : ZMod 5, f j = true ↔ j = i ∨ j = i - 2 ∨ j = i + 2) ∨
    (∃ i : ZMod 5, ∀ j : ZMod 5, f j = true ↔ j ≠ i) ∨
    (∀ j : ZMod 5, f j = true) ∨
    (∀ j : ZMod 5, f j = false) := by
  revert b₀ b₁ b₂ b₃ b₄; decide

/-- **Claim 1 (`\label{clm:whole}`)**: In a `2K₂`-free graph, every vertex belongs to
`Q ∪ A ∪ B ∪ D ∪ F ∪ Z`. -/
theorem clm_whole (h2k2 : G.IsInducedSubgraphFree twoK2Graph) (q : cycleGraph 5 ↪g G) :
    Set.univ = qRange q ∪ unionA q ∪ unionB q ∪ unionD q ∪ partF q ∪ partZ q := by
  classical
  ext u
  simp only [Set.mem_univ, true_iff, Set.mem_union, unionA, unionB, unionD, Set.mem_iUnion]
  by_cases huQ : u ∈ qRange q
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl huQ))))
  · let f : ZMod 5 → Bool := fun j ↦ decide (G.Adj u (qZMod q j))
    have hs : ∀ j : ZMod 5, G.Adj u (qZMod q j) ↔ f j = true := fun j ↦ by simp [f]
    have hsf : ∀ j : ZMod 5, ¬ G.Adj u (qZMod q j) ↔ f j = false := fun j ↦ by simp [f]
    have hcases := zmod5_bool_cases (f 0) (f 1) (f 2) (f 3) (f 4)
    dsimp only at hcases
    simp only [zmod5_lookup_apply f] at hcases
    rcases hcases with
      ⟨a, c, d, ha, hcd, hc, hd, hac, had⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | hF | hZ
    · exact False.elim (h2k2 ⟨twoK2GraphEmbedding ((hs a).mpr ha) ((qZMod_adj_iff q c d).mpr hcd)
        ((hsf c).mpr hc) ((hsf d).mpr hd)
        (mt (qZMod_adj_iff q a c).mp hac) (mt (qZMod_adj_iff q a d).mp had)⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, huQ, fun j ↦ (hs j).trans (hi j)⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, huQ, fun j ↦ (hs j).trans (hi j)⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨i, huQ, fun j ↦ (hs j).trans (hi j)⟩))
    · exact Or.inl (Or.inr ⟨huQ, fun j ↦ (hs j).mpr (hF j)⟩)
    · exact Or.inr ⟨huQ, fun j ↦ (hsf j).mpr (hZ j)⟩

private lemma clm_astable_zero (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (q : cycleGraph 5 ↪g G) : G.IsIndepSet (partS q 0 ∪ partZ q) := by
  have na23 {u : V} (hu : u ∈ partS q 0 ∪ partZ q) :
      ¬ G.Adj u (qZMod q 3) ∧ ¬ G.Adj u (qZMod q 2) := by
    rcases hu with (⟨_, hA⟩ | rfl) | ⟨_, hZ⟩
    · rw [hA, hA]; decide
    · rw [qZMod_adj_iff, qZMod_adj_iff]; decide
    · exact ⟨hZ 3, hZ 2⟩
  intro u₁ hu₁ u₂ hu₂ _ hadj
  exact h2k2 ⟨twoK2GraphEmbedding hadj ((qZMod_adj_iff q 3 2).mpr (by decide))
    (na23 hu₁).1 (na23 hu₁).2 (na23 hu₂).1 (na23 hu₂).2⟩

/-- **Claim 2 (`\label{clm:astable}`)**: Each `Sᵢ ∪ Z` is an independent set in `G`. -/
theorem clm_astable (h2k2 : G.IsInducedSubgraphFree twoK2Graph) (q : cycleGraph 5 ↪g G)
    (i : ZMod 5) : G.IsIndepSet (partS q i ∪ partZ q) := by
  have h := clm_astable_zero h2k2 (dihedralCycleFiveEmbedding q false i)
  simpa using h

theorem isIndepSet_partS (h2k2 : G.IsInducedSubgraphFree twoK2Graph) (q : cycleGraph 5 ↪g G)
    (i : ZMod 5) : G.IsIndepSet (partS q i) :=
  (clm_astable h2k2 q i).mono Set.subset_union_left

theorem isIndepSet_partZ (h2k2 : G.IsInducedSubgraphFree twoK2Graph) (q : cycleGraph 5 ↪g G) :
    G.IsIndepSet (partZ q) :=
  (clm_astable h2k2 q 0).mono Set.subset_union_right

theorem isAntiCompleteBetween_partZ_partS (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (q : cycleGraph 5 ↪g G) (i : ZMod 5) : G.IsAntiCompleteBetween (partZ q) (partS q i) := by
  intro z hz u hu hadj
  have hne : z ≠ u := fun h ↦ by
    subst h
    rcases hu with ⟨_, hA⟩ | rfl
    · exact hz.2 (i - 1) ((hA (i - 1)).mpr (Or.inl rfl))
    · exact hz.1 (qZMod_mem_qRange q i)
  exact clm_astable h2k2 q i (Or.inr hz) (Or.inl hu) hne hadj

theorem isAntiCompleteBetween_partZ_unionS (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (q : cycleGraph 5 ↪g G) : G.IsAntiCompleteBetween (partZ q) (unionS q) := by
  intro z hz u hu hadj
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
  exact isAntiCompleteBetween_partZ_partS h2k2 q i hz hi hadj

/-- Helper to construct an induced `pathGraph 4 ↪g G` from four vertices `v₀, v₁, v₂, v₃`. -/
def inducedPathFourOfFour {v₀ v₁ v₂ v₃ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h02 : ¬ G.Adj v₀ v₂) (h03 : ¬ G.Adj v₀ v₃) (h13 : ¬ G.Adj v₁ v₃) :
    pathGraph 4 ↪g G where
  toEmbedding :=
    ⟨![v₀, v₁, v₂, v₃],
     fun a b h ↦ by
       have h02_ne : v₀ ≠ v₂ := fun heq ↦ h03 (heq ▸ h23)
       have h03_ne : v₀ ≠ v₃ := fun heq ↦ h02 (heq ▸ h23.symm)
       have h13_ne : v₁ ≠ v₃ := fun heq ↦ h03 (heq ▸ h01)
       fin_cases a <;> fin_cases b <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.cons_val, Matrix.cons_val_fin_one] at h <;>
         first | rfl | exact absurd h (by first
           | exact h01.ne | exact h01.ne.symm | exact h12.ne | exact h12.ne.symm
           | exact h23.ne | exact h23.ne.symm | exact h02_ne | exact h02_ne.symm
           | exact h03_ne | exact h03_ne.symm | exact h13_ne | exact h13_ne.symm)⟩
  map_rel_iff' {a b} := by
    have h10 : G.Adj v₁ v₀ := h01.symm
    have h21 : G.Adj v₂ v₁ := h12.symm
    have h32 : G.Adj v₃ v₂ := h23.symm
    have h20 : ¬ G.Adj v₂ v₀ := fun h ↦ h02 h.symm
    have h30 : ¬ G.Adj v₃ v₀ := fun h ↦ h03 h.symm
    have h31 : ¬ G.Adj v₃ v₁ := fun h ↦ h13 h.symm
    fin_cases a <;> fin_cases b <;> dsimp only [Function.Embedding.coeFn_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one]
    all_goals first
      | exact iff_of_true h01 (by decide) | exact iff_of_true h12 (by decide)
      | exact iff_of_true h23 (by decide) | exact iff_of_true h10 (by decide)
      | exact iff_of_true h21 (by decide) | exact iff_of_true h32 (by decide)
      | exact iff_of_false (fun h ↦ G.loopless.irrefl _ h) (by decide)
      | exact iff_of_false h02 (by decide) | exact iff_of_false h03 (by decide)
      | exact iff_of_false h13 (by decide) | exact iff_of_false h20 (by decide)
      | exact iff_of_false h30 (by decide) | exact iff_of_false h31 (by decide)

/-- Extract an `n`-clique finset inside `S` whenever `n ≤ (G.induce S).cliqueNum`. -/
theorem exists_isNClique_subset_of_le_cliqueNum {S : Set V} {k : ℕ}
    (hk : k ≤ (G.induce S).cliqueNum) :
    ∃ K : Finset V, (K : Set V) ⊆ S ∧ G.IsNClique k K := by
  classical
  obtain ⟨K₀, hK₀⟩ := (G.induce S).exists_isNClique_cliqueNum
  obtain ⟨L₀, hL₀_sub, hL₀_card⟩ := Finset.exists_subset_card_eq (hK₀.card_eq ▸ hk)
  refine ⟨L₀.map ⟨Subtype.val, Subtype.val_injective⟩, fun x hx ↦ ?_,
    fun x hx y hy hxy ↦ ?_, by simp [hL₀_card]⟩
  · obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hx; exact s.2
  · obtain ⟨sx, hsx, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨sy, hsy, rfl⟩ := Finset.mem_map.mp hy
    exact hK₀.isClique (hL₀_sub hsx) (hL₀_sub hsy) fun h ↦ hxy (congrArg Subtype.val h)

/-- **Claim 3 (`\label{clm:dfomega}`)**: For `1 ≤ n`, each `Dᵢ ∪ F` has clique number at most
`n - 1`. -/
theorem clm_dfomega {n : ℕ} (hn : 1 ≤ n)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G) (i : ZMod 5) :
    (G.induce (partD q i ∪ partF q)).cliqueNum ≤ n - 1 := by
  suffices h0 : ∀ q0 : cycleGraph 5 ↪g G,
      (G.induce (partD q0 0 ∪ partF q0)).cliqueNum ≤ n - 1 by
    have h := h0 (dihedralCycleFiveEmbedding q false i)
    rwa [show partD (dihedralCycleFiveEmbedding q false i) 0 = partD q i by simp,
         show partF (dihedralCycleFiveEmbedding q false i) = partF q by simp] at h
  intro q0; by_contra! hgt
  obtain ⟨K, hK_sub, hK⟩ := exists_isNClique_subset_of_le_cliqueNum
    (S := partD q0 0 ∪ partF q0) (by omega : n ≤ (G.induce (partD q0 0 ∪ partF q0)).cliqueNum)
  let p := inducedPathFourOfFour
    ((qZMod_adj_iff q0 1 2).mpr (by decide)) ((qZMod_adj_iff q0 2 3).mpr (by decide))
    ((qZMod_adj_iff q0 3 4).mpr (by decide))
    (by rw [qZMod_adj_iff]; decide) (by rw [qZMod_adj_iff]; decide) (by rw [qZMod_adj_iff]; decide)
  refine not_isNClique_complete_pathGraph_four hp4k p hK fun k u huK ↦ ?_
  have hadj {j : ZMod 5} (hj : j ≠ 0) : G.Adj (qZMod q0 j) u :=
    (hK_sub huK).elim (fun hD ↦ ((hD.2 j).mpr hj).symm) (fun hF ↦ (hF.2 j).symm)
  fin_cases k
  exacts [hadj (by decide), hadj (by decide), hadj (by decide), hadj (by decide)]

private lemma clm_bb_succ_zero (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (q : cycleGraph 5 ↪g G) : G.IsCompleteBetween (partB q 0) (partB q 1 ∪ partS q 0) := by
  intro u₁ hu₁ u₂ hu₂; by_contra hnadj
  have h12 : G.Adj u₁ (qZMod q 2) := (hu₁.2 2).mpr (by decide)
  have h24 : G.Adj u₂ (qZMod q 4) := by
    rcases hu₂ with ⟨_, hB⟩ | ⟨_, hA⟩ | rfl
    exacts [(hB 4).mpr (by decide), (hA 4).mpr (by decide), (qZMod_adj_iff q 0 4).mpr (by decide)]
  have h14 : ¬ G.Adj u₁ (qZMod q 4) := by rw [hu₁.2]; decide
  have h22 : ¬ G.Adj (qZMod q 2) u₂ := by
    intro h; have h' := h.symm
    rcases hu₂ with ⟨_, hB⟩ | ⟨_, hA⟩ | rfl
    · rw [hB] at h'; revert h'; decide
    · rw [hA] at h'; revert h'; decide
    · rw [qZMod_adj_iff] at h'; revert h'; decide
  exact h2k2 ⟨twoK2GraphEmbedding h12 h24 hnadj h14 h22 (by rw [qZMod_adj_iff]; decide)⟩

/-- **Claim 4 (`\label{clm:bb+1}`)**: `Bᵢ` is complete to `B_{i-1} ∪ B_{i+1} ∪ Sᵢ`. -/
theorem clm_bb_succ (h2k2 : G.IsInducedSubgraphFree twoK2Graph) (q : cycleGraph 5 ↪g G)
    (i : ZMod 5) :
    G.IsCompleteBetween (partB q i) (partB q (i - 1) ∪ partB q (i + 1) ∪ partS q i) := by
  intro u₁ hu₁ u₂ hu₂; rcases hu₂ with (hu₂ | hu₂) | hu₂
  · have h := clm_bb_succ_zero h2k2 (dihedralCycleFiveEmbedding q true i)
    exact h (by simpa using hu₁)
      (Or.inl (by simpa [show -(1 : ZMod 5) + i = i - 1 by ring] using hu₂))
  · have h := clm_bb_succ_zero h2k2 (dihedralCycleFiveEmbedding q false i)
    exact h (by simpa using hu₁) (Or.inl (by simpa [add_comm] using hu₂))
  · have h := clm_bb_succ_zero h2k2 (dihedralCycleFiveEmbedding q false i)
    exact h (by simpa using hu₁) (Or.inr (by simpa using hu₂))

/-- **Claim 5 (`\label{clm:nonneighbourhoodstable}`)**: For `u ∈ A_{i+2} ∪ A_{i-2} ∪ B_{i+2} ∪
B_{i-2} ∪ D ∪ F`, the non-neighborhood `{w ∈ Bᵢ | ¬ G.Adj u w}` of `u` in `Bᵢ` is independent. -/
theorem clm_nonneighbourhoodstable (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (q : cycleGraph 5 ↪g G) (i : ZMod 5) {u : V}
    (hu : u ∈ partA q (i + 2) ∪ partA q (i - 2) ∪ partB q (i + 2) ∪ partB q (i - 2) ∪
      unionD q ∪ partF q) :
    G.IsIndepSet {w ∈ partB q i | ¬ G.Adj u w} := by
  suffices h0 : ∀ q0 : cycleGraph 5 ↪g G, ∀ {u : V},
      u ∈ partA q0 2 ∪ partA q0 3 ∪ partB q0 2 ∪ partB q0 3 ∪ unionD q0 ∪ partF q0 →
      G.IsIndepSet {w ∈ partB q0 0 | ¬ G.Adj u w} by
    have h2 : (2 : ZMod 5) + i = i + 2 := by fin_cases i <;> decide
    have h3 : (3 : ZMod 5) + i = i - 2 := by fin_cases i <;> decide
    simpa [h2, h3] using h0 (dihedralCycleFiveEmbedding q false i) (by simpa [h2, h3] using hu)
  intro q0 u hu
  have hex : G.Adj u (qZMod q0 1) ∨ G.Adj u (qZMod q0 4) := by
    rcases hu with (((((h | h) | h) | h) | h) | h)
    · exact Or.inl ((h.2 1).mpr (by decide))
    · exact Or.inr ((h.2 4).mpr (by decide))
    · exact Or.inr ((h.2 4).mpr (by decide))
    · exact Or.inl ((h.2 1).mpr (by decide))
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
      by_cases hk1 : k = 1
      · exact Or.inr ((hk.2 4).mpr (by subst hk1; decide))
      · exact Or.inl ((hk.2 1).mpr (Ne.symm hk1))
    · exact Or.inl (h.2 1)
  intro w₁ ⟨hw₁B, hw₁u⟩ w₂ ⟨hw₂B, hw₂u⟩ _ hadj
  rcases hex with huv | huv <;> exact h2k2 ⟨twoK2GraphEmbedding huv hadj hw₁u hw₂u
    (by rw [G.adj_comm, hw₁B.2]; decide) (by rw [G.adj_comm, hw₂B.2]; decide)⟩

/-- Extract an `n`-clique finset in `N_{Bᵢ}(u)` when `ω(Bᵢ) ≥ n + 1` and `\overline{N_{Bᵢ}}(u)` is
independent. -/
theorem exists_isNClique_nbr_in_partB
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph) (q : cycleGraph 5 ↪g G) (i : ZMod 5) {n : ℕ}
    (hb : n + 1 ≤ (G.induce (partB q i)).cliqueNum) {u : V}
    (hu : u ∈ partA q (i + 2) ∪ partA q (i - 2) ∪ partB q (i + 2) ∪ partB q (i - 2) ∪
      unionD q ∪ partF q) :
    ∃ K : Finset V, (K : Set V) ⊆ {w ∈ partB q i | G.Adj u w} ∧ G.IsNClique n K := by
  classical
  obtain ⟨K₀, hK₀_sub, hK₀⟩ := exists_isNClique_subset_of_le_cliqueNum (S := partB q i) hb
  have hindep := clm_nonneighbourhoodstable h2k2 q i hu
  have hnon_le : (K₀.filter fun w ↦ ¬ G.Adj u w).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦ by
    by_contra hab; have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
    exact hindep ⟨hK₀_sub ha'.1, ha'.2⟩ ⟨hK₀_sub hb'.1, hb'.2⟩ hab (hK₀.isClique ha'.1 hb'.1 hab)
  have hcov : K₀ ⊆ (K₀.filter fun w ↦ G.Adj u w) ∪ (K₀.filter fun w ↦ ¬ G.Adj u w) :=
    fun w hw ↦ by by_cases h : G.Adj u w <;> simp [hw, h]
  have hsum := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _); rw [hK₀.card_eq] at hsum
  obtain ⟨K, hK_sub, hK_card⟩ := Finset.exists_subset_card_eq
    (s := K₀.filter fun w ↦ G.Adj u w) (by omega : n ≤ _)
  refine ⟨K, fun x hx ↦ ⟨hK₀_sub (Finset.mem_filter.mp (hK_sub hx)).1,
      (Finset.mem_filter.mp (hK_sub hx)).2⟩,
    fun x hx y hy hxy ↦ hK₀.isClique (Finset.mem_filter.mp (hK_sub hx)).1
      (Finset.mem_filter.mp (hK_sub hy)).1 hxy, hK_card⟩

private lemma partB_two_union_partD_three_eq_empty_zero {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G)
    (hb : n + 1 ≤ (G.induce (partB q 0)).cliqueNum) :
    partB q 2 ∪ partD q 3 = ∅ := by
  ext u; simp only [Set.mem_union, Set.mem_empty_iff_false, iff_false, not_or]
  suffices h : u ∈ partB q 2 ∪ partD q 3 → False from
    ⟨fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩
  intro hu
  have hu_mem : u ∈ partA q 2 ∪ partA q 3 ∪ partB q 2 ∪ partB q 3 ∪ unionD q ∪ partF q :=
    hu.elim (fun hB ↦ Or.inl (Or.inl (Or.inl (Or.inr hB))))
      (fun hD ↦ Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨3, hD⟩)))
  obtain ⟨K, hK_sub, hK⟩ := exists_isNClique_nbr_in_partB h2k2 q 0 hb hu_mem
  have h0u : G.Adj (qZMod q 0) u :=
    hu.elim (fun hB ↦ ((hB.2 0).mpr (by decide)).symm) (fun hD ↦ ((hD.2 0).mpr (by decide)).symm)
  have hu2 : G.Adj u (qZMod q 2) :=
    hu.elim (fun hB ↦ (hB.2 2).mpr (by decide)) (fun hD ↦ (hD.2 2).mpr (by decide))
  have hu3 : ¬ G.Adj u (qZMod q 3) :=
    hu.elim (fun hB ↦ by rw [hB.2]; decide) (fun hD ↦ by rw [hD.2]; decide)
  let p := inducedPathFourOfFour h0u hu2 ((qZMod_adj_iff q 2 3).mpr (by decide))
    (by rw [qZMod_adj_iff]; decide) (by rw [qZMod_adj_iff]; decide) hu3
  refine not_isNClique_complete_pathGraph_four hp4k p hK fun k w hwK ↦ ?_
  obtain ⟨hwB, huw⟩ := hK_sub hwK
  fin_cases k
  exacts [((hwB.2 0).mpr (by decide)).symm, huw,
    ((hwB.2 2).mpr (by decide)).symm, ((hwB.2 3).mpr (by decide)).symm]

/-- **Claim 6 (`\label{clm:2b2dempty}`)**: If `ω(Bᵢ) ≥ n + 1`, then
`B_{i+2} ∪ B_{i-2} ∪ D_{i+2} ∪ D_{i-2} = ∅`. -/
theorem clm_2b2dempty {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G) (i : ZMod 5)
    (hb : n + 1 ≤ (G.induce (partB q i)).cliqueNum) :
    partB q (i + 2) ∪ partB q (i - 2) ∪ partD q (i + 2) ∪ partD q (i - 2) = ∅ := by
  have hb_f : n + 1 ≤ (G.induce (partB (dihedralCycleFiveEmbedding q false i) 0)).cliqueNum := by
    rw [partB_dihedralCycleFiveEmbedding]
    change n + 1 ≤ (G.induce (partB q (0 + i))).cliqueNum
    rw [zero_add]; exact hb
  have hb_t : n + 1 ≤ (G.induce (partB (dihedralCycleFiveEmbedding q true i) 0)).cliqueNum := by
    rw [partB_dihedralCycleFiveEmbedding]
    change n + 1 ≤ (G.induce (partB q (-0 + i))).cliqueNum
    rw [neg_zero, zero_add]; exact hb
  have h1 := partB_two_union_partD_three_eq_empty_zero h2k2 hp4k
    (dihedralCycleFiveEmbedding q false i) hb_f
  have h2 := partB_two_union_partD_three_eq_empty_zero h2k2 hp4k
    (dihedralCycleFiveEmbedding q true i) hb_t
  have h2' : (2 : ZMod 5) + i = i + 2 := by fin_cases i <;> decide
  have h3' : (3 : ZMod 5) + i = i - 2 := by fin_cases i <;> decide
  have h2'' : -(2 : ZMod 5) + i = i - 2 := by fin_cases i <;> decide
  have h3'' : -(3 : ZMod 5) + i = i + 2 := by fin_cases i <;> decide
  simp only [partB_dihedralCycleFiveEmbedding, partD_dihedralCycleFiveEmbedding,
    Bool.false_eq_true, ↓reduceIte, h2', h3', h2'', h3''] at h1 h2
  rw [Set.ext_iff] at h1 h2; ext u
  have h1u := h1 u; have h2u := h2 u
  simp only [Set.mem_union, Set.mem_empty_iff_false, iff_false, not_or] at h1u h2u ⊢
  exact ⟨⟨⟨h1u.1, h2u.1⟩, h2u.2⟩, h1u.2⟩

/-- **Claim 7 (`\label{clm:neighbourhoodclique}`)**: For `u ∈ A_{i+1} ∪ A_{i-1}`,
`ω(N_{Bᵢ}(u)) ≤ n - 1` (and `{w ∈ Bᵢ | G.Adj u w} = ∅` when `n = 0`). -/
theorem clm_neighbourhoodclique {n : ℕ}
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G) (i : ZMod 5)
    {u : V} (hu : u ∈ partA q (i + 1) ∪ partA q (i - 1)) :
    (G.induce {w ∈ partB q i | G.Adj u w}).cliqueNum ≤ n - 1 := by
  suffices h0 : ∀ q0 : cycleGraph 5 ↪g G, ∀ {u : V}, u ∈ partA q0 1 →
      (G.induce {w ∈ partB q0 0 | G.Adj u w}).cliqueNum ≤ n - 1 by
    rcases hu with hu1 | hu4
    · have h := h0 (dihedralCycleFiveEmbedding q false i) (by simpa [add_comm] using hu1)
      rwa [show partB (dihedralCycleFiveEmbedding q false i) 0 = partB q i by simp] at h
    · have hidx : -(1 : ZMod 5) + i = i - 1 := by fin_cases i <;> decide
      have h := h0 (dihedralCycleFiveEmbedding q true i) (by simpa [hidx] using hu4)
      rwa [show partB (dihedralCycleFiveEmbedding q true i) 0 = partB q i by simp] at h
  intro q0 u hu1
  let p := inducedPathFourOfFour
    ((hu1.2 0).mpr (by decide)).symm ((hu1.2 2).mpr (by decide))
    ((qZMod_adj_iff q0 2 3).mpr (by decide))
    (by rw [qZMod_adj_iff]; decide) (by rw [qZMod_adj_iff]; decide) (by rw [hu1.2]; decide)
  have hno_k : ∀ K : Finset V, (K : Set V) ⊆ {w ∈ partB q0 0 | G.Adj u w} →
      G.IsNClique n K → False := fun K hK_sub hK ↦
    not_isNClique_complete_pathGraph_four hp4k p hK fun k w hwK ↦ by
      obtain ⟨hwB, huw⟩ := hK_sub hwK
      fin_cases k
      exacts [((hwB.2 0).mpr (by decide)).symm, huw,
        ((hwB.2 2).mpr (by decide)).symm, ((hwB.2 3).mpr (by decide)).symm]
  rcases eq_or_ne n 0 with rfl | hn0
  · suffices h : {w ∈ partB q0 0 | G.Adj u w} = ∅ by rw [h]; simp
    ext w; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hwB huw ↦ hno_k ∅ (by simp) ⟨by simp, rfl⟩
  · by_contra! hgt
    obtain ⟨K, hK_sub, hK⟩ := exists_isNClique_subset_of_le_cliqueNum
      (S := {w ∈ partB q0 0 | G.Adj u w})
      (by omega : n ≤ (G.induce {w ∈ partB q0 0 | G.Adj u w}).cliqueNum)
    exact hno_k K hK_sub hK

end GeneralClaims

/-! ### 3. Case 1 of Theorem 8 (`\label{clm:case1_bd}`–`\label{clm:case1_partsc5free}`) -/

section CaseOne

variable {V : Type*} {G : SimpleGraph V}

/-- Any `(P₄ ∨ Kₙ)`-free graph containing an induced `C₅` has `1 ≤ n`. -/
theorem one_le_of_p4JoinClique_free_of_cycleFive {n : ℕ}
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G) : 1 ≤ n := by
  by_contra! hlt; have hn0 : n = 0 := by omega
  subst hn0; exact not_isCograph_cycleGraph_five
    (q.isCograph ⟨fun p ↦ hp4k ⟨p.comp p4JoinCliqueZeroIso.toEmbedding⟩⟩)

/-- In Case 1 (`ω(B₀), ω(B₁) ≥ n + 1` with no comparable vertices), `B₂ = B₃ = B₄ = ∅`,
`D₂ = D₃ = D₄ = ∅`, and `Z = ∅`. -/
theorem case1_empty_sets {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n))
    (hno_comp : ∀ x y : V, x ≠ y → ¬ G.AreComparable x y)
    (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum)
    (hb1 : n + 1 ≤ (G.induce (partB q 1)).cliqueNum) :
    partB q 2 = ∅ ∧ partB q 3 = ∅ ∧ partB q 4 = ∅ ∧
      partD q 2 = ∅ ∧ partD q 3 = ∅ ∧ partD q 4 = ∅ ∧ partZ q = ∅ := by
  have h0 := clm_2b2dempty h2k2 hp4k q 0 hb0
  have h1 := clm_2b2dempty h2k2 hp4k q 1 hb1
  have hb2 : partB q 2 = ∅ :=
    Set.eq_empty_of_subset_empty fun _ hx ↦ h0.subset (Or.inl (Or.inl (Or.inl hx)))
  have hb3 : partB q 3 = ∅ :=
    Set.eq_empty_of_subset_empty fun _ hx ↦ h0.subset (Or.inl (Or.inl (Or.inr hx)))
  have hb4 : partB q 4 = ∅ :=
    Set.eq_empty_of_subset_empty fun _ hx ↦ h1.subset (Or.inl (Or.inl (Or.inr hx)))
  have hd2 : partD q 2 = ∅ :=
    Set.eq_empty_of_subset_empty fun _ hx ↦ h0.subset (Or.inl (Or.inr hx))
  have hd3 : partD q 3 = ∅ := Set.eq_empty_of_subset_empty (Set.subset_union_right.trans h0.subset)
  have hd4 : partD q 4 = ∅ := Set.eq_empty_of_subset_empty (Set.subset_union_right.trans h1.subset)
  refine ⟨hb2, hb3, hb4, hd2, hd3, hd4, ?_⟩
  ext z; simp only [Set.mem_empty_iff_false, iff_false]; intro hz
  refine hno_comp z (qZMod q 3) (fun h ↦ hz.1 (h ▸ qZMod_mem_qRange q 3)) (Or.inl fun w hw ↦ ?_)
  have hw_univ : w ∈ (Set.univ : Set V) := trivial
  rw [clm_whole h2k2 q] at hw_univ
  rcases hw_univ with ((((hwQ | hwA) | hwB) | hwD) | hwF) | hwZ
  · obtain ⟨j, rfl⟩ := hwQ; exact absurd hw (hz.2 j)
  · obtain ⟨j, hjA⟩ := Set.mem_iUnion.mp hwA
    exact absurd hw (isAntiCompleteBetween_partZ_partS h2k2 q j hz (Or.inl hjA))
  · obtain ⟨j, hjB⟩ := Set.mem_iUnion.mp hwB
    rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
    · exact ((hjB.2 3).mpr (by decide)).symm
    · exact ((hjB.2 3).mpr (by decide)).symm
    · rw [hb2] at hjB; exact hjB.elim
    · rw [hb3] at hjB; exact hjB.elim
    · rw [hb4] at hjB; exact hjB.elim
  · obtain ⟨j, hjD⟩ := Set.mem_iUnion.mp hwD
    rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
    · exact ((hjD.2 3).mpr (by decide)).symm
    · exact ((hjD.2 3).mpr (by decide)).symm
    · rw [hd2] at hjD; exact hjD.elim
    · rw [hd3] at hjD; exact hjD.elim
    · rw [hd4] at hjD; exact hjD.elim
  · exact (hwF.2 3).symm
  · exact absurd hw (isIndepSet_partZ h2k2 q hz hwZ (G.ne_of_adj hw))

private lemma clm_case1_bd_one {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum) :
    G.IsCompleteBetween (partD q 1 ∪ partF q) (partB q 1) := by
  intro u₁ hu₁ u₂ hu₂
  by_contra hnadj
  have hu₁_mem : u₁ ∈ partA q 2 ∪ partA q 3 ∪ partB q 2 ∪ partB q 3 ∪ unionD q ∪ partF q :=
    hu₁.elim (fun hD ↦ Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨1, hD⟩))) Or.inr
  obtain ⟨K, hK_sub, hK⟩ := exists_isNClique_nbr_in_partB h2k2 q 0 hb0 hu₁_mem
  have h0u₁ : G.Adj (qZMod q 0) u₁ :=
    hu₁.elim (fun hD ↦ ((hD.2 0).mpr (by decide)).symm) (fun hF ↦ (hF.2 0).symm)
  have hu₁3 : G.Adj u₁ (qZMod q 3) :=
    hu₁.elim (fun hD ↦ (hD.2 3).mpr (by decide)) (fun hF ↦ hF.2 3)
  let p := inducedPathFourOfFour h0u₁ hu₁3 (((hu₂.2 3).mpr (by decide)).symm)
    (by rw [qZMod_adj_iff]; decide)
    (fun h ↦ by have h' := h.symm; rw [hu₂.2] at h'; revert h'; decide)
    hnadj
  refine not_isNClique_complete_pathGraph_four hp4k p hK fun k w hwK ↦ ?_
  obtain ⟨hwB, hu₁w⟩ := hK_sub hwK
  fin_cases k
  · exact ((hwB.2 0).mpr (by decide)).symm
  · exact hu₁w
  · exact ((hwB.2 3).mpr (by decide)).symm
  · exact (clm_bb_succ h2k2 q 0 hwB (Or.inl (Or.inr hu₂))).symm

private abbrev flipOne (q : cycleGraph 5 ↪g G) : cycleGraph 5 ↪g G :=
  dihedralCycleFiveEmbedding q true 1

private lemma flipOne_partB0 (q : cycleGraph 5 ↪g G) : partB (flipOne q) 0 = partB q 1 := by simp
private lemma flipOne_partB1 (q : cycleGraph 5 ↪g G) : partB (flipOne q) 1 = partB q 0 := by
  simp [show -(1 : ZMod 5) + 1 = 0 by decide]
private lemma flipOne_partD0 (q : cycleGraph 5 ↪g G) : partD (flipOne q) 0 = partD q 1 := by simp
private lemma flipOne_partD1 (q : cycleGraph 5 ↪g G) : partD (flipOne q) 1 = partD q 0 := by
  simp [show -(1 : ZMod 5) + 1 = 0 by decide]
private lemma flipOne_partF (q : cycleGraph 5 ↪g G) : partF (flipOne q) = partF q := by simp
private lemma flipOne_partS1 (q : cycleGraph 5 ↪g G) : partS (flipOne q) 1 = partS q 0 := by
  simp [show -(1 : ZMod 5) + 1 = 0 by decide]
private lemma flipOne_partS4 (q : cycleGraph 5 ↪g G) : partS (flipOne q) 4 = partS q 2 := by
  simp [show -(4 : ZMod 5) + 1 = 2 by decide]

/-- **Claim 8 (`\label{clm:case1_bd}`)**: In Case 1, `D₂ ∪ F` (`partD q 1 ∪ partF q`) is complete
to `B₂` (`partB q 1`), and `D₁ ∪ F` (`partD q 0 ∪ partF q`) is complete to `B₁` (`partB q 0`). -/
theorem clm_case1_bd {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum)
    (hb1 : n + 1 ≤ (G.induce (partB q 1)).cliqueNum) :
    G.IsCompleteBetween (partD q 1 ∪ partF q) (partB q 1) ∧
      G.IsCompleteBetween (partD q 0 ∪ partF q) (partB q 0) := by
  refine ⟨clm_case1_bd_one h2k2 hp4k q hb0, ?_⟩
  have h := clm_case1_bd_one h2k2 hp4k (flipOne q) (by rwa [flipOne_partB0])
  rwa [flipOne_partD1, flipOne_partF, flipOne_partB1] at h

/-- **Claim 9 (`\label{clm:case1_dd}`)**: In Case 1, `D₁, D₂, F` (`partD q 0`, `partD q 1`,
`partF q`) are pairwise complete. -/
theorem clm_case1_dd [Finite V] {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum)
    (hb1 : n + 1 ≤ (G.induce (partB q 1)).cliqueNum) :
    G.IsCompleteBetween (partD q 0) (partD q 1) ∧
      G.IsCompleteBetween (partD q 0) (partF q) ∧
      G.IsCompleteBetween (partD q 1) (partF q) := by
  have hn1 : 1 ≤ n := one_le_of_p4JoinClique_free_of_cycleFive hp4k q
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · have empty_df {i : ZMod 5} : partD q i ∪ partF q = ∅ := by
      have hle := clm_dfomega le_rfl hp4k q i
      ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
      have hcl : (G.induce (partD q i ∪ partF q)).IsClique
          (({⟨x, hx⟩} : Finset (partD q i ∪ partF q : Set V)) : Set _) := by simp
      have h1 := hcl.card_le_cliqueNum; simp at h1; omega
    have hd0 : partD q 0 = ∅ :=
      Set.eq_empty_of_subset_empty (Set.subset_union_left.trans empty_df.subset)
    have hd1 : partD q 1 = ∅ :=
      Set.eq_empty_of_subset_empty (Set.subset_union_left.trans empty_df.subset)
    have hf : partF q = ∅ := Set.eq_empty_of_subset_empty
      (Set.subset_union_right.trans (empty_df (i := 0)).subset)
    simp only [hd0, hd1, hf]; exact ⟨by rintro _ ⟨⟩, by rintro _ ⟨⟩, by rintro _ ⟨⟩⟩
  · obtain ⟨hbd1, hbd0⟩ := clm_case1_bd h2k2 hp4k q hb0 hb1
    have step (q0 : cycleGraph 5 ↪g G)
        (hb0' : n + 1 ≤ (G.induce (partB q0 0)).cliqueNum)
        (hb1' : n + 1 ≤ (G.induce (partB q0 1)).cliqueNum)
        (hbd0' : G.IsCompleteBetween (partD q0 0 ∪ partF q0) (partB q0 0)) :
        G.IsCompleteBetween (partD q0 0) (partD q0 1 ∪ partF q0) := by
      classical
      intro u₁ hu₁ u₂ hu₂
      by_contra hnadj
      obtain ⟨K₁, hK₁_sub, hK₁⟩ := exists_isNClique_subset_of_le_cliqueNum hb1'
      have hu₁_mem :
          u₁ ∈ partA q0 3 ∪ partA q0 4 ∪ partB q0 3 ∪ partB q0 4 ∪ unionD q0 ∪ partF q0 :=
        Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨0, hu₁⟩))
      have hu₂_mem :
          u₂ ∈ partA q0 3 ∪ partA q0 4 ∪ partB q0 3 ∪ partB q0 4 ∪ unionD q0 ∪ partF q0 :=
        hu₂.elim (fun hD ↦ Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨1, hD⟩))) Or.inr
      have hnon1 : (K₁.filter fun w ↦ ¬ G.Adj u₁ w).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb ↦ by
        by_contra hab
        have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
        exact clm_nonneighbourhoodstable h2k2 q0 1 hu₁_mem
          ⟨hK₁_sub ha'.1, ha'.2⟩ ⟨hK₁_sub hb'.1, hb'.2⟩ hab (hK₁.isClique ha'.1 hb'.1 hab)
      have hnon2 : (K₁.filter fun w ↦ ¬ G.Adj u₂ w).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb ↦ by
        by_contra hab
        have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
        exact clm_nonneighbourhoodstable h2k2 q0 1 hu₂_mem
          ⟨hK₁_sub ha'.1, ha'.2⟩ ⟨hK₁_sub hb'.1, hb'.2⟩ hab (hK₁.isClique ha'.1 hb'.1 hab)
      let both := K₁.filter fun w ↦ G.Adj u₁ w ∧ G.Adj u₂ w
      have hsub : K₁ ⊆ both ∪ (K₁.filter fun w ↦ ¬ G.Adj u₁ w) ∪
          (K₁.filter fun w ↦ ¬ G.Adj u₂ w) := fun w hw ↦ by
        by_cases h1 : G.Adj u₁ w <;> by_cases h2 : G.Adj u₂ w <;> simp [both, hw, h1, h2]
      have hcard_le := (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) le_rfl))
      rw [hK₁.card_eq] at hcard_le
      obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp (by omega : 0 < both.card)
      obtain ⟨hu₃K, hu₁u₃, hu₂u₃⟩ := Finset.mem_filter.mp hu₃
      have hu₃B : u₃ ∈ partB q0 1 := hK₁_sub hu₃K
      have hu₂_mem0 :
          u₂ ∈ partA q0 2 ∪ partA q0 3 ∪ partB q0 2 ∪ partB q0 3 ∪ unionD q0 ∪ partF q0 :=
        hu₂.elim (fun hD ↦ Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨1, hD⟩))) Or.inr
      obtain ⟨K, hK_sub, hK⟩ := exists_isNClique_nbr_in_partB h2k2 q0 0 hb0' hu₂_mem0
      have h0u₂ : G.Adj (qZMod q0 0) u₂ :=
        hu₂.elim (fun hD ↦ ((hD.2 0).mpr (by decide)).symm) (fun hF ↦ (hF.2 0).symm)
      let p := inducedPathFourOfFour h0u₂ hu₂u₃ hu₁u₃.symm
        (fun h ↦ by have h' := h.symm; rw [hu₃B.2] at h'; revert h'; decide)
        (fun h ↦ by have h' := h.symm; rw [hu₁.2] at h'; revert h'; decide)
        (fun h ↦ hnadj h.symm)
      refine not_isNClique_complete_pathGraph_four hp4k p hK fun k w hwK ↦ ?_
      obtain ⟨hwB, hu₂w⟩ := hK_sub hwK
      fin_cases k
      exacts [((hwB.2 0).mpr (by decide)).symm, hu₂w,
        (clm_bb_succ h2k2 q0 0 hwB (Or.inl (Or.inr hu₃B))).symm, hbd0' (Or.inl hu₁) hwB]
    have h0_1F := step q hb0 hb1 hbd0
    have h1_0F := step (flipOne q) (by rwa [flipOne_partB0]) (by rwa [flipOne_partB1])
      (by rwa [flipOne_partD0, flipOne_partF, flipOne_partB0])
    rw [flipOne_partD0, flipOne_partD1, flipOne_partF] at h1_0F
    exact ⟨fun _ hu _ hv ↦ h0_1F hu (Or.inl hv),
      fun _ hu _ hv ↦ h0_1F hu (Or.inr hv), fun _ hu _ hv ↦ h1_0F hu (Or.inr hv)⟩

/-- Filtering a clique by a predicate `P` targeting `S` bounds
`(K.filter P).card ≤ (G.induce S).cliqueNum`. -/
theorem card_filter_le_cliqueNum_induce [Finite V] {K : Finset V} {S : Set V}
    (hK : G.IsClique (K : Set V)) (P : V → Prop) [DecidablePred P]
    (hPS : ∀ x ∈ K, P x → x ∈ S) :
    (K.filter P).card ≤ (G.induce S).cliqueNum := by
  let emb : {x // x ∈ K.filter P} ↪ S :=
    ⟨fun x ↦ ⟨x.1, hPS x.1 (Finset.mem_filter.mp x.2).1 (Finset.mem_filter.mp x.2).2⟩,
     fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hcl : (G.induce S).IsClique (((K.filter P).attach.map emb : Finset S) : Set S) := by
    rintro _ ha _ hb hab; obtain ⟨xa, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨xb, _, rfl⟩ := Finset.mem_map.mp hb
    exact hK (Finset.mem_filter.mp xa.2).1 (Finset.mem_filter.mp xb.2).1
      fun h ↦ hab (Subtype.ext h)
  simpa using hcl.card_le_cliqueNum

/-- Induced clique number is monotone with respect to subset inclusion. -/
theorem cliqueNum_induce_mono [Finite V] {S T : Set V} (hST : S ⊆ T) :
    (G.induce S).cliqueNum ≤ (G.induce T).cliqueNum := by
  classical
  obtain ⟨K, hK_sub, hK⟩ := exists_isNClique_subset_of_le_cliqueNum
    (le_rfl : (G.induce S).cliqueNum ≤ _)
  have hle := card_filter_le_cliqueNum_induce hK.isClique (fun x ↦ x ∈ T)
    (fun x hx _ ↦ hST (hK_sub hx))
  rwa [Finset.filter_true_of_mem fun x hx ↦ hST (hK_sub hx), hK.card_eq] at hle

private lemma card_filter_partS_le_one (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (q : cycleGraph 5 ↪g G) (i : ZMod 5) {K : Finset V} (hK : G.IsClique (K : Set V))
    [DecidablePred fun x ↦ x ∈ partS q i] :
    (K.filter fun x ↦ x ∈ partS q i).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  by_contra hab
  exact isIndepSet_partS h2k2 q i (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
    (hK (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab)

private lemma clm_case1_bdssomega_one [Finite V] {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum) :
    (G.induce (partB q 0 ∪ partD q 1 ∪ partS q 1 ∪ partS q 4)).cliqueNum =
      (G.induce (partB q 0 ∪ partD q 1)).cliqueNum := by
  classical
  let M := partB q 0 ∪ partD q 1
  refine le_antisymm ?_ (cliqueNum_induce_mono (fun _ hx ↦ Or.inl (Or.inl hx)))
  by_contra! hgt
  change (G.induce (partB q 0 ∪ partD q 1)).cliqueNum <
    (G.induce (partB q 0 ∪ partD q 1 ∪ partS q 1 ∪ partS q 4)).cliqueNum at hgt
  obtain ⟨K, hK_sub, hK⟩ := exists_isNClique_subset_of_le_cliqueNum (Nat.succ_le_of_lt hgt)
  let KM := K.filter fun x ↦ x ∈ M
  have hS1_le := card_filter_partS_le_one h2k2 q 1 hK.isClique
  have hS4_le := card_filter_partS_le_one h2k2 q 4 hK.isClique
  have hcov : K ⊆ KM ∪ (K.filter fun x ↦ x ∈ partS q 1) ∪ (K.filter fun x ↦ x ∈ partS q 4) :=
    fun x hx ↦ by rcases hK_sub hx with ((h | h) | h) | h <;> simp [KM, M, hx, h]
  have hcard_le := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) le_rfl))
  rw [hK.card_eq] at hcard_le
  have hn_le_M : n + 1 ≤ (G.induce M).cliqueNum :=
    hb0.trans (cliqueNum_induce_mono Set.subset_union_left)
  dsimp only [M] at hcard_le hn_le_M
  obtain ⟨L, hL_sub, hL⟩ := Finset.exists_subset_card_eq (s := KM) (by omega : n ≤ KM.card)
  have hL_cl : G.IsNClique n L := ⟨fun x hx y hy hxy ↦
    hK.isClique (Finset.mem_filter.mp (hL_sub hx)).1 (Finset.mem_filter.mp (hL_sub hy)).1 hxy, hL⟩
  have hnot_sub : ¬ (K : Set V) ⊆ M := fun hsub ↦ by
    have hle := card_filter_le_cliqueNum_induce hK.isClique (fun x ↦ x ∈ M) (fun _ _ h ↦ h)
    rw [Finset.filter_true_of_mem fun x hx ↦ hsub hx, hK.card_eq] at hle
    dsimp only [M] at hle
    omega
  obtain ⟨u, huK, huM⟩ := Set.not_subset.mp hnot_sub
  have huL : ∀ w ∈ L, G.Adj u w := fun w hwL ↦ hK.isClique huK
    (Finset.mem_filter.mp (hL_sub hwL)).1 fun h ↦ huM (h ▸ (Finset.mem_filter.mp (hL_sub hwL)).2)
  have hLq (j : ZMod 5) (hj : j = 0 ∨ j = 2 ∨ j = 3) : ∀ w ∈ L, G.Adj w (qZMod q j) :=
    fun w hwL ↦ by
    rcases (Finset.mem_filter.mp (hL_sub hwL)).2 with hwB | hwD
    · rw [hwB.2]; rcases hj with rfl | rfl | rfl <;> decide
    · rw [hwD.2]; rcases hj with rfl | rfl | rfl <;> decide
  rcases hK_sub huK with ((huM' | huS1) | huS4)
  · exact absurd huM' huM
  · have h0u : G.Adj (qZMod q 0) u := huS1.elim (fun hA ↦ ((hA.2 0).mpr (by decide)).symm)
      (fun h ↦ h ▸ (qZMod_adj_iff q 0 1).mpr (by decide))
    have hu2 : G.Adj u (qZMod q 2) := huS1.elim (fun hA ↦ (hA.2 2).mpr (by decide))
      (fun h ↦ h ▸ (qZMod_adj_iff q 1 2).mpr (by decide))
    have hu3 : ¬ G.Adj u (qZMod q 3) := huS1.elim (fun hA ↦ by rw [hA.2]; decide)
      (fun h ↦ by subst h; rw [qZMod_adj_iff]; decide)
    let p := inducedPathFourOfFour h0u hu2 ((qZMod_adj_iff q 2 3).mpr (by decide))
      (by rw [qZMod_adj_iff]; decide) (by rw [qZMod_adj_iff]; decide) hu3
    refine not_isNClique_complete_pathGraph_four hp4k p hL_cl fun k w hwL ↦ ?_
    fin_cases k <;> dsimp [p, inducedPathFourOfFour]
    exacts [(hLq 0 (Or.inl rfl) w hwL).symm, huL w hwL,
      (hLq 2 (Or.inr (Or.inl rfl)) w hwL).symm, (hLq 3 (Or.inr (Or.inr rfl)) w hwL).symm]
  · have h0u : G.Adj (qZMod q 0) u := huS4.elim (fun hA ↦ ((hA.2 0).mpr (by decide)).symm)
      (fun h ↦ h ▸ (qZMod_adj_iff q 0 4).mpr (by decide))
    have hu3 : G.Adj u (qZMod q 3) := huS4.elim (fun hA ↦ (hA.2 3).mpr (by decide))
      (fun h ↦ h ▸ (qZMod_adj_iff q 4 3).mpr (by decide))
    have hu2 : ¬ G.Adj u (qZMod q 2) := huS4.elim (fun hA ↦ by rw [hA.2]; decide)
      (fun h ↦ by subst h; rw [qZMod_adj_iff]; decide)
    let p := inducedPathFourOfFour h0u hu3 ((qZMod_adj_iff q 3 2).mpr (by decide))
      (by rw [qZMod_adj_iff]; decide) (by rw [qZMod_adj_iff]; decide) hu2
    refine not_isNClique_complete_pathGraph_four hp4k p hL_cl fun k w hwL ↦ ?_
    fin_cases k <;> dsimp [p, inducedPathFourOfFour]
    exacts [(hLq 0 (Or.inl rfl) w hwL).symm, huL w hwL,
      (hLq 3 (Or.inr (Or.inr rfl)) w hwL).symm, (hLq 2 (Or.inr (Or.inl rfl)) w hwL).symm]

/-- **Claim 10 (`\label{clm:case1_bdssomega}`)**: In Case 1,
`ω(B₁ ∪ D₂ ∪ S₂ ∪ S₅) = ω(B₁ ∪ D₂)` and `ω(B₂ ∪ D₁ ∪ S₁ ∪ S₃) = ω(B₂ ∪ D₁)`. -/
theorem clm_case1_bdssomega [Finite V] {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum)
    (hb1 : n + 1 ≤ (G.induce (partB q 1)).cliqueNum) :
    (G.induce (partB q 0 ∪ partD q 1 ∪ partS q 1 ∪ partS q 4)).cliqueNum =
        (G.induce (partB q 0 ∪ partD q 1)).cliqueNum ∧
      (G.induce (partB q 1 ∪ partD q 0 ∪ partS q 0 ∪ partS q 2)).cliqueNum =
        (G.induce (partB q 1 ∪ partD q 0)).cliqueNum := by
  refine ⟨clm_case1_bdssomega_one h2k2 hp4k q hb0, ?_⟩
  have h := clm_case1_bdssomega_one h2k2 hp4k (flipOne q) (by rwa [flipOne_partB0])
  rwa [flipOne_partB0, flipOne_partD1, flipOne_partS1, flipOne_partS4] at h

/-- Subadditivity of induced clique number under set union. -/
theorem cliqueNum_induce_union_le [Finite V] (S T : Set V) :
    (G.induce (S ∪ T)).cliqueNum ≤ (G.induce S).cliqueNum + (G.induce T).cliqueNum := by
  classical
  obtain ⟨K, hK_sub, hK⟩ := exists_isNClique_subset_of_le_cliqueNum
    (le_rfl : (G.induce (S ∪ T)).cliqueNum ≤ _)
  have hS := card_filter_le_cliqueNum_induce hK.isClique (fun x ↦ x ∈ S) (fun _ _ h ↦ h)
  have hT := card_filter_le_cliqueNum_induce hK.isClique (fun x ↦ x ∈ T) (fun _ _ h ↦ h)
  have hcov : K ⊆ (K.filter fun x ↦ x ∈ S) ∪ (K.filter fun x ↦ x ∈ T) := fun x hx ↦ by
    rcases show x ∈ S ∨ x ∈ T from hK_sub hx with hxS | hxT <;> simp [*]
  have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  rw [hK.card_eq] at hle; omega

/-- Additivity lower bound on induced clique number for disjoint complete vertex sets. -/
theorem cliqueNum_induce_union_of_complete [Finite V] {S T : Set V}
    (hdisj : Disjoint S T) (hcomp : G.IsCompleteBetween S T) :
    (G.induce S).cliqueNum + (G.induce T).cliqueNum ≤ (G.induce (S ∪ T)).cliqueNum := by
  classical
  obtain ⟨KS, hKS_sub, hKS⟩ :=
    exists_isNClique_subset_of_le_cliqueNum (le_rfl : (G.induce S).cliqueNum ≤ _)
  obtain ⟨KT, hKT_sub, hKT⟩ :=
    exists_isNClique_subset_of_le_cliqueNum (le_rfl : (G.induce T).cliqueNum ≤ _)
  have hdisjF : Disjoint KS KT := Finset.disjoint_left.mpr fun x hxS hxT ↦
    Set.disjoint_left.mp hdisj (hKS_sub hxS) (hKT_sub hxT)
  let emb : {x // x ∈ KS ∪ KT} ↪ (S ∪ T : Set V) :=
    ⟨fun x ↦ ⟨x.1, (Finset.mem_union.mp x.2).elim (fun h ↦ Or.inl (hKS_sub h))
      (fun h ↦ Or.inr (hKT_sub h))⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hcl : (G.induce (S ∪ T)).IsClique (((KS ∪ KT).attach.map emb : Finset (S ∪ T : Set V)) :
      Set (S ∪ T : Set V)) := by
    rintro _ ha _ hb hab; obtain ⟨xa, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨xb, _, rfl⟩ := Finset.mem_map.mp hb
    have hne : xa.1 ≠ xb.1 := fun h ↦ hab (Subtype.ext h)
    rcases Finset.mem_union.mp xa.2 with haS | haT <;>
      rcases Finset.mem_union.mp xb.2 with hbS | hbT
    exacts [hKS.isClique haS hbS hne, hcomp (hKS_sub haS) (hKT_sub hbT),
      (hcomp (hKS_sub hbS) (hKT_sub haT)).symm, hKT.isClique haT hbT hne]
  have hle := hcl.card_le_cliqueNum
  simp only [Finset.card_map, Finset.card_attach, Finset.card_union_of_disjoint hdisjF,
    hKS.card_eq, hKT.card_eq] at hle
  exact hle

private lemma case1_compl_partS_three_subset {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph) (hp4k : G.IsInducedSubgraphFree (p4JoinClique n))
    (hno_comp : ∀ x y : V, x ≠ y → ¬ G.AreComparable x y) (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum)
    (hb1 : n + 1 ≤ (G.induce (partB q 1)).cliqueNum) :
    (partS q 3)ᶜ ⊆ (partB q 0 ∪ partD q 1 ∪ partS q 1 ∪ partS q 4) ∪
      (partB q 1 ∪ partD q 0 ∪ partS q 0 ∪ partS q 2) ∪ partF q := by
  obtain ⟨hb2, hb3, hb4, hd2, hd3, hd4, hz⟩ := case1_empty_sets h2k2 hp4k hno_comp q hb0 hb1
  intro x hx3; have hx_univ : x ∈ (Set.univ : Set V) := trivial; rw [clm_whole h2k2 q] at hx_univ
  simp only [Set.mem_union, unionA, unionB, unionD, Set.mem_iUnion, partS,
    Set.mem_singleton_iff] at hx_univ hx3 ⊢
  rcases hx_univ with ((((⟨j, rfl⟩ | ⟨j, hjA⟩) | ⟨j, hjB⟩) | ⟨j, hjD⟩) | hxF) | hxZ
  · rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl <;> simp at hx3 ⊢
  · rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl <;> simp [hjA] at hx3 ⊢
  · rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl <;>
      simp [hjB, hb2, hb3, hb4] at hjB ⊢
  · rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl <;>
      simp [hjD, hd2, hd3, hd4] at hjD ⊢
  · simp [hxF]
  · rw [hz] at hxZ; exact hxZ.elim

/-- **Claim 11 (`\label{clm:case1_homega}`)**: In Case 1,
`ω(G - S₄) = ω(B₁ ∪ D₂) + ω(B₂ ∪ D₁) + ω(F) = ω(G) - 1`. -/
theorem clm_case1_homega [Finite V] {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph) (hp4k : G.IsInducedSubgraphFree (p4JoinClique n))
    (hno_comp : ∀ x y : V, x ≠ y → ¬ G.AreComparable x y) (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum)
    (hb1 : n + 1 ≤ (G.induce (partB q 1)).cliqueNum) :
    (G.induce (partS q 3)ᶜ).cliqueNum = (G.induce (partB q 0 ∪ partD q 1)).cliqueNum +
        (G.induce (partB q 1 ∪ partD q 0)).cliqueNum + (G.induce (partF q)).cliqueNum ∧
      (G.induce (partS q 3)ᶜ).cliqueNum = G.cliqueNum - 1 := by
  classical
  obtain ⟨hbd1, hbd0⟩ := clm_case1_bd h2k2 hp4k q hb0 hb1
  obtain ⟨hdd01, hdd0F, hdd1F⟩ := clm_case1_dd h2k2 hp4k q hb0 hb1
  obtain ⟨homega1, homega2⟩ := clm_case1_bdssomega h2k2 hp4k q hb0 hb1
  let M₁ := partB q 0 ∪ partD q 1; let M₂ := partB q 1 ∪ partD q 0
  let T₁ := M₁ ∪ partS q 1 ∪ partS q 4; let T₂ := M₂ ∪ partS q 0 ∪ partS q 2
  have hcomp_12 : G.IsCompleteBetween M₁ M₂ := by
    rintro x (hxB0 | hxD1) y (hyB1 | hyD0)
    exacts [clm_bb_succ h2k2 q 0 hxB0 (Or.inl (Or.inr hyB1)),
      (hbd0 (Or.inl hyD0) hxB0).symm, hbd1 (Or.inl hxD1) hyB1, (hdd01 hyD0 hxD1).symm]
  have hcomp_1F : G.IsCompleteBetween M₁ (partF q) := by
    rintro x (hxB0 | hxD1) y hyF; exacts [(hbd0 (Or.inr hyF) hxB0).symm, hdd1F hxD1 hyF]
  have hcomp_2F : G.IsCompleteBetween M₂ (partF q) := by
    rintro x (hxB1 | hxD0) y hyF; exacts [(hbd1 (Or.inr hyF) hxB1).symm, hdd0F hxD0 hyF]
  have hdisj_12 : Disjoint M₁ M₂ := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rcases hx1 with hxB0 | hxD1 <;> rcases hx2 with hxB1 | hxD0
    · have h0 := (hxB0.2 0).mpr (by decide); have h1 := (hxB1.2 0).mp h0; revert h1; decide
    · exact absurd rfl ((hxD0.2 0).mp ((hxB0.2 0).mpr (by decide)))
    · exact absurd rfl ((hxD1.2 1).mp ((hxB1.2 1).mpr (by decide)))
    · exact absurd rfl ((hxD0.2 0).mp ((hxD1.2 0).mpr (by decide)))
  have hdisj_12F : Disjoint (M₁ ∪ M₂) (partF q) := Set.disjoint_left.mpr fun x hx12 hxF ↦ by
    rcases hx12 with (hxB0 | hxD1) | (hxB1 | hxD0)
    · have h0 := (hxB0.2 1).mp (hxF.2 1); revert h0; decide
    · exact absurd rfl ((hxD1.2 1).mp (hxF.2 1))
    · have h0 := (hxB1.2 0).mp (hxF.2 0); revert h0; decide
    · exact absurd rfl ((hxD0.2 0).mp (hxF.2 0))
  have hsub_compl : M₁ ∪ M₂ ∪ partF q ⊆ (partS q 3)ᶜ := by
    rintro x (((hxB0 | hxD1) | (hxB1 | hxD0)) | hxF) (⟨_, hxA3⟩ | rfl)
    · have h0 := (hxA3 0).mp ((hxB0.2 0).mpr (by decide)); revert h0; decide
    · exact hxB0.1 (qZMod_mem_qRange q 3)
    · have h0 := (hxA3 0).mp ((hxD1.2 0).mpr (by decide)); revert h0; decide
    · exact hxD1.1 (qZMod_mem_qRange q 3)
    · have h0 := (hxA3 1).mp ((hxB1.2 1).mpr (by decide)); revert h0; decide
    · exact hxB1.1 (qZMod_mem_qRange q 3)
    · have h0 := (hxA3 1).mp ((hxD0.2 1).mpr (by decide)); revert h0; decide
    · exact hxD0.1 (qZMod_mem_qRange q 3)
    · have h0 := (hxA3 0).mp (hxF.2 0); revert h0; decide
    · exact hxF.1 (qZMod_mem_qRange q 3)
  have hlower := ((add_le_add_left (cliqueNum_induce_union_of_complete hdisj_12 hcomp_12) _).trans
      (cliqueNum_induce_union_of_complete hdisj_12F fun _ hx12 _ hyF ↦
        hx12.elim (fun hx1 ↦ hcomp_1F hx1 hyF) (fun hx2 ↦ hcomp_2F hx2 hyF))).trans
    (cliqueNum_induce_mono hsub_compl)
  have hupper : (G.induce (partS q 3)ᶜ).cliqueNum ≤
      (G.induce M₁).cliqueNum + (G.induce M₂).cliqueNum + (G.induce (partF q)).cliqueNum := by
    calc (G.induce (partS q 3)ᶜ).cliqueNum
        ≤ (G.induce (T₁ ∪ T₂ ∪ partF q)).cliqueNum :=
          cliqueNum_induce_mono (case1_compl_partS_three_subset h2k2 hp4k hno_comp q hb0 hb1)
      _ ≤ (G.induce T₁).cliqueNum + (G.induce T₂).cliqueNum + (G.induce (partF q)).cliqueNum :=
          (cliqueNum_induce_union_le (T₁ ∪ T₂) (partF q)).trans
            (add_le_add_left (cliqueNum_induce_union_le T₁ T₂) _)
      _ = _ := by rw [homega1, homega2]
  refine ⟨le_antisymm hupper hlower, ?_⟩
  have hG_le : G.cliqueNum ≤ (G.induce (partS q 3)ᶜ).cliqueNum + 1 := by
    obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
    have hS3 := card_filter_partS_le_one h2k2 q 3 hK.isClique
    have hKc :=
      card_filter_le_cliqueNum_induce hK.isClique (fun x ↦ x ∈ (partS q 3)ᶜ) (fun _ _ h ↦ h)
    have hcov : K ⊆ (K.filter fun x ↦ x ∈ (partS q 3)ᶜ) ∪ (K.filter fun x ↦ x ∈ partS q 3) :=
      fun x hx ↦ by by_cases h : x ∈ partS q 3 <;> simp [hx, h]
    have hsum := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    rw [hK.card_eq] at hsum; omega
  have h_eq_sum := le_antisymm hupper hlower
  obtain ⟨L, hL_sub, hL⟩ := exists_isNClique_subset_of_le_cliqueNum
    (G := G) (S := M₁ ∪ M₂ ∪ partF q) (le_rfl : (G.induce (M₁ ∪ M₂ ∪ partF q)).cliqueNum ≤ _)
  have hq3_not : qZMod q 3 ∉ L := fun h ↦ by have hm := hsub_compl (hL_sub h); simp [partS] at hm
  have hq3_adj : ∀ w ∈ L, G.Adj (qZMod q 3) w := fun w hwL ↦ by
    rcases hL_sub hwL with ((hwB0 | hwD1) | (hwB1 | hwD0)) | hwF
    exacts [((hwB0.2 3).mpr (by decide)).symm, ((hwD1.2 3).mpr (by decide)).symm,
      ((hwB1.2 3).mpr (by decide)).symm, ((hwD0.2 3).mpr (by decide)).symm, (hwF.2 3).symm]
  have hcl_ins : G.IsClique ((insert (qZMod q 3) L : Finset V) : Set V) := fun a ha b hb hab ↦ by
    rcases Finset.mem_insert.mp ha with rfl | haL <;> rcases Finset.mem_insert.mp hb with rfl | hbL
    exacts [absurd rfl hab, hq3_adj b hbL, (hq3_adj a haL).symm, hL.isClique haL hbL hab]
  have hins_le := hcl_ins.card_le_cliqueNum
  rw [Finset.card_insert_of_notMem hq3_not, hL.card_eq] at hins_le
  have h_union_le :
      (G.induce M₁).cliqueNum + (G.induce M₂).cliqueNum + (G.induce (partF q)).cliqueNum ≤
        (G.induce (M₁ ∪ M₂ ∪ partF q)).cliqueNum :=
    (add_le_add_left (cliqueNum_induce_union_of_complete hdisj_12 hcomp_12) _).trans
      (cliqueNum_induce_union_of_complete hdisj_12F fun _ hx12 _ hyF ↦
        hx12.elim (fun hx1 ↦ hcomp_1F hx1 hyF) (fun hx2 ↦ hcomp_2F hx2 hyF))
  omega

private lemma twoK2Graph_isIndContained_cycleGraph_of_six_le {r : ℕ} (hr : 6 ≤ r) :
    twoK2Graph ⊴ cycleGraph r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  let fn : Fin 2 ⊕ Fin 2 → Fin (k + 2) := fun
    | .inl i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    | .inr i => if i.val = 0 then ⟨3, by omega⟩ else ⟨4, by omega⟩
  have hadj_iff {a b : Fin (k + 2)} (ha : a.val < 5) (hb : b.val < 5) :
      (cycleGraph (k + 2)).Adj a b ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
    change b ∈ (cycleGraph (k + 2)).neighborSet a ↔ _
    rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.ext_iff]
    have hadd : (a + 1).val = a.val + 1 := by
      rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega : a.val + 1 < k + 2)]
    have hsub : ((a - 1 + 1 : Fin (k + 2)) : ℕ) = a.val := by rw [sub_add_cancel]
    rw [Fin.val_add, Fin.val_one] at hsub
    by_cases hwrap : (a - 1).val + 1 < k + 2
    · rw [Nat.mod_eq_of_lt hwrap] at hsub; omega
    · have heq : (a - 1).val + 1 = k + 2 := by have := (a - 1).isLt; omega
      rw [heq, Nat.mod_self] at hsub; omega
  refine ⟨⟨⟨fn, ?_⟩, ?_⟩⟩
  · intro x y h; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [fn] at h ⊢
  · intro x y; change (cycleGraph (k + 2)).Adj (fn x) (fn y) ↔ twoK2Graph.Adj x y
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      simp only [fn] <;> rw [hadj_iff (by simp) (by simp)] <;> simp

/-- Any `(2K₂, C₅)`-free graph with no antihole on `6` or more vertices is Berge. -/
theorem isBerge_of_twoK2_free_of_not_hasAntiholeGe_six_of_cycleGraph_five_free
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph) (hno_ah : ¬ HasAntiholeGe G 6)
    (hc5 : G.IsInducedSubgraphFree (cycleGraph 5)) : PaperLib.SimpleGraph.IsBerge G := by
  refine ⟨?_, ?_⟩
  · rintro ⟨r, _, hr5, ⟨f⟩⟩; rcases eq_or_lt_of_le hr5 with rfl | hr6
    · exact hc5 ⟨f⟩
    · exact h2k2 ((twoK2Graph_isIndContained_cycleGraph_of_six_le hr6).trans ⟨f⟩)
  · rintro ⟨r, _, hr5, ⟨f⟩⟩
    let f' : (cycleGraph r)ᶜ ↪g G := (complLeftEmbeddingEquiv G (cycleGraph r)).symm f
    rcases eq_or_lt_of_le hr5 with rfl | hr6
    · exact hc5 ⟨f'.comp cycleGraphFiveIsoCompl.toEmbedding⟩
    · exact hno_ah ⟨r, by omega, hr6, ⟨f'⟩⟩

/-- Union of a `k₁`-colorable induced subgraph and a `k₂`-colorable induced subgraph is
`(k₁ + k₂)`-colorable. -/
theorem colorable_induce_union {S T : Set V} {k₁ k₂ : ℕ}
    (h1 : (G.induce S).Colorable k₁) (h2 : (G.induce T).Colorable k₂) :
    (G.induce (S ∪ T)).Colorable (k₁ + k₂) := by
  classical
  obtain ⟨c1⟩ := h1; obtain ⟨c2⟩ := h2
  refine ⟨Coloring.mk (fun x : (S ∪ T : Set V) ↦ finSumFinEquiv
    (if hx : x.1 ∈ S then Sum.inl (c1 ⟨x.1, hx⟩) else Sum.inr (c2 ⟨x.1, x.2.resolve_left hx⟩))) ?_⟩
  intro x y hxy heq; have heq' := finSumFinEquiv.injective heq
  by_cases hx : x.1 ∈ S <;> by_cases hy : y.1 ∈ S <;> simp only [hx, hy, ↓reduceDIte] at heq'
  · exact @Coloring.valid _ _ _ c1 ⟨x.1, hx⟩ ⟨y.1, hy⟩ hxy (Sum.inl_injective heq')
  · exact Sum.inl_ne_inr heq'
  · exact Sum.inr_ne_inl heq'
  · exact @Coloring.valid _ _ _ c2 ⟨x.1, x.2.resolve_left hx⟩ ⟨y.1, y.2.resolve_left hy⟩
      hxy (Sum.inr_injective heq')

/-- Any independent vertex set induces a `1`-colorable subgraph. -/
theorem colorable_induce_one_of_isIndepSet {S : Set V} (hS : G.IsIndepSet S) :
    (G.induce S).Colorable 1 :=
  ⟨Coloring.mk (fun _ ↦ 0) fun {x y} hxy _ ↦ hS x.2 y.2 (G.ne_of_adj hxy) hxy⟩

private lemma clm_case1_partsc5free_one {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum)
    (hb1 : n + 1 ≤ (G.induce (partB q 1)).cliqueNum) :
    (G.induce (partB q 0 ∪ partD q 1 ∪ partS q 1 ∪ partS q 4)).IsInducedSubgraphFree
      (cycleGraph 5) := by
  classical
  rintro ⟨f⟩
  let w : ZMod 5 → V := fun k ↦ (f (cycleGraphFiveZModEquiv k)).1
  have hw_mem : ∀ k : ZMod 5, w k ∈ partB q 0 ∪ partD q 1 ∪ partS q 1 ∪ partS q 4 :=
    fun k ↦ (f (cycleGraphFiveZModEquiv k)).2
  have hw_adj : ∀ k : ZMod 5, G.Adj (w k) (w (k + 1)) := fun k ↦
    f.map_adj_iff.mpr ((cycleGraphFiveZModEquiv_adj_iff k (k + 1)).mpr (Or.inl rfl))
  have hw_na : ∀ k : ZMod 5, ¬ G.Adj (w k) (w (k + 2)) := fun k h ↦ by
    have h' := f.map_adj_iff.mp h; rw [cycleGraphFiveZModEquiv_adj_iff] at h'
    revert h'; fin_cases k <;> decide
  have exists_anchor : ∃ a : ZMod 5,
      ∀ x ∈ ({w (a + 1), w (a + 2), w (a - 2), w (a - 1)} : Finset V),
      ∀ y ∈ ({w (a + 1), w (a + 2), w (a - 2), w (a - 1)} : Finset V),
      x ∈ partS q 4 → y ∈ partS q 4 → x = y := by
    by_cases h4 : ∀ k : ZMod 5, w k ∉ partS q 4
    · exact ⟨0, fun x hx _ _ hx4 _ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact absurd hx4 (h4 _)⟩
    · push Not at h4; obtain ⟨a, ha⟩ := h4
      have h_na1 : w (a + 1) ∉ partS q 4 := fun h ↦
        isIndepSet_partS h2k2 q 4 ha h (G.ne_of_adj (hw_adj a)) (hw_adj a)
      have h_na4 : w (a - 1) ∉ partS q 4 := fun h ↦ by
        have hadj : G.Adj (w (a - 1)) (w a) := by
          have := hw_adj (a - 1); rwa [sub_add_cancel] at this
        exact isIndepSet_partS h2k2 q 4 h ha (G.ne_of_adj hadj) hadj
      have h_23 : ¬ (w (a + 2) ∈ partS q 4 ∧ w (a - 2) ∈ partS q 4) := fun ⟨h2, h3⟩ ↦ by
        have hadj : G.Adj (w (a + 2)) (w (a - 2)) := by
          have := hw_adj (a + 2); have hidx : (a + 2) + 1 = a - 2 := by fin_cases a <;> decide
          rwa [hidx] at this
        exact isIndepSet_partS h2k2 q 4 h2 h3 (G.ne_of_adj hadj) hadj
      refine ⟨a, fun x hx y hy hx4 hy4 ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals
        first
        | rfl
        | exact absurd hx4 h_na1
        | exact absurd hy4 h_na1
        | exact absurd hx4 h_na4
        | exact absurd hy4 h_na4
        | exact absurd (And.intro hx4 hy4) h_23
        | exact absurd (And.intro hy4 hx4) h_23
  obtain ⟨a, ha⟩ := exists_anchor
  have hadj_B1_rest {v : V} (hv : v ∈ partB q 0 ∪ partD q 1 ∪ partS q 1) {z : V}
      (hz : z ∈ partB q 1) : G.Adj z v := by
    rcases hv with (hvB0 | hvD1) | hvS1
    · exact clm_bb_succ h2k2 q 1 hz (Or.inl (Or.inl hvB0))
    · exact (clm_case1_bd_one h2k2 hp4k q hb0 (Or.inl hvD1) hz).symm
    · exact clm_bb_succ h2k2 q 1 hz (Or.inr hvS1)
  have h12 : G.Adj (w (a + 1)) (w (a + 2)) := by have := hw_adj (a + 1); rwa [add_assoc] at this
  have h23 : G.Adj (w (a + 2)) (w (a - 2)) := by
    have := hw_adj (a + 2); have hidx : (a + 2) + 1 = a - 2 := by fin_cases a <;> decide
    rwa [hidx] at this
  have h34 : G.Adj (w (a - 2)) (w (a - 1)) := by
    have := hw_adj (a - 2); have hidx : (a - 2) + 1 = a - 1 := by fin_cases a <;> decide
    rwa [hidx] at this
  have h13 : ¬ G.Adj (w (a + 1)) (w (a - 2)) := by
    have := hw_na (a + 1); have hidx : (a + 1) + 2 = a - 2 := by fin_cases a <;> decide
    rwa [hidx] at this
  have h14 : ¬ G.Adj (w (a + 1)) (w (a - 1)) := fun h ↦ by
    have := hw_na (a - 1); have hidx : (a - 1) + 2 = a + 1 := by fin_cases a <;> decide
    rw [hidx] at this; exact this h.symm
  have h24 : ¬ G.Adj (w (a + 2)) (w (a - 1)) := by
    have := hw_na (a + 2); have hidx : (a + 2) + 2 = a - 1 := by fin_cases a <;> decide
    rwa [hidx] at this
  let p := inducedPathFourOfFour h12 h23 h34 h13 h14 h24
  let Pset : Finset V := {w (a + 1), w (a + 2), w (a - 2), w (a - 1)}
  have exists_K : ∃ K : Finset V, G.IsNClique n K ∧ ∀ k : Fin 4, ∀ z ∈ K, G.Adj (p k) z := by
    by_cases hex4 : ∃ u ∈ Pset, u ∈ partS q 4
    · obtain ⟨u, huP, huS4⟩ := hex4
      have hex_nbr : ∃ K : Finset V, (K : Set V) ⊆ {w ∈ partB q 1 | G.Adj u w} ∧
          G.IsNClique n K := by
        rcases huS4 with huA | rfl
        · exact exists_isNClique_nbr_in_partB h2k2 q 1 hb1
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr huA)))))
        · obtain ⟨K, hK_sub, hK⟩ := exists_isNClique_subset_of_le_cliqueNum
            (S := partB q 1) (by omega : n ≤ (G.induce (partB q 1)).cliqueNum)
          exact ⟨K, fun z hzK ↦ ⟨hK_sub hzK, (((hK_sub hzK).2 4).mpr (by decide)).symm⟩, hK⟩
      obtain ⟨K, hK_sub, hK⟩ := hex_nbr
      refine ⟨K, hK, fun k z hzK ↦ ?_⟩
      obtain ⟨hzB1, huz⟩ := hK_sub hzK
      have each (t : ZMod 5) (ht : w t ∈ Pset) : G.Adj (w t) z := by
        by_cases ht4 : w t ∈ partS q 4
        · rw [ha (w t) ht u huP ht4 huS4]; exact huz
        · exact (hadj_B1_rest ((hw_mem t).resolve_right ht4) hzB1).symm
      fin_cases k <;> dsimp [p, inducedPathFourOfFour]
      exacts [each (a + 1) (by simp [Pset]), each (a + 2) (by simp [Pset]),
        each (a - 2) (by simp [Pset]), each (a - 1) (by simp [Pset])]
    · push Not at hex4
      obtain ⟨K, hK_sub, hK⟩ := exists_isNClique_subset_of_le_cliqueNum
        (S := partB q 1) (by omega : n ≤ (G.induce (partB q 1)).cliqueNum)
      refine ⟨K, hK, fun k z hzK ↦ ?_⟩
      have each (t : ZMod 5) (ht : w t ∈ Pset) : G.Adj (w t) z :=
        (hadj_B1_rest ((hw_mem t).resolve_right (hex4 (w t) ht)) (hK_sub hzK)).symm
      fin_cases k <;> dsimp [p, inducedPathFourOfFour]
      exacts [each (a + 1) (by simp [Pset]), each (a + 2) (by simp [Pset]),
        each (a - 2) (by simp [Pset]), each (a - 1) (by simp [Pset])]
  obtain ⟨K, hK, hcomp⟩ := exists_K
  exact not_isNClique_complete_pathGraph_four hp4k p hK hcomp

/-- **Claim 12 (`\label{clm:case1_partsc5free}`)**: In Case 1, each of
`B₁ ∪ D₂ ∪ S₂ ∪ S₅`, `B₂ ∪ D₁ ∪ S₁ ∪ S₃`, and `F` is `C₅`-free. -/
theorem clm_case1_partsc5free {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum)
    (hb1 : n + 1 ≤ (G.induce (partB q 1)).cliqueNum) :
    (G.induce (partB q 0 ∪ partD q 1 ∪ partS q 1 ∪ partS q 4)).IsInducedSubgraphFree
        (cycleGraph 5) ∧
      (G.induce (partB q 1 ∪ partD q 0 ∪ partS q 0 ∪ partS q 2)).IsInducedSubgraphFree
        (cycleGraph 5) ∧
      (G.induce (partF q)).IsInducedSubgraphFree (cycleGraph 5) := by
  refine ⟨clm_case1_partsc5free_one h2k2 hp4k q hb0 hb1, ?_, ?_⟩
  · have h := clm_case1_partsc5free_one h2k2 hp4k (flipOne q)
      (by rwa [flipOne_partB0]) (by rwa [flipOne_partB1])
    rwa [flipOne_partB0, flipOne_partD1, flipOne_partS1, flipOne_partS4] at h
  · rintro ⟨f⟩
    obtain ⟨K, hK_sub, hK⟩ := exists_isNClique_subset_of_le_cliqueNum
      (S := partB q 0) (by omega : n ≤ (G.induce (partB q 0)).cliqueNum)
    obtain ⟨_, hbd0⟩ := clm_case1_bd h2k2 hp4k q hb0 hb1
    let p : pathGraph 4 ↪g G := (Embedding.induce (partF q)).comp (f.comp
      { toEmbedding := ⟨fun i : Fin 4 ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
        map_rel_iff' := fun {a b} ↦ by
          change (⟨b.val, by omega⟩ : Fin 5) ∈ (cycleGraph 5).neighborSet ⟨a.val, by omega⟩ ↔
            (pathGraph 4).Adj a b
          rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
          fin_cases a <;> fin_cases b <;>
            simp only [pathGraph_adj, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
              zero_sub, zero_add, sub_self, Fin.reduceEq, or_false, or_true] <;> decide })
    refine not_isNClique_complete_pathGraph_four hp4k p hK fun k w hwK ↦ ?_
    exact hbd0 (Or.inr (f _).2) (hK_sub hwK)

/-- **Case 1 of Theorem 8 (`\label{thm:c5}`)**: If `G` is finite and `(2K₂, P₄ ∨ Kₙ)`-free with no
comparable vertices and no antihole on `6` or more vertices, and `ω(B₀), ω(B₁) ≥ n + 1` around an
induced `5`-cycle `q`, then `χ(G) = ω(G)`. -/
theorem chromaticNumber_eq_cliqueNum_case1 [Finite V] {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n))
    (hno_ah : ¬ HasAntiholeGe G 6)
    (hno_comp : ∀ x y : V, x ≠ y → ¬ G.AreComparable x y)
    (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum)
    (hb1 : n + 1 ≤ (G.induce (partB q 1)).cliqueNum) :
    G.chromaticNumber = (G.cliqueNum : ℕ∞) := by
  refine le_antisymm ?_ G.cliqueNum_le_chromaticNumber
  rw [chromaticNumber_le_iff_colorable]
  obtain ⟨homega1, homega2⟩ := clm_case1_bdssomega h2k2 hp4k q hb0 hb1
  obtain ⟨h_homega, h_gminus1⟩ := clm_case1_homega h2k2 hp4k hno_comp q hb0 hb1
  obtain ⟨hc5_1, hc5_2, hc5_F⟩ := clm_case1_partsc5free h2k2 hp4k q hb0 hb1
  let T₁ := partB q 0 ∪ partD q 1 ∪ partS q 1 ∪ partS q 4
  let T₂ := partB q 1 ∪ partD q 0 ∪ partS q 0 ∪ partS q 2
  have hb_T1 := isBerge_of_twoK2_free_of_not_hasAntiholeGe_six_of_cycleGraph_five_free
    (h2k2.induce T₁) (not_hasAntiholeGe_induce hno_ah T₁) hc5_1
  have hb_T2 := isBerge_of_twoK2_free_of_not_hasAntiholeGe_six_of_cycleGraph_five_free
    (h2k2.induce T₂) (not_hasAntiholeGe_induce hno_ah T₂) hc5_2
  have hb_F := isBerge_of_twoK2_free_of_not_hasAntiholeGe_six_of_cycleGraph_five_free
    (h2k2.induce (partF q)) (not_hasAntiholeGe_induce hno_ah (partF q)) hc5_F
  have hcol_all := colorable_induce_union
    (colorable_induce_union (colorable_induce_union hb_T1.colorable_cliqueNum
      hb_T2.colorable_cliqueNum) hb_F.colorable_cliqueNum)
    (colorable_induce_one_of_isIndepSet (isIndepSet_partS h2k2 q 3))
  have huniv : T₁ ∪ T₂ ∪ partF q ∪ partS q 3 = Set.univ := by
    ext x; simp only [Set.mem_univ, iff_true]
    by_cases hx3 : x ∈ partS q 3
    · exact Or.inr hx3
    · exact Or.inl (case1_compl_partS_three_subset h2k2 hp4k hno_comp q hb0 hb1 hx3)
  have h1_le : 1 ≤ G.cliqueNum := by
    have hcl : G.IsClique (({qZMod q 0} : Finset V) : Set V) := by simp
    simpa using hcl.card_le_cliqueNum
  have hsum_eq : (G.induce T₁).cliqueNum + (G.induce T₂).cliqueNum +
      (G.induce (partF q)).cliqueNum + 1 = G.cliqueNum := by
    rw [homega1, homega2, ← h_homega, h_gminus1]; omega
  rw [huniv, hsum_eq] at hcol_all
  exact hcol_all.of_hom G.induceUnivIso.symm.toHom

/-- Finite indexed union of independent sets is `s.card`-colorable. -/
theorem colorable_induce_biUnion_finset {ι : Type*} (s : Finset ι)
    (F : ι → Set V) (hF : ∀ i ∈ s, G.IsIndepSet (F i)) :
    (G.induce (⋃ i ∈ s, F i)).Colorable s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Coloring.mk (fun x ↦ absurd x.2 (by simp)) fun {x} _ _ ↦ absurd x.2 (by simp)⟩
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, add_comm]
    exact colorable_induce_union
      (colorable_induce_one_of_isIndepSet (hF a (Finset.mem_insert_self a s)))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Covering `Set.univ` by `s.card` independent sets witnesses `s.card`-colorability of `G`. -/
theorem colorable_of_indep_cover {ι : Type*} (s : Finset ι)
    (F : ι → Set V) (hF : ∀ i ∈ s, G.IsIndepSet (F i)) (hcov : (⋃ i ∈ s, F i) = Set.univ) :
    G.Colorable s.card := by
  have hc := colorable_induce_biUnion_finset s F hF
  rw [hcov] at hc; exact hc.of_hom G.induceUnivIso.symm.toHom

end CaseOne


end Papers.arxiv_2303_18003

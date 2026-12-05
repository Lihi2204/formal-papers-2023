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

public import PaperLib.Combinatorics.EdgeColoring.GallaiColoring
public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Setup and Basic Properties of Gallai Colorings (`arXiv:2304.14579`)

Sets up the foundational tools from Sections 1 and 2 of Anton Trygub's paper
*Full Characterization of Color Degree Sequences in Complete Graphs Without Tricolored Triangles*
(`arXiv:2304.14579`): Gallai's partition theorem, the disconnected-color corollary, constancy of
edge colors outside a monochromatic connected component, and valid color degree sequences.

## Main declarations

- `Papers.arxiv_2304_14579.gallai_partition_theorem` (Theorem `thm:gallai`)
- `Papers.arxiv_2304_14579.exists_disconnected_color_of_three_colors` (Corollary `cor:gallai`)
- `Papers.arxiv_2304_14579.color_eq_of_mem_connectedComponent` (Lemma `lem:simple`)
- `Papers.arxiv_2304_14579.prevDegree`,
  `Papers.arxiv_2304_14579.prevDegree_zero`,
  `Papers.arxiv_2304_14579.prevDegree_succ`,
  `Papers.arxiv_2304_14579.prevDegree_le_of_monotone`
- `Papers.arxiv_2304_14579.IsValidColorDegreeSeq`,
  `Papers.arxiv_2304_14579.isValidColorDegreeSeq_iff_exists_colorType`,
  `Papers.arxiv_2304_14579.colorDegree_pos_of_two_le`,
  `Papers.arxiv_2304_14579.colorDegree_pullback_equiv`,
  `Papers.arxiv_2304_14579.colorDegree_compRight_of_injOn`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.14579`):
- `thm:gallai` (L185–L192): `gallai_partition_theorem`
- `cor:gallai` (L265–L276): `exists_disconnected_color_of_three_colors`
- `lem:simple` (L279–L295): `color_eq_of_mem_connectedComponent`

## Formalization Notes

None in Section 2. See `README.md#formalization-notes` for Section 5 notes.
-/

public section

namespace Papers.arxiv_2304_14579

open SimpleGraph

section GallaiSetup

variable {V V' K K' : Type*}

/-- **Gallai's Partition Theorem** (`thm:gallai`): in any Gallai coloring of a finite complete
graph on at least two vertices, there exists a nontrivial Gallai partition of the vertices. -/
theorem gallai_partition_theorem [Finite V] [Nontrivial V]
    {C : TopEdgeLabeling V K} (hC : C.IsGallaiColoring) :
    ∃ P : Set (Set V), C.IsGallaiPartition P :=
  hC.exists_isGallaiPartition

private lemma exists_third_color {K : Type*} {S : Set K}
    (h3 : 3 ≤ S.ncard) (c₁ c₂ : K) : ∃ c ∈ S, c ≠ c₁ ∧ c ≠ c₂ := by
  classical
  by_contra h
  push Not at h
  have hsub : S ⊆ ({c₁, c₂} : Finset K) := by
    intro c hc
    by_cases h1 : c = c₁
    · simp [h1]
    · simp [h c hc h1]
  have hle : S.ncard ≤ (({c₁, c₂} : Finset K) : Set K).ncard :=
    Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  have h2 : (({c₁, c₂} : Finset K) : Set K).ncard ≤ 2 := by
    rw [Set.ncard_coe_finset]
    exact Finset.card_le_two
  omega

private lemma mem_part_of_walk_non_cross {V K : Type*} {C : TopEdgeLabeling V K}
    {P : Set (Set V)} (hP : C.IsGallaiPartition P) {c₁ c₂ c : K}
    (hcross : ∀ ⦃A B : Set V⦄, A ∈ P → B ∈ P → A ≠ B →
      ∀ ⦃u v : V⦄, u ∈ A → v ∈ B → ∀ (huv : u ≠ v),
        C.get u v huv = c₁ ∨ C.get u v huv = c₂)
    (hc1 : c ≠ c₁) (hc2 : c ≠ c₂) {A : Set V} (hA : A ∈ P)
    {u v : V} (p : (C.labelGraph c).Walk u v) (hu : u ∈ A) : v ∈ A := by
  induction p with
  | nil => exact hu
  | @cons a b d hadj q ih =>
    apply ih
    by_contra hb
    obtain ⟨B, ⟨hBP, hbB⟩, _⟩ := hP.isPartition.2 b
    have hAB : A ≠ B := fun h ↦ hb (h ▸ hbB)
    rcases (TopEdgeLabeling.labelGraph_adj a b).mp hadj with ⟨hab, hcol⟩
    rcases hcross hA hBP hAB hu hbB hab with h1 | h2
    · exact hc1 (hcol.symm.trans h1)
    · exact hc2 (hcol.symm.trans h2)

/-- **Disconnected-Color Corollary** (`cor:gallai`, Gyárfás–Simonyi Lemma A): if a Gallai coloring
of a finite complete graph uses at least three distinct colors, then there exists a color appearing
in the coloring whose spanning monochromatic graph is disconnected. -/
theorem exists_disconnected_color_of_three_colors [Finite V]
    {C : TopEdgeLabeling V K} (hC : C.IsGallaiColoring) (h3 : 3 ≤ C.colorSet.ncard) :
    ∃ c ∈ C.colorSet, ¬ (C.labelGraph c).Connected := by
  have hne_col : C.colorSet.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at h3
  obtain ⟨c₀, hc₀⟩ := hne_col
  obtain ⟨u₀, v₀, huv₀, _⟩ := TopEdgeLabeling.mem_colorSet_iff.mp hc₀
  have : Nontrivial V := ⟨⟨u₀, v₀, huv₀⟩⟩
  obtain ⟨P, hP⟩ := gallai_partition_theorem hC
  obtain ⟨c₁, c₂, hcross⟩ := hP.exists_two_colors
  obtain ⟨c, hc_mem, hc1, hc2⟩ := exists_third_color h3 c₁ c₂
  refine ⟨c, hc_mem, fun hconn ↦ ?_⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := hP.nontrivial
  have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ hP.isPartition.1 (h ▸ hA)
  have hBne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ hP.isPartition.1 (h ▸ hB)
  obtain ⟨u, huA⟩ := hAne
  obtain ⟨v, hvB⟩ := hBne
  have hvA : v ∈ A := (hconn u v).elim fun p ↦
    mem_part_of_walk_non_cross hP hcross hc1 hc2 hA p huA
  have hdisj : Disjoint A B := hP.isPartition.pairwiseDisjoint hA hB hAB
  exact Set.disjoint_left.mp hdisj hvA hvB

private lemma color_eq_of_walk_outside {V K : Type*} {C : TopEdgeLabeling V K}
    (hC : C.IsGallaiColoring) {c : K} {A : (C.labelGraph c).ConnectedComponent}
    {u v w : V} (p : (C.labelGraph c).Walk u v) (hu : u ∈ A.supp) (hw : w ∉ A.supp)
    (huw : u ≠ w) (hvw : v ≠ w) : C.get u w huw = C.get v w hvw := by
  induction p with
  | nil => rfl
  | @cons a b d hadj q ih =>
    have ha_mk : (C.labelGraph c).connectedComponentMk a = A := hu
    have hb_supp : b ∈ A.supp := by
      change (C.labelGraph c).connectedComponentMk b = A
      rw [← ha_mk]
      exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm
    have hbw : b ≠ w := fun h ↦ hw (h ▸ hb_supp)
    have hab : a ≠ b := hadj.ne
    have hcab : C.get a b hab = c := by
      rcases (TopEdgeLabeling.labelGraph_adj a b).mp hadj with ⟨_, hcol⟩
      exact hcol
    have hcaw : C.get a w huw ≠ c := fun hcol ↦ by
      have hadj_aw : (C.labelGraph c).Adj a w :=
        (TopEdgeLabeling.labelGraph_adj a w).mpr ⟨huw, hcol⟩
      apply hw
      change (C.labelGraph c).connectedComponentMk w = A
      rw [← ha_mk]
      exact (SimpleGraph.ConnectedComponent.sound hadj_aw.reachable).symm
    have hcbw : C.get b w hbw ≠ c := fun hcol ↦ by
      have hadj_bw : (C.labelGraph c).Adj b w :=
        (TopEdgeLabeling.labelGraph_adj b w).mpr ⟨hbw, hcol⟩
      apply hw
      change (C.labelGraph c).connectedComponentMk w = A
      have hb_mk : (C.labelGraph c).connectedComponentMk b = A := hb_supp
      rw [← hb_mk]
      exact (SimpleGraph.ConnectedComponent.sound hadj_bw.reachable).symm
    have hstep : C.get a w huw = C.get b w hbw := by
      rcases TopEdgeLabeling.isGallaiColoring_iff.mp hC hab hbw huw.symm with h1 | h2 | h3
      · exact absurd (hcab.symm.trans h1) hcbw.symm
      · rw [EdgeLabeling.get_comm a w huw.symm] at h2
        exact h2.symm
      · rw [EdgeLabeling.get_comm a w huw.symm] at h3
        exact absurd (h3.trans hcab) hcaw
    exact hstep.trans (ih hb_supp hbw hvw)

/-- **Component-Constancy Lemma** (`lem:simple`): in a Gallai coloring, if `A` is a connected
component of the monochromatic spanning graph of color `c`, then for any vertices `u, v ∈ A` and
any vertex `w ∉ A`, the edges `{u, w}` and `{v, w}` have the same color. -/
theorem color_eq_of_mem_connectedComponent {C : TopEdgeLabeling V K}
    (hC : C.IsGallaiColoring) {c : K} {A : (C.labelGraph c).ConnectedComponent}
    {u v w : V} (hu : u ∈ A.supp) (hv : v ∈ A.supp) (hw : w ∉ A.supp)
    (huw : u ≠ w) (hvw : v ≠ w) :
    C.get u w huw = C.get v w hvw := by
  have hu_mk : (C.labelGraph c).connectedComponentMk u = A := hu
  have hv_mk : (C.labelGraph c).connectedComponentMk v = A := hv
  have hreach : (C.labelGraph c).Reachable u v :=
    SimpleGraph.ConnectedComponent.exact (hu_mk.trans hv_mk.symm)
  exact hreach.elim fun p ↦ color_eq_of_walk_outside hC p hu hw huw hvw

end GallaiSetup

section SequenceDefinitions

/-- Given a color degree sequence `d : Fin n → ℕ`, returns `d(k - 1)` in 1-indexed notation, with
the convention `d(0) = 0` at `k = 0`. -/
def prevDegree {n : ℕ} (d : Fin n → ℕ) (k : Fin n) : ℕ :=
  Fin.cons (α := fun _ ↦ ℕ) 0 d k.castSucc

/-- Definitional expansion of `prevDegree`. -/
lemma prevDegree_def {n : ℕ} (d : Fin n → ℕ) (k : Fin n) :
    prevDegree d k = Fin.cons (α := fun _ ↦ ℕ) 0 d k.castSucc := by rfl

/-- At the initial index `k = 0` (1-indexed `k = 1`), `prevDegree d 0 = 0`. -/
@[simp]
lemma prevDegree_zero {n : ℕ} (d : Fin (n + 1) → ℕ) :
    prevDegree d 0 = 0 := by
  simp [prevDegree_def]

/-- At a successor index `k.succ`, `prevDegree d k.succ = d k.castSucc`. -/
@[simp]
lemma prevDegree_succ {n : ℕ} (d : Fin (n + 1) → ℕ) (k : Fin n) :
    prevDegree d k.succ = d k.castSucc := by
  simp [prevDegree_def]

/-- For a monotone sequence `d : Fin n → ℕ`, `prevDegree d k ≤ d i` whenever `k ≤ i`. -/
lemma prevDegree_le_of_monotone {n : ℕ} {d : Fin n → ℕ} (hd : Monotone d)
    {k i : Fin n} (hki : k ≤ i) : prevDegree d k ≤ d i := by
  cases n with
  | zero => exact k.elim0
  | succ m =>
    induction k using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [prevDegree_succ]
      exact hd (le_trans (Fin.castSucc_le_succ j) hki)

/-- For a monotone sequence `d : Fin n → ℕ`, `prevDegree d k ≤ d k`. -/
lemma prevDegree_le_self_of_monotone {n : ℕ} {d : Fin n → ℕ} (hd : Monotone d) (k : Fin n) :
    prevDegree d k ≤ d k :=
  prevDegree_le_of_monotone hd (le_refl k)

/-- A sequence `d : Fin n → ℕ` is a **valid color degree sequence** for `Kₙ` if there exists a
Gallai coloring of `Kₙ` (with palette `ℕ`) whose vertex color degrees equal `d`. -/
def IsValidColorDegreeSeq {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∃ C : TopEdgeLabeling (Fin n) ℕ, C.IsGallaiColoring ∧ ∀ i : Fin n, C.colorDegree i = d i

/-- Definitional expansion of `IsValidColorDegreeSeq`. -/
lemma isValidColorDegreeSeq_def {n : ℕ} (d : Fin n → ℕ) :
    IsValidColorDegreeSeq d =
      (∃ C : TopEdgeLabeling (Fin n) ℕ, C.IsGallaiColoring ∧ ∀ i : Fin n, C.colorDegree i = d i) :=
  by rfl

/-- Characterization of `IsValidColorDegreeSeq`. -/
@[simp, grind =]
lemma isValidColorDegreeSeq_iff {n : ℕ} {d : Fin n → ℕ} :
    IsValidColorDegreeSeq d ↔
      ∃ C : TopEdgeLabeling (Fin n) ℕ, C.IsGallaiColoring ∧ ∀ i : Fin n, C.colorDegree i = d i :=
  by rfl

/-- In a complete graph on at least two vertices, every vertex has positive color degree. -/
lemma colorDegree_pos_of_two_le {V K : Type*} [Fintype V] (h2 : 2 ≤ Fintype.card V)
    (C : TopEdgeLabeling V K) (v : V) : 0 < C.colorDegree v := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, huv⟩ := exists_ne v
  rw [EdgeLabeling.colorDegree_def]
  exact (Set.ncard_pos (C.finite_incidentColorSet_of_finite v)).mpr
    ⟨C.get v u huv.symm, EdgeLabeling.mem_incidentColorSet_of_adj huv.symm⟩

/-- Pulling back a complete-graph coloring along a vertex bijection preserves color degrees. -/
lemma colorDegree_pullback_equiv {V V' K : Type*} (C : TopEdgeLabeling V K) (e : V' ≃ V)
    (v : V') : (C.pullback e.toEmbedding).colorDegree v = C.colorDegree (e v) := by
  have hset : (C.pullback e.toEmbedding).incidentColorSet v = C.incidentColorSet (e v) := by
    ext c
    simp only [EdgeLabeling.mem_incidentColorSet_iff, top_adj]
    constructor
    · rintro ⟨u, huv, rfl⟩
      exact ⟨e u, e.injective.ne huv, rfl⟩
    · rintro ⟨u, huv, rfl⟩
      refine ⟨e.symm u, fun h ↦ huv (by simp [h]), ?_⟩
      change C.get (e v) (e (e.symm u)) _ = C.get (e v) u huv
      simp only [Equiv.apply_symm_apply]
  rw [EdgeLabeling.colorDegree_def, EdgeLabeling.colorDegree_def, hset]

/-- Post-composing a coloring on a finite vertex set with a map injective on `C.incidentColorSet v`
preserves the color degree at `v`. -/
lemma colorDegree_compRight_of_injOn {V K K' : Type*} [Finite V] (C : TopEdgeLabeling V K)
    (g : K → K') {v : V} (hinj : Set.InjOn g (C.incidentColorSet v)) :
    (C.compRight g).colorDegree v = C.colorDegree v := by
  classical
  have hfin : (C.incidentColorSet v).Finite := C.finite_incidentColorSet_of_finite v
  rw [EdgeLabeling.colorDegree_def, EdgeLabeling.colorDegree_def,
    EdgeLabeling.incidentColorSet_compRight]
  have hcoe : g '' C.incidentColorSet v = ((hfin.toFinset.image g : Finset K') : Set K') := by
    rw [Finset.coe_image, hfin.coe_toFinset]
  rw [hcoe, Set.ncard_coe_finset,
    Finset.card_image_of_injOn (by simpa [hfin.coe_toFinset] using hinj),
    ← Set.ncard_coe_finset, hfin.coe_toFinset]

universe u in
/-- Realizability of `d : Fin n → ℕ` by a Gallai coloring with palette `ℕ` is equivalent to
realizability over an arbitrary color type `K : Type u`. -/
theorem isValidColorDegreeSeq_iff_exists_colorType {n : ℕ} {d : Fin n → ℕ} :
    IsValidColorDegreeSeq d ↔
      ∃ (K : Type u) (C : TopEdgeLabeling (Fin n) K),
        C.IsGallaiColoring ∧ ∀ i : Fin n, C.colorDegree i = d i := by
  classical
  constructor
  · rintro ⟨C, hC, hd⟩
    refine ⟨ULift.{u} ℕ, C.compRight ULift.up, hC.compRight ULift.up, fun i ↦ ?_⟩
    rw [colorDegree_compRight_of_injOn C ULift.up (fun _ _ _ _ h ↦ ULift.up.inj h), hd i]
  · rintro ⟨K, C, hC, hd⟩
    have hfin : C.colorSet.Finite := C.finite_colorSet
    let S := hfin.toFinset
    let e := Fintype.equivFin S
    let g : K → ℕ := fun c ↦ if hc : c ∈ S then (e ⟨c, hc⟩).1 else 0
    have hinc_sub : ∀ i : Fin n, C.incidentColorSet i ⊆ (S : Set K) := by
      intro i c hc
      rcases EdgeLabeling.mem_incidentColorSet_iff.mp hc with ⟨u, hu, rfl⟩
      exact hfin.mem_toFinset.mpr (TopEdgeLabeling.mem_colorSet_of_ne hu)
    have hinj : Set.InjOn g (S : Set K) := by
      intro a ha b hb hab
      have ha' : a ∈ S := ha
      have hb' : b ∈ S := hb
      simp only [g, dite_eq_left, ha', hb'] at hab
      have hfin_eq : e ⟨a, ha'⟩ = e ⟨b, hb'⟩ := Fin.ext hab
      exact congrArg Subtype.val (e.injective hfin_eq)
    refine ⟨C.compRight g, hC.compRight g, fun i ↦ ?_⟩
    rw [colorDegree_compRight_of_injOn C g (hinj.mono (hinc_sub i)), hd i]

end SequenceDefinitions

end Papers.arxiv_2304_14579

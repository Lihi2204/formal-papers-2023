module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, Kitti Varga, Manran Zhu, "On graphs without cycles of length 0 modulo 4",
   arXiv:2312.09999 (v1), https://arxiv.org/abs/2312.09999v1, DOI:
   https://doi.org/10.1016/j.jctb.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09999.MinCounterexample
public import Papers.arxiv_2312_09999.NoGoodCut
public import Papers.arxiv_2312_09999.PlanarFaces
public import Papers.arxiv_2312_09999.Bridges
public import Papers.arxiv_2312_09999.CycleArcs
public import Papers.arxiv_2312_09999.Prelim

import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.FiniteMenger
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarFace

/-!
# Face Intersections, Chordlessness, and the Triangle Bound (Claims 7 and 8)

Formalizes the degree-$2$ non-adjacency consequence of Claim 6, Menger path extraction without good
cuts, the $2$-connected planar non-crossing tripod obstruction, Claim 7, and
Claim 8 from Section 3 of Győri–Li–Salia–Tompkins–Varga–Zhu
(`arXiv:2312.09999v1`).

## Main declarations

* `not_adj_neighbors_of_degree_two`: in a minimal counterexample, the two neighbors of any
  degree-$2$ vertex are nonadjacent.
* `isCycleList_faceWalk`, `mem_faceWalk_at_most_two_of_degree_two`,
  `exists_three_disjoint_paths_of_cycles`, `not_three_common_neighbors_of_twoConnected`:
  facial-cycle, degree-$2$, Menger, and planar non-crossing helpers for Claims 7–9.
* `faceWalk_no_chord`, `clFaceJoint`: every face of a minimal
  counterexample is chordless, and any two intersecting distinct faces meet at a single vertex, a
  single shared edge, or a $3$-path whose middle vertex has degree $2$.
* `clOneTriangle`, `card_threeFaces_le_one`: a minimal counterexample
  contains at most one triangle, and hence at most one $3$-face.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 3 (lines 556–576):
  degree-$2$ remark (line 556), Claim 7 (`\label{ClFaceJoint}`, lines 558–566), and Claim 8
  (`\label{ClOneTrangle}`, lines 568–576).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Degree-2 Neighbors, Facial Cycles, and Path Trimming -/

section BasicHelpers

/-- If a vertex $u$ has degree $2$ with distinct neighbors $x, y$, then its neighbor finset is
exactly $\{x, y\}$. -/
lemma neighborFinset_eq_pair_of_degree_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u x y : V}
    (hdeg : G.degree u = 2) (hxy : x ≠ y) (hux : G.Adj u x) (huy : G.Adj u y) :
    G.neighborFinset u = {x, y} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]
    exact hz.elim (· ▸ hux) (· ▸ huy)
  · rw [card_neighborFinset_eq_degree, hdeg, Finset.card_pair hxy]

/-- In a minimal counterexample, the two neighbors of any vertex of degree $2$ are nonadjacent
(`main.tex` line 556). -/
theorem not_adj_neighbors_of_degree_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {u x y : V} (hdeg : G.degree u = 2) (hxy : x ≠ y)
    (hux : G.Adj u x) (huy : G.Adj u y) : ¬ G.Adj x y := by
  classical
  intro hadj
  have hnb : G.neighborFinset u = {x, y} :=
    neighborFinset_eq_pair_of_degree_two hdeg hxy hux huy
  have hcard_lt : ({u, x, y} : Finset V).card < (Finset.univ : Finset V).card := by
    have h1 : ({u, x, y} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le ..).trans (by have := Finset.card_le_two (a := x) (b := y); omega)
    rw [Finset.card_univ]; have := hG.1; omega
  obtain ⟨w, -, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
  have huS : u ∉ ({x, y} : Set V) := by
    rintro (rfl | rfl) <;> [exact hux.ne rfl; exact huy.ne rfl]
  have hwS : w ∉ ({x, y} : Set V) := by
    rintro (rfl | rfl) <;> [exact hw_not.2.1 rfl; exact hw_not.2.2 rfl]
  have hcut : IsTwoCut G x y := by
    refine ⟨hxy, fun hconn ↦ ?_⟩
    obtain ⟨p⟩ := hconn.preconnected ⟨u, huS⟩ ⟨w, hwS⟩
    cases p with
    | nil => exact hw_not.1 rfl
    | @cons _ b _ hub _ =>
      have hb : b.1 ∈ G.neighborFinset u := (mem_neighborFinset G u b.1).mpr hub
      rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hb
      exact b.2 hb
  exact clNoGoodCut hG x y ((isGoodCut_iff_adj_or_nontrivial hG hcut).mpr (Or.inl hadj))

/-- Every facial walk of a finite $2$-connected genus-zero planar map is an `IsCycleList`. -/
lemma isCycleList_faceWalk {V : Type*} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (h2 : G.IsVertexConnected 2) (d : G.Dart) :
    IsCycleList G (R.faceWalk d) :=
  let ⟨hnd, hlen⟩ := hP.faceWalk_nodup_of_twoConnected h2 d
  isCycleList_of_isClosedSeqWalk (R.isClosedSeqWalk_faceWalk (R.hasFiniteFace_of_finite d)) hlen hnd

/-- In a finite planar map, a vertex of degree $2$ belongs to at most two distinct faces. -/
theorem mem_faceWalk_at_most_two_of_degree_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {R : G.RotationScheme} {u : V} (hdeg : G.degree u = 2)
    {d₁ d₂ d₃ : G.Dart}
    (h12 : ¬ R.facePerm.SameCycle d₁ d₂)
    (h23 : ¬ R.facePerm.SameCycle d₂ d₃)
    (h13 : ¬ R.facePerm.SameCycle d₁ d₃)
    (hu₁ : u ∈ R.faceWalk d₁) (hu₂ : u ∈ R.faceWalk d₂) (hu₃ : u ∈ R.faceWalk d₃) : False := by
  classical
  have hdart : ∀ (d : G.Dart), u ∈ R.faceWalk d →
      ∃ e : G.Dart, R.facePerm.SameCycle d e ∧ e.fst = u := fun d hu ↦ by
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hu
    exact ⟨(R.facePerm ^ i) d, ⟨(i : ℤ), by simp⟩, (R.getElem_faceWalk d hi).symm.trans hget⟩
  obtain ⟨e₁, hsc₁, hf₁⟩ := hdart d₁ hu₁
  obtain ⟨e₂, hsc₂, hf₂⟩ := hdart d₂ hu₂
  obtain ⟨e₃, hsc₃, hf₃⟩ := hdart d₃ hu₃
  have hne12 : e₁.snd ≠ e₂.snd := fun h ↦ h12 <| by
    have heq : e₁ = e₂ := Dart.ext _ _ (Prod.ext (hf₁.trans hf₂.symm) h)
    exact hsc₁.trans (heq ▸ hsc₂.symm)
  have hne23 : e₂.snd ≠ e₃.snd := fun h ↦ h23 <| by
    have heq : e₂ = e₃ := Dart.ext _ _ (Prod.ext (hf₂.trans hf₃.symm) h)
    exact hsc₂.trans (heq ▸ hsc₃.symm)
  have hne13 : e₁.snd ≠ e₃.snd := fun h ↦ h13 <| by
    have heq : e₁ = e₃ := Dart.ext _ _ (Prod.ext (hf₁.trans hf₃.symm) h)
    exact hsc₁.trans (heq ▸ hsc₃.symm)
  have hsub : ({e₁.snd, e₂.snd, e₃.snd} : Finset V) ⊆ G.neighborFinset u := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rw [mem_neighborFinset]
    rcases hv with rfl | rfl | rfl
    · exact hf₁ ▸ e₁.adj
    · exact hf₂ ▸ e₂.adj
    · exact hf₃ ▸ e₃.adj
  have hcard3 : ({e₁.snd, e₂.snd, e₃.snd} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
  have hle := Finset.card_le_card hsub
  rw [hcard3, card_neighborFinset_eq_degree, hdeg] at hle
  omega

/-- Trim a walk from `a ∈ A` to `b ∈ B` to a simple path whose support stays inside `p.support`
and meets `A` only at its start and `B` only at its end. -/
lemma trim_walk_between {V : Type*} {G : SimpleGraph V} {A B : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ A) (hb : b ∈ B) :
    ∃ (x y : V) (q : G.Walk x y), x ∈ A ∧ y ∈ B ∧ q.IsPath ∧
      (∀ z ∈ q.support, z ∈ p.support) ∧
      (∀ z ∈ q.support, (z ∈ A → z = x) ∧ (z ∈ B → z = y)) := by
  classical
  obtain ⟨y, q₁, hyB, hq₁_drop, hq₁_sub⟩ := exists_first_hit_walk p hb
  obtain ⟨x, q₂rev, hxA, hq₂_drop, hq₂_sub⟩ :=
    exists_first_hit_walk q₁.reverse (show a ∈ A from ha)
  let q := q₂rev.reverse.toPath.1
  have hq_sub_q₂ : ∀ z ∈ q.support, z ∈ q₂rev.support := fun z hz ↦ by
    have h1 := Walk.support_toPath_subset_support q₂rev.reverse hz
    rwa [Walk.support_reverse, List.mem_reverse] at h1
  have hq_sub_q₁ : ∀ z ∈ q.support, z ∈ q₁.support := fun z hz ↦ by
    have h1 := hq₂_sub z (hq_sub_q₂ z hz)
    rwa [Walk.support_reverse, List.mem_reverse] at h1
  refine ⟨x, y, q, hxA, hyB, q₂rev.reverse.toPath.2, fun z hz ↦ hq₁_sub z (hq_sub_q₁ z hz),
    fun z hz ↦ ⟨fun hzA ↦ ?_, fun hzB ↦ ?_⟩⟩
  · have hmem := hq_sub_q₂ z hz
    have hsp : q₂rev.support = q₂rev.support.dropLast ++ [x] := by
      conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil q₂rev)]
      rw [Walk.getLast_support]
    rw [hsp, List.mem_append, List.mem_singleton] at hmem
    exact hmem.resolve_left fun hdl ↦ hq₂_drop z hdl hzA
  · have hmem := hq_sub_q₁ z hz
    have hsp : q₁.support = q₁.support.dropLast ++ [y] := by
      conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil q₁)]
      rw [Walk.getLast_support]
    rw [hsp, List.mem_append, List.mem_singleton] at hmem
    exact hmem.resolve_left fun hdl ↦ hq₁_drop z hdl hzB

/-- Any two distinct vertices of a triangle `IsCycleList` are adjacent. -/
lemma adj_of_mem_triangle {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : IsCycleList G C) (hlen : C.length = 3) {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v) : G.Adj u v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
  have h1 := hC.2.2 i hi
  have h2 := hC.2.2 j hj
  have hcase : (i + 1) % C.length = j ∨ (j + 1) % C.length = i := by rw [hlen]; omega
  rcases hcase with h | h
  · simpa [h] using h1
  · simpa [h] using h2.symm

end BasicHelpers

/-! ### 2. Menger Path Extraction Without Good Cuts -/

section MengerHelpers

private lemma exists_mem_notMem_of_isCycleList_pair {V : Type*}
    {G : SimpleGraph V} {C : List V} (hC : IsCycleList G C) (S : Finset V) (hS : S.card ≤ 2) :
    ∃ a ∈ C, a ∉ S := by
  classical
  have hlt : S.card < C.toFinset.card := by
    rw [List.toFinset_card_of_nodup hC.2.1]; have := hC.1; omega
  obtain ⟨a, haC, haS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨a, List.mem_toFinset.mp haC, haS⟩

private lemma not_sub_three_of_isCycleList_not_adj {V : Type*}
    {G : SimpleGraph V} {C : List V} (hC : IsCycleList G C) {w x y : V}
    (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) (hsub : ∀ a ∈ C, a = w ∨ a = x ∨ a = y) : False := by
  classical
  have hsubF : C.toFinset ⊆ ({w, x, y} : Finset V) := fun a ha ↦ by
    rcases hsub a (List.mem_toFinset.mp ha) with rfl | rfl | rfl <;> simp
  have hcardC : C.toFinset.card = C.length := List.toFinset_card_of_nodup hC.2.1
  have hcard3 : ({w, x, y} : Finset V).card ≤ 3 :=
    (Finset.card_insert_le ..).trans (by have := Finset.card_le_two (a := x) (b := y); omega)
  have hle := Finset.card_le_card hsubF
  have hlen3 : C.length = 3 := by have := hC.1; omega
  have hxC : x ∈ C := by
    by_contra hx
    have hsub2 : C.toFinset ⊆ ({w, y} : Finset V) := fun a ha ↦ by
      rcases hsub a (List.mem_toFinset.mp ha) with rfl | rfl | rfl
      · simp
      · exact (hx (List.mem_toFinset.mp ha)).elim
      · simp
    have h2 := (Finset.card_le_card hsub2).trans (Finset.card_le_two (a := w) (b := y))
    omega
  have hyC : y ∈ C := by
    by_contra hy
    have hsub2 : C.toFinset ⊆ ({w, x} : Finset V) := fun a ha ↦ by
      rcases hsub a (List.mem_toFinset.mp ha) with rfl | rfl | rfl
      · simp
      · simp
      · exact (hy (List.mem_toFinset.mp ha)).elim
    have h2 := (Finset.card_le_card hsub2).trans (Finset.card_le_two (a := w) (b := x))
    omega
  exact hnadj (adj_of_mem_triangle hC hlen3 hxC hyC hxy)

/-- In a minimal counterexample, any two simple cycles are joined by three pairwise
vertex-disjoint paths meeting each cycle only at their endpoints. -/
theorem exists_three_disjoint_paths_of_cycles {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {C₁ C₂ : List V} (hC₁ : IsCycleList G C₁) (hC₂ : IsCycleList G C₂) :
    ∃ (x₁ y₁ x₂ y₂ x₃ y₃ : V)
      (p₁ : G.Walk x₁ y₁) (p₂ : G.Walk x₂ y₂) (p₃ : G.Walk x₃ y₃),
      p₁.IsPath ∧ p₂.IsPath ∧ p₃.IsPath ∧
      x₁ ∈ C₁ ∧ y₁ ∈ C₂ ∧ x₂ ∈ C₁ ∧ y₂ ∈ C₂ ∧ x₃ ∈ C₁ ∧ y₃ ∈ C₂ ∧
      (∀ z ∈ p₁.support, (z ∈ C₁ → z = x₁) ∧ (z ∈ C₂ → z = y₁)) ∧
      (∀ z ∈ p₂.support, (z ∈ C₁ → z = x₂) ∧ (z ∈ C₂ → z = y₂)) ∧
      (∀ z ∈ p₃.support, (z ∈ C₁ → z = x₃) ∧ (z ∈ C₂ → z = y₃)) ∧
      (∀ z ∈ p₁.support, z ∉ p₂.support) ∧
      (∀ z ∈ p₂.support, z ∉ p₃.support) ∧
      (∀ z ∈ p₁.support, z ∉ p₃.support) := by
  classical
  let A : Set V := {v | v ∈ C₁}
  let B : Set V := {v | v ∈ C₂}
  have h2 := clTwoConnected hG
  have hsep : ∀ S : Set V, G.IsABSeparator A B S → 3 ≤ S.ncard := by
    intro S hS
    by_contra hlt
    have hSfin : S.Finite := Set.toFinite S
    have hle2 : S.ncard ≤ 2 := by omega
    by_cases hle1 : S.ncard ≤ 1
    · have hSenc : S.encard < 2 := by
        rw [← hSfin.cast_ncard_eq]
        exact_mod_cast (by omega : S.ncard < 2)
      obtain ⟨a, haC, haS⟩ := exists_mem_notMem_of_isCycleList_pair hC₁ hSfin.toFinset
        (by rw [← Set.ncard_eq_toFinset_card _ hSfin]; omega)
      obtain ⟨b, hbC, hbS⟩ := exists_mem_notMem_of_isCycleList_pair hC₂ hSfin.toFinset
        (by rw [← Set.ncard_eq_toFinset_card _ hSfin]; omega)
      have haS' : a ∉ S := fun h ↦ haS (hSfin.mem_toFinset.mpr h)
      have hbS' : b ∉ S := fun h ↦ hbS (hSfin.mem_toFinset.mpr h)
      obtain ⟨p⟩ := ((isVertexConnected_iff.mp h2).2 hSenc) ⟨a, haS'⟩ ⟨b, hbS'⟩
      obtain ⟨z, hz, hzS⟩ := hS haC hbC (liftInduceWalk p)
      exact liftInduceWalk_mem p hz hzS
    · have hcard2 : S.ncard = 2 := by omega
      obtain ⟨x, y, hxy, rfl⟩ := (Set.ncard_eq_two (s := S)).mp hcard2
      obtain ⟨a₀, ha₀C, ha₀S⟩ := exists_mem_notMem_of_isCycleList_pair hC₁ {x, y} Finset.card_le_two
      obtain ⟨b₀, hb₀C, hb₀S⟩ := exists_mem_notMem_of_isCycleList_pair hC₂ {x, y} Finset.card_le_two
      have ha₀' : a₀ ∉ ({x, y} : Set V) := by simpa using ha₀S
      have hb₀' : b₀ ∉ ({x, y} : Set V) := by simpa using hb₀S
      have hnot_reach : ∀ {a b : V} (ha : a ∈ C₁) (hb : b ∈ C₂)
          (ha' : a ∉ ({x, y} : Set V)) (hb' : b ∉ ({x, y} : Set V)),
          ¬ (G.induce ({x, y}ᶜ : Set V)).Reachable ⟨a, ha'⟩ ⟨b, hb'⟩ := fun ha hb ha' hb' ⟨p⟩ ↦ by
        obtain ⟨z, hz, hzS⟩ := hS ha hb (liftInduceWalk p)
        exact liftInduceWalk_mem p hz hzS
      have hcut : IsTwoCut G x y :=
        ⟨hxy, fun hc ↦ hnot_reach ha₀C hb₀C ha₀' hb₀' (hc.preconnected ⟨a₀, ha₀'⟩ ⟨b₀, hb₀'⟩)⟩
      have hnot_good := (isGoodCut_iff_adj_or_nontrivial hG hcut).not.mp (clNoGoodCut hG x y)
      push Not at hnot_good
      obtain ⟨hnadj, c₀, hc₀_lt⟩ := hnot_good
      rcases (Set.ncard_le_one_iff_eq (hs := Set.toFinite _)).mp (by omega :
          (compVerts G {x, y} c₀).ncard ≤ 1) with hemp | ⟨w, hw_eq⟩
      · exact ((compVerts_nonempty G {x, y} c₀).ne_empty hemp).elim
      · obtain ⟨d₁, d₂, hd12, hall⟩ := exists_unique_two_components_of_isTwoCut hG hcut
        have hcomp_ne : ∀ {a b : V} (ha : a ∈ C₁) (hb : b ∈ C₂)
            (ha' : a ∉ ({x, y} : Set V)) (hb' : b ∉ ({x, y} : Set V)),
            (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨a, ha'⟩ ≠
            (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨b, hb'⟩ :=
          fun ha hb ha' hb' heq ↦ hnot_reach ha hb ha' hb' (ConnectedComponent.exact heq)
        have hone_eq : ∀ {c a b : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent},
            a ≠ b → a = c ∨ b = c := fun {c a b} hab ↦ by
          rcases hall c with rfl | rfl <;> rcases hall a with rfl | rfl <;>
            rcases hall b with rfl | rfl <;> tauto
        rcases hone_eq (c := c₀) (hcomp_ne ha₀C hb₀C ha₀' hb₀') with ha_c0 | hb_c0
        · refine not_sub_three_of_isCycleList_not_adj (w := w) hC₁ hxy hnadj fun a haC ↦ ?_
          by_cases haS : a ∈ ({x, y} : Set V)
          · exact Or.inr haS
          · left
            have hne_ab := hcomp_ne haC hb₀C haS hb₀'
            have hne_b0 : (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨b₀, hb₀'⟩ ≠ c₀ := by
              rw [← ha_c0]; exact (hcomp_ne ha₀C hb₀C ha₀' hb₀').symm
            have ha_eq : (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨a, haS⟩ = c₀ :=
              (hone_eq (c := c₀) hne_ab).resolve_right hne_b0
            exact Set.mem_singleton_iff.mp (hw_eq ▸ (⟨haS, ha_eq⟩ : a ∈ compVerts G {x, y} c₀))
        · refine not_sub_three_of_isCycleList_not_adj (w := w) hC₂ hxy hnadj fun b hbC ↦ ?_
          by_cases hbS : b ∈ ({x, y} : Set V)
          · exact Or.inr hbS
          · left
            have hne_ab := (hcomp_ne ha₀C hbC ha₀' hbS).symm
            have hne_a0 : (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨a₀, ha₀'⟩ ≠ c₀ := by
              rw [← hb_c0]; exact hcomp_ne ha₀C hb₀C ha₀' hb₀'
            have hb_eq : (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨b, hbS⟩ = c₀ :=
              (hone_eq (c := c₀) hne_ab).resolve_right hne_a0
            exact Set.mem_singleton_iff.mp (hw_eq ▸ (⟨hbS, hb_eq⟩ : b ∈ compVerts G {x, y} c₀))
  obtain ⟨a, b, p, ha, hb, _, hdisj⟩ := exists_disjoint_paths_menger G A B 3 hsep
  obtain ⟨x₁, y₁, q₁, hx₁, hy₁, hq₁, hs₁, h1C⟩ := trim_walk_between (p 0) (ha 0) (hb 0)
  obtain ⟨x₂, y₂, q₂, hx₂, hy₂, hq₂, hs₂, h2C⟩ := trim_walk_between (p 1) (ha 1) (hb 1)
  obtain ⟨x₃, y₃, q₃, hx₃, hy₃, hq₃, hs₃, h3C⟩ := trim_walk_between (p 2) (ha 2) (hb 2)
  exact ⟨x₁, y₁, x₂, y₂, x₃, y₃, q₁, q₂, q₃, hq₁, hq₂, hq₃, hx₁, hy₁, hx₂, hy₂, hx₃, hy₃,
    h1C, h2C, h3C,
    fun z h1 h2 ↦ hdisj 0 1 (by decide) z (hs₁ z h1) (hs₂ z h2),
    fun z h2 h3 ↦ hdisj 1 2 (by decide) z (hs₂ z h2) (hs₃ z h3),
    fun z h1 h3 ↦ hdisj 0 2 (by decide) z (hs₁ z h1) (hs₃ z h3)⟩

/-- In a minimal counterexample, two triangles sharing a single vertex $x$ have their remaining
vertex pairs joined by two vertex-disjoint paths avoiding $x$. -/
theorem exists_two_disjoint_paths_of_one_vertex_triangles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {C₁ C₂ : List V} (hC₁ : IsCycleList G C₁) (hC₂ : IsCycleList G C₂)
    (hl₁ : C₁.length = 3) (hl₂ : C₂.length = 3)
    {x y₁ y₂ z₁ z₂ : V} (h1 : C₁.toFinset = {x, y₁, y₂}) (h2 : C₂.toFinset = {x, z₁, z₂})
    (hn1 : [x, y₁, y₂].Nodup) (hn2 : [x, z₁, z₂].Nodup) :
    ∃ (z₁' z₂' : V) (p₁ : G.Walk y₁ z₁') (p₂ : G.Walk y₂ z₂'),
      ((z₁' = z₁ ∧ z₂' = z₂) ∨ (z₁' = z₂ ∧ z₂' = z₁)) ∧
      p₁.IsPath ∧ p₂.IsPath ∧
      x ∉ p₁.support ∧ x ∉ p₂.support ∧
      (∀ w ∈ p₁.support, (w ∈ C₁ → w = y₁) ∧ (w ∈ C₂ → w = z₁')) ∧
      (∀ w ∈ p₂.support, (w ∈ C₁ → w = y₂) ∧ (w ∈ C₂ → w = z₂')) ∧
      (∀ w ∈ p₁.support, w ∉ p₂.support) := by
  classical
  obtain ⟨⟨hxy₁, hxy₂⟩, hy12⟩ := nodup_three_iff.mp hn1
  obtain ⟨⟨hxz₁, hxz₂⟩, hz12⟩ := nodup_three_iff.mp hn2
  have hxC₁ : x ∈ C₁ := List.mem_toFinset.mp (by rw [h1]; simp)
  have hy₁C₁ : y₁ ∈ C₁ := List.mem_toFinset.mp (by rw [h1]; simp)
  have hy₂C₁ : y₂ ∈ C₁ := List.mem_toFinset.mp (by rw [h1]; simp)
  have hxC₂ : x ∈ C₂ := List.mem_toFinset.mp (by rw [h2]; simp)
  have hz₁C₂ : z₁ ∈ C₂ := List.mem_toFinset.mp (by rw [h2]; simp)
  have hz₂C₂ : z₂ ∈ C₂ := List.mem_toFinset.mp (by rw [h2]; simp)
  have hGxy₁ : G.Adj x y₁ := adj_of_mem_triangle hC₁ hl₁ hxC₁ hy₁C₁ hxy₁
  have hGxy₂ : G.Adj x y₂ := adj_of_mem_triangle hC₁ hl₁ hxC₁ hy₂C₁ hxy₂
  have hGy12 : G.Adj y₁ y₂ := adj_of_mem_triangle hC₁ hl₁ hy₁C₁ hy₂C₁ hy12
  have hGxz₁ : G.Adj x z₁ := adj_of_mem_triangle hC₂ hl₂ hxC₂ hz₁C₂ hxz₁
  have hGxz₂ : G.Adj x z₂ := adj_of_mem_triangle hC₂ hl₂ hxC₂ hz₂C₂ hxz₂
  have hGz12 : G.Adj z₁ z₂ := adj_of_mem_triangle hC₂ hl₂ hz₁C₂ hz₂C₂ hz12
  let H := G.induce ({x}ᶜ : Set V)
  let y₁H : ({x}ᶜ : Set V) := ⟨y₁, hxy₁.symm⟩
  let y₂H : ({x}ᶜ : Set V) := ⟨y₂, hxy₂.symm⟩
  let z₁H : ({x}ᶜ : Set V) := ⟨z₁, hxz₁.symm⟩
  let z₂H : ({x}ᶜ : Set V) := ⟨z₂, hxz₂.symm⟩
  let A : Set ({x}ᶜ : Set V) := {y₁H, y₂H}
  let B : Set ({x}ᶜ : Set V) := {z₁H, z₂H}
  have h2conn := clTwoConnected hG
  have hsep : ∀ T : Set ({x}ᶜ : Set V), H.IsABSeparator A B T → 2 ≤ T.ncard := by
    intro T hT; by_contra hlt
    have hle1 : T.ncard ≤ 1 := by omega
    rcases (Set.ncard_le_one_iff_eq (hs := Set.toFinite T)).mp hle1 with rfl | ⟨⟨y, hyx⟩, rfl⟩
    · have hpre : H.Preconnected := (isVertexConnected_iff.mp h2conn).2 (by simp)
      obtain ⟨p⟩ := hpre y₁H z₁H
      exact (hT (Or.inl rfl) (Or.inl rfl) p).choose_spec.2
    · have hxy : x ≠ y := Ne.symm hyx
      have hex_a : ∃ a : ({x}ᶜ : Set V), a ∈ A ∧ a.1 ≠ y := by
        by_cases h : y₁ = y
        · exact ⟨y₂H, Or.inr rfl, fun h2 ↦ hy12 (h.trans h2.symm)⟩
        · exact ⟨y₁H, Or.inl rfl, h⟩
      have hex_b : ∃ b : ({x}ᶜ : Set V), b ∈ B ∧ b.1 ≠ y := by
        by_cases h : z₁ = y
        · exact ⟨z₂H, Or.inr rfl, fun h2 ↦ hz12 (h.trans h2.symm)⟩
        · exact ⟨z₁H, Or.inl rfl, h⟩
      obtain ⟨a, haA, hay⟩ := hex_a
      obtain ⟨b, hbB, hby⟩ := hex_b
      have hnot_reach : ∀ (u v : ({x}ᶜ : Set V)) (huA : u ∈ A) (hvB : v ∈ B)
          (hu : u.1 ∉ ({x, y} : Set V)) (hv : v.1 ∉ ({x, y} : Set V)),
          ¬ (G.induce ({x, y}ᶜ : Set V)).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ :=
        fun u v huA hvB hu hv ⟨p⟩ ↦ by
          let q : H.Walk u v := (liftInduceWalk p).induce ({x}ᶜ : Set V) fun w hw hwx ↦
            liftInduceWalk_mem p hw (Or.inl hwx)
          obtain ⟨w, hwq, hwy⟩ := hT huA hvB q
          have hwy_eq : w.1 = y := congrArg Subtype.val (Set.mem_singleton_iff.mp hwy)
          have hwp : w.1 ∈ (liftInduceWalk p).support := by
            have : w.1 ∈ (q.map (Embedding.induce ({x}ᶜ : Set V)).toHom).support := by
              rw [Walk.support_map]; exact List.mem_map.mpr ⟨w, hwq, rfl⟩
            simpa [q, Walk.map_induce] using this
          exact liftInduceWalk_mem p hwp (Or.inr hwy_eq)
      have haS : a.1 ∉ ({x, y} : Set V) := by
        rintro (h | h) <;> [exact a.2 h; exact hay h]
      have hbS : b.1 ∉ ({x, y} : Set V) := by
        rintro (h | h) <;> [exact b.2 h; exact hby h]
      have hcut : IsTwoCut G x y :=
        ⟨hxy, fun hc ↦ hnot_reach a b haA hbB haS hbS (hc.preconnected ⟨a.1, haS⟩ ⟨b.1, hbS⟩)⟩
      have hng := (isGoodCut_iff_adj_or_nontrivial hG hcut).not.mp (clNoGoodCut hG x y)
      push Not at hng
      obtain ⟨hnadj, c₀, hc₀_lt⟩ := hng
      have hy₁S : y₁ ∉ ({x, y} : Set V) := by
        rintro (h | h) <;> [exact hxy₁ h.symm; exact hnadj (h ▸ hGxy₁)]
      have hy₂S : y₂ ∉ ({x, y} : Set V) := by
        rintro (h | h) <;> [exact hxy₂ h.symm; exact hnadj (h ▸ hGxy₂)]
      have hz₁S : z₁ ∉ ({x, y} : Set V) := by
        rintro (h | h) <;> [exact hxz₁ h.symm; exact hnadj (h ▸ hGxz₁)]
      have hz₂S : z₂ ∉ ({x, y} : Set V) := by
        rintro (h | h) <;> [exact hxz₂ h.symm; exact hnadj (h ▸ hGxz₂)]
      let cy := (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨y₁, hy₁S⟩
      let cz := (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨z₁, hz₁S⟩
      have hcy_ge : 2 ≤ (compVerts G {x, y} cy).ncard := by
        have hsub : ({y₁, y₂} : Set V) ⊆ compVerts G {x, y} cy := by
          rintro v (hv | hv)
          · rw [hv]; exact ⟨hy₁S, rfl⟩
          · rw [hv]; exact ⟨hy₂S, ConnectedComponent.sound
              (Adj.reachable (show (G.induce ({x, y}ᶜ : Set V)).Adj ⟨y₁, hy₁S⟩ ⟨y₂, hy₂S⟩ from
                hGy12)).symm⟩
        have h2p : ({y₁, y₂} : Set V).ncard = 2 := Set.ncard_pair hy12
        rw [← h2p]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
      have hcz_ge : 2 ≤ (compVerts G {x, y} cz).ncard := by
        have hsub : ({z₁, z₂} : Set V) ⊆ compVerts G {x, y} cz := by
          rintro v (hv | hv)
          · rw [hv]; exact ⟨hz₁S, rfl⟩
          · rw [hv]; exact ⟨hz₂S, ConnectedComponent.sound
              (Adj.reachable (show (G.induce ({x, y}ᶜ : Set V)).Adj ⟨z₁, hz₁S⟩ ⟨z₂, hz₂S⟩ from
                hGz12)).symm⟩
        have h2p : ({z₁, z₂} : Set V).ncard = 2 := Set.ncard_pair hz12
        rw [← h2p]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
      have hcy_ne : cy ≠ c₀ := fun h ↦ by rw [h] at hcy_ge; omega
      have hcz_ne : cz ≠ c₀ := fun h ↦ by rw [h] at hcz_ge; omega
      obtain ⟨d₁, d₂, -, hall⟩ := exists_unique_two_components_of_isTwoCut hG hcut
      have hcyz : cy = cz := by
        rcases hall c₀ with rfl | rfl <;> rcases hall cy with h1' | h1' <;>
          rcases hall cz with h2' | h2'
        · exact (hcy_ne h1').elim
        · exact (hcy_ne h1').elim
        · exact (hcz_ne h2').elim
        · exact h1'.trans h2'.symm
        · exact h1'.trans h2'.symm
        · exact (hcz_ne h2').elim
        · exact (hcy_ne h1').elim
        · exact (hcy_ne h1').elim
      exact hnot_reach y₁H z₁H (Or.inl rfl) (Or.inl rfl) hy₁S hz₁S (ConnectedComponent.exact hcyz)
  obtain ⟨a, b, p, ha, hb, hp, hdisj⟩ := exists_disjoint_paths_menger H A B 2 hsep
  have ha01 : a 0 ≠ a 1 := fun h ↦ hdisj 0 1 (by decide) (a 0)
    (Walk.start_mem_support (p 0)) (by rw [h]; exact Walk.start_mem_support (p 1))
  have hb01 : b 0 ≠ b 1 := fun h ↦ hdisj 0 1 (by decide) (b 0)
    (Walk.end_mem_support (p 0)) (by rw [h]; exact Walk.end_mem_support (p 1))
  have hmk : ∀ (i j : Fin 2), i ≠ j → a i = y₁H → a j = y₂H →
      ∃ (z₁' z₂' : V) (p₁ : G.Walk y₁ z₁') (p₂ : G.Walk y₂ z₂'),
        ((z₁' = z₁ ∧ z₂' = z₂) ∨ (z₁' = z₂ ∧ z₂' = z₁)) ∧
        p₁.IsPath ∧ p₂.IsPath ∧ x ∉ p₁.support ∧ x ∉ p₂.support ∧
        (∀ w ∈ p₁.support, (w ∈ C₁ → w = y₁) ∧ (w ∈ C₂ → w = z₁')) ∧
        (∀ w ∈ p₂.support, (w ∈ C₁ → w = y₂) ∧ (w ∈ C₂ → w = z₂')) ∧
        (∀ w ∈ p₁.support, w ∉ p₂.support) := by
    intro i j hij hai haj
    let q₁_raw : G.Walk y₁ (b i).1 := (liftInduceWalk (p i)).copy (congrArg Subtype.val hai) rfl
    let q₂_raw : G.Walk y₂ (b j).1 := (liftInduceWalk (p j)).copy (congrArg Subtype.val haj) rfl
    have hbiC₂ : (b i).1 ∈ C₂ := (hb i).elim (fun h ↦ h ▸ hz₁C₂) (fun h ↦ h ▸ hz₂C₂)
    have hbjC₂ : (b j).1 ∈ C₂ := (hb j).elim (fun h ↦ h ▸ hz₁C₂) (fun h ↦ h ▸ hz₂C₂)
    obtain ⟨u₁, v₁, q₁, hu₁, hv₁, hq₁, hs₁, h1C⟩ :=
      trim_walk_between (A := {v | v ∈ C₁}) (B := {v | v ∈ C₂}) q₁_raw hy₁C₁ hbiC₂
    obtain ⟨u₂, v₂, q₂, hu₂, hv₂, hq₂, hs₂, h2C⟩ :=
      trim_walk_between (A := {v | v ∈ C₁}) (B := {v | v ∈ C₂}) q₂_raw hy₂C₁ hbjC₂
    have hq₁_raw_sub : ∀ w ∈ q₁_raw.support, ∃ hw : w ∉ ({x} : Set V), ⟨w, hw⟩ ∈ (p i).support := by
      intro w hw; rw [Walk.support_copy, liftInduceWalk_support, List.mem_map] at hw
      obtain ⟨⟨w', hw'⟩, hm, rfl⟩ := hw; exact ⟨hw', hm⟩
    have hq₂_raw_sub : ∀ w ∈ q₂_raw.support, ∃ hw : w ∉ ({x} : Set V), ⟨w, hw⟩ ∈ (p j).support := by
      intro w hw; rw [Walk.support_copy, liftInduceWalk_support, List.mem_map] at hw
      obtain ⟨⟨w', hw'⟩, hm, rfl⟩ := hw; exact ⟨hw', hm⟩
    have hqdisj : ∀ w ∈ q₁.support, w ∉ q₂.support := fun w hw1 hw2 ↦ by
      obtain ⟨hw, hm1⟩ := hq₁_raw_sub w (hs₁ w hw1)
      obtain ⟨_, hm2⟩ := hq₂_raw_sub w (hs₂ w hw2)
      exact hdisj i j hij ⟨w, hw⟩ hm1 hm2
    have hqx1 : x ∉ q₁.support := fun hx ↦ (hq₁_raw_sub x (hs₁ x hx)).1 rfl
    have hqx2 : x ∉ q₂.support := fun hx ↦ (hq₂_raw_sub x (hs₂ x hx)).1 rfl
    have hu1_eq : u₁ = y₁ := by
      have hm : u₁ ∈ ({x, y₁, y₂} : Finset V) := h1 ▸ List.mem_toFinset.mpr hu₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (hqx1 (h ▸ Walk.start_mem_support q₁)).elim
      · exact h
      · exfalso
        obtain ⟨hw, hm1⟩ := hq₁_raw_sub y₂ (hs₁ y₂ (h ▸ Walk.start_mem_support q₁))
        exact hdisj i j hij y₂H hm1 (by rw [← haj]; exact Walk.start_mem_support (p j))
    have hu2_eq : u₂ = y₂ := by
      have hm : u₂ ∈ ({x, y₁, y₂} : Finset V) := h1 ▸ List.mem_toFinset.mpr hu₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (hqx2 (h ▸ Walk.start_mem_support q₂)).elim
      · exfalso
        obtain ⟨hw, hm2⟩ := hq₂_raw_sub y₁ (hs₂ y₁ (h ▸ Walk.start_mem_support q₂))
        exact hdisj i j hij y₁H (by rw [← hai]; exact Walk.start_mem_support (p i)) hm2
      · exact h
    have hv1_ne_x : v₁ ≠ x := fun h ↦ hqx1 (h ▸ Walk.end_mem_support q₁)
    have hv2_ne_x : v₂ ≠ x := fun h ↦ hqx2 (h ▸ Walk.end_mem_support q₂)
    have hv12 : v₁ ≠ v₂ := fun h ↦ hqdisj v₁ (Walk.end_mem_support q₁)
      (h ▸ Walk.end_mem_support q₂)
    have hv1_mem : v₁ = z₁ ∨ v₁ = z₂ := by
      have hm : v₁ ∈ ({x, z₁, z₂} : Finset V) := h2 ▸ List.mem_toFinset.mpr hv₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left hv1_ne_x
    have hv2_mem : v₂ = z₁ ∨ v₂ = z₂ := by
      have hm : v₂ ∈ ({x, z₁, z₂} : Finset V) := h2 ▸ List.mem_toFinset.mpr hv₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left hv2_ne_x
    have hpair : (v₁ = z₁ ∧ v₂ = z₂) ∨ (v₁ = z₂ ∧ v₂ = z₁) := by
      rcases hv1_mem with rfl | rfl <;> rcases hv2_mem with rfl | rfl
      · exact (hv12 rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hv12 rfl).elim
    refine ⟨v₁, v₂, q₁.copy hu1_eq rfl, q₂.copy hu2_eq rfl, hpair,
      (Walk.isPath_copy ..).mpr hq₁, (Walk.isPath_copy ..).mpr hq₂,
      by simpa using hqx1, by simpa using hqx2, ?_, ?_, ?_⟩
    · intro w hw; rw [Walk.support_copy] at hw; subst hu1_eq; exact h1C w hw
    · intro w hw; rw [Walk.support_copy] at hw; subst hu2_eq; exact h2C w hw
    · intro w hw1 hw2; rw [Walk.support_copy] at hw1 hw2; exact hqdisj w hw1 hw2
  rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1' | h1'
  · exact (ha01 (h0.trans h1'.symm)).elim
  · exact hmk 0 1 (by decide) h0 h1'
  · exact hmk 1 0 (by decide) h1' h0
  · exact (ha01 (h0.trans h1'.symm)).elim

end MengerHelpers

/-! ### 3. Two-Connected No-Three-Common-Neighbors Obstruction -/

section PlanarThreeNeighbors

/-- **No 3 Common Neighbors (2-connected version)**: in a finite $2$-vertex-connected genus-zero
planar map `(G, R)`, two distinct components of `G - V(F)` cannot share three distinct neighbors on
a facial cycle `F = R.faceWalk d₀`. -/
theorem not_three_common_neighbors_of_twoConnected {V : Type*} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (h2 : G.IsVertexConnected 2) (d₀ : G.Dart)
    {C₁ C₂ : (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).ConnectedComponent} (hC : C₁ ≠ C₂)
    {i₁ i₂ i₃ : ℕ} (hi₁ : i₁ < (R.faceWalk d₀).length) (hi₂ : i₂ < (R.faceWalk d₀).length)
    (hi₃ : i₃ < (R.faceWalk d₀).length) (h12 : i₁ < i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (ha₁ : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₁ ∧
      G.Adj w.1 ((R.faceWalk d₀)[i₁]'hi₁))
    (ha₂ : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₁ ∧
      G.Adj w.1 ((R.faceWalk d₀)[i₂]'hi₂))
    (ha₃ : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₁ ∧
      G.Adj w.1 ((R.faceWalk d₀)[i₃]'hi₃))
    (hb₁ : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₂ ∧
      G.Adj w.1 ((R.faceWalk d₀)[i₁]'hi₁))
    (hb₂ : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₂ ∧
      G.Adj w.1 ((R.faceWalk d₀)[i₂]'hi₂))
    (hb₃ : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = C₂ ∧
      G.Adj w.1 ((R.faceWalk d₀)[i₃]'hi₃)) : False := by
  obtain ⟨hnd, hlen⟩ := hP.faceWalk_nodup_of_twoConnected h2 d₀
  have hcl : G.IsClosedSeqWalk (R.faceWalk d₀) :=
    R.isClosedSeqWalk_faceWalk (R.hasFiniteFace_of_finite d₀)
  let F := R.faceWalk d₀
  let S : Set V := {v | v ∈ F}
  let u₁ := F[i₁]'hi₁
  let u₂ := F[i₂]'hi₂
  let u₃ := F[i₃]'hi₃
  have hu12 : u₁ ≠ u₂ := fun h ↦ by have := hnd.getElem_inj_iff.mp h; omega
  have hu13 : u₁ ≠ u₃ := fun h ↦ h13 (hnd.getElem_inj_iff.mp h)
  have hu23 : u₂ ≠ u₃ := fun h ↦ h23 (hnd.getElem_inj_iff.mp h)
  obtain ⟨z, hz, π₁, π₂, π₃, _, hπ1_p, hπ2_p, hπ3_p, hπ1_ne, hπ2_ne, hπ3_ne,
      hπ1_C, hπ2_C, hπ3_C, hπ12, hπ13, hπ23⟩ :=
    exists_tripod_of_component (S := S) C₁ (List.getElem_mem hi₁) (List.getElem_mem hi₂)
      (List.getElem_mem hi₃) hu12 hu13 hu23 ha₁ ha₂ ha₃
  obtain ⟨w, hw, σ₁, σ₂, σ₃, _, hσ1_p, hσ2_p, hσ3_p, hσ1_ne, hσ2_ne, hσ3_ne,
      hσ1_C, hσ2_C, hσ3_C, hσ12, hσ13, hσ23⟩ :=
    exists_tripod_of_component (S := S) C₂ (List.getElem_mem hi₁) (List.getElem_mem hi₂)
      (List.getElem_mem hi₃) hu12 hu13 hu23 hb₁ hb₂ hb₃
  have hC12_disj : ∀ {x : V}, (∃ hx : x ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩ = C₁) →
      ¬ (∃ hx : x ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩ = C₂) :=
    fun ⟨_, h1⟩ ⟨_, h2⟩ ↦ hC (h1.symm.trans h2)
  have hsup_split : ∀ {a b : V} (q : G.Walk a b) {x : V},
      x ∈ q.support → x ∈ q.support.dropLast ∨ x = b := fun {a b} q x hx ↦ by
    have heq : q.support = q.support.dropLast ++ [b] := by
      conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil q)]
      rw [Walk.getLast_support]
    rwa [heq, List.mem_append, List.mem_singleton] at hx
  have hmem_head_or_tail : ∀ {a b : V} (q : G.Walk a b) {x : V},
      x ∈ q.support → x = a ∨ x ∈ q.support.tail := fun q x hx ↦ by
    rw [walk_support_eq_cons_tail q, List.mem_cons] at hx; exact hx
  let P₁ : G.Walk u₁ u₂ := π₁.reverse.append π₂
  let P₂ : G.Walk u₂ u₁ := σ₂.reverse.append σ₁
  have hP1_path : P₁.IsPath := isPath_append_of_support_inter hπ1_p.reverse hπ2_p fun x h1 h2 ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at h1
    exact (hmem_head_or_tail π₁ h1).resolve_right fun ht ↦ hπ12 x ht h2
  have hP2_path : P₂.IsPath := isPath_append_of_support_inter hσ2_p.reverse hσ1_p fun x h2 h1 ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at h2
    refine (hmem_head_or_tail σ₂ h2).resolve_right fun ht ↦ ?_
    rcases hmem_head_or_tail σ₁ h1 with rfl | ht1
    · have hnd2 := hσ2_p.support_nodup
      rw [walk_support_eq_cons_tail σ₂, List.nodup_cons] at hnd2
      exact hnd2.1 ht
    · exact hσ12 x ht1 (List.mem_of_mem_tail ht)
  have hP1_ne : P₁.darts ≠ [] := by simp [P₁, Walk.darts_append, Walk.darts_reverse, hπ1_ne]
  have hP2_ne : P₂.darts ≠ [] := by simp [P₂, Walk.darts_append, Walk.darts_reverse, hσ2_ne]
  have hP1_memC : ∀ x ∈ P₁.support, x = u₁ ∨ x = u₂ ∨
      ∃ hx : x ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩ = C₁ := fun x hx ↦ by
    rcases (Walk.mem_support_append_iff _ _).mp hx with h1 | h2
    · rw [Walk.support_reverse, List.mem_reverse] at h1
      rcases hsup_split π₁ h1 with hdl | rfl
      · exact Or.inr (Or.inr (hπ1_C x hdl))
      · exact Or.inl rfl
    · rcases hsup_split π₂ h2 with hdl | rfl
      · exact Or.inr (Or.inr (hπ2_C x hdl))
      · exact Or.inr (Or.inl rfl)
  have hP2_memC : ∀ x ∈ P₂.support, x = u₁ ∨ x = u₂ ∨
      ∃ hx : x ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩ = C₂ := fun x hx ↦ by
    rcases (Walk.mem_support_append_iff _ _).mp hx with h2 | h1
    · rw [Walk.support_reverse, List.mem_reverse] at h2
      rcases hsup_split σ₂ h2 with hdl | rfl
      · exact Or.inr (Or.inr (hσ2_C x hdl))
      · exact Or.inr (Or.inl rfl)
    · rcases hsup_split σ₁ h1 with hdl | rfl
      · exact Or.inr (Or.inr (hσ1_C x hdl))
      · exact Or.inl rfl
  have hP1_intC : ∀ x ∈ P₁.support.tail.dropLast,
      ∃ hx : x ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩ = C₁ := fun x hx ↦ by
    have ⟨h1, h2⟩ := ne_endpoints_of_mem_path_int hP1_path hx
    rcases hP1_memC x (List.mem_of_mem_tail (List.dropLast_subset _ hx)) with rfl | rfl | h
    · exact (h1 rfl).elim
    · exact (h2 rfl).elim
    · exact h
  have hP12_disj : ∀ x ∈ P₁.support.tail.dropLast, x ∉ P₂.support := fun x hx1 hx2 ↦ by
    have hC1 := hP1_intC x hx1
    rcases hP2_memC x hx2 with rfl | rfl | hC2
    · exact hC1.1 (List.getElem_mem hi₁)
    · exact hC1.1 (List.getElem_mem hi₂)
    · exact hC12_disj hC1 hC2
  let K := P₁.support.dropLast ++ P₂.support.dropLast
  obtain ⟨hK_cl, hK_nd⟩ :=
    isClosedSeqWalk_cycle_of_two_paths P₁ P₂ hP1_path hP2_path hP1_ne hP2_ne hP12_disj
  have hlen_pos : ∀ {a b : V} (q : G.Walk a b), q.darts ≠ [] → 1 ≤ q.length := fun q hq ↦ by
    rw [← Walk.length_darts]; exact List.length_pos_iff_ne_nil.mpr hq
  have hπ1_len := hlen_pos π₁ hπ1_ne; have hπ2_len := hlen_pos π₂ hπ2_ne
  have hσ1_len := hlen_pos σ₁ hσ1_ne; have hσ2_len := hlen_pos σ₂ hσ2_ne
  have hP1_dl : P₁.support.dropLast.length = π₁.length + π₂.length := by
    rw [List.length_dropLast, Walk.length_support, Walk.length_append, Walk.length_reverse]; omega
  have hP2_dl : P₂.support.dropLast.length = σ₂.length + σ₁.length := by
    rw [List.length_dropLast, Walk.length_support, Walk.length_append, Walk.length_reverse]; omega
  have hK_len_eq : K.length = π₁.length + π₂.length + σ₂.length + σ₁.length := by
    simp only [K, List.length_append, hP1_dl, hP2_dl]; omega
  have hK_len : 3 ≤ K.length := by omega
  let k₁ : ℕ := 0; let k₂ : ℕ := π₁.length
  let k₃ : ℕ := π₁.length + π₂.length; let k₄ : ℕ := π₁.length + π₂.length + σ₂.length
  have hk4_lt : k₄ < K.length := by omega
  have hK_at_k1 : K[k₁]'(by omega) = u₁ := by
    simp only [K, k₁]; rw [List.getElem_append_left (by omega), List.getElem_dropLast]
    rw [List.getElem_eq_iff, walk_support_eq_cons_tail P₁]; rfl
  have hK_at_k2 : K[k₂]'(by omega) = z := by
    simp only [K, k₂]; rw [List.getElem_append_left (by omega), List.getElem_dropLast]
    simp only [P₁, Walk.support_append]
    have hlt : π₁.length < π₁.reverse.support.length := by
      rw [Walk.length_support, Walk.length_reverse]; omega
    rw [List.getElem_append_left hlt]
    have hlast : π₁.reverse.support[π₁.length]'hlt =
        π₁.reverse.support.getLast (Walk.support_ne_nil _) := by
      rw [List.getLast_eq_getElem]; congr 1; rw [Walk.length_support, Walk.length_reverse]; omega
    rw [hlast, Walk.getLast_support]
  have hK_at_k3 : K[k₃]'(by omega) = u₂ := by
    simp only [K, k₃]; rw [List.getElem_append_right (by omega), List.getElem_dropLast]
    have h0 : π₁.length + π₂.length - P₁.support.dropLast.length = 0 := by omega
    simp only [h0]; rw [List.getElem_eq_iff, walk_support_eq_cons_tail P₂]; rfl
  have hK_at_k4 : K[k₄]'hk4_lt = w := by
    simp only [K, k₄]; rw [List.getElem_append_right (by omega), List.getElem_dropLast]
    have h0 : π₁.length + π₂.length + σ₂.length - P₁.support.dropLast.length = σ₂.length := by omega
    simp only [h0, P₂, Walk.support_append]
    have hlt : σ₂.length < σ₂.reverse.support.length := by
      rw [Walk.length_support, Walk.length_reverse]; omega
    rw [List.getElem_append_left hlt]
    have hlast : σ₂.reverse.support[σ₂.length]'hlt =
        σ₂.reverse.support.getLast (Walk.support_ne_nil _) := by
      rw [List.getLast_eq_getElem]; congr 1; rw [Walk.length_support, Walk.length_reverse]; omega
    rw [hlast, Walk.getLast_support]
  have hK_mem_F : ∀ x ∈ K, x ∈ F → x = u₁ ∨ x = u₂ := fun x hxK hxF ↦ by
    rcases List.mem_append.mp hxK with hx1 | hx2
    · rcases hP1_memC x (List.dropLast_subset _ hx1) with rfl | rfl | hC1
      exacts [Or.inl rfl, Or.inr rfl, (hC1.1 hxF).elim]
    · rcases hP2_memC x (List.dropLast_subset _ hx2) with rfl | rfl | hC2
      exacts [Or.inl rfl, Or.inr rfl, (hC2.1 hxF).elim]
  have hu3_notK : u₃ ∉ K := fun hu3K ↦
    (hK_mem_F u₃ hu3K (List.getElem_mem hi₃)).elim (fun h ↦ hu13 h.symm) (fun h ↦ hu23 h.symm)
  have hF_disj_K : ∀ e ∈ cycleEdgeSet F, e ∉ cycleEdgeSet K := by
    rintro e heF ⟨⟨a, b⟩, ⟨m, hm, hp⟩, rfl⟩
    have ha_eq : a = K[m]'hm := congrArg Prod.fst hp
    have hb_eq : b = K[(m + 1) % K.length]'(Nat.mod_lt _ (by omega)) := congrArg Prod.snd hp
    have hboth := mem_of_mem_cycleEdgeSet heF
    have hm_is : m = k₁ ∨ m = k₃ := (hK_mem_F a (ha_eq ▸ List.getElem_mem hm) hboth.1).imp
      (fun h ↦ hK_nd.getElem_inj_iff.mp (ha_eq.symm.trans (h.trans hK_at_k1.symm)))
      (fun h ↦ hK_nd.getElem_inj_iff.mp (ha_eq.symm.trans (h.trans hK_at_k3.symm)))
    have hm1_is : (m + 1) % K.length = k₁ ∨ (m + 1) % K.length = k₃ :=
      (hK_mem_F b (hb_eq ▸ List.getElem_mem (Nat.mod_lt _ (by omega))) hboth.2).imp
        (fun h ↦ hK_nd.getElem_inj_iff.mp (hb_eq.symm.trans (h.trans hK_at_k1.symm)))
        (fun h ↦ hK_nd.getElem_inj_iff.mp (hb_eq.symm.trans (h.trans hK_at_k3.symm)))
    rcases hm_is with rfl | rfl
    · rw [Nat.mod_eq_of_lt (by omega)] at hm1_is; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hm1_is; omega
  obtain ⟨χ, hχ⟩ := hP.exists_cycle_side hK_cl hK_nd hK_len
  have hF_fwd_col : ∀ k : ℕ, χ ((R.facePerm ^ k) d₀) = χ d₀ := fun k ↦ by
    induction k with | zero => rfl | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hχ.1, ih]
  have hF_dart_eq : ∀ {d : G.Dart} {m : ℕ} (hm : m < F.length),
      d.toProd = (F[m]'hm, F[(m + 1) % F.length]'(Nat.mod_lt _ (by omega))) →
      d = (R.facePerm ^ m) d₀ := fun {d m} hm hp ↦ by
    apply Dart.ext _ _; apply Prod.ext
    · exact (congrArg Prod.fst hp).trans (R.getElem_faceWalk d₀ hm)
    · rcases facePerm_pow_mem_cycleOrderedPairs R d₀ hm with ⟨j, hj, hpj⟩
      have hjm : j = m := hnd.getElem_inj_iff.mp
        ((congrArg Prod.fst hpj).symm.trans (R.getElem_faceWalk d₀ hm).symm)
      subst hjm; exact (congrArg Prod.snd hp).trans (congrArg Prod.snd hpj).symm
  have hF_edge_col : ∀ d : G.Dart, d.edge ∈ cycleEdgeSet F → χ d = χ d₀ := fun d hd ↦ by
    rcases (dart_edge_mem_cycleEdgeSet_iff d).mp hd with ⟨m, hm, hp⟩ | ⟨m, hm, hp⟩
    · rw [hF_dart_eq hm hp, hF_fwd_col]
    · rw [← hχ.2.1 d (hF_disj_K d.edge hd), hF_dart_eq hm hp, hF_fwd_col]
  obtain ⟨P_raw, hPraw_ne, hPraw_path, hPraw_int, hPraw_edges⟩ :=
    exists_cycle_arc_avoiding hcl hnd hlen hi₁ hi₂ hi₃ h12 h13.symm h23.symm
  let P_arc : G.Walk (K[k₁]'(by omega)) (K[k₃]'(by omega)) :=
    P_raw.copy hK_at_k1.symm hK_at_k3.symm
  have hParc_ne : P_arc.darts ≠ [] := by simpa [P_arc] using hPraw_ne
  have hParc_path : P_arc.IsPath := (Walk.isPath_copy ..).mpr hPraw_path
  have hParc_edges : ∀ e ∈ P_arc.edges, e ∉ cycleEdgeSet K := fun e he ↦
    hF_disj_K e (hPraw_edges e (by rwa [Walk.edges_copy] at he))
  have hParc_int : ∀ x ∈ P_arc.support.tail.dropLast, x ∉ K := fun x hx hxK ↦ by
    rw [Walk.support_copy] at hx; obtain ⟨hxF, hxu1, hxu2, _⟩ := hPraw_int x hx
    exact (hK_mem_F x hxK hxF).elim hxu1 hxu2
  have hParc_col : χ (P_arc.darts.head hParc_ne) = χ d₀ :=
    hF_edge_col _ (hPraw_edges _ (by
      have := walk_head_darts_edge_mem P_arc hParc_ne; rwa [Walk.edges_copy] at this))
  let Q_raw : G.Walk z w := π₃.append σ₃.reverse
  have hQraw_path : Q_raw.IsPath :=
    isPath_append_of_support_inter hπ3_p hσ3_p.reverse fun x h1 h2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at h2
      rcases hsup_split π₃ h1 with hdl1 | rfl
      · rcases hsup_split σ₃ h2 with hdl2 | rfl
        · exact (hC12_disj (hπ3_C x hdl1) (hσ3_C x hdl2)).elim
        · exact ((hπ3_C u₃ hdl1).1 (List.getElem_mem hi₃)).elim
      · rfl
  have hQraw_ne : Q_raw.darts ≠ [] := by simp [Q_raw, Walk.darts_append, hπ3_ne]
  let Q_mid : G.Walk (K[k₂]'(by omega)) (K[k₄]'hk4_lt) :=
    Q_raw.copy hK_at_k2.symm hK_at_k4.symm
  have hQmid_ne : Q_mid.darts ≠ [] := by simpa [Q_mid] using hQraw_ne
  have hQmid_path : Q_mid.IsPath := (Walk.isPath_copy ..).mpr hQraw_path
  have hπ3_tail_notK : ∀ x ∈ π₃.support.tail, x ∉ K := fun x hx hxK ↦ by
    rcases hsup_split π₃ (List.mem_of_mem_tail hx) with hdl | rfl
    · have hC1 := hπ3_C x hdl
      rcases List.mem_append.mp hxK with hx1 | hx2
      · rcases (Walk.mem_support_append_iff _ _).mp (List.dropLast_subset _ hx1) with h1 | h2
        · rw [Walk.support_reverse, List.mem_reverse] at h1
          rcases hmem_head_or_tail π₁ h1 with rfl | h1'
          · exact (List.nodup_cons.mp (walk_support_eq_cons_tail π₃ ▸ hπ3_p.support_nodup)).1 hx
          · exact hπ13 x h1' (List.mem_of_mem_tail hx)
        · exact hπ23 x (hmem_head_or_tail π₂ h2 |>.resolve_left fun h ↦
            (List.nodup_cons.mp (walk_support_eq_cons_tail π₃ ▸ hπ3_p.support_nodup)).1
              (h ▸ hx)) (List.mem_of_mem_tail hx)
      · rcases hP2_memC x (List.dropLast_subset _ hx2) with rfl | rfl | hC2
        exacts [hC1.1 (List.getElem_mem hi₁), hC1.1 (List.getElem_mem hi₂), hC12_disj hC1 hC2]
    · exact hu3_notK hxK
  have hσ3_tail_notK : ∀ x ∈ σ₃.support.tail, x ∉ K := fun x hx hxK ↦ by
    rcases hsup_split σ₃ (List.mem_of_mem_tail hx) with hdl | rfl
    · have hC2 := hσ3_C x hdl
      rcases List.mem_append.mp hxK with hx1 | hx2
      · rcases hP1_memC x (List.dropLast_subset _ hx1) with rfl | rfl | hC1
        exacts [hC2.1 (List.getElem_mem hi₁), hC2.1 (List.getElem_mem hi₂), hC12_disj hC1 hC2]
      · rcases (Walk.mem_support_append_iff _ _).mp (List.dropLast_subset _ hx2) with h2 | h1
        · rw [Walk.support_reverse, List.mem_reverse] at h2
          rcases hmem_head_or_tail σ₂ h2 with rfl | h2'
          · exact (List.nodup_cons.mp (walk_support_eq_cons_tail σ₃ ▸ hσ3_p.support_nodup)).1 hx
          · exact hσ23 x h2' (List.mem_of_mem_tail hx)
        · exact hσ13 x (hmem_head_or_tail σ₁ h1 |>.resolve_left fun h ↦
            (List.nodup_cons.mp (walk_support_eq_cons_tail σ₃ ▸ hσ3_p.support_nodup)).1
              (h ▸ hx)) (List.mem_of_mem_tail hx)
    · exact hu3_notK hxK
  have hQmid_int : ∀ x ∈ Q_mid.support.tail.dropLast, x ∉ K := fun x hx ↦ by
    rw [Walk.support_copy] at hx
    have ⟨hxz, hxw⟩ := ne_endpoints_of_mem_path_int hQraw_path hx
    rcases (Walk.mem_support_append_iff _ _).mp
        (List.mem_of_mem_tail (List.dropLast_subset _ hx)) with h1 | h2
    · exact hπ3_tail_notK x ((hmem_head_or_tail π₃ h1).resolve_left hxz)
    · rw [Walk.support_reverse, List.mem_reverse] at h2
      exact hσ3_tail_notK x ((hmem_head_or_tail σ₃ h2).resolve_left hxw)
  have hQmid_len2 : 2 ≤ Q_mid.length := by
    rw [Walk.length_copy, Walk.length_append, Walk.length_reverse]
    have := hlen_pos π₃ hπ3_ne; have := hlen_pos σ₃ hσ3_ne; omega
  have hQmid_edges : ∀ e ∈ Q_mid.edges, e ∉ cycleEdgeSet K := fun e he hmem ↦ by
    obtain ⟨x, hxe, hxint⟩ := exists_int_mem_of_mem_edges_of_two_le Q_mid he hQmid_len2
    induction e using Sym2.ind with
    | _ a b =>
      have hboth := mem_of_mem_cycleEdgeSet hmem
      exact (Sym2.mem_iff.mp hxe).elim (fun h ↦ hQmid_int _ hxint (h ▸ hboth.1))
        (fun h ↦ hQmid_int _ hxint (h ▸ hboth.2))
  have hπ3_edges : ∀ e ∈ π₃.edges, e ∉ cycleEdgeSet K := fun e he ↦
    hQmid_edges e (by rw [Walk.edges_copy, Walk.edges_append]; exact List.mem_append_left _ he)
  have hQmid_col : χ (Q_mid.darts.head hQmid_ne) = χ d₀ := by
    have hhd : Q_mid.darts.head hQmid_ne = π₃.darts.head hπ3_ne := by
      simp only [Q_mid, Q_raw, Walk.darts_copy, Walk.darts_append,
        List.head_append_of_ne_nil hπ3_ne]
    rw [hhd, hχ.eq_last_dart_of_walk π₃ hπ3_ne hπ3_edges (fun x hx ↦
      hπ3_tail_notK x (List.dropLast_subset _ hx))]
    have hlast_snd : ∀ {a b : V} (q : G.Walk a b) (hq : q.darts ≠ []),
        (q.darts.getLast hq).snd = b := by
      intro a b q; induction q with
      | nil => intro hq; exact (hq rfl).elim
      | cons _ r ih => intro hq; cases r with | nil => rfl | cons _ _ => exact ih (by simp)
    have hlast_fst : (π₃.darts.getLast hπ3_ne).symm.fst = ((R.facePerm ^ i₃) d₀).fst :=
      (hlast_snd π₃ hπ3_ne).trans (R.getElem_faceWalk d₀ hi₃)
    have hnotK' : (π₃.darts.getLast hπ3_ne).symm.fst ∉ K := by
      rw [hlast_fst, ← R.getElem_faceWalk d₀ hi₃]; exact hu3_notK
    rw [hχ.eq_of_fst_eq_of_not_mem hlast_fst hnotK', hF_fwd_col]
  have hdisj_PQ : ∀ x ∈ P_arc.support.tail.dropLast, x ∉ Q_mid.support := fun x hx hxQ ↦ by
    rw [Walk.support_copy] at hx hxQ; obtain ⟨hxF, _, _, hxu3⟩ := hPraw_int x hx
    rcases (Walk.mem_support_append_iff _ _).mp hxQ with h1 | h2
    · exact (hsup_split π₃ h1).elim (fun hdl ↦ (hπ3_C x hdl).1 hxF) hxu3
    · rw [Walk.support_reverse, List.mem_reverse] at h2
      exact (hsup_split σ₃ h2).elim (fun hdl ↦ (hσ3_C x hdl).1 hxF) hxu3
  exact hP.not_same_side_crossing_paths hK_cl hK_nd hK_len hχ
    (show k₁ < k₂ by omega) (show k₂ < k₃ by omega) (show k₃ < k₄ by omega) hk4_lt
    P_arc hParc_path hParc_ne hParc_edges hParc_int
    Q_mid hQmid_path hQmid_ne hQmid_edges hQmid_int hdisj_PQ
    (hParc_col.trans hQmid_col.symm)

end PlanarThreeNeighbors

/-! ### 4. Claim 7: Face Chordlessness and Face Intersections -/

section ClaimSeven

/-- Every face of a minimal counterexample is chordless (`main.tex` line 563). -/
theorem faceWalk_no_chord {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G)
    {R : G.RotationScheme} (hP : IsPlanarMap R) (d : G.Dart)
    {u v : V} (hu : u ∈ R.faceWalk d) (hv : v ∈ R.faceWalk d) (hadj : G.Adj u v) :
    s(u, v) ∈ cycleEdgeSet (R.faceWalk d) := by
  by_contra hnot
  have h2 := clTwoConnected hG
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hne : i ≠ j := fun h ↦ hadj.ne (by subst h; rfl)
  have hcut_of : ∀ {a b : ℕ} (ha : a < (R.faceWalk d).length) (hb : b < (R.faceWalk d).length),
      a < b → G.Adj ((R.faceWalk d)[a]'ha) ((R.faceWalk d)[b]'hb) →
      s((R.faceWalk d)[a]'ha, (R.faceWalk d)[b]'hb) ∉ cycleEdgeSet (R.faceWalk d) → False := by
    intro a b ha hb hab hadj' hnot'
    obtain ⟨x, y, hx, hy, hnr⟩ := exists_twoCut_of_faceWalk_chord hP h2 d ha hb hab hnot' hadj'
    have hcut : IsTwoCut G ((R.faceWalk d)[a]'ha) ((R.faceWalk d)[b]'hb) :=
      ⟨hadj'.ne, fun hc ↦ hnr (hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩)⟩
    exact clNoGoodCut hG _ _ ((isGoodCut_iff_adj_or_nontrivial hG hcut).mpr (Or.inl hadj'))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcut_of hi hj hlt hadj hnot
  · exact hcut_of hj hi hgt hadj.symm (by rwa [Sym2.eq_swap])

private lemma cycleEdgeSet_mem_of_degree_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : List V} (hL : IsCycleList G L)
    {u u₁ u₂ : V} (huL : u ∈ L) (hdeg : G.degree u = 2) (h12 : u₁ ≠ u₂)
    (h1 : G.Adj u u₁) (h2 : G.Adj u u₂) :
    s(u₁, u) ∈ cycleEdgeSet L ∧ s(u, u₂) ∈ cycleEdgeSet L := by
  classical
  have hnb := neighborFinset_eq_pair_of_degree_two hdeg h12 h1 h2
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huL
  let kn := (i + 1) % L.length
  let kp := (i + L.length - 1) % L.length
  have hkn : kn < L.length := Nat.mod_lt _ hL.pos_length
  have hkp : kp < L.length := Nat.mod_lt _ hL.pos_length
  have hmod_kp : (kp + 1) % L.length = i := by
    have h3 := hL.1
    by_cases h0 : i = 0
    · subst h0
      have hkp_eq : kp = L.length - 1 := by
        dsimp only [kp]; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hkp_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
    · have hkp_eq : kp = i - 1 := by
        dsimp only [kp]
        rw [show i + L.length - 1 = (i - 1) + L.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hkp_eq, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
  have hadj_n : G.Adj (L[i]'hi) (L[kn]'hkn) := hL.2.2 i hi
  have hadj_p : G.Adj (L[i]'hi) (L[kp]'hkp) := by
    have hkp_adj := hL.2.2 kp hkp
    simp only [hmod_kp] at hkp_adj
    exact hkp_adj.symm
  have hne_np : L[kn]'hkn ≠ L[kp]'hkp := fun h ↦ by
    have heq := hL.getElem_inj hkn hkp h
    have h3 := hL.1
    dsimp only [kn, kp] at heq
    by_cases h0 : i = 0
    · subst h0; rw [zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
      omega
    · by_cases hlast : i + 1 < L.length
      · rw [Nat.mod_eq_of_lt hlast,
          show i + L.length - 1 = (i - 1) + L.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at heq
        omega
      · rw [show i + 1 = L.length by omega, Nat.mod_self,
          show i + L.length - 1 = (i - 1) + L.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at heq
        omega
  have hn_mem : L[kn]'hkn = u₁ ∨ L[kn]'hkn = u₂ := by
    have := (mem_neighborFinset G _ _).mpr hadj_n; rw [hnb] at this; simpa using this
  have hp_mem : L[kp]'hkp = u₁ ∨ L[kp]'hkp = u₂ := by
    have := (mem_neighborFinset G _ _).mpr hadj_p; rw [hnb] at this; simpa using this
  have hen : s(L[i]'hi, L[kn]'hkn) ∈ cycleEdgeSet L :=
    ⟨(L[i]'hi, L[kn]'hkn), ⟨i, hi, rfl⟩, rfl⟩
  have hep : s(L[kp]'hkp, L[i]'hi) ∈ cycleEdgeSet L :=
    ⟨(L[kp]'hkp, L[i]'hi), ⟨kp, hkp, Prod.ext rfl (by simp [hmod_kp])⟩, rfl⟩
  rcases hn_mem with hn | hn <;> rcases hp_mem with hp | hp
  · exact (hne_np (hn.trans hp.symm)).elim
  · rw [hn] at hen; rw [hp] at hep
    exact ⟨by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩
  · rw [hn] at hen; rw [hp] at hep; exact ⟨hep, hen⟩
  · exact (hne_np (hn.trans hp.symm)).elim

private lemma length_eq_three_of_triangle_in_cycleEdgeSet {V : Type*} {L : List V}
    (hnd : L.Nodup) (hlen : 3 ≤ L.length) {u₁ u₂ u₃ : V}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hu₁ : u₁ ∈ L) (hu₂ : u₂ ∈ L) (hu₃ : u₃ ∈ L)
    (e12 : s(u₁, u₂) ∈ cycleEdgeSet L) (e13 : s(u₁, u₃) ∈ cycleEdgeSet L)
    (e23 : s(u₂, u₃) ∈ cycleEdgeSet L) : L.length = 3 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu₂
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu₃
  have hij : i ≠ j := fun h ↦ h12 (by subst h; rfl)
  have hik : i ≠ k := fun h ↦ h13 (by subst h; rfl)
  have hjk : j ≠ k := fun h ↦ h23 (by subst h; rfl)
  have c12 := (mem_cycleEdgeSet_getElem_iff hnd hlen hi hj).mp e12
  have c13 := (mem_cycleEdgeSet_getElem_iff hnd hlen hi hk).mp e13
  have c23 := (mem_cycleEdgeSet_getElem_iff hnd hlen hj hk).mp e23
  have hmod_step : ∀ {a b c : ℕ}, a < L.length → b < L.length → c < L.length →
      (a + 1) % L.length = b → (b + 1) % L.length = c → (c + 1) % L.length = a →
      L.length = 3 := fun {a b c} ha hb hc h1 h2 h3 ↦ by
    have h2' : (a + 2) % L.length = c := by
      rw [show a + 2 = (a + 1) + 1 by omega, ← Nat.mod_add_mod, h1, h2]
    have ha3 : (a + 3) % L.length = a := by
      rw [show a + 3 = (a + 2) + 1 by omega, ← Nat.mod_add_mod, h2', h3]
    have hdiv : L.length ∣ 3 := by
      have hEq := (Nat.modEq_iff_dvd' (by omega : a ≤ a + 3)).mp
        (ha3.trans (Nat.mod_eq_of_lt ha).symm).symm
      simpa [Nat.add_sub_cancel_left] using hEq
    have hle := Nat.le_of_dvd (by omega) hdiv
    omega
  have hmod_inj : ∀ {a b : ℕ}, a < L.length → b < L.length →
      (a + 1) % L.length = (b + 1) % L.length → a = b := fun {a b} ha hb h ↦ by
    by_cases h1 : a + 1 < L.length <;> by_cases h2 : b + 1 < L.length
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
    · rw [Nat.mod_eq_of_lt h1, show b + 1 = L.length by omega, Nat.mod_self] at h; omega
    · rw [show a + 1 = L.length by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
    · omega
  rcases c12 with h1 | h1 <;> rcases c13 with h2 | h2 <;> rcases c23 with h3 | h3
  · exact (hjk (h1.symm.trans h2)).elim
  · exact (hjk (h1.symm.trans h2)).elim
  · exact hmod_step hi hj hk h1 h3 h2
  · exact (hij (h2.symm.trans h3)).elim
  · exact (hik (h1.symm.trans h3)).elim
  · exact hmod_step hi hk hj h2 h3 h1
  · exact (hjk (hmod_inj hj hk (h1.trans h2.symm))).elim
  · exact (hjk (hmod_inj hj hk (h1.trans h2.symm))).elim

private lemma exists_p3_of_nonconsec_common {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {R : G.RotationScheme} (hP : IsPlanarMap R)
    {d₁ d₂ : G.Dart} (hne_face : ¬ R.facePerm.SameCycle d₁ d₂)
    {u₁ u₂ : V} (hu₁₁ : u₁ ∈ R.faceWalk d₁) (hu₂₁ : u₂ ∈ R.faceWalk d₁)
    (hu₁₂ : u₁ ∈ R.faceWalk d₂) (hu₂₂ : u₂ ∈ R.faceWalk d₂)
    (hne : u₁ ≠ u₂) (hnc₁ : s(u₁, u₂) ∉ cycleEdgeSet (R.faceWalk d₁)) :
    ∃ u : V, [u₁, u, u₂].Nodup ∧ u ∈ R.faceWalk d₁ ∧ u ∈ R.faceWalk d₂ ∧
      G.degree u = 2 ∧ G.Adj u₁ u ∧ G.Adj u u₂ ∧
      s(u₁, u) ∈ cycleEdgeSet (R.faceWalk d₁) ∧ s(u, u₂) ∈ cycleEdgeSet (R.faceWalk d₁) ∧
      s(u₁, u) ∈ cycleEdgeSet (R.faceWalk d₂) ∧ s(u, u₂) ∈ cycleEdgeSet (R.faceWalk d₂) := by
  classical
  have h2 := clTwoConnected hG
  have hnadj : ¬ G.Adj u₁ u₂ := fun hadj ↦ hnc₁ (faceWalk_no_chord hG hP d₁ hu₁₁ hu₂₁ hadj)
  have hnc₂ : s(u₁, u₂) ∉ cycleEdgeSet (R.faceWalk d₂) := fun hmem ↦
    let ⟨hnd₂, hlen₂⟩ := hP.faceWalk_nodup_of_twoConnected h2 d₂
    hnadj (cycleEdgeSet_subset_edgeSet (R.isClosedSeqWalk_faceWalk (R.hasFiniteFace_of_finite d₂))
      hnd₂ hlen₂ hmem)
  obtain ⟨a₁, b₁, ha₁S, hb₁S, ha₁F, hb₁F, -, -, hnr₁⟩ :=
    exists_twoCut_of_distinct_faces_nonadj hP h2 hne_face hu₁₁ hu₂₁ hu₁₂ hu₂₂ hne hnc₁ hnadj
  obtain ⟨a₂, b₂, ha₂S, hb₂S, ha₂F, hb₂F, -, -, hnr₂⟩ :=
    exists_twoCut_of_distinct_faces_nonadj hP h2 (fun h ↦ hne_face h.symm)
      hu₁₂ hu₂₂ hu₁₁ hu₂₁ hne hnc₂ hnadj
  have hcut : IsTwoCut G u₁ u₂ := ⟨hne, fun hc ↦ hnr₁ (hc.preconnected ⟨a₁, ha₁S⟩ ⟨b₁, hb₁S⟩)⟩
  have hng := (isGoodCut_iff_adj_or_nontrivial hG hcut).not.mp (clNoGoodCut hG u₁ u₂)
  push Not at hng
  obtain ⟨-, c₀, hc₀_lt⟩ := hng
  rcases (Set.ncard_le_one_iff_eq (hs := Set.toFinite _)).mp (by omega :
      (compVerts G {u₁, u₂} c₀).ncard ≤ 1) with hemp | ⟨u, hu_eq⟩
  · exact ((compVerts_nonempty G {u₁, u₂} c₀).ne_empty hemp).elim
  · have hu_mem : u ∈ compVerts G {u₁, u₂} c₀ := hu_eq ▸ Set.mem_singleton u
    have huS : u ∉ ({u₁, u₂} : Set V) := hu_mem.1
    obtain ⟨v₁, hv₁, h1⟩ := exists_adj_mem_compVerts_left h2 hne c₀
    obtain ⟨v₂, hv₂, h2'⟩ := exists_adj_mem_compVerts_right h2 hne c₀
    have hv1_eq : v₁ = u := Set.mem_singleton_iff.mp (hu_eq ▸ hv₁)
    have hv2_eq : v₂ = u := Set.mem_singleton_iff.mp (hu_eq ▸ hv₂)
    rw [hv1_eq] at h1; rw [hv2_eq] at h2'
    have hnb : G.neighborFinset u = {u₁, u₂} := by
      ext v; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun huv ↦ ?_, fun hv ↦ hv.elim (· ▸ h1.symm) (· ▸ h2'.symm)⟩
      rcases mem_compVerts_or_mem_of_adj hu_mem huv with hvc | hvS
      · exact (huv.ne (Set.mem_singleton_iff.mp (hu_eq ▸ hvc)).symm).elim
      · exact hvS
    have hdeg : G.degree u = 2 := by
      rw [← card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]
    obtain ⟨d₁c, d₂c, -, hall⟩ := exists_unique_two_components_of_isTwoCut hG hcut
    have hone_c0 : ∀ {a b : V} (ha : a ∉ ({u₁, u₂} : Set V)) (hb : b ∉ ({u₁, u₂} : Set V)),
        ¬ (G.induce ({u₁, u₂}ᶜ : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ → a = u ∨ b = u := by
      intro a b ha hb hnr
      have hne_c : (G.induce ({u₁, u₂}ᶜ : Set V)).connectedComponentMk ⟨a, ha⟩ ≠
          (G.induce ({u₁, u₂}ᶜ : Set V)).connectedComponentMk ⟨b, hb⟩ :=
        fun h ↦ hnr (ConnectedComponent.exact h)
      have hor : (G.induce ({u₁, u₂}ᶜ : Set V)).connectedComponentMk ⟨a, ha⟩ = c₀ ∨
          (G.induce ({u₁, u₂}ᶜ : Set V)).connectedComponentMk ⟨b, hb⟩ = c₀ := by
        rcases hall c₀ with rfl | rfl <;>
          rcases hall ((G.induce ({u₁, u₂}ᶜ : Set V)).connectedComponentMk ⟨a, ha⟩) with h1 | h1 <;>
          rcases hall ((G.induce ({u₁, u₂}ᶜ : Set V)).connectedComponentMk ⟨b, hb⟩) with h2 | h2
        · exact Or.inl h1
        · exact Or.inl h1
        · exact Or.inr h2
        · exact (hne_c (h1.trans h2.symm)).elim
        · exact (hne_c (h1.trans h2.symm)).elim
        · exact Or.inr h2
        · exact Or.inl h1
        · exact Or.inl h1
      exact hor.imp
        (fun h ↦ Set.mem_singleton_iff.mp (hu_eq ▸ (⟨ha, h⟩ : a ∈ compVerts G {u₁, u₂} c₀)))
        (fun h ↦ Set.mem_singleton_iff.mp (hu_eq ▸ (⟨hb, h⟩ : b ∈ compVerts G {u₁, u₂} c₀)))
    have huF₁ : u ∈ R.faceWalk d₁ := (hone_c0 ha₁S hb₁S hnr₁).elim (· ▸ ha₁F) (· ▸ hb₁F)
    have huF₂ : u ∈ R.faceWalk d₂ := (hone_c0 ha₂S hb₂S hnr₂).elim (· ▸ ha₂F) (· ▸ hb₂F)
    have he₁ := cycleEdgeSet_mem_of_degree_two (isCycleList_faceWalk hP h2 d₁) huF₁ hdeg hne
      h1.symm h2'.symm
    have he₂ := cycleEdgeSet_mem_of_degree_two (isCycleList_faceWalk hP h2 d₂) huF₂ hdeg hne
      h1.symm h2'.symm
    have hnod : [u₁, u, u₂].Nodup := nodup_three_iff.mpr
      ⟨⟨fun h ↦ huS (Or.inl h.symm), hne⟩, fun h ↦ huS (Or.inr h)⟩
    exact ⟨u, hnod, huF₁, huF₂, hdeg, h1, h2'.symm, he₁.1, he₁.2, he₂.1, he₂.2⟩

/-- **Claim 7**: if two distinct faces of a minimal counterexample share at
least one vertex, then they intersect at a single vertex, a single shared edge, or a $3$-path
$u_1 u u_2$ whose middle vertex $u$ has degree $2$. -/
theorem clFaceJoint {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G)
    {R : G.RotationScheme} (hP : IsPlanarMap R)
    {d₁ d₂ : G.Dart} (hne_face : ¬ R.facePerm.SameCycle d₁ d₂)
    (hI : {v : V | v ∈ R.faceWalk d₁ ∧ v ∈ R.faceWalk d₂}.Nonempty) :
    let F₁ := R.faceWalk d₁
    let F₂ := R.faceWalk d₂
    let I : Set V := {v : V | v ∈ F₁ ∧ v ∈ F₂}
    (∃ u : V, I = {u}) ∨
    (∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ I = {u₁, u₂} ∧
      s(u₁, u₂) ∈ cycleEdgeSet F₁ ∧ s(u₁, u₂) ∈ cycleEdgeSet F₂) ∨
    (∃ u₁ u u₂ : V, [u₁, u, u₂].Nodup ∧ I = {u₁, u, u₂} ∧ G.degree u = 2 ∧
      G.Adj u₁ u ∧ G.Adj u u₂ ∧
      s(u₁, u) ∈ cycleEdgeSet F₁ ∧ s(u, u₂) ∈ cycleEdgeSet F₁ ∧
      s(u₁, u) ∈ cycleEdgeSet F₂ ∧ s(u, u₂) ∈ cycleEdgeSet F₂) := by
  classical
  have h2 := clTwoConnected hG
  let F₁ := R.faceWalk d₁
  let F₂ := R.faceWalk d₂
  let I : Set V := {v : V | v ∈ F₁ ∧ v ∈ F₂}
  by_cases hnonconsec : ∃ u₁ ∈ I, ∃ u₂ ∈ I, u₁ ≠ u₂ ∧ s(u₁, u₂) ∉ cycleEdgeSet F₁
  · obtain ⟨u₁, hu₁, u₂, hu₂, hne, hnc⟩ := hnonconsec
    obtain ⟨u, hnod, huF₁, huF₂, hdeg, h1, h2', he1₁, he2₁, he1₂, he2₂⟩ :=
      exists_p3_of_nonconsec_common hG hP hne_face hu₁.1 hu₂.1 hu₁.2 hu₂.2 hne hnc
    refine Or.inr (Or.inr ⟨u₁, u, u₂, hnod, ?_, hdeg, h1, h2', he1₁, he2₁, he1₂, he2₂⟩)
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hv1, hv2⟩ ↦ ?_, by rintro (rfl | rfl | rfl); exacts [hu₁, ⟨huF₁, huF₂⟩, hu₂]⟩
    by_contra hv_not
    push Not at hv_not
    have hnb := neighborFinset_eq_pair_of_degree_two hdeg hne h1.symm h2'
    have hna : ¬ G.Adj u v := fun hadj ↦ by
      have hm := (mem_neighborFinset G u v).mpr hadj; rw [hnb] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim hv_not.1 hv_not.2.2
    have hnc_uv : s(u, v) ∉ cycleEdgeSet F₁ := fun hmem ↦
      let ⟨hnd₁, hlen₁⟩ := hP.faceWalk_nodup_of_twoConnected h2 d₁
      hna (cycleEdgeSet_subset_edgeSet (R.isClosedSeqWalk_faceWalk (R.hasFiniteFace_of_finite d₁))
        hnd₁ hlen₁ hmem)
    obtain ⟨w, -, -, -, hdeg_w, huw, -, -, -, -, -⟩ :=
      exists_p3_of_nonconsec_common hG hP hne_face huF₁ hv1 huF₂ hv2
        (Ne.symm hv_not.2.1) hnc_uv
    exact not_adj_of_degree_two hG hdeg hdeg_w huw
  · push Not at hnonconsec
    by_cases hpair : ∃ u₁ ∈ I, ∃ u₂ ∈ I, u₁ ≠ u₂
    · obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hpair
      have he₁ : s(u₁, u₂) ∈ cycleEdgeSet F₁ := hnonconsec u₁ hu₁ u₂ hu₂ hne
      obtain ⟨hnd₁, hlen₁⟩ := hP.faceWalk_nodup_of_twoConnected h2 d₁
      obtain ⟨hnd₂, hlen₂⟩ := hP.faceWalk_nodup_of_twoConnected h2 d₂
      have hadj12 : G.Adj u₁ u₂ := cycleEdgeSet_subset_edgeSet
        (R.isClosedSeqWalk_faceWalk (R.hasFiniteFace_of_finite d₁)) hnd₁ hlen₁ he₁
      have he₂ : s(u₁, u₂) ∈ cycleEdgeSet F₂ :=
        faceWalk_no_chord hG hP d₂ hu₁.2 hu₂.2 hadj12
      refine Or.inr (Or.inl ⟨u₁, u₂, hne, ?_, he₁, he₂⟩)
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hv1, hv2⟩ ↦ ?_, by rintro (rfl | rfl); exacts [hu₁, hu₂]⟩
      by_contra hv_not; push Not at hv_not
      have he1v₁ : s(u₁, v) ∈ cycleEdgeSet F₁ := hnonconsec u₁ hu₁ v ⟨hv1, hv2⟩ (Ne.symm hv_not.1)
      have he2v₁ : s(u₂, v) ∈ cycleEdgeSet F₁ := hnonconsec u₂ hu₂ v ⟨hv1, hv2⟩ (Ne.symm hv_not.2)
      have hadj1v : G.Adj u₁ v := cycleEdgeSet_subset_edgeSet
        (R.isClosedSeqWalk_faceWalk (R.hasFiniteFace_of_finite d₁)) hnd₁ hlen₁ he1v₁
      have hadj2v : G.Adj u₂ v := cycleEdgeSet_subset_edgeSet
        (R.isClosedSeqWalk_faceWalk (R.hasFiniteFace_of_finite d₁)) hnd₁ hlen₁ he2v₁
      have he1v₂ : s(u₁, v) ∈ cycleEdgeSet F₂ := faceWalk_no_chord hG hP d₂ hu₁.2 hv2 hadj1v
      have he2v₂ : s(u₂, v) ∈ cycleEdgeSet F₂ := faceWalk_no_chord hG hP d₂ hu₂.2 hv2 hadj2v
      have hlen1_eq : (R.faceWalk d₁).length = 3 := length_eq_three_of_triangle_in_cycleEdgeSet
        hnd₁ hlen₁ hne (Ne.symm hv_not.1) (Ne.symm hv_not.2) hu₁.1 hu₂.1 hv1 he₁ he1v₁ he2v₁
      have hlen2_eq : (R.faceWalk d₂).length = 3 := length_eq_three_of_triangle_in_cycleEdgeSet
        hnd₂ hlen₂ hne (Ne.symm hv_not.1) (Ne.symm hv_not.2) hu₁.2 hu₂.2 hv2 he₂ he1v₂ he2v₂
      have hF₂_eq : F₂.toFinset = {u₁, u₂, v} := by
        symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [List.mem_toFinset]; rcases hw with rfl | rfl | rfl; exacts [hu₁.2, hu₂.2, hv2]
        · rw [List.toFinset_card_of_nodup hnd₂, show F₂.length = 3 from hlen2_eq,
            Finset.card_insert_of_notMem (by simp [hne, Ne.symm hv_not.1]),
            Finset.card_pair (Ne.symm hv_not.2)]
      have hsub : ∀ w, w ∈ F₂ → w ∈ F₁ := fun w hw ↦ by
        have hm : w ∈ ({u₁, u₂, v} : Finset V) := hF₂_eq ▸ List.mem_toFinset.mpr hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl; exacts [hu₁.1, hu₂.1, hv1]
      exact faceWalk_ne_same_verts_of_card_gt hP h2 hne_face
        (fun a ha b hb hab ↦ faceWalk_no_chord hG hP d₁ ha hb hab)
        hsub (by omega) (by have := hG.1; omega)
    · push Not at hpair
      obtain ⟨u, hu⟩ := hI
      exact Or.inl ⟨u, Set.ext fun v ↦ ⟨fun hv ↦ hpair v hv u hu, fun hv ↦ hv ▸ hu⟩⟩

end ClaimSeven

/-! ### 5. Claim 8: At Most One Triangle -/

section ClaimEight

private lemma exists_other_two_of_triangle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C : List V} (hC : IsCycleList G C) (hlen : C.length = 3) {x : V} (hx : x ∈ C) :
    ∃ y₁ y₂ : V, [x, y₁, y₂].Nodup ∧ C.toFinset = {x, y₁, y₂} := by
  match C, hlen, hC, hx with
  | [a, b, c], _, hC, hx =>
    have hnd := nodup_three_iff.mp hC.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨b, c, hC.2.1, by ext v; simp⟩
    · exact ⟨a, c, nodup_three_iff.mpr ⟨⟨hnd.1.1.symm, hnd.2⟩, hnd.1.2⟩, by ext v; simp; tauto⟩
    · exact ⟨a, b, nodup_three_iff.mpr ⟨⟨hnd.1.2.symm, hnd.2.symm⟩, hnd.1.1⟩, by ext v; simp; tauto⟩

private lemma hasCycleDivFour_of_two_triangles_one_vertex_path_mod1 {V : Type*}
    {G : SimpleGraph V} {C₁ C₂ : List V} (hC₁ : IsCycleList G C₁) (hC₂ : IsCycleList G C₂)
    (hl₁ : C₁.length = 3) (hl₂ : C₂.length = 3)
    {x y₁ y₂ z₁ : V} (hn1 : [x, y₁, y₂].Nodup) (hxC₁ : x ∈ C₁) (hy₁C₁ : y₁ ∈ C₁)
    (hy₂C₁ : y₂ ∈ C₁) (hxC₂ : x ∈ C₂) (hz₁C₂ : z₁ ∈ C₂) (hz₁x : z₁ ≠ x)
    (hinter : ∀ v ∈ C₁, v ∈ C₂ → v = x)
    {p : G.Walk y₁ z₁} (hp : p.IsPath) (hmod : p.length % 4 = 1)
    (hpC : ∀ w ∈ p.support, (w ∈ C₁ → w = y₁) ∧ (w ∈ C₂ → w = z₁)) : HasCycleDivFour G := by
  obtain ⟨⟨hxy₁, hxy₂⟩, hy12⟩ := nodup_three_iff.mp hn1
  have hz₁x_adj : G.Adj z₁ x := adj_of_mem_triangle hC₂ hl₂ hz₁C₂ hxC₂ hz₁x
  have hxy₂_adj : G.Adj x y₂ := adj_of_mem_triangle hC₁ hl₁ hxC₁ hy₂C₁ hxy₂
  have hy₂y₁_adj : G.Adj y₂ y₁ := adj_of_mem_triangle hC₁ hl₁ hy₂C₁ hy₁C₁ hy12.symm
  have hz₁y₁ : z₁ ≠ y₁ := fun h ↦ hz₁x (hinter z₁ (h ▸ hy₁C₁) hz₁C₂)
  have hz₁y₂ : z₁ ≠ y₂ := fun h ↦ hz₁x (hinter z₁ (h ▸ hy₂C₁) hz₁C₂)
  let q : G.Walk z₁ y₁ := Walk.cons hz₁x_adj (Walk.cons hxy₂_adj (Walk.cons hy₂y₁_adj Walk.nil))
  have hq : q.IsPath := Walk.IsPath.mk' (by
    simp only [q, Walk.support_cons, Walk.support_nil]
    exact nodup_four_iff.mpr ⟨⟨hz₁x, hz₁y₂, hz₁y₁⟩, ⟨hxy₂, hxy₁⟩, hy12.symm⟩)
  have hdisj : ∀ w ∈ p.support, w ∈ q.reverse.support → w = y₁ ∨ w = z₁ := fun w hwp hwq ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hwq
    simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hwq
    rcases hwq with hw | hw | hw | hw
    · exact Or.inr hw
    · exact (hxy₁ ((hpC x (hw ▸ hwp)).1 hxC₁)).elim
    · exact (hy12 ((hpC y₂ (hw ▸ hwp)).1 hy₂C₁).symm).elim
    · exact Or.inl hw
  have hne_pq : p ≠ q.reverse := fun h ↦ by
    have hl := congrArg Walk.length h; simp [q] at hl; omega
  exact ⟨y₁, p.append q,
    by simpa [Walk.reverse_reverse] using
      isCycle_append_reverse_of_internallyDisjoint hz₁y₁.symm hp hq.reverse hne_pq hdisj,
    by simp [q, Walk.length_append]; omega⟩

/-- **Claim 8**: a minimal counterexample contains at most one triangle,
i.e., any two triangles have the same vertex set. -/
theorem clOneTriangle {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G)
    {C₁ C₂ : List V} (hC₁ : IsCycleList G C₁) (hC₂ : IsCycleList G C₂)
    (hl₁ : C₁.length = 3) (hl₂ : C₂.length = 3) :
    ∀ v : V, v ∈ C₁ ↔ v ∈ C₂ := by
  classical
  by_contra hne_set
  have hc1 : C₁.toFinset.card = 3 := by rw [List.toFinset_card_of_nodup hC₁.2.1, hl₁]
  have hc2 : C₂.toFinset.card = 3 := by rw [List.toFinset_card_of_nodup hC₂.2.1, hl₂]
  have hneF : C₁.toFinset ≠ C₂.toFinset := fun h ↦ hne_set fun v ↦ by
    simpa [List.mem_toFinset] using Finset.ext_iff.mp h v
  let I := C₁.toFinset ∩ C₂.toFinset
  have hIlt : I.card < 3 := by
    by_contra hge
    have heq1 : I = C₁.toFinset :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : I = C₂.toFinset :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hneF (heq1.symm.trans heq2)
  rcases Nat.lt_trichotomy I.card 1 with h0 | h1 | hgt1
  · -- Case `|I| = 0`: vertex-disjoint triangles
    have hI0 : I = ∅ := Finset.card_eq_zero.mp (by omega)
    have hdisj : ∀ z ∈ C₁, z ∉ C₂ := fun z h1 h2 ↦
      Finset.notMem_empty z (hI0 ▸ Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr h1,
        List.mem_toFinset.mpr h2⟩)
    obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, p₁, p₂, p₃, hp₁, hp₂, hp₃,
        hx₁, hy₁, hx₂, hy₂, hx₃, hy₃, h1C, h2C, h3C, hd12, hd23, hd13⟩ :=
      exists_three_disjoint_paths_of_cycles hG hC₁ hC₂
    exact hG.2.1 (leTwoCycleBridge_three_paths hC₁ hC₂ (by rw [hl₁]; exact ⟨1, rfl⟩)
      (by rw [hl₂]; exact ⟨1, rfl⟩) (by omega) hdisj hp₁ hp₂ hp₃ hx₁ hy₁ hx₂ hy₂ hx₃ hy₃
      h1C h2C h3C hd12 hd23 hd13)
  · -- Case `|I| = 1`: triangles intersect at a single vertex `x`
    obtain ⟨x, hxI⟩ := Finset.card_eq_one.mp h1
    have hxI' : x ∈ I := hxI ▸ Finset.mem_singleton_self x
    have hxC₁ : x ∈ C₁ := List.mem_toFinset.mp (Finset.mem_inter.mp hxI').1
    have hxC₂ : x ∈ C₂ := List.mem_toFinset.mp (Finset.mem_inter.mp hxI').2
    have hinter : ∀ v ∈ C₁, v ∈ C₂ → v = x := fun v hv1 hv2 ↦
      Finset.mem_singleton.mp (hxI ▸ Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr hv1, List.mem_toFinset.mpr hv2⟩)
    obtain ⟨y₁, y₂, hn1, hF1⟩ := exists_other_two_of_triangle hC₁ hl₁ hxC₁
    obtain ⟨z₁, z₂, hn2, hF2⟩ := exists_other_two_of_triangle hC₂ hl₂ hxC₂
    obtain ⟨z₁', z₂', p₁, p₂, hpair, hp₁, hp₂, -, -, h1C, h2C, hdisjP⟩ :=
      exists_two_disjoint_paths_of_one_vertex_triangles hG hC₁ hC₂ hl₁ hl₂
        hF1 hF2 hn1 hn2
    obtain ⟨⟨hxy₁, hxy₂⟩, hy12⟩ := nodup_three_iff.mp hn1
    obtain ⟨⟨hxz₁, hxz₂⟩, hz12⟩ := nodup_three_iff.mp hn2
    have hy₁C₁ : y₁ ∈ C₁ := List.mem_toFinset.mp (by rw [hF1]; simp)
    have hy₂C₁ : y₂ ∈ C₁ := List.mem_toFinset.mp (by rw [hF1]; simp)
    have hz₁'C₂ : z₁' ∈ C₂ :=
      List.mem_toFinset.mp (by rw [hF2]; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
    have hz₂'C₂ : z₂' ∈ C₂ :=
      List.mem_toFinset.mp (by rw [hF2]; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
    have hz₁'x : z₁' ≠ x :=
      hpair.elim (fun h ↦ h.1 ▸ hxz₁.symm) (fun h ↦ h.1 ▸ hxz₂.symm)
    have hz₂'x : z₂' ≠ x :=
      hpair.elim (fun h ↦ h.2 ▸ hxz₂.symm) (fun h ↦ h.2 ▸ hxz₁.symm)
    have hz12' : z₁' ≠ z₂' :=
      hpair.elim (fun h ↦ h.1 ▸ h.2 ▸ hz12) (fun h ↦ h.1 ▸ h.2 ▸ hz12.symm)
    by_cases he₁ : Even p₁.length
    · exact hG.2.1 (leTwoCycleBridge_one_vertex hC₁ hC₂ (by rw [hl₁]; exact ⟨1, rfl⟩)
        (by rw [hl₂]; exact ⟨1, rfl⟩) (by omega) hxC₁ hxC₂ hinter hp₁ hy₁C₁ hz₁'C₂
        hxy₁.symm hz₁'x h1C he₁)
    by_cases he₂ : Even p₂.length
    · exact hG.2.1 (leTwoCycleBridge_one_vertex hC₁ hC₂ (by rw [hl₁]; exact ⟨1, rfl⟩)
        (by rw [hl₂]; exact ⟨1, rfl⟩) (by omega) hxC₁ hxC₂ hinter hp₂ hy₂C₁ hz₂'C₂
        hxy₂.symm hz₂'x h2C he₂)
    by_cases hm₁ : p₁.length % 4 = 1
    · exact hG.2.1 (hasCycleDivFour_of_two_triangles_one_vertex_path_mod1 hC₁ hC₂ hl₁ hl₂
        hn1 hxC₁ hy₁C₁ hy₂C₁ hxC₂ hz₁'C₂ hz₁'x hinter hp₁ hm₁ h1C)
    by_cases hm₂ : p₂.length % 4 = 1
    · have hn1' : [x, y₂, y₁].Nodup := nodup_three_iff.mpr ⟨⟨hxy₂, hxy₁⟩, hy12.symm⟩
      exact hG.2.1 (hasCycleDivFour_of_two_triangles_one_vertex_path_mod1 hC₁ hC₂ hl₁ hl₂
        hn1' hxC₁ hy₂C₁ hy₁C₁ hxC₂ hz₂'C₂ hz₂'x hinter hp₂ hm₂ h2C)
    -- Both `p₁.length % 4 = 3` and `p₂.length % 4 = 3`
    rw [Nat.even_iff] at he₁ he₂
    have h3_1 : p₁.length % 4 = 3 := by omega
    have h3_2 : p₂.length % 4 = 3 := by omega
    have hz12_adj : G.Adj z₁' z₂' := adj_of_mem_triangle hC₂ hl₂ hz₁'C₂ hz₂'C₂ hz12'
    have hy12_adj : G.Adj y₁ y₂ := adj_of_mem_triangle hC₁ hl₁ hy₁C₁ hy₂C₁ hy12
    have hy₁z₂' : y₁ ≠ z₂' := fun h ↦ hxy₁.symm (hinter y₁ hy₁C₁ (h ▸ hz₂'C₂))
    let w₁ : G.Walk y₁ z₂' := p₁.append (Walk.cons hz12_adj Walk.nil)
    let w₂ : G.Walk y₁ z₂' := Walk.cons hy12_adj p₂
    have hw₁ : w₁.IsPath := isPath_append_of_support_inter hp₁
      (Walk.IsPath.mk' (by simp [hz12'])) fun w hwp hwz ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hwz
        exact hwz.resolve_right fun h ↦ hz12' ((h1C z₂' (h ▸ hwp)).2 hz₂'C₂).symm
    have hw₂ : w₂.IsPath := Walk.IsPath.cons hp₂ fun hy₁p₂ ↦ hy12 ((h2C y₁ hy₁p₂).1 hy₁C₁)
    have hdisjW : ∀ w ∈ w₁.support, w ∈ w₂.support → w = y₁ ∨ w = z₂' := fun w h1w h2w ↦ by
      simp only [w₁, w₂, Walk.mem_support_append_iff, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h1w h2w
      rcases h2w with rfl | hp2w
      · exact Or.inl rfl
      · rcases h1w with hp1w | h1w | h1w
        · exact (hdisjP w hp1w hp2w).elim
        · exact (hdisjP w (h1w ▸ Walk.end_mem_support p₁) hp2w).elim
        · exact Or.inr h1w
    have hw1_ge2 : 2 ≤ w₁.length := by simp [w₁, Walk.length_append]; omega
    exact hG.2.1 ⟨y₁, w₁.append w₂.reverse,
      isCycle_append_reverse_of_internallyDisjoint hy₁z₂' hw₁ hw₂
        (ne_of_two_le_length_of_internallyDisjoint hw₁ hw1_ge2 hdisjW) hdisjW,
      by simp [w₁, w₂, Walk.length_append, Walk.length_reverse]; omega⟩
  · -- Case `|I| = 2`: share an edge, forming a 4-cycle
    have hI2 : I.card = 2 := by omega
    obtain ⟨u, v, huv, hIeq⟩ := Finset.card_eq_two.mp hI2
    have huI : u ∈ I := by rw [hIeq]; simp
    have hvI : v ∈ I := by rw [hIeq]; simp
    have hu1 : u ∈ C₁ := List.mem_toFinset.mp (Finset.mem_inter.mp huI).1
    have hu2 : u ∈ C₂ := List.mem_toFinset.mp (Finset.mem_inter.mp huI).2
    have hv1 : v ∈ C₁ := List.mem_toFinset.mp (Finset.mem_inter.mp hvI).1
    have hv2 : v ∈ C₂ := List.mem_toFinset.mp (Finset.mem_inter.mp hvI).2
    obtain ⟨w₁, hw₁C, hw₁I⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (by omega : I.card < C₁.toFinset.card)
    obtain ⟨w₂, hw₂C, hw₂I⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (by omega : I.card < C₂.toFinset.card)
    have hw₁1 : w₁ ∈ C₁ := List.mem_toFinset.mp hw₁C
    have hw₂2 : w₂ ∈ C₂ := List.mem_toFinset.mp hw₂C
    have hw₁u : w₁ ≠ u := fun h ↦ hw₁I (h ▸ huI)
    have hw₁v : w₁ ≠ v := fun h ↦ hw₁I (h ▸ hvI)
    have hw₂u : w₂ ≠ u := fun h ↦ hw₂I (h ▸ huI)
    have hw₂v : w₂ ≠ v := fun h ↦ hw₂I (h ▸ hvI)
    have hw12 : w₁ ≠ w₂ := fun h ↦ hw₁I (Finset.mem_inter.mpr ⟨hw₁C, h ▸ hw₂C⟩)
    have hC4 : IsCycleList G [u, w₁, v, w₂] := by
      refine ⟨by simp, nodup_four_iff.mpr ⟨⟨hw₁u.symm, huv, hw₂u.symm⟩, ⟨hw₁v, hw12⟩, hw₂v.symm⟩,
        fun i hi ↦ ?_⟩
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · exact adj_of_mem_triangle hC₁ hl₁ hu1 hw₁1 hw₁u.symm
      · exact adj_of_mem_triangle hC₁ hl₁ hw₁1 hv1 hw₁v
      · exact adj_of_mem_triangle hC₂ hl₂ hv2 hw₂2 hw₂v.symm
      · dsimp; exact adj_of_mem_triangle hC₂ hl₂ hw₂2 hu2 hw₂u
    exact hG.2.1 ⟨u, hC4.toWalk, hC4.toWalk_isCycle, by simp⟩

/-- Corollary of Claim 8: any genus-zero planar map of a minimal
counterexample has at most one $3$-face. -/
theorem card_threeFaces_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {R : G.RotationScheme} (hP : IsPlanarMap R) :
    (Finset.univ.filter fun f : FaceOrbit R ↦ faceOrbitLen R f = 3).card ≤ 1 := by
  classical
  have h2 := clTwoConnected hG
  refine Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
  refine Quotient.inductionOn₂ f₁ f₂ (fun d₁ d₂ h1 h2' ↦ ?_) hf₁ hf₂
  rw [faceOrbitLen_mk] at h1 h2'
  by_contra hne
  have hne_face : ¬ R.facePerm.SameCycle d₁ d₂ := fun h ↦ hne (Quotient.sound h)
  have hsame := clOneTriangle hG (isCycleList_faceWalk hP h2 d₁)
    (isCycleList_faceWalk hP h2 d₂) (by rw [R.length_faceWalk]; exact h1)
    (by rw [R.length_faceWalk]; exact h2')
  exact faceWalk_ne_same_verts_of_card_gt hP h2 hne_face
    (fun u hu v hv hadj ↦ faceWalk_no_chord hG hP d₁ hu hv hadj)
    (fun v hv ↦ (hsame v).mpr hv) (by rw [R.length_faceWalk, R.length_faceWalk]; omega)
    (by rw [R.length_faceWalk]; have := hG.1; omega)

end ClaimEight

end Papers.arxiv_2312_09999

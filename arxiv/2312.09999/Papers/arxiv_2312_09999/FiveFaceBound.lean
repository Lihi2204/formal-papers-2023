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

public import Papers.arxiv_2312_09999.FaceBounds

import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarFace

/-!
# Five-Face Intersection Bounds and Final Euler's Formula Contradiction

Formalizes Claim 9, including Subclaim 9.1 and
Subclaim 9.2, together with the final Euler's formula contradiction from
Section 3 of Győri–Li–Salia–Tompkins–Varga–Zhu (`arXiv:2312.09999v1`).

## Main declarations

* `ShareFaceVertex`, `ShareFaceP3`: predicates asserting that two facial walks intersect at a single
  vertex or at a $3$-path whose middle vertex has degree $2$.
* `fiveFaces_intersect_vertex_or_p3`: any two distinct $5$-faces in a minimal counterexample
  intersect either at a single vertex or at a $3$-path.
* `clCommonP3`: **Subclaim 9.1** — no three pairwise distinct $5$-faces
  pairwise intersect at a $3$-path.
* `clCommonVertex`: **Subclaim 9.2** — no three pairwise distinct
  $5$-faces pairwise intersect at a single vertex.
* `card_fiveFaces_le_five`: **Claim 9** — a genus-zero planar map of a
  minimal counterexample has at most five $5$-faces.
* `not_isMinCounterexample`: Euler's formula contradiction showing that no finite simple graph is a
  minimal counterexample to Theorem 1.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 3:
  - lines 578–584: `fiveFaces_intersect_vertex_or_p3`.
  - `\label{ClCommonP3}` (lines 585–591): `clCommonP3`.
  - `\label{ClCommonVertex}` (lines 593–605): `clCommonVertex`.
  - `\label{ClTwo5Face}` (lines 578–608): `card_fiveFaces_le_five`.
  - lines 610–616: `not_isMinCounterexample`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Pairwise Intersection of Five-Faces -/

section FiveFaceInter

/-- Two faces `d₁, d₂` intersect at a single vertex. -/
def ShareFaceVertex {V : Type*} {G : SimpleGraph V} (R : G.RotationScheme)
    (d₁ d₂ : G.Dart) : Prop :=
  ∃ u : V, {v : V | v ∈ R.faceWalk d₁ ∧ v ∈ R.faceWalk d₂} = {u}

lemma shareFaceVertex_def {V : Type*} {G : SimpleGraph V} (R : G.RotationScheme)
    (d₁ d₂ : G.Dart) :
    ShareFaceVertex R d₁ d₂ =
      ∃ u : V, {v : V | v ∈ R.faceWalk d₁ ∧ v ∈ R.faceWalk d₂} = {u} := rfl

@[simp, grind =]
lemma shareFaceVertex_iff {V : Type*} {G : SimpleGraph V} (R : G.RotationScheme)
    (d₁ d₂ : G.Dart) :
    ShareFaceVertex R d₁ d₂ ↔
      ∃ u : V, {v : V | v ∈ R.faceWalk d₁ ∧ v ∈ R.faceWalk d₂} = {u} := Iff.rfl

lemma ShareFaceVertex.symm {V : Type*} {G : SimpleGraph V} {R : G.RotationScheme}
    {d₁ d₂ : G.Dart} (h : ShareFaceVertex R d₁ d₂) : ShareFaceVertex R d₂ d₁ := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u, ?_⟩
  rw [← hu]
  ext v; simp [and_comm]

/-- Two faces `d₁, d₂` intersect at a $3$-path $u_1 u u_2$ whose middle vertex $u$ has degree
$2$. -/
def ShareFaceP3 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : G.RotationScheme) (d₁ d₂ : G.Dart) : Prop :=
  ∃ u₁ u u₂ : V, [u₁, u, u₂].Nodup ∧
    {v : V | v ∈ R.faceWalk d₁ ∧ v ∈ R.faceWalk d₂} = {u₁, u, u₂} ∧
    G.degree u = 2 ∧ G.Adj u₁ u ∧ G.Adj u u₂ ∧
    s(u₁, u) ∈ cycleEdgeSet (R.faceWalk d₁) ∧ s(u, u₂) ∈ cycleEdgeSet (R.faceWalk d₁) ∧
    s(u₁, u) ∈ cycleEdgeSet (R.faceWalk d₂) ∧ s(u, u₂) ∈ cycleEdgeSet (R.faceWalk d₂)

lemma shareFaceP3_def {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : G.RotationScheme) (d₁ d₂ : G.Dart) :
    ShareFaceP3 R d₁ d₂ = (∃ u₁ u u₂ : V, [u₁, u, u₂].Nodup ∧
      {v : V | v ∈ R.faceWalk d₁ ∧ v ∈ R.faceWalk d₂} = {u₁, u, u₂} ∧
      G.degree u = 2 ∧ G.Adj u₁ u ∧ G.Adj u u₂ ∧
      s(u₁, u) ∈ cycleEdgeSet (R.faceWalk d₁) ∧ s(u, u₂) ∈ cycleEdgeSet (R.faceWalk d₁) ∧
      s(u₁, u) ∈ cycleEdgeSet (R.faceWalk d₂) ∧ s(u, u₂) ∈ cycleEdgeSet (R.faceWalk d₂)) := rfl

@[simp, grind =]
lemma shareFaceP3_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : G.RotationScheme) (d₁ d₂ : G.Dart) :
    ShareFaceP3 R d₁ d₂ ↔ ∃ u₁ u u₂ : V, [u₁, u, u₂].Nodup ∧
      {v : V | v ∈ R.faceWalk d₁ ∧ v ∈ R.faceWalk d₂} = {u₁, u, u₂} ∧
      G.degree u = 2 ∧ G.Adj u₁ u ∧ G.Adj u u₂ ∧
      s(u₁, u) ∈ cycleEdgeSet (R.faceWalk d₁) ∧ s(u, u₂) ∈ cycleEdgeSet (R.faceWalk d₁) ∧
      s(u₁, u) ∈ cycleEdgeSet (R.faceWalk d₂) ∧ s(u, u₂) ∈ cycleEdgeSet (R.faceWalk d₂) := Iff.rfl

lemma ShareFaceP3.symm {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : G.RotationScheme} {d₁ d₂ : G.Dart} (h : ShareFaceP3 R d₁ d₂) :
    ShareFaceP3 R d₂ d₁ := by
  obtain ⟨u₁, u, u₂, hnd, hI, hdeg, h1, h2, e1₁, e2₁, e1₂, e2₂⟩ := h
  refine ⟨u₁, u, u₂, hnd, ?_, hdeg, h1, h2, e1₂, e2₂, e1₁, e2₁⟩
  rw [← hI]
  ext v; simp [and_comm]

private lemma exists_length_four_arc_of_five_cycle {V : Type*} {G : SimpleGraph V}
    {L : List V} (hC : IsCycleList G L) (hl : L.length = 5) {u₁ u₂ : V}
    (hu₁ : u₁ ∈ L) (hu₂ : u₂ ∈ L) (he : s(u₁, u₂) ∈ cycleEdgeSet L) :
    ∃ p : G.Walk u₁ u₂, p.IsPath ∧ p.length = 4 ∧ ∀ z ∈ p.support, z ∈ L := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu₂
  rcases (mem_cycleEdgeSet_getElem_iff hC.2.1 hC.1 hi hj).mp he with hij | hji
  · refine ⟨(cycleArc G hC j i hj hi).reverse, (cycleArc_isPath G hC j i hj hi).reverse, ?_,
      fun z hz ↦ cycleArc_mem_list G hC hj hi (by simpa [Walk.support_reverse] using hz)⟩
    rw [Walk.length_reverse, cycleArc_length, hl]
    rw [hl] at hij hi hj
    omega
  · refine ⟨cycleArc G hC i j hi hj, cycleArc_isPath G hC i j hi hj, ?_,
      fun z hz ↦ cycleArc_mem_list G hC hi hj hz⟩
    rw [cycleArc_length, hl]
    rw [hl] at hji hi hj
    omega

/-- In a minimal counterexample, any two distinct $5$-faces intersect either at a single vertex or
at a $3$-path (`main.tex` line 583). -/
theorem fiveFaces_intersect_vertex_or_p3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {R : G.RotationScheme} (hP : IsPlanarMap R)
    {d₁ d₂ : G.Dart} (hne : ¬ R.facePerm.SameCycle d₁ d₂)
    (hl₁ : R.faceLen d₁ = 5) (hl₂ : R.faceLen d₂ = 5) :
    ShareFaceVertex R d₁ d₂ ∨ ShareFaceP3 R d₁ d₂ := by
  have h2 := clTwoConnected hG
  have hC₁ : IsCycleList G (R.faceWalk d₁) := isCycleList_faceWalk hP h2 d₁
  have hC₂ : IsCycleList G (R.faceWalk d₂) := isCycleList_faceWalk hP h2 d₂
  have hlen₁ : (R.faceWalk d₁).length = 5 := by rw [R.length_faceWalk, hl₁]
  have hlen₂ : (R.faceWalk d₂).length = 5 := by rw [R.length_faceWalk, hl₂]
  by_cases hI : {v : V | v ∈ R.faceWalk d₁ ∧ v ∈ R.faceWalk d₂}.Nonempty
  · rcases clFaceJoint hG hP hne hI with h1 | h2e | h3
    · exact Or.inl h1
    · exfalso
      obtain ⟨u₁, u₂, hu12, hIeq, he₁, he₂⟩ := h2e
      have hu₁ : u₁ ∈ R.faceWalk d₁ ∧ u₁ ∈ R.faceWalk d₂ := by
        have : u₁ ∈ ({u₁, u₂} : Set V) := Or.inl rfl
        rwa [← hIeq] at this
      have hu₂ : u₂ ∈ R.faceWalk d₁ ∧ u₂ ∈ R.faceWalk d₂ := by
        have : u₂ ∈ ({u₁, u₂} : Set V) := Or.inr rfl
        rwa [← hIeq] at this
      obtain ⟨p₁, hp₁, hpl₁, h1F⟩ :=
        exists_length_four_arc_of_five_cycle hC₁ hlen₁ hu₁.1 hu₂.1 he₁
      obtain ⟨p₂, hp₂, hpl₂, h2F⟩ :=
        exists_length_four_arc_of_five_cycle hC₂ hlen₂ hu₁.2 hu₂.2 he₂
      have hdisj : ∀ z ∈ p₁.support, z ∈ p₂.support → z = u₁ ∨ z = u₂ := fun z hz1 hz2 ↦ by
        have hzI : z ∈ ({v : V | v ∈ R.faceWalk d₁ ∧ v ∈ R.faceWalk d₂} : Set V) :=
          ⟨h1F z hz1, h2F z hz2⟩
        rw [hIeq] at hzI
        exact hzI
      have hne_p : p₁ ≠ p₂ := ne_of_two_le_length_of_internallyDisjoint hp₁ (by omega) hdisj
      exact hG.2.1 ⟨u₁, p₁.append p₂.reverse,
        isCycle_append_reverse_of_internallyDisjoint hu12 hp₁ hp₂ hne_p hdisj,
        by rw [Walk.length_append, Walk.length_reverse, hpl₁, hpl₂]; decide⟩
    · exact Or.inr h3
  · exfalso
    have hdisj : ∀ z ∈ R.faceWalk d₁, z ∉ R.faceWalk d₂ := fun z hz1 hz2 ↦ hI ⟨z, hz1, hz2⟩
    obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, p₁, p₂, p₃, hp₁, hp₂, hp₃,
        hx₁, hy₁, hx₂, hy₂, hx₃, hy₃, h1C, h2C, h3C, hd12, hd23, hd13⟩ :=
      exists_three_disjoint_paths_of_cycles hG hC₁ hC₂
    exact hG.2.1 (leTwoCycleBridge_three_paths hC₁ hC₂ (by rw [hlen₁]; exact ⟨2, rfl⟩)
      (by rw [hlen₂]; exact ⟨2, rfl⟩) (by omega) hdisj hp₁ hp₂ hp₃ hx₁ hy₁ hx₂ hy₂ hx₃ hy₃
      h1C h2C h3C hd12 hd23 hd13)

end FiveFaceInter

/-! ### 2. Subclaim 9.1: No Three Five-Faces Sharing $3$-Paths -/

section SubclaimCommonP3

private lemma rot_eq_or_rev_of_face_edges {V : Type*} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (h2 : G.IsVertexConnected 2)
    (d : G.Dart) {x : V} (hx : x ∈ R.faceWalk d) {e₁ e₂ : G.Dart}
    (hf₁ : e₁.fst = x) (hf₂ : e₂.fst = x) (hne : e₁ ≠ e₂)
    (hm₁ : e₁.edge ∈ cycleEdgeSet (R.faceWalk d))
    (hm₂ : e₂.edge ∈ cycleEdgeSet (R.faceWalk d)) :
    R.rot e₁ = e₂ ∨ R.rot e₂ = e₁ := by
  obtain ⟨hnd, _⟩ := hP.faceWalk_nodup_of_twoConnected h2 d
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨hfwd_fst, hbwd_fst, hfwd_mem, hbwd_mem, hrot⟩ := faceWalk_corner_darts R d hi
  set d_fwd := (R.facePerm ^ i) d
  set d_bwd := ((R.facePerm ^ ((i + (R.faceWalk d).length - 1) % (R.faceWalk d).length)) d).symm
  have hf_eq : d_bwd.fst = d_fwd.fst := hbwd_fst.trans hfwd_fst.symm
  have he1 : e₁ = d_fwd ∨ e₁ = d_bwd :=
    dart_edge_mem_cycleEdgeSet_eq_fwd_or_bwd hnd hf_eq (hf₁.trans (hget.symm.trans hfwd_fst.symm))
      hfwd_mem hbwd_mem hm₁
  have he2 : e₂ = d_fwd ∨ e₂ = d_bwd :=
    dart_edge_mem_cycleEdgeSet_eq_fwd_or_bwd hnd hf_eq (hf₂.trans (hget.symm.trans hfwd_fst.symm))
      hfwd_mem hbwd_mem hm₂
  rcases he1 with rfl | rfl <;> rcases he2 with h | h
  · exact (hne h.symm).elim
  · exact Or.inr (h ▸ hrot)
  · exact Or.inl (h ▸ hrot)
  · exact (hne h.symm).elim

private lemma neighborFinset_eq_triple_of_rot_triangle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : G.RotationScheme)
    {x y₁ y₂ y₃ : V} (hy12 : y₁ ≠ y₂) (hy23 : y₂ ≠ y₃) (hy13 : y₁ ≠ y₃)
    (ha₁ : G.Adj x y₁) (ha₂ : G.Adj x y₂) (ha₃ : G.Adj x y₃)
    (h12 : R.rot ⟨(x, y₁), ha₁⟩ = ⟨(x, y₂), ha₂⟩ ∨ R.rot ⟨(x, y₂), ha₂⟩ = ⟨(x, y₁), ha₁⟩)
    (h23 : R.rot ⟨(x, y₂), ha₂⟩ = ⟨(x, y₃), ha₃⟩ ∨ R.rot ⟨(x, y₃), ha₃⟩ = ⟨(x, y₂), ha₂⟩)
    (h13 : R.rot ⟨(x, y₁), ha₁⟩ = ⟨(x, y₃), ha₃⟩ ∨ R.rot ⟨(x, y₃), ha₃⟩ = ⟨(x, y₁), ha₁⟩) :
    G.neighborFinset x = {y₁, y₂, y₃} := by
  let e₁ : G.Dart := ⟨(x, y₁), ha₁⟩
  let e₂ : G.Dart := ⟨(x, y₂), ha₂⟩
  let e₃ : G.Dart := ⟨(x, y₃), ha₃⟩
  have he12 : e₁ ≠ e₂ := fun h ↦ hy12 (congrArg (fun d : G.Dart ↦ d.snd) h)
  have he23 : e₂ ≠ e₃ := fun h ↦ hy23 (congrArg (fun d : G.Dart ↦ d.snd) h)
  have he13 : e₁ ≠ e₃ := fun h ↦ hy13 (congrArg (fun d : G.Dart ↦ d.snd) h)
  have hclosed : ∀ e ∈ ({e₁, e₂, e₃} : Set G.Dart), R.rot e ∈ ({e₁, e₂, e₃} : Set G.Dart) := by
    have hr1 : R.rot e₁ = e₂ ∨ R.rot e₁ = e₃ := by
      rcases h12 with h | h
      · exact Or.inl h
      · rcases h13 with h' | h'
        · exact Or.inr h'
        · exact (he23 (R.rot.injective (h.trans h'.symm))).elim
    have hr2 : R.rot e₂ = e₁ ∨ R.rot e₂ = e₃ := by
      rcases h12 with h | h
      · rcases h23 with h' | h'
        · exact Or.inr h'
        · exact (he13 (R.rot.injective (h.trans h'.symm))).elim
      · exact Or.inl h
    have hr3 : R.rot e₃ = e₁ ∨ R.rot e₃ = e₂ := by
      rcases h13 with h | h
      · rcases h23 with h' | h'
        · exact (he12 (R.rot.injective (h.trans h'.symm))).elim
        · exact Or.inr h'
      · exact Or.inl h
    rintro e (rfl | rfl | rfl)
    · rcases hr1 with h | h <;> simp [h]
    · rcases hr2 with h | h <;> simp [h]
    · rcases hr3 with h | h <;> simp [h]
  have hpow : ∀ k : ℕ, (R.rot ^ k) e₁ ∈ ({e₁, e₂, e₃} : Set G.Dart) := by
    intro k; induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hclosed _ ih
  ext v
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hxv ↦ ?_, by rintro (rfl | rfl | rfl); exacts [ha₁, ha₂, ha₃]⟩
  let ev : G.Dart := ⟨(x, v), hxv⟩
  obtain ⟨k, hk⟩ := (R.sameCycle_of_fst_eq (show e₁.fst = ev.fst from rfl)).exists_nat_pow_eq
  have hmem := hpow k
  rw [hk] at hmem
  rcases hmem with h | h | h
  · exact Or.inl (congrArg (fun d : G.Dart ↦ d.snd) h)
  · exact Or.inr (Or.inl (congrArg (fun d : G.Dart ↦ d.snd) h))
  · exact Or.inr (Or.inr (congrArg (fun d : G.Dart ↦ d.snd) h))

private lemma clCommonP3_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {R : G.RotationScheme} (hP : IsPlanarMap R)
    {d₁ d₂ d₃ : G.Dart}
    {x₁ y₁ z₁ y₂ z₂ y₃ z₃ : V}
    (hx₁F₁ : x₁ ∈ R.faceWalk d₁) (hx₁F₂ : x₁ ∈ R.faceWalk d₂) (hx₁F₃ : x₁ ∈ R.faceWalk d₃)
    (hnd : [x₁, y₁, y₂, y₃].Nodup)
    (hd₁ : G.degree y₁ = 2) (hd₂ : G.degree y₂ = 2) (hd₃ : G.degree y₃ = 2)
    (ha₁ : G.Adj x₁ y₁) (hb₁ : G.Adj y₁ z₁) (hxz₁ : x₁ ≠ z₁)
    (ha₂ : G.Adj x₁ y₂) (hb₂ : G.Adj y₂ z₂) (hxz₂ : x₁ ≠ z₂)
    (ha₃ : G.Adj x₁ y₃) (hb₃ : G.Adj y₃ z₃) (hxz₃ : x₁ ≠ z₃)
    (e1_1 : s(x₁, y₁) ∈ cycleEdgeSet (R.faceWalk d₁))
    (e3_1 : s(x₁, y₃) ∈ cycleEdgeSet (R.faceWalk d₁))
    (e1_2 : s(x₁, y₁) ∈ cycleEdgeSet (R.faceWalk d₂))
    (e2_2 : s(x₁, y₂) ∈ cycleEdgeSet (R.faceWalk d₂))
    (e2_3 : s(x₁, y₂) ∈ cycleEdgeSet (R.faceWalk d₃))
    (e3_3 : s(x₁, y₃) ∈ cycleEdgeSet (R.faceWalk d₃)) : False := by
  classical
  have h2 := clTwoConnected hG
  obtain ⟨⟨hxy₁, hxy₂, hxy₃⟩, ⟨hy12, hy13⟩, hy23⟩ := nodup_four_iff.mp hnd
  let e₁ : G.Dart := ⟨(x₁, y₁), ha₁⟩
  let e₂ : G.Dart := ⟨(x₁, y₂), ha₂⟩
  let e₃ : G.Dart := ⟨(x₁, y₃), ha₃⟩
  have he12 : e₁ ≠ e₂ := fun h ↦ hy12 (congrArg (fun d : G.Dart ↦ d.snd) h)
  have he23 : e₂ ≠ e₃ := fun h ↦ hy23 (congrArg (fun d : G.Dart ↦ d.snd) h)
  have he13 : e₁ ≠ e₃ := fun h ↦ hy13 (congrArg (fun d : G.Dart ↦ d.snd) h)
  have hr12 := rot_eq_or_rev_of_face_edges hP h2 d₂ hx₁F₂ rfl rfl he12 e1_2 e2_2
  have hr23 := rot_eq_or_rev_of_face_edges hP h2 d₃ hx₁F₃ rfl rfl he23 e2_3 e3_3
  have hr13 := rot_eq_or_rev_of_face_edges hP h2 d₁ hx₁F₁ rfl rfl he13 e1_1 e3_1
  have hnb_x := neighborFinset_eq_triple_of_rot_triangle R hy12 hy23 hy13 ha₁ ha₂ ha₃ hr12 hr23 hr13
  have hnb_y1 := neighborFinset_eq_pair_of_degree_two hd₁ hxz₁ ha₁.symm hb₁
  have hnb_y2 := neighborFinset_eq_pair_of_degree_two hd₂ hxz₂ ha₂.symm hb₂
  have hnb_y3 := neighborFinset_eq_pair_of_degree_two hd₃ hxz₃ ha₃.symm hb₃
  let U : Finset V := {x₁, y₁, y₂, y₃}
  have hUcard : U.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy₁, hxy₂, hxy₃]),
      Finset.card_insert_of_notMem (by simp [hy12, hy13]), Finset.card_pair hy23]
  have hUne : U.Nonempty := ⟨x₁, by simp [U]⟩
  have hUprop : U ⊂ Finset.univ :=
    (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr <|
      Finset.exists_mem_notMem_of_card_lt_card
        (by rw [hUcard, Finset.card_univ]; have := hG.1; omega)
  let E₀ : Finset (Sym2 V) :=
    {s(x₁, y₁), s(x₁, y₂), s(x₁, y₃), s(y₁, z₁), s(y₂, z₂), s(y₃, z₃)}
  have hE_sub : G.edgeFinset.filter (fun e ↦ ∃ u ∈ U, u ∈ e) ⊆ E₀ := by
    intro e he
    simp only [Finset.mem_filter, mem_edgeFinset] at he
    induction e using Sym2.ind with | _ a b =>
    obtain ⟨hab, u, huU, hue⟩ := he
    have hmem_pair : ∀ (v : V), G.Adj u v → s(u, v) ∈ E₀ := fun v huv ↦ by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU
      rcases huU with hu' | hu' | hu' | hu'
      · rw [hu'] at huv ⊢
        have hv := (mem_neighborFinset G x₁ v).mpr huv
        rw [hnb_x] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [E₀]
      · rw [hu'] at huv ⊢
        have hv := (mem_neighborFinset G y₁ v).mpr huv
        rw [hnb_y1] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [E₀, Sym2.eq_swap]
      · rw [hu'] at huv ⊢
        have hv := (mem_neighborFinset G y₂ v).mpr huv
        rw [hnb_y2] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [E₀, Sym2.eq_swap]
      · rw [hu'] at huv ⊢
        have hv := (mem_neighborFinset G y₃ v).mpr huv
        rw [hnb_y3] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [E₀, Sym2.eq_swap]
    rcases Sym2.mem_iff.mp hue with rfl | rfl
    · exact hmem_pair b hab
    · rw [Sym2.eq_swap]; exact hmem_pair a hab.symm
  have hE₀_le : E₀.card ≤ 6 := by
    have h1 := Finset.card_insert_le s(x₁, y₁)
      ({s(x₁, y₂), s(x₁, y₃), s(y₁, z₁), s(y₂, z₂), s(y₃, z₃)} : Finset (Sym2 V))
    have h2' := Finset.card_insert_le s(x₁, y₂)
      ({s(x₁, y₃), s(y₁, z₁), s(y₂, z₂), s(y₃, z₃)} : Finset (Sym2 V))
    have h3 := Finset.card_insert_le s(x₁, y₃)
      ({s(y₁, z₁), s(y₂, z₂), s(y₃, z₃)} : Finset (Sym2 V))
    have h4 := Finset.card_insert_le s(y₁, z₁)
      ({s(y₂, z₂), s(y₃, z₃)} : Finset (Sym2 V))
    have h5 := Finset.card_le_two (a := s(y₂, z₂)) (b := s(y₃, z₃))
    dsimp only [E₀]; omega
  have hinc_le : incidentEdgeCount G U ≤ 6 :=
    (Finset.card_le_card hE_sub).trans hE₀_le
  have hsubU := clSubsetU_nat hG hUne hUprop
  rw [hUcard] at hsubU
  omega

/-- **Subclaim 9.1**: in a minimal counterexample, no three pairwise
distinct $5$-faces pairwise intersect at a $3$-path. -/
theorem clCommonP3 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G)
    {R : G.RotationScheme} (hP : IsPlanarMap R)
    {d₁ d₂ d₃ : G.Dart}
    (h12 : ¬ R.facePerm.SameCycle d₁ d₂)
    (h23 : ¬ R.facePerm.SameCycle d₂ d₃)
    (h13 : ¬ R.facePerm.SameCycle d₁ d₃)
    (hl₂ : R.faceLen d₂ = 5)
    (hp12 : ShareFaceP3 R d₁ d₂)
    (hp23 : ShareFaceP3 R d₂ d₃)
    (hp13 : ShareFaceP3 R d₁ d₃) : False := by
  classical
  have h2 := clTwoConnected hG
  obtain ⟨x₁, y₁, z₁, hnd1, hI12, hd1, hx1y1, hy1z1, e12_1, e12_2, e12_3, e12_4⟩ := hp12
  obtain ⟨a₂, y₂, b₂, hnd2, hI23, hd2, ha2y2, hy2b2, e23_1, e23_2, e23_3, e23_4⟩ := hp23
  obtain ⟨a₃, y₃, b₃, hnd3, hI13, hd3, ha3y3, hy3b3, e13_1, e13_2, e13_3, e13_4⟩ := hp13
  have hm12 : ∀ v, v ∈ ({x₁, y₁, z₁} : Set V) → v ∈ R.faceWalk d₁ ∧ v ∈ R.faceWalk d₂ := fun v hv ↦
    show v ∈ {w | w ∈ R.faceWalk d₁ ∧ w ∈ R.faceWalk d₂} from hI12.symm ▸ hv
  have hm23 : ∀ v, v ∈ ({a₂, y₂, b₂} : Set V) → v ∈ R.faceWalk d₂ ∧ v ∈ R.faceWalk d₃ := fun v hv ↦
    show v ∈ {w | w ∈ R.faceWalk d₂ ∧ w ∈ R.faceWalk d₃} from hI23.symm ▸ hv
  have hm13 : ∀ v, v ∈ ({a₃, y₃, b₃} : Set V) → v ∈ R.faceWalk d₁ ∧ v ∈ R.faceWalk d₃ := fun v hv ↦
    show v ∈ {w | w ∈ R.faceWalk d₁ ∧ w ∈ R.faceWalk d₃} from hI13.symm ▸ hv
  have hy₁_nF3 : y₁ ∉ R.faceWalk d₃ := fun h ↦
    mem_faceWalk_at_most_two_of_degree_two hd1 h12 h23 h13
      (hm12 y₁ (Or.inr (Or.inl rfl))).1 (hm12 y₁ (Or.inr (Or.inl rfl))).2 h
  have hy₂_nF1 : y₂ ∉ R.faceWalk d₁ := fun h ↦
    mem_faceWalk_at_most_two_of_degree_two hd2 h12 h23 h13
      h (hm23 y₂ (Or.inr (Or.inl rfl))).1 (hm23 y₂ (Or.inr (Or.inl rfl))).2
  have hy₃_nF2 : y₃ ∉ R.faceWalk d₂ := fun h ↦
    mem_faceWalk_at_most_two_of_degree_two hd3 h12 h23 h13
      (hm13 y₃ (Or.inr (Or.inl rfl))).1 h (hm13 y₃ (Or.inr (Or.inl rfl))).2
  obtain ⟨⟨hx1y1_ne, hx1z1_ne⟩, hy1z1_ne⟩ := nodup_three_iff.mp hnd1
  obtain ⟨⟨ha2y2_ne, ha2b2_ne⟩, hy2b2_ne⟩ := nodup_three_iff.mp hnd2
  obtain ⟨⟨ha3y3_ne, ha3b3_ne⟩, hy3b3_ne⟩ := nodup_three_iff.mp hnd3
  -- `{x₁, y₁, z₁}` and `{a₂, y₂, b₂}` both lie in `F₂` (card 5), so their intersection is nonempty.
  have hF2_card : (R.faceWalk d₂).toFinset.card = 5 := by
    rw [List.toFinset_card_of_nodup (hP.faceWalk_nodup_of_twoConnected h2 d₂).1,
      R.length_faceWalk, hl₂]
  have hS1_sub : ({x₁, y₁, z₁} : Finset V) ⊆ (R.faceWalk d₂).toFinset := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    exact List.mem_toFinset.mpr (hm12 v hv).2
  have hS2_sub : ({a₂, y₂, b₂} : Finset V) ⊆ (R.faceWalk d₂).toFinset := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    exact List.mem_toFinset.mpr (hm23 v hv).1
  have hS1_c : ({x₁, y₁, z₁} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hx1y1_ne, hx1z1_ne]), Finset.card_pair hy1z1_ne]
  have hS2_c : ({a₂, y₂, b₂} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [ha2y2_ne, ha2b2_ne]), Finset.card_pair hy2b2_ne]
  have hinter_ne : (({x₁, y₁, z₁} : Finset V) ∩ {a₂, y₂, b₂}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hu := Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hemp)
    have hle := Finset.card_le_card (Finset.union_subset hS1_sub hS2_sub)
    omega
  obtain ⟨w, hw⟩ := hinter_ne
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw
  have hwy1 : w ≠ y₁ := fun h ↦ hy₁_nF3 (h ▸ (hm23 w hw.2).2)
  have hwy2 : w ≠ y₂ := fun h ↦ hy₂_nF1 (h ▸ (hm12 w hw.1).1)
  have hw_x1_or_z1 : w = x₁ ∨ w = z₁ := by
    rcases hw.1 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hwy1 rfl).elim
    · exact Or.inr rfl
  have hw_a2_or_b2 : w = a₂ ∨ w = b₂ := by
    rcases hw.2 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hwy2 rfl).elim
    · exact Or.inr rfl
  -- Shared vertex `w` belongs to all three faces, so `w ∈ {a₃, b₃}` too!
  have hwF1 : w ∈ R.faceWalk d₁ := (hm12 w hw.1).1
  have hwF2 : w ∈ R.faceWalk d₂ := (hm12 w hw.1).2
  have hwF3 : w ∈ R.faceWalk d₃ := (hm23 w hw.2).2
  have hw_in_13 : w ∈ ({a₃, y₃, b₃} : Set V) := hI13 ▸ ⟨hwF1, hwF3⟩
  have hwy3 : w ≠ y₃ := fun h ↦ hy₃_nF2 (h ▸ hwF2)
  have hw_a3_or_b3 : w = a₃ ∨ w = b₃ := by
    rcases hw_in_13 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hwy3 rfl).elim
    · exact Or.inr rfl
  have hy12_ne : y₁ ≠ y₂ := fun h ↦ hy₂_nF1 (h ▸ (hm12 y₁ (Or.inr (Or.inl rfl))).1)
  have hy13_ne : y₁ ≠ y₃ := fun h ↦ hy₃_nF2 (h ▸ (hm12 y₁ (Or.inr (Or.inl rfl))).2)
  have hy23_ne : y₂ ≠ y₃ := fun h ↦ hy₃_nF2 (h ▸ (hm23 y₂ (Or.inr (Or.inl rfl))).1)
  have hnd_w : [w, y₁, y₂, y₃].Nodup :=
    nodup_four_iff.mpr ⟨⟨hwy1, hwy2, hwy3⟩, ⟨hy12_ne, hy13_ne⟩, hy23_ne⟩
  have h1_pair : ∃ z₁', G.Adj w y₁ ∧ G.Adj y₁ z₁' ∧ w ≠ z₁' ∧
      s(w, y₁) ∈ cycleEdgeSet (R.faceWalk d₁) ∧ s(w, y₁) ∈ cycleEdgeSet (R.faceWalk d₂) := by
    rcases hw_x1_or_z1 with rfl | rfl
    · exact ⟨z₁, hx1y1, hy1z1, hx1z1_ne, e12_1, e12_3⟩
    · exact ⟨x₁, hy1z1.symm, hx1y1.symm, hx1z1_ne.symm,
        by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩
  have h2_pair : ∃ z₂', G.Adj w y₂ ∧ G.Adj y₂ z₂' ∧ w ≠ z₂' ∧
      s(w, y₂) ∈ cycleEdgeSet (R.faceWalk d₂) ∧ s(w, y₂) ∈ cycleEdgeSet (R.faceWalk d₃) := by
    rcases hw_a2_or_b2 with rfl | rfl
    · exact ⟨b₂, ha2y2, hy2b2, ha2b2_ne, e23_1, e23_3⟩
    · exact ⟨a₂, hy2b2.symm, ha2y2.symm, ha2b2_ne.symm,
        by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩
  have h3_pair : ∃ z₃', G.Adj w y₃ ∧ G.Adj y₃ z₃' ∧ w ≠ z₃' ∧
      s(w, y₃) ∈ cycleEdgeSet (R.faceWalk d₁) ∧ s(w, y₃) ∈ cycleEdgeSet (R.faceWalk d₃) := by
    rcases hw_a3_or_b3 with rfl | rfl
    · exact ⟨b₃, ha3y3, hy3b3, ha3b3_ne, e13_1, e13_3⟩
    · exact ⟨a₃, hy3b3.symm, ha3y3.symm, ha3b3_ne.symm,
        by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩
  obtain ⟨z₁', ha₁, hb₁, hne₁, e1_1, e1_2⟩ := h1_pair
  obtain ⟨z₂', ha₂, hb₂, hne₂, e2_2, e2_3⟩ := h2_pair
  obtain ⟨z₃', ha₃, hb₃, hne₃, e3_1, e3_3⟩ := h3_pair
  exact clCommonP3_aux hG hP hwF1 hwF2 hwF3 hnd_w hd1 hd2 hd3
    ha₁ hb₁ hne₁ ha₂ hb₂ hne₂ ha₃ hb₃ hne₃ e1_1 e3_1 e1_2 e2_2 e2_3 e3_3

end SubclaimCommonP3

/-! ### 3. Subclaim 9.2: No Three Five-Faces Sharing Vertices -/

section SubclaimCommonVertex

private lemma isAdjustablePath_of_odd_isCycleList {V : Type*} {G : SimpleGraph V}
    {L : List V} (hC : IsCycleList G L) (hodd : Odd L.length) {x y : V}
    (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    IsAdjustablePath G x y {v : V | v ∈ L} := by
  classical
  have hx_sup : x ∈ hC.toWalk.support := (hC.toWalk_mem_support_iff x).mpr hx
  have hy_sup : y ∈ hC.toWalk.support := (hC.toWalk_mem_support_iff y).mpr hy
  let c := hC.toWalk.rotate x hx_sup
  refine ⟨x, y, c, .nil, .nil, hC.toWalk_isCycle.rotate hx_sup,
    by rw [Walk.length_rotate, hC.toWalk_length]; exact hodd,
    (Walk.mem_support_rotate_iff _ _ _).mpr hy_sup, .nil, .nil,
    fun z hz _ ↦ by simpa using hz, fun z hz _ ↦ by simpa using hz,
    fun z h1 h2 ↦ hxy ((by simpa using h1 : z = x).symm.trans (by simpa using h2)),
    fun z hz ↦ (hC.toWalk_mem_support_iff z).mp ((Walk.mem_support_rotate_iff _ _ _).mp hz),
    fun z hz ↦ (by simpa using hz : z = x) ▸ hx,
    fun z hz ↦ (by simpa using hz : z = y) ▸ hy⟩

private lemma mem_faceWalk_of_sameCycle {V : Type*} [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) {d₁ d₂ : G.Dart} (hsc : R.facePerm.SameCycle d₁ d₂) (v : V) :
    v ∈ R.faceWalk d₁ ↔ v ∈ R.faceWalk d₂ := by
  have : Finite G.Dart :=
    Finite.of_injective (fun d : G.Dart ↦ d.toProd) (fun _ _ h ↦ Dart.ext _ _ h)
  have h1 : ∀ {a b : G.Dart}, R.facePerm.SameCycle a b → v ∈ R.faceWalk a → v ∈ R.faceWalk b := by
    intro a b hab hv
    obtain ⟨m, hm⟩ := hab.symm.exists_nat_pow_eq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hfin := R.hasFiniteFace_of_finite b
    have hlen_eq : R.faceLen a = R.faceLen b := R.faceLen_of_sameCycle hab
    have hpos : 0 < R.faceLen b := R.faceLen_pos hfin
    let j := (i + m) % (R.faceWalk b).length
    have hj : j < (R.faceWalk b).length := Nat.mod_lt _ (by rw [R.length_faceWalk]; exact hpos)
    have hget : (R.faceWalk b)[j]'hj = (R.faceWalk a)[i]'hi := by
      rw [R.getElem_faceWalk b hj, R.getElem_faceWalk a hi]
      have hpow : (R.facePerm ^ j) b = (R.facePerm ^ i) a := by
        dsimp only [j]
        rw [R.length_faceWalk, R.pow_facePerm_mod_faceLen hfin (i + m), pow_add,
          Equiv.Perm.mul_apply, hm]
      rw [hpow]
    exact hget ▸ List.getElem_mem hj
  exact ⟨h1 hsc, h1 hsc.symm⟩

private lemma five_cycle_compl_component {V : Type*} {G : SimpleGraph V}
    {L : List V} (hC : IsCycleList G L) (hlen : L.length = 5)
    {S : Set V} {x : V} (hxL : x ∈ L) (hinter : ∀ v ∈ L, v ∈ S → v = x) :
    ∃ (K : (G.induce Sᶜ).ConnectedComponent) (a₁ a₂ : V), a₁ ∉ S ∧ a₂ ∉ S ∧
      a₁ ∈ L ∧ a₂ ∈ L ∧ a₁ ≠ a₂ ∧ G.Adj a₁ a₂ ∧ G.Adj x a₁ ∧
      (∀ v ∈ L, v ≠ x → ∃ hv : v ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨v, hv⟩ = K) := by
  obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hxL
  let idx : ℕ → ℕ := fun k ↦ (ix + k) % L.length
  have hlt : ∀ k, idx k < L.length := fun k ↦ Nat.mod_lt _ (by omega)
  have hne0 : ∀ k, 1 ≤ k → k ≤ 4 → idx k ≠ ix := fun k hk1 hk4 heq ↦ by
    dsimp only [idx] at heq; rw [hlen] at heq hix; omega
  have hnotS : ∀ k (hk1 : 1 ≤ k) (hk4 : k ≤ 4), L[idx k]'(hlt k) ∉ S := fun k hk1 hk4 hmem ↦
    hne0 k hk1 hk4 (hC.2.1.getElem_inj_iff.mp (hinter _ (List.getElem_mem _) hmem))
  have hadj_step : ∀ k, G.Adj (L[idx k]'(hlt k)) (L[idx (k + 1)]'(hlt (k + 1))) := fun k ↦ by
    have h1 := hC.2.2 (idx k) (hlt k)
    have heq : (idx k + 1) % L.length = idx (k + 1) := by
      dsimp only [idx]; rw [Nat.mod_add_mod, add_assoc]
    simpa [heq] using h1
  let v1 : (Sᶜ : Set V) := ⟨L[idx 1]'(hlt 1), hnotS 1 (by omega) (by omega)⟩
  let v2 : (Sᶜ : Set V) := ⟨L[idx 2]'(hlt 2), hnotS 2 (by omega) (by omega)⟩
  let v3 : (Sᶜ : Set V) := ⟨L[idx 3]'(hlt 3), hnotS 3 (by omega) (by omega)⟩
  let v4 : (Sᶜ : Set V) := ⟨L[idx 4]'(hlt 4), hnotS 4 (by omega) (by omega)⟩
  let K := (G.induce Sᶜ).connectedComponentMk v1
  have h12 : (G.induce Sᶜ).connectedComponentMk v2 = K :=
    (ConnectedComponent.sound (Adj.reachable (show (G.induce Sᶜ).Adj v1 v2 from hadj_step 1))).symm
  have h23 : (G.induce Sᶜ).connectedComponentMk v3 = K :=
    (ConnectedComponent.sound
      (Adj.reachable (show (G.induce Sᶜ).Adj v2 v3 from hadj_step 2))).symm.trans h12
  have h34 : (G.induce Sᶜ).connectedComponentMk v4 = K :=
    (ConnectedComponent.sound
      (Adj.reachable (show (G.induce Sᶜ).Adj v3 v4 from hadj_step 3))).symm.trans h23
  have ha01 : G.Adj (L[ix]'hix) v1.1 := by
    simpa [v1, idx] using hC.2.2 ix hix
  have hv12_ne : v1.1 ≠ v2.1 := fun h ↦ by
    have := hC.2.1.getElem_inj_iff.mp h
    dsimp only [idx] at this; rw [hlen] at this hix; omega
  refine ⟨K, v1.1, v2.1, v1.2, v2.2, List.getElem_mem _, List.getElem_mem _, hv12_ne,
    hadj_step 1, ha01, fun v hvL hvx ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvL
  have hjne : j ≠ ix := fun h ↦ hvx (by subst h; rfl)
  let d := (j + L.length - ix) % L.length
  have hd_range : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by
    dsimp only [d]; rw [hlen] at hj hix ⊢; omega
  have hj_eq : idx d = j := by
    dsimp only [idx, d]; exact add_cyclicDist_mod hix hj
  rcases hd_range with hd | hd | hd | hd
  · have hv_eq : L[j]'hj = v1.1 := by simp [v1, ← hj_eq, hd]
    exact ⟨hv_eq ▸ v1.2, by simp only [hv_eq]; rfl⟩
  · have hv_eq : L[j]'hj = v2.1 := by simp [v2, ← hj_eq, hd]
    exact ⟨hv_eq ▸ v2.2, by simp only [hv_eq]; exact h12⟩
  · have hv_eq : L[j]'hj = v3.1 := by simp [v3, ← hj_eq, hd]
    exact ⟨hv_eq ▸ v3.2, by simp only [hv_eq]; exact h23⟩
  · have hv_eq : L[j]'hj = v4.1 := by simp [v4, ← hj_eq, hd]
    exact ⟨hv_eq ▸ v4.2, by simp only [hv_eq]; exact h34⟩

private lemma exists_comp_adj_on_set_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u b : V} (r : G.Walk u b) (hu : u ∉ S) (hb : b ∈ S)
    (hdrop : ∀ v ∈ r.support.dropLast, v ∉ S) :
    ∃ w : (Sᶜ : Set V), (G.induce Sᶜ).connectedComponentMk w =
      (G.induce Sᶜ).connectedComponentMk ⟨u, hu⟩ ∧ G.Adj w.1 b := by
  induction r with
  | nil => exact (hu hb).elim
  | @cons a c b hadj r' ih =>
    cases r' with
    | nil => exact ⟨⟨a, hu⟩, rfl, hadj⟩
    | @cons _ d _ hcd r'' =>
      have hc : c ∉ S := hdrop c (by
        simp [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)])
      have hdrop' : ∀ v ∈ (Walk.cons hcd r'').support.dropLast, v ∉ S := fun v hv ↦
        hdrop v (by
          rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
          exact List.mem_cons_of_mem _ hv)
      obtain ⟨w, hwc, hwb⟩ := ih hc hb hdrop'
      have hca : (G.induce Sᶜ).connectedComponentMk ⟨c, hc⟩ =
          (G.induce Sᶜ).connectedComponentMk ⟨a, hu⟩ :=
        (ConnectedComponent.sound (Adj.reachable (show (G.induce Sᶜ).Adj ⟨a, hu⟩ ⟨c, hc⟩ from
          hadj))).symm
      exact ⟨w, hwc.trans hca, hwb⟩

private lemma exists_comp_adj_end_of_path_mem {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) (hb : b ∈ S)
    (honly : ∀ w ∈ p.support, w ∈ S → w = a ∨ w = b)
    {z : V} (hz : z ∈ p.support) (hzS : z ∉ S) :
    ∃ w : (Sᶜ : Set V), (G.induce Sᶜ).connectedComponentMk w =
      (G.induce Sᶜ).connectedComponentMk ⟨z, hzS⟩ ∧ G.Adj w.1 b := by
  classical
  let q := p.dropUntil z hz
  have hq : q.IsPath := hp.dropUntil hz
  have hdrop : ∀ v ∈ q.support.dropLast, v ∉ S := fun v hv hvS ↦ by
    have hv_q : v ∈ q.support := List.dropLast_subset _ hv
    have hv_p : v ∈ p.support := Walk.support_dropUntil_subset_support p hz hv_q
    rcases honly v hv_p hvS with rfl | rfl
    · have htake : v ∈ (p.takeUntil z hz).support := Walk.start_mem_support _
      have hspec := Walk.take_spec p hz
      have hnd := hp.support_nodup
      rw [← hspec, Walk.support_append] at hnd
      have hv_ne_z : v ≠ z := fun h ↦ hzS (h ▸ hvS)
      have hv_tail : v ∈ q.support.tail := by
        rw [walk_support_eq_cons_tail q, List.mem_cons] at hv_q
        exact hv_q.resolve_left hv_ne_z
      exact (List.nodup_append.mp hnd).2.2 v htake v hv_tail rfl
    · have hnd := hq.support_nodup
      have hsp : q.support = q.support.dropLast ++ [v] := by
        conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil q)]
        rw [Walk.getLast_support]
      rw [hsp, List.nodup_append] at hnd
      exact hnd.2.2 v hv v (List.mem_singleton_self v) rfl
  exact exists_comp_adj_on_set_of_walk q hzS hb hdrop

private lemma exists_comp_adj_on_face_ne_zero {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {R : G.RotationScheme} (hP : IsPlanarMap R)
    (d₀ : G.Dart) (hl : R.faceLen d₀ = 5)
    (K : (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).ConnectedComponent) :
    ∃ (i : ℕ) (hi4 : i ≤ 4), 1 ≤ i ∧
      ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
        (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = K ∧
        G.Adj w.1 ((R.faceWalk d₀)[i]'(by rw [R.length_faceWalk, hl]; omega)) := by
  classical
  let F := R.faceWalk d₀
  have hFlen : F.length = 5 := by rw [R.length_faceWalk, hl]
  obtain ⟨hnd, _⟩ := hP.faceWalk_nodup_of_twoConnected h2 d₀
  let S : Set V := {v | v ∈ F}
  obtain ⟨u₀, hu₀K⟩ := Quot.exists_rep K
  have hx0 : F[0]'(by omega) ≠ F[1]'(by omega) := fun h ↦ by
    have := hnd.getElem_inj_iff.mp h; omega
  have hu₀_ne : u₀.1 ≠ F[0]'(by omega) := fun h ↦ u₀.2 (h ▸ List.getElem_mem (by omega))
  have hpre : (G.induce ({F[0]'(by omega)}ᶜ : Set V)).Preconnected :=
    (isVertexConnected_iff.mp h2).2 (by simp)
  obtain ⟨p_ind⟩ := hpre ⟨u₀.1, hu₀_ne⟩ ⟨F[1]'(by omega), hx0.symm⟩
  let p := liftInduceWalk p_ind
  have hp_av : ∀ v ∈ p.support, v ≠ F[0]'(by omega) := fun v hv ↦ liftInduceWalk_mem p_ind hv
  obtain ⟨b, q, hbS, hq_drop, hq_sub⟩ :=
    exists_first_hit_walk p (show F[1]'(by omega) ∈ S from List.getElem_mem (by omega))
  obtain ⟨w, hwk, hwb⟩ := exists_comp_adj_on_set_of_walk q u₀.2 hbS hq_drop
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hbS
  have hi0 : i ≠ 0 := fun h ↦ hp_av b (hq_sub b (Walk.end_mem_support q))
    (hget.symm.trans (by subst h; rfl))
  exact ⟨i, by omega, by omega, w, hwk.trans hu₀K, by simpa [F, hget] using hwb⟩

private lemma not_separated_face_components_ordered {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {R : G.RotationScheme} (hP : IsPlanarMap R) (d₀ : G.Dart) (hl : R.faceLen d₀ = 5)
    {K₁ K₂ : (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).ConnectedComponent} (hK : K₁ ≠ K₂)
    {a₁ a₂ b₁ b₂ : V} (ha₁ : a₁ ∉ {v : V | v ∈ R.faceWalk d₀})
    (ha₂ : a₂ ∉ {v : V | v ∈ R.faceWalk d₀})
    (hb₁ : b₁ ∉ {v : V | v ∈ R.faceWalk d₀}) (hb₂ : b₂ ∉ {v : V | v ∈ R.faceWalk d₀})
    (ha12 : a₁ ≠ a₂) (hb12 : b₁ ≠ b₂) (hadj_a : G.Adj a₁ a₂) (hadj_b : G.Adj b₁ b₂)
    (hKa₁ : (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk ⟨a₁, ha₁⟩ = K₁)
    (hKb₁ : (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk ⟨b₁, hb₁⟩ = K₂)
    (h1_0 : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = K₁ ∧
      G.Adj w.1 ((R.faceWalk d₀)[0]'(by rw [R.length_faceWalk, hl]; omega)))
    {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4)
    (h1_m : ∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
      (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = K₁ ∧
      G.Adj w.1 ((R.faceWalk d₀)[m]'(by rw [R.length_faceWalk, hl]; omega)))
    (h1_le : ∀ (i : ℕ) (hi : i < (R.faceWalk d₀).length), 1 ≤ i →
      (∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
        (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = K₁ ∧
        G.Adj w.1 ((R.faceWalk d₀)[i]'hi)) → i ≤ m)
    (h2_ge : ∀ (i : ℕ) (hi : i < (R.faceWalk d₀).length), 1 ≤ i →
      (∃ w : ({v : V | v ∈ R.faceWalk d₀}ᶜ : Set V),
        (G.induce {v : V | v ∈ R.faceWalk d₀}ᶜ).connectedComponentMk w = K₂ ∧
        G.Adj w.1 ((R.faceWalk d₀)[i]'hi)) → m ≤ i) : False := by
  classical
  have h2 := clTwoConnected hG
  let F := R.faceWalk d₀
  have hFlen : F.length = 5 := by rw [R.length_faceWalk, hl]
  obtain ⟨hnd, hlen3⟩ := hP.faceWalk_nodup_of_twoConnected h2 d₀
  let S : Set V := {v | v ∈ F}
  let x := F[0]'(by omega)
  let y := F[m]'(by omega)
  have hxy : x ≠ y := fun h ↦ by have := hnd.getElem_inj_iff.mp h; omega
  let L : Set V := {v |
    (∃ hv : v ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨v, hv⟩ = K₁) ∨
    (∃ i, ∃ hi : i < F.length, 0 < i ∧ i < m ∧ v = F[i]'hi) ∨
    (∃ hv : v ∉ S, ∃ i, ∃ hi : i < F.length, 0 < i ∧ i < m ∧
      ∃ w : (Sᶜ : Set V), (G.induce Sᶜ).connectedComponentMk w =
        (G.induce Sᶜ).connectedComponentMk ⟨v, hv⟩ ∧ G.Adj w.1 (F[i]'hi))}
  have hL_closed : ∀ u v : V, u ∈ L → G.Adj u v → v ∉ ({x, y} : Set V) → v ∈ L := by
    intro u v hu huv hv_not
    have hv_ne0 : v ≠ x := fun h ↦ hv_not (Or.inl h)
    have hv_nem : v ≠ y := fun h ↦ hv_not (Or.inr h)
    simp only [L, Set.mem_ofPred_eq] at hu ⊢
    rcases hu with ⟨huS, huK1⟩ | ⟨i, hi, hi0, him, rfl⟩ |
        ⟨huS, i₀, hi₀, hi0_pos, hi0_lt, w₀, hw₀, hadj₀⟩
    · by_cases hvS : v ∈ S
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvS
        have hj0 : j ≠ 0 := fun h ↦ hv_ne0 (by subst h; rfl)
        have hjm : j ≠ m := fun h ↦ hv_nem (by subst h; rfl)
        have hjle : j ≤ m := h1_le j hj (by omega) ⟨⟨u, huS⟩, huK1, huv⟩
        exact Or.inr (Or.inl ⟨j, hj, by omega, by omega, rfl⟩)
      · exact Or.inl ⟨hvS, (ConnectedComponent.sound
          (Adj.reachable (show (G.induce Sᶜ).Adj ⟨u, huS⟩ ⟨v, hvS⟩ from huv))).symm.trans huK1⟩
    · by_cases hvS : v ∈ S
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvS
        have hj0 : j ≠ 0 := fun h ↦ hv_ne0 (by subst h; rfl)
        have hjm : j ≠ m := fun h ↦ hv_nem (by subst h; rfl)
        have hedge :=
          faceWalk_no_chord hG hP d₀ (List.getElem_mem hi) (List.getElem_mem hj) huv
        rcases (mem_cycleEdgeSet_getElem_iff hnd hlen3 hi hj).mp hedge with hc | hc
        · rw [hFlen] at hc; exact Or.inr (Or.inl ⟨j, hj, by omega, by omega, rfl⟩)
        · rw [hFlen] at hc; exact Or.inr (Or.inl ⟨j, hj, by omega, by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨hvS, i, hi, hi0, him, ⟨v, hvS⟩, rfl, huv.symm⟩)
    · by_cases hvS : v ∈ S
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvS
        have hj0 : j ≠ 0 := fun h ↦ hv_ne0 (by subst h; rfl)
        have hjm : j ≠ m := fun h ↦ hv_nem (by subst h; rfl)
        by_cases hjlt : j < m
        · exact Or.inr (Or.inl ⟨j, hj, by omega, hjlt, rfl⟩)
        · exfalso
          have hmj : m < j := by omega
          let K := (G.induce Sᶜ).connectedComponentMk ⟨u, huS⟩
          have hKK1 : K₁ ≠ K := fun h ↦ by
            have := h1_le j hj (by omega) ⟨⟨u, huS⟩, h.symm, huv⟩
            omega
          exact not_alternating_four_of_twoConnected hP h2 d₀ hKK1 hi0_pos hi0_lt hmj hj
            (by obtain ⟨w, hw, ha⟩ := h1_0; exact ⟨w, hw, ha.symm⟩)
            ⟨w₀, hw₀, hadj₀.symm⟩
            (by obtain ⟨w, hw, ha⟩ := h1_m; exact ⟨w, hw, ha.symm⟩)
            ⟨⟨u, huS⟩, rfl, huv.symm⟩
      · have hcomp : (G.induce Sᶜ).connectedComponentMk ⟨v, hvS⟩ =
            (G.induce Sᶜ).connectedComponentMk ⟨u, huS⟩ :=
          (ConnectedComponent.sound
            (Adj.reachable (show (G.induce Sᶜ).Adj ⟨u, huS⟩ ⟨v, hvS⟩ from huv))).symm
        exact Or.inr (Or.inr ⟨hvS, i₀, hi₀, hi0_pos, hi0_lt, w₀, hw₀.trans hcomp.symm, hadj₀⟩)
  have ha₁_xy : a₁ ∉ ({x, y} : Set V) := by
    rintro (rfl | rfl) <;> exact ha₁ (List.getElem_mem _)
  have ha₂_xy : a₂ ∉ ({x, y} : Set V) := by
    rintro (rfl | rfl) <;> exact ha₂ (List.getElem_mem _)
  have hb₁_xy : b₁ ∉ ({x, y} : Set V) := by
    rintro (rfl | rfl) <;> exact hb₁ (List.getElem_mem _)
  have hb₂_xy : b₂ ∉ ({x, y} : Set V) := by
    rintro (rfl | rfl) <;> exact hb₂ (List.getElem_mem _)
  have ha₁L : a₁ ∈ L := by simp only [L, Set.mem_ofPred_eq]; exact Or.inl ⟨ha₁, hKa₁⟩
  have hb₁_notL : b₁ ∉ L := by
    intro hbL
    simp only [L, Set.mem_ofPred_eq] at hbL
    rcases hbL with ⟨_, h1⟩ | ⟨i, hi, _, _, heq⟩ | ⟨_, i, hi, hi0, him, w, hw, hadj⟩
    · exact hK (h1.symm.trans hKb₁)
    · exact hb₁ (heq ▸ List.getElem_mem hi)
    · have := h2_ge i hi (by omega) ⟨w, hw.trans hKb₁, hadj⟩
      omega
  have hnot_reach : ¬ (G.induce ({x, y}ᶜ : Set V)).Reachable ⟨a₁, ha₁_xy⟩ ⟨b₁, hb₁_xy⟩ := by
    rintro ⟨p⟩
    have hstay : ∀ {u v : ({x, y}ᶜ : Set V)} (q : (G.induce ({x, y}ᶜ : Set V)).Walk u v),
        u.1 ∈ L → v.1 ∈ L := by
      intro u v q
      induction q with
      | nil => exact id
      | @cons u' v' _ huv' _ ih =>
        intro hu'L; exact ih (hL_closed u'.1 v'.1 hu'L huv' v'.2)
    exact hb₁_notL (hstay p ha₁L)
  have hcut : IsTwoCut G x y :=
    ⟨hxy, fun hc ↦ hnot_reach (hc.preconnected ⟨a₁, ha₁_xy⟩ ⟨b₁, hb₁_xy⟩)⟩
  let ca := (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨a₁, ha₁_xy⟩
  let cb := (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨b₁, hb₁_xy⟩
  have hcab : ca ≠ cb := fun h ↦ hnot_reach (ConnectedComponent.exact h)
  have hca_ge : 2 ≤ (compVerts G {x, y} ca).ncard := by
    have hsub : ({a₁, a₂} : Set V) ⊆ compVerts G {x, y} ca := by
      rintro v (hv | hv)
      · rw [hv]; exact ⟨ha₁_xy, rfl⟩
      · rw [hv]; exact ⟨ha₂_xy, ConnectedComponent.sound
          (Adj.reachable (show (G.induce ({x, y}ᶜ : Set V)).Adj ⟨a₁, ha₁_xy⟩ ⟨a₂, ha₂_xy⟩ from
            hadj_a)).symm⟩
    rw [← Set.ncard_pair ha12]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hcb_ge : 2 ≤ (compVerts G {x, y} cb).ncard := by
    have hsub : ({b₁, b₂} : Set V) ⊆ compVerts G {x, y} cb := by
      rintro v (hv | hv)
      · rw [hv]; exact ⟨hb₁_xy, rfl⟩
      · rw [hv]; exact ⟨hb₂_xy, ConnectedComponent.sound
          (Adj.reachable (show (G.induce ({x, y}ᶜ : Set V)).Adj ⟨b₁, hb₁_xy⟩ ⟨b₂, hb₂_xy⟩ from
            hadj_b)).symm⟩
    rw [← Set.ncard_pair hb12]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
  obtain ⟨d₁c, d₂c, -, hall⟩ := exists_unique_two_components_of_isTwoCut hG hcut
  have hall_ab : ∀ c : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent, c = ca ∨ c = cb := by
    intro c
    rcases hall ca with ha' | ha' <;> rcases hall cb with hb' | hb' <;>
      rcases hall c with hc' | hc'
    · exact (hcab (ha'.trans hb'.symm)).elim
    · exact (hcab (ha'.trans hb'.symm)).elim
    · exact Or.inl (hc'.trans ha'.symm)
    · exact Or.inr (hc'.trans hb'.symm)
    · exact Or.inr (hc'.trans hb'.symm)
    · exact Or.inl (hc'.trans ha'.symm)
    · exact (hcab (ha'.trans hb'.symm)).elim
    · exact (hcab (ha'.trans hb'.symm)).elim
  have hgood : IsGoodCut G x y := (isGoodCut_iff_adj_or_nontrivial hG hcut).mpr <|
    Or.inr fun c ↦ (hall_ab c).elim (· ▸ hca_ge) (· ▸ hcb_ge)
  exact clNoGoodCut hG x y hgood

private lemma exists_path_avoiding_third_face {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {R : G.RotationScheme} (hP : IsPlanarMap R)
    {da db dc : G.Dart}
    (hla : R.faceLen da = 5) (hlb : R.faceLen db = 5) (hlc : R.faceLen dc = 5)
    {x : V} (hxa : x ∈ R.faceWalk da) (hxb : x ∈ R.faceWalk db) (hxc : x ∈ R.faceWalk dc)
    (hac : ∀ v ∈ R.faceWalk da, v ∈ R.faceWalk dc → v = x)
    (hbc : ∀ v ∈ R.faceWalk db, v ∈ R.faceWalk dc → v = x) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ u ∈ R.faceWalk da ∧ v ∈ R.faceWalk db ∧
      (∀ w ∈ p.support, w ∉ R.faceWalk dc) ∧
      (∀ w ∈ p.support, (w ∈ R.faceWalk da → w = u) ∧ (w ∈ R.faceWalk db → w = v)) := by
  classical
  have h2 := clTwoConnected hG
  obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp hxc
  let d₀ := (R.facePerm ^ k) dc
  have hsc : R.facePerm.SameCycle dc d₀ := ⟨(k : ℤ), by simp [d₀]⟩
  have hmem_eq : ∀ v, v ∈ R.faceWalk dc ↔ v ∈ R.faceWalk d₀ := mem_faceWalk_of_sameCycle R hsc
  have hl0 : R.faceLen d₀ = 5 := (R.faceLen_of_sameCycle hsc).symm.trans hlc
  have hF0_len : (R.faceWalk d₀).length = 5 := by rw [R.length_faceWalk, hl0]
  have hF0_zero : (R.faceWalk d₀)[0]'(by omega) = x := by
    rw [R.getElem_faceWalk d₀ (by omega), pow_zero, Equiv.Perm.one_apply]
    exact (R.getElem_faceWalk dc hk).symm.trans hgetk
  let S : Set V := {v | v ∈ R.faceWalk d₀}
  have hCa := isCycleList_faceWalk hP h2 da
  have hCb := isCycleList_faceWalk hP h2 db
  have hla' : (R.faceWalk da).length = 5 := by rw [R.length_faceWalk, hla]
  have hlb' : (R.faceWalk db).length = 5 := by rw [R.length_faceWalk, hlb]
  obtain ⟨K₁, a₁, a₂, ha₁S, ha₂S, ha₁F, -, ha12, hadj_a, hxa₁, hK₁_all⟩ :=
    five_cycle_compl_component hCa hla' (S := S) hxa fun v hv hvS ↦ hac v hv ((hmem_eq v).mpr hvS)
  obtain ⟨K₂, b₁, b₂, hb₁S, hb₂S, hb₁F, -, hb12, hadj_b, hxb₁, hK₂_all⟩ :=
    five_cycle_compl_component hCb hlb' (S := S) hxb fun v hv hvS ↦ hbc v hv ((hmem_eq v).mpr hvS)
  have hKa₁ : (G.induce Sᶜ).connectedComponentMk ⟨a₁, ha₁S⟩ = K₁ := by
    have hne : a₁ ≠ x := fun h ↦ ha₁S ((hmem_eq a₁).mp (h ▸ hxc))
    obtain ⟨_, h⟩ := hK₁_all a₁ ha₁F hne; exact h
  have hKb₁ : (G.induce Sᶜ).connectedComponentMk ⟨b₁, hb₁S⟩ = K₂ := by
    have hne : b₁ ≠ x := fun h ↦ hb₁S ((hmem_eq b₁).mp (h ▸ hxc))
    obtain ⟨_, h⟩ := hK₂_all b₁ hb₁F hne; exact h
  by_cases hKeq : K₁ = K₂
  · obtain ⟨p_ind⟩ := ConnectedComponent.exact (hKa₁.trans (hKeq.trans hKb₁.symm))
    let p_raw := liftInduceWalk p_ind
    obtain ⟨u, v, q, hu, hv, hq, hsub, hqAB⟩ :=
      trim_walk_between (A := {w | w ∈ R.faceWalk da}) (B := {w | w ∈ R.faceWalk db})
        p_raw ha₁F hb₁F
    exact ⟨u, v, q, hq, hu, hv,
      fun w hw hwc ↦ liftInduceWalk_mem p_ind (hsub w hw) ((hmem_eq w).mp hwc), hqAB⟩
  · exfalso
    have h1_0 : ∃ w : (Sᶜ : Set V), (G.induce Sᶜ).connectedComponentMk w = K₁ ∧
        G.Adj w.1 ((R.faceWalk d₀)[0]'(by omega)) :=
      ⟨⟨a₁, ha₁S⟩, hKa₁, hF0_zero.symm ▸ hxa₁.symm⟩
    have h2_0 : ∃ w : (Sᶜ : Set V), (G.induce Sᶜ).connectedComponentMk w = K₂ ∧
        G.Adj w.1 ((R.faceWalk d₀)[0]'(by omega)) :=
      ⟨⟨b₁, hb₁S⟩, hKb₁, hF0_zero.symm ▸ hxb₁.symm⟩
    let Attach : (G.induce Sᶜ).ConnectedComponent → ℕ → Prop := fun K i ↦
      ∃ hi : i < (R.faceWalk d₀).length, ∃ w : (Sᶜ : Set V),
        (G.induce Sᶜ).connectedComponentMk w = K ∧ G.Adj w.1 ((R.faceWalk d₀)[i]'hi)
    let A : Finset ℕ := ({1, 2, 3, 4} : Finset ℕ).filter (fun i ↦ Attach K₁ i)
    let B : Finset ℕ := ({1, 2, 3, 4} : Finset ℕ).filter (fun i ↦ Attach K₂ i)
    have hAne : A.Nonempty := by
      obtain ⟨i, hi4, hi1, w, hwk, hwa⟩ := exists_comp_adj_on_face_ne_zero h2 hP d₀ hl0 K₁
      refine ⟨i, Finset.mem_filter.mpr ⟨?_, ⟨by omega, w, hwk, hwa⟩⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hBne : B.Nonempty := by
      obtain ⟨i, hi4, hi1, w, hwk, hwa⟩ := exists_comp_adj_on_face_ne_zero h2 hP d₀ hl0 K₂
      refine ⟨i, Finset.mem_filter.mpr ⟨?_, ⟨by omega, w, hwk, hwa⟩⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    let a_min := A.min' hAne
    let a_max := A.max' hAne
    let b_min := B.min' hBne
    let b_max := B.max' hBne
    have hmem_range : ∀ {X : Finset ℕ}, X ⊆ {1, 2, 3, 4} → ∀ i ∈ X, 1 ≤ i ∧ i ≤ 4 :=
      fun hsub i hi ↦ by
        have hm := hsub hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
    have hA_sub : A ⊆ {1, 2, 3, 4} := Finset.filter_subset _ _
    have hB_sub : B ⊆ {1, 2, 3, 4} := Finset.filter_subset _ _
    have hamin_r := hmem_range hA_sub a_min (Finset.min'_mem A hAne)
    have hamax_r := hmem_range hA_sub a_max (Finset.max'_mem A hAne)
    have hbmin_r := hmem_range hB_sub b_min (Finset.min'_mem B hBne)
    have hbmax_r := hmem_range hB_sub b_max (Finset.max'_mem B hBne)
    have ha_att : ∀ i ∈ A, Attach K₁ i := fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hb_att : ∀ i ∈ B, Attach K₂ i := fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hamin_att := ha_att a_min (Finset.min'_mem A hAne)
    have hamax_att := ha_att a_max (Finset.max'_mem A hAne)
    have hbmin_att := hb_att b_min (Finset.min'_mem B hBne)
    have hbmax_att := hb_att b_max (Finset.max'_mem B hBne)
    have hdisj_ord : a_max ≤ b_min ∨ b_max ≤ a_min := by
      by_contra hnot; push Not at hnot
      obtain ⟨hb_lt_a, ha_lt_b⟩ := hnot
      rcases lt_trichotomy a_min b_min with h1 | hEq | h2'
      · obtain ⟨_, w1, hw1, ha1'⟩ := hamin_att
        obtain ⟨_, w2, hw2, ha2'⟩ := hbmin_att
        obtain ⟨_, w3, hw3, ha3'⟩ := hamax_att
        exact not_alternating_four_of_twoConnected hP h2 d₀ (Ne.symm hKeq)
          (by omega : 0 < a_min) h1 hb_lt_a (by omega)
          (by obtain ⟨w, hw, ha⟩ := h2_0; exact ⟨w, hw, ha.symm⟩)
          ⟨w1, hw1, ha1'.symm⟩ ⟨w2, hw2, ha2'.symm⟩ ⟨w3, hw3, ha3'.symm⟩
      · rcases lt_trichotomy a_max b_max with hlt | hEq2 | hgt
        · obtain ⟨_, w1, hw1, ha1'⟩ := hbmin_att
          obtain ⟨_, w2, hw2, ha2'⟩ := hamax_att
          obtain ⟨_, w3, hw3, ha3'⟩ := hbmax_att
          exact not_alternating_four_of_twoConnected hP h2 d₀ hKeq
            (by omega : 0 < b_min) hb_lt_a hlt (by omega)
            (by obtain ⟨w, hw, ha⟩ := h1_0; exact ⟨w, hw, ha.symm⟩)
            ⟨w1, hw1, ha1'.symm⟩ ⟨w2, hw2, ha2'.symm⟩ ⟨w3, hw3, ha3'.symm⟩
        · obtain ⟨_, w1, hw1, ha1'⟩ := hamin_att
          obtain ⟨_, w2, hw2, ha2'⟩ := hamax_att
          obtain ⟨_, u1, hu1, hb1'⟩ := hbmin_att
          obtain ⟨_, u2, hu2, hb2'⟩ := hbmax_att
          exact not_three_common_neighbors_of_twoConnected hP h2 d₀ hKeq
            (by omega : 0 < (R.faceWalk d₀).length) (by omega) (by omega)
            (by omega : 0 < a_min) (by omega : 0 ≠ a_max) (by omega : a_min ≠ a_max)
            h1_0 ⟨w1, hw1, ha1'⟩ ⟨w2, hw2, ha2'⟩
            h2_0 ⟨u1, hu1, by simp only [hEq]; exact hb1'⟩
            ⟨u2, hu2, by simp only [hEq2]; exact hb2'⟩
        · obtain ⟨_, w1, hw1, ha1'⟩ := hamin_att
          obtain ⟨_, w2, hw2, ha2'⟩ := hbmax_att
          obtain ⟨_, w3, hw3, ha3'⟩ := hamax_att
          exact not_alternating_four_of_twoConnected hP h2 d₀ (Ne.symm hKeq)
            (by omega : 0 < a_min) ha_lt_b hgt (by omega)
            (by obtain ⟨w, hw, ha⟩ := h2_0; exact ⟨w, hw, ha.symm⟩)
            ⟨w1, hw1, ha1'.symm⟩ ⟨w2, hw2, ha2'.symm⟩ ⟨w3, hw3, ha3'.symm⟩
      · obtain ⟨_, w1, hw1, ha1'⟩ := hbmin_att
        obtain ⟨_, w2, hw2, ha2'⟩ := hamin_att
        obtain ⟨_, w3, hw3, ha3'⟩ := hbmax_att
        exact not_alternating_four_of_twoConnected hP h2 d₀ hKeq
          (by omega : 0 < b_min) h2' ha_lt_b (by omega)
          (by obtain ⟨w, hw, ha⟩ := h1_0; exact ⟨w, hw, ha.symm⟩)
          ⟨w1, hw1, ha1'.symm⟩ ⟨w2, hw2, ha2'.symm⟩ ⟨w3, hw3, ha3'.symm⟩
    have hA_le : ∀ (i : ℕ) (hi : i < (R.faceWalk d₀).length), 1 ≤ i → Attach K₁ i → i ≤ a_max :=
      fun i hi hi1 hAt ↦ Finset.le_max' A i (Finset.mem_filter.mpr ⟨by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega, hAt⟩)
    have hB_ge : ∀ (i : ℕ) (hi : i < (R.faceWalk d₀).length), 1 ≤ i → Attach K₂ i → b_min ≤ i :=
      fun i hi hi1 hAt ↦ Finset.min'_le B i (Finset.mem_filter.mpr ⟨by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega, hAt⟩)
    have hB_le : ∀ (i : ℕ) (hi : i < (R.faceWalk d₀).length), 1 ≤ i → Attach K₂ i → i ≤ b_max :=
      fun i hi hi1 hAt ↦ Finset.le_max' B i (Finset.mem_filter.mpr ⟨by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega, hAt⟩)
    have hA_ge : ∀ (i : ℕ) (hi : i < (R.faceWalk d₀).length), 1 ≤ i → Attach K₁ i → a_min ≤ i :=
      fun i hi hi1 hAt ↦ Finset.min'_le A i (Finset.mem_filter.mpr ⟨by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega, hAt⟩)
    rcases hdisj_ord with hle | hle
    · obtain ⟨_, w, hw, ha⟩ := hamax_att
      exact not_separated_face_components_ordered hG hP d₀ hl0 hKeq
        ha₁S ha₂S hb₁S hb₂S ha12 hb12 hadj_a hadj_b hKa₁ hKb₁ h1_0 hamax_r.1 hamax_r.2
        ⟨w, hw, ha⟩ (fun i hi hi1 h ↦ hA_le i hi hi1 ⟨hi, h⟩)
        (fun i hi hi1 h ↦ hle.trans (hB_ge i hi hi1 ⟨hi, h⟩))
    · obtain ⟨_, w, hw, ha⟩ := hbmax_att
      exact not_separated_face_components_ordered hG hP d₀ hl0 (Ne.symm hKeq)
        hb₁S hb₂S ha₁S ha₂S hb12 ha12 hadj_b hadj_a hKb₁ hKa₁ h2_0 hbmax_r.1 hbmax_r.2
        ⟨w, hw, ha⟩ (fun i hi hi1 h ↦ hB_le i hi hi1 ⟨hi, h⟩)
        (fun i hi hi1 h ↦ hle.trans (hA_ge i hi hi1 ⟨hi, h⟩))

/-- **Subclaim 9.2**: in a minimal counterexample, no three pairwise
distinct $5$-faces pairwise intersect at a single vertex. -/
theorem clCommonVertex {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G)
    {R : G.RotationScheme} (hP : IsPlanarMap R)
    {d₁ d₂ d₃ : G.Dart}
    (hl₁ : R.faceLen d₁ = 5) (hl₂ : R.faceLen d₂ = 5) (hl₃ : R.faceLen d₃ = 5)
    (hv12 : ShareFaceVertex R d₁ d₂)
    (hv23 : ShareFaceVertex R d₂ d₃)
    (hv13 : ShareFaceVertex R d₁ d₃) : False := by
  classical
  have h2 := clTwoConnected hG
  let F₁ := R.faceWalk d₁
  let F₂ := R.faceWalk d₂
  let F₃ := R.faceWalk d₃
  have hC₁ : IsCycleList G F₁ := isCycleList_faceWalk hP h2 d₁
  have hC₂ : IsCycleList G F₂ := isCycleList_faceWalk hP h2 d₂
  have hC₃ : IsCycleList G F₃ := isCycleList_faceWalk hP h2 d₃
  have hlen₁ : F₁.length = 5 := by rw [R.length_faceWalk, hl₁]
  have hlen₂ : F₂.length = 5 := by rw [R.length_faceWalk, hl₂]
  have hlen₃ : F₃.length = 5 := by rw [R.length_faceWalk, hl₃]
  obtain ⟨x₁₂, hI12⟩ := hv12
  obtain ⟨x₂₃, hI23⟩ := hv23
  obtain ⟨x₃₁, hI13⟩ := hv13
  have hx12_m : x₁₂ ∈ F₁ ∧ x₁₂ ∈ F₂ :=
    show x₁₂ ∈ {v | v ∈ F₁ ∧ v ∈ F₂} from hI12.symm ▸ Set.mem_singleton x₁₂
  have hx23_m : x₂₃ ∈ F₂ ∧ x₂₃ ∈ F₃ :=
    show x₂₃ ∈ {v | v ∈ F₂ ∧ v ∈ F₃} from hI23.symm ▸ Set.mem_singleton x₂₃
  have hx31_m : x₃₁ ∈ F₁ ∧ x₃₁ ∈ F₃ :=
    show x₃₁ ∈ {v | v ∈ F₁ ∧ v ∈ F₃} from hI13.symm ▸ Set.mem_singleton x₃₁
  have hint12 : ∀ v ∈ F₁, v ∈ F₂ → v = x₁₂ := fun v h1 h2' ↦
    Set.mem_singleton_iff.mp (hI12 ▸ (⟨h1, h2'⟩ : v ∈ {w | w ∈ F₁ ∧ w ∈ F₂}))
  have hint23 : ∀ v ∈ F₂, v ∈ F₃ → v = x₂₃ := fun v h2' h3 ↦
    Set.mem_singleton_iff.mp (hI23 ▸ (⟨h2', h3⟩ : v ∈ {w | w ∈ F₂ ∧ w ∈ F₃}))
  have hint13 : ∀ v ∈ F₁, v ∈ F₃ → v = x₃₁ := fun v h1 h3 ↦
    Set.mem_singleton_iff.mp (hI13 ▸ (⟨h1, h3⟩ : v ∈ {w | w ∈ F₁ ∧ w ∈ F₃}))
  by_cases hsame : x₁₂ = x₂₃
  · -- Case 2: `F₁ ∩ F₂ ∩ F₃ = {x}`
    set x := x₁₂
    have hx31 : x₃₁ = x := (hint13 x hx12_m.1 (hsame ▸ hx23_m.2)).symm
    have h12' : ∀ v ∈ F₁, v ∈ F₂ → v = x := hint12
    have h23' : ∀ v ∈ F₂, v ∈ F₃ → v = x := fun v hv2 hv3 ↦ (hint23 v hv2 hv3).trans hsame.symm
    have h31' : ∀ v ∈ F₃, v ∈ F₁ → v = x := fun v hv3 hv1 ↦ (hint13 v hv1 hv3).trans hx31
    have hxF₁ : x ∈ F₁ := hx12_m.1
    have hxF₂ : x ∈ F₂ := hx12_m.2
    have hxF₃ : x ∈ F₃ := hsame ▸ hx23_m.2
    let U₃ : Set V := {v | v ∈ F₁ ∨ v ∈ F₂ ∨ v ∈ F₃}
    -- Step 2a: no component of `G - U₃` touches all three `Fᵢ \ {x}`
    have hno_tripod : ∀ (C : (G.induce U₃ᶜ).ConnectedComponent)
        {u₁ u₂ u₃ : V}, u₁ ∈ F₁ → u₂ ∈ F₂ → u₃ ∈ F₃ → u₁ ≠ x → u₂ ≠ x → u₃ ≠ x →
        (∃ w : (U₃ᶜ : Set V), (G.induce U₃ᶜ).connectedComponentMk w = C ∧ G.Adj w.1 u₁) →
        (∃ w : (U₃ᶜ : Set V), (G.induce U₃ᶜ).connectedComponentMk w = C ∧ G.Adj w.1 u₂) →
        (∃ w : (U₃ᶜ : Set V), (G.induce U₃ᶜ).connectedComponentMk w = C ∧ G.Adj w.1 u₃) →
        False := by
      intro C u₁ u₂ u₃ hu₁ hu₂ hu₃ hu₁x hu₂x hu₃x hw₁ hw₂ hw₃
      have hu12 : u₁ ≠ u₂ := fun h ↦ hu₁x (h12' u₁ hu₁ (h ▸ hu₂))
      have hu13 : u₁ ≠ u₃ := fun h ↦ hu₁x (h31' u₁ (h ▸ hu₃) hu₁)
      have hu23 : u₂ ≠ u₃ := fun h ↦ hu₂x (h23' u₂ hu₂ (h ▸ hu₃))
      obtain ⟨z, hz, π₁, π₂, π₃, _, hπ₁, hπ₂, hπ₃, _, _, _, hπ1d, hπ2d, hπ3d,
          hπ12, hπ13, hπ23⟩ :=
        exists_tripod_of_component (S := U₃) C (Or.inl hu₁) (Or.inr (Or.inl hu₂))
          (Or.inr (Or.inr hu₃)) hu12 hu13 hu23 hw₁ hw₂ hw₃
      have hsup_eq : ∀ {a b : V} (q : G.Walk a b) {w : V},
          w ∈ q.support → w ∈ q.support.dropLast ∨ w = b := fun {a b} q w hw ↦ by
        have h : q.support = q.support.dropLast ++ [b] := by
          conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil q)]
          rw [Walk.getLast_support]
        rwa [h, List.mem_append, List.mem_singleton] at hw
      have h1C : ∀ w ∈ π₁.support, (w ∈ F₁ → w = u₁) ∧ w ∉ F₂ ∧ w ∉ F₃ := fun w hw ↦ by
        rcases hsup_eq π₁ hw with hd | hw_eq
        · obtain ⟨hnot, _⟩ := hπ1d w hd
          exact ⟨fun h ↦ (hnot (Or.inl h)).elim, fun h ↦ hnot (Or.inr (Or.inl h)),
            fun h ↦ hnot (Or.inr (Or.inr h))⟩
        · rw [hw_eq]
          exact ⟨fun _ ↦ rfl, fun h ↦ hu₁x (h12' u₁ hu₁ h), fun h ↦ hu₁x (h31' u₁ h hu₁)⟩
      have h2C : ∀ w ∈ π₂.support, w ∉ F₁ ∧ (w ∈ F₂ → w = u₂) ∧ w ∉ F₃ := fun w hw ↦ by
        rcases hsup_eq π₂ hw with hd | hw_eq
        · obtain ⟨hnot, _⟩ := hπ2d w hd
          exact ⟨fun h ↦ hnot (Or.inl h), fun h ↦ (hnot (Or.inr (Or.inl h))).elim,
            fun h ↦ hnot (Or.inr (Or.inr h))⟩
        · rw [hw_eq]
          exact ⟨fun h ↦ hu₂x (h12' u₂ h hu₂), fun _ ↦ rfl, fun h ↦ hu₂x (h23' u₂ hu₂ h)⟩
      have h3C : ∀ w ∈ π₃.support, w ∉ F₁ ∧ w ∉ F₂ ∧ (w ∈ F₃ → w = u₃) := fun w hw ↦ by
        rcases hsup_eq π₃ hw with hd | hw_eq
        · obtain ⟨hnot, _⟩ := hπ3d w hd
          exact ⟨fun h ↦ hnot (Or.inl h), fun h ↦ hnot (Or.inr (Or.inl h)),
            fun h ↦ (hnot (Or.inr (Or.inr h))).elim⟩
        · rw [hw_eq]
          exact ⟨fun h ↦ hu₃x (h31' u₃ hu₃ h), fun h ↦ hu₃x (h23' u₃ h hu₃), fun _ ↦ rfl⟩
      have hhd : ∀ {b₁ b₂ : V} (q₁ : G.Walk z b₁) (q₂ : G.Walk z b₂),
          (∀ w ∈ q₁.support.tail, w ∉ q₂.support) →
          ∀ w ∈ q₁.support, w ∈ q₂.support → w = z := fun q₁ q₂ h w h1' h2' ↦ by
        rw [walk_support_eq_cons_tail q₁, List.mem_cons] at h1'
        exact h1'.resolve_right fun ht ↦ h w ht h2'
      exact hG.2.1 (leThreeCyclePath hC₁ hC₂ hC₃ (by rw [hlen₁]; exact ⟨2, rfl⟩)
        (by rw [hlen₂]; exact ⟨2, rfl⟩) (by rw [hlen₃]; exact ⟨2, rfl⟩)
        (by omega) (by omega) hxF₁ hxF₂ hxF₃ h12' h23' h31' hu₁ hu₂ hu₃ hu₁x hu₂x hu₃x
        hπ₁ hπ₂ hπ₃ h1C h2C h3C (hhd π₁ π₂ hπ12) (hhd π₂ π₃ hπ23)
        (fun w h3' h1' ↦ hhd π₁ π₃ hπ13 w h1' h3'))
    -- Step 2b: extract paths `p₁ : F₁ \ {x} → F₂ \ {x}` avoiding `F₃`, cyclically
    obtain ⟨y₁, z₂, p₁, hp₁, hy₁, hz₂, h1av, h1C⟩ :=
      exists_path_avoiding_third_face hG hP hl₁ hl₂ hl₃ hxF₁ hxF₂ hxF₃
        (fun v h1 h3 ↦ h31' v h3 h1) h23'
    obtain ⟨y₂, z₃, p₂, hp₂, hy₂, hz₃, h2av, h2C⟩ :=
      exists_path_avoiding_third_face hG hP hl₂ hl₃ hl₁ hxF₂ hxF₃ hxF₁
        (fun v h2' h1 ↦ h12' v h1 h2') h31'
    obtain ⟨y₃, z₁, p₃, hp₃, hy₃, hz₁, h3av, h3C⟩ :=
      exists_path_avoiding_third_face hG hP hl₃ hl₁ hl₂ hxF₃ hxF₁ hxF₂
        (fun v h3 h2' ↦ h23' v h2' h3) h12'
    have hy₁x : y₁ ≠ x := fun h ↦ h1av y₁ (Walk.start_mem_support p₁) (h ▸ hxF₃)
    have hz₂x : z₂ ≠ x := fun h ↦ h1av z₂ (Walk.end_mem_support p₁) (h ▸ hxF₃)
    have hy₂x : y₂ ≠ x := fun h ↦ h2av y₂ (Walk.start_mem_support p₂) (h ▸ hxF₁)
    have hz₃x : z₃ ≠ x := fun h ↦ h2av z₃ (Walk.end_mem_support p₂) (h ▸ hxF₁)
    have hy₃x : y₃ ≠ x := fun h ↦ h3av y₃ (Walk.start_mem_support p₃) (h ▸ hxF₂)
    have hz₁x : z₁ ≠ x := fun h ↦ h3av z₁ (Walk.end_mem_support p₃) (h ▸ hxF₂)
    have h1U : ∀ w ∈ p₁.support, w ∈ U₃ → w = y₁ ∨ w = z₂ := fun w hw hwU ↦ by
      rcases hwU with h1' | h2' | h3'
      · exact Or.inl ((h1C w hw).1 h1')
      · exact Or.inr ((h1C w hw).2 h2')
      · exact (h1av w hw h3').elim
    have h2U : ∀ w ∈ p₂.support, w ∈ U₃ → w = y₂ ∨ w = z₃ := fun w hw hwU ↦ by
      rcases hwU with h1' | h2' | h3'
      · exact (h2av w hw h1').elim
      · exact Or.inl ((h2C w hw).1 h2')
      · exact Or.inr ((h2C w hw).2 h3')
    have h3U : ∀ w ∈ p₃.support, w ∈ U₃ → w = y₃ ∨ w = z₁ := fun w hw hwU ↦ by
      rcases hwU with h1' | h2' | h3'
      · exact Or.inr ((h3C w hw).2 h1')
      · exact (h3av w hw h2').elim
      · exact Or.inl ((h3C w hw).1 h3')
    have hd12 : ∀ z ∈ p₁.support, z ∈ p₂.support → (z = y₁ ∨ z = z₂) ∧ (z = y₂ ∨ z = z₃) := by
      intro z hz1 hz2
      by_cases hzU : z ∈ U₃
      · exact ⟨h1U z hz1 hzU, h2U z hz2 hzU⟩
      · exfalso
        have hw1 := exists_comp_adj_end_of_path_mem hp₁.reverse (Or.inl hy₁)
          (fun w hw hwU ↦ (h1U w (by simpa [Walk.support_reverse] using hw) hwU).symm)
          (by simpa [Walk.support_reverse] using hz1) hzU
        have hw2 := exists_comp_adj_end_of_path_mem hp₁ (Or.inr (Or.inl hz₂)) h1U hz1 hzU
        have hw3 := exists_comp_adj_end_of_path_mem hp₂ (Or.inr (Or.inr hz₃)) h2U hz2 hzU
        exact hno_tripod ((G.induce U₃ᶜ).connectedComponentMk ⟨z, hzU⟩) hy₁ hz₂ hz₃ hy₁x hz₂x hz₃x
          hw1 hw2 hw3
    have hd23 : ∀ z ∈ p₂.support, z ∈ p₃.support → (z = y₂ ∨ z = z₃) ∧ (z = y₃ ∨ z = z₁) := by
      intro z hz2 hz3
      by_cases hzU : z ∈ U₃
      · exact ⟨h2U z hz2 hzU, h3U z hz3 hzU⟩
      · exfalso
        have hw1 := exists_comp_adj_end_of_path_mem hp₃ (Or.inl hz₁) h3U hz3 hzU
        have hw2 := exists_comp_adj_end_of_path_mem hp₂.reverse (Or.inr (Or.inl hy₂))
          (fun w hw hwU ↦ (h2U w (by simpa [Walk.support_reverse] using hw) hwU).symm)
          (by simpa [Walk.support_reverse] using hz2) hzU
        have hw3 := exists_comp_adj_end_of_path_mem hp₂ (Or.inr (Or.inr hz₃)) h2U hz2 hzU
        exact hno_tripod ((G.induce U₃ᶜ).connectedComponentMk ⟨z, hzU⟩) hz₁ hy₂ hz₃ hz₁x hy₂x hz₃x
          hw1 hw2 hw3
    have hd31 : ∀ z ∈ p₃.support, z ∈ p₁.support → (z = y₃ ∨ z = z₁) ∧ (z = y₁ ∨ z = z₂) := by
      intro z hz3 hz1
      by_cases hzU : z ∈ U₃
      · exact ⟨h3U z hz3 hzU, h1U z hz1 hzU⟩
      · exfalso
        have hw1 := exists_comp_adj_end_of_path_mem hp₃ (Or.inl hz₁) h3U hz3 hzU
        have hw2 := exists_comp_adj_end_of_path_mem hp₁ (Or.inr (Or.inl hz₂)) h1U hz1 hzU
        have hw3 := exists_comp_adj_end_of_path_mem hp₃.reverse (Or.inr (Or.inr hy₃))
          (fun w hw hwU ↦ (h3U w (by simpa [Walk.support_reverse] using hw) hwU).symm)
          (by simpa [Walk.support_reverse] using hz3) hzU
        exact hno_tripod ((G.induce U₃ᶜ).connectedComponentMk ⟨z, hzU⟩) hz₁ hz₂ hy₃ hz₁x hz₂x hy₃x
          hw1 hw2 hw3
    exact hG.2.1 (leThreeCycleBridge hC₁ hC₂ hC₃ (by rw [hlen₁]; exact ⟨2, rfl⟩)
      (by rw [hlen₂]; exact ⟨2, rfl⟩) (by rw [hlen₃]; exact ⟨2, rfl⟩)
      (by omega) (by omega) hxF₁ hxF₂ hxF₃ h12' h23' h31' hp₁ hp₂ hp₃
      hy₁ hz₂ hy₂ hz₃ hy₃ hz₁ h1av h2av h3av h1C h2C h3C hd12 hd23 hd31)
  · -- Case 1: `x₁₂, x₂₃, x₃₁` are pairwise distinct → odd necklace `N^o`
    have h23_31 : x₂₃ ≠ x₃₁ := fun h ↦ hsame (hint12 x₂₃ (h ▸ hx31_m.1) hx23_m.1).symm
    have h31_12 : x₃₁ ≠ x₁₂ := fun h ↦ hsame (hint23 x₁₂ hx12_m.2 (h ▸ hx31_m.2))
    have hR₁ := isAdjustablePath_of_odd_isCycleList hC₁ (by rw [hlen₁]; exact ⟨2, rfl⟩)
      hx31_m.1 hx12_m.1 h31_12
    have hR₂ := isAdjustablePath_of_odd_isCycleList hC₂ (by rw [hlen₂]; exact ⟨2, rfl⟩)
      hx12_m.2 hx23_m.1 hsame
    have hR₃ := isAdjustablePath_of_odd_isCycleList hC₃ (by rw [hlen₃]; exact ⟨2, rfl⟩)
      hx23_m.2 hx31_m.2 h23_31
    exact hG.2.1 (hasCycleDivFour_of_oddNecklace h31_12 hsame h23_31
      (fun v ⟨h1, h2'⟩ ↦ Set.mem_singleton_iff.mpr (hint12 v h1 h2'))
      (fun v ⟨h2', h3⟩ ↦ Set.mem_singleton_iff.mpr (hint23 v h2' h3))
      (fun v ⟨h3, h1⟩ ↦ Set.mem_singleton_iff.mpr (hint13 v h1 h3)) hR₁ hR₂ hR₃)

end SubclaimCommonVertex

/-! ### 4. Claim 9 and Euler's Formula Contradiction -/

section ClaimNineAndEuler

private lemma exists_three_distinct_of_three_le_card {α : Type*}
    {s : Finset α} (h : 3 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h1 : 2 ≤ (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase a).card)
  have h2 : 1 ≤ ((s.erase a).erase b).card := by rw [Finset.card_erase_of_mem hb]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase a).erase b).card)
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hbs : b ∈ s := (Finset.mem_erase.mp hb).2
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hcs : c ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
  exact ⟨a, ha, b, hbs, c, hcs, hba.symm, hcb.symm, hca.symm⟩

/-- **Claim 9**: in a genus-zero planar map of a minimal counterexample,
there are at most five $5$-faces. -/
theorem card_fiveFaces_le_five {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {R : G.RotationScheme} (hP : IsPlanarMap R) :
    (Finset.univ.filter (fun f : FaceOrbit R ↦ faceOrbitLen R f = 5)).card ≤ 5 := by
  classical
  let S₅ := Finset.univ.filter (fun f : FaceOrbit R ↦ faceOrbitLen R f = 5)
  change S₅.card ≤ 5
  by_contra hgt
  have h6 : 6 ≤ S₅.card := by omega
  have hlen_out : ∀ f ∈ S₅, R.faceLen f.out = 5 := fun f hf ↦ by
    have hfl : faceOrbitLen R f = 5 := (Finset.mem_filter.mp hf).2
    rw [← faceOrbitLen_mk R f.out, Quotient.out_eq f]; exact hfl
  have hne_sc : ∀ {f₁ f₂ : FaceOrbit R}, f₁ ≠ f₂ → ¬ R.facePerm.SameCycle f₁.out f₂.out :=
    fun {f₁ f₂} hne hsc ↦ hne (by
      rw [← Quotient.out_eq f₁, ← Quotient.out_eq f₂]; exact Quotient.sound hsc)
  obtain ⟨f₀, hf₀⟩ := Finset.card_pos.mp (by omega : 0 < S₅.card)
  let T := S₅.erase f₀
  have hT5 : 5 ≤ T.card := by rw [Finset.card_erase_of_mem hf₀]; omega
  let Tv := T.filter (fun f ↦ ShareFaceVertex R f₀.out f.out)
  let Tp := T.filter (fun f ↦ ShareFaceP3 R f₀.out f.out)
  have hT_sub : T ⊆ Tv ∪ Tp := by
    intro f hf
    have hfne : f ≠ f₀ := (Finset.mem_erase.mp hf).1
    have hfS : f ∈ S₅ := (Finset.mem_erase.mp hf).2
    rcases fiveFaces_intersect_vertex_or_p3 hG hP (hne_sc hfne.symm)
        (hlen_out f₀ hf₀) (hlen_out f hfS) with hv | hp
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, hv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, hp⟩)
  have hsum : 5 ≤ Tv.card + Tp.card :=
    hT5.trans ((Finset.card_le_card hT_sub).trans (Finset.card_union_le Tv Tp))
  by_cases hTv : 3 ≤ Tv.card
  · obtain ⟨f₁, hf₁, f₂, hf₂, f₃, hf₃, h12, h23, h13⟩ :=
      exists_three_distinct_of_three_le_card hTv
    have hf₁T := (Finset.mem_filter.mp hf₁).1
    have hf₂T := (Finset.mem_filter.mp hf₂).1
    have hf₃T := (Finset.mem_filter.mp hf₃).1
    have hv01 := (Finset.mem_filter.mp hf₁).2
    have hv02 := (Finset.mem_filter.mp hf₂).2
    have hv03 := (Finset.mem_filter.mp hf₃).2
    have hf₁S := (Finset.mem_erase.mp hf₁T).2
    have hf₂S := (Finset.mem_erase.mp hf₂T).2
    have hf₃S := (Finset.mem_erase.mp hf₃T).2
    have hp12 : ShareFaceP3 R f₁.out f₂.out :=
      (fiveFaces_intersect_vertex_or_p3 hG hP (hne_sc h12)
        (hlen_out f₁ hf₁S) (hlen_out f₂ hf₂S)).resolve_left fun hv12 ↦
        clCommonVertex hG hP (hlen_out f₀ hf₀) (hlen_out f₁ hf₁S) (hlen_out f₂ hf₂S)
          hv01 hv12 hv02
    have hp23 : ShareFaceP3 R f₂.out f₃.out :=
      (fiveFaces_intersect_vertex_or_p3 hG hP (hne_sc h23)
        (hlen_out f₂ hf₂S) (hlen_out f₃ hf₃S)).resolve_left fun hv23 ↦
        clCommonVertex hG hP (hlen_out f₀ hf₀) (hlen_out f₂ hf₂S) (hlen_out f₃ hf₃S)
          hv02 hv23 hv03
    have hp13 : ShareFaceP3 R f₁.out f₃.out :=
      (fiveFaces_intersect_vertex_or_p3 hG hP (hne_sc h13)
        (hlen_out f₁ hf₁S) (hlen_out f₃ hf₃S)).resolve_left fun hv13 ↦
        clCommonVertex hG hP (hlen_out f₀ hf₀) (hlen_out f₁ hf₁S) (hlen_out f₃ hf₃S)
          hv01 hv13 hv03
    exact clCommonP3 hG hP (hne_sc h12) (hne_sc h23) (hne_sc h13)
      (hlen_out f₂ hf₂S) hp12 hp23 hp13
  · have hTp : 3 ≤ Tp.card := by omega
    obtain ⟨f₁, hf₁, f₂, hf₂, f₃, hf₃, h12, h23, h13⟩ :=
      exists_three_distinct_of_three_le_card hTp
    have hf₁T := (Finset.mem_filter.mp hf₁).1
    have hf₂T := (Finset.mem_filter.mp hf₂).1
    have hf₃T := (Finset.mem_filter.mp hf₃).1
    have hp01 := (Finset.mem_filter.mp hf₁).2
    have hp02 := (Finset.mem_filter.mp hf₂).2
    have hp03 := (Finset.mem_filter.mp hf₃).2
    have h01 : f₀ ≠ f₁ := (Finset.mem_erase.mp hf₁T).1.symm
    have h02 : f₀ ≠ f₂ := (Finset.mem_erase.mp hf₂T).1.symm
    have h03 : f₀ ≠ f₃ := (Finset.mem_erase.mp hf₃T).1.symm
    have hf₁S := (Finset.mem_erase.mp hf₁T).2
    have hf₂S := (Finset.mem_erase.mp hf₂T).2
    have hf₃S := (Finset.mem_erase.mp hf₃T).2
    have hv12 : ShareFaceVertex R f₁.out f₂.out :=
      (fiveFaces_intersect_vertex_or_p3 hG hP (hne_sc h12)
        (hlen_out f₁ hf₁S) (hlen_out f₂ hf₂S)).resolve_right fun hp12 ↦
        clCommonP3 hG hP (hne_sc h01) (hne_sc h12) (hne_sc h02)
          (hlen_out f₁ hf₁S) hp01 hp12 hp02
    have hv23 : ShareFaceVertex R f₂.out f₃.out :=
      (fiveFaces_intersect_vertex_or_p3 hG hP (hne_sc h23)
        (hlen_out f₂ hf₂S) (hlen_out f₃ hf₃S)).resolve_right fun hp23 ↦
        clCommonP3 hG hP (hne_sc h02) (hne_sc h23) (hne_sc h03)
          (hlen_out f₂ hf₂S) hp02 hp23 hp03
    have hv13 : ShareFaceVertex R f₁.out f₃.out :=
      (fiveFaces_intersect_vertex_or_p3 hG hP (hne_sc h13)
        (hlen_out f₁ hf₁S) (hlen_out f₃ hf₃S)).resolve_right fun hp13 ↦
        clCommonP3 hG hP (hne_sc h01) (hne_sc h13) (hne_sc h03)
          (hlen_out f₁ hf₁S) hp01 hp13 hp03
    exact clCommonVertex hG hP (hlen_out f₁ hf₁S) (hlen_out f₂ hf₂S) (hlen_out f₃ hf₃S)
      hv12 hv23 hv13

/-- **Final Euler's formula contradiction (`main.tex` lines 610–616)**: combining Claims 8 and 9
($f_3 \le 1$, $f_4 = 0$, $f_5 \le 5$) with Euler's formula contradicts
$e(G) > \lfloor \frac{19}{12}(n - 1) \rfloor$ for $n \ge 8$; hence no finite simple graph is a
minimal counterexample to Theorem 1. -/
theorem not_isMinCounterexample {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G) : False := by
  classical
  have h2 := clTwoConnected hG
  obtain ⟨R, hP⟩ := exists_isPlanarMap_of_not_hasCycleDivFour_of_isVertexConnected_two hG.2.1 h2
  let F3 := Finset.univ.filter (fun f : FaceOrbit R ↦ faceOrbitLen R f = 3)
  let F5 := Finset.univ.filter (fun f : FaceOrbit R ↦ faceOrbitLen R f = 5)
  let F6 := Finset.univ.filter (fun f : FaceOrbit R ↦ 6 ≤ faceOrbitLen R f)
  have hf3_le : F3.card ≤ 1 := card_threeFaces_le_one hG hP
  have hf5_le : F5.card ≤ 5 := card_fiveFaces_le_five hG hP
  have hdisj35 : Disjoint F3 F5 := Finset.disjoint_filter.mpr fun _ _ h3 h5 ↦ by omega
  have hdisj35_6 : Disjoint (F3 ∪ F5) F6 := Finset.disjoint_left.mpr fun f hf35 hf6 ↦ by
    have h6 := (Finset.mem_filter.mp hf6).2
    rcases Finset.mem_union.mp hf35 with h3 | h5
    · have := (Finset.mem_filter.mp h3).2; omega
    · have := (Finset.mem_filter.mp h5).2; omega
  have hunion : F3 ∪ F5 ∪ F6 = Finset.univ := by
    ext f
    simp only [F3, F5, F6, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hge3 := three_le_faceOrbitLen hP h2 f
    have hnd4 := not_four_dvd_faceOrbitLen hP h2 hG.2.1 f
    have hne4 : faceOrbitLen R f ≠ 4 := fun h ↦ hnd4 (by rw [h])
    omega
  have hFcard : Fintype.card (FaceOrbit R) = F3.card + F5.card + F6.card := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj35_6,
      Finset.card_union_of_disjoint hdisj35]
  have hsum_eq := sum_faceOrbitLen_eq_two_mul_card_edgeFinset G R
  have hsum_ge : 3 * F3.card + 5 * F5.card + 6 * F6.card ≤ 2 * G.edgeFinset.card := by
    rw [← hsum_eq, ← hunion, Finset.sum_union hdisj35_6, Finset.sum_union hdisj35]
    have hs3 : ∑ f ∈ F3, faceOrbitLen R f = 3 * F3.card := by
      rw [Finset.sum_congr rfl fun f hf ↦ (Finset.mem_filter.mp hf).2, Finset.sum_const,
        smul_eq_mul, mul_comm]
    have hs5 : ∑ f ∈ F5, faceOrbitLen R f = 5 * F5.card := by
      rw [Finset.sum_congr rfl fun f hf ↦ (Finset.mem_filter.mp hf).2, Finset.sum_const,
        smul_eq_mul, mul_comm]
    have hs6 : 6 * F6.card ≤ ∑ f ∈ F6, faceOrbitLen R f := by
      calc 6 * F6.card = ∑ _f ∈ F6, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ f ∈ F6, faceOrbitLen R f :=
          Finset.sum_le_sum fun f hf ↦ (Finset.mem_filter.mp hf).2
    omega
  have heuler := euler_formula_twoConnected hP h2
  have hn8 : 8 ≤ Fintype.card V := hG.1
  have hlt := hG.lt_card_edgeFinset_nat
  omega

end ClaimNineAndEuler

end Papers.arxiv_2312_09999

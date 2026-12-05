module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Simón Piga, Bjarne Schülke,
   "Simplicial Tur\'an problems", arXiv:2310.01822, https://arxiv.org/abs/2310.01822. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01822.Defs
public import Papers.arxiv_2310_01822.BowtieLink
public import Papers.arxiv_2310_01822.BowtieUpper

import Mathlib.Tactic.FinCases

/-!
# Pair Symmetrization on the Matching `M` for `bowtieComplex`

Formalization of Remark 2.10 (pair symmetrization on `M`) for Conlon, Piga, and Schülke's
*Simplicial Turán problems* (`arXiv:2310.01822`), under standard Lean axioms.

## Main declarations

- `pairFaceX`, `pairFaceY`, `pairFaceXY`, `pairSymmetrize`.
- `pairSymmetrize_edgeCount_ge`, `pairSymmetrize_not_embeds_bowtie`,
  `exists_pairSymmetrized_of_not_embeds`.

## Source correspondence

`main.tex`: Section 2, Remark 2.10 (lines 969–1037,
`\eqref{eq:biggerpair}`). Note: the proof of `B ⊈ H'` handles both `v₂ = x` and `v₃ = x`
identically via `lem_V2_only_one_star`, and in the cross case `(x, y')` / `(y, x')` the `2`-edge
`xy ∈ E(H)` directly yields `B ⊆ H`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2310_01822

section PairSymmetrization

variable {V : Type*} [DecidableEq V]

/-- The link-face family `E_x(x, y) = \{e \setminus \{x\} : e \in E(H),\ e \cap \{x, y\} = \{x\}\}`.
-/
def pairFaceX (H : SimplicialComplex V) (x y : V) : Finset (Finset V) :=
  (H.faces.filter (fun e ↦ x ∈ e ∧ y ∉ e)).image (·.erase x)

/-- The link-face family `E_y(x, y) = \{e \setminus \{y\} : e \in E(H),\ e \cap \{x, y\} = \{y\}\}`.
-/
def pairFaceY (H : SimplicialComplex V) (x y : V) : Finset (Finset V) :=
  (H.faces.filter (fun e ↦ y ∈ e ∧ x ∉ e)).image (·.erase y)

/-- The link-face family
`E_{xy}(x, y) = \{e \setminus \{x, y\} : e \in E(H),\ e \cap \{x, y\} = \{x, y\}\}`. -/
def pairFaceXY (H : SimplicialComplex V) (x y : V) : Finset (Finset V) :=
  (H.faces.filter (fun e ↦ x ∈ e ∧ y ∈ e)).image (fun e ↦ (e.erase x).erase y)

@[simp, grind =]
lemma mem_pairFaceX_iff {H : SimplicialComplex V} {x y : V} (hxy : x ≠ y) {s : Finset V} :
    s ∈ pairFaceX H x y ↔ x ∉ s ∧ y ∉ s ∧ insert x s ∈ H.faces := by
  simp only [pairFaceX, Finset.mem_image, Finset.mem_filter]
  refine ⟨?_, fun ⟨hx, hy, he⟩ ↦ ⟨insert x s, ⟨he, by simp, by simp [hxy.symm, hy]⟩,
    Finset.erase_insert hx⟩⟩
  rintro ⟨e, ⟨he, hxe, hye⟩, rfl⟩
  exact ⟨Finset.notMem_erase x e, fun h ↦ hye (Finset.mem_of_mem_erase h),
    by rwa [Finset.insert_erase hxe]⟩

@[simp, grind =]
lemma mem_pairFaceY_iff {H : SimplicialComplex V} {x y : V} (hxy : x ≠ y) {s : Finset V} :
    s ∈ pairFaceY H x y ↔ x ∉ s ∧ y ∉ s ∧ insert y s ∈ H.faces := by
  rw [show pairFaceY H x y = pairFaceX H y x from rfl, mem_pairFaceX_iff (Ne.symm hxy)]
  tauto

@[simp, grind =]
lemma mem_pairFaceXY_iff {H : SimplicialComplex V} {x y : V} (hxy : x ≠ y) {s : Finset V} :
    s ∈ pairFaceXY H x y ↔ x ∉ s ∧ y ∉ s ∧ insert x (insert y s) ∈ H.faces := by
  simp only [pairFaceXY, Finset.mem_image, Finset.mem_filter]
  refine ⟨?_, fun ⟨hx, hy, he⟩ ↦ ⟨insert x (insert y s), ⟨he, by simp, by simp⟩, by
    rw [Finset.erase_insert (by simp [hxy, hx]), Finset.erase_insert hy]⟩⟩
  rintro ⟨e, ⟨he, hxe, hye⟩, rfl⟩
  refine ⟨fun h ↦ Finset.notMem_erase x e (Finset.mem_of_mem_erase h),
    Finset.notMem_erase y _, ?_⟩
  rwa [Finset.insert_erase (Finset.mem_erase.mpr ⟨hxy.symm, hye⟩), Finset.insert_erase hxe]

lemma pairFaceX_swap (H : SimplicialComplex V) (x y : V) :
    pairFaceX H y x = pairFaceY H x y :=
  rfl

lemma pairFaceY_swap (H : SimplicialComplex V) (x y : V) :
    pairFaceY H y x = pairFaceX H x y :=
  rfl

lemma pairFaceXY_swap (H : SimplicialComplex V) (x y : V) :
    pairFaceXY H y x = pairFaceXY H x y := by
  have her : ∀ a : Finset V, (a.erase y).erase x = (a.erase x).erase y := fun a ↦ by
    ext z; simp only [Finset.mem_erase]; tauto
  ext s; simp only [pairFaceXY, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨e, ⟨he, hy, hx⟩, h⟩ ↦ ⟨e, ⟨he, hx, hy⟩, by rw [← h, her e]⟩,
    fun ⟨e, ⟨he, hx, hy⟩, h⟩ ↦ ⟨e, ⟨he, hy, hx⟩, by rw [← h, her e]⟩⟩

lemma card_pairFaceX_eq (H : SimplicialComplex V) (x y : V) :
    #(pairFaceX H x y) = #(H.faces.filter (fun e ↦ x ∈ e ∧ y ∉ e)) := by
  refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ ?_
  have hx₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2.1
  have hx₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2.1
  rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, hEq]

lemma card_pairFaceY_eq (H : SimplicialComplex V) (x y : V) :
    #(pairFaceY H x y) = #(H.faces.filter (fun e ↦ y ∈ e ∧ x ∉ e)) :=
  card_pairFaceX_eq H y x

lemma card_pairFaceXY_eq (H : SimplicialComplex V) (x y : V) :
    #(pairFaceXY H x y) = #(H.faces.filter (fun e ↦ x ∈ e ∧ y ∈ e)) := by
  refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ ?_
  have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2
  have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2
  by_cases hxy : x = y
  · subst hxy
    have := congrArg (insert x) hEq
    simpa [Finset.erase_idem, Finset.insert_erase h1.1, Finset.insert_erase h2.1] using this
  · have := congrArg (fun s ↦ insert x (insert y s)) hEq
    rwa [Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hxy, h1.2⟩),
      Finset.insert_erase h1.1,
      Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hxy, h2.2⟩),
      Finset.insert_erase h2.1] at this

lemma sum_card_pairFace_eq (H : SimplicialComplex V) (x y : V) :
    #(pairFaceX H x y) + #(pairFaceY H x y) + #(pairFaceXY H x y) =
      #(H.faces.filter (fun e ↦ x ∈ e ∨ y ∈ e)) := by
  rw [card_pairFaceX_eq, card_pairFaceY_eq, card_pairFaceXY_eq]
  let A := H.faces.filter (fun e ↦ x ∈ e ∧ y ∉ e)
  let B := H.faces.filter (fun e ↦ y ∈ e ∧ x ∉ e)
  let C := H.faces.filter (fun e ↦ x ∈ e ∧ y ∈ e)
  have hAB : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.1
  have hAC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun e hab hc ↦ by
    have hc' := (Finset.mem_filter.mp hc).2
    rcases Finset.mem_union.mp hab with ha | hb
    · exact (Finset.mem_filter.mp ha).2.2 hc'.2
    · exact (Finset.mem_filter.mp hb).2.2 hc'.1
  have hun : A ∪ B ∪ C = H.faces.filter (fun e ↦ x ∈ e ∨ y ∈ e) := by
    ext e; simp only [A, B, C, Finset.mem_union, Finset.mem_filter]; tauto
  rw [← hun, Finset.card_union_of_disjoint hAC, Finset.card_union_of_disjoint hAB]

/-- Replacing `(x', y')` by a copy of `(x, y)` on `V`: removes all faces meeting `{x', y'}`
and inserts `{x'}`-, `{y'}`-, and `{x', y'}`-extensions of faces from `pairFaceX`, `pairFaceY`,
and `pairFaceXY` disjoint from `{x', y'}`. -/
def pairSymmetrize (H : SimplicialComplex V) (x y x' y' : V) : SimplicialComplex V where
  faces :=
    H.faces.filter (fun e ↦ x' ∉ e ∧ y' ∉ e) ∪
    ((pairFaceX H x y).filter (fun e ↦ x ≠ y ∧ x' ≠ y' ∧ x' ∉ e ∧ y' ∉ e)).image (insert x') ∪
    ((pairFaceY H x y).filter (fun e ↦ x ≠ y ∧ x' ≠ y' ∧ x' ∉ e ∧ y' ∉ e)).image (insert y') ∪
    ((pairFaceXY H x y).filter (fun e ↦ x ≠ y ∧ x' ≠ y' ∧ x' ∉ e ∧ y' ∉ e)).image
      (fun e ↦ insert x' (insert y' e))
  isLowerSet a b hba ha := by
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at ha ⊢
    rcases ha with ((⟨haH, hx', hy'⟩ | ⟨e, ⟨heX, hxy, hx'y', hx', hy'⟩, rfl⟩) |
        ⟨e, ⟨heY, hxy, hx'y', hx', hy'⟩, rfl⟩) | ⟨e, ⟨heXY, hxy, hx'y', hx', hy'⟩, rfl⟩
    · exact Or.inl (Or.inl (Or.inl ⟨H.subset_mem hba haH, fun h ↦ hx' (hba h),
        fun h ↦ hy' (hba h)⟩))
    · rcases (mem_pairFaceX_iff hxy).mp heX with ⟨hxe, hye, hxeH⟩
      by_cases hx'b : x' ∈ b
      · have hb_er : b.erase x' ⊆ e := fun z hz ↦ (Finset.mem_insert.mp
          (hba (Finset.mem_of_mem_erase hz))).resolve_left (Finset.ne_of_mem_erase hz)
        refine Or.inl (Or.inl (Or.inr ⟨b.erase x', ⟨(mem_pairFaceX_iff hxy).mpr
          ⟨fun h ↦ hxe (hb_er h), fun h ↦ hye (hb_er h),
            H.subset_mem (Finset.insert_subset_insert x hb_er) hxeH⟩,
          hxy, hx'y', fun h ↦ hx' (hb_er h), fun h ↦ hy' (hb_er h)⟩, Finset.insert_erase hx'b⟩))
      · have hb_e : b ⊆ e := fun z hz ↦
          (Finset.mem_insert.mp (hba hz)).resolve_left fun h ↦ hx'b (h ▸ hz)
        exact Or.inl (Or.inl (Or.inl ⟨H.subset_mem (hb_e.trans (Finset.subset_insert x e)) hxeH,
          fun h ↦ hx' (hb_e h), fun h ↦ hy' (hb_e h)⟩))
    · rcases (mem_pairFaceY_iff hxy).mp heY with ⟨hxe, hye, hyeH⟩
      by_cases hy'b : y' ∈ b
      · have hb_er : b.erase y' ⊆ e := fun z hz ↦ (Finset.mem_insert.mp
          (hba (Finset.mem_of_mem_erase hz))).resolve_left (Finset.ne_of_mem_erase hz)
        refine Or.inl (Or.inr ⟨b.erase y', ⟨(mem_pairFaceY_iff hxy).mpr
          ⟨fun h ↦ hxe (hb_er h), fun h ↦ hye (hb_er h),
            H.subset_mem (Finset.insert_subset_insert y hb_er) hyeH⟩,
          hxy, hx'y', fun h ↦ hx' (hb_er h), fun h ↦ hy' (hb_er h)⟩, Finset.insert_erase hy'b⟩)
      · have hb_e : b ⊆ e := fun z hz ↦
          (Finset.mem_insert.mp (hba hz)).resolve_left fun h ↦ hy'b (h ▸ hz)
        exact Or.inl (Or.inl (Or.inl ⟨H.subset_mem (hb_e.trans (Finset.subset_insert y e)) hyeH,
          fun h ↦ hx' (hb_e h), fun h ↦ hy' (hb_e h)⟩))
    · rcases (mem_pairFaceXY_iff hxy).mp heXY with ⟨hxe, hye, hxye⟩
      by_cases hx'b : x' ∈ b <;> by_cases hy'b : y' ∈ b
      · have hb_er : (b.erase x').erase y' ⊆ e := fun z hz ↦ by
          have hz1 := hba (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
          have hzx' : z ≠ x' := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)
          have hzy' : z ≠ y' := Finset.ne_of_mem_erase hz
          exact (Finset.mem_insert.mp ((Finset.mem_insert.mp hz1).resolve_left hzx')).resolve_left
            hzy'
        refine Or.inr ⟨(b.erase x').erase y',
          ⟨(mem_pairFaceXY_iff hxy).mpr ⟨fun h ↦ hxe (hb_er h), fun h ↦ hye (hb_er h),
            H.subset_mem (Finset.insert_subset_insert x (Finset.insert_subset_insert y hb_er))
              hxye⟩, hxy, hx'y', fun h ↦ hx' (hb_er h), fun h ↦ hy' (hb_er h)⟩, ?_⟩
        rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hx'y', hy'b⟩),
          Finset.insert_erase hx'b]
      · have hb_er : b.erase x' ⊆ e := fun z hz ↦ by
          have hzx' : z ≠ x' := Finset.ne_of_mem_erase hz
          have hzy' : z ≠ y' := fun h ↦ hy'b (h ▸ Finset.mem_of_mem_erase hz)
          exact (Finset.mem_insert.mp ((Finset.mem_insert.mp
            (hba (Finset.mem_of_mem_erase hz))).resolve_left hzx')).resolve_left hzy'
        refine Or.inl (Or.inl (Or.inr ⟨b.erase x',
          ⟨(mem_pairFaceX_iff hxy).mpr ⟨fun h ↦ hxe (hb_er h), fun h ↦ hye (hb_er h),
            H.subset_mem (Finset.insert_subset_insert x
              (hb_er.trans (Finset.subset_insert y e))) hxye⟩,
            hxy, hx'y', fun h ↦ hx' (hb_er h), fun h ↦ hy' (hb_er h)⟩, Finset.insert_erase hx'b⟩))
      · have hb_er : b.erase y' ⊆ e := fun z hz ↦ by
          have hzy' : z ≠ y' := Finset.ne_of_mem_erase hz
          have hzx' : z ≠ x' := fun h ↦ hx'b (h ▸ Finset.mem_of_mem_erase hz)
          exact (Finset.mem_insert.mp ((Finset.mem_insert.mp
            (hba (Finset.mem_of_mem_erase hz))).resolve_left hzx')).resolve_left hzy'
        refine Or.inl (Or.inr ⟨b.erase y',
          ⟨(mem_pairFaceY_iff hxy).mpr ⟨fun h ↦ hxe (hb_er h), fun h ↦ hye (hb_er h),
            H.subset_mem (fun z hz ↦ Finset.mem_insert_of_mem (Finset.insert_subset_insert y hb_er
              hz)) hxye⟩,
            hxy, hx'y', fun h ↦ hx' (hb_er h), fun h ↦ hy' (hb_er h)⟩, Finset.insert_erase hy'b⟩)
      · have hb_e : b ⊆ e := fun z hz ↦ by
          have hzx' : z ≠ x' := fun h ↦ hx'b (h ▸ hz)
          have hzy' : z ≠ y' := fun h ↦ hy'b (h ▸ hz)
          exact (Finset.mem_insert.mp ((Finset.mem_insert.mp (hba hz)).resolve_left
            hzx')).resolve_left hzy'
        exact Or.inl (Or.inl (Or.inl ⟨H.subset_mem (hb_e.trans ((Finset.subset_insert y e).trans
          (Finset.subset_insert x _))) hxye, fun h ↦ hx' (hb_e h), fun h ↦ hy' (hb_e h)⟩))

lemma pairSymmetrize_def (H : SimplicialComplex V) (x y x' y' : V) :
    (pairSymmetrize H x y x' y').faces =
      H.faces.filter (fun e ↦ x' ∉ e ∧ y' ∉ e) ∪
      ((pairFaceX H x y).filter (fun e ↦ x ≠ y ∧ x' ≠ y' ∧ x' ∉ e ∧ y' ∉ e)).image (insert x') ∪
      ((pairFaceY H x y).filter (fun e ↦ x ≠ y ∧ x' ≠ y' ∧ x' ∉ e ∧ y' ∉ e)).image (insert y') ∪
      ((pairFaceXY H x y).filter (fun e ↦ x ≠ y ∧ x' ≠ y' ∧ x' ∉ e ∧ y' ∉ e)).image
        (fun e ↦ insert x' (insert y' e)) :=
  rfl

lemma mem_pairSymmetrize_faces_iff {H : SimplicialComplex V} {x y x' y' : V}
    (hxy : x ≠ y) (hx'y' : x' ≠ y') {g : Finset V} :
    g ∈ (pairSymmetrize H x y x' y').faces ↔
      (x' ∉ g ∧ y' ∉ g ∧ g ∈ H.faces) ∨
      (x' ∈ g ∧ y' ∉ g ∧ g.erase x' ∈ pairFaceX H x y) ∨
      (x' ∉ g ∧ y' ∈ g ∧ g.erase y' ∈ pairFaceY H x y) ∨
      (x' ∈ g ∧ y' ∈ g ∧ (g.erase x').erase y' ∈ pairFaceXY H x y) := by
  rw [pairSymmetrize_def]
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro (((⟨hgH, hx', hy'⟩ | ⟨e, ⟨heX, _, _, hx', hy'⟩, rfl⟩) |
        ⟨e, ⟨heY, _, _, hx', hy'⟩, rfl⟩) | ⟨e, ⟨heXY, _, _, hx', hy'⟩, rfl⟩)
    · exact Or.inl ⟨hx', hy', hgH⟩
    · refine Or.inr (Or.inl ⟨Finset.mem_insert_self _ _, fun h ↦ ?_,
        by rwa [Finset.erase_insert hx']⟩)
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hx'y' h1.symm
      · exact hy' h2
    · refine Or.inr (Or.inr (Or.inl ⟨fun h ↦ ?_, Finset.mem_insert_self _ _,
        by rwa [Finset.erase_insert hy']⟩))
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hx'y' h1
      · exact hx' h2
    · refine Or.inr (Or.inr (Or.inr ⟨Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩))
      rwa [Finset.erase_insert (by simp [hx'y', hx']), Finset.erase_insert hy']
  · rintro (⟨hx', hy', hgH⟩ | ⟨hx', hy', hgX⟩ | ⟨hx', hy', hgY⟩ | ⟨hx', hy', hgXY⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨hgH, hx', hy'⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨g.erase x',
        ⟨hgX, hxy, hx'y', Finset.notMem_erase x' g, fun h ↦ hy' (Finset.mem_of_mem_erase h)⟩,
        Finset.insert_erase hx'⟩))
    · exact Or.inl (Or.inr ⟨g.erase y',
        ⟨hgY, hxy, hx'y', fun h ↦ hx' (Finset.mem_of_mem_erase h), Finset.notMem_erase y' g⟩,
        Finset.insert_erase hy'⟩)
    · refine Or.inr ⟨(g.erase x').erase y',
        ⟨hgXY, hxy, hx'y', fun h ↦ Finset.notMem_erase x' g (Finset.mem_of_mem_erase h),
          Finset.notMem_erase y' _⟩, ?_⟩
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hx'y'.symm, hy'⟩), Finset.insert_erase hx']

lemma pairSymmetrize_swap (H : SimplicialComplex V) (x y x' y' : V) :
    pairSymmetrize H y x y' x' = pairSymmetrize H x y x' y' := by
  ext g
  simp only [pairSymmetrize_def, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  have hX : pairFaceX H y x = pairFaceY H x y := rfl
  have hY : pairFaceY H y x = pairFaceX H x y := rfl
  rw [hX, hY, pairFaceXY_swap]
  constructor
  · rintro (((⟨hg, hy', hx'⟩ | ⟨a, ⟨ha, h1, h2, hy', hx'⟩, rfl⟩) |
        ⟨a, ⟨ha, h1, h2, hy', hx'⟩, rfl⟩) | ⟨a, ⟨ha, h1, h2, hy', hx'⟩, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨hg, hx', hy'⟩))
    · exact Or.inl (Or.inr ⟨a, ⟨ha, h1.symm, h2.symm, hx', hy'⟩, rfl⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨a, ⟨ha, h1.symm, h2.symm, hx', hy'⟩, rfl⟩))
    · exact Or.inr ⟨a, ⟨ha, h1.symm, h2.symm, hx', hy'⟩, Finset.insert_comm x' y' a⟩
  · rintro (((⟨hg, hx', hy'⟩ | ⟨a, ⟨ha, h1, h2, hx', hy'⟩, rfl⟩) |
        ⟨a, ⟨ha, h1, h2, hx', hy'⟩, rfl⟩) | ⟨a, ⟨ha, h1, h2, hx', hy'⟩, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨hg, hy', hx'⟩))
    · exact Or.inl (Or.inr ⟨a, ⟨ha, h1.symm, h2.symm, hy', hx'⟩, rfl⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨a, ⟨ha, h1.symm, h2.symm, hy', hx'⟩, rfl⟩))
    · exact Or.inr ⟨a, ⟨ha, h1.symm, h2.symm, hy', hx'⟩, Finset.insert_comm y' x' a⟩

/-- When no face meets both `{x, y}` and `{x', y'}` and
`|E_x| + |E_y| + |E_{xy}| ≥ |E_{x'}| + |E_{y'}| + |E_{x'y'}|`, `pairSymmetrize` does not
decrease `edgeCount`. -/
theorem pairSymmetrize_edgeCount_ge {H : SimplicialComplex V} {x y x' y' : V}
    (hxy : x ≠ y) (hx'y' : x' ≠ y')
    (hdisj_faces : ∀ e ∈ H.faces, x ∈ e ∨ y ∈ e → x' ∉ e ∧ y' ∉ e)
    (hge : #(pairFaceX H x' y') + #(pairFaceY H x' y') + #(pairFaceXY H x' y') ≤
      #(pairFaceX H x y) + #(pairFaceY H x y) + #(pairFaceXY H x y)) :
    H.edgeCount ≤ (pairSymmetrize H x y x' y').edgeCount := by
  let A := H.faces.filter (fun e ↦ x' ∉ e ∧ y' ∉ e)
  let BX := ((pairFaceX H x y).filter (fun e ↦ x ≠ y ∧ x' ≠ y' ∧ x' ∉ e ∧ y' ∉ e)).image
    (insert x')
  let BY := ((pairFaceY H x y).filter (fun e ↦ x ≠ y ∧ x' ≠ y' ∧ x' ∉ e ∧ y' ∉ e)).image
    (insert y')
  let BXY := ((pairFaceXY H x y).filter (fun e ↦ x ≠ y ∧ x' ≠ y' ∧ x' ∉ e ∧ y' ∉ e)).image
    (fun e ↦ insert x' (insert y' e))
  have hAX : Disjoint A BX := Finset.disjoint_left.mpr fun e heA heBX ↦ by
    rcases Finset.mem_image.mp heBX with ⟨s, _, rfl⟩
    exact (Finset.mem_filter.mp heA).2.1 (Finset.mem_insert_self _ _)
  have hAXY : Disjoint (A ∪ BX) BY := Finset.disjoint_left.mpr fun e heAB heBY ↦ by
    rcases Finset.mem_image.mp heBY with ⟨s, _, rfl⟩
    have hy' : y' ∈ insert y' s := Finset.mem_insert_self _ _
    rcases Finset.mem_union.mp heAB with heA | heBX
    · exact (Finset.mem_filter.mp heA).2.2 hy'
    · rcases Finset.mem_image.mp heBX with ⟨t, ht, hEq⟩
      have hy't := hEq ▸ hy'
      rcases Finset.mem_insert.mp hy't with h | h
      · exact (Finset.mem_filter.mp ht).2.2.1 h.symm
      · exact (Finset.mem_filter.mp ht).2.2.2.2 h
  have hABXY : Disjoint (A ∪ BX ∪ BY) BXY := Finset.disjoint_left.mpr fun e heABY heBXY ↦ by
    rcases Finset.mem_image.mp heBXY with ⟨s, _, rfl⟩
    have hx' : x' ∈ insert x' (insert y' s) := Finset.mem_insert_self _ _
    have hy' : y' ∈ insert x' (insert y' s) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rcases Finset.mem_union.mp heABY with heAB | heBY
    · rcases Finset.mem_union.mp heAB with heA | heBX
      · exact (Finset.mem_filter.mp heA).2.1 hx'
      · rcases Finset.mem_image.mp heBX with ⟨t, ht, hEq⟩
        rcases Finset.mem_insert.mp (hEq ▸ hy') with h | h
        · exact (Finset.mem_filter.mp ht).2.2.1 h.symm
        · exact (Finset.mem_filter.mp ht).2.2.2.2 h
    · rcases Finset.mem_image.mp heBY with ⟨t, ht, hEq⟩
      rcases Finset.mem_insert.mp (hEq ▸ hx') with h | h
      · exact (Finset.mem_filter.mp ht).2.2.1 h
      · exact (Finset.mem_filter.mp ht).2.2.2.1 h
  have hfiltX : (pairFaceX H x y).filter (fun e ↦ x ≠ y ∧ x' ≠ y' ∧ x' ∉ e ∧ y' ∉ e) =
      pairFaceX H x y := Finset.filter_eq_self.mpr fun s hs ↦ by
    have hsH := ((mem_pairFaceX_iff hxy).mp hs).2.2
    have hd := hdisj_faces (insert x s) hsH (Or.inl (Finset.mem_insert_self _ _))
    exact ⟨hxy, hx'y', fun h ↦ hd.1 (Finset.mem_insert_of_mem h),
      fun h ↦ hd.2 (Finset.mem_insert_of_mem h)⟩
  have hfiltY : (pairFaceY H x y).filter (fun e ↦ x ≠ y ∧ x' ≠ y' ∧ x' ∉ e ∧ y' ∉ e) =
      pairFaceY H x y := Finset.filter_eq_self.mpr fun s hs ↦ by
    have hsH := ((mem_pairFaceY_iff hxy).mp hs).2.2
    have hd := hdisj_faces (insert y s) hsH (Or.inr (Finset.mem_insert_self _ _))
    exact ⟨hxy, hx'y', fun h ↦ hd.1 (Finset.mem_insert_of_mem h),
      fun h ↦ hd.2 (Finset.mem_insert_of_mem h)⟩
  have hfiltXY : (pairFaceXY H x y).filter (fun e ↦ x ≠ y ∧ x' ≠ y' ∧ x' ∉ e ∧ y' ∉ e) =
      pairFaceXY H x y := Finset.filter_eq_self.mpr fun s hs ↦ by
    have hsH := ((mem_pairFaceXY_iff hxy).mp hs).2.2
    have hd := hdisj_faces (insert x (insert y s)) hsH (Or.inl (Finset.mem_insert_self _ _))
    exact ⟨hxy, hx'y', fun h ↦ hd.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)),
      fun h ↦ hd.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩
  have hBX : #BX = #(pairFaceX H x y) := by
    dsimp only [BX]; rw [hfiltX]
    refine Finset.card_image_of_injOn fun s₁ hs₁ s₂ hs₂ hEq ↦ ?_
    have h1 := hdisj_faces _ ((mem_pairFaceX_iff hxy).mp (Finset.mem_coe.mp hs₁)).2.2
      (Or.inl (Finset.mem_insert_self _ _))
    have h2 := hdisj_faces _ ((mem_pairFaceX_iff hxy).mp (Finset.mem_coe.mp hs₂)).2.2
      (Or.inl (Finset.mem_insert_self _ _))
    have her := congrArg (Finset.erase · x') hEq
    rwa [Finset.erase_insert fun h ↦ h1.1 (Finset.mem_insert_of_mem h),
      Finset.erase_insert fun h ↦ h2.1 (Finset.mem_insert_of_mem h)] at her
  have hBY : #BY = #(pairFaceY H x y) := by
    dsimp only [BY]; rw [hfiltY]
    refine Finset.card_image_of_injOn fun s₁ hs₁ s₂ hs₂ hEq ↦ ?_
    have h1 := hdisj_faces _ ((mem_pairFaceY_iff hxy).mp (Finset.mem_coe.mp hs₁)).2.2
      (Or.inr (Finset.mem_insert_self _ _))
    have h2 := hdisj_faces _ ((mem_pairFaceY_iff hxy).mp (Finset.mem_coe.mp hs₂)).2.2
      (Or.inr (Finset.mem_insert_self _ _))
    have her := congrArg (Finset.erase · y') hEq
    rwa [Finset.erase_insert fun h ↦ h1.2 (Finset.mem_insert_of_mem h),
      Finset.erase_insert fun h ↦ h2.2 (Finset.mem_insert_of_mem h)] at her
  have hBXY : #BXY = #(pairFaceXY H x y) := by
    dsimp only [BXY]; rw [hfiltXY]
    refine Finset.card_image_of_injOn fun s₁ hs₁ s₂ hs₂ hEq ↦ ?_
    have h1 := hdisj_faces _ ((mem_pairFaceXY_iff hxy).mp (Finset.mem_coe.mp hs₁)).2.2
      (Or.inl (Finset.mem_insert_self _ _))
    have h2 := hdisj_faces _ ((mem_pairFaceXY_iff hxy).mp (Finset.mem_coe.mp hs₂)).2.2
      (Or.inl (Finset.mem_insert_self _ _))
    have hx'1 : x' ∉ insert y' s₁ := fun h ↦ (Finset.mem_insert.mp h).elim
      (fun h' ↦ hx'y' h') (fun h' ↦ h1.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h')))
    have hx'2 : x' ∉ insert y' s₂ := fun h ↦ (Finset.mem_insert.mp h).elim
      (fun h' ↦ hx'y' h') (fun h' ↦ h2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h')))
    have hy'1 : y' ∉ s₁ := fun h ↦ h1.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hy'2 : y' ∉ s₂ := fun h ↦ h2.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have her := congrArg (fun s ↦ (s.erase x').erase y') hEq
    rwa [Finset.erase_insert hx'1, Finset.erase_insert hy'1,
      Finset.erase_insert hx'2, Finset.erase_insert hy'2] at her
  have hH'_eq : (pairSymmetrize H x y x' y').edgeCount =
      #A + #(pairFaceX H x y) + #(pairFaceY H x y) + #(pairFaceXY H x y) := by
    rw [SimplicialComplex.edgeCount_def, pairSymmetrize_def]
    change #(A ∪ BX ∪ BY ∪ BXY) = _
    rw [Finset.card_union_of_disjoint hABXY, Finset.card_union_of_disjoint hAXY,
      Finset.card_union_of_disjoint hAX, hBX, hBY, hBXY]
  have hH_eq : H.edgeCount =
      #A + #(pairFaceX H x' y') + #(pairFaceY H x' y') + #(pairFaceXY H x' y') := by
    have hsum := sum_card_pairFace_eq H x' y'
    have hpart := Finset.card_filter_add_card_filter_not (s := H.faces)
      (p := fun e ↦ x' ∉ e ∧ y' ∉ e)
    have hnot : H.faces.filter (fun e ↦ ¬ (x' ∉ e ∧ y' ∉ e)) =
        H.faces.filter (fun e ↦ x' ∈ e ∨ y' ∈ e) := by
      ext e; simp only [Finset.mem_filter, not_and, not_not]; tauto
    rw [SimplicialComplex.edgeCount_def]
    rw [hnot, ← hsum] at hpart
    dsimp only [A]
    omega
  omega

private lemma pairSymmetrize_face_disjoint_xy_x'y' {H : SimplicialComplex V} {x y x' y' : V}
    (hxy : x ≠ y) (hx'y' : x' ≠ y') (hdisj : Disjoint ({x, y} : Finset V) {x', y'})
    {g : Finset V} (hg : g ∈ (pairSymmetrize H x y x' y').faces) :
    ¬ ((x ∈ g ∨ y ∈ g) ∧ (x' ∈ g ∨ y' ∈ g)) := by
  have hxnx' : x ≠ x' := fun h ↦ Finset.disjoint_left.mp hdisj
    (Finset.mem_insert_self x _) (Finset.mem_insert.mpr (Or.inl h))
  have hxny' : x ≠ y' := fun h ↦ Finset.disjoint_left.mp hdisj
    (Finset.mem_insert_self x _) (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
  have hynx' : y ≠ x' := fun h ↦ Finset.disjoint_left.mp hdisj
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) (Finset.mem_insert.mpr (Or.inl h))
  have hyny' : y ≠ y' := fun h ↦ Finset.disjoint_left.mp hdisj
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
  rcases (mem_pairSymmetrize_faces_iff hxy hx'y').mp hg with
    ⟨hx', hy', _⟩ | ⟨_, _, hgX⟩ | ⟨_, _, hgY⟩ | ⟨_, _, hgXY⟩
  · tauto
  · rcases (mem_pairFaceX_iff hxy).mp hgX with ⟨hx, hy, _⟩
    rintro ⟨hx_or_hy, _⟩
    rcases hx_or_hy with hx_in | hy_in
    · exact hx (Finset.mem_erase.mpr ⟨hxnx', hx_in⟩)
    · exact hy (Finset.mem_erase.mpr ⟨hynx', hy_in⟩)
  · rcases (mem_pairFaceY_iff hxy).mp hgY with ⟨hx, hy, _⟩
    rintro ⟨hx_or_hy, _⟩
    rcases hx_or_hy with hx_in | hy_in
    · exact hx (Finset.mem_erase.mpr ⟨hxny', hx_in⟩)
    · exact hy (Finset.mem_erase.mpr ⟨hyny', hy_in⟩)
  · rcases (mem_pairFaceXY_iff hxy).mp hgXY with ⟨hx, hy, _⟩
    rintro ⟨hx_or_hy, _⟩
    rcases hx_or_hy with hx_in | hy_in
    · exact hx (Finset.mem_erase.mpr ⟨hxny', Finset.mem_erase.mpr ⟨hxnx', hx_in⟩⟩)
    · exact hy (Finset.mem_erase.mpr ⟨hyny', Finset.mem_erase.mpr ⟨hynx', hy_in⟩⟩)

private lemma pairSymmetrize_image_map_mem {H : SimplicialComplex V} {x y x' y' : V}
    (hxy : x ≠ y) (hx'y' : x' ≠ y') {g : Finset V} (hg : g ∈ (pairSymmetrize H x y x' y').faces) :
    g.image (fun z ↦ if z = x' then x else if z = y' then y else z) ∈ H.faces := by
  let φ : V → V := fun z ↦ if z = x' then x else if z = y' then y else z
  have hfix : ∀ s : Finset V, x' ∉ s → y' ∉ s → s.image φ = s := fun s hx's hy's ↦ by
    ext z; simp only [Finset.mem_image]
    refine ⟨?_, fun hz ↦ ⟨z, hz, ?_⟩⟩
    · rintro ⟨w, hw, rfl⟩
      dsimp only [φ]
      split_ifs with h1 h2
      · exact absurd (h1 ▸ hw) hx's
      · exact absurd (h2 ▸ hw) hy's
      · exact hw
    · dsimp only [φ]
      split_ifs with h1 h2
      · exact absurd (h1 ▸ hz) hx's
      · exact absurd (h2 ▸ hz) hy's
      · rfl
  rcases (mem_pairSymmetrize_faces_iff hxy hx'y').mp hg with
    ⟨hx', hy', hgH⟩ | ⟨hx', hy', hgX⟩ | ⟨hx', hy', hgY⟩ | ⟨hx', hy', hgXY⟩
  · rwa [hfix g hx' hy']
  · have hg' : g = insert x' (g.erase x') := (Finset.insert_erase hx').symm
    rw [hg', Finset.image_insert, hfix (g.erase x') (Finset.notMem_erase x' g)
      fun h ↦ hy' (Finset.mem_of_mem_erase h)]
    simpa [φ] using ((mem_pairFaceX_iff hxy).mp hgX).2.2
  · have hg' : g = insert y' (g.erase y') := (Finset.insert_erase hy').symm
    rw [hg', Finset.image_insert, hfix (g.erase y') (fun h ↦ hx' (Finset.mem_of_mem_erase h))
      (Finset.notMem_erase y' g)]
    simpa [φ, hx'y'.symm] using ((mem_pairFaceY_iff hxy).mp hgY).2.2
  · have hg' : g = insert x' (insert y' ((g.erase x').erase y')) := by
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hx'y'.symm, hy'⟩), Finset.insert_erase hx']
    rw [hg', Finset.image_insert, Finset.image_insert,
      hfix ((g.erase x').erase y')
        (fun h ↦ Finset.notMem_erase x' g (Finset.mem_of_mem_erase h))
        (Finset.notMem_erase y' _)]
    simpa [φ, hx'y'.symm] using ((mem_pairFaceXY_iff hxy).mp hgXY).2.2

private lemma bowtie_pairSymm_aux {H : SimplicialComplex V} {x y x' y' : V}
    (hxy : x ≠ y) (hx'y' : x' ≠ y') (hdisj : Disjoint ({x, y} : Finset V) {x', y'})
    (hstar_x : ∀ a b c : {w : V // w ≠ x},
      (H.linkGraph x).Adj a b → (H.linkGraph x).Adj b c → a ≠ c → b.1 = y)
    {f : Fin 5 → V} (hinj : Function.Injective f)
    (h34 : ({f 2, f 3} : Finset V) ∈ (pairSymmetrize H x y x' y').faces)
    (h123 : ({f 0, f 1, f 2} : Finset V) ∈ (pairSymmetrize H x y x' y').faces)
    (h145 : ({f 0, f 3, f 4} : Finset V) ∈ (pairSymmetrize H x y x' y').faces)
    (hv1 : f 0 ≠ x ∧ f 0 ≠ y ∧ f 0 ≠ x' ∧ f 0 ≠ y')
    (hx23 : f 1 = x ∨ f 2 = x) (hx'45 : f 3 = x' ∨ f 4 = x') : False := by
  have hx_in_123 : x ∈ ({f 0, f 1, f 2} : Finset V) := by
    rcases hx23 with h | h <;> simp [h]
  have hx'45_in : x' ∈ ({f 0, f 3, f 4} : Finset V) := by
    rcases hx'45 with h | h <;> simp [h]
  have h123_no' : x' ∉ ({f 0, f 1, f 2} : Finset V) ∧ y' ∉ ({f 0, f 1, f 2} : Finset V) := by
    have hd := pairSymmetrize_face_disjoint_xy_x'y' hxy hx'y' hdisj h123
    exact ⟨fun h ↦ hd ⟨Or.inl hx_in_123, Or.inl h⟩, fun h ↦ hd ⟨Or.inl hx_in_123, Or.inr h⟩⟩
  have h145_noxy : x ∉ ({f 0, f 3, f 4} : Finset V) ∧ y ∉ ({f 0, f 3, f 4} : Finset V) := by
    have hd := pairSymmetrize_face_disjoint_xy_x'y' hxy hx'y' hdisj h145
    exact ⟨fun h ↦ hd ⟨Or.inl h, Or.inl hx'45_in⟩, fun h ↦ hd ⟨Or.inr h, Or.inl hx'45_in⟩⟩
  have h123H : ({f 0, f 1, f 2} : Finset V) ∈ H.faces := by
    rcases (mem_pairSymmetrize_faces_iff hxy hx'y').mp h123 with
      ⟨_, _, h⟩ | ⟨hx', _, _⟩ | ⟨_, hy', _⟩ | ⟨hx', _, _⟩
    · exact h
    · exact absurd hx' h123_no'.1
    · exact absurd hy' h123_no'.2
    · exact absurd hx' h123_no'.1
  let u : V := if f 1 = x then f 2 else f 1
  have hu_mem : u ∈ ({f 1, f 2} : Finset V) := by dsimp only [u]; split_ifs <;> simp
  have hu_ne_x : u ≠ x := by
    dsimp only [u]; split_ifs with h
    · exact fun h2 ↦ absurd (hinj (h2.trans h.symm)) (by decide)
    · exact h
  have hu_ne_v1 : u ≠ f 0 := by
    dsimp only [u]; split_ifs
    · exact hinj.ne (by decide)
    · exact hinj.ne (by decide)
  have hu_ne_x' : u ≠ x' := fun h ↦ h123_no'.1 (h ▸ by
    rcases Finset.mem_insert.mp hu_mem with h1 | h2
    · simp [h1]
    · simp [Finset.mem_singleton.mp h2])
  have hu_ne_y' : u ≠ y' := fun h ↦ h123_no'.2 (h ▸ by
    rcases Finset.mem_insert.mp hu_mem with h1 | h2
    · simp [h1]
    · simp [Finset.mem_singleton.mp h2])
  have hv1xu : ({x, f 0, u} : Finset V) ∈ H.faces := by
    refine H.subset_mem (Finset.insert_subset_iff.mpr ⟨hx_in_123, Finset.insert_subset_iff.mpr
      ⟨by simp, Finset.singleton_subset_iff.mpr ?_⟩⟩) h123H
    rcases Finset.mem_insert.mp hu_mem with h1 | h2
    · simp [h1]
    · simp [Finset.mem_singleton.mp h2]
  have hadj_v1u : (H.linkGraph x).Adj ⟨f 0, hv1.1⟩ ⟨u, hu_ne_x⟩ :=
    SimplicialComplex.linkGraph_adj.mpr ⟨fun h ↦ hu_ne_v1.symm (Subtype.mk.inj h), hv1xu⟩
  let w : V := if f 3 = x' then f 4 else f 3
  have hw_mem : w ∈ ({f 3, f 4} : Finset V) := by dsimp only [w]; split_ifs <;> simp
  have hw_ne_x' : w ≠ x' := by
    dsimp only [w]; split_ifs with h
    · exact fun h2 ↦ absurd (hinj (h2.trans h.symm)) (by decide)
    · exact h
  have hw_ne_v1 : w ≠ f 0 := by
    dsimp only [w]; split_ifs
    · exact hinj.ne (by decide)
    · exact hinj.ne (by decide)
  have hw_ne_x : w ≠ x := fun h ↦ h145_noxy.1 (h ▸ by
    rcases Finset.mem_insert.mp hw_mem with h1 | h2
    · simp [h1]
    · simp [Finset.mem_singleton.mp h2])
  have hw_ne_u : w ≠ u := by
    dsimp only [u, w]
    split_ifs <;> exact hinj.ne (by decide)
  have h145_eq : ({f 0, f 3, f 4} : Finset V) = {x', f 0, w} := by
    dsimp only [w]
    rcases hx'45 with h3 | h4
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h3), h3, Finset.insert_comm (f 0) x']
    · have h3ne : f 3 ≠ x' := fun h ↦ absurd (hinj (h.trans h4.symm)) (by decide)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h3ne), h4,
        Finset.pair_comm (f 3) x', Finset.insert_comm (f 0) x']
  rw [h145_eq] at h145
  let φ : V → V := fun z ↦ if z = x' then x else if z = y' then y else z
  have hφ_x' : φ x' = x := by dsimp only [φ]; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  have hφ_y' : φ y' = y := by
    dsimp only [φ]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hx'y'.symm),
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  have hφ_of : ∀ {z}, z ≠ x' → z ≠ y' → φ z = z := fun {z} hz1 hz2 ↦ by
    dsimp only [φ]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hz1), ite_eq_right_of_eq_false _ _ (eq_false hz2)]
  by_cases hwy' : w = y'
  · have h145_xy : ({x, y, f 0} : Finset V) ∈ H.faces := by
      have him := pairSymmetrize_image_map_mem hxy hx'y' h145
      change ({x', f 0, w} : Finset V).image φ ∈ H.faces at him
      rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton,
        hφ_x', hφ_of hv1.2.2.1 hv1.2.2.2, hwy', hφ_y', Finset.pair_comm (f 0) y] at him
      exact him
    have hy_ne_u : y ≠ u := by
      have hv4_in : f 3 ∈ ({x', y'} : Finset V) := by
        rcases hx'45 with h3 | h4
        · simp [h3]
        · have h3ne : f 3 ≠ x' := fun h ↦ absurd (hinj (h.trans h4.symm)) (by decide)
          have h3eq : f 3 = w := (ite_eq_right_of_eq_false (f 4) (f 3) (eq_false h3ne)).symm
          simp [h3eq, hwy']
      have h34_noxy : x ∉ ({f 2, f 3} : Finset V) ∧ y ∉ ({f 2, f 3} : Finset V) := by
        have hv4_or : x' ∈ ({f 2, f 3} : Finset V) ∨ y' ∈ ({f 2, f 3} : Finset V) := by
          rcases Finset.mem_insert.mp hv4_in with h | h
          · exact Or.inl (by simp [h])
          · exact Or.inr (by simp [Finset.mem_singleton.mp h])
        have hd := pairSymmetrize_face_disjoint_xy_x'y' hxy hx'y' hdisj h34
        exact ⟨fun h ↦ hd ⟨Or.inl h, hv4_or⟩, fun h ↦ hd ⟨Or.inr h, hv4_or⟩⟩
      have hf2x : f 2 ≠ x := fun h ↦ h34_noxy.1 (by simp [h])
      have hf1x : f 1 = x := hx23.resolve_right hf2x
      have hueq : u = f 2 := ite_eq_left_of_eq_true (f 2) (f 1) (eq_true hf1x)
      intro hyu; exact h34_noxy.2 (by simp [hueq, hyu])
    have hadj_yv1 : (H.linkGraph x).Adj ⟨y, hxy.symm⟩ ⟨f 0, hv1.1⟩ :=
      SimplicialComplex.linkGraph_adj.mpr ⟨fun h ↦ hv1.2.1 (Subtype.mk.inj h).symm,
        H.subset_mem (by simp) h145_xy⟩
    exact hv1.2.1 (hstar_x ⟨y, hxy.symm⟩ ⟨f 0, hv1.1⟩ ⟨u, hu_ne_x⟩ hadj_yv1 hadj_v1u
      (fun h ↦ hy_ne_u (Subtype.mk.inj h)))
  · have h145_xw : ({x, f 0, w} : Finset V) ∈ H.faces := by
      have him := pairSymmetrize_image_map_mem hxy hx'y' h145
      change ({x', f 0, w} : Finset V).image φ ∈ H.faces at him
      rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton,
        hφ_x', hφ_of hv1.2.2.1 hv1.2.2.2, hφ_of hw_ne_x' hwy'] at him
      exact him
    have hadj_wv1 : (H.linkGraph x).Adj ⟨w, hw_ne_x⟩ ⟨f 0, hv1.1⟩ :=
      SimplicialComplex.linkGraph_adj.mpr ⟨fun h ↦ hw_ne_v1 (Subtype.mk.inj h),
        by rw [Finset.pair_comm w (f 0)]; exact h145_xw⟩
    exact hv1.2.1 (hstar_x ⟨w, hw_ne_x⟩ ⟨f 0, hv1.1⟩ ⟨u, hu_ne_x⟩ hadj_wv1 hadj_v1u
      (fun h ↦ hw_ne_u (Subtype.mk.inj h)))

private lemma fin_five_eq (i : Fin 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> decide

/-- Pair symmetrization preserves `bowtieComplex`-freeness whenever `(x, y)` is a face of `H`
whose unique star center in `L_x` (resp. `L_y`) is `y` (resp. `x`). -/
theorem pairSymmetrize_not_embeds_bowtie {H : SimplicialComplex V} {x y x' y' : V}
    (hfree : ¬ bowtieComplex.Embeds H) (hxy : x ≠ y) (hx'y' : x' ≠ y')
    (hdisj : Disjoint ({x, y} : Finset V) {x', y'})
    (hxy_face : ({x, y} : Finset V) ∈ H.faces)
    (hstar_x : ∀ a b c : {w : V // w ≠ x},
      (H.linkGraph x).Adj a b → (H.linkGraph x).Adj b c → a ≠ c → b.1 = y)
    (hstar_y : ∀ a b c : {w : V // w ≠ y},
      (H.linkGraph y).Adj a b → (H.linkGraph y).Adj b c → a ≠ c → b.1 = x) :
    ¬ bowtieComplex.Embeds (pairSymmetrize H x y x' y') := by
  let H' := pairSymmetrize H x y x' y'
  rw [embeds_bowtieComplex_iff]
  rintro ⟨f, hinj, h34, h123, h145⟩
  have hhas_xy : ∃ i : Fin 5, f i = x ∨ f i = y := by
    by_contra hnone; push Not at hnone
    let φ : V → V := fun z ↦ if z = x' then x else if z = y' then y else z
    let g : Fin 5 → V := φ ∘ f
    have hginj : Function.Injective g := fun i j hij ↦ hinj (by
      dsimp only [g, Function.comp_apply, φ] at hij
      by_cases hi1 : f i = x' <;> by_cases hj1 : f j = x'
      · exact hi1.trans hj1.symm
      · by_cases hj2 : f j = y'
        · split_ifs at hij; exact absurd hij hxy
        · split_ifs at hij; exact absurd hij.symm (hnone j).1
      · by_cases hi2 : f i = y'
        · split_ifs at hij; exact absurd hij.symm hxy
        · split_ifs at hij; exact absurd hij (hnone i).1
      · by_cases hi2 : f i = y' <;> by_cases hj2 : f j = y'
        · exact hi2.trans hj2.symm
        · split_ifs at hij; exact absurd hij.symm (hnone j).2
        · split_ifs at hij; exact absurd hij (hnone i).2
        · split_ifs at hij; exact hij)
    refine hfree ((embeds_bowtieComplex_iff H).mpr ⟨g, hginj, ?_, ?_, ?_⟩)
    · simpa [g, Finset.image_insert, Finset.image_singleton, Finset.image_image] using
        pairSymmetrize_image_map_mem hxy hx'y' h34
    · simpa [g, Finset.image_insert, Finset.image_singleton, Finset.image_image] using
        pairSymmetrize_image_map_mem hxy hx'y' h123
    · simpa [g, Finset.image_insert, Finset.image_singleton, Finset.image_image] using
        pairSymmetrize_image_map_mem hxy hx'y' h145
  have hhas_x'y' : ∃ i : Fin 5, f i = x' ∨ f i = y' := by
    by_contra hnone; push Not at hnone
    have hmemH : ∀ {g : Finset V}, g ∈ H'.faces → (∀ z ∈ g, z ≠ x' ∧ z ≠ y') → g ∈ H.faces :=
      fun hg hno ↦ by
        rcases (mem_pairSymmetrize_faces_iff hxy hx'y').mp hg with
          ⟨_, _, h⟩ | ⟨hx', _, _⟩ | ⟨_, hy', _⟩ | ⟨hx', _, _⟩
        · exact h
        · exact absurd rfl (hno x' hx').1
        · exact absurd rfl (hno y' hy').2
        · exact absurd rfl (hno x' hx').1
    refine hfree ((embeds_bowtieComplex_iff H).mpr ⟨f, hinj,
      hmemH h34 fun z hz ↦ by
        rcases (by simpa using hz : z = f 2 ∨ z = f 3) with rfl | rfl <;> exact hnone _,
      hmemH h123 fun z hz ↦ by
        rcases (by simpa using hz : z = f 0 ∨ z = f 1 ∨ z = f 2) with rfl | rfl | rfl <;>
          exact hnone _,
      hmemH h145 fun z hz ↦ by
        rcases (by simpa using hz : z = f 0 ∨ z = f 3 ∨ z = f 4) with rfl | rfl | rfl <;>
          exact hnone _⟩)
  have hdisj_elem : ∀ a b : V, (a = x ∨ a = y) → (b = x' ∨ b = y') → a ≠ b := by
    rintro a b ha hb rfl
    exact Finset.disjoint_left.mp hdisj
      (by rcases ha with rfl | rfl <;> simp : a ∈ ({x, y} : Finset V))
      (by rcases hb with rfl | rfl <;> simp : a ∈ ({x', y'} : Finset V))
  have hv1_not_xy : f 0 ≠ x ∧ f 0 ≠ y := by
    rcases hhas_x'y' with ⟨i, hi⟩
    have h0xy : ∀ {a}, (a = x ∨ a = y) → f 0 = a → False := by
      intro a ha h0a
      have ha123 : x ∈ ({f 0, f 1, f 2} : Finset V) ∨ y ∈ ({f 0, f 1, f 2} : Finset V) := by
        rcases ha with rfl | rfl <;> simp [h0a]
      have ha145 : x ∈ ({f 0, f 3, f 4} : Finset V) ∨ y ∈ ({f 0, f 3, f 4} : Finset V) := by
        rcases ha with rfl | rfl <;> simp [h0a]
      rcases fin_five_eq i with rfl | rfl | rfl | rfl | rfl
      · exact hdisj_elem (f 0) (f 0) (h0a ▸ ha) hi rfl
      · exact (pairSymmetrize_face_disjoint_xy_x'y' hxy hx'y' hdisj h123)
          ⟨ha123, by rcases hi with h | h <;> simp [h]⟩
      · exact (pairSymmetrize_face_disjoint_xy_x'y' hxy hx'y' hdisj h123)
          ⟨ha123, by rcases hi with h | h <;> simp [h]⟩
      · exact (pairSymmetrize_face_disjoint_xy_x'y' hxy hx'y' hdisj h145)
          ⟨ha145, by rcases hi with h | h <;> simp [h]⟩
      · exact (pairSymmetrize_face_disjoint_xy_x'y' hxy hx'y' hdisj h145)
          ⟨ha145, by rcases hi with h | h <;> simp [h]⟩
    exact ⟨fun h ↦ h0xy (Or.inl rfl) h, fun h ↦ h0xy (Or.inr rfl) h⟩
  have hv1_not_x'y' : f 0 ≠ x' ∧ f 0 ≠ y' := by
    rcases hhas_xy with ⟨j, hj⟩
    have h0x'y' : ∀ {b}, (b = x' ∨ b = y') → f 0 = b → False := by
      intro b hb h0b
      have hb123 : x' ∈ ({f 0, f 1, f 2} : Finset V) ∨ y' ∈ ({f 0, f 1, f 2} : Finset V) := by
        rcases hb with rfl | rfl <;> simp [h0b]
      have hb145 : x' ∈ ({f 0, f 3, f 4} : Finset V) ∨ y' ∈ ({f 0, f 3, f 4} : Finset V) := by
        rcases hb with rfl | rfl <;> simp [h0b]
      rcases fin_five_eq j with rfl | rfl | rfl | rfl | rfl
      · exact hdisj_elem (f 0) (f 0) hj (h0b ▸ hb) rfl
      · exact (pairSymmetrize_face_disjoint_xy_x'y' hxy hx'y' hdisj h123)
          ⟨by rcases hj with h | h <;> simp [h], hb123⟩
      · exact (pairSymmetrize_face_disjoint_xy_x'y' hxy hx'y' hdisj h123)
          ⟨by rcases hj with h | h <;> simp [h], hb123⟩
      · exact (pairSymmetrize_face_disjoint_xy_x'y' hxy hx'y' hdisj h145)
          ⟨by rcases hj with h | h <;> simp [h], hb145⟩
      · exact (pairSymmetrize_face_disjoint_xy_x'y' hxy hx'y' hdisj h145)
          ⟨by rcases hj with h | h <;> simp [h], hb145⟩
    exact ⟨fun h ↦ h0x'y' (Or.inl rfl) h, fun h ↦ h0x'y' (Or.inr rfl) h⟩
  have hv1 : f 0 ≠ x ∧ f 0 ≠ y ∧ f 0 ≠ x' ∧ f 0 ≠ y' :=
    ⟨hv1_not_xy.1, hv1_not_xy.2, hv1_not_x'y'.1, hv1_not_x'y'.2⟩
  have hsolve : ∀ (g : Fin 5 → V), Function.Injective g →
      ({g 2, g 3} : Finset V) ∈ H'.faces →
      ({g 0, g 1, g 2} : Finset V) ∈ H'.faces →
      ({g 0, g 3, g 4} : Finset V) ∈ H'.faces →
      g 0 ≠ x → g 0 ≠ y → g 0 ≠ x' → g 0 ≠ y' →
      (g 1 = x ∨ g 2 = x ∨ g 1 = y ∨ g 2 = y) →
      (g 3 = x' ∨ g 4 = x' ∨ g 3 = y' ∨ g 4 = y') → False := by
    intro g hginj hg34 hg123 hg145 hg0x hg0y hg0x' hg0y' hL hR
    by_cases h1 : (g 1 = x ∨ g 2 = x) ∧ (g 3 = x' ∨ g 4 = x')
    · exact bowtie_pairSymm_aux hxy hx'y' hdisj hstar_x hginj hg34 hg123 hg145
        ⟨hg0x, hg0y, hg0x', hg0y'⟩ h1.1 h1.2
    · by_cases h2 : (g 1 = y ∨ g 2 = y) ∧ (g 3 = y' ∨ g 4 = y')
      · exact bowtie_pairSymm_aux hxy.symm hx'y'.symm
          (Finset.pair_comm x y ▸ Finset.pair_comm x' y' ▸ hdisj) hstar_y hginj
          (by rwa [pairSymmetrize_swap]) (by rwa [pairSymmetrize_swap])
          (by rwa [pairSymmetrize_swap]) ⟨hg0y, hg0x, hg0y', hg0x'⟩ h2.1 h2.2
      · have hcross :
            ((g 1 = x ∨ g 2 = x) ∧ (g 3 = y' ∨ g 4 = y') ∧
              g 1 ≠ y ∧ g 2 ≠ y ∧ g 3 ≠ x' ∧ g 4 ≠ x') ∨
            ((g 1 = y ∨ g 2 = y) ∧ (g 3 = x' ∨ g 4 = x') ∧
              g 1 ≠ x ∧ g 2 ≠ x ∧ g 3 ≠ y' ∧ g 4 ≠ y') := by
          rcases hL with hx1 | hx2 | hy1 | hy2 <;> rcases hR with hx'3 | hx'4 | hy'3 | hy'4
          all_goals try exact absurd ⟨Or.inl ‹_›, Or.inl ‹_›⟩ h1
          all_goals try exact absurd ⟨Or.inl ‹_›, Or.inr ‹_›⟩ h1
          all_goals try exact absurd ⟨Or.inr ‹_›, Or.inl ‹_›⟩ h1
          all_goals try exact absurd ⟨Or.inr ‹_›, Or.inr ‹_›⟩ h1
          all_goals try exact absurd ⟨Or.inl ‹_›, Or.inl ‹_›⟩ h2
          all_goals try exact absurd ⟨Or.inl ‹_›, Or.inr ‹_›⟩ h2
          all_goals try exact absurd ⟨Or.inr ‹_›, Or.inl ‹_›⟩ h2
          all_goals try exact absurd ⟨Or.inr ‹_›, Or.inr ‹_›⟩ h2
          · exact Or.inl ⟨Or.inl hx1, Or.inl hy'3, fun h ↦ hxy (hx1.symm.trans h),
              fun h ↦ h2 ⟨Or.inr h, Or.inl hy'3⟩, fun h ↦ h1 ⟨Or.inl hx1, Or.inl h⟩,
              fun h ↦ h1 ⟨Or.inl hx1, Or.inr h⟩⟩
          · exact Or.inl ⟨Or.inl hx1, Or.inr hy'4, fun h ↦ hxy (hx1.symm.trans h),
              fun h ↦ h2 ⟨Or.inr h, Or.inr hy'4⟩, fun h ↦ h1 ⟨Or.inl hx1, Or.inl h⟩,
              fun h ↦ h1 ⟨Or.inl hx1, Or.inr h⟩⟩
          · exact Or.inl ⟨Or.inr hx2, Or.inl hy'3, fun h ↦ h2 ⟨Or.inl h, Or.inl hy'3⟩,
              fun h ↦ hxy (hx2.symm.trans h), fun h ↦ h1 ⟨Or.inr hx2, Or.inl h⟩,
              fun h ↦ h1 ⟨Or.inr hx2, Or.inr h⟩⟩
          · exact Or.inl ⟨Or.inr hx2, Or.inr hy'4, fun h ↦ h2 ⟨Or.inl h, Or.inr hy'4⟩,
              fun h ↦ hxy (hx2.symm.trans h), fun h ↦ h1 ⟨Or.inr hx2, Or.inl h⟩,
              fun h ↦ h1 ⟨Or.inr hx2, Or.inr h⟩⟩
          · exact Or.inr ⟨Or.inl hy1, Or.inl hx'3, fun h ↦ hxy.symm (hy1.symm.trans h),
              fun h ↦ h1 ⟨Or.inr h, Or.inl hx'3⟩, fun h ↦ h2 ⟨Or.inl hy1, Or.inl h⟩,
              fun h ↦ h2 ⟨Or.inl hy1, Or.inr h⟩⟩
          · exact Or.inr ⟨Or.inl hy1, Or.inr hx'4, fun h ↦ hxy.symm (hy1.symm.trans h),
              fun h ↦ h1 ⟨Or.inr h, Or.inr hx'4⟩, fun h ↦ h2 ⟨Or.inl hy1, Or.inl h⟩,
              fun h ↦ h2 ⟨Or.inl hy1, Or.inr h⟩⟩
          · exact Or.inr ⟨Or.inr hy2, Or.inl hx'3, fun h ↦ h1 ⟨Or.inl h, Or.inl hx'3⟩,
              fun h ↦ hxy.symm (hy2.symm.trans h), fun h ↦ h2 ⟨Or.inr hy2, Or.inl h⟩,
              fun h ↦ h2 ⟨Or.inr hy2, Or.inr h⟩⟩
          · exact Or.inr ⟨Or.inr hy2, Or.inr hx'4, fun h ↦ h1 ⟨Or.inl h, Or.inr hx'4⟩,
              fun h ↦ hxy.symm (hy2.symm.trans h), fun h ↦ h2 ⟨Or.inr hy2, Or.inl h⟩,
              fun h ↦ h2 ⟨Or.inr hy2, Or.inr h⟩⟩
        have hcross_aux : ∀ {a b a' b' : V}, a ≠ b → a' ≠ b' →
            Disjoint ({a, b} : Finset V) {a', b'} → ({a, b} : Finset V) ∈ H.faces →
            H' = pairSymmetrize H a b a' b' →
            (g 1 = a ∨ g 2 = a) → (g 3 = b' ∨ g 4 = b') →
            g 0 ≠ a → g 0 ≠ b → g 0 ≠ a' → g 0 ≠ b' →
            g 1 ≠ b → g 2 ≠ b → g 3 ≠ a' → g 4 ≠ a' → False := by
          intro a b a' b' hab ha'b' hda hab_face hH'eq ha12 hb'34 hg0a hg0b hg0a' hg0b'
            hg1b hg2b hg3a' hg4a'
          have h123_no' : a' ∉ ({g 0, g 1, g 2} : Finset V) ∧
              b' ∉ ({g 0, g 1, g 2} : Finset V) := by
            have hd := pairSymmetrize_face_disjoint_xy_x'y' hab ha'b' hda (hH'eq ▸ hg123)
            have ha_in : a ∈ ({g 0, g 1, g 2} : Finset V) := by
              rcases ha12 with h | h <;> simp [h]
            exact ⟨fun h ↦ hd ⟨Or.inl ha_in, Or.inl h⟩, fun h ↦ hd ⟨Or.inl ha_in, Or.inr h⟩⟩
          have h123H : ({g 0, g 1, g 2} : Finset V) ∈ H.faces := by
            rcases (mem_pairSymmetrize_faces_iff hab ha'b').mp (hH'eq ▸ hg123) with
              ⟨_, _, h⟩ | ⟨ha', _, _⟩ | ⟨_, hb', _⟩ | ⟨ha', _, _⟩
            · exact h
            · exact absurd ha' h123_no'.1
            · exact absurd hb' h123_no'.2
            · exact absurd ha' h123_no'.1
          let u : V := if g 1 = a then g 2 else g 1
          have hu_mem : u ∈ ({g 1, g 2} : Finset V) := by dsimp only [u]; split_ifs <;> simp
          have hu_ne : u ≠ a ∧ u ≠ b ∧ u ≠ g 0 := by
            dsimp only [u]; split_ifs with h
            · exact ⟨fun h2 ↦ absurd (hginj (h2.trans h.symm)) (by decide), hg2b,
                hginj.ne (by decide)⟩
            · exact ⟨h, hg1b, hginj.ne (by decide)⟩
          have hg0au : ({g 0, u, a} : Finset V) ∈ H.faces := by
            refine H.subset_mem (Finset.insert_subset_iff.mpr ⟨by simp,
              Finset.insert_subset_iff.mpr ⟨?_, Finset.singleton_subset_iff.mpr ?_⟩⟩) h123H
            · rcases Finset.mem_insert.mp hu_mem with h1 | h2
              · simp [h1]
              · simp [Finset.mem_singleton.mp h2]
            · rcases ha12 with h | h <;> simp [h]
          let w : V := if g 3 = b' then g 4 else g 3
          have hg034_eq : ({g 0, g 3, g 4} : Finset V) = {b', g 0, w} := by
            dsimp only [w]
            rcases hb'34 with h3 | h4
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h3), h3, Finset.insert_comm (g 0) b']
            · have h3ne : g 3 ≠ b' := fun h ↦ absurd (hginj (h.trans h4.symm)) (by decide)
              rw [ite_eq_right_of_eq_false _ _ (eq_false h3ne), h4,
                Finset.pair_comm (g 3) b', Finset.insert_comm (g 0) b']
          have hw_ne_a' : w ≠ a' := by
            dsimp only [w]; split_ifs
            · exact hg4a'
            · exact hg3a'
          have hw_ne_b' : w ≠ b' := by
            dsimp only [w]; split_ifs with h
            · exact fun h2 ↦ absurd (hginj (h2.trans h.symm)) (by decide)
            · exact h
          let ψ : V → V := fun z ↦ if z = a' then a else if z = b' then b else z
          have hψ_b' : ψ b' = b := by
            dsimp only [ψ]
            rw [ite_eq_right_of_eq_false _ _ (eq_false ha'b'.symm),
              ite_eq_left_of_eq_true _ _ (eq_true rfl)]
          have hψ_of : ∀ {z}, z ≠ a' → z ≠ b' → ψ z = z := fun {z} hz1 hz2 ↦ by
            dsimp only [ψ]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hz1),
              ite_eq_right_of_eq_false _ _ (eq_false hz2)]
          have h145_bw : ({g 0, b, w} : Finset V) ∈ H.faces := by
            have him := pairSymmetrize_image_map_mem hab ha'b' (hg034_eq ▸ hH'eq ▸ hg145)
            change ({b', g 0, w} : Finset V).image ψ ∈ H.faces at him
            rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton,
              hψ_b', hψ_of hg0a' hg0b', hψ_of hw_ne_a' hw_ne_b', Finset.insert_comm b (g 0)] at him
            exact him
          have hw_ne_b : w ≠ b := by
            have hd := pairSymmetrize_face_disjoint_xy_x'y' hab ha'b' hda (hH'eq ▸ hg145)
            have hw_in : w ∈ ({g 0, g 3, g 4} : Finset V) := by rw [hg034_eq]; simp
            intro hwb
            exact hd ⟨Or.inr (hwb ▸ hw_in), Or.inr (by rcases hb'34 with h | h <;> simp [h])⟩
          have hw_ne_g0 : w ≠ g 0 := by
            dsimp only [w]; split_ifs <;> exact hginj.ne (by decide)
          have hw_ne_u : w ≠ u := by
            dsimp only [u, w]; split_ifs <;> exact hginj.ne (by decide)
          have hw_ne_a : w ≠ a := by
            have hd := pairSymmetrize_face_disjoint_xy_x'y' hab ha'b' hda (hH'eq ▸ hg145)
            have hw_in : w ∈ ({g 0, g 3, g 4} : Finset V) := by rw [hg034_eq]; simp
            intro hwa
            exact hd ⟨Or.inl (hwa ▸ hw_in), Or.inr (by rcases hb'34 with h | h <;> simp [h])⟩
          have hnodup : [g 0, u, a, b, w].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨hu_ne.2.2.symm, hg0a, hg0b, hw_ne_g0.symm⟩,
              ⟨hu_ne.1, hu_ne.2.1, hw_ne_u.symm⟩, ⟨hab, hw_ne_a.symm⟩, hw_ne_b.symm⟩
          exact hfree (embeds_bowtieComplex_of_mem hnodup hab_face hg0au h145_bw)
        rcases hcross with ⟨ha, hb', h1b, h2b, h3a', h4a'⟩ | ⟨hb, ha', h1a, h2a, h3b', h4b'⟩
        · exact hcross_aux hxy hx'y' hdisj hxy_face rfl ha hb' hg0x hg0y hg0x' hg0y'
            h1b h2b h3a' h4a'
        · exact hcross_aux hxy.symm hx'y'.symm
            (Finset.pair_comm x y ▸ Finset.pair_comm x' y' ▸ hdisj)
            (Finset.pair_comm x y ▸ hxy_face) (pairSymmetrize_swap H x y x' y').symm
            hb ha' hg0y hg0x hg0y' hg0x' h1a h2a h3b' h4b'
  rcases hhas_xy with ⟨i, hi⟩; rcases hhas_x'y' with ⟨j, hj⟩
  have h123_xy_or_45 : (f 1 = x ∨ f 2 = x ∨ f 1 = y ∨ f 2 = y) ∨
      (f 3 = x ∨ f 4 = x ∨ f 3 = y ∨ f 4 = y) := by
    rcases fin_five_eq i with rfl | rfl | rfl | rfl | rfl
    · exact absurd hi (by simp [hv1.1, hv1.2.1])
    · exact Or.inl (hi.elim Or.inl fun h ↦ Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (hi.elim (fun h ↦ Or.inr (Or.inl h))
        fun h ↦ Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (hi.elim Or.inl fun h ↦ Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (hi.elim (fun h ↦ Or.inr (Or.inl h))
        fun h ↦ Or.inr (Or.inr (Or.inr h)))
  have h123_x'y'_or_45 : (f 1 = x' ∨ f 2 = x' ∨ f 1 = y' ∨ f 2 = y') ∨
      (f 3 = x' ∨ f 4 = x' ∨ f 3 = y' ∨ f 4 = y') := by
    rcases fin_five_eq j with rfl | rfl | rfl | rfl | rfl
    · exact absurd hj (by simp [hv1.2.2.1, hv1.2.2.2])
    · exact Or.inl (hj.elim Or.inl fun h ↦ Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (hj.elim (fun h ↦ Or.inr (Or.inl h))
        fun h ↦ Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (hj.elim Or.inl fun h ↦ Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (hj.elim (fun h ↦ Or.inr (Or.inl h))
        fun h ↦ Or.inr (Or.inr (Or.inr h)))
  rcases h123_xy_or_45 with hL_xy | hR_xy <;> rcases h123_x'y'_or_45 with hL_x'y' | hR_x'y'
  · have hx_in : x ∈ ({f 0, f 1, f 2} : Finset V) ∨ y ∈ ({f 0, f 1, f 2} : Finset V) := by
      rcases hL_xy with h | h | h | h <;> simp [h]
    have hx'_in : x' ∈ ({f 0, f 1, f 2} : Finset V) ∨ y' ∈ ({f 0, f 1, f 2} : Finset V) := by
      rcases hL_x'y' with h | h | h | h <;> simp [h]
    exact (pairSymmetrize_face_disjoint_xy_x'y' hxy hx'y' hdisj h123) ⟨hx_in, hx'_in⟩
  · exact hsolve f hinj h34 h123 h145 hv1.1 hv1.2.1 hv1.2.2.1 hv1.2.2.2 hL_xy hR_x'y'
  · let σ : Fin 5 ≃ Fin 5 :=
      { toFun := ![0, 4, 3, 2, 1]
        invFun := ![0, 4, 3, 2, 1]
        left_inv := fun k ↦ by fin_cases k <;> rfl
        right_inv := fun k ↦ by fin_cases k <;> rfl }
    let g := f ∘ σ
    have hginj : Function.Injective g := hinj.comp σ.injective
    have hg34 : ({g 2, g 3} : Finset V) ∈ H'.faces := by
      have heq : ({g 2, g 3} : Finset V) = {f 2, f 3} := by
        change ({f 3, f 2} : Finset V) = {f 2, f 3}
        exact Finset.pair_comm (f 3) (f 2)
      rw [heq]; exact h34
    have hg123 : ({g 0, g 1, g 2} : Finset V) ∈ H'.faces := by
      have heq : ({g 0, g 1, g 2} : Finset V) = {f 0, f 3, f 4} := by
        change ({f 0, f 4, f 3} : Finset V) = {f 0, f 3, f 4}
        exact congrArg (insert (f 0)) (Finset.pair_comm (f 4) (f 3))
      rw [heq]; exact h145
    have hg145 : ({g 0, g 3, g 4} : Finset V) ∈ H'.faces := by
      have heq : ({g 0, g 3, g 4} : Finset V) = {f 0, f 1, f 2} := by
        change ({f 0, f 2, f 1} : Finset V) = {f 0, f 1, f 2}
        exact congrArg (insert (f 0)) (Finset.pair_comm (f 2) (f 1))
      rw [heq]; exact h123
    have hL' : g 1 = x ∨ g 2 = x ∨ g 1 = y ∨ g 2 = y := by
      change f 4 = x ∨ f 3 = x ∨ f 4 = y ∨ f 3 = y
      rcases hR_xy with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
    have hR' : g 3 = x' ∨ g 4 = x' ∨ g 3 = y' ∨ g 4 = y' := by
      change f 2 = x' ∨ f 1 = x' ∨ f 2 = y' ∨ f 1 = y'
      rcases hL_x'y' with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
    exact hsolve g hginj hg34 hg123 hg145 hv1.1 hv1.2.1 hv1.2.2.1 hv1.2.2.2 hL' hR'
  · have hx_in : x ∈ ({f 0, f 3, f 4} : Finset V) ∨ y ∈ ({f 0, f 3, f 4} : Finset V) := by
      rcases hR_xy with h | h | h | h <;> simp [h]
    have hx'_in : x' ∈ ({f 0, f 3, f 4} : Finset V) ∨ y' ∈ ({f 0, f 3, f 4} : Finset V) := by
      rcases hR_x'y' with h | h | h | h <;> simp [h]
    exact (pairSymmetrize_face_disjoint_xy_x'y' hxy hx'y' hdisj h145) ⟨hx_in, hx'_in⟩

/-- Iterated pair symmetrization: starting from a `V₁`-symmetrized `B`-free complex `H₀` with
`n ≥ 115` vertices and `M = matchingOfV1 H₀ v₀`, there exists a `B`-free complex `H` on `V` with
`|E(H)| ≥ |E(H₀)|` and an orientation `orient` of every matching edge `e ∈ M` such that all pairs
in `M` share the same `E_x`, `E_y`, and `E_{xy}`. -/
theorem exists_pairSymmetrized_of_not_embeds [Fintype V] {H₀ : SimplicialComplex V}
    (hfree₀ : ¬ bowtieComplex.Embeds H₀) (hdeg₀ : MinDegCond H₀) (hn : 115 ≤ Fintype.card V)
    (hsym₀ : IsV1Symmetrized H₀) {v₀ : V} (hv₀ : v₀ ∈ V1Set H₀) :
    ∃ (H : SimplicialComplex V) (orient : Finset V → V × V),
      ¬ bowtieComplex.Embeds H ∧ H₀.edgeCount ≤ H.edgeCount ∧
      (∀ e ∈ matchingOfV1 H₀ v₀, (orient e).1 ≠ (orient e).2 ∧
        ({(orient e).1, (orient e).2} : Finset V) = e) ∧
      (∀ e₁ ∈ matchingOfV1 H₀ v₀, ∀ e₂ ∈ matchingOfV1 H₀ v₀,
        pairFaceX H (orient e₁).1 (orient e₁).2 =
          pairFaceX H (orient e₂).1 (orient e₂).2 ∧
        pairFaceY H (orient e₁).1 (orient e₁).2 =
          pairFaceY H (orient e₂).1 (orient e₂).2 ∧
        pairFaceXY H (orient e₁).1 (orient e₁).2 =
          pairFaceXY H (orient e₂).1 (orient e₂).2) := by
  classical
  let M := matchingOfV1 H₀ v₀
  obtain ⟨hMsub, hMdisj, hMadj, hMR, _⟩ := matchingOfV1_props hfree₀ hdeg₀ (by omega) hsym₀ hv₀
  obtain ⟨_, hstar₀⟩ := lem_V2_only_one_star hfree₀ hdeg₀ hn hsym₀ hv₀
  have hMne : M.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have h0R : (#M : ℝ) = 0 := by exact_mod_cast (by omega : #M = 0)
    have hnR : (115 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  let P : Finset (V × V) :=
    (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset V) ∈ M)
  have hPne : P.Nonempty := by
    obtain ⟨e, heM⟩ := hMne
    rcases Finset.card_eq_two.mp (hMsub e heM).2 with ⟨a, b, hab, rfl⟩
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, heM⟩⟩
  let wt : V × V → ℕ := fun p ↦
    #(pairFaceX H₀ p.1 p.2) + #(pairFaceY H₀ p.1 p.2) + #(pairFaceXY H₀ p.1 p.2)
  obtain ⟨p₀, hp₀P, hp₀max⟩ := Finset.exists_max_image P wt hPne
  rcases Finset.mem_filter.mp hp₀P with ⟨_, hx₀y₀, he₀M⟩
  let x₀ := p₀.1; let y₀ := p₀.2
  let e₀ : Finset V := {x₀, y₀}
  let orient : Finset V → V × V := fun e ↦
    if e = e₀ then (x₀, y₀)
    else if h : ∃ a b : V, a ≠ b ∧ ({a, b} : Finset V) = e then
      (Classical.choose h, Classical.choose (Classical.choose_spec h))
    else (x₀, y₀)
  have horient : ∀ e ∈ M, (orient e).1 ≠ (orient e).2 ∧
      ({(orient e).1, (orient e).2} : Finset V) = e := fun e heM ↦ by
    dsimp only [orient]
    split_ifs with heq hex
    · exact ⟨hx₀y₀, heq.symm⟩
    · have hs := Classical.choose_spec (Classical.choose_spec hex)
      exact hs
    · exfalso; apply hex
      rcases Finset.card_eq_two.mp (hMsub e heM).2 with ⟨a, b, hab, rfl⟩
      exact ⟨a, b, hab, rfl⟩
  have horient_e₀ : orient e₀ = (x₀, y₀) := by dsimp only [orient]; simp
  have hwt_le : ∀ e ∈ M, wt (orient e) ≤ wt (x₀, y₀) := fun e heM ↦
    hp₀max (orient e) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (horient e heM).1, (horient e heM).2.symm ▸ heM⟩)
  have hlink_eq_same : ∀ (H : SimplicialComplex V) {a b : V}, a ≠ b →
      (∀ g : Finset V, a ∈ g ∨ b ∈ g → (g ∈ H.faces ↔ g ∈ H₀.faces)) →
      H.linkGraph a = H₀.linkGraph a ∧ H.linkGraph b = H₀.linkGraph b := fun H a b _ hiff ↦ by
    constructor
    · ext p q
      simp only [SimplicialComplex.linkGraph_adj]
      refine and_congr_right fun _ ↦ hiff _ (Or.inl (by simp))
    · ext p q
      simp only [SimplicialComplex.linkGraph_adj]
      refine and_congr_right fun _ ↦ hiff _ (Or.inr (by simp))
  have hpair_eq_of_iff : ∀ (H : SimplicialComplex V) {a b : V},
      (∀ g : Finset V, a ∈ g ∨ b ∈ g → (g ∈ H.faces ↔ g ∈ H₀.faces)) →
      pairFaceX H a b = pairFaceX H₀ a b ∧ pairFaceY H a b = pairFaceY H₀ a b ∧
        pairFaceXY H a b = pairFaceXY H₀ a b := fun H a b hiff ↦ by
    refine ⟨?_, ?_, ?_⟩
    · ext s; simp only [pairFaceX, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨g, ⟨hg, ha, hb⟩, h⟩ ↦ ⟨g, ⟨(hiff g (Or.inl ha)).mp hg, ha, hb⟩, h⟩,
        fun ⟨g, ⟨hg, ha, hb⟩, h⟩ ↦ ⟨g, ⟨(hiff g (Or.inl ha)).mpr hg, ha, hb⟩, h⟩⟩
    · ext s; simp only [pairFaceY, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨g, ⟨hg, hb, ha⟩, h⟩ ↦ ⟨g, ⟨(hiff g (Or.inr hb)).mp hg, hb, ha⟩, h⟩,
        fun ⟨g, ⟨hg, hb, ha⟩, h⟩ ↦ ⟨g, ⟨(hiff g (Or.inr hb)).mpr hg, hb, ha⟩, h⟩⟩
    · ext s; simp only [pairFaceXY, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨g, ⟨hg, ha, hb⟩, h⟩ ↦ ⟨g, ⟨(hiff g (Or.inl ha)).mp hg, ha, hb⟩, h⟩,
        fun ⟨g, ⟨hg, ha, hb⟩, h⟩ ↦ ⟨g, ⟨(hiff g (Or.inl ha)).mpr hg, ha, hb⟩, h⟩⟩
  have hno_cross₀ : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ g ∈ H₀.faces,
      ∀ a ∈ e₁, ∀ b ∈ e₂, ¬ (a ∈ g ∧ b ∈ g) := by
    intro e₁ he₁ e₂ he₂ hne g hg a ha b hb ⟨hag, hbg⟩
    exact no_edge_between_distinct_M hfree₀ M hMsub hMdisj hMadj hv₀ he₁ he₂ hne ha hb
      (H₀.subset_mem (Finset.insert_subset_iff.mpr ⟨hag, Finset.singleton_subset_iff.mpr hbg⟩) hg)
  have hstep : ∀ S ⊆ M.erase e₀, ∃ H : SimplicialComplex V,
      ¬ bowtieComplex.Embeds H ∧ H₀.edgeCount ≤ H.edgeCount ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ g ∈ H.faces,
        ∀ a ∈ e₁, ∀ b ∈ e₂, ¬ (a ∈ g ∧ b ∈ g)) ∧
      (∀ e ∈ M, e ∉ S → ∀ g : Finset V,
        (orient e).1 ∈ g ∨ (orient e).2 ∈ g → (g ∈ H.faces ↔ g ∈ H₀.faces)) ∧
      (∀ e ∈ insert e₀ S,
        pairFaceX H (orient e).1 (orient e).2 = pairFaceX H₀ x₀ y₀ ∧
        pairFaceY H (orient e).1 (orient e).2 = pairFaceY H₀ x₀ y₀ ∧
        pairFaceXY H (orient e).1 (orient e).2 = pairFaceXY H₀ x₀ y₀) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨H₀, hfree₀, le_rfl, hno_cross₀, fun _ _ _ _ _ ↦ Iff.rfl, fun e he ↦ ?_⟩
      rw [Finset.mem_singleton.mp he, horient_e₀]
      exact ⟨rfl, rfl, rfl⟩
    | insert e S heS ih =>
      intro hsubS
      have heM : e ∈ M := Finset.mem_of_mem_erase (hsubS (Finset.mem_insert_self _ _))
      have he_ne_e0 : e ≠ e₀ := (Finset.mem_erase.mp (hsubS (Finset.mem_insert_self _ _))).1
      obtain ⟨H, hfree, hcnt, hno_cross, hsame, hsymS⟩ :=
        ih ((Finset.subset_insert e S).trans hsubS)
      let x' := (orient e).1; let y' := (orient e).2
      have hx'y' : x' ≠ y' := (horient e heM).1
      have he_eq : ({x', y'} : Finset V) = e := (horient e heM).2
      have hdisj_pairs : Disjoint ({x₀, y₀} : Finset V) {x', y'} := by
        rw [he_eq]; exact hMdisj e₀ he₀M e heM he_ne_e0.symm
      have hsame_e0 : ∀ g : Finset V, x₀ ∈ g ∨ y₀ ∈ g → (g ∈ H.faces ↔ g ∈ H₀.faces) := by
        have := hsame e₀ he₀M (fun h ↦ (Finset.mem_erase.mp (hsubS
          (Finset.mem_insert_of_mem h))).1 rfl)
        rwa [horient_e₀] at this
      have hsame_e : ∀ g : Finset V, x' ∈ g ∨ y' ∈ g → (g ∈ H.faces ↔ g ∈ H₀.faces) :=
        hsame e heM heS
      have hlinks := hlink_eq_same H hx₀y₀ hsame_e0
      obtain ⟨_, hstar_x, hstar_y⟩ := by
        have h1 := hstar₀ e₀ he₀M x₀ y₀ (by simp [e₀]) (by simp [e₀]) hx₀y₀
        have h2 := hstar₀ e₀ he₀M y₀ x₀ (by simp [e₀]) (by simp [e₀]) hx₀y₀.symm
        exact (⟨hx₀y₀, fun a b c hab hbc hac ↦
          (h1.2.2 a b c (hlinks.1 ▸ hab) (hlinks.1 ▸ hbc) hac).1,
          fun a b c hab hbc hac ↦
          (h2.2.2 a b c (hlinks.2 ▸ hab) (hlinks.2 ▸ hbc) hac).1⟩ :
          x₀ ≠ y₀ ∧ _ ∧ _)
      have hxy_face : ({x₀, y₀} : Finset V) ∈ H.faces := (hsame_e0 {x₀, y₀} (Or.inl (by simp))).mpr
        (by
          have hv0x0 : x₀ ≠ v₀ := fun h ↦ (Finset.mem_sdiff.mp ((hMsub e₀ he₀M).1
            (by simp [e₀]))).2 (h ▸ hv₀)
          have hv0y0 : y₀ ≠ v₀ := fun h ↦ (Finset.mem_sdiff.mp ((hMsub e₀ he₀M).1
            (by simp [e₀]))).2 (h ▸ hv₀)
          have hadj := (hMadj v₀ hv₀ ⟨x₀, hv0x0⟩ ⟨y₀, hv0y0⟩).mpr he₀M
          exact H₀.subset_mem (by simp) (H₀.linkGraph_adj.mp hadj).2)
      let H' := pairSymmetrize H x₀ y₀ x' y'
      have hfree' : ¬ bowtieComplex.Embeds H' :=
        pairSymmetrize_not_embeds_bowtie hfree hx₀y₀ hx'y' hdisj_pairs hxy_face hstar_x hstar_y
      have hdisj_faces : ∀ g ∈ H.faces, x₀ ∈ g ∨ y₀ ∈ g → x' ∉ g ∧ y' ∉ g := fun g hg h0 ↦ by
        rcases h0 with hx0g | hy0g
        · exact ⟨fun h ↦ hno_cross e₀ he₀M e heM he_ne_e0.symm g hg x₀ (by simp [e₀])
              x' (he_eq ▸ by simp) ⟨hx0g, h⟩,
            fun h ↦ hno_cross e₀ he₀M e heM he_ne_e0.symm g hg x₀ (by simp [e₀])
              y' (he_eq ▸ by simp) ⟨hx0g, h⟩⟩
        · exact ⟨fun h ↦ hno_cross e₀ he₀M e heM he_ne_e0.symm g hg y₀ (by simp [e₀])
              x' (he_eq ▸ by simp) ⟨hy0g, h⟩,
            fun h ↦ hno_cross e₀ he₀M e heM he_ne_e0.symm g hg y₀ (by simp [e₀])
              y' (he_eq ▸ by simp) ⟨hy0g, h⟩⟩
      have hpe0 := hpair_eq_of_iff H hsame_e0
      have hpe := hpair_eq_of_iff H hsame_e
      have hge : #(pairFaceX H x' y') + #(pairFaceY H x' y') + #(pairFaceXY H x' y') ≤
          #(pairFaceX H x₀ y₀) + #(pairFaceY H x₀ y₀) + #(pairFaceXY H x₀ y₀) := by
        rw [hpe0.1, hpe0.2.1, hpe0.2.2, hpe.1, hpe.2.1, hpe.2.2]
        exact hwt_le e heM
      have hcnt' : H₀.edgeCount ≤ H'.edgeCount :=
        hcnt.trans (pairSymmetrize_edgeCount_ge hx₀y₀ hx'y' hdisj_faces hge)
      have hno_cross' : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ g ∈ H'.faces,
          ∀ a ∈ e₁, ∀ b ∈ e₂, ¬ (a ∈ g ∧ b ∈ g) := by
        intro e₁ he₁ e₂ he₂ hne g hg a ha b hb ⟨hag, hbg⟩
        rcases (mem_pairSymmetrize_faces_iff hx₀y₀ hx'y').mp hg with
          ⟨_, _, hgH⟩ | ⟨_, _, hgX⟩ | ⟨_, _, hgY⟩ | ⟨_, _, hgXY⟩
        · exact hno_cross e₁ he₁ e₂ he₂ hne g hgH a ha b hb ⟨hag, hbg⟩
        · have hinsH : insert x₀ (g.erase x') ∈ H.faces := ((mem_pairFaceX_iff hx₀y₀).mp hgX).2.2
          by_cases hae : a ∈ e <;> by_cases hbe : b ∈ e
          · have h1 : e₁ = e := by
              by_contra h; exact Finset.disjoint_left.mp (hMdisj e₁ he₁ e heM h) ha hae
            have h2 : e₂ = e := by
              by_contra h; exact Finset.disjoint_left.mp (hMdisj e₂ he₂ e heM h) hb hbe
            exact hne (h1.trans h2.symm)
          · have hbx' : b ≠ x' := fun h ↦ hbe (he_eq ▸ h ▸ by simp)
            have he2_ne_e0 : e₂ ≠ e₀ := fun h ↦ by
              subst h
              have hbs := (mem_pairFaceX_iff hx₀y₀).mp hgX
              have hber : b ∈ g.erase x' := Finset.mem_erase.mpr ⟨hbx', hbg⟩
              rcases (by simpa [e₀] using hb : b = x₀ ∨ b = y₀) with rfl | rfl
              · exact hbs.1 hber
              · exact hbs.2.1 hber
            exact hno_cross e₀ he₀M e₂ he₂ he2_ne_e0.symm _ hinsH x₀ (by simp [e₀]) b hb
              ⟨Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbx', hbg⟩)⟩
          · have hax' : a ≠ x' := fun h ↦ hae (he_eq ▸ h ▸ by simp)
            have he1_ne_e0 : e₁ ≠ e₀ := fun h ↦ by
              subst h
              have has := (mem_pairFaceX_iff hx₀y₀).mp hgX
              have haer : a ∈ g.erase x' := Finset.mem_erase.mpr ⟨hax', hag⟩
              rcases (by simpa [e₀] using ha : a = x₀ ∨ a = y₀) with rfl | rfl
              · exact has.1 haer
              · exact has.2.1 haer
            exact hno_cross e₀ he₀M e₁ he₁ he1_ne_e0.symm _ hinsH x₀ (by simp [e₀]) a ha
              ⟨Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hax', hag⟩)⟩
          · have hax' : a ≠ x' := fun h ↦ hae (he_eq ▸ h ▸ by simp)
            have hbx' : b ≠ x' := fun h ↦ hbe (he_eq ▸ h ▸ by simp)
            exact hno_cross e₁ he₁ e₂ he₂ hne _ hinsH a ha b hb
              ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hax', hag⟩),
                Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbx', hbg⟩)⟩
        · have hinsH : insert y₀ (g.erase y') ∈ H.faces := ((mem_pairFaceY_iff hx₀y₀).mp hgY).2.2
          by_cases hae : a ∈ e <;> by_cases hbe : b ∈ e
          · have h1 : e₁ = e := by
              by_contra h; exact Finset.disjoint_left.mp (hMdisj e₁ he₁ e heM h) ha hae
            have h2 : e₂ = e := by
              by_contra h; exact Finset.disjoint_left.mp (hMdisj e₂ he₂ e heM h) hb hbe
            exact hne (h1.trans h2.symm)
          · have hby' : b ≠ y' := fun h ↦ hbe (he_eq ▸ h ▸ by simp)
            have he2_ne_e0 : e₂ ≠ e₀ := fun h ↦ by
              subst h
              have hbs := (mem_pairFaceY_iff hx₀y₀).mp hgY
              have hber : b ∈ g.erase y' := Finset.mem_erase.mpr ⟨hby', hbg⟩
              rcases (by simpa [e₀] using hb : b = x₀ ∨ b = y₀) with rfl | rfl
              · exact hbs.1 hber
              · exact hbs.2.1 hber
            exact hno_cross e₀ he₀M e₂ he₂ he2_ne_e0.symm _ hinsH y₀ (by simp [e₀]) b hb
              ⟨Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hby', hbg⟩)⟩
          · have hay' : a ≠ y' := fun h ↦ hae (he_eq ▸ h ▸ by simp)
            have he1_ne_e0 : e₁ ≠ e₀ := fun h ↦ by
              subst h
              have has := (mem_pairFaceY_iff hx₀y₀).mp hgY
              have haer : a ∈ g.erase y' := Finset.mem_erase.mpr ⟨hay', hag⟩
              rcases (by simpa [e₀] using ha : a = x₀ ∨ a = y₀) with rfl | rfl
              · exact has.1 haer
              · exact has.2.1 haer
            exact hno_cross e₀ he₀M e₁ he₁ he1_ne_e0.symm _ hinsH y₀ (by simp [e₀]) a ha
              ⟨Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hay', hag⟩)⟩
          · have hay' : a ≠ y' := fun h ↦ hae (he_eq ▸ h ▸ by simp)
            have hby' : b ≠ y' := fun h ↦ hbe (he_eq ▸ h ▸ by simp)
            exact hno_cross e₁ he₁ e₂ he₂ hne _ hinsH a ha b hb
              ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hay', hag⟩),
                Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hby', hbg⟩)⟩
        · have hinsH : insert x₀ (insert y₀ ((g.erase x').erase y')) ∈ H.faces :=
            ((mem_pairFaceXY_iff hx₀y₀).mp hgXY).2.2
          by_cases hae : a ∈ e <;> by_cases hbe : b ∈ e
          · have h1 : e₁ = e := by
              by_contra h; exact Finset.disjoint_left.mp (hMdisj e₁ he₁ e heM h) ha hae
            have h2 : e₂ = e := by
              by_contra h; exact Finset.disjoint_left.mp (hMdisj e₂ he₂ e heM h) hb hbe
            exact hne (h1.trans h2.symm)
          · have hbx' : b ≠ x' := fun h ↦ hbe (he_eq ▸ h ▸ by simp)
            have hby' : b ≠ y' := fun h ↦ hbe (he_eq ▸ h ▸ by simp)
            have he2_ne_e0 : e₂ ≠ e₀ := fun h ↦ by
              subst h
              have hbs := (mem_pairFaceXY_iff hx₀y₀).mp hgXY
              have hber : b ∈ (g.erase x').erase y' :=
                Finset.mem_erase.mpr ⟨hby', Finset.mem_erase.mpr ⟨hbx', hbg⟩⟩
              rcases (by simpa [e₀] using hb : b = x₀ ∨ b = y₀) with rfl | rfl
              · exact hbs.1 hber
              · exact hbs.2.1 hber
            exact hno_cross e₀ he₀M e₂ he₂ he2_ne_e0.symm _ hinsH x₀ (by simp [e₀]) b hb
              ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hby', Finset.mem_erase.mpr ⟨hbx', hbg⟩⟩))⟩
          · have hax' : a ≠ x' := fun h ↦ hae (he_eq ▸ h ▸ by simp)
            have hay' : a ≠ y' := fun h ↦ hae (he_eq ▸ h ▸ by simp)
            have he1_ne_e0 : e₁ ≠ e₀ := fun h ↦ by
              subst h
              have has := (mem_pairFaceXY_iff hx₀y₀).mp hgXY
              have haer : a ∈ (g.erase x').erase y' :=
                Finset.mem_erase.mpr ⟨hay', Finset.mem_erase.mpr ⟨hax', hag⟩⟩
              rcases (by simpa [e₀] using ha : a = x₀ ∨ a = y₀) with rfl | rfl
              · exact has.1 haer
              · exact has.2.1 haer
            exact hno_cross e₀ he₀M e₁ he₁ he1_ne_e0.symm _ hinsH x₀ (by simp [e₀]) a ha
              ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hay', Finset.mem_erase.mpr ⟨hax', hag⟩⟩))⟩
          · have hax' : a ≠ x' := fun h ↦ hae (he_eq ▸ h ▸ by simp)
            have hay' : a ≠ y' := fun h ↦ hae (he_eq ▸ h ▸ by simp)
            have hbx' : b ≠ x' := fun h ↦ hbe (he_eq ▸ h ▸ by simp)
            have hby' : b ≠ y' := fun h ↦ hbe (he_eq ▸ h ▸ by simp)
            exact hno_cross e₁ he₁ e₂ he₂ hne _ hinsH a ha b hb
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hay', Finset.mem_erase.mpr ⟨hax', hag⟩⟩)),
               Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hby', Finset.mem_erase.mpr ⟨hbx', hbg⟩⟩))⟩
      have hsame_not_e : ∀ f ∈ M, f ≠ e →
          ∀ g : Finset V, (orient f).1 ∈ g ∨ (orient f).2 ∈ g → (g ∈ H'.faces ↔ g ∈ H.faces) := by
        intro f hfM hfe g hgmem
        have hf_eq := (horient f hfM).2
        have hx'nf : x' ∉ f := fun h ↦
          Finset.disjoint_left.mp (hMdisj f hfM e heM hfe) h (by rw [← he_eq]; simp)
        have hy'nf : y' ∉ f := fun h ↦
          Finset.disjoint_left.mp (hMdisj f hfM e heM hfe) h (by rw [← he_eq]; simp)
        obtain ⟨a, haf, hag⟩ : ∃ a ∈ f, a ∈ g := by
          rcases hgmem with h | h
          · exact ⟨(orient f).1, (Finset.ext_iff.mp hf_eq _).mp (Finset.mem_insert_self _ _), h⟩
          · exact ⟨(orient f).2, (Finset.ext_iff.mp hf_eq _).mp
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), h⟩
        have hax' : a ≠ x' := fun h ↦ hx'nf (h ▸ haf)
        have hay' : a ≠ y' := fun h ↦ hy'nf (h ▸ haf)
        constructor
        · intro hgH'
          rcases (mem_pairSymmetrize_faces_iff hx₀y₀ hx'y').mp hgH' with
            ⟨_, _, hgH⟩ | ⟨_, _, hgX⟩ | ⟨_, _, hgY⟩ | ⟨_, _, hgXY⟩
          · exact hgH
          · exfalso
            have hs := (mem_pairFaceX_iff hx₀y₀).mp hgX
            have ha_er : a ∈ g.erase x' := Finset.mem_erase.mpr ⟨hax', hag⟩
            by_cases hf0 : f = e₀
            · subst hf0
              rcases (by simpa [e₀] using haf : a = x₀ ∨ a = y₀) with rfl | rfl
              · exact hs.1 ha_er
              · exact hs.2.1 ha_er
            · exact hno_cross e₀ he₀M f hfM (Ne.symm hf0) _ hs.2.2 x₀ (by simp [e₀]) a haf
                ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ha_er⟩
          · exfalso
            have hs := (mem_pairFaceY_iff hx₀y₀).mp hgY
            have ha_er : a ∈ g.erase y' := Finset.mem_erase.mpr ⟨hay', hag⟩
            by_cases hf0 : f = e₀
            · subst hf0
              rcases (by simpa [e₀] using haf : a = x₀ ∨ a = y₀) with rfl | rfl
              · exact hs.1 ha_er
              · exact hs.2.1 ha_er
            · exact hno_cross e₀ he₀M f hfM (Ne.symm hf0) _ hs.2.2 y₀ (by simp [e₀]) a haf
                ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ha_er⟩
          · exfalso
            have hs := (mem_pairFaceXY_iff hx₀y₀).mp hgXY
            have ha_er : a ∈ (g.erase x').erase y' :=
              Finset.mem_erase.mpr ⟨hay', Finset.mem_erase.mpr ⟨hax', hag⟩⟩
            by_cases hf0 : f = e₀
            · subst hf0
              rcases (by simpa [e₀] using haf : a = x₀ ∨ a = y₀) with rfl | rfl
              · exact hs.1 ha_er
              · exact hs.2.1 ha_er
            · exact hno_cross e₀ he₀M f hfM (Ne.symm hf0) _ hs.2.2 x₀ (by simp [e₀]) a haf
                ⟨Finset.mem_insert_self _ _,
                  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha_er)⟩
        · intro hgH
          refine (mem_pairSymmetrize_faces_iff hx₀y₀ hx'y').mpr (Or.inl ⟨?_, ?_, hgH⟩)
          · intro hx'g
            exact hno_cross f hfM e heM hfe g hgH a haf x' (by rw [← he_eq]; simp) ⟨hag, hx'g⟩
          · intro hy'g
            exact hno_cross f hfM e heM hfe g hgH a haf y' (by rw [← he_eq]; simp) ⟨hag, hy'g⟩
      refine ⟨H', hfree', hcnt', hno_cross', fun f hfM hfnS g hgmem ↦ ?_, fun f hfS ↦ ?_⟩
      · have hfe : f ≠ e := fun h ↦ hfnS (h ▸ Finset.mem_insert_self _ _)
        have hfnS' : f ∉ S := fun h ↦ hfnS (Finset.mem_insert_of_mem h)
        exact (hsame_not_e f hfM hfe g hgmem).trans (hsame f hfM hfnS' g hgmem)
      · have hf_cases : f = e ∨ f ∈ insert e₀ S := by
          rcases Finset.mem_insert.mp hfS with rfl | hf1
          · exact Or.inr (Finset.mem_insert_self _ _)
          · rcases Finset.mem_insert.mp hf1 with rfl | hf2
            · exact Or.inl rfl
            · exact Or.inr (Finset.mem_insert_of_mem hf2)
        rcases hf_cases with rfl | hfS'
        · have hX' : pairFaceX H' x' y' = pairFaceX H x₀ y₀ := by
            ext s
            rw [mem_pairFaceX_iff hx'y', mem_pairFaceX_iff hx₀y₀]
            constructor
            · rintro ⟨hx's, hy's, hins⟩
              rcases (mem_pairSymmetrize_faces_iff hx₀y₀ hx'y').mp hins with
                ⟨hx', _, _⟩ | ⟨_, _, hgX⟩ | ⟨hx', _, _⟩ | ⟨_, hy', _⟩
              · exact absurd (Finset.mem_insert_self _ _) hx'
              · rw [Finset.erase_insert hx's] at hgX
                exact (mem_pairFaceX_iff hx₀y₀).mp hgX
              · exact absurd (Finset.mem_insert_self _ _) hx'
              · exact (Finset.mem_insert.mp hy').elim (fun h ↦ absurd h.symm hx'y')
                  (fun h ↦ absurd h hy's)
            · rintro ⟨hx0s, hy0s, hins⟩
              have hd := hdisj_faces _ hins (Or.inl (Finset.mem_insert_self _ _))
              have hx's : x' ∉ s := fun h ↦ hd.1 (Finset.mem_insert_of_mem h)
              have hy's : y' ∉ s := fun h ↦ hd.2 (Finset.mem_insert_of_mem h)
              refine ⟨hx's, hy's, (mem_pairSymmetrize_faces_iff hx₀y₀ hx'y').mpr
                (Or.inr (Or.inl ⟨Finset.mem_insert_self _ _,
                  fun h ↦ (Finset.mem_insert.mp h).elim (fun h2 ↦ hx'y' h2.symm) hy's, ?_⟩))⟩
              rw [Finset.erase_insert hx's]
              exact (mem_pairFaceX_iff hx₀y₀).mpr ⟨hx0s, hy0s, hins⟩
          have hY' : pairFaceY H' x' y' = pairFaceY H x₀ y₀ := by
            ext s
            rw [mem_pairFaceY_iff hx'y', mem_pairFaceY_iff hx₀y₀]
            constructor
            · rintro ⟨hx's, hy's, hins⟩
              rcases (mem_pairSymmetrize_faces_iff hx₀y₀ hx'y').mp hins with
                ⟨_, hy', _⟩ | ⟨_, hy', _⟩ | ⟨_, _, hgY⟩ | ⟨hx', _, _⟩
              · exact absurd (Finset.mem_insert_self _ _) hy'
              · exact absurd (Finset.mem_insert_self _ _) hy'
              · rw [Finset.erase_insert hy's] at hgY
                exact (mem_pairFaceY_iff hx₀y₀).mp hgY
              · exact (Finset.mem_insert.mp hx').elim (fun h ↦ absurd h hx'y')
                  (fun h ↦ absurd h hx's)
            · rintro ⟨hx0s, hy0s, hins⟩
              have hd := hdisj_faces _ hins (Or.inr (Finset.mem_insert_self _ _))
              have hx's : x' ∉ s := fun h ↦ hd.1 (Finset.mem_insert_of_mem h)
              have hy's : y' ∉ s := fun h ↦ hd.2 (Finset.mem_insert_of_mem h)
              refine ⟨hx's, hy's, (mem_pairSymmetrize_faces_iff hx₀y₀ hx'y').mpr
                (Or.inr (Or.inr (Or.inl ⟨fun h ↦ (Finset.mem_insert.mp h).elim
                  (fun h2 ↦ hx'y' h2) hx's, Finset.mem_insert_self _ _, ?_⟩)))⟩
              rw [Finset.erase_insert hy's]
              exact (mem_pairFaceY_iff hx₀y₀).mpr ⟨hx0s, hy0s, hins⟩
          have hXY' : pairFaceXY H' x' y' = pairFaceXY H x₀ y₀ := by
            ext s
            rw [mem_pairFaceXY_iff hx'y', mem_pairFaceXY_iff hx₀y₀]
            constructor
            · rintro ⟨hx's, hy's, hins⟩
              rcases (mem_pairSymmetrize_faces_iff hx₀y₀ hx'y').mp hins with
                ⟨hx', _, _⟩ | ⟨_, hy', _⟩ | ⟨hx', _, _⟩ | ⟨_, _, hgXY⟩
              · exact absurd (Finset.mem_insert_self _ _) hx'
              · exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hy'
              · exact absurd (Finset.mem_insert_self _ _) hx'
              · rw [Finset.erase_insert (by simp [hx'y', hx's]), Finset.erase_insert hy's] at hgXY
                exact (mem_pairFaceXY_iff hx₀y₀).mp hgXY
            · rintro ⟨hx0s, hy0s, hins⟩
              have hd := hdisj_faces _ hins (Or.inl (Finset.mem_insert_self _ _))
              have hx's : x' ∉ s :=
                fun h ↦ hd.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
              have hy's : y' ∉ s :=
                fun h ↦ hd.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
              refine ⟨hx's, hy's, (mem_pairSymmetrize_faces_iff hx₀y₀ hx'y').mpr
                (Or.inr (Or.inr (Or.inr ⟨Finset.mem_insert_self _ _,
                  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩)))⟩
              rw [Finset.erase_insert (by simp [hx'y', hx's]), Finset.erase_insert hy's]
              exact (mem_pairFaceXY_iff hx₀y₀).mpr ⟨hx0s, hy0s, hins⟩
          exact ⟨hX'.trans hpe0.1, hY'.trans hpe0.2.1, hXY'.trans hpe0.2.2⟩
        · have hfM : f ∈ M := by
            rcases Finset.mem_insert.mp hfS' with rfl | hfS''
            · exact he₀M
            · exact Finset.mem_of_mem_erase (hsubS (Finset.mem_insert_of_mem hfS''))
          have hfe : f ≠ e := by
            rcases Finset.mem_insert.mp hfS' with rfl | hfS''
            · exact he_ne_e0.symm
            · exact fun h ↦ heS (h ▸ hfS'')
          have hiff : ∀ g : Finset V,
              (orient f).1 ∈ g ∨ (orient f).2 ∈ g → (g ∈ H'.faces ↔ g ∈ H.faces) :=
            hsame_not_e f hfM hfe
          have hp_eq : pairFaceX H' (orient f).1 (orient f).2 =
                pairFaceX H (orient f).1 (orient f).2 ∧
              pairFaceY H' (orient f).1 (orient f).2 =
                pairFaceY H (orient f).1 (orient f).2 ∧
              pairFaceXY H' (orient f).1 (orient f).2 =
                pairFaceXY H (orient f).1 (orient f).2 := by
            refine ⟨?_, ?_, ?_⟩
            · ext s; simp only [pairFaceX, Finset.mem_image, Finset.mem_filter]
              exact ⟨fun ⟨g, ⟨hg, h1, h2⟩, h⟩ ↦ ⟨g, ⟨(hiff g (Or.inl h1)).mp hg, h1, h2⟩, h⟩,
                fun ⟨g, ⟨hg, h1, h2⟩, h⟩ ↦ ⟨g, ⟨(hiff g (Or.inl h1)).mpr hg, h1, h2⟩, h⟩⟩
            · ext s; simp only [pairFaceY, Finset.mem_image, Finset.mem_filter]
              exact ⟨fun ⟨g, ⟨hg, h1, h2⟩, h⟩ ↦ ⟨g, ⟨(hiff g (Or.inr h1)).mp hg, h1, h2⟩, h⟩,
                fun ⟨g, ⟨hg, h1, h2⟩, h⟩ ↦ ⟨g, ⟨(hiff g (Or.inr h1)).mpr hg, h1, h2⟩, h⟩⟩
            · ext s; simp only [pairFaceXY, Finset.mem_image, Finset.mem_filter]
              exact ⟨fun ⟨g, ⟨hg, h1, h2⟩, h⟩ ↦ ⟨g, ⟨(hiff g (Or.inl h1)).mp hg, h1, h2⟩, h⟩,
                fun ⟨g, ⟨hg, h1, h2⟩, h⟩ ↦ ⟨g, ⟨(hiff g (Or.inl h1)).mpr hg, h1, h2⟩, h⟩⟩
          have hprev := hsymS f hfS'
          exact ⟨hp_eq.1.trans hprev.1, hp_eq.2.1.trans hprev.2.1, hp_eq.2.2.trans hprev.2.2⟩
  obtain ⟨H, hfree, hcnt, _, _, hsym_all⟩ := hstep (M.erase e₀) (Subset.rfl)
  refine ⟨H, orient, hfree, hcnt, horient, fun e₁ he₁ e₂ he₂ ↦ ?_⟩
  have he1_mem : e₁ ∈ insert e₀ (M.erase e₀) := by
    by_cases h : e₁ = e₀
    · simp [h]
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, he₁⟩)
  have he2_mem : e₂ ∈ insert e₀ (M.erase e₀) := by
    by_cases h : e₂ = e₀
    · simp [h]
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, he₂⟩)
  have h1 := hsym_all e₁ he1_mem
  have h2 := hsym_all e₂ he2_mem
  exact ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, h1.2.2.trans h2.2.2.symm⟩

end PairSymmetrization

end Papers.arxiv_2310_01822

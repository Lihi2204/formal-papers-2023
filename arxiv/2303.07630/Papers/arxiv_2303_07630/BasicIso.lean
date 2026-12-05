module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikio Ichishima, Francesc A.
   Muntaner-Batle, "Non-isomorphic graphs with common degree sequences", arXiv:2303.07630,
   https://arxiv.org/abs/2303.07630v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Vertex-Addition and Vertex-Deletion Graph Isomorphism Lemmas

This module formalizes the two introductory graph-isomorphism lemmas of Ichishima and
Muntaner-Batle (`arXiv:2303.07630`, Section 1), together with the combined
isolated-and-universal vertex extension operator `addIsolatedAndUniversal` used in the proof of
the main theorem:

1. Universal-vertex deletion isomorphism invariance (`basic1`, matching `\label{basic1}`), plus
   the general uniqueness-free universal-vertex cancellation theorems
   `iso_iff_induce_compl_of_isUniversal` and `iso_join_bot_iff`.
2. Isolated-vertex addition isomorphism invariance (`basic2`, matching `\label{basic2}`), plus
   `iso_iff_induce_compl_of_isIsolated`.
3. The two-vertex extension `addIsolatedAndUniversal G := (G ⊕g ⊥).join ⊥`, its connectedness,
   and its isomorphism equivalence `iso_addIsolatedAndUniversal_iff`.

## Main declarations

* `Papers.arxiv_2303_07630.basic1`
* `Papers.arxiv_2303_07630.basic2`
* `Papers.arxiv_2303_07630.iso_iff_induce_compl_of_isUniversal`
* `Papers.arxiv_2303_07630.iso_iff_induce_compl_of_isIsolated`
* `Papers.arxiv_2303_07630.iso_join_bot_iff`
* `Papers.arxiv_2303_07630.addIsolatedAndUniversal`
* `Papers.arxiv_2303_07630.iso_addIsolatedAndUniversal_iff`
* `Papers.arxiv_2303_07630.connected_addIsolatedAndUniversal`

## Source correspondence

`main.tex` (`arXiv:2303.07630`):
* `\label{basic1}` (`main.tex:110-154`): `Papers.arxiv_2303_07630.basic1`.
* `\label{basic2}` (`main.tex:156-186`): `Papers.arxiv_2303_07630.basic2`.

## Formalization Notes

None for the statements of `\label{basic1}` and `\label{basic2}` (see
`README.md#formalization-notes` for
statement discrepancies elsewhere in the source).
-/

public section

namespace Papers.arxiv_2303_07630

open SimpleGraph

section IsolatedCancellation

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

private lemma isIsolated_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {v : V} (hv : G.IsIsolated v) : H.IsIsolated (e v) := fun w h ↦
  hv (e.symm w) (by simpa [e.symm_apply_apply] using e.symm.map_adj_iff.mpr h)

private lemma isUniversal_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {v : V} (hv : G.IsUniversal v) : H.IsUniversal (e v) := fun w hne ↦ by
  have hne' : v ≠ e.symm w := fun h ↦ hne (by simp [h])
  simpa using e.map_adj_iff.mpr (hv hne')

private def isoSwapOfIsIsolated {V : Type*} [DecidableEq V] {G : SimpleGraph V} (u₁ u₂ : V)
    (h₁ : G.IsIsolated u₁) (h₂ : G.IsIsolated u₂) : G ≃g G where
  toEquiv := Equiv.swap u₁ u₂
  map_rel_iff' {x y} := by
    by_cases hx1 : x = u₁
    · subst hx1; simp [h₁ y, h₂ (Equiv.swap x u₂ y)]
    · by_cases hx2 : x = u₂
      · subst hx2; simp [h₂ y, h₁ (Equiv.swap u₁ x y)]
      · by_cases hy1 : y = u₁
        · subst hy1
          simp only [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_left]
          exact ⟨fun h ↦ absurd h.symm (h₂ x), fun h ↦ absurd h.symm (h₁ x)⟩
        · by_cases hy2 : y = u₂
          · subst hy2
            simp only [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_right]
            exact ⟨fun h ↦ absurd h.symm (h₁ x), fun h ↦ absurd h.symm (h₂ x)⟩
          · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hy1 hy2]

private lemma isoSwapOfIsIsolated_apply {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (u₁ u₂ : V) (h₁ : G.IsIsolated u₁) (h₂ : G.IsIsolated u₂) (x : V) :
    isoSwapOfIsIsolated u₁ u₂ h₁ h₂ x = Equiv.swap u₁ u₂ x := rfl

/-- Every simple graph with an isolated vertex `v₀` is isomorphic to the disjoint union of
`G.induce {v₀}ᶜ` and a single isolated vertex. -/
noncomputable def isoInduceComplSumBot {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (hv₀ : G.IsIsolated v₀) :
    G ≃g (G.induce ({v₀}ᶜ : Set V)) ⊕g (⊥ : SimpleGraph Unit) := by
  classical
  refine
    { toEquiv :=
        { toFun := fun v ↦ if hv : v = v₀ then .inr () else .inl ⟨v, hv⟩
          invFun := Sum.elim Subtype.val (fun _ ↦ v₀)
          left_inv := fun v ↦ by by_cases hv : v = v₀ <;> simp [hv]
          right_inv := by
            rintro (⟨v, hv⟩ | ⟨⟩)
            · simp [Set.mem_compl_singleton_iff.mp hv]
            · simp }
      map_rel_iff' := fun {x y} ↦ ?_ }
  dsimp only [Equiv.coe_fn_mk]
  by_cases hx : x = v₀ <;> by_cases hy : y = v₀
  · subst hx hy; simp
  · subst hx; simp only [↓reduceDIte, hy]
    exact ⟨fun h ↦ (not_adj_sum_inl_inr _ _ h.symm).elim, fun h ↦ absurd h (hv₀ y)⟩
  · subst hy; simp only [hx, ↓reduceDIte, not_adj_sum_inl_inr, false_iff]
    exact fun h ↦ hv₀ x h.symm
  · simp [hx, hy]

/-- Every simple graph with a universal vertex `v₀` is isomorphic to the complete join of
`G.induce {v₀}ᶜ` and a single vertex. -/
noncomputable def isoInduceComplJoinBot {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (hv₀ : G.IsUniversal v₀) :
    G ≃g (G.induce ({v₀}ᶜ : Set V)).join (⊥ : SimpleGraph Unit) := by
  classical
  refine
    { toEquiv :=
        { toFun := fun v ↦ if hv : v = v₀ then .inr () else .inl ⟨v, hv⟩
          invFun := Sum.elim Subtype.val (fun _ ↦ v₀)
          left_inv := fun v ↦ by by_cases hv : v = v₀ <;> simp [hv]
          right_inv := by
            rintro (⟨v, hv⟩ | ⟨⟩)
            · simp [Set.mem_compl_singleton_iff.mp hv]
            · simp }
      map_rel_iff' := fun {x y} ↦ ?_ }
  dsimp only [Equiv.coe_fn_mk]
  by_cases hx : x = v₀ <;> by_cases hy : y = v₀
  · subst hx hy; simp
  · subst hx; simp [hy, hv₀ (Ne.symm hy)]
  · subst hy; simp [hx, (hv₀ (Ne.symm hx)).symm]
  · simp [hx, hy]

private def isoRestrictFixed {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {v₁ : V₁} {v₂ : V₂} (hv : e v₁ = v₂) (hvinv : e.symm v₂ = v₁) :
    G₁.induce ({v₁}ᶜ : Set V₁) ≃g G₂.induce ({v₂}ᶜ : Set V₂) where
  toFun u := ⟨e u.1, fun h ↦ u.2 (e.injective (hv ▸ h))⟩
  invFun w := ⟨e.symm w.1, fun h ↦ w.2 (by
    simp only [Set.mem_singleton_iff] at h ⊢
    exact e.symm.injective (h.trans hvinv.symm))⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_rel_iff' := e.map_adj_iff

/-- **Isolated-vertex addition isomorphism invariance**: two simple graphs `G₁` and `G₂` are
isomorphic if and only if the graphs obtained by adjoining a new isolated vertex to each are
isomorphic. -/
theorem basic2 (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    Nonempty (G₁ ≃g G₂) ↔
      Nonempty (G₁ ⊕g (⊥ : SimpleGraph Unit) ≃g G₂ ⊕g (⊥ : SimpleGraph Unit)) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨Iso.sumCongr e Iso.refl⟩
  · rintro ⟨e⟩
    classical
    let H₁ : SimpleGraph (V₁ ⊕ Unit) := G₁ ⊕g (⊥ : SimpleGraph Unit)
    let H₂ : SimpleGraph (V₂ ⊕ Unit) := G₂ ⊕g (⊥ : SimpleGraph Unit)
    have hiso1 : H₁.IsIsolated (.inr ()) := fun w h ↦ by
      cases w with
      | inl _ => exact not_adj_sum_inl_inr _ _ h.symm
      | inr _ => exact (sum_adj_inr.mp h)
    have hiso2 : H₂.IsIsolated (.inr ()) := fun w h ↦ by
      cases w with
      | inl _ => exact not_adj_sum_inl_inr _ _ h.symm
      | inr _ => exact (sum_adj_inr.mp h)
    let sw : H₂ ≃g H₂ :=
      isoSwapOfIsIsolated (e (.inr ())) (.inr ()) (isIsolated_of_iso e hiso1) hiso2
    let e' : H₁ ≃g H₂ := e.trans sw
    have he'_fix : e' (.inr ()) = .inr () := by
      change sw (e (.inr ())) = .inr ()
      rw [isoSwapOfIsIsolated_apply, Equiv.swap_apply_left]
    have h_img_inl : ∀ u : V₁, ∃ y : V₂, e' (.inl u) = .inl y := by
      intro u
      cases hval : e' (.inl u) with
      | inl y => exact ⟨y, rfl⟩
      | inr t =>
        exfalso
        have hinj : (.inl u : V₁ ⊕ Unit) = .inr () :=
          e'.injective (by rw [hval, he'_fix])
        cases hinj
    have he'_symm_fix : e'.symm (.inr ()) = .inr () :=
      e'.symm_apply_eq.mpr he'_fix.symm
    have h_symm_inl : ∀ y : V₂, ∃ u : V₁, e'.symm (.inl y) = .inl u := by
      intro y
      cases hval : e'.symm (.inl y) with
      | inl u => exact ⟨u, rfl⟩
      | inr t =>
        exfalso
        have hinj : (.inl y : V₂ ⊕ Unit) = .inr () :=
          e'.symm.injective (by rw [hval, he'_symm_fix])
        cases hinj
    refine ⟨{
      toFun := fun u ↦ (h_img_inl u).choose
      invFun := fun y ↦ (h_symm_inl y).choose
      left_inv := fun u ↦ by
        have h1 : e' (.inl u) = .inl (h_img_inl u).choose := (h_img_inl u).choose_spec
        have h2 : e'.symm (.inl (h_img_inl u).choose) = .inl (h_symm_inl _).choose :=
          (h_symm_inl (h_img_inl u).choose).choose_spec
        have h3 : (.inl (h_symm_inl (h_img_inl u).choose).choose : V₁ ⊕ Unit) = .inl u := by
          rw [← h2, ← h1, e'.symm_apply_apply]
        exact Sum.inl.inj h3
      right_inv := fun y ↦ by
        have h1 : e'.symm (.inl y) = .inl (h_symm_inl y).choose := (h_symm_inl y).choose_spec
        have h2 : e' (.inl (h_symm_inl y).choose) = .inl (h_img_inl _).choose :=
          (h_img_inl (h_symm_inl y).choose).choose_spec
        have h3 : (.inl (h_img_inl (h_symm_inl y).choose).choose : V₂ ⊕ Unit) = .inl y := by
          rw [← h2, ← h1, e'.apply_symm_apply]
        exact Sum.inl.inj h3
      map_rel_iff' := fun {u₁ u₂} ↦ by
        have h1 : e' (.inl u₁) = .inl (h_img_inl u₁).choose := (h_img_inl u₁).choose_spec
        have h2 : e' (.inl u₂) = .inl (h_img_inl u₂).choose := (h_img_inl u₂).choose_spec
        have hadj := e'.map_adj_iff (v := .inl u₁) (w := .inl u₂)
        rw [h1, h2] at hadj
        simpa [H₁, H₂, sum_adj_inl] using hadj }⟩

/-- Deleting an isolated vertex from each of two graphs preserves isomorphism equivalence. -/
theorem iso_iff_induce_compl_of_isIsolated {v₁ : V₁} {v₂ : V₂}
    (hv₁ : G₁.IsIsolated v₁) (hv₂ : G₂.IsIsolated v₂) :
    Nonempty (G₁ ≃g G₂) ↔
      Nonempty (G₁.induce ({v₁}ᶜ : Set V₁) ≃g G₂.induce ({v₂}ᶜ : Set V₂)) := by
  have h1 : Nonempty (G₁ ≃g G₂) ↔
      Nonempty ((G₁.induce ({v₁}ᶜ : Set V₁)) ⊕g (⊥ : SimpleGraph Unit) ≃g
        (G₂.induce ({v₂}ᶜ : Set V₂)) ⊕g (⊥ : SimpleGraph Unit)) := by
    refine ⟨fun ⟨e⟩ ↦ ⟨(isoInduceComplSumBot hv₁).symm.trans
        (e.trans (isoInduceComplSumBot hv₂))⟩,
      fun ⟨e⟩ ↦ ⟨(isoInduceComplSumBot hv₁).trans
        (e.trans (isoInduceComplSumBot hv₂).symm)⟩⟩
  exact h1.trans (basic2 (G₁.induce ({v₁}ᶜ : Set V₁)) (G₂.induce ({v₂}ᶜ : Set V₂))).symm

end IsolatedCancellation

section UniversalCancellation

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

private def isoComplEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by simp [compl_adj, e.injective.ne_iff, e.map_adj_iff]

private def isoComplJoinBotEquiv (G : SimpleGraph V₁) :
    (G.join (⊥ : SimpleGraph Unit))ᶜ ≃g Gᶜ ⊕g (⊥ : SimpleGraph Unit) where
  toEquiv := Equiv.refl (V₁ ⊕ Unit)
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp [compl_adj]

/-- Joining a new universal vertex to each of two graphs preserves isomorphism equivalence. -/
theorem iso_join_bot_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    Nonempty (G₁.join (⊥ : SimpleGraph Unit) ≃g G₂.join (⊥ : SimpleGraph Unit)) ↔
      Nonempty (G₁ ≃g G₂) := by
  constructor
  · rintro ⟨e⟩
    have hcomp : Nonempty (G₁ᶜ ⊕g (⊥ : SimpleGraph Unit) ≃g G₂ᶜ ⊕g (⊥ : SimpleGraph Unit)) :=
      ⟨(isoComplJoinBotEquiv G₁).symm.trans
        ((isoComplEquiv e).trans (isoComplJoinBotEquiv G₂))⟩
    obtain ⟨ec⟩ := (basic2 G₁ᶜ G₂ᶜ).mpr hcomp
    have hec : G₁ᶜᶜ ≃g G₂ᶜᶜ := isoComplEquiv ec
    rw [compl_compl, compl_compl] at hec
    exact ⟨hec⟩
  · rintro ⟨e⟩
    exact ⟨Iso.joinCongr e Iso.refl⟩

/-- Deleting a universal vertex from each of two graphs preserves isomorphism equivalence, without
requiring uniqueness of the universal vertices. -/
theorem iso_iff_induce_compl_of_isUniversal {v₁ : V₁} {v₂ : V₂}
    (hv₁ : G₁.IsUniversal v₁) (hv₂ : G₂.IsUniversal v₂) :
    Nonempty (G₁ ≃g G₂) ↔
      Nonempty (G₁.induce ({v₁}ᶜ : Set V₁) ≃g G₂.induce ({v₂}ᶜ : Set V₂)) := by
  have h1 : Nonempty (G₁ ≃g G₂) ↔
      Nonempty ((G₁.induce ({v₁}ᶜ : Set V₁)).join (⊥ : SimpleGraph Unit) ≃g
        (G₂.induce ({v₂}ᶜ : Set V₂)).join (⊥ : SimpleGraph Unit)) := by
    refine ⟨fun ⟨e⟩ ↦ ⟨(isoInduceComplJoinBot hv₁).symm.trans
        (e.trans (isoInduceComplJoinBot hv₂))⟩,
      fun ⟨e⟩ ↦ ⟨(isoInduceComplJoinBot hv₁).trans
        (e.trans (isoInduceComplJoinBot hv₂).symm)⟩⟩
  exact h1.trans (iso_join_bot_iff (G₁.induce ({v₁}ᶜ : Set V₁)) (G₂.induce ({v₂}ᶜ : Set V₂)))

/-- **Universal-vertex deletion isomorphism invariance**: if two finite graphs `G₁` and `G₂` of
order `n` admit unique vertices `v₁` and `v₂` of degree `n - 1`, then `G₁ ≃g G₂` if and only if
`G₁ - v₁ ≃g G₂ - v₂`. -/
theorem basic1 [Fintype V₁] [Fintype V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {n : ℕ} (hcard₁ : Fintype.card V₁ = n) (hcard₂ : Fintype.card V₂ = n)
    {v₁ : V₁} {v₂ : V₂}
    (hv₁ : G₁.degree v₁ = n - 1 ∧ ∀ u, G₁.degree u = n - 1 → u = v₁)
    (hv₂ : G₂.degree v₂ = n - 1 ∧ ∀ u, G₂.degree u = n - 1 → u = v₂) :
    Nonempty (G₁ ≃g G₂) ↔
      Nonempty (G₁.induce ({v₁}ᶜ : Set V₁) ≃g G₂.induce ({v₂}ᶜ : Set V₂)) := by
  constructor
  · rintro ⟨e⟩
    have hev₁ : e v₁ = v₂ := by
      apply hv₂.2
      rw [e.degree_eq v₁, hv₁.1]
    have hev₂ : e.symm v₂ = v₁ := by
      apply hv₁.2
      rw [e.symm.degree_eq v₂, hv₂.1]
    exact ⟨isoRestrictFixed e hev₁ hev₂⟩
  · rintro ⟨e'⟩
    have huniv₁ : G₁.IsUniversal v₁ := (G₁.degree_eq_card_sub_one v₁).mp (hcard₁.symm ▸ hv₁.1)
    have huniv₂ : G₂.IsUniversal v₂ := (G₂.degree_eq_card_sub_one v₂).mp (hcard₂.symm ▸ hv₂.1)
    exact (iso_iff_induce_compl_of_isUniversal huniv₁ huniv₂).mpr ⟨e'⟩

end UniversalCancellation

section AddIsolatedAndUniversal

variable {V₁ V₂ : Type*}

/-- The two-vertex extension `(G ⊕g ⊥).join ⊥` obtained by first adjoining an isolated vertex
and then adjoining a universal vertex adjacent to all remaining vertices. -/
def addIsolatedAndUniversal (G : SimpleGraph V₁) : SimpleGraph ((V₁ ⊕ Unit) ⊕ Unit) :=
  (G ⊕g (⊥ : SimpleGraph Unit)).join (⊥ : SimpleGraph Unit)

/-- Definitional unfolding lemma for `addIsolatedAndUniversal`. -/
theorem addIsolatedAndUniversal_def (G : SimpleGraph V₁) :
    addIsolatedAndUniversal G = (G ⊕g (⊥ : SimpleGraph Unit)).join (⊥ : SimpleGraph Unit) := by
  rfl

/-- The newly adjoined top vertex `.inr ()` is universal in `addIsolatedAndUniversal G`. -/
theorem isUniversal_addIsolatedAndUniversal_inr (G : SimpleGraph V₁) :
    (addIsolatedAndUniversal G).IsUniversal (.inr ()) := by
  intro w hne
  cases w with
  | inl u => exact join_adj_inr_inl () u
  | inr t => exact absurd (congrArg Sum.inr (Subsingleton.elim t ())) hne.symm

/-- Every graph of the form `addIsolatedAndUniversal G` is connected. -/
theorem connected_addIsolatedAndUniversal (G : SimpleGraph V₁) :
    (addIsolatedAndUniversal G).Connected :=
  Connected.of_isUniversal (isUniversal_addIsolatedAndUniversal_inr G)

/-- Two graphs `G₁` and `G₂` are isomorphic if and only if their extensions
`addIsolatedAndUniversal G₁` and `addIsolatedAndUniversal G₂` are isomorphic. -/
theorem iso_addIsolatedAndUniversal_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    Nonempty (addIsolatedAndUniversal G₁ ≃g addIsolatedAndUniversal G₂) ↔ Nonempty (G₁ ≃g G₂) := by
  rw [addIsolatedAndUniversal_def, addIsolatedAndUniversal_def, iso_join_bot_iff,
    ← basic2 G₁ G₂]

end AddIsolatedAndUniversal

end Papers.arxiv_2303_07630

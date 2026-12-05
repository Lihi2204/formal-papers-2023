module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.MatchingSplitCore
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Extension Configurations and Exact Bijection with `ExtSub`

This file defines the finite configuration space `ExtConfig H U G f eRest` encoding extensions of a
fixed core embedding `f : H[U] ↪ G` inside `G - f(U)` via an involution `π` on `Fin m` plus
isolated-vertex and matching-edge neighbourhood labels, and proves the exact cardinality bijection
`card_extSub_eq_card_extConfig : Nat.card (ExtSub H U f) = Nat.card (ExtConfig H U G f eRest)`.
-/

public section

namespace Papers.arxiv_2301_01696

private theorem sym2_exists_pair' {α : Type*} (e : Sym2 α) : ∃ a b : α, e = s(a, b) := by
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, b, rfl⟩

/-- Concrete data describing an extension of a fixed core embedding `f` inside `G - f(U)`:
an involution `π` on `Fin m`, vertex type labels on fixed points, and ordered edge-endpoint type
pairs on 2-cycles `i < π i`. -/
structure ExtConfig {V W : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V)
    (G : SimpleGraph W)
    (f : CoreEmb H U G) {m : ℕ} (eRest : Fin m ≃ {w : W // w ∉ Set.range f.1}) where
  /-- Involution on the non-core vertices `Fin m`. -/
  perm : Equiv.Perm (Fin m)
  /-- `perm` is an involution (`perm * perm = 1`). -/
  perm_inv : perm * perm = 1
  /-- Every 2-cycle is an edge of `G`. -/
  perm_adj : ∀ i : Fin m, i < perm i → G.Adj (eRest i).1 (eRest (perm i)).1
  /-- Optional isolated-vertex type assigned to each fixed point. -/
  labV : Fin m → Option (Finset U)
  /-- Only fixed points receive vertex labels. -/
  labV_fixed : ∀ i : Fin m, perm i ≠ i → labV i = none
  /-- Every assigned vertex label is valid in `G`. -/
  labV_valid : ∀ i A, labV i = some A → ∀ u ∈ A, G.Adj (eRest i).1 (f.1 u)
  /-- Ordered endpoint-neighbourhood pair assigned to each 2-cycle `i < perm i`. -/
  labE : Fin m → Finset U × Finset U
  /-- Outside `i < perm i`, `labE i` is canonically `(∅, ∅)`. -/
  labE_default : ∀ i : Fin m, ¬(i < perm i) → labE i = (∅, ∅)
  /-- Every 2-cycle endpoint-neighbourhood assignment is valid in `G`. -/
  labE_valid : ∀ i : Fin m, i < perm i →
    (∀ u ∈ (labE i).1, G.Adj (eRest i).1 (f.1 u)) ∧
    (∀ u ∈ (labE i).2, G.Adj (eRest (perm i)).1 (f.1 u))
  /-- Exact multiplicity of each isolated-vertex type `A`. -/
  countV : ∀ A : Finset U,
    (Finset.univ.filter fun i : Fin m => perm i = i ∧ labV i = some A).card =
      isolatedTypeCount H U A
  /-- Exact multiplicity of each matching-edge type `p`. -/
  countE : ∀ p : Sym2 (Finset U),
    (Finset.univ.filter fun i : Fin m =>
      i < perm i ∧ s((labE i).1, (labE i).2) = p).card =
      matchingTypeCount H U p

/-- `ExtConfig` is finite whenever `V` is finite. -/
instance instFiniteExtConfig {V W : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {U : Finset V}
    {G : SimpleGraph W} {f : CoreEmb H U G} {m : ℕ}
    {eRest : Fin m ≃ {w : W // w ∉ Set.range f.1}} :
    Finite (ExtConfig H U G f eRest) := by
  refine Finite.of_injective
    (fun c : ExtConfig H U G f eRest => (c.perm, c.labV, c.labE)) ?_
  intro c₁ c₂ h
  cases c₁; cases c₂
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

/-- Construct the subgraph of `G` encoded by an extension configuration `cfg`. -/
private def extConfigToSub {V W : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {U : Finset V} {G : SimpleGraph W}
    {f : CoreEmb H U G} {m : ℕ} {eRest : Fin m ≃ {w : W // w ∉ Set.range f.1}}
    (cfg : ExtConfig H U G f eRest) : G.Subgraph where
  verts := Set.range f.1 ∪
    {w : W | ∃ i : Fin m, (eRest i).1 = w ∧
      ((cfg.perm i = i ∧ cfg.labV i ≠ none) ∨ cfg.perm i ≠ i)}
  Adj := fun x y =>
    (∃ u₁ u₂ : U, f.1 u₁ = x ∧ f.1 u₂ = y ∧ H.Adj u₁.1 u₂.1) ∨
    (∃ i : Fin m, ∃ u : U, ∃ A : Finset U,
      cfg.perm i = i ∧ cfg.labV i = some A ∧ u ∈ A ∧
      (((eRest i).1 = x ∧ f.1 u = y) ∨ ((eRest i).1 = y ∧ f.1 u = x))) ∨
    (∃ i : Fin m, i < cfg.perm i ∧
      (((eRest i).1 = x ∧ (eRest (cfg.perm i)).1 = y) ∨
       ((eRest i).1 = y ∧ (eRest (cfg.perm i)).1 = x) ∨
       (∃ u ∈ (cfg.labE i).1, ((eRest i).1 = x ∧ f.1 u = y) ∨
         ((eRest i).1 = y ∧ f.1 u = x)) ∨
       (∃ u ∈ (cfg.labE i).2, ((eRest (cfg.perm i)).1 = x ∧ f.1 u = y) ∨
         ((eRest (cfg.perm i)).1 = y ∧ f.1 u = x))))
  adj_sub := by
    rintro x y (⟨u₁, u₂, rfl, rfl, h⟩ | ⟨i, u, A, _, hl, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩)
    · exact f.1.map_rel h
    · exact cfg.labV_valid i A hl u hu
    · exact (cfg.labV_valid i A hl u hu).symm
    · exact cfg.perm_adj i hi
    · exact (cfg.perm_adj i hi).symm
    · exact (cfg.labE_valid i hi).1 u hu
    · exact ((cfg.labE_valid i hi).1 u hu).symm
    · exact (cfg.labE_valid i hi).2 u hu
    · exact ((cfg.labE_valid i hi).2 u hu).symm
  edge_vert := by
    rintro x y (⟨u₁, u₂, rfl, rfl, _⟩ | ⟨i, u, A, hp, hl, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨u, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨u, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩)
    · exact Or.inl ⟨u₁, rfl⟩
    · exact Or.inr ⟨i, rfl, Or.inl ⟨hp, by simp [hl]⟩⟩
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨i, rfl, Or.inr (ne_of_gt hi)⟩
    · have hne : cfg.perm (cfg.perm i) ≠ cfg.perm i := by
        have hinv : cfg.perm (cfg.perm i) = i := by
          simpa [Equiv.Perm.mul_apply] using Equiv.Perm.congr_fun cfg.perm_inv i
        rw [hinv]; exact ne_of_lt hi
      exact Or.inr ⟨cfg.perm i, rfl, Or.inr hne⟩
    · exact Or.inr ⟨i, rfl, Or.inr (ne_of_gt hi)⟩
    · exact Or.inl ⟨u, rfl⟩
    · have hne : cfg.perm (cfg.perm i) ≠ cfg.perm i := by
        have hinv : cfg.perm (cfg.perm i) = i := by
          simpa [Equiv.Perm.mul_apply] using Equiv.Perm.congr_fun cfg.perm_inv i
        rw [hinv]; exact ne_of_lt hi
      exact Or.inr ⟨cfg.perm i, rfl, Or.inr hne⟩
    · exact Or.inl ⟨u, rfl⟩
  symm := ⟨by
    rintro x y (⟨u₁, u₂, rfl, rfl, h⟩ | ⟨i, u, A, hp, hl, hu, h | h⟩ |
      ⟨i, hi, h | h | ⟨u, hu, h | h⟩ | ⟨u, hu, h | h⟩⟩)
    · exact Or.inl ⟨u₂, u₁, rfl, rfl, h.symm⟩
    · exact Or.inr (Or.inl ⟨i, u, A, hp, hl, hu, Or.inr h⟩)
    · exact Or.inr (Or.inl ⟨i, u, A, hp, hl, hu, Or.inl h⟩)
    · exact Or.inr (Or.inr ⟨i, hi, Or.inr (Or.inl h)⟩)
    · exact Or.inr (Or.inr ⟨i, hi, Or.inl h⟩)
    · exact Or.inr (Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inr h⟩))⟩)
    · exact Or.inr (Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inl h⟩))⟩)
    · exact Or.inr (Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr ⟨u, hu, Or.inr h⟩))⟩)
    · exact Or.inr (Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr ⟨u, hu, Or.inl h⟩))⟩)⟩

private theorem extConfigToSub_mem {V W : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) (hU : IsSplittingSet H (U : Set V))
    (G : SimpleGraph W)
    (f : CoreEmb H U G) {m : ℕ} (eRest : Fin m ≃ {w : W // w ∉ Set.range f.1})
    (cfg : ExtConfig H U G f eRest) :
    extConfigToSub cfg ∈ ExtSub H U f := by
  classical
  let toSub := @extConfigToSub V W _ _ H _ U G f m eRest
  change toSub cfg ∈ ExtSub H U f
  have hmate_ex : ∀ (v : V), (¬∀ w : V, w ∉ U → ¬H.Adj v w) → ∃ w : V, w ∉ U ∧ H.Adj v w := by
    intro v h
    rcases not_forall.mp h with ⟨w, hw⟩
    exact ⟨w, (not_imp.mp hw).1, not_not.mp (not_imp.mp hw).2⟩
  have hmate_uniq : ∀ v : V, v ∉ U → (∃ w : V, w ∉ U ∧ H.Adj v w) →
      ∃! w : V, w ∉ U ∧ H.Adj v w := by
    rintro v hv ⟨w, hw, hvw⟩
    refine ⟨w, ⟨hw, hvw⟩, fun w' ⟨hw', hvw'⟩ => ?_⟩
    exact congrArg Subtype.val (hU ⟨v, hv⟩ ⟨w', hw'⟩ ⟨w, hw⟩ hvw' hvw)
  have htoSub_mem : ∀ cfg : ExtConfig H U G f eRest, toSub cfg ∈ ExtSub H U f := by
    intro cfg
    have hpinv : ∀ i, cfg.perm (cfg.perm i) = i := fun i => by
      simpa [Equiv.Perm.mul_apply] using Equiv.Perm.congr_fun cfg.perm_inv i
    let isoH : Finset U → Finset V := fun A =>
      Finset.univ.filter fun v : V =>
        v ∉ U ∧ (∀ w : V, w ∉ U → ¬H.Adj v w) ∧ nbrInU H U v = A
    let isoC : Finset U → Finset (Fin m) := fun A =>
      Finset.univ.filter fun i : Fin m => cfg.perm i = i ∧ cfg.labV i = some A
    let isoBij : ∀ A : Finset U, isoH A ≃ isoC A := fun A =>
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact (cfg.countV A).symm)
    let edgeH : Sym2 (Finset U) → Finset (Sym2 V) := fun p =>
      Finset.univ.filter fun e : Sym2 V =>
        (∀ x ∈ e, x ∉ U) ∧ e ∈ H.edgeSet ∧ Sym2.map (nbrInU H U) e = p
    let edgeC : Sym2 (Finset U) → Finset (Fin m) := fun p =>
      Finset.univ.filter fun i : Fin m =>
        i < cfg.perm i ∧ s((cfg.labE i).1, (cfg.labE i).2) = p
    let edgeBij : ∀ p : Sym2 (Finset U), edgeH p ≃ edgeC p := fun p =>
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact (cfg.countE p).symm)
    have hpair : ∀ (p : Sym2 (Finset U)) (e : edgeH p),
        let i := (edgeBij p e).1
        ∃ g : {x : V // x ∈ e.1} ≃ ({i, cfg.perm i} : Finset (Fin m)),
          ∀ x : {x : V // x ∈ e.1},
            ((g x).1 = i ∧ nbrInU H U x.1 = (cfg.labE i).1) ∨
            ((g x).1 = cfg.perm i ∧ nbrInU H U x.1 = (cfg.labE i).2) := by
      intro p e
      set i := (edgeBij p e).1
      have he := Finset.mem_filter.mp e.2
      have hi := Finset.mem_filter.mp (edgeBij p e).2
      rcases sym2_exists_pair' e.1 with ⟨a, b, hab⟩
      have hne_ab : a ≠ b := H.ne_of_adj (by simpa [hab] using he.2.2.1)
      have hne_i : i ≠ cfg.perm i := ne_of_lt hi.2.1
      have hsym : s(nbrInU H U a, nbrInU H U b) = s((cfg.labE i).1, (cfg.labE i).2) := by
        have h1 := he.2.2.2; rw [hab, Sym2.map_mk] at h1
        exact h1.trans hi.2.2.symm
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨{
          toFun := fun x => if x.1 = a then ⟨i, by simp⟩ else ⟨cfg.perm i, by simp⟩
          invFun := fun y => if y.1 = i then ⟨a, by simp [hab]⟩ else ⟨b, by simp [hab]⟩
          left_inv := fun ⟨x, hx⟩ => by
            rw [hab, Sym2.mem_iff] at hx
            rcases hx with rfl | rfl <;> simp [hne_ab, hne_i, Ne.symm]
          right_inv := fun ⟨y, hy⟩ => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> simp [hne_ab, hne_i, Ne.symm]
        }, fun ⟨x, hx⟩ => by
          rw [hab, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact Or.inl ⟨by simp, h1⟩
          · exact Or.inr ⟨by simp [hne_ab.symm], h2⟩⟩
      · refine ⟨{
          toFun := fun x => if x.1 = a then ⟨cfg.perm i, by simp⟩ else ⟨i, by simp⟩
          invFun := fun y => if y.1 = cfg.perm i then ⟨a, by simp [hab]⟩ else ⟨b, by simp [hab]⟩
          left_inv := fun ⟨x, hx⟩ => by
            rw [hab, Sym2.mem_iff] at hx
            rcases hx with rfl | rfl <;> simp [hne_ab, hne_i, Ne.symm]
          right_inv := fun ⟨y, hy⟩ => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> simp [hne_ab, hne_i, Ne.symm]
        }, fun ⟨x, hx⟩ => by
          rw [hab, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact Or.inr ⟨by simp, h1⟩
          · exact Or.inl ⟨by simp [hne_ab.symm], h2⟩⟩
    let pairG := fun p e => (hpair p e).choose
    have hpairG := fun p e => (hpair p e).choose_spec
    have hpairG_congr : ∀ {p₁ p₂ : Sym2 (Finset U)} {e₁ : edgeH p₁} {e₂ : edgeH p₂}
        {x₁ : {x : V // x ∈ e₁.1}} {x₂ : {x : V // x ∈ e₂.1}},
        p₁ = p₂ → e₁.1 = e₂.1 → x₁.1 = x₂.1 →
        (pairG p₁ e₁ x₁).1 = (pairG p₂ e₂ x₂).1 := by
      rintro p _ ⟨e, he₁⟩ ⟨_, he₂⟩ ⟨x, hx₁⟩ ⟨_, hx₂⟩ rfl rfl rfl; rfl
    have hedge_congr : ∀ {p₁ p₂ : Sym2 (Finset U)} {e₁ : edgeH p₁} {e₂ : edgeH p₂},
        p₁ = p₂ → e₁.1 = e₂.1 → (edgeBij p₁ e₁).1 = (edgeBij p₂ e₂).1 := by
      rintro p _ ⟨e, he₁⟩ ⟨_, he₂⟩ rfl rfl; rfl
    have hiso_congr : ∀ {A₁ A₂ : Finset U} {x₁ : isoH A₁} {x₂ : isoH A₂},
        A₁ = A₂ → x₁.1 = x₂.1 → (isoBij A₁ x₁).1 = (isoBij A₂ x₂).1 := by
      rintro A _ ⟨x, hx₁⟩ ⟨_, hx₂⟩ rfl rfl; rfl
    let φVal : V → W := fun v =>
      if hvU : v ∈ U then f.1 ⟨v, hvU⟩
      else if hiso : ∀ w : V, w ∉ U → ¬H.Adj v w then
        (eRest (isoBij (nbrInU H U v)
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU, hiso, rfl⟩⟩).1).1
      else
        let w := (hmate_ex v hiso).choose
        have hw_spec : w ∉ U ∧ H.Adj v w := (hmate_ex v hiso).choose_spec
        let e : Sym2 V := s(v, w)
        let p : Sym2 (Finset U) := Sym2.map (nbrInU H U) e
        have he_mem : e ∈ edgeH p := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hw_spec.2, rfl⟩
          intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
          · exact hvU
          · exact hw_spec.1
        (eRest (pairG p ⟨e, he_mem⟩ ⟨v, Sym2.mem_mk_left v w⟩).1).1
    have hφ_U : ∀ u : U, φVal u.1 = f.1 u := fun u => by simp [φVal, u.2]
    have hφ_iso_val : ∀ (v : V) (hvU : v ∉ U) (hiso : ∀ w : V, w ∉ U → ¬H.Adj v w),
        φVal v = (eRest (isoBij (nbrInU H U v)
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU, hiso, rfl⟩⟩).1).1 := by
      intro v hvU hiso
      simp only [φVal, hvU, ↓reduceDIte, eq_true hiso]
    have hφ_match_val : ∀ (v w : V) (hvU : v ∉ U) (hwU : w ∉ U) (hvw : H.Adj v w),
        let e : Sym2 V := s(v, w)
        let p : Sym2 (Finset U) := Sym2.map (nbrInU H U) e
        ∀ (he_mem : e ∈ edgeH p),
          φVal v = (eRest (pairG p ⟨e, he_mem⟩ ⟨v, Sym2.mem_mk_left v w⟩).1).1 := by
      intro v w hvU hwU hvw e p he_mem
      have hiso : ¬(∀ x : V, x ∉ U → ¬H.Adj v x) := fun h => h w hwU hvw
      have hw_eq : (hmate_ex v hiso).choose = w :=
        (hmate_uniq v hvU ⟨w, hwU, hvw⟩).unique (hmate_ex v hiso).choose_spec ⟨hwU, hvw⟩
      simp only [φVal, hvU, ↓reduceDIte, hiso]
      congr 2
      exact hpairG_congr (by rw [hw_eq]) (by dsimp only; rw [hw_eq]) rfl
    have hφ_not_range : ∀ v ∉ U, φVal v ∉ Set.range f.1 := by
      intro v hvU
      by_cases hi : ∀ w : V, w ∉ U → ¬H.Adj v w
      · rw [hφ_iso_val v hvU hi]; exact (eRest _).2
      · rcases hmate_ex v hi with ⟨w, hwU, hvw⟩
        let e : Sym2 V := s(v, w)
        let p : Sym2 (Finset U) := Sym2.map (nbrInU H U) e
        have he_mem : e ∈ edgeH p := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hvw, rfl⟩
          intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
          · exact hvU
          · exact hwU
        rw [hφ_match_val v w hvU hwU hvw he_mem]; exact (eRest _).2
    have hφ_mem : ∀ v : V, φVal v ∈ (toSub cfg).verts := by
      intro v
      by_cases hvU : v ∈ U
      · rw [hφ_U ⟨v, hvU⟩]; exact Or.inl ⟨⟨v, hvU⟩, rfl⟩
      · by_cases hiso : ∀ w : V, w ∉ U → ¬H.Adj v w
        · rw [hφ_iso_val v hvU hiso]
          set j := isoBij (nbrInU H U v)
            ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU, hiso, rfl⟩⟩
          have hj := Finset.mem_filter.mp j.2
          exact Or.inr ⟨j.1, rfl, Or.inl ⟨hj.2.1, by simp [hj.2.2]⟩⟩
        · rcases hmate_ex v hiso with ⟨w, hwU, hvw⟩
          let e : Sym2 V := s(v, w)
          let p : Sym2 (Finset U) := Sym2.map (nbrInU H U) e
          have he_mem : e ∈ edgeH p := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hvw, rfl⟩
            intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
            · exact hvU
            · exact hwU
          rw [hφ_match_val v w hvU hwU hvw he_mem]
          set j := pairG p ⟨e, he_mem⟩ ⟨v, Sym2.mem_mk_left v w⟩
          have hi := Finset.mem_filter.mp (edgeBij p ⟨e, he_mem⟩).2
          have hj_ne : cfg.perm j.1 ≠ j.1 := by
            rcases hpairG p ⟨e, he_mem⟩ ⟨v, Sym2.mem_mk_left v w⟩ with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [h1]; exact ne_of_gt hi.2.1
            · rw [h1, hpinv]; exact ne_of_lt hi.2.1
          exact Or.inr ⟨j.1, rfl, Or.inr hj_ne⟩
    have hφ_inj : Function.Injective φVal := by
      intro v₁ v₂ hEq
      by_cases h1U : v₁ ∈ U
      · by_cases h2U : v₂ ∈ U
        · rw [hφ_U ⟨v₁, h1U⟩, hφ_U ⟨v₂, h2U⟩] at hEq
          exact congrArg Subtype.val (f.2 hEq)
        · exact absurd ⟨⟨v₁, h1U⟩, (hφ_U ⟨v₁, h1U⟩).symm.trans hEq⟩ (hφ_not_range v₂ h2U)
      · by_cases h2U : v₂ ∈ U
        · exact absurd ⟨⟨v₂, h2U⟩, (hφ_U ⟨v₂, h2U⟩).symm.trans hEq.symm⟩ (hφ_not_range v₁ h1U)
        · by_cases hi1 : ∀ w : V, w ∉ U → ¬H.Adj v₁ w
          · by_cases hi2 : ∀ w : V, w ∉ U → ¬H.Adj v₂ w
            · rw [hφ_iso_val v₁ h1U hi1, hφ_iso_val v₂ h2U hi2] at hEq
              have hij := eRest.injective (Subtype.ext hEq)
              have hA1 := (Finset.mem_filter.mp (isoBij (nbrInU H U v₁)
                ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1U, hi1, rfl⟩⟩).2).2.2
              have hA2 := (Finset.mem_filter.mp (isoBij (nbrInU H U v₂)
                ⟨v₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2U, hi2, rfl⟩⟩).2).2.2
              rw [hij] at hA1
              have hAeq : nbrInU H U v₁ = nbrInU H U v₂ := Option.some.inj (hA1.symm.trans hA2)
              have hsub : (⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1U, hi1, rfl⟩⟩ :
                  isoH (nbrInU H U v₁)) =
                  ⟨v₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2U, hi2, hAeq.symm⟩⟩ := by
                apply (isoBij (nbrInU H U v₁)).injective
                apply Subtype.ext
                rw [hij]
                exact hiso_congr hAeq.symm rfl
              exact congrArg Subtype.val hsub
            · exfalso
              rcases hmate_ex v₂ hi2 with ⟨w₂, hw₂U, h2w⟩
              let e : Sym2 V := s(v₂, w₂)
              let p : Sym2 (Finset U) := Sym2.map (nbrInU H U) e
              have he_mem : e ∈ edgeH p := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h2w, rfl⟩
                intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
                · exact h2U
                · exact hw₂U
              rw [hφ_iso_val v₁ h1U hi1, hφ_match_val v₂ w₂ h2U hw₂U h2w he_mem] at hEq
              have hij := eRest.injective (Subtype.ext hEq)
              have hfix := (Finset.mem_filter.mp (isoBij (nbrInU H U v₁)
                ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1U, hi1, rfl⟩⟩).2).2.1
              have hlt := (Finset.mem_filter.mp (edgeBij p ⟨e, he_mem⟩).2).2.1
              rw [hij] at hfix
              rcases hpairG p ⟨e, he_mem⟩ ⟨v₂, Sym2.mem_mk_left v₂ w₂⟩ with ⟨h1, _⟩ | ⟨h1, _⟩
              · rw [h1] at hfix; exact (ne_of_gt hlt) hfix
              · rw [h1, hpinv] at hfix; exact (ne_of_lt hlt) hfix
          · by_cases hi2 : ∀ w : V, w ∉ U → ¬H.Adj v₂ w
            · exfalso
              rcases hmate_ex v₁ hi1 with ⟨w₁, hw₁U, h1w⟩
              let e : Sym2 V := s(v₁, w₁)
              let p : Sym2 (Finset U) := Sym2.map (nbrInU H U) e
              have he_mem : e ∈ edgeH p := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h1w, rfl⟩
                intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
                · exact h1U
                · exact hw₁U
              rw [hφ_match_val v₁ w₁ h1U hw₁U h1w he_mem, hφ_iso_val v₂ h2U hi2] at hEq
              have hij := eRest.injective (Subtype.ext hEq)
              have hfix := (Finset.mem_filter.mp (isoBij (nbrInU H U v₂)
                ⟨v₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2U, hi2, rfl⟩⟩).2).2.1
              have hlt := (Finset.mem_filter.mp (edgeBij p ⟨e, he_mem⟩).2).2.1
              rw [← hij] at hfix
              rcases hpairG p ⟨e, he_mem⟩ ⟨v₁, Sym2.mem_mk_left v₁ w₁⟩ with ⟨h1, _⟩ | ⟨h1, _⟩
              · rw [h1] at hfix; exact (ne_of_gt hlt) hfix
              · rw [h1, hpinv] at hfix; exact (ne_of_lt hlt) hfix
            · rcases hmate_ex v₁ hi1 with ⟨w₁, hw₁U, h1w⟩
              rcases hmate_ex v₂ hi2 with ⟨w₂, hw₂U, h2w⟩
              let e₁ : Sym2 V := s(v₁, w₁)
              let e₂ : Sym2 V := s(v₂, w₂)
              let p₁ := Sym2.map (nbrInU H U) e₁
              let p₂ := Sym2.map (nbrInU H U) e₂
              have he₁ : e₁ ∈ edgeH p₁ := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h1w, rfl⟩
                intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
                · exact h1U
                · exact hw₁U
              have he₂ : e₂ ∈ edgeH p₂ := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h2w, rfl⟩
                intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
                · exact h2U
                · exact hw₂U
              rw [hφ_match_val v₁ w₁ h1U hw₁U h1w he₁,
                hφ_match_val v₂ w₂ h2U hw₂U h2w he₂] at hEq
              have hij := eRest.injective (Subtype.ext hEq)
              set i₁ := (edgeBij p₁ ⟨e₁, he₁⟩).1
              set i₂ := (edgeBij p₂ ⟨e₂, he₂⟩).1
              have hi₁ : i₁ < cfg.perm i₁ ∧ s((cfg.labE i₁).1, (cfg.labE i₁).2) = p₁ :=
                (Finset.mem_filter.mp (edgeBij p₁ ⟨e₁, he₁⟩).2).2
              have hi₂ : i₂ < cfg.perm i₂ ∧ s((cfg.labE i₂).1, (cfg.labE i₂).2) = p₂ :=
                (Finset.mem_filter.mp (edgeBij p₂ ⟨e₂, he₂⟩).2).2
              have hi_eq : i₁ = i₂ := by
                rcases hpairG p₁ ⟨e₁, he₁⟩ ⟨v₁, Sym2.mem_mk_left v₁ w₁⟩ with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
                rcases hpairG p₂ ⟨e₂, he₂⟩ ⟨v₂, Sym2.mem_mk_left v₂ w₂⟩ with ⟨hb, _⟩ | ⟨hb, _⟩
                · exact ha.symm.trans (hij.trans hb)
                · exfalso
                  have h1 : i₁ = cfg.perm i₂ := ha.symm.trans (hij.trans hb)
                  have h2 : cfg.perm i₁ = i₂ := by rw [h1, hpinv]
                  exact lt_asymm hi₁.1 (calc cfg.perm i₁ = i₂ := h2
                    _ < cfg.perm i₂ := hi₂.1
                    _ = i₁ := h1.symm)
                · exfalso
                  have h1 : cfg.perm i₁ = i₂ := ha.symm.trans (hij.trans hb)
                  have h2 : i₁ = cfg.perm i₂ := by rw [← h1, hpinv]
                  exact lt_asymm hi₁.1 (calc cfg.perm i₁ = i₂ := h1
                    _ < cfg.perm i₂ := hi₂.1
                    _ = i₁ := h2.symm)
                · exact cfg.perm.injective (ha.symm.trans (hij.trans hb))
              have hp_eq : p₁ = p₂ := by rw [← hi₁.2, hi_eq, hi₂.2]
              have he_eq : e₁ = e₂ := by
                have h1 : (⟨e₁, he₁⟩ : edgeH p₁) = ⟨e₂, hp_eq ▸ he₂⟩ := by
                  apply (edgeBij p₁).injective
                  apply Subtype.ext
                  change i₁ = (edgeBij p₁ ⟨e₂, hp_eq ▸ he₂⟩).1
                  rw [hi_eq]
                  exact hedge_congr hp_eq.symm rfl
                exact congrArg Subtype.val h1
              have harg : (pairG p₁ ⟨e₁, he₁⟩ ⟨v₁, Sym2.mem_mk_left v₁ w₁⟩).1 =
                  (pairG p₁ ⟨e₁, he₁⟩
                    ⟨v₂, by dsimp only; rw [he_eq]; exact Sym2.mem_mk_left v₂ w₂⟩).1 := by
                rw [hij]
                exact hpairG_congr hp_eq.symm he_eq.symm rfl
              exact congrArg Subtype.val ((pairG p₁ ⟨e₁, he₁⟩).injective (Subtype.ext harg))
    have hφ_surj :
        Function.Surjective (fun v : V => (⟨φVal v, hφ_mem v⟩ : (toSub cfg).verts)) := by
      rintro ⟨w, hw⟩
      rcases hw with ⟨u, rfl⟩ | ⟨j, rfl, ⟨hfix, hne⟩ | hmove⟩
      · exact ⟨u.1, Subtype.ext (hφ_U u)⟩
      · rcases Option.ne_none_iff_exists'.mp hne with ⟨A, hA⟩
        set v := (isoBij A).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix, hA⟩⟩
        have hv := Finset.mem_filter.mp v.2
        refine ⟨v.1, Subtype.ext ?_⟩
        dsimp only
        rw [hφ_iso_val v.1 hv.2.1 hv.2.2.1]
        have happly : (isoBij A v).1 = j :=
          congrArg Subtype.val ((isoBij A).apply_symm_apply _)
        congr 2
        rw [← happly]
        exact hiso_congr hv.2.2.2 rfl
      · set i := if j < cfg.perm j then j else cfg.perm j
        have hi_lt : i < cfg.perm i := by
          by_cases hlt : j < cfg.perm j
          · simp [i, hlt]
          · have hgt : cfg.perm j < j := lt_of_le_of_ne (not_lt.mp hlt) hmove
            simpa [i, hlt, hpinv] using hgt
        have hj_mem : j ∈ ({i, cfg.perm i} : Finset (Fin m)) := by
          by_cases hlt : j < cfg.perm j
          · simp [i, hlt]
          · simp [i, hlt, hpinv]
        set p := s((cfg.labE i).1, (cfg.labE i).2)
        have hi_mem : i ∈ edgeC p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt, rfl⟩
        set e := (edgeBij p).symm ⟨i, hi_mem⟩
        have he_mem := Finset.mem_filter.mp e.2
        have he_apply : edgeBij p e = ⟨i, hi_mem⟩ := (edgeBij p).apply_symm_apply _
        have hj_mem' : j ∈ ({(edgeBij p e).1, cfg.perm (edgeBij p e).1} : Finset (Fin m)) := by
          rw [he_apply]; exact hj_mem
        set x := (pairG p e).symm ⟨j, hj_mem'⟩
        have hx_nU : x.1 ∉ U := he_mem.2.1 x.1 x.2
        rcases Sym2.mem_iff_exists.mp x.2 with ⟨y, hxy⟩
        have hy_nU : y ∉ U := he_mem.2.1 y (by simp [hxy])
        have hxy_adj : H.Adj x.1 y := by simpa [hxy] using he_mem.2.2.1
        have he_xy : s(x.1, y) ∈ edgeH (Sym2.map (nbrInU H U) s(x.1, y)) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hxy_adj, rfl⟩
          intro z hz; rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl
          · exact hx_nU
          · exact hy_nU
        refine ⟨x.1, Subtype.ext ?_⟩
        dsimp only
        rw [hφ_match_val x.1 y hx_nU hy_nU hxy_adj he_xy]
        have hval : (pairG p e x).1 = j := congrArg Subtype.val ((pairG p e).apply_symm_apply _)
        congr 2
        rw [← hval]
        exact hpairG_congr (by rw [← hxy]; exact he_mem.2.2.2) hxy.symm rfl
    have hφ_adj_U : ∀ (v : V) (hvU : v ∉ U) (u : U),
        (toSub cfg).Adj (φVal v) (f.1 u) ↔ H.Adj v u.1 := by
      intro v hvU u
      by_cases hi : ∀ w : V, w ∉ U → ¬H.Adj v w
      · rw [hφ_iso_val v hvU hi]
        set j := isoBij (nbrInU H U v)
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU, hi, rfl⟩⟩
        have hj := Finset.mem_filter.mp j.2
        constructor
        · rintro (⟨u₁, _, hu₁, _, _⟩ | ⟨i, u', A, _, hl, hu', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
            ⟨i, hilt, ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨u', _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
              ⟨u', _, ⟨h1, _⟩ | ⟨h1, _⟩⟩⟩)
          · exact absurd ⟨u₁, hu₁⟩ (eRest j.1).2
          · have hij := eRest.injective (Subtype.ext h1)
            have hu_eq := f.2 h2
            rw [hij, hj.2.2] at hl
            have hA := Option.some.inj hl.symm
            rw [hu_eq, hA] at hu'
            exact (Finset.mem_filter.mp hu').2
          · exact absurd ⟨u, h1.symm⟩ (eRest i).2
          · exact absurd ⟨u, h2.symm⟩ (eRest (cfg.perm i)).2
          · exact absurd ⟨u, h1.symm⟩ (eRest i).2
          · have hij := eRest.injective (Subtype.ext h1)
            rw [hij] at hilt; exact absurd hj.2.1 (ne_of_gt hilt)
          · exact absurd ⟨u, h1.symm⟩ (eRest i).2
          · have hij := eRest.injective (Subtype.ext h1)
            have hne : cfg.perm (cfg.perm i) ≠ cfg.perm i := by
              rw [hpinv]; exact ne_of_lt hilt
            rw [hij] at hne; exact absurd hj.2.1 hne
          · exact absurd ⟨u, h1.symm⟩ (eRest (cfg.perm i)).2
        · intro hadj
          refine Or.inr (Or.inl ⟨j.1, u, nbrInU H U v, hj.2.1, hj.2.2,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩)
      · rcases hmate_ex v hi with ⟨w, hwU, hvw⟩
        let e : Sym2 V := s(v, w)
        let p : Sym2 (Finset U) := Sym2.map (nbrInU H U) e
        have he_mem : e ∈ edgeH p := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hvw, rfl⟩
          intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
          · exact hvU
          · exact hwU
        rw [hφ_match_val v w hvU hwU hvw he_mem]
        set i0 := (edgeBij p ⟨e, he_mem⟩).1
        have hi0 : i0 < cfg.perm i0 ∧ s((cfg.labE i0).1, (cfg.labE i0).2) = p :=
          (Finset.mem_filter.mp (edgeBij p ⟨e, he_mem⟩).2).2
        set j := (pairG p ⟨e, he_mem⟩ ⟨v, Sym2.mem_mk_left v w⟩).1
        have hj_spec : (j = i0 ∧ nbrInU H U v = (cfg.labE i0).1) ∨
            (j = cfg.perm i0 ∧ nbrInU H U v = (cfg.labE i0).2) :=
          hpairG p ⟨e, he_mem⟩ ⟨v, Sym2.mem_mk_left v w⟩
        constructor
        · rintro (⟨u₁, _, hu₁, _, _⟩ | ⟨i, u', A, hp, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
            ⟨i, hilt, ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨u', hu', ⟨h1, h2⟩ | ⟨h1, _⟩⟩ |
              ⟨u', hu', ⟨h1, h2⟩ | ⟨h1, _⟩⟩⟩)
          · exact absurd ⟨u₁, hu₁⟩ (eRest j).2
          · have hij := eRest.injective (Subtype.ext h1)
            rcases hj_spec with ⟨hj1, _⟩ | ⟨hj1, _⟩
            · rw [hij, hj1] at hp; exact absurd hp (ne_of_gt hi0.1)
            · rw [hij, hj1, hpinv] at hp; exact absurd hp (ne_of_lt hi0.1)
          · exact absurd ⟨u, h1.symm⟩ (eRest i).2
          · exact absurd ⟨u, h2.symm⟩ (eRest (cfg.perm i)).2
          · exact absurd ⟨u, h1.symm⟩ (eRest i).2
          · have hij := eRest.injective (Subtype.ext h1)
            have hu_eq := f.2 h2
            rcases hj_spec with ⟨hj1, hnbr⟩ | ⟨hj1, _⟩
            · have hi_eq : i = i0 := hij.trans hj1
              rw [hi_eq, ← hnbr, hu_eq] at hu'
              exact (Finset.mem_filter.mp hu').2
            · exfalso
              have h1' : i = cfg.perm i0 := hij.trans hj1
              have h2' : cfg.perm i = i0 := by rw [h1', hpinv]
              exact lt_asymm hilt (calc cfg.perm i = i0 := h2'
                _ < cfg.perm i0 := hi0.1
                _ = i := h1'.symm)
          · exact absurd ⟨u, h1.symm⟩ (eRest i).2
          · have hij := eRest.injective (Subtype.ext h1)
            have hu_eq := f.2 h2
            rcases hj_spec with ⟨hj1, _⟩ | ⟨hj1, hnbr⟩
            · exfalso
              have h1' : cfg.perm i = i0 := hij.trans hj1
              have h2' : i = cfg.perm i0 := by rw [← h1', hpinv]
              exact lt_asymm hilt (calc cfg.perm i = i0 := h1'
                _ < cfg.perm i0 := hi0.1
                _ = i := h2'.symm)
            · have hi_eq : i = i0 := cfg.perm.injective (hij.trans hj1)
              rw [hi_eq, ← hnbr, hu_eq] at hu'
              exact (Finset.mem_filter.mp hu').2
          · exact absurd ⟨u, h1.symm⟩ (eRest (cfg.perm i)).2
        · intro hadj
          have hmem : u ∈ nbrInU H U v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
          rcases hj_spec with ⟨hj1, hnbr⟩ | ⟨hj1, hnbr⟩
          · exact Or.inr (Or.inr ⟨i0, hi0.1, Or.inr (Or.inr (Or.inl ⟨u, hnbr ▸ hmem,
              Or.inl ⟨by rw [← hj1], rfl⟩⟩))⟩)
          · exact Or.inr (Or.inr ⟨i0, hi0.1, Or.inr (Or.inr (Or.inr ⟨u, hnbr ▸ hmem,
              Or.inl ⟨by rw [← hj1], rfl⟩⟩))⟩)
    have hφ_adj : ∀ v₁ v₂ : V, (toSub cfg).Adj (φVal v₁) (φVal v₂) ↔ H.Adj v₁ v₂ := by
      intro v₁ v₂
      by_cases h1U : v₁ ∈ U <;> by_cases h2U : v₂ ∈ U
      · rw [hφ_U ⟨v₁, h1U⟩, hφ_U ⟨v₂, h2U⟩]
        constructor
        · rintro (⟨u₁, u₂, hu₁, hu₂, h⟩ | ⟨i, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
            ⟨i, _, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩⟩)
          · have h1 := f.2 hu₁; have h2 := f.2 hu₂
            rw [h1, h2] at h; exact h
          · exact absurd ⟨⟨v₁, h1U⟩, h1.symm⟩ (eRest i).2
          · exact absurd ⟨⟨v₂, h2U⟩, h1.symm⟩ (eRest i).2
          · exact absurd ⟨⟨v₁, h1U⟩, h1.symm⟩ (eRest i).2
          · exact absurd ⟨⟨v₂, h2U⟩, h1.symm⟩ (eRest i).2
          · exact absurd ⟨⟨v₁, h1U⟩, h1.symm⟩ (eRest i).2
          · exact absurd ⟨⟨v₂, h2U⟩, h1.symm⟩ (eRest i).2
          · exact absurd ⟨⟨v₁, h1U⟩, h1.symm⟩ (eRest (cfg.perm i)).2
          · exact absurd ⟨⟨v₂, h2U⟩, h1.symm⟩ (eRest (cfg.perm i)).2
        · intro h; exact Or.inl ⟨⟨v₁, h1U⟩, ⟨v₂, h2U⟩, rfl, rfl, h⟩
      · rw [hφ_U ⟨v₁, h1U⟩]
        exact ⟨fun h => ((hφ_adj_U v₂ h2U ⟨v₁, h1U⟩).mp ((toSub cfg).adj_symm h)).symm,
          fun h => (toSub cfg).adj_symm ((hφ_adj_U v₂ h2U ⟨v₁, h1U⟩).mpr h.symm)⟩
      · rw [hφ_U ⟨v₂, h2U⟩]
        exact hφ_adj_U v₁ h1U ⟨v₂, h2U⟩
      · constructor
        · intro hadj
          have hpair_case : ∀ (a b : V) (haU : a ∉ U) (hbU : b ∉ U) (i : Fin m)
              (hilt : i < cfg.perm i),
              (eRest i).1 = φVal a → (eRest (cfg.perm i)).1 = φVal b → H.Adj a b := by
            intro a b haU hbU i hilt h1 h2
            have hne_i : cfg.perm i ≠ i := ne_of_gt hilt
            have hab_ne : a ≠ b := fun he => by
              subst he
              exact hne_i (eRest.injective (Subtype.ext (h1.trans h2.symm))).symm
            have ha_niso : ¬(∀ w : V, w ∉ U → ¬H.Adj a w) := by
              intro hia
              rw [hφ_iso_val a haU hia] at h1
              have hij := eRest.injective (Subtype.ext h1)
              have hfix := (Finset.mem_filter.mp (isoBij (nbrInU H U a)
                ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haU, hia, rfl⟩⟩).2).2.1
              exact hne_i (hij ▸ hfix)
            have hb_niso : ¬(∀ w : V, w ∉ U → ¬H.Adj b w) := by
              intro hib
              rw [hφ_iso_val b hbU hib] at h2
              have hij := eRest.injective (Subtype.ext h2)
              have hfix := (Finset.mem_filter.mp (isoBij (nbrInU H U b)
                ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbU, hib, rfl⟩⟩).2).2.1
              rw [← hij, hpinv] at hfix
              exact hne_i hfix.symm
            rcases hmate_ex a ha_niso with ⟨wa, hwaU, haw⟩
            rcases hmate_ex b hb_niso with ⟨wb, hwbU, hbw⟩
            let ea : Sym2 V := s(a, wa); let eb : Sym2 V := s(b, wb)
            let pa := Sym2.map (nbrInU H U) ea; let pb := Sym2.map (nbrInU H U) eb
            have hea : ea ∈ edgeH pa := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, haw, rfl⟩
              intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
              · exact haU
              · exact hwaU
            have heb : eb ∈ edgeH pb := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hbw, rfl⟩
              intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
              · exact hbU
              · exact hwbU
            rw [hφ_match_val a wa haU hwaU haw hea] at h1
            rw [hφ_match_val b wb hbU hwbU hbw heb] at h2
            have hj1 := eRest.injective (Subtype.ext h1)
            have hj2 := eRest.injective (Subtype.ext h2)
            have hi1 := Finset.mem_filter.mp (edgeBij pa ⟨ea, hea⟩).2
            have hi2 := Finset.mem_filter.mp (edgeBij pb ⟨eb, heb⟩).2
            have heq_i1 : (edgeBij pa ⟨ea, hea⟩).1 = i := by
              rcases hpairG pa ⟨ea, hea⟩ ⟨a, Sym2.mem_mk_left a wa⟩ with ⟨ha, _⟩ | ⟨ha, _⟩
              · exact (hj1.trans ha).symm
              · exfalso
                have h' : i = cfg.perm (edgeBij pa ⟨ea, hea⟩).1 := hj1.trans ha
                have h'' : cfg.perm i = (edgeBij pa ⟨ea, hea⟩).1 := by rw [h', hpinv]
                exact lt_asymm hilt (calc cfg.perm i = (edgeBij pa ⟨ea, hea⟩).1 := h''
                  _ < cfg.perm (edgeBij pa ⟨ea, hea⟩).1 := hi1.2.1
                  _ = i := h'.symm)
            have heq_i2 : (edgeBij pb ⟨eb, heb⟩).1 = i := by
              rcases hpairG pb ⟨eb, heb⟩ ⟨b, Sym2.mem_mk_left b wb⟩ with ⟨hb, _⟩ | ⟨hb, _⟩
              · exfalso
                have h' : cfg.perm i = (edgeBij pb ⟨eb, heb⟩).1 := hj2.trans hb
                have h'' : i = cfg.perm (edgeBij pb ⟨eb, heb⟩).1 := by rw [← h', hpinv]
                exact lt_asymm hilt (calc cfg.perm i = (edgeBij pb ⟨eb, heb⟩).1 := h'
                  _ < cfg.perm (edgeBij pb ⟨eb, heb⟩).1 := hi2.2.1
                  _ = i := h''.symm)
              · exact (cfg.perm.injective (hj2.trans hb)).symm
            have hp_eq : pa = pb := by rw [← hi1.2.2, heq_i1, ← heq_i2, hi2.2.2]
            have he_eq : ea = eb := by
              have hsub : (⟨ea, hea⟩ : edgeH pa) = ⟨eb, hp_eq ▸ heb⟩ := by
                apply (edgeBij pa).injective
                apply Subtype.ext
                rw [heq_i1, ← heq_i2]
                exact hedge_congr hp_eq.symm rfl
              exact congrArg Subtype.val hsub
            have hb_mem : b ∈ ea := by rw [he_eq]; exact Sym2.mem_mk_left b wb
            rw [Sym2.mem_iff] at hb_mem
            rcases hb_mem with rfl | rfl
            · exact absurd rfl hab_ne
            · exact haw
          rcases hadj with ⟨u₁, _, hu₁, _, _⟩ | ⟨_, u, _, _, _, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ |
            ⟨i, hilt, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨u, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ |
              ⟨u, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩⟩
          · exact absurd ⟨u₁, hu₁⟩ (hφ_not_range v₁ h1U)
          · exact absurd ⟨u, h2⟩ (hφ_not_range v₂ h2U)
          · exact absurd ⟨u, h2⟩ (hφ_not_range v₁ h1U)
          · exact hpair_case v₁ v₂ h1U h2U i hilt h1 h2
          · exact (hpair_case v₂ v₁ h2U h1U i hilt h1 h2).symm
          · exact absurd ⟨u, h2⟩ (hφ_not_range v₂ h2U)
          · exact absurd ⟨u, h2⟩ (hφ_not_range v₁ h1U)
          · exact absurd ⟨u, h2⟩ (hφ_not_range v₂ h2U)
          · exact absurd ⟨u, h2⟩ (hφ_not_range v₁ h1U)
        · intro h12
          let e : Sym2 V := s(v₁, v₂)
          let p := Sym2.map (nbrInU H U) e
          have he_mem : e ∈ edgeH p := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h12, rfl⟩
            intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
            · exact h1U
            · exact h2U
          set i0 := (edgeBij p ⟨e, he_mem⟩).1
          have hi0 := Finset.mem_filter.mp (edgeBij p ⟨e, he_mem⟩).2
          have hφ1 : φVal v₁ =
              (eRest (pairG p ⟨e, he_mem⟩ ⟨v₁, Sym2.mem_mk_left v₁ v₂⟩).1).1 :=
            hφ_match_val v₁ v₂ h1U h2U h12 he_mem
          have hφ2 : φVal v₂ =
              (eRest (pairG p ⟨e, he_mem⟩ ⟨v₂, Sym2.mem_mk_right v₁ v₂⟩).1).1 := by
            have hsym : s(v₂, v₁) = e := Sym2.eq_swap
            have he_mem' : s(v₂, v₁) ∈ edgeH (Sym2.map (nbrInU H U) s(v₂, v₁)) := by
              simpa [hsym] using he_mem
            rw [hφ_match_val v₂ v₁ h2U h1U h12.symm he_mem']
            congr 2
            exact hpairG_congr (by rw [hsym]) hsym rfl
          have hne_g : (pairG p ⟨e, he_mem⟩ ⟨v₁, Sym2.mem_mk_left v₁ v₂⟩).1 ≠
              (pairG p ⟨e, he_mem⟩ ⟨v₂, Sym2.mem_mk_right v₁ v₂⟩).1 := fun h =>
            H.ne_of_adj h12 (congrArg Subtype.val ((pairG p ⟨e, he_mem⟩).injective (Subtype.ext h)))
          rw [hφ1, hφ2]
          rcases hpairG p ⟨e, he_mem⟩ ⟨v₁, Sym2.mem_mk_left v₁ v₂⟩ with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
          rcases hpairG p ⟨e, he_mem⟩ ⟨v₂, Sym2.mem_mk_right v₁ v₂⟩ with ⟨hb, _⟩ | ⟨hb, _⟩
          · exact absurd (ha.trans hb.symm) hne_g
          · rw [ha, hb]; exact Or.inr (Or.inr ⟨i0, hi0.2.1, Or.inl ⟨rfl, rfl⟩⟩)
          · rw [ha, hb]; exact Or.inr (Or.inr ⟨i0, hi0.2.1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
          · exact absurd (ha.trans hb.symm) hne_g
    refine ⟨{
      toEquiv := Equiv.ofBijective (fun v : V => ⟨φVal v, hφ_mem v⟩)
        ⟨fun a b h => hφ_inj (congrArg Subtype.val h), hφ_surj⟩
      map_rel_iff' := fun {a b} => hφ_adj a b
    }, fun u => hφ_U u⟩
  exact htoSub_mem cfg

private theorem extConfigToSub_inj {V W : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) (G : SimpleGraph W)
    (f : CoreEmb H U G) {m : ℕ} (eRest : Fin m ≃ {w : W // w ∉ Set.range f.1}) :
    Function.Injective (@extConfigToSub V W _ _ H _ U G f m eRest) := by
  classical
  let toSub := @extConfigToSub V W _ _ H _ U G f m eRest
  change Function.Injective toSub
  have htoSub_inj : Function.Injective toSub := by
    intro c₁ c₂ hEq
    have hpinv₁ : ∀ i, c₁.perm (c₁.perm i) = i := fun i => by
      simpa [Equiv.Perm.mul_apply] using Equiv.Perm.congr_fun c₁.perm_inv i
    have hpinv₂ : ∀ i, c₂.perm (c₂.perm i) = i := fun i => by
      simpa [Equiv.Perm.mul_apply] using Equiv.Perm.congr_fun c₂.perm_inv i
    have hrest_adj : ∀ (c : ExtConfig H U G f eRest) (i j : Fin m),
        (toSub c).Adj (eRest i).1 (eRest j).1 ↔ i ≠ j ∧ c.perm i = j := by
      intro c i j
      constructor
      · rintro (⟨u₁, _, hu₁, _, _⟩ | ⟨_, u, _, _, _, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ |
          ⟨k, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨u, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ |
            ⟨u, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩⟩)
        · exact absurd ⟨u₁, hu₁⟩ (eRest i).2
        · exact absurd ⟨u, h2⟩ (eRest j).2
        · exact absurd ⟨u, h2⟩ (eRest i).2
        · have hi := eRest.injective (Subtype.ext h1)
          have hj := eRest.injective (Subtype.ext h2)
          subst hi; subst hj; exact ⟨ne_of_lt hk, rfl⟩
        · have hj := eRest.injective (Subtype.ext h1)
          have hi := eRest.injective (Subtype.ext h2)
          have hp : c.perm (c.perm k) = k := by
            simpa [Equiv.Perm.mul_apply] using Equiv.Perm.congr_fun c.perm_inv k
          subst hj; subst hi; exact ⟨ne_of_gt hk, hp⟩
        · exact absurd ⟨u, h2⟩ (eRest j).2
        · exact absurd ⟨u, h2⟩ (eRest i).2
        · exact absurd ⟨u, h2⟩ (eRest j).2
        · exact absurd ⟨u, h2⟩ (eRest i).2
      · rintro ⟨hne, rfl⟩
        have hp : c.perm (c.perm i) = i := by
          simpa [Equiv.Perm.mul_apply] using Equiv.Perm.congr_fun c.perm_inv i
        rcases lt_trichotomy i (c.perm i) with hlt | heq | hgt
        · exact Or.inr (Or.inr ⟨i, hlt, Or.inl ⟨rfl, rfl⟩⟩)
        · exact absurd heq hne
        · exact Or.inr (Or.inr ⟨c.perm i, by rwa [hp], Or.inr (Or.inl ⟨rfl, by rw [hp]⟩)⟩)
    have hperm : c₁.perm = c₂.perm := by
      refine Equiv.ext fun i => ?_
      by_cases h1 : c₁.perm i = i
      · by_cases h2 : c₂.perm i = i
        · rw [h1, h2]
        · exfalso
          have hadj2 : (toSub c₂).Adj (eRest i).1 (eRest (c₂.perm i)).1 :=
            (hrest_adj c₂ i (c₂.perm i)).mpr ⟨Ne.symm h2, rfl⟩
          rw [← hEq, hrest_adj] at hadj2
          exact hadj2.1 (h1.symm.trans hadj2.2)
      · have hadj1 : (toSub c₁).Adj (eRest i).1 (eRest (c₁.perm i)).1 :=
          (hrest_adj c₁ i (c₁.perm i)).mpr ⟨Ne.symm h1, rfl⟩
        rw [hEq, hrest_adj] at hadj1
        exact hadj1.2.symm
    have hlabV : c₁.labV = c₂.labV := by
      funext i
      by_cases hfix : c₁.perm i = i
      · have hfix2 : c₂.perm i = i := hperm ▸ hfix
        have hmem_iff : (c₁.labV i ≠ none) ↔ (c₂.labV i ≠ none) := by
          have hv : (eRest i).1 ∈ (toSub c₁).verts ↔ (eRest i).1 ∈ (toSub c₂).verts := by
            rw [hEq]
          have h1 : (eRest i).1 ∈ (toSub c₁).verts ↔ c₁.labV i ≠ none := by
            constructor
            · rintro (hr | ⟨j, hj, ⟨_, hne⟩ | hne⟩)
              · exact absurd hr (eRest i).2
              · have := eRest.injective (Subtype.ext hj); subst this; exact hne
              · have := eRest.injective (Subtype.ext hj); subst this; exact absurd hfix hne
            · intro hne; exact Or.inr ⟨i, rfl, Or.inl ⟨hfix, hne⟩⟩
          have h2 : (eRest i).1 ∈ (toSub c₂).verts ↔ c₂.labV i ≠ none := by
            constructor
            · rintro (hr | ⟨j, hj, ⟨_, hne⟩ | hne⟩)
              · exact absurd hr (eRest i).2
              · have := eRest.injective (Subtype.ext hj); subst this; exact hne
              · have := eRest.injective (Subtype.ext hj); subst this; exact absurd hfix2 hne
            · intro hne; exact Or.inr ⟨i, rfl, Or.inl ⟨hfix2, hne⟩⟩
          exact h1.symm.trans (hv.trans h2)
        cases h1 : c₁.labV i with
        | none =>
          cases h2 : c₂.labV i with
          | none => rfl
          | some A₂ => exact absurd (by simp [h2]) (hmem_iff.not.mp (by simp [h1]))
        | some A₁ =>
          cases h2 : c₂.labV i with
          | none => exact absurd (by simp [h1]) (hmem_iff.not.mpr (by simp [h2]))
          | some A₂ =>
            congr 1; ext u
            have hadj : (toSub c₁).Adj (eRest i).1 (f.1 u) ↔
                (toSub c₂).Adj (eRest i).1 (f.1 u) := by rw [hEq]
            have ha1 : (toSub c₁).Adj (eRest i).1 (f.1 u) ↔ u ∈ A₁ := by
              constructor
              · rintro (⟨u₁, _, hu₁, _, _⟩ | ⟨j, u', A, _, hl, hu', ⟨hj, hu⟩ | ⟨h1', _⟩⟩ |
                  ⟨k, hk, ⟨_, h2'⟩ | ⟨h1', _⟩ | ⟨_, _, ⟨hj, _⟩ | ⟨h1', _⟩⟩ |
                    ⟨_, _, ⟨hj, _⟩ | ⟨h1', _⟩⟩⟩)
                · exact absurd ⟨u₁, hu₁⟩ (eRest i).2
                · have := eRest.injective (Subtype.ext hj); subst this
                  rw [h1] at hl; rw [← Option.some.inj hl, f.2 hu] at hu'; exact hu'
                · exact absurd ⟨u, h1'.symm⟩ (eRest j).2
                · exact absurd ⟨u, h2'.symm⟩ (eRest (c₁.perm k)).2
                · exact absurd ⟨u, h1'.symm⟩ (eRest k).2
                · have := eRest.injective (Subtype.ext hj); subst this
                  exact absurd hfix (ne_of_gt hk)
                · exact absurd ⟨u, h1'.symm⟩ (eRest k).2
                · have := eRest.injective (Subtype.ext hj); subst this
                  exact absurd hfix (by rw [hpinv₁]; exact ne_of_lt hk)
                · exact absurd ⟨u, h1'.symm⟩ (eRest (c₁.perm k)).2
              · intro hu; exact Or.inr (Or.inl ⟨i, u, A₁, hfix, h1, hu, Or.inl ⟨rfl, rfl⟩⟩)
            have ha2 : (toSub c₂).Adj (eRest i).1 (f.1 u) ↔ u ∈ A₂ := by
              constructor
              · rintro (⟨u₁, _, hu₁, _, _⟩ | ⟨j, u', A, _, hl, hu', ⟨hj, hu⟩ | ⟨h1', _⟩⟩ |
                  ⟨k, hk, ⟨_, h2'⟩ | ⟨h1', _⟩ | ⟨_, _, ⟨hj, _⟩ | ⟨h1', _⟩⟩ |
                    ⟨_, _, ⟨hj, _⟩ | ⟨h1', _⟩⟩⟩)
                · exact absurd ⟨u₁, hu₁⟩ (eRest i).2
                · have := eRest.injective (Subtype.ext hj); subst this
                  rw [h2] at hl; rw [← Option.some.inj hl, f.2 hu] at hu'; exact hu'
                · exact absurd ⟨u, h1'.symm⟩ (eRest j).2
                · exact absurd ⟨u, h2'.symm⟩ (eRest (c₂.perm k)).2
                · exact absurd ⟨u, h1'.symm⟩ (eRest k).2
                · have := eRest.injective (Subtype.ext hj); subst this
                  exact absurd hfix2 (ne_of_gt hk)
                · exact absurd ⟨u, h1'.symm⟩ (eRest k).2
                · have := eRest.injective (Subtype.ext hj); subst this
                  exact absurd hfix2 (by rw [hpinv₂]; exact ne_of_lt hk)
                · exact absurd ⟨u, h1'.symm⟩ (eRest (c₂.perm k)).2
              · intro hu; exact Or.inr (Or.inl ⟨i, u, A₂, hfix2, h2, hu, Or.inl ⟨rfl, rfl⟩⟩)
            exact ha1.symm.trans (hadj.trans ha2)
      · rw [c₁.labV_fixed i hfix, c₂.labV_fixed i (hperm ▸ hfix)]
    have hlabE : c₁.labE = c₂.labE := by
      funext i
      by_cases hlt : i < c₁.perm i
      · have hlt2 : i < c₂.perm i := hperm ▸ hlt
        have hside : ∀ (c : ExtConfig H U G f eRest) (hlt' : i < c.perm i) (u : U),
            ((toSub c).Adj (eRest i).1 (f.1 u) ↔ u ∈ (c.labE i).1) ∧
            ((toSub c).Adj (eRest (c.perm i)).1 (f.1 u) ↔ u ∈ (c.labE i).2) := by
          intro c hlt' u
          have hpc : ∀ j, c.perm (c.perm j) = j := fun j => by
            simpa [Equiv.Perm.mul_apply] using Equiv.Perm.congr_fun c.perm_inv j
          refine ⟨⟨?_, fun hu => Or.inr (Or.inr ⟨i, hlt',
              Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inl ⟨rfl, rfl⟩⟩))⟩)⟩,
            ⟨?_, fun hu => Or.inr (Or.inr ⟨i, hlt',
              Or.inr (Or.inr (Or.inr ⟨u, hu, Or.inl ⟨rfl, rfl⟩⟩))⟩)⟩⟩
          · rintro (⟨u₁, _, hu₁, _, _⟩ | ⟨j, _, _, hp, _, _, ⟨hj, _⟩ | ⟨h1', _⟩⟩ |
              ⟨k, hk, ⟨_, h2'⟩ | ⟨h1', _⟩ | ⟨u', hu', ⟨hj, hu⟩ | ⟨h1', _⟩⟩ |
                ⟨u', hu', ⟨hj, _⟩ | ⟨h1', _⟩⟩⟩)
            · exact absurd ⟨u₁, hu₁⟩ (eRest i).2
            · have := eRest.injective (Subtype.ext hj); subst this
              exact absurd hp (ne_of_gt hlt')
            · exact absurd ⟨u, h1'.symm⟩ (eRest j).2
            · exact absurd ⟨u, h2'.symm⟩ (eRest (c.perm k)).2
            · exact absurd ⟨u, h1'.symm⟩ (eRest k).2
            · have := eRest.injective (Subtype.ext hj); subst this
              rw [f.2 hu] at hu'; exact hu'
            · exact absurd ⟨u, h1'.symm⟩ (eRest k).2
            · have hki := eRest.injective (Subtype.ext hj)
              have hk' : c.perm i = k := by rw [← hki, hpc]
              exact False.elim (lt_asymm hlt' (calc c.perm i = k := hk'
                _ < c.perm k := hk
                _ = i := hki))
            · exact absurd ⟨u, h1'.symm⟩ (eRest (c.perm k)).2
          · rintro (⟨u₁, _, hu₁, _, _⟩ | ⟨j, _, _, hp, _, _, ⟨hj, _⟩ | ⟨h1', _⟩⟩ |
              ⟨k, hk, ⟨_, h2'⟩ | ⟨h1', _⟩ | ⟨u', _, ⟨hj, _⟩ | ⟨h1', _⟩⟩ |
                ⟨u', hu', ⟨hj, hu⟩ | ⟨h1', _⟩⟩⟩)
            · exact absurd ⟨u₁, hu₁⟩ (eRest (c.perm i)).2
            · have := eRest.injective (Subtype.ext hj); subst this
              rw [hpc] at hp; exact absurd hp (ne_of_lt hlt')
            · exact absurd ⟨u, h1'.symm⟩ (eRest j).2
            · exact absurd ⟨u, h2'.symm⟩ (eRest (c.perm k)).2
            · exact absurd ⟨u, h1'.symm⟩ (eRest k).2
            · have hki := eRest.injective (Subtype.ext hj)
              have hk' : c.perm k = i := by rw [hki, hpc]
              exact False.elim (lt_asymm hlt' (calc c.perm i = k := hki.symm
                _ < c.perm k := hk
                _ = i := hk'))
            · exact absurd ⟨u, h1'.symm⟩ (eRest k).2
            · have := c.perm.injective (eRest.injective (Subtype.ext hj)); subst this
              rw [f.2 hu] at hu'; exact hu'
            · exact absurd ⟨u, h1'.symm⟩ (eRest (c.perm k)).2
        refine Prod.ext ?_ ?_
        · ext u
          exact (hside c₁ hlt u).1.symm.trans ((by rw [hEq] : (toSub c₁).Adj _ _ ↔ _).trans
            (hside c₂ hlt2 u).1)
        · ext u
          have h2eq : (toSub c₁).Adj (eRest (c₁.perm i)).1 (f.1 u) ↔
              (toSub c₂).Adj (eRest (c₂.perm i)).1 (f.1 u) := by rw [hEq, hperm]
          exact (hside c₁ hlt u).2.symm.trans (h2eq.trans (hside c₂ hlt2 u).2)
      · rw [c₁.labE_default i hlt, c₂.labE_default i (hperm ▸ hlt)]
    cases c₁; cases c₂
    simp only at hperm hlabV hlabE
    subst hperm; subst hlabV; subst hlabE; rfl
  exact htoSub_inj

private theorem extConfigToSub_surj {V W : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) (hU : IsSplittingSet H (U : Set V))
    (G : SimpleGraph W)
    (f : CoreEmb H U G) {m : ℕ} (eRest : Fin m ≃ {w : W // w ∉ Set.range f.1}) :
    ∀ S ∈ ExtSub H U f, ∃ cfg : ExtConfig H U G f eRest, extConfigToSub cfg = S := by
  classical
  let toSub := @extConfigToSub V W _ _ H _ U G f m eRest
  change ∀ S ∈ ExtSub H U f, ∃ cfg : ExtConfig H U G f eRest, toSub cfg = S
  have htoSub_surj : ∀ S ∈ ExtSub H U f, ∃ cfg : ExtConfig H U G f eRest, toSub cfg = S := by
    rintro S ⟨φ, hφ⟩
    have hrest_mem : ∀ v : V, v ∉ U → (φ v).1 ∉ Set.range f.1 := by
      rintro v hv ⟨u, hu⟩
      have : φ u.1 = φ v := Subtype.ext ((hφ u).trans hu)
      exact hv (φ.injective this ▸ u.2)
    let toIdx : (v : V) → v ∉ U → Fin m := fun v hv => eRest.symm ⟨(φ v).1, hrest_mem v hv⟩
    have htoIdx_val : ∀ (v : V) (hv : v ∉ U), (eRest (toIdx v hv)).1 = (φ v).1 := fun v hv =>
      congrArg Subtype.val (eRest.apply_symm_apply _)
    let permFun : Fin m → Fin m := fun i =>
      if hS : (eRest i).1 ∈ S.verts then
        let v := φ.symm ⟨(eRest i).1, hS⟩
        if hmate : ∃ w : V, w ∉ U ∧ H.Adj v w then
          toIdx hmate.choose hmate.choose_spec.1
        else i
      else i
    have hv_nU : ∀ (i : Fin m) (hS : (eRest i).1 ∈ S.verts), φ.symm ⟨(eRest i).1, hS⟩ ∉ U := by
      intro i hS hm
      have h1 : (φ (φ.symm ⟨(eRest i).1, hS⟩)).1 = f.1 ⟨_, hm⟩ := hφ ⟨_, hm⟩
      simp only [RelIso.apply_symm_apply] at h1
      exact (eRest i).2 ⟨⟨_, hm⟩, h1.symm⟩
    have hperm_inv : ∀ i : Fin m, permFun (permFun i) = i := by
      intro i
      by_cases hS : (eRest i).1 ∈ S.verts
      · set v := φ.symm ⟨(eRest i).1, hS⟩
        have hv : v ∉ U := hv_nU i hS
        by_cases hm : ∃ w : V, w ∉ U ∧ H.Adj v w
        · set w := hm.choose
          have hw : w ∉ U ∧ H.Adj v w := hm.choose_spec
          have hm' : ∃ w : V, w ∉ U ∧ H.Adj (φ.symm ⟨(eRest i).1, hS⟩) w := hm
          have hp1 : permFun i = toIdx w hw.1 := by
            simp only [permFun, hS, ↓reduceDIte, eq_true hm']; rfl
          rw [hp1]
          have hSw : (eRest (toIdx w hw.1)).1 ∈ S.verts := by
            rw [htoIdx_val w hw.1]; exact (φ w).2
          have hvw_back : φ.symm ⟨(eRest (toIdx w hw.1)).1, hSw⟩ = w := by
            apply φ.injective; apply Subtype.ext
            rw [RelIso.apply_symm_apply, htoIdx_val w hw.1]
          have hmw' : ∃ x : V, x ∉ U ∧ H.Adj (φ.symm ⟨(eRest (toIdx w hw.1)).1, hSw⟩) x :=
            ⟨v, hv, by rw [hvw_back]; exact hw.2.symm⟩
          have hp2 : permFun (toIdx w hw.1) = toIdx hmw'.choose hmw'.choose_spec.1 := by
            simp only [permFun, hSw, ↓reduceDIte, eq_true hmw']
          rw [hp2]
          apply eRest.injective; apply Subtype.ext
          rw [htoIdx_val hmw'.choose hmw'.choose_spec.1]
          have hch' : hmw'.choose = v := by
            have h1 : H.Adj w hmw'.choose := by
              have h := hmw'.choose_spec.2
              convert h using 1
              exact hvw_back.symm
            exact congrArg Subtype.val (hU ⟨w, hw.1⟩ ⟨_, hmw'.choose_spec.1⟩ ⟨v, hv⟩ h1 hw.2.symm)
          rw [hch']
          simp [v]
        · have hnm' : ¬∃ w : V, w ∉ U ∧ H.Adj (φ.symm ⟨(eRest i).1, hS⟩) w := hm
          simp only [permFun, hS, ↓reduceDIte, eq_false hnm']
      · simp [permFun, hS]
    let permE : Equiv.Perm (Fin m) :=
      { toFun := permFun, invFun := permFun, left_inv := hperm_inv, right_inv := hperm_inv }
    have hpermE_apply : ∀ i : Fin m, permE i = permFun i := fun _ => rfl
    have hperm_sq : permE * permE = 1 := Equiv.ext fun i => hperm_inv i
    let labV : Fin m → Option (Finset U) := fun i =>
      if hS : (eRest i).1 ∈ S.verts then
        if permE i = i then some (nbrInU H U (φ.symm ⟨(eRest i).1, hS⟩)) else none
      else none
    let labE : Fin m → Finset U × Finset U := fun i =>
      if hlt : i < permE i then
        if hS : (eRest i).1 ∈ S.verts then
          if hS' : (eRest (permE i)).1 ∈ S.verts then
            (nbrInU H U (φ.symm ⟨(eRest i).1, hS⟩),
             nbrInU H U (φ.symm ⟨(eRest (permE i)).1, hS'⟩))
          else (∅, ∅)
        else (∅, ∅)
      else (∅, ∅)
    have hmove_in : ∀ i : Fin m, permE i ≠ i →
        ∃ (hS : (eRest i).1 ∈ S.verts) (hS' : (eRest (permE i)).1 ∈ S.verts),
          H.Adj (φ.symm ⟨(eRest i).1, hS⟩) (φ.symm ⟨(eRest (permE i)).1, hS'⟩) := by
      intro i hne
      have hS : (eRest i).1 ∈ S.verts := by
        by_contra hn; exact hne (by rw [hpermE_apply]; simp [permFun, hn])
      set v := φ.symm ⟨(eRest i).1, hS⟩
      have hm : ∃ w : V, w ∉ U ∧ H.Adj v w := by
        by_contra hn; exact hne (by rw [hpermE_apply]; simp [permFun, hS, v, hn])
      set w := hm.choose
      have hw := hm.choose_spec
      have hm' : ∃ w : V, w ∉ U ∧ H.Adj (φ.symm ⟨(eRest i).1, hS⟩) w := hm
      have hpi : permE i = toIdx w hw.1 := by
        rw [hpermE_apply]; simp only [permFun, hS, ↓reduceDIte, eq_true hm']; rfl
      have hS' : (eRest (permE i)).1 ∈ S.verts := by
        rw [hpi, htoIdx_val w hw.1]; exact (φ w).2
      have hback : φ.symm ⟨(eRest (permE i)).1, hS'⟩ = w := by
        apply φ.injective; apply Subtype.ext
        rw [RelIso.apply_symm_apply]
        calc (eRest (permE i)).1 = (eRest (toIdx w hw.1)).1 := by rw [hpi]
          _ = (φ w).1 := htoIdx_val w hw.1
      exact ⟨hS, hS', by rw [hback]; exact hw.2⟩
    have hadj_U_S : ∀ (i : Fin m) (hS : (eRest i).1 ∈ S.verts) (u : U),
        u ∈ nbrInU H U (φ.symm ⟨(eRest i).1, hS⟩) ↔ S.Adj (eRest i).1 (f.1 u) := by
      intro i hS u
      simp only [nbrInU_def, Finset.mem_filter, Finset.mem_univ, true_and]
      have h := φ.map_rel_iff (a := φ.symm ⟨(eRest i).1, hS⟩) (b := u.1)
      simp only [RelIso.apply_symm_apply, SimpleGraph.Subgraph.coe_adj, hφ u] at h
      exact h.symm
    have hcfg_ex : ∃ cfg : ExtConfig H U G f eRest,
        cfg.perm = permE ∧ cfg.labV = labV ∧ cfg.labE = labE :=
      ⟨{ perm := permE
         perm_inv := hperm_sq
         perm_adj := fun i hi => by
           obtain ⟨hS, hS', hadj⟩ := hmove_in i (ne_of_gt hi)
           have := φ.map_rel_iff.mpr hadj
           simp only [RelIso.apply_symm_apply, SimpleGraph.Subgraph.coe_adj] at this
           exact S.adj_sub this
         labV := labV
         labV_fixed := fun i hne => by simp [labV, hne]
         labV_valid := fun i A hA u hu => by
           by_cases hS : (eRest i).1 ∈ S.verts
           · simp only [labV, hS, ↓reduceDIte] at hA
             split_ifs at hA with hp
             have hA' := Option.some.inj hA
             rw [← hA'] at hu
             exact S.adj_sub ((hadj_U_S i hS u).mp hu)
           · simp [labV, hS] at hA
         labE := labE
         labE_default := fun i h => by simp [labE, h]
         labE_valid := fun i hi => by
           obtain ⟨hS, hS', _⟩ := hmove_in i (ne_of_gt hi)
           simp only [labE, hi, ↓reduceDIte, hS, hS']
           exact ⟨fun u hu => S.adj_sub ((hadj_U_S i hS u).mp hu),
             fun u hu => S.adj_sub ((hadj_U_S (permE i) hS' u).mp hu)⟩
         countV := fun A => by
           simp only [isolatedTypeCount_def]
           refine Finset.card_bij (fun i hi => φ.symm ⟨(eRest i).1, by
             by_contra hn
             have h2 := (Finset.mem_filter.mp hi).2.2
             simp [labV, hn] at h2⟩) ?_ ?_ ?_
           · intro i hi
             simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
             have hS : (eRest i).1 ∈ S.verts := by
               by_contra hn; simp [labV, hn] at hi
             have hA : nbrInU H U (φ.symm ⟨(eRest i).1, hS⟩) = A := by
               have := hi.2; simp only [labV, hS, ↓reduceDIte, hi.1, ↓reduceIte] at this
               exact Option.some.inj this
             have hiso : ∀ w : V, w ∉ U → ¬H.Adj (φ.symm ⟨(eRest i).1, hS⟩) w := by
               intro w hw hadj
               have hm : ∃ w : V, w ∉ U ∧ H.Adj (φ.symm ⟨(eRest i).1, hS⟩) w := ⟨w, hw, hadj⟩
               have hp : permE i = toIdx hm.choose hm.choose_spec.1 := by
                 rw [hpermE_apply]; simp only [permFun, hS, ↓reduceDIte, eq_true hm]
               have hval := congrArg (fun j => (eRest j).1) (hi.1.symm.trans hp)
               rw [htoIdx_val hm.choose hm.choose_spec.1] at hval
               have heq : φ.symm ⟨(eRest i).1, hS⟩ = hm.choose := by
                 apply φ.injective; apply Subtype.ext
                 rw [RelIso.apply_symm_apply]; exact hval
               exact H.ne_of_adj hm.choose_spec.2 heq
             exact ⟨hv_nU i hS, hiso, hA⟩
           · intro i₁ _ i₂ _ h
             have h1 := congrArg (fun x => (φ x).1) h
             simp only [RelIso.apply_symm_apply] at h1
             exact eRest.injective (Subtype.ext h1)
           · intro v hv
             simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
             have hSv : (eRest (toIdx v hv.1)).1 ∈ S.verts := by
               rw [htoIdx_val v hv.1]; exact (φ v).2
             have hback : φ.symm ⟨(eRest (toIdx v hv.1)).1, hSv⟩ = v := by
               apply φ.injective; apply Subtype.ext
               rw [RelIso.apply_symm_apply, htoIdx_val v hv.1]
             have hnm : ¬(∃ w : V, w ∉ U ∧ H.Adj v w) := fun ⟨w, hw, hadj⟩ => hv.2.1 w hw hadj
             have hfix : permE (toIdx v hv.1) = toIdx v hv.1 := by
               rw [hpermE_apply]; simp [permFun, hSv, hback, hnm]
             refine ⟨toIdx v hv.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix, ?_⟩, ?_⟩
             · simp [labV, hSv, hfix, hback, hv.2.2]
             · apply φ.injective; apply Subtype.ext
               rw [RelIso.apply_symm_apply, htoIdx_val v hv.1]
         countE := fun p => by
           simp only [matchingTypeCount_def]
           refine Finset.card_bij
             (fun i hi =>
               let hne := ne_of_gt (Finset.mem_filter.mp hi).2.1
               s(φ.symm ⟨(eRest i).1, (hmove_in i hne).choose⟩,
                 φ.symm ⟨(eRest (permE i)).1, (hmove_in i hne).choose_spec.choose⟩))
             ?_ ?_ ?_
           · intro i hi
             have hi' := Finset.mem_filter.mp hi
             have hne := ne_of_gt hi'.2.1
             obtain ⟨hS, hS', hadj⟩ := hmove_in i hne
             simp only [Finset.mem_filter, Finset.mem_univ, true_and]
             refine ⟨?_, hadj, ?_⟩
             · intro x hx; rw [Sym2.mem_iff] at hx
               rcases hx with rfl | rfl
               · exact hv_nU i hS
               · exact hv_nU (permE i) hS'
             · have hle := hi'.2.2
               simp only [labE, hi'.2.1, ↓reduceDIte, hS, hS'] at hle
               simpa [Sym2.map_mk] using hle
           · intro i₁ hi₁ i₂ hi₂ hEq
             have h1 := (Finset.mem_filter.mp hi₁).2.1
             have h2 := (Finset.mem_filter.mp hi₂).2.1
             rw [Sym2.eq_iff] at hEq
             rcases hEq with ⟨ha, _⟩ | ⟨ha, hb⟩
             · have := congrArg (fun x => (φ x).1) ha
               simp only [RelIso.apply_symm_apply] at this
               exact eRest.injective (Subtype.ext this)
             · exfalso
               have h1' := eRest.injective (Subtype.ext (by
                 simpa [RelIso.apply_symm_apply] using congrArg (fun x => (φ x).1) ha))
               have h2' := eRest.injective (Subtype.ext (by
                 simpa [RelIso.apply_symm_apply] using congrArg (fun x => (φ x).1) hb))
               exact lt_asymm h1 (calc permE i₁ = i₂ := h2'
                 _ < permE i₂ := h2
                 _ = i₁ := h1'.symm)
           · intro e he
             simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
             rcases sym2_exists_pair' e with ⟨a, b, rfl⟩
             have ha : a ∉ U := he.1 a (Sym2.mem_mk_left _ _)
             have hb : b ∉ U := he.1 b (Sym2.mem_mk_right _ _)
             have hab : H.Adj a b := he.2.1
             set ia := toIdx a ha; set ib := toIdx b hb
             have hia_val : (eRest ia).1 = (φ a).1 := htoIdx_val a ha
             have hib_val : (eRest ib).1 = (φ b).1 := htoIdx_val b hb
             have hne_ab : ia ≠ ib := fun h =>
               H.ne_of_adj hab (φ.injective (Subtype.ext (by
                 have hv := congrArg (fun j => (eRest j).1) h
                 rw [hia_val, hib_val] at hv
                 exact hv)))
             have hSa : (eRest ia).1 ∈ S.verts := by rw [hia_val]; exact (φ a).2
             have hSb : (eRest ib).1 ∈ S.verts := by rw [hib_val]; exact (φ b).2
             have hba : φ.symm ⟨(eRest ia).1, hSa⟩ = a := by
               apply φ.injective; apply Subtype.ext; rw [RelIso.apply_symm_apply, hia_val]
             have hbb : φ.symm ⟨(eRest ib).1, hSb⟩ = b := by
               apply φ.injective; apply Subtype.ext; rw [RelIso.apply_symm_apply, hib_val]
             have hpa : permE ia = ib := by
               have hm : ∃ w : V, w ∉ U ∧ H.Adj (φ.symm ⟨(eRest ia).1, hSa⟩) w :=
                 ⟨b, hb, by rw [hba]; exact hab⟩
               have hch : hm.choose = b := by
                 have h1 : H.Adj a hm.choose := by
                   have h := hm.choose_spec.2
                   convert h using 1
                   exact hba.symm
                 exact congrArg Subtype.val (hU ⟨a, ha⟩ ⟨_, hm.choose_spec.1⟩ ⟨b, hb⟩ h1 hab)
               have hpia : permE ia = toIdx hm.choose hm.choose_spec.1 := by
                 rw [hpermE_apply]; simp only [permFun, hSa, ↓reduceDIte, eq_true hm]
               rw [hpia]
               apply eRest.injective; apply Subtype.ext
               rw [htoIdx_val hm.choose hm.choose_spec.1, hib_val, hch]
             have hpb : permE ib = ia := by rw [← hpa]; exact hperm_inv ia
             rcases lt_or_gt_of_ne hne_ab with hlt | hgt
             · have hlt' : ia < permE ia := by rwa [hpa]
               refine ⟨ia, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', ?_⟩, ?_⟩
               · simp only [labE, hpa, hlt, ↓reduceDIte, hSa, hSb, hba, hbb]
                 simpa [Sym2.map_mk] using he.2.2
               · simp only [hpa, hba, hbb]
             · have hlt' : ib < permE ib := by rwa [hpb]
               refine ⟨ib, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', ?_⟩, ?_⟩
               · simp only [labE, hpb, hgt, ↓reduceDIte, hSa, hSb, hba, hbb]
                 rw [Sym2.eq_swap]; simpa [Sym2.map_mk] using he.2.2
               · simp only [hpb, hba, hbb, Sym2.eq_swap] }, rfl, rfl, rfl⟩
    obtain ⟨cfg, hcfg_p, hcfg_v, hcfg_e⟩ := hcfg_ex
    refine ⟨cfg, ?_⟩
    ext x y
    · constructor
      · rintro (⟨u, rfl⟩ | ⟨i, rfl, ⟨_, hne⟩ | hne⟩)
        · rw [← hφ u]; exact (φ u.1).2
        · by_contra hns; exact hne (by simp [hcfg_v, labV, hns])
        · exact (hmove_in i (hcfg_p ▸ hne)).choose
      · intro hx
        by_cases hr : x ∈ Set.range f.1
        · exact Or.inl hr
        · set i := eRest.symm ⟨x, hr⟩
          have hi_val : (eRest i).1 = x := congrArg Subtype.val (eRest.apply_symm_apply _)
          have hSi : (eRest i).1 ∈ S.verts := hi_val ▸ hx
          refine Or.inr ⟨i, hi_val, ?_⟩
          by_cases hp : permE i = i
          · exact Or.inl ⟨hcfg_p.symm ▸ hp, by simp [hcfg_v, labV, hSi, hp]⟩
          · exact Or.inr (hcfg_p.symm ▸ hp)
    · constructor
      · rintro (⟨u₁, u₂, hx, hy, h⟩ | ⟨i, u, A, hp, hl, hu, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ |
          ⟨i, hi, ⟨hx, hy⟩ | ⟨hy, hx⟩ |
            ⟨u, hu, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ | ⟨u, hu, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩⟩)
        · rw [← hx, ← hy]
          have := φ.map_rel_iff.mpr h
          simpa [SimpleGraph.Subgraph.coe_adj, hφ u₁, hφ u₂] using this
        · rw [← hx, ← hy]
          rw [hcfg_p] at hp; rw [hcfg_v] at hl
          have hS : (eRest i).1 ∈ S.verts := by
            by_contra hn; simp [labV, hn] at hl
          simp only [labV, hS, ↓reduceDIte, hp, ↓reduceIte] at hl
          rw [← Option.some.inj hl] at hu
          exact (hadj_U_S i hS u).mp hu
        · rw [← hx, ← hy]
          rw [hcfg_p] at hp; rw [hcfg_v] at hl
          have hS : (eRest i).1 ∈ S.verts := by
            by_contra hn; simp [labV, hn] at hl
          simp only [labV, hS, ↓reduceDIte, hp, ↓reduceIte] at hl
          rw [← Option.some.inj hl] at hu
          exact S.adj_symm ((hadj_U_S i hS u).mp hu)
        · rw [hcfg_p] at hi hy
          rw [← hx, ← hy]
          obtain ⟨hS, hS', hadj⟩ := hmove_in i (ne_of_gt hi)
          have := φ.map_rel_iff.mpr hadj
          simpa [SimpleGraph.Subgraph.coe_adj] using this
        · rw [hcfg_p] at hi hx
          rw [← hx, ← hy]
          obtain ⟨hS, hS', hadj⟩ := hmove_in i (ne_of_gt hi)
          have := φ.map_rel_iff.mpr hadj.symm
          simpa [SimpleGraph.Subgraph.coe_adj] using this
        · rw [hcfg_p] at hi; rw [hcfg_e] at hu
          rw [← hx, ← hy]
          obtain ⟨hS, hS', _⟩ := hmove_in i (ne_of_gt hi)
          simp only [labE, hi, ↓reduceDIte, hS, hS'] at hu
          exact (hadj_U_S i hS u).mp hu
        · rw [hcfg_p] at hi; rw [hcfg_e] at hu
          rw [← hx, ← hy]
          obtain ⟨hS, hS', _⟩ := hmove_in i (ne_of_gt hi)
          simp only [labE, hi, ↓reduceDIte, hS, hS'] at hu
          exact S.adj_symm ((hadj_U_S i hS u).mp hu)
        · rw [hcfg_p] at hi hx; rw [hcfg_e] at hu
          rw [← hx, ← hy]
          obtain ⟨hS, hS', _⟩ := hmove_in i (ne_of_gt hi)
          simp only [labE, hi, ↓reduceDIte, hS, hS'] at hu
          exact (hadj_U_S (permE i) hS' u).mp hu
        · rw [hcfg_p] at hi hy; rw [hcfg_e] at hu
          rw [← hx, ← hy]
          obtain ⟨hS, hS', _⟩ := hmove_in i (ne_of_gt hi)
          simp only [labE, hi, ↓reduceDIte, hS, hS'] at hu
          exact S.adj_symm ((hadj_U_S (permE i) hS' u).mp hu)
      · intro hxy
        have hxS : x ∈ S.verts := S.edge_vert hxy
        have hyS : y ∈ S.verts := S.edge_vert (S.adj_symm hxy)
        have hback : H.Adj (φ.symm ⟨x, hxS⟩) (φ.symm ⟨y, hyS⟩) :=
          φ.symm.map_rel_iff.mpr hxy
        by_cases hxr : x ∈ Set.range f.1 <;> by_cases hyr : y ∈ Set.range f.1
        · rcases hxr with ⟨u₁, rfl⟩; rcases hyr with ⟨u₂, rfl⟩
          have hu₁ : φ.symm ⟨f.1 u₁, hxS⟩ = u₁.1 := by
            apply φ.injective; apply Subtype.ext; rw [RelIso.apply_symm_apply, hφ u₁]
          have hu₂ : φ.symm ⟨f.1 u₂, hyS⟩ = u₂.1 := by
            apply φ.injective; apply Subtype.ext; rw [RelIso.apply_symm_apply, hφ u₂]
          rw [hu₁, hu₂] at hback
          exact Or.inl ⟨u₁, u₂, rfl, rfl, hback⟩
        · rcases hxr with ⟨u₁, rfl⟩
          set j := eRest.symm ⟨y, hyr⟩
          have hj_val : (eRest j).1 = y := congrArg Subtype.val (eRest.apply_symm_apply _)
          have hSj : (eRest j).1 ∈ S.verts := hj_val ▸ hyS
          have hmem : u₁ ∈ nbrInU H U (φ.symm ⟨(eRest j).1, hSj⟩) :=
            (hadj_U_S j hSj u₁).mpr (hj_val.symm ▸ S.adj_symm hxy)
          by_cases hp : permE j = j
          · exact Or.inr (Or.inl ⟨j, u₁, nbrInU H U (φ.symm ⟨(eRest j).1, hSj⟩), hcfg_p.symm ▸ hp,
              by simp [hcfg_v, labV, hSj, hp], hmem, Or.inr ⟨hj_val, rfl⟩⟩)
          · rcases lt_or_gt_of_ne (Ne.symm hp) with hlt | hgt
            · obtain ⟨hS1, hS2, _⟩ := hmove_in j (ne_of_gt hlt)
              exact Or.inr (Or.inr ⟨j, hcfg_p.symm ▸ hlt, Or.inr (Or.inr (Or.inl ⟨u₁,
                by simp only [hcfg_e, labE, hlt, ↓reduceDIte, hS1, hS2]; exact hmem,
                Or.inr ⟨hj_val, rfl⟩⟩))⟩)
            · set k := permE j
              have hpk : permE k = j := hperm_inv j
              have hk : k < permE k := by rw [hpk]; exact hgt
              obtain ⟨hS1, hS2, _⟩ := hmove_in k (ne_of_gt hk)
              exact Or.inr (Or.inr ⟨k, hcfg_p.symm ▸ hk, Or.inr (Or.inr (Or.inr ⟨u₁,
                by
                  simp only [hcfg_e, labE, hk, ↓reduceDIte, hS1, hS2]
                  simpa [hpk] using hmem,
                Or.inr ⟨by rw [hcfg_p, hpk]; exact hj_val, rfl⟩⟩))⟩)
        · rcases hyr with ⟨u₂, rfl⟩
          set i := eRest.symm ⟨x, hxr⟩
          have hi_val : (eRest i).1 = x := congrArg Subtype.val (eRest.apply_symm_apply _)
          have hSi : (eRest i).1 ∈ S.verts := hi_val ▸ hxS
          have hmem : u₂ ∈ nbrInU H U (φ.symm ⟨(eRest i).1, hSi⟩) :=
            (hadj_U_S i hSi u₂).mpr (hi_val.symm ▸ hxy)
          by_cases hp : permE i = i
          · exact Or.inr (Or.inl ⟨i, u₂, nbrInU H U (φ.symm ⟨(eRest i).1, hSi⟩), hcfg_p.symm ▸ hp,
              by simp [hcfg_v, labV, hSi, hp], hmem, Or.inl ⟨hi_val, rfl⟩⟩)
          · rcases lt_or_gt_of_ne (Ne.symm hp) with hlt | hgt
            · obtain ⟨hS1, hS2, _⟩ := hmove_in i (ne_of_gt hlt)
              exact Or.inr (Or.inr ⟨i, hcfg_p.symm ▸ hlt, Or.inr (Or.inr (Or.inl ⟨u₂,
                by simp only [hcfg_e, labE, hlt, ↓reduceDIte, hS1, hS2]; exact hmem,
                Or.inl ⟨hi_val, rfl⟩⟩))⟩)
            · set k := permE i
              have hpk : permE k = i := hperm_inv i
              have hk : k < permE k := by rw [hpk]; exact hgt
              obtain ⟨hS1, hS2, _⟩ := hmove_in k (ne_of_gt hk)
              exact Or.inr (Or.inr ⟨k, hcfg_p.symm ▸ hk, Or.inr (Or.inr (Or.inr ⟨u₂,
                by
                  simp only [hcfg_e, labE, hk, ↓reduceDIte, hS1, hS2]
                  simpa [hpk] using hmem,
                Or.inl ⟨by rw [hcfg_p, hpk]; exact hi_val, rfl⟩⟩))⟩)
        · set i := eRest.symm ⟨x, hxr⟩
          set j := eRest.symm ⟨y, hyr⟩
          have hi_val : (eRest i).1 = x := congrArg Subtype.val (eRest.apply_symm_apply _)
          have hj_val : (eRest j).1 = y := congrArg Subtype.val (eRest.apply_symm_apply _)
          have hSi : (eRest i).1 ∈ S.verts := hi_val ▸ hxS
          have hSj : (eRest j).1 ∈ S.verts := hj_val ▸ hyS
          have hvi : φ.symm ⟨(eRest i).1, hSi⟩ ∉ U := hv_nU i hSi
          have hvj : φ.symm ⟨(eRest j).1, hSj⟩ ∉ U := hv_nU j hSj
          have hij_adj : H.Adj (φ.symm ⟨(eRest i).1, hSi⟩) (φ.symm ⟨(eRest j).1, hSj⟩) :=
            φ.symm.map_rel_iff.mpr (by simp [SimpleGraph.Subgraph.coe_adj, hi_val, hj_val, hxy])
          have hpi : permE i = j := by
            have hm : ∃ w : V, w ∉ U ∧ H.Adj (φ.symm ⟨(eRest i).1, hSi⟩) w := ⟨_, hvj, hij_adj⟩
            have hch : hm.choose = φ.symm ⟨(eRest j).1, hSj⟩ :=
              congrArg Subtype.val (hU ⟨_, hvi⟩ ⟨_, hm.choose_spec.1⟩ ⟨_, hvj⟩
                hm.choose_spec.2 hij_adj)
            have hp : permE i = toIdx hm.choose hm.choose_spec.1 := by
              rw [hpermE_apply]; simp only [permFun, hSi, ↓reduceDIte, eq_true hm]
            rw [hp]
            apply eRest.injective; apply Subtype.ext
            rw [htoIdx_val hm.choose hm.choose_spec.1, hch, RelIso.apply_symm_apply]
          have hne_ij : i ≠ j := fun h => by
            have hxy_eq : x = y :=
              hi_val.symm.trans ((congrArg (fun k => (eRest k).1) h).trans hj_val)
            exact G.ne_of_adj (S.adj_sub hxy) hxy_eq
          rcases lt_or_gt_of_ne hne_ij with hlt | hgt
          · exact Or.inr (Or.inr ⟨i, by rw [hcfg_p, hpi]; exact hlt,
              Or.inl ⟨hi_val, by rw [hcfg_p, hpi]; exact hj_val⟩⟩)
          · have hpj : permE j = i := by rw [← hpi]; exact hperm_inv i
            exact Or.inr (Or.inr ⟨j, by rw [hcfg_p, hpj]; exact hgt,
              Or.inr (Or.inl ⟨hj_val, by rw [hcfg_p, hpj]; exact hi_val⟩)⟩)
  exact htoSub_surj

/-- Exact bijection between `ExtSub H U f` and `ExtConfig H U G f eRest`. -/
theorem card_extSub_eq_card_extConfig {V W : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) (hU : IsSplittingSet H (U : Set V))
    (G : SimpleGraph W)
    (f : CoreEmb H U G) {m : ℕ} (eRest : Fin m ≃ {w : W // w ∉ Set.range f.1}) :
    Nat.card (ExtSub H U f) = Nat.card (ExtConfig H U G f eRest) :=
  (Nat.card_congr (Equiv.ofBijective
    (fun cfg : ExtConfig H U G f eRest =>
      (⟨extConfigToSub cfg, extConfigToSub_mem H U hU G f eRest cfg⟩ : ExtSub H U f))
    ⟨fun _ _ h => extConfigToSub_inj H U G f eRest (congrArg Subtype.val h),
      fun ⟨S, hS⟩ =>
        let ⟨cfg, hc⟩ := extConfigToSub_surj H U hU G f eRest S hS
        ⟨cfg, Subtype.ext hc⟩⟩)).symm

end Papers.arxiv_2301_01696

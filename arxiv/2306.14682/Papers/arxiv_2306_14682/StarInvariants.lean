module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Zixiang Xu, Yixuan Zhang, "A
   new variant of the Erd\H{o}s-Gy\'{a}rf\'{a}s problem on $K_{5}$", arXiv:2306.14682 (v1),
   https://arxiv.org/abs/2306.14682. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14682.PaletteBounds

public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Monochromatic $K_{1,2}$ Star Invariants and Claims 3.3–3.4

This module formalizes the monochromatic $K_{1,2}$ star-counting invariants and structural claims
from Section 3.3 of Ge, Xu, and Zhang (`arXiv:2306.14682v1`) for `(2, 2, 2, 2, 2)` edge colorings
of $K_5$ induced by $\psi_\beta$:

1. Core uniqueness (`core_unique_of_colorType_22222`) and the partition identity
   $1 + s(v) + t(v) = k$ (`one_add_rootStarCount_add_oppStarCount`).
2. **Claim 3.3 (`claim:s1s1`)**: no core vertex has $t(v) = 1$ (`oppStarCount_ne_one`).
3. Exclusion of $k = 2$ monochromatic copies of $K_{1,2}$ (`card_monoStars_ne_two`).
4. **Claim 3.4 (`claim:No11`)**: when $k = 3$, every core vertex has $(s, t) \in \{(2, 0), (0, 2)\}$
   and a unique core vertex has $(2, 0)$ (`existsUnique_core_specialVec_two_zero`).

## Main declarations

- `Papers.«arxiv-2306.14682».monoStars`, `Papers.«arxiv-2306.14682».rootStarCount`,
  `Papers.«arxiv-2306.14682».oppStarCount`, `Papers.«arxiv-2306.14682».specialVec`: Section 3.3
  monochromatic $K_{1,2}$ invariants.
- `Papers.«arxiv-2306.14682».core_unique_of_colorType_22222`,
  `Papers.«arxiv-2306.14682».one_add_rootStarCount_add_oppStarCount`: core uniqueness and
  star-partition identity.
- `Papers.«arxiv-2306.14682».oppStarCount_ne_one`: Claim 3.3 (`claim:s1s1`).
- `Papers.«arxiv-2306.14682».card_monoStars_ne_two`: exclusion of $k = 2$.
- `Papers.«arxiv-2306.14682».existsUnique_core_specialVec_two_zero`: Claim 3.4 (`claim:No11`).

## Source correspondence

- `main.tex` (`arXiv:2306.14682v1`, Section 3.3 lines 295–317,
  Claim 3.3 `claim:s1s1` and Claim 3.4 `claim:No11`).
-/

public section

namespace Papers.arxiv_2306_14682

open Finset SimpleGraph

/-! ### Monochromatic $K_{1,2}$ copies and core-vertex vectors `(s, t)` -/

section StarInvariants

/-- Monochromatic copies of the star $K_{1,2}$ in $K_5$ under an edge coloring `C`, represented
by pairs `(v, s(x, y))` consisting of the core vertex `v : Fin 5` and the unordered pair
`s(x, y) : Sym2 (Fin 5)` of distinct root vertices adjacent to `v`. -/
def monoStars {K : Type*} [DecidableEq K]
    (C : (⊤ : SimpleGraph (Fin 5)).edgeSet → K) : Finset (Fin 5 × Sym2 (Fin 5)) :=
  Finset.univ.filter (fun vr ↦
    ∃ (x y : Fin 5) (hvx : vr.1 ≠ x) (hvy : vr.1 ≠ y),
      x ≠ y ∧ vr.2 = s(x, y) ∧ C ⟨s(vr.1, x), hvx⟩ = C ⟨s(vr.1, y), hvy⟩)

@[simp]
theorem mem_monoStars {K : Type*} [DecidableEq K]
    {C : (⊤ : SimpleGraph (Fin 5)).edgeSet → K} {v : Fin 5} {r : Sym2 (Fin 5)} :
    (v, r) ∈ monoStars C ↔
      ∃ (x y : Fin 5) (hvx : v ≠ x) (hvy : v ≠ y),
        x ≠ y ∧ r = s(x, y) ∧ C ⟨s(v, x), hvx⟩ = C ⟨s(v, y), hvy⟩ := by
  unfold monoStars
  simp

/-- Number `s(v)` of monochromatic copies of $K_{1,2}$ in $K_5$ containing `v` as a root. -/
def rootStarCount {K : Type*} [DecidableEq K]
    (C : (⊤ : SimpleGraph (Fin 5)).edgeSet → K) (v : Fin 5) : ℕ :=
  ((monoStars C).filter (fun vr ↦ v ∈ vr.2)).card

/-- Unfolding formula for `rootStarCount`. -/
theorem rootStarCount_def {K : Type*} [DecidableEq K]
    (C : (⊤ : SimpleGraph (Fin 5)).edgeSet → K) (v : Fin 5) :
    rootStarCount C v = ((monoStars C).filter (fun vr ↦ v ∈ vr.2)).card := by
  unfold rootStarCount
  rfl

/-- Number `t(v)` of monochromatic copies of $K_{1,2}$ in the $K_4$ induced by
`V(K_5) \ {v}`. -/
def oppStarCount {K : Type*} [DecidableEq K]
    (C : (⊤ : SimpleGraph (Fin 5)).edgeSet → K) (v : Fin 5) : ℕ :=
  ((monoStars C).filter (fun vr ↦ vr.1 ≠ v ∧ v ∉ vr.2)).card

/-- Unfolding formula for `oppStarCount`. -/
theorem oppStarCount_def {K : Type*} [DecidableEq K]
    (C : (⊤ : SimpleGraph (Fin 5)).edgeSet → K) (v : Fin 5) :
    oppStarCount C v = ((monoStars C).filter (fun vr ↦ vr.1 ≠ v ∧ v ∉ vr.2)).card := by
  unfold oppStarCount
  rfl

/-- Associated vector `(s(v), t(v))` of a vertex `v` in a colored $K_5$ (Section 3.3). -/
def specialVec {K : Type*} [DecidableEq K]
    (C : (⊤ : SimpleGraph (Fin 5)).edgeSet → K) (v : Fin 5) : ℕ × ℕ :=
  (rootStarCount C v, oppStarCount C v)

@[simp]
theorem specialVec_fst {K : Type*} [DecidableEq K]
    (C : (⊤ : SimpleGraph (Fin 5)).edgeSet → K) (v : Fin 5) :
    (specialVec C v).1 = rootStarCount C v := by
  unfold specialVec
  rfl

@[simp]
theorem specialVec_snd {K : Type*} [DecidableEq K]
    (C : (⊤ : SimpleGraph (Fin 5)).edgeSet → K) (v : Fin 5) :
    (specialVec C v).2 = oppStarCount C v := by
  unfold specialVec
  rfl

/-- The core vertex of a monochromatic $K_{1,2}$ does not belong to its unordered leaf pair. -/
theorem core_notMem_roots {K : Type*} [DecidableEq K]
    {C : (⊤ : SimpleGraph (Fin 5)).edgeSet → K} {v : Fin 5} {r : Sym2 (Fin 5)}
    (h : (v, r) ∈ monoStars C) : v ∉ r := by
  obtain ⟨x, y, hvx, hvy, _, rfl, _⟩ := mem_monoStars.mp h
  simp [hvx, hvy]

/-! ### General combinatorics of color type `(2, 2, 2, 2, 2)` on $K_5$ -/

private lemma no_three_same_color {K : Type*} [DecidableEq K]
    {C : (⊤ : SimpleGraph (Fin 5)).edgeSet → K}
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦ C e' = C e)).card = 2)
    {e₁ e₂ e₃ : (⊤ : SimpleGraph (Fin 5)).edgeSet}
    (h12 : e₁ ≠ e₂) (hc12 : C e₁ = C e₂) (hc13 : C e₁ = C e₃)
    (h31 : e₃ ≠ e₁) (h32 : e₃ ≠ e₂) : False := by
  have hsub : ({e₁, e₂, e₃} : Finset _) ⊆ Finset.univ.filter (fun e' ↦ C e' = C e₁) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc12.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc13.symm⟩
  have hcard3 : ({e₁, e₂, e₃} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h31.symm]), Finset.card_pair h32.symm]
  have hle := Finset.card_le_card hsub
  rw [hcard3, h2 e₁] at hle
  omega

private lemma exists_partner {K : Type*} [DecidableEq K]
    {C : (⊤ : SimpleGraph (Fin 5)).edgeSet → K}
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦ C e' = C e)).card = 2)
    (e : (⊤ : SimpleGraph (Fin 5)).edgeSet) :
    ∃ w : (⊤ : SimpleGraph (Fin 5)).edgeSet, w ≠ e ∧ C w = C e := by
  obtain ⟨w, hw_mem, hw_ne⟩ := Finset.exists_mem_ne
    (s := Finset.univ.filter (fun e' ↦ C e' = C e))
    (by
      rw [h2 e]
      decide) e
  exact ⟨w, hw_ne, (Finset.mem_filter.mp hw_mem).2⟩

private lemma edge_ne_of_pair {a₁ b₁ a₂ b₂ : Fin 5} (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂)
    (hnot : ¬ ((a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂))) :
    (⟨s(a₁, b₁), h₁⟩ : (⊤ : SimpleGraph (Fin 5)).edgeSet) ≠ ⟨s(a₂, b₂), h₂⟩ := by
  intro heq
  exact hnot (Sym2.eq_iff.mp (congrArg Subtype.val heq))

/-- In a `(2, 2, 2, 2, 2)` coloring of $K_5$, two distinct core vertices `u ≠ v` cannot mutually
belong to each other's monochromatic $K_{1,2}$ root pairs. -/
theorem not_mutual_roots {K : Type*} [DecidableEq K]
    {C : (⊤ : SimpleGraph (Fin 5)).edgeSet → K}
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦ C e' = C e)).card = 2)
    {u v : Fin 5} {ru rv : Sym2 (Fin 5)} (huv : u ≠ v)
    (hu : (u, ru) ∈ monoStars C) (hv : (v, rv) ∈ monoStars C)
    (hvu : v ∈ ru) (huv_in : u ∈ rv) : False := by
  obtain ⟨x₁, y₁, hux₁, huy₁, hx₁y₁, rfl, hc_u⟩ := mem_monoStars.mp hu
  obtain ⟨x₂, y₂, hvx₂, hvy₂, hx₂y₂, rfl, hc_v⟩ := mem_monoStars.mp hv
  have hv_xy₁ : v = x₁ ∨ v = y₁ := Sym2.mem_iff.mp hvu
  have hu_xy₂ : u = x₂ ∨ u = y₂ := Sym2.mem_iff.mp huv_in
  have hcheck : ∀ (w₁ w₂ : Fin 5) (huw₁ : u ≠ w₁) (hvw₂ : v ≠ w₂),
      v ≠ w₁ → u ≠ w₂ →
      C ⟨s(u, v), huv⟩ = C ⟨s(u, w₁), huw₁⟩ →
      C ⟨s(v, u), huv.symm⟩ = C ⟨s(v, w₂), hvw₂⟩ → False := by
    intro w₁ w₂ huw₁ hvw₂ hvw₁ huw₂ hc1 hc2
    let euv : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(u, v), huv⟩
    have huv_swap : (⟨s(v, u), huv.symm⟩ : (⊤ : SimpleGraph (Fin 5)).edgeSet) = euv :=
      Subtype.ext Sym2.eq_swap
    rw [huv_swap] at hc2
    exact no_three_same_color h2
      (edge_ne_of_pair huv huw₁ (by simp [hvw₁, huw₁])) hc1 hc2
      (edge_ne_of_pair hvw₂ huv (by simp [huv.symm, huw₂.symm]))
      (edge_ne_of_pair hvw₂ huw₁ (by simp [huv.symm, huw₂.symm]))
  rcases hv_xy₁ with rfl | rfl
  · rcases hu_xy₂ with rfl | rfl
    · exact hcheck y₁ y₂ huy₁ hvy₂ hx₁y₁ hx₂y₂ hc_u hc_v
    · exact hcheck y₁ x₂ huy₁ hvx₂ hx₁y₁ hx₂y₂.symm hc_u hc_v.symm
  · rcases hu_xy₂ with rfl | rfl
    · exact hcheck x₁ y₂ hux₁ hvy₂ hx₁y₁.symm hx₂y₂ hc_u.symm hc_v
    · exact hcheck x₁ x₂ hux₁ hvx₂ hx₁y₁.symm hx₂y₂.symm hc_u.symm hc_v.symm

/-- Build a permutation `σ : Equiv.Perm (Fin 5)` from five vertices covering `Fin 5`. -/
noncomputable def permOfSurj5 (v₀ v₁ v₂ v₃ v₄ : Fin 5)
    (hsurj : ∀ w : Fin 5, w = v₀ ∨ w = v₁ ∨ w = v₂ ∨ w = v₃ ∨ w = v₄) :
    Equiv.Perm (Fin 5) :=
  Equiv.ofBijective ![v₀, v₁, v₂, v₃, v₄]
    ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨fun w ↦ by
        rcases hsurj w with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩,
       rfl⟩)

@[simp]
theorem permOfSurj5_apply (v₀ v₁ v₂ v₃ v₄ : Fin 5)
    (hsurj : ∀ w : Fin 5, w = v₀ ∨ w = v₁ ∨ w = v₂ ∨ w = v₃ ∨ w = v₄) (i : Fin 5) :
    permOfSurj5 v₀ v₁ v₂ v₃ v₄ hsurj i = ![v₀, v₁, v₂, v₃, v₄] i := by
  unfold permOfSurj5
  rfl

private def permEdge (σ : Equiv.Perm (Fin 5)) :
    (⊤ : SimpleGraph (Fin 5)).edgeSet ≃ (⊤ : SimpleGraph (Fin 5)).edgeSet where
  toFun e := ⟨e.1.map σ, by
    rcases e with ⟨q, hq⟩
    induction q using Sym2.inductionOn with
    | hf a b => exact σ.injective.ne hq⟩
  invFun e := ⟨e.1.map σ.symm, by
    rcases e with ⟨q, hq⟩
    induction q using Sym2.inductionOn with
    | hf a b => exact σ.symm.injective.ne hq⟩
  left_inv e := by
    rcases e with ⟨q, hq⟩
    apply Subtype.ext
    change (q.map σ).map σ.symm = q
    rw [Sym2.map_map]
    simp
  right_inv e := by
    rcases e with ⟨q, hq⟩
    apply Subtype.ext
    change (q.map σ.symm).map σ = q
    rw [Sym2.map_map]
    simp

private lemma inducedPsiLabeling_comp_perm (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f) (σ : Equiv.Perm (Fin 5))
    (e : (⊤ : SimpleGraph (Fin 5)).edgeSet) :
    inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective) e =
      inducedPsiLabeling β f hf (permEdge σ e) := by
  rcases e with ⟨q, hq⟩
  induction q using Sym2.inductionOn with
  | hf u v =>
    have h1 : permEdge σ ⟨s(u, v), hq⟩ = ⟨s(σ u, σ v), σ.injective.ne hq⟩ := Subtype.ext rfl
    rw [h1, inducedPsiLabeling_mk, inducedPsiLabeling_mk_ne]
    rfl

/-- Pulling back along a permutation of `Fin 5` preserves color type `(2, 2, 2, 2, 2)`. -/
theorem colorType_22222_comp_perm (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f) (σ : Equiv.Perm (Fin 5))
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2) :
    ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective) e' =
          inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective) e)).card = 2 := by
  intro e
  let emb : (⊤ : SimpleGraph (Fin 5)).edgeSet ↪ (⊤ : SimpleGraph (Fin 5)).edgeSet :=
    (permEdge σ).toEmbedding
  have hmap : (Finset.univ.filter (fun e' ↦
      inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective) e' =
        inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective) e)).map emb =
      Finset.univ.filter (fun w ↦
        inducedPsiLabeling β f hf w = inducedPsiLabeling β f hf (permEdge σ e)) := by
    ext w
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e', he', rfl⟩
      rwa [inducedPsiLabeling_comp_perm, inducedPsiLabeling_comp_perm] at he'
    · intro hw
      refine ⟨(permEdge σ).symm w, ?_, (permEdge σ).apply_symm_apply w⟩
      rw [inducedPsiLabeling_comp_perm, inducedPsiLabeling_comp_perm,
        (permEdge σ).apply_symm_apply]
      exact hw
  rw [← Finset.card_map emb, hmap, h2 (permEdge σ e)]

/-- Action of a vertex permutation `σ : Equiv.Perm (Fin 5)` on `monoStars`. -/
theorem mem_monoStars_comp_perm (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f) (σ : Equiv.Perm (Fin 5))
    {v : Fin 5} {r : Sym2 (Fin 5)} :
    (v, r) ∈ monoStars (inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective)) ↔
      (σ v, r.map σ) ∈ monoStars (inducedPsiLabeling β f hf) := by
  simp only [mem_monoStars]
  constructor
  · rintro ⟨x, y, hvx, hvy, hxy, rfl, hc⟩
    rw [inducedPsiLabeling_mk_ne, inducedPsiLabeling_mk_ne] at hc
    refine ⟨σ x, σ y, σ.injective.ne hvx, σ.injective.ne hvy, σ.injective.ne hxy, rfl, ?_⟩
    rw [inducedPsiLabeling_mk_ne, inducedPsiLabeling_mk_ne]
    exact hc
  · rintro ⟨x', y', hvx', hvy', hx'y', hr_eq, hc'⟩
    refine ⟨σ.symm x', σ.symm y', ?_, ?_, σ.symm.injective.ne hx'y', ?_, ?_⟩
    · intro h
      exact hvx' (by simpa using congrArg σ h)
    · intro h
      exact hvy' (by simpa using congrArg σ h)
    · apply Sym2.map.injective σ.injective
      change Sym2.map σ r = s(σ (σ.symm x'), σ (σ.symm y'))
      simp [hr_eq]
    · rw [inducedPsiLabeling_mk_ne, inducedPsiLabeling_mk_ne]
      rw [inducedPsiLabeling_mk_ne, inducedPsiLabeling_mk_ne] at hc'
      simpa [Function.comp] using hc'

/-- Invariance of `(monoStars _).card` under vertex permutations of `Fin 5`. -/
theorem card_monoStars_comp_perm (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f) (σ : Equiv.Perm (Fin 5)) :
    (monoStars (inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective))).card =
      (monoStars (inducedPsiLabeling β f hf)).card := by
  let emb : (Fin 5 × Sym2 (Fin 5)) ↪ (Fin 5 × Sym2 (Fin 5)) :=
    { toFun := fun vr ↦ (σ vr.1, vr.2.map σ)
      inj' := by
        rintro ⟨v₁, r₁⟩ ⟨v₂, r₂⟩ h
        have hv : v₁ = v₂ := σ.injective (Prod.mk.inj h).1
        have hr : r₁ = r₂ := Sym2.map.injective σ.injective (Prod.mk.inj h).2
        subst hv hr
        rfl }
  have hmap : (monoStars (inducedPsiLabeling β (f ∘ σ) (hf.comp σ.injective))).map emb =
      monoStars (inducedPsiLabeling β f hf) := by
    ext ⟨v', r'⟩
    simp only [Finset.mem_map, emb]
    constructor
    · rintro ⟨⟨v, r⟩, hmem, heq⟩
      have hv' : σ v = v' := (Prod.mk.inj heq).1
      have hr' : r.map σ = r' := (Prod.mk.inj heq).2
      rw [← hv', ← hr']
      exact (mem_monoStars_comp_perm β f hf σ).mp hmem
    · intro hmem
      refine ⟨(σ.symm v', r'.map σ.symm), ?_, ?_⟩
      · refine (mem_monoStars_comp_perm β f hf σ).mpr ?_
        have hrr : (r'.map σ.symm).map σ = r' := by
          rw [Sym2.map_map]
          simp
        rw [σ.apply_symm_apply v', hrr]
        exact hmem
      · ext1
        · exact σ.apply_symm_apply v'
        · change (r'.map σ.symm).map σ = r'
          rw [Sym2.map_map]
          simp
  rw [← Finset.card_map emb, hmap]

/-! ### Opposite $K_4$ helper and core uniqueness -/

/-- If all four edges incident to `v` in $K_5$ have their color partners also incident to `v`,
then `C` cannot have color type `(2, 2, 2, 2, 2)` under $\psi_\beta$ (otherwise $V \setminus \{v\}$
would be a copy of $K_4$ of color type `(2, 2, 2)`, contradicting Proposition 3.1 (2)). -/
private lemma not_all_incident_closed (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2)
    (v : Fin 5)
    (hclosed : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet, v ∈ e.1 →
      ∃ e' : (⊤ : SimpleGraph (Fin 5)).edgeSet,
        e' ≠ e ∧ v ∈ e'.1 ∧ inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e) :
    False := by
  set C := inducedPsiLabeling β f hf
  let eq4 : Fin 4 ≃ (Finset.univ : Finset (Fin 5)).erase v :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let embV : Fin 4 ↪ Fin 5 := ⟨fun r ↦ (eq4 r).1, Subtype.val_injective.comp eq4.injective⟩
  let g : Fin 4 → (Fin (β ^ 3) → Bool) := f ∘ embV
  have hg : Function.Injective g := hf.comp embV.injective
  let embE : (⊤ : SimpleGraph (Fin 4)).edgeSet ↪ (⊤ : SimpleGraph (Fin 5)).edgeSet :=
    { toFun := fun e ↦ ⟨e.1.map embV, by
        rcases e with ⟨q, hq⟩
        induction q using Sym2.inductionOn with
        | hf a b => exact embV.injective.ne hq⟩
      inj' := by
        rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ h
        apply Subtype.ext
        exact Sym2.map.injective embV.injective (congrArg Subtype.val h) }
  have hCg_eq : ∀ e : (⊤ : SimpleGraph (Fin 4)).edgeSet,
      inducedPsiLabeling β g hg e = C (embE e) := by
    rintro ⟨q, hq⟩
    induction q using Sym2.inductionOn with
    | hf r₁ r₂ =>
      have h1 : embE ⟨s(r₁, r₂), hq⟩ = ⟨s(embV r₁, embV r₂), embV.injective.ne hq⟩ :=
        Subtype.ext rfl
      dsimp only [C]
      rw [h1, inducedPsiLabeling_mk, inducedPsiLabeling_mk_ne]
      rfl
  apply no_k4_colorType_222 β g hg
  intro e4
  have hmap_fib : (Finset.univ.filter (fun e4' ↦
      inducedPsiLabeling β g hg e4' = inducedPsiLabeling β g hg e4)).map embE =
      Finset.univ.filter (fun e5 ↦ C e5 = C (embE e4)) := by
    ext e5
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e4', he4', rfl⟩
      rwa [hCg_eq, hCg_eq] at he4'
    · intro hcol
      have hv_not_emb : v ∉ (embE e4).1 := by
        rcases e4 with ⟨q, hq⟩
        induction q using Sym2.inductionOn with
        | hf r₁ r₂ =>
          change v ∉ s((eq4 r₁).1, (eq4 r₂).1)
          have h1 : (eq4 r₁).1 ≠ v := (Finset.mem_erase.mp (eq4 r₁).2).1
          have h2 : (eq4 r₂).1 ≠ v := (Finset.mem_erase.mp (eq4 r₂).2).1
          simp [h1.symm, h2.symm]
      have hv_not_e5 : v ∉ e5.1 := by
        intro hve5
        obtain ⟨e5', he5'_ne, hve5', he5'_col⟩ := hclosed e5 hve5
        have h1 : embE e4 ≠ e5 := fun h ↦ hv_not_emb (h ▸ hve5)
        have h2' : embE e4 ≠ e5' := fun h ↦ hv_not_emb (h ▸ hve5')
        exact no_three_same_color h2 he5'_ne.symm he5'_col.symm hcol h1 h2'
      rcases e5 with ⟨q5, hq5⟩
      induction q5 using Sym2.inductionOn with
      | hf a b =>
        change v ∉ s(a, b) at hv_not_e5
        have ha : a ∈ (Finset.univ : Finset (Fin 5)).erase v :=
          Finset.mem_erase.mpr ⟨fun h ↦ hv_not_e5 (by simp [h]), Finset.mem_univ a⟩
        have hb : b ∈ (Finset.univ : Finset (Fin 5)).erase v :=
          Finset.mem_erase.mpr ⟨fun h ↦ hv_not_e5 (by simp [h]), Finset.mem_univ b⟩
        let r₁ : Fin 4 := eq4.symm ⟨a, ha⟩
        let r₂ : Fin 4 := eq4.symm ⟨b, hb⟩
        have hr_ne : r₁ ≠ r₂ := fun h ↦ hq5 (congrArg Subtype.val (eq4.symm.injective h))
        refine ⟨⟨s(r₁, r₂), hr_ne⟩, ?_, ?_⟩
        · have hemb_eq : embE ⟨s(r₁, r₂), hr_ne⟩ = ⟨s(a, b), hq5⟩ := by
            apply Subtype.ext
            change s((eq4 r₁).1, (eq4 r₂).1) = s(a, b)
            simp [r₁, r₂]
          rw [hCg_eq, hCg_eq, hemb_eq]
          exact hcol
        · apply Subtype.ext
          change s((eq4 r₁).1, (eq4 r₂).1) = s(a, b)
          simp [r₁, r₂]
  rw [← Finset.card_map embE, hmap_fib]
  exact h2 (embE e4)

/-- **Core uniqueness (Section 3.3)**: in a coloring of $K_5$ of color type `(2, 2, 2, 2, 2)`
induced by $\psi_\beta$, each vertex `v` is the core of at most one monochromatic copy of
$K_{1,2}$. -/
theorem core_unique_of_colorType_22222 (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2)
    {v : Fin 5} {r₁ r₂ : Sym2 (Fin 5)}
    (hr₁ : (v, r₁) ∈ monoStars (inducedPsiLabeling β f hf))
    (hr₂ : (v, r₂) ∈ monoStars (inducedPsiLabeling β f hf)) :
    r₁ = r₂ := by
  by_contra hne
  set C := inducedPsiLabeling β f hf
  obtain ⟨x₁, y₁, hvx₁, hvy₁, hx₁y₁, rfl, hc₁⟩ := mem_monoStars.mp hr₁
  obtain ⟨x₂, y₂, hvx₂, hvy₂, hx₂y₂, rfl, hc₂⟩ := mem_monoStars.mp hr₂
  have hv_edge_ne : ∀ {a b : Fin 5} (hva : v ≠ a) (hvb : v ≠ b), a ≠ b →
      (⟨s(v, a), hva⟩ : (⊤ : SimpleGraph (Fin 5)).edgeSet) ≠ ⟨s(v, b), hvb⟩ :=
    fun hva hvb hab ↦ edge_ne_of_pair hva hvb (by simp [hab, hvb])
  have hdisj : x₁ ≠ x₂ ∧ x₁ ≠ y₂ ∧ y₁ ≠ x₂ ∧ y₁ ≠ y₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl
      have hy_ne : y₁ ≠ y₂ := fun h ↦ hne (h ▸ rfl)
      exact no_three_same_color h2
        (hv_edge_ne hvx₁ hvy₁ hx₁y₁) hc₁ hc₂
        (hv_edge_ne hvy₂ hvx₁ hx₂y₂.symm) (hv_edge_ne hvy₂ hvy₁ hy_ne.symm)
    · rintro rfl
      have hy_ne : y₁ ≠ x₂ := fun h ↦ hne (by rw [h, Sym2.eq_swap])
      exact no_three_same_color h2
        (hv_edge_ne hvx₁ hvy₁ hx₁y₁) hc₁ hc₂.symm
        (hv_edge_ne hvx₂ hvx₁ hx₂y₂) (hv_edge_ne hvx₂ hvy₁ hy_ne.symm)
    · rintro rfl
      have hx_ne : x₁ ≠ y₂ := fun h ↦ hne (by rw [h, Sym2.eq_swap])
      exact no_three_same_color h2
        (hv_edge_ne hvy₁ hvx₁ hx₁y₁.symm) hc₁.symm hc₂
        (hv_edge_ne hvy₂ hvy₁ hx₂y₂.symm) (hv_edge_ne hvy₂ hvx₁ hx_ne.symm)
    · rintro rfl
      have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (h ▸ rfl)
      exact no_three_same_color h2
        (hv_edge_ne hvy₁ hvx₁ hx₁y₁.symm) hc₁.symm hc₂.symm
        (hv_edge_ne hvx₂ hvy₁ hx₂y₂) (hv_edge_ne hvx₂ hvx₁ hx_ne.symm)
  rcases hdisj with ⟨hx₁x₂, hx₁y₂, hy₁x₂, hy₁y₂⟩
  have huniv5 : ({v, x₁, y₁, x₂, y₂} : Finset (Fin 5)) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    have hc5 : ({v, x₁, y₁, x₂, y₂} : Finset (Fin 5)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hvx₁, hvy₁, hvx₂, hvy₂]),
        Finset.card_insert_of_notMem (by simp [hx₁y₁, hx₁x₂, hx₁y₂]),
        Finset.card_insert_of_notMem (by simp [hy₁x₂, hy₁y₂]),
        Finset.card_pair hx₂y₂]
    rw [hc5, Finset.card_univ, Fintype.card_fin]
  apply not_all_incident_closed β f hf h2 v
  intro ⟨q, hq⟩ hvq
  induction q using Sym2.inductionOn with
  | hf a b =>
    have hab : a ≠ b := hq
    have hvab : v = a ∨ v = b := Sym2.mem_iff.mp hvq
    have hex_other : ∃ w : Fin 5, ∃ hvw : v ≠ w,
        (⟨s(a, b), hq⟩ : (⊤ : SimpleGraph (Fin 5)).edgeSet) = ⟨s(v, w), hvw⟩ := by
      rcases hvab with rfl | rfl
      · exact ⟨b, hab, rfl⟩
      · exact ⟨a, hab.symm, Subtype.ext Sym2.eq_swap⟩
    obtain ⟨w, hvw, heq_vw⟩ := hex_other
    rw [heq_vw]
    have hw_in : w ∈ ({v, x₁, y₁, x₂, y₂} : Finset (Fin 5)) := huniv5.symm ▸ Finset.mem_univ w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
    rcases hw_in with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hvw
    · exact ⟨⟨s(v, y₁), hvy₁⟩, hv_edge_ne hvy₁ hvx₁ hx₁y₁.symm, by simp, hc₁.symm⟩
    · exact ⟨⟨s(v, x₁), hvx₁⟩, hv_edge_ne hvx₁ hvy₁ hx₁y₁, by simp, hc₁⟩
    · exact ⟨⟨s(v, y₂), hvy₂⟩, hv_edge_ne hvy₂ hvx₂ hx₂y₂.symm, by simp, hc₂.symm⟩
    · exact ⟨⟨s(v, x₂), hvx₂⟩, hv_edge_ne hvx₂ hvy₂ hx₂y₂, by simp, hc₂⟩

/-- Partition identity `1 + s(v) + t(v) = k` for any core vertex `v` in a `(2, 2, 2, 2, 2)`
coloring of $K_5$ under $\psi_\beta$. -/
theorem one_add_rootStarCount_add_oppStarCount (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2)
    {v : Fin 5} {r : Sym2 (Fin 5)}
    (hr : (v, r) ∈ monoStars (inducedPsiLabeling β f hf)) :
    1 + rootStarCount (inducedPsiLabeling β f hf) v +
      oppStarCount (inducedPsiLabeling β f hf) v =
      (monoStars (inducedPsiLabeling β f hf)).card := by
  set C := inducedPsiLabeling β f hf
  let S_core := (monoStars C).filter (fun vr ↦ vr.1 = v)
  let S_root := (monoStars C).filter (fun vr ↦ v ∈ vr.2)
  let S_opp := (monoStars C).filter (fun vr ↦ vr.1 ≠ v ∧ v ∉ vr.2)
  have hcore_eq : S_core = {(v, r)} := by
    ext ⟨w, rw'⟩
    simp only [S_core, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hmem, rfl⟩
      exact ⟨rfl, core_unique_of_colorType_22222 β f hf h2 hmem hr⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨hr, rfl⟩
  have hd12 : Disjoint S_core S_root := Finset.disjoint_left.mpr fun ⟨w, rw'⟩ h1 h2 ↦ by
    have hw : w = v := (Finset.mem_filter.mp h1).2
    subst hw
    exact core_notMem_roots (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).2
  have hd13 : Disjoint S_core S_opp := Finset.disjoint_left.mpr fun ⟨w, rw'⟩ h1 h3 ↦
    (Finset.mem_filter.mp h3).2.1 (Finset.mem_filter.mp h1).2
  have hd23 : Disjoint S_root S_opp := Finset.disjoint_left.mpr fun ⟨w, rw'⟩ h2 h3 ↦
    (Finset.mem_filter.mp h3).2.2 (Finset.mem_filter.mp h2).2
  have hunion : S_core ∪ S_root ∪ S_opp = monoStars C := by
    ext ⟨w, rw'⟩
    simp only [S_core, S_root, S_opp, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hm, _⟩ | ⟨hm, _⟩) | ⟨hm, _⟩)
      · exact hm
      · exact hm
      · exact hm
    · intro hm
      by_cases hw : w = v
      · exact Or.inl (Or.inl ⟨hm, hw⟩)
      · by_cases hvr : v ∈ rw'
        · exact Or.inl (Or.inr ⟨hm, hvr⟩)
        · exact Or.inr ⟨hm, hw, hvr⟩
  have hcard_core : S_core.card = 1 := by simp [hcore_eq]
  unfold rootStarCount oppStarCount
  change 1 + S_root.card + S_opp.card = (monoStars C).card
  rw [← hcard_core, ← Finset.card_union_of_disjoint hd12,
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩), hunion]

/-- Upper bound `s(v) ≤ 2` on the number of monochromatic $K_{1,2}$ copies containing a core
vertex `v` as a root in a `(2, 2, 2, 2, 2)` coloring of $K_5$ under $\psi_\beta$. -/
theorem rootStarCount_le_two_of_core (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2)
    {v : Fin 5} {r : Sym2 (Fin 5)}
    (hr : (v, r) ∈ monoStars (inducedPsiLabeling β f hf)) :
    rootStarCount (inducedPsiLabeling β f hf) v ≤ 2 := by
  set C := inducedPsiLabeling β f hf
  obtain ⟨x, y, hvx, hvy, hxy, rfl, hc⟩ := mem_monoStars.mp hr
  let remV := ((Finset.univ : Finset (Fin 5)).erase v \ {x, y})
  have hrem_card : remV.card = 2 := by
    have hsub : ({x, y} : Finset (Fin 5)) ⊆ (Finset.univ : Finset (Fin 5)).erase v := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzx | hz'
      · rw [hzx]
        exact Finset.mem_erase.mpr ⟨hvx.symm, Finset.mem_univ x⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_erase.mpr ⟨hvy.symm, Finset.mem_univ y⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin, Finset.card_pair hxy]
  have hsub_core : ((monoStars C).filter (fun vr ↦ v ∈ vr.2)).image Prod.fst ⊆ remV := by
    intro w hw
    obtain ⟨⟨w', rw'⟩, hmem, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hms, hvin⟩ := Finset.mem_filter.mp hmem
    have hw_ne_v : w' ≠ v := fun h ↦ core_notMem_roots hms (h ▸ hvin)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hw_ne_v, Finset.mem_univ w'⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro hwx
      rw [hwx] at hms
      exact not_mutual_roots h2 hvx hr hms (by simp) hvin
    · intro hwy
      rw [hwy] at hms
      exact not_mutual_roots h2 hvy hr hms (by simp) hvin
  have hinj : Set.InjOn Prod.fst
      (((monoStars C).filter (fun vr ↦ v ∈ vr.2) : Finset _) : Set (Fin 5 × Sym2 (Fin 5))) := by
    rintro ⟨w₁, r₁⟩ h₁ ⟨w₂, r₂⟩ h₂ hw_eq
    dsimp only at hw_eq
    subst hw_eq
    have hms₁ := (Finset.mem_filter.mp h₁).1
    have hms₂ := (Finset.mem_filter.mp h₂).1
    exact Prod.ext rfl (core_unique_of_colorType_22222 β f hf h2 hms₁ hms₂)
  unfold rootStarCount
  calc
    ((monoStars C).filter (fun vr ↦ v ∈ vr.2)).card =
        (((monoStars C).filter (fun vr ↦ v ∈ vr.2)).image Prod.fst).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ remV.card := Finset.card_le_card hsub_core
    _ = 2 := hrem_card

/-! ### Concrete 10-edge enumeration on `Fin 5` -/

private def k5e01 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(0, 1), by decide⟩
private def k5e02 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(0, 2), by decide⟩
private def k5e03 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(0, 3), by decide⟩
private def k5e04 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(0, 4), by decide⟩
private def k5e12 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(1, 2), by decide⟩
private def k5e13 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(1, 3), by decide⟩
private def k5e14 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(1, 4), by decide⟩
private def k5e23 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(2, 3), by decide⟩
private def k5e24 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(2, 4), by decide⟩
private def k5e34 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(3, 4), by decide⟩

private lemma k5_edges_univ : (Finset.univ : Finset (⊤ : SimpleGraph (Fin 5)).edgeSet) =
    {k5e01, k5e02, k5e03, k5e04, k5e12, k5e13, k5e14, k5e23, k5e24, k5e34} := by
  decide

private lemma k5_edge_cases (e : (⊤ : SimpleGraph (Fin 5)).edgeSet) :
    e = k5e01 ∨ e = k5e02 ∨ e = k5e03 ∨ e = k5e04 ∨ e = k5e12 ∨
    e = k5e13 ∨ e = k5e14 ∨ e = k5e23 ∨ e = k5e24 ∨ e = k5e34 := by
  have hm : e ∈ ({k5e01, k5e02, k5e03, k5e04, k5e12, k5e13, k5e14, k5e23, k5e24, k5e34} :
      Finset _) := k5_edges_univ ▸ Finset.mem_univ e
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hm

/-! ### Claim 3.3 (`claim:s1s1`), exclusion of $k = 2$, Claim 3.4 (`claim:No11`), & Figure 3.3 -/

/-- **Claim 3.3 (`claim:s1s1`)**: in a coloring of $K_5$ of color type `(2, 2, 2, 2, 2)` induced
by $\psi_\beta$, no core vertex `v` can have `oppStarCount _ v = 1` (i.e., no special vertex can
be associated with `(s, 1)`). -/
theorem oppStarCount_ne_one (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2)
    {v : Fin 5} {r : Sym2 (Fin 5)}
    (hr : (v, r) ∈ monoStars (inducedPsiLabeling β f hf)) :
    oppStarCount (inducedPsiLabeling β f hf) v ≠ 1 := by
  intro ht1
  set C := inducedPsiLabeling β f hf
  obtain ⟨vr_opp, hvr_opp_eq⟩ := Finset.card_eq_one.mp ht1
  have hvr_opp_mem : vr_opp ∈ (monoStars C).filter (fun vr ↦ vr.1 ≠ v ∧ v ∉ vr.2) :=
    hvr_opp_eq ▸ Finset.mem_singleton_self vr_opp
  rcases vr_opp with ⟨u₁, ru₁⟩
  obtain ⟨hms_u₁, hu₁_ne_v, hv_not_ru₁⟩ := Finset.mem_filter.mp hvr_opp_mem
  obtain ⟨u₃, u₄, hu₁₃, hu₁₄, hu₃₄, rfl, hcol_u₁⟩ := mem_monoStars.mp hms_u₁
  have hv_ne_u₃ : v ≠ u₃ := fun h ↦ hv_not_ru₁ (by simp [h])
  have hv_ne_u₄ : v ≠ u₄ := fun h ↦ hv_not_ru₁ (by simp [h])
  have hs_rem : ((Finset.univ : Finset (Fin 5)) \ {v, u₁, u₃, u₄}).card = 1 := by
    have hc4 : ({v, u₁, u₃, u₄} : Finset (Fin 5)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hu₁_ne_v.symm, hv_ne_u₃, hv_ne_u₄]),
        Finset.card_insert_of_notMem (by simp [hu₁₃, hu₁₄]),
        Finset.card_pair hu₃₄]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hc4]
  obtain ⟨u₂, hu₂_eq⟩ := Finset.card_eq_one.mp hs_rem
  have hsurj : ∀ w : Fin 5, w = v ∨ w = u₁ ∨ w = u₂ ∨ w = u₃ ∨ w = u₄ := by
    intro w
    by_cases hw4 : w ∈ ({v, u₁, u₃, u₄} : Finset (Fin 5))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw4
      rcases hw4 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · have hw_u₂ : w = u₂ := Finset.mem_singleton.mp
        (hu₂_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw4⟩)
      exact Or.inr (Or.inr (Or.inl hw_u₂))
  let σ := permOfSurj5 v u₁ u₂ u₃ u₄ hsurj
  let f' := f ∘ σ
  have hf' : Function.Injective f' := hf.comp σ.injective
  set C' := inducedPsiLabeling β f' hf'
  have h2' : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦ C' e' = C' e)).card = 2 :=
    colorType_22222_comp_perm β f hf σ h2
  have hσ0 : σ 0 = v := rfl
  have hσ1 : σ 1 = u₁ := rfl
  have hσ3 : σ 3 = u₃ := rfl
  have hσ4 : σ 4 = u₄ := rfl
  obtain ⟨r0', hr0'⟩ : ∃ r0', (0, r0') ∈ monoStars C' := by
    refine ⟨r.map σ.symm, (mem_monoStars_comp_perm β f hf σ).mpr ?_⟩
    have hmap : (r.map σ.symm).map σ = r := by
      rw [Sym2.map_map]
      simp
    rw [hσ0, hmap]
    exact hr
  have hc13_14 : C' k5e13 = C' k5e14 := by
    change inducedPsiLabeling β f' hf' ⟨s(1, 3), by decide⟩ =
      inducedPsiLabeling β f' hf' ⟨s(1, 4), by decide⟩
    rw [inducedPsiLabeling_mk, inducedPsiLabeling_mk]
    dsimp only [C] at hcol_u₁
    rw [inducedPsiLabeling_mk_ne, inducedPsiLabeling_mk_ne] at hcol_u₁
    exact hcol_u₁
  have hopp_unique : ∀ (w : Fin 5) (rw' : Sym2 (Fin 5)),
      (w, rw') ∈ monoStars C' → w ≠ 0 → (0 : Fin 5) ∉ rw' → w = 1 ∧ rw' = s(3, 4) := by
    intro w rw' hmem hw0 h0_not
    have hmem_orig : (σ w, rw'.map σ) ∈ monoStars C :=
      (mem_monoStars_comp_perm β f hf σ).mp hmem
    have hσw_ne : σ w ≠ v := hσ0 ▸ σ.injective.ne hw0
    have hv_not_map : v ∉ rw'.map σ := by
      rw [← hσ0]
      intro hin
      induction rw' using Sym2.inductionOn with
      | hf a b =>
        change σ 0 ∈ s(σ a, σ b) at hin
        simp only [Sym2.mem_iff, σ.injective.eq_iff] at hin
        exact h0_not (Sym2.mem_iff.mpr hin)
    have hin_filt : (σ w, rw'.map σ) ∈ (monoStars C).filter (fun vr ↦ vr.1 ≠ v ∧ v ∉ vr.2) :=
      Finset.mem_filter.mpr ⟨hmem_orig, hσw_ne, hv_not_map⟩
    rw [hvr_opp_eq, Finset.mem_singleton, Prod.mk.injEq] at hin_filt
    refine ⟨σ.injective (hin_filt.1.trans hσ1.symm), ?_⟩
    apply Sym2.map.injective σ.injective
    change rw'.map σ = s(σ 3, σ 4)
    rw [hσ3, hσ4]
    exact hin_filt.2
  have hrefute_opp_star : ∀ (w a b : Fin 5) (hwa : w ≠ a) (hwb : w ≠ b),
      a ≠ b → w ≠ 0 → a ≠ 0 → b ≠ 0 → ¬ (w = 1 ∧ s(a, b) = s(3, 4)) →
      C' ⟨s(w, a), hwa⟩ = C' ⟨s(w, b), hwb⟩ → False := by
    intro w a b hwa hwb hab hw0 ha0 hb0 hnot hc_eq
    have hms : (w, s(a, b)) ∈ monoStars C' := mem_monoStars.mpr ⟨a, b, hwa, hwb, hab, rfl, hc_eq⟩
    exact hnot (hopp_unique w s(a, b) hms hw0 (by simp [ha0.symm, hb0.symm]))
  -- Count edges among R = {k5e12, k5e23, k5e24, k5e34} whose partner is incident to 0
  obtain ⟨x₀, y₀, h0x, h0y, hxy₀, rfl, hc0⟩ := mem_monoStars.mp hr0'
  let e0x : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(0, x₀), h0x⟩
  let e0y : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(0, y₀), h0y⟩
  let R : Finset (⊤ : SimpleGraph (Fin 5)).edgeSet := {k5e12, k5e23, k5e24, k5e34}
  let E0 : Finset (⊤ : SimpleGraph (Fin 5)).edgeSet :=
    {k5e01, k5e02, k5e03, k5e04} \ {e0x, e0y}
  have he0_sub : {e0x, e0y} ⊆ ({k5e01, k5e02, k5e03, k5e04} : Finset _) := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · fin_cases x₀
      · exact absurd rfl h0x
      · simp [e0x, k5e01]
      · simp [e0x, k5e02]
      · simp [e0x, k5e03]
      · simp [e0x, k5e04]
    · rw [Finset.mem_singleton.mp he']
      fin_cases y₀
      · exact absurd rfl h0y
      · simp [e0y, k5e01]
      · simp [e0y, k5e02]
      · simp [e0y, k5e03]
      · simp [e0y, k5e04]
  have hE0_card : E0.card = 2 := by
    have hc4 : ({k5e01, k5e02, k5e03, k5e04} : Finset _).card = 4 := by
      rw [Finset.card_insert_of_notMem (by decide),
        Finset.card_insert_of_notMem (by decide),
        Finset.card_pair (by decide)]
    have hc2 : ({e0x, e0y} : Finset _).card = 2 :=
      Finset.card_pair (edge_ne_of_pair h0x h0y (by simp [hxy₀, h0y]))
    rw [Finset.card_sdiff_of_subset he0_sub, hc4, hc2]
  -- If no two edges in R share a color, every edge in R must pair with an edge in E0!
  have hex_pair_R : ∃ ea ∈ R, ∃ eb ∈ R, ea ≠ eb ∧ C' ea = C' eb := by
    by_contra hno_R
    push Not at hno_R
    have hR_to_E0 : R.image C' ⊆ E0.image C' := by
      intro κ hκ
      obtain ⟨er, her, rfl⟩ := Finset.mem_image.mp hκ
      obtain ⟨w, hw_ne, hw_col⟩ := exists_partner h2' er
      have hw_not_R : w ∉ R := fun hwR ↦ hno_R w hwR er her hw_ne hw_col
      have hw_not_13_14 : w ≠ k5e13 ∧ w ≠ k5e14 := by
        constructor
        · rintro rfl
          have her_ne14 : er ≠ k5e14 := fun h ↦
            (by decide : k5e14 ∉ ({k5e12, k5e23, k5e24, k5e34} : Finset _)) (h ▸ her)
          exact no_three_same_color h2' (by decide) hc13_14 hw_col hw_ne.symm her_ne14
        · rintro rfl
          have her_ne13 : er ≠ k5e13 := fun h ↦
            (by decide : k5e13 ∉ ({k5e12, k5e23, k5e24, k5e34} : Finset _)) (h ▸ her)
          exact no_three_same_color h2' (by decide) hc13_14.symm hw_col hw_ne.symm her_ne13
      have hw_not_0xy : w ≠ e0x ∧ w ≠ e0y := by
        have her_not_E04 : er ∉ ({k5e01, k5e02, k5e03, k5e04} : Finset _) := by
          have hm : er ∈ ({k5e12, k5e23, k5e24, k5e34} : Finset _) := her
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · decide
          · decide
          · decide
          · decide
        have her_not_0xy : er ≠ e0x ∧ er ≠ e0y :=
          ⟨fun h ↦ her_not_E04 (he0_sub (by simp [h])),
           fun h ↦ her_not_E04 (he0_sub (by simp [h]))⟩
        constructor
        · rintro rfl
          exact no_three_same_color h2' (edge_ne_of_pair h0x h0y (by simp [hxy₀, h0y])) hc0
            hw_col her_not_0xy.1 her_not_0xy.2
        · rintro rfl
          exact no_three_same_color h2' (edge_ne_of_pair h0y h0x (by simp [hxy₀.symm, h0x]))
            hc0.symm hw_col her_not_0xy.2 her_not_0xy.1
      have hw_E0 : w ∈ E0 := by
        refine Finset.mem_sdiff.mpr ⟨?_, by simp [hw_not_0xy.1, hw_not_0xy.2]⟩
        rcases k5_edge_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        · simp
        · exact absurd (by simp [R]) hw_not_R
        · exact absurd rfl hw_not_13_14.1
        · exact absurd rfl hw_not_13_14.2
        · exact absurd (by simp [R]) hw_not_R
        · exact absurd (by simp [R]) hw_not_R
        · exact absurd (by simp [R]) hw_not_R
      have hmem_img : C' w ∈ E0.image C' := Finset.mem_image_of_mem C' hw_E0
      rwa [hw_col] at hmem_img
    have hinj_R : Set.InjOn C' (R : Set (⊤ : SimpleGraph (Fin 5)).edgeSet) :=
      fun e₁ he₁ e₂ he₂ hc_eq ↦ by
      by_contra hne'
      exact hno_R e₁ he₁ e₂ he₂ hne' hc_eq
    have hR_card : R.card = 4 := by
      dsimp only [R]
      rw [Finset.card_insert_of_notMem (by decide),
        Finset.card_insert_of_notMem (by decide),
        Finset.card_pair (by decide)]
    have hle := (Finset.card_image_of_injOn hinj_R).symm.le.trans
      ((Finset.card_le_card hR_to_E0).trans Finset.card_image_le)
    rw [hR_card, hE0_card] at hle
    omega
  obtain ⟨ea, hea, eb, heb, heab_ne, heab_col⟩ := hex_pair_R
  have hswap : ∀ {u v : Fin 5} (huv : u ≠ v),
      C' ⟨s(v, u), huv.symm⟩ = C' ⟨s(u, v), huv⟩ :=
    fun huv ↦ congrArg C' (Subtype.ext Sym2.eq_swap)
  have href_12_23 : C' k5e12 ≠ C' k5e23 := fun h ↦
    hrefute_opp_star 2 1 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      ((hswap (by decide : (1 : Fin 5) ≠ 2)).trans h)
  have href_12_24 : C' k5e12 ≠ C' k5e24 := fun h ↦
    hrefute_opp_star 2 1 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      ((hswap (by decide : (1 : Fin 5) ≠ 2)).trans h)
  have href_23_24 : C' k5e23 ≠ C' k5e24 := fun h ↦
    hrefute_opp_star 2 3 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h
  have href_23_34 : C' k5e23 ≠ C' k5e34 := fun h ↦
    hrefute_opp_star 3 2 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      ((hswap (by decide : (2 : Fin 5) ≠ 3)).trans h)
  have href_24_34 : C' k5e24 ≠ C' k5e34 := fun h ↦
    hrefute_opp_star 4 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      ((hswap (by decide : (2 : Fin 5) ≠ 4)).trans
        (h.trans (hswap (by decide : (3 : Fin 5) ≠ 4)).symm))
  have hc12_34 : C' k5e12 = C' k5e34 := by
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hea heb
    rcases hea with rfl | rfl | rfl | rfl
    · rcases heb with rfl | rfl | rfl | rfl
      · exact absurd rfl heab_ne
      · exact absurd heab_col href_12_23
      · exact absurd heab_col href_12_24
      · exact heab_col
    · rcases heb with rfl | rfl | rfl | rfl
      · exact absurd heab_col.symm href_12_23
      · exact absurd rfl heab_ne
      · exact absurd heab_col href_23_24
      · exact absurd heab_col href_23_34
    · rcases heb with rfl | rfl | rfl | rfl
      · exact absurd heab_col.symm href_12_24
      · exact absurd heab_col.symm href_23_24
      · exact absurd rfl heab_ne
      · exact absurd heab_col href_24_34
    · rcases heb with rfl | rfl | rfl | rfl
      · exact heab_col.symm
      · exact absurd heab_col.symm href_23_34
      · exact absurd heab_col.symm href_24_34
      · exact absurd rfl heab_ne
  exact forbid_k5_pattern1 β (hf'.ne (by decide : (3 : Fin 5) ≠ 4))
    ⟨by simpa [C', k5e12, k5e34] using hc12_34,
     by simpa [C', k5e13, k5e14] using hc13_14⟩

/-- **Exclusion of $k = 2$ monochromatic stars (Section 3.3)**: in a coloring of $K_5$ of color
type `(2, 2, 2, 2, 2)` induced by $\psi_\beta$, the number of monochromatic copies of $K_{1,2}$
cannot equal `2`. -/
theorem card_monoStars_ne_two (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2) :
    (monoStars (inducedPsiLabeling β f hf)).card ≠ 2 := by
  intro hk2
  set C := inducedPsiLabeling β f hf
  obtain ⟨st₁, st₂, hst_ne, hst_eq⟩ := Finset.card_eq_two.mp hk2
  rcases st₁ with ⟨u, ru⟩
  rcases st₂ with ⟨v, rv⟩
  have hu_mem : (u, ru) ∈ monoStars C := hst_eq ▸ Finset.mem_insert_self _ _
  have hv_mem : (v, rv) ∈ monoStars C :=
    hst_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have huv : u ≠ v := fun h ↦ by
    subst h
    exact hst_ne (Prod.ext rfl (core_unique_of_colorType_22222 β f hf h2 hu_mem hv_mem))
  have hsum_u : 1 + rootStarCount C u + oppStarCount C u = (monoStars C).card :=
    one_add_rootStarCount_add_oppStarCount β f hf h2 hu_mem
  have ht_u : oppStarCount C u ≠ 1 := oppStarCount_ne_one β f hf h2 hu_mem
  have hs_u_pos : 0 < rootStarCount C u := by omega
  obtain ⟨⟨w₁, rw₁⟩, hw₁_mem⟩ := Finset.card_pos.mp hs_u_pos
  obtain ⟨hw₁_ms, hu_in_rw₁⟩ := Finset.mem_filter.mp hw₁_mem
  have hw₁_cases : (w₁, rw₁) = (u, ru) ∨ (w₁, rw₁) = (v, rv) := by
    simpa [hst_eq] using hw₁_ms
  have hu_in_rv : u ∈ rv := by
    rcases hw₁_cases with heq | heq
    · exact absurd (Prod.mk.inj heq).2.symm (fun hr ↦ core_notMem_roots hu_mem (hr ▸ hu_in_rw₁))
    · exact (Prod.mk.inj heq).2 ▸ hu_in_rw₁
  have hsum_v : 1 + rootStarCount C v + oppStarCount C v = (monoStars C).card :=
    one_add_rootStarCount_add_oppStarCount β f hf h2 hv_mem
  have ht_v : oppStarCount C v ≠ 1 := oppStarCount_ne_one β f hf h2 hv_mem
  have hs_v_pos : 0 < rootStarCount C v := by omega
  obtain ⟨⟨w₂, rw₂⟩, hw₂_mem⟩ := Finset.card_pos.mp hs_v_pos
  obtain ⟨hw₂_ms, hv_in_rw₂⟩ := Finset.mem_filter.mp hw₂_mem
  have hw₂_cases : (w₂, rw₂) = (u, ru) ∨ (w₂, rw₂) = (v, rv) := by
    simpa [hst_eq] using hw₂_ms
  have hv_in_ru : v ∈ ru := by
    rcases hw₂_cases with heq | heq
    · exact (Prod.mk.inj heq).2 ▸ hv_in_rw₂
    · exact absurd (Prod.mk.inj heq).2.symm (fun hr ↦ core_notMem_roots hv_mem (hr ▸ hv_in_rw₂))
  exact not_mutual_roots h2 huv hu_mem hv_mem hv_in_ru hu_in_rv

/-- **Claim 3.4 (`claim:No11`)**: when a `(2, 2, 2, 2, 2)` coloring of $K_5$ under $\psi_\beta$
has `3` monochromatic copies of $K_{1,2}$, each core vertex has associated vector `(2, 0)` or
`(0, 2)`, and there is a unique core vertex with associated vector `(2, 0)`. -/
theorem existsUnique_core_specialVec_two_zero (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h2 : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2)
    (hk3 : (monoStars (inducedPsiLabeling β f hf)).card = 3) :
    (∀ v : Fin 5, (∃ r, (v, r) ∈ monoStars (inducedPsiLabeling β f hf)) →
      specialVec (inducedPsiLabeling β f hf) v = (2, 0) ∨
        specialVec (inducedPsiLabeling β f hf) v = (0, 2)) ∧
    ∃! v : Fin 5, (∃ r, (v, r) ∈ monoStars (inducedPsiLabeling β f hf)) ∧
      specialVec (inducedPsiLabeling β f hf) v = (2, 0) := by
  set C := inducedPsiLabeling β f hf
  have hvec_dich : ∀ v : Fin 5, (∃ r, (v, r) ∈ monoStars C) →
      specialVec C v = (2, 0) ∨ specialVec C v = (0, 2) := by
    intro v ⟨r, hr⟩
    have hsum : 1 + rootStarCount C v + oppStarCount C v = (monoStars C).card :=
      one_add_rootStarCount_add_oppStarCount β f hf h2 hr
    have hs_le : rootStarCount C v ≤ 2 := rootStarCount_le_two_of_core β f hf h2 hr
    have ht_ne : oppStarCount C v ≠ 1 := oppStarCount_ne_one β f hf h2 hr
    rw [hk3] at hsum
    by_cases ht0 : oppStarCount C v = 0
    · left
      have hs2 : rootStarCount C v = 2 := by omega
      exact Prod.ext hs2 ht0
    · right
      have ht2 : oppStarCount C v = 2 := by omega
      have hs0 : rootStarCount C v = 0 := by omega
      exact Prod.ext hs0 ht2
  have huniq_20 : ∀ u v : Fin 5,
      ((∃ r, (u, r) ∈ monoStars C) ∧ specialVec C u = (2, 0)) →
      ((∃ r, (v, r) ∈ monoStars C) ∧ specialVec C v = (2, 0)) → u = v := by
    rintro u v ⟨⟨ru, hru⟩, hvec_u⟩ ⟨⟨rv, hrv⟩, hvec_v⟩
    by_contra huv
    have ht_u : oppStarCount C u = 0 := (Prod.mk.inj hvec_u).2
    have ht_v : oppStarCount C v = 0 := (Prod.mk.inj hvec_v).2
    have hu_in_rv : u ∈ rv := by
      by_contra hnot
      have hpos : 0 < oppStarCount C u := Finset.card_pos.mpr
        ⟨(v, rv), Finset.mem_filter.mpr ⟨hrv, Ne.symm huv, hnot⟩⟩
      omega
    have hv_in_ru : v ∈ ru := by
      by_contra hnot
      have hpos : 0 < oppStarCount C v := Finset.card_pos.mpr
        ⟨(u, ru), Finset.mem_filter.mpr ⟨hru, huv, hnot⟩⟩
      omega
    exact not_mutual_roots h2 huv hru hrv hv_in_ru hu_in_rv
  have hex_20 : ∃ v : Fin 5, (∃ r, (v, r) ∈ monoStars C) ∧ specialVec C v = (2, 0) := by
    by_contra hall_not
    push Not at hall_not
    obtain ⟨⟨v₁, r₁⟩, ⟨v₂, r₂⟩, ⟨v₃, r₃⟩, h12_p, h13_p, h23_p, hms_eq3⟩ :=
      Finset.card_eq_three.mp hk3
    have hr₁ : (v₁, r₁) ∈ monoStars C := hms_eq3 ▸ by simp
    have hr₂ : (v₂, r₂) ∈ monoStars C := hms_eq3 ▸ by simp
    have hr₃ : (v₃, r₃) ∈ monoStars C := hms_eq3 ▸ by simp
    have hv12 : v₁ ≠ v₂ := fun h ↦ by
      subst h
      exact h12_p (Prod.ext rfl (core_unique_of_colorType_22222 β f hf h2 hr₁ hr₂))
    have hv13 : v₁ ≠ v₃ := fun h ↦ by
      subst h
      exact h13_p (Prod.ext rfl (core_unique_of_colorType_22222 β f hf h2 hr₁ hr₃))
    have hv23 : v₂ ≠ v₃ := fun h ↦ by
      subst h
      exact h23_p (Prod.ext rfl (core_unique_of_colorType_22222 β f hf h2 hr₂ hr₃))
    have hs_zero : ∀ w ∈ ({v₁, v₂, v₃} : Finset (Fin 5)), rootStarCount C w = 0 := by
      intro w hw
      have hex_r : ∃ r, (w, r) ∈ monoStars C := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨r₁, hr₁⟩
        · exact ⟨r₂, hr₂⟩
        · exact ⟨r₃, hr₃⟩
      rcases hvec_dich w hex_r with h20 | h02
      · exact absurd h20 (hall_not w hex_r)
      · exact (Prod.mk.inj h02).1
    have hrem2_card : ((Finset.univ : Finset (Fin 5)) \ {v₁, v₂, v₃}).card = 2 := by
      have hc3 : ({v₁, v₂, v₃} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hv12, hv13]), Finset.card_pair hv23]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hc3]
    obtain ⟨v₄, v₅, hv45, hv45_eq⟩ := Finset.card_eq_two.mp hrem2_card
    have hsurj : ∀ w : Fin 5, w = v₁ ∨ w = v₂ ∨ w = v₃ ∨ w = v₄ ∨ w = v₅ := by
      intro w
      by_cases hw3 : w ∈ ({v₁, v₂, v₃} : Finset (Fin 5))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw3
        rcases hw3 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · have hw2 : w ∈ ({v₄, v₅} : Finset (Fin 5)) :=
          hv45_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw3⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
        rcases hw2 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    let σ := permOfSurj5 v₁ v₂ v₃ v₄ v₅ hsurj
    let f' := f ∘ σ
    have hf' : Function.Injective f' := hf.comp σ.injective
    set C' := inducedPsiLabeling β f' hf'
    have h2' : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
        (Finset.univ.filter (fun e' ↦ C' e' = C' e)).card = 2 :=
      colorType_22222_comp_perm β f hf σ h2
    have hσ0 : σ 0 = v₁ := rfl
    have hσ1 : σ 1 = v₂ := rfl
    have hσ2 : σ 2 = v₃ := rfl
    have hσ3 : σ 3 = v₄ := rfl
    have hσ4 : σ 4 = v₅ := rfl
    have hnot_root_012 : ∀ u ∈ ({0, 1, 2} : Finset (Fin 5)),
        ∀ (w : Fin 5) (rw' : Sym2 (Fin 5)), (w, rw') ∈ monoStars C' → u ∉ rw' := by
      intro u hu w rw' hms hu_in
      have hms_orig : (σ w, rw'.map σ) ∈ monoStars C :=
        (mem_monoStars_comp_perm β f hf σ).mp hms
      have hσu_in3 : σ u ∈ ({v₁, v₂, v₃} : Finset (Fin 5)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · simp [hσ0]
        · simp [hσ1]
        · simp [hσ2]
      have hpos : 0 < rootStarCount C (σ u) := Finset.card_pos.mpr
        ⟨(σ w, rw'.map σ), Finset.mem_filter.mpr ⟨hms_orig, Sym2.mem_map.mpr ⟨u, hu_in, rfl⟩⟩⟩
      have hz := hs_zero (σ u) hσu_in3
      omega
    have hroots_eq_34 : ∀ (w : Fin 5) (rw' : Sym2 (Fin 5)),
        (w, rw') ∈ monoStars C' → rw' = s(3, 4) := by
      intro w rw' hms
      obtain ⟨x, y, _, _, hxy, rfl, _⟩ := mem_monoStars.mp hms
      have hx34 : x = 3 ∨ x = 4 := by
        have hx0 := hnot_root_012 0 (by simp) w s(x, y) hms
        have hx1 := hnot_root_012 1 (by simp) w s(x, y) hms
        have hx2 := hnot_root_012 2 (by simp) w s(x, y) hms
        fin_cases x
        · exact absurd (by simp) hx0
        · exact absurd (by simp) hx1
        · exact absurd (by simp) hx2
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hy34 : y = 3 ∨ y = 4 := by
        have hy0 := hnot_root_012 0 (by simp) w s(x, y) hms
        have hy1 := hnot_root_012 1 (by simp) w s(x, y) hms
        have hy2 := hnot_root_012 2 (by simp) w s(x, y) hms
        fin_cases y
        · exact absurd (by simp) hy0
        · exact absurd (by simp) hy1
        · exact absurd (by simp) hy2
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hx34 with rfl | rfl
      · rcases hy34 with rfl | rfl
        · exact absurd rfl hxy
        · rfl
      · rcases hy34 with rfl | rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hxy
    have hms0 : (0, s(3, 4)) ∈ monoStars C' := by
      have hm : (0, r₁.map σ.symm) ∈ monoStars C' := by
        refine (mem_monoStars_comp_perm β f hf σ).mpr ?_
        have hrr : (r₁.map σ.symm).map σ = r₁ := by
          rw [Sym2.map_map]
          simp
        rw [hσ0, hrr]
        exact hr₁
      rwa [hroots_eq_34 0 _ hm] at hm
    have hms1 : (1, s(3, 4)) ∈ monoStars C' := by
      have hm : (1, r₂.map σ.symm) ∈ monoStars C' := by
        refine (mem_monoStars_comp_perm β f hf σ).mpr ?_
        have hrr : (r₂.map σ.symm).map σ = r₂ := by
          rw [Sym2.map_map]
          simp
        rw [hσ1, hrr]
        exact hr₂
      rwa [hroots_eq_34 1 _ hm] at hm
    have hms2 : (2, s(3, 4)) ∈ monoStars C' := by
      have hm : (2, r₃.map σ.symm) ∈ monoStars C' := by
        refine (mem_monoStars_comp_perm β f hf σ).mpr ?_
        have hrr : (r₃.map σ.symm).map σ = r₃ := by
          rw [Sym2.map_map]
          simp
        rw [hσ2, hrr]
        exact hr₃
      rwa [hroots_eq_34 2 _ hm] at hm
    have hextract_34 : ∀ u : Fin 5, (h3 : u ≠ 3) → (h4 : u ≠ 4) →
        (u, s(3, 4)) ∈ monoStars C' →
        C' ⟨s(u, 3), h3⟩ = C' ⟨s(u, 4), h4⟩ := by
      intro u h3 h4 hms
      obtain ⟨x, y, hux, huy, hxy, hpair, hc_xy⟩ := mem_monoStars.mp hms
      rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc_xy
      · exact hc_xy.symm
    have hc03_04 : C' k5e03 = C' k5e04 := hextract_34 0 (by decide) (by decide) hms0
    have hc13_14 : C' k5e13 = C' k5e14 := hextract_34 1 (by decide) (by decide) hms1
    have hc23_24 : C' k5e23 = C' k5e24 := hextract_34 2 (by decide) (by decide) hms2
    have hswap : ∀ {u v : Fin 5} (huv : u ≠ v),
        C' ⟨s(v, u), huv.symm⟩ = C' ⟨s(u, v), huv⟩ :=
      fun huv ↦ congrArg C' (Subtype.ext Sym2.eq_swap)
    have href_tri : ∀ (u a b : Fin 5) (hua : u ≠ a) (hub : u ≠ b),
        a ≠ b → s(a, b) ≠ s(3, 4) → C' ⟨s(u, a), hua⟩ = C' ⟨s(u, b), hub⟩ → False := by
      intro u a b hua hub hab hne_34 hc_eq
      exact hne_34 (hroots_eq_34 u s(a, b) (mem_monoStars.mpr ⟨a, b, hua, hub, hab, rfl, hc_eq⟩))
    have hc01_eq_34 : C' k5e01 = C' k5e34 := by
      obtain ⟨w, hw_ne, hw_col⟩ := exists_partner h2' k5e01
      rcases k5_edge_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hw_ne
      · exact absurd hw_col.symm (href_tri 0 1 2 (by decide) (by decide) (by decide) (by decide))
      · exact False.elim
          (no_three_same_color h2' (by decide) hc03_04 hw_col (by decide) (by decide))
      · exact False.elim
          (no_three_same_color h2' (by decide) hc03_04.symm hw_col (by decide) (by decide))
      · exact absurd ((hswap (by decide : (0 : Fin 5) ≠ 1)).trans hw_col.symm)
          (href_tri 1 0 2 (by decide) (by decide) (by decide) (by decide))
      · exact False.elim
          (no_three_same_color h2' (by decide) hc13_14 hw_col (by decide) (by decide))
      · exact False.elim
          (no_three_same_color h2' (by decide) hc13_14.symm hw_col (by decide) (by decide))
      · exact False.elim
          (no_three_same_color h2' (by decide) hc23_24 hw_col (by decide) (by decide))
      · exact False.elim
          (no_three_same_color h2' (by decide) hc23_24.symm hw_col (by decide) (by decide))
      · exact hw_col.symm
    have hc02_eq_34 : C' k5e02 = C' k5e34 := by
      obtain ⟨w, hw_ne, hw_col⟩ := exists_partner h2' k5e02
      rcases k5_edge_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hw_col (href_tri 0 1 2 (by decide) (by decide) (by decide) (by decide))
      · exact absurd rfl hw_ne
      · exact False.elim
          (no_three_same_color h2' (by decide) hc03_04 hw_col (by decide) (by decide))
      · exact False.elim
          (no_three_same_color h2' (by decide) hc03_04.symm hw_col (by decide) (by decide))
      · exact absurd ((hswap (by decide : (0 : Fin 5) ≠ 2)).trans
            (hw_col.symm.trans (hswap (by decide : (1 : Fin 5) ≠ 2)).symm))
          (href_tri 2 0 1 (by decide) (by decide) (by decide) (by decide))
      · exact False.elim
          (no_three_same_color h2' (by decide) hc13_14 hw_col (by decide) (by decide))
      · exact False.elim
          (no_three_same_color h2' (by decide) hc13_14.symm hw_col (by decide) (by decide))
      · exact False.elim
          (no_three_same_color h2' (by decide) hc23_24 hw_col (by decide) (by decide))
      · exact False.elim
          (no_three_same_color h2' (by decide) hc23_24.symm hw_col (by decide) (by decide))
      · exact hw_col.symm
    exact href_tri 0 1 2 (by decide) (by decide) (by decide) (by decide)
      (hc01_eq_34.trans hc02_eq_34.symm)
  obtain ⟨v₀, hv₀⟩ := hex_20
  exact ⟨hvec_dich, v₀, hv₀, fun y hy ↦ huniq_20 y v₀ hy hv₀⟩


end StarInvariants

end Papers.arxiv_2306_14682

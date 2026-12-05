module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehyun Lee, Melissa Keranen, "Uniformly
   resolvable decompositions of $K_v-I$ into $5$-stars", arXiv:2312.09371,
   https://arxiv.org/abs/2312.09371v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09371.StarBlocks

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-!
# Shared Almost $5$-Star Factor Blueprint and Master Verification Bridge

This module provides `AlmostFactorBlueprint` and its master verification theorem shared across
Section 3 (Lemmas 3.1–3.6) and Section 4 (Lemma 4.1) of Lee and Keranen (`arXiv:2312.09371v1`),
under standard Lean axioms:

- `Papers.arxiv_2312_09371.AlmostFactorBlueprint`: structured representation of pure, mixed,
  and prime `5`-stars plus isolated vertices / little prime star on `Fin g`.
- `Papers.arxiv_2312_09371.AlmostFactorBlueprint.exists_almostStarFactor`: derives
  `IsAlmostStarFactor 5 t`, forward-edge / no-wrap-around properties, difference multiplicity
  bounds `1 ≤ count ≤ 2` on `{1, ..., (g - 1) / 2}`, pure/prime label distinction, and mixed star
  counts.

## Source correspondence

- `main.tex` (`arXiv:2312.09371v1`), Section 3 (lines 163–715)
  and Section 4 (lines 725–858).

## Formalization Notes

None in this infrastructure module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_09371

open SimpleGraph

/-! ### `AlmostFactorBlueprint` and master verification theorem for Lemmas 3.1–3.6 -/

section Blueprint

/-- A structured pure/mixed/prime almost `5`-star factor on `Fin g` with `t` isolated vertices
(`0 ≤ t < 6`), encoding the exact output of Lemmas 3.1–3.6 and the exact input to Lemma 4.1
(`Part I`). There are `t % 2` mixed `5`-stars (`1` when `t` is odd, `0` when `t` is even), whose
leaves `0, 1, 2` carry pure labels and leaves `3, 4` carry prime labels. -/
structure AlmostFactorBlueprint (g t : ℕ) where
  /-- Lower bound `12 ≤ g` (`g ≥ 12` in all Section 3 families). -/
  twelve_le_g : 12 ≤ g
  /-- Residue bound `t < 6`. -/
  t_lt_six : t < 6
  /-- Congruence `g % 6 = t`. -/
  g_mod_six : g % 6 = t
  /-- Count of pure `5`-stars. -/
  nPure : ℕ
  /-- Count of prime `5`-stars. -/
  nPrime : ℕ
  /-- The pure `5`-stars. -/
  pureStars : Fin nPure → RawStar (Fin g) 5
  /-- Mixed `5`-stars (`1` when `t % 2 = 1`, `0` when `t % 2 = 0`; leaves `0..2` pure, `3..4`
  prime). -/
  mixedStars : Fin (t % 2) → RawStar (Fin g) 5
  /-- The prime `5`-stars. -/
  primeStars : Fin nPrime → RawStar (Fin g) 5
  /-- Strictly increasing enumeration `x₀ < x₁ < ... < x_{t-1}` of the `t` isolated vertices
  (with `x₀` serving as the center of the little prime `(t - 1)`-star when `1 ≤ t`). -/
  isoVerts : Fin t → Fin g
  /-- Strict monotonicity of `isoVerts`. -/
  iso_strictMono : StrictMono isoVerts
  /-- Total vertex count identity `6 * nPure + 6 * (t % 2) + 6 * nPrime + t = g`. -/
  card_eq : 6 * nPure + 6 * (t % 2) + 6 * nPrime + t = g
  /-- Pure edge count identity `5 * nPure + 3 * (t % 2) = (g - 1) / 2`. -/
  pure_edges_eq : 5 * nPure + 3 * (t % 2) = (g - 1) / 2
  /-- Injectivity of the combined vertex assignment across pure, mixed, prime stars, and `iso`. -/
  vertex_injective :
    Function.Injective
      (Sum.elim
        (fun p : Fin nPure × (Unit ⊕ Fin 5) ↦ (pureStars p.1).vertex p.2)
        (Sum.elim
          (fun p : Fin (t % 2) × (Unit ⊕ Fin 5) ↦ (mixedStars p.1).vertex p.2)
          (Sum.elim
            (fun p : Fin nPrime × (Unit ⊕ Fin 5) ↦ (primeStars p.1).vertex p.2)
            isoVerts)))
  /-- Every pure-star edge has `center < leaf`. -/
  pure_center_lt : ∀ a k, (pureStars a).center < (pureStars a).leaves k
  /-- Every mixed-star edge has `center < leaf`. -/
  mixed_center_lt : ∀ m k, (mixedStars m).center < (mixedStars m).leaves k
  /-- Every prime-star edge has `center < leaf`. -/
  prime_center_lt : ∀ b k, (primeStars b).center < (primeStars b).leaves k
  /-- Pure forward differences lie in `{1, ..., (g - 1) / 2}`. -/
  pure_diff_range :
    ∀ e : (Fin nPure × Fin 5) ⊕ (Fin (t % 2) × Fin 3),
      let d := Sum.elim
        (fun p : Fin nPure × Fin 5 ↦
          ((pureStars p.1).leaves p.2).val - ((pureStars p.1).center).val)
        (fun p : Fin (t % 2) × Fin 3 ↦
          ((mixedStars p.1).leaves ⟨p.2.val, by have := p.2.isLt; omega⟩).val -
            ((mixedStars p.1).center).val) e
      1 ≤ d ∧ d ≤ (g - 1) / 2
  /-- Pure forward differences are pairwise distinct. -/
  pure_diff_injective :
    Function.Injective
      (Sum.elim
        (fun p : Fin nPure × Fin 5 ↦
          ((pureStars p.1).leaves p.2).val - ((pureStars p.1).center).val)
        (fun p : Fin (t % 2) × Fin 3 ↦
          ((mixedStars p.1).leaves ⟨p.2.val, by have := p.2.isLt; omega⟩).val -
            ((mixedStars p.1).center).val))
  /-- Prime forward differences lie in `{1, ..., (g - 1) / 2}`. -/
  prime_diff_range :
    ∀ e : (Fin (t % 2) × Fin 2) ⊕ ((Fin nPrime × Fin 5) ⊕ Fin (t - 1)),
      let d := Sum.elim
        (fun p : Fin (t % 2) × Fin 2 ↦
          ((mixedStars p.1).leaves ⟨p.2.val + 3, by have := p.2.isLt; omega⟩).val -
            ((mixedStars p.1).center).val)
        (Sum.elim
          (fun p : Fin nPrime × Fin 5 ↦
            ((primeStars p.1).leaves p.2).val - ((primeStars p.1).center).val)
          (fun r : Fin (t - 1) ↦
            (isoVerts ⟨r.val + 1, by have := r.isLt; omega⟩).val -
              (isoVerts ⟨0, by have := r.isLt; omega⟩).val)) e
      1 ≤ d ∧ d ≤ (g - 1) / 2
  /-- Prime forward differences across `mixedStars`, `primeStars`, and `littleStar` are pairwise
  distinct. -/
  prime_diff_injective :
    Function.Injective
      (Sum.elim
        (fun p : Fin (t % 2) × Fin 2 ↦
          ((mixedStars p.1).leaves ⟨p.2.val + 3, by have := p.2.isLt; omega⟩).val -
            ((mixedStars p.1).center).val)
        (Sum.elim
          (fun p : Fin nPrime × Fin 5 ↦
            ((primeStars p.1).leaves p.2).val - ((primeStars p.1).center).val)
          (fun r : Fin (t - 1) ↦
            (isoVerts ⟨r.val + 1, by have := r.isLt; omega⟩).val -
              (isoVerts ⟨0, by have := r.isLt; omega⟩).val)))
  /-- Part I antipodal guard for lifted prime stars `p_i`: `6 * (l'_k - c') + 5 < 3 * g`. -/
  prime_lift_lt : ∀ b k,
    6 * (((primeStars b).leaves k).val - ((primeStars b).center).val) + 5 < 3 * g
  /-- Part I antipodal guard for the lifted little-star blocks `s*`: for every leaf `r` of
  the little star, `6 * (x_{r+1} - x_0) + (5 - r) < 3 * g`. -/
  little_lift_lt : ∀ r : Fin (t - 1),
    6 * ((isoVerts ⟨r.val + 1, by have := r.isLt; omega⟩).val -
      (isoVerts ⟨0, by have := r.isLt; omega⟩).val) + (5 - r.val) < 3 * g

/-- The index type of all `5`-stars in `B : AlmostFactorBlueprint g t`. -/
abbrev AlmostFactorBlueprint.StarIdx {g t : ℕ} (B : AlmostFactorBlueprint g t) : Type :=
  Fin B.nPure ⊕ (Fin (t % 2) ⊕ Fin B.nPrime)

/-- Combined `5`-star lookup on `B.StarIdx`. -/
def AlmostFactorBlueprint.starAt {g t : ℕ} (B : AlmostFactorBlueprint g t) :
    B.StarIdx → RawStar (Fin g) 5 :=
  Sum.elim B.pureStars (Sum.elim B.mixedStars B.primeStars)

theorem AlmostFactorBlueprint.starAt_def {g t : ℕ} (B : AlmostFactorBlueprint g t) :
    B.starAt = Sum.elim B.pureStars (Sum.elim B.mixedStars B.primeStars) := by
  rfl

@[simp]
theorem AlmostFactorBlueprint.starAt_pure {g t : ℕ} (B : AlmostFactorBlueprint g t)
    (a : Fin B.nPure) : B.starAt (.inl a) = B.pureStars a := by
  rfl

@[simp]
theorem AlmostFactorBlueprint.starAt_mixed {g t : ℕ} (B : AlmostFactorBlueprint g t)
    (m : Fin (t % 2)) : B.starAt (.inr (.inl m)) = B.mixedStars m := by
  rfl

@[simp]
theorem AlmostFactorBlueprint.starAt_prime {g t : ℕ} (B : AlmostFactorBlueprint g t)
    (b : Fin B.nPrime) : B.starAt (.inr (.inr b)) = B.primeStars b := by
  rfl

/-- In any `AlmostFactorBlueprint g t`, the combined vertex map from all `5`-stars and isolated
vertices is bijective onto `Fin g`. -/
theorem AlmostFactorBlueprint.vertex_bijective {g t : ℕ} (B : AlmostFactorBlueprint g t) :
    Function.Bijective
      (Sum.elim
        (fun p : B.StarIdx × (Unit ⊕ Fin 5) ↦ (B.starAt p.1).vertex p.2)
        B.isoVerts) := by
  let e : ((B.StarIdx × (Unit ⊕ Fin 5)) ⊕ Fin t) ≃
      ((Fin B.nPure × (Unit ⊕ Fin 5)) ⊕
        ((Fin (t % 2) × (Unit ⊕ Fin 5)) ⊕
          ((Fin B.nPrime × (Unit ⊕ Fin 5)) ⊕ Fin t))) :=
    { toFun := fun x ↦ match x with
        | .inl (.inl a, u) => .inl (a, u)
        | .inl (.inr (.inl m), u) => .inr (.inl (m, u))
        | .inl (.inr (.inr b), u) => .inr (.inr (.inl (b, u)))
        | .inr r => .inr (.inr (.inr r))
      invFun := fun y ↦ match y with
        | .inl (a, u) => .inl (.inl a, u)
        | .inr (.inl (m, u)) => .inl (.inr (.inl m), u)
        | .inr (.inr (.inl (b, u))) => .inl (.inr (.inr b), u)
        | .inr (.inr (.inr r)) => .inr r
      left_inv := by rintro (⟨a | (m | b), u⟩ | r) <;> rfl
      right_inv := by rintro (⟨a, u⟩ | ⟨m, u⟩ | ⟨b, u⟩ | r) <;> rfl }
  have hcomp :
      Sum.elim (fun p : B.StarIdx × (Unit ⊕ Fin 5) ↦ (B.starAt p.1).vertex p.2) B.isoVerts =
        (Sum.elim
          (fun p : Fin B.nPure × (Unit ⊕ Fin 5) ↦ (B.pureStars p.1).vertex p.2)
          (Sum.elim
            (fun p : Fin (t % 2) × (Unit ⊕ Fin 5) ↦ (B.mixedStars p.1).vertex p.2)
            (Sum.elim
              (fun p : Fin B.nPrime × (Unit ⊕ Fin 5) ↦ (B.primeStars p.1).vertex p.2)
              B.isoVerts))) ∘ e := by
    funext x
    rcases x with (⟨a | (m | b), u⟩ | r) <;> rfl
  have hinj : Function.Injective
      (Sum.elim (fun p : B.StarIdx × (Unit ⊕ Fin 5) ↦ (B.starAt p.1).vertex p.2) B.isoVerts) := by
    rw [hcomp]
    exact B.vertex_injective.comp e.injective
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hcard := B.card_eq
  omega

/-- Every pure forward difference `d ∈ {1, ..., (g - 1) / 2}` is hit by a pure edge of
`B : AlmostFactorBlueprint g t`. -/
theorem AlmostFactorBlueprint.exists_pure_diff {g t : ℕ} (B : AlmostFactorBlueprint g t)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ (g - 1) / 2) :
    ∃ e : (Fin B.nPure × Fin 5) ⊕ (Fin (t % 2) × Fin 3),
      Sum.elim
        (fun p : Fin B.nPure × Fin 5 ↦
          ((B.pureStars p.1).leaves p.2).val - ((B.pureStars p.1).center).val)
        (fun p : Fin (t % 2) × Fin 3 ↦
          ((B.mixedStars p.1).leaves ⟨p.2.val, by have := p.2.isLt; omega⟩).val -
            ((B.mixedStars p.1).center).val) e = d := by
  let diffFn : ((Fin B.nPure × Fin 5) ⊕ (Fin (t % 2) × Fin 3)) → ℕ :=
    Sum.elim
      (fun p : Fin B.nPure × Fin 5 ↦
        ((B.pureStars p.1).leaves p.2).val - ((B.pureStars p.1).center).val)
      (fun p : Fin (t % 2) × Fin 3 ↦
        ((B.mixedStars p.1).leaves ⟨p.2.val, by have := p.2.isLt; omega⟩).val -
          ((B.mixedStars p.1).center).val)
  let f : ((Fin B.nPure × Fin 5) ⊕ (Fin (t % 2) × Fin 3)) → Fin ((g - 1) / 2) :=
    fun e ↦ ⟨diffFn e - 1, by
      have hr := B.pure_diff_range e
      dsimp only [diffFn]
      omega⟩
  have hfinj : Function.Injective f := by
    intro e₁ e₂ h
    have hv := congrArg Fin.val h
    dsimp only [f] at hv
    have hr₁ : 1 ≤ diffFn e₁ ∧ diffFn e₁ ≤ (g - 1) / 2 := B.pure_diff_range e₁
    have hr₂ : 1 ≤ diffFn e₂ ∧ diffFn e₂ ≤ (g - 1) / 2 := B.pure_diff_range e₂
    exact B.pure_diff_injective (show diffFn e₁ = diffFn e₂ by omega)
  have hcard_eq :
      Fintype.card ((Fin B.nPure × Fin 5) ⊕ (Fin (t % 2) × Fin 3)) =
        Fintype.card (Fin ((g - 1) / 2)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := B.pure_edges_eq
    omega
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩
  obtain ⟨e, he⟩ := hbij.2 ⟨d - 1, by omega⟩
  have hev := congrArg Fin.val he
  dsimp only [f] at hev
  have hr := B.pure_diff_range e
  exact ⟨e, by dsimp only [diffFn] at hev; omega⟩

/-- Master bridge theorem: every `AlmostFactorBlueprint g t` yields an `IsAlmostStarFactor 5 t`
together with a pure/prime edge labeling satisfying all compiled properties in Lemmas 3.1–3.6. -/
theorem AlmostFactorBlueprint.exists_almostStarFactor {g t : ℕ} (B : AlmostFactorBlueprint g t) :
    ∃ (κ : Type) (_ : Fintype κ) (stars : κ → (completeGraph (Fin g)).Subgraph)
      (iso : Set (Fin g)) (littleStar : (completeGraph (Fin g)).Subgraph)
      (isPrime : Sym2 (Fin g) → Bool),
      let starEdges := ⋃ a, (stars a).edgeSet
      let allEdges := starEdges ∪ littleStar.edgeSet
      IsAlmostStarFactor 5 t stars iso littleStar ∧
      DistinguishesDifferences isPrime allEdges ∧
      (∀ e ∈ allEdges, IsForwardEdge e ∧ ¬ IsWrapAroundEdge e) ∧
      (∀ d, 1 ≤ d → d ≤ (g - 1) / 2 →
        1 ≤ {e ∈ starEdges | IsForwardEdge e ∧ sym2Diff e = d}.ncard ∧
        {e ∈ allEdges | IsForwardEdge e ∧ sym2Diff e = d}.ncard ≤ 2) ∧
      ({a : κ | IsMixedSubgraph isPrime (stars a)}.ncard = t % 2) ∧
      IsPrimeSubgraph isPrime littleStar := by
  classical
  have hbij := B.vertex_bijective
  have hadj_star : ∀ (idx : B.StarIdx) (k : Fin 5),
      (completeGraph (Fin g)).Adj (B.starAt idx).center ((B.starAt idx).leaves k) := by
    intro idx k
    rcases idx with a | (m | b)
    · exact ne_of_lt (B.pure_center_lt a k)
    · exact ne_of_lt (B.mixed_center_lt m k)
    · exact ne_of_lt (B.prime_center_lt b k)
  have hembed : ∀ idx : B.StarIdx, (B.starAt idx).IsEmbeddedIn (completeGraph (Fin g)) := by
    intro idx
    rw [RawStar.isEmbeddedIn_iff]
    refine ⟨fun x y hxy ↦ ?_, hadj_star idx⟩
    have h := hbij.1 (a₁ := .inl (idx, x)) (a₂ := .inl (idx, y)) hxy
    exact congrArg Prod.snd (Sum.inl.inj h)
  let stars : B.StarIdx → (completeGraph (Fin g)).Subgraph :=
    fun idx ↦ (B.starAt idx).toSubgraph (completeGraph (Fin g)) (hembed idx)
  let iso : Set (Fin g) := Set.range B.isoVerts
  let littleRaw : (h : 1 ≤ t) → RawStar (Fin g) (t - 1) := fun h ↦
    { center := B.isoVerts ⟨0, by omega⟩
      leaves := fun r ↦ B.isoVerts ⟨r.val + 1, by have := r.isLt; omega⟩ }
  have hlittleEmbed : ∀ h : 1 ≤ t, (littleRaw h).IsEmbeddedIn (completeGraph (Fin g)) := by
    intro h
    rw [RawStar.isEmbeddedIn_iff]
    refine ⟨?_, fun r ↦ ne_of_lt (B.iso_strictMono (by
      change (0 : ℕ) < r.val + 1
      omega))⟩
    intro x y hxy
    cases x with
    | inl u =>
      cases u
      cases y with
      | inl u' => cases u'; rfl
      | inr r =>
        rw [RawStar.vertex_inl, RawStar.vertex_inr] at hxy
        have hr := congrArg Fin.val (B.iso_strictMono.injective hxy)
        dsimp only at hr
        omega
    | inr r₁ =>
      cases y with
      | inl u =>
        cases u
        rw [RawStar.vertex_inr, RawStar.vertex_inl] at hxy
        have hr := congrArg Fin.val (B.iso_strictMono.injective hxy)
        dsimp only at hr
        omega
      | inr r₂ =>
        rw [RawStar.vertex_inr, RawStar.vertex_inr] at hxy
        have hr := congrArg Fin.val (B.iso_strictMono.injective hxy)
        dsimp only at hr
        exact congrArg Sum.inr (Fin.ext (by omega))
  let littleStar : (completeGraph (Fin g)).Subgraph :=
    if ht1 : 1 ≤ t then (littleRaw ht1).toSubgraph (completeGraph (Fin g)) (hlittleEmbed ht1)
    else ⊥
  let pureEdgeFn : ((Fin B.nPure × Fin 5) ⊕ (Fin (t % 2) × Fin 3)) → Sym2 (Fin g) :=
    Sum.elim
      (fun p ↦ s((B.pureStars p.1).center, (B.pureStars p.1).leaves p.2))
      (fun p ↦ s((B.mixedStars p.1).center,
        (B.mixedStars p.1).leaves ⟨p.2.val, by have := p.2.isLt; omega⟩))
  let primeEdgeFn : ((Fin (t % 2) × Fin 2) ⊕ ((Fin B.nPrime × Fin 5) ⊕ Fin (t - 1))) →
      Sym2 (Fin g) :=
    Sum.elim
      (fun p ↦ s((B.mixedStars p.1).center,
        (B.mixedStars p.1).leaves ⟨p.2.val + 3, by have := p.2.isLt; omega⟩))
      (Sum.elim
        (fun p ↦ s((B.primeStars p.1).center, (B.primeStars p.1).leaves p.2))
        (fun r ↦ s(B.isoVerts ⟨0, by have := r.isLt; omega⟩,
          B.isoVerts ⟨r.val + 1, by have := r.isLt; omega⟩)))
  let isPrime : Sym2 (Fin g) → Bool := fun e ↦ decide (e ∉ Set.range pureEdgeFn)
  have hall_inj : Function.Injective (Sum.elim pureEdgeFn primeEdgeFn) := by
    let leafTag : ((Fin B.nPure × Fin 5) ⊕ (Fin (t % 2) × Fin 3)) ⊕
        ((Fin (t % 2) × Fin 2) ⊕ ((Fin B.nPrime × Fin 5) ⊕ Fin (t - 1))) →
        (B.StarIdx × (Unit ⊕ Fin 5)) ⊕ Fin t
      | .inl (.inl (a, k)) => .inl (.inl a, .inr k)
      | .inl (.inr (m, k)) => .inl (.inr (.inl m), .inr ⟨k.val, by have := k.isLt; omega⟩)
      | .inr (.inl (m, k)) => .inl (.inr (.inl m), .inr ⟨k.val + 3, by have := k.isLt; omega⟩)
      | .inr (.inr (.inl (b, k))) => .inl (.inr (.inr b), .inr k)
      | .inr (.inr (.inr r)) => .inr ⟨r.val + 1, by have := r.isLt; omega⟩
    let centerVert : ((Fin B.nPure × Fin 5) ⊕ (Fin (t % 2) × Fin 3)) ⊕
        ((Fin (t % 2) × Fin 2) ⊕ ((Fin B.nPrime × Fin 5) ⊕ Fin (t - 1))) → Fin g
      | .inl (.inl (a, _)) => (B.pureStars a).center
      | .inl (.inr (m, _)) => (B.mixedStars m).center
      | .inr (.inl (m, _)) => (B.mixedStars m).center
      | .inr (.inr (.inl (b, _))) => (B.primeStars b).center
      | .inr (.inr (.inr r)) => B.isoVerts ⟨0, by have := r.isLt; omega⟩
    let leafVert := fun x ↦
      Sum.elim (fun p : B.StarIdx × (Unit ⊕ Fin 5) ↦ (B.starAt p.1).vertex p.2)
        B.isoVerts (leafTag x)
    have hcl_lt : ∀ x, centerVert x < leafVert x := by
      rintro ((⟨a, k⟩ | ⟨m, k⟩) | (⟨m, k⟩ | (⟨b, k⟩ | r)))
      · simpa [centerVert, leafVert, leafTag] using B.pure_center_lt a k
      · simpa [centerVert, leafVert, leafTag] using
          B.mixed_center_lt m ⟨k.val, by have := k.isLt; omega⟩
      · simpa [centerVert, leafVert, leafTag] using
          B.mixed_center_lt m ⟨k.val + 3, by have := k.isLt; omega⟩
      · simpa [centerVert, leafVert, leafTag] using B.prime_center_lt b k
      · simpa [centerVert, leafVert, leafTag] using
          B.iso_strictMono (by change (0 : ℕ) < r.val + 1; omega)
    have hedge_eq : ∀ x, Sum.elim pureEdgeFn primeEdgeFn x = s(centerVert x, leafVert x) := by
      rintro ((⟨a, k⟩ | ⟨m, k⟩) | (⟨m, k⟩ | (⟨b, k⟩ | r))) <;>
        simp [pureEdgeFn, primeEdgeFn, centerVert, leafVert, leafTag]
    intro x₁ x₂ hx
    rw [hedge_eq x₁, hedge_eq x₂, Sym2.eq_iff] at hx
    have hlw : leafVert x₁ = leafVert x₂ := by
      rcases hx with ⟨_, h⟩ | ⟨h₁, h₂⟩
      · exact h
      · exact absurd (lt_trans (hcl_lt x₁) (h₁ ▸ h₂ ▸ hcl_lt x₂)) (lt_irrefl _)
    have htag : leafTag x₁ = leafTag x₂ := hbij.1 hlw
    rcases x₁ with ((⟨a₁, k₁⟩ | ⟨m₁, k₁⟩) | (⟨m₁, k₁⟩ | (⟨b₁, k₁⟩ | r₁))) <;>
      rcases x₂ with ((⟨a₂, k₂⟩ | ⟨m₂, k₂⟩) | (⟨m₂, k₂⟩ | (⟨b₂, k₂⟩ | r₂))) <;>
      dsimp only [leafTag] at htag <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq,
        false_and] at htag
    · exact congrArg (Sum.inl ∘ Sum.inl) (Prod.ext (Fin.ext htag.1) (Fin.ext htag.2))
    · exact congrArg (Sum.inl ∘ Sum.inr) (Prod.ext (Fin.ext htag.1) (Fin.ext htag.2))
    · have := k₁.isLt; omega
    · have := k₂.isLt; omega
    · have hk : k₁.val = k₂.val := by have := htag.2; omega
      exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (Fin.ext htag.1) (Fin.ext hk))
    · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Prod.ext (Fin.ext htag.1) (Fin.ext htag.2))
    · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Fin.ext (by omega))
  have hstarEdges : (⋃ a, (stars a).edgeSet) =
      Set.range pureEdgeFn ∪
        Set.range (Sum.elim
          (fun p : Fin (t % 2) × Fin 2 ↦ s((B.mixedStars p.1).center,
            (B.mixedStars p.1).leaves ⟨p.2.val + 3, by have := p.2.isLt; omega⟩))
          (fun p : Fin B.nPrime × Fin 5 ↦
            s((B.primeStars p.1).center, (B.primeStars p.1).leaves p.2))) := by
    ext e
    simp only [Set.mem_iUnion, stars, RawStar.edgeSet_toSubgraph, Set.mem_union, Set.mem_range]
    constructor
    · rintro ⟨a | (m | b), k, rfl⟩
      · exact Or.inl ⟨.inl (a, k), by simp [pureEdgeFn]⟩
      · by_cases hk : k.val < 3
        · refine Or.inl ⟨.inr (m, ⟨k.val, hk⟩), ?_⟩
          simp [pureEdgeFn]
        · have hk5 := k.isLt
          refine Or.inr ⟨.inl (m, ⟨k.val - 3, by omega⟩), ?_⟩
          simp only [AlmostFactorBlueprint.starAt_mixed, Sum.elim_inl]
          congr 2
          ext
          dsimp only
          omega
      · exact Or.inr ⟨.inr (b, k), by simp⟩
    · rintro (⟨⟨a, k⟩ | ⟨m, k⟩, rfl⟩ | ⟨⟨m, k⟩ | ⟨b, k⟩, rfl⟩)
      · exact ⟨.inl a, k, by simp [pureEdgeFn]⟩
      · exact ⟨.inr (.inl m), ⟨k.val, by have := k.isLt; omega⟩, by simp [pureEdgeFn]⟩
      · exact ⟨.inr (.inl m), ⟨k.val + 3, by have := k.isLt; omega⟩, by simp⟩
      · exact ⟨.inr (.inr b), k, by simp⟩
  have hlittleEdges : littleStar.edgeSet =
      Set.range (fun r : Fin (t - 1) ↦
        s(B.isoVerts ⟨0, by have := r.isLt; omega⟩,
          B.isoVerts ⟨r.val + 1, by have := r.isLt; omega⟩)) := by
    dsimp [littleStar]
    split_ifs with ht1
    · rw [RawStar.edgeSet_toSubgraph]
    · ext e
      simp only [Subgraph.edgeSet_bot, Set.mem_empty_iff_false, Set.mem_range, false_iff]
      rintro ⟨r, -⟩
      have := r.isLt
      omega
  have hallEdges : (⋃ a, (stars a).edgeSet) ∪ littleStar.edgeSet =
      Set.range (Sum.elim pureEdgeFn primeEdgeFn) := by
    rw [hstarEdges, hlittleEdges]
    ext e
    simp only [Set.mem_union, Set.mem_range]
    constructor
    · rintro ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨r, rfl⟩)
      · exact ⟨.inl x, rfl⟩
      · rcases x with x | x
        · exact ⟨.inr (.inl x), rfl⟩
        · exact ⟨.inr (.inr (.inl x)), rfl⟩
      · exact ⟨.inr (.inr (.inr r)), rfl⟩
    · rintro ⟨x | (x | (x | r)), rfl⟩
      · exact Or.inl (Or.inl ⟨x, rfl⟩)
      · exact Or.inl (Or.inr ⟨.inl x, rfl⟩)
      · exact Or.inl (Or.inr ⟨.inr x, rfl⟩)
      · exact Or.inr ⟨r, rfl⟩
  let pureDiffFn : ((Fin B.nPure × Fin 5) ⊕ (Fin (t % 2) × Fin 3)) → ℕ :=
    Sum.elim
      (fun p ↦ ((B.pureStars p.1).leaves p.2).val - ((B.pureStars p.1).center).val)
      (fun p ↦ ((B.mixedStars p.1).leaves ⟨p.2.val, by have := p.2.isLt; omega⟩).val -
        ((B.mixedStars p.1).center).val)
  let primeDiffFn : ((Fin (t % 2) × Fin 2) ⊕ ((Fin B.nPrime × Fin 5) ⊕ Fin (t - 1))) → ℕ :=
    Sum.elim
      (fun p ↦ ((B.mixedStars p.1).leaves ⟨p.2.val + 3, by have := p.2.isLt; omega⟩).val -
        ((B.mixedStars p.1).center).val)
      (Sum.elim
        (fun p ↦ ((B.primeStars p.1).leaves p.2).val - ((B.primeStars p.1).center).val)
        (fun r ↦ (B.isoVerts ⟨r.val + 1, by have := r.isLt; omega⟩).val -
          (isoVerts B ⟨0, by have := r.isLt; omega⟩).val))
  have hspan_all : ∀ x,
      sym2Span (Sum.elim pureEdgeFn primeEdgeFn x) = Sum.elim pureDiffFn primeDiffFn x ∧
      1 ≤ Sum.elim pureDiffFn primeDiffFn x ∧
      Sum.elim pureDiffFn primeDiffFn x ≤ (g - 1) / 2 ∧
      ¬ (Sum.elim pureEdgeFn primeEdgeFn x).IsDiag := by
    have helper : ∀ {u w : Fin g}, u < w →
        sym2Span s(u, w) = w.val - u.val ∧ ¬ (s(u, w)).IsDiag := by
      intro u w huw
      refine ⟨?_, Sym2.mk_isDiag_iff.not.mpr (ne_of_lt huw)⟩
      rw [sym2Span_mk, finEdgeSpan_of_le (le_of_lt huw)]
    rintro (x | x)
    · have hrng := B.pure_diff_range x
      rcases x with ⟨a, k⟩ | ⟨m, k⟩
      · obtain ⟨hs, hnd⟩ := helper (B.pure_center_lt a k)
        exact ⟨hs, hrng.1, hrng.2, hnd⟩
      · obtain ⟨hs, hnd⟩ := helper (B.mixed_center_lt m ⟨k.val, by have := k.isLt; omega⟩)
        exact ⟨hs, hrng.1, hrng.2, hnd⟩
    · have hrng := B.prime_diff_range x
      rcases x with ⟨m, k⟩ | (⟨b, k⟩ | r)
      · obtain ⟨hs, hnd⟩ := helper (B.mixed_center_lt m ⟨k.val + 3, by have := k.isLt; omega⟩)
        exact ⟨hs, hrng.1, hrng.2, hnd⟩
      · obtain ⟨hs, hnd⟩ := helper (B.prime_center_lt b k)
        exact ⟨hs, hrng.1, hrng.2, hnd⟩
      · have hr_lt : (⟨0, by have := r.isLt; omega⟩ : Fin t) <
            ⟨r.val + 1, by have := r.isLt; omega⟩ := by
          change (0 : ℕ) < r.val + 1
          omega
        obtain ⟨hs, hnd⟩ := helper (B.iso_strictMono hr_lt)
        exact ⟨hs, hrng.1, hrng.2, hnd⟩
  have hdiff_all : ∀ x,
      IsForwardEdge (Sum.elim pureEdgeFn primeEdgeFn x) ∧
      ¬ IsWrapAroundEdge (Sum.elim pureEdgeFn primeEdgeFn x) ∧
      sym2Diff (Sum.elim pureEdgeFn primeEdgeFn x) = Sum.elim pureDiffFn primeDiffFn x := by
    intro x
    obtain ⟨hsp, _, hd2, hnd⟩ := hspan_all x
    have hle : Sum.elim pureDiffFn primeDiffFn x ≤ g - Sum.elim pureDiffFn primeDiffFn x := by
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [isForwardEdge_iff, hsp]
      exact ⟨hnd, hle⟩
    · rw [isWrapAroundEdge_iff, hsp]
      omega
    · cases hmk : Sum.elim pureEdgeFn primeEdgeFn x using Sym2.ind with
      | _ u w =>
        rw [hmk] at hsp
        rw [sym2Diff_mk, finEdgeDiff_def, ← sym2Span_mk, hsp, min_eq_left hle]
  have hisPrime_pure : ∀ x, isPrime (pureEdgeFn x) = false := by
    intro x
    simp only [isPrime, decide_eq_false_iff_not, Decidable.not_not]
    exact ⟨x, rfl⟩
  have hisPrime_prime : ∀ y, isPrime (primeEdgeFn y) = true := by
    intro y
    simp only [isPrime, decide_eq_true_eq]
    rintro ⟨x, hxy⟩
    exact Sum.inl_ne_inr (hall_inj (a₁ := .inl x) (a₂ := .inr y) hxy)
  refine ⟨B.StarIdx, inferInstance, stars, iso, littleStar, isPrime,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. IsAlmostStarFactor 5 t stars iso littleStar
  · rw [isAlmostStarFactor_iff]
    refine ⟨B.g_mod_six, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Set.ncard_eq_toFinset_card']
      have hcard_iso : (Set.range B.isoVerts).toFinset = Finset.univ.image B.isoVerts := by
        ext v
        simp
      rw [hcard_iso, Finset.card_image_of_injective _ B.iso_strictMono.injective, Finset.card_fin]
    · intro a b hab
      rw [Set.disjoint_left]
      intro v hva hvb
      rw [RawStar.verts_toSubgraph] at hva hvb
      obtain ⟨x, rfl⟩ := hva
      obtain ⟨y, hy⟩ := hvb
      have h := hbij.1 (a₁ := .inl (a, x)) (a₂ := .inl (b, y)) hy.symm
      exact hab (congrArg Prod.fst (Sum.inl.inj h))
    · ext v
      simp only [Set.mem_iUnion, stars, RawStar.verts_toSubgraph, Set.mem_range,
        Set.mem_compl_iff, iso]
      constructor
      · rintro ⟨idx, x, rfl⟩ ⟨r, hr⟩
        exact Sum.inl_ne_inr (hbij.1 (a₁ := .inl (idx, x)) (a₂ := .inr r) hr.symm)
      · intro hnot
        obtain ⟨⟨idx, x⟩ | r, rfl⟩ := hbij.2 v
        · exact ⟨idx, x, rfl⟩
        · exact absurd ⟨r, rfl⟩ hnot
    · intro idx
      exact ⟨(B.starAt idx).isoStarModel (completeGraph (Fin g)) (hembed idx)⟩
    · dsimp [littleStar, iso]
      split_ifs with ht1
      · rw [RawStar.verts_toSubgraph]
        ext v
        simp only [Set.mem_range]
        constructor
        · rintro ⟨⟨⟩ | r, rfl⟩
          · rw [RawStar.vertex_inl]
            exact ⟨⟨0, by omega⟩, rfl⟩
          · rw [RawStar.vertex_inr]
            exact ⟨⟨r.val + 1, by have := r.isLt; omega⟩, rfl⟩
        · rintro ⟨r, rfl⟩
          by_cases hr0 : r.val = 0
          · refine ⟨.inl (), ?_⟩
            rw [RawStar.vertex_inl]
            dsimp only [littleRaw]
            congr 1
            ext
            exact hr0.symm
          · refine ⟨.inr ⟨r.val - 1, by have := r.isLt; omega⟩, ?_⟩
            rw [RawStar.vertex_inr]
            dsimp only [littleRaw]
            congr 1
            ext
            dsimp only
            omega
      · simp only [Subgraph.verts_bot]
        ext v
        simp only [Set.mem_empty_iff_false, Set.mem_range, false_iff]
        rintro ⟨r, -⟩
        have := r.isLt
        omega
    · by_cases ht1 : 1 ≤ t
      · right
        have hls : littleStar =
            (littleRaw ht1).toSubgraph (completeGraph (Fin g)) (hlittleEmbed ht1) := by
          dsimp [littleStar]
          split_ifs
          rfl
        rw [hls]
        exact ⟨ht1, ⟨(littleRaw ht1).isoStarModel (completeGraph (Fin g)) (hlittleEmbed ht1)⟩⟩
      · left
        refine ⟨by omega, ?_⟩
        dsimp [littleStar]
        split_ifs
        rfl
  -- 2. DistinguishesDifferences isPrime allEdges
  · rw [distinguishesDifferences_iff, hallEdges]
    rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hne hdiff
    rw [(hdiff_all x₁).2.2, (hdiff_all x₂).2.2] at hdiff
    rcases x₁ with x₁ | y₁ <;> rcases x₂ with x₂ | y₂
    · exact absurd (congrArg (Sum.elim pureEdgeFn primeEdgeFn ∘ Sum.inl)
        (B.pure_diff_injective hdiff)) hne
    · simp [hisPrime_pure, hisPrime_prime]
    · simp [hisPrime_prime, hisPrime_pure]
    · exact absurd (congrArg (Sum.elim pureEdgeFn primeEdgeFn ∘ Sum.inr)
        (B.prime_diff_injective hdiff)) hne
  -- 3. No wrap-around edges
  · rw [hallEdges]
    rintro _ ⟨x, rfl⟩
    exact ⟨(hdiff_all x).1, (hdiff_all x).2.1⟩
  -- 4. Forward difference counts 1 ≤ count ≤ 2
  · intro d hd1 hd2
    constructor
    · obtain ⟨x, hx⟩ := B.exists_pure_diff hd1 hd2
      have hmem : pureEdgeFn x ∈
          {e ∈ ⋃ a, (stars a).edgeSet | IsForwardEdge e ∧ sym2Diff e = d} := by
        refine ⟨?_, (hdiff_all (.inl x)).1, ?_⟩
        · rw [hstarEdges]
          exact Or.inl ⟨x, rfl⟩
        · have hd := (hdiff_all (.inl x)).2.2
          simpa using hd.trans hx
      exact Nat.succ_le_of_lt ((Set.ncard_pos).mpr ⟨pureEdgeFn x, hmem⟩)
    · let S := {e ∈ (⋃ a, (stars a).edgeSet) ∪ littleStar.edgeSet |
        IsForwardEdge e ∧ sym2Diff e = d}
      have hsub : S ⊆ {e ∈ Set.range pureEdgeFn | sym2Diff e = d} ∪
          {e ∈ Set.range primeEdgeFn | sym2Diff e = d} := by
        rintro e ⟨he, -, hde⟩
        rw [hallEdges] at he
        obtain ⟨x | y, rfl⟩ := he
        · exact Or.inl ⟨⟨x, rfl⟩, hde⟩
        · exact Or.inr ⟨⟨y, rfl⟩, hde⟩
      have hc1 : {e ∈ Set.range pureEdgeFn | sym2Diff e = d}.ncard ≤ 1 := by
        rw [Set.ncard_le_one_iff]
        rintro _ _ ⟨⟨x₁, rfl⟩, hd₁⟩ ⟨⟨x₂, rfl⟩, hd₂⟩
        have h₁ := (hdiff_all (.inl x₁)).2.2
        have h₂ := (hdiff_all (.inl x₂)).2.2
        dsimp only [Sum.elim_inl] at h₁ h₂
        exact congrArg pureEdgeFn
          (B.pure_diff_injective ((h₁.symm.trans hd₁).trans (hd₂.symm.trans h₂)))
      have hc2 : {e ∈ Set.range primeEdgeFn | sym2Diff e = d}.ncard ≤ 1 := by
        rw [Set.ncard_le_one_iff]
        rintro _ _ ⟨⟨y₁, rfl⟩, hd₁⟩ ⟨⟨y₂, rfl⟩, hd₂⟩
        have h₁ := (hdiff_all (.inr y₁)).2.2
        have h₂ := (hdiff_all (.inr y₂)).2.2
        dsimp only [Sum.elim_inr] at h₁ h₂
        exact congrArg primeEdgeFn
          (B.prime_diff_injective ((h₁.symm.trans hd₁).trans (hd₂.symm.trans h₂)))
      calc S.ncard
        _ ≤ ({e ∈ Set.range pureEdgeFn | sym2Diff e = d} ∪
              {e ∈ Set.range primeEdgeFn | sym2Diff e = d}).ncard :=
          Set.ncard_le_ncard hsub
        _ ≤ {e ∈ Set.range pureEdgeFn | sym2Diff e = d}.ncard +
              {e ∈ Set.range primeEdgeFn | sym2Diff e = d}.ncard :=
          Set.ncard_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add hc1 hc2
        _ = 2 := rfl
  -- 5. Mixed star count = t % 2
  · have hmixed_iff : ∀ idx : B.StarIdx,
        IsMixedSubgraph isPrime (stars idx) ↔ ∃ m : Fin (t % 2), idx = .inr (.inl m) := by
      intro idx
      rw [isMixedSubgraph_iff]
      dsimp only [stars]
      rw [RawStar.edgeSet_toSubgraph]
      rcases idx with a | (m | b)
      · rw [AlmostFactorBlueprint.starAt_pure]
        constructor
        · rintro ⟨-, _, ⟨k, rfl⟩, htr⟩
          have hp := hisPrime_pure (.inl (a, k))
          dsimp only [pureEdgeFn, Sum.elim_inl] at hp
          rw [hp] at htr
          cases htr
        · rintro ⟨_, h⟩
          cases h
      · rw [AlmostFactorBlueprint.starAt_mixed]
        constructor
        · intro _
          exact ⟨m, rfl⟩
        · intro _
          refine ⟨⟨_, ⟨0, rfl⟩, hisPrime_pure (.inr (m, 0))⟩,
            ⟨_, ⟨3, rfl⟩, hisPrime_prime (.inl (m, 0))⟩⟩
      · rw [AlmostFactorBlueprint.starAt_prime]
        constructor
        · rintro ⟨⟨_, ⟨k, rfl⟩, hfl⟩, -⟩
          have hp := hisPrime_prime (.inr (.inl (b, k)))
          dsimp only [primeEdgeFn, Sum.elim_inr, Sum.elim_inl] at hp
          rw [hp] at hfl
          cases hfl
        · rintro ⟨_, h⟩
          cases h
    have hset_eq : {idx : B.StarIdx | IsMixedSubgraph isPrime (stars idx)} =
        Set.range (fun m : Fin (t % 2) ↦ (Sum.inr (.inl m) : B.StarIdx)) := by
      ext idx
      simp only [Set.mem_ofPred_eq, hmixed_iff, Set.mem_range]
      exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩, fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩⟩
    rw [hset_eq, Set.ncard_range_of_injective (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  -- 6. IsPrimeSubgraph isPrime littleStar
  · rw [isPrimeSubgraph_iff, hlittleEdges]
    rintro _ ⟨r, rfl⟩
    exact hisPrime_prime (.inr (.inr r))

/-- Constructs an `AlmostFactorBlueprint g t` by building `P₃` (`primeStars`) greedily via
`greedyPrimeStars` on the complement of the vertices used by `pureStars`, `mixedStars`, and
`isoVerts`, given an interval `[lo, hi]` bounding all unused vertices such that every non-`P₃`
prime difference exceeds `hi - lo`. -/
def AlmostFactorBlueprint.ofGreedy {g t : ℕ}
    (htwelve : 12 ≤ g) (ht_lt : t < 6) (hg_mod : g % 6 = t)
    (nPure nPrime : ℕ)
    (pureStars : Fin nPure → RawStar (Fin g) 5)
    (mixedStars : Fin (t % 2) → RawStar (Fin g) 5)
    (isoVerts : Fin t → Fin g)
    (hiso_mono : StrictMono isoVerts)
    (hcard : 6 * nPure + 6 * (t % 2) + 6 * nPrime + t = g)
    (hpure_edges : 5 * nPure + 3 * (t % 2) = (g - 1) / 2)
    (hused_inj : Function.Injective
      (Sum.elim
        (fun p : Fin nPure × (Unit ⊕ Fin 5) ↦ (pureStars p.1).vertex p.2)
        (Sum.elim
          (fun p : Fin (t % 2) × (Unit ⊕ Fin 5) ↦ (mixedStars p.1).vertex p.2)
          isoVerts)))
    (hpure_lt : ∀ a k, (pureStars a).center < (pureStars a).leaves k)
    (hmixed_lt : ∀ m k, (mixedStars m).center < (mixedStars m).leaves k)
    (hpure_range : ∀ e : (Fin nPure × Fin 5) ⊕ (Fin (t % 2) × Fin 3),
      let d := Sum.elim
        (fun p : Fin nPure × Fin 5 ↦
          ((pureStars p.1).leaves p.2).val - ((pureStars p.1).center).val)
        (fun p : Fin (t % 2) × Fin 3 ↦
          ((mixedStars p.1).leaves ⟨p.2.val, by have := p.2.isLt; omega⟩).val -
            ((mixedStars p.1).center).val) e
      1 ≤ d ∧ d ≤ (g - 1) / 2)
    (hpure_inj : Function.Injective
      (Sum.elim
        (fun p : Fin nPure × Fin 5 ↦
          ((pureStars p.1).leaves p.2).val - ((pureStars p.1).center).val)
        (fun p : Fin (t % 2) × Fin 3 ↦
          ((mixedStars p.1).leaves ⟨p.2.val, by have := p.2.isLt; omega⟩).val -
            ((mixedStars p.1).center).val)))
    (lo hi : ℕ) (hhi_lo : 6 * (hi - lo) + 5 < 3 * g)
    (hunused_bounds : ∀ v : Fin g,
      (∀ x, Sum.elim
        (fun p : Fin nPure × (Unit ⊕ Fin 5) ↦ (pureStars p.1).vertex p.2)
        (Sum.elim
          (fun p : Fin (t % 2) × (Unit ⊕ Fin 5) ↦ (mixedStars p.1).vertex p.2)
          isoVerts) x ≠ v) → lo ≤ v.val ∧ v.val ≤ hi)
    (hextra_range : ∀ y : (Fin (t % 2) × Fin 2) ⊕ Fin (t - 1),
      let d := Sum.elim
        (fun p : Fin (t % 2) × Fin 2 ↦
          ((mixedStars p.1).leaves ⟨p.2.val + 3, by have := p.2.isLt; omega⟩).val -
            ((mixedStars p.1).center).val)
        (fun r : Fin (t - 1) ↦
          (isoVerts ⟨r.val + 1, by have := r.isLt; omega⟩).val -
            (isoVerts ⟨0, by have := r.isLt; omega⟩).val) y
      hi - lo < d ∧ d ≤ (g - 1) / 2)
    (hextra_inj : Function.Injective
      (Sum.elim
        (fun p : Fin (t % 2) × Fin 2 ↦
          ((mixedStars p.1).leaves ⟨p.2.val + 3, by have := p.2.isLt; omega⟩).val -
            ((mixedStars p.1).center).val)
        (fun r : Fin (t - 1) ↦
          (isoVerts ⟨r.val + 1, by have := r.isLt; omega⟩).val -
            (isoVerts ⟨0, by have := r.isLt; omega⟩).val)))
    (hlittle_lift : ∀ r : Fin (t - 1),
      6 * ((isoVerts ⟨r.val + 1, by have := r.isLt; omega⟩).val -
        (isoVerts ⟨0, by have := r.isLt; omega⟩).val) + (5 - r.val) < 3 * g) :
    AlmostFactorBlueprint g t :=
  let usedFn := Sum.elim
    (fun p : Fin nPure × (Unit ⊕ Fin 5) ↦ (pureStars p.1).vertex p.2)
    (Sum.elim
      (fun p : Fin (t % 2) × (Unit ⊕ Fin 5) ↦ (mixedStars p.1).vertex p.2)
      isoVerts)
  let R : Finset (Fin g) := Finset.univ \ Finset.univ.image usedFn
  have hRcard : R.card = 6 * nPrime := by
    dsimp only [R]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hused_inj, Finset.card_univ]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    omega
  have hRbounds : ∀ v ∈ R, lo ≤ v.val ∧ v.val ≤ hi := by
    intro v hv
    apply hunused_bounds v
    intro x hxv
    simp only [R, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and] at hv
    exact hv ⟨x, hxv⟩
  { twelve_le_g := htwelve
    t_lt_six := ht_lt
    g_mod_six := hg_mod
    nPure := nPure
    nPrime := nPrime
    pureStars := pureStars
    mixedStars := mixedStars
    primeStars := greedyPrimeStars R hRcard
    isoVerts := isoVerts
    iso_strictMono := hiso_mono
    card_eq := hcard
    pure_edges_eq := hpure_edges
    vertex_injective := by
      have hnot_mem : ∀ x, usedFn x ∉ R := by
        intro x hx
        simp only [R, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and] at hx
        exact hx ⟨x, rfl⟩
      rintro (p₁ | (q₁ | (r₁ | s₁))) (p₂ | (q₂ | (r₂ | s₂))) h <;>
        dsimp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (Sum.inl.inj (hused_inj (a₁ := .inl p₁) (a₂ := .inl p₂) h))
      · exact absurd (hused_inj (a₁ := .inl p₁) (a₂ := .inr (.inl q₂)) h) Sum.inl_ne_inr
      · exact absurd
          (by dsimp [usedFn]; rw [h]; exact vertex_mem_greedyPrimeStars R hRcard r₂.1 r₂.2)
          (hnot_mem (.inl p₁))
      · exact absurd (hused_inj (a₁ := .inl p₁) (a₂ := .inr (.inr s₂)) h) Sum.inl_ne_inr
      · exact absurd (hused_inj (a₁ := .inr (.inl q₁)) (a₂ := .inl p₂) h) Sum.inr_ne_inl
      · exact congrArg (Sum.inr ∘ Sum.inl)
          (Sum.inl.inj (Sum.inr.inj (hused_inj (a₁ := .inr (.inl q₁)) (a₂ := .inr (.inl q₂)) h)))
      · exact absurd
          (by dsimp [usedFn]; rw [h]; exact vertex_mem_greedyPrimeStars R hRcard r₂.1 r₂.2)
          (hnot_mem (.inr (.inl q₁)))
      · exact absurd
          (Sum.inr.inj (hused_inj (a₁ := .inr (.inl q₁)) (a₂ := .inr (.inr s₂)) h)) Sum.inl_ne_inr
      · exact absurd
          (by dsimp [usedFn]; rw [← h]; exact vertex_mem_greedyPrimeStars R hRcard r₁.1 r₁.2)
          (hnot_mem (.inl p₂))
      · exact absurd
          (by dsimp [usedFn]; rw [← h]; exact vertex_mem_greedyPrimeStars R hRcard r₁.1 r₁.2)
          (hnot_mem (.inr (.inl q₂)))
      · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl)
          (injective_vertex_greedyPrimeStars R hRcard h)
      · exact absurd
          (by dsimp [usedFn]; rw [← h]; exact vertex_mem_greedyPrimeStars R hRcard r₁.1 r₁.2)
          (hnot_mem (.inr (.inr s₂)))
      · exact absurd (hused_inj (a₁ := .inr (.inr s₁)) (a₂ := .inl p₂) h) Sum.inr_ne_inl
      · exact absurd
          (Sum.inr.inj (hused_inj (a₁ := .inr (.inr s₁)) (a₂ := .inr (.inl q₂)) h)) Sum.inr_ne_inl
      · exact absurd
          (by dsimp [usedFn]; rw [h]; exact vertex_mem_greedyPrimeStars R hRcard r₂.1 r₂.2)
          (hnot_mem (.inr (.inr s₁)))
      · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr)
          (Sum.inr.inj (Sum.inr.inj (hused_inj (a₁ := .inr (.inr s₁)) (a₂ := .inr (.inr s₂)) h)))
    pure_center_lt := hpure_lt
    mixed_center_lt := hmixed_lt
    prime_center_lt := center_lt_leaves_greedyPrimeStars R hRcard
    pure_diff_range := hpure_range
    pure_diff_injective := hpure_inj
    prime_diff_range := by
      rintro (m | (b | r))
      · have hex := hextra_range (.inl m)
        dsimp only [Sum.elim_inl] at hex ⊢
        omega
      · have hbd := diff_bounds_greedyPrimeStars R hRcard hRbounds b.1 b.2
        dsimp only [Sum.elim_inr, Sum.elim_inl]
        omega
      · have hex := hextra_range (.inr r)
        dsimp only [Sum.elim_inr] at hex ⊢
        omega
    prime_diff_injective := by
      rintro (m₁ | (b₁ | r₁)) (m₂ | (b₂ | r₂)) h
      · exact congrArg Sum.inl
          (Sum.inl.inj (hextra_inj (a₁ := .inl m₁) (a₂ := .inl m₂) h))
      · have hex := (hextra_range (.inl m₁)).1
        have hbd := (diff_bounds_greedyPrimeStars R hRcard hRbounds b₂.1 b₂.2).2
        dsimp only [Sum.elim_inl, Sum.elim_inr] at hex h
        omega
      · exact absurd (hextra_inj (a₁ := .inl m₁) (a₂ := .inr r₂) h) Sum.inl_ne_inr
      · have hex := (hextra_range (.inl m₂)).1
        have hbd := (diff_bounds_greedyPrimeStars R hRcard hRbounds b₁.1 b₁.2).2
        dsimp only [Sum.elim_inl, Sum.elim_inr] at hex h
        omega
      · exact congrArg (Sum.inr ∘ Sum.inl)
          (injective_diff_greedyPrimeStars R hRcard h)
      · have hex := (hextra_range (.inr r₂)).1
        have hbd := (diff_bounds_greedyPrimeStars R hRcard hRbounds b₁.1 b₁.2).2
        dsimp only [Sum.elim_inl, Sum.elim_inr] at hex h
        omega
      · exact absurd (hextra_inj (a₁ := .inr r₁) (a₂ := .inl m₂) h) Sum.inr_ne_inl
      · have hex := (hextra_range (.inr r₁)).1
        have hbd := (diff_bounds_greedyPrimeStars R hRcard hRbounds b₂.1 b₂.2).2
        dsimp only [Sum.elim_inl, Sum.elim_inr] at hex h
        omega
      · exact congrArg (Sum.inr ∘ Sum.inr)
          (Sum.inr.inj (hextra_inj (a₁ := .inr r₁) (a₂ := .inr r₂) h))
    prime_lift_lt := by
      intro b k
      have hbd := (diff_bounds_greedyPrimeStars R hRcard hRbounds b k).2
      omega
    little_lift_lt := hlittle_lift }

end Blueprint

end Papers.arxiv_2312_09371

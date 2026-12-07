module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.WBDDRules
public import Papers.arxiv_2308_00501.PathMatrix

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Section 6: Rule 6 (`rr:wbdd_path`) and Lemma 20 (`lemma:wbdd_path`)

Proves the path-replacement surgery theorem (**Lemma 20**, `lemma:wbdd_path`, `main.tex:904–962`)
for **Weighted Bounded-Degree Deletion** (\textsc{WBDD}): replacing any inner-degree-2 path `p` of
length `ℓ ≥ 5` with a weighted path `(P_{ℓ'}, w')` having the same characteristic matrix
`charMatrix` preserves \textsc{WBDD} feasibility with budget shift
`Δ = pathOpt r ℓ w^* - pathOpt r ℓ' w'`.

## Main definitions

* `Papers.«arxiv-2308.00501».IsInnerDegTwoPath`: inner-degree-2 path predicate of length `ℓ ≥ 5`.
* `Papers.«arxiv-2308.00501».pathInnerSet`, `pathEndpointWeights`, `pathReplaceGraph`,
  `pathReplaceWeight`: path-replacement surgery constructions.

## Main results

* `Papers.«arxiv-2308.00501».lemma_wbdd_path`: **Lemma 20 (`lemma:wbdd_path`)**.
-/

public section

namespace Papers.arxiv_2308_00501

open SimpleGraph

variable {V : Type*}

/-! ### Rule 6 (`rr:wbdd_path`) and Lemma 20 (`lemma:wbdd_path`) -/

/-- `p : Fin ℓ ↪ V` is an inner-degree-2 path of length `ℓ ≥ 5` in `G` if consecutive vertices are
adjacent and every inner vertex `p i` (`0 < i < ℓ - 1`) has exact neighborhood
`{p (i - 1), p (i + 1)}` in `G`. -/
def IsInnerDegTwoPath (G : SimpleGraph V) (ℓ : ℕ) (p : Fin ℓ ↪ V) : Prop :=
  5 ≤ ℓ ∧
    (∀ i : Fin ℓ, (hi : i.1 + 1 < ℓ) → G.Adj (p i) (p ⟨i.1 + 1, hi⟩)) ∧
    ∀ i : Fin ℓ, (h0 : 0 < i.1) → (h1 : i.1 + 1 < ℓ) →
      G.neighborSet (p i) = {p ⟨i.1 - 1, by omega⟩, p ⟨i.1 + 1, h1⟩}

theorem IsInnerDegTwoPath.five_le {G : SimpleGraph V} {ℓ : ℕ} {p : Fin ℓ ↪ V}
    (hp : IsInnerDegTwoPath G ℓ p) : 5 ≤ ℓ := hp.1

theorem isInnerDegTwoPath_iff {G : SimpleGraph V} {ℓ : ℕ} {p : Fin ℓ ↪ V} :
    IsInnerDegTwoPath G ℓ p ↔
      5 ≤ ℓ ∧
      (∀ i : Fin ℓ, (hi : i.1 + 1 < ℓ) → G.Adj (p i) (p ⟨i.1 + 1, hi⟩)) ∧
      ∀ i : Fin ℓ, (h0 : 0 < i.1) → (h1 : i.1 + 1 < ℓ) →
        G.neighborSet (p i) = {p ⟨i.1 - 1, by omega⟩, p ⟨i.1 + 1, h1⟩} := Iff.rfl

/-- The set of inner vertices `{p 1, ..., p (ℓ - 2)}` of `p : Fin ℓ ↪ V`. -/
def pathInnerSet (ℓ : ℕ) (p : Fin ℓ ↪ V) : Set V :=
  { v : V | ∃ i : Fin ℓ, 0 < i.1 ∧ i.1 + 1 < ℓ ∧ p i = v }

theorem mem_pathInnerSet_iff {ℓ : ℕ} {p : Fin ℓ ↪ V} {v : V} :
    v ∈ pathInnerSet ℓ p ↔ ∃ i : Fin ℓ, 0 < i.1 ∧ i.1 + 1 < ℓ ∧ p i = v := Iff.rfl

/-- Endpoint-adjusted weight vector $w^*$ on `Fin ℓ` (`main.tex:894–895`):
$w^*_{v_1} = w^*_{v_\ell} = r - 1$ and $w^*_{v_i} = w(p i)$ for inner vertices. -/
def pathEndpointWeights (r ℓ : ℕ) (w : V → ℕ) (p : Fin ℓ ↪ V) (i : Fin ℓ) : ℕ :=
  if i.1 = 0 ∨ i.1 + 1 = ℓ then r - 1 else w (p i)

theorem pathEndpointWeights_eq (r ℓ : ℕ) (w : V → ℕ) (p : Fin ℓ ↪ V) (i : Fin ℓ) :
    pathEndpointWeights r ℓ w p i = if i.1 = 0 ∨ i.1 + 1 = ℓ then r - 1 else w (p i) := by rfl

/-- The graph obtained from `G` by replacing the inner path of `p : Fin ℓ ↪ V` with a new inner
path on `Fin (ℓ' - 2)` attached to `p 0` and `p (ℓ - 1)` (`rr:wbdd_path`, `main.tex:897–902`). -/
def pathReplaceGraph (G : SimpleGraph V) (ℓ ℓ' : ℕ) (hℓ : 5 ≤ ℓ) (_hℓ' : 5 ≤ ℓ')
    (p : Fin ℓ ↪ V) : SimpleGraph ({ v : V // v ∉ pathInnerSet ℓ p } ⊕ Fin (ℓ' - 2)) where
  Adj a b :=
    match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x.1 y.1
    | Sum.inr i, Sum.inr j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    | Sum.inl x, Sum.inr i =>
        (x.1 = p ⟨0, by omega⟩ ∧ i.1 = 0) ∨
        (x.1 = p ⟨ℓ - 1, by omega⟩ ∧ i.1 = ℓ' - 3)
    | Sum.inr i, Sum.inl x =>
        (x.1 = p ⟨0, by omega⟩ ∧ i.1 = 0) ∨
        (x.1 = p ⟨ℓ - 1, by omega⟩ ∧ i.1 = ℓ' - 3)
  symm := ⟨fun a b h => by
    cases a <;> cases b <;> dsimp only at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun a h => by
    cases a <;> dsimp only at h
    · exact G.loopless.irrefl _ h
    · omega⟩

theorem pathReplaceGraph_adj_inl_inl {G : SimpleGraph V} {ℓ ℓ' : ℕ} {hℓ : 5 ≤ ℓ} {hℓ' : 5 ≤ ℓ'}
    {p : Fin ℓ ↪ V} {x y : { v : V // v ∉ pathInnerSet ℓ p }} :
    (pathReplaceGraph G ℓ ℓ' hℓ hℓ' p).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x.1 y.1 := Iff.rfl

theorem pathReplaceGraph_adj_inr_inr {G : SimpleGraph V} {ℓ ℓ' : ℕ} {hℓ : 5 ≤ ℓ} {hℓ' : 5 ≤ ℓ'}
    {p : Fin ℓ ↪ V} {i j : Fin (ℓ' - 2)} :
    (pathReplaceGraph G ℓ ℓ' hℓ hℓ' p).Adj (Sum.inr i) (Sum.inr j) ↔
      i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Iff.rfl

theorem pathReplaceGraph_adj_inl_inr {G : SimpleGraph V} {ℓ ℓ' : ℕ} {hℓ : 5 ≤ ℓ} {hℓ' : 5 ≤ ℓ'}
    {p : Fin ℓ ↪ V} {x : { v : V // v ∉ pathInnerSet ℓ p }} {i : Fin (ℓ' - 2)} :
    (pathReplaceGraph G ℓ ℓ' hℓ hℓ' p).Adj (Sum.inl x) (Sum.inr i) ↔
      (x.1 = p ⟨0, by omega⟩ ∧ i.1 = 0) ∨
      (x.1 = p ⟨ℓ - 1, by omega⟩ ∧ i.1 = ℓ' - 3) := Iff.rfl

theorem pathReplaceGraph_adj_inr_inl {G : SimpleGraph V} {ℓ ℓ' : ℕ} {hℓ : 5 ≤ ℓ} {hℓ' : 5 ≤ ℓ'}
    {p : Fin ℓ ↪ V} {i : Fin (ℓ' - 2)} {x : { v : V // v ∉ pathInnerSet ℓ p }} :
    (pathReplaceGraph G ℓ ℓ' hℓ hℓ' p).Adj (Sum.inr i) (Sum.inl x) ↔
      (x.1 = p ⟨0, by omega⟩ ∧ i.1 = 0) ∨
      (x.1 = p ⟨ℓ - 1, by omega⟩ ∧ i.1 = ℓ' - 3) := Iff.rfl

/-- Weight function on `pathReplaceGraph G ℓ ℓ' hℓ hℓ' p`. -/
def pathReplaceWeight (w : V → ℕ) (ℓ ℓ' : ℕ) (p : Fin ℓ ↪ V) (w' : Fin ℓ' → ℕ) :
    ({ v : V // v ∉ pathInnerSet ℓ p } ⊕ Fin (ℓ' - 2)) → ℕ
  | Sum.inl x => w x.1
  | Sum.inr i => w' ⟨i.1 + 1, by omega⟩

theorem pathReplaceWeight_inl (w : V → ℕ) (ℓ ℓ' : ℕ) (p : Fin ℓ ↪ V) (w' : Fin ℓ' → ℕ)
    (x : { v : V // v ∉ pathInnerSet ℓ p }) :
    pathReplaceWeight w ℓ ℓ' p w' (Sum.inl x) = w x.1 := by rfl

theorem pathReplaceWeight_inr (w : V → ℕ) (ℓ ℓ' : ℕ) (p : Fin ℓ ↪ V) (w' : Fin ℓ' → ℕ)
    (i : Fin (ℓ' - 2)) :
    pathReplaceWeight w ℓ ℓ' p w' (Sum.inr i) = w' ⟨i.1 + 1, by omega⟩ := by rfl

/-- The replacement path `Fin ℓ' ↪ V'` inside `pathReplaceGraph`. -/
private def replacedPathEmb (ℓ ℓ' : ℕ) (hℓ : 5 ≤ ℓ) (hℓ' : 5 ≤ ℓ') (p : Fin ℓ ↪ V) :
    Fin ℓ' ↪ ({ v : V // v ∉ pathInnerSet ℓ p } ⊕ Fin (ℓ' - 2)) where
  toFun i :=
    if h0 : i.1 = 0 then
      Sum.inl ⟨p ⟨0, by omega⟩, by
        rintro ⟨j, hj0, _, hjp⟩
        have := congrArg Fin.val (p.injective hjp); dsimp only at this; omega⟩
    else if h1 : i.1 + 1 = ℓ' then
      Sum.inl ⟨p ⟨ℓ - 1, by omega⟩, by
        rintro ⟨j, _, hj1, hjp⟩
        have := congrArg Fin.val (p.injective hjp); dsimp only at this; omega⟩
    else Sum.inr ⟨i.1 - 1, by omega⟩
  inj' i j h := by
    dsimp only at h
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · exact Fin.ext (by omega)
    · simp only [hi0, hj0, ↓reduceDIte] at h
      split_ifs at h with hj1
      have hp := p.injective (congrArg Subtype.val (Sum.inl.inj h))
      have hv := congrArg Fin.val hp; dsimp only at hv; omega
    · simp only [hi0, hj0, ↓reduceDIte] at h
      split_ifs at h with hi1
      have hp := p.injective (congrArg Subtype.val (Sum.inl.inj h))
      have hv := congrArg Fin.val hp; dsimp only at hv; omega
    · simp only [hi0, hj0, ↓reduceDIte] at h
      by_cases hi1 : i.1 + 1 = ℓ' <;> by_cases hj1 : j.1 + 1 = ℓ'
      · exact Fin.ext (by omega)
      · simp only [hi1, hj1, ↓reduceDIte] at h; cases h
      · simp only [hi1, hj1, ↓reduceDIte] at h; cases h
      · simp only [hi1, hj1, ↓reduceDIte] at h
        have hv := congrArg Fin.val (Sum.inr.inj h); dsimp only at hv; exact Fin.ext (by omega)

private lemma replacedPathEmb_apply (ℓ ℓ' : ℕ) (hℓ : 5 ≤ ℓ) (hℓ' : 5 ≤ ℓ') (p : Fin ℓ ↪ V)
    (i : Fin ℓ') :
    replacedPathEmb ℓ ℓ' hℓ hℓ' p i =
      if _h0 : i.1 = 0 then
        Sum.inl ⟨p ⟨0, by omega⟩, by
          rintro ⟨j, hj0, _, hjp⟩
          have := congrArg Fin.val (p.injective hjp); dsimp only at this; omega⟩
      else if _h1 : i.1 + 1 = ℓ' then
        Sum.inl ⟨p ⟨ℓ - 1, by omega⟩, by
          rintro ⟨j, _, hj1, hjp⟩
          have := congrArg Fin.val (p.injective hjp); dsimp only at this; omega⟩
      else Sum.inr ⟨i.1 - 1, by omega⟩ := rfl

/-- Every WBDD solution `S` of `G` restricts along an inner-degree-2 path `p` to a valid
`IsPathWBDDValid r ℓ (pathEndpointWeights r ℓ w p)` set on `Fin ℓ`. -/
private lemma restrict_to_path_valid [DecidableEq V] {G : SimpleGraph V}
    {r k ℓ : ℕ} {w : V → ℕ} {p : Fin ℓ ↪ V}
    (hp : IsInnerDegTwoPath G ℓ p) {S : Finset V} (hS : IsWBDDSolution G r k w S) :
    IsPathWBDDValid r ℓ (pathEndpointWeights r ℓ w p) (Finset.univ.filter fun i => p i ∈ S) := by
  classical
  obtain ⟨hℓ, hadj, hnbr⟩ := hp
  rw [isWBDDSolution_iff] at hS
  rw [isPathWBDDValid_iff]
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  by_cases h0 : i.1 = 0
  · simp only [pathEndpointWeights, h0, true_or, ↓reduceIte]
    have hdeg : (Finset.univ.filter fun u : Fin ℓ =>
        (pathGraph ℓ).Adj i u ∧ u ∉ Finset.univ.filter (fun j => p j ∈ S)).card ≤ 1 := by
      refine (Finset.card_le_card (t := {⟨1, by omega⟩}) fun u hu => ?_).trans (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathGraph_adj_iff] at hu
      exact Finset.mem_singleton.mpr (Fin.ext (by dsimp only; omega))
    by_cases hr1 : 1 ≤ r
    · omega
    · -- `r = 0`: `p 1` must be in `S` because `G.Adj (p 0) (p 1)` and `p 0 ∉ S`!
      have h1S : p ⟨1, by omega⟩ ∈ S := by
        by_contra h1not
        have hstep := hS.2 (p i) hi
        have hmem : p ⟨1, by omega⟩ ∈ G.neighborSet (p i) \ (S : Set V) := by
          have hieq : i = ⟨0, by omega⟩ := Fin.ext h0
          rw [hieq]; exact ⟨hadj ⟨0, by omega⟩ (by omega), h1not⟩
        have h1 : (1 : ℕ∞) ≤ (G.neighborSet (p i) \ (S : Set V)).encard :=
          Set.one_le_encard_iff_nonempty.mpr ⟨_, hmem⟩
        have h2 : (1 : ℕ∞) ≤ (r : ℕ∞) := h1.trans (le_trans le_self_add hstep)
        have h3 : 1 ≤ r := by exact_mod_cast h2
        omega
      have hzero : (Finset.univ.filter fun u : Fin ℓ =>
          (pathGraph ℓ).Adj i u ∧ u ∉ Finset.univ.filter (fun j => p j ∈ S)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ ⟨hpath, hunot⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hunot
        simp only [pathGraph_adj_iff] at hpath
        have hueq : u = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact hunot (hueq ▸ h1S)
      omega
  · by_cases h1 : i.1 + 1 = ℓ
    · simp only [pathEndpointWeights, h1, or_true, ↓reduceIte]
      have hdeg : (Finset.univ.filter fun u : Fin ℓ =>
          (pathGraph ℓ).Adj i u ∧ u ∉ Finset.univ.filter (fun j => p j ∈ S)).card ≤ 1 := by
        refine (Finset.card_le_card (t := {⟨ℓ - 2, by omega⟩}) fun u hu => ?_).trans (by simp)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathGraph_adj_iff] at hu
        exact Finset.mem_singleton.mpr (Fin.ext (by dsimp only; omega))
      by_cases hr1 : 1 ≤ r
      · omega
      · have hpS : p ⟨ℓ - 2, by omega⟩ ∈ S := by
          by_contra hpnot
          have hstep := hS.2 (p i) hi
          have hmem : p ⟨ℓ - 2, by omega⟩ ∈ G.neighborSet (p i) \ (S : Set V) := by
            have hieq : i = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hadj' := hadj ⟨ℓ - 2, by omega⟩ (by dsimp only; omega)
            have hEq : (⟨ℓ - 2 + 1, by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hEq] at hadj'
            exact ⟨by simpa [← hieq] using hadj'.symm, hpnot⟩
          have h1' : (1 : ℕ∞) ≤ (G.neighborSet (p i) \ (S : Set V)).encard :=
            Set.one_le_encard_iff_nonempty.mpr ⟨_, hmem⟩
          have h2 : (1 : ℕ∞) ≤ (r : ℕ∞) := h1'.trans (le_trans le_self_add hstep)
          have h3 : 1 ≤ r := by exact_mod_cast h2
          omega
        have hzero : (Finset.univ.filter fun u : Fin ℓ =>
            (pathGraph ℓ).Adj i u ∧ u ∉ Finset.univ.filter (fun j => p j ∈ S)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u _ ⟨hpath, hunot⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hunot
          simp only [pathGraph_adj_iff] at hpath
          have hueq : u = ⟨ℓ - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          exact hunot (hueq ▸ hpS)
        omega
    · have hinner_w : pathEndpointWeights r ℓ w p i = w (p i) := by
        simp [pathEndpointWeights, h0, h1]
      rw [hinner_w]
      have hstep := hS.2 (p i) hi
      let F : Finset (Fin ℓ) := Finset.univ.filter fun u : Fin ℓ =>
        (pathGraph ℓ).Adj i u ∧ u ∉ Finset.univ.filter (fun j => p j ∈ S)
      have hsub : (F.image p : Set V) ⊆ G.neighborSet (p i) \ (S : Set V) := by
        intro v hv
        rw [Finset.mem_coe] at hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, pathGraph_adj_iff] at hu
        refine ⟨?_, hu.2⟩
        rcases hu.1 with hlt | hgt
        · have hueq : u = ⟨i.1 + 1, by omega⟩ := Fin.ext hlt.symm
          rw [hueq]; exact hadj i (by omega)
        · have hieq : i = ⟨u.1 + 1, by omega⟩ := Fin.ext hgt.symm
          rw [hieq]; exact (hadj u (by omega)).symm
      have henc : (F.card : ℕ∞) ≤ (G.neighborSet (p i) \ (S : Set V)).encard := by
        have h1 : (F.card : ℕ∞) = (F.image p : Set V).encard := by
          rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ p.injective]
        rw [h1]; exact Set.encard_le_encard hsub
      have hle : (F.card : ℕ∞) + (w (p i) : ℕ∞) ≤ (r : ℕ∞) := (add_le_add henc le_rfl).trans hstep
      exact_mod_cast hle

/-- One-direction surgery for Lemma 20 (`main.tex:913–960`): replacing the inner path of `p`
with any path `(P_{ℓ'}, w')` sharing the same characteristic matrix maps every WBDD solution `S`
of `(G, w)` to a WBDD solution `S'` of `(G', wG')` satisfying
`S'.card + pathOpt r ℓ wStar ≤ S.card + pathOpt r ℓ' w'`. -/
private lemma wbdd_path_surgery_forward [Finite V] {G : SimpleGraph V}
    {r k ℓ ℓ' : ℕ} {w : V → ℕ} {p : Fin ℓ ↪ V}
    (hp : IsInnerDegTwoPath G ℓ p) (hℓ' : 5 ≤ ℓ') {w' : Fin ℓ' → ℕ}
    (hM : charMatrix r ℓ' (by omega) w' =
      charMatrix r ℓ (by have := hp.five_le; omega) (pathEndpointWeights r ℓ w p))
    {S : Finset V} (hS : IsWBDDSolution G r k w S) :
    ∃ S' : Finset ({ v : V // v ∉ pathInnerSet ℓ p } ⊕ Fin (ℓ' - 2)),
      S'.card + pathOpt r ℓ (pathEndpointWeights r ℓ w p) ≤ S.card + pathOpt r ℓ' w' ∧
      IsWBDDSolution (pathReplaceGraph G ℓ ℓ' hp.five_le hℓ' p) r S'.card
        (pathReplaceWeight w ℓ ℓ' p w') S' := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨hℓ, hadj, hnbr⟩ := hp
  set wStar := pathEndpointWeights r ℓ w p
  let Sp : Finset (Fin ℓ) := Finset.univ.filter fun i => p i ∈ S
  have hSp_val : IsPathWBDDValid r ℓ wStar Sp := restrict_to_path_valid ⟨hℓ, hadj, hnbr⟩ hS
  -- Determine boundary modes `(x, y)` of `Sp`
  have hexL : ∃ x : Fin 3, MatchesLeftBoundary ℓ (by omega) Sp x := by
    by_cases h0 : (⟨0, by omega⟩ : Fin ℓ) ∈ Sp
    · exact ⟨0, matchesLeftBoundary_zero_iff.mpr h0⟩
    · by_cases h1 : (⟨1, by omega⟩ : Fin ℓ) ∈ Sp
      · exact ⟨1, matchesLeftBoundary_one_iff.mpr ⟨h0, h1⟩⟩
      · exact ⟨2, matchesLeftBoundary_two_iff.mpr ⟨h0, h1⟩⟩
  have hexR : ∃ y : Fin 3, MatchesRightBoundary ℓ (by omega) Sp y := by
    by_cases hl : (⟨ℓ - 1, by omega⟩ : Fin ℓ) ∈ Sp
    · exact ⟨0, matchesRightBoundary_zero_iff.mpr hl⟩
    · by_cases hlm : (⟨ℓ - 2, by omega⟩ : Fin ℓ) ∈ Sp
      · exact ⟨1, matchesRightBoundary_one_iff.mpr ⟨hl, hlm⟩⟩
      · exact ⟨2, matchesRightBoundary_two_iff.mpr ⟨hl, hlm⟩⟩
  obtain ⟨x, hx⟩ := hexL
  obtain ⟨y, hy⟩ := hexR
  have hmin_le : pathBoundaryMin r ℓ (by omega) wStar x y ≤ (Sp.card : WithTop ℕ) :=
    pathBoundaryMin_le_card hSp_val hx hy
  cases hbm : pathBoundaryMin r ℓ (by omega) wStar x y with
  | top =>
    rw [hbm] at hmin_le
    exact (WithTop.top_ne_coe (le_antisymm hmin_le le_top)).elim
  | coe s =>
    rw [hbm] at hmin_le
    have hs_le : s ≤ Sp.card := Nat.cast_le.mp hmin_le
    obtain ⟨S0, hS0_val, _, _, hS0_card⟩ := pathBoundaryMin_attained hbm
    have hopt_le_s : pathOpt r ℓ wStar ≤ s := hS0_card ▸ pathOpt_le_card hS0_val
    have hM_eq : charMatrix r ℓ' (by omega) w' x y = ((s - pathOpt r ℓ wStar : ℕ) : WithTop ℕ) := by
      have hxy := congrFun (congrFun hM x) y
      rw [hxy, charMatrix_eq, hbm]; rfl
    have hbm' := pathBoundaryMin_of_charMatrix_eq_coe hM_eq
    obtain ⟨Q, hQ_val, hQ_left, hQ_right, hQ_card⟩ := pathBoundaryMin_attained hbm'
    -- Define `S'` as `(S \ inner(p)) ⊔ (Q \ {0, ℓ' - 1})`.
    let Sout : Finset { v : V // v ∉ pathInnerSet ℓ p } := Finset.univ.filter fun v => v.1 ∈ S
    let Qin : Finset (Fin (ℓ' - 2)) :=
      Finset.univ.filter fun j => (⟨j.1 + 1, by omega⟩ : Fin ℓ') ∈ Q
    let S' : Finset ({ v : V // v ∉ pathInnerSet ℓ p } ⊕ Fin (ℓ' - 2)) :=
      Sout.map Function.Embedding.inl ∪ Qin.map Function.Embedding.inr
    have hdisj : Disjoint (Sout.map Function.Embedding.inl) (Qin.map Function.Embedding.inr) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hz1
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp hz2; cases h
    have hS'_card : S'.card = Sout.card + Qin.card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    -- Endpoint membership agreement between `Sp` and `Q`
    have h0_iff : p ⟨0, by omega⟩ ∈ S ↔ (⟨0, by omega⟩ : Fin ℓ') ∈ Q := by
      fin_cases x <;> simp [matchesLeftBoundary_iff, Sp] at hx hQ_left ⊢ <;> tauto
    have hlast_iff : p ⟨ℓ - 1, by omega⟩ ∈ S ↔ (⟨ℓ' - 1, by omega⟩ : Fin ℓ') ∈ Q := by
      fin_cases y <;> simp [matchesRightBoundary_iff, Sp] at hy hQ_right ⊢ <;> tauto
    have h1_iff : p ⟨0, by omega⟩ ∉ S → (p ⟨1, by omega⟩ ∈ S ↔ (⟨1, by omega⟩ : Fin ℓ') ∈ Q) := by
      intro h0not
      fin_cases x
      · have hx0 := matchesLeftBoundary_zero_iff.mp hx
        simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hx0
        exact (h0not hx0).elim
      · have hx1 := matchesLeftBoundary_one_iff.mp hx
        have hq1 := matchesLeftBoundary_one_iff.mp hQ_left
        simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
        exact ⟨fun _ => hq1.2, fun _ => hx1.2⟩
      · have hx2 := matchesLeftBoundary_two_iff.mp hx
        have hq2 := matchesLeftBoundary_two_iff.mp hQ_left
        simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
        exact ⟨fun h => (hx2.2 h).elim, fun h => (hq2.2 h).elim⟩
    have hpen_iff : p ⟨ℓ - 1, by omega⟩ ∉ S →
        (p ⟨ℓ - 2, by omega⟩ ∈ S ↔ (⟨ℓ' - 2, by omega⟩ : Fin ℓ') ∈ Q) := by
      intro hlnot
      fin_cases y
      · have hy0 := matchesRightBoundary_zero_iff.mp hy
        simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hy0
        exact (hlnot hy0).elim
      · have hy1 := matchesRightBoundary_one_iff.mp hy
        have hq1 := matchesRightBoundary_one_iff.mp hQ_right
        simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hy1
        exact ⟨fun _ => hq1.2, fun _ => hy1.2⟩
      · have hy2 := matchesRightBoundary_two_iff.mp hy
        have hq2 := matchesRightBoundary_two_iff.mp hQ_right
        simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hy2
        exact ⟨fun h => (hy2.2 h).elim, fun h => (hq2.2 h).elim⟩
    -- Count `S.card` and `Sp.card` via `Sout` + inner vertices of `p`, and `Q.card` via `Qin` +
    -- endpoints
    let Sin : Finset (Fin ℓ) := Finset.univ.filter fun i => 0 < i.1 ∧ i.1 + 1 < ℓ ∧ p i ∈ S
    let Sends : Finset (Fin ℓ) :=
      Finset.univ.filter fun i => (i.1 = 0 ∨ i.1 + 1 = ℓ) ∧ p i ∈ S
    let Qends : Finset (Fin ℓ') :=
      Finset.univ.filter fun i => (i.1 = 0 ∨ i.1 + 1 = ℓ') ∧ i ∈ Q
    have hS_split : S.card = Sout.card + Sin.card := by
      have hpart : S = Sout.image Subtype.val ∪ Sin.image p := by
        ext v
        simp only [Finset.mem_union, Finset.mem_image, Sout, Sin, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hvS
          by_cases hin : v ∈ pathInnerSet ℓ p
          · right; obtain ⟨i, h0, h1, rfl⟩ := hin; exact ⟨i, ⟨h0, h1, hvS⟩, rfl⟩
          · left; exact ⟨⟨v, hin⟩, hvS, rfl⟩
        · rintro (⟨⟨_, _⟩, h, rfl⟩ | ⟨i, ⟨_, _, h⟩, rfl⟩) <;> exact h
      have hdj : Disjoint (Sout.image Subtype.val) (Sin.image p) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        obtain ⟨⟨v, hvnot⟩, _, rfl⟩ := Finset.mem_image.mp hv1
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv2
        simp only [Sin, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hvnot ⟨i, hi.1, hi.2.1, rfl⟩
      rw [hpart, Finset.card_union_of_disjoint hdj,
        Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ p.injective]
    have hSp_split : Sp.card = Sends.card + Sin.card := by
      have hu : Sp = Sends ∪ Sin := by
        ext i; simp only [Sp, Sends, Sin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]; constructor
        · intro h; by_cases h0 : i.1 = 0 ∨ i.1 + 1 = ℓ
          · exact Or.inl ⟨h0, h⟩
          · exact Or.inr ⟨by omega, by omega, h⟩
        · rintro (⟨_, h⟩ | ⟨_, _, h⟩) <;> exact h
      have hdj : Disjoint Sends Sin := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Sends, Sin, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      rw [hu, Finset.card_union_of_disjoint hdj]
    have hQ_split : Q.card = Qends.card + Qin.card := by
      let embQ : Fin (ℓ' - 2) ↪ Fin ℓ' :=
        Function.Embedding.mk (fun j : Fin (ℓ' - 2) => (⟨j.1 + 1, by omega⟩ : Fin ℓ'))
          (fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
      have hu : Q = Qends ∪ Qin.map embQ := by
        ext i; simp only [Qends, Qin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_map]
        constructor
        · intro h
          by_cases hb : i.1 = 0 ∨ i.1 + 1 = ℓ'
          · exact Or.inl ⟨hb, h⟩
          · right; refine ⟨⟨i.1 - 1, by omega⟩, ?_, Fin.ext (by change (i.1 - 1) + 1 = i.1; omega)⟩
            have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin ℓ') = i := Fin.ext (by dsimp only; omega)
            rwa [heq]
        · rintro (⟨_, h⟩ | ⟨j, hj, rfl⟩)
          · exact h
          · exact hj
      have hdj : Disjoint Qends (Qin.map embQ) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Qends, Finset.mem_filter, Finset.mem_univ, true_and] at h1
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp h2
        have hj : (embQ j).1 = j.1 + 1 := rfl
        omega
      rw [hu, Finset.card_union_of_disjoint hdj, Finset.card_map]
    have hends_eq : Sends.card = Qends.card := by
      have hSends : Sends = (if p ⟨0, by omega⟩ ∈ S then {⟨0, by omega⟩} else ∅) ∪
          (if p ⟨ℓ - 1, by omega⟩ ∈ S then {⟨ℓ - 1, by omega⟩} else ∅) := by
        ext i; simp only [Sends, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨h0 | h1, hS'⟩
          · left; have hieq : i = ⟨0, by omega⟩ := Fin.ext h0
            rw [hieq] at hS' ⊢; simp [hS']
          · right; have hieq : i = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hieq] at hS' ⊢; simp [hS']
        · rintro (hl | hr)
          · split_ifs at hl with h0
            · rw [Finset.mem_singleton.mp hl]; exact ⟨Or.inl rfl, h0⟩
            · exact (Finset.notMem_empty _ hl).elim
          · split_ifs at hr with h1
            · rw [Finset.mem_singleton.mp hr]; exact ⟨Or.inr (by dsimp only; omega), h1⟩
            · exact (Finset.notMem_empty _ hr).elim
      have hQends : Qends = (if (⟨0, by omega⟩ : Fin ℓ') ∈ Q then {⟨0, by omega⟩} else ∅) ∪
          (if (⟨ℓ' - 1, by omega⟩ : Fin ℓ') ∈ Q then {⟨ℓ' - 1, by omega⟩} else ∅) := by
        ext i; simp only [Qends, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨h0 | h1, hQ⟩
          · left; have hieq : i = ⟨0, by omega⟩ := Fin.ext h0
            rw [hieq] at hQ ⊢; simp [hQ]
          · right; have hieq : i = ⟨ℓ' - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hieq] at hQ ⊢; simp [hQ]
        · rintro (hl | hr)
          · split_ifs at hl with h0
            · rw [Finset.mem_singleton.mp hl]; exact ⟨Or.inl rfl, h0⟩
            · exact (Finset.notMem_empty _ hl).elim
          · split_ifs at hr with h1
            · rw [Finset.mem_singleton.mp hr]; exact ⟨Or.inr (by dsimp only; omega), h1⟩
            · exact (Finset.notMem_empty _ hr).elim
      have hdj1 : Disjoint (if p ⟨0, by omega⟩ ∈ S then ({⟨0, by omega⟩} : Finset (Fin ℓ)) else ∅)
          (if p ⟨ℓ - 1, by omega⟩ ∈ S then {⟨ℓ - 1, by omega⟩} else ∅) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        split_ifs at h1 h2
        · have h := congrArg Fin.val
            ((Finset.mem_singleton.mp h1).symm.trans (Finset.mem_singleton.mp h2))
          dsimp only at h; omega
        all_goals first | exact Finset.notMem_empty _ h1 | exact Finset.notMem_empty _ h2
      have hdj2 : Disjoint
          (if (⟨0, by omega⟩ : Fin ℓ') ∈ Q then ({⟨0, by omega⟩} : Finset (Fin ℓ')) else ∅)
          (if (⟨ℓ' - 1, by omega⟩ : Fin ℓ') ∈ Q then {⟨ℓ' - 1, by omega⟩} else ∅) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        split_ifs at h1 h2
        · have h := congrArg Fin.val
            ((Finset.mem_singleton.mp h1).symm.trans (Finset.mem_singleton.mp h2))
          dsimp only at h; omega
        all_goals first | exact Finset.notMem_empty _ h1 | exact Finset.notMem_empty _ h2
      rw [hSends, hQends, Finset.card_union_of_disjoint hdj1, Finset.card_union_of_disjoint hdj2]
      by_cases h0 : p ⟨0, by omega⟩ ∈ S <;> by_cases h1 : p ⟨ℓ - 1, by omega⟩ ∈ S
      all_goals simp [h0, h1, h0_iff.mp, hlast_iff.mp, (mt h0_iff.mpr), (mt hlast_iff.mpr)]
    have hcard_ineq : S'.card + pathOpt r ℓ wStar ≤ S.card + pathOpt r ℓ' w' := by
      omega
    refine ⟨S', hcard_ineq, ?_⟩
    rw [isWBDDSolution_iff_finset] at hS ⊢
    refine ⟨le_rfl, fun z hz => ?_⟩
    cases z with
    | inr j =>
      -- Inner vertex `j` of replacement path: degree in `G' - S'` matches degree of `j + 1` in
      -- `P_{ℓ'} - Q`.
      have hjQ : (⟨j.1 + 1, by omega⟩ : Fin ℓ') ∉ Q := fun h =>
        hz (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩))
      have hqv := isPathWBDDValid_iff.mp hQ_val ⟨j.1 + 1, by omega⟩ hjQ
      simp only [pathReplaceWeight]
      -- Inject surviving neighbors of `Sum.inr j` in `G' - S'` into surviving neighbors of `j + 1`
      -- in `P_{ℓ'} - Q`.
      let f : ({ v : V // v ∉ pathInnerSet ℓ p } ⊕ Fin (ℓ' - 2)) → Fin ℓ' := fun u =>
        match u with
        | Sum.inl x => if x.1 = p ⟨0, by omega⟩ then ⟨0, by omega⟩ else ⟨ℓ' - 1, by omega⟩
        | Sum.inr i => ⟨i.1 + 1, by omega⟩
      have hcard_le : (Finset.univ.filter fun u =>
            (pathReplaceGraph G ℓ ℓ' hℓ hℓ' p).Adj (Sum.inr j) u ∧ u ∉ S').card ≤
          (Finset.univ.filter fun u : Fin ℓ' => (pathGraph ℓ').Adj ⟨j.1 + 1, by omega⟩ u ∧
            u ∉ Q).card := by
        refine Finset.card_le_card_of_injOn f (fun u hu => ?_) (fun u1 hu1 u2 hu2 heq => ?_)
        · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
          rcases hu with ⟨hadj', hunot⟩
          cases u with
          | inl x =>
            dsimp only [pathReplaceGraph] at hadj'
            have hxnotS : x.1 ∉ S := fun h =>
              hunot (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩))
            rcases hadj' with ⟨hx0, hj0⟩ | ⟨hxl, hjl⟩
            · simp only [f, hx0, ↓reduceIte, pathGraph_adj_iff]
              exact ⟨Or.inr (by omega), fun h => hxnotS (hx0 ▸ h0_iff.mpr h)⟩
            · have hne : x.1 ≠ p ⟨0, by omega⟩ := fun h => by
                have := congrArg Fin.val (p.injective (hxl.symm.trans h)); dsimp only at this; omega
              simp only [f, hne, ↓reduceIte, pathGraph_adj_iff]
              exact ⟨Or.inl (by omega), fun h => hxnotS (hxl ▸ hlast_iff.mpr h)⟩
          | inr i =>
            dsimp only [pathReplaceGraph] at hadj'
            have hinotQ : (⟨i.1 + 1, by omega⟩ : Fin ℓ') ∉ Q := fun h =>
              hunot (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩))
            simp only [f, pathGraph_adj_iff]
            exact ⟨by rcases hadj' with h | h <;> [left; right] <;> omega, hinotQ⟩
        · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu1 hu2
          cases u1 with
          | inl x1 =>
            cases u2 with
            | inl x2 =>
              dsimp only [pathReplaceGraph] at hu1 hu2
              dsimp only [f] at heq
              rcases hu1.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hu2.1 with ⟨h2, _⟩ | ⟨h2, _⟩
              · exact congrArg Sum.inl (Subtype.ext (h1.trans h2.symm))
              · have hne2 : x2.1 ≠ p ⟨0, by omega⟩ := fun h => by
                  have := congrArg Fin.val (p.injective (h2.symm.trans h))
                  dsimp only at this; omega
                simp only [h1, ↓reduceIte, hne2] at heq
                have := congrArg Fin.val heq; dsimp only at this; omega
              · have hne1 : x1.1 ≠ p ⟨0, by omega⟩ := fun h => by
                  have := congrArg Fin.val (p.injective (h1.symm.trans h))
                  dsimp only at this; omega
                simp only [h2, ↓reduceIte, hne1] at heq
                have := congrArg Fin.val heq; dsimp only at this; omega
              · exact congrArg Sum.inl (Subtype.ext (h1.trans h2.symm))
            | inr i2 =>
              dsimp only [f] at heq
              split_ifs at heq <;> (have hv := congrArg Fin.val heq; dsimp only at hv; omega)
          | inr i1 =>
            cases u2 with
            | inl x2 =>
              dsimp only [f] at heq
              split_ifs at heq <;> (have hv := congrArg Fin.val heq; dsimp only at hv; omega)
            | inr i2 =>
              have hv := congrArg Fin.val heq; dsimp only [f] at hv
              exact congrArg Sum.inr (Fin.ext (by omega))
      omega
    | inl x =>
      -- Outside vertex `x`: surviving neighbors split into `Sum.inl y` (same as `G - S` outside
      -- `inner(p)`) plus at most one `Sum.inr` endpoint neighbor (matching `p 1` / `p (ℓ - 2)`!).
      have hxnotS : x.1 ∉ S := fun h =>
        hz (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩))
      have hgv := hS.2 x.1 hxnotS
      simp only [pathReplaceWeight]
      let g : ({ v : V // v ∉ pathInnerSet ℓ p } ⊕ Fin (ℓ' - 2)) → V := fun u =>
        match u with
        | Sum.inl y => y.1
        | Sum.inr i => if i.1 = 0 then p ⟨1, by omega⟩ else p ⟨ℓ - 2, by omega⟩
      have hcard_le : (Finset.univ.filter fun u =>
            (pathReplaceGraph G ℓ ℓ' hℓ hℓ' p).Adj (Sum.inl x) u ∧ u ∉ S').card ≤
          (Finset.univ.filter fun u : V => G.Adj x.1 u ∧ u ∉ S).card := by
        refine Finset.card_le_card_of_injOn g (fun u hu => ?_) (fun u1 hu1 u2 hu2 heq => ?_)
        · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
          rcases hu with ⟨hadj', hunot⟩
          cases u with
          | inl y =>
            dsimp only [pathReplaceGraph, g] at hadj' ⊢
            exact ⟨hadj', fun hyS => hunot (Finset.mem_union_left _
              (Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS⟩, rfl⟩))⟩
          | inr i =>
            dsimp only [pathReplaceGraph] at hadj'
            have hinotQ : (⟨i.1 + 1, by omega⟩ : Fin ℓ') ∉ Q := fun h =>
              hunot (Finset.mem_union_right _
                (Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩))
            rcases hadj' with ⟨hx0, hi0⟩ | ⟨hxl, hil⟩
            · simp only [g, hi0, ↓reduceIte]
              have h1eq : (⟨i.1 + 1, by omega⟩ : Fin ℓ') = ⟨1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [h1eq] at hinotQ
              refine ⟨hx0 ▸ hadj ⟨0, by omega⟩ (by dsimp only; omega), fun h1S =>
                hinotQ ((h1_iff (hx0 ▸ hxnotS)).mp h1S)⟩
            · have hi_ne : i.1 ≠ 0 := by omega
              simp only [g, hi_ne, ↓reduceIte]
              have hpeq : (⟨i.1 + 1, by omega⟩ : Fin ℓ') = ⟨ℓ' - 2, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hpeq] at hinotQ
              have hadj' := hadj ⟨ℓ - 2, by omega⟩ (by dsimp only; omega)
              have hEq : (⟨ℓ - 2 + 1, by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hEq] at hadj'
              refine ⟨hxl ▸ hadj'.symm, fun hpS => hinotQ ((hpen_iff (hxl ▸ hxnotS)).mp hpS)⟩
        · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu1 hu2
          cases u1 with
          | inl y1 =>
            cases u2 with
            | inl y2 => exact congrArg Sum.inl (Subtype.ext heq)
            | inr i2 =>
              exfalso; dsimp only [g] at heq
              split_ifs at heq with hi2
              · exact y1.2 ⟨⟨1, by omega⟩, by dsimp only; omega, by dsimp only; omega, heq.symm⟩
              · exact y1.2 ⟨⟨ℓ - 2, by omega⟩, by dsimp only; omega, by dsimp only; omega, heq.symm⟩
          | inr i1 =>
            cases u2 with
            | inl y2 =>
              exfalso; dsimp only [g] at heq
              split_ifs at heq with hi1
              · exact y2.2 ⟨⟨1, by omega⟩, by dsimp only; omega, by dsimp only; omega, heq⟩
              · exact y2.2 ⟨⟨ℓ - 2, by omega⟩, by dsimp only; omega, by dsimp only; omega, heq⟩
            | inr i2 =>
              dsimp only [pathReplaceGraph] at hu1 hu2; dsimp only [g] at heq
              rcases hu1.1 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hu2.1 with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact congrArg Sum.inr (Fin.ext (by omega))
              · have hne2 : i2.1 ≠ 0 := by omega
                simp only [h1, ↓reduceIte, hne2] at heq
                have := congrArg Fin.val (p.injective heq); dsimp only at this; omega
              · have hne1 : i1.1 ≠ 0 := by omega
                simp only [h2, ↓reduceIte, hne1] at heq
                have := congrArg Fin.val (p.injective heq); dsimp only at this; omega
              · exact congrArg Sum.inr (Fin.ext (by omega))
      omega

/-- One-direction reverse surgery for Lemma 20 (`main.tex:961`): maps every WBDD solution `S'` of
the replaced graph `(G', wG')` back to a WBDD solution `S` of `(G, w)` satisfying
`S.card + pathOpt r ℓ' w' ≤ S'.card + pathOpt r ℓ wStar`. -/
private lemma wbdd_path_surgery_backward [Finite V] {G : SimpleGraph V}
    {r k' ℓ ℓ' : ℕ} {w : V → ℕ} {p : Fin ℓ ↪ V}
    (hp : IsInnerDegTwoPath G ℓ p) (hℓ' : 5 ≤ ℓ') {w' : Fin ℓ' → ℕ}
    (hw' : IsValidPathWeight r ℓ' w')
    (hM : charMatrix r ℓ' (by omega) w' =
      charMatrix r ℓ (by have := hp.five_le; omega) (pathEndpointWeights r ℓ w p))
    {S' : Finset ({ v : V // v ∉ pathInnerSet ℓ p } ⊕ Fin (ℓ' - 2))}
    (hS' : IsWBDDSolution (pathReplaceGraph G ℓ ℓ' hp.five_le hℓ' p)
      r k' (pathReplaceWeight w ℓ ℓ' p w') S') :
    ∃ S : Finset V,
      S.card + pathOpt r ℓ' w' ≤ S'.card + pathOpt r ℓ (pathEndpointWeights r ℓ w p) ∧
      IsWBDDSolution G r S.card w S := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨hℓ, hadj, hnbr⟩ := hp
  set G' := pathReplaceGraph G ℓ ℓ' hℓ hℓ' p
  set wG' := pathReplaceWeight w ℓ ℓ' p w'
  set p' := replacedPathEmb ℓ ℓ' hℓ hℓ' p
  -- Check that `p'` is an inner-degree-2 path in `G'` whose `pathEndpointWeights` equals `w'`!
  have hp' : IsInnerDegTwoPath G' ℓ' p' := by
    refine ⟨hℓ', fun i hi => ?_, fun i h0 h1 => ?_⟩
    · simp only [G', pathReplaceGraph, p', replacedPathEmb_apply]
      by_cases ha0 : i.1 = 0
      · have h1b : ¬ (0 + 1 + 1 = ℓ') := by omega
        simp only [ha0, ↓reduceDIte, Nat.succ_ne_zero, h1b]
        left; exact ⟨trivial, trivial⟩
      · have ha1 : ¬ (i.1 + 1 = ℓ') := by omega
        have hb0 : ¬ (i.1 + 1 = 0) := by omega
        by_cases hb1 : i.1 + 1 + 1 = ℓ'
        · simp only [ha0, ha1, hb0, hb1, ↓reduceDIte]
          right; exact ⟨trivial, by omega⟩
        · simp only [ha0, ha1, hb0, hb1, ↓reduceDIte]
          left; omega
    · ext u
      simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hi0 : i.1 ≠ 0 := by omega
      have hi1 : i.1 + 1 ≠ ℓ' := by omega
      have hpi : p' i = Sum.inr ⟨i.1 - 1, by omega⟩ := by
        simp only [p', replacedPathEmb_apply]; simp only [hi0, ↓reduceDIte, hi1]
      rw [hpi]
      cases u with
      | inl x =>
        dsimp only [G', pathReplaceGraph]
        constructor
        · rintro (⟨hx0, hj0⟩ | ⟨hxl, hjl⟩)
          · left; simp only [p', replacedPathEmb_apply]
            have h0' : i.1 - 1 = 0 := hj0
            simp only [h0']
            exact congrArg Sum.inl (Subtype.ext hx0)
          · right; simp only [p', replacedPathEmb_apply]
            have h1' : i.1 + 1 + 1 = ℓ' := by omega
            have h0' : i.1 + 1 ≠ 0 := by omega
            simp only [h0', ↓reduceDIte, h1']
            exact congrArg Sum.inl (Subtype.ext hxl)
        · rintro (h | h)
          · simp only [p', replacedPathEmb_apply] at h
            by_cases ha0 : i.1 - 1 = 0
            · simp only [ha0, ↓reduceDIte] at h
              left; exact ⟨congrArg Subtype.val (Sum.inl.inj h), ha0⟩
            · have ha1 : ¬ (i.1 - 1 + 1 = ℓ') := by omega
              simp only [ha0, ha1, ↓reduceDIte] at h; cases h
          · simp only [p', replacedPathEmb_apply] at h
            have ha0 : ¬ (i.1 + 1 = 0) := by omega
            by_cases ha1 : i.1 + 1 + 1 = ℓ'
            · simp only [ha0, ha1, ↓reduceDIte] at h
              right; exact ⟨congrArg Subtype.val (Sum.inl.inj h), by omega⟩
            · simp only [ha0, ha1, ↓reduceDIte] at h; cases h
      | inr j =>
        dsimp only [G', pathReplaceGraph]
        constructor
        · rintro (h | h)
          · right; simp only [p', replacedPathEmb_apply]
            have ha0 : i.1 + 1 ≠ 0 := by omega
            have ha1 : i.1 + 1 + 1 ≠ ℓ' := by omega
            simp only [ha0, ↓reduceDIte, ha1]
            exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
          · left; simp only [p', replacedPathEmb_apply]
            have ha0 : i.1 - 1 ≠ 0 := by omega
            have ha1 : i.1 - 1 + 1 ≠ ℓ' := by omega
            simp only [ha0, ↓reduceDIte, ha1]
            exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
        · rintro (h | h)
          · simp only [p', replacedPathEmb_apply] at h
            by_cases ha0 : i.1 - 1 = 0
            · simp only [ha0, ↓reduceDIte] at h; cases h
            · have ha1 : ¬ (i.1 - 1 + 1 = ℓ') := by omega
              simp only [ha0, ha1, ↓reduceDIte] at h
              right; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp only at hv; omega
          · simp only [p', replacedPathEmb_apply] at h
            have ha0 : ¬ (i.1 + 1 = 0) := by omega
            by_cases ha1 : i.1 + 1 + 1 = ℓ'
            · simp only [ha0, ha1, ↓reduceDIte] at h; cases h
            · simp only [ha0, ha1, ↓reduceDIte] at h
              left; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp only at hv; omega
  have hwStar' : pathEndpointWeights r ℓ' wG' p' = w' := by
    obtain ⟨_, hw0, hwl, _⟩ := isValidPathWeight_iff.mp hw'
    funext i
    simp only [pathEndpointWeights, p', replacedPathEmb_apply, wG', pathReplaceWeight]
    by_cases h0 : i.1 = 0
    · simp only [h0, true_or, ↓reduceIte]; rw [show i = ⟨0, by omega⟩ from Fin.ext h0, hw0]
    · by_cases h1 : i.1 + 1 = ℓ'
      · simp only [h1, or_true, ↓reduceIte]
        rw [show i = ⟨ℓ' - 1, by omega⟩ from Fin.ext (by dsimp only; omega), hwl]
      · simp only [h0, h1, or_self, ↓reduceIte, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp only; omega)
  -- Apply forward surgery to `(G', wG', p')` replacing `p'` back with `(P_ℓ, wStar)`!
  obtain ⟨S'', hcard'', hsol''⟩ := wbdd_path_surgery_forward hp' hℓ
    (w' := pathEndpointWeights r ℓ w p) (by rw [hwStar']; exact hM.symm) hS'
  rw [hwStar'] at hcard''
  -- `pathReplaceGraph G' ℓ' ℓ hℓ' hℓ p'` is isomorphic to `G` (preserving weights `w`)!
  let toV : ({ u : { v : V // v ∉ pathInnerSet ℓ p } ⊕ Fin (ℓ' - 2) //
      u ∉ pathInnerSet ℓ' p' } ⊕ Fin (ℓ - 2)) → V := fun z =>
    match z with
    | Sum.inl ⟨Sum.inl x, _⟩ => x.1
    | Sum.inl ⟨Sum.inr j, hj⟩ =>
        (hj ⟨⟨j.1 + 1, by omega⟩, by dsimp only; omega, by dsimp only; omega, by
          simp only [p', replacedPathEmb_apply]
          have h0 : j.1 + 1 ≠ 0 := by omega
          have h1 : j.1 + 1 + 1 ≠ ℓ' := by omega
          simp only [h0, ↓reduceDIte,
            h1]; exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))⟩).elim
    | Sum.inr i => p ⟨i.1 + 1, by omega⟩
  have htoV_inj : Function.Injective toV := by
    intro a b hab
    cases a with
    | inl ua =>
      rcases ua with ⟨xa | ja, hja⟩
      · cases b with
        | inl ub =>
          rcases ub with ⟨xb | jb, hjb⟩
          · exact congrArg Sum.inl (Subtype.ext (congrArg Sum.inl (Subtype.ext hab)))
          · exfalso; exact hjb ⟨⟨jb.1 + 1, by omega⟩, by dsimp only; omega, by dsimp only; omega, by
              simp only [p', replacedPathEmb_apply]
              have h0 : jb.1 + 1 ≠ 0 := by omega
              have h1 : jb.1 + 1 + 1 ≠ ℓ' := by omega
              simp only [h0, ↓reduceDIte,
                h1]; exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))⟩
        | inr ib =>
          exfalso; exact xa.2 ⟨⟨ib.1 +
            1, by omega⟩, by dsimp only; omega, by dsimp only; omega, hab.symm⟩
      · exfalso; exact hja ⟨⟨ja.1 + 1, by omega⟩, by dsimp only; omega, by dsimp only; omega, by
          simp only [p', replacedPathEmb_apply]
          have h0 : ja.1 + 1 ≠ 0 := by omega
          have h1 : ja.1 + 1 + 1 ≠ ℓ' := by omega
          simp only [h0, ↓reduceDIte, h1]; exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))⟩
    | inr ia =>
      cases b with
      | inl ub =>
        rcases ub with ⟨xb | jb, hjb⟩
        · exfalso; exact xb.2 ⟨⟨ia.1 +
          1, by omega⟩, by dsimp only; omega, by dsimp only; omega, hab⟩
        · exfalso; exact hjb ⟨⟨jb.1 + 1, by omega⟩, by dsimp only; omega, by dsimp only; omega, by
            simp only [p', replacedPathEmb_apply]
            have h0 : jb.1 + 1 ≠ 0 := by omega
            have h1 : jb.1 + 1 + 1 ≠ ℓ' := by omega
            simp only [h0, ↓reduceDIte,
              h1]; exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))⟩
      | inr ib =>
        have hv := congrArg Fin.val (p.injective hab); dsimp only at hv
        exact congrArg Sum.inr (Fin.ext (by omega))
  let fromV : V → ({ u : { v : V // v ∉ pathInnerSet ℓ p } ⊕ Fin (ℓ' - 2) //
      u ∉ pathInnerSet ℓ' p' } ⊕ Fin (ℓ - 2)) := fun v =>
    if hin : v ∈ pathInnerSet ℓ p then
      Sum.inr ⟨(Classical.choose hin).1 - 1, by
        have h := Classical.choose_spec hin; omega⟩
    else
      Sum.inl ⟨Sum.inl ⟨v, hin⟩, by
        rintro ⟨i, h0, h1, hi⟩
        simp only [p', replacedPathEmb_apply] at hi
        have hi0 : i.1 ≠ 0 := by omega
        have hi1 : i.1 + 1 ≠ ℓ' := by omega
        simp only [hi0, ↓reduceDIte, hi1] at hi; cases hi⟩
  have htoV_fromV : ∀ v : V, toV (fromV v) = v := by
    intro v; dsimp only [fromV]
    split_ifs with hin
    · dsimp only [toV]
      have h := Classical.choose_spec hin
      have heq : (⟨(Classical.choose hin).1 - 1 + 1, by omega⟩ : Fin ℓ) = Classical.choose hin :=
        Fin.ext (by dsimp only; omega)
      rw [heq]; exact h.2.2
    · rfl
  have hfromV_toV : ∀ z, fromV (toV z) = z := fun z => htoV_inj (htoV_fromV (toV z))
  let iso : pathReplaceGraph G' ℓ' ℓ hℓ' hℓ p' ≃g G :=
    { toFun := toV, invFun := fromV, left_inv := hfromV_toV, right_inv := htoV_fromV,
      map_rel_iff' := fun {a b} => by
        cases a with
        | inl ua =>
          rcases ua with ⟨xa | ja, hja⟩
          · cases b with
            | inl ub =>
              rcases ub with ⟨xb | jb, hjb⟩
              · rfl
              · exact (hjb ⟨⟨jb.1 + 1, by omega⟩, by dsimp only; omega, by dsimp only; omega, by
                  simp only [p', replacedPathEmb_apply]
                  have h0 : jb.1 + 1 ≠ 0 := by omega
                  have h1 : jb.1 + 1 + 1 ≠ ℓ' := by omega
                  simp only [h0, ↓reduceDIte,
                    h1]; exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))⟩).elim
            | inr ib =>
              simp only [Equiv.coe_fn_mk, toV, pathReplaceGraph, p', replacedPathEmb_apply]
              have hnb := hnbr ⟨ib.1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
              have hadj_iff : G.Adj xa.1 (p ⟨ib.1 + 1, by omega⟩) ↔
                  xa.1 = p ⟨ib.1, by omega⟩ ∨ xa.1 = p ⟨ib.1 + 1 + 1, by omega⟩ := by
                have hmem : xa.1 ∈ G.neighborSet (p ⟨ib.1 + 1, by omega⟩) ↔
                    xa.1 = p ⟨ib.1, by omega⟩ ∨ xa.1 = p ⟨ib.1 + 1 + 1, by omega⟩ := by
                  rw [hnb]; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
                simpa [mem_neighborSet, adj_comm] using hmem
              rw [hadj_iff]
              have hne : (ℓ' - 1) ≠ 0 := by omega
              have heq1 : (ℓ' - 1) + 1 = ℓ' := by omega
              simp only [↓reduceDIte, hne, heq1]
              constructor
              · rintro (h | h)
                · by_cases hi0 : ib.1 = 0
                  · left
                    exact ⟨congrArg Sum.inl (Subtype.ext
                      (h.trans (congrArg p (Fin.ext (by dsimp only; omega))))), hi0⟩
                  · exfalso; exact xa.2 ⟨⟨ib.1, by omega⟩, by dsimp only; omega,
                    by dsimp only; omega, h.symm⟩
                · by_cases hil : ib.1 = ℓ - 3
                  · right
                    exact ⟨congrArg Sum.inl (Subtype.ext
                      (h.trans (congrArg p (Fin.ext (by dsimp only; omega))))), hil⟩
                  · exfalso; exact xa.2 ⟨⟨ib.1 + 1 +
                    1, by omega⟩, by dsimp only; omega, by dsimp only; omega, h.symm⟩
              · rintro (⟨hx, hi0⟩ | ⟨hx, hil⟩)
                · left; have h := congrArg Subtype.val (Sum.inl.inj hx)
                  exact h.trans (congrArg p (Fin.ext (by dsimp only; omega)))
                · right
                  have h := congrArg Subtype.val (Sum.inl.inj hx)
                  exact h.trans (congrArg p (Fin.ext (by dsimp only; omega)))
          · exact (hja ⟨⟨ja.1 + 1, by omega⟩, by dsimp only; omega, by dsimp only; omega, by
              simp only [p', replacedPathEmb_apply]
              have h0 : ja.1 + 1 ≠ 0 := by omega
              have h1 : ja.1 + 1 + 1 ≠ ℓ' := by omega
              simp only [h0, ↓reduceDIte,
                h1]; exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))⟩).elim
        | inr ia =>
          cases b with
          | inl ub =>
            rcases ub with ⟨xb | jb, hjb⟩
            · simp only [Equiv.coe_fn_mk, toV, pathReplaceGraph, p', replacedPathEmb_apply]
              have hnb := hnbr ⟨ia.1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
              have hadj_iff : G.Adj (p ⟨ia.1 + 1, by omega⟩) xb.1 ↔
                  xb.1 = p ⟨ia.1, by omega⟩ ∨ xb.1 = p ⟨ia.1 + 1 + 1, by omega⟩ := by
                have hmem : xb.1 ∈ G.neighborSet (p ⟨ia.1 + 1, by omega⟩) ↔
                    xb.1 = p ⟨ia.1, by omega⟩ ∨ xb.1 = p ⟨ia.1 + 1 + 1, by omega⟩ := by
                  rw [hnb]; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
                simpa [mem_neighborSet] using hmem
              rw [hadj_iff]
              have hne : (ℓ' - 1) ≠ 0 := by omega
              have heq1 : (ℓ' - 1) + 1 = ℓ' := by omega
              simp only [↓reduceDIte, hne, heq1]
              constructor
              · rintro (h | h)
                · by_cases hi0 : ia.1 = 0
                  · left
                    exact ⟨congrArg Sum.inl (Subtype.ext
                      (h.trans (congrArg p (Fin.ext (by dsimp only; omega))))), hi0⟩
                  · exfalso; exact xb.2 ⟨⟨ia.1, by omega⟩, by dsimp only; omega,
                    by dsimp only; omega, h.symm⟩
                · by_cases hil : ia.1 = ℓ - 3
                  · right
                    exact ⟨congrArg Sum.inl (Subtype.ext
                      (h.trans (congrArg p (Fin.ext (by dsimp only; omega))))), hil⟩
                  · exfalso; exact xb.2 ⟨⟨ia.1 + 1 +
                    1, by omega⟩, by dsimp only; omega, by dsimp only; omega, h.symm⟩
              · rintro (⟨hx, hi0⟩ | ⟨hx, hil⟩)
                · left; have h := congrArg Subtype.val (Sum.inl.inj hx)
                  exact h.trans (congrArg p (Fin.ext (by dsimp only; omega)))
                · right
                  have h := congrArg Subtype.val (Sum.inl.inj hx)
                  exact h.trans (congrArg p (Fin.ext (by dsimp only; omega)))
            · exact (hjb ⟨⟨jb.1 + 1, by omega⟩, by dsimp only; omega, by dsimp only; omega, by
                simp only [p', replacedPathEmb_apply]
                have h0 : jb.1 + 1 ≠ 0 := by omega
                have h1 : jb.1 + 1 + 1 ≠ ℓ' := by omega
                simp only [h0, ↓reduceDIte,
                  h1]; exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))⟩).elim
          | inr ib =>
            simp only [Equiv.coe_fn_mk, toV, pathReplaceGraph]
            have hnb := hnbr ⟨ia.1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            have hmem : p ⟨ib.1 + 1, by omega⟩ ∈ G.neighborSet (p ⟨ia.1 + 1, by omega⟩) ↔
                p ⟨ib.1 + 1, by omega⟩ = p ⟨ia.1, by omega⟩ ∨
                p ⟨ib.1 + 1, by omega⟩ = p ⟨ia.1 + 1 + 1, by omega⟩ := by
              rw [hnb]; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
            rw [← mem_neighborSet, hmem]
            constructor
            · rintro (h | h)
              · right; have hv := congrArg Fin.val (p.injective h); dsimp only at hv; omega
              · left; have hv := congrArg Fin.val (p.injective h); dsimp only at hv; omega
            · rintro (h | h)
              · right; exact congrArg p (Fin.ext (by dsimp only; omega))
              · left; exact congrArg p (Fin.ext (by dsimp only; omega)) }
  have hw_eq : ∀ z, pathReplaceWeight wG' ℓ' ℓ p' (pathEndpointWeights r ℓ w p) z = w (iso z) := by
    intro z; cases z with
    | inl u =>
      rcases u with ⟨x | j, hj⟩
      · rfl
      · exact (hj ⟨⟨j.1 + 1, by omega⟩, by dsimp only; omega, by dsimp only; omega, by
          simp only [p', replacedPathEmb_apply]
          have h0 : j.1 + 1 ≠ 0 := by omega
          have h1 : j.1 + 1 + 1 ≠ ℓ' := by omega
          simp only [h0, ↓reduceDIte,
            h1]; exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))⟩).elim
    | inr i =>
      dsimp only [pathReplaceWeight, pathEndpointWeights, iso, toV]
      have h1 : i.1 + 1 + 1 ≠ ℓ := by omega
      simp [h1]
  let S : Finset V := S''.map iso.toEquiv.toEmbedding
  refine ⟨S, by simpa [S] using hcard'', ?_⟩
  rw [isWBDDSolution_iff] at hsol'' ⊢
  refine ⟨le_rfl, fun v hv => ?_⟩
  have hv'' : iso.symm v ∉ S'' := fun h =>
    hv (Finset.mem_map.mpr ⟨iso.symm v, h, by simp⟩)
  have hbound := hsol''.2 (iso.symm v) hv''
  rw [hw_eq, iso.apply_symm_apply] at hbound
  have henc : (G.neighborSet v \ (S : Set V)).encard =
      ((pathReplaceGraph G' ℓ' ℓ hℓ' hℓ p').neighborSet (iso.symm v) \ (S'' : Set _)).encard := by
    have hbij : Set.BijOn iso.symm (G.neighborSet v \ (S : Set V))
        ((pathReplaceGraph G' ℓ' ℓ hℓ' hℓ p').neighborSet (iso.symm v) \ (S'' : Set _)) := by
      refine ⟨fun u ⟨hadj', huS⟩ => ⟨iso.symm.map_rel_iff.mpr hadj', fun hu'' =>
          huS (Finset.mem_map.mpr ⟨iso.symm u, hu'', by simp⟩)⟩,
        fun _ _ _ _ h => iso.symm.injective h, fun u ⟨hadj', hu''⟩ => ⟨iso u,
          ⟨by simpa using (iso.map_rel_iff.mpr hadj'), fun huS => by
            obtain ⟨z, hz, hzEq⟩ := Finset.mem_map.mp huS
            exact hu'' ((iso.injective hzEq) ▸ hz)⟩, iso.symm_apply_apply u⟩⟩
    rw [← hbij.image_eq, hbij.injOn.encard_image]
  rw [henc]; exact hbound

/-- **Lemma 20 (`lemma:wbdd_path`, `main.tex:904–962`)**:
Let `p : Fin ℓ ↪ V` be an inner-degree-2 path of length `ℓ ≥ 5` in `G`, and let `(P_{ℓ'}, w')`
be a valid weighted path (`ℓ' ≥ 5`) with `M(P_{ℓ'}, w') = M(P_ℓ, w^*)` and
`opt(P_{ℓ'}, w') ≤ opt(P_ℓ, w^*)`. Let `Δ := opt(P_ℓ, w^*) - opt(P_{ℓ'}, w')`.
1. If `k < Δ`, then `(G, r, k, w)` has **no** \textsc{WBDD} solution.
2. If `Δ ≤ k`, then `(G, r, k, w)` is a yes-instance of \textsc{WBDD} if and only if the replaced
   instance `(G', r, k - Δ, wG')` is a yes-instance of \textsc{WBDD}. -/
theorem lemma_wbdd_path [Finite V] {G : SimpleGraph V}
    {r k ℓ ℓ' : ℕ} {w : V → ℕ} {p : Fin ℓ ↪ V}
    (hp : IsInnerDegTwoPath G ℓ p) (hℓ' : 5 ≤ ℓ') {w' : Fin ℓ' → ℕ}
    (hw' : IsValidPathWeight r ℓ' w')
    (hopt : pathOpt r ℓ' w' ≤ pathOpt r ℓ (pathEndpointWeights r ℓ w p))
    (hM : charMatrix r ℓ' (by omega) w' =
      charMatrix r ℓ (by have := hp.five_le; omega) (pathEndpointWeights r ℓ w p)) :
    let Δ := pathOpt r ℓ (pathEndpointWeights r ℓ w p) - pathOpt r ℓ' w'
    (k < Δ → ¬ HasWBDDSolution G r k w) ∧
    (Δ ≤ k → (HasWBDDSolution G r k w ↔
      HasWBDDSolution (pathReplaceGraph G ℓ ℓ' hp.five_le hℓ' p) r (k - Δ)
        (pathReplaceWeight w ℓ ℓ' p w'))) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun hlt h => ?_, fun hle => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨S, hS⟩ := hasWBDDSolution_iff.mp h
    obtain ⟨S', hcard', _⟩ := wbdd_path_surgery_forward hp hℓ' hM hS
    have hk := (isWBDDSolution_iff.mp hS).1; omega
  · obtain ⟨S, hS⟩ := hasWBDDSolution_iff.mp h
    obtain ⟨S', hcard', hsol'⟩ := wbdd_path_surgery_forward hp hℓ' hM hS
    have hk := (isWBDDSolution_iff.mp hS).1
    exact hasWBDDSolution_iff.mpr ⟨S', isWBDDSolution_iff.mpr
      ⟨by omega, (isWBDDSolution_iff.mp hsol').2⟩⟩
  · obtain ⟨S', hS'⟩ := hasWBDDSolution_iff.mp h
    obtain ⟨S, hcard, hsol⟩ := wbdd_path_surgery_backward hp hℓ' hw' hM hS'
    have hk' := (isWBDDSolution_iff.mp hS').1
    exact hasWBDDSolution_iff.mpr ⟨S, isWBDDSolution_iff.mpr
      ⟨by omega, (isWBDDSolution_iff.mp hsol).2⟩⟩


end Papers.arxiv_2308_00501

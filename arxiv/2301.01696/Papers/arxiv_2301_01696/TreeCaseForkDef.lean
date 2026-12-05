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

public import Papers.arxiv_2301_01696.GridFamilies
public import Papers.arxiv_2301_01696.TreePrimrec

import Mathlib.Tactic.Linarith

/-!
# Section 4.3 (Unbounded Fork Number): Pattern Graph `forkQ`, Certificate, and Finder

This module defines the Section 4.3 (`arXiv:2301.01696`, `sec:caseF`) quotient pattern `forkQ k a b`
(`def:Q_caseF`, `fig:def_Q_fork`) built from the bipartite cubic `3`-edge-coloured graph `hexWall k`
(`N = 4 * k^2` vertices, edge colours `0, 1, 2` corresponding to `s, m, ℓ`), proves its vertex/edge
characterizations, non-isolation, and valid `k × k` grid-minor certificate `forkQCert k a b`, and
defines the core substitution map `forkCoreMap` (`def:gam_gamE_forks`) and the primitive-recursive
witness finder `findCaseFork`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 1. Vertex Addressing and Pattern Graph `forkQ k a b` (`def:Q_caseF`) -/

section ForkPattern

/-- Vertex `v_i^1` of the gadget for `v < (2k)^2` (`def:Q_caseF`). -/
@[expose]
def forkV1 (v : ℕ) : ℕ := 2 * v

/-- Vertex `v_i^2` of the gadget for `v < (2k)^2` (`def:Q_caseF`). -/
@[expose]
def forkV2 (v : ℕ) : ℕ := 2 * v + 1

/-- Internal vertex `t ∈ [1, a - 1]` on the `s`-path from `v_i^1` to midpoint `s` (`c = 0`). -/
@[expose]
def forkSInt (k a v t : ℕ) : ℕ :=
  2 * (2 * k * (2 * k)) + v * (a - 1) + (t - 1)

/-- Internal vertex `t ∈ [1, b - 1]` on the `m`-path from `v_i^1` to midpoint `m` (`c = 1`). -/
@[expose]
def forkMInt (k a b v t : ℕ) : ℕ :=
  2 * (2 * k * (2 * k)) + (2 * k * (2 * k)) * (a - 1) + v * (b - 1) + (t - 1)

/-- Internal vertex `t ∈ [1, a - 1]` on the bridge `a`-path from `v_i^2` (`t = 0`) to
`v_i^1` (`t = a`). -/
@[expose]
def forkBInt (k a b v t : ℕ) : ℕ :=
  2 * (2 * k * (2 * k)) + (2 * k * (2 * k)) * (a - 1) + (2 * k * (2 * k)) * (b - 1) +
    v * (a - 1) + (t - 1)

/-- Internal vertex `t ∈ [1, b - 1]` on the `ℓ`-path from `v_i^2` to midpoint `ℓ` (`c = 2`). -/
@[expose]
def forkLInt (k a b v t : ℕ) : ℕ :=
  2 * (2 * k * (2 * k)) + 2 * (2 * k * (2 * k)) * (a - 1) + (2 * k * (2 * k)) * (b - 1) +
    v * (b - 1) + (t - 1)

/-- Shared edge-midpoint vertex (`s` for `c = 0`, `m` for `c = 1`, `ℓ` for `c = 2`) for the
`hexWall k` edge `{v, hexWallNbr k v c}`. -/
@[expose]
def forkMid (k a b c v : ℕ) : ℕ :=
  let N := 2 * k * (2 * k)
  let fc : Fin 3 := if h : c < 3 then ⟨c, h⟩ else ⟨0, by omega⟩
  let u := hexWallNbr k v fc
  2 * N + 2 * N * (a - 1) + 2 * N * (b - 1) + 3 * min v u + c

/-- Edges of a length-`len` path from `u₀` to `uEnd` through internal vertices `mid 1, ...,
mid (len - 1)` (`len ≥ 1`). -/
@[expose]
def forkPathEdges (u₀ uEnd len : ℕ) (mid : ℕ → ℕ) : List (ℕ × ℕ) :=
  if len ≤ 1 then [(u₀, uEnd)]
  else [(u₀, mid 1)] ++
    ((List.range (len - 2)).map fun s => (mid (s + 1), mid (s + 2))) ++
    [(mid (len - 1), uEnd)]

/-- Quotient pattern graph `forkQ k a b` (`def:Q_caseF`) for `k ≥ 2`, `1 ≤ a ≤ b`. -/
@[expose]
def forkQ (k a b : ℕ) : Graph :=
  let N := 2 * k * (2 * k)
  let v12 := (List.range N).flatMap fun v => [forkV1 v, forkV2 v]
  let sVerts := (List.range N).flatMap fun v =>
    (List.range (a - 1)).map fun s => forkSInt k a v (s + 1)
  let mVerts := (List.range N).flatMap fun v =>
    (List.range (b - 1)).map fun s => forkMInt k a b v (s + 1)
  let bVerts := (List.range N).flatMap fun v =>
    (List.range (a - 1)).map fun s => forkBInt k a b v (s + 1)
  let lVerts := (List.range N).flatMap fun v =>
    (List.range (b - 1)).map fun s => forkLInt k a b v (s + 1)
  let midVerts := (List.range N).flatMap fun v =>
    (List.range 3).filterMap fun c =>
      let fc : Fin 3 := if h : c < 3 then ⟨c, h⟩ else ⟨0, by omega⟩
      if v < hexWallNbr k v fc then some (forkMid k a b c v) else none
  let edges := (List.range N).flatMap fun v =>
    forkPathEdges (forkV1 v) (forkMid k a b 0 v) a (forkSInt k a v) ++
    forkPathEdges (forkV1 v) (forkMid k a b 1 v) b (forkMInt k a b v) ++
    forkPathEdges (forkV2 v) (forkV1 v) a (forkBInt k a b v) ++
    forkPathEdges (forkV2 v) (forkMid k a b 2 v) b (forkLInt k a b v)
  ⟨v12 ++ sVerts ++ mVerts ++ bVerts ++ lVerts ++ midVerts, edges⟩

/-- Valid `k × k` grid-minor certificate inside `forkQ k a b` (`k ≥ 2`, `1 ≤ a ≤ b`). -/
@[expose]
def forkQCert (k a b : ℕ) : GridMinorCert :=
  let m := 2 * k
  let bagOf (v : ℕ) (coord : ℕ × ℕ) : List (ℕ × (ℕ × ℕ)) :=
    [(forkV1 v, coord), (forkV2 v, coord)] ++
    ((List.range (a - 1)).map fun s => (forkSInt k a v (s + 1), coord)) ++
    ((List.range (b - 1)).map fun s => (forkMInt k a b v (s + 1), coord)) ++
    ((List.range (a - 1)).map fun s => (forkBInt k a b v (s + 1), coord)) ++
    ((List.range (b - 1)).map fun s => (forkLInt k a b v (s + 1), coord)) ++
    ((List.range 3).filterMap fun c =>
      let fc : Fin 3 := if h : c < 3 then ⟨c, h⟩ else ⟨0, by omega⟩
      let u := hexWallNbr k v fc
      if v < u || decide (k ≤ u / m) then some (forkMid k a b c v, coord) else none)
  let cells := (List.range k).flatMap fun r =>
    (List.range k).flatMap fun c =>
      bagOf (r * m + 2 * c) (r, c) ++ bagOf (r * m + (2 * c + 1)) (r, c)
  ⟨forkQ k a b, k, cells⟩

/-! ### 2. Vertex Bounds, Disjointness, and Injectivity -/

theorem forkMid_eq {k a b c v : ℕ} (hc : c < 3) :
    forkMid k a b c v =
      2 * (2 * k * (2 * k)) + 2 * (2 * k * (2 * k)) * (a - 1) +
        2 * (2 * k * (2 * k)) * (b - 1) + 3 * min v (hexWallNbr k v ⟨c, hc⟩) + c := by
  simp [forkMid, hc]

theorem forkMid_symm {k a b c v : ℕ} (hk : 2 ≤ k) (hv : v < 2 * k * (2 * k)) (hc : c < 3) :
    forkMid k a b c (hexWallNbr k v ⟨c, hc⟩) = forkMid k a b c v := by
  rw [forkMid_eq hc, forkMid_eq hc, hexWallNbr_invol hk hv ⟨c, hc⟩, Nat.min_comm]

theorem forkMid_eq_iff {k a b c₁ c₂ v₁ v₂ : ℕ} (hk : 2 ≤ k)
    (hv₁ : v₁ < 2 * k * (2 * k)) (hv₂ : v₂ < 2 * k * (2 * k)) (hc₁ : c₁ < 3) (hc₂ : c₂ < 3) :
    forkMid k a b c₁ v₁ = forkMid k a b c₂ v₂ ↔
      c₁ = c₂ ∧ (v₁ = v₂ ∨ v₁ = hexWallNbr k v₂ ⟨c₂, hc₂⟩) := by
  rw [forkMid_eq hc₁, forkMid_eq hc₂]
  constructor
  · intro heq
    have hrem : (3 * min v₁ (hexWallNbr k v₁ ⟨c₁, hc₁⟩) + c₁) % 3 =
        (3 * min v₂ (hexWallNbr k v₂ ⟨c₂, hc₂⟩) + c₂) % 3 := by
      have : 3 * min v₁ (hexWallNbr k v₁ ⟨c₁, hc₁⟩) + c₁ =
          3 * min v₂ (hexWallNbr k v₂ ⟨c₂, hc₂⟩) + c₂ := by omega
      rw [this]
    have hc : c₁ = c₂ := by omega
    subst hc
    have hmin : min v₁ (hexWallNbr k v₁ ⟨c₁, hc₁⟩) = min v₂ (hexWallNbr k v₂ ⟨c₁, hc₁⟩) := by omega
    refine ⟨rfl, ?_⟩
    rcases min_choice v₁ (hexWallNbr k v₁ ⟨c₁, hc₁⟩) with h1 | h1 <;>
      rcases min_choice v₂ (hexWallNbr k v₂ ⟨c₁, hc₁⟩) with h2 | h2
    · left; omega
    · right; omega
    · right
      have : hexWallNbr k v₁ ⟨c₁, hc₁⟩ = v₂ := by omega
      rw [← this, hexWallNbr_invol hk hv₁ ⟨c₁, hc₁⟩]
    · left
      have : hexWallNbr k v₁ ⟨c₁, hc₁⟩ = hexWallNbr k v₂ ⟨c₁, hc₁⟩ := by omega
      have := congrArg (fun x => hexWallNbr k x ⟨c₁, hc₁⟩) this
      simpa only [hexWallNbr_invol hk hv₁, hexWallNbr_invol hk hv₂] using this
  · rintro ⟨rfl, rfl | rfl⟩
    · rfl
    · rw [hexWallNbr_invol hk hv₂ ⟨c₁, hc₁⟩, Nat.min_comm]

theorem forkV1_lt {k v : ℕ} (hv : v < 2 * k * (2 * k)) :
    forkV1 v < 2 * (2 * k * (2 * k)) := by unfold forkV1; omega

theorem forkV2_lt {k v : ℕ} (hv : v < 2 * k * (2 * k)) :
    forkV2 v < 2 * (2 * k * (2 * k)) := by unfold forkV2; omega

theorem forkV1_ne_forkV2 (v₁ v₂ : ℕ) : forkV1 v₁ ≠ forkV2 v₂ := by
  unfold forkV1 forkV2; omega

theorem forkSInt_bounds {k a v t : ℕ} (hv : v < 2 * k * (2 * k)) (ht1 : 1 ≤ t) (ht2 : t < a) :
    2 * (2 * k * (2 * k)) ≤ forkSInt k a v t ∧
    forkSInt k a v t < 2 * (2 * k * (2 * k)) + (2 * k * (2 * k)) * (a - 1) := by
  unfold forkSInt
  have h1 : (v + 1) * (a - 1) ≤ (2 * k * (2 * k)) * (a - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : v * (a - 1) + (t - 1) < (v + 1) * (a - 1) := by
    rw [Nat.add_mul, one_mul]; omega
  omega

theorem forkMInt_bounds {k a b v t : ℕ} (hv : v < 2 * k * (2 * k)) (ht1 : 1 ≤ t) (ht2 : t < b) :
    2 * (2 * k * (2 * k)) + (2 * k * (2 * k)) * (a - 1) ≤ forkMInt k a b v t ∧
    forkMInt k a b v t <
      2 * (2 * k * (2 * k)) + (2 * k * (2 * k)) * (a - 1) + (2 * k * (2 * k)) * (b - 1) := by
  unfold forkMInt
  have h1 : (v + 1) * (b - 1) ≤ (2 * k * (2 * k)) * (b - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : v * (b - 1) + (t - 1) < (v + 1) * (b - 1) := by
    rw [Nat.add_mul, one_mul]; omega
  omega

theorem forkBInt_bounds {k a b v t : ℕ} (hv : v < 2 * k * (2 * k)) (ht1 : 1 ≤ t) (ht2 : t < a) :
    2 * (2 * k * (2 * k)) + (2 * k * (2 * k)) * (a - 1) + (2 * k * (2 * k)) * (b - 1) ≤
      forkBInt k a b v t ∧
    forkBInt k a b v t <
      2 * (2 * k * (2 * k)) + 2 * (2 * k * (2 * k)) * (a - 1) + (2 * k * (2 * k)) * (b - 1) := by
  unfold forkBInt
  have h1 : (v + 1) * (a - 1) ≤ (2 * k * (2 * k)) * (a - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : v * (a - 1) + (t - 1) < (v + 1) * (a - 1) := by
    rw [Nat.add_mul, one_mul]; omega
  have h3 : 2 * (2 * k * (2 * k)) * (a - 1) =
      (2 * k * (2 * k)) * (a - 1) + (2 * k * (2 * k)) * (a - 1) := by ring
  omega

theorem forkLInt_bounds {k a b v t : ℕ} (hv : v < 2 * k * (2 * k)) (ht1 : 1 ≤ t) (ht2 : t < b) :
    2 * (2 * k * (2 * k)) + 2 * (2 * k * (2 * k)) * (a - 1) + (2 * k * (2 * k)) * (b - 1) ≤
      forkLInt k a b v t ∧
    forkLInt k a b v t <
      2 * (2 * k * (2 * k)) + 2 * (2 * k * (2 * k)) * (a - 1) +
        2 * (2 * k * (2 * k)) * (b - 1) := by
  unfold forkLInt
  have h1 : (v + 1) * (b - 1) ≤ (2 * k * (2 * k)) * (b - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : v * (b - 1) + (t - 1) < (v + 1) * (b - 1) := by
    rw [Nat.add_mul, one_mul]; omega
  have h3 : 2 * (2 * k * (2 * k)) * (b - 1) =
      (2 * k * (2 * k)) * (b - 1) + (2 * k * (2 * k)) * (b - 1) := by ring
  omega

theorem forkMid_ge {k a b c v : ℕ} :
    2 * (2 * k * (2 * k)) + 2 * (2 * k * (2 * k)) * (a - 1) +
      2 * (2 * k * (2 * k)) * (b - 1) ≤ forkMid k a b c v := by
  unfold forkMid; dsimp only; omega

private theorem fork_two_mul_eq {n m : ℕ} : 2 * n * m = n * m + n * m := by ring

private theorem forkV1_lt_forkMid {k a b c v₁ v₂ : ℕ} (hv : v₁ < 2 * k * (2 * k)) :
    forkV1 v₁ < forkMid k a b c v₂ := by
  have h1 := forkV1_lt hv
  have h2 := forkMid_ge (k := k) (a := a) (b := b) (c := c) (v := v₂)
  omega

private theorem forkV2_lt_forkMid {k a b c v₁ v₂ : ℕ} (hv : v₁ < 2 * k * (2 * k)) :
    forkV2 v₁ < forkMid k a b c v₂ := by
  have h1 := forkV2_lt hv
  have h2 := forkMid_ge (k := k) (a := a) (b := b) (c := c) (v := v₂)
  omega

private theorem forkSInt_lt_forkMid {k a b c v₁ v₂ t : ℕ}
    (hv : v₁ < 2 * k * (2 * k)) (ht1 : 1 ≤ t) (ht2 : t < a) :
    forkSInt k a v₁ t < forkMid k a b c v₂ := by
  have h1 := (forkSInt_bounds hv ht1 ht2).2
  have h2 := forkMid_ge (k := k) (a := a) (b := b) (c := c) (v := v₂)
  have ha := fork_two_mul_eq (n := 2 * k * (2 * k)) (m := a - 1)
  omega

private theorem forkMInt_lt_forkMid {k a b c v₁ v₂ t : ℕ}
    (hv : v₁ < 2 * k * (2 * k)) (ht1 : 1 ≤ t) (ht2 : t < b) :
    forkMInt k a b v₁ t < forkMid k a b c v₂ := by
  have h1 := (forkMInt_bounds (a := a) hv ht1 ht2).2
  have h2 := forkMid_ge (k := k) (a := a) (b := b) (c := c) (v := v₂)
  have ha := fork_two_mul_eq (n := 2 * k * (2 * k)) (m := a - 1)
  have hb := fork_two_mul_eq (n := 2 * k * (2 * k)) (m := b - 1)
  omega

private theorem forkLInt_lt_forkMid {k a b c v₁ v₂ t : ℕ}
    (hv : v₁ < 2 * k * (2 * k)) (ht1 : 1 ≤ t) (ht2 : t < b) :
    forkLInt k a b v₁ t < forkMid k a b c v₂ := by
  have h1 := (forkLInt_bounds (a := a) hv ht1 ht2).2
  have h2 := forkMid_ge (k := k) (a := a) (b := b) (c := c) (v := v₂)
  omega

theorem forkSInt_inj {k a v₁ v₂ t₁ t₂ : ℕ} (ht₁1 : 1 ≤ t₁) (ht₁2 : t₁ < a)
    (ht₂1 : 1 ≤ t₂) (ht₂2 : t₂ < a) (h : forkSInt k a v₁ t₁ = forkSInt k a v₂ t₂) :
    v₁ = v₂ ∧ t₁ = t₂ := by
  unfold forkSInt at h
  have h0 : (a - 1) * v₁ + (t₁ - 1) = (a - 1) * v₂ + (t₂ - 1) := by
    rw [Nat.mul_comm _ v₁, Nat.mul_comm _ v₂]; omega
  have hpos : 0 < a - 1 := by omega
  have hdiv : ((a - 1) * v₁ + (t₁ - 1)) / (a - 1) = ((a - 1) * v₂ + (t₂ - 1)) / (a - 1) :=
    congrArg (· / (a - 1)) h0
  rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos,
    Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at hdiv
  have hv : v₁ = v₂ := by omega
  subst hv; exact ⟨rfl, by omega⟩

theorem forkMInt_inj {k a b v₁ v₂ t₁ t₂ : ℕ} (ht₁1 : 1 ≤ t₁) (ht₁2 : t₁ < b)
    (ht₂1 : 1 ≤ t₂) (ht₂2 : t₂ < b) (h : forkMInt k a b v₁ t₁ = forkMInt k a b v₂ t₂) :
    v₁ = v₂ ∧ t₁ = t₂ := by
  unfold forkMInt at h
  have h0 : (b - 1) * v₁ + (t₁ - 1) = (b - 1) * v₂ + (t₂ - 1) := by
    rw [Nat.mul_comm _ v₁, Nat.mul_comm _ v₂]; omega
  have hpos : 0 < b - 1 := by omega
  have hdiv : ((b - 1) * v₁ + (t₁ - 1)) / (b - 1) = ((b - 1) * v₂ + (t₂ - 1)) / (b - 1) :=
    congrArg (· / (b - 1)) h0
  rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos,
    Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at hdiv
  have hv : v₁ = v₂ := by omega
  subst hv; exact ⟨rfl, by omega⟩

theorem forkBInt_inj {k a b v₁ v₂ t₁ t₂ : ℕ} (ht₁1 : 1 ≤ t₁) (ht₁2 : t₁ < a)
    (ht₂1 : 1 ≤ t₂) (ht₂2 : t₂ < a) (h : forkBInt k a b v₁ t₁ = forkBInt k a b v₂ t₂) :
    v₁ = v₂ ∧ t₁ = t₂ := by
  unfold forkBInt at h
  have h0 : (a - 1) * v₁ + (t₁ - 1) = (a - 1) * v₂ + (t₂ - 1) := by
    rw [Nat.mul_comm _ v₁, Nat.mul_comm _ v₂]; omega
  have hpos : 0 < a - 1 := by omega
  have hdiv : ((a - 1) * v₁ + (t₁ - 1)) / (a - 1) = ((a - 1) * v₂ + (t₂ - 1)) / (a - 1) :=
    congrArg (· / (a - 1)) h0
  rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos,
    Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at hdiv
  have hv : v₁ = v₂ := by omega
  subst hv; exact ⟨rfl, by omega⟩

theorem forkLInt_inj {k a b v₁ v₂ t₁ t₂ : ℕ} (ht₁1 : 1 ≤ t₁) (ht₁2 : t₁ < b)
    (ht₂1 : 1 ≤ t₂) (ht₂2 : t₂ < b) (h : forkLInt k a b v₁ t₁ = forkLInt k a b v₂ t₂) :
    v₁ = v₂ ∧ t₁ = t₂ := by
  unfold forkLInt at h
  have h0 : (b - 1) * v₁ + (t₁ - 1) = (b - 1) * v₂ + (t₂ - 1) := by
    rw [Nat.mul_comm _ v₁, Nat.mul_comm _ v₂]; omega
  have hpos : 0 < b - 1 := by omega
  have hdiv : ((b - 1) * v₁ + (t₁ - 1)) / (b - 1) = ((b - 1) * v₂ + (t₂ - 1)) / (b - 1) :=
    congrArg (· / (b - 1)) h0
  rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos,
    Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at hdiv
  have hv : v₁ = v₂ := by omega
  subst hv; exact ⟨rfl, by omega⟩

/-! ### 3. Vertex/Edge Characterization and `forkQ_noIso` -/

theorem forkQ_mem_vertices_iff {k a b q : ℕ} (hk : 2 ≤ k) :
    q ∈ (forkQ k a b).vertices ↔
      (∃ v < 2 * k * (2 * k), q = forkV1 v ∨ q = forkV2 v) ∨
      (∃ v < 2 * k * (2 * k), ∃ t, 1 ≤ t ∧ t < a ∧ q = forkSInt k a v t) ∨
      (∃ v < 2 * k * (2 * k), ∃ t, 1 ≤ t ∧ t < b ∧ q = forkMInt k a b v t) ∨
      (∃ v < 2 * k * (2 * k), ∃ t, 1 ≤ t ∧ t < a ∧ q = forkBInt k a b v t) ∨
      (∃ v < 2 * k * (2 * k), ∃ t, 1 ≤ t ∧ t < b ∧ q = forkLInt k a b v t) ∨
      (∃ v < 2 * k * (2 * k), ∃ c < 3, q = forkMid k a b c v) := by
  unfold forkQ
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    List.mem_range, List.mem_cons, List.mem_nil_iff, or_false]
  constructor
  · rintro (((((⟨v, hv, hq⟩ | ⟨v, hv, s, hs, rfl⟩) | ⟨v, hv, s, hs, rfl⟩) |
        ⟨v, hv, s, hs, rfl⟩) | ⟨v, hv, s, hs, rfl⟩) | ⟨v, hv, c, hc, hmid⟩)
    · exact Or.inl ⟨v, hv, hq⟩
    · exact Or.inr (Or.inl ⟨v, hv, s + 1, by omega, by omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨v, hv, s + 1, by omega, by omega, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, s + 1, by omega, by omega, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, s + 1, by omega, by omega, rfl⟩))))
    · simp only [hc, ↓reduceDIte] at hmid
      split_ifs at hmid with hlt
      simp only [Option.some.injEq] at hmid
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, c, hc, hmid.symm⟩))))
  · rintro (⟨v, hv, hq⟩ | ⟨v, hv, t, ht1, ht2, rfl⟩ | ⟨v, hv, t, ht1, ht2, rfl⟩ |
        ⟨v, hv, t, ht1, ht2, rfl⟩ | ⟨v, hv, t, ht1, ht2, rfl⟩ | ⟨v, hv, c, hc, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨v, hv, hq⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨v, hv, t - 1, by omega,
        by rw [Nat.sub_add_cancel ht1]⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨v, hv, t - 1, by omega,
        by rw [Nat.sub_add_cancel ht1]⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨v, hv, t - 1, by omega, by rw [Nat.sub_add_cancel ht1]⟩))
    · exact Or.inl (Or.inr ⟨v, hv, t - 1, by omega, by rw [Nat.sub_add_cancel ht1]⟩)
    · right
      have hadj := hexWallNbr_adj hk hv ⟨c, hc⟩
      have hne := (hexWall k).toSimpleGraph.ne_of_adj hadj
      have hlt_u : hexWallNbr k v ⟨c, hc⟩ < 2 * k * (2 * k) :=
        ((hexWall_adj_iff hk).mp hadj).2.1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨v, hv, c, hc, by simp [hc, hlt]⟩
      · refine ⟨hexWallNbr k v ⟨c, hc⟩, hlt_u, c, hc, ?_⟩
        have hlt' : hexWallNbr k v ⟨c, hc⟩ < hexWallNbr k (hexWallNbr k v ⟨c, hc⟩) ⟨c, hc⟩ := by
          rw [hexWallNbr_invol hk hv ⟨c, hc⟩]; exact hgt
        simp [hc, hlt', forkMid_symm hk hv hc]

theorem mem_forkPathEdges_iff {u₀ uEnd len : ℕ} {mid : ℕ → ℕ} {e : ℕ × ℕ} (hlen : 1 ≤ len) :
    e ∈ forkPathEdges u₀ uEnd len mid ↔
      (len = 1 ∧ e = (u₀, uEnd)) ∨
      (2 ≤ len ∧
        (e = (u₀, mid 1) ∨
         (∃ t, 1 ≤ t ∧ t + 1 < len ∧ e = (mid t, mid (t + 1))) ∨
         e = (mid (len - 1), uEnd))) := by
  unfold forkPathEdges
  by_cases h1 : len ≤ 1
  · have he : len = 1 := by omega
    subst he
    simp only [le_refl, ↓reduceIte, List.mem_singleton, true_and,
      show ¬(2 ≤ 1) by omega, false_and, or_false]
  · simp only [h1, ↓reduceIte, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range,
      show len ≠ 1 by omega, false_and, false_or, show 2 ≤ len by omega, true_and]
    constructor
    · rintro ((rfl | ⟨s, hs, rfl⟩) | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨s + 1, by omega, by omega, rfl⟩)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | ⟨t, ht1, ht2, rfl⟩ | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨t - 1, by omega,
          Prod.ext (by rw [Nat.sub_add_cancel ht1])
            (by rw [show t - 1 + 2 = t + 1 by omega])⟩)
      · exact Or.inr rfl

theorem forkQ_mem_edges_iff {k a b : ℕ} {e : ℕ × ℕ} :
    e ∈ (forkQ k a b).edges ↔
      ∃ v < 2 * k * (2 * k),
        e ∈ forkPathEdges (forkV1 v) (forkMid k a b 0 v) a (forkSInt k a v) ∨
        e ∈ forkPathEdges (forkV1 v) (forkMid k a b 1 v) b (forkMInt k a b v) ∨
        e ∈ forkPathEdges (forkV2 v) (forkV1 v) a (forkBInt k a b v) ∨
        e ∈ forkPathEdges (forkV2 v) (forkMid k a b 2 v) b (forkLInt k a b v) := by
  unfold forkQ
  simp only [List.mem_flatMap, List.mem_range, List.mem_append, or_assoc]

/-- Endpoint helper: `forkQ` adjacency along any edge of `forkPathEdges`. -/
theorem forkQ_adj_of_mem_edges {k a b u w : ℕ} (hne : u ≠ w) (he : (u, w) ∈ (forkQ k a b).edges) :
    (forkQ k a b).toSimpleGraph.Adj u w := by
  rw [Graph.toSimpleGraph_adj]; exact ⟨hne, Or.inl he⟩

theorem forkQ_noIso {k a b : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    NoIsolated (forkQ k a b).induced := by
  rintro ⟨q, hq⟩
  rcases (forkQ_mem_vertices_iff hk).mp hq with
    ⟨v, hv, rfl | rfl⟩ | ⟨v, hv, t, ht1, ht2, rfl⟩ | ⟨v, hv, t, ht1, ht2, rfl⟩ |
    ⟨v, hv, t, ht1, ht2, rfl⟩ | ⟨v, hv, t, ht1, ht2, rfl⟩ | ⟨v, hv, c, hc, rfl⟩
  · by_cases ha1 : a = 1
    · refine ⟨⟨forkV2 v, (forkQ_mem_vertices_iff hk).mpr (Or.inl ⟨v, hv, Or.inr rfl⟩)⟩, ?_⟩
      exact (forkQ_adj_of_mem_edges (forkV1_ne_forkV2 v v).symm
        (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inr (Or.inl
          ((mem_forkPathEdges_iff ha).mpr (Or.inl ⟨ha1, rfl⟩))))⟩)).symm
    · refine ⟨⟨forkSInt k a v 1, (forkQ_mem_vertices_iff hk).mpr
        (Or.inr (Or.inl ⟨v, hv, 1, le_rfl, by omega, rfl⟩))⟩, ?_⟩
      exact forkQ_adj_of_mem_edges (fun h => by
        simp only [Function.Embedding.coe_subtype] at h
        have h1 := forkV1_lt hv
        have h2 := (forkSInt_bounds hv le_rfl (by omega : 1 < a)).1; omega)
        (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inl
          ((mem_forkPathEdges_iff ha).mpr (Or.inr ⟨by omega, Or.inl rfl⟩))⟩)
  · by_cases ha1 : a = 1
    · refine ⟨⟨forkV1 v, (forkQ_mem_vertices_iff hk).mpr (Or.inl ⟨v, hv, Or.inl rfl⟩)⟩, ?_⟩
      exact forkQ_adj_of_mem_edges (forkV1_ne_forkV2 v v).symm
        (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inr (Or.inl
          ((mem_forkPathEdges_iff ha).mpr (Or.inl ⟨ha1, rfl⟩))))⟩)
    · refine ⟨⟨forkBInt k a b v 1, (forkQ_mem_vertices_iff hk).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, 1, le_rfl, by omega, rfl⟩))))⟩, ?_⟩
      exact forkQ_adj_of_mem_edges (fun h => by
        simp only [Function.Embedding.coe_subtype] at h
        have h1 := forkV2_lt hv
        have h2 := (forkBInt_bounds (b := b) hv le_rfl (by omega : 1 < a)).1; omega)
        (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inr (Or.inl
          ((mem_forkPathEdges_iff ha).mpr (Or.inr ⟨by omega, Or.inl rfl⟩))))⟩)
  · by_cases ht_last : t + 1 < a
    · refine ⟨⟨forkSInt k a v (t + 1), (forkQ_mem_vertices_iff hk).mpr
        (Or.inr (Or.inl ⟨v, hv, t + 1, by omega, ht_last, rfl⟩))⟩, ?_⟩
      exact forkQ_adj_of_mem_edges
        (fun h => by have := (forkSInt_inj ht1 ht2 (by omega) ht_last h).2; omega)
        (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inl
          ((mem_forkPathEdges_iff ha).mpr
            (Or.inr ⟨by omega, Or.inr (Or.inl ⟨t, ht1, ht_last, rfl⟩)⟩))⟩)
    · have hte : t = a - 1 := by omega
      subst hte
      refine ⟨⟨forkMid k a b 0 v, (forkQ_mem_vertices_iff hk).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, 0, by omega, rfl⟩)))))⟩, ?_⟩
      exact forkQ_adj_of_mem_edges (ne_of_lt (forkSInt_lt_forkMid hv ht1 ht2))
        (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inl
          ((mem_forkPathEdges_iff ha).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩))⟩)
  · by_cases ht_last : t + 1 < b
    · refine ⟨⟨forkMInt k a b v (t + 1), (forkQ_mem_vertices_iff hk).mpr
        (Or.inr (Or.inr (Or.inl ⟨v, hv, t + 1, by omega, ht_last, rfl⟩)))⟩, ?_⟩
      exact forkQ_adj_of_mem_edges
        (fun h => by have := (forkMInt_inj ht1 ht2 (by omega) ht_last h).2; omega)
        (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inl
          ((mem_forkPathEdges_iff hb).mpr
            (Or.inr ⟨by omega, Or.inr (Or.inl ⟨t, ht1, ht_last, rfl⟩)⟩)))⟩)
    · have hte : t = b - 1 := by omega
      subst hte
      refine ⟨⟨forkMid k a b 1 v, (forkQ_mem_vertices_iff hk).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, 1, by omega, rfl⟩)))))⟩, ?_⟩
      exact forkQ_adj_of_mem_edges (ne_of_lt (forkMInt_lt_forkMid hv ht1 ht2))
        (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inl
          ((mem_forkPathEdges_iff hb).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩)))⟩)
  · by_cases ht_last : t + 1 < a
    · refine ⟨⟨forkBInt k a b v (t + 1), (forkQ_mem_vertices_iff hk).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, t + 1, by omega, ht_last, rfl⟩))))⟩, ?_⟩
      exact forkQ_adj_of_mem_edges
        (fun h => by have := (forkBInt_inj ht1 ht2 (by omega) ht_last h).2; omega)
        (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inr (Or.inl
          ((mem_forkPathEdges_iff ha).mpr
            (Or.inr ⟨by omega, Or.inr (Or.inl ⟨t, ht1, ht_last, rfl⟩)⟩))))⟩)
    · have hte : t = a - 1 := by omega
      subst hte
      refine ⟨⟨forkV1 v, (forkQ_mem_vertices_iff hk).mpr (Or.inl ⟨v, hv, Or.inl rfl⟩)⟩, ?_⟩
      exact forkQ_adj_of_mem_edges (fun h => by
        simp only [Function.Embedding.coe_subtype] at h
        have h1 := (forkBInt_bounds (b := b) hv ht1 ht2).1
        have h2 := forkV1_lt hv; omega)
        (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inr (Or.inl
          ((mem_forkPathEdges_iff ha).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩))))⟩)
  · by_cases ht_last : t + 1 < b
    · refine ⟨⟨forkLInt k a b v (t + 1), (forkQ_mem_vertices_iff hk).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, t + 1, by omega, ht_last, rfl⟩)))))⟩, ?_⟩
      exact forkQ_adj_of_mem_edges
        (fun h => by have := (forkLInt_inj ht1 ht2 (by omega) ht_last h).2; omega)
        (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inr (Or.inr
          ((mem_forkPathEdges_iff hb).mpr
            (Or.inr ⟨by omega, Or.inr (Or.inl ⟨t, ht1, ht_last, rfl⟩)⟩))))⟩)
    · have hte : t = b - 1 := by omega
      subst hte
      refine ⟨⟨forkMid k a b 2 v, (forkQ_mem_vertices_iff hk).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, 2, by omega, rfl⟩)))))⟩, ?_⟩
      exact forkQ_adj_of_mem_edges (ne_of_lt (forkLInt_lt_forkMid hv ht1 ht2))
        (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inr (Or.inr
          ((mem_forkPathEdges_iff hb).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩))))⟩)
  · have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hc3 with rfl | rfl | rfl
    · by_cases ha1 : a = 1
      · refine ⟨⟨forkV1 v, (forkQ_mem_vertices_iff hk).mpr (Or.inl ⟨v, hv, Or.inl rfl⟩)⟩, ?_⟩
        exact (forkQ_adj_of_mem_edges (ne_of_lt (forkV1_lt_forkMid hv))
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inl
            ((mem_forkPathEdges_iff ha).mpr (Or.inl ⟨ha1, rfl⟩))⟩)).symm
      · refine ⟨⟨forkSInt k a v (a - 1), (forkQ_mem_vertices_iff hk).mpr
          (Or.inr (Or.inl ⟨v, hv, a - 1, by omega, by omega, rfl⟩))⟩, ?_⟩
        exact (forkQ_adj_of_mem_edges
          (ne_of_lt (forkSInt_lt_forkMid hv (by omega) (by omega)))
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inl
            ((mem_forkPathEdges_iff ha).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩))⟩)).symm
    · by_cases hb1 : b = 1
      · refine ⟨⟨forkV1 v, (forkQ_mem_vertices_iff hk).mpr (Or.inl ⟨v, hv, Or.inl rfl⟩)⟩, ?_⟩
        exact (forkQ_adj_of_mem_edges (ne_of_lt (forkV1_lt_forkMid hv))
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inl
            ((mem_forkPathEdges_iff hb).mpr (Or.inl ⟨hb1, rfl⟩)))⟩)).symm
      · refine ⟨⟨forkMInt k a b v (b - 1), (forkQ_mem_vertices_iff hk).mpr
          (Or.inr (Or.inr (Or.inl ⟨v, hv, b - 1, by omega, by omega, rfl⟩)))⟩, ?_⟩
        exact (forkQ_adj_of_mem_edges
          (ne_of_lt (forkMInt_lt_forkMid hv (by omega) (by omega)))
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inl
            ((mem_forkPathEdges_iff hb).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩)))⟩)).symm
    · by_cases hb1 : b = 1
      · refine ⟨⟨forkV2 v, (forkQ_mem_vertices_iff hk).mpr (Or.inl ⟨v, hv, Or.inr rfl⟩)⟩, ?_⟩
        exact (forkQ_adj_of_mem_edges (ne_of_lt (forkV2_lt_forkMid hv))
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inr (Or.inr
            ((mem_forkPathEdges_iff hb).mpr (Or.inl ⟨hb1, rfl⟩))))⟩)).symm
      · refine ⟨⟨forkLInt k a b v (b - 1), (forkQ_mem_vertices_iff hk).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, b - 1, by omega, by omega, rfl⟩)))))⟩, ?_⟩
        exact (forkQ_adj_of_mem_edges
          (ne_of_lt (forkLInt_lt_forkMid hv (by omega) (by omega)))
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inr (Or.inr
            ((mem_forkPathEdges_iff hb).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩))))⟩)).symm

/-! ### 4. Valid Grid-Minor Certificate `forkQCert_valid` -/

private theorem forkQCert_mem_cell_iff {k a b q r c : ℕ} :
    (q, (r, c)) ∈ (forkQCert k a b).cell ↔
      r < k ∧ c < k ∧
      ∃ v, (v = r * (2 * k) + 2 * c ∨ v = r * (2 * k) + (2 * c + 1)) ∧
        ((q = forkV1 v ∨ q = forkV2 v) ∨
         (∃ t, 1 ≤ t ∧ t < a ∧ q = forkSInt k a v t) ∨
         (∃ t, 1 ≤ t ∧ t < b ∧ q = forkMInt k a b v t) ∨
         (∃ t, 1 ≤ t ∧ t < a ∧ q = forkBInt k a b v t) ∨
         (∃ t, 1 ≤ t ∧ t < b ∧ q = forkLInt k a b v t) ∨
         (∃ (i : ℕ) (hi : i < 3), (v < hexWallNbr k v ⟨i, hi⟩ ∨
            k ≤ hexWallNbr k v ⟨i, hi⟩ / (2 * k)) ∧
            q = forkMid k a b i v)) := by
  unfold forkQCert
  simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_filterMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨r', hr', c', hc', hbag | hbag⟩
    · rcases hbag with (((((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨s, hs, rfl, rfl, rfl⟩) |
          ⟨s, hs, rfl, rfl, rfl⟩) | ⟨s, hs, rfl, rfl, rfl⟩) | ⟨s, hs, rfl, rfl, rfl⟩) |
          ⟨i, hi, hmid⟩
      · exact ⟨hr', hc', r * (2 * k) + 2 * c, Or.inl rfl, Or.inl (Or.inl rfl)⟩
      · exact ⟨hr', hc', r * (2 * k) + 2 * c, Or.inl rfl, Or.inl (Or.inr rfl)⟩
      · exact ⟨hr', hc', r' * (2 * k) + 2 * c', Or.inl rfl,
          Or.inr (Or.inl ⟨s + 1, by omega, by omega, rfl⟩)⟩
      · exact ⟨hr', hc', r' * (2 * k) + 2 * c', Or.inl rfl,
          Or.inr (Or.inr (Or.inl ⟨s + 1, by omega, by omega, rfl⟩))⟩
      · exact ⟨hr', hc', r' * (2 * k) + 2 * c', Or.inl rfl,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨s + 1, by omega, by omega, rfl⟩)))⟩
      · exact ⟨hr', hc', r' * (2 * k) + 2 * c', Or.inl rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s + 1, by omega, by omega, rfl⟩))))⟩
      · simp only [hi, ↓reduceDIte] at hmid
        split_ifs at hmid with hcnd
        simp only [Option.some.injEq, Prod.mk.injEq] at hmid
        rcases hmid with ⟨rfl, rfl, rfl⟩
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcnd
        exact ⟨hr', hc', r' * (2 * k) + 2 * c', Or.inl rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, hcnd, rfl⟩))))⟩
    · rcases hbag with (((((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨s, hs, rfl, rfl, rfl⟩) |
          ⟨s, hs, rfl, rfl, rfl⟩) | ⟨s, hs, rfl, rfl, rfl⟩) | ⟨s, hs, rfl, rfl, rfl⟩) |
          ⟨i, hi, hmid⟩
      · exact ⟨hr', hc', r * (2 * k) + (2 * c + 1), Or.inr rfl, Or.inl (Or.inl rfl)⟩
      · exact ⟨hr', hc', r * (2 * k) + (2 * c + 1), Or.inr rfl, Or.inl (Or.inr rfl)⟩
      · exact ⟨hr', hc', r' * (2 * k) + (2 * c' + 1), Or.inr rfl,
          Or.inr (Or.inl ⟨s + 1, by omega, by omega, rfl⟩)⟩
      · exact ⟨hr', hc', r' * (2 * k) + (2 * c' + 1), Or.inr rfl,
          Or.inr (Or.inr (Or.inl ⟨s + 1, by omega, by omega, rfl⟩))⟩
      · exact ⟨hr', hc', r' * (2 * k) + (2 * c' + 1), Or.inr rfl,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨s + 1, by omega, by omega, rfl⟩)))⟩
      · exact ⟨hr', hc', r' * (2 * k) + (2 * c' + 1), Or.inr rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s + 1, by omega, by omega, rfl⟩))))⟩
      · simp only [hi, ↓reduceDIte] at hmid
        split_ifs at hmid with hcnd
        simp only [Option.some.injEq, Prod.mk.injEq] at hmid
        rcases hmid with ⟨rfl, rfl, rfl⟩
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcnd
        exact ⟨hr', hc', r' * (2 * k) + (2 * c' + 1), Or.inr rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, hcnd, rfl⟩))))⟩
  · rintro ⟨hr, hc, v, rfl | rfl, (rfl | rfl) | ⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩ |
        ⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩ | ⟨i, hi, hcnd, rfl⟩⟩
    · exact ⟨r, hr, c, hc,
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩))))))⟩
    · exact ⟨r, hr, c, hc,
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, rfl, rfl⟩))))))⟩
    · exact ⟨r, hr, c, hc, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨t - 1, by omega, by rw [Nat.sub_add_cancel ht1], rfl, rfl⟩)))))⟩
    · exact ⟨r, hr, c, hc, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨t - 1, by omega, by rw [Nat.sub_add_cancel ht1], rfl, rfl⟩))))⟩
    · exact ⟨r, hr, c, hc, Or.inl (Or.inl (Or.inl (Or.inr
        ⟨t - 1, by omega, by rw [Nat.sub_add_cancel ht1], rfl, rfl⟩)))⟩
    · exact ⟨r, hr, c, hc, Or.inl (Or.inl (Or.inr
        ⟨t - 1, by omega, by rw [Nat.sub_add_cancel ht1], rfl, rfl⟩))⟩
    · refine ⟨r, hr, c, hc, Or.inl (Or.inr ⟨i, hi, ?_⟩)⟩
      set v' := r * (2 * k) + 2 * c
      have hb : (decide (v' < hexWallNbr k v' ⟨i, hi⟩) ||
          decide (k ≤ hexWallNbr k v' ⟨i, hi⟩ / (2 * k))) = true := by
        simp [Bool.or_eq_true, hcnd]
      simp [hi, hb]
    · exact ⟨r, hr, c, hc,
        Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩))))))⟩
    · exact ⟨r, hr, c, hc,
        Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, rfl, rfl⟩))))))⟩
    · exact ⟨r, hr, c, hc, Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨t - 1, by omega, by rw [Nat.sub_add_cancel ht1], rfl, rfl⟩)))))⟩
    · exact ⟨r, hr, c, hc, Or.inr (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨t - 1, by omega, by rw [Nat.sub_add_cancel ht1], rfl, rfl⟩))))⟩
    · exact ⟨r, hr, c, hc, Or.inr (Or.inl (Or.inl (Or.inr
        ⟨t - 1, by omega, by rw [Nat.sub_add_cancel ht1], rfl, rfl⟩)))⟩
    · exact ⟨r, hr, c, hc, Or.inr (Or.inl (Or.inr
        ⟨t - 1, by omega, by rw [Nat.sub_add_cancel ht1], rfl, rfl⟩))⟩
    · refine ⟨r, hr, c, hc, Or.inr (Or.inr ⟨i, hi, ?_⟩)⟩
      set v' := r * (2 * k) + (2 * c + 1)
      have hb : (decide (v' < hexWallNbr k v' ⟨i, hi⟩) ||
          decide (k ≤ hexWallNbr k v' ⟨i, hi⟩ / (2 * k))) = true := by
        simp [Bool.or_eq_true, hcnd]
      simp [hi, hb]

private theorem fork_bag_v_lt {k r c : ℕ} (hr : r < k) (hc : c < k) :
    r * (2 * k) + 2 * c < 2 * k * (2 * k) ∧ r * (2 * k) + (2 * c + 1) < 2 * k * (2 * k) := by
  constructor <;> nlinarith

private theorem fork_bag_mid_adj {k a b r c v i : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hr : r < k) (hc : c < k) (hi : i < 3)
    (hv : v = r * (2 * k) + 2 * c ∨ v = r * (2 * k) + (2 * c + 1)) :
    ∃ w, (w, (r, c)) ∈ (forkQCert k a b).cell ∧
      (forkQ k a b).toSimpleGraph.Adj w (forkMid k a b i v) := by
  have hvlt : v < 2 * k * (2 * k) := by
    rcases hv with rfl | rfl
    · exact (fork_bag_v_lt hr hc).1
    · exact (fork_bag_v_lt hr hc).2
  have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi3 with rfl | rfl | rfl
  · by_cases ha1 : a = 1
    · refine ⟨forkV1 v, forkQCert_mem_cell_iff.mpr ⟨hr, hc, v, hv, Or.inl (Or.inl rfl)⟩, ?_⟩
      exact forkQ_adj_of_mem_edges (ne_of_lt (forkV1_lt_forkMid hvlt))
        (forkQ_mem_edges_iff.mpr ⟨v, hvlt, Or.inl
          ((mem_forkPathEdges_iff ha).mpr (Or.inl ⟨ha1, rfl⟩))⟩)
    · refine ⟨forkSInt k a v (a - 1),
        forkQCert_mem_cell_iff.mpr ⟨hr, hc, v, hv,
          Or.inr (Or.inl ⟨a - 1, by omega, by omega, rfl⟩)⟩, ?_⟩
      exact forkQ_adj_of_mem_edges
        (ne_of_lt (forkSInt_lt_forkMid hvlt (by omega) (by omega)))
        (forkQ_mem_edges_iff.mpr ⟨v, hvlt, Or.inl
          ((mem_forkPathEdges_iff ha).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩))⟩)
  · by_cases hb1 : b = 1
    · refine ⟨forkV1 v, forkQCert_mem_cell_iff.mpr ⟨hr, hc, v, hv, Or.inl (Or.inl rfl)⟩, ?_⟩
      exact forkQ_adj_of_mem_edges (ne_of_lt (forkV1_lt_forkMid hvlt))
        (forkQ_mem_edges_iff.mpr ⟨v, hvlt, Or.inr (Or.inl
          ((mem_forkPathEdges_iff hb).mpr (Or.inl ⟨hb1, rfl⟩)))⟩)
    · refine ⟨forkMInt k a b v (b - 1),
        forkQCert_mem_cell_iff.mpr ⟨hr, hc, v, hv,
          Or.inr (Or.inr (Or.inl ⟨b - 1, by omega, by omega, rfl⟩))⟩, ?_⟩
      exact forkQ_adj_of_mem_edges
        (ne_of_lt (forkMInt_lt_forkMid hvlt (by omega) (by omega)))
        (forkQ_mem_edges_iff.mpr ⟨v, hvlt, Or.inr (Or.inl
          ((mem_forkPathEdges_iff hb).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩)))⟩)
  · by_cases hb1 : b = 1
    · refine ⟨forkV2 v, forkQCert_mem_cell_iff.mpr ⟨hr, hc, v, hv, Or.inl (Or.inr rfl)⟩, ?_⟩
      exact forkQ_adj_of_mem_edges (ne_of_lt (forkV2_lt_forkMid hvlt))
        (forkQ_mem_edges_iff.mpr ⟨v, hvlt, Or.inr (Or.inr (Or.inr
          ((mem_forkPathEdges_iff hb).mpr (Or.inl ⟨hb1, rfl⟩))))⟩)
    · refine ⟨forkLInt k a b v (b - 1),
        forkQCert_mem_cell_iff.mpr ⟨hr, hc, v, hv,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b - 1, by omega, by omega, rfl⟩))))⟩, ?_⟩
      exact forkQ_adj_of_mem_edges
        (ne_of_lt (forkLInt_lt_forkMid hvlt (by omega) (by omega)))
        (forkQ_mem_edges_iff.mpr ⟨v, hvlt, Or.inr (Or.inr (Or.inr
          ((mem_forkPathEdges_iff hb).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩))))⟩)

/-- `forkQCert k a b` is a valid `k × k` grid-minor certificate for `k ≥ 2`, `1 ≤ a`, `1 ≤ b`. -/
theorem forkQCert_valid {k a b : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (forkQCert k a b).IsValid := by
  set m := 2 * k with hm
  have hm0 : 0 < m := by omega
  have hcoord_div : ∀ r t, t < m → (r * m + t) / m = r := fun r t ht => by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm0, Nat.div_eq_of_lt ht, zero_add]
  have hcoord_mod : ∀ r t, t < m → (r * m + t) % m = t := fun r t ht => by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  have hbag_v_lt : ∀ r c v, r < k → c < k →
      (v = r * m + 2 * c ∨ v = r * m + (2 * c + 1)) →
        v < m * m ∧ v / m = r ∧ v % m / 2 = c := by
    rintro r c v hr hc (rfl | rfl)
    · exact ⟨(fork_bag_v_lt hr hc).1, hcoord_div r (2 * c) (by omega),
        by rw [hcoord_mod r (2 * c) (by omega)]; omega⟩
    · exact ⟨(fork_bag_v_lt hr hc).2, hcoord_div r (2 * c + 1) (by omega),
        by rw [hcoord_mod r (2 * c + 1) (by omega)]; omega⟩
  have hparse_hw : ∀ v r' c', (v, (r', c')) ∈ (hexWallCert k).cell →
      r' < k ∧ c' < k ∧ (v = r' * m + 2 * c' ∨ v = r' * m + (2 * c' + 1)) := by
    intro v r' c' hv
    simp only [hexWallCert_def, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at hv
    rcases hv with ⟨r0, hr0, c0, hc0, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨hr0, hc0, Or.inl rfl⟩
    · exact ⟨hr0, hc0, Or.inr rfl⟩
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `Nodup` on `Prod.fst` via disjointness across `v` in `hexWallCert k`.
    let bagFst (v : ℕ) : List ℕ :=
      [forkV1 v, forkV2 v] ++
      ((List.range (a - 1)).map fun s => forkSInt k a v (s + 1)) ++
      ((List.range (b - 1)).map fun s => forkMInt k a b v (s + 1)) ++
      ((List.range (a - 1)).map fun s => forkBInt k a b v (s + 1)) ++
      ((List.range (b - 1)).map fun s => forkLInt k a b v (s + 1)) ++
      ((List.range 3).filterMap fun c =>
        let fc : Fin 3 := if h : c < 3 then ⟨c, h⟩ else ⟨0, by omega⟩
        let u := hexWallNbr k v fc
        if v < u || decide (k ≤ u / m) then some (forkMid k a b c v) else none)
    let vs : List ℕ := (List.range k).flatMap fun r =>
      (List.range k).flatMap fun c => [r * m + 2 * c, r * m + (2 * c + 1)]
    have hmap_eq : (forkQCert k a b).cell.map Prod.fst = vs.flatMap bagFst := by
      unfold forkQCert
      simp only [List.map_flatMap, List.flatMap_assoc, List.map_append, List.map_map,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        vs, bagFst, ← hm]
      refine List.flatMap_congr fun r _ => List.flatMap_congr fun c _ => ?_
      have hfm : ∀ v (coord : ℕ × ℕ),
          (((List.range 3).filterMap fun i =>
            let fi : Fin 3 := if h : i < 3 then ⟨i, h⟩ else ⟨0, by omega⟩
            let u := hexWallNbr k v fi
            if v < u || decide (k ≤ u / m) then some (forkMid k a b i v, coord) else none).map
              Prod.fst) =
          (List.range 3).filterMap fun i =>
            let fi : Fin 3 := if h : i < 3 then ⟨i, h⟩ else ⟨0, by omega⟩
            let u := hexWallNbr k v fi
            if v < u || decide (k ≤ u / m) then some (forkMid k a b i v) else none := by
        intro v coord
        rw [List.map_filterMap]
        refine List.filterMap_congr fun i _ => ?_
        dsimp only; split_ifs <;> rfl
      congr 1 <;> simp only [Function.comp_def, hfm]
    rw [hmap_eq, List.nodup_flatMap]
    have hvs_mem : ∀ v ∈ vs, v < m * m ∧ v / m < k := by
      intro v hv
      simp only [vs, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hv
      rcases hv with ⟨r, hr, c, hc, hveq⟩
      have h := hbag_v_lt r c v hr hc hveq
      exact ⟨h.1, by omega⟩
    -- Bucket tag classifying elements of `bagFst v` into 6 disjoint numeric bands.
    have hbag_mem : ∀ v q, q ∈ bagFst v →
        (q = forkV1 v ∨ q = forkV2 v) ∨
        (∃ t, 1 ≤ t ∧ t < a ∧ q = forkSInt k a v t) ∨
        (∃ t, 1 ≤ t ∧ t < b ∧ q = forkMInt k a b v t) ∨
        (∃ t, 1 ≤ t ∧ t < a ∧ q = forkBInt k a b v t) ∨
        (∃ t, 1 ≤ t ∧ t < b ∧ q = forkLInt k a b v t) ∨
        (∃ (i : ℕ) (hi : i < 3), (v < hexWallNbr k v ⟨i, hi⟩ ∨
            k ≤ hexWallNbr k v ⟨i, hi⟩ / m) ∧ q = forkMid k a b i v) := by
      intro v q hq
      simp only [bagFst, List.mem_append, List.mem_map, List.mem_filterMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with (((((h12 | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) |
          ⟨s, hs, rfl⟩) | ⟨i, hi, hmid⟩)
      · exact Or.inl h12
      · exact Or.inr (Or.inl ⟨s + 1, by omega, by omega, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨s + 1, by omega, by omega, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s + 1, by omega, by omega, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s + 1, by omega, by omega, rfl⟩))))
      · simp only [hi, ↓reduceDIte] at hmid
        split_ifs at hmid with hcnd
        simp only [Option.some.injEq] at hmid
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcnd
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, hcnd, hmid.symm⟩))))
    refine ⟨fun v hv => ?_, ?_⟩
    · have hvlt := (hvs_mem v hv).1
      have hnd_v12 : ([forkV1 v, forkV2 v] : List ℕ).Nodup := by
        simp [forkV1_ne_forkV2]
      have hnd_s : ((List.range (a - 1)).map fun s => forkSInt k a v (s + 1)).Nodup :=
        List.nodup_range.map fun s₁ s₂ h => by unfold forkSInt at h; omega
      have hnd_m : ((List.range (b - 1)).map fun s => forkMInt k a b v (s + 1)).Nodup :=
        List.nodup_range.map fun s₁ s₂ h => by unfold forkMInt at h; omega
      have hnd_b : ((List.range (a - 1)).map fun s => forkBInt k a b v (s + 1)).Nodup :=
        List.nodup_range.map fun s₁ s₂ h => by unfold forkBInt at h; omega
      have hnd_l : ((List.range (b - 1)).map fun s => forkLInt k a b v (s + 1)).Nodup :=
        List.nodup_range.map fun s₁ s₂ h => by unfold forkLInt at h; omega
      have hnd_mid : ((List.range 3).filterMap fun c =>
          let fc : Fin 3 := if h : c < 3 then ⟨c, h⟩ else ⟨0, by omega⟩
          let u := hexWallNbr k v fc
          if v < u || decide (k ≤ u / m) then some (forkMid k a b c v) else none).Nodup := by
        have hne01 : forkMid k a b 0 v ≠ forkMid k a b 1 v := fun h => by
          have := ((forkMid_eq_iff hk hvlt hvlt (by omega) (by omega)).mp h).1; omega
        have hne02 : forkMid k a b 0 v ≠ forkMid k a b 2 v := fun h => by
          have := ((forkMid_eq_iff hk hvlt hvlt (by omega) (by omega)).mp h).1; omega
        have hne12 : forkMid k a b 1 v ≠ forkMid k a b 2 v := fun h => by
          have := ((forkMid_eq_iff hk hvlt hvlt (by omega) (by omega)).mp h).1; omega
        rw [show List.range 3 = [0, 1, 2] from rfl]
        simp only [List.filterMap_cons, List.filterMap_nil]
        split_ifs <;> simp [hne01, hne02, hne12]
      -- Disjointness via strictly separated numeric bands.
      have h2a := fork_two_mul_eq (n := m * m) (m := a - 1)
      have h2b := fork_two_mul_eq (n := m * m) (m := b - 1)
      have hdisj_lt : ∀ {l₁ l₂ : List ℕ} (B : ℕ),
          (∀ x ∈ l₁, x < B) → (∀ y ∈ l₂, B ≤ y) → ∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y := by
        intro l₁ l₂ B h1 h2 x hx₁ y hy₂ heq
        have := h1 x hx₁; have := h2 y hy₂; omega
      have hB0 : ∀ x ∈ ([forkV1 v, forkV2 v] : List ℕ), x < 2 * (m * m) := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact forkV1_lt hvlt
        · exact forkV2_lt hvlt
      have hB1 : ∀ x ∈ ((List.range (a - 1)).map fun s => forkSInt k a v (s + 1)),
          2 * (m * m) ≤ x ∧ x < 2 * (m * m) + (m * m) * (a - 1) := by
        intro x hx; rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
        rw [List.mem_range] at hs
        exact forkSInt_bounds hvlt (by omega) (by omega)
      have hB2 : ∀ x ∈ ((List.range (b - 1)).map fun s => forkMInt k a b v (s + 1)),
          2 * (m * m) + (m * m) * (a - 1) ≤ x ∧
          x < 2 * (m * m) + (m * m) * (a - 1) + (m * m) * (b - 1) := by
        intro x hx; rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
        rw [List.mem_range] at hs
        exact forkMInt_bounds hvlt (by omega) (by omega)
      have hB3 : ∀ x ∈ ((List.range (a - 1)).map fun s => forkBInt k a b v (s + 1)),
          2 * (m * m) + (m * m) * (a - 1) + (m * m) * (b - 1) ≤ x ∧
          x < 2 * (m * m) + 2 * (m * m) * (a - 1) + (m * m) * (b - 1) := by
        intro x hx; rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
        rw [List.mem_range] at hs
        exact forkBInt_bounds hvlt (by omega) (by omega)
      have hB4 : ∀ x ∈ ((List.range (b - 1)).map fun s => forkLInt k a b v (s + 1)),
          2 * (m * m) + 2 * (m * m) * (a - 1) + (m * m) * (b - 1) ≤ x ∧
          x < 2 * (m * m) + 2 * (m * m) * (a - 1) + 2 * (m * m) * (b - 1) := by
        intro x hx; rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
        rw [List.mem_range] at hs
        exact forkLInt_bounds hvlt (by omega) (by omega)
      have hB5 : ∀ x ∈ ((List.range 3).filterMap fun c =>
            let fc : Fin 3 := if h : c < 3 then ⟨c, h⟩ else ⟨0, by omega⟩
            let u := hexWallNbr k v fc
            if v < u || decide (k ≤ u / m) then some (forkMid k a b c v) else none),
          2 * (m * m) + 2 * (m * m) * (a - 1) + 2 * (m * m) * (b - 1) ≤ x := by
        intro x hx
        rcases List.mem_filterMap.mp hx with ⟨c, hc, hmid⟩
        rw [List.mem_range] at hc
        simp only [hc, ↓reduceDIte] at hmid; split_ifs at hmid
        simp only [Option.some.injEq] at hmid; subst hmid
        exact forkMid_ge
      have h1 : ([forkV1 v, forkV2 v] ++
          ((List.range (a - 1)).map fun s => forkSInt k a v (s + 1))).Nodup :=
        List.nodup_append.mpr ⟨hnd_v12, hnd_s,
          hdisj_lt (2 * (m * m)) hB0 (fun y hy => (hB1 y hy).1)⟩
      have h2 : (([forkV1 v, forkV2 v] ++
          ((List.range (a - 1)).map fun s => forkSInt k a v (s + 1))) ++
          ((List.range (b - 1)).map fun s => forkMInt k a b v (s + 1))).Nodup :=
        List.nodup_append.mpr ⟨h1, hnd_m,
          hdisj_lt (2 * (m * m) + (m * m) * (a - 1))
            (fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · have := hB0 x hx; omega
              · exact (hB1 x hx).2)
            (fun y hy => (hB2 y hy).1)⟩
      have h3 : ((([forkV1 v, forkV2 v] ++
          ((List.range (a - 1)).map fun s => forkSInt k a v (s + 1))) ++
          ((List.range (b - 1)).map fun s => forkMInt k a b v (s + 1))) ++
          ((List.range (a - 1)).map fun s => forkBInt k a b v (s + 1))).Nodup :=
        List.nodup_append.mpr ⟨h2, hnd_b,
          hdisj_lt (2 * (m * m) + (m * m) * (a - 1) + (m * m) * (b - 1))
            (fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · rcases List.mem_append.mp hx with hx | hx
                · have := hB0 x hx; omega
                · have := (hB1 x hx).2; omega
              · exact (hB2 x hx).2)
            (fun y hy => (hB3 y hy).1)⟩
      have h4 : (((([forkV1 v, forkV2 v] ++
          ((List.range (a - 1)).map fun s => forkSInt k a v (s + 1))) ++
          ((List.range (b - 1)).map fun s => forkMInt k a b v (s + 1))) ++
          ((List.range (a - 1)).map fun s => forkBInt k a b v (s + 1))) ++
          ((List.range (b - 1)).map fun s => forkLInt k a b v (s + 1))).Nodup :=
        List.nodup_append.mpr ⟨h3, hnd_l,
          hdisj_lt (2 * (m * m) + 2 * (m * m) * (a - 1) + (m * m) * (b - 1))
            (fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · rcases List.mem_append.mp hx with hx | hx
                · rcases List.mem_append.mp hx with hx | hx
                  · have := hB0 x hx; omega
                  · have := (hB1 x hx).2; omega
                · have := (hB2 x hx).2; omega
              · exact (hB3 x hx).2)
            (fun y hy => (hB4 y hy).1)⟩
      exact List.nodup_append.mpr ⟨h4, hnd_mid,
        hdisj_lt (2 * (m * m) + 2 * (m * m) * (a - 1) + 2 * (m * m) * (b - 1))
          (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · rcases List.mem_append.mp hx with hx | hx
              · rcases List.mem_append.mp hx with hx | hx
                · rcases List.mem_append.mp hx with hx | hx
                  · have := hB0 x hx; omega
                  · have := (hB1 x hx).2; omega
                · have := (hB2 x hx).2; omega
              · have := (hB3 x hx).2; omega
            · exact (hB4 x hx).2)
          hB5⟩
    · -- Pairwise disjointness across distinct `v₁ ≠ v₂` in `vs` using numeric band tag.
      have hvs_nd : vs.Nodup := by
        simpa [vs, hexWallCert_def, hm, List.map_flatMap, List.map_cons, List.map_nil] using
          (hexWallCert_valid hk).2.1
      have h2a := fork_two_mul_eq (n := m * m) (m := a - 1)
      have h2b := fork_two_mul_eq (n := m * m) (m := b - 1)
      let band (q : ℕ) : ℕ :=
        if q < 2 * (m * m) then 0
        else if q < 2 * (m * m) + (m * m) * (a - 1) then 1
        else if q < 2 * (m * m) + (m * m) * (a - 1) + (m * m) * (b - 1) then 2
        else if q < 2 * (m * m) + 2 * (m * m) * (a - 1) + (m * m) * (b - 1) then 3
        else if q < 2 * (m * m) + 2 * (m * m) * (a - 1) + 2 * (m * m) * (b - 1) then 4
        else 5
      have hband_0 : ∀ {v}, v < m * m → band (forkV1 v) = 0 ∧ band (forkV2 v) = 0 := by
        intro v hv
        have h1 := forkV1_lt (hm ▸ hv); have h2 := forkV2_lt (hm ▸ hv)
        rw [← hm] at h1 h2
        exact ⟨by simp [band, h1], by simp [band, h2]⟩
      have hband_1 : ∀ {v t}, v < m * m → 1 ≤ t → t < a → band (forkSInt k a v t) = 1 := by
        intro v t hv ht1 ht2
        have hb' := forkSInt_bounds (hm ▸ hv) ht1 ht2; rw [← hm] at hb'
        dsimp only [band]; split_ifs <;> omega
      have hband_2 : ∀ {v t}, v < m * m → 1 ≤ t → t < b → band (forkMInt k a b v t) = 2 := by
        intro v t hv ht1 ht2
        have hb' := forkMInt_bounds (a := a) (hm ▸ hv) ht1 ht2; rw [← hm] at hb'
        dsimp only [band]; split_ifs <;> omega
      have hband_3 : ∀ {v t}, v < m * m → 1 ≤ t → t < a → band (forkBInt k a b v t) = 3 := by
        intro v t hv ht1 ht2
        have hb' := forkBInt_bounds (b := b) (hm ▸ hv) ht1 ht2; rw [← hm] at hb'
        dsimp only [band]; split_ifs <;> omega
      have hband_4 : ∀ {v t}, v < m * m → 1 ≤ t → t < b → band (forkLInt k a b v t) = 4 := by
        intro v t hv ht1 ht2
        have hb' := forkLInt_bounds (a := a) (hm ▸ hv) ht1 ht2; rw [← hm] at hb'
        dsimp only [band]; split_ifs <;> omega
      have hband_5 : ∀ {v c}, band (forkMid k a b c v) = 5 := by
        intro v c
        have hb' := forkMid_ge (k := k) (a := a) (b := b) (c := c) (v := v); rw [← hm] at hb'
        dsimp only [band]; split_ifs <;> omega
      refine List.Pairwise.imp_of_mem (fun {v₁ v₂} hv₁ hv₂ hne => ?_) hvs_nd
      have hv₁s := hvs_mem v₁ hv₁
      have hv₂s := hvs_mem v₂ hv₂
      intro q hq₁ hq₂
      rcases hbag_mem v₁ q hq₁ with (rfl | rfl) | ⟨t₁, ht₁1, ht₁2, rfl⟩ |
          ⟨t₁, ht₁1, ht₁2, rfl⟩ | ⟨t₁, ht₁1, ht₁2, rfl⟩ | ⟨t₁, ht₁1, ht₁2, rfl⟩ |
          ⟨i₁, hi₁, hc₁, rfl⟩
      · rcases hbag_mem v₂ _ hq₂ with (heq | heq) | ⟨t₂, ht₂1, ht₂2, heq⟩ |
            ⟨t₂, ht₂1, ht₂2, heq⟩ | ⟨t₂, ht₂1, ht₂2, heq⟩ | ⟨t₂, ht₂1, ht₂2, heq⟩ |
            ⟨i₂, hi₂, hc₂, heq⟩
        · unfold forkV1 at heq; omega
        · unfold forkV1 forkV2 at heq; omega
        · have := congrArg band heq
          rw [(hband_0 hv₁s.1).1, hband_1 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [(hband_0 hv₁s.1).1, hband_2 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [(hband_0 hv₁s.1).1, hband_3 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [(hband_0 hv₁s.1).1, hband_4 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [(hband_0 hv₁s.1).1, hband_5] at this; omega
      · rcases hbag_mem v₂ _ hq₂ with (heq | heq) | ⟨t₂, ht₂1, ht₂2, heq⟩ |
            ⟨t₂, ht₂1, ht₂2, heq⟩ | ⟨t₂, ht₂1, ht₂2, heq⟩ | ⟨t₂, ht₂1, ht₂2, heq⟩ |
            ⟨i₂, hi₂, hc₂, heq⟩
        · unfold forkV1 forkV2 at heq; omega
        · unfold forkV2 at heq; omega
        · have := congrArg band heq
          rw [(hband_0 hv₁s.1).2, hband_1 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [(hband_0 hv₁s.1).2, hband_2 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [(hband_0 hv₁s.1).2, hband_3 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [(hband_0 hv₁s.1).2, hband_4 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [(hband_0 hv₁s.1).2, hband_5] at this; omega
      · rcases hbag_mem v₂ _ hq₂ with (heq | heq) | ⟨t₂, ht₂1, ht₂2, heq⟩ |
            ⟨t₂, ht₂1, ht₂2, heq⟩ | ⟨t₂, ht₂1, ht₂2, heq⟩ | ⟨t₂, ht₂1, ht₂2, heq⟩ |
            ⟨i₂, hi₂, hc₂, heq⟩
        · have := congrArg band heq
          rw [hband_1 hv₁s.1 ht₁1 ht₁2, (hband_0 hv₂s.1).1] at this; omega
        · have := congrArg band heq
          rw [hband_1 hv₁s.1 ht₁1 ht₁2, (hband_0 hv₂s.1).2] at this; omega
        · exact hne (forkSInt_inj ht₁1 ht₁2 ht₂1 ht₂2 heq).1
        · have := congrArg band heq
          rw [hband_1 hv₁s.1 ht₁1 ht₁2, hband_2 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [hband_1 hv₁s.1 ht₁1 ht₁2, hband_3 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [hband_1 hv₁s.1 ht₁1 ht₁2, hband_4 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [hband_1 hv₁s.1 ht₁1 ht₁2, hband_5] at this; omega
      · rcases hbag_mem v₂ _ hq₂ with (heq | heq) | ⟨t₂, ht₂1, ht₂2, heq⟩ |
            ⟨t₂, ht₂1, ht₂2, heq⟩ | ⟨t₂, ht₂1, ht₂2, heq⟩ | ⟨t₂, ht₂1, ht₂2, heq⟩ |
            ⟨i₂, hi₂, hc₂, heq⟩
        · have := congrArg band heq
          rw [hband_2 hv₁s.1 ht₁1 ht₁2, (hband_0 hv₂s.1).1] at this; omega
        · have := congrArg band heq
          rw [hband_2 hv₁s.1 ht₁1 ht₁2, (hband_0 hv₂s.1).2] at this; omega
        · have := congrArg band heq
          rw [hband_2 hv₁s.1 ht₁1 ht₁2, hband_1 hv₂s.1 ht₂1 ht₂2] at this; omega
        · exact hne (forkMInt_inj ht₁1 ht₁2 ht₂1 ht₂2 heq).1
        · have := congrArg band heq
          rw [hband_2 hv₁s.1 ht₁1 ht₁2, hband_3 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [hband_2 hv₁s.1 ht₁1 ht₁2, hband_4 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [hband_2 hv₁s.1 ht₁1 ht₁2, hband_5] at this; omega
      · rcases hbag_mem v₂ _ hq₂ with (heq | heq) | ⟨t₂, ht₂1, ht₂2, heq⟩ |
            ⟨t₂, ht₂1, ht₂2, heq⟩ | ⟨t₂, ht₂1, ht₂2, heq⟩ | ⟨t₂, ht₂1, ht₂2, heq⟩ |
            ⟨i₂, hi₂, hc₂, heq⟩
        · have := congrArg band heq
          rw [hband_3 hv₁s.1 ht₁1 ht₁2, (hband_0 hv₂s.1).1] at this; omega
        · have := congrArg band heq
          rw [hband_3 hv₁s.1 ht₁1 ht₁2, (hband_0 hv₂s.1).2] at this; omega
        · have := congrArg band heq
          rw [hband_3 hv₁s.1 ht₁1 ht₁2, hband_1 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [hband_3 hv₁s.1 ht₁1 ht₁2, hband_2 hv₂s.1 ht₂1 ht₂2] at this; omega
        · exact hne (forkBInt_inj ht₁1 ht₁2 ht₂1 ht₂2 heq).1
        · have := congrArg band heq
          rw [hband_3 hv₁s.1 ht₁1 ht₁2, hband_4 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [hband_3 hv₁s.1 ht₁1 ht₁2, hband_5] at this; omega
      · rcases hbag_mem v₂ _ hq₂ with (heq | heq) | ⟨t₂, ht₂1, ht₂2, heq⟩ |
            ⟨t₂, ht₂1, ht₂2, heq⟩ | ⟨t₂, ht₂1, ht₂2, heq⟩ | ⟨t₂, ht₂1, ht₂2, heq⟩ |
            ⟨i₂, hi₂, hc₂, heq⟩
        · have := congrArg band heq
          rw [hband_4 hv₁s.1 ht₁1 ht₁2, (hband_0 hv₂s.1).1] at this; omega
        · have := congrArg band heq
          rw [hband_4 hv₁s.1 ht₁1 ht₁2, (hband_0 hv₂s.1).2] at this; omega
        · have := congrArg band heq
          rw [hband_4 hv₁s.1 ht₁1 ht₁2, hband_1 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [hband_4 hv₁s.1 ht₁1 ht₁2, hband_2 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [hband_4 hv₁s.1 ht₁1 ht₁2, hband_3 hv₂s.1 ht₂1 ht₂2] at this; omega
        · exact hne (forkLInt_inj ht₁1 ht₁2 ht₂1 ht₂2 heq).1
        · have := congrArg band heq
          rw [hband_4 hv₁s.1 ht₁1 ht₁2, hband_5] at this; omega
      · rcases hbag_mem v₂ _ hq₂ with (heq | heq) | ⟨t₂, ht₂1, ht₂2, heq⟩ |
            ⟨t₂, ht₂1, ht₂2, heq⟩ | ⟨t₂, ht₂1, ht₂2, heq⟩ | ⟨t₂, ht₂1, ht₂2, heq⟩ |
            ⟨i₂, hi₂, hc₂, heq⟩
        · have := congrArg band heq
          rw [hband_5, (hband_0 hv₂s.1).1] at this; omega
        · have := congrArg band heq
          rw [hband_5, (hband_0 hv₂s.1).2] at this; omega
        · have := congrArg band heq
          rw [hband_5, hband_1 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [hband_5, hband_2 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [hband_5, hband_3 hv₂s.1 ht₂1 ht₂2] at this; omega
        · have := congrArg band heq
          rw [hband_5, hband_4 hv₂s.1 ht₂1 ht₂2] at this; omega
        · rcases (forkMid_eq_iff hk hv₁s.1 hv₂s.1 hi₁ hi₂).mp heq with ⟨rfl, rfl | hnbr⟩
          · exact hne rfl
          · subst hnbr
            rw [hexWallNbr_invol hk hv₂s.1 ⟨i₁, hi₁⟩] at hc₁
            rcases hc₁ with hlt1 | hge1
            · rcases hc₂ with hlt2 | hge2
              · omega
              · exact absurd hge2 (by omega)
            · exact absurd hge1 (by omega)
  · -- (2) Every cell entry lies in `(forkQ k a b).vertices` with `r < k` and `c < k`.
    intro ⟨q, r, c⟩ he
    rcases forkQCert_mem_cell_iff.mp he with ⟨hr, hc, v, hveq, hq⟩
    have hvlt := (hbag_v_lt r c v hr hc hveq).1
    refine ⟨(forkQ_mem_vertices_iff hk).mpr ?_, hr, hc⟩
    rcases hq with h1 | ⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩ |
        ⟨t, ht1, ht2, rfl⟩ | ⟨i, hi, _, rfl⟩
    · exact Or.inl ⟨v, hvlt, h1⟩
    · exact Or.inr (Or.inl ⟨v, hvlt, t, ht1, ht2, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨v, hvlt, t, ht1, ht2, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hvlt, t, ht1, ht2, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hvlt, t, ht1, ht2, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hvlt, i, hi, rfl⟩))))
  · -- (3) Every bag `(r, c)` is nonempty.
    intro r c hr hc
    exact ⟨forkV1 (r * m + 2 * c),
      forkQCert_mem_cell_iff.mpr ⟨hr, hc, r * m + 2 * c, Or.inl rfl, Or.inl (Or.inl rfl)⟩⟩
  · -- (4) Connectedness of every bag `B(r, c)`.
    intro r c q₁ q₂ h₁ h₂ hq₁ hq₂
    have hmem := forkQCert_mem_cell_iff.mp h₁
    have hr : r < k := hmem.1
    have hc : c < k := hmem.2.1
    let Vbag := {w : {u // u ∈ (forkQ k a b).vertices} | (w.1, (r, c)) ∈ (forkQCert k a b).cell}
    let G := (forkQ k a b).induced.induce Vbag
    let hmk : ∀ q (h : (q, (r, c)) ∈ (forkQCert k a b).cell), Vbag := fun q h =>
      ⟨⟨q, ((forkQ_mem_vertices_iff hk).mpr (by
        rcases forkQCert_mem_cell_iff.mp h with ⟨_, _, v, hveq, hq⟩
        have hvlt := (hbag_v_lt r c v hr hc hveq).1
        rcases hq with h1 | ⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩ |
            ⟨t, ht1, ht2, rfl⟩ | ⟨i, hi, _, rfl⟩
        · exact Or.inl ⟨v, hvlt, h1⟩
        · exact Or.inr (Or.inl ⟨v, hvlt, t, ht1, ht2, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hvlt, t, ht1, ht2, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hvlt, t, ht1, ht2, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hvlt, t, ht1, ht2, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hvlt, i, hi, rfl⟩))))))⟩, h⟩
    have hadjG : ∀ {x y hx hy}, (forkQ k a b).toSimpleGraph.Adj x y →
        G.Adj (hmk x hx) (hmk y hy) := fun h => by simpa [G, hmk, Graph.induced] using h
    -- Helper: reachability along `forkPathEdges` from `u₀` to `mid t` inside `Vbag`.
    have hpath_reach : ∀ (u₀ uEnd len : ℕ) (mid : ℕ → ℕ), 1 ≤ len →
        (hu0 : (u₀, (r, c)) ∈ (forkQCert k a b).cell) →
        (hmid : ∀ t, 1 ≤ t → t < len → (mid t, (r, c)) ∈ (forkQCert k a b).cell) →
        (∀ e ∈ forkPathEdges u₀ uEnd len mid, e.1 ≠ e.2 ∧ e ∈ (forkQ k a b).edges) →
        ∀ t (ht1 : 1 ≤ t) (ht2 : t < len),
          G.Reachable (hmk u₀ hu0) (hmk (mid t) (hmid t ht1 ht2)) := by
      intro u₀ uEnd len mid hlen hu0 hmid hedge t ht1 ht2
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht1
      induction s with
      | zero =>
        have he : (u₀, mid 1) ∈ forkPathEdges u₀ uEnd len mid :=
          (mem_forkPathEdges_iff hlen).mpr (Or.inr ⟨by omega, Or.inl rfl⟩)
        exact SimpleGraph.Adj.reachable
          (hadjG (forkQ_adj_of_mem_edges (hedge _ he).1 (hedge _ he).2))
      | succ s' ih =>
        have he : (mid (1 + s'), mid (1 + s' + 1)) ∈ forkPathEdges u₀ uEnd len mid :=
          (mem_forkPathEdges_iff hlen).mpr
            (Or.inr ⟨by omega, Or.inr (Or.inl ⟨1 + s', by omega, by omega, rfl⟩)⟩)
        exact (ih (by omega) (by omega)).trans (SimpleGraph.Adj.reachable
          (hadjG (forkQ_adj_of_mem_edges (hedge _ he).1 (hedge _ he).2)))
    -- Reachability inside a single vertex gadget `v ∈ {v0, v1}` from `forkV1 v`.
    have hv_V1 : ∀ v (hv : v = r * m + 2 * c ∨ v = r * m + (2 * c + 1)),
        (forkV1 v, (r, c)) ∈ (forkQCert k a b).cell := fun v hv =>
      forkQCert_mem_cell_iff.mpr ⟨hr, hc, v, hv, Or.inl (Or.inl rfl)⟩
    have hv_V2 : ∀ v (hv : v = r * m + 2 * c ∨ v = r * m + (2 * c + 1)),
        (forkV2 v, (r, c)) ∈ (forkQCert k a b).cell := fun v hv =>
      forkQCert_mem_cell_iff.mpr ⟨hr, hc, v, hv, Or.inl (Or.inr rfl)⟩
    have hV2_BInt : ∀ v (hv : v = r * m + 2 * c ∨ v = r * m + (2 * c + 1))
        t (ht1 : 1 ≤ t) (ht2 : t < a),
        G.Reachable (hmk (forkV2 v) (hv_V2 v hv))
          (hmk (forkBInt k a b v t) (forkQCert_mem_cell_iff.mpr
            ⟨hr, hc, v, hv, Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht1, ht2, rfl⟩)))⟩)) := by
      intro v hv t ht1 ht2
      have hvlt := (hbag_v_lt r c v hr hc hv).1
      exact hpath_reach (forkV2 v) (forkV1 v) a (forkBInt k a b v) ha (hv_V2 v hv)
        (fun t' h1 h2 => forkQCert_mem_cell_iff.mpr
          ⟨hr, hc, v, hv, Or.inr (Or.inr (Or.inr (Or.inl ⟨t', h1, h2, rfl⟩)))⟩)
        (fun e he => ⟨by
          rcases (mem_forkPathEdges_iff ha).mp he with
            ⟨h, _⟩ | ⟨_, rfl | ⟨t', h1, h2, rfl⟩ | rfl⟩
          · omega
          · intro h; dsimp only at h
            have h1 := forkV2_lt hvlt
            have h2 := (forkBInt_bounds (b := b) hvlt le_rfl (by omega : 1 < a)).1; omega
          · intro h; have := (forkBInt_inj h1 (by omega) (by omega) h2 h).2; omega
          · intro h; dsimp only at h
            have h1 := (forkBInt_bounds (a := a) (b := b) hvlt (by omega : 1 ≤ a - 1)
              (by omega : a - 1 < a)).1
            have h2 := forkV1_lt hvlt; omega,
          forkQ_mem_edges_iff.mpr ⟨v, hvlt, Or.inr (Or.inr (Or.inl he))⟩⟩) t ht1 ht2
    have hV1_V2 : ∀ v (hv : v = r * m + 2 * c ∨ v = r * m + (2 * c + 1)),
        G.Reachable (hmk (forkV1 v) (hv_V1 v hv)) (hmk (forkV2 v) (hv_V2 v hv)) := by
      intro v hv
      have hvlt := (hbag_v_lt r c v hr hc hv).1
      by_cases ha1 : a = 1
      · exact SimpleGraph.Adj.reachable (hadjG (forkQ_adj_of_mem_edges
          (forkV1_ne_forkV2 v v).symm
          (forkQ_mem_edges_iff.mpr ⟨v, hvlt, Or.inr (Or.inr (Or.inl
            ((mem_forkPathEdges_iff ha).mpr (Or.inl ⟨ha1, rfl⟩))))⟩)).symm)
      · have r1 := hV2_BInt v hv (a - 1) (by omega) (by omega)
        have hbm : (forkBInt k a b v (a - 1), (r, c)) ∈ (forkQCert k a b).cell :=
          forkQCert_mem_cell_iff.mpr ⟨hr, hc, v, hv,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨a - 1, by omega, by omega, rfl⟩)))⟩
        have r2 : G.Adj (hmk (forkBInt k a b v (a - 1)) hbm) (hmk (forkV1 v) (hv_V1 v hv)) :=
          hadjG (forkQ_adj_of_mem_edges (fun h => by
            have h1 := (forkBInt_bounds (a := a) (b := b) hvlt (by omega : 1 ≤ a - 1)
              (by omega : a - 1 < a)).1
            have h2 := forkV1_lt hvlt; omega)
            (forkQ_mem_edges_iff.mpr ⟨v, hvlt, Or.inr (Or.inr (Or.inl
              ((mem_forkPathEdges_iff ha).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩))))⟩))
        exact (r1.trans (SimpleGraph.Adj.reachable r2)).symm
    have hV1_SInt : ∀ v (hv : v = r * m + 2 * c ∨ v = r * m + (2 * c + 1))
        t (ht1 : 1 ≤ t) (ht2 : t < a),
        G.Reachable (hmk (forkV1 v) (hv_V1 v hv))
          (hmk (forkSInt k a v t) (forkQCert_mem_cell_iff.mpr
            ⟨hr, hc, v, hv, Or.inr (Or.inl ⟨t, ht1, ht2, rfl⟩)⟩)) := by
      intro v hv t ht1 ht2
      have hvlt := (hbag_v_lt r c v hr hc hv).1
      exact hpath_reach (forkV1 v) (forkMid k a b 0 v) a (forkSInt k a v) ha (hv_V1 v hv)
        (fun t' h1 h2 => forkQCert_mem_cell_iff.mpr
          ⟨hr, hc, v, hv, Or.inr (Or.inl ⟨t', h1, h2, rfl⟩)⟩)
        (fun e he => ⟨by
          rcases (mem_forkPathEdges_iff ha).mp he with
            ⟨h, _⟩ | ⟨_, rfl | ⟨t', h1, h2, rfl⟩ | rfl⟩
          · omega
          · intro h; dsimp only at h
            have h1 := forkV1_lt hvlt
            have h2 := (forkSInt_bounds hvlt le_rfl (by omega : 1 < a)).1; omega
          · intro h; have := (forkSInt_inj h1 (by omega) (by omega) h2 h).2; omega
          · exact ne_of_lt (forkSInt_lt_forkMid hvlt (by omega) (by omega)),
          forkQ_mem_edges_iff.mpr ⟨v, hvlt, Or.inl he⟩⟩) t ht1 ht2
    have hV1_MInt : ∀ v (hv : v = r * m + 2 * c ∨ v = r * m + (2 * c + 1))
        t (ht1 : 1 ≤ t) (ht2 : t < b),
        G.Reachable (hmk (forkV1 v) (hv_V1 v hv))
          (hmk (forkMInt k a b v t) (forkQCert_mem_cell_iff.mpr
            ⟨hr, hc, v, hv, Or.inr (Or.inr (Or.inl ⟨t, ht1, ht2, rfl⟩))⟩)) := by
      intro v hv t ht1 ht2
      have hvlt := (hbag_v_lt r c v hr hc hv).1
      exact hpath_reach (forkV1 v) (forkMid k a b 1 v) b (forkMInt k a b v) hb (hv_V1 v hv)
        (fun t' h1 h2 => forkQCert_mem_cell_iff.mpr
          ⟨hr, hc, v, hv, Or.inr (Or.inr (Or.inl ⟨t', h1, h2, rfl⟩))⟩)
        (fun e he => ⟨by
          rcases (mem_forkPathEdges_iff hb).mp he with
            ⟨h, _⟩ | ⟨_, rfl | ⟨t', h1, h2, rfl⟩ | rfl⟩
          · omega
          · intro h; dsimp only at h
            have h1 := forkV1_lt hvlt
            have h2 := (forkMInt_bounds (a := a) hvlt le_rfl (by omega : 1 < b)).1; omega
          · intro h; have := (forkMInt_inj h1 (by omega) (by omega) h2 h).2; omega
          · exact ne_of_lt (forkMInt_lt_forkMid hvlt (by omega) (by omega)),
          forkQ_mem_edges_iff.mpr ⟨v, hvlt, Or.inr (Or.inl he)⟩⟩) t ht1 ht2
    have hV2_LInt : ∀ v (hv : v = r * m + 2 * c ∨ v = r * m + (2 * c + 1))
        t (ht1 : 1 ≤ t) (ht2 : t < b),
        G.Reachable (hmk (forkV2 v) (hv_V2 v hv))
          (hmk (forkLInt k a b v t) (forkQCert_mem_cell_iff.mpr
            ⟨hr, hc, v, hv,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht1, ht2, rfl⟩))))⟩)) := by
      intro v hv t ht1 ht2
      have hvlt := (hbag_v_lt r c v hr hc hv).1
      exact hpath_reach (forkV2 v) (forkMid k a b 2 v) b (forkLInt k a b v) hb (hv_V2 v hv)
        (fun t' h1 h2 => forkQCert_mem_cell_iff.mpr
          ⟨hr, hc, v, hv,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t', h1, h2, rfl⟩))))⟩)
        (fun e he => ⟨by
          rcases (mem_forkPathEdges_iff hb).mp he with
            ⟨h, _⟩ | ⟨_, rfl | ⟨t', h1, h2, rfl⟩ | rfl⟩
          · omega
          · intro h; dsimp only at h
            have h1 := forkV2_lt hvlt
            have h2 := (forkLInt_bounds (a := a) hvlt le_rfl (by omega : 1 < b)).1; omega
          · intro h; have := (forkLInt_inj h1 (by omega) (by omega) h2 h).2; omega
          · exact ne_of_lt (forkLInt_lt_forkMid hvlt (by omega) (by omega)),
          forkQ_mem_edges_iff.mpr ⟨v, hvlt, Or.inr (Or.inr (Or.inr he))⟩⟩) t ht1 ht2
    have hV1_mid : ∀ v (hv : v = r * m + 2 * c ∨ v = r * m + (2 * c + 1)) i (hi : i < 3)
        (hmid_in : (forkMid k a b i v, (r, c)) ∈ (forkQCert k a b).cell),
        G.Reachable (hmk (forkV1 v) (hv_V1 v hv)) (hmk (forkMid k a b i v) hmid_in) := by
      intro v hv i hi hmid_in
      have hvlt := (hbag_v_lt r c v hr hc hv).1
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · by_cases ha1 : a = 1
        · exact SimpleGraph.Adj.reachable (hadjG (forkQ_adj_of_mem_edges
            (ne_of_lt (forkV1_lt_forkMid hvlt))
            (forkQ_mem_edges_iff.mpr ⟨v, hvlt, Or.inl
              ((mem_forkPathEdges_iff ha).mpr (Or.inl ⟨ha1, rfl⟩))⟩)))
        · exact (hV1_SInt v hv (a - 1) (by omega) (by omega)).trans
            (SimpleGraph.Adj.reachable (hadjG (forkQ_adj_of_mem_edges
              (ne_of_lt (forkSInt_lt_forkMid hvlt (by omega) (by omega)))
              (forkQ_mem_edges_iff.mpr ⟨v, hvlt, Or.inl
                ((mem_forkPathEdges_iff ha).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩))⟩))))
      · by_cases hb1 : b = 1
        · exact SimpleGraph.Adj.reachable (hadjG (forkQ_adj_of_mem_edges
            (ne_of_lt (forkV1_lt_forkMid hvlt))
            (forkQ_mem_edges_iff.mpr ⟨v, hvlt, Or.inr (Or.inl
              ((mem_forkPathEdges_iff hb).mpr (Or.inl ⟨hb1, rfl⟩)))⟩)))
        · exact (hV1_MInt v hv (b - 1) (by omega) (by omega)).trans
            (SimpleGraph.Adj.reachable (hadjG (forkQ_adj_of_mem_edges
              (ne_of_lt (forkMInt_lt_forkMid hvlt (by omega) (by omega)))
              (forkQ_mem_edges_iff.mpr ⟨v, hvlt, Or.inr (Or.inl
                ((mem_forkPathEdges_iff hb).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩)))⟩))))
      · refine (hV1_V2 v hv).trans ?_
        by_cases hb1 : b = 1
        · exact SimpleGraph.Adj.reachable (hadjG (forkQ_adj_of_mem_edges
            (ne_of_lt (forkV2_lt_forkMid hvlt))
            (forkQ_mem_edges_iff.mpr ⟨v, hvlt, Or.inr (Or.inr (Or.inr
              ((mem_forkPathEdges_iff hb).mpr (Or.inl ⟨hb1, rfl⟩))))⟩)))
        · exact (hV2_LInt v hv (b - 1) (by omega) (by omega)).trans
            (SimpleGraph.Adj.reachable (hadjG (forkQ_adj_of_mem_edges
              (ne_of_lt (forkLInt_lt_forkMid hvlt (by omega) (by omega)))
              (forkQ_mem_edges_iff.mpr ⟨v, hvlt, Or.inr (Or.inr (Or.inr
                ((mem_forkPathEdges_iff hb).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩))))⟩))))
    -- Connect `forkV1 v0` to `forkV1 v1` via `forkMid k a b 0 v0` (`hexWallNbr k v0 0 = v1`).
    set v0 := r * m + 2 * c
    set v1 := r * m + (2 * c + 1)
    have hv0_lt : v0 < m * m := (fork_bag_v_lt hr hc).1
    have hnbr0 : hexWallNbr k v0 ⟨0, by omega⟩ = v1 := by
      simp only [hexWallNbr_def]
      rw [← hm, hcoord_div r (2 * c) (by omega), hcoord_mod r (2 * c) (by omega)]
      simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mod_eq_of_lt (by omega : 2 * c + 1 < m), v1]
    have hmid0_in : (forkMid k a b 0 v0, (r, c)) ∈ (forkQCert k a b).cell :=
      forkQCert_mem_cell_iff.mpr ⟨hr, hc, v0, Or.inl rfl,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨0, by omega, Or.inl (by rw [hnbr0]; omega), rfl⟩))))⟩
    have hmid0_eq : forkMid k a b 0 v1 = forkMid k a b 0 v0 := by
      rw [← hnbr0]; exact forkMid_symm hk hv0_lt (by omega)
    have hv0_to_v1 : G.Reachable (hmk (forkV1 v0) (hv_V1 v0 (Or.inl rfl)))
        (hmk (forkV1 v1) (hv_V1 v1 (Or.inr rfl))) := by
      have r1 := hV1_mid v0 (Or.inl rfl) 0 (by omega) hmid0_in
      have r2 := hV1_mid v1 (Or.inr rfl) 0 (by omega) (by rw [hmid0_eq]; exact hmid0_in)
      have hmid_pt : hmk (forkMid k a b 0 v1) (by rw [hmid0_eq]; exact hmid0_in) =
          hmk (forkMid k a b 0 v0) hmid0_in := Subtype.ext (Subtype.ext hmid0_eq)
      rw [hmid_pt] at r2
      exact r1.trans r2.symm
    have hto_v0 : ∀ (x : Vbag),
        G.Reachable (hmk (forkV1 v0) (hv_V1 v0 (Or.inl rfl))) x := by
      intro x
      rcases forkQCert_mem_cell_iff.mp x.2 with ⟨_, _, v, hveq, hq⟩
      have hbase : G.Reachable (hmk (forkV1 v0) (hv_V1 v0 (Or.inl rfl)))
          (hmk (forkV1 v) (hv_V1 v hveq)) := by
        rcases hveq with rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact hv0_to_v1
      rcases hq with (hqe | hqe) | ⟨t, ht1, ht2, hqe⟩ | ⟨t, ht1, ht2, hqe⟩ |
          ⟨t, ht1, ht2, hqe⟩ | ⟨t, ht1, ht2, hqe⟩ | ⟨i, hi, _, hqe⟩
      · have hxeq : x = hmk (forkV1 v) (hv_V1 v hveq) := Subtype.ext (Subtype.ext hqe)
        rw [hxeq]; exact hbase
      · have hxeq : x = hmk (forkV2 v) (hv_V2 v hveq) := Subtype.ext (Subtype.ext hqe)
        rw [hxeq]; exact hbase.trans (hV1_V2 v hveq)
      · have hxeq : x = hmk (forkSInt k a v t) (forkQCert_mem_cell_iff.mpr
            ⟨hr, hc, v, hveq, Or.inr (Or.inl ⟨t, ht1, ht2, rfl⟩)⟩) :=
          Subtype.ext (Subtype.ext hqe)
        rw [hxeq]; exact hbase.trans (hV1_SInt v hveq t ht1 ht2)
      · have hxeq : x = hmk (forkMInt k a b v t) (forkQCert_mem_cell_iff.mpr
            ⟨hr, hc, v, hveq, Or.inr (Or.inr (Or.inl ⟨t, ht1, ht2, rfl⟩))⟩) :=
          Subtype.ext (Subtype.ext hqe)
        rw [hxeq]; exact hbase.trans (hV1_MInt v hveq t ht1 ht2)
      · have hxeq : x = hmk (forkBInt k a b v t) (forkQCert_mem_cell_iff.mpr
            ⟨hr, hc, v, hveq, Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht1, ht2, rfl⟩)))⟩) :=
          Subtype.ext (Subtype.ext hqe)
        rw [hxeq]; exact (hbase.trans (hV1_V2 v hveq)).trans (hV2_BInt v hveq t ht1 ht2)
      · have hxeq : x = hmk (forkLInt k a b v t) (forkQCert_mem_cell_iff.mpr
            ⟨hr, hc, v, hveq,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht1, ht2, rfl⟩))))⟩) :=
          Subtype.ext (Subtype.ext hqe)
        rw [hxeq]; exact (hbase.trans (hV1_V2 v hveq)).trans (hV2_LInt v hveq t ht1 ht2)
      · have hxeq : x = hmk (forkMid k a b i v) (by rw [← hqe]; exact x.2) :=
          Subtype.ext (Subtype.ext hqe)
        rw [hxeq]; exact hbase.trans (hV1_mid v hveq i hi (by rw [← hqe]; exact x.2))
    exact (hto_v0 ⟨⟨q₁, hq₁⟩, h₁⟩).symm.trans (hto_v0 ⟨⟨q₂, hq₂⟩, h₂⟩)
  · -- (5) Horizontal bag adjacency inherited from `hexWallCert k`.
    intro r c hr hc
    obtain ⟨v₁, v₂, hv₁, hv₂, hadj⟩ := (hexWallCert_valid hk).2.2.2.2.2.1 r c hr hc
    obtain ⟨_, _, hv₁e⟩ := hparse_hw v₁ r c hv₁
    obtain ⟨_, _, hv₂e⟩ := hparse_hw v₂ r (c + 1) hv₂
    have hv₁lt := (hbag_v_lt r c v₁ hr (by omega) hv₁e).1
    obtain ⟨fi, hfi, _⟩ := (hexWall_adj_iff_exists_nbr hk hv₁lt).mp hadj
    have hinv : hexWallNbr k v₂ fi = v₁ := by rw [← hfi, hexWallNbr_invol hk hv₁lt fi]
    have hne : v₁ ≠ v₂ := (hexWall k).toSimpleGraph.ne_of_adj hadj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨w₂, hw₂_bag, hw₂_adj⟩ := fork_bag_mid_adj ha hb hr hc fi.2 hv₂e
      refine ⟨forkMid k a b fi.1 v₁, w₂, ?_, hw₂_bag, ?_⟩
      · exact forkQCert_mem_cell_iff.mpr ⟨hr, by omega, v₁, hv₁e,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨fi.1, fi.2, Or.inl (by simpa [hfi] using hlt), rfl⟩))))⟩
      · have hmid_eq : forkMid k a b fi.1 v₂ = forkMid k a b fi.1 v₁ := by
          rw [← hfi]; exact forkMid_symm hk hv₁lt fi.2
        exact (hmid_eq ▸ hw₂_adj).symm
    · obtain ⟨w₁, hw₁_bag, hw₁_adj⟩ := fork_bag_mid_adj ha hb hr (by omega) fi.2 hv₁e
      refine ⟨w₁, forkMid k a b fi.1 v₂, hw₁_bag, ?_, ?_⟩
      · exact forkQCert_mem_cell_iff.mpr ⟨hr, hc, v₂, hv₂e,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨fi.1, fi.2, Or.inl (by simpa [hinv] using hgt), rfl⟩))))⟩
      · have hmid_eq : forkMid k a b fi.1 v₁ = forkMid k a b fi.1 v₂ := by
          rw [← hfi, forkMid_symm hk hv₁lt fi.2]
        exact hmid_eq ▸ hw₁_adj
  · -- (6) Vertical bag adjacency inherited from `hexWallCert k`.
    intro r c hr hc
    obtain ⟨v₁, v₂, hv₁, hv₂, hadj⟩ := (hexWallCert_valid hk).2.2.2.2.2.2 r c hr hc
    obtain ⟨_, _, hv₁e⟩ := hparse_hw v₁ r c hv₁
    obtain ⟨_, _, hv₂e⟩ := hparse_hw v₂ (r + 1) c hv₂
    have hv₁lt := (hbag_v_lt r c v₁ (by omega) hc hv₁e).1
    obtain ⟨fi, hfi, _⟩ := (hexWall_adj_iff_exists_nbr hk hv₁lt).mp hadj
    have hinv : hexWallNbr k v₂ fi = v₁ := by rw [← hfi, hexWallNbr_invol hk hv₁lt fi]
    have hne : v₁ ≠ v₂ := (hexWall k).toSimpleGraph.ne_of_adj hadj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨w₂, hw₂_bag, hw₂_adj⟩ := fork_bag_mid_adj ha hb hr hc fi.2 hv₂e
      refine ⟨forkMid k a b fi.1 v₁, w₂, ?_, hw₂_bag, ?_⟩
      · exact forkQCert_mem_cell_iff.mpr ⟨by omega, hc, v₁, hv₁e,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨fi.1, fi.2, Or.inl (by simpa [hfi] using hlt), rfl⟩))))⟩
      · have hmid_eq : forkMid k a b fi.1 v₂ = forkMid k a b fi.1 v₁ := by
          rw [← hfi]; exact forkMid_symm hk hv₁lt fi.2
        exact (hmid_eq ▸ hw₂_adj).symm
    · obtain ⟨w₁, hw₁_bag, hw₁_adj⟩ := fork_bag_mid_adj ha hb (by omega) hc fi.2 hv₁e
      refine ⟨w₁, forkMid k a b fi.1 v₂, hw₁_bag, ?_, ?_⟩
      · exact forkQCert_mem_cell_iff.mpr ⟨hr, hc, v₂, hv₂e,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨fi.1, fi.2, Or.inl (by simpa [hinv] using hgt), rfl⟩))))⟩
      · have hmid_eq : forkMid k a b fi.1 v₁ = forkMid k a b fi.1 v₂ := by
          rw [← hfi, forkMid_symm hk hv₁lt fi.2]
        exact hmid_eq ▸ hw₁_adj

end ForkPattern

/-! ### 5. Core Substitution Map `forkCoreMap` and Witness Finder `findCaseFork` -/

section ForkFinder

/-- Leaf-degree (`degl`) computed as a primitive-recursive function on `Graph`. -/
@[expose]
def deglBool (T : Graph) (s : ℕ) : ℕ :=
  ((treeNbrs T s).filter (isRayNbrBool T s)).length

/-- Descending sort of `l` by `key` via stable filter-insertion. -/
@[expose]
def sortDescBy (key : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  l.foldr (fun x acc =>
    acc.filter (fun y => decide (key x < key y)) ++ [x] ++
      acc.filter (fun y => decide (key y ≤ key x))) []

/-- Extract the designated length-`a` ray `F_a` of an `(a, b)`-fork `s`. -/
@[expose]
def pickForkRayA (T : Graph) (a s : ℕ) : List ℕ :=
  ((treeNbrs T s).filterMap fun w =>
    match rayEndLen T s w with
    | some p => if p.length = a + 1 then some p else none
    | none => none).getD 0 []

/-- Extract the designated length-`b` ray `F_b` (distinct from `F_a`) of an `(a, b)`-fork `s`. -/
@[expose]
def pickForkRayB (T : Graph) (a b s : ℕ) : List ℕ :=
  let rA := pickForkRayA T a s
  ((treeNbrs T s).filterMap fun w =>
    match rayEndLen T s w with
    | some p => if p.length = b + 1 && !decide (p = rA) then some p else none
    | none => none).getD 0 []

/-- Core substitution map `γ : F → V(forkQ k a b)` (`def:gam_gamE_forks`) represented as an
explicit association list `List (ℕ × ℕ)`. -/
@[expose]
def forkCoreMap (k a b : ℕ) (sources : List ℕ) (raysA raysB : List (List ℕ)) : List (ℕ × ℕ) :=
  let N := 2 * k * (2 * k)
  (List.range N).flatMap fun v =>
    let s1 := sources.getD (2 * v) 0
    let s2 := sources.getD (2 * v + 1) 0
    let rA1 := raysA.getD (2 * v) []
    let rB1 := raysB.getD (2 * v) []
    let rA2 := raysA.getD (2 * v + 1) []
    let rB2 := raysB.getD (2 * v + 1) []
    [(s1, forkV1 v)] ++
    ((List.range a).map fun t =>
      (rA1.getD (t + 1) 0,
        if t + 1 < a then forkSInt k a v (t + 1) else forkMid k a b 0 v)) ++
    ((List.range b).map fun t =>
      (rB1.getD (t + 1) 0,
        if t + 1 < b then forkMInt k a b v (t + 1) else forkMid k a b 1 v)) ++
    [(s2, forkV2 v)] ++
    ((List.range a).map fun t =>
      (rA2.getD (t + 1) 0,
        if t + 1 < a then forkBInt k a b v (t + 1) else forkV1 v)) ++
    ((List.range b).map fun t =>
      (rB2.getD (t + 1) 0,
        if t + 1 < b then forkLInt k a b v (t + 1) else forkMid k a b 2 v))

/-- Try a fixed `(a, b)` pair (`1 ≤ a ≤ b`): find `2 * N` `(a, b)`-forks sorted descending by
`deglBool T`, pick their rays `F_a, F_b`, and return `(forkQCert k a b, forkCoreMap ...)`. -/
@[expose]
def tryCaseForkAB (k : ℕ) (T : Graph) (a b : ℕ) : Option (GridMinorCert × List (ℕ × ℕ)) :=
  let N := 2 * k * (2 * k)
  let cands := (graphVerts T).filter fun s => isABForkBool T a b s
  let sorted := sortDescBy (deglBool T) cands
  if 2 * N ≤ sorted.length then
    let sources := sorted.take (2 * N)
    let raysA := sources.map (pickForkRayA T a)
    let raysB := sources.map (pickForkRayB T a b)
    some (forkQCert k a b, forkCoreMap k a b sources raysA raysB)
  else none

/-- Primitive-recursive witness finder for Section 4.3 (`sec:caseF`): searches `1 ≤ a ≤ b ≤ |V(T)|`
for `2 * (2k)^2` `(a, b)`-forks in `T`. -/
@[expose]
def findCaseFork (k : ℕ) (T : Graph) : Option (GridMinorCert × List (ℕ × ℕ)) :=
  if k < 2 then none
  else
    let n := (graphVerts T).length
    (List.range n).findSome? fun a0 =>
      let a := a0 + 1
      (List.range (n - a0)).findSome? fun d0 =>
        let b := a + d0
        tryCaseForkAB k T a b

end ForkFinder

end Papers.arxiv_2301_01696

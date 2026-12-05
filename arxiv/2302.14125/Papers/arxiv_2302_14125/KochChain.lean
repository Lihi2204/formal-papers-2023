module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Manuel Wettstein, "A Note on
   the Faces of the Dual Koch Arrangement", arXiv:2302.14125 (v1),
   https://arxiv.org/abs/2302.14125v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Koch Chain $K_s$: Recursive Construction, Triangle Containment, and $x$-Monotonicity

This module formalizes the recursive construction and coordinate geometry of the Koch chain
$K_s$ in the Euclidean plane `EuclideanSpace ℝ (Fin 2)` from Bernd Gärtner and Manuel Wettstein,
*A Note on the Faces of the Dual Koch Arrangement* (`arXiv:2302.14125v1`, Section "The Koch chain",
Figures 1 and 2):

1. **Index set and coordinates**:
   `halfPow s = 2 ^ (s - 1)`, `KochIndex s = {i : ℤ // -halfPow s ≤ i ∧ i ≤ halfPow s}` of
   cardinality $2^s + 1$, endpoints `leftEndpoint s`, `midPoint s`, `rightEndpoint s`, and the
   recursive flattening, rotation, and translation maps `leftKochMap` and `rightKochMap` defining
   `kochPoint ε s : KochIndex s → EuclideanSpace ℝ (Fin 2)`.
2. **Initial triangle containment and symmetry**:
   Base triangle vertices $p_{-2^{s-1}} = (-1, 0)$, $p_0 = (0, -1)$, $p_{+2^{s-1}} = (1, 0)$,
   reflection symmetry $p_{-i} = (-x(p_i), y(p_i))$, and strict interior containment
   `InInitialTriangleInterior (kochPoint ε s i)` (and membership in the convex hull of the three
   initial vertices) for all $i \notin \{-2^{s-1}, 0, 2^{s-1}\}$.
3. **Sufficient flatness and strict $x$-coordinate monotonicity**:
   The explicit flatness condition `IsSufficientlyFlat ε s`, the universal schedule
   `defaultKochSchedule`, the uniform gap bound `x_gap_kochPoint`, and strict $x$-coordinate
   monotonicity `strictMono_kochPoint_x` ($i < j \implies x(p_i) < x(p_j)$).

## Main declarations

- `Papers.arxiv_2302_14125.KochIndex`
- `Papers.arxiv_2302_14125.kochPoint`
- `Papers.arxiv_2302_14125.kochChainFinset`
- `Papers.arxiv_2302_14125.card_kochChainFinset`
- `Papers.arxiv_2302_14125.kochChainFinset_succ_eq_image_union`
- `Papers.arxiv_2302_14125.IsSufficientlyFlat`
- `Papers.arxiv_2302_14125.defaultKochSchedule`
- `Papers.arxiv_2302_14125.strictMono_kochPoint_x`
- `Papers.arxiv_2302_14125.inInitialTriangleInterior_kochPoint`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.14125v1`, Section "The Koch
chain", lines 49–65, , ).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_14125

open EuclideanSpace Finset

/-! ### 1. Index set `KochIndex s` of cardinality $2^s + 1$ -/

/-- The half-width $2^{s-1}$ of the index range $\{-2^{s-1}, \dots, +2^{s-1}\}$ of the Koch chain
$K_s$. -/
def halfPow (s : ℕ) : ℤ := (2 : ℤ) ^ (s - 1)

@[simp]
lemma halfPow_zero : halfPow 0 = 1 := rfl

@[simp]
lemma halfPow_one : halfPow 1 = 1 := rfl

lemma halfPow_two : halfPow 2 = 2 := rfl

lemma halfPow_pos (s : ℕ) : 0 < halfPow s := by
  unfold halfPow; positivity

lemma halfPow_nonneg (s : ℕ) : 0 ≤ halfPow s :=
  (halfPow_pos s).le

lemma halfPow_succ {s : ℕ} (hs : 1 ≤ s) : halfPow (s + 1) = 2 * halfPow s := by
  unfold halfPow
  have hsub : s + 1 - 1 = (s - 1) + 1 := by omega
  rw [hsub, pow_succ']

lemma two_mul_halfPow {s : ℕ} (hs : 1 ≤ s) : 2 * halfPow s = (2 : ℤ) ^ s := by
  unfold halfPow
  have h : (2 : ℤ) ^ s = 2 * (2 : ℤ) ^ (s - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ']
  exact h.symm

/-- The index type $\{-2^{s-1}, \dots, +2^{s-1}\}$ of the $2^s + 1$ points of the Koch chain
$K_s$. -/
abbrev KochIndex (s : ℕ) : Type := {i : ℤ // -halfPow s ≤ i ∧ i ≤ halfPow s}

/-- Finite enumeration of `KochIndex s` as the integer interval `[-halfPow s, halfPow s]`. -/
instance instFintypeKochIndex (s : ℕ) : Fintype (KochIndex s) :=
  @Fintype.ofFinset ℤ {i : ℤ | -halfPow s ≤ i ∧ i ≤ halfPow s}
    (Finset.Icc (-halfPow s) (halfPow s)) (fun _ ↦ Finset.mem_Icc)

/-- The Koch chain $K_s$ ($s \ge 1$) is indexed by $2^s + 1$ indices. -/
theorem card_kochIndex {s : ℕ} (hs : 1 ≤ s) : Fintype.card (KochIndex s) = 2 ^ s + 1 := by
  have hcard : Fintype.card (KochIndex s) = (Finset.Icc (-halfPow s) (halfPow s)).card :=
    Fintype.card_ofFinset (Finset.Icc (-halfPow s) (halfPow s)) (fun _ ↦ Finset.mem_Icc)
  rw [hcard, Int.card_Icc]
  have hpos := halfPow_pos s
  have htwo := two_mul_halfPow hs
  have hcast : ((2 ^ s : ℕ) : ℤ) = (2 : ℤ) ^ s := Nat.cast_pow 2 s
  omega

/-- The leftmost index $-2^{s-1}$ of $K_s$. -/
def leftEndpoint (s : ℕ) : KochIndex s :=
  ⟨-halfPow s, le_rfl, by linarith [halfPow_pos s]⟩

/-- The middle apex index $0$ of $K_s$. -/
def midPoint (s : ℕ) : KochIndex s :=
  ⟨0, by linarith [halfPow_pos s], by linarith [halfPow_pos s]⟩

/-- The rightmost index $+2^{s-1}$ of $K_s$. -/
def rightEndpoint (s : ℕ) : KochIndex s :=
  ⟨halfPow s, by linarith [halfPow_pos s], le_rfl⟩

/-- Order-reversing negation $i \mapsto -i$ on `KochIndex s`. -/
def negIndex {s : ℕ} (i : KochIndex s) : KochIndex s :=
  ⟨-i.1, by linarith [i.2.2], by linarith [i.2.1]⟩

@[simp]
lemma coe_leftEndpoint (s : ℕ) : (leftEndpoint s : ℤ) = -halfPow s := rfl

@[simp]
lemma coe_midPoint (s : ℕ) : (midPoint s : ℤ) = 0 := rfl

@[simp]
lemma coe_rightEndpoint (s : ℕ) : (rightEndpoint s : ℤ) = halfPow s := rfl

@[simp]
lemma coe_negIndex {s : ℕ} (i : KochIndex s) : (negIndex i : ℤ) = -i.1 := rfl

@[simp]
lemma negIndex_negIndex {s : ℕ} (i : KochIndex s) : negIndex (negIndex i) = i := by
  ext; simp

/-- Embedding $j \mapsto j - 2^{s-1}$ of `KochIndex s` into the left half $\{-2^s, \dots, 0\}$ of
`KochIndex (s + 1)`. -/
def leftEmbed {s : ℕ} (hs : 1 ≤ s) (j : KochIndex s) : KochIndex (s + 1) :=
  ⟨j.1 - halfPow s, by linarith [j.2.1, halfPow_succ hs],
    by linarith [j.2.2, halfPow_pos s, halfPow_succ hs]⟩

/-- Embedding $j \mapsto j + 2^{s-1}$ of `KochIndex s` into the right half $\{0, \dots, 2^s\}$ of
`KochIndex (s + 1)`. -/
def rightEmbed {s : ℕ} (hs : 1 ≤ s) (j : KochIndex s) : KochIndex (s + 1) :=
  ⟨j.1 + halfPow s, by linarith [j.2.1, halfPow_pos s, halfPow_succ hs],
    by linarith [j.2.2, halfPow_succ hs]⟩

@[simp]
lemma coe_leftEmbed {s : ℕ} (hs : 1 ≤ s) (j : KochIndex s) :
    (leftEmbed hs j : ℤ) = j.1 - halfPow s := rfl

@[simp]
lemma coe_rightEmbed {s : ℕ} (hs : 1 ≤ s) (j : KochIndex s) :
    (rightEmbed hs j : ℤ) = j.1 + halfPow s := rfl

lemma leftEmbed_injective {s : ℕ} (hs : 1 ≤ s) : Function.Injective (leftEmbed hs) := fun _ _ h ↦
  Subtype.ext (by have := congrArg Subtype.val h; simp at this; omega)

lemma rightEmbed_injective {s : ℕ} (hs : 1 ≤ s) : Function.Injective (rightEmbed hs) := fun _ _ h ↦
  Subtype.ext (by have := congrArg Subtype.val h; simp at this; omega)

/-! ### 2. Euclidean plane points and recursive construction of $K_s$ -/

/-- Constructor for a point $(x, y)$ in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
def mkPoint2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

@[simp]
lemma mkPoint2_zero (x y : ℝ) : mkPoint2 x y 0 = x := rfl

@[simp]
lemma mkPoint2_one (x y : ℝ) : mkPoint2 x y 1 = y := rfl

@[ext]
lemma point2_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> assumption

@[simp]
lemma mkPoint2_eta (p : EuclideanSpace ℝ (Fin 2)) : mkPoint2 (p 0) (p 1) = p := by
  ext <;> rfl

lemma eq_coord_smul_add (q : EuclideanSpace ℝ (Fin 2)) :
    q = q 0 • mkPoint2 1 0 + q 1 • mkPoint2 0 1 := by
  ext <;> simp [mkPoint2]

/-- The affine flattening, rotation, and translation map placing a copy of $K_{s-1}$ onto the left
edge $p_{-2^{s-1}} p_0$ inside the initial triangle, with flatness parameter $\varepsilon$. -/
noncomputable def leftKochMap (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint2 ((p 0 - 1) / 2 - ε * p 1) (-(p 0 + 1) / 2 - ε * p 1)

/-- The affine flattening, rotation, and translation map placing a copy of $K_{s-1}$ onto the right
edge $p_0 p_{+2^{s-1}}$ inside the initial triangle, with flatness parameter $\varepsilon$. -/
noncomputable def rightKochMap (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint2 ((p 0 + 1) / 2 + ε * p 1) ((p 0 - 1) / 2 - ε * p 1)

@[simp]
lemma leftKochMap_zero (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    leftKochMap ε p 0 = (p 0 - 1) / 2 - ε * p 1 := rfl

@[simp]
lemma leftKochMap_one (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    leftKochMap ε p 1 = -(p 0 + 1) / 2 - ε * p 1 := rfl

@[simp]
lemma rightKochMap_zero (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rightKochMap ε p 0 = (p 0 + 1) / 2 + ε * p 1 := rfl

@[simp]
lemma rightKochMap_one (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rightKochMap ε p 1 = (p 0 - 1) / 2 - ε * p 1 := rfl

@[simp]
lemma leftKochMap_left_vertex (ε : ℝ) :
    leftKochMap ε (mkPoint2 (-1) 0) = mkPoint2 (-1) 0 := by
  ext <;> simp; ring

@[simp]
lemma leftKochMap_right_vertex (ε : ℝ) :
    leftKochMap ε (mkPoint2 1 0) = mkPoint2 0 (-1) := by
  ext <;> simp

@[simp]
lemma rightKochMap_left_vertex (ε : ℝ) :
    rightKochMap ε (mkPoint2 (-1) 0) = mkPoint2 0 (-1) := by
  ext <;> simp; ring

@[simp]
lemma rightKochMap_right_vertex (ε : ℝ) :
    rightKochMap ε (mkPoint2 1 0) = mkPoint2 1 0 := by
  ext <;> simp

/-- Auxiliary integer-indexed recursive definition of the Koch chain $K_s$ with flatness parameter
schedule $\varepsilon : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def kochChainAux (ε : ℕ → ℝ) : ℕ → ℤ → EuclideanSpace ℝ (Fin 2)
  | 0, i =>
    if i < 0 then mkPoint2 (-1) 0
    else if i = 0 then mkPoint2 0 (-1)
    else mkPoint2 1 0
  | 1, i =>
    if i < 0 then mkPoint2 (-1) 0
    else if i = 0 then mkPoint2 0 (-1)
    else mkPoint2 1 0
  | s + 2, i =>
    if i ≤ 0 then leftKochMap (ε (s + 2)) (kochChainAux ε (s + 1) (i + halfPow (s + 1)))
    else rightKochMap (ε (s + 2)) (kochChainAux ε (s + 1) (i - halfPow (s + 1)))

/-- The $i$-th point $p_i \in \mathbb{R}^2$ of the Koch chain $K_s$ for $i \in \{-2^{s-1}, \dots,
2^{s-1}\}$ under flatness schedule $\varepsilon : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def kochPoint (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s) : EuclideanSpace ℝ (Fin 2) :=
  kochChainAux ε s i.1

/-- The finite point set $K_s \subset \mathbb{R}^2$ of the Koch chain. -/
noncomputable def kochChainFinset (ε : ℕ → ℝ) (s : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image (kochPoint ε s)

lemma kochChainAux_succ_of_le_zero (ε : ℕ → ℝ) {s : ℕ} (hs : 1 ≤ s) {i : ℤ} (hi : i ≤ 0) :
    kochChainAux ε (s + 1) i = leftKochMap (ε (s + 1)) (kochChainAux ε s (i + halfPow s)) := by
  rcases s with _ | s
  · omega
  · simp [kochChainAux, hi]

lemma kochChainAux_succ_of_pos (ε : ℕ → ℝ) {s : ℕ} (hs : 1 ≤ s) {i : ℤ} (hi : 0 < i) :
    kochChainAux ε (s + 1) i = rightKochMap (ε (s + 1)) (kochChainAux ε s (i - halfPow s)) := by
  rcases s with _ | s
  · omega
  · have hnot : ¬ i ≤ 0 := not_le.mpr hi
    simp [kochChainAux, hnot]

/-- At $i = -2^{s-1}$, $p_{-2^{s-1}} = (-1, 0)$ for all $s \ge 1$. -/
@[simp]
theorem kochChainAux_neg_halfPow (ε : ℕ → ℝ) (s : ℕ) :
    kochChainAux ε s (-halfPow s) = mkPoint2 (-1) 0 := by
  induction s with
  | zero => simp [kochChainAux]
  | succ s ih =>
    rcases s with _ | s
    · simp [kochChainAux]
    · have hs : 1 ≤ s + 1 := Nat.succ_pos s
      have hle : -halfPow (s + 2) ≤ 0 := by linarith [halfPow_pos (s + 2)]
      rw [kochChainAux_succ_of_le_zero ε hs hle]
      have hshift : -halfPow (s + 2) + halfPow (s + 1) = -halfPow (s + 1) := by
        linarith [halfPow_succ hs]
      rw [hshift, ih, leftKochMap_left_vertex]

/-- At $i = +2^{s-1}$, $p_{+2^{s-1}} = (1, 0)$ for all $s \ge 1$. -/
@[simp]
theorem kochChainAux_halfPow (ε : ℕ → ℝ) (s : ℕ) :
    kochChainAux ε s (halfPow s) = mkPoint2 1 0 := by
  induction s with
  | zero => simp [kochChainAux]
  | succ s ih =>
    rcases s with _ | s
    · simp [kochChainAux]
    · have hs : 1 ≤ s + 1 := Nat.succ_pos s
      have hpos : 0 < halfPow (s + 2) := halfPow_pos (s + 2)
      rw [kochChainAux_succ_of_pos ε hs hpos]
      have hshift : halfPow (s + 2) - halfPow (s + 1) = halfPow (s + 1) := by
        linarith [halfPow_succ hs]
      rw [hshift, ih, rightKochMap_right_vertex]

/-- At $i = 0$, $p_0 = (0, -1)$ for all $s \ge 1$. -/
@[simp]
theorem kochChainAux_zero (ε : ℕ → ℝ) (s : ℕ) :
    kochChainAux ε s 0 = mkPoint2 0 (-1) := by
  rcases s with _ | _ | s
  · simp [kochChainAux]
  · simp [kochChainAux]
  · have hs : 1 ≤ s + 1 := Nat.succ_pos s
    rw [kochChainAux_succ_of_le_zero ε hs le_rfl, zero_add, kochChainAux_halfPow,
      leftKochMap_right_vertex]

@[simp]
theorem kochPoint_leftEndpoint (ε : ℕ → ℝ) (s : ℕ) :
    kochPoint ε s (leftEndpoint s) = mkPoint2 (-1) 0 :=
  kochChainAux_neg_halfPow ε s

@[simp]
theorem kochPoint_midPoint (ε : ℕ → ℝ) (s : ℕ) :
    kochPoint ε s (midPoint s) = mkPoint2 0 (-1) :=
  kochChainAux_zero ε s

@[simp]
theorem kochPoint_rightEndpoint (ε : ℕ → ℝ) (s : ℕ) :
    kochPoint ε s (rightEndpoint s) = mkPoint2 1 0 :=
  kochChainAux_halfPow ε s

/-- Unconditional recursive step on the left copy $\{-2^s, \dots, 0\}$ (including $i = 0$). -/
theorem kochPoint_leftEmbed (ε : ℕ → ℝ) {s : ℕ} (hs : 1 ≤ s) (j : KochIndex s) :
    kochPoint ε (s + 1) (leftEmbed hs j) = leftKochMap (ε (s + 1)) (kochPoint ε s j) := by
  unfold kochPoint
  have hle : (leftEmbed hs j : ℤ) ≤ 0 := by
    rw [coe_leftEmbed]; linarith [j.2.2]
  rw [kochChainAux_succ_of_le_zero ε hs hle, coe_leftEmbed, sub_add_cancel]

/-- Unconditional recursive step on the right copy $\{0, \dots, 2^s\}$ (including $i = 0$). -/
theorem kochPoint_rightEmbed (ε : ℕ → ℝ) {s : ℕ} (hs : 1 ≤ s) (j : KochIndex s) :
    kochPoint ε (s + 1) (rightEmbed hs j) = rightKochMap (ε (s + 1)) (kochPoint ε s j) := by
  unfold kochPoint
  by_cases hj : j.1 = -halfPow s
  · have h0 : (rightEmbed hs j : ℤ) = 0 := by rw [coe_rightEmbed, hj, neg_add_cancel]
    have hj_eq : kochChainAux ε s j.1 = mkPoint2 (-1) 0 := by
      rw [hj, kochChainAux_neg_halfPow]
    rw [h0, kochChainAux_zero, hj_eq, rightKochMap_left_vertex]
  · have hpos : 0 < (rightEmbed hs j : ℤ) := by
      rw [coe_rightEmbed]
      have hgt : -halfPow s < j.1 := lt_of_le_of_ne j.2.1 (Ne.symm hj)
      linarith
    rw [kochChainAux_succ_of_pos ε hs hpos, coe_rightEmbed, add_sub_cancel_right]

/-- Horizontal reflection symmetry of the Koch chain: $p_{-i} = (-x(p_i), y(p_i))$. -/
theorem kochChainAux_neg (ε : ℕ → ℝ) :
    ∀ (s : ℕ) {i : ℤ}, -halfPow s ≤ i → i ≤ halfPow s →
      kochChainAux ε s (-i) = mkPoint2 (-kochChainAux ε s i 0) (kochChainAux ε s i 1)
  | 0, i, _, _ => by
    unfold kochChainAux
    split_ifs <;> first | omega | (ext <;> simp)
  | 1, i, _, _ => by
    unfold kochChainAux
    split_ifs <;> first | omega | (ext <;> simp)
  | s + 2, i, hlo, hhi => by
    have hs : 1 ≤ s + 1 := Nat.succ_pos s
    have hpow := halfPow_succ hs
    rcases lt_trichotomy i 0 with hlt | rfl | hgt
    · have hle : i ≤ 0 := hlt.le
      have hpos : 0 < -i := by linarith
      rw [kochChainAux_succ_of_le_zero ε hs hle, kochChainAux_succ_of_pos ε hs hpos]
      have harg : -i - halfPow (s + 1) = -(i + halfPow (s + 1)) := by ring
      rw [harg, kochChainAux_neg ε (s + 1) (by linarith) (by linarith)]
      ext <;> simp [leftKochMap, rightKochMap] <;> ring
    · simp
    · have hle : -i ≤ 0 := by linarith
      rw [kochChainAux_succ_of_le_zero ε hs hle, kochChainAux_succ_of_pos ε hs hgt]
      have harg : -i + halfPow (s + 1) = -(i - halfPow (s + 1)) := by ring
      rw [harg, kochChainAux_neg ε (s + 1) (by linarith) (by linarith)]
      ext <;> simp [leftKochMap, rightKochMap] <;> ring

theorem kochPoint_negIndex (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s) :
    kochPoint ε s (negIndex i) = mkPoint2 (-kochPoint ε s i 0) (kochPoint ε s i 1) :=
  kochChainAux_neg ε s i.2.1 i.2.2

/-! ### 3. Initial triangle containment, sufficient flatness, and $x$-monotonicity -/

/-- A point $p = (x, y) \in \mathbb{R}^2$ lies in the open interior of the initial triangle
$\triangle(p_{-2^{s-1}}, p_0, p_{+2^{s-1}}) = \triangle((-1, 0), (0, -1), (1, 0))$ when
$y < 0$, $x + y > -1$, and $x - y < 1$. -/
def InInitialTriangleInterior (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p 1 < 0 ∧ -1 < p 0 + p 1 ∧ p 0 - p 1 < 1

/-- A point $p = (x, y) \in \mathbb{R}^2$ lies in the closed initial triangle
$\triangle((-1, 0), (0, -1), (1, 0))$ when $y \le 0$, $x + y \ge -1$, and $x - y \le 1$. -/
def InInitialTriangle (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p 1 ≤ 0 ∧ -1 ≤ p 0 + p 1 ∧ p 0 - p 1 ≤ 1

lemma InInitialTriangleInterior.inInitialTriangle {p : EuclideanSpace ℝ (Fin 2)}
    (hp : InInitialTriangleInterior p) : InInitialTriangle p :=
  ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

lemma InInitialTriangle.bounds {p : EuclideanSpace ℝ (Fin 2)} (hp : InInitialTriangle p) :
    -1 ≤ p 0 ∧ p 0 ≤ 1 ∧ -1 ≤ p 1 ∧ p 1 ≤ 0 := by
  rcases hp with ⟨h1, h2, h3⟩
  refine ⟨by linarith, by linarith, by linarith, h1⟩

/-- Every point satisfying `InInitialTriangleInterior p` is a strict convex combination of the
three initial triangle vertices $(-1, 0)$, $(0, -1)$, and $(1, 0)$ with strictly positive weights.
-/
theorem exists_pos_barycentric_of_inInitialTriangleInterior {p : EuclideanSpace ℝ (Fin 2)}
    (hp : InInitialTriangleInterior p) :
    ∃ w₁ w₂ w₃ : ℝ, 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
      w₁ • mkPoint2 (-1) 0 + w₂ • mkPoint2 0 (-1) + w₃ • mkPoint2 1 0 = p := by
  rcases hp with ⟨hy, hsum, hdiff⟩
  refine ⟨(1 - p 0 + p 1) / 2, -p 1, (1 + p 0 + p 1) / 2,
    by linarith, by linarith, by linarith, by ring, ?_⟩
  ext <;> simp; ring

/-- Sufficient flatness condition on the parameter schedule $\varepsilon : \mathbb{N} \to
\mathbb{R}$ up to iteration $s$: for each $2 \le r \le s$,
$0 < \varepsilon_r \le \frac{1}{32} ((1 / 4)^{r-2})^2$. -/
def IsSufficientlyFlat (ε : ℕ → ℝ) (s : ℕ) : Prop :=
  ∀ r : ℕ, 2 ≤ r → r ≤ s → 0 < ε r ∧ ε r ≤ (1 / 32 : ℝ) * ((1 / 4 : ℝ) ^ (r - 2)) ^ 2

/-- Canonical universal flatness schedule $\varepsilon_r = \frac{1}{32} ((1 / 4)^{r-2})^2$. -/
noncomputable def defaultKochSchedule (r : ℕ) : ℝ :=
  (1 / 32 : ℝ) * ((1 / 4 : ℝ) ^ (r - 2)) ^ 2

/-- The canonical universal schedule `defaultKochSchedule` satisfies `IsSufficientlyFlat` for
every $s \in \mathbb{N}$. -/
theorem isSufficientlyFlat_defaultKochSchedule (s : ℕ) :
    IsSufficientlyFlat defaultKochSchedule s := by
  intro r _ _
  unfold defaultKochSchedule
  exact ⟨by positivity, le_rfl⟩

lemma IsSufficientlyFlat.mono {ε : ℕ → ℝ} {s₁ s₂ : ℕ} (h : IsSufficientlyFlat ε s₂)
    (hle : s₁ ≤ s₂) : IsSufficientlyFlat ε s₁ :=
  fun r hr1 hr2 ↦ h r hr1 (hr2.trans hle)

lemma IsSufficientlyFlat.step {ε : ℕ → ℝ} {s : ℕ} (h : IsSufficientlyFlat ε (s + 2)) :
    0 < ε (s + 2) ∧ ε (s + 2) ≤ (1 / 32 : ℝ) * ((1 / 4 : ℝ) ^ s) ^ 2 ∧
      ε (s + 2) ≤ (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ s ∧ ε (s + 2) ≤ 1 / 32 := by
  have ⟨hpos, hle⟩ := h (s + 2) (by omega) le_rfl
  change ε (s + 2) ≤ (1 / 32 : ℝ) * ((1 / 4 : ℝ) ^ s) ^ 2 at hle
  have hle1 : (1 / 4 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpos_pow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ s := by positivity
  refine ⟨hpos, hle, by nlinarith, by nlinarith⟩

/-- Every point of the Koch chain $K_s$ under a sufficiently flat schedule lies in the closed
initial triangle $\triangle((-1, 0), (0, -1), (1, 0))$. -/
theorem inInitialTriangle_kochPoint {ε : ℕ → ℝ} {s : ℕ} (hflat : IsSufficientlyFlat ε s)
    (i : KochIndex s) : InInitialTriangle (kochPoint ε s i) := by
  induction s with
  | zero =>
    unfold kochPoint kochChainAux InInitialTriangle
    split_ifs <;> simp
  | succ s ih =>
    rcases s with _ | s
    · unfold kochPoint kochChainAux InInitialTriangle
      split_ifs <;> simp
    · have hs : 1 ≤ s + 1 := Nat.succ_pos s
      have hflat' : IsSufficientlyFlat ε (s + 1) := hflat.mono (Nat.le_succ (s + 1))
      have ⟨hε_pos, _, _, hε_half⟩ := hflat.step
      by_cases hi : i.1 ≤ 0
      · let j : KochIndex (s + 1) :=
          ⟨i.1 + halfPow (s + 1), by linarith [i.2.1, halfPow_succ hs], by linarith⟩
        have hij : i = leftEmbed hs j := by ext; simp [j]
        rw [hij, kochPoint_leftEmbed ε hs j]
        have hj_tri := ih hflat' j
        have hj := hj_tri.bounds
        rcases hj_tri with ⟨hj1, hj2, hj3⟩
        refine ⟨?_, ?_, ?_⟩ <;> dsimp [leftKochMap] <;> nlinarith
      · push Not at hi
        let j : KochIndex (s + 1) :=
          ⟨i.1 - halfPow (s + 1), by linarith, by linarith [i.2.2, halfPow_succ hs]⟩
        have hij : i = rightEmbed hs j := by ext; simp [j]
        rw [hij, kochPoint_rightEmbed ε hs j]
        have hj_tri := ih hflat' j
        have hj := hj_tri.bounds
        rcases hj_tri with ⟨hj1, hj2, hj3⟩
        refine ⟨?_, ?_, ?_⟩ <;> dsimp [rightKochMap] <;> nlinarith

/-- Uniform $x$-coordinate gap bound: for any $i < j$ in `KochIndex s` ($s \ge 1$) under a
sufficiently flat schedule, $x(p_j) - x(p_i) \ge (1 / 4)^{s-1}$. -/
theorem x_gap_kochPoint {ε : ℕ → ℝ} :
    ∀ {s : ℕ}, 1 ≤ s → IsSufficientlyFlat ε s →
      ∀ {i j : KochIndex s}, i < j →
        ((1 / 4 : ℝ) ^ (s - 1)) ≤ kochPoint ε s j 0 - kochPoint ε s i 0
  | 0, hs, _, _, _, _ => by omega
  | 1, _, _, i, j, hij => by
    change (1 : ℝ) ≤ kochChainAux ε 1 j.1 0 - kochChainAux ε 1 i.1 0
    have hi := i.2
    have hj := j.2
    have hlt : i.1 < j.1 := hij
    simp only [halfPow_one] at hi hj
    unfold kochChainAux
    split_ifs <;> simp <;> omega
  | s + 2, _, hflat, i, j, hij => by
    have hs : 1 ≤ s + 1 := Nat.succ_pos s
    have hflat' : IsSufficientlyFlat ε (s + 1) := hflat.mono (Nat.le_succ (s + 1))
    have ⟨hε_pos, _, hε_bound, _⟩ := hflat.step
    have hstep_left : ∀ {a b : KochIndex (s + 1)}, a < b →
        (1 / 4 : ℝ) ^ (s + 1) ≤
          kochPoint ε (s + 2) (leftEmbed hs b) 0 - kochPoint ε (s + 2) (leftEmbed hs a) 0 := by
      intro a b hab
      rw [kochPoint_leftEmbed, kochPoint_leftEmbed, leftKochMap_zero, leftKochMap_zero]
      have hgap : (1 / 4 : ℝ) ^ s ≤ kochPoint ε (s + 1) b 0 - kochPoint ε (s + 1) a 0 :=
        x_gap_kochPoint hs hflat' hab
      have ha := (inInitialTriangle_kochPoint hflat' a).bounds
      have hb := (inInitialTriangle_kochPoint hflat' b).bounds
      rw [pow_succ']
      change (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ s ≤
        (kochPoint ε (s + 1) b 0 - 1) / 2 - ε (s + 2) * kochPoint ε (s + 1) b 1 -
          ((kochPoint ε (s + 1) a 0 - 1) / 2 - ε (s + 2) * kochPoint ε (s + 1) a 1)
      nlinarith
    have hstep_right : ∀ {a b : KochIndex (s + 1)}, a < b →
        (1 / 4 : ℝ) ^ (s + 1) ≤
          kochPoint ε (s + 2) (rightEmbed hs b) 0 - kochPoint ε (s + 2) (rightEmbed hs a) 0 := by
      intro a b hab
      rw [kochPoint_rightEmbed, kochPoint_rightEmbed, rightKochMap_zero, rightKochMap_zero]
      have hgap : (1 / 4 : ℝ) ^ s ≤ kochPoint ε (s + 1) b 0 - kochPoint ε (s + 1) a 0 :=
        x_gap_kochPoint hs hflat' hab
      have ha := (inInitialTriangle_kochPoint hflat' a).bounds
      have hb := (inInitialTriangle_kochPoint hflat' b).bounds
      rw [pow_succ']
      change (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ s ≤
        (kochPoint ε (s + 1) b 0 + 1) / 2 + ε (s + 2) * kochPoint ε (s + 1) b 1 -
          ((kochPoint ε (s + 1) a 0 + 1) / 2 + ε (s + 2) * kochPoint ε (s + 1) a 1)
      nlinarith
    change (1 / 4 : ℝ) ^ (s + 1) ≤ kochPoint ε (s + 2) j 0 - kochPoint ε (s + 2) i 0
    have hlt : i.1 < j.1 := hij
    by_cases hj0 : j.1 ≤ 0
    · let a : KochIndex (s + 1) :=
        ⟨i.1 + halfPow (s + 1), by linarith [i.2.1, halfPow_succ hs], by linarith⟩
      let b : KochIndex (s + 1) :=
        ⟨j.1 + halfPow (s + 1), by linarith [j.2.1, halfPow_succ hs], by linarith⟩
      have hab : a < b := show a.1 < b.1 by dsimp [a, b]; omega
      have hi_eq : i = leftEmbed hs a := by ext; simp [a]
      have hj_eq : j = leftEmbed hs b := by ext; simp [b]
      rw [hi_eq, hj_eq]
      exact hstep_left hab
    · push Not at hj0
      by_cases hi0 : 0 ≤ i.1
      · let a : KochIndex (s + 1) :=
          ⟨i.1 - halfPow (s + 1), by linarith, by linarith [i.2.2, halfPow_succ hs]⟩
        let b : KochIndex (s + 1) :=
          ⟨j.1 - halfPow (s + 1), by linarith, by linarith [j.2.2, halfPow_succ hs]⟩
        have hab : a < b := show a.1 < b.1 by dsimp [a, b]; omega
        have hi_eq : i = rightEmbed hs a := by ext; simp [a]
        have hj_eq : j = rightEmbed hs b := by ext; simp [b]
        rw [hi_eq, hj_eq]
        exact hstep_right hab
      · push Not at hi0
        let a : KochIndex (s + 1) :=
          ⟨i.1 + halfPow (s + 1), by linarith [i.2.1, halfPow_succ hs], by linarith⟩
        let b : KochIndex (s + 1) :=
          ⟨j.1 - halfPow (s + 1), by linarith, by linarith [j.2.2, halfPow_succ hs]⟩
        have ha_lt : a < rightEndpoint (s + 1) := show a.1 < halfPow (s + 1) by dsimp [a]; omega
        have hb_gt : leftEndpoint (s + 1) < b := show -halfPow (s + 1) < b.1 by dsimp [b]; omega
        have hi_eq : i = leftEmbed hs a := by ext; simp [a]
        have hj_eq : j = rightEmbed hs b := by ext; simp [b]
        have hmid_l : leftEmbed hs (rightEndpoint (s + 1)) = midPoint (s + 2) := by ext; simp
        have hmid_r : rightEmbed hs (leftEndpoint (s + 1)) = midPoint (s + 2) := by ext; simp
        have h1 := hstep_left ha_lt
        have h2 := hstep_right hb_gt
        rw [← hi_eq, hmid_l] at h1
        rw [← hj_eq, hmid_r] at h2
        have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (s + 1) := by positivity
        linarith

/-- The points of the Koch chain $K_s$ are strictly ordered along the $x$-axis according to their
indices. -/
theorem strictMono_kochPoint_x {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s) (hflat : IsSufficientlyFlat ε s) :
    StrictMono (fun i : KochIndex s ↦ kochPoint ε s i 0) := by
  intro i j hij
  have hgap := x_gap_kochPoint hs hflat hij
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ (s - 1) := by positivity
  linarith

/-- Every point of $K_s$ other than the three initial vertices $p_{-2^{s-1}}, p_0, p_{+2^{s-1}}$
lies strictly in the interior of the initial triangle $\triangle(p_{-2^{s-1}}, p_0, p_{+2^{s-1}})$.
-/
theorem inInitialTriangleInterior_kochPoint {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {i : KochIndex s}
    (hleft : i ≠ leftEndpoint s) (hmid : i ≠ midPoint s) (hright : i ≠ rightEndpoint s) :
    InInitialTriangleInterior (kochPoint ε s i) := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases s with _ | s
    · exfalso
      have hi1 : -1 ≤ i.1 ∧ i.1 ≤ 1 := i.2
      have h1 : i.1 ≠ -1 := fun h ↦ hleft (Subtype.ext h)
      have h2 : i.1 ≠ 0 := fun h ↦ hmid (Subtype.ext h)
      have h3 : i.1 ≠ 1 := fun h ↦ hright (Subtype.ext h)
      omega
    · have hs1 : 1 ≤ s + 1 := Nat.succ_pos s
      have hflat' : IsSufficientlyFlat ε (s + 1) := hflat.mono (Nat.le_succ (s + 1))
      have ⟨hε_pos, _, hε_bound, _⟩ := hflat.step
      by_cases hi0 : i.1 ≤ 0
      · have hilt : i.1 < 0 := lt_of_le_of_ne hi0 (fun h ↦ hmid (Subtype.ext h))
        let j : KochIndex (s + 1) :=
          ⟨i.1 + halfPow (s + 1), by linarith [i.2.1, halfPow_succ hs1], by linarith⟩
        have hij : i = leftEmbed hs1 j := by ext; simp [j]
        have hj_left : leftEndpoint (s + 1) < j := by
          change -halfPow (s + 1) < j.1
          have hne : i.1 ≠ -halfPow (s + 2) := fun h ↦ hleft (Subtype.ext h)
          have hlt : -halfPow (s + 2) < i.1 := lt_of_le_of_ne i.2.1 (Ne.symm hne)
          linarith [halfPow_succ hs1]
        have hj_right : j < rightEndpoint (s + 1) := show j.1 < halfPow (s + 1) by dsimp [j]; omega
        have hgap_l : (1 / 4 : ℝ) ^ s ≤
            kochPoint ε (s + 1) j 0 - kochPoint ε (s + 1) (leftEndpoint (s + 1)) 0 :=
          x_gap_kochPoint hs1 hflat' hj_left
        have hgap_r : (1 / 4 : ℝ) ^ s ≤
            kochPoint ε (s + 1) (rightEndpoint (s + 1)) 0 - kochPoint ε (s + 1) j 0 :=
          x_gap_kochPoint hs1 hflat' hj_right
        rw [kochPoint_leftEndpoint, mkPoint2_zero] at hgap_l
        rw [kochPoint_rightEndpoint, mkPoint2_zero] at hgap_r
        have hj_tri := (inInitialTriangle_kochPoint hflat' j).bounds
        have hj_y_neg : kochPoint ε (s + 1) j 1 < 0 := by
          by_cases hjm : j = midPoint (s + 1)
          · rw [hjm, kochPoint_midPoint]; simp
          · exact (ih hs1 hflat' (ne_of_gt hj_left) hjm (ne_of_lt hj_right)).1
        rw [hij, kochPoint_leftEmbed ε hs1 j]
        refine ⟨?_, ?_, ?_⟩ <;> dsimp [leftKochMap] <;> nlinarith
      · push Not at hi0
        let j : KochIndex (s + 1) :=
          ⟨i.1 - halfPow (s + 1), by linarith, by linarith [i.2.2, halfPow_succ hs1]⟩
        have hij : i = rightEmbed hs1 j := by ext; simp [j]
        have hj_left : leftEndpoint (s + 1) < j := show -halfPow (s + 1) < j.1 by dsimp [j]; omega
        have hj_right : j < rightEndpoint (s + 1) := by
          change j.1 < halfPow (s + 1)
          have hne : i.1 ≠ halfPow (s + 2) := fun h ↦ hright (Subtype.ext h)
          have hlt : i.1 < halfPow (s + 2) := lt_of_le_of_ne i.2.2 hne
          linarith [halfPow_succ hs1]
        have hgap_l : (1 / 4 : ℝ) ^ s ≤
            kochPoint ε (s + 1) j 0 - kochPoint ε (s + 1) (leftEndpoint (s + 1)) 0 :=
          x_gap_kochPoint hs1 hflat' hj_left
        have hgap_r : (1 / 4 : ℝ) ^ s ≤
            kochPoint ε (s + 1) (rightEndpoint (s + 1)) 0 - kochPoint ε (s + 1) j 0 :=
          x_gap_kochPoint hs1 hflat' hj_right
        rw [kochPoint_leftEndpoint, mkPoint2_zero] at hgap_l
        rw [kochPoint_rightEndpoint, mkPoint2_zero] at hgap_r
        have hj_tri := (inInitialTriangle_kochPoint hflat' j).bounds
        have hj_y_neg : kochPoint ε (s + 1) j 1 < 0 := by
          by_cases hjm : j = midPoint (s + 1)
          · rw [hjm, kochPoint_midPoint]; simp
          · exact (ih hs1 hflat' (ne_of_gt hj_left) hjm (ne_of_lt hj_right)).1
        rw [hij, kochPoint_rightEmbed ε hs1 j]
        refine ⟨?_, ?_, ?_⟩ <;> dsimp [rightKochMap] <;> nlinarith

/-! ### 4. Point-set cardinality and orientation-preserving similarity decomposition -/

/-- Under a sufficiently flat schedule ($s \ge 1$), distinct indices in `KochIndex s` determine
distinct points in `EuclideanSpace ℝ (Fin 2)`. -/
theorem kochPoint_injective {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s) (hflat : IsSufficientlyFlat ε s) :
    Function.Injective (kochPoint ε s) := fun _ _ h ↦
  (strictMono_kochPoint_x hs hflat).injective
    (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h)

/-- The Koch chain point set `kochChainFinset ε s` has cardinality $2^s + 1$ for every $s \ge 1$
and every sufficiently flat schedule $\varepsilon$. -/
theorem card_kochChainFinset {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s) (hflat : IsSufficientlyFlat ε s) :
    (kochChainFinset ε s).card = 2 ^ s + 1 := by
  rw [kochChainFinset, Finset.card_image_of_injective _ (kochPoint_injective hs hflat),
    Finset.card_univ, card_kochIndex hs]

/-- At base iteration $s = 1$, `kochChainFinset ε 1` consists of the three vertices $(-1, 0)$,
$(0, -1)$, and $(1, 0)$. -/
theorem kochChainFinset_one (ε : ℕ → ℝ) :
    kochChainFinset ε 1 = {mkPoint2 (-1) 0, mkPoint2 0 (-1), mkPoint2 1 0} := by
  ext p; simp only [kochChainFinset, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    have hi := i.2; simp only [halfPow_one] at hi
    rcases (show i.1 = -1 ∨ i.1 = 0 ∨ i.1 = 1 by omega) with h | h | h
    · exact Or.inl (by rw [show i = leftEndpoint 1 from Subtype.ext h, kochPoint_leftEndpoint])
    · exact Or.inr (Or.inl (by rw [show i = midPoint 1 from Subtype.ext h, kochPoint_midPoint]))
    · exact Or.inr (Or.inr
        (by rw [show i = rightEndpoint 1 from Subtype.ext h, kochPoint_rightEndpoint]))
  · rintro (rfl | rfl | rfl)
    · exact ⟨leftEndpoint 1, kochPoint_leftEndpoint ε 1⟩
    · exact ⟨midPoint 1, kochPoint_midPoint ε 1⟩
    · exact ⟨rightEndpoint 1, kochPoint_rightEndpoint ε 1⟩

/-- Vertical flattening $(x, y) \mapsto (x, \delta y)$ by scale factor $\delta \in \mathbb{R}$. -/
noncomputable def flattenVertical (δ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  mkPoint2 (p 0) (δ * p 1)

/-- Direct (orientation-preserving) Euclidean similarity rotating by $+3\pi/4$, scaling by
$1 / \sqrt{2}$, and translating by $(-1 / 2, -1 / 2)$ onto the left edge $p_{-2^{s-1}} p_0$. -/
noncomputable def leftEdgeSimilarity (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  mkPoint2 ((-q 0 - q 1 - 1) / 2) ((q 0 - q 1 - 1) / 2)

/-- Direct (orientation-preserving) Euclidean similarity rotating by $-3\pi/4$, scaling by
$1 / \sqrt{2}$, and translating by $(1 / 2, -1 / 2)$ onto the right edge $p_0 p_{+2^{s-1}}$. -/
noncomputable def rightEdgeSimilarity (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  mkPoint2 ((-q 0 + q 1 + 1) / 2) ((-q 0 - q 1 - 1) / 2)

/-- The left copy of $K_s$ in $K_{s+1}$ equals the image of $K_s$ under positive vertical
flattening by $2 \varepsilon_{s+1}$ followed by the direct similarity `leftEdgeSimilarity`. -/
theorem kochPoint_leftEmbed_eq_similarity_flatten (ε : ℕ → ℝ) {s : ℕ} (hs : 1 ≤ s)
    (j : KochIndex s) :
    kochPoint ε (s + 1) (leftEmbed hs j) =
      leftEdgeSimilarity (flattenVertical (2 * ε (s + 1)) (kochPoint ε s (negIndex j))) := by
  rw [kochPoint_leftEmbed, kochPoint_negIndex]
  ext <;> simp [leftKochMap, leftEdgeSimilarity, flattenVertical] <;> ring

/-- The right copy of $K_s$ in $K_{s+1}$ equals the image of $K_s$ under positive vertical
flattening by $2 \varepsilon_{s+1}$ followed by the direct similarity `rightEdgeSimilarity`. -/
theorem kochPoint_rightEmbed_eq_similarity_flatten (ε : ℕ → ℝ) {s : ℕ} (hs : 1 ≤ s)
    (j : KochIndex s) :
    kochPoint ε (s + 1) (rightEmbed hs j) =
      rightEdgeSimilarity (flattenVertical (2 * ε (s + 1)) (kochPoint ε s (negIndex j))) := by
  rw [kochPoint_rightEmbed, kochPoint_negIndex]
  ext <;> simp [rightKochMap, rightEdgeSimilarity, flattenVertical] <;> ring

/-- Point-set recursion for $K_{s+1}$ ($s \ge 1$): `kochChainFinset ε (s + 1)` is the union of two
positively vertically flattened ($\delta = 2 \varepsilon_{s+1}$), scaled ($1 / \sqrt{2}$), rotated
($\pm 3\pi / 4$), and translated copies of `kochChainFinset ε s`. -/
theorem kochChainFinset_succ_eq_image_union (ε : ℕ → ℝ) {s : ℕ} (hs : 1 ≤ s) :
    kochChainFinset ε (s + 1) =
      (kochChainFinset ε s).image (leftEdgeSimilarity ∘ flattenVertical (2 * ε (s + 1))) ∪
      (kochChainFinset ε s).image (rightEdgeSimilarity ∘ flattenVertical (2 * ε (s + 1))) := by
  ext p
  simp only [kochChainFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.1 ≤ 0
    · let j : KochIndex s := ⟨i.1 + halfPow s, by linarith [i.2.1, halfPow_succ hs], by linarith⟩
      have hij : i = leftEmbed hs j := by ext; simp [j]
      exact Or.inl ⟨kochPoint ε s (negIndex j), ⟨negIndex j, rfl⟩,
        (hij ▸ kochPoint_leftEmbed_eq_similarity_flatten ε hs j).symm⟩
    · push Not at hi
      let j : KochIndex s := ⟨i.1 - halfPow s, by linarith, by linarith [i.2.2, halfPow_succ hs]⟩
      have hij : i = rightEmbed hs j := by ext; simp [j]
      exact Or.inr ⟨kochPoint ε s (negIndex j), ⟨negIndex j, rfl⟩,
        (hij ▸ kochPoint_rightEmbed_eq_similarity_flatten ε hs j).symm⟩
  · rintro (⟨_, ⟨j, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
    · refine ⟨leftEmbed hs (negIndex j), ?_⟩
      rw [kochPoint_leftEmbed_eq_similarity_flatten ε hs (negIndex j), negIndex_negIndex]
    · refine ⟨rightEmbed hs (negIndex j), ?_⟩
      rw [kochPoint_rightEmbed_eq_similarity_flatten ε hs (negIndex j), negIndex_negIndex]

end Papers.arxiv_2302_14125

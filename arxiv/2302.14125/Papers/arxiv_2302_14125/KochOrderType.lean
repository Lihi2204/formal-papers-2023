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

public import PaperLib.Geometry.Euclidean.OrderType.Defs
public import Papers.arxiv_2302_14125.KochChain

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unique Order Type, General Position, and Unavoidable Edges of the Koch Chain $K_s$

This module formalizes the orientation determinants, unique recursive order type, upper-shadow
property, general position, and unavoidable consecutive edges of the Koch chain $K_s$ from Bernd
Gärtner and Manuel Wettstein, *A Note on the Faces of the Dual Koch Arrangement*
(`arXiv:2302.14125v1`, Section "The Koch chain", Figures 1 and 2):

1. **Orientation determinant identities**:
   `orientationDet_three`, `orientationDet_leftKochMap`, `orientationDet_rightKochMap`,
   `orientationDet_left_left_right`, and `orientationDet_left_right_right`.
2. **Unique recursive order type and upper-shadow property**:
   `kochOrderType s i j k`, `sign_orientationDet_kochPoint` proving that every sufficiently flat
   schedule realizes the exact same order type, `cross_copy_orientationDet_pos` formalizing that no
   intermediate point $p_j$ ($i < j < k$) lies in the upper shadow of a cross-copy segment $p_i p_k$
   ($i < 0 < k$), and `isInGeneralPositionSet_kochChainFinset`.
3. **Unavoidable consecutive edges**:
   `kochOrderType_consecutive_mid`, `orientationDet_mul_pos_consecutive_mid`, and
   `disjoint_openSegment_consecutive` showing that every consecutive segment $p_i p_{i+1}$ is
   disjoint from all other open segments $p_a p_b$ ($a < b$, $(a, b) \ne (i, i + 1)$).

## Main declarations

- `Papers.arxiv_2302_14125.kochOrderType`
- `Papers.arxiv_2302_14125.sign_orientationDet_kochPoint`
- `Papers.arxiv_2302_14125.sign_orientationDet_kochPoint_eq_of_isSufficientlyFlat`
- `Papers.arxiv_2302_14125.cross_copy_orientationDet_pos`
- `Papers.arxiv_2302_14125.isInGeneralPositionSet_kochChainFinset`
- `Papers.arxiv_2302_14125.disjoint_openSegment_consecutive`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.14125v1`, Section "The Koch
chain", lines 66–68, , ).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_14125

open PaperLib.EuclideanSpace EuclideanSpace Finset

/-! ### 1. Orientation determinant scaling and cross-copy expansion -/

/-- Explicit $2 \times 2$ formula for `EuclideanSpace.orientationDet ![p₀, p₁, p₂]` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem orientationDet_three (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    orientationDet ![p₀, p₁, p₂] =
      (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) := by
  rw [orientationDet_eq_det_sub, Matrix.det_fin_two]
  rfl

/-- `leftKochMap ε` scales `EuclideanSpace.orientationDet` by $-\varepsilon$. -/
theorem orientationDet_leftKochMap (ε : ℝ) (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    orientationDet ![leftKochMap ε p₀, leftKochMap ε p₁, leftKochMap ε p₂] =
      -ε * orientationDet ![p₀, p₁, p₂] := by
  simp only [orientationDet_three, leftKochMap_zero, leftKochMap_one]
  ring

/-- `rightKochMap ε` scales `EuclideanSpace.orientationDet` by $-\varepsilon$. -/
theorem orientationDet_rightKochMap (ε : ℝ) (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    orientationDet ![rightKochMap ε p₀, rightKochMap ε p₁, rightKochMap ε p₂] =
      -ε * orientationDet ![p₀, p₁, p₂] := by
  simp only [orientationDet_three, rightKochMap_zero, rightKochMap_one]
  ring

/-- Cross-copy orientation determinant identity when two points lie in the left copy and one point
lies in the right copy. -/
theorem orientationDet_left_left_right (ε : ℝ) (u v w : EuclideanSpace ℝ (Fin 2)) :
    orientationDet ![leftKochMap ε u, leftKochMap ε v, rightKochMap ε w] =
      ((v 0 - u 0) * (w 0 + 1 + 2 * ε * u 1) +
        2 * ε * (v 1 - u 1) * (1 - u 0 + 2 * ε * w 1)) / 2 := by
  simp only [orientationDet_three, leftKochMap_zero, leftKochMap_one,
    rightKochMap_zero, rightKochMap_one]
  ring

/-- Cross-copy orientation determinant identity when one point lies in the left copy and two points
lie in the right copy. -/
theorem orientationDet_left_right_right (ε : ℝ) (u v w : EuclideanSpace ℝ (Fin 2)) :
    orientationDet ![leftKochMap ε u, rightKochMap ε v, rightKochMap ε w] =
      ((1 - u 0 + 2 * ε * v 1) * (w 0 - v 0) -
        2 * ε * (w 1 - v 1) * (v 0 + 1 + 2 * ε * u 1)) / 2 := by
  simp only [orientationDet_three, leftKochMap_zero, leftKochMap_one,
    rightKochMap_zero, rightKochMap_one]
  ring

/-! ### 2. Recursive combinatorial order type and upper-shadow theorem -/

/-- Recursive combinatorial order type $\chi_s(i, j, k) \in \{-1, +1\}$ of any triple
$-2^{s-1} \le i < j < k \le 2^{s-1}$ in the Koch chain $K_s$:
- $+1$ at base level $s = 1$,
- negated on triples contained entirely in the left copy ($k \le 0$) or entirely in the right copy
  ($0 \le i$),
- $+1$ on every cross-copy triple ($i < 0 < k$). -/
def kochOrderType : ℕ → ℤ → ℤ → ℤ → SignType
  | 0, _, _, _ => 1
  | 1, _, _, _ => 1
  | s + 2, i, j, k =>
    if k ≤ 0 then
      -kochOrderType (s + 1) (i + halfPow (s + 1)) (j + halfPow (s + 1)) (k + halfPow (s + 1))
    else if 0 ≤ i then
      -kochOrderType (s + 1) (i - halfPow (s + 1)) (j - halfPow (s + 1)) (k - halfPow (s + 1))
    else 1

lemma kochOrderType_succ_of_le_zero {s : ℕ} (hs : 1 ≤ s) {i j k : ℤ} (hk : k ≤ 0) :
    kochOrderType (s + 1) i j k =
      -kochOrderType s (i + halfPow s) (j + halfPow s) (k + halfPow s) := by
  rcases s with _ | s
  · omega
  · simp [kochOrderType, hk]

lemma kochOrderType_succ_of_nonneg {s : ℕ} (hs : 1 ≤ s) {i j k : ℤ} (hk : 0 < k) (hi : 0 ≤ i) :
    kochOrderType (s + 1) i j k =
      -kochOrderType s (i - halfPow s) (j - halfPow s) (k - halfPow s) := by
  rcases s with _ | s
  · omega
  · have hnot : ¬ k ≤ 0 := not_le.mpr hk
    simp [kochOrderType, hnot, hi]

lemma kochOrderType_succ_of_cross {s : ℕ} (hs : 1 ≤ s) {i j k : ℤ} (hi : i < 0) (hk : 0 < k) :
    kochOrderType (s + 1) i j k = 1 := by
  rcases s with _ | s
  · omega
  · have hnot_k : ¬ k ≤ 0 := not_le.mpr hk
    have hnot_i : ¬ 0 ≤ i := not_le.mpr hi
    simp [kochOrderType, hnot_k, hnot_i]

/-- `kochOrderType s i j k` is always either $1$ or $-1$. -/
theorem kochOrderType_eq_one_or_neg_one :
    ∀ (s : ℕ) (i j k : ℤ), kochOrderType s i j k = 1 ∨ kochOrderType s i j k = -1
  | 0, _, _, _ => Or.inl rfl
  | 1, _, _, _ => Or.inl rfl
  | s + 2, i, j, k => by
    unfold kochOrderType
    split_ifs
    · rcases kochOrderType_eq_one_or_neg_one (s + 1) (i + halfPow (s + 1))
        (j + halfPow (s + 1)) (k + halfPow (s + 1)) with h | h <;> rw [h]
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rcases kochOrderType_eq_one_or_neg_one (s + 1) (i - halfPow (s + 1))
        (j - halfPow (s + 1)) (k - halfPow (s + 1)) with h | h <;> rw [h]
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact Or.inl rfl

/-- `kochOrderType s i j k` is never $0$. -/
theorem kochOrderType_ne_zero (s : ℕ) (i j k : ℤ) : kochOrderType s i j k ≠ 0 := by
  rcases kochOrderType_eq_one_or_neg_one s i j k with h | h <;> rw [h] <;> decide

private lemma sign_neg_mul_of_pos {ε x : ℝ} (hε : 0 < ε) :
    SignType.sign (-ε * x) = -SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sign_pos (by nlinarith), sign_neg hx]; rfl
  · simp
  · rw [sign_neg (by nlinarith), sign_pos hx]

private lemma cross_det_left_pos {u₀ u₁ v₀ v₁ w₀ w₁ ε δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε_pos : 0 < ε) (hε : ε ≤ (1 / 32 : ℝ) * δ ^ 2)
    (hu₀ : -1 ≤ u₀ ∧ u₀ ≤ 1) (hu₁ : -1 ≤ u₁ ∧ u₁ ≤ 0)
    (hv₁ : -1 ≤ v₁ ∧ v₁ ≤ 0) (hw₁ : -1 ≤ w₁ ∧ w₁ ≤ 0)
    (hu : δ ≤ 1 - u₀) (hvu : δ ≤ v₀ - u₀) (hw : δ ≤ w₀ - (-1)) :
    0 < ((v₀ - u₀) * (w₀ + 1 + 2 * ε * u₁) +
      2 * ε * (v₁ - u₁) * (1 - u₀ + 2 * ε * w₁)) / 2 := by
  have hε_δ : ε ≤ (1 / 32 : ℝ) * δ := by nlinarith
  have h1 : (7 / 8 : ℝ) * δ ≤ w₀ + 1 + 2 * ε * u₁ := by nlinarith
  have h2 : δ * ((7 / 8 : ℝ) * δ) ≤ (v₀ - u₀) * (w₀ + 1 + 2 * ε * u₁) :=
    mul_le_mul hvu h1 (by positivity) (by linarith)
  have h3 : -1 ≤ v₁ - u₁ := by linarith
  have h4 : 0 ≤ 1 - u₀ + 2 * ε * w₁ := by nlinarith
  have h5 : 1 - u₀ + 2 * ε * w₁ ≤ 2 := by nlinarith
  have hprod : -2 ≤ (v₁ - u₁) * (1 - u₀ + 2 * ε * w₁) := by nlinarith
  have h6 : -(4 * ε) ≤ 2 * ε * ((v₁ - u₁) * (1 - u₀ + 2 * ε * w₁)) := by nlinarith
  nlinarith

private lemma cross_det_right_pos {u₀ u₁ v₀ v₁ w₀ w₁ ε δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε_pos : 0 < ε) (hε : ε ≤ (1 / 32 : ℝ) * δ ^ 2)
    (hu₁ : -1 ≤ u₁ ∧ u₁ ≤ 0) (hv₀ : -1 ≤ v₀ ∧ v₀ ≤ 1)
    (hv₁ : -1 ≤ v₁ ∧ v₁ ≤ 0) (hw₁ : -1 ≤ w₁ ∧ w₁ ≤ 0)
    (hu : δ ≤ 1 - u₀) (hv : δ ≤ v₀ - (-1)) (hwv : δ ≤ w₀ - v₀) :
    0 < ((1 - u₀ + 2 * ε * v₁) * (w₀ - v₀) -
      2 * ε * (w₁ - v₁) * (v₀ + 1 + 2 * ε * u₁)) / 2 := by
  have hε_δ : ε ≤ (1 / 32 : ℝ) * δ := by nlinarith
  have h1 : (7 / 8 : ℝ) * δ ≤ 1 - u₀ + 2 * ε * v₁ := by nlinarith
  have h2 : ((7 / 8 : ℝ) * δ) * δ ≤ (1 - u₀ + 2 * ε * v₁) * (w₀ - v₀) :=
    mul_le_mul h1 hwv (by positivity) (by nlinarith)
  have h3 : w₁ - v₁ ≤ 1 := by linarith
  have h4 : 0 ≤ v₀ + 1 + 2 * ε * u₁ := by nlinarith
  have h5 : v₀ + 1 + 2 * ε * u₁ ≤ 2 := by nlinarith
  have hprod : (w₁ - v₁) * (v₀ + 1 + 2 * ε * u₁) ≤ 2 := by nlinarith
  have h6 : 2 * ε * ((w₁ - v₁) * (v₀ + 1 + 2 * ε * u₁)) ≤ 4 * ε := by nlinarith
  nlinarith

/-- **Unique Order Type Theorem for the Koch Chain $K_s$**: for any schedule $\varepsilon$
satisfying `IsSufficientlyFlat ε s` ($s \ge 1$) and any triple $i < j < k$ in `KochIndex s`, the
sign of `EuclideanSpace.orientationDet ![kochPoint ε s i, kochPoint ε s j, kochPoint ε s k]` equals
`kochOrderType s i.1 j.1 k.1`. -/
theorem sign_orientationDet_kochPoint {ε : ℕ → ℝ} :
    ∀ {s : ℕ}, 1 ≤ s → IsSufficientlyFlat ε s →
      ∀ {i j k : KochIndex s}, i < j → j < k →
        SignType.sign (orientationDet ![kochPoint ε s i, kochPoint ε s j, kochPoint ε s k]) =
          kochOrderType s i.1 j.1 k.1
  | 0, hs, _, _, _, _, _, _ => by omega
  | 1, _, _, i, j, k, hij, hjk => by
    have hi : i = leftEndpoint 1 := Subtype.ext (by
      have := i.2; have := j.2; have := k.2; change i.1 < j.1 at hij; change j.1 < k.1 at hjk
      simp only [coe_leftEndpoint, halfPow_one] at *; omega)
    have hj : j = midPoint 1 := Subtype.ext (by
      have := i.2; have := j.2; have := k.2; change i.1 < j.1 at hij; change j.1 < k.1 at hjk
      simp only [coe_midPoint, halfPow_one] at *; omega)
    have hk : k = rightEndpoint 1 := Subtype.ext (by
      have := i.2; have := j.2; have := k.2; change i.1 < j.1 at hij; change j.1 < k.1 at hjk
      simp only [coe_rightEndpoint, halfPow_one] at *; omega)
    rw [hi, hj, hk, kochPoint_leftEndpoint, kochPoint_midPoint, kochPoint_rightEndpoint,
      orientationDet_three]
    norm_num [kochOrderType]
  | s + 2, _, hflat, i, j, k, hij, hjk => by
    have hs : 1 ≤ s + 1 := Nat.succ_pos s
    have hflat' : IsSufficientlyFlat ε (s + 1) := hflat.mono (Nat.le_succ (s + 1))
    have ⟨hε_pos, hε_sq, _, _⟩ := hflat.step
    have hij' : i.1 < j.1 := hij
    have hjk' : j.1 < k.1 := hjk
    by_cases hk0 : k.1 ≤ 0
    · rw [kochOrderType_succ_of_le_zero hs hk0]
      let i' : KochIndex (s + 1) :=
        ⟨i.1 + halfPow (s + 1), by linarith [i.2.1, halfPow_succ hs], by linarith⟩
      let j' : KochIndex (s + 1) :=
        ⟨j.1 + halfPow (s + 1), by linarith [j.2.1, halfPow_succ hs], by linarith⟩
      let k' : KochIndex (s + 1) :=
        ⟨k.1 + halfPow (s + 1), by linarith [k.2.1, halfPow_succ hs], by linarith⟩
      have hi_eq : i = leftEmbed hs i' := by ext; simp [i']
      have hj_eq : j = leftEmbed hs j' := by ext; simp [j']
      have hk_eq : k = leftEmbed hs k' := by ext; simp [k']
      rw [hi_eq, hj_eq, hk_eq, kochPoint_leftEmbed, kochPoint_leftEmbed, kochPoint_leftEmbed,
        orientationDet_leftKochMap, sign_neg_mul_of_pos hε_pos,
        sign_orientationDet_kochPoint hs hflat' (show i'.1 < j'.1 by dsimp [i', j']; omega)
          (show j'.1 < k'.1 by dsimp [j', k']; omega)]
      simp [i', j', k']
    · push Not at hk0
      by_cases hi0 : 0 ≤ i.1
      · rw [kochOrderType_succ_of_nonneg hs hk0 hi0]
        let i' : KochIndex (s + 1) :=
          ⟨i.1 - halfPow (s + 1), by linarith, by linarith [i.2.2, halfPow_succ hs]⟩
        let j' : KochIndex (s + 1) :=
          ⟨j.1 - halfPow (s + 1), by linarith, by linarith [j.2.2, halfPow_succ hs]⟩
        let k' : KochIndex (s + 1) :=
          ⟨k.1 - halfPow (s + 1), by linarith, by linarith [k.2.2, halfPow_succ hs]⟩
        have hi_eq : i = rightEmbed hs i' := by ext; simp [i']
        have hj_eq : j = rightEmbed hs j' := by ext; simp [j']
        have hk_eq : k = rightEmbed hs k' := by ext; simp [k']
        rw [hi_eq, hj_eq, hk_eq, kochPoint_rightEmbed, kochPoint_rightEmbed, kochPoint_rightEmbed,
          orientationDet_rightKochMap, sign_neg_mul_of_pos hε_pos,
          sign_orientationDet_kochPoint hs hflat' (show i'.1 < j'.1 by dsimp [i', j']; omega)
            (show j'.1 < k'.1 by dsimp [j', k']; omega)]
        simp [i', j', k']
      · push Not at hi0
        rw [kochOrderType_succ_of_cross hs hi0 hk0]
        let i' : KochIndex (s + 1) :=
          ⟨i.1 + halfPow (s + 1), by linarith [i.2.1, halfPow_succ hs], by linarith⟩
        let k' : KochIndex (s + 1) :=
          ⟨k.1 - halfPow (s + 1), by linarith, by linarith [k.2.2, halfPow_succ hs]⟩
        have hi_eq : i = leftEmbed hs i' := by ext; simp [i']
        have hk_eq : k = rightEmbed hs k' := by ext; simp [k']
        have hi'_lt : i' < rightEndpoint (s + 1) :=
          show i'.1 < halfPow (s + 1) by dsimp [i']; omega
        have hk'_gt : leftEndpoint (s + 1) < k' :=
          show -halfPow (s + 1) < k'.1 by dsimp [k']; omega
        have hgap_i' : (1 / 4 : ℝ) ^ s ≤
            kochPoint ε (s + 1) (rightEndpoint (s + 1)) 0 - kochPoint ε (s + 1) i' 0 :=
          x_gap_kochPoint hs hflat' hi'_lt
        have hgap_k' : (1 / 4 : ℝ) ^ s ≤
            kochPoint ε (s + 1) k' 0 - kochPoint ε (s + 1) (leftEndpoint (s + 1)) 0 :=
          x_gap_kochPoint hs hflat' hk'_gt
        rw [kochPoint_rightEndpoint, mkPoint2_zero] at hgap_i'
        rw [kochPoint_leftEndpoint, mkPoint2_zero] at hgap_k'
        have htri_i' := (inInitialTriangle_kochPoint hflat' i').bounds
        have htri_k' := (inInitialTriangle_kochPoint hflat' k').bounds
        have hpos_pow : (0 : ℝ) < (1 / 4 : ℝ) ^ s := by positivity
        have hle1 : (1 / 4 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        by_cases hj0 : j.1 ≤ 0
        · let j' : KochIndex (s + 1) :=
            ⟨j.1 + halfPow (s + 1), by linarith [j.2.1, halfPow_succ hs], by linarith⟩
          have hj_eq : j = leftEmbed hs j' := by ext; simp [j']
          have hij'_lt : i' < j' := show i'.1 < j'.1 by dsimp [i', j']; omega
          have hgap_ij' : (1 / 4 : ℝ) ^ s ≤
              kochPoint ε (s + 1) j' 0 - kochPoint ε (s + 1) i' 0 :=
            x_gap_kochPoint hs hflat' hij'_lt
          have htri_j' := (inInitialTriangle_kochPoint hflat' j').bounds
          rw [hi_eq, hj_eq, hk_eq, kochPoint_leftEmbed, kochPoint_leftEmbed, kochPoint_rightEmbed,
            orientationDet_left_left_right, sign_eq_one_iff]
          exact cross_det_left_pos hpos_pow hle1 hε_pos hε_sq
            ⟨htri_i'.1, htri_i'.2.1⟩ htri_i'.2.2 htri_j'.2.2 htri_k'.2.2 hgap_i' hgap_ij' hgap_k'
        · push Not at hj0
          let j' : KochIndex (s + 1) :=
            ⟨j.1 - halfPow (s + 1), by linarith, by linarith [j.2.2, halfPow_succ hs]⟩
          have hj_eq : j = rightEmbed hs j' := by ext; simp [j']
          have hj'_gt : leftEndpoint (s + 1) < j' :=
            show -halfPow (s + 1) < j'.1 by dsimp [j']; omega
          have hgap_j' : (1 / 4 : ℝ) ^ s ≤
              kochPoint ε (s + 1) j' 0 - kochPoint ε (s + 1) (leftEndpoint (s + 1)) 0 :=
            x_gap_kochPoint hs hflat' hj'_gt
          rw [kochPoint_leftEndpoint, mkPoint2_zero] at hgap_j'
          have hjk'_lt : j' < k' := show j'.1 < k'.1 by dsimp [j', k']; omega
          have hgap_jk' : (1 / 4 : ℝ) ^ s ≤
              kochPoint ε (s + 1) k' 0 - kochPoint ε (s + 1) j' 0 :=
            x_gap_kochPoint hs hflat' hjk'_lt
          have htri_j' := (inInitialTriangle_kochPoint hflat' j').bounds
          rw [hi_eq, hj_eq, hk_eq, kochPoint_leftEmbed, kochPoint_rightEmbed, kochPoint_rightEmbed,
            orientationDet_left_right_right, sign_eq_one_iff]
          exact cross_det_right_pos hpos_pow hle1 hε_pos hε_sq
            htri_i'.2.2 ⟨htri_j'.1, htri_j'.2.1⟩ htri_j'.2.2 htri_k'.2.2 hgap_i' hgap_j' hgap_jk'

/-- **Upper-Shadow Property of Cross-Copy Segments**: for any point $p_i$ in the left copy ($i < 0$)
and any point $p_k$ in the right copy ($k > 0$), no third point $p_j$ ($i < j < k$) lies in the
upper shadow of the segment $p_i p_k$; every intermediate point $p_j$ lies strictly below the line
connecting $p_i$ and $p_k$ (`0 < orientationDet ![p_i, p_j, p_k]`). -/
theorem cross_copy_orientationDet_pos {ε : ℕ → ℝ} {s : ℕ} (hs : 2 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {i j k : KochIndex s} (hi : i.1 < 0) (hk : 0 < k.1)
    (hij : i < j) (hjk : j < k) :
    0 < orientationDet ![kochPoint ε s i, kochPoint ε s j, kochPoint ε s k] := by
  have hsign := sign_orientationDet_kochPoint (by omega) hflat hij hjk
  rcases s with _ | s
  · omega
  · rw [kochOrderType_succ_of_cross (by omega) hi hk, sign_eq_one_iff] at hsign
    exact hsign

private lemma sign_int_cast_units (u : ℤˣ) (x : ℝ) :
    SignType.sign (((u : ℤ) : ℝ) * x) =
      if u = 1 then SignType.sign x else -SignType.sign x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [show ((((-1 : ℤˣ) : ℤ) : ℝ) * x) = -(1 : ℝ) * x by push_cast; ring,
      sign_neg_mul_of_pos zero_lt_one]
    simp

/-- **Goodman–Pollack Order-Type Uniqueness**: any two schedules $\varepsilon_1, \varepsilon_2$
satisfying `IsSufficientlyFlat` up to level $s \ge 1$ induce the exact same orientation sign on
every triple $(i, j, k)$ of indices in `KochIndex s`. -/
theorem sign_orientationDet_kochPoint_eq_of_isSufficientlyFlat {ε₁ ε₂ : ℕ → ℝ} {s : ℕ}
    (hs : 1 ≤ s) (hflat₁ : IsSufficientlyFlat ε₁ s) (hflat₂ : IsSufficientlyFlat ε₂ s)
    (i j k : KochIndex s) :
    SignType.sign (orientationDet ![kochPoint ε₁ s i, kochPoint ε₁ s j, kochPoint ε₁ s k]) =
      SignType.sign (orientationDet ![kochPoint ε₂ s i, kochPoint ε₂ s j, kochPoint ε₂ s k]) := by
  classical
  let f : Fin 3 → KochIndex s := ![i, j, k]
  by_cases hinj : Function.Injective f
  · let emb : Fin 3 ↪ KochIndex s := ⟨f, hinj⟩
    let s_img : Finset (KochIndex s) := Finset.univ.map emb
    have hcard : s_img.card = 3 := by simp [s_img]
    let g : Fin 3 ↪o KochIndex s := s_img.orderEmbOfFin hcard
    have hg_surj : ∀ a : Fin 3, ∃ b : Fin 3, g b = f a := fun a ↦ by
      have h : f a ∈ Set.range g := by
        rw [s_img.range_orderEmbOfFin hcard]
        exact Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩
      exact h
    choose σ_fun hσ_fun using hg_surj
    have hσ_inj : Function.Injective σ_fun := fun a₁ a₂ h ↦
      hinj (by rw [← hσ_fun a₁, ← hσ_fun a₂, h])
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective σ_fun
      ((Fintype.bijective_iff_injective_and_card σ_fun).mpr ⟨hσ_inj, rfl⟩)
    have hcomp (ε : ℕ → ℝ) :
        ![kochPoint ε s i, kochPoint ε s j, kochPoint ε s k] =
          (![kochPoint ε s (g 0), kochPoint ε s (g 1), kochPoint ε s (g 2)]) ∘ σ := by
      funext a
      have ha : g (σ a) = f a := hσ_fun a
      have hg_app (b : Fin 3) :
          ![kochPoint ε s (g 0), kochPoint ε s (g 1), kochPoint ε s (g 2)] b =
            kochPoint ε s (g b) := by fin_cases b <;> rfl
      have hf_app : ![kochPoint ε s i, kochPoint ε s j, kochPoint ε s k] a =
          kochPoint ε s (f a) := by fin_cases a <;> rfl
      rw [Function.comp_apply, hg_app, ha, hf_app]
    have h01 : g 0 < g 1 := g.strictMono (by decide)
    have h12 : g 1 < g 2 := g.strictMono (by decide)
    rw [hcomp ε₁, hcomp ε₂, orientationDet_comp_perm, orientationDet_comp_perm,
      sign_int_cast_units, sign_int_cast_units,
      sign_orientationDet_kochPoint hs hflat₁ h01 h12,
      sign_orientationDet_kochPoint hs hflat₂ h01 h12]
  · unfold Function.Injective at hinj; push Not at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    have hzero (ε : ℕ → ℝ) :
        orientationDet ![kochPoint ε s i, kochPoint ε s j, kochPoint ε s k] = 0 := by
      refine orientationDet_eq_zero_of_eq (i := a) (j := b) hne ?_
      have hf_app (c : Fin 3) :
          ![kochPoint ε s i, kochPoint ε s j, kochPoint ε s k] c = kochPoint ε s (f c) := by
        fin_cases c <;> rfl
      rw [hf_app, hf_app, hab]
    rw [hzero ε₁, hzero ε₂]

/-! ### 3. General position and unavoidable consecutive edges -/

/-- Every triple of distinct points of the Koch chain $K_s$ has nonzero orientation determinant. -/
theorem orientationDet_kochPoint_ne_zero {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) (f : Fin 3 ↪ KochIndex s) :
    orientationDet (kochPoint ε s ∘ f) ≠ 0 := by
  classical
  let s_img : Finset (KochIndex s) := Finset.univ.map f
  have hcard : s_img.card = 3 := by simp [s_img]
  let g : Fin 3 ↪o KochIndex s := s_img.orderEmbOfFin hcard
  have hmem : ∀ a : Fin 3, f a ∈ s_img := fun a ↦ Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩
  have hg_surj : ∀ a : Fin 3, ∃ b : Fin 3, g b = f a := fun a ↦ by
    have h : f a ∈ Set.range g := by
      rw [s_img.range_orderEmbOfFin hcard]
      exact hmem a
    exact h
  choose σ_fun hσ_fun using hg_surj
  have hσ_inj : Function.Injective σ_fun := fun a₁ a₂ h ↦
    f.injective (by rw [← hσ_fun a₁, ← hσ_fun a₂, h])
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective σ_fun
    ((Fintype.bijective_iff_injective_and_card σ_fun).mpr ⟨hσ_inj, rfl⟩)
  have hcomp : kochPoint ε s ∘ f = (kochPoint ε s ∘ g) ∘ σ := by
    funext a; simp [Function.comp_apply, σ, hσ_fun]
  rw [hcomp, orientationDet_comp_perm]
  refine mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) ?_
  have hg_eq : kochPoint ε s ∘ g =
      ![kochPoint ε s (g 0), kochPoint ε s (g 1), kochPoint ε s (g 2)] := by
    funext a; fin_cases a <;> rfl
  rw [hg_eq]
  have h01 : g 0 < g 1 := g.strictMono (by decide)
  have h12 : g 1 < g 2 := g.strictMono (by decide)
  have hsign := sign_orientationDet_kochPoint hs hflat h01 h12
  intro hzero
  rw [hzero, sign_zero] at hsign
  exact kochOrderType_ne_zero s (g 0).1 (g 1).1 (g 2).1 hsign.symm

/-- The Koch chain $K_s$ is in general position in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isInGeneralPositionSet_kochChainFinset {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) :
    IsInGeneralPositionSet (kochChainFinset ε s) := by
  have hinj : Function.Injective (kochPoint ε s) := fun i j h ↦
    (strictMono_kochPoint_x hs hflat).injective
      (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h)
  have hcard : (kochChainFinset ε s).card = Fintype.card (KochIndex s) :=
    Finset.card_image_of_injective _ hinj
  have hle : 2 + 1 ≤ (kochChainFinset ε s).card := by
    rw [hcard, card_kochIndex hs]
    have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
    omega
  let e : Fin (kochChainFinset ε s).card ≃ kochChainFinset ε s :=
    (kochChainFinset ε s).equivFin.symm
  rw [isInGeneralPositionSet_iff_inGeneralPosition _ e,
    inGeneralPosition_iff_orientationDet_ne_zero hle]
  intro f
  let toIdx : kochChainFinset ε s → KochIndex s := fun p ↦
    (Finset.mem_image.mp p.2).choose
  have htoIdx_spec : ∀ p : kochChainFinset ε s, kochPoint ε s (toIdx p) = p.1 :=
    fun p ↦ (Finset.mem_image.mp p.2).choose_spec.2
  have htoIdx_inj : Function.Injective toIdx := fun p₁ p₂ h ↦
    Subtype.ext (by rw [← htoIdx_spec p₁, ← htoIdx_spec p₂, h])
  let f' : Fin 3 ↪ KochIndex s :=
    ⟨fun a ↦ toIdx (e (f a)), htoIdx_inj.comp (e.injective.comp f.injective)⟩
  have heq : (fun i ↦ (e i : EuclideanSpace ℝ (Fin 2))) ∘ f = kochPoint ε s ∘ f' := by
    funext a; simp [f', htoIdx_spec]
  rw [heq]
  exact orientationDet_kochPoint_ne_zero hs hflat f'

/-- For any chord $a < b$ and any consecutive intermediate pair $a < i < i + 1 < b$, both $i$ and
$i + 1$ lie on the same side of the chord $p_a p_b$:
`kochOrderType s a i b = kochOrderType s a (i + 1) b`. -/
theorem kochOrderType_consecutive_mid :
    ∀ (s : ℕ) {a i b : ℤ}, a < i → i + 1 < b →
      kochOrderType s a i b = kochOrderType s a (i + 1) b
  | 0, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _ => rfl
  | s + 2, a, i, b, hai, hib => by
    have hs : 1 ≤ s + 1 := Nat.succ_pos s
    by_cases hb0 : b ≤ 0
    · rw [kochOrderType_succ_of_le_zero hs hb0, kochOrderType_succ_of_le_zero hs hb0]
      have hadd : i + 1 + halfPow (s + 1) = (i + halfPow (s + 1)) + 1 := by ring
      rw [hadd, kochOrderType_consecutive_mid (s + 1) (by omega) (by omega)]
    · push Not at hb0
      by_cases ha0 : 0 ≤ a
      · rw [kochOrderType_succ_of_nonneg hs hb0 ha0, kochOrderType_succ_of_nonneg hs hb0 ha0]
        have hsub : i + 1 - halfPow (s + 1) = (i - halfPow (s + 1)) + 1 := by ring
        rw [hsub, kochOrderType_consecutive_mid (s + 1) (by omega) (by omega)]
      · push Not at ha0
        rw [kochOrderType_succ_of_cross hs ha0 hb0, kochOrderType_succ_of_cross hs ha0 hb0]

/-- For any chord $p_a p_b$ ($a < b$) and any consecutive pair $(i, i + 1)$ with $a < i$ and
$i + 1 < b$, the points $p_i$ and $p_{i+1}$ lie strictly on the same side of the line $p_a p_b$. -/
theorem orientationDet_mul_pos_consecutive_mid {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {a i i_succ b : KochIndex s}
    (hsucc : i_succ.1 = i.1 + 1) (hai : a < i) (hib : i_succ < b) :
    0 < orientationDet ![kochPoint ε s a, kochPoint ε s i, kochPoint ε s b] *
      orientationDet ![kochPoint ε s a, kochPoint ε s i_succ, kochPoint ε s b] := by
  have hii : i < i_succ := show i.1 < i_succ.1 by omega
  have h1 := sign_orientationDet_kochPoint hs hflat hai (hii.trans hib)
  have h2 := sign_orientationDet_kochPoint hs hflat (hai.trans hii) hib
  have hko := kochOrderType_consecutive_mid s (a := a.1) (i := i.1) (b := b.1) hai
    (by change i_succ.1 < b.1 at hib; omega)
  rw [← hsucc] at hko
  have hsign_mul :
      SignType.sign (orientationDet ![kochPoint ε s a, kochPoint ε s i, kochPoint ε s b] *
        orientationDet ![kochPoint ε s a, kochPoint ε s i_succ, kochPoint ε s b]) = 1 := by
    rw [sign_mul, h1, h2, ← hko]
    rcases kochOrderType_eq_one_or_neg_one s a.1 i.1 b.1 with h | h <;> rw [h] <;> rfl
  rwa [sign_eq_one_iff] at hsign_mul

private lemma convex_combo_strict_between {x y u v : ℝ} (hxy : x < y) (hu : 0 < u) (hv : 0 < v)
    (huv : u + v = 1) : x < u * x + v * y ∧ u * x + v * y < y := by
  constructor
  · calc x = (u + v) * x := by rw [huv, one_mul]
      _ < u * x + v * y := by nlinarith
  · calc u * x + v * y < (u + v) * y := by nlinarith
      _ = y := by rw [huv, one_mul]

/-- **Unavoidable Consecutive Edges of the Koch Chain**: for every consecutive pair $(p_i, p_{i+1})$
on the Koch chain $K_s$ ($s \ge 1$) and every distinct chord $p_a p_b$ ($a < b$ and
$(a, b) \ne (i, i + 1)$), the open segments `openSegment ℝ (kochPoint ε s i) (kochPoint ε s i_succ)`
and `openSegment ℝ (kochPoint ε s a) (kochPoint ε s b)` are disjoint. -/
theorem disjoint_openSegment_consecutive {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {i i_succ a b : KochIndex s}
    (hsucc : i_succ.1 = i.1 + 1) (hab : a < b) (hne : ¬ (a = i ∧ b = i_succ)) :
    Disjoint (openSegment ℝ (kochPoint ε s i) (kochPoint ε s i_succ))
      (openSegment ℝ (kochPoint ε s a) (kochPoint ε s b)) := by
  rw [Set.disjoint_left]
  intro q hq₁ hq₂
  have hii : i < i_succ := show i.1 < i_succ.1 by omega
  have hmono := strictMono_kochPoint_x hs hflat
  rcases hq₁ with ⟨u₁, v₁, hu₁, hv₁, huv₁, rfl⟩
  rcases hq₂ with ⟨u₂, v₂, hu₂, hv₂, huv₂, hq_eq⟩
  have hcomb_coord : ∀ (c₁ c₂ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (idx : Fin 2),
      (c₁ • p₁ + c₂ • p₂) idx = c₁ * p₁ idx + c₂ * p₂ idx := fun _ _ _ _ _ ↦ rfl
  have ⟨hqx_gt₁, hqx_lt₁⟩ := convex_combo_strict_between (hmono hii) hu₁ hv₁ huv₁
  have ⟨hqx_gt₂, hqx_lt₂⟩ := convex_combo_strict_between (hmono hab) hu₂ hv₂ huv₂
  rw [← hcomb_coord] at hqx_gt₁ hqx_lt₁ hqx_gt₂ hqx_lt₂
  have hqx_eq : (u₂ • kochPoint ε s a + v₂ • kochPoint ε s b) 0 =
      (u₁ • kochPoint ε s i + v₁ • kochPoint ε s i_succ) 0 :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hq_eq
  have ha_lt_isucc : a < i_succ := by
    by_contra! hle
    have := hmono.monotone hle
    linarith
  have hi_lt_b : i < b := by
    by_contra! hle
    have := hmono.monotone hle
    linarith
  have ha_le_i : a ≤ i := show a.1 ≤ i.1 by
    change a.1 < i_succ.1 at ha_lt_isucc; omega
  have hisucc_le_b : i_succ ≤ b := show i_succ.1 ≤ b.1 by
    change i.1 < b.1 at hi_lt_b; omega
  have hdet_linear : ∀ p : EuclideanSpace ℝ (Fin 2),
      orientationDet ![kochPoint ε s a, p, kochPoint ε s b] =
        (p 0 - kochPoint ε s a 0) * (kochPoint ε s b 1 - kochPoint ε s a 1) -
          (p 1 - kochPoint ε s a 1) * (kochPoint ε s b 0 - kochPoint ε s a 0) :=
    fun p ↦ orientationDet_three _ _ _
  have hdet_comb : ∀ (c₁ c₂ : ℝ) (hsum : c₁ + c₂ = 1) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)),
      orientationDet ![kochPoint ε s a, c₁ • p₁ + c₂ • p₂, kochPoint ε s b] =
        c₁ * orientationDet ![kochPoint ε s a, p₁, kochPoint ε s b] +
          c₂ * orientationDet ![kochPoint ε s a, p₂, kochPoint ε s b] := by
    intro c₁ c₂ hsum p₁ p₂
    have hc₁ : c₁ = 1 - c₂ := by linarith
    rw [hdet_linear, hdet_linear, hdet_linear, hcomb_coord, hcomb_coord, hc₁]
    ring
  have hdet_q_zero :
      orientationDet ![kochPoint ε s a, u₂ • kochPoint ε s a + v₂ • kochPoint ε s b,
        kochPoint ε s b] = 0 := by
    rw [hdet_comb u₂ v₂ huv₂,
      orientationDet_eq_zero_of_eq (i := 0) (j := 1) (by decide) rfl,
      orientationDet_eq_zero_of_eq (i := 1) (j := 2) (by decide) rfl]
    ring
  rw [hq_eq, hdet_comb u₁ v₁ huv₁] at hdet_q_zero
  rcases eq_or_lt_of_le ha_le_i with rfl | hai
  · rcases eq_or_lt_of_le hisucc_le_b with rfl | hib
    · exact hne ⟨rfl, rfl⟩
    · have hzero1 :
          orientationDet ![kochPoint ε s a, kochPoint ε s a, kochPoint ε s b] = 0 :=
        orientationDet_eq_zero_of_eq (i := 0) (j := 1) (by decide) rfl
      rw [hzero1, mul_zero, zero_add] at hdet_q_zero
      have hsign := sign_orientationDet_kochPoint hs hflat hii hib
      have hne0 : orientationDet ![kochPoint ε s a, kochPoint ε s i_succ, kochPoint ε s b] ≠ 0 := by
        intro h0; rw [h0, sign_zero] at hsign
        exact kochOrderType_ne_zero s a.1 i_succ.1 b.1 hsign.symm
      exact hne0 ((mul_eq_zero.mp hdet_q_zero).resolve_left hv₁.ne')
  · rcases eq_or_lt_of_le hisucc_le_b with rfl | hib
    · have hzero2 :
          orientationDet ![kochPoint ε s a, kochPoint ε s i_succ, kochPoint ε s i_succ] = 0 :=
        orientationDet_eq_zero_of_eq (i := 1) (j := 2) (by decide) rfl
      rw [hzero2, mul_zero, add_zero] at hdet_q_zero
      have hsign := sign_orientationDet_kochPoint hs hflat hai hii
      have hne0 : orientationDet ![kochPoint ε s a, kochPoint ε s i, kochPoint ε s i_succ] ≠ 0 := by
        intro h0; rw [h0, sign_zero] at hsign
        exact kochOrderType_ne_zero s a.1 i.1 i_succ.1 hsign.symm
      exact hne0 ((mul_eq_zero.mp hdet_q_zero).resolve_left hu₁.ne')
    · have hmul_pos := orientationDet_mul_pos_consecutive_mid hs hflat hsucc hai hib
      have huv_pos : 0 < u₁ * v₁ := mul_pos hu₁ hv₁
      have hpos :
          0 < (u₁ * v₁) *
            (orientationDet ![kochPoint ε s a, kochPoint ε s i, kochPoint ε s b] *
              orientationDet ![kochPoint ε s a, kochPoint ε s i_succ, kochPoint ε s b]) :=
        mul_pos huv_pos hmul_pos
      have hsq :
          0 ≤ (u₁ * orientationDet ![kochPoint ε s a, kochPoint ε s i, kochPoint ε s b]) ^ 2 :=
        sq_nonneg _
      have heq_prod :
          (u₁ * v₁) *
            (orientationDet ![kochPoint ε s a, kochPoint ε s i, kochPoint ε s b] *
              orientationDet ![kochPoint ε s a, kochPoint ε s i_succ, kochPoint ε s b]) =
            (u₁ * orientationDet ![kochPoint ε s a, kochPoint ε s i, kochPoint ε s b]) *
              (u₁ * orientationDet ![kochPoint ε s a, kochPoint ε s i, kochPoint ε s b] +
                v₁ * orientationDet ![kochPoint ε s a, kochPoint ε s i_succ, kochPoint ε s b]) -
              (u₁ * orientationDet ![kochPoint ε s a, kochPoint ε s i, kochPoint ε s b]) ^ 2 := by
        ring
      rw [hdet_q_zero, mul_zero, zero_sub] at heq_prod
      linarith

end Papers.arxiv_2302_14125

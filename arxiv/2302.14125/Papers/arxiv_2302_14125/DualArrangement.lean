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

public import PaperLib.Geometry.HyperplaneArrangement.Face
public import Papers.arxiv_2302_14125.KochOrderType

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Dual Koch Arrangement $K^*_s$: Duality, Intersection Order, Regions, and Edges

This module formalizes the standard point-line duality transformation
$$p = l^* = (a, b) \longleftrightarrow l = p^* : y = a x - b$$
and the resulting dual Koch arrangement $K^*_s$ on the canonical hyperplane arrangement carrier
`HyperplaneArrangement.Face` in `EuclideanSpace ℝ (Fin 2)` from Bernd Gärtner and Manuel Wettstein,
*A Note on the Faces of the Dual Koch Arrangement* (`arXiv:2302.14125v1`, Section "The dual Koch
arrangement", Figures 3 and 4):

1. **Duality transformation and dual Koch arrangement**:
   `dualLinearForm`, `dualLine`, `dualKochArrangement`, `canonicalDualKochArrangement`,
   `pointOnDualLine`, and dual line intersection coordinates `interX`, `interY`,
   `dualIntersection`.
2. **Duality–orientation identities**:
   - `mul_eval_dualIntersection_eq_orientationDet`: evaluation of line $p_k^*$ at the intersection
     of $p_i^*$ and $p_j^*$.
   - `mul_interX_sub_interX_eq_orientationDet`: difference of intersection $x$-coordinates along
     line $p_i^*$ equals `orientationDet ![p_i, p_m, p_{m'}]` up to slope factors.
   - `eval_combination_eq_orientationDet`: three-line evaluation identity at any point
     $q \in \mathbb{R}^2$, implying general position (`no_three_concurrent_dualKochArrangement`)
     and forbidden sign triples.
3. **Symmetric combinatorial order type `sortedOrderType` and intersection ordering**:
   `interX_lt_interX_iff_sortedOrderType` proving that for any $m \ne i$ and $m' \ne i$,
   $\mathrm{interX}(i, m) < \mathrm{interX}(i, m') \iff
   \mathrm{sortedOrderType}(s, i, m, m') = \mathrm{sign}(m' - m)$, together with the
   cross-copy monotonicity law `interX_lt_interX_of_cross` and the intra-copy reflection laws
   `interX_leftEmbed_lt_iff` and `interX_rightEmbed_lt_iff` (the two flipped copies
   $\overline{K^*_{s-1}}$ in Figure 4).

## Main declarations

- `Papers.arxiv_2302_14125.dualLinearForm`
- `Papers.arxiv_2302_14125.dualLine`
- `Papers.arxiv_2302_14125.dualKochArrangement`
- `Papers.arxiv_2302_14125.canonicalDualKochArrangement`
- `Papers.arxiv_2302_14125.no_three_concurrent_dualKochArrangement`
- `Papers.arxiv_2302_14125.interX_lt_interX_iff_sortedOrderType`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.14125v1`, Section "The dual
Koch arrangement", lines 127–135, ,
).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_14125

open PaperLib.EuclideanSpace EuclideanSpace Finset HyperplaneArrangement

/-! ### 1. Point-line duality $p = (a, b) \leftrightarrow l = p^* : y = a x - b$ -/

/-- The linear functional $q = (x, y) \mapsto y - a x$ associated with the dual line $y = a x - b$
of a point $p = (a, b) \in \mathbb{R}^2$. -/
noncomputable def dualLinearForm (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun q := q 1 - p 0 * q 0
  map_add' q₁ q₂ := by
    change (q₁ 1 + q₂ 1) - p 0 * (q₁ 0 + q₂ 0) = (q₁ 1 - p 0 * q₁ 0) + (q₂ 1 - p 0 * q₂ 0)
    ring
  map_smul' c q := by
    change c * q 1 - p 0 * (c * q 0) = c * (q 1 - p 0 * q 0)
    ring

@[simp]
lemma dualLinearForm_apply (p q : EuclideanSpace ℝ (Fin 2)) :
    dualLinearForm p q = q 1 - p 0 * q 0 := rfl

/-- The affine hyperplane representation `(dualLinearForm p, -p 1)` of the dual line
$l = p^* : y = a x - b$ with signed evaluation $\mathrm{eval}(p^*, (x, y)) = y - a x + b$. -/
noncomputable def dualLine (p : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) × ℝ :=
  (dualLinearForm p, -p 1)

@[simp]
lemma eval_dualLine (p q : EuclideanSpace ℝ (Fin 2)) :
    eval (dualLine p) q = q 1 - p 0 * q 0 + p 1 := by
  simp [dualLine, eval_def, sub_neg_eq_add]

/-- The dual Koch arrangement $K^*_s$ of $2^s + 1$ lines in `EuclideanSpace ℝ (Fin 2)` under
flatness schedule $\varepsilon : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def dualKochArrangement (ε : ℕ → ℝ) (s : ℕ) :
    KochIndex s → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) × ℝ :=
  fun i ↦ dualLine (kochPoint ε s i)

/-- The dual Koch arrangement $K^*_s$ under the canonical universal schedule
`defaultKochSchedule`. -/
noncomputable def canonicalDualKochArrangement (s : ℕ) :
    KochIndex s → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) × ℝ :=
  dualKochArrangement defaultKochSchedule s

@[simp]
lemma eval_dualKochArrangement (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s)
    (q : EuclideanSpace ℝ (Fin 2)) :
    eval (dualKochArrangement ε s i) q =
      q 1 - kochPoint ε s i 0 * q 0 + kochPoint ε s i 1 := by
  simp [dualKochArrangement]

/-- Parameterization $x \mapsto (x, a_i x - b_i)$ of the $i$-th dual line $p_i^*$ in $K^*_s$. -/
noncomputable def pointOnDualLine (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s) (x : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  mkPoint2 x (kochPoint ε s i 0 * x - kochPoint ε s i 1)

@[simp]
lemma pointOnDualLine_zero (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s) (x : ℝ) :
    pointOnDualLine ε s i x 0 = x := rfl

@[simp]
lemma pointOnDualLine_one (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s) (x : ℝ) :
    pointOnDualLine ε s i x 1 = kochPoint ε s i 0 * x - kochPoint ε s i 1 := rfl

lemma eval_pointOnDualLine_self (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s) (x : ℝ) :
    eval (dualKochArrangement ε s i) (pointOnDualLine ε s i x) = 0 := by
  simp

/-- A point $q \in \mathbb{R}^2$ lies on the $i$-th dual line $p_i^*$ if and only if
$q = \mathrm{pointOnDualLine} \varepsilon\ s\ i\ (q_0)$. -/
lemma eval_eq_zero_iff_eq_pointOnDualLine (ε : ℕ → ℝ) (s : ℕ) (i : KochIndex s)
    (q : EuclideanSpace ℝ (Fin 2)) :
    eval (dualKochArrangement ε s i) q = 0 ↔ q = pointOnDualLine ε s i (q 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, eval_pointOnDualLine_self]⟩
  rw [eval_dualKochArrangement] at h
  ext <;> simp; linarith

/-! ### 2. Dual line intersections and duality–orientation identities -/

/-- The $x$-coordinate $(b_j - b_i) / (a_j - a_i)$ of the intersection of dual lines $p_i^*$ and
$p_j^*$ in $K^*_s$. -/
noncomputable def interX (ε : ℕ → ℝ) (s : ℕ) (i j : KochIndex s) : ℝ :=
  (kochPoint ε s j 1 - kochPoint ε s i 1) / (kochPoint ε s j 0 - kochPoint ε s i 0)

lemma interX_def (ε : ℕ → ℝ) (s : ℕ) (i j : KochIndex s) :
    interX ε s i j =
      (kochPoint ε s j 1 - kochPoint ε s i 1) / (kochPoint ε s j 0 - kochPoint ε s i 0) := rfl

/-- The $y$-coordinate $a_i \cdot \mathrm{interX}(i, j) - b_i$ of the intersection of dual
lines $p_i^*$ and $p_j^*$ in $K^*_s$. -/
noncomputable def interY (ε : ℕ → ℝ) (s : ℕ) (i j : KochIndex s) : ℝ :=
  kochPoint ε s i 0 * interX ε s i j - kochPoint ε s i 1

/-- The intersection point of dual lines $p_i^*$ and $p_j^*$ in $K^*_s$. -/
noncomputable def dualIntersection (ε : ℕ → ℝ) (s : ℕ) (i j : KochIndex s) :
    EuclideanSpace ℝ (Fin 2) :=
  pointOnDualLine ε s i (interX ε s i j)

theorem interX_comm (ε : ℕ → ℝ) (s : ℕ) (i j : KochIndex s) :
    interX ε s i j = interX ε s j i := by
  unfold interX
  rw [← neg_div_neg_eq]
  congr 1 <;> ring

/-- Signed evaluation of line $p_m^*$ at `pointOnDualLine ε s i x` factored in terms of
$x - \mathrm{interX}(i, m)$. -/
theorem eval_pointOnDualLine_eq_mul_sub_interX {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {i m : KochIndex s} (hmi : m ≠ i) (x : ℝ) :
    eval (dualKochArrangement ε s m) (pointOnDualLine ε s i x) =
      (kochPoint ε s m 0 - kochPoint ε s i 0) * (interX ε s i m - x) := by
  have hne : kochPoint ε s m 0 - kochPoint ε s i 0 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hmi ((strictMono_kochPoint_x hs hflat).injective h))
  rw [eval_dualKochArrangement, pointOnDualLine_zero, pointOnDualLine_one, interX]
  field_simp [hne]
  ring

theorem eval_dualIntersection_left (ε : ℕ → ℝ) (s : ℕ) (i j : KochIndex s) :
    eval (dualKochArrangement ε s i) (dualIntersection ε s i j) = 0 :=
  eval_pointOnDualLine_self ε s i (interX ε s i j)

theorem eval_dualIntersection_right {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {i j : KochIndex s} (hij : i ≠ j) :
    eval (dualKochArrangement ε s j) (dualIntersection ε s i j) = 0 := by
  rw [dualIntersection, eval_pointOnDualLine_eq_mul_sub_interX hs hflat hij.symm, sub_self,
    mul_zero]

/-- **Duality–Orientation Identity 1**: evaluating the $k$-th dual line $p_k^*$ at the intersection
of $p_i^*$ and $p_j^*$ ($i \ne j$), scaled by $a_j - a_i$, equals the primal orientation
determinant `orientationDet ![p_i, p_j, p_k]`. -/
theorem mul_eval_dualIntersection_eq_orientationDet {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {i j : KochIndex s} (hij : i ≠ j) (k : KochIndex s) :
    (kochPoint ε s j 0 - kochPoint ε s i 0) *
        eval (dualKochArrangement ε s k) (dualIntersection ε s i j) =
      orientationDet ![kochPoint ε s i, kochPoint ε s j, kochPoint ε s k] := by
  have hne : kochPoint ε s j 0 - kochPoint ε s i 0 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hij.symm ((strictMono_kochPoint_x hs hflat).injective h))
  rw [dualIntersection, eval_dualKochArrangement, pointOnDualLine_zero, pointOnDualLine_one,
    interX, orientationDet_three]
  field_simp [hne]
  ring

/-- **Duality–Orientation Identity 2**: for any $m \ne i$ and $m' \ne i$, the difference
$\mathrm{interX}(i, m') - \mathrm{interX}(i, m)$ of intersection $x$-coordinates along
line $p_i^*$, scaled by $(a_m - a_i)(a_{m'} - a_i)$, equals `orientationDet ![p_i, p_m, p_{m'}]`. -/
theorem mul_interX_sub_interX_eq_orientationDet {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {i m m' : KochIndex s} (hmi : m ≠ i) (hm'i : m' ≠ i) :
    (kochPoint ε s m 0 - kochPoint ε s i 0) * (kochPoint ε s m' 0 - kochPoint ε s i 0) *
        (interX ε s i m' - interX ε s i m) =
      orientationDet ![kochPoint ε s i, kochPoint ε s m, kochPoint ε s m'] := by
  have hne₁ : kochPoint ε s m 0 - kochPoint ε s i 0 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hmi ((strictMono_kochPoint_x hs hflat).injective h))
  have hne₂ : kochPoint ε s m' 0 - kochPoint ε s i 0 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hm'i ((strictMono_kochPoint_x hs hflat).injective h))
  rw [interX, interX, orientationDet_three]
  field_simp [hne₁, hne₂]

/-- **Duality–Orientation Identity 3**: at every point $q \in \mathbb{R}^2$ and for every triple of
indices $i, j, k \in \mathrm{KochIndex} s$, the linear combination of signed line evaluations
$(a_k - a_j) \mathrm{eval}_i(q) - (a_k - a_i) \mathrm{eval}_j(q) +
(a_j - a_i) \mathrm{eval}_k(q)$ equals `orientationDet ![p_i, p_j, p_k]`. -/
theorem eval_combination_eq_orientationDet (ε : ℕ → ℝ) (s : ℕ) (i j k : KochIndex s)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (kochPoint ε s k 0 - kochPoint ε s j 0) * eval (dualKochArrangement ε s i) q -
        (kochPoint ε s k 0 - kochPoint ε s i 0) * eval (dualKochArrangement ε s j) q +
        (kochPoint ε s j 0 - kochPoint ε s i 0) * eval (dualKochArrangement ε s k) q =
      orientationDet ![kochPoint ε s i, kochPoint ε s j, kochPoint ε s k] := by
  simp only [eval_dualKochArrangement, orientationDet_three]
  ring

/-- No three distinct lines $p_i^*, p_j^*, p_k^*$ ($i < j < k$) of the dual Koch arrangement
$K^*_s$ share a common point $q \in \mathbb{R}^2$. -/
theorem no_three_concurrent_dualKochArrangement {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {i j k : KochIndex s} (hij : i < j) (hjk : j < k)
    (q : EuclideanSpace ℝ (Fin 2))
    (hi : eval (dualKochArrangement ε s i) q = 0)
    (hj : eval (dualKochArrangement ε s j) q = 0)
    (hk : eval (dualKochArrangement ε s k) q = 0) : False := by
  have hcomb := eval_combination_eq_orientationDet ε s i j k q
  rw [hi, hj, hk, mul_zero, mul_zero, mul_zero, sub_zero, add_zero] at hcomb
  have hsign := sign_orientationDet_kochPoint hs hflat hij hjk
  rw [← hcomb, sign_zero] at hsign
  exact kochOrderType_ne_zero s i.1 j.1 k.1 hsign.symm

/-- Forbidden sign-triple lemma for $\chi_s(i, j, k) = +1$: when $i < j < k$ and
`kochOrderType s i.1 j.1 k.1 = 1`, no point $q \in \mathbb{R}^2$ can have
$\mathrm{eval}_i(q) \le 0$, $\mathrm{eval}_j(q) \ge 0$, and
$\mathrm{eval}_k(q) \le 0$. -/
theorem not_nonpos_nonneg_nonpos_of_kochOrderType_pos {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {i j k : KochIndex s} (hij : i < j) (hjk : j < k)
    (hko : kochOrderType s i.1 j.1 k.1 = 1) (q : EuclideanSpace ℝ (Fin 2))
    (hi : eval (dualKochArrangement ε s i) q ≤ 0)
    (hj : 0 ≤ eval (dualKochArrangement ε s j) q)
    (hk : eval (dualKochArrangement ε s k) q ≤ 0) : False := by
  have hmono := strictMono_kochPoint_x hs hflat
  have hkj : 0 < kochPoint ε s k 0 - kochPoint ε s j 0 := sub_pos.mpr (hmono hjk)
  have hki : 0 < kochPoint ε s k 0 - kochPoint ε s i 0 := sub_pos.mpr (hmono (hij.trans hjk))
  have hji : 0 < kochPoint ε s j 0 - kochPoint ε s i 0 := sub_pos.mpr (hmono hij)
  have hdet_pos : 0 < orientationDet ![kochPoint ε s i, kochPoint ε s j, kochPoint ε s k] := by
    have hsign := sign_orientationDet_kochPoint hs hflat hij hjk
    rwa [hko, sign_eq_one_iff] at hsign
  have hcomb := eval_combination_eq_orientationDet ε s i j k q
  nlinarith

/-- Forbidden sign-triple lemma for $\chi_s(i, j, k) = -1$: when $i < j < k$ and
`kochOrderType s i.1 j.1 k.1 = -1`, no point $q \in \mathbb{R}^2$ can have
$\mathrm{eval}_i(q) \ge 0$, $\mathrm{eval}_j(q) \le 0$, and
$\mathrm{eval}_k(q) \ge 0$. -/
theorem not_nonneg_nonpos_nonneg_of_kochOrderType_neg {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {i j k : KochIndex s} (hij : i < j) (hjk : j < k)
    (hko : kochOrderType s i.1 j.1 k.1 = -1) (q : EuclideanSpace ℝ (Fin 2))
    (hi : 0 ≤ eval (dualKochArrangement ε s i) q)
    (hj : eval (dualKochArrangement ε s j) q ≤ 0)
    (hk : 0 ≤ eval (dualKochArrangement ε s k) q) : False := by
  have hmono := strictMono_kochPoint_x hs hflat
  have hkj : 0 < kochPoint ε s k 0 - kochPoint ε s j 0 := sub_pos.mpr (hmono hjk)
  have hki : 0 < kochPoint ε s k 0 - kochPoint ε s i 0 := sub_pos.mpr (hmono (hij.trans hjk))
  have hji : 0 < kochPoint ε s j 0 - kochPoint ε s i 0 := sub_pos.mpr (hmono hij)
  have hdet_neg : orientationDet ![kochPoint ε s i, kochPoint ε s j, kochPoint ε s k] < 0 := by
    have hsign := sign_orientationDet_kochPoint hs hflat hij hjk
    rwa [hko, sign_eq_neg_one_iff] at hsign
  have hcomb := eval_combination_eq_orientationDet ε s i j k q
  nlinarith

/-! ### 3. Symmetric combinatorial order type `sortedOrderType` and intersection ordering -/

/-- The minimum of three integers. -/
def min3 (a b c : ℤ) : ℤ := min a (min b c)

/-- The median of three integers. -/
def mid3 (a b c : ℤ) : ℤ := max (min a b) (min (max a b) c)

/-- The maximum of three integers. -/
def max3 (a b c : ℤ) : ℤ := max a (max b c)

/-- Symmetric combinatorial order type of any triple $(a, b, c) \in \mathbb{Z}^3$, defined by
evaluating `kochOrderType s` on the sorted triple `(min3 a b c, mid3 a b c, max3 a b c)`. -/
def sortedOrderType (s : ℕ) (a b c : ℤ) : SignType :=
  kochOrderType s (min3 a b c) (mid3 a b c) (max3 a b c)

lemma sortedOrderType_of_lt (s : ℕ) {a b c : ℤ} (hab : a < b) (hbc : b < c) :
    sortedOrderType s a b c = kochOrderType s a b c := by
  unfold sortedOrderType min3 mid3 max3
  have h1 : min a (min b c) = a := by omega
  have h2 : max (min a b) (min (max a b) c) = b := by omega
  have h3 : max a (max b c) = c := by omega
  rw [h1, h2, h3]

lemma sortedOrderType_swap_last (s : ℕ) (a b c : ℤ) :
    sortedOrderType s a c b = sortedOrderType s a b c := by
  unfold sortedOrderType min3 mid3 max3
  congr 1 <;> omega

lemma sortedOrderType_swap_first (s : ℕ) (a b c : ℤ) :
    sortedOrderType s b a c = sortedOrderType s a b c := by
  unfold sortedOrderType min3 mid3 max3
  congr 1 <;> omega

lemma sortedOrderType_ne_zero (s : ℕ) (a b c : ℤ) : sortedOrderType s a b c ≠ 0 :=
  kochOrderType_ne_zero s _ _ _

lemma sortedOrderType_succ_of_le_zero {s : ℕ} (hs : 1 ≤ s) {a b c : ℤ}
    (ha : a ≤ 0) (hb : b ≤ 0) (hc : c ≤ 0) :
    sortedOrderType (s + 1) a b c =
      -sortedOrderType s (a + halfPow s) (b + halfPow s) (c + halfPow s) := by
  unfold sortedOrderType
  have hmax : max3 a b c ≤ 0 := by unfold max3; omega
  rw [kochOrderType_succ_of_le_zero hs hmax]
  have h1 : min3 a b c + halfPow s = min3 (a + halfPow s) (b + halfPow s) (c + halfPow s) := by
    unfold min3; omega
  have h2 : mid3 a b c + halfPow s = mid3 (a + halfPow s) (b + halfPow s) (c + halfPow s) := by
    unfold mid3; omega
  have h3 : max3 a b c + halfPow s = max3 (a + halfPow s) (b + halfPow s) (c + halfPow s) := by
    unfold max3; omega
  rw [h1, h2, h3]

lemma sortedOrderType_succ_of_nonneg {s : ℕ} (hs : 1 ≤ s) {a b c : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hpos : 0 < a ∨ 0 < b ∨ 0 < c) :
    sortedOrderType (s + 1) a b c =
      -sortedOrderType s (a - halfPow s) (b - halfPow s) (c - halfPow s) := by
  unfold sortedOrderType
  have hmax : 0 < max3 a b c := by unfold max3; omega
  have hmin : 0 ≤ min3 a b c := by unfold min3; omega
  rw [kochOrderType_succ_of_nonneg hs hmax hmin]
  have h1 : min3 a b c - halfPow s = min3 (a - halfPow s) (b - halfPow s) (c - halfPow s) := by
    unfold min3; omega
  have h2 : mid3 a b c - halfPow s = mid3 (a - halfPow s) (b - halfPow s) (c - halfPow s) := by
    unfold mid3; omega
  have h3 : max3 a b c - halfPow s = max3 (a - halfPow s) (b - halfPow s) (c - halfPow s) := by
    unfold max3; omega
  rw [h1, h2, h3]

lemma sortedOrderType_succ_of_cross {s : ℕ} (hs : 1 ≤ s) {a b c : ℤ}
    (hneg : a < 0 ∨ b < 0 ∨ c < 0) (hpos : 0 < a ∨ 0 < b ∨ 0 < c) :
    sortedOrderType (s + 1) a b c = 1 := by
  unfold sortedOrderType
  have hmin : min3 a b c < 0 := by unfold min3; omega
  have hmax : 0 < max3 a b c := by unfold max3; omega
  exact kochOrderType_succ_of_cross hs hmin hmax

/-- Reflection invariance of `kochOrderType` under $(i, j, k) \mapsto (-k, -j, -i)$. -/
theorem kochOrderType_neg : ∀ (s : ℕ) {i j k : ℤ}, i < j → j < k →
      kochOrderType s (-k) (-j) (-i) = kochOrderType s i j k
  | 0, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _ => rfl
  | s + 2, i, j, k, hij, hjk => by
    have hs : 1 ≤ s + 1 := Nat.succ_pos s; by_cases hk : k ≤ 0
    · rw [kochOrderType_succ_of_le_zero hs hk,
        kochOrderType_succ_of_nonneg hs (by omega) (by omega),
        show -k - halfPow (s + 1) = -(k + halfPow (s + 1)) by ring,
        show -j - halfPow (s + 1) = -(j + halfPow (s + 1)) by ring,
        show -i - halfPow (s + 1) = -(i + halfPow (s + 1)) by ring,
        kochOrderType_neg (s + 1) (by omega) (by omega)]
    · push Not at hk; by_cases hi : 0 ≤ i
      · rw [kochOrderType_succ_of_nonneg hs hk hi, kochOrderType_succ_of_le_zero hs (by omega),
          show -k + halfPow (s + 1) = -(k - halfPow (s + 1)) by ring,
          show -j + halfPow (s + 1) = -(j - halfPow (s + 1)) by ring,
          show -i + halfPow (s + 1) = -(i - halfPow (s + 1)) by ring,
          kochOrderType_neg (s + 1) (by omega) (by omega)]
      · push Not at hi; rw [kochOrderType_succ_of_cross hs hi hk,
          kochOrderType_succ_of_cross hs (by omega) (by omega)]

/-- Reflection invariance of `sortedOrderType` on pairwise distinct triples. -/
theorem sortedOrderType_neg (s : ℕ) {a b c : ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    sortedOrderType s (-a) (-b) (-c) = sortedOrderType s a b c := by
  unfold sortedOrderType
  rw [show min3 (-a) (-b) (-c) = -max3 a b c by unfold min3 max3; omega,
    show mid3 (-a) (-b) (-c) = -mid3 a b c by unfold mid3; omega,
    show max3 (-a) (-b) (-c) = -min3 a b c by unfold min3 max3; omega,
    kochOrderType_neg s (by unfold min3 mid3; omega) (by unfold mid3 max3; omega)]

private lemma orientationDet_swap_01 (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    orientationDet ![p₀, p₁, p₂] = -orientationDet ![p₁, p₀, p₂] := by
  simp only [orientationDet_three]; ring

private lemma orientationDet_swap_12 (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    orientationDet ![p₀, p₁, p₂] = -orientationDet ![p₀, p₂, p₁] := by
  simp only [orientationDet_three]; ring

private lemma orientationDet_cycle (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    orientationDet ![p₀, p₁, p₂] = orientationDet ![p₁, p₂, p₀] := by
  simp only [orientationDet_three]; ring

private lemma sign_neg_real (x : ℝ) : SignType.sign (-x) = -SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sign_pos (neg_pos.mpr hx), sign_neg hx]; rfl
  · simp
  · rw [sign_neg (neg_lt_zero.mpr hx), sign_pos hx]

private lemma sign_neg_int (x : ℤ) : SignType.sign (-x) = -SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sign_pos (neg_pos.mpr hx), sign_neg hx]; rfl
  · simp
  · rw [sign_neg (neg_lt_zero.mpr hx), sign_pos hx]

private lemma sign_mul_cancel_left {a b : ℝ} (ha : a ≠ 0) :
    SignType.sign a * SignType.sign (a * b) = SignType.sign b := by
  rw [sign_mul, ← mul_assoc]
  have hsq : SignType.sign a * SignType.sign a = 1 := by
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · rw [sign_neg hlt]; rfl
    · rw [sign_pos hgt]; rfl
  rw [hsq, one_mul]

/-- For any three distinct indices $i, m, m'$ with $m < m'$, the product
$(a_m - a_i)(a_{m'} - a_i) \cdot \mathrm{orientationDet} ![p_i, p_m, p_{m'}]$ has sign equal
to `sortedOrderType s i.1 m.1 m'.1`. -/
lemma sign_slope_mul_orientationDet_of_lt {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {i m m' : KochIndex s} (hmi : m ≠ i) (hm'i : m' ≠ i)
    (hmm' : m < m') :
    SignType.sign ((kochPoint ε s m 0 - kochPoint ε s i 0) *
        (kochPoint ε s m' 0 - kochPoint ε s i 0)) *
      SignType.sign (orientationDet ![kochPoint ε s i, kochPoint ε s m, kochPoint ε s m']) =
    sortedOrderType s i.1 m.1 m'.1 := by
  have hmono := strictMono_kochPoint_x hs hflat
  rcases lt_trichotomy i m with him | rfl | hmi_lt
  · have him' : i < m' := him.trans hmm'
    have hprod_pos : 0 < (kochPoint ε s m 0 - kochPoint ε s i 0) *
        (kochPoint ε s m' 0 - kochPoint ε s i 0) :=
      mul_pos (sub_pos.mpr (hmono him)) (sub_pos.mpr (hmono him'))
    rw [sign_pos hprod_pos, one_mul, sign_orientationDet_kochPoint hs hflat him hmm',
      sortedOrderType_of_lt s him hmm']
  · exact (hmi rfl).elim
  · rcases lt_trichotomy i m' with him' | rfl | hm'i_lt
    · have hprod_neg : (kochPoint ε s m 0 - kochPoint ε s i 0) *
          (kochPoint ε s m' 0 - kochPoint ε s i 0) < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.mpr (hmono hmi_lt)) (sub_pos.mpr (hmono him'))
      rw [sign_neg hprod_neg, orientationDet_swap_01, sign_neg_real,
        sign_orientationDet_kochPoint hs hflat hmi_lt him',
        sortedOrderType_swap_first s m.1 i.1 m'.1, sortedOrderType_of_lt s hmi_lt him']
      rcases kochOrderType_eq_one_or_neg_one s m.1 i.1 m'.1 with h | h <;> rw [h] <;> rfl
    · exact (hm'i rfl).elim
    · have hprod_pos : 0 < (kochPoint ε s m 0 - kochPoint ε s i 0) *
          (kochPoint ε s m' 0 - kochPoint ε s i 0) :=
        mul_pos_of_neg_of_neg (sub_neg.mpr (hmono hmi_lt)) (sub_neg.mpr (hmono hm'i_lt))
      rw [sign_pos hprod_pos, one_mul, orientationDet_cycle,
        sign_orientationDet_kochPoint hs hflat hmm' hm'i_lt,
        sortedOrderType_swap_first s m.1 i.1 m'.1,
        sortedOrderType_swap_last s m.1 m'.1 i.1,
        sortedOrderType_of_lt s hmm' hm'i_lt]

/-- **Master Intersection-Order Theorem for $K^*_s$**: for any line $p_i^*$ and any two other lines
$p_m^*, p_{m'}^*$ ($m \ne i, m' \ne i$) under a sufficiently flat schedule,
$\mathrm{interX}(\varepsilon, s, i, m) < \mathrm{interX}(\varepsilon, s, i, m')$ if and
only if $\mathrm{sortedOrderType}(s, i, m, m') = \mathrm{sign}(m' - m)$. -/
theorem interX_lt_interX_iff_sortedOrderType {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {i m m' : KochIndex s} (hmi : m ≠ i) (hm'i : m' ≠ i) :
    interX ε s i m < interX ε s i m' ↔
      sortedOrderType s i.1 m.1 m'.1 = SignType.sign (m'.1 - m.1) := by
  have hmono := strictMono_kochPoint_x hs hflat
  have hne₁ : kochPoint ε s m 0 - kochPoint ε s i 0 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hmi (hmono.injective h))
  have hne₂ : kochPoint ε s m' 0 - kochPoint ε s i 0 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hm'i (hmono.injective h))
  have hprod_ne : (kochPoint ε s m 0 - kochPoint ε s i 0) *
      (kochPoint ε s m' 0 - kochPoint ε s i 0) ≠ 0 := mul_ne_zero hne₁ hne₂
  have hid := mul_interX_sub_interX_eq_orientationDet hs hflat hmi hm'i
  rcases lt_trichotomy m m' with hmm' | rfl | hm'm
  · have hsub_pos : 0 < m'.1 - m.1 := by change m.1 < m'.1 at hmm'; omega
    rw [sign_pos hsub_pos, ← sign_slope_mul_orientationDet_of_lt hs hflat hmi hm'i hmm', ← hid,
      sign_mul_cancel_left hprod_ne, sign_eq_one_iff, sub_pos]
  · simp [sortedOrderType_ne_zero]
  · have hsub_neg : m'.1 - m.1 < 0 := by change m'.1 < m.1 at hm'm; omega
    have hid' := mul_interX_sub_interX_eq_orientationDet hs hflat hm'i hmi
    have hcomm : (kochPoint ε s m' 0 - kochPoint ε s i 0) *
        (kochPoint ε s m 0 - kochPoint ε s i 0) =
      (kochPoint ε s m 0 - kochPoint ε s i 0) *
        (kochPoint ε s m' 0 - kochPoint ε s i 0) := mul_comm _ _
    rw [sign_neg hsub_neg, sortedOrderType_swap_last s i.1 m'.1 m.1,
      ← sign_slope_mul_orientationDet_of_lt hs hflat hm'i hmi hm'm, ← hid', hcomm,
      sign_mul_cancel_left hprod_ne]
    have hneg_sub : interX ε s i m - interX ε s i m' = -(interX ε s i m' - interX ε s i m) := by
      ring
    rw [hneg_sub, sign_neg_real, neg_inj, sign_eq_one_iff, sub_pos]

/-- **Cross-Copy Intersection-Order Law**: for any $s \ge 1$ and any triple $(i, m, m')$ in
`KochIndex (s + 1)` with $m \ne i$, $m' \ne i$ that spans both copies (at least one index $< 0$ and
at least one index $> 0$), $\mathrm{interX}(i, m) < \mathrm{interX}(i, m')$ holds if
and only if $m < m'$. -/
theorem interX_lt_interX_of_cross {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε (s + 1)) {i m m' : KochIndex (s + 1)}
    (hmi : m ≠ i) (hm'i : m' ≠ i)
    (hneg : i.1 < 0 ∨ m.1 < 0 ∨ m'.1 < 0) (hpos : 0 < i.1 ∨ 0 < m.1 ∨ 0 < m'.1) :
    interX ε (s + 1) i m < interX ε (s + 1) i m' ↔ m < m' := by
  rw [interX_lt_interX_iff_sortedOrderType (by omega) hflat hmi hm'i,
    sortedOrderType_succ_of_cross hs hneg hpos, eq_comm, sign_eq_one_iff, sub_pos]
  rfl

/-- **Left-Copy Intersection Reflection Law** ($\overline{K^*_s}$ in Figure 4): for any $i, m, m'$
in `KochIndex s` ($m \ne i, m' \ne i$), embedding into the left half of `KochIndex (s + 1)` reverses
the order of intersection $x$-coordinates along line $i$. -/
theorem interX_leftEmbed_lt_iff {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε (s + 1)) {i m m' : KochIndex s}
    (hmi : m ≠ i) (hm'i : m' ≠ i) :
    interX ε (s + 1) (leftEmbed hs i) (leftEmbed hs m) <
        interX ε (s + 1) (leftEmbed hs i) (leftEmbed hs m') ↔
      interX ε s i m' < interX ε s i m := by
  have hflat' : IsSufficientlyFlat ε s := hflat.mono (Nat.le_succ s)
  have hmi' : leftEmbed hs m ≠ leftEmbed hs i := (leftEmbed_injective hs).ne hmi
  have hm'i' : leftEmbed hs m' ≠ leftEmbed hs i := (leftEmbed_injective hs).ne hm'i
  rw [interX_lt_interX_iff_sortedOrderType (by omega) hflat hmi' hm'i',
    interX_lt_interX_iff_sortedOrderType hs hflat' hm'i hmi,
    coe_leftEmbed, coe_leftEmbed, coe_leftEmbed,
    sortedOrderType_succ_of_le_zero hs (by linarith [i.2.2]) (by linarith [m.2.2])
      (by linarith [m'.2.2])]
  simp only [sub_add_cancel]
  have hdiff : m'.1 - halfPow s - (m.1 - halfPow s) = -(m.1 - m'.1) := by ring
  rw [hdiff, sign_neg_int, neg_inj, sortedOrderType_swap_last]

/-- **Right-Copy Intersection Reflection Law** ($\overline{K^*_s}$ in Figure 4): for any $i, m, m'$
in `KochIndex s` ($m \ne i, m' \ne i$), embedding into the right half of `KochIndex (s + 1)`
reverses the order of intersection $x$-coordinates along line $i$. -/
theorem interX_rightEmbed_lt_iff {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε (s + 1)) {i m m' : KochIndex s}
    (hmi : m ≠ i) (hm'i : m' ≠ i) :
    interX ε (s + 1) (rightEmbed hs i) (rightEmbed hs m) <
        interX ε (s + 1) (rightEmbed hs i) (rightEmbed hs m') ↔
      interX ε s i m' < interX ε s i m := by
  have hflat' : IsSufficientlyFlat ε s := hflat.mono (Nat.le_succ s)
  have hmi' : rightEmbed hs m ≠ rightEmbed hs i := (rightEmbed_injective hs).ne hmi
  have hm'i' : rightEmbed hs m' ≠ rightEmbed hs i := (rightEmbed_injective hs).ne hm'i
  rw [interX_lt_interX_iff_sortedOrderType (by omega) hflat hmi' hm'i',
    interX_lt_interX_iff_sortedOrderType hs hflat' hm'i hmi,
    coe_rightEmbed, coe_rightEmbed, coe_rightEmbed]
  by_cases hmm' : m = m'
  · subst hmm'; simp [sortedOrderType_ne_zero]
  · have hpos :
        0 < i.1 + halfPow s ∨ 0 < m.1 + halfPow s ∨ 0 < m'.1 + halfPow s := by
      have hi_lo := i.2.1; have hm_lo := m.2.1; have hm'_lo := m'.2.1
      have hne_val : m.1 ≠ m'.1 := fun h ↦ hmm' (Subtype.ext h)
      omega
    rw [sortedOrderType_succ_of_nonneg hs (by linarith [i.2.1]) (by linarith [m.2.1])
      (by linarith [m'.2.1]) hpos]
    simp only [add_sub_cancel_right]
    have hdiff : m'.1 + halfPow s - (m.1 + halfPow s) = -(m.1 - m'.1) := by ring
    rw [hdiff, sign_neg_int, neg_inj, sortedOrderType_swap_last]

end Papers.arxiv_2302_14125

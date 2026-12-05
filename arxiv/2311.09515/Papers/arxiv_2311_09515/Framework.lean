module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Anghelina, Radu Miculescu, María
   Antonia Navascués, "On the range of fractal interpolation functions", arXiv:2311.09515,
   https://arxiv.org/abs/2311.09515v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate
public import Papers.arxiv_2311_09515.Preliminaries

/-!
# Affine Fractal Interpolation Systems, Lipschitz Constants, and Rhombus Balls

Formalizes the affine fractal interpolation framework of Section 3 (up to Remark 3.2) of Bogdan
Anghelina, Radu Miculescu, and María Antonia Navascués, *On the range of fractal interpolation
functions* (`arXiv:2311.09515`) for $n = m + 2 \ge 2$ subintervals ($m + 3$ interpolation nodes
$(x_0, y_0), \dots, (x_{m+2}, y_{m+2})$):
1. Affine IFS coefficients $a_k, b_k, c_k, e_k$, weight $\theta > 0$, weighted metric $\rho$, and
   maps $f_k(x, y) = (a_k x + b_k, c_k x + d_k y + e_k)$ on `Dynamics.WeightedSkewProd ℝ ℝ θ`.
2. Existence and uniqueness of the continuous affine fractal interpolation function $f$ satisfying
   $f(x_k) = y_k$ and $G_f = \mathcal{A}_\mathcal{S}$.
3. Exact fixed points $\gamma_k = \left(\frac{b_k}{1-a_k}, \frac{b_k c_k}{(1-a_k)(1-d_k)} +
   \frac{e_k}{1-d_k}\right)$.
4. Proposition 3.1 and Remark 3.1: exact Lipschitz constant
   $\mathrm{Lip}(f_k) = \max\{d_k, a_k + \theta |c_k|\} < 1$.
5. Closed rhombi $R[(x, y), r]$ with respect to $\rho$, their four vertices, and Remark 3.2
   (`span`): vertical supremum $y + r/\theta$ and infimum $y - r/\theta$.

## Main declarations

- `Papers.arxiv_2311_09515.coeffA`, `Papers.arxiv_2311_09515.coeffB`,
  `Papers.arxiv_2311_09515.coeffC`, `Papers.arxiv_2311_09515.coeffE`,
  `Papers.arxiv_2311_09515.weightTheta`, `Papers.arxiv_2311_09515.weightTheta_pos`.
- `Papers.arxiv_2311_09515.WeightedPlane`, `Papers.arxiv_2311_09515.weightedRho`,
  `Papers.arxiv_2311_09515.generalAffineMap`,
  `Papers.arxiv_2311_09515.weightedGeneralAffineMap`,
  `Papers.arxiv_2311_09515.generalFixedPoint`,
  `Papers.arxiv_2311_09515.lipConst_weightedGeneralAffineMap`.
- `Papers.arxiv_2311_09515.affineMap`, `Papers.arxiv_2311_09515.weightedAffineMap`,
  `Papers.arxiv_2311_09515.isHyperbolicIFS_weightedAffineMap`,
  `Papers.arxiv_2311_09515.fixedPoint`, `Papers.arxiv_2311_09515.affineMap_fixedPoint`,
  `Papers.arxiv_2311_09515.eq_fixedPoint_of_isFixedPt`.
- `Papers.arxiv_2311_09515.lipConst_weightedAffineMap`,
  `Papers.arxiv_2311_09515.lipConst_weightedAffineMap_lt_one`.
- `Papers.arxiv_2311_09515.affineFIF`, `Papers.arxiv_2311_09515.affineFIF_node`,
  `Papers.arxiv_2311_09515.graphAffineFIF`,
  `Papers.arxiv_2311_09515.toProd_image_attractor_eq_graphAffineFIF`.
- `Papers.arxiv_2311_09515.rhombus`, `Papers.arxiv_2311_09515.rhombusVertices`,
  `Papers.arxiv_2311_09515.sSup_snd_rhombus`, `Papers.arxiv_2311_09515.sInf_snd_rhombus`.

## Source correspondence

- `On_the_range_of_fractal_interpolation_functions.tex`:
  - Framework (Section 3): `coeffA`, `coeffB`, `coeffC`, `coeffE`, `weightTheta`, `weightedRho`,
    `affineMap`, `weightedAffineMap`, `affineFIF`, `affineFIF_node`,
    `toProd_image_attractor_eq_graphAffineFIF`
  - Fixed points of $f_k$: `fixedPoint`, `affineMap_fixedPoint`, `eq_fixedPoint_of_isFixedPt`
  - Proposition 3.1: `lipConst_weightedAffineMap`
  - Remark 3.1: `lipConst_weightedAffineMap_lt_one`
  - Remark 3.2 (`span`): `rhombus`, `rhombusVertices`, `sSup_snd_rhombus`, `sInf_snd_rhombus`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09515

section AffineFIFCoefficients

open Set
open scoped NNReal

variable {m : ℕ}

/-- Horizontal scaling coefficient $a_k = \frac{x_k - x_{k-1}}{x_n - x_0}$ for $k \in
\mathrm{Fin}\,(m + 2)$ ($n = m + 2$). -/
@[expose] noncomputable def coeffA (x : Fin (m + 3) → ℝ) (k : Fin (m + 2)) : ℝ :=
  (x k.succ - x k.castSucc) / (x (Fin.last (m + 2)) - x 0)

/-- Evaluation of `coeffA`. -/
lemma coeffA_apply (x : Fin (m + 3) → ℝ) (k : Fin (m + 2)) :
    coeffA x k = (x k.succ - x k.castSucc) / (x (Fin.last (m + 2)) - x 0) :=
  rfl

/-- Horizontal translation coefficient $b_k = \frac{x_n x_{k-1} - x_0 x_k}{x_n - x_0}$. -/
@[expose] noncomputable def coeffB (x : Fin (m + 3) → ℝ) (k : Fin (m + 2)) : ℝ :=
  (x (Fin.last (m + 2)) * x k.castSucc - x 0 * x k.succ) / (x (Fin.last (m + 2)) - x 0)

/-- Vertical shear coefficient $c_k = \frac{y_k - y_{k-1}}{x_n - x_0} - d_k \frac{y_n - y_0}{x_n -
x_0}$. -/
@[expose] noncomputable def coeffC (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (k : Fin (m + 2)) : ℝ :=
  (y k.succ - y k.castSucc) / (x (Fin.last (m + 2)) - x 0) -
    d k * (y (Fin.last (m + 2)) - y 0) / (x (Fin.last (m + 2)) - x 0)

/-- Evaluation of `coeffC`. -/
lemma coeffC_apply (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ) (k : Fin (m + 2)) :
    coeffC x y d k =
      (y k.succ - y k.castSucc) / (x (Fin.last (m + 2)) - x 0) -
        d k * (y (Fin.last (m + 2)) - y 0) / (x (Fin.last (m + 2)) - x 0) :=
  rfl

/-- Vertical translation coefficient $e_k = \frac{x_n y_{k-1} - x_0 y_k}{x_n - x_0} -
d_k \frac{x_n y_0 - x_0 y_n}{x_n - x_0}$. -/
@[expose] noncomputable def coeffE (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (k : Fin (m + 2)) : ℝ :=
  (x (Fin.last (m + 2)) * y k.castSucc - x 0 * y k.succ) / (x (Fin.last (m + 2)) - x 0) -
    d k * (x (Fin.last (m + 2)) * y 0 - x 0 * y (Fin.last (m + 2))) /
      (x (Fin.last (m + 2)) - x 0)

/-- Agreement of `coeffA` with `Dynamics.fifScaleCoeff`. -/
lemma coeffA_eq_fifScaleCoeff (x : Fin (m + 3) → ℝ) (k : Fin (m + 2)) :
    coeffA x k = Dynamics.fifScaleCoeff x k :=
  rfl

/-- Agreement of `coeffB` with `Dynamics.fifShiftCoeff` when $x_0 < x_{m+2}$. -/
lemma coeffB_eq_fifShiftCoeff {x : Fin (m + 3) → ℝ} (hx : StrictMono x) (k : Fin (m + 2)) :
    coeffB x k = Dynamics.fifShiftCoeff x k := by
  have hne : x (Fin.last (m + 2)) - x 0 ≠ 0 :=
    (sub_pos.mpr (hx (Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (Nat.succ_ne_zero (m + 1)))))).ne'
  rw [coeffB, Dynamics.fifShiftCoeff_apply, Dynamics.fifScaleCoeff_apply]
  field_simp [hne]
  ring

/-- Positivity $0 < a_k$ when $x$ is strictly increasing. -/
lemma coeffA_pos {x : Fin (m + 3) → ℝ} (hx : StrictMono x) (k : Fin (m + 2)) :
    0 < coeffA x k :=
  Dynamics.fifScaleCoeff_pos hx k

/-- Strict bound $a_k < 1$ when $x$ is strictly increasing on $m + 3 \ge 3$ nodes. -/
lemma coeffA_lt_one {x : Fin (m + 3) → ℝ} (hx : StrictMono x) (k : Fin (m + 2)) :
    coeffA x k < 1 := by
  have hden : 0 < x (Fin.last (m + 2)) - x 0 :=
    sub_pos.mpr (hx (Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (Nat.succ_ne_zero (m + 1)))))
  rw [coeffA, div_lt_one hden]
  have h0_le : x 0 ≤ x k.castSucc := hx.monotone (Fin.zero_le _)
  have hsucc_le : x k.succ ≤ x (Fin.last (m + 2)) := hx.monotone (Fin.le_last _)
  have hstrict : x 0 < x k.castSucc ∨ x k.succ < x (Fin.last (m + 2)) := by
    by_cases hk0 : k.castSucc = 0
    · right
      have hk_val : k.1 = 0 := by
        have h := congrArg Fin.val hk0
        simpa [Fin.val_castSucc] using h
      have hlt : k.succ < Fin.last (m + 2) := by
        rw [Fin.lt_def, Fin.val_succ, Fin.val_last]
        simp [hk_val]
      exact hx hlt
    · left
      exact hx (Fin.pos_iff_ne_zero.mpr hk0)
  rcases hstrict with h1 | h2 <;> linarith

/-- Metric weight $\theta$ equal to $1$ when $c_1 = \dots = c_n = 0$ and
$\frac{1 - \max_k a_k}{2 \max_k |c_k|}$ otherwise. -/
@[expose] noncomputable def weightTheta (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ) : ℝ :=
  if ∀ k : Fin (m + 2), coeffC x y d k = 0 then 1
  else
    (1 - Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦ coeffA x k) /
      (2 * Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦ |coeffC x y d k|)

/-- Definitional equality for `weightTheta`. -/
lemma weightTheta_def (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ) :
    weightTheta x y d =
      if ∀ k : Fin (m + 2), coeffC x y d k = 0 then 1
      else
        (1 - Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦ coeffA x k) /
          (2 * Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦ |coeffC x y d k|) :=
  rfl

/-- Positivity $0 < \theta$ whenever $x$ is strictly increasing. -/
theorem weightTheta_pos {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ) :
    0 < weightTheta x y d := by
  rw [weightTheta]
  split_ifs with hc
  · exact zero_lt_one
  · push Not at hc
    obtain ⟨k₀, hk₀⟩ := hc
    have hA_lt : (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦ coeffA x k) < 1 :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ coeffA_lt_one hx k
    have hC_pos :
        0 < Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦ |coeffC x y d k| :=
      lt_of_lt_of_le (abs_pos.mpr hk₀)
        (Finset.le_sup' (fun k : Fin (m + 2) ↦ |coeffC x y d k|) (Finset.mem_univ k₀))
    exact div_pos (sub_pos.mpr hA_lt) (mul_pos two_pos hC_pos)

/-- Strict horizontal-plus-shear bound $a_k + \theta |c_k| < 1$ for every $k$. -/
theorem coeffA_add_weightTheta_mul_abs_coeffC_lt_one {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ) (k : Fin (m + 2)) :
    coeffA x k + weightTheta x y d * |coeffC x y d k| < 1 := by
  rw [weightTheta]
  split_ifs with hc
  · rw [hc k, abs_zero, mul_zero, add_zero]
    exact coeffA_lt_one hx k
  · set Amax := Finset.univ.sup' Finset.univ_nonempty fun j : Fin (m + 2) ↦ coeffA x j
    set Cmax := Finset.univ.sup' Finset.univ_nonempty fun j : Fin (m + 2) ↦ |coeffC x y d j|
    have hA_le : coeffA x k ≤ Amax :=
      Finset.le_sup' (fun j : Fin (m + 2) ↦ coeffA x j) (Finset.mem_univ k)
    have hA_lt : Amax < 1 :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ coeffA_lt_one hx j
    have hC_le : |coeffC x y d k| ≤ Cmax :=
      Finset.le_sup' (fun j : Fin (m + 2) ↦ |coeffC x y d j|) (Finset.mem_univ k)
    push Not at hc
    obtain ⟨k₀, hk₀⟩ := hc
    have hC_pos : 0 < Cmax :=
      lt_of_lt_of_le (abs_pos.mpr hk₀)
        (Finset.le_sup' (fun j : Fin (m + 2) ↦ |coeffC x y d j|) (Finset.mem_univ k₀))
    have hterm : (1 - Amax) / (2 * Cmax) * |coeffC x y d k| ≤ (1 - Amax) / 2 := by
      have h1 : (1 - Amax) / (2 * Cmax) * |coeffC x y d k| ≤
          (1 - Amax) / (2 * Cmax) * Cmax :=
        mul_le_mul_of_nonneg_left hC_le (div_nonneg (by linarith) (by linarith))
      have h2 : (1 - Amax) / (2 * Cmax) * Cmax = (1 - Amax) / 2 := by
        field_simp [hC_pos.ne']
      linarith
    linarith

end AffineFIFCoefficients

section WeightedMetricAndMaps

open Set
open scoped NNReal

variable {m : ℕ}

/-- The plane $\mathbb{R}^2$ equipped with the $\theta$-weighted metric
$\rho((u_1, v_1), (u_2, v_2)) = |u_1 - u_2| + \theta |v_1 - v_2|$. -/
abbrev WeightedPlane (θ : ℝ) : Type :=
  Dynamics.WeightedSkewProd ℝ ℝ θ

/-- The $\theta$-weighted metric $\rho((u_1, v_1), (u_2, v_2)) = |u_1 - u_2| + \theta |v_1 - v_2|$
on $\mathbb{R}^2$. -/
@[expose] noncomputable def weightedRho (θ : ℝ) (p q : ℝ × ℝ) : ℝ :=
  |p.1 - q.1| + θ * |p.2 - q.2|

/-- Evaluation of `weightedRho`. -/
lemma weightedRho_apply (θ : ℝ) (p q : ℝ × ℝ) :
    weightedRho θ p q = |p.1 - q.1| + θ * |p.2 - q.2| :=
  rfl

/-- Self-distance under `weightedRho` is zero. -/
@[simp]
lemma weightedRho_self (θ : ℝ) (p : ℝ × ℝ) :
    weightedRho θ p p = 0 := by
  simp [weightedRho]

/-- Agreement of `weightedRho` with `Dynamics.weightedSkewDist`. -/
lemma weightedRho_eq_weightedSkewDist (θ : ℝ) (p q : ℝ × ℝ) :
    weightedRho θ p q = Dynamics.weightedSkewDist θ p q := by
  simp [weightedRho, Dynamics.weightedSkewDist_apply, Real.dist_eq]

/-- General planar shear-affine map $T(u, v) = (a u + b, c u + d v + e)$. -/
@[expose] def generalAffineMap (a b c d e : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (a * p.1 + b, c * p.1 + d * p.2 + e)

/-- Evaluation of `generalAffineMap`. -/
@[simp]
lemma generalAffineMap_apply (a b c d e : ℝ) (p : ℝ × ℝ) :
    generalAffineMap a b c d e p = (a * p.1 + b, c * p.1 + d * p.2 + e) :=
  rfl

/-- Lift of `generalAffineMap a b c d e` to `WeightedPlane θ`. -/
@[expose] def weightedGeneralAffineMap (θ a b c d e : ℝ) (u : WeightedPlane θ) :
    WeightedPlane θ :=
  Dynamics.WeightedSkewProd.ofProd (generalAffineMap a b c d e u.toProd)

/-- Fixed point $\left(\frac{b}{1 - a}, \frac{b c}{(1 - a)(1 - d)} + \frac{e}{1 - d}\right)$ of
`generalAffineMap a b c d e`. -/
@[expose] noncomputable def generalFixedPoint (a b c d e : ℝ) : ℝ × ℝ :=
  (b / (1 - a), b * c / ((1 - a) * (1 - d)) + e / (1 - d))

/-- Fixed-point equation for `generalAffineMap`. -/
theorem generalAffineMap_generalFixedPoint {a b c d e : ℝ} (ha : a ≠ 1) (hd : d ≠ 1) :
    generalAffineMap a b c d e (generalFixedPoint a b c d e) = generalFixedPoint a b c d e := by
  have ha' : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  have hd' : 1 - d ≠ 0 := sub_ne_zero.mpr hd.symm
  simp only [generalAffineMap, generalFixedPoint, Prod.mk.injEq]
  constructor
  · field_simp [ha']
    ring
  · field_simp [ha', hd']
    ring

/-- Uniqueness of the fixed point of `generalAffineMap`. -/
theorem eq_generalFixedPoint_of_isFixedPt {a b c d e : ℝ} (ha : a ≠ 1) (hd : d ≠ 1)
    {p : ℝ × ℝ} (hp : generalAffineMap a b c d e p = p) :
    p = generalFixedPoint a b c d e := by
  have ha' : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  have hd' : 1 - d ≠ 0 := sub_ne_zero.mpr hd.symm
  obtain ⟨hp1_eq, hp2_eq⟩ := Prod.mk.inj hp
  have hp1 : p.1 = b / (1 - a) := by
    rw [eq_div_iff ha']
    linarith
  have hp2 : p.2 = b * c / ((1 - a) * (1 - d)) + e / (1 - d) := by
    have h2 : (1 - d) * p.2 = c * p.1 + e := by linarith
    rw [hp1] at h2
    have h3 : (1 - d) * p.2 = (1 - d) * (b * c / ((1 - a) * (1 - d)) + e / (1 - d)) := by
      rw [h2]
      field_simp [ha', hd']
    exact mul_left_cancel₀ hd' h3
  exact Prod.ext hp1 hp2

/-- Lipschitz bound for `weightedGeneralAffineMap θ a b c d e` with factor
`max d (a + θ * |c|)`. -/
theorem lipschitzWith_weightedGeneralAffineMap {θ a b c d e : ℝ} (hθ : 0 < θ) (ha : 0 ≤ a)
    (hd : 0 ≤ d) :
    let : Fact (0 < θ) := ⟨hθ⟩
    LipschitzWith ⟨max d (a + θ * |c|), hd.trans (le_max_left _ _)⟩
      (weightedGeneralAffineMap θ a b c d e) := by
  let : Fact (0 < θ) := ⟨hθ⟩
  set L := max d (a + θ * |c|)
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  simp only [weightedGeneralAffineMap, Dynamics.WeightedSkewProd.dist_ofProd,
    Dynamics.weightedSkewDist_apply, generalAffineMap, Real.dist_eq]
  have h1 : |a * u.toProd.1 + b - (a * v.toProd.1 + b)| = a * |u.toProd.1 - v.toProd.1| := by
    have hsub : a * u.toProd.1 + b - (a * v.toProd.1 + b) = a * (u.toProd.1 - v.toProd.1) := by
      ring
    rw [hsub, abs_mul, abs_of_nonneg ha]
  have h2 : |c * u.toProd.1 + d * u.toProd.2 + e - (c * v.toProd.1 + d * v.toProd.2 + e)| ≤
      |c| * |u.toProd.1 - v.toProd.1| + d * |u.toProd.2 - v.toProd.2| := by
    have hsub : c * u.toProd.1 + d * u.toProd.2 + e - (c * v.toProd.1 + d * v.toProd.2 + e) =
        c * (u.toProd.1 - v.toProd.1) + d * (u.toProd.2 - v.toProd.2) := by ring
    rw [hsub]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hd])
  have hm1 : a + θ * |c| ≤ L := le_max_right _ _
  have hm2 : d ≤ L := le_max_left _ _
  calc |a * u.toProd.1 + b - (a * v.toProd.1 + b)| +
          θ * |c * u.toProd.1 + d * u.toProd.2 + e - (c * v.toProd.1 + d * v.toProd.2 + e)|
      ≤ a * |u.toProd.1 - v.toProd.1| +
          θ * (|c| * |u.toProd.1 - v.toProd.1| + d * |u.toProd.2 - v.toProd.2|) := by
        rw [h1]
        exact add_le_add_right (mul_le_mul_of_nonneg_left h2 hθ.le) _
    _ = (a + θ * |c|) * |u.toProd.1 - v.toProd.1| + d * (θ * |u.toProd.2 - v.toProd.2|) := by
        ring
    _ ≤ L * |u.toProd.1 - v.toProd.1| + L * (θ * |u.toProd.2 - v.toProd.2|) :=
        add_le_add (mul_le_mul_of_nonneg_right hm1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hm2 (mul_nonneg hθ.le (abs_nonneg _)))
    _ = L * (|u.toProd.1 - v.toProd.1| + θ * |u.toProd.2 - v.toProd.2|) := by ring

/-- Exact Lipschitz constant $\mathrm{Lip}(T) = \max\{d, a + \theta |c|\}$ for a general planar
shear-affine map $T(u, v) = (a u + b, c u + d v + e)$ with $a \ge 0$, $d \ge 0$, and $\theta > 0$
(Proposition 3.1). -/
theorem lipConst_weightedGeneralAffineMap {θ a b c d e : ℝ} (hθ : 0 < θ) (ha : 0 ≤ a)
    (hd : 0 ≤ d) :
    let : Fact (0 < θ) := ⟨hθ⟩
    lipConst (weightedGeneralAffineMap θ a b c d e) = max d (a + θ * |c|) := by
  let : Fact (0 < θ) := ⟨hθ⟩
  set L := max d (a + θ * |c|)
  have hL_nonneg : 0 ≤ L := hd.trans (le_max_left _ _)
  have hlipWith := lipschitzWith_weightedGeneralAffineMap (b := b) (c := c) (e := e) hθ ha hd
  dsimp only at hlipWith
  refine le_antisymm (lipConst_le_of_dist_le hL_nonneg fun u v ↦ hlipWith.dist_le_mul u v)
    (max_le ?_ ?_)
  · let u : WeightedPlane θ := Dynamics.WeightedSkewProd.ofProd (0, 1)
    let v : WeightedPlane θ := Dynamics.WeightedSkewProd.ofProd (0, 0)
    have hduv : dist u v = θ := by
      simp [u, v, Dynamics.WeightedSkewProd.dist_ofProd, Dynamics.weightedSkewDist_apply]
    have hdw : dist (weightedGeneralAffineMap θ a b c d e u)
        (weightedGeneralAffineMap θ a b c d e v) = θ * d := by
      simp only [u, v, weightedGeneralAffineMap, Dynamics.WeightedSkewProd.dist_ofProd,
        Dynamics.weightedSkewDist_apply, generalAffineMap, Real.dist_eq]
      have h1 : a * 0 + b - (a * 0 + b) = 0 := by ring
      have h2 : c * 0 + d * 1 + e - (c * 0 + d * 0 + e) = d := by ring
      rw [h1, h2, abs_zero, zero_add, abs_of_nonneg hd]
    have hmul := dist_le_lipConst_mul hlipWith u v
    rw [hdw, hduv] at hmul
    exact le_of_mul_le_mul_left (hmul.trans_eq (mul_comm _ _)) hθ
  · let u : WeightedPlane θ := Dynamics.WeightedSkewProd.ofProd (1, 0)
    let v : WeightedPlane θ := Dynamics.WeightedSkewProd.ofProd (0, 0)
    have hduv : dist u v = 1 := by
      simp [u, v, Dynamics.WeightedSkewProd.dist_ofProd, Dynamics.weightedSkewDist_apply]
    have hdw : dist (weightedGeneralAffineMap θ a b c d e u)
        (weightedGeneralAffineMap θ a b c d e v) = a + θ * |c| := by
      simp only [u, v, weightedGeneralAffineMap, Dynamics.WeightedSkewProd.dist_ofProd,
        Dynamics.weightedSkewDist_apply, generalAffineMap, Real.dist_eq]
      have h1 : a * 1 + b - (a * 0 + b) = a := by ring
      have h2 : c * 1 + d * 0 + e - (c * 0 + d * 0 + e) = c := by ring
      rw [h1, h2, abs_of_nonneg ha]
    have hmul := dist_le_lipConst_mul hlipWith u v
    rw [hdw, hduv, mul_one] at hmul
    exact hmul

/-- Affine planar map $f_k(u, v) = (a_k u + b_k, c_k u + d_k v + e_k)$. -/
@[expose] noncomputable def affineMap (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (k : Fin (m + 2)) (p : ℝ × ℝ) : ℝ × ℝ :=
  generalAffineMap (coeffA x k) (coeffB x k) (coeffC x y d k) (d k) (coeffE x y d k) p

/-- Evaluation of `affineMap`. -/
@[simp]
lemma affineMap_apply (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (k : Fin (m + 2)) (p : ℝ × ℝ) :
    affineMap x y d k p =
      (coeffA x k * p.1 + coeffB x k, coeffC x y d k * p.1 + d k * p.2 + coeffE x y d k) :=
  rfl

/-- Affine planar map $f_k$ lifted to `WeightedPlane (weightTheta x y d)`. -/
@[expose] noncomputable def weightedAffineMap (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (k : Fin (m + 2)) (u : WeightedPlane (weightTheta x y d)) :
    WeightedPlane (weightTheta x y d) :=
  weightedGeneralAffineMap (weightTheta x y d) (coeffA x k) (coeffB x k)
    (coeffC x y d k) (d k) (coeffE x y d k) u

/-- Agreement of `weightedAffineMap` with `Dynamics.rbWeightedSkewMap`. -/
lemma weightedAffineMap_eq_rbWeightedSkewMap {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ) (k : Fin (m + 2)) :
    weightedAffineMap x y d k =
      Dynamics.rbWeightedSkewMap (weightTheta x y d) (Dynamics.fifSubMap x k) (d k)
        (fun t ↦ coeffC x y d k * t + coeffE x y d k) := by
  ext u
  · simp [weightedAffineMap, weightedGeneralAffineMap, generalAffineMap,
      Dynamics.rbWeightedSkewMap_apply, Dynamics.rbSkewMap_apply,
      Dynamics.fifSubMap_apply, coeffA_eq_fifScaleCoeff, coeffB_eq_fifShiftCoeff hx]
  · simp [weightedAffineMap, weightedGeneralAffineMap, generalAffineMap,
      Dynamics.rbWeightedSkewMap_apply, Dynamics.rbSkewMap_apply, Dynamics.rbVerticalMap_apply]
    ring

/-- Exact fixed point $\gamma_k = \left(\frac{b_k}{1 - a_k}, \frac{b_k c_k}{(1 - a_k)(1 - d_k)} +
\frac{e_k}{1 - d_k}\right)$ of $f_k$. -/
@[expose] noncomputable def fixedPoint (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (k : Fin (m + 2)) : ℝ × ℝ :=
  generalFixedPoint (coeffA x k) (coeffB x k) (coeffC x y d k) (d k) (coeffE x y d k)

/-- Fixed-point verification $f_k(\gamma_k) = \gamma_k$. -/
theorem affineMap_fixedPoint {x : Fin (m + 3) → ℝ} (hx : StrictMono x) (y : Fin (m + 3) → ℝ)
    {d : Fin (m + 2) → ℝ} (hd_lt : ∀ k, d k < 1) (k : Fin (m + 2)) :
    affineMap x y d k (fixedPoint x y d k) = fixedPoint x y d k :=
  generalAffineMap_generalFixedPoint (coeffA_lt_one hx k).ne (hd_lt k).ne

/-- Uniqueness of the fixed point $\gamma_k$ of $f_k$. -/
theorem eq_fixedPoint_of_isFixedPt {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_lt : ∀ k, d k < 1)
    (k : Fin (m + 2)) {p : ℝ × ℝ} (hp : affineMap x y d k p = p) :
    p = fixedPoint x y d k :=
  eq_generalFixedPoint_of_isFixedPt (coeffA_lt_one hx k).ne (hd_lt k).ne hp

/-- Exact Lipschitz constant $\mathrm{Lip}(f_k) = \max\{d_k, a_k + \theta |c_k|\}$ with respect
to $\rho$ (Proposition 3.1). -/
theorem lipConst_weightedAffineMap {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (k : Fin (m + 2)) :
    let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
    lipConst (weightedAffineMap x y d k) =
      max (d k) (coeffA x k + weightTheta x y d * |coeffC x y d k|) :=
  lipConst_weightedGeneralAffineMap (weightTheta_pos hx y d) (coeffA_pos hx k).le (hd_nonneg k)

/-- Strict contractivity $\mathrm{Lip}(f_k) < 1$ for every $k$ (Remark 3.1). -/
theorem lipConst_weightedAffineMap_lt_one {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) (k : Fin (m + 2)) :
    let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
    lipConst (weightedAffineMap x y d k) < 1 := by
  dsimp only
  rw [lipConst_weightedAffineMap hx y hd_nonneg k]
  exact max_lt (hd_lt k) (coeffA_add_weightTheta_mul_abs_coeffC_lt_one hx y d k)

/-- The affine system $(f_k)_{k \in \mathrm{Fin}\,(m + 2)}$ is a hyperbolic IFS on
`WeightedPlane (weightTheta x y d)`. -/
theorem isHyperbolicIFS_weightedAffineMap {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) :
    let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
    Dynamics.IsHyperbolicIFS (weightedAffineMap x y d) := by
  dsimp only
  let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
  let fLip : Fin (m + 2) → ℝ≥0 := fun k ↦
    ⟨lipConst (weightedAffineMap x y d k), lipConst_nonneg _⟩
  refine ⟨Finset.univ.sup' Finset.univ_nonempty fLip, ?_, ?_⟩
  · rw [Finset.sup'_lt_iff Finset.univ_nonempty]
    intro k _
    have hlt := lipConst_weightedAffineMap_lt_one hx y hd_nonneg hd_lt k
    dsimp only at hlt
    exact Subtype.mk_lt_mk.mpr hlt
  · intro k
    have hlip := lipschitzWith_weightedGeneralAffineMap (b := coeffB x k) (c := coeffC x y d k)
      (e := coeffE x y d k) (weightTheta_pos hx y d) (coeffA_pos hx k).le (hd_nonneg k)
    dsimp only at hlip
    exact (lipschitzWith_lipConst hlip).weaken (Finset.le_sup' fLip (Finset.mem_univ k))

end WeightedMetricAndMaps

section AffineFIFExistenceAndRhombi

open Set
open scoped NNReal

variable {m : ℕ}

/-- Vertical contractivity $|d_k| < 1$ from $0 \le d_k < 1$. -/
lemma isRBVerticallyContractive_of_Ico {d : Fin (m + 2) → ℝ}
    (hd_nonneg : ∀ k, 0 ≤ d k) (hd_lt : ∀ k, d k < 1) :
    Dynamics.IsRBVerticallyContractive d := fun k ↦ by
  rw [abs_lt]
  exact ⟨by linarith [hd_nonneg k], hd_lt k⟩

/-- Endpoint join-up compatibility of the affine perturbations $V_k(t) = c_k t + e_k$. -/
lemma isFIFEndpointJoined_affine {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ) :
    Dynamics.IsFIFEndpointJoined x y d
      (fun k t ↦ coeffC x y d k * t + coeffE x y d k) := by
  have hne : x (Fin.last (m + 2)) - x 0 ≠ 0 :=
    (sub_pos.mpr (hx (Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (Nat.succ_ne_zero (m + 1)))))).ne'
  rw [Dynamics.isFIFEndpointJoined_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · simp only [coeffC, coeffE]
    field_simp [hne]
    ring
  · simp only [coeffC, coeffE]
    field_simp [hne]
    ring

/-- The unique continuous affine fractal interpolation function $f : \mathbb{R} \to \mathbb{R}$
interpolating $(x_0, y_0), \dots, (x_{m+2}, y_{m+2})$ with vertical scaling factors $d_k$. -/
@[expose] noncomputable def affineFIF {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) : ℝ → ℝ :=
  Dynamics.univariateFIF hx (isRBVerticallyContractive_of_Ico hd_nonneg hd_lt)
    (fun _ ↦ by fun_prop) (isFIFEndpointJoined_affine hx y d)

/-- Continuity of `affineFIF`. -/
theorem continuous_affineFIF {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) :
    Continuous (affineFIF hx y hd_nonneg hd_lt) :=
  Dynamics.continuous_univariateFIF hx (isRBVerticallyContractive_of_Ico hd_nonneg hd_lt)
    (fun _ ↦ by fun_prop) (isFIFEndpointJoined_affine hx y d)

/-- Interpolation property $f(x_k) = y_k$ for all $k \in \{0, \dots, m + 2\}$. -/
theorem affineFIF_node {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) (k : Fin (m + 3)) :
    affineFIF hx y hd_nonneg hd_lt (x k) = y k :=
  Dynamics.univariateFIF_node hx (isRBVerticallyContractive_of_Ico hd_nonneg hd_lt)
    (fun _ ↦ by fun_prop) (isFIFEndpointJoined_affine hx y d) k

/-- The planar graph $G_f = \{(t, f(t)) \mid t \in [x_0, x_{m+2}]\}$ of `affineFIF`. -/
@[expose] noncomputable def graphAffineFIF {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) : Set (ℝ × ℝ) :=
  (fun t : ℝ ↦ (t, affineFIF hx y hd_nonneg hd_lt t)) '' Icc (x 0) (x (Fin.last (m + 2)))

/-- Identification $G_f = \mathcal{A}_\mathcal{S}$ between the graph of `affineFIF` and the
projected attractor of `(weightedAffineMap x y d)` on `WeightedPlane (weightTheta x y d)`. -/
theorem toProd_image_attractor_eq_graphAffineFIF {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) :
    let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
    Dynamics.WeightedSkewProd.toProd ''
        ((isHyperbolicIFS_weightedAffineMap hx y hd_nonneg hd_lt).attractor :
          Set (WeightedPlane (weightTheta x y d))) =
      graphAffineFIF hx y hd_nonneg hd_lt := by
  let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
  exact Dynamics.toProd_image_attractor_eq_univariateFIFGraph hx
    (isRBVerticallyContractive_of_Ico hd_nonneg hd_lt) (fun _ ↦ by fun_prop)
    (isFIFEndpointJoined_affine hx y d)
    (fun k u ↦ congrFun (weightedAffineMap_eq_rbWeightedSkewMap hx y d k) u)
    (isHyperbolicIFS_weightedAffineMap hx y hd_nonneg hd_lt)

/-- The closed rhombus $R[(u_0, v_0), r] = \{(u, v) \in \mathbb{R}^2 \mid |u_0 - u| +
\theta |v_0 - v| \le r\}$ with center $(u_0, v_0)$ and radius $r$. -/
@[expose] def rhombus (θ : ℝ) (c : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |c.1 - p.1| + θ * |c.2 - p.2| ≤ r}

/-- Membership characterization for `rhombus`. -/
@[simp]
lemma mem_rhombus_iff {θ : ℝ} {c p : ℝ × ℝ} {r : ℝ} :
    p ∈ rhombus θ c r ↔ |c.1 - p.1| + θ * |c.2 - p.2| ≤ r :=
  Iff.rfl

/-- Identification of `rhombus θ c r` as the `toProd` image of the closed metric ball in
`WeightedPlane θ`. -/
theorem rhombus_eq_toProd_closedBall {θ : ℝ} (hθ : 0 < θ) (c : ℝ × ℝ) (r : ℝ) :
    let : Fact (0 < θ) := ⟨hθ⟩
    rhombus θ c r =
      Dynamics.WeightedSkewProd.toProd ''
        Metric.closedBall (Dynamics.WeightedSkewProd.ofProd c : WeightedPlane θ) r := by
  let : Fact (0 < θ) := ⟨hθ⟩
  ext p
  simp only [rhombus, mem_ofPred_eq, mem_image, Metric.mem_closedBall,
    Dynamics.WeightedSkewProd.dist_eq, Dynamics.weightedSkewDist_apply, Real.dist_eq]
  refine ⟨fun hp ↦ ⟨Dynamics.WeightedSkewProd.ofProd p, ?_, rfl⟩, ?_⟩
  · simpa [abs_sub_comm] using hp
  · rintro ⟨u, hu, rfl⟩
    simpa [abs_sub_comm] using hu

/-- The four rhombus vertices $V_1(x + r, y), V_2(x - r, y), V_3(x, y + r/\theta),
V_4(x, y - r/\theta)$. -/
@[expose] noncomputable def rhombusVertices (θ : ℝ) (c : ℝ × ℝ) (r : ℝ) : Fin 4 → ℝ × ℝ :=
  ![(c.1 + r, c.2), (c.1 - r, c.2), (c.1, c.2 + r / θ), (c.1, c.2 - r / θ)]

/-- All four vertices of $R[c, r]$ belong to $R[c, r]$ when $\theta > 0$ and $r \ge 0$. -/
theorem rhombusVertices_mem_rhombus {θ : ℝ} (hθ : 0 < θ) {r : ℝ} (hr : 0 ≤ r) (c : ℝ × ℝ)
    (i : Fin 4) :
    rhombusVertices θ c r i ∈ rhombus θ c r := by
  fin_cases i <;> simp [rhombusVertices, rhombus, abs_of_nonneg hr,
    abs_of_nonneg (div_nonneg hr hθ.le), mul_div_cancel₀ _ hθ.ne']

/-- Maximum second coordinate on $R[(x, y), r]$ equals $y + r / \theta$. -/
theorem sSup_snd_rhombus {θ : ℝ} (hθ : 0 < θ) {r : ℝ} (hr : 0 ≤ r) (c : ℝ × ℝ) :
    sSup {v : ℝ | ∃ u : ℝ, (u, v) ∈ rhombus θ c r} = c.2 + r / θ := by
  set S := {v : ℝ | ∃ u : ℝ, (u, v) ∈ rhombus θ c r}
  have hmem : c.2 + r / θ ∈ S := ⟨c.1, rhombusVertices_mem_rhombus hθ hr c 2⟩
  refine le_antisymm ?_ (le_csSup ⟨c.2 + r / θ, ?_⟩ hmem)
  · refine csSup_le ⟨c.2 + r / θ, hmem⟩ ?_
    rintro v ⟨u, huv⟩
    simp only [rhombus, mem_ofPred_eq] at huv
    have hv : θ * |c.2 - v| ≤ r := by linarith [abs_nonneg (c.1 - u)]
    have habs : |v - c.2| ≤ r / θ := by
      rw [abs_sub_comm, le_div_iff₀ hθ]
      linarith
    linarith [(abs_le.mp habs).2]
  · rintro v ⟨u, huv⟩
    simp only [rhombus, mem_ofPred_eq] at huv
    have hv : θ * |c.2 - v| ≤ r := by linarith [abs_nonneg (c.1 - u)]
    have habs : |v - c.2| ≤ r / θ := by
      rw [abs_sub_comm, le_div_iff₀ hθ]
      linarith
    linarith [(abs_le.mp habs).2]

/-- Minimum second coordinate on $R[(x, y), r]$ equals $y - r / \theta$. -/
theorem sInf_snd_rhombus {θ : ℝ} (hθ : 0 < θ) {r : ℝ} (hr : 0 ≤ r) (c : ℝ × ℝ) :
    sInf {v : ℝ | ∃ u : ℝ, (u, v) ∈ rhombus θ c r} = c.2 - r / θ := by
  set S := {v : ℝ | ∃ u : ℝ, (u, v) ∈ rhombus θ c r}
  have hmem : c.2 - r / θ ∈ S := ⟨c.1, rhombusVertices_mem_rhombus hθ hr c 3⟩
  refine le_antisymm (csInf_le ⟨c.2 - r / θ, ?_⟩ hmem) ?_
  · rintro v ⟨u, huv⟩
    simp only [rhombus, mem_ofPred_eq] at huv
    have hv : θ * |c.2 - v| ≤ r := by linarith [abs_nonneg (c.1 - u)]
    have habs : |v - c.2| ≤ r / θ := by
      rw [abs_sub_comm, le_div_iff₀ hθ]
      linarith
    linarith [(abs_le.mp habs).1]
  · refine le_csInf ⟨c.2 - r / θ, hmem⟩ ?_
    rintro v ⟨u, huv⟩
    simp only [rhombus, mem_ofPred_eq] at huv
    have hv : θ * |c.2 - v| ≤ r := by linarith [abs_nonneg (c.1 - u)]
    have habs : |v - c.2| ≤ r / θ := by
      rw [abs_sub_comm, le_div_iff₀ hθ]
      linarith
    linarith [(abs_le.mp habs).1]

end AffineFIFExistenceAndRhombi

end Papers.arxiv_2311_09515

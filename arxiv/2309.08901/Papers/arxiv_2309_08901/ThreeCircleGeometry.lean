module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Te Ba, Chao Zheng, "Combinatorial curvature
   flows for generalized hyperbolic circle packings", arXiv:2309.08901,
   https://arxiv.org/abs/2309.08901. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DiscreteConformal.HyperbolicTriangle
public import PaperLib.Geometry.Hyperbolic.GeneralizedTriangle
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Generalized Hyperbolic Three-Circle Geometry in $\mathbb{H}^2 \subset \mathbb{R}^{2,1}$

This module formalizes the geometric theory of generalized hyperbolic circles and mutually
externally tangent three-circle configurations in the hyperboloid model
$\mathbb{H}^2 \subset \mathbb{R}^{2,1}$ for Te Ba and Chao Zheng, *Combinatorial curvature flows
for generalized hyperbolic circle packings* (`arXiv:2309.08901v1`), proved in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2309_08901.arccoth`, `Papers.arxiv_2309_08901.arccoth_pos`,
  `Papers.arxiv_2309_08901.cosh_arccoth`, `Papers.arxiv_2309_08901.sinh_arccoth`: inverse
  hyperbolic cotangent $\mathrm{arccoth}(x) = \mathrm{artanh}(x^{-1})$ and hyperbolic identities.
- `Papers.arxiv_2309_08901.GenHypCircle`, `Papers.arxiv_2309_08901.AreExternallyTangent`,
  `Papers.arxiv_2309_08901.tangencyPoint`,
  `Papers.arxiv_2309_08901.inter_disk_eq_singleton_tangencyPoint`: generalized hyperbolic circles
  across all three regimes ($k > 1$, $k = 1$, $0 < k < 1$), external tangency, unique tangency
  points, and center/axis distance formulas.
- `Papers.arxiv_2309_08901.ThreeCircleConfig`,
  `Papers.arxiv_2309_08901.exists_threeCircleConfig`,
  `Papers.arxiv_2309_08901.ThreeCircleConfig.congruent`: existence and $O^+(2,1)$ uniqueness
  up to congruence of mutually externally tangent three-circle configurations in $\mathbb{H}^2$.

## Source correspondence

Read against `paper_0915.tex`:
- Section 1.2 (lines 150–191): generalized hyperbolic circle packing edge lengths across hypercycles
  ($k < 1$), horocycles ($k = 1$), and circles ($k > 1$), and three-circle configurations
  $\Omega_{ijk}$.

## Formalization Notes

None in the three-circle geometry section.
-/

@[expose] public section

open Filter Real Set TauCeti.Hyperboloid
open scoped Topology

namespace Papers.arxiv_2309_08901

/-! ### Inverse hyperbolic cotangent `arccoth` -/

/-- Inverse hyperbolic cotangent $\mathrm{arccoth}(x) = \mathrm{artanh}(x^{-1})$. -/
noncomputable def arccoth (x : ℝ) : ℝ :=
  Real.artanh x⁻¹

/-- Definitional unfolding of `arccoth`. -/
lemma arccoth_def (x : ℝ) : arccoth x = Real.artanh x⁻¹ := rfl

/-- Positivity of $\mathrm{arccoth}(x)$ for $x > 1$. -/
lemma arccoth_pos {x : ℝ} (hx : 1 < x) : 0 < arccoth x := by
  rw [arccoth_def]
  exact Real.artanh_pos ⟨inv_pos.mpr (zero_lt_one.trans hx), inv_lt_one_of_one_lt₀ hx⟩

/-- Hyperbolic cosine of $\mathrm{arccoth}(x)$ for $x > 1$. -/
lemma cosh_arccoth {x : ℝ} (hx : 1 < x) :
    Real.cosh (arccoth x) = x / Real.sqrt (x ^ 2 - 1) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hx_inv : x⁻¹ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [inv_pos.mpr hx0], inv_lt_one_of_one_lt₀ hx⟩
  rw [arccoth_def, Real.cosh_artanh hx_inv]
  have hsq : 1 - (x⁻¹) ^ 2 = (x ^ 2 - 1) / x ^ 2 := by field_simp
  rw [hsq, Real.sqrt_div (by nlinarith), Real.sqrt_sq hx0.le]
  field_simp

/-- Hyperbolic sine of $\mathrm{arccoth}(x)$ for $x > 1$. -/
lemma sinh_arccoth {x : ℝ} (hx : 1 < x) :
    Real.sinh (arccoth x) = 1 / Real.sqrt (x ^ 2 - 1) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hx_inv : x⁻¹ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [inv_pos.mpr hx0], inv_lt_one_of_one_lt₀ hx⟩
  rw [arccoth_def, Real.sinh_artanh hx_inv]
  have hsq : 1 - (x⁻¹) ^ 2 = (x ^ 2 - 1) / x ^ 2 := by field_simp
  rw [hsq, Real.sqrt_div (by nlinarith), Real.sqrt_sq hx0.le]
  have hsqrt_ne : Real.sqrt (x ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  field_simp

private lemma cosh_artanh_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.cosh (Real.artanh x) = 1 / Real.sqrt (1 - x ^ 2) :=
  Real.cosh_artanh ⟨by linarith, hx1⟩

private lemma sinh_artanh_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.sinh (Real.artanh x) = x / Real.sqrt (1 - x ^ 2) :=
  Real.sinh_artanh ⟨by linarith, hx1⟩

/-! ### Generalized hyperbolic circles in $\mathbb{H}^2 \subset \mathbb{R}^{2,1}$ -/

private lemma one_le_neg_minkowskiInner {x y : Minkowski21}
    (hx : x ∈ hyperbolicPlane) (hy : y ∈ hyperbolicPlane) :
    1 ≤ -minkowskiInner x y := by
  rcases hx with ⟨hx_norm, hx_pos⟩
  rcases hy with ⟨hy_norm, hy_pos⟩
  simp only [minkowskiInner_def] at hx_norm hy_norm ⊢
  have hsq : (x 0 * y 0) ^ 2 =
      (1 + x 1 ^ 2 + x 2 ^ 2) * (1 + y 1 ^ 2 + y 2 ^ 2) := by nlinarith
  have hcauchy : (1 + x 1 * y 1 + x 2 * y 2) ^ 2 ≤ (x 0 * y 0) ^ 2 := by
    rw [hsq]
    nlinarith [sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2),
      sq_nonneg (x 1 * y 2 - x 2 * y 1)]
  have hxy0 : 0 < x 0 * y 0 := mul_pos hx_pos hy_pos
  nlinarith [sq_nonneg (x 0 * y 0 - (1 + x 1 * y 1 + x 2 * y 2))]

private lemma neg_minkowskiInner_eq_one_iff {x y : Minkowski21}
    (hx : x ∈ hyperbolicPlane) (hy : y ∈ hyperbolicPlane) :
    -minkowskiInner x y = 1 ↔ x = y := by
  constructor
  · intro hxy
    have hdiff : minkowskiInner (x - y) (x - y) = 0 := by
      rw [minkowskiInner_sub_left, minkowskiInner_sub_right, minkowskiInner_sub_right,
        minkowskiInner_comm y x, hx.1, hy.1]
      linarith
    rcases hx with ⟨hx_norm, hx_pos⟩
    rcases hy with ⟨hy_norm, hy_pos⟩
    simp only [minkowskiInner_def, Pi.sub_apply] at hx_norm hy_norm hxy hdiff
    have h0 : x 0 * y 0 = 1 + x 1 * y 1 + x 2 * y 2 := by linarith
    have hsq : (x 0 * y 0) ^ 2 =
        (1 + x 1 ^ 2 + x 2 ^ 2) * (1 + y 1 ^ 2 + y 2 ^ 2) := by
      have hx0sq : x 0 ^ 2 = 1 + x 1 ^ 2 + x 2 ^ 2 := by linarith
      have hy0sq : y 0 ^ 2 = 1 + y 1 ^ 2 + y 2 ^ 2 := by linarith
      calc (x 0 * y 0) ^ 2 = x 0 ^ 2 * y 0 ^ 2 := by ring
        _ = (1 + x 1 ^ 2 + x 2 ^ 2) * (1 + y 1 ^ 2 + y 2 ^ 2) := by rw [hx0sq, hy0sq]
    have h12 : (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 1 * y 2 - x 2 * y 1) ^ 2 = 0 := by
      have hsq2 : (x 0 * y 0) ^ 2 = (1 + x 1 * y 1 + x 2 * y 2) ^ 2 := by rw [h0]
      linarith [hsq, hsq2, show (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 1 * y 2 - x 2 * y 1) ^ 2 =
        (1 + x 1 ^ 2 + x 2 ^ 2) * (1 + y 1 ^ 2 + y 2 ^ 2) -
          (1 + x 1 * y 1 + x 2 * y 2) ^ 2 by ring]
    have hx1 : x 1 = y 1 := by
      have hle : (x 1 - y 1) ^ 2 ≤ 0 := by
        linarith [sq_nonneg (x 2 - y 2), sq_nonneg (x 1 * y 2 - x 2 * y 1)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    have hx2 : x 2 = y 2 := by
      have hle : (x 2 - y 2) ^ 2 ≤ 0 := by
        linarith [sq_nonneg (x 1 - y 1), sq_nonneg (x 1 * y 2 - x 2 * y 1)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    have hx0 : x 0 = y 0 := by
      have hdiff0 : (x 0 - y 0) * (x 0 + y 0) = 0 := by
        have hx0sq : x 0 ^ 2 = 1 + x 1 ^ 2 + x 2 ^ 2 := by linarith
        have hy0sq : y 0 ^ 2 = 1 + y 1 ^ 2 + y 2 ^ 2 := by linarith
        rw [hx1, hx2] at hx0sq
        linarith [show (x 0 - y 0) * (x 0 + y 0) = x 0 ^ 2 - y 0 ^ 2 by ring]
      have hpos : x 0 + y 0 ≠ 0 := (add_pos hx_pos hy_pos).ne'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_right hpos)
    ext i
    fin_cases i <;> assumption
  · rintro rfl
    rw [hx.1]; norm_num

private lemma lorentz_preserves_sheet {A : Minkowski21 → Minkowski21}
    (hA : ∀ x y, minkowskiInner (A x) (A y) = minkowskiInner x y)
    {x z : Minkowski21} (hx : x ∈ hyperbolicPlane) (hz : z ∈ hyperbolicPlane)
    (hAz : A z ∈ hyperbolicPlane) :
    A x ∈ hyperbolicPlane := by
  have hnorm : minkowskiInner (A x) (A x) = -1 := by rw [hA, hx.1]
  refine ⟨hnorm, ?_⟩
  by_contra h_nonpos
  push Not at h_nonpos
  have hne : (A x) 0 ≠ 0 := fun h0 ↦ by rw [minkowskiInner_def, h0] at hnorm; nlinarith
  have hlt : (A x) 0 < 0 := lt_of_le_of_ne h_nonpos hne
  have hneg : -A x ∈ hyperbolicPlane :=
    ⟨by rw [minkowskiInner_neg_left, minkowskiInner_neg_right, neg_neg, hnorm],
     by simp only [Pi.neg_apply]; linarith⟩
  have h1 := one_le_neg_minkowskiInner hneg hAz
  rw [minkowskiInner_neg_left, neg_neg, hA] at h1
  linarith [one_le_neg_minkowskiInner hx hz]

private lemma minkowskiInner_sum3_right (v : Minkowski21) (c : Fin 3 → ℝ)
    (e : Fin 3 → Minkowski21) :
    minkowskiInner v (∑ i : Fin 3, c i • e i) =
      c 0 * minkowskiInner v (e 0) + c 1 * minkowskiInner v (e 1) +
        c 2 * minkowskiInner v (e 2) := by
  rw [Fin.sum_univ_three, minkowskiInner_add_right, minkowskiInner_add_right,
    minkowskiInner_smul_right, minkowskiInner_smul_right, minkowskiInner_smul_right]

/-- A **generalized hyperbolic circle** of geodesic curvature $\mathrm{curv} > 0$ in the
hyperboloid model $\mathbb{H}^2 \subset \mathbb{R}^{2,1}$, represented by a covector
$u \in \mathbb{R}^{2,1}$ with $\langle u, u \rangle = 1 - \mathrm{curv}^2$ whose locus
$\{x \in \mathbb{H}^2 : -\langle x, u \rangle = \mathrm{curv}\}$ is nonempty. This unifies
ordinary hyperbolic circles ($\mathrm{curv} > 1$), horocycles ($\mathrm{curv} = 1$), and
hypercycles ($0 < \mathrm{curv} < 1$). -/
structure GenHypCircle where
  /-- Geodesic curvature $k > 0$ of the generalized hyperbolic circle. -/
  curv : ℝ
  /-- Defining Minkowski covector $u \in \mathbb{R}^{2,1}$. -/
  covec : Minkowski21
  /-- Strict positivity of the geodesic curvature. -/
  curv_pos : 0 < curv
  /-- Normalization $\langle u, u \rangle = 1 - k^2$. -/
  norm_covec : minkowskiInner covec covec = 1 - curv ^ 2
  /-- Nonemptiness of the circle locus on the upper hyperboloid sheet $\mathbb{H}^2$. -/
  locus_nonempty : ∃ x ∈ hyperbolicPlane, -minkowskiInner x covec = curv

/-- The curve locus $\{x \in \mathbb{H}^2 : -\langle x, u \rangle = k\}$ of a generalized
hyperbolic circle. -/
def GenHypCircle.locus (C : GenHypCircle) : Set Minkowski21 :=
  {x ∈ hyperbolicPlane | -minkowskiInner x C.covec = C.curv}

/-- The closed generalized disk $\{x \in \mathbb{H}^2 : -\langle x, u \rangle \le k\}$ bounded by
a generalized hyperbolic circle. -/
def GenHypCircle.disk (C : GenHypCircle) : Set Minkowski21 :=
  {x ∈ hyperbolicPlane | -minkowskiInner x C.covec ≤ C.curv}

/-- Membership characterization for `GenHypCircle.locus`. -/
@[simp, grind =]
lemma GenHypCircle.mem_locus_iff {C : GenHypCircle} {x : Minkowski21} :
    x ∈ C.locus ↔ x ∈ hyperbolicPlane ∧ -minkowskiInner x C.covec = C.curv := Iff.rfl

/-- Membership characterization for `GenHypCircle.disk`. -/
@[simp, grind =]
lemma GenHypCircle.mem_disk_iff {C : GenHypCircle} {x : Minkowski21} :
    x ∈ C.disk ↔ x ∈ hyperbolicPlane ∧ -minkowskiInner x C.covec ≤ C.curv := Iff.rfl

/-- Every point on the locus of a generalized hyperbolic circle lies in its disk. -/
lemma GenHypCircle.locus_subset_disk (C : GenHypCircle) : C.locus ⊆ C.disk :=
  fun _ hx ↦ ⟨hx.1, hx.2.le⟩

/-- The hyperbolic center $(k^2 - 1)^{-1/2} u \in \mathbb{H}^2$ of a generalized hyperbolic circle
in the ordinary circle regime $k > 1$. -/
noncomputable def circleCenter (C : GenHypCircle) : Minkowski21 :=
  (Real.sqrt (C.curv ^ 2 - 1))⁻¹ • C.covec

/-- Definitional unfolding of `circleCenter`. -/
lemma circleCenter_def (C : GenHypCircle) :
    circleCenter C = (Real.sqrt (C.curv ^ 2 - 1))⁻¹ • C.covec := rfl

/-- The outward unit space-like normal $(1 - k^2)^{-1/2} u \in \mathbb{R}^{2,1}$ to the base
geodesic axis of a generalized hyperbolic circle in the hypercycle regime $0 < k < 1$. -/
noncomputable def hypercycleNormal (C : GenHypCircle) : Minkowski21 :=
  (Real.sqrt (1 - C.curv ^ 2))⁻¹ • C.covec

/-- Definitional unfolding of `hypercycleNormal`. -/
lemma hypercycleNormal_def (C : GenHypCircle) :
    hypercycleNormal C = (Real.sqrt (1 - C.curv ^ 2))⁻¹ • C.covec := rfl

/-- When $k > 1$, `circleCenter C` lies on the upper hyperboloid sheet $\mathbb{H}^2$. -/
lemma circleCenter_mem_hyperbolicPlane {C : GenHypCircle} (hC : 1 < C.curv) :
    circleCenter C ∈ hyperbolicPlane := by
  have hsq_pos : 0 < C.curv ^ 2 - 1 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (C.curv ^ 2 - 1) := Real.sqrt_pos.mpr hsq_pos
  have hnorm : minkowskiInner (circleCenter C) (circleCenter C) = -1 := by
    rw [circleCenter_def, minkowskiInner_smul_left, minkowskiInner_smul_right, C.norm_covec]
    have hsq : Real.sqrt (C.curv ^ 2 - 1) ^ 2 = C.curv ^ 2 - 1 := Real.sq_sqrt hsq_pos.le
    have hne : Real.sqrt (C.curv ^ 2 - 1) ≠ 0 := hsqrt_pos.ne'
    field_simp; linarith
  refine ⟨hnorm, ?_⟩
  rcases C.locus_nonempty with ⟨x, hx_hyp, hx_eq⟩
  have hinner : -minkowskiInner x (circleCenter C) = C.curv / Real.sqrt (C.curv ^ 2 - 1) := by
    rw [circleCenter_def, minkowskiInner_smul_right]
    calc -((Real.sqrt (C.curv ^ 2 - 1))⁻¹ * minkowskiInner x C.covec)
        = (Real.sqrt (C.curv ^ 2 - 1))⁻¹ * (-minkowskiInner x C.covec) := by ring
      _ = C.curv / Real.sqrt (C.curv ^ 2 - 1) := by rw [hx_eq]; ring
  by_contra h_nonpos
  push Not at h_nonpos
  have hc0_ne : (circleCenter C) 0 ≠ 0 := fun h0 ↦ by
    rw [minkowskiInner_def, h0] at hnorm; nlinarith
  have hc0_neg : (circleCenter C) 0 < 0 := lt_of_le_of_ne h_nonpos hc0_ne
  have hneg_mem : -circleCenter C ∈ hyperbolicPlane :=
    ⟨by rw [minkowskiInner_neg_left, minkowskiInner_neg_right, neg_neg, hnorm],
     by simp only [Pi.neg_apply]; linarith⟩
  have hge := one_le_neg_minkowskiInner hx_hyp hneg_mem
  rw [minkowskiInner_neg_right, neg_neg] at hge
  linarith [div_pos C.curv_pos hsqrt_pos]

/-- Ordinary-circle regime ($k > 1$): the locus of `C` is the hyperbolic circle centered at
`circleCenter C` of hyperbolic radius $\mathrm{arccoth}(k)$. -/
theorem mem_locus_iff_gt_one {C : GenHypCircle} (hC : 1 < C.curv) {x : Minkowski21} :
    x ∈ C.locus ↔
      x ∈ hyperbolicPlane ∧ -minkowskiInner x (circleCenter C) = Real.cosh (arccoth C.curv) := by
  have hsq_pos : 0 < C.curv ^ 2 - 1 := by nlinarith
  have hsqrt_ne : Real.sqrt (C.curv ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  rw [GenHypCircle.mem_locus_iff, cosh_arccoth hC, circleCenter_def, minkowskiInner_smul_right]
  refine and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

/-- Horocycle regime ($k = 1$): the defining covector is future-pointing null
($\langle u, u \rangle = 0$ and $u_0 > 0$). -/
theorem covec_null_of_curv_eq_one {C : GenHypCircle} (hC : C.curv = 1) :
    minkowskiInner C.covec C.covec = 0 ∧ 0 < C.covec 0 := by
  have hnorm : minkowskiInner C.covec C.covec = 0 := by rw [C.norm_covec, hC]; norm_num
  refine ⟨hnorm, ?_⟩
  rcases C.locus_nonempty with ⟨x, ⟨hx_norm, hx_pos⟩, hx_eq⟩
  rw [hC] at hx_eq
  simp only [minkowskiInner_def] at hnorm hx_norm hx_eq
  have hu0_ne : C.covec 0 ≠ 0 := by
    intro h0
    rw [h0] at hnorm hx_eq
    have hu1 : C.covec 1 = 0 := by nlinarith
    have hu2 : C.covec 2 = 0 := by nlinarith
    rw [hu1, hu2] at hx_eq; linarith
  by_contra h_nonpos
  push Not at h_nonpos
  have hu0_neg : C.covec 0 < 0 := lt_of_le_of_ne h_nonpos hu0_ne
  have hprod_neg : x 0 * C.covec 0 < 0 := mul_neg_of_pos_of_neg hx_pos hu0_neg
  have hcs : (x 1 * C.covec 1 + x 2 * C.covec 2) ^ 2 ≤
      (x 1 ^ 2 + x 2 ^ 2) * (C.covec 1 ^ 2 + C.covec 2 ^ 2) := by
    nlinarith [sq_nonneg (x 1 * C.covec 2 - x 2 * C.covec 1)]
  have h1 : x 1 * C.covec 1 + x 2 * C.covec 2 = x 0 * C.covec 0 - 1 := by linarith
  nlinarith

/-- When $k < 1$, `hypercycleNormal C` is a unit space-like vector in $\mathbb{R}^{2,1}$. -/
lemma isSpacelikeUnit21_hypercycleNormal {C : GenHypCircle} (hC : C.curv < 1) :
    IsSpacelikeUnit21 (hypercycleNormal C) := by
  have h0 : 0 < C.curv := C.curv_pos
  have hsq_pos : 0 < 1 - C.curv ^ 2 := by nlinarith
  have hsqrt_ne : Real.sqrt (1 - C.curv ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  rw [isSpacelikeUnit21_iff, hypercycleNormal_def, minkowskiInner_smul_left,
    minkowskiInner_smul_right, C.norm_covec]
  have hsq : Real.sqrt (1 - C.curv ^ 2) ^ 2 = 1 - C.curv ^ 2 := Real.sq_sqrt hsq_pos.le
  field_simp; linarith

/-- Hypercycle regime ($0 < k < 1$): the locus of `C` is the equidistant curve at signed distance
$\mathrm{artanh}(k)$ from the geodesic orthogonal to `hypercycleNormal C`. -/
theorem mem_locus_iff_lt_one {C : GenHypCircle} (hC : C.curv < 1) {x : Minkowski21} :
    x ∈ C.locus ↔
      x ∈ hyperbolicPlane ∧
        -minkowskiInner x (hypercycleNormal C) = Real.sinh (Real.artanh C.curv) := by
  have h0 : 0 < C.curv := C.curv_pos
  have hsq_pos : 0 < 1 - C.curv ^ 2 := by nlinarith
  have hsqrt_ne : Real.sqrt (1 - C.curv ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  rw [GenHypCircle.mem_locus_iff, sinh_artanh_of_mem_Ioo h0 hC, hypercycleNormal_def,
    minkowskiInner_smul_right]
  refine and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

/-! ### External tangency, unique tangency point, and center/axis distance formulas -/

/-- The point of tangency $(k_1 + k_2)^{-1}(u_1 + u_2)$ of two generalized hyperbolic circles. -/
noncomputable def tangencyPoint (C₁ C₂ : GenHypCircle) : Minkowski21 :=
  (C₁.curv + C₂.curv)⁻¹ • (C₁.covec + C₂.covec)

/-- Definitional unfolding of `tangencyPoint`. -/
lemma tangencyPoint_def (C₁ C₂ : GenHypCircle) :
    tangencyPoint C₁ C₂ = (C₁.curv + C₂.curv)⁻¹ • (C₁.covec + C₂.covec) := rfl

/-- Symmetry of `tangencyPoint`. -/
lemma tangencyPoint_comm (C₁ C₂ : GenHypCircle) :
    tangencyPoint C₁ C₂ = tangencyPoint C₂ C₁ := by
  rw [tangencyPoint_def, tangencyPoint_def, add_comm C₁.curv, add_comm C₁.covec]

/-- Two generalized hyperbolic circles $C_1, C_2$ are **externally tangent** in $\mathbb{H}^2$ if
their covectors satisfy $\langle u_1, u_2 \rangle = -(1 + k_1 k_2)$ and `tangencyPoint C₁ C₂` lies
on the upper sheet $\mathbb{H}^2$ (`0 < (C₁.covec + C₂.covec) 0`, excluding the opposite-sheet
hypercycle pair when $k_1, k_2 < 1$). -/
def AreExternallyTangent (C₁ C₂ : GenHypCircle) : Prop :=
  minkowskiInner C₁.covec C₂.covec = -(1 + C₁.curv * C₂.curv) ∧
    0 < (C₁.covec + C₂.covec) 0

/-- Definitional unfolding of `AreExternallyTangent`. -/
lemma areExternallyTangent_def (C₁ C₂ : GenHypCircle) :
    AreExternallyTangent C₁ C₂ =
      (minkowskiInner C₁.covec C₂.covec = -(1 + C₁.curv * C₂.curv) ∧
        0 < (C₁.covec + C₂.covec) 0) := rfl

/-- Unfolding equivalence for `AreExternallyTangent`. -/
@[simp, grind =]
lemma areExternallyTangent_iff {C₁ C₂ : GenHypCircle} :
    AreExternallyTangent C₁ C₂ ↔
      minkowskiInner C₁.covec C₂.covec = -(1 + C₁.curv * C₂.curv) ∧
        0 < (C₁.covec + C₂.covec) 0 := Iff.rfl

/-- Symmetry of `AreExternallyTangent`. -/
lemma AreExternallyTangent.symm {C₁ C₂ : GenHypCircle} (h : AreExternallyTangent C₁ C₂) :
    AreExternallyTangent C₂ C₁ :=
  ⟨by rw [minkowskiInner_comm, h.1, mul_comm], by rw [add_comm]; exact h.2⟩

/-- Whenever $k_1 \ge 1$, the Gram identity $\langle u_1, u_2 \rangle = -(1 + k_1 k_2)$
automatically forces `0 < (C₁.covec + C₂.covec) 0`, hence `AreExternallyTangent C₁ C₂`. -/
lemma areExternallyTangent_of_one_le_left {C₁ C₂ : GenHypCircle} (h₁ : 1 ≤ C₁.curv)
    (hinner : minkowskiInner C₁.covec C₂.covec = -(1 + C₁.curv * C₂.curv)) :
    AreExternallyTangent C₁ C₂ := by
  refine ⟨hinner, ?_⟩
  have hk_pos : 0 < C₁.curv + C₂.curv := add_pos C₁.curv_pos C₂.curv_pos
  have hk_ne : C₁.curv + C₂.curv ≠ 0 := hk_pos.ne'
  let p := tangencyPoint C₁ C₂
  have hp_norm : minkowskiInner p p = -1 := by
    dsimp only [p]
    rw [tangencyPoint_def, minkowskiInner_smul_left, minkowskiInner_smul_right,
      minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right,
      minkowskiInner_comm C₂.covec C₁.covec, C₁.norm_covec, C₂.norm_covec, hinner]
    field_simp; ring
  have hp_u₁ : -minkowskiInner p C₁.covec = C₁.curv := by
    dsimp only [p]
    rw [tangencyPoint_def, minkowskiInner_smul_left, minkowskiInner_add_left,
      minkowskiInner_comm C₂.covec C₁.covec, C₁.norm_covec, hinner]
    field_simp; ring
  have hp0 : 0 < p 0 := by
    rcases lt_or_eq_of_le h₁ with hgt | heq
    · have hc_hyp := circleCenter_mem_hyperbolicPlane hgt
      have hsq_pos : 0 < C₁.curv ^ 2 - 1 := by nlinarith
      have hsqrt_pos : 0 < Real.sqrt (C₁.curv ^ 2 - 1) := Real.sqrt_pos.mpr hsq_pos
      by_contra h_nonpos
      push Not at h_nonpos
      have hp0_ne : p 0 ≠ 0 := fun h0 ↦ by rw [minkowskiInner_def, h0] at hp_norm; nlinarith
      have hneg_p : -p ∈ hyperbolicPlane :=
        ⟨by rw [minkowskiInner_neg_left, minkowskiInner_neg_right, neg_neg, hp_norm],
         by simp only [Pi.neg_apply]; linarith [lt_of_le_of_ne h_nonpos hp0_ne]⟩
      have hge := one_le_neg_minkowskiInner hneg_p hc_hyp
      rw [minkowskiInner_neg_left, neg_neg, circleCenter_def, minkowskiInner_smul_right] at hge
      have hval : (Real.sqrt (C₁.curv ^ 2 - 1))⁻¹ * minkowskiInner p C₁.covec < 0 :=
        mul_neg_of_pos_of_neg (inv_pos.mpr hsqrt_pos) (by linarith [C₁.curv_pos])
      linarith
    · have hnull := covec_null_of_curv_eq_one heq.symm
      rcases hnull with ⟨hu_norm, hu0_pos⟩
      by_contra h_nonpos
      push Not at h_nonpos
      have hp0_ne : p 0 ≠ 0 := fun h0 ↦ by rw [minkowskiInner_def, h0] at hp_norm; nlinarith
      have hp0_neg : p 0 < 0 := lt_of_le_of_ne h_nonpos hp0_ne
      simp only [minkowskiInner_def] at hp_norm hu_norm hp_u₁
      have hcs : (p 1 * C₁.covec 1 + p 2 * C₁.covec 2) ^ 2 ≤
          (p 1 ^ 2 + p 2 ^ 2) * (C₁.covec 1 ^ 2 + C₁.covec 2 ^ 2) := by
        nlinarith [sq_nonneg (p 1 * C₁.covec 2 - p 2 * C₁.covec 1)]
      have hprod_neg : p 0 * C₁.covec 0 < 0 := mul_neg_of_neg_of_pos hp0_neg hu0_pos
      nlinarith [C₁.curv_pos]
  have hp_apply : p 0 = (C₁.curv + C₂.curv)⁻¹ * (C₁.covec + C₂.covec) 0 := by
    simp only [p, tangencyPoint_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [hp_apply] at hp0
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hk_pos)).mp hp0

/-- For externally tangent circles $C_1, C_2$, `tangencyPoint C₁ C₂` lies on $\mathbb{H}^2$. -/
lemma tangencyPoint_mem_hyperbolicPlane {C₁ C₂ : GenHypCircle}
    (h : AreExternallyTangent C₁ C₂) :
    tangencyPoint C₁ C₂ ∈ hyperbolicPlane := by
  have hk_pos : 0 < C₁.curv + C₂.curv := add_pos C₁.curv_pos C₂.curv_pos
  have hk_ne : C₁.curv + C₂.curv ≠ 0 := hk_pos.ne'
  refine ⟨?_, ?_⟩
  · rw [tangencyPoint_def, minkowskiInner_smul_left, minkowskiInner_smul_right,
      minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right,
      minkowskiInner_comm C₂.covec C₁.covec, C₁.norm_covec, C₂.norm_covec, h.1]
    field_simp; ring
  · simp only [tangencyPoint_def, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hk_pos) h.2

/-- For externally tangent circles $C_1, C_2$, `tangencyPoint C₁ C₂` lies on both circle loci
$C_1.\mathrm{locus} \cap C_2.\mathrm{locus}$. -/
theorem tangencyPoint_mem_locus {C₁ C₂ : GenHypCircle} (h : AreExternallyTangent C₁ C₂) :
    tangencyPoint C₁ C₂ ∈ C₁.locus ∩ C₂.locus := by
  have hp := tangencyPoint_mem_hyperbolicPlane h
  have hk_ne : C₁.curv + C₂.curv ≠ 0 := (add_pos C₁.curv_pos C₂.curv_pos).ne'
  refine ⟨⟨hp, ?_⟩, ⟨hp, ?_⟩⟩
  · rw [tangencyPoint_def, minkowskiInner_smul_left, minkowskiInner_add_left,
      minkowskiInner_comm C₂.covec C₁.covec, C₁.norm_covec, h.1]
    field_simp; ring
  · rw [tangencyPoint_def, minkowskiInner_smul_left, minkowskiInner_add_left,
      C₂.norm_covec, h.1]
    field_simp; ring

/-- **Uniqueness of the tangency point.** For externally tangent generalized hyperbolic circles
$C_1, C_2$, their closed generalized disks intersect in the singleton `{tangencyPoint C₁ C₂}`. -/
theorem inter_disk_eq_singleton_tangencyPoint {C₁ C₂ : GenHypCircle}
    (h : AreExternallyTangent C₁ C₂) :
    C₁.disk ∩ C₂.disk = {tangencyPoint C₁ C₂} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx_hyp, hx₁⟩, ⟨_, hx₂⟩⟩
    have hp := tangencyPoint_mem_hyperbolicPlane h
    have hk_pos : 0 < C₁.curv + C₂.curv := add_pos C₁.curv_pos C₂.curv_pos
    have hle : -minkowskiInner x (tangencyPoint C₁ C₂) ≤ 1 := by
      rw [tangencyPoint_def, minkowskiInner_smul_right, minkowskiInner_add_right]
      have hsum : -(minkowskiInner x C₁.covec + minkowskiInner x C₂.covec) ≤
          C₁.curv + C₂.curv := by linarith
      calc -((C₁.curv + C₂.curv)⁻¹ * (minkowskiInner x C₁.covec + minkowskiInner x C₂.covec))
          = (C₁.curv + C₂.curv)⁻¹ * (-(minkowskiInner x C₁.covec + minkowskiInner x C₂.covec)) :=
            by ring
        _ ≤ (C₁.curv + C₂.curv)⁻¹ * (C₁.curv + C₂.curv) :=
            mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hk_pos).le
        _ = 1 := inv_mul_cancel₀ hk_pos.ne'
    have hge := one_le_neg_minkowskiInner hx_hyp hp
    exact (neg_minkowskiInner_eq_one_iff hx_hyp hp).mp (le_antisymm hle hge)
  · rintro rfl
    have hloc := tangencyPoint_mem_locus h
    exact ⟨C₁.locus_subset_disk hloc.1, C₂.locus_subset_disk hloc.2⟩

/-- Hyperbolic distance identity between the centers of two externally tangent ordinary circles
($k_1 > 1$ and $k_2 > 1$): the center-to-center distance equals
$\mathrm{arccoth}(k_1) + \mathrm{arccoth}(k_2)$. -/
theorem neg_minkowskiInner_circleCenter_eq_cosh {C₁ C₂ : GenHypCircle}
    (h : AreExternallyTangent C₁ C₂) (h₁ : 1 < C₁.curv) (h₂ : 1 < C₂.curv) :
    -minkowskiInner (circleCenter C₁) (circleCenter C₂) =
      Real.cosh (arccoth C₁.curv + arccoth C₂.curv) := by
  rw [Real.cosh_add, cosh_arccoth h₁, cosh_arccoth h₂, sinh_arccoth h₁, sinh_arccoth h₂,
    circleCenter_def, circleCenter_def, minkowskiInner_smul_left, minkowskiInner_smul_right, h.1]
  have hs₁ : Real.sqrt (C₁.curv ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hs₂ : Real.sqrt (C₂.curv ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  field_simp; ring

/-- Hyperbolic distance identity between the base geodesic axes of two externally tangent
hypercycles ($k_1 < 1$ and $k_2 < 1$): the axis-to-axis distance equals
$\mathrm{artanh}(k_1) + \mathrm{artanh}(k_2)$. -/
theorem neg_minkowskiInner_hypercycleNormal_eq_cosh {C₁ C₂ : GenHypCircle}
    (h : AreExternallyTangent C₁ C₂) (h₁ : C₁.curv < 1) (h₂ : C₂.curv < 1) :
    -minkowskiInner (hypercycleNormal C₁) (hypercycleNormal C₂) =
      Real.cosh (Real.artanh C₁.curv + Real.artanh C₂.curv) := by
  rw [Real.cosh_add, cosh_artanh_of_mem_Ioo C₁.curv_pos h₁,
    cosh_artanh_of_mem_Ioo C₂.curv_pos h₂, sinh_artanh_of_mem_Ioo C₁.curv_pos h₁,
    sinh_artanh_of_mem_Ioo C₂.curv_pos h₂, hypercycleNormal_def, hypercycleNormal_def,
    minkowskiInner_smul_left, minkowskiInner_smul_right, h.1]
  have h0₁ := C₁.curv_pos
  have h0₂ := C₂.curv_pos
  have hs₁ : Real.sqrt (1 - C₁.curv ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hs₂ : Real.sqrt (1 - C₂.curv ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  field_simp

/-- Hyperbolic distance identity between the base geodesic axis of a hypercycle ($k_1 < 1$) and
the center of an externally tangent ordinary circle ($k_2 > 1$): the center-to-axis distance
equals $\mathrm{artanh}(k_1) + \mathrm{arccoth}(k_2)$. -/
theorem neg_minkowskiInner_circleCenter_hypercycleNormal_eq_sinh {C₁ C₂ : GenHypCircle}
    (h : AreExternallyTangent C₁ C₂) (h₁ : C₁.curv < 1) (h₂ : 1 < C₂.curv) :
    -minkowskiInner (circleCenter C₂) (hypercycleNormal C₁) =
      Real.sinh (Real.artanh C₁.curv + arccoth C₂.curv) := by
  rw [Real.sinh_add, sinh_artanh_of_mem_Ioo C₁.curv_pos h₁,
    cosh_artanh_of_mem_Ioo C₁.curv_pos h₁, cosh_arccoth h₂, sinh_arccoth h₂,
    circleCenter_def, hypercycleNormal_def, minkowskiInner_smul_left, minkowskiInner_smul_right,
    minkowskiInner_comm C₂.covec C₁.covec, h.1]
  have h0₁ := C₁.curv_pos
  have hs₁ : Real.sqrt (1 - C₁.curv ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hs₂ : Real.sqrt (C₂.curv ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  field_simp; ring

/-! ### Mutually tangent three-circle configurations: existence and $O^+(2,1)$ uniqueness -/

/-- A **mutually externally tangent three-circle configuration** in $\mathbb{H}^2$ with prescribed
geodesic curvatures $k : \mathrm{Fin}\, 3 \to \mathbb{R}$. -/
structure ThreeCircleConfig (k : Fin 3 → ℝ) where
  /-- The three generalized hyperbolic circles. -/
  circle : Fin 3 → GenHypCircle
  /-- Each circle realizes its prescribed geodesic curvature. -/
  curv_eq : ∀ i : Fin 3, (circle i).curv = k i
  /-- Distinct circles are externally tangent in $\mathbb{H}^2$. -/
  pairwise_tangent : ∀ i j : Fin 3, i ≠ j → AreExternallyTangent (circle i) (circle j)

/-- The curvilinear triangle $\Omega_{012} \subset \mathbb{H}^2$ enclosed by a three-circle
configuration, lying on $\mathbb{H}^2$ outside the three open generalized disks and inside the
positive cone spanned by the three tangency points. -/
def ThreeCircleConfig.enclosedRegion {k : Fin 3 → ℝ} (cfg : ThreeCircleConfig k) :
    Set Minkowski21 :=
  {x ∈ hyperbolicPlane |
    (∀ i : Fin 3, (cfg.circle i).curv ≤ -minkowskiInner x (cfg.circle i).covec) ∧
    ∃ α : Fin 3 → ℝ, (∀ i : Fin 3, 0 ≤ α i) ∧
      x = ∑ i : Fin 3, α i • tangencyPoint
        (cfg.circle (DiscreteConformal.triNext i)) (cfg.circle (DiscreteConformal.triPrev i))}

private noncomputable def modelCovec (k : Fin 3 → ℝ) (i : Fin 3) (j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => k 0
  | 0, 1 => 1
  | 0, 2 => 0
  | 1, 0 => k 1
  | 1, 1 => -1
  | 1, 2 => 0
  | 2, 0 => (2 + (k 0 + k 1) * k 2) / (k 0 + k 1)
  | 2, 1 => (k 0 - k 1) / (k 0 + k 1)
  | 2, 2 => 2 * Real.sqrt (k 0 * k 1 + k 1 * k 2 + k 2 * k 0 + 1) / (k 0 + k 1)

/-- **Existence of three-circle configurations.** For any positive curvatures
$k_0, k_1, k_2 > 0$, there exists a mutually externally tangent three-circle configuration in
$\mathbb{H}^2$ with curvatures $k$. -/
theorem exists_threeCircleConfig {k : Fin 3 → ℝ} (hk : ∀ i : Fin 3, 0 < k i) :
    Nonempty (ThreeCircleConfig k) := by
  have hk0 : 0 < k 0 := hk 0
  have hk1 : 0 < k 1 := hk 1
  have hk2 : 0 < k 2 := hk 2
  have hk01_pos : 0 < k 0 + k 1 := add_pos hk0 hk1
  have hk01_ne : k 0 + k 1 ≠ 0 := hk01_pos.ne'
  let Δ := k 0 * k 1 + k 1 * k 2 + k 2 * k 0 + 1
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  let u := modelCovec k
  have hu_norm : ∀ i : Fin 3, minkowskiInner (u i) (u i) = 1 - (k i) ^ 2 := by
    intro i; fin_cases i
    · change minkowskiInner (u 0) (u 0) = 1 - (k 0) ^ 2
      simp only [u, modelCovec, minkowskiInner_def]; ring
    · change minkowskiInner (u 1) (u 1) = 1 - (k 1) ^ 2
      simp only [u, modelCovec, minkowskiInner_def]; ring
    · change minkowskiInner (u 2) (u 2) = 1 - (k 2) ^ 2
      simp only [u, modelCovec, minkowskiInner_def]
      have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
      have hsq' : Real.sqrt (k 1 * (k 0 + k 2) + k 0 * k 2 + 1) ^ 2 =
          k 0 * k 1 + k 1 * k 2 + k 2 * k 0 + 1 := by
        rw [show k 1 * (k 0 + k 2) + k 0 * k 2 + 1 = Δ by dsimp only [Δ]; ring]
        exact hsq
      field_simp
      rw [hsq']
      ring
  have hu_inner : ∀ i j : Fin 3, i ≠ j → minkowskiInner (u i) (u j) = -(1 + k i * k j) := by
    intro i j hij; revert hij
    fin_cases i <;> fin_cases j <;> intro hij
    · exact absurd rfl hij
    · change minkowskiInner (u 0) (u 1) = -(1 + k 0 * k 1)
      simp only [u, modelCovec, minkowskiInner_def]; ring
    · change minkowskiInner (u 0) (u 2) = -(1 + k 0 * k 2)
      simp only [u, modelCovec, minkowskiInner_def]; field_simp; ring
    · change minkowskiInner (u 1) (u 0) = -(1 + k 1 * k 0)
      simp only [u, modelCovec, minkowskiInner_def]; ring
    · exact absurd rfl hij
    · change minkowskiInner (u 1) (u 2) = -(1 + k 1 * k 2)
      simp only [u, modelCovec, minkowskiInner_def]; field_simp; ring
    · change minkowskiInner (u 2) (u 0) = -(1 + k 2 * k 0)
      simp only [u, modelCovec, minkowskiInner_def]; field_simp; ring
    · change minkowskiInner (u 2) (u 1) = -(1 + k 2 * k 1)
      simp only [u, modelCovec, minkowskiInner_def]; field_simp; ring
    · exact absurd rfl hij
  have hu0_pos : ∀ i : Fin 3, 0 < (u i) 0 := by
    intro i; fin_cases i
    · exact hk0
    · exact hk1
    · change 0 < (2 + (k 0 + k 1) * k 2) / (k 0 + k 1); positivity
  have hloc : ∀ i : Fin 3, ∃ x ∈ hyperbolicPlane, -minkowskiInner x (u i) = k i := by
    intro i
    let j := DiscreteConformal.triNext i
    have hij : i ≠ j := (DiscreteConformal.triNext_ne_self i).symm
    have hkj_pos : 0 < k i + k j := add_pos (hk i) (hk j)
    have hkj_ne : k i + k j ≠ 0 := hkj_pos.ne'
    let p : Minkowski21 := (k i + k j)⁻¹ • (u i + u j)
    refine ⟨p, ⟨?_, ?_⟩, ?_⟩
    · rw [minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_add_left,
        minkowskiInner_add_right, minkowskiInner_add_right, minkowskiInner_comm (u j) (u i),
        hu_norm i, hu_norm j, hu_inner i j hij]
      field_simp; ring
    · simp only [p, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hkj_pos) (add_pos (hu0_pos i) (hu0_pos j))
    · rw [minkowskiInner_smul_left, minkowskiInner_add_left, minkowskiInner_comm (u j) (u i),
        hu_norm i, hu_inner i j hij]
      field_simp; ring
  exact ⟨{
    circle := fun i ↦ {
      curv := k i
      covec := u i
      curv_pos := hk i
      norm_covec := hu_norm i
      locus_nonempty := hloc i
    }
    curv_eq := fun _ ↦ rfl
    pairwise_tangent := fun i j hij ↦
      ⟨hu_inner i j hij, add_pos (hu0_pos i) (hu0_pos j)⟩
  }⟩

/-- Linear independence of the three defining covectors of any `ThreeCircleConfig`. -/
lemma ThreeCircleConfig.linearIndependent_covec {k : Fin 3 → ℝ} (cfg : ThreeCircleConfig k) :
    LinearIndependent ℝ (fun i : Fin 3 ↦ (cfg.circle i).covec) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hinner : ∀ j : Fin 3,
      c 0 * minkowskiInner (cfg.circle j).covec (cfg.circle 0).covec +
        c 1 * minkowskiInner (cfg.circle j).covec (cfg.circle 1).covec +
        c 2 * minkowskiInner (cfg.circle j).covec (cfg.circle 2).covec = 0 := fun j ↦ by
    have h0 : minkowskiInner (cfg.circle j).covec
        (∑ i : Fin 3, c i • (cfg.circle i).covec) = 0 := by
      rw [hc, minkowskiInner_zero_right]
    rwa [minkowskiInner_sum3_right] at h0
  have h0 := hinner 0
  have h1 := hinner 1
  have h2 := hinner 2
  rw [(cfg.circle 0).norm_covec, (cfg.pairwise_tangent 0 1 (by decide)).1,
    (cfg.pairwise_tangent 0 2 (by decide)).1, cfg.curv_eq 0, cfg.curv_eq 1, cfg.curv_eq 2] at h0
  rw [(cfg.pairwise_tangent 1 0 (by decide)).1, (cfg.circle 1).norm_covec,
    (cfg.pairwise_tangent 1 2 (by decide)).1, cfg.curv_eq 0, cfg.curv_eq 1, cfg.curv_eq 2] at h1
  rw [(cfg.pairwise_tangent 2 0 (by decide)).1, (cfg.pairwise_tangent 2 1 (by decide)).1,
    (cfg.circle 2).norm_covec, cfg.curv_eq 0, cfg.curv_eq 1, cfg.curv_eq 2] at h2
  have hk0 : 0 < k 0 := cfg.curv_eq 0 ▸ (cfg.circle 0).curv_pos
  have hk1 : 0 < k 1 := cfg.curv_eq 1 ▸ (cfg.circle 1).curv_pos
  have hk2 : 0 < k 2 := cfg.curv_eq 2 ▸ (cfg.circle 2).curv_pos
  have hdet : 0 < k 0 * k 1 + k 1 * k 2 + k 2 * k 0 + 1 := by positivity
  have hc0 : 2 * c 0 = (c 0 + c 1 + c 2) + k 0 * (k 0 * c 0 + k 1 * c 1 + k 2 * c 2) := by
    linarith
  have hc1 : 2 * c 1 = (c 0 + c 1 + c 2) + k 1 * (k 0 * c 0 + k 1 * c 1 + k 2 * c 2) := by
    linarith
  have hc2 : 2 * c 2 = (c 0 + c 1 + c 2) + k 2 * (k 0 * c 0 + k 1 * c 1 + k 2 * c 2) := by
    linarith
  have hS : c 0 + c 1 + c 2 = -(k 0 + k 1 + k 2) * (k 0 * c 0 + k 1 * c 1 + k 2 * c 2) := by
    linarith
  have hP_eq : 2 * (k 0 * k 1 + k 1 * k 2 + k 2 * k 0 + 1) *
      (k 0 * c 0 + k 1 * c 1 + k 2 * c 2) = 0 := by nlinarith [hc0, hc1, hc2, hS]
  have hP : k 0 * c 0 + k 1 * c 1 + k 2 * c 2 = 0 := by nlinarith
  have hS0 : c 0 + c 1 + c 2 = 0 := by rw [hS, hP, mul_zero]
  have hc0_eq : c 0 = 0 := by rw [hS0, hP, mul_zero, add_zero] at hc0; linarith
  have hc1_eq : c 1 = 0 := by rw [hS0, hP, mul_zero, add_zero] at hc1; linarith
  have hc2_eq : c 2 = 0 := by rw [hS0, hP, mul_zero, add_zero] at hc2; linarith
  intro i
  fin_cases i
  · exact hc0_eq
  · exact hc1_eq
  · exact hc2_eq

/-- **$O^+(2,1)$ congruence uniqueness of three-circle configurations.** Any two mutually
externally tangent three-circle configurations in $\mathbb{H}^2$ with the same curvatures $k$ are
related by an orthochronous Lorentz isometry $A \in O^+(2,1)$ mapping `(cfg₁.circle i).covec` to
`(cfg₂.circle i).covec` and `cfg₁.enclosedRegion` onto `cfg₂.enclosedRegion`. -/
theorem ThreeCircleConfig.congruent {k : Fin 3 → ℝ}
    (cfg₁ cfg₂ : ThreeCircleConfig k) :
    ∃ A ∈ OPlus21, (∀ i : Fin 3, A (cfg₁.circle i).covec = (cfg₂.circle i).covec) ∧
      A '' cfg₁.enclosedRegion = cfg₂.enclosedRegion := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Minkowski21 := by
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card]
  let b₁ : Module.Basis (Fin 3) ℝ Minkowski21 :=
    basisOfLinearIndependentOfCardEqFinrank cfg₁.linearIndependent_covec hcard
  let b₂ : Module.Basis (Fin 3) ℝ Minkowski21 :=
    basisOfLinearIndependentOfCardEqFinrank cfg₂.linearIndependent_covec hcard
  have hb₁ : ∀ i : Fin 3, b₁ i = (cfg₁.circle i).covec := fun i ↦ by
    simp only [b₁, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hb₂ : ∀ i : Fin 3, b₂ i = (cfg₂.circle i).covec := fun i ↦ by
    simp only [b₂, coe_basisOfLinearIndependentOfCardEqFinrank]
  let A : Minkowski21 ≃ₗ[ℝ] Minkowski21 := b₁.equiv b₂ (Equiv.refl (Fin 3))
  have hAu : ∀ i : Fin 3, A (cfg₁.circle i).covec = (cfg₂.circle i).covec := fun i ↦ by
    calc A (cfg₁.circle i).covec = A (b₁ i) := by rw [hb₁ i]
      _ = b₂ i := by simp [A]
      _ = (cfg₂.circle i).covec := hb₂ i
  have hgram : ∀ i j : Fin 3,
      minkowskiInner (cfg₂.circle i).covec (cfg₂.circle j).covec =
        minkowskiInner (cfg₁.circle i).covec (cfg₁.circle j).covec := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [(cfg₁.circle i).norm_covec, (cfg₂.circle i).norm_covec, cfg₁.curv_eq i, cfg₂.curv_eq i]
    · rw [(cfg₁.pairwise_tangent i j hij).1, (cfg₂.pairwise_tangent i j hij).1,
        cfg₁.curv_eq i, cfg₁.curv_eq j, cfg₂.curv_eq i, cfg₂.curv_eq j]
  have hA_inner : ∀ x y : Minkowski21, minkowskiInner (A x) (A y) = minkowskiInner x y := by
    intro x y
    conv_lhs => rw [← b₁.sum_repr x, ← b₁.sum_repr y]
    conv_rhs => rw [← b₁.sum_repr x, ← b₁.sum_repr y]
    simp only [map_sum, map_smul, hb₁, hAu]
    rw [minkowskiInner_sum3_right, minkowskiInner_sum3_right]
    rw [minkowskiInner_comm (∑ i, (b₁.repr x) i • (cfg₂.circle i).covec),
      minkowskiInner_comm (∑ i, (b₁.repr x) i • (cfg₂.circle i).covec),
      minkowskiInner_comm (∑ i, (b₁.repr x) i • (cfg₂.circle i).covec),
      minkowskiInner_sum3_right, minkowskiInner_sum3_right, minkowskiInner_sum3_right]
    rw [minkowskiInner_comm (∑ i, (b₁.repr x) i • (cfg₁.circle i).covec),
      minkowskiInner_comm (∑ i, (b₁.repr x) i • (cfg₁.circle i).covec),
      minkowskiInner_comm (∑ i, (b₁.repr x) i • (cfg₁.circle i).covec),
      minkowskiInner_sum3_right, minkowskiInner_sum3_right, minkowskiInner_sum3_right]
    simp only [hgram]
  let p₁ := tangencyPoint (cfg₁.circle 0) (cfg₁.circle 1)
  let p₂ := tangencyPoint (cfg₂.circle 0) (cfg₂.circle 1)
  have hp₁_hyp : p₁ ∈ hyperbolicPlane :=
    tangencyPoint_mem_hyperbolicPlane (cfg₁.pairwise_tangent 0 1 (by decide))
  have hp₂_hyp : p₂ ∈ hyperbolicPlane :=
    tangencyPoint_mem_hyperbolicPlane (cfg₂.pairwise_tangent 0 1 (by decide))
  have hAp : ∀ i j : Fin 3,
      A (tangencyPoint (cfg₁.circle i) (cfg₁.circle j)) =
        tangencyPoint (cfg₂.circle i) (cfg₂.circle j) := fun i j ↦ by
    simp only [tangencyPoint_def, map_smul, map_add, hAu, cfg₁.curv_eq, cfg₂.curv_eq]
  have hAp₁ : A p₁ = p₂ := hAp 0 1
  have hA_hyp : A '' hyperbolicPlane = hyperbolicPlane := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact lorentz_preserves_sheet hA_inner hx hp₁_hyp (hAp₁ ▸ hp₂_hyp)
    · intro hy
      refine ⟨A.symm y, ?_, A.apply_symm_apply y⟩
      have hAsymm_inner : ∀ u v, minkowskiInner (A.symm u) (A.symm v) = minkowskiInner u v :=
        fun u v ↦ by rw [← hA_inner, A.apply_symm_apply, A.apply_symm_apply]
      have hAsymm_p₂ : A.symm p₂ ∈ hyperbolicPlane := by
        rw [← hAp₁, A.symm_apply_apply]; exact hp₁_hyp
      exact lorentz_preserves_sheet hAsymm_inner hy hp₂_hyp hAsymm_p₂
  refine ⟨A, ⟨hA_inner, hA_hyp⟩, hAu, ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨hx_hyp, hx_ext, ⟨α, hα_nonneg, rfl⟩⟩, rfl⟩
    refine ⟨lorentz_preserves_sheet hA_inner hx_hyp hp₁_hyp (hAp₁ ▸ hp₂_hyp), ?_, ?_⟩
    · intro i
      rw [← hAu i, hA_inner, cfg₂.curv_eq i, ← cfg₁.curv_eq i]
      exact hx_ext i
    · refine ⟨α, hα_nonneg, ?_⟩
      simp only [map_sum, map_smul, hAp]
  · rintro ⟨hy_hyp, hy_ext, ⟨α, hα_nonneg, hy_eq⟩⟩
    refine ⟨A.symm y, ⟨?_, ?_, ?_⟩, A.apply_symm_apply y⟩
    · rw [← hA_hyp] at hy_hyp
      rcases hy_hyp with ⟨z, hz, rfl⟩
      rwa [A.symm_apply_apply]
    · intro i
      rw [← hA_inner, A.apply_symm_apply, hAu i, cfg₁.curv_eq i, ← cfg₂.curv_eq i]
      exact hy_ext i
    · refine ⟨α, hα_nonneg, ?_⟩
      apply A.injective
      rw [A.apply_symm_apply, hy_eq]
      simp only [map_sum, map_smul, hAp]

end Papers.arxiv_2309_08901

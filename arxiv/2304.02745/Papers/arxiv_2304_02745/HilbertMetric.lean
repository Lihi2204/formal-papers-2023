module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madeline Bumpus, Xufeng Caesar Dai, Auguste
   H. Gezalyan, Sam Munoz, Renita Santhoshkumar, Songyu Ye, David M. Mount, "Analysis of Dynamic
   Voronoi Diagrams in the Hilbert Metric", arXiv:2304.02745, https://arxiv.org/abs/2304.02745.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02745.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.Real

/-!
# Cross Ratio, Hilbert Metric, Projective Invariance, and Topology (`arXiv:2304.02745`)

Formalizes Section 2.2 of Bumpus et al., *"Analysis of Dynamic Voronoi Diagrams in the Hilbert
Metric"* (`arXiv:2304.02745`, `main.tex:105-141`):

## Main results

- **Cross ratio (`def:cross-ratio`, `main.tex:112-120`)**: parametrization independence
  `signedCrossRatio_of_collinear_param`, Euclidean norm formula `signedCrossRatio_of_ordered`,
  and projective invariance `signedCrossRatio_projApply` in $\mathbb{R}^d$.
- **Funk and Hilbert metrics (`def:hilbert-metric`, `main.tex:124-140`)**: ray-exit
  characterization (`one_lt_rayExitTime`, `rayExitPoint_mem_frontier`,
  `rayExitTime_eq_of_frontier`), Funk triangle inequality (`funkDist_triangle`) and common-face
  equality (`funkDist_triangle_eq_of_common_face`), Hilbert metric axioms (`hilbertDist_comm`,
  `hilbertDist_nonneg`, `hilbertDist_eq_zero_iff`, `hilbertDist_triangle`),
  `MetricSpace (HilbertPoint Ω)`, projective invariance (`hilbertDist_projApply`), and topological
  equivalence with the Euclidean subspace topology on $\mathrm{int}(\Omega)$.
-/

public section

open scoped InnerProductSpace Matrix
open EuclideanGeometry

namespace Papers.arxiv_2304_02745

section CrossRatioTheory

/-- Symmetry of the 1D cross ratio under simultaneous swapping `(a, b) ↔ (b, a)` and
`(c, d) ↔ (d, c)`. -/
theorem realCrossRatio_swap (a b c d : ℝ) :
    realCrossRatio b a d c = realCrossRatio a b c d := by
  rw [realCrossRatio_eq, realCrossRatio_eq]
  ring

/-- Along any affine line parametrization `p = p₀ + t_p • u` (`u ≠ 0`, `t_a ≠ t_b`), the signed
cross ratio in $\mathbb{R}^d$ equals the 1D cross ratio of the parameters. -/
theorem signedCrossRatio_of_collinear_param {d : ℕ}
    {p₀ u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) {ta tb tc td : ℝ} (hab : ta ≠ tb) :
    signedCrossRatio (p₀ + ta • u) (p₀ + tb • u) (p₀ + tc • u) (p₀ + td • u) =
      realCrossRatio ta tb tc td := by
  have hsub : ∀ r s : ℝ, (p₀ + r • u) - (p₀ + s • u) = (r - s) • u := fun r s ↦ by module
  have hinner : ∀ r s : ℝ,
      ⟪(p₀ + r • u) - (p₀ + s • u), (p₀ + tb • u) - (p₀ + ta • u)⟫_ℝ =
        (r - s) * ((tb - ta) * ⟪u, u⟫_ℝ) := fun r s ↦ by
    rw [hsub r s, hsub tb ta, real_inner_smul_left, real_inner_smul_right]
  have hscale : (tb - ta) * ⟪u, u⟫_ℝ ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hab.symm) (inner_self_ne_zero.mpr hu)
  rw [signedCrossRatio_eq, realCrossRatio_eq, hinner ta tc, hinner tb td, hinner tb tc,
    hinner ta td]
  have hnum : (ta - tc) * ((tb - ta) * ⟪u, u⟫_ℝ) * ((tb - td) * ((tb - ta) * ⟪u, u⟫_ℝ)) =
      ((ta - tc) * (tb - td)) * (((tb - ta) * ⟪u, u⟫_ℝ) ^ 2) := by ring
  have hden : (tb - tc) * ((tb - ta) * ⟪u, u⟫_ℝ) * ((ta - td) * ((tb - ta) * ⟪u, u⟫_ℝ)) =
      ((tb - tc) * (ta - td)) * (((tb - ta) * ⟪u, u⟫_ℝ) ^ 2) := by ring
  rw [hnum, hden, mul_div_mul_right _ _ (pow_ne_zero 2 hscale)]

/-- For four ordered collinear points `⟨x, s, t, y⟩`, `(s, t; y, x)` equals the unsigned Euclidean
norm ratio `(‖s - y‖ * ‖t - x‖) / (‖t - y‖ * ‖s - x‖)`. -/
theorem signedCrossRatio_of_ordered {d : ℕ} {p₀ u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    {tx ts tt ty : ℝ} (hxs : tx < ts) (hst : ts < tt) (hty : tt < ty) :
    signedCrossRatio (p₀ + ts • u) (p₀ + tt • u) (p₀ + ty • u) (p₀ + tx • u) =
      (‖(p₀ + ts • u) - (p₀ + ty • u)‖ * ‖(p₀ + tt • u) - (p₀ + tx • u)‖) /
        (‖(p₀ + tt • u) - (p₀ + ty • u)‖ * ‖(p₀ + ts • u) - (p₀ + tx • u)‖) := by
  rw [signedCrossRatio_of_collinear_param hu hst.ne, realCrossRatio_eq]
  have hsub : ∀ r s : ℝ, ‖(p₀ + r • u) - (p₀ + s • u)‖ = |r - s| * ‖u‖ := fun r s ↦ by
    rw [show (p₀ + r • u) - (p₀ + s • u) = (r - s) • u by module, norm_smul, Real.norm_eq_abs]
  rw [hsub ts ty, hsub tt tx, hsub tt ty, hsub ts tx,
    abs_of_neg (by linarith : ts - ty < 0), abs_of_pos (by linarith : 0 < tt - tx),
    abs_of_neg (by linarith : tt - ty < 0), abs_of_pos (by linarith : 0 < ts - tx)]
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  field_simp

/-- Strict lower bound `1 < realCrossRatio ts tt ty tx` whenever `tx < ts < tt < ty`. -/
theorem one_lt_realCrossRatio_of_ordered {tx ts tt ty : ℝ}
    (hxs : tx < ts) (hst : ts < tt) (hty : tt < ty) :
    1 < realCrossRatio ts tt ty tx := by
  rw [realCrossRatio_eq]
  have hden : 0 < (ty - tt) * (ts - tx) := by nlinarith
  have hrew : ((ts - ty) * (tt - tx)) / ((tt - ty) * (ts - tx)) =
      ((ty - ts) * (tt - tx)) / ((ty - tt) * (ts - tx)) := by
    have h1 : (tt - ty) * (ts - tx) = -((ty - tt) * (ts - tx)) := by ring
    have h2 : (ts - ty) * (tt - tx) = -((ty - ts) * (tt - tx)) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [hrew, one_lt_div hden]
  nlinarith

/-- Homogeneous coordinates `(p₀, ..., p_{d-1}, 1) ∈ ℝ^{d+1}` of an affine point `p ∈ ℝ^d`. -/
def homog {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  Fin.snoc (fun i ↦ p i) 1

/-- Last coordinate of `homog p` is `1`. -/
@[simp]
theorem homog_last {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) : homog p (Fin.last d) = 1 := by
  simp [homog]

/-- Leading coordinates of `homog p` agree with `p`. -/
@[simp]
theorem homog_castSucc {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    homog p i.castSucc = p i := by
  simp [homog]

/-- Homogeneous projective denominator `(A *ᵥ homog p) (Fin.last d)` of a `(d+1) × (d+1)` matrix
acting on `p ∈ ℝ^d`. -/
def projDenom {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (A.mulVec (homog p)) (Fin.last d)

/-- Formula for `projDenom`. -/
theorem projDenom_eq {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    projDenom A p = (A.mulVec (homog p)) (Fin.last d) := by
  rfl

/-- Affine action of a `(d+1) × (d+1)` projective matrix `A` on `p ∈ ℝ^d`, defined by dividing
the first `d` coordinates of `A *ᵥ homog p` by `projDenom A p`. -/
noncomputable def projApply {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ (A.mulVec (homog p)) i.castSucc / projDenom A p)

/-- Coordinate formula for `projApply`. -/
@[simp]
theorem projApply_apply {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    projApply A p i = (A.mulVec (homog p)) i.castSucc / projDenom A p := by
  rfl

/-- In $\mathbb{R}^2$, `homog p` coincides with `EuclideanGeometry.affineToProj p`. -/
theorem homog_eq_affineToProj (p : EuclideanSpace ℝ (Fin 2)) :
    homog p = affineToProj p := by
  ext i
  fin_cases i
  · exact (homog_castSucc p 0).trans (affineToProj_zero p).symm
  · exact (homog_castSucc p 1).trans (affineToProj_one p).symm
  · exact (homog_last p).trans (affineToProj_two p).symm

/-- Homogenizing `projApply A p` recovers `(projDenom A p)⁻¹ • (A *ᵥ homog p)` whenever
`projDenom A p ≠ 0`. -/
theorem homog_projApply {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {p : EuclideanSpace ℝ (Fin d)} (hd : projDenom A p ≠ 0) :
    homog (projApply A p) = (projDenom A p)⁻¹ • A.mulVec (homog p) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [homog_last, Pi.smul_apply, smul_eq_mul, ← projDenom_eq]
    exact (inv_mul_cancel₀ hd).symm
  · simp only [homog_castSucc, projApply_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- Injectivity of `projApply A` on affine points with nonzero denominator when `A.det ≠ 0`. -/
theorem projApply_inj_of_det_ne_zero {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : A.det ≠ 0) {p q : EuclideanSpace ℝ (Fin d)}
    (hp : projDenom A p ≠ 0) (hq : projDenom A q ≠ 0)
    (heq : projApply A p = projApply A q) : p = q := by
  have hhp := homog_projApply hp
  have hhq := homog_projApply hq
  rw [heq] at hhp
  have hsmul : A.mulVec (homog p) = (projDenom A p / projDenom A q) • A.mulVec (homog q) := by
    have h1 : (projDenom A p)⁻¹ • A.mulVec (homog p) =
        (projDenom A q)⁻¹ • A.mulVec (homog q) := hhp.symm.trans hhq
    have h2 := congrArg (fun v ↦ projDenom A p • v) h1
    simp only [smul_smul, mul_inv_cancel₀ hp, one_smul] at h2
    rw [div_eq_mul_inv]
    exact h2
  have hmul0 : A.mulVec (homog p - (projDenom A p / projDenom A q) • homog q) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hsmul, sub_self]
  have hsub0 : homog p - (projDenom A p / projDenom A q) • homog q = 0 := by
    have h := congrArg A⁻¹.mulVec hmul0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact h
  have hlast : (1 : ℝ) - (projDenom A p / projDenom A q) * 1 = 0 := by
    have := congrArg (fun f : Fin (d + 1) → ℝ ↦ f (Fin.last d)) hsub0
    simpa [homog_last] using this
  have hrat1 : projDenom A p / projDenom A q = 1 := by linarith
  ext i
  have hi := congrArg (fun f : Fin (d + 1) → ℝ ↦ f i.castSucc) hsub0
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, homog_castSucc, hrat1,
    one_mul, sub_eq_zero] at hi
  exact hi

/-- Projective action on an affine line `p₀ + t • u` lies along a single direction vector `V`
with fractional-linear parameter
`(t - ta) / (projDenom A (p₀ + t • u) * projDenom A (p₀ + ta • u))`. -/
private lemma projApply_line_param {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (p₀ u : EuclideanSpace ℝ (Fin d)) :
    let v₀ := A.mulVec (homog p₀)
    let v₁ := A.mulVec (Fin.snoc (fun i ↦ u i) 0)
    let w₀ := v₀ (Fin.last d)
    let w₁ := v₁ (Fin.last d)
    let V : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d ↦ w₀ * v₁ i.castSucc - w₁ * v₀ i.castSucc)
    (∀ t : ℝ, projDenom A (p₀ + t • u) = w₀ + t * w₁) ∧
    (∀ t ta : ℝ, projDenom A (p₀ + t • u) ≠ 0 → projDenom A (p₀ + ta • u) ≠ 0 →
      projApply A (p₀ + t • u) =
        projApply A (p₀ + ta • u) +
          ((t - ta) / (projDenom A (p₀ + t • u) * projDenom A (p₀ + ta • u))) • V) := by
  intro v₀ v₁ w₀ w₁ V
  have hhom : ∀ t : ℝ, homog (p₀ + t • u) = homog p₀ + t • Fin.snoc (fun i ↦ u i) 0 := by
    intro t; ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [homog_last]
    · simp [homog_castSucc]
  have hmul : ∀ t : ℝ, A.mulVec (homog (p₀ + t • u)) = v₀ + t • v₁ := fun t ↦ by
    rw [hhom t, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hden : ∀ t : ℝ, projDenom A (p₀ + t • u) = w₀ + t * w₁ := fun t ↦ by
    simp only [projDenom_eq, hmul t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w₀, w₁]
  refine ⟨hden, fun t ta ht hta ↦ ?_⟩
  ext i
  simp only [projApply_apply, hmul t, hmul ta, PiLp.add_apply, PiLp.smul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, V]
  have ht' : w₀ + t * w₁ ≠ 0 := by rwa [← hden t]
  have hta' : w₀ + ta * w₁ ≠ 0 := by rwa [← hden ta]
  rw [hden t, hden ta, div_mul_eq_mul_div,
    div_add_div _ _ hta' (mul_ne_zero ht' hta'),
    div_eq_div_iff ht' (mul_ne_zero hta' (mul_ne_zero ht' hta'))]
  ring

/-- Projective invariance of the signed cross ratio in $\mathbb{R}^d$ (`main.tex:120`): any
invertible projective transformation `A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ` (`A.det ≠ 0`) with
nonzero denominators at four collinear points `a, b, c, d` preserves their cross ratio. -/
theorem signedCrossRatio_projApply {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : A.det ≠ 0) {p₀ u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) {ta tb tc td : ℝ}
    (hab : ta ≠ tb)
    (hda : projDenom A (p₀ + ta • u) ≠ 0) (hdb : projDenom A (p₀ + tb • u) ≠ 0)
    (hdc : projDenom A (p₀ + tc • u) ≠ 0) (hdd : projDenom A (p₀ + td • u) ≠ 0) :
    signedCrossRatio (projApply A (p₀ + ta • u)) (projApply A (p₀ + tb • u))
      (projApply A (p₀ + tc • u)) (projApply A (p₀ + td • u)) =
      signedCrossRatio (p₀ + ta • u) (p₀ + tb • u) (p₀ + tc • u) (p₀ + td • u) := by
  rw [signedCrossRatio_of_collinear_param hu hab]
  set v₀ := A.mulVec (homog p₀)
  set v₁ := A.mulVec (Fin.snoc (fun i ↦ u i) 0)
  set w₀ := v₀ (Fin.last d)
  set w₁ := v₁ (Fin.last d)
  set V : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ w₀ * v₁ i.castSucc - w₁ * v₀ i.castSucc)
  obtain ⟨hden, hline⟩ := projApply_line_param A p₀ u
  have hden' : ∀ t : ℝ, projDenom A (p₀ + t • u) = w₀ + t * w₁ := hden
  have hV_ne : V ≠ 0 := by
    intro hV0
    have hlin : A.mulVec (w₀ • Fin.snoc (fun i ↦ u i) 0 - w₁ • homog p₀) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        change w₀ * w₁ - w₁ * w₀ = 0
        ring
      · have hj := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) hV0
        simpa [V, v₀, v₁] using hj
    have hvec0 : w₀ • Fin.snoc (fun i ↦ u i) 0 - w₁ • homog p₀ = 0 := by
      have h := congrArg A⁻¹.mulVec hlin
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
      exact h
    have hw1 : w₁ = 0 := by
      have hlast := congrArg (fun f : Fin (d + 1) → ℝ ↦ f (Fin.last d)) hvec0
      simpa [homog_last] using hlast
    have hw0 : w₀ ≠ 0 := by
      have hda' : w₀ + ta * w₁ ≠ 0 := by rwa [← hden' ta]
      rwa [hw1, mul_zero, add_zero] at hda'
    apply hu
    ext j
    have hj := congrArg (fun f : Fin (d + 1) → ℝ ↦ f j.castSucc) hvec0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hw1, zero_mul, sub_zero,
      Fin.snoc_castSucc] at hj
    exact (mul_eq_zero.mp hj).resolve_left hw0
  set wa := projDenom A (p₀ + ta • u)
  let s : ℝ → ℝ := fun t ↦ (t - ta) / (projDenom A (p₀ + t • u) * wa)
  have hs_diff : ∀ t₁ t₂ : ℝ, projDenom A (p₀ + t₁ • u) ≠ 0 → projDenom A (p₀ + t₂ • u) ≠ 0 →
      s t₁ - s t₂ = (t₁ - t₂) / (projDenom A (p₀ + t₁ • u) * projDenom A (p₀ + t₂ • u)) := by
    intro t₁ t₂ ht₁ ht₂
    simp only [s]
    have hwa_ne : w₀ + ta * w₁ ≠ 0 := by rwa [← hden' ta]
    have ht₁_ne : w₀ + t₁ * w₁ ≠ 0 := by rwa [← hden' t₁]
    have ht₂_ne : w₀ + t₂ * w₁ ≠ 0 := by rwa [← hden' t₂]
    rw [show wa = w₀ + ta * w₁ from hden' ta, hden' t₁, hden' t₂]
    rw [div_sub_div _ _ (mul_ne_zero ht₁_ne hwa_ne) (mul_ne_zero ht₂_ne hwa_ne),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero ht₁_ne hwa_ne) (mul_ne_zero ht₂_ne hwa_ne))
        (mul_ne_zero ht₁_ne ht₂_ne)]
    ring
  have hs_ab : s ta ≠ s tb := by
    intro heq
    have h0 : s ta - s tb = 0 := sub_eq_zero.mpr heq
    rw [hs_diff ta tb hda hdb, div_eq_zero_iff] at h0
    rcases h0 with h | h
    · exact hab (sub_eq_zero.mp h)
    · exact mul_ne_zero hda hdb h
  have hpa : projApply A (p₀ + ta • u) = projApply A (p₀ + ta • u) + s ta • V := by
    simp [s]
  have hpb : projApply A (p₀ + tb • u) = projApply A (p₀ + ta • u) + s tb • V :=
    hline tb ta hdb hda
  have hpc : projApply A (p₀ + tc • u) = projApply A (p₀ + ta • u) + s tc • V :=
    hline tc ta hdc hda
  have hpd : projApply A (p₀ + td • u) = projApply A (p₀ + ta • u) + s td • V :=
    hline td ta hdd hda
  rw [hpa, hpb, hpc, hpd, signedCrossRatio_of_collinear_param hV_ne hs_ab, realCrossRatio_eq,
    realCrossRatio_eq, hs_diff ta tc hda hdc, hs_diff tb td hdb hdd, hs_diff tb tc hdb hdc,
    hs_diff ta td hda hdd]
  have hwa' : projDenom A (p₀ + ta • u) ≠ 0 := hda
  field_simp [hwa', hdb, hdc, hdd]

end CrossRatioTheory

section RayExitAndHilbert

/-- Convex combination of an interior point `s ∈ int(Ω)` and a body point `y ∈ Ω` with weight
`θ ∈ [0, 1)` lies strictly in `int(Ω)`. -/
theorem convex_combo_mem_int {d : ℕ} (Ω : FullConvexBody d)
    {s y : EuclideanSpace ℝ (Fin d)} (hs : s ∈ Ω.int) (hy : y ∈ Ω.toSet)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (1 - θ) • s + θ • y ∈ Ω.int := by
  rw [FullConvexBody.mem_int_iff] at hs ⊢
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hs)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  refine ⟨(1 - θ) * ε, mul_pos h1θ hε, fun z hz ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin d) := s + (1 - θ)⁻¹ • (z - ((1 - θ) • s + θ • y))
  have hw_ball : w ∈ Metric.ball s ε := by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hsub : w - s = (1 - θ)⁻¹ • (z - ((1 - θ) • s + θ • y)) := by simp [w]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1θ]
    calc (1 - θ)⁻¹ * ‖z - ((1 - θ) • s + θ • y)‖
        < (1 - θ)⁻¹ * ((1 - θ) * ε) := by gcongr
      _ = ε := inv_mul_cancel_left₀ h1θ.ne' ε
  have hz_eq : z = (1 - θ) • w + θ • y := by
    simp only [w, smul_add, smul_smul, mul_inv_cancel₀ h1θ.ne', one_smul]
    module
  rw [hz_eq]
  exact Ω.convex (hball hw_ball) hy h1θ.le hθ0 (by ring)

/-- The set of ray parameters `{r ≥ 0 | s + r • (t - s) ∈ Ω}` is bounded above when `s ≠ t`. -/
theorem bddAbove_raySet {d : ℕ} (Ω : FullConvexBody d)
    {s t : EuclideanSpace ℝ (Fin d)} (hst : s ≠ t) :
    BddAbove {r : ℝ | 0 ≤ r ∧ s + r • (t - s) ∈ Ω.toSet} := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall s |>.mp Ω.isBounded
  have hnorm : 0 < ‖t - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hst.symm)
  refine ⟨max R 0 / ‖t - s‖, fun r ⟨hr0, hrmem⟩ ↦ ?_⟩
  have hdist : ‖(s + r • (t - s)) - s‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hR hrmem
  rw [show (s + r • (t - s)) - s = r • (t - s) by module, norm_smul, Real.norm_of_nonneg hr0]
    at hdist
  rw [le_div_iff₀ hnorm]
  exact hdist.trans (le_max_left R 0)

/-- For distinct `s, t ∈ int(Ω)`, the ray exit parameter satisfies `1 < rayExitTime Ω s t`. -/
theorem one_lt_rayExitTime {d : ℕ} (Ω : FullConvexBody d)
    {s t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Ω.int) (hst : s ≠ t) :
    1 < rayExitTime Ω s t := by
  rw [FullConvexBody.mem_int_iff] at ht
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
  have hnorm : 0 < ‖t - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hst.symm)
  let δ : ℝ := (ε / 2) / ‖t - s‖
  have hδ : 0 < δ := div_pos (half_pos hε) hnorm
  have hmem : 1 + δ ∈ {r : ℝ | 0 ≤ r ∧ s + r • (t - s) ∈ Ω.toSet} := by
    refine ⟨by linarith, hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : s + (1 + δ) • (t - s) - t = δ • (t - s) := by module
    rw [hsub, norm_smul, Real.norm_of_nonneg hδ.le]
    have hmul : δ * ‖t - s‖ = ε / 2 := div_mul_cancel₀ (ε / 2) hnorm.ne'
    linarith
  have hle : 1 + δ ≤ rayExitTime Ω s t := by
    rw [rayExitTime_eq_sSup]
    exact le_csSup (bddAbove_raySet Ω hst) hmem
  linarith

/-- The ray exit point `r_Ω(s, t)` belongs to the closed body `Ω`. -/
theorem rayExitPoint_mem {d : ℕ} (Ω : FullConvexBody d)
    {s t : EuclideanSpace ℝ (Fin d)} (hs : s ∈ Ω.int) (hst : s ≠ t) :
    rayExitPoint Ω s t ∈ Ω.toSet := by
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ s + r • (t - s) ∈ Ω.toSet}
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using Ω.int_subset hs⟩
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_const continuous_id).inter
      (Ω.isClosed.preimage (by fun_prop))
  have hmem : sSup S ∈ S := hS_closed.csSup_mem hS_ne (bddAbove_raySet Ω hst)
  rw [rayExitPoint_eq_add_smul, rayExitTime_eq_sSup]
  exact hmem.2

/-- Any ray parameter strictly exceeding `rayExitTime Ω s t` leaves `Ω`. -/
theorem not_mem_of_gt_rayExitTime {d : ℕ} (Ω : FullConvexBody d)
    {s t : EuclideanSpace ℝ (Fin d)} (hst : s ≠ t) {r : ℝ} (hr : rayExitTime Ω s t < r)
    (hr0 : 0 ≤ r) :
    s + r • (t - s) ∉ Ω.toSet := by
  intro hmem
  have hle : r ≤ rayExitTime Ω s t := by
    rw [rayExitTime_eq_sSup]
    exact le_csSup (bddAbove_raySet Ω hst) ⟨hr0, hmem⟩
  linarith

/-- For `s ∈ int(Ω)` (`s ≠ t`), any ray parameter `r ∈ [0, rayExitTime Ω s t)` stays in
`int(Ω)`. -/
theorem mem_int_of_lt_rayExitTime {d : ℕ} (Ω : FullConvexBody d)
    {s t : EuclideanSpace ℝ (Fin d)} (hs : s ∈ Ω.int) (hst : s ≠ t)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < rayExitTime Ω s t) :
    s + r • (t - s) ∈ Ω.int := by
  have hRpos : 0 < rayExitTime Ω s t := lt_of_le_of_lt hr0 hr
  have hθ0 : 0 ≤ r / rayExitTime Ω s t := div_nonneg hr0 hRpos.le
  have hθ1 : r / rayExitTime Ω s t < 1 := (div_lt_one hRpos).mpr hr
  have heq : s + r • (t - s) =
      (1 - r / rayExitTime Ω s t) • s + (r / rayExitTime Ω s t) • rayExitPoint Ω s t := by
    rw [rayExitPoint_eq_add_smul]
    simp only [smul_add, smul_smul, div_mul_cancel₀ _ hRpos.ne']
    module
  rw [heq]
  exact convex_combo_mem_int Ω hs (rayExitPoint_mem Ω hs hst) hθ0 hθ1

/-- The ray exit point `r_Ω(s, t)` lies on the topological boundary `frontier Ω`. -/
theorem rayExitPoint_mem_frontier {d : ℕ} (Ω : FullConvexBody d)
    {s t : EuclideanSpace ℝ (Fin d)} (hs : s ∈ Ω.int) (ht : t ∈ Ω.int) (hst : s ≠ t) :
    rayExitPoint Ω s t ∈ frontier Ω.toSet := by
  rw [frontier, Ω.isClosed.closure_eq]
  refine ⟨rayExitPoint_mem Ω hs hst, fun hint ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hnorm : 0 < ‖t - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hst.symm)
  let δ : ℝ := (ε / 2) / ‖t - s‖
  have hδ : 0 < δ := div_pos (half_pos hε) hnorm
  have hRpos : 0 < rayExitTime Ω s t := by linarith [one_lt_rayExitTime Ω ht hst]
  have hmem : s + (rayExitTime Ω s t + δ) • (t - s) ∈ Ω.toSet := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : s + (rayExitTime Ω s t + δ) • (t - s) - rayExitPoint Ω s t = δ • (t - s) := by
      rw [rayExitPoint_eq_add_smul]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg hδ.le]
    have hmul : δ * ‖t - s‖ = ε / 2 := div_mul_cancel₀ (ε / 2) hnorm.ne'
    linarith
  exact not_mem_of_gt_rayExitTime Ω hst (by linarith) (by linarith) hmem

/-- Uniqueness characterization: if `r > 0` and `s + r • (t - s) ∈ frontier Ω`, then
`rayExitTime Ω s t = r`. -/
theorem rayExitTime_eq_of_frontier {d : ℕ} (Ω : FullConvexBody d)
    {s t : EuclideanSpace ℝ (Fin d)} (hs : s ∈ Ω.int) (hst : s ≠ t)
    {r : ℝ} (hr : 0 < r) (hfr : s + r • (t - s) ∈ frontier Ω.toSet) :
    rayExitTime Ω s t = r := by
  rw [frontier, Ω.isClosed.closure_eq] at hfr
  have hle : r ≤ rayExitTime Ω s t := by
    rw [rayExitTime_eq_sSup]
    exact le_csSup (bddAbove_raySet Ω hst) ⟨hr.le, hfr.1⟩
  rcases hle.lt_or_eq with hlt | heq
  · exact (hfr.2 ((FullConvexBody.mem_int_iff).mp
      (mem_int_of_lt_rayExitTime Ω hs hst hr.le hlt))).elim
  · exact heq.symm

/-- Closed-form expression for the forward Funk distance in terms of `rayExitTime`:
`funkDist Ω s t = log (rayExitTime Ω s t / (rayExitTime Ω s t - 1))`. -/
theorem funkDist_eq_log_rayExitTime {d : ℕ} (Ω : FullConvexBody d)
    {s t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Ω.int) (hst : s ≠ t) :
    funkDist Ω s t = Real.log (rayExitTime Ω s t / (rayExitTime Ω s t - 1)) := by
  have hR : 1 < rayExitTime Ω s t := one_lt_rayExitTime Ω ht hst
  have hnorm : ‖t - s‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hst.symm)
  rw [funkDist_of_ne Ω hst, rayExitPoint_eq_add_smul]
  have h1 : ‖s - (s + rayExitTime Ω s t • (t - s))‖ = rayExitTime Ω s t * ‖t - s‖ := by
    rw [show s - (s + rayExitTime Ω s t • (t - s)) = (-(rayExitTime Ω s t)) • (t - s) by module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
  have h2 : ‖t - (s + rayExitTime Ω s t • (t - s))‖ = (rayExitTime Ω s t - 1) * ‖t - s‖ := by
    rw [show t - (s + rayExitTime Ω s t • (t - s)) = (1 - rayExitTime Ω s t) • (t - s) by module,
      norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  rw [h1, h2, mul_div_mul_right _ _ hnorm]

/-- Strict positivity of the Funk distance for distinct interior points. -/
theorem funkDist_pos {d : ℕ} (Ω : FullConvexBody d)
    {s t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Ω.int) (hst : s ≠ t) :
    0 < funkDist Ω s t := by
  rw [funkDist_eq_log_rayExitTime Ω ht hst]
  have hR : 1 < rayExitTime Ω s t := one_lt_rayExitTime Ω ht hst
  exact Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))

/-- Nonnegativity of the Funk distance on `int(Ω)`. -/
theorem funkDist_nonneg {d : ℕ} (Ω : FullConvexBody d)
    {s t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Ω.int) :
    0 ≤ funkDist Ω s t := by
  by_cases h : s = t
  · subst h; simp
  · exact (funkDist_pos Ω ht h).le

/-- Forward Funk triangle inequality: `F_Ω(a, c) ≤ F_Ω(a, b) + F_Ω(b, c)` for `a, b, c ∈ int(Ω)`. -/
theorem funkDist_triangle {d : ℕ} (Ω : FullConvexBody d)
    {a b c : EuclideanSpace ℝ (Fin d)} (ha : a ∈ Ω.int) (hb : b ∈ Ω.int) (hc : c ∈ Ω.int) :
    funkDist Ω a c ≤ funkDist Ω a b + funkDist Ω b c := by
  by_cases hab : a = b
  · subst hab; simp
  by_cases hbc : b = c
  · subst hbc; simp
  by_cases hac : a = c
  · subst hac; simp; linarith [funkDist_pos Ω hb hab, funkDist_pos Ω ha hbc]
  rw [funkDist_eq_log_rayExitTime Ω hc hac, funkDist_eq_log_rayExitTime Ω hb hab,
    funkDist_eq_log_rayExitTime Ω hc hbc]
  set r₁ := rayExitTime Ω a b
  set r₂ := rayExitTime Ω b c
  set r₃ := rayExitTime Ω a c
  have hr₁ : 1 < r₁ := one_lt_rayExitTime Ω hb hab
  have hr₂ : 1 < r₂ := one_lt_rayExitTime Ω hc hbc
  have hr₃ : 1 < r₃ := one_lt_rayExitTime Ω hc hac
  have hq₁ : 0 < r₁ / (r₁ - 1) := div_pos (by linarith) (by linarith)
  have hq₂ : 0 < r₂ / (r₂ - 1) := div_pos (by linarith) (by linarith)
  have hq₃ : 0 < r₃ / (r₃ - 1) := div_pos (by linarith) (by linarith)
  rw [← Real.log_mul hq₁.ne' hq₂.ne']
  apply Real.log_le_log hq₃
  let y₁ := rayExitPoint Ω a b
  let y₂ := rayExitPoint Ω b c
  have hy₁ : y₁ ∈ Ω.toSet := rayExitPoint_mem Ω ha hab
  have hy₂ : y₂ ∈ Ω.toSet := rayExitPoint_mem Ω hb hbc
  let lam : ℝ := 1 / r₁
  let mu : ℝ := 1 / r₂
  have hlam0 : 0 < lam := div_pos one_pos (by linarith)
  have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr hr₁
  have hmu0 : 0 < mu := div_pos one_pos (by linarith)
  have hmu1 : mu < 1 := (div_lt_one (by linarith)).mpr hr₂
  let prod : ℝ := (1 - lam) * (1 - mu)
  have hprod0 : 0 < prod := mul_pos (by linarith) (by linarith)
  have hprod1 : prod < 1 := by nlinarith
  let denom : ℝ := 1 - prod
  have hdenom0 : 0 < denom := sub_pos.mpr hprod1
  let α : ℝ := ((1 - mu) * lam) / denom
  let β : ℝ := mu / denom
  have hα0 : 0 ≤ α := div_nonneg (mul_nonneg (by linarith) hlam0.le) hdenom0.le
  have hβ0 : 0 ≤ β := div_nonneg hmu0.le hdenom0.le
  have hαβ : α + β = 1 := by
    have hnum : (1 - mu) * lam + mu = denom := by
      simp only [denom, prod]; ring
    simp only [α, β, ← add_div, hnum, div_self hdenom0.ne']
  let w : EuclideanSpace ℝ (Fin d) := α • y₁ + β • y₂
  have hw_mem : w ∈ Ω.toSet := Ω.convex hy₁ hy₂ hα0 hβ0 hαβ
  have hw_ray : w = a + (1 / denom) • (c - a) := by
    have hb_eq : b = (1 - lam) • a + lam • y₁ := by
      have hlam_r1 : lam * r₁ = 1 := one_div_mul_cancel (by linarith : r₁ ≠ 0)
      rw [show y₁ = a + r₁ • (b - a) from rayExitPoint_eq_add_smul Ω a b, smul_add, smul_smul,
        hlam_r1]
      module
    have hc_eq : c = (1 - mu) • b + mu • y₂ := by
      have hmu_r2 : mu * r₂ = 1 := one_div_mul_cancel (by linarith : r₂ ≠ 0)
      rw [show y₂ = b + r₂ • (c - b) from rayExitPoint_eq_add_smul Ω b c, smul_add, smul_smul,
        hmu_r2]
      module
    have hc_combo : c = prod • a + denom • w := by
      rw [hc_eq, hb_eq]
      simp only [w, α, β, prod, smul_add, smul_smul, mul_div_cancel₀ _ hdenom0.ne']
      module
    have hc_sub : c - a = denom • (w - a) := by
      rw [hc_combo]; simp only [denom]; module
    have hwa : w - a = (1 / denom) • (c - a) := by
      rw [hc_sub, smul_smul, one_div, inv_mul_cancel₀ hdenom0.ne', one_smul]
    calc w = a + (w - a) := by module
      _ = a + (1 / denom) • (c - a) := by rw [hwa]
  have hinv_le : 1 / denom ≤ r₃ := by
    change 1 / denom ≤ rayExitTime Ω a c
    rw [rayExitTime_eq_sSup]
    exact le_csSup (bddAbove_raySet Ω hac) ⟨div_nonneg zero_le_one hdenom0.le, hw_ray ▸ hw_mem⟩
  have hinv_eq : 1 / denom = (r₁ * r₂) / (r₁ + r₂ - 1) := by
    have hr1_ne : r₁ ≠ 0 := by linarith
    have hr2_ne : r₂ ≠ 0 := by linarith
    have hdenom_eq : denom = (r₁ + r₂ - 1) / (r₁ * r₂) := by
      simp only [denom, prod, lam, mu]
      field_simp [hr1_ne, hr2_ne]
      ring
    rw [hdenom_eq, one_div_div]
  have hkey : (r₁ * r₂) / (r₁ + r₂ - 1) ≤ r₃ := hinv_eq ▸ hinv_le
  have hdenom_pos : 0 < r₁ + r₂ - 1 := by linarith
  have hmul : r₁ * r₂ ≤ r₃ * (r₁ + r₂ - 1) := (div_le_iff₀ hdenom_pos).mp hkey
  rw [div_mul_div_comm,
    div_le_div_iff₀ (by linarith : 0 < r₃ - 1) (by nlinarith : 0 < (r₁ - 1) * (r₂ - 1))]
  nlinarith

/-- Collinear-boundary-exit equality for the Funk metric (`main.tex:139`, used in Lemma
`3edgeLine` at `main.tex:319`): if `r_Ω(a, b)`, `r_Ω(b, c)`, and `r_Ω(a, c)` lie on a common
supporting hyperplane `L(x) + k = 0` with `L(x) + k > 0` on `int(Ω)`, then
`F_Ω(a, c) = F_Ω(a, b) + F_Ω(b, c)`. -/
theorem funkDist_triangle_eq_of_common_face {d : ℕ} (Ω : FullConvexBody d)
    {a b c : EuclideanSpace ℝ (Fin d)} (ha : a ∈ Ω.int) (hb : b ∈ Ω.int) (hc : c ∈ Ω.int)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (k : ℝ)
    (hL_pos : ∀ x ∈ Ω.int, 0 < L x + k)
    (h1 : L (rayExitPoint Ω a b) + k = 0)
    (h2 : L (rayExitPoint Ω b c) + k = 0)
    (h3 : L (rayExitPoint Ω a c) + k = 0) :
    funkDist Ω a c = funkDist Ω a b + funkDist Ω b c := by
  have hratio : ∀ {x y : EuclideanSpace ℝ (Fin d)}, x ∈ Ω.int → y ∈ Ω.int → x ≠ y →
      L (rayExitPoint Ω x y) + k = 0 →
      funkDist Ω x y = Real.log ((L x + k) / (L y + k)) := by
    intro x y hx hy hxy h0
    rw [funkDist_eq_log_rayExitTime Ω hy hxy]
    set r := rayExitTime Ω x y
    have hr : 1 < r := one_lt_rayExitTime Ω hy hxy
    have hLy : 0 < L y + k := hL_pos y hy
    have hexp : L (rayExitPoint Ω x y) + k = (1 - r) * (L x + k) + r * (L y + k) := by
      simp only [rayExitPoint_eq_add_smul, map_add, map_smul, map_sub, smul_eq_mul]
      ring
    rw [hexp] at h0
    have heq : r / (r - 1) = (L x + k) / (L y + k) := by
      rw [div_eq_div_iff (by linarith) hLy.ne']
      linarith
    rw [heq]
  rw [hratio ha hc hac h3, hratio ha hb hab h1, hratio hb hc hbc h2]
  have hLa : 0 < L a + k := hL_pos a ha
  have hLb : 0 < L b + k := hL_pos b hb
  have hLc : 0 < L c + k := hL_pos c hc
  rw [← Real.log_mul (div_pos hLa hLb).ne' (div_pos hLb hLc).ne']
  congr 1
  field_simp

/-- Characterization of the Hilbert metric as the average of the forward and backward Funk
metrics (`main.tex:139`): `H_Ω(s, t) = (1 / 2) * (F_Ω(s, t) + F_Ω(t, s))`. -/
theorem hilbertDist_eq_half_funk {d : ℕ} (Ω : FullConvexBody d)
    {s t : EuclideanSpace ℝ (Fin d)} (hs : s ∈ Ω.int) (ht : t ∈ Ω.int) :
    hilbertDist Ω s t = (1 / 2 : ℝ) * (funkDist Ω s t + funkDist Ω t s) := by
  by_cases hst : s = t
  · subst hst; simp
  rw [hilbertDist_of_ne Ω hst, funkDist_eq_log_rayExitTime Ω ht hst,
    funkDist_eq_log_rayExitTime Ω hs (Ne.symm hst)]
  set ry := rayExitTime Ω s t
  set rx := rayExitTime Ω t s
  have hry : 1 < ry := one_lt_rayExitTime Ω ht hst
  have hrx : 1 < rx := one_lt_rayExitTime Ω hs (Ne.symm hst)
  have hu : t - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hst)
  have hs_eq : s = s + (0 : ℝ) • (t - s) := by simp
  have ht_eq : t = s + (1 : ℝ) • (t - s) := by module
  have hy_eq : rayExitPoint Ω s t = s + ry • (t - s) := rayExitPoint_eq_add_smul Ω s t
  have hx_eq : rayExitPoint Ω t s = s + (1 - rx) • (t - s) := by
    rw [rayExitPoint_eq_add_smul]; module
  have hcr : signedCrossRatio s t (rayExitPoint Ω s t) (rayExitPoint Ω t s) =
      (ry / (ry - 1)) * (rx / (rx - 1)) := by
    have hcr_eq : signedCrossRatio s t (rayExitPoint Ω s t) (rayExitPoint Ω t s) =
        signedCrossRatio (s + (0 : ℝ) • (t - s)) (s + (1 : ℝ) • (t - s))
          (s + ry • (t - s)) (s + (1 - rx) • (t - s)) := by
      rw [← hs_eq, ← ht_eq, ← hy_eq, ← hx_eq]
    rw [hcr_eq, signedCrossRatio_of_collinear_param hu (by norm_num : (0 : ℝ) ≠ 1),
      realCrossRatio_eq]
    have h1 : ry - 1 ≠ 0 := by linarith
    have h1' : 1 - ry ≠ 0 := by linarith
    have h2 : rx - 1 ≠ 0 := by linarith
    have h2' : 0 - (1 - rx) ≠ 0 := by linarith
    field_simp [h1, h1', h2, h2']
    ring
  rw [hcr, Real.log_mul (div_pos (by linarith) (by linarith)).ne'
    (div_pos (by linarith) (by linarith)).ne']

/-- Symmetry of the Hilbert metric: `H_Ω(s, t) = H_Ω(t, s)` (`main.tex:139`). -/
theorem hilbertDist_comm {d : ℕ} (Ω : FullConvexBody d)
    {s t : EuclideanSpace ℝ (Fin d)} (hs : s ∈ Ω.int) (ht : t ∈ Ω.int) :
    hilbertDist Ω s t = hilbertDist Ω t s := by
  rw [hilbertDist_eq_half_funk Ω hs ht, hilbertDist_eq_half_funk Ω ht hs, add_comm]

/-- Strict positivity of the Hilbert metric for distinct interior points. -/
theorem hilbertDist_pos {d : ℕ} (Ω : FullConvexBody d)
    {s t : EuclideanSpace ℝ (Fin d)} (hs : s ∈ Ω.int) (ht : t ∈ Ω.int) (hst : s ≠ t) :
    0 < hilbertDist Ω s t := by
  rw [hilbertDist_eq_half_funk Ω hs ht]
  linarith [funkDist_pos Ω ht hst, funkDist_pos Ω hs (Ne.symm hst)]

/-- Nonnegativity of the Hilbert metric on `int(Ω)`. -/
theorem hilbertDist_nonneg {d : ℕ} (Ω : FullConvexBody d)
    {s t : EuclideanSpace ℝ (Fin d)} (hs : s ∈ Ω.int) (ht : t ∈ Ω.int) :
    0 ≤ hilbertDist Ω s t := by
  by_cases h : s = t
  · subst h; simp
  · exact (hilbertDist_pos Ω hs ht h).le

/-- Identity of indiscernibles for the Hilbert metric on `int(Ω)`. -/
theorem hilbertDist_eq_zero_iff {d : ℕ} (Ω : FullConvexBody d)
    {s t : EuclideanSpace ℝ (Fin d)} (hs : s ∈ Ω.int) (ht : t ∈ Ω.int) :
    hilbertDist Ω s t = 0 ↔ s = t := by
  constructor
  · intro h0; by_contra hne; exact (hilbertDist_pos Ω hs ht hne).ne' h0
  · rintro rfl; exact hilbertDist_self Ω s

/-- Triangle inequality for the Hilbert metric on `int(Ω)` (`main.tex:139`). -/
theorem hilbertDist_triangle {d : ℕ} (Ω : FullConvexBody d)
    {a b c : EuclideanSpace ℝ (Fin d)} (ha : a ∈ Ω.int) (hb : b ∈ Ω.int) (hc : c ∈ Ω.int) :
    hilbertDist Ω a c ≤ hilbertDist Ω a b + hilbertDist Ω b c := by
  rw [hilbertDist_eq_half_funk Ω ha hc, hilbertDist_eq_half_funk Ω ha hb,
    hilbertDist_eq_half_funk Ω hb hc]
  linarith [funkDist_triangle Ω ha hb hc, funkDist_triangle Ω hc hb ha]

/-- The interior `HilbertPoint Ω` of any full-dimensional convex body $\Omega \subset \mathbb{R}^d$
is a genuine `MetricSpace` under the Hilbert distance `hilbertDist Ω` (`main.tex:139`). -/
noncomputable instance HilbertPoint.instMetricSpace {d : ℕ} (Ω : FullConvexBody d) :
    MetricSpace (HilbertPoint Ω) where
  dist p q := hilbertDist Ω p.val q.val
  dist_self p := hilbertDist_self Ω p.val
  dist_comm p q := hilbertDist_comm Ω p.mem_int q.mem_int
  dist_triangle p q r := hilbertDist_triangle Ω p.mem_int q.mem_int r.mem_int
  eq_of_dist_eq_zero {p q} h :=
    HilbertPoint.ext ((hilbertDist_eq_zero_iff Ω p.mem_int q.mem_int).mp h)

/-- Lower bound comparing Hilbert distance to Euclidean distance: if `Ω ⊆ closedBall 0 R`, then
`(1 / 2) * log (1 + ‖s - t‖ / (2 * R)) ≤ H_Ω(s, t)` for all `s, t ∈ int(Ω)`. -/
theorem half_log_le_hilbertDist {d : ℕ} (Ω : FullConvexBody d)
    {R : ℝ} (hR : 0 < R) (hΩ : Ω.toSet ⊆ Metric.closedBall 0 R)
    {s t : EuclideanSpace ℝ (Fin d)} (hs : s ∈ Ω.int) (ht : t ∈ Ω.int) :
    (1 / 2 : ℝ) * Real.log (1 + ‖s - t‖ / (2 * R)) ≤ hilbertDist Ω s t := by
  by_cases hst : s = t
  · subst hst; simp
  rw [hilbertDist_eq_half_funk Ω hs ht]
  have hfunk_nonneg : 0 ≤ funkDist Ω t s := funkDist_nonneg Ω hs
  have h1 : Real.log (1 + ‖s - t‖ / (2 * R)) ≤ funkDist Ω s t := by
    rw [funkDist_eq_log_rayExitTime Ω ht hst]
    have hr : 1 < rayExitTime Ω s t := one_lt_rayExitTime Ω ht hst
    have hy : rayExitPoint Ω s t ∈ Ω.toSet := rayExitPoint_mem Ω hs hst
    have hys : ‖rayExitPoint Ω s t - s‖ ≤ 2 * R := by
      have hyR : ‖rayExitPoint Ω s t‖ ≤ R := by simpa [Metric.mem_closedBall] using hΩ hy
      have hsR : ‖s‖ ≤ R := by simpa [Metric.mem_closedBall] using hΩ (Ω.int_subset hs)
      calc ‖rayExitPoint Ω s t - s‖
          ≤ ‖rayExitPoint Ω s t‖ + ‖s‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add hyR hsR
        _ = 2 * R := by ring
    have hnorm_eq : ‖rayExitPoint Ω s t - s‖ = rayExitTime Ω s t * ‖t - s‖ := by
      rw [rayExitPoint_eq_add_smul, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by linarith)]
    have hnorm_pos : 0 < ‖t - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hst))
    have hR_le : rayExitTime Ω s t ≤ 2 * R / ‖t - s‖ := by
      rw [le_div_iff₀ hnorm_pos, ← hnorm_eq]; exact hys
    apply Real.log_le_log (by positivity)
    rw [norm_sub_rev s t]
    have hfrac : rayExitTime Ω s t / (rayExitTime Ω s t - 1) =
        1 + 1 / (rayExitTime Ω s t - 1) := by
      have : rayExitTime Ω s t - 1 ≠ 0 := by linarith
      field_simp [this]; ring
    rw [hfrac]
    have hle1 : rayExitTime Ω s t - 1 ≤ 2 * R / ‖t - s‖ := by linarith
    have hinv : ‖t - s‖ / (2 * R) ≤ 1 / (rayExitTime Ω s t - 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have : (rayExitTime Ω s t - 1) * ‖t - s‖ ≤ 2 * R := (le_div_iff₀ hnorm_pos).mp hle1
      linarith
    linarith
  linarith

/-- Upper bound on the Hilbert distance inside a Euclidean ball `ball c δ ⊆ Ω`: for
`p ∈ ball c (δ / 2)`, `H_Ω(c, p) ≤ log (δ / (δ - 2 * ‖p - c‖))`. -/
theorem hilbertDist_le_log_of_ball {d : ℕ} (Ω : FullConvexBody d)
    {c : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ : 0 < δ) (hball : Metric.ball c δ ⊆ Ω.toSet)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ Metric.ball c (δ / 2)) :
    hilbertDist Ω c p ≤ Real.log (δ / (δ - 2 * ‖p - c‖)) := by
  have hc : c ∈ Ω.int := by
    rw [FullConvexBody.mem_int_iff, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    exact ⟨δ, hδ, hball⟩
  have hp_dist : ‖p - c‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
  have hp_int : p ∈ Ω.int := by
    rw [FullConvexBody.mem_int_iff, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨δ / 2, half_pos hδ, fun q hq ↦ hball ?_⟩
    rw [Metric.mem_ball] at hq hp ⊢
    calc dist q c ≤ dist q p + dist p c := dist_triangle q p c
      _ < δ / 2 + δ / 2 := add_lt_add hq hp
      _ = δ := add_halves δ
  by_cases hcp : c = p
  · subst hcp
    simp only [hilbertDist_self, sub_self, norm_zero, mul_zero, sub_zero, div_self hδ.ne',
      Real.log_one, le_refl]
  rw [hilbertDist_eq_half_funk Ω hc hp_int, funkDist_eq_log_rayExitTime Ω hp_int hcp,
    funkDist_eq_log_rayExitTime Ω hc (Ne.symm hcp)]
  have hnorm : 0 < ‖p - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hcp))
  have hden_pos : 0 < δ - 2 * ‖p - c‖ := by linarith
  have h1 : ∀ ε : ℝ, 0 < ε → ε < δ - ‖p - c‖ →
      (δ - ε) / ‖p - c‖ ≤ rayExitTime Ω c p ∧
      (δ - ‖p - c‖ - ε) / ‖p - c‖ ≤ rayExitTime Ω p c := by
    intro ε hε hε_lt
    constructor
    · rw [rayExitTime_eq_sSup]
      apply le_csSup (bddAbove_raySet Ω hcp)
      refine ⟨div_nonneg (by linarith) hnorm.le, hball ?_⟩
      rw [Metric.mem_ball, dist_eq_norm,
        show c + ((δ - ε) / ‖p - c‖) • (p - c) - c = ((δ - ε) / ‖p - c‖) • (p - c) by module,
        norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hnorm.le),
        div_mul_cancel₀ _ hnorm.ne']
      linarith
    · rw [rayExitTime_eq_sSup]
      apply le_csSup (bddAbove_raySet Ω (Ne.symm hcp))
      refine ⟨div_nonneg (by linarith) hnorm.le, hball ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hle_tri : ‖p + ((δ - ‖p - c‖ - ε) / ‖p - c‖) • (c - p) - c‖ ≤
          ‖p - c‖ + ‖((δ - ‖p - c‖ - ε) / ‖p - c‖) • (c - p)‖ := by
        calc ‖p + ((δ - ‖p - c‖ - ε) / ‖p - c‖) • (c - p) - c‖
            = ‖(p - c) + ((δ - ‖p - c‖ - ε) / ‖p - c‖) • (c - p)‖ := by congr 1; module
          _ ≤ ‖p - c‖ + ‖((δ - ‖p - c‖ - ε) / ‖p - c‖) • (c - p)‖ := norm_add_le _ _
      have hnorm2 : ‖((δ - ‖p - c‖ - ε) / ‖p - c‖) • (c - p)‖ = δ - ‖p - c‖ - ε := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hnorm.le),
          norm_sub_rev c p, div_mul_cancel₀ _ hnorm.ne']
      linarith
  have hrcp_gt : 1 < rayExitTime Ω c p := one_lt_rayExitTime Ω hp_int hcp
  have hrpc_gt : 1 < rayExitTime Ω p c := one_lt_rayExitTime Ω hc (Ne.symm hcp)
  have hge_cp : δ - ‖p - c‖ ≤ rayExitTime Ω c p * ‖p - c‖ := by
    have h := (h1 (‖p - c‖) hnorm (by linarith)).1
    exact (div_le_iff₀ hnorm).mp h
  have hge_pc : δ / 2 ≤ rayExitTime Ω p c * ‖p - c‖ := by
    by_contra hlt
    push Not at hlt
    set ε := (δ / 2 - rayExitTime Ω p c * ‖p - c‖) / 2 with hε_def
    have hε_pos : 0 < ε := by rw [hε_def]; linarith
    have hε_lt : ε < δ - ‖p - c‖ := by
      rw [hε_def]
      linarith [mul_pos (by linarith : 0 < rayExitTime Ω p c) hnorm]
    have h2 := (h1 ε hε_pos hε_lt).2
    have h3 : δ - ‖p - c‖ - ε ≤ rayExitTime Ω p c * ‖p - c‖ := (div_le_iff₀ hnorm).mp h2
    rw [hε_def] at h3
    linarith
  have hbound_cp : rayExitTime Ω c p / (rayExitTime Ω c p - 1) ≤ δ / (δ - 2 * ‖p - c‖) := by
    rw [div_le_div_iff₀ (by linarith) hden_pos]; nlinarith
  have hbound_pc : rayExitTime Ω p c / (rayExitTime Ω p c - 1) ≤ δ / (δ - 2 * ‖p - c‖) := by
    rw [div_le_div_iff₀ (by linarith) hden_pos]; nlinarith
  have hlog1 := Real.log_le_log (div_pos (by linarith) (by linarith)) hbound_cp
  have hlog2 := Real.log_le_log (div_pos (by linarith) (by linarith)) hbound_pc
  linarith

/-- Every open Hilbert ball of positive radius around `c ∈ int(Ω)` contains a nonempty Euclidean
open ball around `c`. -/
theorem exists_euclideanBall_subset_hilbertOpenBall {d : ℕ} (Ω : FullConvexBody d)
    {c : EuclideanSpace ℝ (Fin d)} (hc : c ∈ Ω.int) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, Metric.ball c ε ⊆ hilbertOpenBall Ω c r := by
  rw [FullConvexBody.mem_int_iff] at hc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  let ε : ℝ := (δ / 2) * (1 - Real.exp (-r))
  have hexp_neg_lt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  have hexp_neg_pos : 0 < Real.exp (-r) := Real.exp_pos (-r)
  have hε : 0 < ε := mul_pos (half_pos hδ) (sub_pos.mpr hexp_neg_lt)
  refine ⟨ε, hε, fun p hp ↦ ?_⟩
  have hp_norm : ‖p - c‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hp
  have hp_half : ‖p - c‖ < δ / 2 := by
    have : ε < δ / 2 := by dsimp only [ε]; nlinarith
    linarith
  have hp_ball_half : p ∈ Metric.ball c (δ / 2) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hp_half
  have hp_int : p ∈ Ω.int := by
    rw [FullConvexBody.mem_int_iff, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨δ / 2, half_pos hδ, fun q hq ↦ hball ?_⟩
    rw [Metric.mem_ball] at hq hp_ball_half ⊢
    linarith [dist_triangle q p c]
  rw [mem_hilbertOpenBall_iff]
  refine ⟨hp_int, ?_⟩
  calc hilbertDist Ω c p ≤ Real.log (δ / (δ - 2 * ‖p - c‖)) :=
        hilbertDist_le_log_of_ball Ω hδ hball hp_ball_half
    _ < Real.log (Real.exp r) := by
        apply Real.log_lt_log (div_pos hδ (by linarith))
        rw [div_lt_iff₀ (by linarith)]
        have h1 : δ * Real.exp (-r) < δ - 2 * ‖p - c‖ := by
          have : 2 * ε = δ * (1 - Real.exp (-r)) := by simp only [ε]; ring
          linarith
        have h2 : δ * (Real.exp (-r) * Real.exp r) = δ := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        nlinarith [Real.exp_pos r]
    _ = r := Real.log_exp r

/-- Every Euclidean open ball around `c ∈ int(Ω)` contains a Hilbert open ball of some positive
radius `r > 0` (`main.tex:391`). -/
theorem exists_hilbertOpenBall_subset_euclideanBall {d : ℕ} (Ω : FullConvexBody d)
    {c : EuclideanSpace ℝ (Fin d)} (hc : c ∈ Ω.int) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, hilbertOpenBall Ω c r ⊆ Metric.ball c ε := by
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d)) |>.mp
    Ω.isBounded
  let R : ℝ := max R₀ 1
  have hR : 0 < R := by positivity
  have hΩ : Ω.toSet ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  let r : ℝ := (1 / 2 : ℝ) * Real.log (1 + ε / (2 * R))
  have hr : 0 < r :=
    mul_pos (by norm_num) (Real.log_pos (by linarith [div_pos hε (by linarith : 0 < 2 * R)]))
  refine ⟨r, hr, fun p hp ↦ ?_⟩
  obtain ⟨hp_int, hp_lt⟩ := mem_hilbertOpenBall_iff.mp hp
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have hlb := half_log_le_hilbertDist Ω hR hΩ hc hp_int
  have hlog : Real.log (1 + ‖c - p‖ / (2 * R)) < Real.log (1 + ε / (2 * R)) := by
    simp only [r] at hp_lt; linarith
  have harg : 1 + ‖c - p‖ / (2 * R) < 1 + ε / (2 * R) := by
    by_contra hge; push Not at hge
    exact hlog.not_ge (Real.log_le_log (by positivity) hge)
  exact (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * R)).mp (by linarith)

/-- Projective invariance of the Hilbert metric (`main.tex:277`): an invertible projective
transformation `A` with positive denominator on `Ω` mapping `Ω` onto `Ω'` is an isometry
between `H_Ω` and `H_{Ω'}` on `int(Ω)`. -/
theorem hilbertDist_projApply {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : A.det ≠ 0) {Ω Ω' : FullConvexBody d}
    (hden : ∀ p ∈ Ω.toSet, 0 < projDenom A p)
    (hmap : projApply A '' Ω.toSet = Ω'.toSet)
    (hint : ∀ p ∈ Ω.int, projApply A p ∈ Ω'.int)
    {s t : EuclideanSpace ℝ (Fin d)} (hs : s ∈ Ω.int) (ht : t ∈ Ω.int) :
    hilbertDist Ω' (projApply A s) (projApply A t) = hilbertDist Ω s t := by
  by_cases hst : s = t
  · subst hst; simp
  have hst' : projApply A s ≠ projApply A t := fun heq ↦
    hst (projApply_inj_of_det_ne_zero hA (hden s (Ω.int_subset hs)).ne'
      (hden t (Ω.int_subset ht)).ne' heq)
  have hexit : ∀ {x y : EuclideanSpace ℝ (Fin d)}, x ∈ Ω.int → y ∈ Ω.int → x ≠ y →
      rayExitPoint Ω' (projApply A x) (projApply A y) = projApply A (rayExitPoint Ω x y) := by
    intro x y hx hy hxy
    have hxy' : projApply A x ≠ projApply A y := fun heq ↦
      hxy (projApply_inj_of_det_ne_zero hA (hden x (Ω.int_subset hx)).ne'
        (hden y (Ω.int_subset hy)).ne' heq)
    set r := rayExitTime Ω x y
    have hr : 1 < r := one_lt_rayExitTime Ω hy hxy
    have hzx : rayExitPoint Ω x y ∈ Ω.toSet := rayExitPoint_mem Ω hx hxy
    have hdx : 0 < projDenom A x := hden x (Ω.int_subset hx)
    have hdy : 0 < projDenom A y := hden y (Ω.int_subset hy)
    have hdz : 0 < projDenom A (rayExitPoint Ω x y) := hden _ hzx
    obtain ⟨hden_line, hline⟩ := projApply_line_param A x (y - x)
    have hx0 : x + (0 : ℝ) • (y - x) = x := by simp
    have hy1 : x + (1 : ℝ) • (y - x) = y := by module
    have hz_eq : x + r • (y - x) = rayExitPoint Ω x y := (rayExitPoint_eq_add_smul Ω x y).symm
    have hline_y := hline 1 0 (by rw [hy1]; exact hdy.ne') (by rw [hx0]; exact hdx.ne')
    have hline_z := hline r 0 (by rw [hz_eq]; exact hdz.ne') (by rw [hx0]; exact hdx.ne')
    rw [hx0, hy1] at hline_y
    rw [hx0, hz_eq] at hline_z
    let r' : ℝ := r * projDenom A y / projDenom A (rayExitPoint Ω x y)
    have hr' : 0 < r' := div_pos (mul_pos (by linarith) hdy) hdz
    have hstep : projApply A (rayExitPoint Ω x y) =
        projApply A x + r' • (projApply A y - projApply A x) := by
      have hdiff : projApply A y - projApply A x =
          ((1 - 0) / (projDenom A y * projDenom A x)) •
            WithLp.toLp 2 (fun i : Fin d ↦
              (A.mulVec (homog x)) (Fin.last d) *
                (A.mulVec (Fin.snoc (fun j ↦ (y - x) j) 0)) i.castSucc -
              (A.mulVec (Fin.snoc (fun j ↦ (y - x) j) 0)) (Fin.last d) *
                (A.mulVec (homog x)) i.castSucc) := by
        rw [hline_y]; module
      rw [hline_z, hdiff, smul_smul]
      congr 2
      simp only [r']
      field_simp [hdx.ne', hdy.ne', hdz.ne']
      ring
    have hfr' : projApply A (rayExitPoint Ω x y) ∈ frontier Ω'.toSet := by
      rw [frontier, Ω'.isClosed.closure_eq]
      refine ⟨by rw [← hmap]; exact ⟨_, hzx, rfl⟩, fun hint_z ↦ ?_⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint_z)
      have hcont_den : Continuous (fun ρ : ℝ ↦ projDenom A (x + ρ • (y - x))) := by
        have : (fun ρ : ℝ ↦ projDenom A (x + ρ • (y - x))) =
            fun ρ ↦ (A.mulVec (homog x)) (Fin.last d) +
              ρ * (A.mulVec (Fin.snoc (fun j ↦ (y - x) j) 0)) (Fin.last d) :=
          funext hden_line
        rw [this]; fun_prop
      have hopen_pos : IsOpen {ρ : ℝ | 0 < projDenom A (x + ρ • (y - x))} :=
        isOpen_lt continuous_const hcont_den
      have hr_mem : r ∈ {ρ : ℝ | 0 < projDenom A (x + ρ • (y - x))} := by
        change 0 < projDenom A (x + r • (y - x)); rwa [hz_eq]
      obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp hopen_pos r hr_mem
      have hcont_img : ContinuousAt (fun ρ : ℝ ↦ projApply A (x + ρ • (y - x))) r := by
        have hfun : (fun ρ : ℝ ↦ projApply A (x + ρ • (y - x))) =
            fun ρ ↦ WithLp.toLp 2 (fun i : Fin d ↦
              ((A.mulVec (homog x)) i.castSucc +
                ρ * (A.mulVec (Fin.snoc (fun j ↦ (y - x) j) 0)) i.castSucc) /
              projDenom A (x + ρ • (y - x))) := by
          ext ρ i
          simp only [projApply_apply]
          have hhom : homog (x + ρ • (y - x)) =
              homog x + ρ • Fin.snoc (fun j ↦ (y - x) j) 0 := by
            ext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
            · simp [homog_last]
            · simp [homog_castSucc]
          rw [hhom, Matrix.mulVec_add, Matrix.mulVec_smul]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hfun]
        have hcomp : ContinuousAt
            (fun ρ : ℝ ↦ fun i : Fin d ↦
              ((A.mulVec (homog x)) i.castSucc +
                ρ * (A.mulVec (Fin.snoc (fun j ↦ (y - x) j) 0)) i.castSucc) /
              projDenom A (x + ρ • (y - x))) r := by
          refine continuousAt_pi.mpr fun i ↦
            ContinuousAt.div ?_ hcont_den.continuousAt (by rw [hz_eq]; exact hdz.ne')
          fun_prop
        exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).continuousAt.comp hcomp
      obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.continuousAt_iff.mp hcont_img ε hε
      let δ : ℝ := min (δ₁ / 2) (δ₂ / 2)
      have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hδ₂)
      have hδ_den : 0 < projDenom A (x + (r + δ) • (y - x)) := by
        apply hsub₁
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
      have hδ_in_ball : projApply A (x + (r + δ) • (y - x)) ∈
          Metric.ball (projApply A (rayExitPoint Ω x y)) ε := by
        have hdist := hsub₂ (by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
          exact (min_le_right _ _).trans_lt (half_lt_self hδ₂))
        simpa [Metric.mem_ball, hz_eq] using hdist
      have hδ_in_Ω' : projApply A (x + (r + δ) • (y - x)) ∈ Ω'.toSet := hball hδ_in_ball
      rw [← hmap] at hδ_in_Ω'
      obtain ⟨q, hq_mem, hq_eq⟩ := hδ_in_Ω'
      have hq_is : q = x + (r + δ) • (y - x) :=
        projApply_inj_of_det_ne_zero hA (hden q hq_mem).ne' hδ_den.ne' hq_eq
      rw [hq_is] at hq_mem
      exact not_mem_of_gt_rayExitTime Ω hxy (by linarith) (by linarith) hq_mem
    have hr'_eq : rayExitTime Ω' (projApply A x) (projApply A y) = r' :=
      rayExitTime_eq_of_frontier Ω' (hint x hx) hxy' hr' (hstep ▸ hfr')
    rw [rayExitPoint_eq_add_smul, hr'_eq, ← hstep]
  rw [hilbertDist_of_ne Ω hst, hilbertDist_of_ne Ω' hst',
    hexit hs ht hst, hexit ht hs (Ne.symm hst)]
  have hs_eq : s = s + (0 : ℝ) • (t - s) := by simp
  have ht_eq : t = s + (1 : ℝ) • (t - s) := by module
  have hy_eq : rayExitPoint Ω s t = s + rayExitTime Ω s t • (t - s) :=
    rayExitPoint_eq_add_smul Ω s t
  have hx_eq : rayExitPoint Ω t s = s + (1 - rayExitTime Ω t s) • (t - s) := by
    rw [rayExitPoint_eq_add_smul]; module
  congr 2
  have hcr_lhs : signedCrossRatio (projApply A s) (projApply A t)
      (projApply A (rayExitPoint Ω s t)) (projApply A (rayExitPoint Ω t s)) =
      signedCrossRatio (projApply A (s + (0 : ℝ) • (t - s))) (projApply A (s + (1 : ℝ) • (t - s)))
        (projApply A (s + rayExitTime Ω s t • (t - s)))
        (projApply A (s + (1 - rayExitTime Ω t s) • (t - s))) := by
    rw [← hs_eq, ← ht_eq, ← hy_eq, ← hx_eq]
  have hcr_rhs : signedCrossRatio s t (rayExitPoint Ω s t) (rayExitPoint Ω t s) =
      signedCrossRatio (s + (0 : ℝ) • (t - s)) (s + (1 : ℝ) • (t - s))
        (s + rayExitTime Ω s t • (t - s)) (s + (1 - rayExitTime Ω t s) • (t - s)) := by
    rw [← hs_eq, ← ht_eq, ← hy_eq, ← hx_eq]
  rw [hcr_lhs, hcr_rhs]
  exact signedCrossRatio_projApply hA (sub_ne_zero.mpr (Ne.symm hst)) (by norm_num : (0 : ℝ) ≠ 1)
    (by rw [← hs_eq]; exact (hden s (Ω.int_subset hs)).ne')
    (by rw [← ht_eq]; exact (hden t (Ω.int_subset ht)).ne')
    (by rw [← hy_eq]; exact (hden _ (rayExitPoint_mem Ω hs hst)).ne')
    (by rw [← hx_eq]; exact (hden _ (rayExitPoint_mem Ω ht (Ne.symm hst))).ne')

end RayExitAndHilbert

end Papers.arxiv_2304_02745

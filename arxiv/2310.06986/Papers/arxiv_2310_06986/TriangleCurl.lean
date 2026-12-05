module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Haubold, Sven Beuchler, Joachim
   Schöberl, "High Order Biorthogonal Functions in \({H}\)(curl)", arXiv:2310.06986,
   https://arxiv.org/abs/2310.06986, DOI: https://doi.org/10.1137/23m1606794. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06986.DuffyCalculus
public import Papers.arxiv_2310_06986.PetrovGalerkin

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Triangular `H(curl)` Primal and Biorthogonal Dual Basis Functions

Formalizes Section 4.2 of `arXiv:2310.06986` (`main.tex:418-606`) and the triangular
Petrov--Galerkin instantiation of Section 5 (`sec:Con`, `main.tex:924-939`) under standard Lean
axioms: Duffy factors and gradients (`eq:DualGrad`), primal basis (`Dual:BasisTrig`, `eq:TrigBase`)
with boundary tangential traces, auxiliary duals (`Tab:DualTrig`, `Dual:TrigCor`), normalized
duals (`dual:nedcor`), `triCurlProj`, and counterexamples to literal `main.tex:434, 543, 547, 549`.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_06986

open Polynomial MeasureTheory Set

private lemma contPoly1 (P : ℝ[X]) : Continuous (fun p : Vec2 ↦ P.eval (p 1)) :=
  P.continuous.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)

private lemma cont_half_pow_mul (c : ℝ) (a b : ℕ) (P Q : ℝ[X]) :
    ContinuousOn (fun y : ℝ ↦ c * ((1 - y) / 2) ^ a * ((1 - y) / 2) ^ b *
      P.eval y * Q.eval y) (Icc (-1) 1) :=
  ((((continuous_const.mul (((continuous_const.sub continuous_id).div_const 2).pow a)).mul
    (((continuous_const.sub continuous_id).div_const 2).pow b)).mul P.continuous).mul
    Q.continuous).continuousOn

private def toContTri {f : Vec2 → Vec2} (hf : ContinuousOn f refTriangle) :
    contOnSubmodule refTriangle Vec2 :=
  ⟨f, mem_contOnSubmodule_iff.mpr hf⟩

private lemma half_sub_pow_add {a b c : ℕ} (h : c = 1 + a + b) (y : ℝ) :
    ((1 - y) / 2) ^ c = ((1 - y) / 2) * (((1 - y) / 2) ^ a * ((1 - y) / 2) ^ b) := by
  rw [h, pow_add, pow_add, pow_one]; ring

/-! ### 1. Auxiliary Factors, Gradients, and Whitney Edge Vector -/

/-- Triangular Duffy factor `f_i(x, y) = \hat{L}_i(2 x / (1 - y)) ((1 - y)/2)^i`. -/
noncomputable def triF (i : ℕ) (p : Vec2) : ℝ :=
  (integratedLegendrePoly i).eval (2 * p 0 / (1 - p 1)) * ((1 - p 1) / 2) ^ i
/-- Definitional formula for `triF`. -/
theorem triF_def (i : ℕ) (p : Vec2) :
    triF i p = (integratedLegendrePoly i).eval (2 * p 0 / (1 - p 1)) * ((1 - p 1) / 2) ^ i := by
  rfl
/-- Continuity of `triF i` on `refTriangle`. -/
theorem continuousOn_triF (i : ℕ) : ContinuousOn (triF i) refTriangle :=
  continuousOn_refTriangle_scale (natDegree_integratedLegendrePoly_le i)
/-- Evaluation of `triF i` in planar Duffy coordinates away from `y = 1`. -/
theorem triF_duffy (i : ℕ) {η y : ℝ} (hy : y ≠ 1) :
    triF i (duffyTri η y) = (integratedLegendrePoly i).eval η * ((1 - y) / 2) ^ i := by
  rw [triF, two_mul_duffyTri_div hy, duffyTri_one]
/-- Triangular vertical factor `g_{ij}(y) = \hat{P}_j^{2i}(y)`. -/
noncomputable def triG (i j : ℕ) (p : Vec2) : ℝ :=
  (integratedJacobiPoly (2 * (i : ℝ)) j).eval (p 1)
/-- Definitional formula for `triG`. -/
theorem triG_def (i j : ℕ) (p : Vec2) :
    triG i j p = (integratedJacobiPoly (2 * (i : ℝ)) j).eval (p 1) := by rfl
/-- Continuity of `triG i j` on `refTriangle`. -/
theorem continuousOn_triG (i j : ℕ) : ContinuousOn (triG i j) refTriangle :=
  (contPoly1 (integratedJacobiPoly (2 * (i : ℝ)) j)).continuousOn
/-- Evaluation of `triG i j` in planar Duffy coordinates. -/
theorem triG_duffy (i j : ℕ) (η y : ℝ) :
    triG i j (duffyTri η y) = (integratedJacobiPoly (2 * (i : ℝ)) j).eval y := by simp [triG]

/-- `HasGradientAt` formula for `triF i` when `2 ≤ i` and `p 1 ≠ 1`. -/
theorem hasGradientAt_triF {i : ℕ} (hi : 2 ≤ i) {p : Vec2} (hp : p 1 ≠ 1) :
    HasGradientAt (triF i) (((1 - p 1) / 2) ^ (i - 1) •
      vec2 ((legendrePoly (i - 1)).eval (2 * p 0 / (1 - p 1)))
        ((1 / 2 : ℝ) * (legendrePoly (i - 2)).eval (2 * p 0 / (1 - p 1)))) p := by
  change HasGradientAt (fun q : Vec2 ↦
    (integratedLegendrePoly i).eval (2 * q 0 / (1 - q 1)) * ((1 - q 1) / 2) ^ i) _ p
  convert hasGradientAt_vec2_scale (integratedLegendrePoly i) (by omega : 1 ≤ i) hp using 1
  rw [derivative_integratedLegendrePoly (by omega)]
  refine ext_vec2 ?_ ?_ <;> simp only [vec2_smul, vec2_zero, vec2_one]
  · ring
  · rw [mul_eval_legendrePoly_sub_integratedLegendrePoly hi]; ring
/-- Gradient formula for `triF i` when `2 ≤ i` and `p 1 ≠ 1`. -/
theorem gradient_triF {i : ℕ} (hi : 2 ≤ i) {p : Vec2} (hp : p 1 ≠ 1) :
    gradient (triF i) p = ((1 - p 1) / 2) ^ (i - 1) •
      vec2 ((legendrePoly (i - 1)).eval (2 * p 0 / (1 - p 1)))
        ((1 / 2 : ℝ) * (legendrePoly (i - 2)).eval (2 * p 0 / (1 - p 1))) :=
  (hasGradientAt_triF hi hp).gradient
/-- `HasGradientAt` formula for `triG i j` when `1 ≤ j`. -/
theorem hasGradientAt_triG (i : ℕ) {j : ℕ} (hj : 1 ≤ j) (p : Vec2) :
    HasGradientAt (triG i j)
      (vec2 0 ((Polynomial.jacobiPoly ℝ (2 * (i : ℝ)) 0 (j - 1)).eval (p 1))) p := by
  change HasGradientAt (fun q : Vec2 ↦ (integratedJacobiPoly (2 * (i : ℝ)) j).eval (q 1)) _ p
  simpa [derivative_integratedJacobiPoly (2 * (i : ℝ)) hj] using
    hasGradientAt_vec2_snd (integratedJacobiPoly (2 * (i : ℝ)) j) p
/-- Gradient formula for `triG i j` when `1 ≤ j`. -/
theorem gradient_triG (i : ℕ) {j : ℕ} (hj : 1 ≤ j) (p : Vec2) :
    gradient (triG i j) p =
      vec2 0 ((Polynomial.jacobiPoly ℝ (2 * (i : ℝ)) 0 (j - 1)).eval (p 1)) :=
  (hasGradientAt_triG i hj p).gradient

/-- Lowest-order Nédélec / Whitney edge vector `((1 - y)/4, x/4)` on `refTriangle`. -/
noncomputable def triWhitneyEdge (p : Vec2) : Vec2 := vec2 ((1 - p 1) / 4) (p 0 / 4)
/-- Definitional formula for `triWhitneyEdge`. -/
theorem triWhitneyEdge_def (p : Vec2) :
    triWhitneyEdge p = vec2 ((1 - p 1) / 4) (p 0 / 4) := by rfl
/-- First barycentric coordinate `λ_1(x, y) = (1 - 2x - y) / 4` of the bottom edge. -/
noncomputable def triBary1 (p : Vec2) : ℝ := (1 - 2 * p 0 - p 1) / 4
/-- Definitional formula for `triBary1`. -/
theorem triBary1_def (p : Vec2) : triBary1 p = (1 - 2 * p 0 - p 1) / 4 := by rfl
/-- Second barycentric coordinate `λ_2(x, y) = (1 + 2x - y) / 4` of the bottom edge. -/
noncomputable def triBary2 (p : Vec2) : ℝ := (1 + 2 * p 0 - p 1) / 4
/-- Definitional formula for `triBary2`. -/
theorem triBary2_def (p : Vec2) : triBary2 p = (1 + 2 * p 0 - p 1) / 4 := by rfl

private lemma hasGradientAt_affine_vec2 (a b c : ℝ) (p : Vec2) :
    HasGradientAt (fun q : Vec2 ↦ a + b * q 0 + c * q 1) (vec2 b c) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := p)).const_mul b
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := p)).const_mul c
  refine (((hasFDerivAt_const a p).add h0).add h1).congr_fderiv ?_; ext h
  simp only [add_apply, zero_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  change 0 + b * h 0 + c * h 1 = inner ℝ (vec2 b c) h
  conv_rhs => rw [← vec2_eta h, inner_vec2]
  ring

/-- Gradient of `triBary1`. -/
theorem gradient_triBary1 (p : Vec2) : gradient triBary1 p = vec2 (-1 / 2) (-1 / 4) := by
  rw [show triBary1 = fun q : Vec2 ↦ (1 / 4 : ℝ) + (-1 / 2 : ℝ) * q 0 + (-1 / 4 : ℝ) * q 1 by
    ext q; simp only [triBary1]; ring]
  exact (hasGradientAt_affine_vec2 (1 / 4) (-1 / 2) (-1 / 4) p).gradient
/-- Gradient of `triBary2`. -/
theorem gradient_triBary2 (p : Vec2) : gradient triBary2 p = vec2 (1 / 2) (-1 / 4) := by
  rw [show triBary2 = fun q : Vec2 ↦ (1 / 4 : ℝ) + (1 / 2 : ℝ) * q 0 + (-1 / 4 : ℝ) * q 1 by
    ext q; simp only [triBary2]; ring]
  exact (hasGradientAt_affine_vec2 (1 / 4) (1 / 2) (-1 / 4) p).gradient
/-- Duffy-coordinate factorization of `triWhitneyEdge` away from `y = 1`. -/
theorem triWhitneyEdge_eq_smul_duffy {p : Vec2} (hp : p 1 ≠ 1) :
    triWhitneyEdge p = ((1 - p 1) / 4) • vec2 1 ((1 / 2 : ℝ) * (2 * p 0 / (1 - p 1))) := by
  have h1p : 1 - p 1 ≠ 0 := sub_ne_zero.mpr hp.symm
  refine ext_vec2 (by simp [triWhitneyEdge]) ?_
  simp only [triWhitneyEdge, vec2_smul, vec2_one]; field_simp
/-- Barycentric Whitney identity `λ_1 ∇λ_2 - λ_2 ∇λ_1 = triWhitneyEdge` everywhere on `Vec2`. -/
theorem triWhitneyEdge_eq_bary_grad (p : Vec2) :
    triWhitneyEdge p = triBary1 p • gradient triBary2 p - triBary2 p • gradient triBary1 p := by
  rw [gradient_triBary1, gradient_triBary2]
  refine ext_vec2 ?_ ?_ <;> simp [triWhitneyEdge, triBary1, triBary2] <;> ring
/-- Exact gradient of `triF 1` away from `p 1 = 1`. -/
theorem gradient_triF_one {p : Vec2} (hp : p 1 ≠ 1) : gradient (triF 1) p = vec2 1 (-1 / 2) := by
  change gradient (fun q : Vec2 ↦
    (integratedLegendrePoly 1).eval (2 * q 0 / (1 - q 1)) * ((1 - q 1) / 2) ^ 1) p = _
  rw [gradient_vec2_scale (integratedLegendrePoly 1) (le_refl 1) hp,
    derivative_integratedLegendrePoly (le_refl 1), integratedLegendrePoly_one]
  refine ext_vec2 (by simp) ?_
  simp only [vec2_one, tsub_self, pow_zero, mul_one, Nat.cast_one, one_mul, eval_add, eval_X,
    eval_one, legendrePoly_zero]; ring
/-- Counterexample showing `∇ f_1 ≠ triWhitneyEdge` in `openRefTriangle` (at the origin). -/
theorem gradient_triF_one_ne_triWhitneyEdge :
    vec2 0 0 ∈ openRefTriangle ∧ gradient (triF 1) (vec2 0 0) = vec2 1 (-1 / 2) ∧
      triWhitneyEdge (vec2 0 0) = vec2 (1 / 4) 0 ∧
      gradient (triF 1) (vec2 0 0) ≠ triWhitneyEdge (vec2 0 0) := by
  refine ⟨by simp; norm_num, gradient_triF_one (by simp),
    ext_vec2 (by simp [triWhitneyEdge]) (by simp [triWhitneyEdge]), ?_⟩
  rw [gradient_triF_one (by simp)]
  intro h; have h0 := congrArg (fun v : Vec2 ↦ v 0) h; simp [triWhitneyEdge] at h0

/-! ### 2. Primal and Auxiliary Triangular `H(curl)` Basis and Tangential Traces -/

/-- First auxiliary triangular `H(\mathrm{curl})` function `\tilde{v}_{ij}^{\triangle, I}`. -/
noncomputable def triCurlAuxI (i j : ℕ) (p : Vec2) : Vec2 :=
  vec2
    ((legendrePoly (i - 1)).eval (2 * p 0 / (1 - p 1)) * ((1 - p 1) / 2) ^ (i - 1) * triG i j p)
    ((1 / 2 : ℝ) * (legendrePoly (i - 2)).eval (2 * p 0 / (1 - p 1)) *
      ((1 - p 1) / 2) ^ (i - 1) * triG i j p)
/-- Definitional formula for `triCurlAuxI`. -/
theorem triCurlAuxI_def (i j : ℕ) (p : Vec2) : triCurlAuxI i j p = vec2
    ((legendrePoly (i - 1)).eval (2 * p 0 / (1 - p 1)) * ((1 - p 1) / 2) ^ (i - 1) * triG i j p)
    ((1 / 2 : ℝ) * (legendrePoly (i - 2)).eval (2 * p 0 / (1 - p 1)) *
      ((1 - p 1) / 2) ^ (i - 1) * triG i j p) := by rfl
/-- Second auxiliary triangular `H(\mathrm{curl})` function `\tilde{v}_{ij}^{\triangle, II}`. -/
noncomputable def triCurlAuxII (i j : ℕ) (p : Vec2) : Vec2 :=
  vec2 0 (triF i p * (Polynomial.jacobiPoly ℝ (2 * (i : ℝ)) 0 (j - 1)).eval (p 1))
/-- Definitional formula for `triCurlAuxII`. -/
theorem triCurlAuxII_def (i j : ℕ) (p : Vec2) : triCurlAuxII i j p =
    vec2 0 (triF i p * (Polynomial.jacobiPoly ℝ (2 * (i : ℝ)) 0 (j - 1)).eval (p 1)) := by rfl
/-- Type-I triangular `H(\mathrm{curl})` primal basis function `v_{ij}^{\triangle, I}`. -/
noncomputable def triCurlBasisI (i j : ℕ) (p : Vec2) : Vec2 :=
  triCurlAuxI i j p + triCurlAuxII i j p
/-- Definitional formula for `triCurlBasisI`. -/
theorem triCurlBasisI_def (i j : ℕ) (p : Vec2) :
    triCurlBasisI i j p = triCurlAuxI i j p + triCurlAuxII i j p := by rfl
/-- Type-II triangular `H(\mathrm{curl})` primal basis function `v_{ij}^{\triangle, II}`. -/
noncomputable def triCurlBasisII (i j : ℕ) (p : Vec2) : Vec2 :=
  triCurlAuxI i j p - triCurlAuxII i j p
/-- Definitional formula for `triCurlBasisII`. -/
theorem triCurlBasisII_def (i j : ℕ) (p : Vec2) :
    triCurlBasisII i j p = triCurlAuxI i j p - triCurlAuxII i j p := by rfl
/-- Type-III (non-gradient Nédélec) triangular `H(\mathrm{curl})` primal basis function. -/
noncomputable def triCurlBasisIII (j : ℕ) (p : Vec2) : Vec2 :=
  (integratedJacobiPoly 3 j).eval (p 1) • triWhitneyEdge p
/-- Definitional formula for `triCurlBasisIII`. -/
theorem triCurlBasisIII_def (j : ℕ) (p : Vec2) :
    triCurlBasisIII j p = (integratedJacobiPoly 3 j).eval (p 1) • triWhitneyEdge p := by rfl

/-- Away from `p 1 = 1`, `triCurlAuxI i j p = triG i j p • ∇(triF i) p` for `2 ≤ i`. -/
theorem triCurlAuxI_eq_smul_gradient {i j : ℕ} (hi : 2 ≤ i) {p : Vec2} (hp : p 1 ≠ 1) :
    triCurlAuxI i j p = triG i j p • gradient (triF i) p := by
  rw [gradient_triF hi hp]; refine ext_vec2 ?_ ?_ <;> simp [triCurlAuxI] <;> ring
/-- Everywhere on `Vec2`, `triCurlAuxII i j p = triF i p • ∇(triG i j) p` for `1 ≤ j`. -/
theorem triCurlAuxII_eq_smul_gradient (i : ℕ) {j : ℕ} (hj : 1 ≤ j) (p : Vec2) :
    triCurlAuxII i j p = triF i p • gradient (triG i j) p := by
  rw [gradient_triG i hj p]; refine ext_vec2 ?_ ?_ <;> simp [triCurlAuxII]
/-- Product-rule gradient identity `∇(f_i g_{ij}) = v_{ij}^{\triangle, I}` away from `p 1 = 1`
for `2 ≤ i` and `1 ≤ j`. -/
theorem gradient_triF_mul_triG_eq_triCurlBasisI {i j : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) {p : Vec2}
    (hp : p 1 ≠ 1) : gradient (fun q ↦ triF i q * triG i j q) p = triCurlBasisI i j p := by
  rw [(hasGradientAt_mul (hasGradientAt_triF hi hp) (hasGradientAt_triG i hj p)).gradient,
    triCurlBasisI, ← gradient_triF hi hp, ← gradient_triG i hj p,
    triCurlAuxI_eq_smul_gradient hi hp, triCurlAuxII_eq_smul_gradient i hj p]

private lemma continuousOn_refTriangle_scale_mul {P Q : ℝ[X]} {d : ℕ} (hd : P.natDegree ≤ d)
    (c : ℝ) :
    ContinuousOn (fun p : Vec2 ↦ c * P.eval (2 * p 0 / (1 - p 1)) * ((1 - p 1) / 2) ^ d *
      Q.eval (p 1)) refTriangle := by
  rw [show (fun p : Vec2 ↦ c * P.eval (2 * p 0 / (1 - p 1)) * ((1 - p 1) / 2) ^ d *
      Q.eval (p 1)) = fun p ↦ c * (P.eval (2 * p 0 / (1 - p 1)) * ((1 - p 1) / 2) ^ d) *
      Q.eval (p 1) by ext p; ring]
  exact (continuousOn_const.mul (continuousOn_refTriangle_scale hd)).mul (contPoly1 Q).continuousOn

/-- Continuity of `triCurlAuxI i j` on `refTriangle`. -/
theorem continuousOn_triCurlAuxI (i j : ℕ) : ContinuousOn (triCurlAuxI i j) refTriangle :=
  ContinuousOn.vec2
    ((continuousOn_refTriangle_scale (by rw [natDegree_legendrePoly])).mul
      (continuousOn_triG i j))
    (continuousOn_refTriangle_scale_mul (P := legendrePoly (i - 2))
      (Q := integratedJacobiPoly (2 * (i : ℝ)) j) (d := i - 1)
      (by rw [natDegree_legendrePoly]; omega) (1 / 2))
/-- Continuity of `triCurlAuxII i j` on `refTriangle`. -/
theorem continuousOn_triCurlAuxII (i j : ℕ) : ContinuousOn (triCurlAuxII i j) refTriangle :=
  ContinuousOn.vec2 continuousOn_const ((continuousOn_triF i).mul (contPoly1 _).continuousOn)
/-- Continuity of `triCurlBasisI i j` on `refTriangle`. -/
theorem continuousOn_triCurlBasisI (i j : ℕ) : ContinuousOn (triCurlBasisI i j) refTriangle :=
  (continuousOn_triCurlAuxI i j).add (continuousOn_triCurlAuxII i j)
/-- Continuity of `triCurlBasisII i j` on `refTriangle`. -/
theorem continuousOn_triCurlBasisII (i j : ℕ) : ContinuousOn (triCurlBasisII i j) refTriangle :=
  (continuousOn_triCurlAuxI i j).sub (continuousOn_triCurlAuxII i j)
/-- Continuity of `triCurlBasisIII j` on `refTriangle`. -/
theorem continuousOn_triCurlBasisIII (j : ℕ) : ContinuousOn (triCurlBasisIII j) refTriangle :=
  ((contPoly1 _).smul (Continuous.vec2
    ((continuous_const.sub (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)).div_const 4)
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).div_const 4))).continuousOn

private lemma inner_triCurlAuxI_add_smul_auxII {i j : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (s : ℝ)
    (p : Vec2) :
    (p 1 = -1 → inner ℝ (triCurlAuxI i j p + s • triCurlAuxII i j p) (vec2 1 0) = 0) ∧
      (2 * p 0 = 1 - p 1 →
        inner ℝ (triCurlAuxI i j p + s • triCurlAuxII i j p) (vec2 (-1) 2) = 0) ∧
      (2 * p 0 = -(1 - p 1) →
        inner ℝ (triCurlAuxI i j p + s • triCurlAuxII i j p) (vec2 1 2) = 0) := by
  have hf0 (hp : 2 * p 0 = 1 - p 1 ∨ 2 * p 0 = -(1 - p 1)) : triF i p = 0 := by
    by_cases hy : p 1 = 1
    · simp [triF, hy, zero_pow (by omega : i ≠ 0)]
    · have h1y : 1 - p 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      rcases hp with h | h
      · rw [triF, show 2 * p 0 / (1 - p 1) = 1 by rw [h, div_self h1y],
          eval_one_integratedLegendrePoly hi, zero_mul]
      · rw [triF, show 2 * p 0 / (1 - p 1) = -1 by rw [h, neg_div, div_self h1y],
          eval_neg_one_integratedLegendrePoly (by omega), zero_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hg : triG i j p = 0 := by simp [triG, h, eval_neg_one_integratedJacobiPoly _ hj]
    simp [triCurlAuxI, triCurlAuxII, hg]
  · rw [inner_add_left, show inner ℝ (s • triCurlAuxII i j p) (vec2 (-1) 2) = 0 by
      simp [triCurlAuxII, hf0 (Or.inl h)]]
    by_cases hy : p 1 = 1
    · simp [triCurlAuxI, hy, zero_pow (by omega : i - 1 ≠ 0)]
    · have hdiv : 2 * p 0 / (1 - p 1) = 1 := by rw [h, div_self (sub_ne_zero.mpr (Ne.symm hy))]
      simp only [triCurlAuxI, hdiv, eval_one_legendrePoly, one_mul, inner_vec2]; ring
  · rw [inner_add_left, show inner ℝ (s • triCurlAuxII i j p) (vec2 1 2) = 0 by
      simp [triCurlAuxII, hf0 (Or.inr h)]]
    by_cases hy : p 1 = 1
    · simp [triCurlAuxI, hy, zero_pow (by omega : i - 1 ≠ 0)]
    · have hdiv : 2 * p 0 / (1 - p 1) = -1 := by
        rw [h, neg_div, div_self (sub_ne_zero.mpr (Ne.symm hy))]
      simp only [triCurlAuxI, hdiv, eval_neg_one_legendrePoly, inner_vec2]
      rw [show i - 1 = (i - 2) + 1 by omega, pow_succ]; ring

/-- Vanishing tangential trace of `triCurlBasisI i j` on all three edges of `refTriangle`. -/
theorem triCurlBasisI_tangential_trace {i j : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (p : Vec2) :
    (p 1 = -1 → inner ℝ (triCurlBasisI i j p) (vec2 1 0) = 0) ∧
      (2 * p 0 = 1 - p 1 → inner ℝ (triCurlBasisI i j p) (vec2 (-1) 2) = 0) ∧
      (2 * p 0 = -(1 - p 1) → inner ℝ (triCurlBasisI i j p) (vec2 1 2) = 0) := by
  simpa [triCurlBasisI] using inner_triCurlAuxI_add_smul_auxII hi hj 1 p
/-- Vanishing tangential trace of `triCurlBasisII i j` on all three edges of `refTriangle`. -/
theorem triCurlBasisII_tangential_trace {i j : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (p : Vec2) :
    (p 1 = -1 → inner ℝ (triCurlBasisII i j p) (vec2 1 0) = 0) ∧
      (2 * p 0 = 1 - p 1 → inner ℝ (triCurlBasisII i j p) (vec2 (-1) 2) = 0) ∧
      (2 * p 0 = -(1 - p 1) → inner ℝ (triCurlBasisII i j p) (vec2 1 2) = 0) := by
  simpa [triCurlBasisII, sub_eq_add_neg] using inner_triCurlAuxI_add_smul_auxII hi hj (-1) p
/-- Vanishing tangential trace of `triCurlBasisIII j` on all three edges of `refTriangle`. -/
theorem triCurlBasisIII_tangential_trace {j : ℕ} (hj : 1 ≤ j) (p : Vec2) :
    (p 1 = -1 → inner ℝ (triCurlBasisIII j p) (vec2 1 0) = 0) ∧
      (2 * p 0 = 1 - p 1 → inner ℝ (triCurlBasisIII j p) (vec2 (-1) 2) = 0) ∧
      (2 * p 0 = -(1 - p 1) → inner ℝ (triCurlBasisIII j p) (vec2 1 2) = 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp [triCurlBasisIII, h, eval_neg_one_integratedJacobiPoly 3 hj]
  · rw [triCurlBasisIII, real_inner_smul_left, triWhitneyEdge, inner_vec2,
      show (1 - p 1) / 4 * -1 + p 0 / 4 * 2 = 0 by linarith, mul_zero]
  · rw [triCurlBasisIII, real_inner_smul_left, triWhitneyEdge, inner_vec2,
      show (1 - p 1) / 4 * 1 + p 0 / 4 * 2 = 0 by linarith, mul_zero]

/-! ### 3. Auxiliary Dual Functions and Auxiliary Biorthogonality -/

/-- Auxiliary triangular dual function `B_{kl}` orthogonal to `\tilde{v}^{\triangle, II}`. -/
noncomputable def triDualB (k l : ℕ) (p : Vec2) : Vec2 :=
  vec2 ((legendrePoly (k - 1)).eval (2 * p 0 / (1 - p 1)) * ((1 - p 1) / 2) ^ (k - 1) *
    (Polynomial.jacobiPoly ℝ (2 * (k : ℝ) - 1) 1 (l - 1)).eval (p 1)) 0
/-- Definitional formula for `triDualB`. -/
theorem triDualB_def (k l : ℕ) (p : Vec2) :
    triDualB k l p = vec2 ((legendrePoly (k - 1)).eval (2 * p 0 / (1 - p 1)) *
      ((1 - p 1) / 2) ^ (k - 1) *
      (Polynomial.jacobiPoly ℝ (2 * (k : ℝ) - 1) 1 (l - 1)).eval (p 1)) 0 := by rfl

/-- Auxiliary triangular dual function `C_{kl}` orthogonal to `\tilde{v}^{\triangle, I}`. -/
noncomputable def triDualC (k l : ℕ) (p : Vec2) : Vec2 :=
  vec2
    (((k : ℝ) + 1) * (Polynomial.jacobiPoly ℝ 1 1 (k - 1)).eval (2 * p 0 / (1 - p 1)) *
      ((1 - p 1) / 2) ^ (k - 1) * (Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 (l - 1)).eval (p 1))
    (-2 * (k : ℝ) * (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval (2 * p 0 / (1 - p 1)) *
      ((1 - p 1) / 2) ^ (k - 1) * (Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 (l - 1)).eval (p 1))
/-- Definitional formula for `triDualC`. -/
theorem triDualC_def (k l : ℕ) (p : Vec2) : triDualC k l p = vec2
    (((k : ℝ) + 1) * (Polynomial.jacobiPoly ℝ 1 1 (k - 1)).eval (2 * p 0 / (1 - p 1)) *
      ((1 - p 1) / 2) ^ (k - 1) * (Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 (l - 1)).eval (p 1))
    (-2 * (k : ℝ) * (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval (2 * p 0 / (1 - p 1)) *
      ((1 - p 1) / 2) ^ (k - 1) *
      (Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 (l - 1)).eval (p 1)) := by rfl

/-- First normalization constant `\alpha_1(k, l) = \frac{1}{8}(2k-1)(2l+2k-1)(l+2k-1)`. -/
noncomputable def triAlpha1 (k l : ℕ) : ℝ :=
  (1 / 8 : ℝ) * (2 * (k : ℝ) - 1) * (2 * (l : ℝ) + 2 * (k : ℝ) - 1) * ((l : ℝ) + 2 * (k : ℝ) - 1)
/-- Definitional formula for `triAlpha1`. -/
theorem triAlpha1_def (k l : ℕ) :
    triAlpha1 k l = (1 / 8 : ℝ) * (2 * (k : ℝ) - 1) * (2 * (l : ℝ) + 2 * (k : ℝ) - 1) *
      ((l : ℝ) + 2 * (k : ℝ) - 1) := by rfl
/-- Positivity of `triAlpha1 k l` for `2 ≤ k` and `1 ≤ l`. -/
theorem triAlpha1_pos {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) : 0 < triAlpha1 k l := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hl' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have h1 : 0 < 2 * (k : ℝ) - 1 := by linarith
  have h2 : 0 < 2 * (l : ℝ) + 2 * (k : ℝ) - 1 := by linarith
  have h3 : 0 < (l : ℝ) + 2 * (k : ℝ) - 1 := by linarith
  dsimp [triAlpha1]; positivity

/-- Second normalization constant `\alpha_2(k, l) = \frac{1}{16}(2k-1)(2l+2k-1)`. -/
noncomputable def triAlpha2 (k l : ℕ) : ℝ :=
  (1 / 16 : ℝ) * (2 * (k : ℝ) - 1) * (2 * (l : ℝ) + 2 * (k : ℝ) - 1)
/-- Definitional formula for `triAlpha2`. -/
theorem triAlpha2_def (k l : ℕ) :
    triAlpha2 k l = (1 / 16 : ℝ) * (2 * (k : ℝ) - 1) * (2 * (l : ℝ) + 2 * (k : ℝ) - 1) := by rfl
/-- Positivity of `triAlpha2 k l` for `2 ≤ k` and `1 ≤ l`. -/
theorem triAlpha2_pos {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) : 0 < triAlpha2 k l := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hl' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  dsimp [triAlpha2]; nlinarith

/-- Continuity of `triDualB k l` on `refTriangle`. -/
theorem continuousOn_triDualB (k l : ℕ) : ContinuousOn (triDualB k l) refTriangle :=
  ContinuousOn.vec2
    ((continuousOn_refTriangle_scale (by rw [natDegree_legendrePoly])).mul
      (contPoly1 _).continuousOn)
    continuousOn_const
/-- Continuity of `triDualC k l` on `refTriangle`. -/
theorem continuousOn_triDualC (k l : ℕ) : ContinuousOn (triDualC k l) refTriangle :=
  ContinuousOn.vec2
    (continuousOn_refTriangle_scale_mul (Q := Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 (l - 1))
      (Polynomial.natDegree_jacobiPoly_le ℝ 1 1 (k - 1)) ((k : ℝ) + 1))
    (continuousOn_refTriangle_scale_mul (Q := Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 (l - 1))
      ((Polynomial.natDegree_jacobiPoly_le ℝ 1 1 (k - 2)).trans (by omega : k - 2 ≤ k - 1))
      (-2 * (k : ℝ)))

private lemma triCurlAuxI_duffy (i j : ℕ) {η y : ℝ} (hy : y ≠ 1) :
    triCurlAuxI i j (duffyTri η y) = vec2
      ((legendrePoly (i - 1)).eval η * ((1 - y) / 2) ^ (i - 1) *
        (integratedJacobiPoly (2 * (i : ℝ)) j).eval y)
      ((1 / 2 : ℝ) * (legendrePoly (i - 2)).eval η * ((1 - y) / 2) ^ (i - 1) *
        (integratedJacobiPoly (2 * (i : ℝ)) j).eval y) := by
  rw [triCurlAuxI, two_mul_duffyTri_div hy, triG_duffy, duffyTri_one]
private lemma triDualB_duffy (k l : ℕ) {η y : ℝ} (hy : y ≠ 1) :
    triDualB k l (duffyTri η y) = vec2 ((legendrePoly (k - 1)).eval η * ((1 - y) / 2) ^ (k - 1) *
      (Polynomial.jacobiPoly ℝ (2 * (k : ℝ) - 1) 1 (l - 1)).eval y) 0 := by
  rw [triDualB, two_mul_duffyTri_div hy, duffyTri_one]
private lemma triDualC_duffy (k l : ℕ) {η y : ℝ} (hy : y ≠ 1) :
    triDualC k l (duffyTri η y) = vec2
      (((k : ℝ) + 1) * (Polynomial.jacobiPoly ℝ 1 1 (k - 1)).eval η * ((1 - y) / 2) ^ (k - 1) *
        (Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 (l - 1)).eval y)
      (-2 * (k : ℝ) * (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval η * ((1 - y) / 2) ^ (k - 1) *
        (Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 (l - 1)).eval y) := by
  rw [triDualC, two_mul_duffyTri_div hy, duffyTri_one]

private lemma l2InnerVec_eq_zero_of_duffy {u v : Vec2 → Vec2}
    (hu : ContinuousOn u refTriangle) (hv : ContinuousOn v refTriangle)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (hfg : ∀ η ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ Ioo (-1 : ℝ) 1,
      inner ℝ (u (duffyTri η y)) (v (duffyTri η y)) = f η * g y)
    (hη : ∫ η in (-1 : ℝ)..1, f η = 0) : l2InnerVec refTriangle u v = 0 := by
  rw [l2InnerVec_def, integral_refTriangle_duffy_mul (hu.inner hv) hf hg hfg, hη, zero_mul]

private lemma l2InnerVec_duffy_diag {u v : Vec2 → Vec2}
    (hu : ContinuousOn u refTriangle) (hv : ContinuousOn v refTriangle)
    {f g g' : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (hfg : ∀ η ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ Ioo (-1 : ℝ) 1,
      inner ℝ (u (duffyTri η y)) (v (duffyTri η y)) = f η * g y)
    {c d α : ℝ} {i k j l : ℕ}
    (hη : ∫ η in (-1 : ℝ)..1, f η = if i = k then c else 0)
    (hy_eq : i = k → (fun y : ℝ ↦ ((1 - y) / 2) * g y) = g')
    (hy_int : i = k → ∫ y in (-1 : ℝ)..1, g' y = if j = l then d else 0)
    (hval : i = k → j = l → c * d = α) :
    l2InnerVec refTriangle u v = α * kroneckerDelta i k * kroneckerDelta j l := by
  rw [l2InnerVec_def, integral_refTriangle_duffy_mul (hu.inner hv) hf hg hfg, hη]
  by_cases hik : i = k
  · subst hik; simp only [↓reduceIte, kroneckerDelta_self, mul_one, hy_eq rfl, hy_int rfl]
    by_cases hjl : j = l
    · subst hjl; simp [hval rfl rfl]
    · simp [hjl, kroneckerDelta_of_ne hjl]
  · simp [hik, kroneckerDelta_of_ne hik]

/-- Orthogonality `\langle \tilde{v}_{ij}^{\triangle, II}, B_{kl} \rangle = 0`. -/
theorem l2InnerVec_triCurlAuxII_triDualB (i j k l : ℕ) :
    l2InnerVec refTriangle (triCurlAuxII i j) (triDualB k l) = 0 := by
  rw [l2InnerVec_def]; simp [triCurlAuxII, triDualB]

/-- Orthogonality `\langle \tilde{v}_{ij}^{\triangle, I}, C_{kl} \rangle = 0` for `2 ≤ i, k`. -/
theorem l2InnerVec_triCurlAuxI_triDualC {i k : ℕ} (hi : 2 ≤ i) (hk : 2 ≤ k) (j l : ℕ) :
    l2InnerVec refTriangle (triCurlAuxI i j) (triDualC k l) = 0 := by
  let f (η : ℝ) : ℝ := ((k : ℝ) + 1) * (legendrePoly (i - 1)).eval η *
    (Polynomial.jacobiPoly ℝ 1 1 (k - 1)).eval η -
    (k : ℝ) * (legendrePoly (i - 2)).eval η * (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval η
  let g (y : ℝ) : ℝ := (1 : ℝ) * ((1 - y) / 2) ^ (i - 1) * ((1 - y) / 2) ^ (k - 1) *
    (integratedJacobiPoly (2 * (i : ℝ)) j).eval y *
    (Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 (l - 1)).eval y
  have hf : ContinuousOn f (Icc (-1) 1) :=
    (((continuous_const.mul (legendrePoly (i - 1)).continuous).mul
        (Polynomial.jacobiPoly ℝ 1 1 (k - 1)).continuous).sub
      ((continuous_const.mul (legendrePoly (i - 2)).continuous).mul
        (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).continuous)).continuousOn
  refine l2InnerVec_eq_zero_of_duffy (continuousOn_triCurlAuxI i j) (continuousOn_triDualC k l)
    (g := g) hf (cont_half_pow_mul 1 (i - 1) (k - 1) _ _) (fun η _ y hy ↦ ?_)
    (integral_gradF_cancel_jacobi_one_one hi hk)
  rw [triCurlAuxI_duffy i j hy.2.ne, triDualC_duffy k l hy.2.ne, inner_vec2]; dsimp [f, g]; ring

/-- Biorthogonal pairing `\langle \tilde{v}_{ij}^{\triangle, I}, B_{kl} \rangle`. -/
theorem l2InnerVec_triCurlAuxI_triDualB {i j k l : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 2 ≤ k)
    (hl : 1 ≤ l) :
    l2InnerVec refTriangle (triCurlAuxI i j) (triDualB k l) =
      (triAlpha1 k l)⁻¹ * kroneckerDelta i k * kroneckerDelta j l := by
  let f (η : ℝ) : ℝ := (legendrePoly (i - 1)).eval η * (legendrePoly (k - 1)).eval η
  let g (y : ℝ) : ℝ := (1 : ℝ) * ((1 - y) / 2) ^ (i - 1) * ((1 - y) / 2) ^ (k - 1) *
    (integratedJacobiPoly (2 * (i : ℝ)) j).eval y *
    (Polynomial.jacobiPoly ℝ (2 * (k : ℝ) - 1) 1 (l - 1)).eval y
  let g' (y : ℝ) : ℝ := ((1 - y) / 2) ^ (2 * i - 1) *
    (integratedJacobiPoly ((2 * i : ℕ) : ℝ) j).eval y *
    (Polynomial.jacobiPoly ℝ (((2 * i : ℕ) : ℝ) - 1) 1 (l - 1)).eval y
  have hf : ContinuousOn f (Icc (-1) 1) :=
    ((legendrePoly (i - 1)).continuous.mul (legendrePoly (k - 1)).continuous).continuousOn
  refine l2InnerVec_duffy_diag (continuousOn_triCurlAuxI i j) (continuousOn_triDualB k l)
    (g := g) (g' := g') (c := 2 / (2 * (k : ℝ) - 1)) hf
    (cont_half_pow_mul 1 (i - 1) (k - 1) _ _) (fun η _ y hy ↦ by
      rw [triCurlAuxI_duffy i j hy.2.ne, triDualB_duffy k l hy.2.ne, inner_vec2]
      dsimp [f, g]; ring)
    ?_ (fun hik ↦ by
      subst hik; ext y; dsimp [g, g']
      rw [half_sub_pow_add (by omega : 2 * i - 1 = 1 + (i - 1) + (i - 1))]; push_cast; ring)
    (fun hik ↦ by
      subst hik
      exact integral_half_one_sub_pow_mul_integratedJacobi_mul_jacobi (by omega) hj hl) ?_
  · dsimp [f]; rw [integral_legendrePoly_mul]; split_ifs with h1 h2 h2 <;> try omega
    · rw [Nat.cast_sub (by omega), Nat.cast_one]; ring_nf
    · rfl
  · rintro rfl rfl; have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    push_cast; dsimp [triAlpha1]
    field_simp [show 2 * (i : ℝ) - 1 ≠ 0 by linarith,
      show 2 * (j : ℝ) + 2 * (i : ℝ) - 1 ≠ 0 by linarith,
      show (j : ℝ) + 2 * (i : ℝ) - 1 ≠ 0 by linarith]; ring

/-- Biorthogonal pairing `\langle \tilde{v}_{ij}^{\triangle, II}, C_{kl} \rangle`. -/
theorem l2InnerVec_triCurlAuxII_triDualC {i j k l : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 2 ≤ k)
    (hl : 1 ≤ l) :
    l2InnerVec refTriangle (triCurlAuxII i j) (triDualC k l) =
      (triAlpha2 k l)⁻¹ * kroneckerDelta i k * kroneckerDelta j l := by
  let f (η : ℝ) : ℝ := (-2 * (k : ℝ)) *
    ((integratedLegendrePoly i).eval η * (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval η)
  let g (y : ℝ) : ℝ := (1 : ℝ) * ((1 - y) / 2) ^ i * ((1 - y) / 2) ^ (k - 1) *
    (Polynomial.jacobiPoly ℝ (2 * (i : ℝ)) 0 (j - 1)).eval y *
    (Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 (l - 1)).eval y
  let g' (y : ℝ) : ℝ := ((1 - y) / 2) ^ (2 * i) *
    (Polynomial.jacobiPoly ℝ ((2 * i : ℕ) : ℝ) 0 (j - 1)).eval y *
    (Polynomial.jacobiPoly ℝ ((2 * i : ℕ) : ℝ) 0 (l - 1)).eval y
  have hf : ContinuousOn f (Icc (-1) 1) :=
    (continuous_const.mul ((integratedLegendrePoly i).continuous.mul
      (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).continuous)).continuousOn
  refine l2InnerVec_duffy_diag (continuousOn_triCurlAuxII i j) (continuousOn_triDualC k l)
    (g := g) (g' := g') (c := 8 / (2 * (k : ℝ) - 1)) hf
    (cont_half_pow_mul 1 i (k - 1) _ _) (fun η _ y hy ↦ by
      rw [triCurlAuxII, triF_duffy _ hy.2.ne, duffyTri_one, triDualC_duffy k l hy.2.ne, inner_vec2]
      dsimp [f, g]; ring)
    ?_ (fun hik ↦ by
      subst hik; ext y; dsimp [g, g']
      rw [half_sub_pow_add (by omega : 2 * i = 1 + i + (i - 1))]; push_cast; ring)
    (fun hik ↦ by subst hik; exact integral_half_one_sub_pow_mul_jacobi_zero (2 * i) hj hl) ?_
  · dsimp [f]; rw [intervalIntegral.integral_const_mul,
      integral_integratedLegendrePoly_mul_jacobi_one_one hi hk]
    split_ifs with hik
    · subst hik; have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
      field_simp [show (i : ℝ) ≠ 0 by linarith, show 2 * (i : ℝ) - 1 ≠ 0 by linarith]; ring
    · simp
  · rintro rfl rfl; have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    push_cast; dsimp [triAlpha2]
    field_simp [show 2 * (i : ℝ) - 1 ≠ 0 by linarith,
      show 2 * (j : ℝ) + 2 * (i : ℝ) - 1 ≠ 0 by linarith]; ring

/-! ### 4. Normalized Duals, Petrov--Galerkin Projection, and Counterexamples -/

/-- Normalized type-I triangular `H(\mathrm{curl})` dual function `b_{kl}^{\triangle, I}`. -/
noncomputable def triCurlDualI (k l : ℕ) : Vec2 → Vec2 :=
  (1 / 2 : ℝ) • (triAlpha1 k l • triDualB k l + triAlpha2 k l • triDualC k l)
/-- Definitional formula for `triCurlDualI`. -/
theorem triCurlDualI_def (k l : ℕ) (p : Vec2) : triCurlDualI k l p =
    (1 / 2 : ℝ) • (triAlpha1 k l • triDualB k l p + triAlpha2 k l • triDualC k l p) := by rfl
/-- Normalized type-II triangular `H(\mathrm{curl})` dual function `b_{kl}^{\triangle, II}`. -/
noncomputable def triCurlDualII (k l : ℕ) : Vec2 → Vec2 :=
  (1 / 2 : ℝ) • (triAlpha1 k l • triDualB k l - triAlpha2 k l • triDualC k l)
/-- Definitional formula for `triCurlDualII`. -/
theorem triCurlDualII_def (k l : ℕ) (p : Vec2) : triCurlDualII k l p =
    (1 / 2 : ℝ) • (triAlpha1 k l • triDualB k l p - triAlpha2 k l • triDualC k l p) := by rfl
/-- Normalization constant `\alpha_3(l) = \frac{1}{4}(2l + 2)(l + 2)` for
`b_{1l}^{\triangle, III}`. -/
noncomputable def triAlpha3 (l : ℕ) : ℝ := (1 / 4 : ℝ) * (2 * (l : ℝ) + 2) * ((l : ℝ) + 2)
/-- Definitional formula for `triAlpha3`. -/
theorem triAlpha3_def (l : ℕ) :
    triAlpha3 l = (1 / 4 : ℝ) * (2 * (l : ℝ) + 2) * ((l : ℝ) + 2) := by rfl
/-- Positivity of `triAlpha3 l` for `1 ≤ l`. -/
theorem triAlpha3_pos {l : ℕ} (hl : 1 ≤ l) : 0 < triAlpha3 l := by
  have hl' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  dsimp [triAlpha3]; nlinarith
/-- Normalized type-III triangular `H(\mathrm{curl})` dual function `b_{1l}^{\triangle, III}`. -/
noncomputable def triCurlDualIII (l : ℕ) : Vec2 → Vec2 :=
  triAlpha3 l • fun p ↦ vec2 ((Polynomial.jacobiPoly ℝ 2 1 (l - 1)).eval (p 1)) 0
/-- Definitional formula for `triCurlDualIII`. -/
theorem triCurlDualIII_def (l : ℕ) (p : Vec2) : triCurlDualIII l p =
    triAlpha3 l • vec2 ((Polynomial.jacobiPoly ℝ 2 1 (l - 1)).eval (p 1)) 0 := by rfl

/-- Continuity of `triCurlDualI k l` on `refTriangle`. -/
theorem continuousOn_triCurlDualI (k l : ℕ) : ContinuousOn (triCurlDualI k l) refTriangle :=
  continuousOn_const.smul ((continuousOn_const.smul (continuousOn_triDualB k l)).add
    (continuousOn_const.smul (continuousOn_triDualC k l)))
/-- Continuity of `triCurlDualII k l` on `refTriangle`. -/
theorem continuousOn_triCurlDualII (k l : ℕ) : ContinuousOn (triCurlDualII k l) refTriangle :=
  continuousOn_const.smul ((continuousOn_const.smul (continuousOn_triDualB k l)).sub
    (continuousOn_const.smul (continuousOn_triDualC k l)))
/-- Continuity of `triCurlDualIII l` on `refTriangle`. -/
theorem continuousOn_triCurlDualIII (l : ℕ) : ContinuousOn (triCurlDualIII l) refTriangle :=
  continuousOn_const.smul (ContinuousOn.vec2 (contPoly1 _).continuousOn continuousOn_const)

private lemma l2InnerVec_triCurl_typeI_II {i j k l : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 2 ≤ k)
    (hl : 1 ≤ l) (t r : Fin 2) :
    l2InnerVec refTriangle (if t = 0 then triCurlBasisI i j else triCurlBasisII i j)
      (if r = 0 then triCurlDualI k l else triCurlDualII k l) =
      kroneckerDelta i k * kroneckerDelta j l * kroneckerDelta r t := by
  let ι := {a : ℕ × ℕ // 2 ≤ a.1 ∧ 1 ≤ a.2}
  let φ0 : ι → Fin 2 → contOnSubmodule refTriangle Vec2
    | a, 0 => toContTri (continuousOn_triCurlAuxI a.1.1 a.1.2)
    | a, 1 => toContTri (continuousOn_triCurlAuxII a.1.1 a.1.2)
  let ψ0 : ι → Fin 2 → contOnSubmodule refTriangle Vec2
    | b, 0 => triAlpha1 b.1.1 b.1.2 • toContTri (continuousOn_triDualB b.1.1 b.1.2)
    | b, 1 => triAlpha2 b.1.1 b.1.2 • toContTri (continuousOn_triDualC b.1.1 b.1.2)
  have hkd : ∀ a b : ι, kroneckerDelta a.1.1 b.1.1 * kroneckerDelta a.1.2 b.1.2 =
      kroneckerDelta a b := by
    rintro ⟨⟨a1, a2⟩, ha⟩ ⟨⟨b1, b2⟩, hb⟩
    by_cases h1 : a1 = b1
    · subst h1; by_cases h2 : a2 = b2
      · subst h2; simp
      · simp [kroneckerDelta_of_ne, h2, show (⟨(a1, a2), ha⟩ : ι) ≠ ⟨(a1, b2), hb⟩ from
          fun h ↦ h2 (congrArg (fun x : ι ↦ x.1.2) h)]
    · simp [kroneckerDelta_of_ne, h1, show (⟨(a1, a2), ha⟩ : ι) ≠ ⟨(b1, b2), hb⟩ from
        fun h ↦ h1 (congrArg (fun x : ι ↦ x.1.1) h)]
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, -(1 / 2)]
  have hbio : ∀ a b : ι, ∀ t' r' : Fin 2,
      l2BilinVec isCompact_refTriangle (φ0 a t') (ψ0 b r') =
        (1 : ℝ) * kroneckerDelta a b * kroneckerDelta t' r' := by
    rintro ⟨⟨i', j'⟩, hi', hj'⟩ ⟨⟨k', l'⟩, hk', hl'⟩ t' r'
    fin_cases t' <;> fin_cases r'
    · have heq := hkd ⟨(i', j'), hi', hj'⟩ ⟨(k', l'), hk', hl'⟩; dsimp only at heq
      simp only [Fin.zero_eta, Fin.isValue, l2BilinVec_apply, φ0, ψ0, toContTri,
        Submodule.coe_smul, l2InnerVec_smul_right, one_mul, kroneckerDelta_self, mul_one]
      rw [l2InnerVec_triCurlAuxI_triDualB hi' hj' hk' hl', ← heq]
      calc triAlpha1 k' l' * ((triAlpha1 k' l')⁻¹ * kroneckerDelta i' k' * kroneckerDelta j' l')
          = (triAlpha1 k' l' * (triAlpha1 k' l')⁻¹) *
              (kroneckerDelta i' k' * kroneckerDelta j' l') := by ring
        _ = kroneckerDelta i' k' * kroneckerDelta j' l' := by
              rw [mul_inv_cancel₀ (triAlpha1_pos hk' hl').ne', one_mul]
    · simp [φ0, ψ0, toContTri, l2InnerVec_smul_right, kroneckerDelta_of_ne,
        l2InnerVec_triCurlAuxI_triDualC hi' hk']
    · simp [φ0, ψ0, toContTri, l2InnerVec_smul_right, kroneckerDelta_of_ne,
        l2InnerVec_triCurlAuxII_triDualB]
    · have heq := hkd ⟨(i', j'), hi', hj'⟩ ⟨(k', l'), hk', hl'⟩; dsimp only at heq
      simp only [Fin.mk_one, Fin.isValue, l2BilinVec_apply, φ0, ψ0, toContTri,
        Submodule.coe_smul, l2InnerVec_smul_right, one_mul, kroneckerDelta_self, mul_one]
      rw [l2InnerVec_triCurlAuxII_triDualC hi' hj' hk' hl', ← heq]
      calc triAlpha2 k' l' * ((triAlpha2 k' l')⁻¹ * kroneckerDelta i' k' * kroneckerDelta j' l')
          = (triAlpha2 k' l' * (triAlpha2 k' l')⁻¹) *
              (kroneckerDelta i' k' * kroneckerDelta j' l') := by ring
        _ = kroneckerDelta i' k' * kroneckerDelta j' l' := by
              rw [mul_inv_cancel₀ (triAlpha2_pos hk' hl').ne', one_mul]
  have hcomb := biorthogonal_linear_comb_const (l2BilinVec isCompact_refTriangle) φ0 ψ0
    (fun _ _ ↦ (1 : ℝ)) A C hbio
    (fun _ ↦ by ext u v; fin_cases u <;> fin_cases v <;>
      simp [A, C, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
    ⟨(i, j), hi, hj⟩ ⟨(k, l), hk, hl⟩ t r
  rw [← hkd ⟨(i, j), hi, hj⟩ ⟨(k, l), hk, hl⟩] at hcomb
  convert hcomb using 1; rw [l2BilinVec_apply]; congr 1
  · fin_cases t <;> ext p m <;>
      simp [A, φ0, toContTri, Fin.sum_univ_two, triCurlBasisI, triCurlBasisII, sub_eq_add_neg]
  · fin_cases r
    · ext p m; simp [C, ψ0, toContTri, Fin.sum_univ_two, triCurlDualI]
    · ext p m; simp [C, ψ0, toContTri, Fin.sum_univ_two, triCurlDualII]; ring

/-- Biorthogonality of `triCurlBasisI` and `triCurlDualI`. -/
theorem l2InnerVec_triCurlBasisI_triCurlDualI {i j k l : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 2 ≤ k)
    (hl : 1 ≤ l) : l2InnerVec refTriangle (triCurlBasisI i j) (triCurlDualI k l) =
      kroneckerDelta i k * kroneckerDelta j l := by
  simpa using l2InnerVec_triCurl_typeI_II hi hj hk hl 0 0
/-- Orthogonality of `triCurlBasisI` and `triCurlDualII`. -/
theorem l2InnerVec_triCurlBasisI_triCurlDualII {i j k l : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hk : 2 ≤ k) (hl : 1 ≤ l) :
    l2InnerVec refTriangle (triCurlBasisI i j) (triCurlDualII k l) = 0 := by
  simpa [kroneckerDelta_of_ne] using l2InnerVec_triCurl_typeI_II hi hj hk hl 0 1
/-- Orthogonality of `triCurlBasisII` and `triCurlDualI`. -/
theorem l2InnerVec_triCurlBasisII_triCurlDualI {i j k l : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hk : 2 ≤ k) (hl : 1 ≤ l) :
    l2InnerVec refTriangle (triCurlBasisII i j) (triCurlDualI k l) = 0 := by
  simpa [kroneckerDelta_of_ne] using l2InnerVec_triCurl_typeI_II hi hj hk hl 1 0
/-- Biorthogonality of `triCurlBasisII` and `triCurlDualII`. -/
theorem l2InnerVec_triCurlBasisII_triCurlDualII {i j k l : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hk : 2 ≤ k) (hl : 1 ≤ l) : l2InnerVec refTriangle (triCurlBasisII i j) (triCurlDualII k l) =
      kroneckerDelta i k * kroneckerDelta j l := by
  simpa using l2InnerVec_triCurl_typeI_II hi hj hk hl 1 1

private lemma l2InnerVec_triCurlBasisIII_comb (j : ℕ) {k : ℕ} (hk : 2 ≤ k) (l : ℕ) (a b : ℝ) :
    l2InnerVec refTriangle (triCurlBasisIII j)
      ((1 / 2 : ℝ) • (a • triDualB k l + b • triDualC k l)) = 0 := by
  have hb : l2InnerVec refTriangle (triCurlBasisIII j) (triDualB k l) = 0 := by
    let g (y : ℝ) : ℝ := (1 / 2 : ℝ) * ((1 - y) / 2) ^ 1 * ((1 - y) / 2) ^ (k - 1) *
      (integratedJacobiPoly 3 j).eval y *
      (Polynomial.jacobiPoly ℝ (2 * (k : ℝ) - 1) 1 (l - 1)).eval y
    refine l2InnerVec_eq_zero_of_duffy (continuousOn_triCurlBasisIII j)
      (continuousOn_triDualB k l) (g := g) (legendrePoly (k - 1)).continuous.continuousOn
      (cont_half_pow_mul (1 / 2) 1 (k - 1) _ _) (fun η _ y hy ↦ ?_)
      (integral_legendrePoly_eq_zero (by omega))
    rw [triCurlBasisIII, triDualB_duffy k l hy.2.ne, triWhitneyEdge, duffyTri_one,
      real_inner_smul_left, inner_vec2]; dsimp [g]; ring
  have hc : l2InnerVec refTriangle (triCurlBasisIII j) (triDualC k l) = 0 := by
    let f (η : ℝ) : ℝ := ((k : ℝ) + 1) * (Polynomial.jacobiPoly ℝ 1 1 (k - 1)).eval η -
      (k : ℝ) * η * (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval η
    let g (y : ℝ) : ℝ := (1 / 2 : ℝ) * ((1 - y) / 2) ^ k * ((1 - y) / 2) ^ 0 *
      (integratedJacobiPoly 3 j).eval y *
      (Polynomial.jacobiPoly ℝ (2 * (k : ℝ)) 0 (l - 1)).eval y
    have hf : ContinuousOn f (Icc (-1) 1) :=
      ((continuous_const.mul (Polynomial.jacobiPoly ℝ 1 1 (k - 1)).continuous).sub
        ((continuous_const.mul continuous_id).mul
          (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).continuous)).continuousOn
    refine l2InnerVec_eq_zero_of_duffy (continuousOn_triCurlBasisIII j)
      (continuousOn_triDualC k l) (g := g) hf (cont_half_pow_mul (1 / 2) k 0 _ _)
      (fun η _ y hy ↦ ?_) (integral_nedelec_cancel_jacobi_one_one hk)
    have hpow : ((1 - y) / 2) ^ k = ((1 - y) / 2) * ((1 - y) / 2) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
    rw [triCurlBasisIII, triDualC_duffy k l hy.2.ne, triWhitneyEdge, duffyTri_zero, duffyTri_one,
      real_inner_smul_left, inner_vec2]; dsimp [f, g]; rw [hpow]; ring
  have hB : ContinuousOn (a • triDualB k l) refTriangle :=
    continuousOn_const.smul (continuousOn_triDualB k l)
  have hC : ContinuousOn (b • triDualC k l) refTriangle :=
    continuousOn_const.smul (continuousOn_triDualC k l)
  rw [l2InnerVec_smul_right, l2InnerVec_add_right_of_continuousOn isCompact_refTriangle
    (continuousOn_triCurlBasisIII j) hB hC, l2InnerVec_smul_right, l2InnerVec_smul_right,
    hb, hc]; ring

/-- Orthogonality of `triCurlBasisIII` and `triCurlDualI`. -/
theorem l2InnerVec_triCurlBasisIII_triCurlDualI (j : ℕ) {k : ℕ} (hk : 2 ≤ k) (l : ℕ) :
    l2InnerVec refTriangle (triCurlBasisIII j) (triCurlDualI k l) = 0 :=
  l2InnerVec_triCurlBasisIII_comb j hk l (triAlpha1 k l) (triAlpha2 k l)
/-- Orthogonality of `triCurlBasisIII` and `triCurlDualII`. -/
theorem l2InnerVec_triCurlBasisIII_triCurlDualII (j : ℕ) {k : ℕ} (hk : 2 ≤ k) (l : ℕ) :
    l2InnerVec refTriangle (triCurlBasisIII j) (triCurlDualII k l) = 0 := by
  convert l2InnerVec_triCurlBasisIII_comb j hk l (triAlpha1 k l) (-triAlpha2 k l) using 2
  ext p; simp [triCurlDualII, neg_smul, sub_eq_add_neg]

private lemma l2InnerVec_triCurlAux_comb_triCurlDualIII {i : ℕ} (hi : 2 ≤ i) (j l : ℕ) (s : ℝ) :
    l2InnerVec refTriangle (triCurlAuxI i j + s • triCurlAuxII i j) (triCurlDualIII l) = 0 := by
  let g (y : ℝ) : ℝ := triAlpha3 l * ((1 - y) / 2) ^ (i - 1) * ((1 - y) / 2) ^ 0 *
    (integratedJacobiPoly (2 * (i : ℝ)) j).eval y * (Polynomial.jacobiPoly ℝ 2 1 (l - 1)).eval y
  have h1 : l2InnerVec refTriangle (triCurlAuxI i j) (triCurlDualIII l) = 0 := by
    refine l2InnerVec_eq_zero_of_duffy (continuousOn_triCurlAuxI i j)
      (continuousOn_triCurlDualIII l) (g := g) (legendrePoly (i - 1)).continuous.continuousOn
      (cont_half_pow_mul (triAlpha3 l) (i - 1) 0 _ _) (fun η _ y hy ↦ ?_)
      (integral_legendrePoly_eq_zero (by omega))
    rw [triCurlAuxI_duffy i j hy.2.ne, triCurlDualIII, Pi.smul_apply, duffyTri_one, vec2_smul,
      inner_vec2]; dsimp [g]; ring
  have h2 : l2InnerVec refTriangle (triCurlAuxII i j) (triCurlDualIII l) = 0 := by
    rw [l2InnerVec_def]; simp [triCurlAuxII, triCurlDualIII]
  have hS : ContinuousOn (s • triCurlAuxII i j) refTriangle :=
    continuousOn_const.smul (continuousOn_triCurlAuxII i j)
  rw [l2InnerVec_add_left_of_continuousOn isCompact_refTriangle (continuousOn_triCurlAuxI i j) hS
    (continuousOn_triCurlDualIII l), l2InnerVec_smul_left, h1, h2, mul_zero, add_zero]

/-- Orthogonality of `triCurlBasisI` and `triCurlDualIII`. -/
theorem l2InnerVec_triCurlBasisI_triCurlDualIII {i : ℕ} (hi : 2 ≤ i) (j l : ℕ) :
    l2InnerVec refTriangle (triCurlBasisI i j) (triCurlDualIII l) = 0 := by
  convert l2InnerVec_triCurlAux_comb_triCurlDualIII hi j l 1 using 2; ext p; simp [triCurlBasisI]
/-- Orthogonality of `triCurlBasisII` and `triCurlDualIII`. -/
theorem l2InnerVec_triCurlBasisII_triCurlDualIII {i : ℕ} (hi : 2 ≤ i) (j l : ℕ) :
    l2InnerVec refTriangle (triCurlBasisII i j) (triCurlDualIII l) = 0 := by
  convert l2InnerVec_triCurlAux_comb_triCurlDualIII hi j l (-1) using 2
  ext p; simp [triCurlBasisII, sub_eq_add_neg]

/-- Biorthogonality of `triCurlBasisIII` and `triCurlDualIII`. -/
theorem l2InnerVec_triCurlBasisIII_triCurlDualIII {j l : ℕ} (hj : 1 ≤ j) (hl : 1 ≤ l) :
    l2InnerVec refTriangle (triCurlBasisIII j) (triCurlDualIII l) = kroneckerDelta j l := by
  let g (y : ℝ) : ℝ := ((1 / 2 : ℝ) * triAlpha3 l) * ((1 - y) / 2) ^ 1 * ((1 - y) / 2) ^ 0 *
    (integratedJacobiPoly 3 j).eval y * (Polynomial.jacobiPoly ℝ 2 1 (l - 1)).eval y
  let g' (y : ℝ) : ℝ := ((1 / 2 : ℝ) * triAlpha3 l) * (((1 - y) / 2) ^ (3 - 1) *
    (integratedJacobiPoly ((3 : ℕ) : ℝ) j).eval y *
    (Polynomial.jacobiPoly ℝ (((3 : ℕ) : ℝ) - 1) 1 (l - 1)).eval y)
  have hres := l2InnerVec_duffy_diag (i := 1) (k := 1) (j := j) (l := l) (c := 2)
    (d := ((1 / 2 : ℝ) * triAlpha3 l) * (4 / ((2 * (l : ℝ) + 3 - 1) * ((l : ℝ) + 3 - 1))))
    (α := 1) (continuousOn_triCurlBasisIII j) (continuousOn_triCurlDualIII l)
    (f := fun _ ↦ (1 : ℝ)) (g := g) (g' := g') continuousOn_const
    (cont_half_pow_mul ((1 / 2 : ℝ) * triAlpha3 l) 1 0 _ _)
    (fun η _ y _ ↦ by
      simp only [triCurlBasisIII, triCurlDualIII, triWhitneyEdge, Pi.smul_apply, duffyTri_one,
        vec2_smul, inner_vec2, mul_zero, add_zero, g]; ring)
    (by simp; norm_num)
    (fun _ ↦ by ext y; dsimp [g, g']; norm_num; ring)
    (fun _ ↦ by
      dsimp [g']
      have hJ := integral_half_one_sub_pow_mul_integratedJacobi_mul_jacobi (s := 3) (by omega) hj hl
      norm_num at hJ
      rw [intervalIntegral.integral_const_mul, show (3 : ℝ) - 1 = 2 by norm_num, hJ]
      split_ifs <;> simp)
    (fun _ hjl ↦ by
      subst hjl
      rw [show (2 : ℝ) * (j : ℝ) + 3 - 1 = 2 * (j : ℝ) + 2 by ring,
        show (j : ℝ) + 3 - 1 = (j : ℝ) + 2 by ring]
      dsimp [triAlpha3]; field_simp [show 2 * (j : ℝ) + 2 ≠ 0 by positivity,
        show (j : ℝ) + 2 ≠ 0 by positivity])
  simpa using hres

/-- Index set for interior triangular `H(\mathrm{curl})` primal and dual basis functions of
order `p`. -/
inductive TriCurlIdx (p : ℕ) : Type
  | typeI (i j : ℕ) (hi : 2 ≤ i) (hj : 1 ≤ j) (hij : i + j ≤ p) : TriCurlIdx p
  | typeII (i j : ℕ) (hi : 2 ≤ i) (hj : 1 ≤ j) (hij : i + j ≤ p) : TriCurlIdx p
  | typeIII (j : ℕ) (hj : 1 ≤ j) (hjp : 1 + j ≤ p) : TriCurlIdx p
  deriving DecidableEq

/-- Finiteness of `TriCurlIdx p`. -/
instance instFintypeTriCurlIdx (p : ℕ) : Fintype (TriCurlIdx p) := by
  let e : TriCurlIdx p ≃
      ({q : Fin (p + 1) × Fin (p + 1) // 2 ≤ (q.1 : ℕ) ∧ 1 ≤ (q.2 : ℕ) ∧
          (q.1 : ℕ) + (q.2 : ℕ) ≤ p} ⊕
        {q : Fin (p + 1) × Fin (p + 1) // 2 ≤ (q.1 : ℕ) ∧ 1 ≤ (q.2 : ℕ) ∧
          (q.1 : ℕ) + (q.2 : ℕ) ≤ p}) ⊕
      {j : Fin (p + 1) // 1 ≤ (j : ℕ) ∧ 1 + (j : ℕ) ≤ p} :=
    { toFun := fun
        | .typeI i j hi hj hij => Sum.inl (Sum.inl ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hi, hj, hij⟩)
        | .typeII i j hi hj hij =>
            Sum.inl (Sum.inr ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hi, hj, hij⟩)
        | .typeIII j hj hjp => Sum.inr ⟨⟨j, by omega⟩, hj, hjp⟩
      invFun := fun
        | Sum.inl (Sum.inl ⟨(i, j), hi, hj, hij⟩) => .typeI i.1 j.1 hi hj hij
        | Sum.inl (Sum.inr ⟨(i, j), hi, hj, hij⟩) => .typeII i.1 j.1 hi hj hij
        | Sum.inr ⟨j, hj, hjp⟩ => .typeIII j.1 hj hjp
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by rcases x with (⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩) | ⟨_, _⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Nonemptiness of all three triangular basis blocks inside `TriCurlIdx p` for `3 ≤ p`. -/
theorem triCurlIdx_nonempty_all_types {p : ℕ} (hp : 3 ≤ p) :
    ∃ a b c : TriCurlIdx p, a = .typeI 2 1 (by omega) (by omega) hp ∧
      b = .typeII 2 1 (by omega) (by omega) hp ∧ c = .typeIII 1 (by omega) (by omega) :=
  ⟨.typeI 2 1 (by omega) (by omega) hp, .typeII 2 1 (by omega) (by omega) hp,
    .typeIII 1 (by omega) (by omega), rfl, rfl, rfl⟩

/-- Unified primal triangular `H(\mathrm{curl})` basis family inside `contOnSubmodule`. -/
noncomputable def triCurlPrimal {p : ℕ} : TriCurlIdx p → contOnSubmodule refTriangle Vec2
  | .typeI i j _ _ _ => toContTri (continuousOn_triCurlBasisI i j)
  | .typeII i j _ _ _ => toContTri (continuousOn_triCurlBasisII i j)
  | .typeIII j _ _ => toContTri (continuousOn_triCurlBasisIII j)

/-- Unified normalized dual triangular `H(\mathrm{curl})` basis family inside `contOnSubmodule`. -/
noncomputable def triCurlDual {p : ℕ} : TriCurlIdx p → contOnSubmodule refTriangle Vec2
  | .typeI k l _ _ _ => toContTri (continuousOn_triCurlDualI k l)
  | .typeII k l _ _ _ => toContTri (continuousOn_triCurlDualII k l)
  | .typeIII l _ _ => toContTri (continuousOn_triCurlDualIII l)

/-- Unified tangential boundary trace vanishing for `triCurlPrimal`. -/
theorem triCurlPrimal_tangential_trace {p : ℕ} (μ : TriCurlIdx p) (q : Vec2) :
    (q 1 = -1 → inner ℝ ((triCurlPrimal μ : Vec2 → Vec2) q) (vec2 1 0) = 0) ∧
      (2 * q 0 = 1 - q 1 → inner ℝ ((triCurlPrimal μ : Vec2 → Vec2) q) (vec2 (-1) 2) = 0) ∧
      (2 * q 0 = -(1 - q 1) → inner ℝ ((triCurlPrimal μ : Vec2 → Vec2) q) (vec2 1 2) = 0) := by
  cases μ with
  | typeI i j hi hj _ => exact triCurlBasisI_tangential_trace hi hj q
  | typeII i j hi hj _ => exact triCurlBasisII_tangential_trace hi hj q
  | typeIII j hj _ => exact triCurlBasisIII_tangential_trace hj q

/-- Unified biorthogonality theorem for `triCurlPrimal` and `triCurlDual` under
`l2BilinVec isCompact_refTriangle`. -/
theorem l2BilinVec_triCurlPrimal_triCurlDual {p : ℕ} (μ ν : TriCurlIdx p) :
    l2BilinVec isCompact_refTriangle (triCurlPrimal μ) (triCurlDual ν) = kroneckerDelta μ ν := by
  classical
  cases μ <;> cases ν <;>
    simp only [l2BilinVec_apply, triCurlPrimal, triCurlDual, toContTri]
  · rw [l2InnerVec_triCurlBasisI_triCurlDualI ‹_› ‹_› ‹_› ‹_›, kroneckerDelta_eq_ite]
    simp only [kroneckerDelta_eq_ite]; split_ifs <;> simp_all
  · rw [l2InnerVec_triCurlBasisI_triCurlDualII ‹_› ‹_› ‹_› ‹_›,
      kroneckerDelta_of_ne (fun h ↦ by cases h)]
  · rw [l2InnerVec_triCurlBasisI_triCurlDualIII ‹_› _ _,
      kroneckerDelta_of_ne (fun h ↦ by cases h)]
  · rw [l2InnerVec_triCurlBasisII_triCurlDualI ‹_› ‹_› ‹_› ‹_›,
      kroneckerDelta_of_ne (fun h ↦ by cases h)]
  · rw [l2InnerVec_triCurlBasisII_triCurlDualII ‹_› ‹_› ‹_› ‹_›, kroneckerDelta_eq_ite]
    simp only [kroneckerDelta_eq_ite]; split_ifs <;> simp_all
  · rw [l2InnerVec_triCurlBasisII_triCurlDualIII ‹_› _ _,
      kroneckerDelta_of_ne (fun h ↦ by cases h)]
  · rw [l2InnerVec_triCurlBasisIII_triCurlDualI _ ‹_› _,
      kroneckerDelta_of_ne (fun h ↦ by cases h)]
  · rw [l2InnerVec_triCurlBasisIII_triCurlDualII _ ‹_› _,
      kroneckerDelta_of_ne (fun h ↦ by cases h)]
  · rw [l2InnerVec_triCurlBasisIII_triCurlDualIII ‹_› ‹_›, kroneckerDelta_eq_ite,
      kroneckerDelta_eq_ite]
    simp_all

/-- Raw `l2InnerVec` biorthogonality corollary for `triCurlPrimal` and `triCurlDual`. -/
theorem l2InnerVec_triCurlPrimal_triCurlDual {p : ℕ} (μ ν : TriCurlIdx p) :
    l2InnerVec refTriangle (triCurlPrimal μ : Vec2 → Vec2) (triCurlDual ν : Vec2 → Vec2) =
      kroneckerDelta μ ν := by
  simpa [l2BilinVec_apply] using l2BilinVec_triCurlPrimal_triCurlDual μ ν

/-- Triangular `H(\mathrm{curl})` Petrov--Galerkin projection operator `𝒫_p`. -/
noncomputable def triCurlProj (p : ℕ) :
    contOnSubmodule refTriangle Vec2 →ₗ[ℝ] contOnSubmodule refTriangle Vec2 :=
  biorthogonalProj (l2BilinVec isCompact_refTriangle) (@triCurlPrimal p) (@triCurlDual p)
/-- Definitional expansion of `triCurlProj`. -/
theorem triCurlProj_def (p : ℕ) : ⇑(triCurlProj p) = fun u ↦ ∑ μ : TriCurlIdx p,
    l2BilinVec isCompact_refTriangle u (triCurlDual μ) • triCurlPrimal μ :=
  biorthogonalProj_def _ _ _
/-- Pointwise evaluation of `triCurlProj p`. -/
@[simp] theorem triCurlProj_apply (p : ℕ) (u : contOnSubmodule refTriangle Vec2) :
    triCurlProj p u = ∑ μ : TriCurlIdx p,
      l2BilinVec isCompact_refTriangle u (triCurlDual μ) • triCurlPrimal μ :=
  biorthogonalProj_apply _ _ _ u
/-- Values of `triCurlProj p` lie in the primal span. -/
theorem triCurlProj_mem_span (p : ℕ) (u : contOnSubmodule refTriangle Vec2) :
    triCurlProj p u ∈ Submodule.span ℝ (Set.range (@triCurlPrimal p)) :=
  biorthogonalProj_mem_span _ _ _ u
/-- Reproduction of primal basis elements under `triCurlProj p`. -/
theorem triCurlProj_apply_primal {p : ℕ} (μ : TriCurlIdx p) :
    triCurlProj p (triCurlPrimal μ) = triCurlPrimal μ :=
  biorthogonalProj_apply_primal _ _ _ l2BilinVec_triCurlPrimal_triCurlDual μ
/-- Idempotence of `triCurlProj p`. -/
theorem triCurlProj_idem (p : ℕ) (u : contOnSubmodule refTriangle Vec2) :
    triCurlProj p (triCurlProj p u) = triCurlProj p u :=
  biorthogonalProj_idem _ _ _ l2BilinVec_triCurlPrimal_triCurlDual u
/-- Petrov--Galerkin variational characterization of `triCurlProj p`. -/
theorem triCurlProj_petrovGalerkin (p : ℕ) (u : contOnSubmodule refTriangle Vec2)
    {v : contOnSubmodule refTriangle Vec2}
    (hv : v ∈ Submodule.span ℝ (Set.range (@triCurlDual p))) :
    l2BilinVec isCompact_refTriangle (triCurlProj p u) v = l2BilinVec isCompact_refTriangle u v :=
  biorthogonalProj_petrovGalerkin _ _ _ l2BilinVec_triCurlPrimal_triCurlDual u hv
/-- Uniqueness of the Petrov--Galerkin projection inside the primal span. -/
theorem eq_triCurlProj_of_petrovGalerkin (p : ℕ) (u q : contOnSubmodule refTriangle Vec2)
    (hq : q ∈ Submodule.span ℝ (Set.range (@triCurlPrimal p)))
    (hpg : ∀ v ∈ Submodule.span ℝ (Set.range (@triCurlDual p)),
      l2BilinVec isCompact_refTriangle q v = l2BilinVec isCompact_refTriangle u v) :
    q = triCurlProj p u :=
  eq_biorthogonalProj_of_petrovGalerkin _ _ _ l2BilinVec_triCurlPrimal_triCurlDual u q hq hpg
/-- Linear independence of both primal and dual triangular `H(\mathrm{curl})` families. -/
theorem triCurl_linearIndependent (p : ℕ) :
    LinearIndependent ℝ (@triCurlPrimal p) ∧ LinearIndependent ℝ (@triCurlDual p) :=
  linearIndependent_of_biorthogonal _ _ _ l2BilinVec_triCurlPrimal_triCurlDual

/-- Counterexample to the negative sign in the literal printed formula for `b^{\triangle, I}`. -/
theorem triCurlDualI_neg_sign_counterexample :
    l2InnerVec refTriangle (triCurlBasisI 2 1)
        (fun p ↦ (-1 / 2 : ℝ) • (triAlpha1 2 1 • triDualB 2 1 p +
          triAlpha2 2 1 • triDualC 2 1 p)) = -1 ∧
      l2InnerVec refTriangle (triCurlBasisI 2 1)
        (fun p ↦ (-1 / 2 : ℝ) • (triAlpha1 2 1 • triDualB 2 1 p +
          triAlpha2 2 1 • triDualC 2 1 p)) ≠ 1 := by
  have heq : (fun p ↦ (-1 / 2 : ℝ) • (triAlpha1 2 1 • triDualB 2 1 p +
      triAlpha2 2 1 • triDualC 2 1 p)) = (-1 : ℝ) • triCurlDualI 2 1 := by
    ext p; simp [triCurlDualI, smul_smul]; ring
  have hval : l2InnerVec refTriangle (triCurlBasisI 2 1)
      (fun p ↦ (-1 / 2 : ℝ) • (triAlpha1 2 1 • triDualB 2 1 p +
        triAlpha2 2 1 • triDualC 2 1 p)) = -1 := by
    rw [heq, l2InnerVec_smul_right,
      l2InnerVec_triCurlBasisI_triCurlDualI (by omega) (by omega) (by omega) (by omega)]; simp
  exact ⟨hval, by rw [hval]; norm_num⟩

private lemma integral_poly4 (a b c d e : ℝ) :
    ∫ y in (-1 : ℝ)..1, (a + b * y + c * y ^ 2 + d * y ^ 3 + e * y ^ 4) =
      2 * (a + c / 3 + e / 5) := by
  let F (y : ℝ) : ℝ := a * y + b / 2 * y ^ 2 + c / 3 * y ^ 3 + d / 4 * y ^ 4 + e / 5 * y ^ 5
  have hF : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F (a + b * y + c * y ^ 2 + d * y ^ 3 + e * y ^ 4) y := fun y _ ↦
    (((((hasDerivAt_id y).const_mul a).add ((hasDerivAt_pow 2 y).const_mul (b / 2))).add
      ((hasDerivAt_pow 3 y).const_mul (c / 3))).add
      ((hasDerivAt_pow 4 y).const_mul (d / 4))).add
      ((hasDerivAt_pow 5 y).const_mul (e / 5)) |>.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((by fun_prop :
    Continuous (fun y : ℝ ↦ a + b * y + c * y ^ 2 + d * y ^ 3 + e * y ^ 4)).intervalIntegrable
    (-1) 1)]
  norm_num [F]; ring

private lemma l2InnerVec_triCurlBasisIII_one_triDualB (l : ℕ) (c : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1))
    (hfg : ∀ η y : ℝ, inner ℝ (triCurlBasisIII 1 (duffyTri η y))
      (c • triDualB 1 l (duffyTri η y)) = g y)
    (a b c' d e : ℝ) (hy : (fun y : ℝ ↦ ((1 - y) / 2) * g y) =
      fun y ↦ a + b * y + c' * y ^ 2 + d * y ^ 3 + e * y ^ 4) :
    l2InnerVec refTriangle (triCurlBasisIII 1) (fun p ↦ c • triDualB 1 l p) =
      4 * (a + c' / 3 + e / 5) := by
  have hc : ContinuousOn (fun p ↦ c • triDualB 1 l p) refTriangle :=
    ContinuousOn.smul (f := fun _ ↦ c) continuousOn_const (continuousOn_triDualB 1 l)
  rw [l2InnerVec_def, integral_refTriangle_duffy_mul
    ((continuousOn_triCurlBasisIII 1).inner hc) (f := fun _ ↦ (1 : ℝ)) continuousOn_const hg
    (fun η _ y _ ↦ by simpa using hfg η y)]
  rw [show ∫ _x in (-1 : ℝ)..1, (1 : ℝ) = 2 by simp; norm_num, hy, integral_poly4]; ring

/-- Counterexample to the literal printed `\alpha_3 B_{1l}` formula for `b^{\triangle, III}`. -/
theorem triCurlDualIII_literal_counterexample :
    l2InnerVec refTriangle (triCurlBasisIII 1)
        (fun p ↦ ((1 / 16 : ℝ) * (2 * 2 + 2) * (2 + 2)) • triDualB 1 2 p) = -(1 / 5 : ℝ) ∧
      l2InnerVec refTriangle (triCurlBasisIII 1)
        (fun p ↦ ((1 / 16 : ℝ) * (2 * 2 + 2) * (2 + 2)) • triDualB 1 2 p) ≠ 0 ∧
      l2InnerVec refTriangle (triCurlBasisIII 1)
        (fun p ↦ ((1 / 16 : ℝ) * (2 * 1 + 2) * (1 + 2)) • triDualB 1 1 p) = 1 / 4 ∧
      l2InnerVec refTriangle (triCurlBasisIII 1)
        (fun p ↦ ((1 / 16 : ℝ) * (2 * 1 + 2) * (1 + 2)) • triDualB 1 1 p) ≠ 1 := by
  have h12 : l2InnerVec refTriangle (triCurlBasisIII 1)
      (fun p ↦ ((1 / 16 : ℝ) * (2 * 2 + 2) * (2 + 2)) • triDualB 1 2 p) = -(1 / 5 : ℝ) := by
    rw [l2InnerVec_triCurlBasisIII_one_triDualB 2 ((1 / 16 : ℝ) * (2 * 2 + 2) * (2 + 2))
      (g := fun y ↦ (3 / 4 : ℝ) * (1 + y) * (1 - y) * y) (by fun_prop)
      (fun η y ↦ by
        simp only [triCurlBasisIII, triDualB, triWhitneyEdge, duffyTri_one,
          integratedJacobiPoly_def, Polynomial.jacobiPoly_zero, show (2 : ℕ) - 1 = 1 by rfl,
          Polynomial.jacobiPoly_one, real_inner_smul_left, real_inner_smul_right, inner_vec2]
        norm_num; ring)
      0 (3 / 8) (-3 / 8) (-3 / 8) (3 / 8) (by ext y; ring)]
    norm_num
  have h11 : l2InnerVec refTriangle (triCurlBasisIII 1)
      (fun p ↦ ((1 / 16 : ℝ) * (2 * 1 + 2) * (1 + 2)) • triDualB 1 1 p) = 1 / 4 := by
    rw [l2InnerVec_triCurlBasisIII_one_triDualB 1 ((1 / 16 : ℝ) * (2 * 1 + 2) * (1 + 2))
      (g := fun y ↦ (3 / 16 : ℝ) * (1 + y) * (1 - y)) (by fun_prop)
      (fun η y ↦ by
        simp only [triCurlBasisIII, triDualB, triWhitneyEdge, duffyTri_one,
          integratedJacobiPoly_def, Polynomial.jacobiPoly_zero,
          real_inner_smul_left, real_inner_smul_right, inner_vec2]
        norm_num; ring)
      (3 / 32) (-3 / 32) (-3 / 32) (3 / 32) 0 (by ext y; ring)]
    norm_num
  exact ⟨h12, by rw [h12]; norm_num, h11, by rw [h11]; norm_num⟩

/-- Counterexample to the proof display `\alpha_1 = \frac{1}{8}(2i-1)(2j-2i-1)(j+2i-1)`
(`main.tex:582`): at `(i, j) = (2, 2)`, the literal expression evaluates to `-15 / 8` whereas
`triAlpha1 2 2 = 105 / 8`, and pairing `\tilde{v}_{2,2}^{\triangle,I}` against
`\alpha_1^{\mathrm{lit}} B_{2,2}` gives `-1 / 7 ≠ 1`. -/
theorem triAlpha1_proof_sign_counterexample :
    (1 / 8 : ℝ) * (2 * 2 - 1) * (2 * 2 - 2 * 2 - 1) * (2 + 2 * 2 - 1) ≠ triAlpha1 2 2 ∧
      l2InnerVec refTriangle (triCurlAuxI 2 2)
        (((1 / 8 : ℝ) * (2 * 2 - 1) * (2 * 2 - 2 * 2 - 1) * (2 + 2 * 2 - 1)) •
          triDualB 2 2) = -(1 / 7 : ℝ) ∧
      l2InnerVec refTriangle (triCurlAuxI 2 2)
        (((1 / 8 : ℝ) * (2 * 2 - 1) * (2 * 2 - 2 * 2 - 1) * (2 + 2 * 2 - 1)) •
          triDualB 2 2) ≠ 1 := by
  have hval : l2InnerVec refTriangle (triCurlAuxI 2 2)
      (((1 / 8 : ℝ) * (2 * 2 - 1) * (2 * 2 - 2 * 2 - 1) * (2 + 2 * 2 - 1)) •
        triDualB 2 2) = -(1 / 7 : ℝ) := by
    rw [l2InnerVec_smul_right,
      l2InnerVec_triCurlAuxI_triDualB (by omega) (by omega) (by omega) (by omega)]
    norm_num [triAlpha1]
  refine ⟨by norm_num [triAlpha1], hval, by rw [hval]; norm_num⟩

end Papers.arxiv_2310_06986

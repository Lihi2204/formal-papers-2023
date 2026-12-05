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

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2310_06986.ReferenceElements

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Homogenized Polynomial Continuity and Duffy Gradient Calculus

Develops homogenized polynomial evaluation across collapsed simplex vertices (yielding global
`ContinuousOn` on `refTriangle` and `refTetrahedron` for scaled univariate polynomials) together
with classical Hilbert-space `HasGradientAt` and `gradient` chain-rule identities on `Vec2` and
`Vec3` under standard Lean axioms.

## Main declarations

* Homogenized polynomial continuity: `homogPolyEval`, `eval_div_mul_pow_eq_homogPolyEval`,
  `continuousOn_refTriangle_scale`, `continuousOn_refTetrahedron_scale_x`,
  `continuousOn_refTetrahedron_scale_y`.
* Classical `HasGradientAt` / `gradient` formulas: `hasGradientAt_mul`, `hasGradientAt_vec2_scale`,
  `gradient_vec2_scale`, `hasGradientAt_vec2_snd`, `gradient_vec2_snd`,
  `hasGradientAt_vec3_scale_x`, `gradient_vec3_scale_x`, `hasGradientAt_vec3_scale_y`,
  `gradient_vec3_scale_y`, `hasGradientAt_vec3_trd`, `gradient_vec3_trd`.

## Source correspondence

* Auxiliary Duffy gradients: `main.tex` `eq:DualGrad` (lines 428–437) and lines 636–649.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_06986

open scoped Polynomial

/-- Degree-`d` homogenization `\sum_{r=0}^d P_r u^r v^{d-r}` of a univariate polynomial `P`. -/
noncomputable def homogPolyEval (P : ℝ[X]) (d : ℕ) (u v : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (d + 1), P.coeff r * u ^ r * v ^ (d - r)

/-- Explicit sum formula for `homogPolyEval`. -/
theorem homogPolyEval_def (P : ℝ[X]) (d : ℕ) (u v : ℝ) :
    homogPolyEval P d u v = ∑ r ∈ Finset.range (d + 1), P.coeff r * u ^ r * v ^ (d - r) := by rfl

/-- Joint continuity of `homogPolyEval P d` on `\mathbb{R} \times \mathbb{R}`. -/
theorem continuous_homogPolyEval (P : ℝ[X]) (d : ℕ) :
    Continuous (fun q : ℝ × ℝ ↦ homogPolyEval P d q.1 q.2) := by
  suffices ∀ n, Continuous (fun q : ℝ × ℝ ↦ ∑ r ∈ Finset.range n,
      P.coeff r * q.1 ^ r * q.2 ^ (d - r)) from this (d + 1)
  intro n; induction n with
  | zero => simpa using continuous_const
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact Continuous.add ih <| Continuous.mul
      (Continuous.mul continuous_const (Continuous.pow continuous_fst n))
      (Continuous.pow continuous_snd (d - n))

/-- For `\deg P \le d` and `v \neq 0 \lor u = 0`, `P(u / v) v^d` equals `homogPolyEval P d u v`. -/
theorem eval_div_mul_pow_eq_homogPolyEval {P : ℝ[X]} {d : ℕ} (hd : P.natDegree ≤ d) {u v : ℝ}
    (huv : v ≠ 0 ∨ u = 0) : P.eval (u / v) * v ^ d = homogPolyEval P d u v := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_mul, homogPolyEval]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rcases eq_or_ne v 0 with rfl | hv
  · have hu0 : u = 0 := huv.resolve_left (not_not.mpr rfl)
    subst hu0
    rcases eq_or_ne d 0 with rfl | hd0
    · have hr0 : r = 0 := Nat.le_zero.mp hrd
      subst hr0; simp
    · rw [zero_pow hd0, mul_zero]
      rcases eq_or_ne r 0 with rfl | hr0 <;> [simp [zero_pow hd0]; simp [zero_pow hr0]]
  · have hvd : v ^ d = v ^ r * v ^ (d - r) := by rw [← pow_add, Nat.add_sub_of_le hrd]
    rw [hvd, div_pow, mul_assoc (P.coeff r), ← mul_assoc (u ^ r / v ^ r),
      div_mul_cancel₀ _ (pow_ne_zero r hv), ← mul_assoc]

private lemma scale_div_eq (c u w : ℝ) (hc : c ≠ 0) : c * u / w = u / (w / c) := by
  by_cases hw : w = 0 <;> [simp [hw]; field_simp]

/-- Continuity on `refTriangle` of `P(2 x / (1 - y)) ((1 - y) / 2)^d` when `\deg P \le d`. -/
theorem continuousOn_refTriangle_scale {P : ℝ[X]} {d : ℕ} (hd : P.natDegree ≤ d) :
    ContinuousOn (fun p : Vec2 ↦ P.eval (2 * p 0 / (1 - p 1)) * ((1 - p 1) / 2) ^ d)
      refTriangle := by
  have hc : Continuous (fun p : Vec2 ↦ (p 0, (1 - p 1) / 2)) :=
    (PiLp.continuous_apply 2 _ 0).prodMk
      ((continuous_const.sub (PiLp.continuous_apply 2 _ 1)).div_const 2)
  refine ((continuous_homogPolyEval P d).comp hc).continuousOn.congr fun p hp ↦ ?_
  rw [scale_div_eq 2 _ _ two_ne_zero]
  refine eval_div_mul_pow_eq_homogPolyEval hd ?_
  by_cases h : (1 - p 1) / 2 = 0
  · exact Or.inr (by linarith [hp.2.2.1, hp.2.2.2])
  · exact Or.inl h

/-- Continuity on `refTetrahedron` of `P(4 x / (1 - 2 y - z)) ((1 - 2 y - z) / 4)^d` when
`\deg P \le d`. -/
theorem continuousOn_refTetrahedron_scale_x {P : ℝ[X]} {d : ℕ} (hd : P.natDegree ≤ d) :
    ContinuousOn
      (fun p : Vec3 ↦ P.eval (4 * p 0 / (1 - 2 * p 1 - p 2)) * ((1 - 2 * p 1 - p 2) / 4) ^ d)
      refTetrahedron := by
  have hc : Continuous (fun p : Vec3 ↦ (p 0, (1 - 2 * p 1 - p 2) / 4)) :=
    (PiLp.continuous_apply 2 _ 0).prodMk
      ((((continuous_const.sub (continuous_const.mul (PiLp.continuous_apply 2 _ 1))).sub
        (PiLp.continuous_apply 2 _ 2)).div_const 4))
  refine ((continuous_homogPolyEval P d).comp hc).continuousOn.congr fun p hp ↦ ?_
  rw [scale_div_eq 4 _ _ (by norm_num)]
  refine eval_div_mul_pow_eq_homogPolyEval hd ?_
  by_cases h : (1 - 2 * p 1 - p 2) / 4 = 0
  · exact Or.inr (by linarith [hp.2.2.2.2.1, hp.2.2.2.2.2])
  · exact Or.inl h

/-- Continuity on `refTetrahedron` of `P(2 y / (1 - z)) ((1 - z) / 2)^d` when `\deg P \le d`. -/
theorem continuousOn_refTetrahedron_scale_y {P : ℝ[X]} {d : ℕ} (hd : P.natDegree ≤ d) :
    ContinuousOn (fun p : Vec3 ↦ P.eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ d)
      refTetrahedron := by
  have hc : Continuous (fun p : Vec3 ↦ (p 1, (1 - p 2) / 2)) :=
    (PiLp.continuous_apply 2 _ 1).prodMk
      ((continuous_const.sub (PiLp.continuous_apply 2 _ 2)).div_const 2)
  refine ((continuous_homogPolyEval P d).comp hc).continuousOn.congr fun p hp ↦ ?_
  rw [scale_div_eq 2 _ _ two_ne_zero]
  refine eval_div_mul_pow_eq_homogPolyEval hd ?_
  by_cases h : (1 - p 2) / 2 = 0
  · exact Or.inr (by linarith [hp.2.2.1, hp.2.2.2.1])
  · exact Or.inl h

/-- Product rule for classical `HasGradientAt` on a real Hilbert space. -/
theorem hasGradientAt_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y * g y) (g x • f' + f x • g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  refine (hf.mul hg).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, inner_add_left,
    real_inner_smul_left, smul_eq_mul]
  ring

private lemma hasGradientAt_eval_div_mul_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : ℝ[X]) {d : ℕ} (hd : 1 ≤ d)
    {u v : E → ℝ} {u' v' p : E} (hu : HasGradientAt u u' p) (hv : HasGradientAt v v' p)
    (hvp : v p ≠ 0) :
    HasGradientAt (fun q ↦ P.eval (u q / v q) * v q ^ d)
      ((P.derivative.eval (u p / v p) * v p ^ (d - 1)) • u' -
        (((u p / v p) * P.derivative.eval (u p / v p) - (d : ℝ) * P.eval (u p / v p)) *
          v p ^ (d - 1)) • v') p := by
  rw [hasGradientAt_iff_hasFDerivAt] at hu hv ⊢
  have hinv : HasFDerivAt (fun q ↦ (v q)⁻¹) (-(v p ^ 2)⁻¹ • InnerProductSpace.toDual ℝ E v') p :=
    (hasDerivAt_inv hvp).comp_hasFDerivAt p hv
  have hquot : HasFDerivAt (fun q ↦ u q / v q)
      ((1 / v p) • InnerProductSpace.toDual ℝ E u' -
        (u p / v p ^ 2) • InnerProductSpace.toDual ℝ E v') p := by
    have hmul : HasFDerivAt (fun q ↦ u q * (v q)⁻¹)
        ((1 / v p) • InnerProductSpace.toDual ℝ E u' -
          (u p / v p ^ 2) • InnerProductSpace.toDual ℝ E v') p := by
      refine (hu.mul hinv).congr_fderiv ?_
      ext h
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
      field_simp; ring
    simpa only [div_eq_mul_inv] using hmul
  have hP := (P.hasDerivAt (u p / v p)).comp_hasFDerivAt p hquot
  have hpow := (hasDerivAt_pow d (v p)).comp_hasFDerivAt p hv
  have hvd : v p ^ d = v p * v p ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  refine (hP.mul hpow).congr_fderiv ?_
  ext h
  simp only [Function.comp_apply, add_apply, sub_apply, smul_apply,
    InnerProductSpace.toDual_apply_apply, inner_sub_left, real_inner_smul_left, smul_eq_mul]
  rw [hvd]
  field_simp; ring

private lemma hasGradientAt_vec2_coord0 (p : Vec2) :
    HasGradientAt (fun q : Vec2 ↦ q 0) (vec2 1 0) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.congr_fderiv ?_
  ext h
  change h 0 = inner ℝ (vec2 1 0) h
  conv_rhs => rw [← vec2_eta h]
  rw [inner_vec2]; ring

private lemma hasGradientAt_vec2_coord1 (p : Vec2) :
    HasGradientAt (fun q : Vec2 ↦ q 1) (vec2 0 1) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.congr_fderiv ?_
  ext h
  change h 1 = inner ℝ (vec2 0 1) h
  conv_rhs => rw [← vec2_eta h]
  rw [inner_vec2]; ring

/-- `HasGradientAt` for `P(2 x / (1 - y)) ((1 - y) / 2)^d` on `Vec2` away from `y = 1`. -/
theorem hasGradientAt_vec2_scale (P : ℝ[X]) {d : ℕ} (hd : 1 ≤ d) {p : Vec2} (hp : p 1 ≠ 1) :
    HasGradientAt (fun q : Vec2 ↦ P.eval (2 * q 0 / (1 - q 1)) * ((1 - q 1) / 2) ^ d)
      (vec2 (P.derivative.eval (2 * p 0 / (1 - p 1)) * ((1 - p 1) / 2) ^ (d - 1))
        (((2 * p 0 / (1 - p 1)) * P.derivative.eval (2 * p 0 / (1 - p 1)) -
          (d : ℝ) * P.eval (2 * p 0 / (1 - p 1))) * ((1 - p 1) / 2) ^ (d - 1) / 2)) p := by
  have hv : HasGradientAt (fun q : Vec2 ↦ (1 - q 1) / 2) (vec2 0 (-1 / 2)) p := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := (hasFDerivAt_const (1 : ℝ) p).sub
      (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_vec2_coord1 p))
    simp only [div_eq_inv_mul]
    refine (h1.const_mul (2 : ℝ)⁻¹).congr_fderiv ?_
    ext h
    simp only [smul_apply, sub_apply, zero_apply, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul]
    rw [← vec2_eta h, inner_vec2, inner_vec2]; ring
  have hvp : (1 - p 1) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hp.symm) two_ne_zero
  have hmain := hasGradientAt_eval_div_mul_pow P hd (hasGradientAt_vec2_coord0 p) hv hvp
  simp_rw [← scale_div_eq 2 _ _ two_ne_zero] at hmain
  convert hmain using 1; (refine ext_vec2 ?_ ?_ <;> simp); ring

/-- Classical `gradient` formula for `P(2 x / (1 - y)) ((1 - y) / 2)^d` on `Vec2`. -/
theorem gradient_vec2_scale (P : ℝ[X]) {d : ℕ} (hd : 1 ≤ d) {p : Vec2} (hp : p 1 ≠ 1) :
    gradient (fun q : Vec2 ↦ P.eval (2 * q 0 / (1 - q 1)) * ((1 - q 1) / 2) ^ d) p =
      vec2 (P.derivative.eval (2 * p 0 / (1 - p 1)) * ((1 - p 1) / 2) ^ (d - 1))
        (((2 * p 0 / (1 - p 1)) * P.derivative.eval (2 * p 0 / (1 - p 1)) -
          (d : ℝ) * P.eval (2 * p 0 / (1 - p 1))) * ((1 - p 1) / 2) ^ (d - 1) / 2) :=
  (hasGradientAt_vec2_scale P hd hp).gradient

/-- `HasGradientAt` for a univariate polynomial evaluated at the second coordinate on `Vec2`. -/
theorem hasGradientAt_vec2_snd (P : ℝ[X]) (p : Vec2) :
    HasGradientAt (fun q : Vec2 ↦ P.eval (q 1)) (vec2 0 (P.derivative.eval (p 1))) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_vec2_coord1 p)
  refine ((P.hasDerivAt (p 1)).comp_hasFDerivAt p h1).congr_fderiv ?_
  ext h
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  rw [← vec2_eta h, inner_vec2, inner_vec2]; ring

/-- Classical `gradient` formula for `q \mapsto P(q_1)` on `Vec2`. -/
theorem gradient_vec2_snd (P : ℝ[X]) (p : Vec2) :
    gradient (fun q : Vec2 ↦ P.eval (q 1)) p = vec2 0 (P.derivative.eval (p 1)) :=
  (hasGradientAt_vec2_snd P p).gradient

private lemma hasGradientAt_vec3_coord0 (p : Vec3) :
    HasGradientAt (fun q : Vec3 ↦ q 0) (vec3 1 0 0) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.congr_fderiv ?_
  ext h
  change h 0 = inner ℝ (vec3 1 0 0) h
  conv_rhs => rw [← vec3_eta h]
  rw [inner_vec3]; ring

private lemma hasGradientAt_vec3_coord1 (p : Vec3) :
    HasGradientAt (fun q : Vec3 ↦ q 1) (vec3 0 1 0) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.congr_fderiv ?_
  ext h
  change h 1 = inner ℝ (vec3 0 1 0) h
  conv_rhs => rw [← vec3_eta h]
  rw [inner_vec3]; ring

private lemma hasGradientAt_vec3_coord2 (p : Vec3) :
    HasGradientAt (fun q : Vec3 ↦ q 2) (vec3 0 0 1) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.congr_fderiv ?_
  ext h
  change h 2 = inner ℝ (vec3 0 0 1) h
  conv_rhs => rw [← vec3_eta h]
  rw [inner_vec3]; ring

/-- `HasGradientAt` for `P(4 x / (1 - 2 y - z)) ((1 - 2 y - z) / 4)^d` on `Vec3` away from
`1 - 2 y - z = 0`. -/
theorem hasGradientAt_vec3_scale_x (P : ℝ[X]) {d : ℕ} (hd : 1 ≤ d) {p : Vec3}
    (hp : 1 - 2 * p 1 - p 2 ≠ 0) :
    HasGradientAt
      (fun q : Vec3 ↦ P.eval (4 * q 0 / (1 - 2 * q 1 - q 2)) * ((1 - 2 * q 1 - q 2) / 4) ^ d)
      (let η := 4 * p 0 / (1 - 2 * p 1 - p 2)
       let w := ((1 - 2 * p 1 - p 2) / 4) ^ (d - 1)
       let rem := (η * P.derivative.eval η - (d : ℝ) * P.eval η) * w
       vec3 (P.derivative.eval η * w) (rem / 2) (rem / 4)) p := by
  have hv : HasGradientAt (fun q : Vec3 ↦ (1 - 2 * q 1 - q 2) / 4)
      (vec3 0 (-1 / 2) (-1 / 4)) p := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_vec3_coord1 p)
    have h2 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_vec3_coord2 p)
    simp only [div_eq_inv_mul]
    refine ((((hasFDerivAt_const (1 : ℝ) p).sub (h1.const_mul 2)).sub h2).const_mul
      (4 : ℝ)⁻¹).congr_fderiv ?_
    ext h
    simp only [smul_apply, sub_apply, zero_apply, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul]
    rw [← vec3_eta h]; simp only [inner_vec3]; ring
  have hvp : (1 - 2 * p 1 - p 2) / 4 ≠ 0 := div_ne_zero hp (by norm_num)
  have hmain := hasGradientAt_eval_div_mul_pow P hd (hasGradientAt_vec3_coord0 p) hv hvp
  simp_rw [← scale_div_eq 4 _ _ (by norm_num)] at hmain
  convert hmain using 1; refine ext_vec3 ?_ ?_ ?_ <;> simp <;> ring

/-- Classical `gradient` formula for `P(4 x / (1 - 2 y - z)) ((1 - 2 y - z) / 4)^d` on `Vec3`. -/
theorem gradient_vec3_scale_x (P : ℝ[X]) {d : ℕ} (hd : 1 ≤ d) {p : Vec3}
    (hp : 1 - 2 * p 1 - p 2 ≠ 0) :
    gradient
      (fun q : Vec3 ↦ P.eval (4 * q 0 / (1 - 2 * q 1 - q 2)) * ((1 - 2 * q 1 - q 2) / 4) ^ d) p =
      (let η := 4 * p 0 / (1 - 2 * p 1 - p 2)
       let w := ((1 - 2 * p 1 - p 2) / 4) ^ (d - 1)
       let rem := (η * P.derivative.eval η - (d : ℝ) * P.eval η) * w
       vec3 (P.derivative.eval η * w) (rem / 2) (rem / 4)) :=
  (hasGradientAt_vec3_scale_x P hd hp).gradient

/-- `HasGradientAt` for `P(2 y / (1 - z)) ((1 - z) / 2)^d` on `Vec3` away from `z = 1`. -/
theorem hasGradientAt_vec3_scale_y (P : ℝ[X]) {d : ℕ} (hd : 1 ≤ d) {p : Vec3} (hp : p 2 ≠ 1) :
    HasGradientAt (fun q : Vec3 ↦ P.eval (2 * q 1 / (1 - q 2)) * ((1 - q 2) / 2) ^ d)
      (let χ := 2 * p 1 / (1 - p 2)
       let w := ((1 - p 2) / 2) ^ (d - 1)
       vec3 0 (P.derivative.eval χ * w)
         ((χ / 2 * P.derivative.eval χ - (d : ℝ) / 2 * P.eval χ) * w)) p := by
  have hv : HasGradientAt (fun q : Vec3 ↦ (1 - q 2) / 2) (vec3 0 0 (-1 / 2)) p := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h2 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_vec3_coord2 p)
    simp only [div_eq_inv_mul]
    refine (((hasFDerivAt_const (1 : ℝ) p).sub h2).const_mul (2 : ℝ)⁻¹).congr_fderiv ?_
    ext h
    simp only [smul_apply, sub_apply, zero_apply, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul]
    rw [← vec3_eta h]; simp only [inner_vec3]; ring
  have hvp : (1 - p 2) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hp.symm) two_ne_zero
  have hmain := hasGradientAt_eval_div_mul_pow P hd (hasGradientAt_vec3_coord1 p) hv hvp
  simp_rw [← scale_div_eq 2 _ _ two_ne_zero] at hmain
  convert hmain using 1; (refine ext_vec3 ?_ ?_ ?_ <;> simp); ring

/-- Classical `gradient` formula for `P(2 y / (1 - z)) ((1 - z) / 2)^d` on `Vec3`. -/
theorem gradient_vec3_scale_y (P : ℝ[X]) {d : ℕ} (hd : 1 ≤ d) {p : Vec3} (hp : p 2 ≠ 1) :
    gradient (fun q : Vec3 ↦ P.eval (2 * q 1 / (1 - q 2)) * ((1 - q 2) / 2) ^ d) p =
      (let χ := 2 * p 1 / (1 - p 2)
       let w := ((1 - p 2) / 2) ^ (d - 1)
       vec3 0 (P.derivative.eval χ * w)
         ((χ / 2 * P.derivative.eval χ - (d : ℝ) / 2 * P.eval χ) * w)) :=
  (hasGradientAt_vec3_scale_y P hd hp).gradient

/-- `HasGradientAt` for a univariate polynomial evaluated at the third coordinate on `Vec3`. -/
theorem hasGradientAt_vec3_trd (P : ℝ[X]) (p : Vec3) :
    HasGradientAt (fun q : Vec3 ↦ P.eval (q 2)) (vec3 0 0 (P.derivative.eval (p 2))) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h2 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_vec3_coord2 p)
  refine ((P.hasDerivAt (p 2)).comp_hasFDerivAt p h2).congr_fderiv ?_
  ext h
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  rw [← vec3_eta h]; simp only [inner_vec3]; ring

/-- Classical `gradient` formula for `q \mapsto P(q_2)` on `Vec3`. -/
theorem gradient_vec3_trd (P : ℝ[X]) (p : Vec3) :
    gradient (fun q : Vec3 ↦ P.eval (q 2)) p = vec3 0 0 (P.derivative.eval (p 2)) :=
  (hasGradientAt_vec3_trd P p).gradient

end Papers.arxiv_2310_06986

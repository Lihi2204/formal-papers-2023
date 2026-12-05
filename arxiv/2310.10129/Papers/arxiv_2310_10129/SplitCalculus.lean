module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ognian Kassabov, Velichka Milousheva,
   "Minimal Timelike Surfaces in the Lorentz-Minkowski 3-space and Their Canonical Parameters",
   arXiv:2310.10129, https://arxiv.org/abs/2310.10129, DOI:
   https://doi.org/10.55630/serdica.2023.49.301-316. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10129.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Split-Complex Calculus, Lorentz Geometry, and Weierstrass Curves

Algebraic and differential calculus for the split-complex (double) numbers $\mathbb{D}$,
Lorentz-Minkowski geometry in $\mathbb{R}^3_1$, fundamental forms and curvatures of
Weierstrass and canonical Weierstrass curves, and the classical timelike Enneper surfaces.
-/

public section

namespace Papers.arxiv_2310_10129

private theorem j_def : j = QuadraticAlgebra.omega := rfl
private theorem doubleExpJ_def (φ : ℝ) : doubleExpJ φ = ⟨Real.cosh φ, Real.sinh φ⟩ := rfl
private theorem doubleNullMinus_def (z : Double) : doubleNullMinus z = z.re - z.im := rfl
private theorem doubleNullPlus_def (z : Double) : doubleNullPlus z = z.re + z.im := rfl
private theorem doubleToPair_def (z : Double) : doubleToPair z = (z.re, z.im) := rfl
private theorem doubleOfPair_def (p : ℝ × ℝ) : doubleOfPair p = ⟨p.1, p.2⟩ := rfl
private theorem ofNullFuncs_def (fm fp : ℝ → ℝ) (z : Double) : ofNullFuncs fm fp z =
    SplitComplex.toNullCoordsFieldAlgEquiv.symm (fm (doubleNullMinus z), fp (doubleNullPlus z)) :=
  rfl
private theorem hasSplitDerivAt_iff (f : Double → Double) (f' z : Double) :
    HasSplitDerivAt f f' z ↔ HasFDerivAt
      (fun p => doubleToPair (f (doubleOfPair p))) (doubleMulCLM f') (doubleToPair z) := Iff.rfl
private theorem lorentzInner_def (x y : Vec3) : lorentzInner x y =
    -x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := rfl
private theorem lorentzCross_def (x y : Vec3) : lorentzCross x y =
    ![-(x 1 * y 2 - x 2 * y 1), x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0] := rfl
private theorem weierstrassIntegrand_0 (f g : Double) :
    weierstrassIntegrand f g 0 = (-(1 / 2 : ℝ)) • (f * (1 + g ^ 2)) := rfl
private theorem weierstrassIntegrand_1 (f g : Double) :
    weierstrassIntegrand f g 1 = (1 / 2 : ℝ) • (j * f * (1 - g ^ 2)) := rfl
private theorem weierstrassIntegrand_2 (f g : Double) : weierstrassIntegrand f g 2 = f * g := rfl

/-! ### 1. Double number algebra -/

@[simp] theorem doubleToPair_doubleOfPair (p : ℝ × ℝ) : doubleToPair (doubleOfPair p) = p := rfl
@[simp] theorem doubleOfPair_doubleToPair (z : Double) : doubleOfPair (doubleToPair z) = z := rfl
@[simp] theorem j_re : j.re = 0 := rfl
@[simp] theorem j_im : j.im = 1 := rfl
@[simp] theorem j_mul_j : j * j = 1 := SplitComplex.omega_mul_omega
@[simp] theorem j_sq : j ^ 2 = 1 := SplitComplex.omega_sq
theorem doubleNorm_def (z : Double) :
    doubleNorm z = z.re ^ 2 - z.im ^ 2 := SplitComplex.norm_eq_re_sq_sub_im_sq z
theorem doubleNorm_eq_null_mul (z : Double) :
    doubleNorm z = doubleNullMinus z * doubleNullPlus z := SplitComplex.norm_eq_sub_mul_add z
theorem doubleNorm_mul (z w : Double) :
    doubleNorm (z * w) = doubleNorm z * doubleNorm w := map_mul QuadraticAlgebra.norm z w
@[simp] theorem doubleNorm_star (z : Double) :
    doubleNorm (star z) = doubleNorm z := by simp [doubleNorm_def]
@[simp] theorem doubleNorm_one :
    doubleNorm 1 = 1 := by simp [doubleNorm_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
@[simp] theorem doubleNorm_j : doubleNorm j = -1 := SplitComplex.norm_omega
@[simp] theorem doubleNorm_doubleExpJ (φ : ℝ) : doubleNorm (doubleExpJ φ) = 1 := by
  rw [doubleNorm_def, doubleExpJ_def]; exact Real.cosh_sq_sub_sinh_sq φ
@[simp] theorem doubleExpJ_zero : doubleExpJ 0 = 1 := by
  ext <;> simp [doubleExpJ_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
theorem doubleExpJ_add (φ ψ : ℝ) : doubleExpJ (φ + ψ) = doubleExpJ φ * doubleExpJ ψ := by
  ext <;> simp [doubleExpJ_def, Real.cosh_add, Real.sinh_add]; ring
theorem doubleExpJ_neg (φ : ℝ) :
    doubleExpJ (-φ) = star (doubleExpJ φ) := by ext <;> simp [doubleExpJ_def]
theorem doubleExpJ_mul_star (φ : ℝ) : doubleExpJ φ * star (doubleExpJ φ) = 1 := by
  rw [← doubleExpJ_neg, ← doubleExpJ_add, add_neg_cancel, doubleExpJ_zero]
theorem doubleExp_null (z : Double) : doubleNullMinus (doubleExp z) = Real.exp (doubleNullMinus z) ∧
    doubleNullPlus (doubleExp z) = Real.exp (doubleNullPlus z) := by
  have h : doubleExp z = ⟨Real.exp z.re * Real.cosh z.im, Real.exp z.re * Real.sinh z.im⟩ := rfl
  exact ⟨by simp [doubleNullMinus_def, h, ← mul_sub, Real.cosh_sub_sinh, ← Real.exp_add]; ring_nf,
    by simp [doubleNullPlus_def, h, ← mul_add, Real.cosh_add_sinh, ← Real.exp_add]⟩
theorem doubleNullMinus_mul (z w : Double) :
    doubleNullMinus (z * w) = doubleNullMinus z * doubleNullMinus w := by
  simp [doubleNullMinus_def, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring
theorem doubleNullPlus_mul (z w : Double) :
    doubleNullPlus (z * w) = doubleNullPlus z * doubleNullPlus w := by
  simp [doubleNullPlus_def, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring
theorem doubleNullMinus_add (z w : Double) :
    doubleNullMinus (z + w) = doubleNullMinus z + doubleNullMinus w := by
  simp [doubleNullMinus_def]; ring
theorem doubleNullPlus_add (z w : Double) :
    doubleNullPlus (z + w) = doubleNullPlus z + doubleNullPlus w := by
  simp [doubleNullPlus_def]; ring
theorem doubleNullMinus_star (z : Double) : doubleNullMinus (star z) = doubleNullPlus z := by
  simp [doubleNullMinus_def, doubleNullPlus_def]
theorem doubleNullPlus_star (z : Double) : doubleNullPlus (star z) = doubleNullMinus z := by
  simp only [doubleNullMinus_def, doubleNullPlus_def, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star]; ring
theorem double_ext_null {z w : Double} (hm : doubleNullMinus z = doubleNullMinus w)
    (hp : doubleNullPlus z = doubleNullPlus w) : z = w := by
  simp only [doubleNullMinus_def, doubleNullPlus_def] at hm hp; ext <;> linarith
theorem isUnit_iff_doubleNorm_ne_zero (z : Double) : IsUnit z ↔ doubleNorm z ≠ 0 := by
  rw [SplitComplex.isUnit_iff_re_sq_sub_im_sq_isUnit, isUnit_iff_ne_zero, doubleNorm_def]
theorem isUnit_iff_null_ne_zero (z : Double) :
    IsUnit z ↔ doubleNullMinus z ≠ 0 ∧ doubleNullPlus z ≠ 0 := by
  rw [isUnit_iff_doubleNorm_ne_zero, doubleNorm_eq_null_mul, mul_ne_zero_iff]
theorem mul_doubleInv_of_isUnit {z : Double} (hz : IsUnit z) : z * doubleInv z = 1 := by
  have hn : z.re ^ 2 - z.im ^ 2 ≠ 0 :=
    (isUnit_iff_doubleNorm_ne_zero z).mp hz |> fun h => by rwa [doubleNorm_def] at h
  have hi : doubleInv z = ⟨z.re / doubleNorm z, -z.im / doubleNorm z⟩ := rfl
  ext <;> simp only [hi, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, doubleNorm_def] <;> (field_simp; ring)
theorem doubleInv_mul_of_isUnit {z : Double} (hz : IsUnit z) :
    doubleInv z * z = 1 := by rw [mul_comm, mul_doubleInv_of_isUnit hz]
theorem doubleInv_isUnit {z : Double} (hz : IsUnit z) :
    IsUnit (doubleInv z) := isUnit_iff_exists_inv.mpr ⟨z, doubleInv_mul_of_isUnit hz⟩
theorem doubleNorm_doubleInv {z : Double} (hz : IsUnit z) :
    doubleNorm (doubleInv z) = (doubleNorm z)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← doubleNorm_mul, mul_doubleInv_of_isUnit hz, doubleNorm_one])
theorem doubleInv_eq_of_mul_eq_one {z w : Double} (h : z * w = 1) : w = doubleInv z := by
  rw [← one_mul w, ← doubleInv_mul_of_isUnit (isUnit_iff_exists_inv.mpr ⟨w, h⟩), mul_assoc, h,
    mul_one]
private theorem double_polar_pos_first_quadrant {q : Double}
    (hm : 0 < doubleNullMinus q) (hp : 0 < doubleNullPlus q) :
    ∃ (r φ : ℝ), 0 < r ∧ q = r • doubleExpJ φ := by
  set a := doubleNullMinus q; set b := doubleNullPlus q; set r := Real.sqrt (a * b)
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos hm hp)
  refine ⟨r, Real.log (b / r), hr, double_ext_null ?_ ?_⟩
  · simp only [doubleNullMinus_def, doubleExpJ_def, QuadraticAlgebra.re_smul,
      QuadraticAlgebra.im_smul, smul_eq_mul, ← mul_sub, Real.cosh_sub_sinh, Real.exp_neg,
      Real.exp_log (div_pos hp hr), inv_div]
    have hsq : r ^ 2 = a * b := Real.sq_sqrt (mul_pos hm hp).le
    have hb : b ≠ 0 := hp.ne'; change a = r * (r / b); field_simp; linarith
  · simp only [doubleNullPlus_def, doubleExpJ_def, QuadraticAlgebra.re_smul,
      QuadraticAlgebra.im_smul, smul_eq_mul, ← mul_add, Real.cosh_add_sinh,
      Real.exp_log (div_pos hp hr)]
    change b = r * (b / r); exact (mul_div_cancel₀ b hr.ne').symm
theorem double_unit_polar_pos {q : Double} (hq : 0 < doubleNorm q) :
    ∃ (r φ : ℝ) (σ : Double), 0 < r ∧ (σ = 1 ∨ σ = -1) ∧ q = r • (σ * doubleExpJ φ) := by
  rw [doubleNorm_eq_null_mul] at hq
  rcases mul_pos_iff.mp hq with ⟨hm, hp⟩ | ⟨hm, hp⟩
  · obtain ⟨r, φ, hr, heq⟩ := double_polar_pos_first_quadrant hm hp
    exact ⟨r, φ, 1, hr, Or.inl rfl, by simpa using heq⟩
  · have hm' : 0 < doubleNullMinus (-q) := by simp [doubleNullMinus_def] at hm ⊢; linarith
    have hp' : 0 < doubleNullPlus (-q) := by simp [doubleNullPlus_def] at hp ⊢; linarith
    obtain ⟨r, φ, hr, heq⟩ := double_polar_pos_first_quadrant hm' hp'
    exact ⟨r, φ, -1, hr, Or.inr rfl, by simpa [neg_mul, smul_neg] using congrArg Neg.neg heq⟩
theorem double_unit_polar_neg {q : Double} (hq : doubleNorm q < 0) :
    ∃ (r φ : ℝ) (σ : Double), 0 < r ∧ (σ = j ∨ σ = -j) ∧ q = r • (σ * doubleExpJ φ) := by
  have hpos : 0 < doubleNorm (j * q) := by rw [doubleNorm_mul, doubleNorm_j]; linarith
  obtain ⟨r, φ, τ, hr, hτ, heq⟩ := double_unit_polar_pos hpos
  refine ⟨r, φ, j * τ, hr, by rcases hτ with rfl | rfl <;> simp, ?_⟩
  calc q = (j * j) * q := by rw [j_mul_j, one_mul]
    _ = r • ((j * τ) * doubleExpJ φ) := by rw [mul_assoc, heq, mul_smul_comm, mul_assoc]

/-! ### 2. Split-complex calculus (`HasSplitDerivAt`) -/

@[simp] theorem doubleMulCLM_apply (c : Double) (p : ℝ × ℝ) :
    doubleMulCLM c p = (c.re * p.1 + c.im * p.2, c.im * p.1 + c.re * p.2) := rfl
theorem doubleMulCLM_comp (c d : Double) :
    (doubleMulCLM c).comp (doubleMulCLM d) = doubleMulCLM (c * d) := by
  ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
@[simp] theorem doubleMulCLM_one : doubleMulCLM 1 = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
@[simp] theorem doubleMulCLM_zero : doubleMulCLM 0 = 0 := by ext <;> simp
theorem doubleMulCLM_add (c d : Double) :
    doubleMulCLM (c + d) = doubleMulCLM c + doubleMulCLM d := by ext <;> simp
theorem doubleMulCLM_smul (a : ℝ) (c : Double) :
    doubleMulCLM (a • c) = a • doubleMulCLM c := by ext <;> simp
theorem hasSplitDerivAt_const (c z : Double) : HasSplitDerivAt (fun _ => c) 0 z := by
  rw [hasSplitDerivAt_iff, doubleMulCLM_zero]; exact hasFDerivAt_const _ _
theorem hasSplitDerivAt_id (z : Double) : HasSplitDerivAt id 1 z := by
  rw [hasSplitDerivAt_iff, doubleMulCLM_one]; exact hasFDerivAt_id _
section SplitDerivRules
variable {f g : Double → Double} {f' g' z : Double}
theorem HasSplitDerivAt.add (hf : HasSplitDerivAt f f' z) (hg : HasSplitDerivAt g g' z) :
    HasSplitDerivAt (fun w => f w + g w) (f' + g') z := by
  rw [hasSplitDerivAt_iff, doubleMulCLM_add]; exact HasFDerivAt.add hf hg
theorem HasSplitDerivAt.neg (hf : HasSplitDerivAt f f' z) : HasSplitDerivAt (fun w => -f w)
    (-f') z := by
  have hclm : doubleMulCLM (-f') = -(doubleMulCLM f') := by ext <;> simp
  rw [hasSplitDerivAt_iff, hclm]; exact HasFDerivAt.neg hf
theorem HasSplitDerivAt.sub (hf : HasSplitDerivAt f f' z) (hg : HasSplitDerivAt g g' z) :
    HasSplitDerivAt (fun w => f w - g w) (f' - g') z := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
theorem HasSplitDerivAt.smul (a : ℝ) (hf : HasSplitDerivAt f f' z) :
    HasSplitDerivAt (fun w => a • f w) (a • f') z := by
  rw [hasSplitDerivAt_iff, doubleMulCLM_smul]; exact HasFDerivAt.const_smul hf a
theorem HasSplitDerivAt.mul (hf : HasSplitDerivAt f f' z) (hg : HasSplitDerivAt g g' z) :
    HasSplitDerivAt (fun w => f w * g w) (f' * g z + f z * g') z := by
  let p1 := ContinuousLinearMap.fst ℝ ℝ ℝ; let p2 := ContinuousLinearMap.snd ℝ ℝ ℝ
  let f1 := p1.hasFDerivAt.comp (doubleToPair z) hf
  let f2 := p2.hasFDerivAt.comp (doubleToPair z) hf
  let g1 := p1.hasFDerivAt.comp (doubleToPair z) hg
  let g2 := p2.hasFDerivAt.comp (doubleToPair z) hg
  have hfun : (fun p => doubleToPair (f (doubleOfPair p) * g (doubleOfPair p))) = fun p =>
      ((f (doubleOfPair p)).re * (g (doubleOfPair p)).re +
        (f (doubleOfPair p)).im * (g (doubleOfPair p)).im,
       (f (doubleOfPair p)).re * (g (doubleOfPair p)).im +
         (f (doubleOfPair p)).im * (g (doubleOfPair p)).re) := by
    funext p; rw [doubleToPair_def, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    simp only [one_mul, zero_mul, add_zero]
  have hclm : (((f z).re • (p1 ∘L doubleMulCLM g') + (g z).re • (p1 ∘L doubleMulCLM f') +
        ((f z).im • (p2 ∘L doubleMulCLM g') + (g z).im • (p2 ∘L doubleMulCLM f'))).prod
      ((f z).re • (p2 ∘L doubleMulCLM g') + (g z).im • (p1 ∘L doubleMulCLM f') +
        ((f z).im • (p1 ∘L doubleMulCLM g') + (g z).re • (p2 ∘L doubleMulCLM f')))) =
      doubleMulCLM (f' * g z + f z * g') := by
    ext <;> simp [p1, p2, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
  rw [hasSplitDerivAt_iff, hfun, ← hclm]
  exact ((f1.mul g1).add (f2.mul g2)).prodMk ((f1.mul g2).add (f2.mul g1))
theorem HasSplitDerivAt.const_mul (c : Double) (hf : HasSplitDerivAt f f' z) :
    HasSplitDerivAt (fun w => c * f w) (c * f') z := by
  simpa using (hasSplitDerivAt_const c z).mul hf
theorem HasSplitDerivAt.pow (hf : HasSplitDerivAt f f' z) (n : ℕ) :
    HasSplitDerivAt (fun w => f w ^ n) (((n : ℝ) • f z ^ (n - 1)) * f') z := by
  induction n with
  | zero => simpa [pow_zero] using hasSplitDerivAt_const 1 z
  | succ k ih =>
    rw [show (fun w => f w ^ (k + 1)) = (fun w => f w ^ k * f w) by funext w; rw [pow_succ]]
    cases k with
    | zero => simpa using ih.mul hf
    | succ m =>
      have hder : ((m + 1 : ℕ) : ℝ) • f z ^ m * f' * f z + f z ^ (m + 1) * f' =
          ((m + 1 + 1 : ℕ) : ℝ) • f z ^ (m + 1) * f' := by
        simp only [Algebra.smul_def, Nat.cast_add, Nat.cast_one, map_add, map_one, pow_succ]; ring
      simpa only [Nat.succ_sub_one, hder] using ih.mul hf
theorem HasSplitDerivAt.comp (hg : HasSplitDerivAt g g' (f z)) (hf : HasSplitDerivAt f f' z) :
    HasSplitDerivAt (fun w => g (f w)) (g' * f') z := by
  rw [hasSplitDerivAt_iff] at hg hf ⊢; rw [← doubleMulCLM_comp]; exact hg.comp (doubleToPair z) hf
theorem HasSplitDerivAt.congr_of_eventuallyEq (hf : HasSplitDerivAt f f' z)
    (hfg : (fun p => f (doubleOfPair p)) =ᶠ[nhds (doubleToPair z)] (fun p => g (doubleOfPair p))) :
    HasSplitDerivAt g f' z := HasFDerivAt.congr_of_eventuallyEq hf (hfg.symm.fun_comp doubleToPair)
theorem HasSplitDerivAt.unique {f₁' f₂' : Double}
    (h1 : HasSplitDerivAt f f₁' z) (h2 : HasSplitDerivAt f f₂' z) : f₁' = f₂' := by
  have h10 := congrArg (fun L => L (1, 0)) (HasFDerivAt.unique h1 h2)
  simp only [doubleMulCLM_apply, mul_one, mul_zero, add_zero, Prod.mk.injEq] at h10
  exact QuadraticAlgebra.ext h10.1 h10.2
end SplitDerivRules
theorem hasSplitDerivAt_ofNullFuncs {fm fp : ℝ → ℝ} {fm' fp' : ℝ} {z : Double}
    (hm : HasDerivAt fm fm' (doubleNullMinus z)) (hp : HasDerivAt fp fp' (doubleNullPlus z)) :
    HasSplitDerivAt (ofNullFuncs fm fp)
      (SplitComplex.toNullCoordsFieldAlgEquiv.symm (fm', fp')) z := by
  let p1 := ContinuousLinearMap.fst ℝ ℝ ℝ; let p2 := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfm := hm.hasFDerivAt.comp (doubleToPair z) (p1.hasFDerivAt.sub p2.hasFDerivAt)
  have hfp := hp.hasFDerivAt.comp (doubleToPair z) (p1.hasFDerivAt.add p2.hasFDerivAt)
  have hfun : (fun p : ℝ × ℝ => doubleToPair (ofNullFuncs fm fp (doubleOfPair p))) = fun p =>
      ((1 / 2 : ℝ) • (fp (p.1 + p.2) + fm (p.1 - p.2)),
       (1 / 2 : ℝ) • (fp (p.1 + p.2) - fm (p.1 - p.2))) := by
    funext p
    simp [doubleToPair_def, ofNullFuncs_def, SplitComplex.toNullCoordsFieldAlgEquiv_symm_apply,
      doubleOfPair_def, doubleNullMinus_def, doubleNullPlus_def, div_eq_inv_mul]
  have hclm : ((1 / 2 : ℝ) • (ContinuousLinearMap.toSpanSingleton ℝ fp' ∘L (p1 + p2) +
        ContinuousLinearMap.toSpanSingleton ℝ fm' ∘L (p1 - p2))).prod
      ((1 / 2 : ℝ) • (ContinuousLinearMap.toSpanSingleton ℝ fp' ∘L (p1 + p2) -
        ContinuousLinearMap.toSpanSingleton ℝ fm' ∘L (p1 - p2))) =
      doubleMulCLM (SplitComplex.toNullCoordsFieldAlgEquiv.symm (fm', fp')) := by
    ext <;> simp [p1, p2, SplitComplex.toNullCoordsFieldAlgEquiv_symm_apply] <;> ring
  rw [hasSplitDerivAt_iff, hfun, ← hclm]
  exact ((hfp.add hfm).const_smul (1 / 2 : ℝ)).prodMk ((hfp.sub hfm).const_smul (1 / 2 : ℝ))
theorem hasSplitDerivAt_doubleExp (z : Double) : HasSplitDerivAt doubleExp (doubleExp z) z := by
  have hof : ∀ w : Double, doubleExp w = ofNullFuncs Real.exp Real.exp w := fun w => by
    have ⟨hm, hp⟩ := doubleExp_null w
    apply double_ext_null <;> [rw [hm]; rw [hp]] <;>
      (simp [ofNullFuncs_def, SplitComplex.toNullCoordsFieldAlgEquiv_symm_apply,
        doubleNullMinus_def, doubleNullPlus_def]; ring)
  rw [funext hof]; exact hasSplitDerivAt_ofNullFuncs (Real.hasDerivAt_exp _) (Real.hasDerivAt_exp _)
private theorem hasSplitDerivAt_doubleInv {z : Double} (hz : IsUnit z) :
    HasSplitDerivAt doubleInv (-(doubleInv z ^ 2)) z := by
  have ⟨hm, hp⟩ := (isUnit_iff_null_ne_zero z).mp hz
  have hne : z.re ^ 2 - z.im ^ 2 ≠ 0 :=
    (isUnit_iff_doubleNorm_ne_zero z).mp hz |> fun h => by rwa [doubleNorm_def] at h
  have heq_of : ∀ w : Double, IsUnit w → doubleInv w = ofNullFuncs Inv.inv Inv.inv w :=
    fun w hw => by
      have ⟨wm, wp⟩ := (isUnit_iff_null_ne_zero w).mp hw
      have wn : w.re ^ 2 - w.im ^ 2 ≠ 0 := by
        rw [← doubleNorm_def]; exact (isUnit_iff_doubleNorm_ne_zero w).mp hw
      have hi : doubleInv w = ⟨w.re / doubleNorm w, -w.im / doubleNorm w⟩ := rfl
      apply double_ext_null <;> simp only [hi, ofNullFuncs_def,
        SplitComplex.toNullCoordsFieldAlgEquiv_symm_apply, doubleNullMinus_def, doubleNullPlus_def,
        doubleNorm_def] at wm wp ⊢ <;> (field_simp; ring)
  have hev : (fun p => ofNullFuncs Inv.inv Inv.inv (doubleOfPair p)) =ᶠ[nhds (doubleToPair z)]
      (fun p => doubleInv (doubleOfPair p)) := by
    filter_upwards [((continuous_fst.pow 2).sub
      (continuous_snd.pow 2)).continuousAt.eventually_ne hne] with p hp'
    exact (heq_of _ ((isUnit_iff_doubleNorm_ne_zero _).mpr
      (by rw [doubleNorm_def]; exact hp'))).symm
  have hinv_m : doubleNullMinus (doubleInv z) = (doubleNullMinus z)⁻¹ := eq_inv_of_mul_eq_one_left
    (by rw [← doubleNullMinus_mul, doubleInv_mul_of_isUnit hz]
        simp [doubleNullMinus_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one])
  have hinv_p : doubleNullPlus (doubleInv z) = (doubleNullPlus z)⁻¹ := eq_inv_of_mul_eq_one_left
    (by rw [← doubleNullPlus_mul, doubleInv_mul_of_isUnit hz]
        simp [doubleNullPlus_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one])
  have hder : SplitComplex.toNullCoordsFieldAlgEquiv.symm
      (-((doubleNullMinus z ^ 2)⁻¹), -((doubleNullPlus z ^ 2)⁻¹)) = -(doubleInv z ^ 2) := by
    apply double_ext_null <;>
      [rw [show doubleNullMinus (-(doubleInv z ^ 2)) = -doubleNullMinus (doubleInv z * doubleInv z)
        by simp [doubleNullMinus_def, sq]; ring, doubleNullMinus_mul, hinv_m,
        SplitComplex.toNullCoordsFieldAlgEquiv_symm_apply];
       rw [show doubleNullPlus (-(doubleInv z ^ 2)) = -doubleNullPlus (doubleInv z * doubleInv z)
        by simp [doubleNullPlus_def, sq]; ring, doubleNullPlus_mul, hinv_p,
        SplitComplex.toNullCoordsFieldAlgEquiv_symm_apply]] <;>
      (simp [doubleNullMinus_def, doubleNullPlus_def]; field_simp; ring)
  rw [← hder]
  exact (hasSplitDerivAt_ofNullFuncs (hasDerivAt_inv hm)
    (hasDerivAt_inv hp)).congr_of_eventuallyEq hev
theorem HasSplitDerivAt.inv {f : Double → Double} {f' z : Double}
    (hf : HasSplitDerivAt f f' z) (hz : IsUnit (f z)) :
    HasSplitDerivAt (fun w => doubleInv (f w)) (-(f' * doubleInv (f z) ^ 2)) z := by
  convert (hasSplitDerivAt_doubleInv hz).comp hf using 1; ring
theorem HasSplitDerivAt.div {f g : Double → Double} {f' g' z : Double}
    (hf : HasSplitDerivAt f f' z) (hg : HasSplitDerivAt g g' z) (hz : IsUnit (g z)) :
    HasSplitDerivAt (fun w => f w * doubleInv (g w))
      ((f' * g z - f z * g') * doubleInv (g z) ^ 2) z := by
  convert hf.mul (hg.inv hz) using 1
  rw [sub_mul, show f' * g z * doubleInv (g z) ^ 2 =
    f' * (g z * doubleInv (g z)) * doubleInv (g z) by ring, mul_doubleInv_of_isUnit hz,
    mul_one]; ring
theorem HasSplitDerivAt.const_of_convex {f : Double → Double} {S : Set (ℝ × ℝ)}
    (hS : Convex ℝ S) (hf : ∀ p ∈ S, HasSplitDerivAt f 0 (doubleOfPair p)) :
    ∀ p ∈ S, ∀ q ∈ S, f (doubleOfPair p) = f (doubleOfPair q) := by
  intro p hp q hq
  set F : ℝ × ℝ → ℝ × ℝ := fun x => doubleToPair (f (doubleOfPair x))
  set γ : ℝ → ℝ × ℝ := fun t => (1 - t) • p + t • q
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (q - p) t := fun t => by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const p
    have h3 := (by simpa using h1 : HasDerivAt (fun s : ℝ => (1 - s) • p) ((-1 : ℝ) • p) t).add
      ((hasDerivAt_id t).smul_const q)
    rwa [show (-1 : ℝ) • p + (1 : ℝ) • q = q - p by simp [sub_eq_add_neg, add_comm]] at h3
  have hcomp : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt (F ∘ γ) 0 t := fun t ht => by
    have hFt : HasFDerivAt F (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (γ t) := by
      simpa [hasSplitDerivAt_iff, doubleMulCLM_zero] using
        hf (γ t) (hS hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
    simpa using (hFt.comp_hasDerivAt t (hγ_d t)).hasFDerivAt
  have heq : (F ∘ γ) 0 = (F ∘ γ) 1 := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (fun t ht => (hcomp t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hcomp t ht).hasFDerivWithinAt.fderivWithin
      ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)).uniqueDiffWithinAt ht)) (by simp) (by simp)
  simpa [F, γ] using congrArg doubleOfPair heq

/-! ### 3. Lorentz geometry helpers -/

theorem lorentzInner_symm (x y : Vec3) : lorentzInner x y = lorentzInner y x := by
  simp only [lorentzInner_def]; ring
theorem lorentzInner_add_left (x y z : Vec3) :
    lorentzInner (x + y) z = lorentzInner x z + lorentzInner y z := by
  simp [lorentzInner_def]; ring
theorem lorentzInner_smul_left (a : ℝ) (x y : Vec3) :
    lorentzInner (a • x) y = a * lorentzInner x y := by simp [lorentzInner_def]; ring
theorem lorentzInner_neg_left (x y : Vec3) :
    lorentzInner (-x) y = -lorentzInner x y := by simp [lorentzInner_def]; ring
theorem lorentzInner_cross_cross (u v : Vec3) : lorentzInner (lorentzCross u v)
    (lorentzCross u v) = -(lorentzInner u u * lorentzInner v v - lorentzInner u v ^ 2) := by
  simp only [lorentzInner_def, lorentzCross_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
theorem isO12_one : IsO12 1 := by
  change (1 : Matrix (Fin 3) (Fin 3) ℝ).transpose * lorentzJ * 1 = _; simp
theorem isO12_mul {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsO12 A) (hB : IsO12 B) :
    IsO12 (A * B) := by
  change (A * B).transpose * lorentzJ * (A * B) = lorentzJ
  calc (A * B).transpose * lorentzJ * (A * B) = B.transpose * (A.transpose * lorentzJ * A) * B := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = lorentzJ := by rw [hA, hB]
theorem isSO12_one : IsSO12 1 := ⟨isO12_one, Matrix.det_one⟩
theorem isSO12_mul {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsSO12 A) (hB : IsSO12 B) :
    IsSO12 (A * B) := ⟨isO12_mul hA.1 hB.1, by rw [Matrix.det_mul, hA.2, hB.2, mul_one]⟩
theorem isO12_lorentzInner {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsO12 A) (x y : Vec3) :
    lorentzInner (A.mulVec x) (A.mulVec y) = lorentzInner x y := by
  have heq : ∀ u v : Vec3, lorentzInner u v = dotProduct u (lorentzJ.mulVec v) := fun u v => by
    change _ = dotProduct u ((Matrix.diagonal ![-1, 1, 1]).mulVec v)
    simp [lorentzInner_def, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  rw [heq, heq, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hA]

/-! ### 4. Weierstrass curve derivatives, fundamental forms, curvatures, and Enneper curve -/

section CurveDerivs
variable {Ψ Ψ' : Double → (Fin 3 → Double)} {Ψ'_val Ψ'' : Fin 3 → Double} {z : Double}
private theorem hasFDerivAt_curveParts (hΨ : HasSplitCurveDerivAt Ψ Ψ'_val z) :
    HasFDerivAt (curveRePart Ψ) (ContinuousLinearMap.pi fun i =>
      (Ψ'_val i).re • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (Ψ'_val i).im • ContinuousLinearMap.snd ℝ ℝ ℝ) (doubleToPair z) ∧
    HasFDerivAt (curveImPart Ψ) (ContinuousLinearMap.pi fun i =>
      (Ψ'_val i).im • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (Ψ'_val i).re • ContinuousLinearMap.snd ℝ ℝ ℝ) (doubleToPair z) := by
  refine ⟨hasFDerivAt_pi.mpr fun i => ?_, hasFDerivAt_pi.mpr fun i => ?_⟩
  · have hclm : (Ψ'_val i).re • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Ψ'_val i).im • ContinuousLinearMap.snd ℝ ℝ ℝ =
        ContinuousLinearMap.fst ℝ ℝ ℝ ∘L doubleMulCLM (Ψ'_val i) := by ext <;> simp
    rw [hclm]; exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp (doubleToPair z) (hΨ i)
  · have hclm : (Ψ'_val i).im • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Ψ'_val i).re • ContinuousLinearMap.snd ℝ ℝ ℝ =
        ContinuousLinearMap.snd ℝ ℝ ℝ ∘L doubleMulCLM (Ψ'_val i) := by ext <;> simp
    rw [hclm]; exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (doubleToPair z) (hΨ i)
theorem surfDu_curveRePart (hΨ : HasSplitCurveDerivAt Ψ Ψ'_val z) : surfDu (curveRePart Ψ)
    (doubleToPair z) = fun i => (Ψ'_val i).re := by
  change fderiv ℝ _ _ (1, 0) = _; rw [(hasFDerivAt_curveParts hΨ).1.fderiv]; ext i; simp
theorem surfDv_curveRePart (hΨ : HasSplitCurveDerivAt Ψ Ψ'_val z) : surfDv (curveRePart Ψ)
    (doubleToPair z) = fun i => (Ψ'_val i).im := by
  change fderiv ℝ _ _ (0, 1) = _; rw [(hasFDerivAt_curveParts hΨ).1.fderiv]; ext i; simp
theorem surfDu_curveImPart (hΨ : HasSplitCurveDerivAt Ψ Ψ'_val z) : surfDu (curveImPart Ψ)
    (doubleToPair z) = fun i => (Ψ'_val i).im := by
  change fderiv ℝ _ _ (1, 0) = _; rw [(hasFDerivAt_curveParts hΨ).2.fderiv]; ext i; simp
theorem surfDv_curveImPart (hΨ : HasSplitCurveDerivAt Ψ Ψ'_val z) : surfDv (curveImPart Ψ)
    (doubleToPair z) = fun i => (Ψ'_val i).re := by
  change fderiv ℝ _ _ (0, 1) = _; rw [(hasFDerivAt_curveParts hΨ).2.fderiv]; ext i; simp
private theorem curveSecondDeriv_step {F G : ℝ × ℝ → Fin 3 → ℝ}
    {L : ContinuousLinearMap (RingHom.id ℝ) (ℝ × ℝ) (Fin 3 → ℝ)} (v : ℝ × ℝ)
    (hev : F =ᶠ[nhds (doubleToPair z)] G) (hG : HasFDerivAt G L (doubleToPair z)) :
    fderiv ℝ F (doubleToPair z) v = L v := by rw [hev.fderiv_eq, hG.fderiv]
section CurveSecondDerivs
variable (hΨ : ∀ᶠ p in nhds (doubleToPair z),
    HasSplitCurveDerivAt Ψ (Ψ' (doubleOfPair p)) (doubleOfPair p))
  (hΨ' : HasSplitCurveDerivAt Ψ' Ψ'' z)
include hΨ hΨ'
private theorem curveParts_second :
    surfDuu (curveRePart Ψ) (doubleToPair z) = (fun i => (Ψ'' i).re) ∧
    surfDuv (curveRePart Ψ) (doubleToPair z) = (fun i => (Ψ'' i).im) ∧
    surfDvv (curveRePart Ψ) (doubleToPair z) = (fun i => (Ψ'' i).re) ∧
    surfDuu (curveImPart Ψ) (doubleToPair z) = (fun i => (Ψ'' i).im) ∧
    surfDuv (curveImPart Ψ) (doubleToPair z) = (fun i => (Ψ'' i).re) ∧
    surfDvv (curveImPart Ψ) (doubleToPair z) = (fun i => (Ψ'' i).im) := by
  have hr1 := (hasFDerivAt_curveParts hΨ').1; have hr2 := (hasFDerivAt_curveParts hΨ').2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> change fderiv ℝ _ _ _ = _
  · simpa using curveSecondDeriv_step (1, 0) (hΨ.mono fun _ => surfDu_curveRePart) hr1
  · simpa using curveSecondDeriv_step (0, 1) (hΨ.mono fun _ => surfDu_curveRePart) hr1
  · simpa using curveSecondDeriv_step (0, 1) (hΨ.mono fun _ => surfDv_curveRePart) hr2
  · simpa using curveSecondDeriv_step (1, 0) (hΨ.mono fun _ => surfDu_curveImPart) hr2
  · simpa using curveSecondDeriv_step (0, 1) (hΨ.mono fun _ => surfDu_curveImPart) hr2
  · simpa using curveSecondDeriv_step (0, 1) (hΨ.mono fun _ => surfDv_curveImPart) hr1
theorem surfDuu_curveRePart : surfDuu (curveRePart Ψ) (doubleToPair z) = fun i => (Ψ'' i).re :=
  (curveParts_second hΨ hΨ').1
theorem surfDuv_curveRePart : surfDuv (curveRePart Ψ) (doubleToPair z) = fun i => (Ψ'' i).im :=
  (curveParts_second hΨ hΨ').2.1
theorem surfDvv_curveRePart : surfDvv (curveRePart Ψ) (doubleToPair z) = fun i => (Ψ'' i).re :=
  (curveParts_second hΨ hΨ').2.2.1
theorem surfDuu_curveImPart : surfDuu (curveImPart Ψ) (doubleToPair z) = fun i => (Ψ'' i).im :=
  (curveParts_second hΨ hΨ').2.2.2.1
theorem surfDuv_curveImPart : surfDuv (curveImPart Ψ) (doubleToPair z) = fun i => (Ψ'' i).re :=
  (curveParts_second hΨ hΨ').2.2.2.2.1
theorem surfDvv_curveImPart : surfDvv (curveImPart Ψ) (doubleToPair z) = fun i => (Ψ'' i).im :=
  (curveParts_second hΨ hΨ').2.2.2.2.2
end CurveSecondDerivs
end CurveDerivs

/-! #### Algebraic identities and fundamental forms of Weierstrass curves -/

private def weierstrassNormalDir (g : Double) : Vec3 := ![2 * g.re, 2 * g.im, -(1 + doubleNorm g)]
private noncomputable def weierstrassDerivVec (f f' g g' : Double) : Fin 3 → Double :=
  ![(-(1 / 2 : ℝ)) • (f' * (1 + g ^ 2) + f * ((2 : ℝ) • g * g')),
    (1 / 2 : ℝ) • (j * (f' * (1 - g ^ 2) - f * ((2 : ℝ) • g * g'))), f' * g + f * g']
private theorem weierstrass_inners_cross (f g : Double) :
    (lorentzInner (fun i => (weierstrassIntegrand f g i).re)
        (fun i => (weierstrassIntegrand f g i).re) =
      -(1 / 4 : ℝ) * doubleNorm f * (1 - doubleNorm g) ^ 2 ∧
    lorentzInner (fun i => (weierstrassIntegrand f g i).im)
        (fun i => (weierstrassIntegrand f g i).im) =
      (1 / 4 : ℝ) * doubleNorm f * (1 - doubleNorm g) ^ 2 ∧
    lorentzInner (fun i => (weierstrassIntegrand f g i).re)
        (fun i => (weierstrassIntegrand f g i).im) = 0) ∧
    lorentzCross (fun i => (weierstrassIntegrand f g i).re)
      (fun i => (weierstrassIntegrand f g i).im) =
      ((1 / 4 : ℝ) * doubleNorm f * (1 - doubleNorm g)) • weierstrassNormalDir g := by
  have hs := funext fun i => (by fin_cases i <;> rfl : (weierstrassIntegrand f g i) =
    ![(-(1 / 2 : ℝ)) • (f * (1 + g ^ 2)), (1 / 2 : ℝ) • (j * f * (1 - g ^ 2)), f * g] i)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> [skip; skip; skip; (ext i; fin_cases i)] <;>
    (try rw [lorentzInner_def]) <;>
    (simp only [hs, lorentzCross_def, weierstrassNormalDir, Pi.smul_apply, doubleNorm_def, j_def,
      sq, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]; ring)
private theorem hasSplitCurveDerivAt_weierstrassIntegrand {f g : Double → Double}
    {f' g' z : Double} (hf : HasSplitDerivAt f f' z) (hg : HasSplitDerivAt g g' z) :
    HasSplitCurveDerivAt (fun w => weierstrassIntegrand (f w) (g w))
      (weierstrassDerivVec (f z) f' (g z) g') z := by
  intro i; have hg2 : HasSplitDerivAt (fun w => g w ^ 2) (((2 : ℝ) • g z) * g') z := by
    simpa using hg.pow 2
  fin_cases i
  · simp only [Fin.zero_eta, weierstrassIntegrand_0, weierstrassDerivVec, Matrix.cons_val_zero]
    simpa [zero_add] using (hf.mul ((hasSplitDerivAt_const 1 z).add hg2)).smul (-(1 / 2 : ℝ))
  · simp only [Fin.mk_one, weierstrassIntegrand_1, weierstrassDerivVec, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    have h2 := ((hf.mul ((hasSplitDerivAt_const 1 z).sub hg2)).const_mul j).smul (1 / 2 : ℝ)
    rwa [show (fun w => (1 / 2 : ℝ) • (j * (f w * (1 - g w ^ 2)))) =
        fun w => (1 / 2 : ℝ) • (j * f w * (1 - g w ^ 2)) by funext w; rw [mul_assoc],
      show (1 / 2 : ℝ) • (j * (f' * (1 - g z ^ 2) + f z * (0 - (2 : ℝ) • g z * g'))) =
        (1 / 2 : ℝ) • (j * (f' * (1 - g z ^ 2) - f z * ((2 : ℝ) • g z * g'))) by ring] at h2
  · simp only [Fin.reduceFinMk, weierstrassIntegrand_2, weierstrassDerivVec, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]; exact hf.mul hg
private theorem lorentzInner_normalDir_deriv (f f' g g' : Double) :
    lorentzInner (weierstrassNormalDir g) (fun i => (weierstrassDerivVec f f' g g' i).re) =
      -(1 - doubleNorm g) * (f * g').re ∧
    lorentzInner (weierstrassNormalDir g) (fun i => (weierstrassDerivVec f f' g g' i).im) =
      -(1 - doubleNorm g) * (f * g').im := by
  constructor <;>
    (simp only [lorentzInner_def, weierstrassNormalDir, weierstrassDerivVec, doubleNorm_def, j_def,
      sq, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_omega,
      QuadraticAlgebra.im_omega]; ring)
private theorem unitNormal_weierstrass_parts {Ψ : Double → (Fin 3 → Double)} {f g z : Double}
    (hΨ : HasSplitCurveDerivAt Ψ (weierstrassIntegrand f g) z)
    (hf : IsUnit f) (hg : doubleNorm g ≠ 1) :
    unitNormal (curveRePart Ψ) (doubleToPair z) =
      (doubleNorm f / (|doubleNorm f| * (1 - doubleNorm g))) • weierstrassNormalDir g ∧
    unitNormal (curveImPart Ψ) (doubleToPair z) =
      -(doubleNorm f / (|doubleNorm f| * (1 - doubleNorm g))) • weierstrassNormalDir g := by
  have hfn := (isUnit_iff_doubleNorm_ne_zero f).mp hf; have hgn := sub_ne_zero.mpr hg.symm
  obtain ⟨⟨hre, him, hmix⟩, hcross⟩ := weierstrass_inners_cross f g
  have hU_re : unitNormal (curveRePart Ψ) (doubleToPair z) =
      (doubleNorm f / (|doubleNorm f| * (1 - doubleNorm g))) • weierstrassNormalDir g := by
    change (Real.sqrt (lorentzInner (lorentzCross (surfDu _ _) (surfDv _ _))
      (lorentzCross (surfDu _ _) (surfDv _ _))))⁻¹ • lorentzCross (surfDu _ _) (surfDv _ _) = _
    rw [surfDu_curveRePart hΨ, surfDv_curveRePart hΨ, lorentzInner_cross_cross, hre, him, hmix,
      hcross]
    have hrad : -((-(1 / 4 : ℝ) * doubleNorm f * (1 - doubleNorm g) ^ 2) *
        (1 / 4 * doubleNorm f * (1 - doubleNorm g) ^ 2) - 0 ^ 2) =
        ((1 / 4 : ℝ) * |doubleNorm f| * (1 - doubleNorm g) ^ 2) ^ 2 := by
      have hsq : |doubleNorm f| ^ 2 = (doubleNorm f) ^ 2 := sq_abs _; ring_nf; rw [hsq]; ring
    rw [hrad, Real.sqrt_sq (by positivity), smul_smul]; congr 1
    have habs : |doubleNorm f| ≠ 0 := abs_ne_zero.mpr hfn; field_simp
  refine ⟨hU_re, ?_⟩
  have hcross_anti : ∀ u v : Vec3, lorentzCross v u = -lorentzCross u v := fun u v => by
    ext i; fin_cases i <;> simp [lorentzCross_def] <;> ring
  change (Real.sqrt (lorentzInner (lorentzCross (surfDu _ _) (surfDv _ _))
    (lorentzCross (surfDu _ _) (surfDv _ _))))⁻¹ • lorentzCross (surfDu _ _) (surfDv _ _) = _
  change (Real.sqrt (lorentzInner (lorentzCross (surfDu _ _) (surfDv _ _))
    (lorentzCross (surfDu _ _) (surfDv _ _))))⁻¹ • lorentzCross (surfDu _ _) (surfDv _ _) =
      _ at hU_re
  rw [surfDu_curveImPart hΨ, surfDv_curveImPart hΨ, hcross_anti, lorentzInner_neg_left,
    lorentzInner_symm, lorentzInner_neg_left, neg_neg, smul_neg, ← neg_smul]
  rw [surfDu_curveRePart hΨ, surfDv_curveRePart hΨ] at hU_re
  simpa [neg_smul] using congrArg Neg.neg hU_re
private theorem weierstrass_fff_all {Ψ : Double → (Fin 3 → Double)} {f g z : Double}
    (hΨ : HasSplitCurveDerivAt Ψ (weierstrassIntegrand f g) z) :
    fffE (curveRePart Ψ) (doubleToPair z) = -(1 / 4 : ℝ) * doubleNorm f * (1 - doubleNorm g) ^ 2 ∧
    fffF (curveRePart Ψ) (doubleToPair z) = 0 ∧
    fffG (curveRePart Ψ) (doubleToPair z) = (1 / 4 : ℝ) * doubleNorm f * (1 - doubleNorm g) ^ 2 ∧
    fffE (curveImPart Ψ) (doubleToPair z) = (1 / 4 : ℝ) * doubleNorm f * (1 - doubleNorm g) ^ 2 ∧
    fffF (curveImPart Ψ) (doubleToPair z) = 0 ∧
    fffG (curveImPart Ψ) (doubleToPair z) =
      -(1 / 4 : ℝ) * doubleNorm f * (1 - doubleNorm g) ^ 2 := by
  obtain ⟨⟨h1, h2, h3⟩, _⟩ := weierstrass_inners_cross f g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> change lorentzInner _ _ = _
  · rw [surfDu_curveRePart hΨ]; exact h1
  · rw [surfDu_curveRePart hΨ, surfDv_curveRePart hΨ]; exact h3
  · rw [surfDv_curveRePart hΨ]; exact h2
  · rw [surfDu_curveImPart hΨ]; exact h2
  · rw [surfDu_curveImPart hΨ, surfDv_curveImPart hΨ, lorentzInner_symm]; exact h3
  · rw [surfDv_curveImPart hΨ]; exact h1
private theorem timelike_fff_neg {E F G : ℝ} (hEG : E = -G) (hF : F = 0) (hG : G ≠ 0) :
    E * G - F ^ 2 < 0 := by rw [hEG, hF]; nlinarith [sq_pos_of_ne_zero hG]
section WeierstrassFirstForm
variable {Ψ : Double → (Fin 3 → Double)} {f g z : Double}
  (hΨ : HasSplitCurveDerivAt Ψ (weierstrassIntegrand f g) z)
include hΨ
theorem fffE_weierstrass_re : fffE (curveRePart Ψ) (doubleToPair z) =
    -(1 / 4 : ℝ) * doubleNorm f * (1 - doubleNorm g) ^ 2 := (weierstrass_fff_all hΨ).1
theorem fffF_weierstrass_re : fffF (curveRePart Ψ) (doubleToPair z) = 0 :=
    (weierstrass_fff_all hΨ).2.1
theorem fffG_weierstrass_re : fffG (curveRePart Ψ) (doubleToPair z) =
    (1 / 4 : ℝ) * doubleNorm f * (1 - doubleNorm g) ^ 2 := (weierstrass_fff_all hΨ).2.2.1
theorem isTimelikeAt_weierstrass_re (hf : IsUnit f) (hg : doubleNorm g ≠ 1) :
    IsTimelikeAt (curveRePart Ψ) (doubleToPair z) := by
  have hfn := (isUnit_iff_doubleNorm_ne_zero f).mp hf; have hgn := sub_ne_zero.mpr hg.symm
  have hE := fffE_weierstrass_re hΨ; have hG := fffG_weierstrass_re hΨ
  exact timelike_fff_neg (by rw [hE, hG]; ring) (fffF_weierstrass_re hΨ) (by rw [hG]; positivity)
theorem isIsothermalAt_weierstrass_re : IsIsothermalAt (curveRePart Ψ) (doubleToPair z) :=
  ⟨by rw [fffE_weierstrass_re hΨ, fffG_weierstrass_re hΨ]; ring, fffF_weierstrass_re hΨ⟩
theorem fffE_weierstrass_im : fffE (curveImPart Ψ) (doubleToPair z) =
    (1 / 4 : ℝ) * doubleNorm f * (1 - doubleNorm g) ^ 2 := (weierstrass_fff_all hΨ).2.2.2.1
theorem fffF_weierstrass_im : fffF (curveImPart Ψ) (doubleToPair z) = 0 :=
  (weierstrass_fff_all hΨ).2.2.2.2.1
theorem fffG_weierstrass_im : fffG (curveImPart Ψ) (doubleToPair z) =
    -(1 / 4 : ℝ) * doubleNorm f * (1 - doubleNorm g) ^ 2 := (weierstrass_fff_all hΨ).2.2.2.2.2
theorem isTimelikeAt_weierstrass_im (hf : IsUnit f) (hg : doubleNorm g ≠ 1) :
    IsTimelikeAt (curveImPart Ψ) (doubleToPair z) := by
  have hfn := (isUnit_iff_doubleNorm_ne_zero f).mp hf; have hgn := sub_ne_zero.mpr hg.symm
  have hE := fffE_weierstrass_im hΨ; have hG := fffG_weierstrass_im hΨ
  exact timelike_fff_neg (by rw [hE, hG]; ring) (fffF_weierstrass_im hΨ) (by rw [hG]; positivity)
theorem isIsothermalAt_weierstrass_im : IsIsothermalAt (curveImPart Ψ) (doubleToPair z) :=
  ⟨by rw [fffE_weierstrass_im hΨ, fffG_weierstrass_im hΨ]; ring, fffF_weierstrass_im hΨ⟩
end WeierstrassFirstForm
private theorem sff_eval {u n d : Vec3} {c v w : ℝ}
    (hu : u = c • n) (hi : lorentzInner n d = v) (hcv : c * v = w) : lorentzInner u d = w := by
  rw [hu, lorentzInner_smul_left, hi, hcv]
section WeierstrassSecondForm
variable {U : Set Double} {Ψ : Double → (Fin 3 → Double)} {f g : Double → Double}
  {f' g' z : Double} (hU : doubleOfPair ⁻¹' U ∈ nhds (doubleToPair z))
  (hΨ : IsWeierstrassCurveOn U Ψ f g) (hf : HasSplitDerivAt f f' z)
  (hg : HasSplitDerivAt g g' z) (hfu : IsUnit (f z)) (hg1 : doubleNorm (g z) ≠ 1)
include hU hΨ hf hg hfu hg1
private theorem sff_weierstrass_both :
    (sffL (curveRePart Ψ) (doubleToPair z) =
      -(doubleNorm (f z) / |doubleNorm (f z)|) * (f z * g').re ∧
    sffM (curveRePart Ψ) (doubleToPair z) =
      -(doubleNorm (f z) / |doubleNorm (f z)|) * (f z * g').im ∧
    sffN (curveRePart Ψ) (doubleToPair z) =
      -(doubleNorm (f z) / |doubleNorm (f z)|) * (f z * g').re) ∧
    (sffL (curveImPart Ψ) (doubleToPair z) =
      (doubleNorm (f z) / |doubleNorm (f z)|) * (f z * g').im ∧
    sffM (curveImPart Ψ) (doubleToPair z) =
      (doubleNorm (f z) / |doubleNorm (f z)|) * (f z * g').re ∧
    sffN (curveImPart Ψ) (doubleToPair z) =
      (doubleNorm (f z) / |doubleNorm (f z)|) * (f z * g').im) := by
  have hev : ∀ᶠ p in nhds (doubleToPair z), HasSplitCurveDerivAt Ψ
      (weierstrassIntegrand (f (doubleOfPair p)) (g (doubleOfPair p))) (doubleOfPair p) :=
    Filter.Eventually.mono hU fun _ => hΨ _
  have hd := hasSplitCurveDerivAt_weierstrassIntegrand hf hg
  have hz : z ∈ U := (mem_of_mem_nhds hU :)
  obtain ⟨hUr, hUi⟩ := unitNormal_weierstrass_parts (hΨ z hz) hfu hg1
  obtain ⟨hre, him⟩ := lorentzInner_normalDir_deriv (f z) f' (g z) g'
  have hgn := sub_ne_zero.mpr hg1.symm
  have hc : ∀ s a b c : ℝ, b ≠ 0 → s * (a / (|a| * b)) * (-b * c) = -(s * (a / |a|)) * c :=
    fun s a b c hb => by by_cases ha : |a| = 0 <;> [simp [ha]; field_simp]
  let W : Double → Fin 3 → Double := fun w => weierstrassIntegrand (f w) (g w)
  let V := weierstrassDerivVec (f z) f' (g z) g'
  have hr : ∀ x, doubleNorm (f z) / (|doubleNorm (f z)| * (1 - doubleNorm (g z))) *
      (-(1 - doubleNorm (g z)) * x) = -(doubleNorm (f z) / |doubleNorm (f z)|) * x :=
    fun x => by simpa using hc 1 _ _ x hgn
  have hi : ∀ x, -(doubleNorm (f z) / (|doubleNorm (f z)| * (1 - doubleNorm (g z)))) *
      (-(1 - doubleNorm (g z)) * x) = doubleNorm (f z) / |doubleNorm (f z)| * x :=
    fun x => by simpa [neg_mul] using hc (-1) _ _ x hgn
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> change lorentzInner _ _ = _
  · rw [@surfDuu_curveRePart Ψ W V z hev hd]; exact sff_eval hUr hre (hr _)
  · rw [@surfDuv_curveRePart Ψ W V z hev hd]; exact sff_eval hUr him (hr _)
  · rw [@surfDvv_curveRePart Ψ W V z hev hd]; exact sff_eval hUr hre (hr _)
  · rw [@surfDuu_curveImPart Ψ W V z hev hd]; exact sff_eval hUi him (hi _)
  · rw [@surfDuv_curveImPart Ψ W V z hev hd]; exact sff_eval hUi hre (hi _)
  · rw [@surfDvv_curveImPart Ψ W V z hev hd]; exact sff_eval hUi him (hi _)
theorem isMinimalAt_weierstrass_re : IsMinimalAt (curveRePart Ψ) (doubleToPair z) := by
  have hz : z ∈ U := (mem_of_mem_nhds hU :)
  obtain ⟨⟨hL, _, hN⟩, _⟩ := sff_weierstrass_both hU hΨ hf hg hfu hg1
  change (fffE _ _ * sffN _ _ - 2 * fffF _ _ * sffM _ _ + fffG _ _ * sffL _ _) / _ = 0
  rw [fffE_weierstrass_re (hΨ z hz), fffF_weierstrass_re (hΨ z hz),
    fffG_weierstrass_re (hΨ z hz), hL, hN]; ring
theorem isMinimalAt_weierstrass_im : IsMinimalAt (curveImPart Ψ) (doubleToPair z) := by
  have hz : z ∈ U := (mem_of_mem_nhds hU :)
  obtain ⟨_, ⟨hL, _, hN⟩⟩ := sff_weierstrass_both hU hΨ hf hg hfu hg1
  change (fffE _ _ * sffN _ _ - 2 * fffF _ _ * sffM _ _ + fffG _ _ * sffL _ _) / _ = 0
  rw [fffE_weierstrass_im (hΨ z hz), fffF_weierstrass_im (hΨ z hz),
    fffG_weierstrass_im (hΨ z hz), hL, hN]; ring
theorem gaussCurvature_weierstrass_re : gaussCurvature (curveRePart Ψ) (doubleToPair z) =
    -16 * doubleNorm g' / (doubleNorm (f z) * (1 - doubleNorm (g z)) ^ 4) := by
  have hz : z ∈ U := (mem_of_mem_nhds hU :)
  obtain ⟨⟨hL, hM, hN⟩, _⟩ := sff_weierstrass_both hU hΨ hf hg hfu hg1
  have hfn := (isUnit_iff_doubleNorm_ne_zero (f z)).mp hfu; have hgn := sub_ne_zero.mpr hg1.symm
  have hsgn : (doubleNorm (f z) / |doubleNorm (f z)|) ^ 2 = 1 := by
    rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hfn)]
  have hnum : sffL (curveRePart Ψ) (doubleToPair z) * sffN (curveRePart Ψ) (doubleToPair z) -
      (sffM (curveRePart Ψ) (doubleToPair z)) ^ 2 = doubleNorm (f z) * doubleNorm g' := by
    rw [hL, hM, hN, show -(doubleNorm (f z) / |doubleNorm (f z)|) * (f z * g').re *
      (-(doubleNorm (f z) / |doubleNorm (f z)|) * (f z * g').re) -
      (-(doubleNorm (f z) / |doubleNorm (f z)|) * (f z * g').im) ^ 2 =
      (doubleNorm (f z) / |doubleNorm (f z)|) ^ 2 * ((f z * g').re ^ 2 - (f z * g').im ^ 2)
      by ring, hsgn, one_mul, ← doubleNorm_def, doubleNorm_mul]
  change (sffL _ _ * sffN _ _ - sffM _ _ ^ 2) / (fffE _ _ * fffG _ _ - fffF _ _ ^ 2) = _
  rw [hnum, fffE_weierstrass_re (hΨ z hz), fffF_weierstrass_re (hΨ z hz),
    fffG_weierstrass_re (hΨ z hz)]; field_simp; ring
theorem gaussCurvature_weierstrass_im : gaussCurvature (curveImPart Ψ) (doubleToPair z) =
    -gaussCurvature (curveRePart Ψ) (doubleToPair z) := by
  have hz : z ∈ U := (mem_of_mem_nhds hU :)
  obtain ⟨⟨hLr, hMr, hNr⟩, ⟨hLi, hMi, hNi⟩⟩ := sff_weierstrass_both hU hΨ hf hg hfu hg1
  change (sffL _ _ * sffN _ _ - sffM _ _ ^ 2) / (fffE _ _ * fffG _ _ - fffF _ _ ^ 2) =
    -((sffL _ _ * sffN _ _ - sffM _ _ ^ 2) / (fffE _ _ * fffG _ _ - fffF _ _ ^ 2))
  rw [fffE_weierstrass_re (hΨ z hz), fffF_weierstrass_re (hΨ z hz),
    fffG_weierstrass_re (hΨ z hz), fffE_weierstrass_im (hΨ z hz),
    fffF_weierstrass_im (hΨ z hz), fffG_weierstrass_im (hΨ z hz), hLr, hMr, hNr, hLi, hMi, hNi]
  ring
end WeierstrassSecondForm

/-! #### Canonical Weierstrass curves -/

section CanonicalWeierstrass
variable {U : Set Double} {Φ : Double → (Fin 3 → Double)} {g g' : Double → Double}
  {g'' z : Double} (hU : doubleOfPair ⁻¹' U ∈ nhds (doubleToPair z))
  (hΦ : IsCanonicalWeierstrassCurveOn U Φ g g') (hg' : HasSplitDerivAt g' g'' z)
include hU hΦ hg'
theorem gaussCurvature_canonical_re (hg1 : doubleNorm (g z) ≠ 1) :
    gaussCurvature (curveRePart Φ) (doubleToPair z) =
      -16 * (doubleNorm (g' z)) ^ 2 / (1 - doubleNorm (g z)) ^ 4 := by
  have hz : z ∈ U := (mem_of_mem_nhds hU :)
  obtain ⟨hg, hgu, _⟩ := hΦ z hz
  have hW : IsWeierstrassCurveOn U Φ (fun w => doubleInv (g' w)) g := fun w hw => (hΦ w hw).2.2
  rw [gaussCurvature_weierstrass_re hU hW (hg'.inv hgu) hg (doubleInv_isUnit hgu) hg1,
    doubleNorm_doubleInv hgu]
  have hgn := (isUnit_iff_doubleNorm_ne_zero (g' z)).mp hgu; have hg1n := sub_ne_zero.mpr hg1.symm
  field_simp
private theorem canonical_sff_aux (hpos : 0 < doubleNorm (g' z)) (hg1 : doubleNorm (g z) ≠ 1) :
    ((sffL (curveRePart Φ) (doubleToPair z) = -1 ∧ sffM (curveRePart Φ) (doubleToPair z) = 0 ∧
      sffN (curveRePart Φ) (doubleToPair z) = -1) ∧
    (sffL (curveImPart Φ) (doubleToPair z) = 0 ∧ sffM (curveImPart Φ) (doubleToPair z) = 1 ∧
      sffN (curveImPart Φ) (doubleToPair z) = 0)) ∧
    IsUnit (g' z) ∧ HasSplitCurveDerivAt Φ (weierstrassIntegrand (doubleInv (g' z)) (g z)) z := by
  have hz : z ∈ U := (mem_of_mem_nhds hU :)
  obtain ⟨hg, hgu, hΦz⟩ := hΦ z hz
  have hW : IsWeierstrassCurveOn U Φ (fun w => doubleInv (g' w)) g := fun w hw => (hΦ w hw).2.2
  have hfpos : 0 < doubleNorm (doubleInv (g' z)) := by
    rw [doubleNorm_doubleInv hgu]; exact inv_pos.mpr hpos
  obtain ⟨⟨hLr, hMr, hNr⟩, ⟨hLi, hMi, hNi⟩⟩ :=
    sff_weierstrass_both hU hW (hg'.inv hgu) hg (doubleInv_isUnit hgu) hg1
  have hmul := doubleInv_mul_of_isUnit hgu
  have hsgn : doubleNorm (doubleInv (g' z)) / |doubleNorm (doubleInv (g' z))| = 1 := by
    rw [abs_of_pos hfpos, div_self hfpos.ne']
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩, hgu, hΦz⟩ <;>
    simp [hLr, hMr, hNr, hLi, hMi, hNi, hsgn, hmul, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one]
theorem isCanonicalNegAt_canonical_re (hpos : 0 < doubleNorm (g' z))
    (hg1 : doubleNorm (g z) ≠ 1) : IsCanonicalNegAt (curveRePart Φ) (doubleToPair z) := by
  obtain ⟨⟨⟨hL, hM, hN⟩, _⟩, hgu, hΦz⟩ := canonical_sff_aux hU hΦ hg' hpos hg1
  have hgn := sub_ne_zero.mpr hg1.symm; have hK := gaussCurvature_canonical_re hU hΦ hg' hg1
  have hGeq : fffG (curveRePart Φ) (doubleToPair z) =
      (Real.sqrt (-gaussCurvature (curveRePart Φ) (doubleToPair z)))⁻¹ := by
    rw [fffG_weierstrass_re hΦz, doubleNorm_doubleInv hgu, hK, show
      -(-16 * (doubleNorm (g' z)) ^ 2 / (1 - doubleNorm (g z)) ^ 4) =
        (4 * doubleNorm (g' z) / (1 - doubleNorm (g z)) ^ 2) ^ 2 by field_simp; ring,
      Real.sqrt_sq (by positivity), inv_div]; field_simp
  refine ⟨by rw [hK, div_neg_iff]; exact Or.inr ⟨by nlinarith [sq_pos_of_ne_zero hpos.ne'],
      by positivity⟩, by rw [fffE_weierstrass_re hΦz, fffG_weierstrass_re hΦz]; ring,
    hGeq, fffF_weierstrass_re hΦz, hL, hM, hN⟩
theorem isCanonicalPosAt_canonical_im (hpos : 0 < doubleNorm (g' z))
    (hg1 : doubleNorm (g z) ≠ 1) : IsCanonicalPosAt (curveImPart Φ) (doubleToPair z) := by
  have hz : z ∈ U := (mem_of_mem_nhds hU :); obtain ⟨hg, _, _⟩ := hΦ z hz
  obtain ⟨⟨_, ⟨hL, hM, hN⟩⟩, hgu, hΦz⟩ := canonical_sff_aux hU hΦ hg' hpos hg1
  have hW : IsWeierstrassCurveOn U Φ (fun w => doubleInv (g' w)) g := fun w hw => (hΦ w hw).2.2
  have hgn := sub_ne_zero.mpr hg1.symm
  have hK : gaussCurvature (curveImPart Φ) (doubleToPair z) =
      16 * (doubleNorm (g' z)) ^ 2 / (1 - doubleNorm (g z)) ^ 4 := by
    rw [gaussCurvature_weierstrass_im hU hW (hg'.inv hgu) hg (doubleInv_isUnit hgu) hg1,
      gaussCurvature_canonical_re hU hΦ hg' hg1]; ring
  have hEeq : fffE (curveImPart Φ) (doubleToPair z) =
      (Real.sqrt (gaussCurvature (curveImPart Φ) (doubleToPair z)))⁻¹ := by
    rw [fffE_weierstrass_im hΦz, doubleNorm_doubleInv hgu, hK, show
      16 * (doubleNorm (g' z)) ^ 2 / (1 - doubleNorm (g z)) ^ 4 =
        (4 * doubleNorm (g' z) / (1 - doubleNorm (g z)) ^ 2) ^ 2 by field_simp; ring,
      Real.sqrt_sq (by positivity), inv_div]; field_simp
  refine ⟨by rw [hK]; positivity,
    by rw [fffE_weierstrass_im hΦz, fffG_weierstrass_im hΦz]; ring,
    hEeq, fffF_weierstrass_im hΦz, hL, hM, hN⟩
end CanonicalWeierstrass

/-! #### Explicit Enneper curve -/

/-- Canonical Weierstrass curve generating the classical timelike Enneper surfaces. -/
noncomputable def enneperCurve (z : Double) : Fin 3 → Double :=
  ![(-(1 / 2 : ℝ)) • (z + (1 / 3 : ℝ) • z ^ 3),
    (1 / 2 : ℝ) • (j * (z - (1 / 3 : ℝ) • z ^ 3)), (1 / 2 : ℝ) • z ^ 2]
private theorem enneperParts (u v : ℝ) :
    curveRePart enneperCurve (u, v) = enneperNeg (u, v) ∧
    curveImPart enneperCurve (u, v) = enneperPos (u, v) := by
  have hn : enneperNeg (u, v) = ![-(u / 6) * (u ^ 2 + 3 * v ^ 2 + 3),
      -(v / 6) * (3 * u ^ 2 + v ^ 2 - 3), (1 / 2) * (u ^ 2 + v ^ 2)] := rfl
  have hp : enneperPos (u, v) = ![-(v / 6) * (3 * u ^ 2 + v ^ 2 + 3),
      -(u / 6) * (u ^ 2 + 3 * v ^ 2 - 3), u * v] := rfl
  refine ⟨?_, ?_⟩ <;> ext i <;> [rw [hn]; rw [hp]] <;>
    [change (enneperCurve ⟨u, v⟩ i).re = _; change (enneperCurve ⟨u, v⟩ i).im = _] <;>
    fin_cases i <;> simp [enneperCurve, j_def, pow_succ, smul_eq_mul] <;> ring
theorem curveRePart_enneperCurve : curveRePart enneperCurve = enneperNeg :=
  funext fun ⟨u, v⟩ => (enneperParts u v).1
theorem curveImPart_enneperCurve : curveImPart enneperCurve = enneperPos :=
  funext fun ⟨u, v⟩ => (enneperParts u v).2
theorem isCanonicalWeierstrassCurveOn_enneperCurve :
    IsCanonicalWeierstrassCurveOn Set.univ enneperCurve id (fun _ => 1) := by
  intro z _; refine ⟨hasSplitDerivAt_id z, isUnit_one, ?_⟩
  have hinv1 : doubleInv 1 = 1 := (doubleInv_eq_of_mul_eq_one (one_mul (1 : Double))).symm
  have hid : HasSplitDerivAt (fun w => w) 1 z := hasSplitDerivAt_id z
  have hz2 : HasSplitDerivAt (fun w => w ^ 2) ((2 : ℝ) • z) z := by simpa using hid.pow 2
  have hz3 : HasSplitDerivAt (fun w => w ^ 3) ((3 : ℝ) • z ^ 2) z := by simpa using hid.pow 3
  intro i
  change HasSplitDerivAt (fun w => enneperCurve w i) (weierstrassIntegrand (doubleInv 1) z i) z
  fin_cases i
  · simp only [enneperCurve, hinv1, Fin.zero_eta, weierstrassIntegrand_0, Matrix.cons_val_zero,
      one_mul]
    convert (hid.add (hz3.smul (1 / 3 : ℝ))).smul (-(1 / 2 : ℝ)) using 1; rw [smul_smul]; norm_num
  · simp only [enneperCurve, hinv1, Fin.mk_one, weierstrassIntegrand_1, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_one]
    convert ((hid.sub (hz3.smul (1 / 3 : ℝ))).const_mul j).smul (1 / 2 : ℝ) using 1
    rw [smul_smul]; norm_num
  · simp only [enneperCurve, hinv1, Fin.reduceFinMk, weierstrassIntegrand_2, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, one_mul]
    convert hz2.smul (1 / 2 : ℝ) using 1; rw [smul_smul]; norm_num
end Papers.arxiv_2310_10129

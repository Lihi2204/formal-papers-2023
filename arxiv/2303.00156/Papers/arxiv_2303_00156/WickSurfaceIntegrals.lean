module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian P. C. Lim, "An unitary
   representation of inhomogeneous ${\rm SL}(2,\mathbb{C})$ using surfaces in $\mathbb{R}^4$",
   arXiv:2303.00156 (v1), https://arxiv.org/abs/2303.00156. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00156.SurfaceIntegrals
public import Papers.arxiv_2303_00156.PoincareGroup
public import Papers.arxiv_2303_00156.SpacelikePlanes

import Mathlib.Tactic.FinCases

/-!
# Imaginary-Time (Wick-Rotated) Surface Integrals in $\mathbb{R}^4$

Formalizes the Wick-rotated surface integrals and Section 2 boost contrast from
Adrian P. C. Lim, *An unitary representation of inhomogeneous $\mathrm{SL}(2, \mathbb{C})$ using
surfaces in $\mathbb{R}^4$* (`arXiv:2303.00156v1`), under standard Lean axioms:

- Definition `d.r.2`: Wick-rotated $2 \times 2$ Jacobian matrices $\acute{J}_{ab}^\sigma$,
  complex densities $\acute{\rho}_\sigma^{ab}$, complex surface integral $\int_S d\acute{\rho}$,
  and modulus surface integral $\int_S d|\acute{\rho}|$.
- Eq. `e.j.6` & Lemma `l.b.1`: pointwise evaluation via the Minkowski Gram determinant,
  Lorentz invariance of $\int_S d\acute{\rho}$ and $\int_S d|\acute{\rho}|$, and reparametrization
  invariance.
- Remarks after `l.b.1` & Section 2 motivation: coincidence with $\int_S d\rho$ on spatial
  surfaces, a smooth injective timelike surface with $\mathrm{Im}\int_S d\acute{\rho} \neq 0$,
  affine planar rectangle evaluation, and the contrast between $x^1$- and $x^2$-boosts on the
  Euclidean area vs. Lorentz invariance of $\int_S d|\acute{\rho}|$.
-/

public section

namespace Papers.arxiv_2303_00156

open MeasureTheory
open scoped Matrix RealInnerProductSpace

private theorem sum_fin4_of_nodup_cplx {a b c d : Fin 4} (h : [a, b, c, d].Nodup)
    (f : Fin 4 → ℝ) : f a + f b + f c + f d = ∑ k : Fin 4, f k := by
  have hfin : [a, b, c, d].toFinset = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [List.toFinset_card_of_nodup h]
    simp
  rw [← hfin, List.sum_toFinset _ h]
  simp [add_assoc]

/-! ### Wick-Rotated Jacobians and Complex Square Root (Definition `d.r.2`) -/

/-- Wick-rotated coordinate function multiplying the time coordinate (`k = 0`) by $i$. -/
noncomputable def wickCoord (v : Spacetime) (k : Fin 4) : ℂ :=
  if k = 0 then Complex.I * (v 0 : ℂ) else (v k : ℂ)

theorem wickCoord_def (v : Spacetime) (k : Fin 4) :
    wickCoord v k = if k = 0 then Complex.I * (v 0 : ℂ) else (v k : ℂ) := by rfl

@[simp] theorem wickCoord_zero (v : Spacetime) : wickCoord v 0 = Complex.I * (v 0 : ℂ) := by
  simp [wickCoord_def]

@[simp] theorem wickCoord_of_ne_zero (v : Spacetime) {k : Fin 4} (hk : k ≠ 0) :
    wickCoord v k = (v k : ℂ) := by
  simp [wickCoord_def, hk]

/-- Imaginary-time (Wick-rotated) $2 \times 2$ Jacobian matrix $\acute{J}_{ab}^\sigma(p)$ from
Definition `d.r.2`, multiplying the time row (`a = 0` or `b = 0`) by $i$. -/
noncomputable def wickJacobian2 (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![wickCoord (paramD1 σ p) a, wickCoord (paramD2 σ p) a],
    ![wickCoord (paramD1 σ p) b, wickCoord (paramD2 σ p) b]]

theorem wickJacobian2_def (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) :
    wickJacobian2 σ a b p =
      Matrix.of ![![wickCoord (paramD1 σ p) a, wickCoord (paramD2 σ p) a],
        ![wickCoord (paramD1 σ p) b, wickCoord (paramD2 σ p) b]] := by rfl

@[simp] theorem wickJacobian2_apply (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    wickJacobian2 σ a b p i j =
      ![wickCoord (paramD1 σ p), wickCoord (paramD2 σ p)] j (![a, b] i) := by
  fin_cases i <;> fin_cases j <;> simp [wickJacobian2_def]

/-- Complex square root of a real number: $\sqrt{r}$ for $r \ge 0$ and $i\sqrt{-r}$
for $r \le 0$. -/
noncomputable def csqrtReal (r : ℝ) : ℂ := ⟨Real.sqrt (max r 0), Real.sqrt (max (-r) 0)⟩

theorem csqrtReal_def (r : ℝ) :
    csqrtReal r = ⟨Real.sqrt (max r 0), Real.sqrt (max (-r) 0)⟩ := by rfl

@[simp] theorem csqrtReal_re (r : ℝ) : (csqrtReal r).re = Real.sqrt (max r 0) := by rfl
@[simp] theorem csqrtReal_im (r : ℝ) : (csqrtReal r).im = Real.sqrt (max (-r) 0) := by rfl

theorem csqrtReal_sq (r : ℝ) : csqrtReal r ^ 2 = (r : ℂ) := by
  apply Complex.ext <;> simp only [sq, Complex.mul_re, Complex.mul_im, csqrtReal_re, csqrtReal_im,
    Complex.ofReal_re, Complex.ofReal_im] <;> rcases le_or_gt 0 r with hr | hr
  · rw [max_eq_left hr, max_eq_right (by linarith : -r ≤ 0), Real.sqrt_zero, mul_zero, sub_zero,
      ← sq, Real.sq_sqrt hr]
  · rw [max_eq_right hr.le, max_eq_left (by linarith : 0 ≤ -r), Real.sqrt_zero, zero_mul,
      zero_sub, ← sq, Real.sq_sqrt (by linarith), neg_neg]
  · rw [max_eq_right (by linarith : -r ≤ 0), Real.sqrt_zero, mul_zero, zero_mul, add_zero]
  · rw [max_eq_right hr.le, Real.sqrt_zero, zero_mul, mul_zero, add_zero]

theorem csqrtReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : csqrtReal r = (Real.sqrt r : ℂ) := by
  apply Complex.ext <;> simp [max_eq_left hr, max_eq_right (by linarith : -r ≤ 0)]

theorem csqrtReal_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    csqrtReal r = Complex.I * (Real.sqrt (-r) : ℂ) := by
  apply Complex.ext <;> simp [max_eq_right hr, max_eq_left (by linarith : 0 ≤ -r)]

@[simp] theorem csqrtReal_zero : csqrtReal 0 = 0 := by
  rw [csqrtReal_of_nonneg le_rfl]; simp

theorem csqrtReal_eq_zero_iff (r : ℝ) : csqrtReal r = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact csqrtReal_zero⟩
  have h2 := congrArg (· ^ 2) h
  rw [csqrtReal_sq, zero_pow two_ne_zero] at h2
  exact Complex.ofReal_eq_zero.mp h2

theorem continuous_csqrtReal : Continuous csqrtReal := by
  have hre : Continuous fun r : ℝ ↦ Real.sqrt (max r 0) :=
    Real.continuous_sqrt.comp (continuous_id.max continuous_const)
  have him : Continuous fun r : ℝ ↦ Real.sqrt (max (-r) 0) :=
    Real.continuous_sqrt.comp (continuous_neg.max continuous_const)
  have hsum : Continuous fun r : ℝ ↦
      (Real.sqrt (max r 0) : ℂ) + (Real.sqrt (max (-r) 0) : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp hre).add
      ((Complex.continuous_ofReal.comp him).mul continuous_const)
  refine hsum.congr fun r ↦ Complex.ext ?_ ?_ <;> simp

theorem norm_csqrtReal_sq (r : ℝ) : ‖csqrtReal r‖ ^ 2 = |r| := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, csqrtReal_re, csqrtReal_im, ← sq, ← sq,
    Real.sq_sqrt (le_max_right _ _), Real.sq_sqrt (le_max_right _ _)]
  rcases le_total 0 r with hr | hr
  · rw [max_eq_left hr, max_eq_right (by linarith : -r ≤ 0), add_zero, abs_of_nonneg hr]
  · rw [max_eq_right hr, max_eq_left (by linarith : 0 ≤ -r), zero_add, abs_of_nonpos hr]

theorem norm_csqrtReal (r : ℝ) : ‖csqrtReal r‖ = Real.sqrt |r| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [norm_csqrtReal_sq, Real.sq_sqrt (abs_nonneg _)]

theorem csqrtReal_sq_mul (c r : ℝ) : csqrtReal (c ^ 2 * r) = ((|c| : ℝ) : ℂ) * csqrtReal r := by
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  rcases le_total 0 r with hr | hr
  · rw [csqrtReal_of_nonneg (mul_nonneg hc2 hr), csqrtReal_of_nonneg hr,
      Real.sqrt_mul hc2 r, Real.sqrt_sq_eq_abs, Complex.ofReal_mul]
  · rw [csqrtReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc2 hr), csqrtReal_of_nonpos hr,
      show -(c ^ 2 * r) = c ^ 2 * (-r) by ring, Real.sqrt_mul hc2 (-r), Real.sqrt_sq_eq_abs,
      Complex.ofReal_mul]
    ring

/-! ### Minkowski Gram Determinant and Wick Jacobian Identities -/

/-- Minkowski Gram determinant
$[\sigma' \cdot \sigma'][\dot{\sigma} \cdot \dot{\sigma}] - [\sigma' \cdot \dot{\sigma}]^2$. -/
noncomputable def wickGramDet (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  minkowskiInner (paramD1 σ p) (paramD1 σ p) * minkowskiInner (paramD2 σ p) (paramD2 σ p) -
    minkowskiInner (paramD1 σ p) (paramD2 σ p) ^ 2

theorem wickGramDet_def (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) :
    wickGramDet σ p =
      minkowskiInner (paramD1 σ p) (paramD1 σ p) * minkowskiInner (paramD2 σ p) (paramD2 σ p) -
        minkowskiInner (paramD1 σ p) (paramD2 σ p) ^ 2 := by rfl

/-- Minkowski symmetric bilinear form on `Spacetime`. -/
noncomputable def minkowskiBilin : LinearMap.BilinForm ℝ Spacetime :=
  LinearMap.mk₂ ℝ minkowskiInner
    minkowskiInner_add_left minkowskiInner_smul_left
    minkowskiInner_add_right minkowskiInner_smul_right

theorem minkowskiBilin_apply (x y : Spacetime) : minkowskiBilin x y = minkowskiInner x y := by rfl

theorem wickGramDet_eq_exteriorPower (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) :
    wickGramDet σ p =
      minkowskiBilin.exteriorPower 2 (exteriorPower.ιMulti ℝ 2 ![paramD1 σ p, paramD2 σ p])
        (exteriorPower.ιMulti ℝ 2 ![paramD1 σ p, paramD2 σ p]) := by
  rw [LinearMap.BilinForm.exteriorPower_ιMulti_ιMulti, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, minkowskiBilin_apply,
    wickGramDet_def, sq]
  rw [minkowskiInner_comm (paramD2 σ p) (paramD1 σ p)]

theorem wickJacobian2_gram_identity (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    {a b c d : Fin 4} (h : [a, b, c, d].Nodup) (p : EuclideanSpace ℝ (Fin 2)) :
    (wickJacobian2 σ a b p)ᵀ * wickJacobian2 σ a b p +
        (wickJacobian2 σ c d p)ᵀ * wickJacobian2 σ c d p =
      Matrix.of fun i j : Fin 2 ↦
        (minkowskiInner (![paramD1 σ p, paramD2 σ p] i)
          (![paramD1 σ p, paramD2 σ p] j) : ℂ) := by
  ext i j
  have hsum (u w : Spacetime) :
      wickCoord u a * wickCoord w a + wickCoord u b * wickCoord w b +
        (wickCoord u c * wickCoord w c + wickCoord u d * wickCoord w d) =
        (minkowskiInner u w : ℂ) := by
    have hprod (k : Fin 4) :
        wickCoord u k * wickCoord w k =
          ((if k = 0 then -(u 0 * w 0) else u k * w k : ℝ) : ℂ) := by
      fin_cases k
      · simp only [Fin.zero_eta, ↓reduceIte, wickCoord_zero, Complex.ofReal_neg,
          Complex.ofReal_mul]
        calc (Complex.I * (u 0 : ℂ)) * (Complex.I * (w 0 : ℂ))
            = Complex.I ^ 2 * ((u 0 : ℂ) * (w 0 : ℂ)) := by ring
          _ = -((u 0 : ℂ) * (w 0 : ℂ)) := by rw [Complex.I_sq]; ring
      · simp
      · simp
      · simp
    simp only [hprod, ← Complex.ofReal_add]
    congr 1
    have h4 := sum_fin4_of_nodup_cplx h fun k ↦ if k = 0 then -(u 0 * w 0) else u k * w k
    simp only [Fin.sum_univ_four, Fin.isValue, ↓reduceIte, one_ne_zero,
      show (2 : Fin 4) ≠ 0 from by decide, show (3 : Fin 4) ≠ 0 from by decide] at h4
    rw [minkowskiInner_def]
    linarith [h4]
  fin_cases i <;> fin_cases j <;>
    simp only [wickJacobian2_def, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two] <;>
    exact hsum _ _

theorem sum_wickJacobian2_det_sq (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ∑ q ∈ orderedPairs4, (wickJacobian2 σ q.1 q.2 p).det ^ 2 = (wickGramDet σ p : ℂ) := by
  rw [sum_orderedPairs4 (fun a b ↦ (wickJacobian2 σ a b p).det ^ 2)]
  simp only [wickJacobian2_def, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue, wickCoord_zero,
    wickCoord_of_ne_zero _ (show (1 : Fin 4) ≠ 0 from by decide),
    wickCoord_of_ne_zero _ (show (2 : Fin 4) ≠ 0 from by decide),
    wickCoord_of_ne_zero _ (show (3 : Fin 4) ≠ 0 from by decide)]
  rw [wickGramDet_def, minkowskiInner_def, minkowskiInner_def, minkowskiInner_def]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-! ### Complex and Modulus Surface Integrals and Eq. `e.j.6` -/

/-- Wick-rotated complex projection density $\acute{\rho}_\sigma^{ab}(p)$ from
Definition `d.r.2`. -/
noncomputable def wickRhoSigma (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b c d : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (wickJacobian2 σ a b p).det /
    csqrtReal (((wickJacobian2 σ a b p)ᵀ * wickJacobian2 σ a b p +
      (wickJacobian2 σ c d p)ᵀ * wickJacobian2 σ c d p).det.re)

theorem wickRhoSigma_def (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b c d : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) :
    wickRhoSigma σ a b c d p =
      (wickJacobian2 σ a b p).det /
        csqrtReal (((wickJacobian2 σ a b p)ᵀ * wickJacobian2 σ a b p +
          (wickJacobian2 σ c d p)ᵀ * wickJacobian2 σ c d p).det.re) := by rfl

/-- Wick-rotated surface integrand
$\sum_{0 \le a < b \le 3} \acute{\rho}_\sigma^{ab}(p) \det \acute{J}_{ab}^\sigma(p)$. -/
noncomputable def wickIntegrand (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ q ∈ orderedPairs4,
    wickRhoSigma σ q.1 q.2 (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p *
      (wickJacobian2 σ q.1 q.2 p).det

theorem wickIntegrand_def (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) :
    wickIntegrand σ p =
      ∑ q ∈ orderedPairs4,
        wickRhoSigma σ q.1 q.2 (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p *
          (wickJacobian2 σ q.1 q.2 p).det := by rfl

/-- Complex surface integral $\int_S d\acute{\rho}$ from Definition `d.r.2`. -/
noncomputable def wickComplexIntegral (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) : ℂ :=
  ∑ q ∈ orderedPairs4, ∫ p in unitSquare,
    wickRhoSigma σ q.1 q.2 (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p *
      (wickJacobian2 σ q.1 q.2 p).det

theorem wickComplexIntegral_def (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) :
    wickComplexIntegral σ =
      ∑ q ∈ orderedPairs4, ∫ p in unitSquare,
        wickRhoSigma σ q.1 q.2 (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p *
          (wickJacobian2 σ q.1 q.2 p).det := by rfl

/-- Modulus surface integral $\int_S d|\acute{\rho}|$ from Definition `d.r.2`. -/
noncomputable def wickAbsIntegral (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) : ℝ :=
  ∫ p in unitSquare, ‖wickIntegrand σ p‖

theorem wickAbsIntegral_def (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) :
    wickAbsIntegral σ = ∫ p in unitSquare, ‖wickIntegrand σ p‖ := by rfl

private theorem wickGram_det_re_eq (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    {q : Fin 4 × Fin 4} (hq : q ∈ orderedPairs4) (p : EuclideanSpace ℝ (Fin 2)) :
    ((wickJacobian2 σ q.1 q.2 p)ᵀ * wickJacobian2 σ q.1 q.2 p +
      (wickJacobian2 σ (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p)ᵀ *
        wickJacobian2 σ (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p).det.re =
      wickGramDet σ p := by
  rw [mem_orderedPairs4_iff] at hq
  rw [wickJacobian2_gram_identity σ (complementPair_nodup hq.ne) p, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.ofReal_re, wickGramDet_def, sq]
  rw [minkowskiInner_comm (paramD2 σ p) (paramD1 σ p)]

/-- Eq. `e.j.6`:
$\sum_{0 \le a < b \le 3} \acute{\rho}_\sigma^{ab}(p) \det \acute{J}_{ab}^\sigma(p) =
\sqrt{[\sigma' \cdot \sigma'][\dot{\sigma} \cdot \dot{\sigma}] -
[\sigma' \cdot \dot{\sigma}]^2}$. -/
theorem wickIntegrand_eq_csqrtReal (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) :
    wickIntegrand σ p = csqrtReal (wickGramDet σ p) := by
  have hterm : ∀ q ∈ orderedPairs4,
      wickRhoSigma σ q.1 q.2 (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p *
        (wickJacobian2 σ q.1 q.2 p).det =
      (wickJacobian2 σ q.1 q.2 p).det ^ 2 / csqrtReal (wickGramDet σ p) := by
    intro q hq
    rw [wickRhoSigma_def, wickGram_det_re_eq σ hq p, div_mul_eq_mul_div, ← sq]
  rw [wickIntegrand_def, Finset.sum_congr rfl hterm, ← Finset.sum_div, sum_wickJacobian2_det_sq,
    ← csqrtReal_sq]
  by_cases h0 : csqrtReal (wickGramDet σ p) = 0
  · simp [h0]
  · rw [sq, mul_div_cancel_right₀ _ h0]

theorem wickGramDet_lorentz_invariant (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (Λ : LorentzGroup4) (p : EuclideanSpace ℝ (Fin 2)) :
    wickGramDet (fun x ↦ (Λ : Spacetime ≃L[ℝ] Spacetime) (σ x)) p = wickGramDet σ p := by
  simp only [wickGramDet_def, paramD1_comp_cle, paramD2_comp_cle]
  rw [Λ.2, Λ.2, Λ.2]

theorem wickIntegrand_lorentz_invariant (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (Λ : LorentzGroup4) (p : EuclideanSpace ℝ (Fin 2)) :
    wickIntegrand (fun x ↦ (Λ : Spacetime ≃L[ℝ] Spacetime) (σ x)) p = wickIntegrand σ p := by
  rw [wickIntegrand_eq_csqrtReal, wickIntegrand_eq_csqrtReal, wickGramDet_lorentz_invariant]

theorem wickIntegrand_add_const (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a : Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) :
    wickIntegrand (fun x ↦ σ x + a) p = wickIntegrand σ p := by
  simp only [wickIntegrand_eq_csqrtReal, wickGramDet_def, paramD1_add_const, paramD2_add_const]

/-- Lemma `l.b.1` (modulus integral): $\int_S d|\acute{\rho}|$ is Lorentz invariant. -/
theorem wickAbsIntegral_lorentz_invariant (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (Λ : LorentzGroup4) :
    wickAbsIntegral (fun x ↦ (Λ : Spacetime ≃L[ℝ] Spacetime) (σ x)) = wickAbsIntegral σ := by
  simp only [wickAbsIntegral_def, wickIntegrand_lorentz_invariant]

theorem wickAbsIntegral_add_const (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a : Spacetime) :
    wickAbsIntegral (fun x ↦ σ x + a) = wickAbsIntegral σ := by
  simp only [wickAbsIntegral_def, wickIntegrand_add_const]

theorem wickComplexIntegral_eq_integral_wickIntegrand
    {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    (hint : ∀ q ∈ orderedPairs4, IntegrableOn (fun p ↦
      wickRhoSigma σ q.1 q.2 (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p *
        (wickJacobian2 σ q.1 q.2 p).det) unitSquare) :
    wickComplexIntegral σ = ∫ p in unitSquare, wickIntegrand σ p := by
  rw [wickComplexIntegral_def, ← MeasureTheory.integral_finsetSum orderedPairs4 hint]
  rfl

private theorem continuousOn_wickCoord_paramD1 {τ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    (hd1 : ContinuousOn (paramD1 τ) unitSquare) (k : Fin 4) :
    ContinuousOn (fun p ↦ wickCoord (paramD1 τ p) k) unitSquare := by
  have hk : ContinuousOn (fun p ↦ paramD1 τ p k) unitSquare :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hd1
  by_cases h0 : k = 0
  · subst h0
    have h : (fun p ↦ wickCoord (paramD1 τ p) 0) =
        fun p ↦ Complex.I * Complex.ofReal (paramD1 τ p 0) :=
      funext fun p ↦ wickCoord_zero (paramD1 τ p)
    rw [h]
    exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hk)
  · have h : (fun p ↦ wickCoord (paramD1 τ p) k) =
        fun p ↦ Complex.ofReal (paramD1 τ p k) :=
      funext fun p ↦ wickCoord_of_ne_zero (paramD1 τ p) h0
    rw [h]
    exact Complex.continuous_ofReal.comp_continuousOn hk

private theorem continuousOn_wickCoord_paramD2 {τ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    (hd2 : ContinuousOn (paramD2 τ) unitSquare) (k : Fin 4) :
    ContinuousOn (fun p ↦ wickCoord (paramD2 τ p) k) unitSquare := by
  have hk : ContinuousOn (fun p ↦ paramD2 τ p k) unitSquare :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hd2
  by_cases h0 : k = 0
  · subst h0
    have h : (fun p ↦ wickCoord (paramD2 τ p) 0) =
        fun p ↦ Complex.I * Complex.ofReal (paramD2 τ p 0) :=
      funext fun p ↦ wickCoord_zero (paramD2 τ p)
    rw [h]
    exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hk)
  · have h : (fun p ↦ wickCoord (paramD2 τ p) k) =
        fun p ↦ Complex.ofReal (paramD2 τ p k) :=
      funext fun p ↦ wickCoord_of_ne_zero (paramD2 τ p) h0
    rw [h]
    exact Complex.continuous_ofReal.comp_continuousOn hk

private theorem continuousOn_wickGramDet {τ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    (hd1 : ContinuousOn (paramD1 τ) unitSquare) (hd2 : ContinuousOn (paramD2 τ) unitSquare) :
    ContinuousOn (wickGramDet τ) unitSquare := by
  have hc : ∀ k : Fin 4, ContinuousOn (fun p ↦ paramD1 τ p k) unitSquare := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hd1
  have hc2 : ∀ k : Fin 4, ContinuousOn (fun p ↦ paramD2 τ p k) unitSquare := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hd2
  have hm : ∀ (f g : EuclideanSpace ℝ (Fin 2) → Spacetime),
      (∀ k : Fin 4, ContinuousOn (fun p ↦ f p k) unitSquare) →
      (∀ k : Fin 4, ContinuousOn (fun p ↦ g p k) unitSquare) →
      ContinuousOn (fun p ↦ minkowskiInner (f p) (g p)) unitSquare := by
    intro f g hf hg
    simp only [minkowskiInner_def]
    exact (((hf 0).neg.mul (hg 0)).add
      (((hf 1).mul (hg 1)).add ((hf 2).mul (hg 2)) |>.add ((hf 3).mul (hg 3))))
  rw [show wickGramDet τ = fun p ↦
      minkowskiInner (paramD1 τ p) (paramD1 τ p) * minkowskiInner (paramD2 τ p) (paramD2 τ p) -
        minkowskiInner (paramD1 τ p) (paramD2 τ p) ^ 2 from funext (wickGramDet_def τ)]
  exact ((hm _ _ hc hc).mul (hm _ _ hc2 hc2)).sub ((hm _ _ hc hc2).pow 2)

private theorem integrableOn_wickTerms_of_continuousOn
    {τ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    (hd1 : ContinuousOn (paramD1 τ) unitSquare) (hd2 : ContinuousOn (paramD2 τ) unitSquare)
    (hne : ∀ p ∈ unitSquare, wickGramDet τ p ≠ 0) :
    ∀ q ∈ orderedPairs4, IntegrableOn (fun p ↦
      wickRhoSigma τ q.1 q.2 (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p *
        (wickJacobian2 τ q.1 q.2 p).det) unitSquare := by
  intro q hq
  have hdet_cont : ContinuousOn (fun p ↦ (wickJacobian2 τ q.1 q.2 p).det) unitSquare := by
    simp only [wickJacobian2_def, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ((continuousOn_wickCoord_paramD1 hd1 q.1).mul
      (continuousOn_wickCoord_paramD2 hd2 q.2)).sub
      ((continuousOn_wickCoord_paramD2 hd2 q.1).mul (continuousOn_wickCoord_paramD1 hd1 q.2))
  have hden_cont : ContinuousOn (fun p ↦ csqrtReal (wickGramDet τ p)) unitSquare :=
    continuous_csqrtReal.comp_continuousOn (continuousOn_wickGramDet hd1 hd2)
  have hden_ne : ∀ p ∈ unitSquare, csqrtReal (wickGramDet τ p) ≠ 0 :=
    fun p hp ↦ mt (csqrtReal_eq_zero_iff _).mp (hne p hp)
  have hquot_cont : ContinuousOn (fun p ↦
      (wickJacobian2 τ q.1 q.2 p).det / csqrtReal (wickGramDet τ p) *
        (wickJacobian2 τ q.1 q.2 p).det) unitSquare :=
    (hdet_cont.div hden_cont hden_ne).mul hdet_cont
  have hcongr : ContinuousOn (fun p ↦
      wickRhoSigma τ q.1 q.2 (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p *
        (wickJacobian2 τ q.1 q.2 p).det) unitSquare := by
    refine hquot_cont.congr fun p hp ↦ ?_
    rw [wickRhoSigma_def, wickGram_det_re_eq τ hq p]
  exact hcongr.integrableOn_compact isCompact_unitSquare

/-- Lemma `l.b.1` (complex integral): $\int_S d\acute{\rho}$ is Lorentz invariant on regular
non-null surfaces. -/
theorem wickComplexIntegral_lorentz_invariant {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    (Λ : LorentzGroup4) (hcont : ContinuousOn (fderiv ℝ σ) unitSquare)
    (hne : ∀ p ∈ unitSquare, wickGramDet σ p ≠ 0) :
    wickComplexIntegral (fun x ↦ (Λ : Spacetime ≃L[ℝ] Spacetime) (σ x)) =
      wickComplexIntegral σ := by
  have hd1 : ContinuousOn (paramD1 σ) unitSquare := by
    rw [show paramD1 σ = fun p ↦
        (ContinuousLinearMap.apply ℝ Spacetime (EuclideanSpace.single 0 1)) (fderiv ℝ σ p) from
      funext (paramD1_def σ)]
    exact (ContinuousLinearMap.apply ℝ Spacetime
      (EuclideanSpace.single 0 1)).continuous.comp_continuousOn hcont
  have hd2 : ContinuousOn (paramD2 σ) unitSquare := by
    rw [show paramD2 σ = fun p ↦
        (ContinuousLinearMap.apply ℝ Spacetime (EuclideanSpace.single 1 1)) (fderiv ℝ σ p) from
      funext (paramD2_def σ)]
    exact (ContinuousLinearMap.apply ℝ Spacetime
      (EuclideanSpace.single 1 1)).continuous.comp_continuousOn hcont
  let σ' : EuclideanSpace ℝ (Fin 2) → Spacetime :=
    fun x ↦ (Λ : Spacetime ≃L[ℝ] Spacetime) (σ x)
  have hd1' : ContinuousOn (paramD1 σ') unitSquare := by
    have heq : paramD1 σ' = fun p ↦ (Λ : Spacetime ≃L[ℝ] Spacetime) (paramD1 σ p) :=
      funext (paramD1_comp_cle σ _)
    rw [heq]
    exact (Λ : Spacetime ≃L[ℝ] Spacetime).continuous.comp_continuousOn hd1
  have hd2' : ContinuousOn (paramD2 σ') unitSquare := by
    have heq : paramD2 σ' = fun p ↦ (Λ : Spacetime ≃L[ℝ] Spacetime) (paramD2 σ p) :=
      funext (paramD2_comp_cle σ _)
    rw [heq]
    exact (Λ : Spacetime ≃L[ℝ] Spacetime).continuous.comp_continuousOn hd2
  have hne' : ∀ p ∈ unitSquare, wickGramDet σ' p ≠ 0 := fun p hp ↦ by
    rw [show σ' = fun x ↦ (Λ : Spacetime ≃L[ℝ] Spacetime) (σ x) from rfl,
      wickGramDet_lorentz_invariant]
    exact hne p hp
  rw [wickComplexIntegral_eq_integral_wickIntegrand
        (integrableOn_wickTerms_of_continuousOn hd1' hd2' hne'),
    wickComplexIntegral_eq_integral_wickIntegrand
        (integrableOn_wickTerms_of_continuousOn hd1 hd2 hne)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_unitSquare fun p _ ↦ ?_
  exact wickIntegrand_lorentz_invariant σ Λ p

/-! ### Remarks: Spatial Coincidence and Timelike Complex-Valued Example -/

private theorem fderiv_apply_zero_of_spatial {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    (hsp : ∀ p, σ p 0 = 0) (p v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ σ p v 0 = 0 := by
  rcases Classical.em (DifferentiableAt ℝ σ p) with hσ | hσ
  · let π₀ : Spacetime →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
    have hcomp : π₀ ∘ σ = (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
      ext x; exact hsp x
    have hd : fderiv ℝ (π₀ ∘ σ) p = 0 := by rw [hcomp]; simp
    rw [fderiv_comp p π₀.differentiableAt hσ, ContinuousLinearMap.fderiv] at hd
    exact congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ f v) hd
  · rw [fderiv_zero_of_not_differentiableAt hσ]; simp

/-- Remark 1 after Lemma `l.b.1`: for a surface in spatial $\mathbb{R}^3$ ($\sigma^0 = 0$),
$\int_S d|\acute{\rho}| = \int_S d\rho$. -/
theorem wickAbsIntegral_eq_surfaceAreaIntegral_of_spatial
    {σ : EuclideanSpace ℝ (Fin 2) → Spacetime} (hsp : ∀ p, σ p 0 = 0)
    (hint : IntegrableOn (euclidSurfaceDensity σ) unitSquare) :
    wickAbsIntegral σ = surfaceAreaIntegral σ := by
  rw [surfaceAreaIntegral_eq_integral_euclidSurfaceDensity hint, wickAbsIntegral_def]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_unitSquare fun p _ ↦ ?_
  have hd10 : paramD1 σ p 0 = 0 := by
    rw [paramD1_def]
    exact fderiv_apply_zero_of_spatial hsp p (EuclideanSpace.single 0 1)
  have hd20 : paramD2 σ p 0 = 0 := by
    rw [paramD2_def]
    exact fderiv_apply_zero_of_spatial hsp p (EuclideanSpace.single 1 1)
  have hmink (u w : Spacetime) (hu : u 0 = 0) (hw : w 0 = 0) :
      minkowskiInner u w = ⟪u, w⟫ := by
    rw [minkowskiInner_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp [hu, hw]
    ring
  have hgram : wickGramDet σ p = euclidSurfaceDensity σ p ^ 2 := by
    rw [wickGramDet_def, euclidSurfaceDensity_sq, Matrix.det_fin_two]
    simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sq]
    rw [hmink _ _ hd10 hd10, hmink _ _ hd20 hd20, hmink _ _ hd10 hd20,
      real_inner_comm (paramD2 σ p) (paramD1 σ p)]
  rw [wickIntegrand_eq_csqrtReal, hgram, norm_csqrtReal, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_sq (euclidSurfaceDensity_nonneg σ p)]

/-- Remark 2 after Lemma `l.b.1`: $\int_S d\acute{\rho}$ can be genuinely complex-valued on a
smooth injective timelike surface. -/
theorem exists_surface_wickComplexIntegral_im_ne_zero :
    ∃ σ : EuclideanSpace ℝ (Fin 2) → Spacetime,
      ContDiff ℝ ⊤ σ ∧ Set.InjOn σ unitSquare ∧
        (∀ p ∈ unitSquare, Function.Injective (fderiv ℝ σ p)) ∧
        (wickComplexIntegral σ).im ≠ 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Spacetime :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight e₀ +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight e₃
  let σ : EuclideanSpace ℝ (Fin 2) → Spacetime := fun p ↦ L p
  refine ⟨σ, L.contDiff, fun p _ q _ hpq ↦ ?_, fun p _ u v huv ↦ ?_, ?_⟩
  · ext i
    fin_cases i
    · simpa [σ, L] using congrArg (fun x : Spacetime ↦ x 0) hpq
    · simpa [σ, L] using congrArg (fun x : Spacetime ↦ x 3) hpq
  · have hfd : fderiv ℝ σ p = L := L.fderiv
    rw [hfd] at huv
    ext i
    fin_cases i
    · simpa [L] using congrArg (fun x : Spacetime ↦ x 0) huv
    · simpa [L] using congrArg (fun x : Spacetime ↦ x 3) huv
  · have hσ_eq : σ = fun q : EuclideanSpace ℝ (Fin 2) ↦ 0 + q 0 • e₀ + q 1 • e₃ := by
      ext q i; simp [σ, L]
    have hd1 : ∀ p, paramD1 σ p = e₀ := fun p ↦ by
      rw [hσ_eq]; exact paramD1_affinePlanar 0 e₀ e₃ p
    have hd2 : ∀ p, paramD2 σ p = e₃ := fun p ↦ by
      rw [hσ_eq]; exact paramD2_affinePlanar 0 e₀ e₃ p
    have hdet : ∀ p, wickGramDet σ p = -1 := fun p ↦ by
      rw [wickGramDet_def, hd1 p, hd2 p, minkowskiInner_e₀_self, minkowskiInner_e₃_self]
      have h03 : minkowskiInner e₀ e₃ = 0 := by simp [minkowskiInner_def]
      rw [h03]; norm_num
    have hd1c : ContinuousOn (paramD1 σ) unitSquare := by
      have : paramD1 σ = fun _ ↦ e₀ := funext hd1
      rw [this]; exact continuousOn_const
    have hd2c : ContinuousOn (paramD2 σ) unitSquare := by
      have : paramD2 σ = fun _ ↦ e₃ := funext hd2
      rw [this]; exact continuousOn_const
    have hint := integrableOn_wickTerms_of_continuousOn hd1c hd2c
      (fun p _ ↦ by rw [hdet p]; norm_num)
    rw [wickComplexIntegral_eq_integral_wickIntegrand hint]
    have hval : ∀ p, wickIntegrand σ p = Complex.I := fun p ↦ by
      rw [wickIntegrand_eq_csqrtReal, hdet p, csqrtReal_of_nonpos (by norm_num)]
      simp
    simp_rw [hval, MeasureTheory.setIntegral_const, Measure.real, volume_unitSquare,
      ENNReal.toReal_one, one_smul, Complex.I_im]
    exact one_ne_zero

/-! ### Affine Planar Rectangles, Reparametrization, and Section 2 Boost Contrast -/

theorem wickGramDet_affinePlanar (a v₁ v₂ : Spacetime) (p : EuclideanSpace ℝ (Fin 2)) :
    wickGramDet (fun q : EuclideanSpace ℝ (Fin 2) ↦ a + q 0 • v₁ + q 1 • v₂) p =
      minkowskiInner v₁ v₁ * minkowskiInner v₂ v₂ - minkowskiInner v₁ v₂ ^ 2 := by
  rw [wickGramDet_def, paramD1_affinePlanar, paramD2_affinePlanar]

theorem wickAbsIntegral_affinePlanar (a v₁ v₂ : Spacetime) :
    wickAbsIntegral (fun q : EuclideanSpace ℝ (Fin 2) ↦ a + q 0 • v₁ + q 1 • v₂) =
      Real.sqrt |minkowskiInner v₁ v₁ * minkowskiInner v₂ v₂ - minkowskiInner v₁ v₂ ^ 2| := by
  simp only [wickAbsIntegral_def, wickIntegrand_eq_csqrtReal, wickGramDet_affinePlanar,
    norm_csqrtReal, MeasureTheory.setIntegral_const, Measure.real, volume_unitSquare,
    ENNReal.toReal_one, smul_eq_mul, one_mul]

theorem wickComplexIntegral_affinePlanar (a v₁ v₂ : Spacetime)
    (hne : minkowskiInner v₁ v₁ * minkowskiInner v₂ v₂ - minkowskiInner v₁ v₂ ^ 2 ≠ 0) :
    wickComplexIntegral (fun q : EuclideanSpace ℝ (Fin 2) ↦ a + q 0 • v₁ + q 1 • v₂) =
      csqrtReal (minkowskiInner v₁ v₁ * minkowskiInner v₂ v₂ - minkowskiInner v₁ v₂ ^ 2) := by
  let σ : EuclideanSpace ℝ (Fin 2) → Spacetime := fun q ↦ a + q 0 • v₁ + q 1 • v₂
  have hd1c : ContinuousOn (paramD1 σ) unitSquare := by
    have h1 : paramD1 σ = fun _ ↦ v₁ := funext (paramD1_affinePlanar a v₁ v₂)
    rw [h1]; exact continuousOn_const
  have hd2c : ContinuousOn (paramD2 σ) unitSquare := by
    have h2 : paramD2 σ = fun _ ↦ v₂ := funext (paramD2_affinePlanar a v₁ v₂)
    rw [h2]; exact continuousOn_const
  have hint := integrableOn_wickTerms_of_continuousOn hd1c hd2c
    (fun p _ ↦ by rw [wickGramDet_affinePlanar]; exact hne)
  rw [wickComplexIntegral_eq_integral_wickIntegrand hint]
  have hconst : ∀ p, wickIntegrand σ p =
      csqrtReal (minkowskiInner v₁ v₁ * minkowskiInner v₂ v₂ - minkowskiInner v₁ v₂ ^ 2) :=
    fun p ↦ by rw [wickIntegrand_eq_csqrtReal, wickGramDet_affinePlanar]
  simp_rw [hconst, MeasureTheory.setIntegral_const, Measure.real, volume_unitSquare,
    ENNReal.toReal_one, one_smul]

private theorem minkowskiInner_linear_comb (v₁ v₂ : Spacetime) (s t : ℝ) :
    minkowskiInner (s • v₁ + t • v₂) (s • v₁ + t • v₂) =
      s ^ 2 * minkowskiInner v₁ v₁ + 2 * s * t * minkowskiInner v₁ v₂ +
        t ^ 2 * minkowskiInner v₂ v₂ := by
  simp only [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_smul_left,
    minkowskiInner_smul_right]
  rw [minkowskiInner_comm v₂ v₁]
  ring

private theorem minkowskiGramDet_bilin_change (v₁ v₂ : Spacetime) (a b c d : ℝ) :
    let u := a • v₁ + b • v₂
    let w := c • v₁ + d • v₂
    minkowskiInner u u * minkowskiInner w w - minkowskiInner u w ^ 2 =
      (a * d - b * c) ^ 2 *
        (minkowskiInner v₁ v₁ * minkowskiInner v₂ v₂ - minkowskiInner v₁ v₂ ^ 2) := by
  intro u w
  simp only [u, w, minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_smul_left,
    minkowskiInner_smul_right]
  rw [minkowskiInner_comm v₂ v₁]
  ring

private theorem linearIndependent_fin2_comb_ne_zero {v₁ v₂ : Spacetime}
    (hli : LinearIndependent ℝ ![v₁, v₂]) {s t : ℝ} (hne : s ≠ 0 ∨ t ≠ 0) :
    s • v₁ + t • v₂ ≠ 0 := by
  intro h
  have hsum : ∑ i : Fin 2, (![s, t] i) • (![v₁, v₂] i) = 0 := by
    simpa [Fin.sum_univ_two] using h
  have hzero := (Fintype.linearIndependent_iff.mp hli) ![s, t] hsum
  rcases hne with hs | ht
  · exact hs (hzero 0)
  · exact ht (hzero 1)

/-- On any two-dimensional space-like plane spanned by linearly independent vectors `v₁, v₂`,
the Minkowski Gram determinant is strictly positive. -/
theorem minkowskiGramDet_pos_of_isSpacelikePlane {v₁ v₂ : Spacetime}
    (hli : LinearIndependent ℝ ![v₁, v₂])
    (hsp : IsSpacelikePlane (Submodule.span ℝ {v₁, v₂})) :
    0 < minkowskiInner v₁ v₁ * minkowskiInner v₂ v₂ - minkowskiInner v₁ v₂ ^ 2 := by
  have hall := (isSpacelikePlane_iff _).mp hsp |>.2
  have hv₁_mem : v₁ ∈ Submodule.span ℝ ({v₁, v₂} : Set Spacetime) :=
    Submodule.subset_span (Set.mem_insert v₁ {v₂})
  have hv₂_mem : v₂ ∈ Submodule.span ℝ ({v₁, v₂} : Set Spacetime) :=
    Submodule.subset_span (Set.mem_insert_of_mem v₁ (Set.mem_singleton v₂))
  have hv₁_ne : v₁ ≠ 0 := by
    simpa using linearIndependent_fin2_comb_ne_zero hli (s := 1) (t := 0) (Or.inl one_ne_zero)
  have hv₁_pos : 0 < minkowskiInner v₁ v₁ := (isSpacelikeVec_iff v₁).mp (hall v₁ hv₁_mem hv₁_ne)
  let s : ℝ := -minkowskiInner v₁ v₂
  let t : ℝ := minkowskiInner v₁ v₁
  have ht_ne : t ≠ 0 := hv₁_pos.ne'
  let w : Spacetime := s • v₁ + t • v₂
  have hw_mem : w ∈ Submodule.span ℝ ({v₁, v₂} : Set Spacetime) :=
    Submodule.add_mem _ (Submodule.smul_mem _ s hv₁_mem) (Submodule.smul_mem _ t hv₂_mem)
  have hw_ne : w ≠ 0 := linearIndependent_fin2_comb_ne_zero hli (Or.inr ht_ne)
  have hw_pos : 0 < minkowskiInner w w := (isSpacelikeVec_iff w).mp (hall w hw_mem hw_ne)
  have hw_eq : minkowskiInner w w =
      minkowskiInner v₁ v₁ *
        (minkowskiInner v₁ v₁ * minkowskiInner v₂ v₂ - minkowskiInner v₁ v₂ ^ 2) := by
    dsimp only [w, s, t]
    rw [minkowskiInner_linear_comb]
    ring
  rw [hw_eq] at hw_pos
  exact pos_of_mul_pos_right hw_pos hv₁_pos.le

private theorem isSpacelikeVec_of_orth_isTimelikeVec {u w : Spacetime}
    (hu : IsTimelikeVec u) (hw : w ≠ 0) (huw : minkowskiInner u w = 0) :
    IsSpacelikeVec w := by
  rw [isTimelikeVec_iff, minkowskiInner_self_eq] at hu
  rw [isSpacelikeVec_iff, minkowskiInner_self_eq]
  have hu0_ne : u 0 ≠ 0 := by
    intro h0
    rw [h0, sq, mul_zero, neg_zero, zero_add] at hu
    linarith [sq_nonneg ‖spatialPart u‖]
  have hprod : u 0 * w 0 = ⟪spatialPart u, spatialPart w⟫ := by
    have h0 := huw
    rw [minkowskiInner_def] at h0
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [spatialPart_apply, star_trivial]
    change u 0 * w 0 = w 1 * u 1 + w 2 * u 2 + w 3 * u 3
    linarith
  have hcs : (u 0 * w 0) ^ 2 ≤ ‖spatialPart u‖ ^ 2 * ‖spatialPart w‖ ^ 2 := by
    rw [hprod]
    calc ⟪spatialPart u, spatialPart w⟫ ^ 2
        = |⟪spatialPart u, spatialPart w⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖spatialPart u‖ * ‖spatialPart w‖) ^ 2 := by
          have h := abs_real_inner_le_norm (spatialPart u) (spatialPart w)
          nlinarith [abs_nonneg ⟪spatialPart u, spatialPart w⟫, norm_nonneg (spatialPart u),
            norm_nonneg (spatialPart w)]
      _ = ‖spatialPart u‖ ^ 2 * ‖spatialPart w‖ ^ 2 := by ring
  by_cases hw0 : w 0 = 0
  · have hsp : 0 < ‖spatialPart w‖ ^ 2 := by
      have hn := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw)
      rwa [normSq_spacetime, hw0, sq, mul_zero, zero_add] at hn
    rw [hw0]
    simp [hsp]
  · have hw0_pos : 0 < w 0 ^ 2 := sq_pos_of_ne_zero hw0
    have hu_lt : ‖spatialPart u‖ ^ 2 < u 0 ^ 2 := by linarith
    have hspu_pos : 0 < ‖spatialPart u‖ ^ 2 := by
      by_contra hle
      have h0 : ‖spatialPart u‖ ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
      rw [h0, zero_mul] at hcs
      have hprod0 : u 0 * w 0 = 0 := sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
      exact (mul_ne_zero hu0_ne hw0) hprod0
    have hstrict : ‖spatialPart u‖ ^ 2 * w 0 ^ 2 < ‖spatialPart u‖ ^ 2 * ‖spatialPart w‖ ^ 2 := by
      have h1 : ‖spatialPart u‖ ^ 2 * w 0 ^ 2 < u 0 ^ 2 * w 0 ^ 2 :=
        mul_lt_mul_of_pos_right hu_lt hw0_pos
      have h2 : u 0 ^ 2 * w 0 ^ 2 ≤ ‖spatialPart u‖ ^ 2 * ‖spatialPart w‖ ^ 2 := by
        calc u 0 ^ 2 * w 0 ^ 2 = (u 0 * w 0) ^ 2 := by ring
          _ ≤ ‖spatialPart u‖ ^ 2 * ‖spatialPart w‖ ^ 2 := hcs
      exact lt_of_lt_of_le h1 h2
    have hw_lt : w 0 ^ 2 < ‖spatialPart w‖ ^ 2 :=
      lt_of_mul_lt_mul_left hstrict (sq_nonneg _)
    linarith

/-- On any two-dimensional time-like plane spanned by linearly independent vectors `v₁, v₂`,
the Minkowski Gram determinant is strictly negative. -/
theorem minkowskiGramDet_neg_of_isTimelikePlane {v₁ v₂ : Spacetime}
    (hli : LinearIndependent ℝ ![v₁, v₂])
    (htl : IsTimelikePlane (Submodule.span ℝ {v₁, v₂})) :
    minkowskiInner v₁ v₁ * minkowskiInner v₂ v₂ - minkowskiInner v₁ v₂ ^ 2 < 0 := by
  obtain ⟨u, hu_mem, hu_tl⟩ := (isTimelikePlane_iff _).mp htl
  have hspan_eq : Submodule.span ℝ ({v₁, v₂} : Set Spacetime) =
      Submodule.span ℝ (Set.range ![v₁, v₂]) := by
    congr 1
    ext x
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
  rw [hspan_eq, Submodule.mem_span_range_iff_exists_fun] at hu_mem
  obtain ⟨c, hc⟩ := hu_mem
  let a : ℝ := c 0
  let b : ℝ := c 1
  have hu_eq : u = a • v₁ + b • v₂ := by
    simpa [a, b, Fin.sum_univ_two] using hc.symm
  have hu_neg : minkowskiInner u u < 0 := (isTimelikeVec_iff u).mp hu_tl
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, minkowskiInner_zero_left] at hu_neg
    exact lt_irrefl 0 hu_neg
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hu_ne
    rw [hu_eq, h0.1, h0.2, zero_smul, zero_smul, add_zero]
  have hdet_aux : ∀ (x₀ y₀ : ℝ), a * y₀ - b * x₀ ≠ 0 →
      minkowskiInner v₁ v₁ * minkowskiInner v₂ v₂ - minkowskiInner v₁ v₂ ^ 2 < 0 := by
    intro x₀ y₀ hdet_ne
    let v' : Spacetime := x₀ • v₁ + y₀ • v₂
    let k : ℝ := minkowskiInner u v' / minkowskiInner u u
    let w : Spacetime := v' - k • u
    have hw_comb : w = (x₀ - k * a) • v₁ + (y₀ - k * b) • v₂ := by
      dsimp only [w, v']
      rw [hu_eq]
      module
    have hcoeff_det : a * (y₀ - k * b) - b * (x₀ - k * a) = a * y₀ - b * x₀ := by ring
    have hcomb_ne : x₀ - k * a ≠ 0 ∨ y₀ - k * b ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hdet_ne
      rw [← hcoeff_det, h0.1, h0.2, mul_zero, mul_zero, sub_zero]
    have hw_ne : w ≠ 0 := by
      rw [hw_comb]
      exact linearIndependent_fin2_comb_ne_zero hli hcomb_ne
    have huw : minkowskiInner u w = 0 := by
      dsimp only [w, k]
      rw [minkowskiInner_sub_right, minkowskiInner_smul_right,
        div_mul_cancel₀ _ hu_neg.ne, sub_self]
    have hw_pos : 0 < minkowskiInner w w :=
      (isSpacelikeVec_iff w).mp (isSpacelikeVec_of_orth_isTimelikeVec hu_tl hw_ne huw)
    have hgram_uw : minkowskiInner u u * minkowskiInner w w - minkowskiInner u w ^ 2 < 0 := by
      rw [huw]
      nlinarith
    have hchg := minkowskiGramDet_bilin_change v₁ v₂ a b (x₀ - k * a) (y₀ - k * b)
    dsimp only at hchg
    rw [← hu_eq, ← hw_comb, hcoeff_det] at hchg
    rw [hchg] at hgram_uw
    have hsq_pos : 0 < (a * y₀ - b * x₀) ^ 2 := sq_pos_of_ne_zero hdet_ne
    exact neg_of_mul_neg_right hgram_uw hsq_pos.le
  rcases hab with ha | hb
  · exact hdet_aux 0 1 (by simpa using ha)
  · exact hdet_aux 1 0 (by simpa using neg_ne_zero.mpr hb)

/-- On any two-dimensional space-like or time-like plane spanned by `v₁, v₂`, the Minkowski
Gram determinant is non-zero. -/
theorem minkowskiGramDet_ne_zero_of_planar {v₁ v₂ : Spacetime}
    (hli : LinearIndependent ℝ ![v₁, v₂])
    (hplane : IsSpacelikePlane (Submodule.span ℝ {v₁, v₂}) ∨
      IsTimelikePlane (Submodule.span ℝ {v₁, v₂})) :
    minkowskiInner v₁ v₁ * minkowskiInner v₂ v₂ - minkowskiInner v₁ v₂ ^ 2 ≠ 0 := by
  rcases hplane with hsp | htl
  · exact (minkowskiGramDet_pos_of_isSpacelikePlane hli hsp).ne'
  · exact (minkowskiGramDet_neg_of_isTimelikePlane hli htl).ne

/-- Lorentz invariance of $\int_S d\acute{\rho}$ on any non-null affine planar rectangle. -/
theorem wickComplexIntegral_lorentz_invariant_affinePlanar (a v₁ v₂ : Spacetime)
    (Λ : LorentzGroup4)
    (hne : minkowskiInner v₁ v₁ * minkowskiInner v₂ v₂ - minkowskiInner v₁ v₂ ^ 2 ≠ 0) :
    wickComplexIntegral (fun q : EuclideanSpace ℝ (Fin 2) ↦
        (Λ : Spacetime ≃L[ℝ] Spacetime) (a + q 0 • v₁ + q 1 • v₂)) =
      wickComplexIntegral (fun q : EuclideanSpace ℝ (Fin 2) ↦ a + q 0 • v₁ + q 1 • v₂) := by
  let L := (Λ : Spacetime ≃L[ℝ] Spacetime)
  have hL : ∀ x y : Spacetime, minkowskiInner (L x) (L y) = minkowskiInner x y := Λ.2
  have heq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ L (a + q 0 • v₁ + q 1 • v₂)) =
      fun q ↦ L a + q 0 • L v₁ + q 1 • L v₂ := by
    funext q
    simp [L.map_add, L.map_smul]
  have hne' : minkowskiInner (L v₁) (L v₁) * minkowskiInner (L v₂) (L v₂) -
      minkowskiInner (L v₁) (L v₂) ^ 2 ≠ 0 := by
    simpa [hL] using hne
  change wickComplexIntegral (fun q ↦ L (a + q 0 • v₁ + q 1 • v₂)) = _
  rw [heq, wickComplexIntegral_affinePlanar _ _ _ hne',
    wickComplexIntegral_affinePlanar _ _ _ hne, hL v₁ v₁, hL v₂ v₂, hL v₁ v₂]

/-- Lemma `l.b.1` (`main.tex:644-646`) for any compact space-like or time-like planar rectangular
surface `affineRectParam a v₁ v₂`, requiring no separate $C^1$ or non-nullness hypotheses. -/
theorem wickComplexIntegral_lorentz_invariant_planar (a v₁ v₂ : Spacetime) (Λ : LorentzGroup4)
    (hli : LinearIndependent ℝ ![v₁, v₂])
    (hplane : IsSpacelikePlane (Submodule.span ℝ {v₁, v₂}) ∨
      IsTimelikePlane (Submodule.span ℝ {v₁, v₂})) :
    wickComplexIntegral (fun q ↦ (Λ : Spacetime ≃L[ℝ] Spacetime) (affineRectParam a v₁ v₂ q)) =
      wickComplexIntegral (affineRectParam a v₁ v₂) := by
  simp_rw [affineRectParam_def]
  exact wickComplexIntegral_lorentz_invariant_affinePlanar a v₁ v₂ Λ
    (minkowskiGramDet_ne_zero_of_planar hli hplane)

/-- Lemma `l.b.1` (`main.tex:644-646`) for any canonical space-like (`|b⁰| < |b²|`) or time-like
(`|b²| < |b⁰|`) rectangular surface `canonRectParam a b0 b2 b3` with `b3 ≠ 0`. -/
theorem wickComplexIntegral_lorentz_invariant_canonRect (a : Spacetime) {b0 b2 b3 : ℝ}
    (hb3 : b3 ≠ 0) (h : |b0| < |b2| ∨ |b2| < |b0|) (Λ : LorentzGroup4) :
    wickComplexIntegral (fun q ↦ (Λ : Spacetime ≃L[ℝ] Spacetime) (canonRectParam a b0 b2 b3 q)) =
      wickComplexIntegral (canonRectParam a b0 b2 b3) := by
  simp_rw [canonRectParam_def, affineRectParam_def]
  refine wickComplexIntegral_lorentz_invariant_affinePlanar a (b0 • e₀ + b2 • e₂) (b3 • e₃) Λ ?_
  have h0 : minkowskiInner (b0 • e₀ + b2 • e₂) (b0 • e₀ + b2 • e₂) = b2 ^ 2 - b0 ^ 2 := by
    simp [minkowskiInner_def]; ring
  have h1 : minkowskiInner (b3 • e₃) (b3 • e₃) = b3 ^ 2 := by
    simp [minkowskiInner_def]; ring
  have h01 : minkowskiInner (b0 • e₀ + b2 • e₂) (b3 • e₃) = 0 := by
    simp [minkowskiInner_def]
  rw [h0, h1, h01]
  have hb3_sq : b3 ^ 2 ≠ 0 := pow_ne_zero 2 hb3
  have hdiff : b2 ^ 2 - b0 ^ 2 ≠ 0 := by
    rcases h with hsp | htl
    · exact (sub_pos.mpr (sq_lt_sq.mpr hsp)).ne'
    · exact (sub_neg.mpr (sq_lt_sq.mpr htl)).ne
  simpa using mul_ne_zero hdiff hb3_sq

/-- Reparametrization formula for the Minkowski Gram determinant under composition with
$\varphi : \mathbb{R}^2 \to \mathbb{R}^2$. -/
theorem wickGramDet_comp {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : DifferentiableAt ℝ φ p) (hσ : DifferentiableAt ℝ σ (φ p)) :
    wickGramDet (σ ∘ φ) p = (fderiv ℝ φ p).det ^ 2 * wickGramDet σ (φ p) := by
  let A := fderiv ℝ φ p
  have hvec (w : EuclideanSpace ℝ (Fin 2)) :
      w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  have hf : fderiv ℝ (σ ∘ φ) p = (fderiv ℝ σ (φ p)).comp A := fderiv_comp p hσ hφ
  have hd1 : paramD1 (σ ∘ φ) p =
      A (EuclideanSpace.single 0 1) 0 • paramD1 σ (φ p) +
        A (EuclideanSpace.single 0 1) 1 • paramD2 σ (φ p) := by
    rw [paramD1_def, hf, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [hvec (A (EuclideanSpace.single 0 1))]
    rw [map_add, map_smul, map_smul, ← paramD1_def, ← paramD2_def]
  have hd2 : paramD2 (σ ∘ φ) p =
      A (EuclideanSpace.single 1 1) 0 • paramD1 σ (φ p) +
        A (EuclideanSpace.single 1 1) 1 • paramD2 σ (φ p) := by
    rw [paramD2_def, hf, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [hvec (A (EuclideanSpace.single 1 1))]
    rw [map_add, map_smul, map_smul, ← paramD1_def, ← paramD2_def]
  let b₂ : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb₂ (i : Fin 2) : b₂ i = EuclideanSpace.single i 1 := by
    simp [b₂, EuclideanSpace.single]
  have hdet : A.det =
      A (EuclideanSpace.single 0 1) 0 * A (EuclideanSpace.single 1 1) 1 -
        A (EuclideanSpace.single 1 1) 0 * A (EuclideanSpace.single 0 1) 1 := by
    change LinearMap.det A.toLinearMap = _
    rw [← LinearMap.det_toMatrix b₂ A.toLinearMap, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hb₂, b₂]
  rw [wickGramDet_def, hd1, hd2]
  simp only [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_smul_left,
    minkowskiInner_smul_right]
  rw [minkowskiInner_comm (paramD2 σ (φ p)) (paramD1 σ (φ p)), wickGramDet_def, hdet]
  ring

/-- Pointwise Euclidean norm transformation of `wickIntegrand` under composition
$\sigma \circ \varphi$. -/
theorem norm_wickIntegrand_comp {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : DifferentiableAt ℝ φ p) (hσ : DifferentiableAt ℝ σ (φ p)) :
    ‖wickIntegrand (σ ∘ φ) p‖ = |(fderiv ℝ φ p).det| * ‖wickIntegrand σ (φ p)‖ := by
  rw [wickIntegrand_eq_csqrtReal, wickIntegrand_eq_csqrtReal, wickGramDet_comp hφ hσ,
    csqrtReal_sq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)]

/-- Weighted reparametrization invariance for integrals against `‖wickIntegrand σ p‖`. -/
theorem setIntegral_norm_wickIntegrand_reparam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h : Spacetime → E) (hinj : Set.InjOn φ unitSquare) (himg : φ '' unitSquare = unitSquare)
    (hφ : ∀ p ∈ unitSquare, DifferentiableAt ℝ φ p)
    (hσ : ∀ p ∈ unitSquare, DifferentiableAt ℝ σ (φ p)) :
    (∫ p in unitSquare, ‖wickIntegrand (σ ∘ φ) p‖ • h ((σ ∘ φ) p)) =
      ∫ p in unitSquare, ‖wickIntegrand σ p‖ • h (σ p) := by
  have hf' : ∀ p ∈ unitSquare, HasFDerivWithinAt φ (fderiv ℝ φ p) unitSquare p :=
    fun p hp ↦ (hφ p hp).hasFDerivAt.hasFDerivWithinAt
  have heq : Set.EqOn (fun p ↦ ‖wickIntegrand (σ ∘ φ) p‖ • h ((σ ∘ φ) p))
      (fun p ↦ |(fderiv ℝ φ p).det| • (‖wickIntegrand σ (φ p)‖ • h (σ (φ p)))) unitSquare := by
    intro p hp
    dsimp only [Function.comp_apply]
    rw [norm_wickIntegrand_comp (hφ p hp) (hσ p hp), smul_smul]
  conv_rhs =>
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      measurableSet_unitSquare hf' hinj (fun q ↦ ‖wickIntegrand σ q‖ • h (σ q))]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_unitSquare heq

/-- Reparametrization invariance of $\int_S d|\acute{\rho}|$ under regular diffeomorphic
reparametrizations $\varphi$ of $[0, 1]^2$. -/
theorem wickAbsIntegral_reparam {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hinj : Set.InjOn φ unitSquare) (himg : φ '' unitSquare = unitSquare)
    (hφ : ∀ p ∈ unitSquare, DifferentiableAt ℝ φ p)
    (hσ : ∀ p ∈ unitSquare, DifferentiableAt ℝ σ (φ p)) :
    wickAbsIntegral (σ ∘ φ) = wickAbsIntegral σ := by
  rw [wickAbsIntegral_def, wickAbsIntegral_def]
  simpa only [smul_eq_mul, mul_one] using
    setIntegral_norm_wickIntegrand_reparam (fun _ : Spacetime ↦ (1 : ℝ)) hinj himg hφ hσ

/-- Section 2 motivation (`L136-138`): Euclidean area of the unit square in the $x^0$-$x^1$ plane
equals $1$. -/
theorem surfaceAreaIntegral_unitTimeSpaceRect :
    surfaceAreaIntegral (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 • e₀ + p 1 • e₁) = 1 := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 • e₀ + p 1 • e₁) =
      fun p ↦ 0 + p 0 • ((1 : ℝ) • stdBasis 0) + p 1 • ((1 : ℝ) • stdBasis 1) := by
    ext p i; simp [e₀_def, e₁_def]
  rw [heq, surfaceAreaIntegral_coordPlaneRect 0 (by decide : (0 : Fin 4) ≠ 1) 1 1]
  norm_num

private theorem inner_spacetime_expand (u w : Spacetime) :
    ⟪u, w⟫ = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp; ring

/-- Section 2 motivation (`L136`): boosting the $x^0$-$x^1$ unit square in the $x^1$-direction
preserves its Euclidean area (equal to $1$). -/
theorem surfaceAreaIntegral_boostX1_unitTimeSpaceRect (ζ : ℝ) :
    surfaceAreaIntegral (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ((boostX1 ζ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) (p 0 • e₀ + p 1 • e₁)) =
      1 := by
  let v₁ : Spacetime := Real.cosh ζ • e₀ + Real.sinh ζ • e₁
  let v₂ : Spacetime := Real.sinh ζ • e₀ + Real.cosh ζ • e₁
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ((boostX1 ζ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) (p 0 • e₀ + p 1 • e₁)) =
      fun p ↦ 0 + p 0 • v₁ + p 1 • v₂ := by
    ext p i
    rw [boostX1_apply]
    fin_cases i <;> simp [v₁, v₂] <;> ring
  rw [heq, surfaceAreaIntegral_affinePlanar]
  have hsq : ‖exteriorPower.ιMulti ℝ 2 ![v₁, v₂]‖ ^ 2 = 1 := by
    rw [exteriorPower.norm_ιMulti_sq, Matrix.det_fin_two]
    simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_spacetime_expand, v₁, v₂]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀_apply, e₁_apply, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero, show (2 : Fin 4) ≠ 0 from by decide,
      show (2 : Fin 4) ≠ 1 from by decide, show (3 : Fin 4) ≠ 0 from by decide,
      show (3 : Fin 4) ≠ 1 from by decide, mul_one, mul_zero, add_zero, zero_add]
    have hid :
        (Real.cosh ζ * Real.cosh ζ + Real.sinh ζ * Real.sinh ζ) *
            (Real.sinh ζ * Real.sinh ζ + Real.cosh ζ * Real.cosh ζ) -
          (Real.cosh ζ * Real.sinh ζ + Real.sinh ζ * Real.cosh ζ) *
            (Real.sinh ζ * Real.cosh ζ + Real.cosh ζ * Real.sinh ζ) =
          (Real.cosh ζ ^ 2 - Real.sinh ζ ^ 2) ^ 2 := by ring
    rw [hid, Real.cosh_sq_sub_sinh_sq, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-- Section 2 motivation (`L138`): boosting the $x^0$-$x^1$ unit square in the transverse
$x^2$-direction changes its Euclidean area to $\sqrt{\cosh^2 \zeta + \sinh^2 \zeta}$. -/
theorem surfaceAreaIntegral_boostX2_unitTimeSpaceRect (ζ : ℝ) :
    surfaceAreaIntegral (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ((boostX2 ζ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) (p 0 • e₀ + p 1 • e₁)) =
      Real.sqrt (Real.cosh ζ ^ 2 + Real.sinh ζ ^ 2) := by
  let v₁ : Spacetime := Real.cosh ζ • e₀ + Real.sinh ζ • e₂
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ((boostX2 ζ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) (p 0 • e₀ + p 1 • e₁)) =
      fun p ↦ 0 + p 0 • v₁ + p 1 • e₁ := by
    ext p i
    rw [boostX2_apply]
    fin_cases i <;> simp [v₁] <;> ring
  rw [heq, surfaceAreaIntegral_affinePlanar]
  have hsq : ‖exteriorPower.ιMulti ℝ 2 ![v₁, e₁]‖ ^ 2 = Real.cosh ζ ^ 2 + Real.sinh ζ ^ 2 := by
    rw [exteriorPower.norm_ιMulti_sq, Matrix.det_fin_two]
    simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_spacetime_expand, v₁]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀_apply, e₁_apply, e₂_apply,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, show (0 : Fin 4) ≠ 2 from by decide,
      show (1 : Fin 4) ≠ 2 from by decide, show (2 : Fin 4) ≠ 0 from by decide,
      show (2 : Fin 4) ≠ 1 from by decide, show (3 : Fin 4) ≠ 0 from by decide,
      show (3 : Fin 4) ≠ 1 from by decide, show (3 : Fin 4) ≠ 2 from by decide,
      mul_one, mul_zero, add_zero, zero_add]
    ring
  have hnn : 0 ≤ Real.cosh ζ ^ 2 + Real.sinh ζ ^ 2 := by positivity
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (hsq.trans (Real.sq_sqrt hnn).symm)

theorem one_lt_surfaceAreaIntegral_boostX2_of_ne_zero {ζ : ℝ} (hζ : ζ ≠ 0) :
    1 < surfaceAreaIntegral (fun p : EuclideanSpace ℝ (Fin 2) ↦
      ((boostX2 ζ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) (p 0 • e₀ + p 1 • e₁)) := by
  rw [surfaceAreaIntegral_boostX2_unitTimeSpaceRect]
  have hsh : 0 < Real.sinh ζ ^ 2 := sq_pos_of_ne_zero (Real.sinh_ne_zero.mpr hζ)
  have hch : 1 ≤ Real.cosh ζ ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq ζ, sq_nonneg (Real.sinh ζ)]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- Unlike Euclidean area, the Wick-rotated modulus integral $\int_S d|\acute{\rho}|$ equals $1$
both before and after boosting in either the $x^1$- or $x^2$-direction. -/
theorem wickAbsIntegral_unitTimeSpaceRect :
    wickAbsIntegral (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 • e₀ + p 1 • e₁) = 1 := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 • e₀ + p 1 • e₁) =
      fun p ↦ 0 + p 0 • e₀ + p 1 • e₁ := by ext p i; simp
  rw [heq, wickAbsIntegral_affinePlanar, minkowskiInner_e₀_self, minkowskiInner_e₁_self]
  have h01 : minkowskiInner e₀ e₁ = 0 := by simp [minkowskiInner_def]
  rw [h01]; norm_num

theorem wickAbsIntegral_boostX1_unitTimeSpaceRect (ζ : ℝ) :
    wickAbsIntegral (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ((boostX1 ζ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) (p 0 • e₀ + p 1 • e₁)) =
      1 := by
  rw [wickAbsIntegral_lorentz_invariant, wickAbsIntegral_unitTimeSpaceRect]

theorem wickAbsIntegral_boostX2_unitTimeSpaceRect (ζ : ℝ) :
    wickAbsIntegral (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ((boostX2 ζ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) (p 0 • e₀ + p 1 • e₁)) =
      1 := by
  rw [wickAbsIntegral_lorentz_invariant, wickAbsIntegral_unitTimeSpaceRect]

end Papers.arxiv_2303_00156

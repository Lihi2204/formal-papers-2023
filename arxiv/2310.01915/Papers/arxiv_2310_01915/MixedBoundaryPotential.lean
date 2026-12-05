module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Sattin, L. Salasnich, "Revisiting the
   Toda-Brumer-Duff criterion for order-chaos transition in dynamical systems", arXiv:2310.01915
   (v1), https://arxiv.org/abs/2310.01915, DOI: https://doi.org/10.1016/j.physd.2024.134067.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01915.HamiltonianVariational
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Mixed Convex-Concave Potential (`Eq:11`), Integrable Limit, and Non-Convex Contours

Formalizes Subsection 3.3 (`Eq:11`, `fig:4`, `fig:5`) of F. Sattin and L. Salasnich,
*Revisiting the Toda-Brumer-Duff criterion for order-chaos transition in dynamical systems*
(`arXiv:2310.01915v1`, `toda5.tex:331--353`):
$V(a; x, y) = \frac{1}{2}(x^2 - y^2) + a \exp(x^2 + y^2)$.

## Main declarations

- `mixedBoundaryPot`, `mixedBoundaryGrad`, `mixedBoundaryHess`: potential (`Eq:11`), gradient,
  and symmetric Hessian (`hasFDerivAt_mixedBoundaryPot`, `hasFDerivAt_mixedBoundaryGrad`).
- `mixedBoundary_decoupledEnergy`, `mixedBoundary_aZero_poissonBracket_eq_zero`,
  `mixedBoundary_aZero_exponential_trajectory`, `mixedBoundary_aZero_displacement_exponential`:
  integrability and exponential $y$-mode growth at $a = 0$.
- `mixedBoundaryPot_coercive`, `mixedBoundaryPot_sublevel_isCompact`,
  `mechanicalHamiltonian_mixedBoundary_compact`: coercivity and sublevel compactness ($a > 0$).
- `mixedBoundaryHess_zero_indefinite`, `mixedBoundaryHess_posDef_of_gt`,
  `mixedBoundaryHess_outer_posDef_sample`: indefinite origin and positive-definite outer region.
- `mixedBoundaryPot_sublevel_not_convex`, `mixedBoundaryPot_sublevel_not_convex_sample`,
  `mixedBoundary_poincareSection_sample_nonempty`: sublevel non-convexity and `fig:4` section.
-/

namespace Papers.arxiv_2310_01915

open scoped InnerProductSpace Matrix

public section

/-! ### Potential, gradient, and Hessian (`Eq:11`) -/

/-- Mixed convex-concave potential $V(a; x, y) = \frac{1}{2}(x^2 - y^2) + a \exp(x^2 + y^2)$
(`Eq:11`). -/
noncomputable def mixedBoundaryPot (a : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (q 0 ^ 2 - q 1 ^ 2) + a * Real.exp (q 0 ^ 2 + q 1 ^ 2)

theorem mixedBoundaryPot_def (a : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    mixedBoundaryPot a q =
      (1 / 2 : ℝ) * (q 0 ^ 2 - q 1 ^ 2) + a * Real.exp (q 0 ^ 2 + q 1 ^ 2) := by rfl

@[simp]
theorem mixedBoundaryPot_apply_toLp (a x y : ℝ) :
    mixedBoundaryPot a (WithLp.toLp 2 ![x, y]) =
      (1 / 2 : ℝ) * (x ^ 2 - y ^ 2) + a * Real.exp (x ^ 2 + y ^ 2) := by
  simp [mixedBoundaryPot]

theorem continuous_mixedBoundaryPot (a : ℝ) : Continuous (mixedBoundaryPot a) := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact (((h0.pow 2).sub (h1.pow 2)).const_mul (1 / 2 : ℝ)).add
    ((Real.continuous_exp.comp ((h0.pow 2).add (h1.pow 2))).const_mul a)

/-- Gradient $\nabla V(a; x, y)$ of `mixedBoundaryPot a`. -/
noncomputable def mixedBoundaryGrad (a : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![q 0 * (1 + 2 * a * Real.exp (q 0 ^ 2 + q 1 ^ 2)),
      q 1 * (-1 + 2 * a * Real.exp (q 0 ^ 2 + q 1 ^ 2))]

theorem mixedBoundaryGrad_def (a : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    mixedBoundaryGrad a q = WithLp.toLp 2
      ![q 0 * (1 + 2 * a * Real.exp (q 0 ^ 2 + q 1 ^ 2)),
        q 1 * (-1 + 2 * a * Real.exp (q 0 ^ 2 + q 1 ^ 2))] := by rfl

@[simp]
theorem mixedBoundaryGrad_apply_zero (a : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    mixedBoundaryGrad a q 0 = q 0 * (1 + 2 * a * Real.exp (q 0 ^ 2 + q 1 ^ 2)) := by rfl

@[simp]
theorem mixedBoundaryGrad_apply_one (a : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    mixedBoundaryGrad a q 1 = q 1 * (-1 + 2 * a * Real.exp (q 0 ^ 2 + q 1 ^ 2)) := by rfl

/-- Hessian matrix $\nabla^2 V(a; x, y)$ of `mixedBoundaryPot a`. -/
noncomputable def mixedBoundaryHess (a : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![1 + 2 * a * (1 + 2 * q 0 ^ 2) * Real.exp (q 0 ^ 2 + q 1 ^ 2),
        4 * a * q 0 * q 1 * Real.exp (q 0 ^ 2 + q 1 ^ 2)],
      ![4 * a * q 0 * q 1 * Real.exp (q 0 ^ 2 + q 1 ^ 2),
        -1 + 2 * a * (1 + 2 * q 1 ^ 2) * Real.exp (q 0 ^ 2 + q 1 ^ 2)]]

theorem mixedBoundaryHess_def (a : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    mixedBoundaryHess a q = Matrix.of
      ![![1 + 2 * a * (1 + 2 * q 0 ^ 2) * Real.exp (q 0 ^ 2 + q 1 ^ 2),
          4 * a * q 0 * q 1 * Real.exp (q 0 ^ 2 + q 1 ^ 2)],
        ![4 * a * q 0 * q 1 * Real.exp (q 0 ^ 2 + q 1 ^ 2),
          -1 + 2 * a * (1 + 2 * q 1 ^ 2) * Real.exp (q 0 ^ 2 + q 1 ^ 2)]] := by rfl

@[simp]
theorem mixedBoundaryHess_apply_zero_zero (a : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    mixedBoundaryHess a q 0 0 =
      1 + 2 * a * (1 + 2 * q 0 ^ 2) * Real.exp (q 0 ^ 2 + q 1 ^ 2) := by rfl

@[simp]
theorem mixedBoundaryHess_apply_zero_one (a : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    mixedBoundaryHess a q 0 1 = 4 * a * q 0 * q 1 * Real.exp (q 0 ^ 2 + q 1 ^ 2) := by rfl

@[simp]
theorem mixedBoundaryHess_apply_one_zero (a : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    mixedBoundaryHess a q 1 0 = 4 * a * q 0 * q 1 * Real.exp (q 0 ^ 2 + q 1 ^ 2) := by rfl

@[simp]
theorem mixedBoundaryHess_apply_one_one (a : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    mixedBoundaryHess a q 1 1 =
      -1 + 2 * a * (1 + 2 * q 1 ^ 2) * Real.exp (q 0 ^ 2 + q 1 ^ 2) := by rfl

theorem mixedBoundaryHess_isSymm (a : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    (mixedBoundaryHess a q).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem hasFDerivAt_radiusExp (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 0 ^ 2 + x 1 ^ 2))
      (Real.exp (q 0 ^ 2 + q 1 ^ 2) •
        ((2 • q 0 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (2 • q 1 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) q :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.pow 2)).exp

/-- Fréchet derivative of `mixedBoundaryPot a` at `q`, represented by `mixedBoundaryGrad a q`. -/
theorem hasFDerivAt_mixedBoundaryPot (a : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (mixedBoundaryPot a) (innerSL ℝ (mixedBoundaryGrad a q)) q := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := q)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := q)
  refine ((((hp0.pow 2).sub (hp1.pow 2)).const_mul (1 / 2 : ℝ)).add
    ((hasFDerivAt_radiusExp q).const_mul a)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sub_apply, EuclideanSpace.coe_proj, innerSL_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    mixedBoundaryGrad_apply_zero, mixedBoundaryGrad_apply_one, smul_eq_mul, nsmul_eq_mul]
  ring

/-- Fréchet derivative of `mixedBoundaryGrad a` at `q`, represented by `mixedBoundaryHess a q`. -/
theorem hasFDerivAt_mixedBoundaryGrad (a : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (mixedBoundaryGrad a)
      (Matrix.toEuclideanLin (mixedBoundaryHess a q)).toContinuousLinearMap q := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := q)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := q)
  have hexp := (hasFDerivAt_radiusExp q).const_mul (2 * a)
  have hg0 := hp0.mul ((hasFDerivAt_const (1 : ℝ) q).add hexp)
  have hg1 := hp1.mul ((hasFDerivAt_const (-1 : ℝ) q).add hexp)
  have hsum := (hg0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (hg1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
  · ext i; fin_cases i <;> simp
  ext v i
  fin_cases i <;>
    simp only [add_apply, Pi.add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      EuclideanSpace.coe_proj, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul, nsmul_eq_mul, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mixedBoundaryHess_apply_zero_zero, mixedBoundaryHess_apply_zero_one,
      mixedBoundaryHess_apply_one_zero, mixedBoundaryHess_apply_one_one, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, ↓reduceIte, one_ne_zero, mul_one, mul_zero,
      add_zero, zero_add] <;>
    ring

/-! ### Integrable hyperbolic limit `a = 0` (`toda5.tex:337`) -/

/-- Decoupled $x$-oscillator energy $E_x(q, p) = \frac{1}{2}(p_x^2 + q_x^2)$ at $a = 0$. -/
noncomputable def mixedBoundary_decoupledEnergy
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (z.2 0 ^ 2 + z.1 0 ^ 2)

theorem mixedBoundary_decoupledEnergy_def
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    mixedBoundary_decoupledEnergy z = (1 / 2 : ℝ) * (z.2 0 ^ 2 + z.1 0 ^ 2) := by rfl

@[simp]
theorem mixedBoundary_decoupledEnergy_apply (q p : EuclideanSpace ℝ (Fin 2)) :
    mixedBoundary_decoupledEnergy (q, p) = (1 / 2 : ℝ) * (p 0 ^ 2 + q 0 ^ 2) := by rfl

/-- At $a = 0$, $\{H(0), E_x\} = 0$ everywhere on phase space (`toda5.tex:337`). -/
theorem mixedBoundary_aZero_poissonBracket_eq_zero
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    TauCeti.stdSymplecticForm.poissonBracket
      (mechanicalHamiltonian (mixedBoundaryPot 0)) mixedBoundary_decoupledEnergy z = 0 := by
  have hz1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp z hasFDerivAt_fst
  have hz2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp z hasFDerivAt_snd
  have hE : HasFDerivAt mixedBoundary_decoupledEnergy
      ((1 / 2 : ℝ) • ((2 • z.2 0 ^ (2 - 1)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ _ _)) +
        (2 • z.1 0 ^ (2 - 1)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)))) z :=
    (((hz2.pow 2).add (hz1.pow 2)).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp [mixedBoundary_decoupledEnergy])
  rw [TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv,
    stdSymplecticForm_hamiltonianVectorField_eq (hasFDerivAt_mixedBoundaryPot 0 z.1), hE.fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', EuclideanSpace.coe_proj, mechanicalHamiltonianField_fst,
    mechanicalHamiltonianField_snd, PiLp.neg_apply, mixedBoundaryGrad_apply_zero,
    smul_eq_mul, nsmul_eq_mul]
  ring

/-- At $a = 0$, $\gamma(t) = ((0, c e^t), (0, c e^t))$ solves Hamilton's equations and grows
exponentially (`toda5.tex:337`). -/
theorem mixedBoundary_aZero_exponential_trajectory (c : ℝ) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (WithLp.toLp 2 ![0, c * Real.exp t], WithLp.toLp 2 ![0, c * Real.exp t])
    (∀ t : ℝ, HasDerivAt γ (mechanicalHamiltonianField (mixedBoundaryGrad 0) (γ t)) t) ∧
      (∀ t : ℝ, ‖γ t‖ = |c| * Real.exp t) ∧
      (c ≠ 0 →
        StrictMono (fun t ↦ ‖γ t‖) ∧
          Filter.Tendsto (fun t ↦ ‖γ t‖) Filter.atTop Filter.atTop) := by
  intro γ
  have hnorm : ∀ t : ℝ, ‖γ t‖ = |c| * Real.exp t := fun t ↦ by
    have hq : ‖WithLp.toLp 2 ![0, c * Real.exp t]‖ = |c| * Real.exp t := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (Real.exp_pos t)]
    change max ‖WithLp.toLp 2 ![0, c * Real.exp t]‖ ‖WithLp.toLp 2 ![0, c * Real.exp t]‖ = _
    rw [hq, max_self]
  refine ⟨fun t ↦ ?_, hnorm, fun hc ↦ ?_⟩
  · let v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      (WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, 1])
    have hfun : γ = fun s : ℝ ↦ (c * Real.exp s) • v := by
      ext s i <;> fin_cases i <;> simp [γ, v]
    have hd := (((Real.hasDerivAt_exp t).const_mul c).smul_const v)
    rw [← hfun] at hd
    refine hd.congr_deriv ?_
    ext i <;> fin_cases i <;> simp [γ, v, mechanicalHamiltonianField_apply,
      mixedBoundaryGrad_apply_zero, mixedBoundaryGrad_apply_one]
  · have hpos : 0 < |c| := abs_pos.mpr hc
    simpa [hnorm] using ⟨Real.exp_strictMono.const_mul hpos,
      Filter.Tendsto.const_mul_atTop hpos Real.tendsto_exp_atTop⟩

/-- At $a = 0$, the displacement between two $y$-mode trajectories grows exponentially when
$c_1 \neq c_2$ (`toda5.tex:337`). -/
theorem mixedBoundary_aZero_displacement_exponential (c₁ c₂ : ℝ) :
    let γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (WithLp.toLp 2 ![0, c₁ * Real.exp t], WithLp.toLp 2 ![0, c₁ * Real.exp t])
    let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (WithLp.toLp 2 ![0, c₂ * Real.exp t], WithLp.toLp 2 ![0, c₂ * Real.exp t])
    (∀ t : ℝ, ‖γ₁ t - γ₂ t‖ = |c₁ - c₂| * Real.exp t) ∧
      (c₁ ≠ c₂ →
        StrictMono (fun t ↦ ‖γ₁ t - γ₂ t‖) ∧
          Filter.Tendsto (fun t ↦ ‖γ₁ t - γ₂ t‖) Filter.atTop Filter.atTop) := by
  intro γ₁ γ₂
  have hdiff : ∀ t : ℝ, γ₁ t - γ₂ t = (WithLp.toLp 2 ![0, (c₁ - c₂) * Real.exp t],
      WithLp.toLp 2 ![0, (c₁ - c₂) * Real.exp t]) := fun t ↦ by
    ext i <;> fin_cases i <;> simp [γ₁, γ₂] <;> ring
  have htraj := mixedBoundary_aZero_exponential_trajectory (c₁ - c₂)
  refine ⟨fun t ↦ by rw [hdiff t]; exact htraj.2.1 t, fun hne ↦ ?_⟩
  simpa [hdiff] using htraj.2.2 (sub_ne_zero.mpr hne)

/-! ### Coercivity and compact energy contours for `a > 0` (`toda5.tex:337`) -/

private theorem mixedBoundaryPot_radial_lower {a : ℝ} (ha : 0 ≤ a)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (a / 2) * (‖q‖ ^ 2) ^ 2 - (1 / 2 : ℝ) * ‖q‖ ^ 2 ≤ mixedBoundaryPot a q := by
  have hsq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hexp := Real.quadratic_le_exp_of_nonneg (sq_nonneg ‖q‖)
  have hpos1 : 0 ≤ a * (1 + ‖q‖ ^ 2) := mul_nonneg ha (by positivity)
  have h01 : -(1 / 2 : ℝ) * (q 0 ^ 2 + q 1 ^ 2) ≤ (1 / 2 : ℝ) * (q 0 ^ 2 - q 1 ^ 2) := by
    linarith [sq_nonneg (q 0)]
  rw [mixedBoundaryPot_def, ← hsq]; nlinarith

/-- Global lower bound $V(a; q) \ge -\frac{1}{8a}$ for $a > 0$. -/
theorem mixedBoundaryPot_lower_bound {a : ℝ} (ha : 0 < a) (q : EuclideanSpace ℝ (Fin 2)) :
    -(1 / (8 * a)) ≤ mixedBoundaryPot a q := by
  have hrad := mixedBoundaryPot_radial_lower ha.le q
  have hcomp : 0 ≤ (a / 2) * (‖q‖ ^ 2 - 1 / (2 * a)) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have halg : (a / 2) * (‖q‖ ^ 2) ^ 2 - (1 / 2 : ℝ) * ‖q‖ ^ 2 + 1 / (8 * a) =
      (a / 2) * (‖q‖ ^ 2 - 1 / (2 * a)) ^ 2 := by field_simp [ha.ne']; ring
  linarith

/-- Coercivity of `mixedBoundaryPot a` for $a > 0$: every sublevel set is bounded. -/
theorem mixedBoundaryPot_coercive {a : ℝ} (ha : 0 < a) (E : ℝ) :
    ∃ R : ℝ, ∀ q : EuclideanSpace ℝ (Fin 2), mixedBoundaryPot a q ≤ E → ‖q‖ ≤ R := by
  refine ⟨Real.sqrt (max (2 / a) (2 * E + 1)), fun q hq ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hsq_gt : max (2 / a) (2 * E + 1) < ‖q‖ ^ 2 := by
    have h := sq_lt_sq' (by linarith [Real.sqrt_nonneg (max (2 / a) (2 * E + 1))]) hgt
    rwa [Real.sq_sqrt (le_max_of_le_left (by positivity))] at h
  have ha2 : 2 / a < ‖q‖ ^ 2 := lt_of_le_of_lt (le_max_left _ _) hsq_gt
  have hE2 : 2 * E + 1 < ‖q‖ ^ 2 := lt_of_le_of_lt (le_max_right _ _) hsq_gt
  have ha_mul : 2 < a * ‖q‖ ^ 2 := by
    calc 2 = a * (2 / a) := by field_simp [ha.ne']
      _ < a * ‖q‖ ^ 2 := mul_lt_mul_of_pos_left ha2 ha
  have hrad := mixedBoundaryPot_radial_lower ha.le q
  have hlower : (1 / 2 : ℝ) * ‖q‖ ^ 2 < mixedBoundaryPot a q := by nlinarith [sq_nonneg ‖q‖]
  linarith

/-- For $a > 0$, every potential sublevel set $\{q \mid V(a; q) \le E\}$ is compact. -/
theorem mixedBoundaryPot_sublevel_isCompact {a : ℝ} (ha : 0 < a) (E : ℝ) :
    IsCompact {q : EuclideanSpace ℝ (Fin 2) | mixedBoundaryPot a q ≤ E} := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_le (continuous_mixedBoundaryPot a) continuous_const, ?_⟩
  obtain ⟨R, hR⟩ := mixedBoundaryPot_coercive ha E
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  exact ⟨R, fun q hq ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hR q hq⟩

/-- For $a > 0$, every Hamiltonian energy sublevel set $\{z \mid H(z) \le E\}$ is compact. -/
theorem mechanicalHamiltonian_mixedBoundary_compact {a : ℝ} (ha : 0 < a) (E : ℝ) :
    IsCompact {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      mechanicalHamiltonian (mixedBoundaryPot a) z ≤ E} := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  have hfun : mechanicalHamiltonian (mixedBoundaryPot a) =
      fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + mixedBoundaryPot a z.1 :=
    funext (mechanicalHamiltonian_def (mixedBoundaryPot a))
  have hcont : Continuous (mechanicalHamiltonian (mixedBoundaryPot a)) := by
    rw [hfun]
    exact ((continuous_snd.norm.pow 2).const_mul (1 / 2 : ℝ)).add
      ((continuous_mixedBoundaryPot a).comp continuous_fst)
  refine ⟨isClosed_le hcont continuous_const, ?_⟩
  obtain ⟨Rq, hRq⟩ := mixedBoundaryPot_coercive ha E
  let Rp : ℝ := Real.sqrt (max 0 (2 * (E + 1 / (8 * a))))
  rw [Metric.isBounded_iff_subset_closedBall
    (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))]
  refine ⟨max Rq Rp, fun z hz ↦ ?_⟩
  have hz_mem : (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + mixedBoundaryPot a z.1 ≤ E := by
    simpa [mechanicalHamiltonian_def] using hz
  have hq : ‖z.1‖ ≤ Rq := hRq z.1 (by linarith [sq_nonneg ‖z.2‖])
  have hp_sq : ‖z.2‖ ^ 2 ≤ 2 * (E + 1 / (8 * a)) := by
    linarith [mixedBoundaryPot_lower_bound ha z.1]
  have hp : ‖z.2‖ ≤ Rp := by
    rw [← Real.sqrt_sq (norm_nonneg z.2)]
    exact Real.sqrt_le_sqrt (le_trans hp_sq (le_max_right _ _))
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le_max hq hp

/-! ### Mixed convex-concave geometry (`0 < a < 1/2`, `toda5.tex:337`, `fig:4`, `fig:5`) -/

/-- At the origin, `mixedBoundaryHess a 0` is `diag(1 + 2 * a, -1 + 2 * a)`. -/
theorem mixedBoundaryHess_zero (a : ℝ) :
    mixedBoundaryHess a 0 = Matrix.diagonal ![1 + 2 * a, -1 + 2 * a] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- For $0 < a < 1/2$, the Hessian at the origin is indefinite (`toda5.tex:337`). -/
theorem mixedBoundaryHess_zero_indefinite {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    0 < mixedBoundaryHess a 0 0 0 ∧ mixedBoundaryHess a 0 1 1 < 0 ∧
      0 < (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (mixedBoundaryHess a 0 *ᵥ ![1, 0]) ∧
      (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (mixedBoundaryHess a 0 *ᵥ ![0, 1]) < 0 ∧
      ¬ (mixedBoundaryHess a 0).PosSemidef ∧ ¬ (-mixedBoundaryHess a 0).PosSemidef := by
  have hx : 0 < (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (mixedBoundaryHess a 0 *ᵥ ![1, 0]) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
  have hy : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (mixedBoundaryHess a 0 *ᵥ ![0, 1]) < 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
  refine ⟨by simp; linarith, by simp; linarith, hx, hy, fun hpsd ↦ ?_, fun hpsd ↦ ?_⟩
  · linarith [show 0 ≤ (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (mixedBoundaryHess a 0 *ᵥ ![0, 1]) by
      simpa using hpsd.dotProduct_mulVec_nonneg ![0, 1]]
  · have h0 : 0 ≤ (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ((-mixedBoundaryHess a 0) *ᵥ ![1, 0]) := by
      simpa using hpsd.dotProduct_mulVec_nonneg ![1, 0]
    simp only [Matrix.neg_mulVec, dotProduct_neg] at h0; linarith

/-- Exact quadratic-form decomposition of `mixedBoundaryHess a q`. -/
theorem mixedBoundaryHess_dotProduct_mulVec (a : ℝ) (q : EuclideanSpace ℝ (Fin 2))
    (v : Fin 2 → ℝ) :
    v ⬝ᵥ (mixedBoundaryHess a q *ᵥ v) =
      (1 + 2 * a * Real.exp (q 0 ^ 2 + q 1 ^ 2)) * v 0 ^ 2 +
        (2 * a * Real.exp (q 0 ^ 2 + q 1 ^ 2) - 1) * v 1 ^ 2 +
        4 * a * Real.exp (q 0 ^ 2 + q 1 ^ 2) * (q 0 * v 0 + q 1 * v 1) ^ 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- In the outer region $2 a \exp(x^2 + y^2) > 1$ ($a \ge 0$), `mixedBoundaryHess a q` is
strictly positive definite (`toda5.tex:337`). -/
theorem mixedBoundaryHess_posDef_of_gt {a : ℝ} (ha : 0 ≤ a)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : 1 < 2 * a * Real.exp (q 0 ^ 2 + q 1 ^ 2)) :
    (mixedBoundaryHess a q).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (mixedBoundaryHess_isSymm a q)) fun v hv ↦ ?_
  simp only [star_trivial, mixedBoundaryHess_dotProduct_mulVec]
  have h1 : 0 < 1 + 2 * a * Real.exp (q 0 ^ 2 + q 1 ^ 2) := by linarith
  have h2 : 0 < 2 * a * Real.exp (q 0 ^ 2 + q 1 ^ 2) - 1 := by linarith
  have h3 : 0 ≤ 4 * a * Real.exp (q 0 ^ 2 + q 1 ^ 2) * (q 0 * v 0 + q 1 * v 1) ^ 2 := by
    positivity
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h0; push Not at h0; apply hv; ext i; fin_cases i <;> simp [h0.1, h0.2]
  rcases hne with hv0 | hv1
  · linarith [mul_pos h1 (sq_pos_of_ne_zero hv0), mul_nonneg h2.le (sq_nonneg (v 1))]
  · linarith [mul_nonneg h1.le (sq_nonneg (v 0)), mul_pos h2 (sq_pos_of_ne_zero hv1)]

/-- At $a = 2 \times 10^{-4}$ and $q = (0, 4)$, the Hessian is strictly positive definite. -/
theorem mixedBoundaryHess_outer_posDef_sample :
    (mixedBoundaryHess (2 / 10000) (WithLp.toLp 2 ![0, 4])).PosDef ∧
      ∀ v : Fin 2 → ℝ, v ≠ 0 →
        0 < v ⬝ᵥ (mixedBoundaryHess (2 / 10000) (WithLp.toLp 2 ![0, 4]) *ᵥ v) := by
  have hexp := Real.pow_div_factorial_le_exp (x := 16) (by norm_num) 4
  have hgt : 1 < 2 * (2 / 10000 : ℝ) *
      Real.exp ((WithLp.toLp 2 ![0, (4 : ℝ)]) 0 ^ 2 + (WithLp.toLp 2 ![0, (4 : ℝ)]) 1 ^ 2) := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.factorial] at hexp ⊢
    norm_num at hexp ⊢; linarith
  have hpd := mixedBoundaryHess_posDef_of_gt (by norm_num) hgt
  exact ⟨hpd, fun v hv ↦ by simpa using hpd.dotProduct_mulVec_pos hv⟩

/-- General non-convexity criterion: if $a > 0$, $E \ge 0$, and
$2 a \exp(2E + \delta^2) < \delta^2$, then $\{q \mid V(a; q) \le E\}$ is not convex. -/
theorem mixedBoundaryPot_sublevel_not_convex_of_delta {a E δ : ℝ} (ha : 0 < a) (hE : 0 ≤ E)
    (hδ : 2 * a * Real.exp (2 * E + δ ^ 2) < δ ^ 2) :
    ¬ Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | mixedBoundaryPot a q ≤ E} := by
  let x : ℝ := Real.sqrt (2 * E)
  let q₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, δ]
  let q₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, -δ]
  have hxsq : x ^ 2 = 2 * E := Real.sq_sqrt (by linarith)
  have hq₁ : mixedBoundaryPot a q₁ < E := by
    simp only [q₁, mixedBoundaryPot_apply_toLp, hxsq]; linarith
  have hq₂ : mixedBoundaryPot a q₂ < E := by
    simp only [q₂, mixedBoundaryPot_apply_toLp, hxsq, neg_sq]; linarith
  have hmid : (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂ = WithLp.toLp 2 ![x, 0] := by
    ext i; fin_cases i <;> simp [q₁, q₂]; ring
  have hmid_val : E < mixedBoundaryPot a (WithLp.toLp 2 ![x, 0]) := by
    simp only [mixedBoundaryPot_apply_toLp, hxsq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, add_zero]
    linarith [mul_pos ha (Real.exp_pos (2 * E))]
  intro hc
  have hmem := hc hq₁.le hq₂.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid] at hmem; exact absurd hmem (not_le_of_gt hmid_val)

/-- Non-convexity of $\{q \mid V(a; q) \le E\}$ when $a > 0$, $E \ge 0$, and
$2 a \exp(2E + 1) < 1$ (`toda5.tex:337`). -/
theorem mixedBoundaryPot_sublevel_not_convex {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E)
    (hbound : 2 * a * Real.exp (2 * E + 1) < 1) :
    ¬ Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | mixedBoundaryPot a q ≤ E} :=
  mixedBoundaryPot_sublevel_not_convex_of_delta (δ := 1) ha hE (by simpa using hbound)

/-- Explicit non-convexity witness at $a = 2 \times 10^{-4}, E = 1/2$ (`fig:4`, `fig:5`):
$(1, \pm 1/10)$ lie strictly inside $\{V \le 1/2\}$, while $(1, 0)$ lies strictly outside. -/
theorem mixedBoundaryPot_sublevel_not_convex_sample :
    let a : ℝ := 2 / 10000
    let E : ℝ := 1 / 2
    let q₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 10]
    let q₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -(1 / 10)]
    mixedBoundaryPot a q₁ < E ∧ mixedBoundaryPot a q₂ < E ∧
      (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂ = WithLp.toLp 2 ![1, 0] ∧
      E < mixedBoundaryPot a (WithLp.toLp 2 ![1, 0]) ∧
      ¬ Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | mixedBoundaryPot a q ≤ E} := by
  intro a E q₁ q₂
  have hexp_inv : (99 / 100 : ℝ) ≤ (Real.exp (1 / 100))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))]
  have hexp_small : Real.exp (1 / 100) ≤ 100 / 99 := by
    have hpos : 0 < Real.exp (1 / 100) := Real.exp_pos _
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left hexp_inv hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at this; linarith
  have hexp_101 : Real.exp (1 ^ 2 + (1 / 10 : ℝ) ^ 2) < 2.7182818286 * (100 / 99) := by
    rw [show (1 : ℝ) ^ 2 + (1 / 10 : ℝ) ^ 2 = 1 + 1 / 100 by norm_num, Real.exp_add]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right Real.exp_one_lt_d9 (Real.exp_pos _))
      (mul_le_mul_of_nonneg_left hexp_small (by norm_num))
  have hq₁ : mixedBoundaryPot a q₁ < E := by
    simp only [a, E, q₁, mixedBoundaryPot_apply_toLp]; linarith
  have hq₂ : mixedBoundaryPot a q₂ < E := by
    simp only [a, E, q₂, mixedBoundaryPot_apply_toLp, neg_sq]; linarith
  have hmid : (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂ = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [q₁, q₂]; norm_num
  have hmid_val : E < mixedBoundaryPot a (WithLp.toLp 2 ![1, 0]) := by
    simp only [a, E, mixedBoundaryPot_apply_toLp]
    linarith [show 0 < (2 / 10000 : ℝ) * Real.exp (1 ^ 2 + 0 ^ 2) by positivity]
  refine ⟨hq₁, hq₂, hmid, hmid_val, fun hc ↦ ?_⟩
  have hmem := hc hq₁.le hq₂.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid] at hmem; exact absurd hmem (not_le_of_gt hmid_val)

/-- Poincaré section $y = 0, \dot{y} = p_y < 0$ on $H = E$ (`fig:4`, `toda5.tex:342`). -/
def mixedBoundary_poincareSection (a E : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  {z | mechanicalHamiltonian (mixedBoundaryPot a) z = E ∧ z.1 1 = 0 ∧ z.2 1 < 0}

theorem mixedBoundary_poincareSection_def (a E : ℝ) :
    mixedBoundary_poincareSection a E =
      {z | mechanicalHamiltonian (mixedBoundaryPot a) z = E ∧ z.1 1 = 0 ∧ z.2 1 < 0} := by rfl

@[simp]
theorem mem_mixedBoundary_poincareSection_iff (a E : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    z ∈ mixedBoundary_poincareSection a E ↔
      mechanicalHamiltonian (mixedBoundaryPot a) z = E ∧ z.1 1 = 0 ∧ z.2 1 < 0 := by
  exact Iff.rfl

/-- Whenever $a < E$, the Poincaré section $y = 0, p_y < 0$ on $H = E$ is nonempty. -/
theorem mixedBoundary_poincareSection_nonempty {a E : ℝ} (hE : a < E) :
    (mixedBoundary_poincareSection a E).Nonempty := by
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -Real.sqrt (2 * (E - a))]
  refine ⟨(q, p), ?_⟩
  rw [mem_mixedBoundary_poincareSection_iff]
  have hpos : 0 < 2 * (E - a) := by linarith
  have hnorm_p : ‖p‖ ^ 2 = 2 * (E - a) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (0 : ℝ) ^ 2 + (-Real.sqrt (2 * (E - a))) ^ 2 = 2 * (E - a)
    rw [zero_pow (by norm_num), zero_add, neg_sq, Real.sq_sqrt hpos.le]
  have hH : mechanicalHamiltonian (mixedBoundaryPot a) (q, p) = E := by
    rw [mechanicalHamiltonian_apply, hnorm_p]
    simp only [q, mixedBoundaryPot_apply_toLp]; norm_num; ring
  have hp1 : p 1 < 0 := by
    change -Real.sqrt (2 * (E - a)) < 0
    exact neg_lt_zero.mpr (Real.sqrt_pos.mpr hpos)
  exact ⟨hH, rfl, hp1⟩

/-- Nonemptiness of the `fig:4` Poincaré section at $a = 2 \times 10^{-4}$ and $E = 1/2$. -/
theorem mixedBoundary_poincareSection_sample_nonempty :
    (mixedBoundary_poincareSection (2 / 10000) (1 / 2)).Nonempty :=
  mixedBoundary_poincareSection_nonempty (by norm_num)

end

end Papers.arxiv_2310_01915

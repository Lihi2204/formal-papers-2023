module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fasondini, J. R. King, J. A. C.
   Weideman, "Complex-plane singularity dynamics for blow up in a nonlinear heat equation:
   analysis and computation", arXiv:2308.03452, https://arxiv.org/abs/2308.03452, DOI:
   https://doi.org/10.1088/1361-6544/ad700b. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03452.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Generic and Non-Generic Blow-Up Limit Asymptotics for the Quadratic NLH

Self-similar reduction around `(0, 0)`, Hermite linearized eigenmodes, inner solvability and outer
matching across three spatial scales, complex-plane inner scaling and matching, fourth-order
non-generic blow-up, and Erratum 3 (`main_Nonlinearity.tex`, Sec. 7 & App. E; **Erratum 3
(`apeq:f1sol`, line 2933)**: printed `f₁` has `2 α₀^2 ζ` instead of `2 α₀^2 ζ^2`).

Main declarations: `selfSimilar_pde_iff`, `selfSimilar_perturbation_iff`, `hermiteEigenmode_pde`,
`innerA0_ode`, `innerA1F1_solves_F1`, `outerScale_pde_iff`, `outerF0_ode`, `outerF1_solves_ode`,
`erratum3_outerF1Tex_counterexample`, `outerF_beta1_matching`, `innerH_even`, `innerH_ode`,
`innerH_forms_asympt`, `innerG1_ode`, `blowup3rdScale_pde_iff`, `blowup_profile_small_x_asympt`,
`complexBlowup_inner_ode_rescaling`, `complexBlowup_outer_inner_matching`,
`nongeneric_4thOrder_sol`.
-/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Papers.arxiv_2308_03452
private lemma hasDerivAt_id' (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
private lemma hasDerivAt_const_div (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ c / u) (-(c / s ^ 2)) s :=
  ((hasDerivAt_const s c).fun_div (hasDerivAt_id' s) hs).congr_deriv (by field_simp [hs]; ring)
private lemma hasDerivAt_const_div_cube (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ c / u ^ 3) (-(3 * c / s ^ 4)) s :=
  ((hasDerivAt_const s c).fun_div (hasDerivAt_pow 3 s) (pow_ne_zero 3 hs)).congr_deriv
    (by simp [pow_succ]; field_simp [hs])
private lemma contOn_div_pow (c : ℝ) (k : ℕ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun s : ℝ ↦ c / s ^ k) (Icc a b) :=
  continuousOn_const.div (continuousOn_pow k) fun _s hs ↦ pow_ne_zero k (ha.trans_le hs.1).ne'
private lemma hasDerivAt_uncurry_comp2 {f : ℝ → ℝ → ℝ} {g h : ℝ → ℝ} {t g' h' : ℝ}
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (g t, h t)) (hg : HasDerivAt g g' t)
    (hh : HasDerivAt h h' t) : HasDerivAt (fun s ↦ f (g s) (h s))
      (g' * deriv (fun ξ ↦ f ξ (h t)) (g t) + h' * deriv (f (g t)) (h t)) t := by
  have h1 := hf.hasFDerivAt.comp_hasDerivAt (g t)
    ((hasDerivAt_id' (g t)).prodMk (hasDerivAt_const (g t) (h t)))
  have h2 := hf.hasFDerivAt.comp_hasDerivAt (h t)
    ((hasDerivAt_const (h t) (g t)).prodMk (hasDerivAt_id' (h t)))
  have hC := hf.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (g s, h s)) t (hg.prodMk hh)
  dsimp only [Function.comp_def] at h1 h2 hC; rw [h1.deriv, h2.deriv]
  have hlin : (g', h') = g' • ((1 : ℝ), (0 : ℝ)) + h' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  exact hC.congr_deriv (by rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul])
private lemma deriv2_affine_div {F : ℝ → ℝ} {a b c y y' : ℝ} (hy' : a * y + b = y')
    (hF1 : ∀ᶠ ξ in 𝓝 y', DifferentiableAt ℝ F ξ) (hF2 : DifferentiableAt ℝ (deriv F) y') :
    deriv (fun z ↦ F (a * z + b) / c) y = a * deriv F y' / c ∧
      deriv (deriv (fun z ↦ F (a * z + b) / c)) y = a ^ 2 * deriv (deriv F) y' / c := by
  subst hy'; have hev : (fun z ↦ deriv (fun w ↦ F (a * w + b) / c) z) =ᶠ[𝓝 y]
      fun z ↦ a * deriv F (a * z + b) / c :=
    ((by fun_prop : Continuous fun z ↦ a * z + b).continuousAt.tendsto.eventually hF1).mono
      fun z hz ↦ ((hz.hasDerivAt.comp z (((hasDerivAt_id' z).const_mul a).add_const b)).div_const
        c).deriv.trans (by ring)
  have h2 := ((hF2.hasDerivAt.comp y (by simpa using ((hasDerivAt_id' y).const_mul a).add_const b :
    HasDerivAt (fun z ↦ a * z + b) a y)).const_mul a).div_const c
  exact ⟨hev.self_of_nhds, (h2.congr_of_eventuallyEq hev).deriv.trans (by ring)⟩
/-! ### 1. Self-Similar Variables and Perturbation PDE -/
/-- Self-similar variable change `u(x, t) = f(x / √(-t), log(1 / (-t))) / (-t)` for `t < 0`. -/
theorem selfSimilar_pde_iff {f : ℝ → ℝ → ℝ} {x t : ℝ} (ht : t < 0)
    (hf_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2)
      (x / Real.sqrt (-t), Real.log (1 / (-t))))
    (hf_η : ∀ᶠ ξ in 𝓝 (x / Real.sqrt (-t)),
      DifferentiableAt ℝ (fun z ↦ f z (Real.log (1 / (-t)))) ξ)
    (hf_ηη : DifferentiableAt ℝ (fun ξ ↦ deriv (fun z ↦ f z (Real.log (1 / (-t)))) ξ)
      (x / Real.sqrt (-t))) :
    let u : ℝ → ℝ → ℝ := fun y s ↦ f (y / Real.sqrt (-s)) (Real.log (1 / (-s))) / (-s)
    let η : ℝ := x / Real.sqrt (-t); let τ : ℝ := Real.log (1 / (-t))
    deriv (u x) t = deriv (deriv (fun y ↦ u y t)) x + (u x t) ^ 2 ↔ deriv (f η) τ + f η τ +
      (1 / 2 : ℝ) * η * deriv (fun ξ ↦ f ξ τ) η =
      deriv (deriv (fun ξ ↦ f ξ τ)) η + (f η τ) ^ 2 := by
  have hmt : 0 < -t := neg_pos.mpr ht; have hsq : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt hmt.le
  set η : ℝ := x / Real.sqrt (-t); set τ : ℝ := Real.log (1 / (-t))
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (-s)) (-1 / (2 * Real.sqrt (-t))) t := by
    simpa [Function.comp_def, div_eq_mul_inv] using
      (Real.hasDerivAt_sqrt hmt.ne').comp t (hasDerivAt_id' t).fun_neg
  have hg : HasDerivAt (fun s : ℝ ↦ x / Real.sqrt (-s)) (η / (2 * (-t))) t :=
    ((hasDerivAt_const t x).fun_div hsqrt (Real.sqrt_pos.mpr hmt).ne').congr_deriv (by
      rw [show (0 * Real.sqrt (-t) - x * (-1 / (2 * Real.sqrt (-t)))) / Real.sqrt (-t) ^ 2 =
        x / (2 * Real.sqrt (-t) * Real.sqrt (-t) ^ 2) by ring, hsq]; dsimp [η]; ring)
  have hh : HasDerivAt (fun s : ℝ ↦ Real.log (1 / (-s))) (-t)⁻¹ t :=
    ((by simpa [Function.comp_def, div_eq_mul_inv] using
      ((Real.hasDerivAt_log hmt.ne').comp t (hasDerivAt_id' t).fun_neg).fun_neg :
      HasDerivAt (fun s ↦ -Real.log (-s)) (-((-1) / (-t))) t).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds ht) fun s _ ↦ by rw [one_div, Real.log_inv])).congr_deriv
      (by ring)
  obtain ⟨_, hxx⟩ := deriv2_affine_div (F := fun ξ ↦ f ξ τ) (a := (Real.sqrt (-t))⁻¹) (b := 0)
    (c := -t) (y := x) (y' := η) (by dsimp [η]; ring) hf_η hf_ηη
  dsimp only; rw [show deriv (fun s ↦ f (x / Real.sqrt (-s)) (Real.log (1 / (-s))) / (-s)) t =
      (deriv (f η) τ + f η τ + (1 / 2 : ℝ) * η * deriv (fun ξ ↦ f ξ τ) η) / (-t) ^ 2 by
      rw [((hasDerivAt_uncurry_comp2 hf_diff hg hh).fun_div (hasDerivAt_id' t).fun_neg
        hmt.ne').deriv]; dsimp only [η, τ]; field_simp [hmt.ne', ht.ne, hsq]; ring,
    show (fun y ↦ f (y / Real.sqrt (-t)) τ / (-t)) = fun y ↦ f ((Real.sqrt (-t))⁻¹ * y + 0) τ /
      (-t) from funext fun y ↦ by ring_nf, hxx, inv_pow, hsq, show (-t)⁻¹ *
        deriv (deriv (fun ξ ↦ f ξ τ)) η / (-t) + (f η τ / (-t)) ^ 2 =
      (deriv (deriv (fun ξ ↦ f ξ τ)) η + (f η τ) ^ 2) / (-t) ^ 2 by field_simp [hmt.ne'],
    div_left_inj₀ (pow_ne_zero 2 hmt.ne')]
/-- Perturbation equivalence `f(η, τ) = 1 + F(η, τ)` for the self-similar PDE. -/
theorem selfSimilar_perturbation_iff (F : ℝ → ℝ → ℝ) (η τ : ℝ) :
    let f : ℝ → ℝ → ℝ := fun ξ s ↦ 1 + F ξ s
    deriv (f η) τ + f η τ + (1 / 2 : ℝ) * η * deriv (fun ξ ↦ f ξ τ) η =
        deriv (deriv (fun ξ ↦ f ξ τ)) η + (f η τ) ^ 2 ↔ deriv (F η) τ - F η τ +
      (1 / 2 : ℝ) * η * deriv (fun ξ ↦ F ξ τ) η =
      deriv (deriv (fun ξ ↦ F ξ τ)) η + (F η τ) ^ 2 := by
  dsimp only; rw [deriv_const_add 1, deriv_const_add 1, show deriv (fun ξ ↦ 1 + F ξ τ) =
    deriv (fun ξ ↦ F ξ τ) from funext fun ξ ↦ deriv_const_add 1]
  constructor <;> intro h <;> linear_combination h
/-- Translated `2 * π`-periodic NLH solutions satisfy the self-similar PDE on `(-t_c, 0)`. -/
theorem isPeriodicNLHSol_shifted_selfSimilar_pde {u f : ℝ → ℝ → ℝ} {t_c x₀ x t : ℝ}
    (hu : IsPeriodicNLHSol u t_c) (ht0 : -t_c < t) (ht : t < 0)
    (heq : ∀ y s, s ∈ Ioo (-t_c) 0 →
      u (x₀ + y) (t_c + s) = f (y / Real.sqrt (-s)) (Real.log (1 / (-s))) / (-s))
    (hf_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2)
      (x / Real.sqrt (-t), Real.log (1 / (-t))))
    (hf_η : ∀ᶠ ξ in 𝓝 (x / Real.sqrt (-t)),
      DifferentiableAt ℝ (fun z ↦ f z (Real.log (1 / (-t)))) ξ)
    (hf_ηη : DifferentiableAt ℝ (fun ξ ↦ deriv (fun z ↦ f z (Real.log (1 / (-t)))) ξ)
      (x / Real.sqrt (-t))) :
    let η : ℝ := x / Real.sqrt (-t); let τ : ℝ := Real.log (1 / (-t))
    deriv (f η) τ + f η τ + (1 / 2 : ℝ) * η * deriv (fun ξ ↦ f ξ τ) η =
      deriv (deriv (fun ξ ↦ f ξ τ)) η + (f η τ) ^ 2 := by
  have hpde := ((isPeriodicNLHSol_def u t_c).mp hu).2.2.2.2 (t_c + t)
    ⟨by linarith, by linarith⟩ (x₀ + x)
  have hdt : deriv (fun s ↦ f (x / Real.sqrt (-s)) (Real.log (1 / (-s))) / (-s)) t =
      deriv (u (x₀ + x)) (t_c + t) := by
    refine ((?_ : HasDerivAt (fun s ↦ u (x₀ + x) (t_c + s)) (deriv (u (x₀ + x)) (t_c + t)) t
      ).congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds ⟨ht0, ht⟩) fun s hs ↦
      (heq x s hs).symm)).deriv
    simpa [Function.comp_def, mul_one] using
      hpde.1.hasDerivAt.comp t ((hasDerivAt_id' t).const_add t_c)
  have hC2 := (((isPeriodicNLHSol_def u t_c).mp hu).2.2.1 (t_c + t) ⟨by linarith, by linarith⟩).1
  refine (selfSimilar_pde_iff ht hf_diff hf_η hf_ηη).mp ?_
  dsimp only; rw [hdt, show (fun y ↦ f (y / Real.sqrt (-t)) (Real.log (1 / (-t))) / (-t)) =
      fun y ↦ u (x₀ + y) (t_c + t) from funext fun y ↦ (heq y t ⟨ht0, ht⟩).symm,
    show deriv (fun y ↦ u (x₀ + y) (t_c + t)) = fun y ↦ deriv (fun z ↦ u z (t_c + t)) (x₀ + y)
      from funext fun y ↦ by simpa [Function.comp_def, mul_one] using ((hC2.differentiable
        (by decide) (x₀ + y)).hasDerivAt.comp y ((hasDerivAt_id' y).const_add x₀)).deriv,
    show deriv (fun y ↦ deriv (fun z ↦ u z (t_c + t)) (x₀ + y)) x =
      deriv (deriv (fun z ↦ u z (t_c + t))) (x₀ + x) by simpa [Function.comp_def, mul_one] using
        ((hC2.differentiable_deriv_two (x₀ + x)).hasDerivAt.comp x
          ((hasDerivAt_id' x).const_add x₀)).deriv, ← heq x t ⟨ht0, ht⟩]; exact hpde.2
/-! ### 2. Hermite Polynomial Linearized Eigenmodes -/
/-- The `M`-th linearized Hermite eigenmode `e_M(η, τ) = exp(-((M - 2) / 2) τ) H_M(η / 2)`. -/
def hermiteEigenmode (M : ℕ) (η τ : ℝ) : ℝ :=
  Real.exp (-(((M : ℝ) - 2) / 2) * τ) * (Polynomial.physicistsHermiteR M).eval (η / 2)
/-- Definitional unfolding of `hermiteEigenmode`. -/
theorem hermiteEigenmode_def (M : ℕ) (η τ : ℝ) : hermiteEigenmode M η τ =
    Real.exp (-(((M : ℝ) - 2) / 2) * τ) * (Polynomial.physicistsHermiteR M).eval (η / 2) := rfl
/-- Every `hermiteEigenmode M` satisfies `∂_τ e - e + (1 / 2) η ∂_η e = ∂_{ηη} e`. -/
theorem hermiteEigenmode_pde (M : ℕ) (η τ : ℝ) :
    deriv (hermiteEigenmode M η) τ - hermiteEigenmode M η τ +
        (1 / 2 : ℝ) * η * deriv (fun ξ ↦ hermiteEigenmode M ξ τ) η =
      deriv (deriv (fun ξ ↦ hermiteEigenmode M ξ τ)) η := by
  set P := Polynomial.physicistsHermiteR M; set c : ℝ := Real.exp (-(((M : ℝ) - 2) / 2) * τ)
  have hτ : deriv (hermiteEigenmode M η) τ = -(((M : ℝ) - 2) / 2) * c * P.eval (η / 2) :=
    (((((hasDerivAt_id' τ).const_mul (-(((M : ℝ) - 2) / 2))).exp).mul_const (P.eval (η / 2))).deriv
      ).trans (by ring)
  have h1 (ξ : ℝ) :
      deriv (fun z ↦ hermiteEigenmode M z τ) ξ = (c / 2) * P.derivative.eval (ξ / 2) := by
    have hcomp : HasDerivAt (fun x ↦ P.eval (x / 2)) (P.derivative.eval (ξ / 2) * (1 / 2)) ξ := by
      change HasDerivAt (P.eval ∘ fun x ↦ x / 2) _ ξ
      exact (P.hasDerivAt (ξ / 2)).comp ξ ((hasDerivAt_id' ξ).div_const 2)
    exact (hcomp.const_mul c).deriv.trans (by ring)
  have hode := congrArg (Polynomial.eval (η / 2)) (Polynomial.physicistsHermiteR_ode M)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at hode
  change P.derivative.derivative.eval (η / 2) + -2 * (η / 2) * P.derivative.eval (η / 2) +
    2 * (M : ℝ) * P.eval (η / 2) = 0 at hode
  rw [hτ, show deriv (deriv (fun z ↦ hermiteEigenmode M z τ)) η =
      (c / 4) * P.derivative.derivative.eval (η / 2) by
      rw [funext h1]
      have hcomp2 : HasDerivAt (fun x ↦ P.derivative.eval (x / 2))
          (P.derivative.derivative.eval (η / 2) * (1 / 2)) η := by
        change HasDerivAt (P.derivative.eval ∘ fun x ↦ x / 2) _ η
        exact (P.derivative.hasDerivAt (η / 2)).comp η ((hasDerivAt_id' η).div_const 2)
      exact (hcomp2.const_mul (c / 2)).deriv.trans (by ring),
    h1 η, show hermiteEigenmode M η τ = c * P.eval (η / 2) from rfl]
  change -(((M : ℝ) - 2) / 2) * c * P.eval (η / 2) - c * P.eval (η / 2) +
    1 / 2 * η * (c / 2 * P.derivative.eval (η / 2)) = c / 4 * P.derivative.derivative.eval (η / 2)
  linear_combination (norm := ring) -(c / 4) * hode
/-- Explicit forms of the first five Hermite eigenmodes (`M = 0, 1, 2, 3, 4`). -/
theorem hermiteEigenmode_explicit_0_to_4 (η τ : ℝ) :
    hermiteEigenmode 0 η τ = Real.exp τ ∧ hermiteEigenmode 1 η τ = Real.exp (τ / 2) * η ∧
    hermiteEigenmode 2 η τ = -2 * (1 - η ^ 2 / 2) ∧
    hermiteEigenmode 3 η τ = -6 * Real.exp (-τ / 2) * (η - η ^ 3 / 6) ∧
    hermiteEigenmode 4 η τ = 12 * Real.exp (-τ) * (1 - η ^ 2 + η ^ 4 / 12) := by
  simp only [hermiteEigenmode, Polynomial.eval_physicistsHermiteR,
    PaperLib.Polynomial.physicistsHermite_zero, PaperLib.Polynomial.physicistsHermite_one,
    PaperLib.Polynomial.physicistsHermite_two, PaperLib.Polynomial.physicistsHermite_three,
    PaperLib.Polynomial.physicistsHermite_four]
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩ <;> simp only [Nat.cast_one, Nat.cast_ofNat, map_add, map_sub,
    map_mul, map_ofNat, map_pow, Polynomial.aeval_X]
  · rw [show -(((1 : ℝ) - 2) / 2) * τ = τ / 2 by ring]; ring
  · rw [show -(((2 : ℝ) - 2) / 2) * τ = 0 by ring, Real.exp_zero]; ring
  · rw [show -(((3 : ℝ) - 2) / 2) * τ = -τ / 2 by ring]; ring
  · rw [show -(((4 : ℝ) - 2) / 2) * τ = -τ by ring]; ring
/-! ### 3. Inner Solvability, Outer Region, Matching, and Erratum 3 -/
/-- Leading inner amplitude `a₀(τ) = 1 / (4 (τ + τ₀))`. -/
def innerA0 (τ₀ τ : ℝ) : ℝ := 1 / (4 * (τ + τ₀))
/-- Definitional unfolding of `innerA0`. -/
theorem innerA0_def (τ₀ τ : ℝ) : innerA0 τ₀ τ = 1 / (4 * (τ + τ₀)) := rfl
/-- Inner solvability ODE: `d/dτ a₀ = -4 a₀^2` for `τ + τ₀ ≠ 0`. -/
theorem innerA0_ode {τ₀ τ : ℝ} (hτ : τ + τ₀ ≠ 0) :
    deriv (innerA0 τ₀) τ = -4 * (innerA0 τ₀ τ) ^ 2 := by
  have hd : HasDerivAt (fun s : ℝ ↦ 4 * (s + τ₀)) 4 τ := by
    simpa using ((hasDerivAt_id' τ).add_const τ₀).const_mul 4
  rw [show deriv (innerA0 τ₀) τ = deriv (fun s ↦ 1 / (4 * (s + τ₀))) τ from rfl,
    ((hasDerivAt_const τ 1).fun_div hd (mul_ne_zero four_ne_zero hτ)).deriv, innerA0_def]
  field_simp [hτ]; ring
/-- First-order inner term `a₁(τ) F₁(η)` including the homogeneous `1 - η^2 / 2` mode. -/
def innerA1F1 (τ₀ α₁ η τ : ℝ) : ℝ := -(5 / 32 : ℝ) / (τ + τ₀) ^ 2 * η ^ 2 +
  (1 / 64 : ℝ) / (τ + τ₀) ^ 2 * η ^ 4 + (α₁ / (τ + τ₀) ^ 2) * (1 - η ^ 2 / 2)
/-- Definitional unfolding of `innerA1F1`. -/
theorem innerA1F1_def (τ₀ α₁ η τ : ℝ) : innerA1F1 τ₀ α₁ η τ = -(5 / 32 : ℝ) / (τ + τ₀) ^ 2 * η ^ 2 +
    (1 / 64 : ℝ) / (τ + τ₀) ^ 2 * η ^ 4 + (α₁ / (τ + τ₀) ^ 2) * (1 - η ^ 2 / 2) := rfl
/-- `a₁ F₁` solves `(a₁ F₁)'' - (1/2) η (a₁ F₁)' + a₁ F₁ = (-4 a₀^2)(1-η^2/2) - a₀^2(1-η^2/2)^2`. -/
theorem innerA1F1_solves_F1 (τ₀ α₁ η τ : ℝ) :
    deriv (deriv (fun ξ ↦ innerA1F1 τ₀ α₁ ξ τ)) η -
        (1 / 2 : ℝ) * η * deriv (fun ξ ↦ innerA1F1 τ₀ α₁ ξ τ) η + innerA1F1 τ₀ α₁ η τ =
      (-4 * (innerA0 τ₀ τ) ^ 2) * (1 - η ^ 2 / 2) - (innerA0 τ₀ τ) ^ 2 * (1 - η ^ 2 / 2) ^ 2 := by
  set c : ℝ := (τ + τ₀) ^ 2; have h1 (ξ : ℝ) : deriv (fun z ↦ innerA1F1 τ₀ α₁ z τ) ξ =
      -(5 / 16 : ℝ) / c * ξ + (1 / 16 : ℝ) / c * ξ ^ 3 - (α₁ / c) * ξ :=
    ((((((hasDerivAt_pow 2 ξ).const_mul (-(5 / 32 : ℝ) / c)).fun_add
      ((hasDerivAt_pow 4 ξ).const_mul ((1 / 64 : ℝ) / c))).fun_add
      (((hasDerivAt_const ξ 1).fun_sub ((hasDerivAt_pow 2 ξ).div_const 2)).const_mul
        (α₁ / c))).deriv).trans (by norm_num; ring))
  rw [show deriv (deriv (fun z ↦ innerA1F1 τ₀ α₁ z τ)) η =
      -(5 / 16 : ℝ) / c + (3 / 16 : ℝ) / c * η ^ 2 - α₁ / c by
      rw [funext h1]; exact ((((hasDerivAt_id' η).const_mul (-(5 / 16 : ℝ) / c)).fun_add
        ((hasDerivAt_pow 3 η).const_mul ((1 / 16 : ℝ) / c))).fun_sub
        ((hasDerivAt_id' η).const_mul (α₁ / c))).deriv.trans (by norm_num; ring),
    h1 η, innerA1F1_def, innerA0_def, show (1 / (4 * (τ + τ₀))) ^ 2 =
      (1 / 16 : ℝ) / (τ + τ₀) ^ 2 by rw [div_pow, one_pow, mul_pow, ← div_div]; norm_num]; ring
/-- Outer-region PDE equivalence under `ζ = η / √(τ + τ₀)` for `τ + τ₀ > 0`. -/
theorem outerScale_pde_iff {F : ℝ → ℝ → ℝ} {τ₀ η τ : ℝ} (hS : 0 < τ + τ₀)
    (hF_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) (η / Real.sqrt (τ + τ₀), τ))
    (hF_ζ : ∀ᶠ ζ in 𝓝 (η / Real.sqrt (τ + τ₀)), DifferentiableAt ℝ (fun z ↦ F z τ) ζ)
    (hF_ζζ : DifferentiableAt ℝ (fun ζ ↦ deriv (fun z ↦ F z τ) ζ) (η / Real.sqrt (τ + τ₀))) :
    let f : ℝ → ℝ → ℝ := fun y s ↦ F (y / Real.sqrt (s + τ₀)) s
    let ζ : ℝ := η / Real.sqrt (τ + τ₀); let S : ℝ := τ + τ₀
    deriv (f η) τ + f η τ + (1 / 2 : ℝ) * η * deriv (fun y ↦ f y τ) η =
        deriv (deriv (fun y ↦ f y τ)) η + (f η τ) ^ 2 ↔
      deriv (F ζ) τ - ζ / (2 * S) * deriv (fun z ↦ F z τ) ζ + F ζ τ +
          (1 / 2 : ℝ) * ζ * deriv (fun z ↦ F z τ) ζ =
        S⁻¹ * deriv (deriv (fun z ↦ F z τ)) ζ + (F ζ τ) ^ 2 := by
  set S : ℝ := τ + τ₀; set ζ : ℝ := η / Real.sqrt S; have hsq := Real.sq_sqrt hS.le
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s + τ₀)) (1 / (2 * Real.sqrt S)) τ := by
    simpa [Function.comp_def, div_eq_mul_inv] using
      (Real.hasDerivAt_sqrt hS.ne').comp τ ((hasDerivAt_id' τ).add_const τ₀)
  have hg : HasDerivAt (fun s : ℝ ↦ η / Real.sqrt (s + τ₀)) (-ζ / (2 * S)) τ :=
    ((hasDerivAt_const τ η).fun_div hsqrt (Real.sqrt_pos.mpr hS).ne').congr_deriv (by
      rw [show (0 * Real.sqrt S - η * (1 / (2 * Real.sqrt S))) / Real.sqrt S ^ 2 =
        -(η / Real.sqrt S) / (2 * Real.sqrt S ^ 2) by ring, hsq])
  obtain ⟨hd1, hd2⟩ := deriv2_affine_div (F := fun z ↦ F z τ) (a := (Real.sqrt S)⁻¹) (b := 0)
    (c := 1) (y := η) (y' := ζ) (by dsimp [ζ]; ring) hF_ζ hF_ζζ
  dsimp only; rw [show deriv (fun s ↦ F (η / Real.sqrt (s + τ₀)) s) τ = deriv (F ζ) τ -
      ζ / (2 * S) * deriv (fun z ↦ F z τ) ζ by
      rw [(hasDerivAt_uncurry_comp2 hF_diff hg (hasDerivAt_id' τ)).deriv]; ring,
    show (fun y ↦ F (y / Real.sqrt (τ + τ₀)) τ) = fun y ↦ F ((Real.sqrt S)⁻¹ * y + 0) τ / 1
      from funext fun y ↦ by simp [S, div_eq_mul_inv, mul_comm], hd1, hd2, div_one, div_one,
    inv_pow, hsq, show (1 / 2 : ℝ) * η * ((Real.sqrt S)⁻¹ * deriv (fun z ↦ F z τ) ζ) =
      (1 / 2 : ℝ) * ζ * deriv (fun z ↦ F z τ) ζ by dsimp [ζ]; ring]
/-- Leading-order outer self-similar profile `f₀(ζ) = 1 / (1 + α₀ ζ^2 / 2)`. -/
def outerF0 (α₀ ζ : ℝ) : ℝ := 1 / (1 + α₀ * ζ ^ 2 / 2)
/-- Definitional unfolding of `outerF0`. -/
theorem outerF0_def (α₀ ζ : ℝ) : outerF0 α₀ ζ = 1 / (1 + α₀ * ζ ^ 2 / 2) := rfl
private lemma hasDerivAt_D {α₀ ζ : ℝ} : HasDerivAt (fun ξ : ℝ ↦ 1 + α₀ * ξ ^ 2 / 2) (α₀ * ζ) ζ :=
  ((hasDerivAt_const ζ 1).fun_add
    (((hasDerivAt_pow 2 ζ).const_mul α₀).div_const 2)).congr_deriv (by norm_num; ring)
private lemma hasDerivAt_outerF0 {α₀ ζ : ℝ} (hD : 1 + α₀ * ζ ^ 2 / 2 ≠ 0) :
    HasDerivAt (outerF0 α₀) (-(α₀ * ζ) / (1 + α₀ * ζ ^ 2 / 2) ^ 2) ζ :=
  ((hasDerivAt_const ζ 1).fun_div hasDerivAt_D hD).congr_deriv (by ring)
/-- `outerF0` solves `f₀ + (1 / 2) ζ f₀' = f₀^2` wherever `1 + α₀ ζ^2 / 2 ≠ 0`. -/
theorem outerF0_ode {α₀ ζ : ℝ} (hD : 1 + α₀ * ζ ^ 2 / 2 ≠ 0) :
    outerF0 α₀ ζ + (1 / 2 : ℝ) * ζ * deriv (outerF0 α₀) ζ = (outerF0 α₀ ζ) ^ 2 := by
  rw [(hasDerivAt_outerF0 hD).deriv, outerF0_def]; field_simp [hD]; ring
/-- Corrected first-order outer profile `f₁(ζ)`. -/
def outerF1 (α₀ β₁ ζ : ℝ) : ℝ := ((4 * α₀ ^ 2 - α₀) * ζ ^ 2 * Real.log ζ + α₀ -
  2 * α₀ ^ 2 * ζ ^ 2 * Real.log (1 + α₀ * ζ ^ 2 / 2) + β₁ * ζ ^ 2) / (1 + α₀ * ζ ^ 2 / 2) ^ 2
/-- Definitional unfolding of `outerF1`. -/
theorem outerF1_def (α₀ β₁ ζ : ℝ) : outerF1 α₀ β₁ ζ =
    ((4 * α₀ ^ 2 - α₀) * ζ ^ 2 * Real.log ζ + α₀ - 2 * α₀ ^ 2 * ζ ^ 2 *
      Real.log (1 + α₀ * ζ ^ 2 / 2) + β₁ * ζ ^ 2) / (1 + α₀ * ζ ^ 2 / 2) ^ 2 := rfl
/-- Printed outer profile `f₁(ζ)` containing `2 α₀^2 ζ` instead of `2 α₀^2 ζ^2`. -/
def outerF1Tex (α₀ β₁ ζ : ℝ) : ℝ := ((4 * α₀ ^ 2 - α₀) * ζ ^ 2 * Real.log ζ + α₀ -
  2 * α₀ ^ 2 * ζ * Real.log (1 + α₀ * ζ ^ 2 / 2) + β₁ * ζ ^ 2) / (1 + α₀ * ζ ^ 2 / 2) ^ 2
/-- Definitional unfolding of `outerF1Tex`. -/
theorem outerF1Tex_def (α₀ β₁ ζ : ℝ) : outerF1Tex α₀ β₁ ζ =
    ((4 * α₀ ^ 2 - α₀) * ζ ^ 2 * Real.log ζ + α₀ - 2 * α₀ ^ 2 * ζ *
      Real.log (1 + α₀ * ζ ^ 2 / 2) + β₁ * ζ ^ 2) / (1 + α₀ * ζ ^ 2 / 2) ^ 2 := rfl
private lemma outerF1_lhs_operator {N : ℝ → ℝ} {N' α₀ ζ : ℝ}
    (hN : HasDerivAt N N' ζ) (hD : 1 + α₀ * ζ ^ 2 / 2 ≠ 0) :
    (1 / 2 : ℝ) * ζ * deriv (fun ξ ↦ N ξ / (1 + α₀ * ξ ^ 2 / 2) ^ 2) ζ +
        (N ζ / (1 + α₀ * ζ ^ 2 / 2) ^ 2) - 2 * outerF0 α₀ ζ * (N ζ / (1 + α₀ * ζ ^ 2 / 2) ^ 2) =
      ((1 / 2 : ℝ) * ζ * N' - N ζ) / (1 + α₀ * ζ ^ 2 / 2) ^ 2 := by
  have hDd : HasDerivAt (fun ξ : ℝ ↦ (1 + α₀ * ξ ^ 2 / 2) ^ 2)
      (2 * (1 + α₀ * ζ ^ 2 / 2) * (α₀ * ζ)) ζ := by
    simpa using (hasDerivAt_D (α₀ := α₀) (ζ := ζ)).fun_pow 2
  rw [(hN.fun_div hDd (pow_ne_zero 2 hD)).deriv, outerF0_def]
  set u : ℝ := 2 + α₀ * ζ ^ 2; have hu : u ≠ 0 := fun h ↦ hD (by dsimp [u] at h; linarith)
  rw [show 1 + α₀ * ζ ^ 2 / 2 = u / 2 by dsimp [u]; ring]; field_simp [hu]; ring
private lemma outerF0_rhs_eval {α₀ ζ : ℝ} (hD : 0 < 1 + α₀ * ζ ^ 2 / 2) :
    deriv (deriv (outerF0 α₀)) ζ + (1 / 2 : ℝ) * ζ * deriv (outerF0 α₀) ζ =
      (-α₀ - α₀ / 2 * ζ ^ 2 + 3 / 2 * α₀ ^ 2 * ζ ^ 2 - 1 / 4 * α₀ ^ 2 * ζ ^ 4) /
        (1 + α₀ * ζ ^ 2 / 2) ^ 3 := by
  have hev : deriv (outerF0 α₀) =ᶠ[𝓝 ζ] fun ξ ↦ -(α₀ * ξ) / (1 + α₀ * ξ ^ 2 / 2) ^ 2 :=
    Eventually.mono ((isOpen_lt continuous_const (by fun_prop)).mem_nhds hD)
      fun ξ hξ ↦ (hasDerivAt_outerF0 hξ.ne').deriv
  have hD2 : HasDerivAt (fun ξ : ℝ ↦ (1 + α₀ * ξ ^ 2 / 2) ^ 2)
      (2 * (1 + α₀ * ζ ^ 2 / 2) * (α₀ * ζ)) ζ := by
    simpa using (hasDerivAt_D (α₀ := α₀) (ζ := ζ)).fun_pow 2
  have hneg := ((hasDerivAt_id' ζ).const_mul α₀).fun_neg.congr_deriv (by ring : -(α₀ * 1) = -α₀)
  rw [((hneg.fun_div hD2 (pow_ne_zero 2 hD.ne')).congr_of_eventuallyEq hev).deriv,
    (hasDerivAt_outerF0 hD.ne').deriv]; set u : ℝ := 2 + α₀ * ζ ^ 2; have hu : u ≠ 0 := by
    dsimp [u]; linarith
  rw [show 1 + α₀ * ζ ^ 2 / 2 = u / 2 by dsimp [u]; ring]; field_simp [hu]; ring
/-- `outerF1` solves `(1/2) ζ f₁' + f₁ - 2 f₀ f₁ = f₀'' + (1/2) ζ f₀'` for `ζ, 1+α₀ ζ^2/2 > 0`. -/
theorem outerF1_solves_ode {α₀ β₁ ζ : ℝ} (hζ : 0 < ζ) (hD : 0 < 1 + α₀ * ζ ^ 2 / 2) :
    (1 / 2 : ℝ) * ζ * deriv (outerF1 α₀ β₁) ζ + outerF1 α₀ β₁ ζ -
        2 * outerF0 α₀ ζ * outerF1 α₀ β₁ ζ =
      deriv (deriv (outerF0 α₀)) ζ + (1 / 2 : ℝ) * ζ * deriv (outerF0 α₀) ζ := by
  let D := fun ξ : ℝ ↦ 1 + α₀ * ξ ^ 2 / 2; let N := fun ξ : ℝ ↦ (4 * α₀ ^ 2 - α₀) * ξ ^ 2 *
    Real.log ξ + α₀ - 2 * α₀ ^ 2 * ξ ^ 2 * Real.log (D ξ) + β₁ * ξ ^ 2
  have hN : HasDerivAt N ((4 * α₀ ^ 2 - α₀) * (2 * ζ * Real.log ζ + ζ) -
      2 * α₀ ^ 2 * (2 * ζ * Real.log (D ζ) + ζ ^ 2 * (α₀ * ζ / D ζ)) + β₁ * (2 * ζ)) ζ :=
    ((((((hasDerivAt_pow 2 ζ).const_mul (4 * α₀ ^ 2 - α₀)).fun_mul
      (Real.hasDerivAt_log hζ.ne')).add_const α₀).fun_sub ((((hasDerivAt_pow 2 ζ).const_mul
      (2 * α₀ ^ 2)).fun_mul ((Real.hasDerivAt_log hD.ne').comp ζ hasDerivAt_D)))).fun_add
      ((hasDerivAt_pow 2 ζ).const_mul β₁)).congr_deriv (by
        simp only [Function.comp_def]; dsimp [D]; norm_num; field_simp [hζ.ne', hD.ne'])
  rw [show outerF1 α₀ β₁ = fun ξ ↦ N ξ / (D ξ) ^ 2 from funext fun ξ ↦ outerF1_def α₀ β₁ ξ,
    outerF1_lhs_operator hN hD.ne', outerF0_rhs_eval hD]; dsimp [N, D]
  set u : ℝ := 2 + α₀ * ζ ^ 2; have hu : u ≠ 0 := by dsimp [u]; linarith
  rw [show 1 + α₀ * ζ ^ 2 / 2 = u / 2 by dsimp [u]; ring]; field_simp [hu]; ring
/-- **Erratum 3**: at `α₀ = 1/4, β₁ = 0, ζ = 1`, `outerF1Tex` has ODE residual `(4/81) log(9/8)`. -/
theorem erratum3_outerF1Tex_counterexample :
    (1 / 2 : ℝ) * 1 * deriv (outerF1Tex (1 / 4) 0) 1 + outerF1Tex (1 / 4) 0 1 -
        2 * outerF0 (1 / 4) 1 * outerF1Tex (1 / 4) 0 1 -
        (deriv (deriv (outerF0 (1 / 4))) 1 + (1 / 2 : ℝ) * 1 * deriv (outerF0 (1 / 4)) 1) =
      (4 / 81 : ℝ) * Real.log (9 / 8) ∧
    (1 / 2 : ℝ) * 1 * deriv (outerF1Tex (1 / 4) 0) 1 + outerF1Tex (1 / 4) 0 1 -
        2 * outerF0 (1 / 4) 1 * outerF1Tex (1 / 4) 0 1 ≠
      deriv (deriv (outerF0 (1 / 4))) 1 + (1 / 2 : ℝ) * 1 * deriv (outerF0 (1 / 4)) 1 := by
  let D := fun ξ : ℝ ↦ 1 + (1 / 4 : ℝ) * ξ ^ 2 / 2
  let N := fun ξ : ℝ ↦ 1 / 4 - 2 * (1 / 4 : ℝ) ^ 2 * ξ * Real.log (D ξ)
  have hD1 : (0 : ℝ) < D 1 := by dsimp [D]; norm_num
  have hN : HasDerivAt N (-((1 / 8 : ℝ) * Real.log (9 / 8) + 1 / 36)) 1 :=
    ((hasDerivAt_const (1 : ℝ) (1 / 4 : ℝ)).fun_sub ((((hasDerivAt_id' 1).const_mul
      (2 * (1 / 4 : ℝ) ^ 2)).fun_mul ((Real.hasDerivAt_log hD1.ne').comp (1 : ℝ)
        (hasDerivAt_D (α₀ := 1 / 4) (ζ := 1)))))).congr_deriv (by
          dsimp [D, Function.comp_def]; norm_num)
  have hres : (1 / 2 : ℝ) * 1 * deriv (outerF1Tex (1 / 4) 0) 1 + outerF1Tex (1 / 4) 0 1 -
      2 * outerF0 (1 / 4) 1 * outerF1Tex (1 / 4) 0 1 - (deriv (deriv (outerF0 (1 / 4))) 1 +
      (1 / 2 : ℝ) * 1 * deriv (outerF0 (1 / 4)) 1) = (4 / 81 : ℝ) * Real.log (9 / 8) := by
    rw [show outerF1Tex (1 / 4) 0 = fun ξ ↦ N ξ / (D ξ) ^ 2 from funext fun ξ ↦ by
        dsimp [N, D]; rw [outerF1Tex_def]; ring,
      outerF1_lhs_operator hN hD1.ne', outerF0_rhs_eval hD1]; dsimp [N, D]; norm_num; ring
  have hpos : 0 < (4 / 81 : ℝ) * Real.log (9 / 8) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  exact ⟨hres, fun h ↦ hpos.ne' (by linarith)⟩
/-- Outer-to-inner matching (`α₀ = 1/4`): the `(τ + τ₀)^2`-rescaled discrepancy tends to
`-α₁ + (β₁ + 3/32 + α₁/2) η²`, vanishing after `+ α₁ / (τ + τ₀)^2` (`η ≠ 0`) iff
`β₁ = -3/32 - α₁/2`. -/
theorem outerF_beta1_matching (τ₀ α₁ β₁ η : ℝ) :
    Tendsto (fun τ : ℝ ↦ (τ + τ₀) ^ 2 * (outerF0 (1 / 4) (η / Real.sqrt (τ + τ₀)) +
      (τ + τ₀)⁻¹ * outerF1 (1 / 4) β₁ (η / Real.sqrt (τ + τ₀)) -
      (1 + innerA0 τ₀ τ * (1 - η ^ 2 / 2) + innerA1F1 τ₀ α₁ η τ)))
      atTop (𝓝 (-α₁ + (β₁ + 3 / 32 + α₁ / 2) * η ^ 2)) ∧
      (η ≠ 0 → (Tendsto (fun τ : ℝ ↦ (τ + τ₀) ^ 2 * (outerF0 (1 / 4) (η / Real.sqrt (τ + τ₀)) +
        (τ + τ₀)⁻¹ * outerF1 (1 / 4) β₁ (η / Real.sqrt (τ + τ₀)) + α₁ / (τ + τ₀) ^ 2 -
        (1 + innerA0 τ₀ τ * (1 - η ^ 2 / 2) + innerA1F1 τ₀ α₁ η τ)))
          atTop (𝓝 0) ↔ β₁ = -3 / 32 - α₁ / 2)) := by
  have hS_top : Tendsto (fun τ : ℝ ↦ τ + τ₀) atTop atTop :=
    tendsto_atTop_add_const_right atTop τ₀ tendsto_id
  have hinv : Tendsto (fun τ : ℝ ↦ (τ + τ₀)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hS_top
  have hD : Tendsto (fun τ : ℝ ↦ 1 + (1 / 8 : ℝ) * (η ^ 2 / (τ + τ₀))) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (1 : ℝ))).add ((hinv.const_mul (η ^ 2)).const_mul (1 / 8 : ℝ))
  have hlog : Tendsto (fun τ ↦ Real.log (1 + (1 / 8 : ℝ) * (η ^ 2 / (τ + τ₀)))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hD
  have ht1 : Tendsto (fun τ : ℝ ↦ -(η ^ 6 / 512) * (τ + τ₀)⁻¹ /
      (1 + (1 / 8 : ℝ) * (η ^ 2 / (τ + τ₀)))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -(η ^ 6 / 512) * 0 / 1 by ring]
    exact ((hinv.const_mul (-(η ^ 6 / 512))).div hD one_ne_zero).congr fun _ ↦ rfl
  have ht2 : Tendsto (fun τ : ℝ ↦ (-(1 / 8 : ℝ) * η ^ 2 * Real.log (1 + (1 / 8 : ℝ) *
      (η ^ 2 / (τ + τ₀))) - (β₁ - 1 / 16) * (1 / 4 : ℝ) * η ^ 4 * (τ + τ₀)⁻¹ - (β₁ - 1 / 16) *
      η ^ 6 / 64 * (τ + τ₀)⁻¹ ^ 2 - 1 / 256 * η ^ 4 * (τ + τ₀)⁻¹) / (1 + (1 / 8 : ℝ) *
      (η ^ 2 / (τ + τ₀))) ^ 2) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = (-(1 / 8 : ℝ) * η ^ 2 * 0 - (β₁ - 1 / 16) * (1 / 4 : ℝ) * η ^ 4 * 0 -
      (β₁ - 1 / 16) * η ^ 6 / 64 * 0 ^ 2 - 1 / 256 * η ^ 4 * 0) / 1 ^ 2 by ring]
    exact (((((hlog.const_mul (-(1 / 8 : ℝ) * η ^ 2)).sub (hinv.const_mul ((β₁ - 1 / 16) *
      (1 / 4 : ℝ) * η ^ 4))).sub ((hinv.pow 2).const_mul ((β₁ - 1 / 16) * η ^ 6 / 64))).sub
      (hinv.const_mul (1 / 256 * η ^ 4))).div (hD.pow 2) (by norm_num)).congr fun _ ↦ rfl
  set Δ₁ : ℝ → ℝ := fun τ ↦ (τ + τ₀) ^ 2 * (outerF0 (1 / 4) (η / Real.sqrt (τ + τ₀)) +
    (τ + τ₀)⁻¹ * outerF1 (1 / 4) β₁ (η / Real.sqrt (τ + τ₀)) -
    (1 + innerA0 τ₀ τ * (1 - η ^ 2 / 2) + innerA1F1 τ₀ α₁ η τ))
  have hlim1 : Tendsto Δ₁ atTop (𝓝 (-α₁ + (β₁ + 3 / 32 + α₁ / 2) * η ^ 2)) := by
    refine (by simpa using (ht1.add ht2).add (tendsto_const_nhds (x := -α₁ +
      (β₁ + 3 / 32 + α₁ / 2) * η ^ 2)) : Tendsto _ atTop (𝓝 (-α₁ + (β₁ + 3 / 32 + α₁ / 2) *
        η ^ 2))).congr' ((hS_top.eventually_gt_atTop 0).mono fun τ hS ↦ ?_)
    dsimp [Δ₁]; rw [outerF0_def, outerF1_def, innerA0_def, innerA1F1_def,
      show (η / Real.sqrt (τ + τ₀)) ^ 2 = η ^ 2 / (τ + τ₀) by rw [div_pow, Real.sq_sqrt hS.le],
      show (4 * (1 / 4 : ℝ) ^ 2 - 1 / 4) * (η ^ 2 / (τ + τ₀)) *
        Real.log (η / Real.sqrt (τ + τ₀)) = 0 by ring,
      show 1 / 4 * (η ^ 2 / (τ + τ₀)) / 2 = 1 / 8 * (η ^ 2 / (τ + τ₀)) by ring]
    field_simp [hS.ne', show (1 : ℝ) + 1 / 8 * (η ^ 2 / (τ + τ₀)) ≠ 0 by positivity,
      show (8 : ℝ) * (τ + τ₀) + η ^ 2 ≠ 0 by positivity]; ring
  refine ⟨hlim1, fun hη ↦ ?_⟩
  have hlim2 : Tendsto (fun τ : ℝ ↦ (τ + τ₀) ^ 2 * (outerF0 (1 / 4) (η / Real.sqrt (τ + τ₀)) +
      (τ + τ₀)⁻¹ * outerF1 (1 / 4) β₁ (η / Real.sqrt (τ + τ₀)) + α₁ / (τ + τ₀) ^ 2 -
      (1 + innerA0 τ₀ τ * (1 - η ^ 2 / 2) + innerA1F1 τ₀ α₁ η τ)))
      atTop (𝓝 ((β₁ + 3 / 32 + α₁ / 2) * η ^ 2)) := by
    rw [show (β₁ + 3 / 32 + α₁ / 2) * η ^ 2 = -α₁ + (β₁ + 3 / 32 + α₁ / 2) * η ^ 2 + α₁ by ring]
    exact (hlim1.add_const α₁).congr' ((hS_top.eventually_gt_atTop 0).mono fun τ hS ↦ by
      dsimp [Δ₁]; field_simp [hS.ne']; ring)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · linarith [(mul_eq_zero.mp (tendsto_nhds_unique hlim2 h)).resolve_right (pow_ne_zero 2 hη)]
  · subst h; simpa [show (-3 / 32 - α₁ / 2 + 3 / 32 + α₁ / 2) * η ^ 2 = 0 by ring] using hlim2
/-- Even solvability integral `H(η) = ∫ s in 0..η, √π exp(s^2 / 4) erf(s / 2)`. -/
def innerH (η : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..η, Real.sqrt Real.pi * Real.exp (s ^ 2 / 4) * TauCeti.Real.erf (s / 2)
/-- Definitional unfolding of `innerH`. -/
theorem innerH_def (η : ℝ) : innerH η =
    ∫ s in (0 : ℝ)..η, Real.sqrt Real.pi * Real.exp (s ^ 2 / 4) * TauCeti.Real.erf (s / 2) := rfl
/-- `innerH` is an even function: `innerH (-η) = innerH η` for all `η : ℝ`. -/
theorem innerH_even (η : ℝ) : innerH (-η) = innerH η := by
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := η)
    fun s : ℝ ↦ Real.sqrt Real.pi * Real.exp (s ^ 2 / 4) * TauCeti.Real.erf (s / 2)
  simp only [neg_zero, neg_sq, neg_div, TauCeti.Real.erf_neg, mul_neg] at hcomp
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm 0 (-η)] at hcomp
  exact neg_inj.mp hcomp.symm
/-- Derivative of `innerH`: `HasDerivAt innerH (√π exp(η^2 / 4) erf(η / 2)) η`. -/
theorem hasDerivAt_innerH (η : ℝ) :
    HasDerivAt innerH (Real.sqrt Real.pi * Real.exp (η ^ 2 / 4) * TauCeti.Real.erf (η / 2)) η :=
  (((continuous_const.mul (Real.continuous_exp.comp ((continuous_pow 2).div_const 4))).mul
    (TauCeti.Real.continuous_erf.comp (continuous_id.div_const 2))).integral_hasStrictDerivAt
    0 η).hasDerivAt
/-- Derivative of `innerH` in `deriv` form. -/
theorem deriv_innerH (η : ℝ) : deriv innerH η =
    Real.sqrt Real.pi * Real.exp (η ^ 2 / 4) * TauCeti.Real.erf (η / 2) :=
  (hasDerivAt_innerH η).deriv
private lemma hasDerivAt_deriv_innerH (η : ℝ) :
    HasDerivAt (deriv innerH) ((1 / 2 : ℝ) * η * deriv innerH η + 1) η := by
  have hexp := (((hasDerivAt_pow 2 η).div_const 4).exp.const_mul (Real.sqrt Real.pi)).congr_deriv
    (by norm_num; ring : _ = Real.sqrt Real.pi * Real.exp (η ^ 2 / 4) * (η / 2))
  have herf : HasDerivAt (fun s : ℝ ↦ TauCeti.Real.erf (s / 2))
      (1 / Real.sqrt Real.pi * Real.exp (-(η / 2) ^ 2)) η := by
    simpa [Function.comp_def] using ((TauCeti.Real.hasDerivAt_erf (η / 2)).comp η
      ((hasDerivAt_id' η).div_const 2)).congr_deriv (by ring)
  refine ((hexp.fun_mul herf).congr_of_eventuallyEq
    (Eventually.of_forall deriv_innerH)).congr_deriv ?_
  rw [deriv_innerH, show Real.sqrt Real.pi * Real.exp (η ^ 2 / 4) * (1 / Real.sqrt Real.pi *
      Real.exp (-(η / 2) ^ 2)) = 1 by rw [mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add,
      show η ^ 2 / 4 + -(η / 2) ^ 2 = 0 by ring, Real.exp_zero, mul_one,
      mul_one_div_cancel (Real.sqrt_pos.mpr Real.pi_pos).ne']]; ring
/-- `innerH` satisfies `H''(η) - (1 / 2) η H'(η) = 1` for all `η : ℝ`. -/
theorem innerH_ode (η : ℝ) : deriv (deriv innerH) η - (1 / 2 : ℝ) * η * deriv innerH η = 1 := by
  linarith [(hasDerivAt_deriv_innerH η).deriv]
/-- Large-`η` asymptotic `H'(η) / (√π exp(η^2 / 4)) → 1` as `η → +∞`. -/
theorem innerH'_asympt :
    Tendsto (fun η : ℝ ↦ deriv innerH η / (Real.sqrt Real.pi * Real.exp (η ^ 2 / 4))) atTop (𝓝 1) :=
  (TauCeti.Real.tendsto_erf_atTop.comp (tendsto_id.atTop_div_const zero_lt_two)).congr fun η ↦ by
    dsimp [Function.comp_def]; rw [deriv_innerH]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.exp_pos (η ^ 2 / 4)).ne']
private lemma innerH'_two_term_bounds {s : ℝ} (hs : 0 < s) :
    0 < deriv innerH s - Real.sqrt Real.pi * Real.exp (s ^ 2 / 4) + 2 / s ∧
      deriv innerH s - Real.sqrt Real.pi * Real.exp (s ^ 2 / 4) + 2 / s < 4 / s ^ 3 := by
  let R := fun t : ℝ ↦ deriv innerH t - Real.sqrt Real.pi * Real.exp (t ^ 2 / 4)
  let F₁ := fun t : ℝ ↦ Real.exp (-t ^ 2 / 4) * (R t + 2 / t)
  let F₂ := fun t : ℝ ↦ Real.exp (-t ^ 2 / 4) * (R t + 2 / t - 4 / t ^ 3)
  have hexp_neg (t : ℝ) : Real.exp (-t ^ 2 / 4) * R t =
      Real.sqrt Real.pi * (TauCeti.Real.erf (t / 2) - 1) := by
    dsimp [R]; rw [deriv_innerH]; linear_combination Real.sqrt Real.pi *
      (TauCeti.Real.erf (t / 2) - 1) * (by rw [← Real.exp_add, show -t ^ 2 / 4 + t ^ 2 / 4 = 0 by
        ring, Real.exp_zero] : Real.exp (-t ^ 2 / 4) * Real.exp (t ^ 2 / 4) = 1)
  have hexp_d (t : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / 4))
      (-(t / 2) * Real.exp (-t ^ 2 / 4)) t :=
    (((hasDerivAt_pow 2 t).neg.div_const 4).exp).congr_deriv (by norm_num; ring)
  have hER_d (t : ℝ) : HasDerivAt (fun u ↦ Real.exp (-u ^ 2 / 4) * R u)
      (Real.exp (-t ^ 2 / 4)) t := by
    have herf : HasDerivAt (fun u ↦ TauCeti.Real.erf (u / 2) - 1)
        (2 / Real.sqrt Real.pi * Real.exp (-(t / 2) ^ 2) * (1 / 2)) t := by
      simpa [Function.comp_def] using
        ((TauCeti.Real.hasDerivAt_erf (t / 2)).comp t ((hasDerivAt_id' t).div_const 2)).sub_const 1
    exact ((herf.const_mul (Real.sqrt Real.pi)).congr_deriv (by
      rw [show -(t / 2) ^ 2 = -t ^ 2 / 4 by ring]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne'])).congr_of_eventuallyEq
      (Eventually.of_forall hexp_neg)
  have hF₁_d (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt F₁ (-(2 / t ^ 2) * Real.exp (-t ^ 2 / 4)) t :=
    (((hER_d t).add ((hexp_d t).mul (hasDerivAt_const_div 2 (mem_Ioi.mp ht).ne'))
      ).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by dsimp [F₁]; ring)).congr_deriv
      (by field_simp [(mem_Ioi.mp ht).ne']; ring)
  have hF₂_d (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt F₂ ((12 / t ^ 4) * Real.exp (-t ^ 2 / 4)) t :=
    (((hF₁_d t ht).add ((hexp_d t).mul ((hasDerivAt_const_div_cube 4 (mem_Ioi.mp ht).ne').neg))
      ).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by dsimp [F₁, F₂]; ring)).congr_deriv
      (by norm_num; field_simp [(mem_Ioi.mp ht).ne']; ring)
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2 / 4)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.atBot_div_const (by norm_num : (0 : ℝ) < 4)
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))))
  have hER0 : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2 / 4) * R t) atTop (𝓝 0) := by
    rw [funext hexp_neg, show (0 : ℝ) = Real.sqrt Real.pi * (1 - 1) by ring]
    exact ((TauCeti.Real.tendsto_erf_atTop.comp (tendsto_id.atTop_div_const zero_lt_two)).sub
      tendsto_const_nhds).const_mul (Real.sqrt Real.pi)
  have h20 : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2 / 4) * (2 / t)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hexp0.mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2)
  have h40 : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2 / 4) * (4 / t ^ 3)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hexp0.mul
      (((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_pow_atTop (by decide : 3 ≠ 0))).const_mul 4)
  have hanti : StrictAntiOn F₁ (Ioi 0) := strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun t ht ↦ (hF₁_d t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [interior_Ioi] at ht; rw [(hF₁_d t ht).deriv]; have := mem_Ioi.mp ht
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (Real.exp_pos _)
  have hmono : StrictMonoOn F₂ (Ioi 0) := strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht ↦ (hF₂_d t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [interior_Ioi] at ht; rw [(hF₂_d t ht).deriv]; have := mem_Ioi.mp ht; positivity
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  have hpos1 := lt_of_le_of_lt (le_of_tendsto (by simpa [F₁, mul_add] using hER0.add h20)
    ((eventually_ge_atTop (s + 1)).mono fun t ht ↦ hanti.antitoneOn hs1 (hs1.trans_le ht) ht))
    (hanti hs hs1 (by linarith))
  have hneg2 := lt_of_lt_of_le (hmono hs hs1 (by linarith)) (ge_of_tendsto
    (by simpa [F₂, mul_add, mul_sub] using (hER0.add h20).sub h40)
    ((eventually_ge_atTop (s + 1)).mono fun t ht ↦ hmono.monotoneOn hs1 (hs1.trans_le ht) ht))
  exact ⟨pos_of_mul_pos_right hpos1 (Real.exp_pos _).le,
    by linarith [neg_of_mul_neg_right hneg2 (Real.exp_pos _).le]⟩
/-- Two-term derivative asymptotic (`H'(η) ~ √π exp(η^2/4) - 2/η`) and `(2 √π / η) exp(η^2/4)`,
`-2 log η` forms in `innerH` (`apeq:Hforms`). -/
theorem innerH_forms_asympt : let E : ℝ → ℝ := fun s ↦ Real.sqrt Real.pi * Real.exp (s ^ 2 / 4)
    let R : ℝ → ℝ := fun s ↦ deriv innerH s - E s
    let H_exp : ℝ → ℝ := fun η ↦ 2 * Real.sqrt Real.pi / η * Real.exp (η ^ 2 / 4)
    Tendsto (fun η : ℝ ↦ η * R η) atTop (𝓝 (-2)) ∧
      (∀ η : ℝ, innerH η = innerH 1 + (∫ s in (1 : ℝ)..η, E s) + (∫ s in (1 : ℝ)..η, R s)) ∧
      Tendsto (fun η : ℝ ↦ (∫ s in (1 : ℝ)..η, E s) / H_exp η) atTop (𝓝 1) ∧
      (∃ C : ℝ, Tendsto (fun η : ℝ ↦ (∫ s in (1 : ℝ)..η, R s) - (-2 * Real.log η))
        atTop (𝓝 C)) ∧ Tendsto (fun η : ℝ ↦ innerH η / H_exp η) atTop (𝓝 1) := by
  let E := fun s : ℝ ↦ Real.sqrt Real.pi * Real.exp (s ^ 2 / 4)
  let R := fun s : ℝ ↦ deriv innerH s - E s
  let H_exp := fun η : ℝ ↦ 2 * Real.sqrt Real.pi / η * Real.exp (η ^ 2 / 4)
  have hE_c : Continuous E := by dsimp [E]; fun_prop
  have hH'_c : Continuous (deriv innerH) := by rw [funext deriv_innerH]; fun_prop
  have hR_c : Continuous R := hH'_c.sub hE_c
  have h4sq : Tendsto (fun η : ℝ ↦ 4 / η ^ 2) atTop (𝓝 0) := by simpa [div_eq_mul_inv] using
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).const_mul 4
  have h1 : Tendsto (fun η : ℝ ↦ η * R η) atTop (𝓝 (-2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (-2 : ℝ))).add h4sq)
      ((eventually_gt_atTop (0 : ℝ)).mono fun η hη ↦ by
        have hm := mul_pos hη (innerH'_two_term_bounds hη).1
        rw [show η * (R η + 2 / η) = η * R η + 2 by field_simp [hη.ne']] at hm; linarith)
      ((eventually_gt_atTop (0 : ℝ)).mono fun η hη ↦ by
        have hm := mul_lt_mul_of_pos_left (innerH'_two_term_bounds hη).2 hη
        rw [show η * (R η + 2 / η) = η * R η + 2 by field_simp [hη.ne'],
          show η * (4 / η ^ 3) = 4 / η ^ 2 by field_simp [hη.ne']] at hm; linarith)
  have h2 (η : ℝ) : innerH η = innerH 1 + (∫ s in (1 : ℝ)..η, E s) + (∫ s in (1 : ℝ)..η, R s) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hasDerivAt_innerH
      s).congr_deriv (deriv_innerH s).symm) (hH'_c.intervalIntegrable (1 : ℝ) η)
    have hadd := intervalIntegral.integral_add (hE_c.intervalIntegrable (μ := volume) (1 : ℝ) η)
      (hR_c.intervalIntegrable (μ := volume) (1 : ℝ) η)
    rw [intervalIntegral.integral_congr fun s _ ↦ add_sub_cancel (E s) (deriv innerH s)] at hadd
    linarith [hftc, hadd]
  have hcomp_exp : Tendsto (fun η : ℝ ↦ (η ^ 2 / 4) ^ 1 * Real.exp (-(η ^ 2 / 4))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 4) (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  have hHexp_top : Tendsto H_exp atTop atTop := by
    have hsq : Tendsto (fun η : ℝ ↦ η * Real.exp (-(η ^ 2 / 4))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hcomp_exp.const_mul 4) ((eventually_ge_atTop (1 : ℝ)).mono fun _ _ ↦ by
          positivity) ((eventually_ge_atTop (1 : ℝ)).mono fun η hη ↦ by
          simpa [pow_one, mul_assoc] using mul_le_mul_of_nonneg_right
            (by nlinarith : η ≤ 4 * (η ^ 2 / 4)) (Real.exp_pos _).le)
    have hinv_lim : Tendsto (fun η ↦ (H_exp η)⁻¹) atTop (𝓝 0) :=
      (by simpa using hsq.const_mul (1 / (2 * Real.sqrt Real.pi)) : Tendsto (fun η ↦ 1 /
        (2 * Real.sqrt Real.pi) * (η * Real.exp (-(η ^ 2 / 4)))) atTop (𝓝 0)).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun η hη ↦ by
          dsimp [H_exp]; rw [Real.exp_neg]
          field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hη.ne', (Real.exp_pos _).ne'])
    exact (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hinv_lim,
      (eventually_gt_atTop (0 : ℝ)).mono fun η hη ↦ by
        change 0 < (H_exp η)⁻¹; dsimp [H_exp]; positivity⟩)).congr fun η ↦ inv_inv (H_exp η)
  have h3 : Tendsto (fun η : ℝ ↦ (∫ s in (1 : ℝ)..η, E s) / H_exp η) atTop (𝓝 1) := by
    let E₁ := fun s : ℝ ↦ (2 * Real.sqrt Real.pi / s + 8 * Real.sqrt Real.pi / s ^ 3) *
      Real.exp (s ^ 2 / 4)
    have hexp_d (s : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (x ^ 2 / 4))
        ((s / 2) * Real.exp (s ^ 2 / 4)) s :=
      (((hasDerivAt_pow 2 s).div_const 4).exp).congr_deriv (by norm_num; ring)
    have hH_d (s : ℝ) (hs : s ≠ 0) : HasDerivAt H_exp (E s * (1 - 2 / s ^ 2)) s :=
      ((hasDerivAt_const_div (2 * Real.sqrt Real.pi) hs).mul (hexp_d s)).congr_deriv
        (by dsimp [E]; field_simp [hs]; ring)
    have hE₁_d (s : ℝ) (hs : s ≠ 0) : HasDerivAt E₁ (E s * (1 + 2 / s ^ 2 - 24 / s ^ 4)) s :=
      (((hH_d s hs).add ((hasDerivAt_const_div_cube (8 * Real.sqrt Real.pi) hs).mul (hexp_d s))
        ).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by dsimp [E₁, H_exp]; ring)
        ).congr_deriv (by norm_num; dsimp [E]; field_simp [hs]; ring)
    have hsp (η : ℝ) := (intervalIntegral.integral_add_adjacent_intervals
      (hE_c.intervalIntegrable (μ := volume) 1 4) (hE_c.intervalIntegrable 4 η)).symm
    have hlow : Tendsto (fun η ↦ 1 + ((∫ s in (1 : ℝ)..(4 : ℝ), E s) - H_exp 4) / H_exp η)
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hHexp_top)
    have hhigh : Tendsto (fun η ↦ 1 + 4 / η ^ 2 +
        ((∫ s in (1 : ℝ)..(4 : ℝ), E s) - E₁ 4) / H_exp η) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h4sq).add
        (tendsto_const_nhds.div_atTop hHexp_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ((eventually_ge_atTop (4 : ℝ)).mono
      fun η hη ↦ ?_) ((eventually_ge_atTop (4 : ℝ)).mono fun η hη ↦ ?_)
    · have hH_pos : 0 < H_exp η := by dsimp [H_exp]; positivity
      have hi : IntervalIntegrable (fun s ↦ E s * (1 - 2 / s ^ 2)) volume 4 η :=
        (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hη)
          (hE_c.continuousOn.mul (continuousOn_const.sub (contOn_div_pow 2 2 (by norm_num))))
      have hle : H_exp η - H_exp 4 ≤ ∫ s in (4 : ℝ)..η, E s :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hH_d s (by
          rw [uIcc_of_le hη] at hs; linarith [hs.1])) hi ▸
        intervalIntegral.integral_mono_on hη hi (hE_c.intervalIntegrable _ _) fun s hs ↦
          mul_le_of_le_one_right (by dsimp [E]; positivity)
            (by linarith [div_pos zero_lt_two (pow_pos (by linarith [hs.1] : 0 < s) 2)])
      rw [show 1 + ((∫ s in (1 : ℝ)..4, E s) - H_exp 4) / H_exp η =
        (H_exp η + (∫ s in (1 : ℝ)..4, E s) - H_exp 4) / H_exp η by field_simp [hH_pos.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith [hsp η]) hH_pos.le
    · have hη0 : 0 < η := by linarith
      have hH_pos : 0 < H_exp η := by dsimp [H_exp]; positivity
      have hi : IntervalIntegrable (fun s ↦ E s * (1 + 2 / s ^ 2 - 24 / s ^ 4)) volume 4 η :=
        (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hη) (hE_c.continuousOn.mul
          ((continuousOn_const.add (contOn_div_pow 2 2 (by norm_num))).sub
            (contOn_div_pow 24 4 (by norm_num))))
      have hle : ∫ s in (4 : ℝ)..η, E s ≤ E₁ η - E₁ 4 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hE₁_d s (by
          rw [uIcc_of_le hη] at hs; linarith [hs.1])) hi ▸
        intervalIntegral.integral_mono_on hη (hE_c.intervalIntegrable _ _) hi fun s hs ↦
          le_mul_of_one_le_right (by dsimp [E]; positivity) (by
            have hs0 : (0 : ℝ) < s := by linarith [hs.1]
            linarith [div_nonneg (show 0 ≤ 2 * s ^ 2 - 24 by nlinarith [hs.1])
              (pow_nonneg hs0.le 4), show 2 / s ^ 2 - 24 / s ^ 4 =
              (2 * s ^ 2 - 24) / s ^ 4 by field_simp [hs0.ne']])
      rw [show 1 + 4 / η ^ 2 + ((∫ s in (1 : ℝ)..4, E s) - E₁ 4) / H_exp η = (E₁ η +
        (∫ s in (1 : ℝ)..4, E s) - E₁ 4) / H_exp η by
        rw [← show E₁ η / H_exp η = 1 + 4 / η ^ 2 by dsimp [E₁, H_exp]; field_simp
          [(Real.sqrt_pos.mpr Real.pi_pos).ne', hη0.ne', (Real.exp_pos _).ne']; ring]
        field_simp [hH_pos.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith [hsp η]) hH_pos.le
  have h4 : ∃ C : ℝ, Tendsto (fun η : ℝ ↦ (∫ s in (1 : ℝ)..η, R s) - (-2 * Real.log η)) atTop
      (𝓝 C) := by
    let g := fun η : ℝ ↦ ∫ s in (1 : ℝ)..(max 1 η), (R s + 2 / s)
    have hgi (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
        IntervalIntegrable (fun s : ℝ ↦ R s + 2 / s) volume a b :=
      (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab)
        (hR_c.continuousOn.add (by simpa [pow_one] using contOn_div_pow 2 1 ha))
    have hgm : Monotone g := fun a b hab ↦ by
      have h1a : 1 ≤ max 1 a := le_max_left 1 a; have hab' := max_le_max_left 1 hab
      dsimp [g]; rw [(intervalIntegral.integral_add_adjacent_intervals (hgi 1 (max 1 a) one_pos h1a)
        (hgi (max 1 a) (max 1 b) (one_pos.trans_le h1a) hab')).symm]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hab' fun s hs ↦
        (innerH'_two_term_bounds (one_pos.trans_le (h1a.trans hs.1))).1.le)
    have hgb : BddAbove (range g) := ⟨2, by
      rintro _ ⟨η, rfl⟩; dsimp [g]; set m : ℝ := max 1 η; have hm1 : 1 ≤ m := le_max_left 1 η
      have h4i : IntervalIntegrable (fun s : ℝ ↦ 4 / s ^ 3) volume 1 m :=
        (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hm1) (contOn_div_pow 4 3 one_pos)
      linarith [intervalIntegral.integral_mono_on hm1 (hgi 1 m one_pos hm1) h4i fun s hs ↦
        (innerH'_two_term_bounds (one_pos.trans_le hs.1)).2.le, show 0 ≤ 2 / m ^ 2 by positivity,
        show ∫ s in (1 : ℝ)..m, (4 / s ^ 3) = 2 - 2 / m ^ 2 by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ -2 / u ^ 2)
            (fun s hs ↦ by
              rw [uIcc_of_le hm1] at hs; have hs0 := (one_pos.trans_le hs.1).ne'
              exact (((hasDerivAt_const s (-2 : ℝ)).fun_div (hasDerivAt_pow 2 s)
                (pow_ne_zero 2 hs0))).congr_deriv (by norm_num; field_simp [hs0]; ring)) h4i]
          norm_num; ring]⟩
    refine ⟨⨆ η : ℝ, g η, (tendsto_atTop_ciSup hgm hgb).congr' ((eventually_ge_atTop (1 : ℝ)).mono
      fun η hη ↦ ?_)⟩; dsimp [g]; rw [max_eq_right hη]
    have h2i : IntervalIntegrable (fun s : ℝ ↦ 2 / s) volume 1 η :=
      (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hη)
        (by simpa [pow_one] using contOn_div_pow 2 1 one_pos)
    rw [intervalIntegral.integral_add (hR_c.intervalIntegrable _ _) h2i,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ 2 * Real.log u)
        (fun s hs ↦ by rw [uIcc_of_le hη] at hs; exact ((Real.hasDerivAt_log
          (one_pos.trans_le hs.1).ne').const_mul 2).congr_deriv (by ring)) h2i, Real.log_one]; ring
  dsimp only; refine ⟨h1, h2, h3, h4, ?_⟩; obtain ⟨C, hC⟩ := h4
  have hlog_div : Tendsto (fun η : ℝ ↦ (-2 * Real.log η) / H_exp η) atTop (𝓝 0) := by
    have hp1 : Tendsto (fun η : ℝ ↦ -2 * (Real.log η / η)) atTop (𝓝 0) := by
      simpa using (isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul (-2)
    have hp2 : Tendsto (fun η : ℝ ↦ η ^ 2 / (2 * Real.sqrt Real.pi) * Real.exp (-(η ^ 2 / 4)))
        atTop (𝓝 0) := (by simpa using hcomp_exp.const_mul (2 / Real.sqrt Real.pi) : Tendsto
      (fun η ↦ 2 / Real.sqrt Real.pi * ((η ^ 2 / 4) ^ 1 * Real.exp (-(η ^ 2 / 4)))) atTop
      (𝓝 0)).congr fun η ↦ by ring
    exact (by simpa using hp1.mul hp2 : Tendsto (fun η : ℝ ↦ -2 * (Real.log η / η) *
        (η ^ 2 / (2 * Real.sqrt Real.pi) * Real.exp (-(η ^ 2 / 4)))) atTop (𝓝 0)).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun η hη ↦ by
        dsimp [H_exp]; rw [Real.exp_neg]
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hη.ne', (Real.exp_pos _).ne'])
  have hR_div : Tendsto (fun η : ℝ ↦ (∫ s in (1 : ℝ)..η, R s) / H_exp η) atTop (𝓝 0) :=
    (by simpa using (hC.div_atTop hHexp_top).add hlog_div : Tendsto (fun η ↦ ((∫ s in (1 : ℝ)..η,
      R s) - (-2 * Real.log η)) / H_exp η + (-2 * Real.log η) / H_exp η) atTop (𝓝 0)).congr
      fun η ↦ by ring
  refine (by simpa using ((tendsto_const_nhds.div_atTop hHexp_top).add h3).add hR_div :
    Tendsto (fun η : ℝ ↦ innerH 1 / H_exp η + (∫ s in (1 : ℝ)..η, E s) / H_exp η +
      (∫ s in (1 : ℝ)..η, R s) / H_exp η) atTop (𝓝 1)).congr fun η ↦ by
    dsimp only [H_exp]; rw [h2 η, add_div, add_div]
/-- Second-derivative inner function `G₁(η) = 3 a₀^2 η^2 - (da₀ + 4 a₀^2) H(η)`. -/
def innerG1 (a₀ da₀ η : ℝ) : ℝ := 3 * a₀ ^ 2 * η ^ 2 - (da₀ + 4 * a₀ ^ 2) * innerH η
/-- Definitional unfolding of `innerG1`. -/
theorem innerG1_def (a₀ da₀ η : ℝ) : innerG1 a₀ da₀ η =
    3 * a₀ ^ 2 * η ^ 2 - (da₀ + 4 * a₀ ^ 2) * innerH η := rfl
/-- `innerG1` satisfies `G₁'' - (1 / 2) η G₁' = -da₀ + (2 - 3 η^2) a₀^2`. -/
theorem innerG1_ode (a₀ da₀ η : ℝ) :
    deriv (deriv (innerG1 a₀ da₀)) η - (1 / 2 : ℝ) * η * deriv (innerG1 a₀ da₀) η =
      -da₀ + (2 - 3 * η ^ 2) * a₀ ^ 2 := by
  have h1 (ξ : ℝ) : deriv (innerG1 a₀ da₀) ξ =
      6 * a₀ ^ 2 * ξ - (da₀ + 4 * a₀ ^ 2) * deriv innerH ξ :=
    ((((hasDerivAt_pow 2 ξ).const_mul (3 * a₀ ^ 2)).fun_sub (((hasDerivAt_innerH ξ).congr_deriv
      (deriv_innerH ξ).symm).const_mul (da₀ + 4 * a₀ ^ 2))).deriv).trans (by norm_num; ring)
  rw [show deriv (deriv (innerG1 a₀ da₀)) η =
      6 * a₀ ^ 2 - (da₀ + 4 * a₀ ^ 2) * ((1 / 2 : ℝ) * η * deriv innerH η + 1) by
    rw [funext h1]; exact (((hasDerivAt_id' η).const_mul (6 * a₀ ^ 2)).fun_sub
      ((hasDerivAt_deriv_innerH η).const_mul (da₀ + 4 * a₀ ^ 2))).deriv.trans (by ring),
    h1 η]; ring
/-! ### 4. Third Scale, Complex Inner, and Non-Generic Fourth-Order Blow-Up -/
/-- Third-scale logarithmic PDE equivalence (`f(η, τ) = φ(log η, τ) / η^2`, `η > 0`). -/
theorem blowup3rdScale_pde_iff {φ : ℝ → ℝ → ℝ} {η τ : ℝ} (hη : 0 < η)
    (hφ_σ : ∀ᶠ s in 𝓝 (Real.log η), DifferentiableAt ℝ (fun z ↦ φ z τ) s)
    (hφ_σσ : DifferentiableAt ℝ (fun s ↦ deriv (fun z ↦ φ z τ) s) (Real.log η))
    (hφ_τ : DifferentiableAt ℝ (φ (Real.log η)) τ) :
    let f : ℝ → ℝ → ℝ := fun y s ↦ φ (Real.log y) s / y ^ 2; let σ : ℝ := Real.log η
    deriv (f η) τ + f η τ + (1 / 2 : ℝ) * η * deriv (fun y ↦ f y τ) η =
        deriv (deriv (fun y ↦ f y τ)) η + (f η τ) ^ 2 ↔
      deriv (φ σ) τ + (1 / 2 : ℝ) * deriv (fun s ↦ φ s τ) σ =
        Real.exp (-2 * σ) * (deriv (deriv (fun s ↦ φ s τ)) σ -
          5 * deriv (fun s ↦ φ s τ) σ + 6 * φ σ τ + (φ σ τ) ^ 2) := by
  set σ : ℝ := Real.log η
  have hev_d1 : (fun y ↦ deriv (fun z ↦ φ (Real.log z) τ / z ^ 2) y) =ᶠ[𝓝 η]
      fun y ↦ (deriv (fun z ↦ φ z τ) (Real.log y) - 2 * φ (Real.log y) τ) / y ^ 3 :=
    (((Real.continuousAt_log hη.ne').tendsto.eventually hφ_σ).and (Ioi_mem_nhds hη)).mono
      fun y hy ↦ by
      have hc : HasDerivAt (fun z ↦ φ (Real.log z) τ)
          (deriv (fun z ↦ φ z τ) (Real.log y) * y⁻¹) y := by
        simpa [Function.comp_def] using hy.1.hasDerivAt.comp y (Real.hasDerivAt_log hy.2.ne')
      exact (hc.fun_div (hasDerivAt_pow 2 y) (pow_ne_zero 2 hy.2.ne')).deriv.trans
        (by norm_num; field_simp [hy.2.ne'])
  have hd2 : deriv (deriv (fun y ↦ φ (Real.log y) τ / y ^ 2)) η =
      (deriv (deriv (fun s ↦ φ s τ)) σ - 5 * deriv (fun s ↦ φ s τ) σ + 6 * φ σ τ) / η ^ 4 := by
    have hc1 : HasDerivAt (fun y ↦ deriv (fun z ↦ φ z τ) (Real.log y))
        (deriv (deriv (fun s ↦ φ s τ)) σ * η⁻¹) η := by
      simpa [Function.comp_def] using hφ_σσ.hasDerivAt.comp η (Real.hasDerivAt_log hη.ne')
    have hc2 : HasDerivAt (fun y ↦ 2 * φ (Real.log y) τ)
        (2 * (deriv (fun s ↦ φ s τ) σ * η⁻¹)) η := by
      simpa [Function.comp_def] using
        (hφ_σ.self_of_nhds.hasDerivAt.comp η (Real.hasDerivAt_log hη.ne')).const_mul 2
    exact (((hc1.fun_sub hc2).fun_div (hasDerivAt_pow 3 η)
      (pow_ne_zero 3 hη.ne')).congr_of_eventuallyEq hev_d1).deriv.trans
      (by norm_num; field_simp [hη.ne']; ring)
  have hexp : Real.exp (-2 * σ) = (η ^ 2)⁻¹ := by
    rw [show -2 * σ = -(2 * Real.log η) by dsimp [σ]; ring, Real.exp_neg,
      show (2 : ℝ) * Real.log η = Real.log (η ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos hη 2)]
  have hd1 := hev_d1.self_of_nhds; dsimp only at hd1 ⊢
  have hdt : deriv (fun s ↦ φ (Real.log η) s / η ^ 2) τ = deriv (φ σ) τ / η ^ 2 :=
    (hφ_τ.hasDerivAt.div_const (η ^ 2)).deriv
  rw [hdt, hd1, hd2, hexp]; constructor <;> intro h <;> { field_simp [hη.ne'] at h ⊢; linarith }
/-- Conversions of the outer and third-scale profiles back to `(x, t)` variables. -/
theorem blowup_profile_conversion :
    (∀ t_c t x τ₀ : ℝ, t < t_c → 0 < Real.log (1 / (t_c - t)) + τ₀ →
      let η := x / Real.sqrt (t_c - t); let τ := Real.log (1 / (t_c - t))
      let ζ := η / Real.sqrt (τ + τ₀); let C := 8 * τ₀
      outerF0 (1 / 4) ζ / (t_c - t) = (t_c - t + x ^ 2 / (C - 8 * Real.log (t_c - t)))⁻¹) ∧
    (∀ x t τ₀ φ : ℝ, 0 < x → t < 0 →
      let η := x / Real.sqrt (-t); let τ := Real.log (1 / (-t)); let σ := Real.log η
      σ = Real.log x + τ / 2 ∧ (φ / η ^ 2) / (-t) = φ / x ^ 2 ∧
      8 * (τ + τ₀) - 16 * σ = 16 * Real.log (1 / x) + 8 * τ₀) := by
  refine ⟨fun t_c t x τ₀ ht hτ ↦ ?_, fun x t τ₀ φ hx ht ↦ ?_⟩
  · have hdt := sub_pos.mpr ht; dsimp only
    have hlog_inv : Real.log (1 / (t_c - t)) = -Real.log (t_c - t) := by rw [one_div, Real.log_inv]
    have hpos_den : 0 < -Real.log (t_c - t) + τ₀ := by simpa [hlog_inv] using hτ
    have hC_pos : 0 < 8 * τ₀ - 8 * Real.log (t_c - t) := by linarith
    have hpos_sum : 0 < t_c - t + x ^ 2 / (8 * τ₀ - 8 * Real.log (t_c - t)) := by positivity
    rw [outerF0_def, div_pow, div_pow, Real.sq_sqrt hdt.le, Real.sq_sqrt hτ.le, hlog_inv]
    have h8 : 8 * τ₀ - 8 * Real.log (t_c - t) = 8 * (-Real.log (t_c - t) + τ₀) := by ring
    rw [h8] at hC_pos hpos_sum ⊢; field_simp [hdt.ne', hpos_den.ne', hC_pos.ne', hpos_sum.ne']; ring
  · have hmt := neg_pos.mpr ht; have hsq := Real.sq_sqrt hmt.le
    have hlog_rt : Real.log (Real.sqrt (-t)) = Real.log (-t) / 2 := by
      linarith [show 2 * Real.log (Real.sqrt (-t)) = Real.log (-t) by
        rw [show (2 : ℝ) * Real.log (Real.sqrt (-t)) = Real.log (Real.sqrt (-t) ^ 2) by
          rw [Real.log_pow]; norm_num, hsq]]
    have hσ : Real.log (x / Real.sqrt (-t)) = Real.log x + Real.log (1 / (-t)) / 2 := by
      rw [Real.log_div hx.ne' (Real.sqrt_pos.mpr hmt).ne', hlog_rt, one_div, Real.log_inv]; ring
    exact ⟨hσ, by rw [div_pow, hsq]; field_simp [hx.ne', ht.ne],
      by rw [hσ]; simp only [one_div, Real.log_inv]; ring⟩
/-- Small-`x` asymptotic expansion of the third-scale blow-up profile as `x → 0⁺`. -/
theorem blowup_profile_small_x_asympt (C β₁ : ℝ) : (∀ x : ℝ, 0 < x → x < 1 →
      0 < 2 * Real.log (1 / x) + C / 8 → let u_prof : ℝ := (16 * Real.log (1 / x) + C +
        8 * Real.log (16 * Real.log (1 / x) + C) + 64 * β₁) / x ^ 2
      u_prof = (8 / x ^ 2) * (2 * Real.log (1 / x) + Real.log (Real.log (1 / x)) +
        4 * Real.log 2 + C / 8 + 8 * β₁ + Real.log (1 + (C / 8) / (2 * Real.log (1 / x))))) ∧
    Tendsto (fun x : ℝ ↦ (x ^ 2 / 8) * ((16 * Real.log (1 / x) + C +
        8 * Real.log (16 * Real.log (1 / x) + C) + 64 * β₁) / x ^ 2) -
        (2 * Real.log (1 / x) + Real.log (Real.log (1 / x)) + 4 * Real.log 2 + C / 8 + 8 * β₁))
      (𝓝[>] 0) (𝓝 0) := by
  have hlog_eq (x : ℝ) (hx : 0 < x) (hx1 : x < 1) (hC : 0 < 2 * Real.log (1 / x) + C / 8) :
      (16 * Real.log (1 / x) + C + 8 * Real.log (16 * Real.log (1 / x) + C) + 64 * β₁) / x ^ 2 =
        (8 / x ^ 2) * (2 * Real.log (1 / x) + Real.log (Real.log (1 / x)) + 4 * Real.log 2 +
          C / 8 + 8 * β₁ + Real.log (1 + (C / 8) / (2 * Real.log (1 / x)))) := by
    have hL : 0 < Real.log (1 / x) := Real.log_pos (one_lt_one_div hx hx1)
    have hpos2 : 0 < 1 + (C / 8) / (2 * Real.log (1 / x)) := by
      rw [show 1 + (C / 8) / (2 * Real.log (1 / x)) = (2 * Real.log (1 / x) + C / 8) /
        (2 * Real.log (1 / x)) by field_simp [hL.ne']]; exact div_pos hC (by positivity)
    rw [show 16 * Real.log (1 / x) + C = (16 * Real.log (1 / x)) *
        (1 + (C / 8) / (2 * Real.log (1 / x))) by field_simp [hL.ne']; ring,
      Real.log_mul (by positivity) hpos2.ne', Real.log_mul (by norm_num) hL.ne',
      show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    push_cast; field_simp [show Real.log x⁻¹ ≠ 0 by simpa [one_div] using hL.ne']; ring
  refine ⟨hlog_eq, ?_⟩; have hlt : Tendsto (fun x : ℝ ↦ Real.log (1 / x)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).congr fun x ↦ (one_div x).symm)
  have h1 : Tendsto (fun x ↦ 1 + (C / 8) / (2 * Real.log (1 / x))) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop zero_lt_two hlt))
  have h1_log : Tendsto (fun x ↦ Real.log (1 + (C / 8) / (2 * Real.log (1 / x))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  refine h1_log.congr' ?_; filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos,
    hlt.eventually_gt_atTop (max 0 (-C / 16))] with x hx hx01 hL
  rw [hlog_eq x hx hx01.2 (by linarith [lt_of_le_of_lt (le_max_right 0 (-C / 16)) hL])]
  field_simp [hx.ne']; ring
/-- Complex-plane inner scaling around `ζ = I * (2 √2 + (c + ξ) / S)` and `ρ₀(ξ) = 2 φ(-√2 ξ)`. -/
theorem complexBlowup_inner_ode_rescaling : (∀ c ξ S : ℂ, S ≠ 0 →
      let ζ : ℂ := Complex.I * (2 * (Real.sqrt 2 : ℂ) + (c + ξ) / S)
      1 + ζ ^ 2 / 8 = -(c + ξ) / ((Real.sqrt 2 : ℂ) * S) - (c + ξ) ^ 2 / (8 * S ^ 2)) ∧
    (∀ (φ : ℝ → ℝ) (ξ : ℝ), (∀ᶠ w in 𝓝 (-Real.sqrt 2 * ξ), DifferentiableAt ℝ φ w) →
      DifferentiableAt ℝ (deriv φ) (-Real.sqrt 2 * ξ) →
      let ρ₀ : ℝ → ℝ := fun s ↦ 2 * φ (-Real.sqrt 2 * s)
      (Real.sqrt 2 * deriv ρ₀ ξ = -deriv (deriv ρ₀) ξ + (ρ₀ ξ) ^ 2 ↔ deriv (deriv φ)
        (-Real.sqrt 2 * ξ) - deriv φ (-Real.sqrt 2 * ξ) = (φ (-Real.sqrt 2 * ξ)) ^ 2)) := by
  have hsq2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  refine ⟨fun c ξ S hS ↦ ?_, fun φ ξ h1 h2 ↦ ?_⟩
  · have hcsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hsq2
    dsimp only; rw [mul_pow, Complex.I_sq]
    field_simp [hS, (by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne' : (Real.sqrt 2 : ℂ) ≠ 0)]
    ring_nf; simp only [show (Real.sqrt 2 : ℂ) ^ 3 = 2 * (Real.sqrt 2 : ℂ) by rw [pow_succ, hcsq],
      hcsq]; ring
  · obtain ⟨hd1, hd2⟩ := deriv2_affine_div (F := φ) (a := -Real.sqrt 2) (b := 0) (c := 1 / 2)
      (y := ξ) (y' := -Real.sqrt 2 * ξ) (by ring) h1 h2
    dsimp only; rw [show (fun s ↦ 2 * φ (-Real.sqrt 2 * s)) = fun s ↦ φ (-Real.sqrt 2 * s + 0) /
        (1 / 2) from funext fun s ↦ by rw [add_zero]; ring, hd1, hd2,
      show 2 * φ (-Real.sqrt 2 * ξ) = φ (-Real.sqrt 2 * ξ + 0) / (1 / 2) by rw [add_zero]; ring,
      show Real.sqrt 2 * (-Real.sqrt 2 * deriv φ (-Real.sqrt 2 * ξ) / (1 / 2)) =
        -2 * Real.sqrt 2 ^ 2 * deriv φ (-Real.sqrt 2 * ξ) by ring,
      show -((-Real.sqrt 2) ^ 2 * deriv (deriv φ) (-Real.sqrt 2 * ξ) / (1 / 2)) +
        (φ (-Real.sqrt 2 * ξ + 0) / (1 / 2)) ^ 2 = -2 * Real.sqrt 2 ^ 2 *
          deriv (deriv φ) (-Real.sqrt 2 * ξ) + 4 * (φ (-Real.sqrt 2 * ξ + 0)) ^ 2 by ring,
      hsq2, add_zero]; constructor <;> intro h <;> linarith
/-- Complex-plane outer-to-inner matching near `ζ^2 → -8` (`α₀ = 1/4`, `apeq:f1complex`). -/
theorem complexBlowup_outer_inner_matching (β₁ : ℝ) : (∀ z2 w : ℝ, 0 < w → 1 + z2 / 8 = w →
      ((4 * (1 / 4 : ℝ) ^ 2 - 1 / 4) * z2 + 1 / 4 - 2 * (1 / 4 : ℝ) ^ 2 * z2 * Real.log w +
        β₁ * z2) / w ^ 2 = (Real.log w + 1 / 4 - 8 * β₁) / w ^ 2 + (-Real.log w + 8 * β₁) / w) ∧
    (∀ φ : ℝ → ℝ, let ρ₀ : ℝ → ℝ := fun s ↦ 2 * φ (-Real.sqrt 2 * s)
      ((fun ξ : ℝ ↦ ρ₀ ξ - (Real.sqrt 2 / (-ξ) + 2 * Real.log (-ξ) / (-ξ) ^ 2)) =O[atBot]
        (fun ξ : ℝ ↦ 1 / (-ξ) ^ 2) ↔ (fun x : ℝ ↦ φ x - (1 / x + 2 * Real.log x / x ^ 2))
          =O[atTop] (fun x : ℝ ↦ 1 / x ^ 2))) ∧ (∀ S ξ : ℝ, 0 < S → ξ < 0 →
      let c : ℝ := Real.sqrt 2 * Real.log S + (1 / Real.sqrt 2) * Real.log 2 -
        1 / (4 * Real.sqrt 2) + 4 * Real.sqrt 2 * β₁
      let w₀ : ℝ := (-ξ) / (Real.sqrt 2 * S); Real.sqrt 2 / (-ξ) + Real.sqrt 2 * c / (-ξ) ^ 2 +
        (1 / S ^ 2) * (Real.log w₀ + 1 / 4 - 8 * β₁) / w₀ ^ 2 =
        Real.sqrt 2 / (-ξ) + 2 * Real.log (-ξ) / (-ξ) ^ 2 + (1 / 4 - 8 * β₁) / (-ξ) ^ 2) ∧
    (let c : ℝ → ℝ := fun S ↦ Real.sqrt 2 * Real.log S + (1 / Real.sqrt 2) * Real.log 2 -
        1 / (4 * Real.sqrt 2) + 4 * Real.sqrt 2 * β₁; let S : ℝ → ℝ := fun ξ ↦ (-ξ) ^ 3
      let w : ℝ → ℝ := fun ξ ↦ -(c (S ξ) + ξ) / (Real.sqrt 2 * S ξ) -
        (c (S ξ) + ξ) ^ 2 / (8 * (S ξ) ^ 2)
      (fun ξ : ℝ ↦ (1 / S ξ) * (1 / w ξ + (1 / S ξ) * (Real.log (w ξ) + 1 / 4 - 8 * β₁) /
          (w ξ) ^ 2) - (Real.sqrt 2 / (-ξ) + 2 * Real.log (-ξ) / (-ξ) ^ 2))
        =O[atBot] (fun ξ : ℝ ↦ 1 / (-ξ) ^ 2)) := by
  have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hlog2 : Real.log (Real.sqrt 2) = Real.log 2 / 2 := by
    linarith [show 2 * Real.log (Real.sqrt 2) = Real.log 2 by
      rw [show (2 : ℝ) * Real.log (Real.sqrt 2) = Real.log (Real.sqrt 2 ^ 2) by
        rw [Real.log_pow]; norm_num, hsq2]]
  refine ⟨fun z2 w hw hwz ↦ by rw [show z2 = 8 * w - 8 by linarith]; field_simp [hw.ne']; ring,
    fun φ ↦ ?_, fun S ξ hS hξ ↦ ?_, ?_⟩
  · dsimp only; constructor <;> intro hO
    · refine (((hO.comp_tendsto (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hrt2))
        ).trans (((Asymptotics.isBigO_refl (fun x : ℝ ↦ 1 / x ^ 2) atTop).const_mul_left 2).congr'
          (Eventually.of_forall fun x ↦ by
            dsimp [Function.comp_def]; rw [neg_neg, div_pow, hsq2]; ring)
          EventuallyEq.rfl)).const_mul_left (1 / 2 : ℝ)
        |>.add ((Asymptotics.isBigO_refl _ _).const_mul_left (-Real.log 2))).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_) EventuallyEq.rfl
      dsimp [Function.comp_def]; rw [show -Real.sqrt 2 * -(x / Real.sqrt 2) = x by
        field_simp [hrt2.ne'], neg_neg, Real.log_div hx.ne' hrt2.ne', hlog2, div_pow, hsq2]
      field_simp [hx.ne', hrt2.ne']; ring_nf; rw [hsq2]
    · have hsc : (fun ξ : ℝ ↦ (fun x ↦ 1 / x ^ 2) (-Real.sqrt 2 * ξ)) =O[atBot]
          fun ξ : ℝ ↦ 1 / (-ξ) ^ 2 :=
        ((Asymptotics.isBigO_refl (fun ξ : ℝ ↦ 1 / (-ξ) ^ 2) atBot).const_mul_left
          (1 / 2 : ℝ)).congr' (Eventually.of_forall fun ξ ↦ by
            dsimp only; rw [show (-Real.sqrt 2 * ξ) ^ 2 = Real.sqrt 2 ^ 2 * (-ξ) ^ 2 by ring, hsq2]
            ring) EventuallyEq.rfl
      refine ((((hO.comp_tendsto (((Tendsto.const_mul_atTop hrt2 tendsto_id).comp
        tendsto_neg_atBot_atTop).congr fun ξ ↦ by dsimp [Function.comp_def]; ring)).trans hsc
        ).const_mul_left 2).add ((Asymptotics.isBigO_refl (fun ξ : ℝ ↦ 1 / (-ξ) ^ 2) atBot
          ).const_mul_left (Real.log 2))).congr'
        ((eventually_lt_atBot (0 : ℝ)).mono fun ξ hξ ↦ ?_) EventuallyEq.rfl
      have hpos : 0 < -ξ := neg_pos.mpr hξ; dsimp [Function.comp_def]
      rw [show -Real.sqrt 2 * ξ = Real.sqrt 2 * (-ξ) by ring, Real.log_mul hrt2.ne' hpos.ne',
        hlog2, show (Real.sqrt 2 * (-ξ)) ^ 2 = 2 * (-ξ) ^ 2 by rw [mul_pow, hsq2]]
      field_simp [hpos.ne', hrt2.ne']; ring_nf; rw [hsq2]; ring
  · dsimp only; have hu : 0 < -ξ := neg_pos.mpr hξ
    rw [Real.log_div hu.ne' (mul_pos hrt2 hS).ne', Real.log_mul hrt2.ne' hS.ne', hlog2, div_pow,
      mul_pow, hsq2]; field_simp [hu.ne', hS.ne', hrt2.ne']; ring_nf; rw [hsq2]; ring
  · dsimp only; let C₀ := 1 / Real.sqrt 2 * Real.log 2 - 1 / (4 * Real.sqrt 2) +
      4 * Real.sqrt 2 * β₁
    let c_u := fun u : ℝ ↦ 3 * Real.sqrt 2 * Real.log u + C₀
    let r_u := fun u : ℝ ↦ (1 - c_u u / u) * (1 - (u - c_u u) / (4 * Real.sqrt 2 * u ^ 3))
    let F_u := fun u : ℝ ↦ u ^ 2 * ((1 / u ^ 3) * (1 / ((u / (Real.sqrt 2 * u ^ 3)) * r_u u) +
        (1 / u ^ 3) * (Real.log ((u / (Real.sqrt 2 * u ^ 3)) * r_u u) + 1 / 4 - 8 * β₁) /
          ((u / (Real.sqrt 2 * u ^ 3)) * r_u u) ^ 2) - (Real.sqrt 2 / u + 2 * Real.log u / u ^ 2))
    have hlog_o := isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hinv_u := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have hcu : Tendsto (fun u : ℝ ↦ c_u u / u) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u ↦ 3 * Real.sqrt 2 * (Real.log u / u) + C₀ * u⁻¹) atTop (𝓝 0) := by
        simpa using (hlog_o.const_mul (3 * Real.sqrt 2)).add (hinv_u.const_mul C₀)
      exact h0.congr fun u ↦ by dsimp [c_u]; ring
    have hru : Tendsto r_u atTop (𝓝 1) := by
      have hsub : Tendsto (fun u ↦ (1 - c_u u / u) * (1 / (4 * Real.sqrt 2)) * (u⁻¹) ^ 2)
          atTop (𝓝 0) := by
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hcu).mul
          (tendsto_const_nhds (x := 1 / (4 * Real.sqrt 2)))).mul (hinv_u.pow 2)
      simpa [r_u] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hcu).mul ((tendsto_const_nhds
        (x := (1 : ℝ))).sub (hsub.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by
          field_simp [hu.ne', hrt2.ne'])))
    have hur : Tendsto (fun u : ℝ ↦ u * (r_u u - 1) + c_u u) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u ↦ -(1 - c_u u / u) ^ 2 / (4 * Real.sqrt 2) * u⁻¹) atTop (𝓝 0) := by
        simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).sub hcu).pow 2).neg.div_const
          (4 * Real.sqrt 2)).mul hinv_u
      exact h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by
        dsimp [r_u]; field_simp [hu.ne', hrt2.ne']; ring)
    have hurl : Tendsto (fun u : ℝ ↦ (r_u u - 1) * Real.log u) atTop (𝓝 0) := by
      have hlogsq : Tendsto (fun u : ℝ ↦ (Real.log u) ^ 2 / u) atTop (𝓝 0) := by
        have h0 : Tendsto (fun u ↦ (Real.log u / u ^ (1 / 2 : ℝ)) ^ 2) atTop (𝓝 0) := by
          simpa using ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
            ).tendsto_div_nhds_zero).pow 2
        exact h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by
          rw [div_pow, ← Real.rpow_natCast (u ^ (1 / 2 : ℝ)), ← Real.rpow_mul hu.le]; norm_num)
      have h1 : Tendsto (fun u ↦ -(c_u u * Real.log u / u)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun u ↦ -(3 * Real.sqrt 2 * ((Real.log u) ^ 2 / u) +
            C₀ * (Real.log u / u))) atTop (𝓝 0) := by
          simpa using ((hlogsq.const_mul (3 * Real.sqrt 2)).add (hlog_o.const_mul C₀)).neg
        exact h0.congr fun u ↦ by dsimp [c_u]; ring
      have h2 := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hcu).pow 2).div_const
        (4 * Real.sqrt 2)).mul (hlog_o.mul hinv_u)
      have h12 : Tendsto (fun u ↦ -(c_u u * Real.log u / u) -
          (1 - c_u u / u) ^ 2 / (4 * Real.sqrt 2) * ((Real.log u / u) * u⁻¹)) atTop (𝓝 0) := by
        simpa using h1.sub h2
      exact h12.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by
        dsimp [r_u]; field_simp [hu.ne', hrt2.ne']; ring)
    have hFu : Tendsto F_u atTop (𝓝 (1 / 4 - 8 * β₁)) := by
      have ht1 := (hur.const_mul (-Real.sqrt 2)).div hru one_ne_zero
      have hl : Tendsto (fun u ↦ Real.log (r_u u)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hru
      have ht2 := (hl.const_mul 2).div (hru.pow 2) (by norm_num)
      have ht3 := (((hru.const_mul (Real.sqrt 2 * C₀)).add (tendsto_const_nhds (x :=
        2 * (1 / 4 - 8 * β₁)))).sub (tendsto_const_nhds (x := Real.log 2))).div (hru.pow 2)
        (by norm_num)
      have ht4 := ((((hru.sub (tendsto_const_nhds (x := (2 : ℝ)))).const_mul (-2)).mul hurl)).div
        (hru.pow 2) (by norm_num); have hsum := ((ht1.add ht2).add ht3).add ht4
      rw [show (-Real.sqrt 2 * 0) / 1 + (2 * 0) / 1 ^ 2 + (Real.sqrt 2 * C₀ * 1 +
          2 * (1 / 4 - 8 * β₁) - Real.log 2) / 1 ^ 2 + (-2 * (1 - 2) * 0) / 1 ^ 2 =
        1 / 4 - 8 * β₁ by dsimp [C₀]; field_simp [hrt2.ne']; ring_nf; rw [hsq2]; ring] at hsum
      refine hsum.congr' ?_; filter_upwards [eventually_gt_atTop (1 : ℝ),
        hru.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with u hu1 hru_pos
      have hu : 0 < u := zero_lt_one.trans hu1; have hru0 : 0 < r_u u := by linarith
      dsimp only [Pi.add_apply, Pi.div_apply, F_u]; rw [show Real.log ((u / (Real.sqrt 2 * u ^ 3)) *
          r_u u) = -2 * Real.log u - Real.log 2 / 2 + Real.log (r_u u) by
        rw [Real.log_mul (by positivity) hru0.ne', Real.log_div hu.ne' (by positivity),
          Real.log_mul hrt2.ne' (pow_ne_zero 3 hu.ne'), Real.log_pow, hlog2]; norm_num; ring]
      dsimp only [c_u]; generalize Real.log (r_u u) = Lr, Real.log u = Lu, Real.log 2 = L2
      generalize r_u u = r at hru0 ⊢; field_simp [hu.ne', hru0.ne', hrt2.ne']
      ring_nf; rw [hsq2]; ring
    refine (((hFu.comp tendsto_neg_atBot_atTop).isBigO_one ℝ).mul (Asymptotics.isBigO_refl
      (fun ξ : ℝ ↦ 1 / (-ξ) ^ 2) atBot)).congr' ?_ (Eventually.of_forall fun ξ ↦ by simp)
    filter_upwards [eventually_lt_atBot (-1 : ℝ)] with ξ hξ1
    set u : ℝ := -ξ; have hu_pos : 0 < u := by dsimp [u]; linarith
    dsimp [F_u]; rw [show Real.sqrt 2 * Real.log (u ^ 3) + 1 / Real.sqrt 2 * Real.log 2 -
        1 / (4 * Real.sqrt 2) + 4 * Real.sqrt 2 * β₁ = c_u u by
        dsimp [c_u, C₀]; rw [Real.log_pow]; norm_num; ring,
      show -(c_u u + ξ) / (Real.sqrt 2 * u ^ 3) - (c_u u + ξ) ^ 2 / (8 * (u ^ 3) ^ 2) =
        (u / (Real.sqrt 2 * u ^ 3)) * r_u u by
        rw [show -(c_u u + ξ) = u - c_u u by dsimp [u]; ring,
          show (c_u u + ξ) ^ 2 = (u - c_u u) ^ 2 by dsimp [u]; ring]
        dsimp [r_u]; field_simp [hu_pos.ne', hrt2.ne']; ring_nf; rw [hsq2]; ring]
    dsimp only [u] at hu_pos ⊢; field_simp [hu_pos.ne']
/-- Non-generic fourth-order outer profile `f₀(ζ) = 1 / (1 + A ζ^4 / 12)`. -/
def nongeneric4thOrderF0 (A ζ : ℝ) : ℝ := 1 / (1 + A * ζ ^ 4 / 12)
/-- Definitional unfolding of `nongeneric4thOrderF0`. -/
theorem nongeneric4thOrderF0_def (A ζ : ℝ) : nongeneric4thOrderF0 A ζ =
    1 / (1 + A * ζ ^ 4 / 12) := rfl
/-- Non-generic fourth-order blow-up ODE and `(x, t)`-limit `12 / (A x^4)`. -/
theorem nongeneric_4thOrder_sol {A : ℝ} : (∀ ζ : ℝ, 1 + A * ζ ^ 4 / 12 ≠ 0 →
      nongeneric4thOrderF0 A ζ + (1 / 4 : ℝ) * ζ * deriv (nongeneric4thOrderF0 A) ζ =
        (nongeneric4thOrderF0 A ζ) ^ 2) ∧ (∀ x : ℝ, x ≠ 0 → A ≠ 0 → (∀ t : ℝ, t < 0 →
      (x / Real.sqrt (-t)) / Real.exp (Real.log (1 / (-t)) / 4) =
        (x / (-t) ^ (1 / 2 : ℝ)) / (-t) ^ (-(1 / 4 : ℝ))) ∧ Tendsto (fun t : ℝ ↦
      (-t)⁻¹ * nongeneric4thOrderF0 A ((x / (-t) ^ (1 / 2 : ℝ)) / (-t) ^ (-(1 / 4 : ℝ))))
      (𝓝[<] 0) (𝓝 (12 / (A * x ^ 4)))) := by
  refine ⟨fun ζ hD ↦ ?_, fun x hx hA ↦ ⟨fun t ht ↦ ?_, ?_⟩⟩
  · have hd := ((hasDerivAt_const ζ 1).fun_add (((hasDerivAt_pow 4 ζ).const_mul A).div_const
      12)).congr_deriv (by norm_num; ring : _ = A * ζ ^ 3 / 3)
    rw [show deriv (nongeneric4thOrderF0 A) ζ = deriv (fun y ↦ 1 / (1 + A * y ^ 4 / 12)) ζ from
      rfl, ((hasDerivAt_const ζ 1).fun_div hd hD).deriv, nongeneric4thOrderF0_def]
    field_simp [hD]; ring
  · rw [Real.sqrt_eq_rpow, show (1 / (-t) : ℝ) = (-t)⁻¹ from one_div (-t), Real.log_inv,
      show -Real.log (-t) / 4 = Real.log (-t) * -(1 / 4 : ℝ) by ring,
      ← Real.rpow_def_of_pos (neg_pos.mpr ht)]
  · have hc : ContinuousAt (fun t : ℝ ↦ 12 / (12 * (-t) + A * x ^ 4)) 0 :=
      continuousAt_const.div ((continuous_const.mul continuous_neg).add
        continuous_const).continuousAt (by simpa using mul_ne_zero hA (pow_ne_zero 4 hx))
    have hc_t : Tendsto (fun t : ℝ ↦ 12 / (12 * (-t) + A * x ^ 4)) (𝓝[<] 0)
        (𝓝 (12 / (A * x ^ 4))) := by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hc_t.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
    have hmt : 0 < -t := neg_pos.mpr (mem_Iio.mp ht); dsimp only
    rw [nongeneric4thOrderF0_def, show ((x / (-t) ^ (1 / 2 : ℝ)) / (-t) ^ (-(1 / 4 : ℝ))) ^ 4 =
        x ^ 4 / (-t) by
      rw [div_div, ← Real.rpow_add hmt, show (1 / 2 : ℝ) + -(1 / 4 : ℝ) = 1 / 4 by norm_num,
        div_pow, ← Real.rpow_natCast ((-t) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hmt.le]; norm_num]
    field_simp [hmt.ne', (mem_Iio.mp ht).ne]; simp only [one_div]; rw [← inv_neg]; congr 1; ring
end Papers.arxiv_2308_03452

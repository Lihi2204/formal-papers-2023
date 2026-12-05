module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Huybrechs, Lloyd N. Trefethen,
   "Sigmoid functions and multiscale resolution of singularities", arXiv:2303.01967,
   https://arxiv.org/abs/2303.01967v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.FreeKnotSpline
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import PaperLib.NumericalAnalysis.Quadrature.SincQuadrature
public import Papers.arxiv_2303_01967.ScaleSeparationAndStrip
public import Papers.arxiv_2303_01967.SigmoidRational
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalized Power-Pole Activations, Radial Basis Functions, and Lebesgue's ReLU Proof

This module formalizes Section 5 ("Radial basis functions and other activation functions") of
Daan Huybrechs and Lloyd N. Trefethen, *Sigmoid functions and multiscale resolution of
singularities* (`arXiv:2303.01967`), under standard Lean axioms.

1. **Generalized Power-Pole Activations & Root-Exponential Convergence**: Replacing simple poles
   $(x + \varepsilon_k)^{-1}$ by general powers $(x + \varepsilon_k)^{-a}$ ($a > 0$) transforms
   under $x = e^s$, $s_k = \log \varepsilon_k$ into shifted generalized Fermi--Dirac sigmoids
   $(1 + e^{s - s_k})^{-a} = \sigma(s_k - s)^a$, preserving supremum-norm approximation
   isometrically between $C([0, 1], \mathbb{R})$ and $C_b((-\infty, 0], \mathbb{R})$. Applying
   truncated sinc quadrature (`Quadrature.abs_integral_re_sub_sincQuadTrunc_le`) on the horizontal
   analytic strip $\overline{\mathcal{D}_{\pi / 3}}$ establishes root-exponential convergence
   $O(\exp(-C\sqrt{n}))$ for every $a > 0$ and $0 < \beta < 1$ (and in particular for $\sqrt{x}$
   at $\beta = 1 / 2$).
2. **Radial Basis Function (RBF) Translates & Gaussian Kernel Bridge**: Linear combinations of
   shifted 1D Gaussian radial basis functions $\sum_k c_k e^{-t(s - s_{0,k})^2}$ connect directly
   to `RadialBasis.gaussianKernel t` on `EuclideanSpace ℝ (Fin 1)`, yielding strict positive
   definiteness (`Matrix.PosDef`) and unique interpolation at distinct centers via
   `RadialBasis.isStrictlyCPD_bot_gaussianKernel`, while `scaleActivity s₀ s` is itself an even
   globally smooth radial profile $\frac{1}{4}\mathrm{sech}^2(|s - s_0| / 2)$.
3. **Lebesgue's (1898) ReLU Proof of the Weierstrass Approximation Theorem**: Piecewise-linear
   uniform nodal interpolation realizes any continuous function on $[a, b]$ within $\varepsilon / 2$
   by a shallow ReLU network in `FreeKnotSpline.rawShallowReLUNetworkSpace`, and Lebesgue's
   recursive polynomial sequence $P_{m+1} = P_m + \frac{1}{2}(X^2 - P_m^2)$ approximates
   $\lvert t\rvert$ (hence $\mathrm{ReLU}$) uniformly by polynomials to yield
   $\lVert f - P\rVert_\infty < \varepsilon$.

## Main declarations

* `Papers.arxiv_2303_01967.powerPoleTerm`, `Papers.arxiv_2303_01967.genFermiLogistic`,
  `Papers.arxiv_2303_01967.powerPoleTerm_exp_eq`,
  `Papers.arxiv_2303_01967.contDiff_genFermiLogistic`,
  `Papers.arxiv_2303_01967.strictAnti_genFermiLogistic`,
  `Papers.arxiv_2303_01967.one_sub_genFermiLogistic_bounds`,
  `Papers.arxiv_2303_01967.genFermiLogistic_bounds`,
  `Papers.arxiv_2303_01967.norm_sub_genSigmoidApproxBCF_eq_norm_sub_powerPoleApproxMap`,
  `Papers.arxiv_2303_01967.exists_rootExp_genSigmoidApprox_branchPower`,
  `Papers.arxiv_2303_01967.isBigO_transplantedBranchPower_sub_genSigmoidApprox`,
  `Papers.arxiv_2303_01967.exists_rootExp_powerPoleApprox_branchPower`,
  `Papers.arxiv_2303_01967.exists_rootExp_genSigmoidApprox_transplantedSqrt`,
  `Papers.arxiv_2303_01967.exists_rootExp_powerPoleApprox_modelSqrt`:
  generalized power poles $(x + \varepsilon_k)^{-a}$, generalized Fermi--Dirac sigmoids
  $(1 + e^{s - s_k})^{-a}$, localization bounds, supremum-norm equivalence, and root-exponential
  convergence for arbitrary $a > 0$.
* `Papers.arxiv_2303_01967.gaussianRBFApprox`,
  `Papers.arxiv_2303_01967.contDiff_gaussianRBFApprox`,
  `Papers.arxiv_2303_01967.gaussianRBFApproxBCF`,
  `Papers.arxiv_2303_01967.gaussianRBFApprox_eq_sum_gaussianKernel`,
  `Papers.arxiv_2303_01967.gaussianRBF_gramMatrix_posDef`,
  `Papers.arxiv_2303_01967.existsUnique_gaussianRBF_interp`,
  `Papers.arxiv_2303_01967.scaleActivity_eq_even_radial`: 1D Gaussian RBF approximants,
  connection to `RadialBasis.gaussianKernel`, strict positive definiteness and unique
  interpolation at distinct centers, and even radial profile representation of `scaleActivity`.
* `Papers.arxiv_2303_01967.lebesgueAbsPoly`,
  `Papers.arxiv_2303_01967.abs_lebesgueAbsPoly_sub_abs_le`,
  `Papers.arxiv_2303_01967.exists_poly_approx_abs_Icc`,
  `Papers.arxiv_2303_01967.exists_poly_approx_relu_Icc`,
  `Papers.arxiv_2303_01967.exists_rawShallowReLU_approx_continuousOn_Icc`,
  `Papers.arxiv_2303_01967.lebesgue_relu_weierstrass`: Lebesgue's 1898 polynomial / shallow-ReLU
  proof of the Weierstrass approximation theorem on $[a, b]$.

## Source correspondence

From Section 5 (`p.tex:328-358`) of `arXiv:2303.01967`:
* Power poles $(x + \varepsilon_k)^{-a}$, generalized sigmoids, and root-exponential convergence
  (`p.tex:329-339`): `powerPoleTerm`, `genFermiLogistic`,
  `powerPoleTerm_one_eq_inv_mul_poleTerm`, `genFermiLogistic_one_eq_fermiLogistic`,
  `powerPoleTerm_exp_eq`, `genFermiLogistic_eq_sigmoid_rpow`, `contDiff_genFermiLogistic`,
  `strictAnti_genFermiLogistic`, `one_sub_genFermiLogistic_bounds`, `genFermiLogistic_bounds`,
  `powerPoleApprox`, `powerPoleApproxMap`, `genSigmoidApprox`, `genSigmoidApproxBCF`,
  `logPullbackBCF_powerPoleApproxMap`,
  `norm_sub_genSigmoidApproxBCF_eq_norm_sub_powerPoleApproxMap`,
  `norm_sub_genSigmoidApproxBCF_eq_norm_sub_powerPoleApproxMap_exp`,
  `genSigmoidStripKernel`, `genSigmoidNormIntegral`,
  `exists_rootExp_genSigmoidApprox_branchPower`,
  `isBigO_transplantedBranchPower_sub_genSigmoidApprox`,
  `exists_rootExp_powerPoleApprox_branchPower`,
  `exists_rootExp_genSigmoidApprox_transplantedSqrt`,
  `exists_rootExp_powerPoleApprox_modelSqrt`.
* Radial basis function translates and smooth radial kernels (`p.tex:340-345`):
  `gaussianRBFApprox`, `contDiff_gaussianRBFApprox`, `gaussianRBFApproxBCF`,
  `euclidean1DPt`, `gaussianRBFApprox_eq_sum_gaussianKernel`, `gaussianRBFGramMatrix`,
  `gaussianRBF_gramMatrix_posDef`, `isUnit_det_gaussianRBFGramMatrix`,
  `existsUnique_gaussianRBF_interp`, `scaleActivityRadialProfile`,
  `contDiff_scaleActivityRadialProfile`, `scaleActivity_eq_even_radial`.
* ReLU units and Lebesgue's 1898 proof of Weierstrass (`p.tex:346-358`):
  `lebesgueAbsPoly`, `abs_lebesgueAbsPoly_sub_abs_le`, `exists_poly_approx_abs_Icc`,
  `exists_poly_approx_relu_Icc`, `exists_rawShallowReLU_approx_continuousOn_Icc`,
  `lebesgue_relu_weierstrass`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators BoundedContinuousFunction Topology Polynomial Asymptotics Matrix

namespace Papers.arxiv_2303_01967

/-! ### 1. Generalized Power-Pole Activations and Root-Exponential Convergence -/

section PowerPoleActivations

/-- Generalized power-pole term `(x + ε) ^ (-a)`. -/
noncomputable def powerPoleTerm (a ε x : ℝ) : ℝ := (x + ε) ^ (-a)

theorem powerPoleTerm_def (a ε x : ℝ) : powerPoleTerm a ε x = (x + ε) ^ (-a) := by rfl

/-- Generalized Fermi--Dirac / logistic sigmoid `(1 + exp (s - s₀)) ^ (-a)`. -/
noncomputable def genFermiLogistic (a s₀ s : ℝ) : ℝ := (1 + Real.exp (s - s₀)) ^ (-a)

theorem genFermiLogistic_def (a s₀ s : ℝ) :
    genFermiLogistic a s₀ s = (1 + Real.exp (s - s₀)) ^ (-a) := by rfl

/-- At `a = 1`, `powerPoleTerm 1 ε x` reduces to `ε⁻¹ * poleTerm ε x`. -/
theorem powerPoleTerm_one_eq_inv_mul_poleTerm {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    powerPoleTerm 1 ε x = ε⁻¹ * poleTerm ε x := by
  rw [powerPoleTerm_def, Real.rpow_neg_one, poleTerm_eq_div_add hε.ne']
  field_simp [hε.ne', (add_pos_of_pos_of_nonneg hε hx).ne']; ring

/-- At `a = 1`, `genFermiLogistic 1 s₀ s` reduces to `fermiLogistic s₀ s`. -/
theorem genFermiLogistic_one_eq_fermiLogistic (s₀ s : ℝ) :
    genFermiLogistic 1 s₀ s = fermiLogistic s₀ s := by
  rw [genFermiLogistic_def, Real.rpow_neg_one, fermiLogistic_def, one_div]

/-- Under `x = exp s`, `powerPoleTerm a ε (exp s) = ε ^ (-a) * genFermiLogistic a (log ε) s`. -/
theorem powerPoleTerm_exp_eq (a : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    powerPoleTerm a ε (Real.exp s) = ε ^ (-a) * genFermiLogistic a (Real.log ε) s := by
  rw [powerPoleTerm_def, genFermiLogistic_def, Real.exp_sub, Real.exp_log hε,
    show Real.exp s + ε = ε * (1 + Real.exp s / ε) by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hε.ne', add_comm],
    Real.mul_rpow hε.le (by positivity)]

/-- Normalized power-pole identity `(1 + exp s / ε) ^ (-a) = genFermiLogistic a (log ε) s`. -/
theorem one_add_exp_div_rpow_eq_genFermiLogistic (a : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    (1 + Real.exp s / ε) ^ (-a) = genFermiLogistic a (Real.log ε) s := by
  rw [genFermiLogistic_def, Real.exp_sub, Real.exp_log hε]

/-- Relation `genFermiLogistic a s₀ s = (Real.sigmoid (s₀ - s)) ^ a`. -/
theorem genFermiLogistic_eq_sigmoid_rpow (a s₀ s : ℝ) :
    genFermiLogistic a s₀ s = (Real.sigmoid (s₀ - s)) ^ a := by
  rw [genFermiLogistic_def, Real.sigmoid_def, neg_sub,
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]

/-- For `a > 0`, `genFermiLogistic a s₀ s` lies strictly in `(0, 1)`. -/
theorem genFermiLogistic_mem_Ioo {a : ℝ} (ha : 0 < a) (s₀ s : ℝ) :
    genFermiLogistic a s₀ s ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [genFermiLogistic_def]
  exact ⟨Real.rpow_pos_of_pos (by positivity) _,
    (Real.rpow_lt_rpow_of_neg zero_lt_one (by linarith [Real.exp_pos (s - s₀)])
      (neg_lt_zero.mpr ha)).trans_eq (Real.one_rpow (-a))⟩

/-- Global $C^\infty$ smoothness of `genFermiLogistic a s₀` for all `a, s₀ : ℝ`. -/
theorem contDiff_genFermiLogistic (a s₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (genFermiLogistic a s₀) := by
  rw [show genFermiLogistic a s₀ = fun s ↦ (1 + Real.exp (s - s₀)) ^ (-a) from rfl,
    contDiff_iff_contDiffAt]; intro s
  exact (Real.contDiffAt_rpow_const_of_ne (p := -a) (by positivity)).comp s
    (contDiffAt_const.add (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)).contDiffAt)

/-- Strict monotonicity (decreasing) of `genFermiLogistic a s₀` for `a > 0`. -/
theorem strictAnti_genFermiLogistic {a : ℝ} (ha : 0 < a) (s₀ : ℝ) :
    StrictAnti (genFermiLogistic a s₀) := fun _ _ hlt ↦ by
  rw [genFermiLogistic_def, genFermiLogistic_def]
  exact Real.rpow_lt_rpow_of_neg (by positivity)
    (by linarith [Real.exp_lt_exp.mpr (sub_lt_sub_right hlt s₀)]) (neg_lt_zero.mpr ha)

/-- Left asymptotic limit `lim_{s → -∞} genFermiLogistic a s₀ s = 1`. -/
theorem tendsto_genFermiLogistic_atBot (a s₀ : ℝ) :
    Tendsto (genFermiLogistic a s₀) Filter.atBot (nhds 1) := by
  rw [show genFermiLogistic a s₀ = (fun t : ℝ ↦ t ^ (-a)) ∘ (fun s ↦ 1 + Real.exp (s - s₀)) from
    rfl]
  have hsub : Tendsto (fun s : ℝ ↦ s - s₀) Filter.atBot Filter.atBot := by
    simpa [sub_eq_add_neg] using
      (tendsto_id : Tendsto id Filter.atBot Filter.atBot).atBot_add tendsto_const_nhds
  have hbase : Tendsto (fun s : ℝ ↦ 1 + Real.exp (s - s₀)) Filter.atBot (nhds 1) := by
    simpa using tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp hsub)
  simpa using (continuousAt_id.rpow_const (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0)) :
    ContinuousAt (fun t : ℝ ↦ t ^ (-a)) 1).tendsto.comp hbase

/-- Upper exponential decay bound `0 < genFermiLogistic a s₀ s ≤ exp (-a * (s - s₀))`. -/
theorem genFermiLogistic_bounds {a : ℝ} (ha : 0 < a) (s₀ s : ℝ) :
    0 < genFermiLogistic a s₀ s ∧ genFermiLogistic a s₀ s ≤ Real.exp (-a * (s - s₀)) := by
  refine ⟨(genFermiLogistic_mem_Ioo ha s₀ s).1, ?_⟩; rw [genFermiLogistic_def]
  exact (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (le_add_of_nonneg_left zero_le_one)
    (neg_nonpos.mpr ha.le)).trans_eq (by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm])

/-- Right asymptotic limit `lim_{s → +∞} genFermiLogistic a s₀ s = 0` for `a > 0`. -/
theorem tendsto_genFermiLogistic_atTop {a : ℝ} (ha : 0 < a) (s₀ : ℝ) :
    Tendsto (genFermiLogistic a s₀) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun s ↦ (genFermiLogistic_bounds ha s₀ s).1.le)
    (fun s ↦ (genFermiLogistic_bounds ha s₀ s).2)
  have hsub : Tendsto (fun s : ℝ ↦ s - s₀) Filter.atTop Filter.atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_id : Tendsto id Filter.atTop Filter.atTop).atTop_add tendsto_const_nhds
  simpa [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (hsub.const_mul_atTop ha))

/-- Left-tail exponential localization `0 < 1 - genFermiLogistic a s₀ s ≤ a * exp (s - s₀)`. -/
theorem one_sub_genFermiLogistic_bounds {a : ℝ} (ha : 0 < a) (s₀ s : ℝ) :
    0 < 1 - genFermiLogistic a s₀ s ∧ 1 - genFermiLogistic a s₀ s ≤ a * Real.exp (s - s₀) := by
  refine ⟨sub_pos.mpr (genFermiLogistic_mem_Ioo ha s₀ s).2, ?_⟩
  let u : ℝ := Real.exp (s - s₀); have hu : 0 < u := Real.exp_pos _
  let g : ℝ → ℝ := fun t ↦ (1 + t) ^ (-a)
  have hg_cont : ContinuousOn g (Set.Icc 0 u) := fun t ht ↦
    ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by linarith [ht.1] : 1 + t ≠ 0))).continuousWithinAt
  have hg_deriv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt g (-a * (1 + t) ^ (-a - 1)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ (-a)) (-a * (1 + t) ^ (-a - 1)) (1 + t) :=
      Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : 1 + t ≠ 0))
    simpa only [g, Function.comp_def, mul_one] using h2.comp t h1
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g _ hu hg_cont hg_deriv
  have hsub_eq : 1 - genFermiLogistic a s₀ s = a * (1 + ξ) ^ (-a - 1) * u := by
    have hmul : (u - 0) * (-a * (1 + ξ) ^ (-a - 1)) = g u - g 0 := by
      rw [hslope, mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hu.ne')]
    have hg0 : g 0 = 1 := by simp [g]
    have hgu : g u = genFermiLogistic a s₀ s := by rw [genFermiLogistic_def]
    rw [hg0, hgu, sub_zero] at hmul; linarith
  have hpow_le : (1 + ξ) ^ (-a - 1) ≤ 1 :=
    (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hξ.1]) (by linarith [ha])).trans_eq
      (Real.one_rpow _)
  rw [hsub_eq]; calc a * (1 + ξ) ^ (-a - 1) * u ≤ a * 1 * u := by gcongr
    _ = a * Real.exp (s - s₀) := by ring

private lemma continuous_sum_fin {X : Type*} [TopologicalSpace X] {n : ℕ}
    (f : Fin n → X → ℝ) (hf : ∀ k : Fin n, Continuous (f k)) :
    Continuous (fun x : X ↦ ∑ k : Fin n, f k x) := by
  have h : ∀ s : Finset (Fin n), Continuous (fun x : X ↦ ∑ k ∈ s, f k x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert k s hks ih =>
      rw [show (fun x : X ↦ ∑ j ∈ insert k s, f j x) = fun x ↦ f k x + ∑ j ∈ s, f j x from
        funext fun x ↦ Finset.sum_insert hks]
      exact (hf k).add ih
  exact h Finset.univ

/-- Linear combination of generalized power poles `a₀ + ∑ k, c k * powerPoleTerm a (ε k) x`. -/
noncomputable def powerPoleApprox {n : ℕ} (a a₀ : ℝ) (c ε : Fin n → ℝ) (x : ℝ) : ℝ :=
  a₀ + ∑ k : Fin n, c k * powerPoleTerm a (ε k) x

theorem powerPoleApprox_def {n : ℕ} (a a₀ : ℝ) (c ε : Fin n → ℝ) (x : ℝ) :
    powerPoleApprox a a₀ c ε x = a₀ + ∑ k : Fin n, c k * powerPoleTerm a (ε k) x := by rfl

/-- Bundled continuous map in $C([0, 1], \mathbb{R})$ associated with `powerPoleApprox`. -/
noncomputable def powerPoleApproxMap {n : ℕ} (a a₀ : ℝ) (c ε : Fin n → ℝ) (hε : ∀ k, 0 < ε k) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ powerPoleApprox a a₀ c ε x.1, by
    classical
    rw [show (fun x : Set.Icc (0 : ℝ) 1 ↦ powerPoleApprox a a₀ c ε x.1) =
        fun x ↦ a₀ + ∑ k : Fin n, c k * (x.1 + ε k) ^ (-a) from rfl]
    refine continuous_const.add (continuous_sum_fin _ fun k ↦ continuous_const.mul ?_)
    exact (continuous_subtype_val.add continuous_const).rpow_const fun x ↦
      Or.inl (add_pos_of_nonneg_of_pos x.2.1 (hε k)).ne'⟩

@[simp, grind =]
theorem powerPoleApproxMap_apply {n : ℕ} (a a₀ : ℝ) (c ε : Fin n → ℝ) (hε : ∀ k, 0 < ε k)
    (x : Set.Icc (0 : ℝ) 1) : powerPoleApproxMap a a₀ c ε hε x = powerPoleApprox a a₀ c ε x.1 := by
  rfl

/-- Linear combination of generalized sigmoids `a₀ + ∑ k, b k * genFermiLogistic a (s₀ k) s`. -/
noncomputable def genSigmoidApprox {n : ℕ} (a a₀ : ℝ) (b s₀ : Fin n → ℝ) (s : ℝ) : ℝ :=
  a₀ + ∑ k : Fin n, b k * genFermiLogistic a (s₀ k) s

theorem genSigmoidApprox_def {n : ℕ} (a a₀ : ℝ) (b s₀ : Fin n → ℝ) (s : ℝ) :
    genSigmoidApprox a a₀ b s₀ s = a₀ + ∑ k : Fin n, b k * genFermiLogistic a (s₀ k) s := by rfl

/-- Bundled bounded continuous map in $C_b((-\infty, 0], \mathbb{R})$ for `genSigmoidApprox`. -/
noncomputable def genSigmoidApproxBCF {n : ℕ} (a a₀ : ℝ) (b s₀ : Fin n → ℝ) (ha : 0 ≤ a) :
    Set.Iic (0 : ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s : Set.Iic (0 : ℝ) ↦ genSigmoidApprox a a₀ b s₀ s.1)
    (by
      rw [show (fun s : Set.Iic (0 : ℝ) ↦ genSigmoidApprox a a₀ b s₀ s.1) =
          fun s ↦ a₀ + ∑ k : Fin n, b k * (1 + Real.exp (s.1 - s₀ k)) ^ (-a) from rfl]
      refine continuous_const.add (continuous_sum_fin _ fun k ↦ continuous_const.mul ?_)
      exact (continuous_const.add (Real.continuous_exp.comp
        (continuous_subtype_val.sub continuous_const))).rpow_const fun s ↦
        Or.inl (add_pos zero_lt_one (Real.exp_pos (s.1 - s₀ k))).ne')
    (|a₀| + ∑ k : Fin n, |b k|)
    (fun s ↦ by
      rw [Real.norm_eq_abs, genSigmoidApprox_def]
      refine (abs_add_le _ _).trans (add_le_add le_rfl
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)))
      have hpos : 0 < genFermiLogistic a (s₀ k) s.1 := by
        rw [genFermiLogistic_def]; exact Real.rpow_pos_of_pos (by positivity) _
      have hle : genFermiLogistic a (s₀ k) s.1 ≤ 1 := by
        rw [genFermiLogistic_def]
        exact (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [Real.exp_pos (s.1 - s₀ k)])
          (neg_nonpos.mpr ha)).trans_eq (Real.one_rpow _)
      rw [abs_mul, abs_of_pos hpos]; exact mul_le_of_le_one_right (abs_nonneg _) hle)

@[simp, grind =]
theorem genSigmoidApproxBCF_apply {n : ℕ} (a a₀ : ℝ) (b s₀ : Fin n → ℝ) (ha : 0 ≤ a)
    (s : Set.Iic (0 : ℝ)) :
    genSigmoidApproxBCF a a₀ b s₀ ha s = genSigmoidApprox a a₀ b s₀ s.1 := by rfl

/-- Pullback of `powerPoleApproxMap` under `x = exp s` in `C_b((-∞, 0], ℝ)`. -/
theorem logPullbackBCF_powerPoleApproxMap {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (a₀ : ℝ)
    (c ε : Fin n → ℝ) (hε : ∀ k, 0 < ε k) :
    logPullbackBCF (powerPoleApproxMap a a₀ c ε hε) =
      genSigmoidApproxBCF a a₀ (fun k ↦ c k * (ε k) ^ (-a)) (fun k ↦ Real.log (ε k)) ha := by
  ext s
  rw [logPullbackBCF_apply, powerPoleApproxMap_apply, genSigmoidApproxBCF_apply,
    powerPoleApprox_def, genSigmoidApprox_def]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [powerPoleTerm_exp_eq a (hε k) s.1, mul_assoc]

/-- Supremum-norm equivalence between power-pole rational combinations on `[0, 1]` and
generalized-sigmoid combinations on `(-∞, 0]` for `s_k = log ε_k`. -/
theorem norm_sub_genSigmoidApproxBCF_eq_norm_sub_powerPoleApproxMap
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (a₀ : ℝ)
    (c ε : Fin n → ℝ) (hε : ∀ k, 0 < ε k) :
    ‖logPullbackBCF f -
        genSigmoidApproxBCF a a₀ (fun k ↦ c k * (ε k) ^ (-a)) (fun k ↦ Real.log (ε k)) ha‖ =
      ‖f - powerPoleApproxMap a a₀ c ε hε‖ := by
  rw [← logPullbackBCF_powerPoleApproxMap ha a₀ c ε hε, ← map_sub, LinearIsometry.norm_map]

/-- Converse supremum-norm equivalence starting from generalized-sigmoid parameters `b, s₀`. -/
theorem norm_sub_genSigmoidApproxBCF_eq_norm_sub_powerPoleApproxMap_exp
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (a₀ : ℝ)
    (b s₀ : Fin n → ℝ) :
    ‖logPullbackBCF f - genSigmoidApproxBCF a a₀ b s₀ ha‖ =
      ‖f - powerPoleApproxMap a a₀ (fun k ↦ b k * Real.exp (a * s₀ k))
        (fun k ↦ Real.exp (s₀ k)) (fun k ↦ Real.exp_pos (s₀ k))‖ := by
  have heq := norm_sub_genSigmoidApproxBCF_eq_norm_sub_powerPoleApproxMap f ha a₀
    (fun k ↦ b k * Real.exp (a * s₀ k)) (fun k ↦ Real.exp (s₀ k)) (fun k ↦ Real.exp_pos (s₀ k))
  have hb_eq : (fun k ↦ (b k * Real.exp (a * s₀ k)) * (Real.exp (s₀ k)) ^ (-a)) = b := by
    ext k; rw [Real.rpow_def_of_pos (Real.exp_pos (s₀ k)), Real.log_exp, mul_assoc, ← Real.exp_add,
      show a * s₀ k + s₀ k * -a = 0 by ring, Real.exp_zero, mul_one]
  rwa [hb_eq, show (fun k ↦ Real.log (Real.exp (s₀ k))) = s₀ from
    funext fun k ↦ Real.log_exp (s₀ k)] at heq

/-! #### Root-Exponential Convergence via Sinc Quadrature on $\overline{\mathcal{D}_{\pi / 3}}$ -/

/-- Analytic strip kernel $w \mapsto e^{\beta w} (1 - (1 + e^{s - w})^{-a})$ whose real-axis
trapezoidal quadrature produces generalized-sigmoid approximants of $e^{\beta s}$. -/
noncomputable def genSigmoidStripKernel (a β s : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((β : ℂ) * w) *
    (1 - Complex.exp (-(a : ℂ) * Complex.log (1 + Complex.exp ((s : ℂ) - w))))

theorem genSigmoidStripKernel_def (a β s : ℝ) (w : ℂ) :
    genSigmoidStripKernel a β s w =
      Complex.exp ((β : ℂ) * w) *
        (1 - Complex.exp (-(a : ℂ) * Complex.log (1 + Complex.exp ((s : ℂ) - w)))) := by rfl

/-- Normalization constant $I_{a, \beta} = \int_{-\infty}^{\infty} e^{-\beta v}
(1 - (1 + e^v)^{-a})\,\mathrm{d}v$ for generalized-sigmoid sinc quadrature. -/
noncomputable def genSigmoidNormIntegral (a β : ℝ) : ℝ :=
  ∫ v : ℝ, Real.exp (-β * v) * (1 - (1 + Real.exp v) ^ (-a))

theorem genSigmoidNormIntegral_def (a β : ℝ) :
    genSigmoidNormIntegral a β =
      ∫ v : ℝ, Real.exp (-β * v) * (1 - (1 + Real.exp v) ^ (-a)) := by rfl

private lemma one_add_t_mul_exp_re_ge_one {s : ℝ} {w : ℂ}
    (hw : w ∈ Quadrature.closedStrip (Real.pi / 3)) {t : ℝ} (ht : 0 ≤ t) :
    (1 : ℝ) ≤ (1 + (t : ℂ) * Complex.exp ((s : ℂ) - w)).re := by
  have him : |((s : ℂ) - w).im| ≤ Real.pi / 3 := by
    have : ((s : ℂ) - w).im = -w.im := by simp
    rw [this, abs_neg]; exact hw
  have hcos : (1 / 2 : ℝ) ≤ Real.cos ((s : ℂ) - w).im := by
    rw [← Real.cos_pi_div_three, ← Real.cos_abs ((s : ℂ) - w).im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) him
  have hexp_pos : 0 < (Complex.exp ((s : ℂ) - w)).re := by
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (by linarith)
  have hre : (1 + (t : ℂ) * Complex.exp ((s : ℂ) - w)).re =
      1 + t * (Complex.exp ((s : ℂ) - w)).re := by
    simp [Complex.mul_re]
  rw [hre]; linarith [mul_nonneg ht hexp_pos.le]

private lemma norm_cexp_neg_mul_log_le_one {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : 1 ≤ ‖u‖) :
    ‖Complex.exp (-(a : ℂ) * Complex.log u)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hre : (-(a : ℂ) * Complex.log u).re = -a * Real.log ‖u‖ := by
    simp [Complex.mul_re, Complex.log_re]
  rw [hre, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (Real.log_nonneg hu)

private lemma hasBiExpStripDecay_genSigmoidStripKernel {a β s : ℝ} (ha : 0 < a) (hs : s ≤ 0) :
    Quadrature.HasBiExpStripDecay (genSigmoidStripKernel a β s)
      (Real.pi / 3) β (1 - β) (max 2 a) := by
  have hdiff_strip : ∀ w ∈ Quadrature.closedStrip (Real.pi / 3),
      DifferentiableAt ℂ (genSigmoidStripKernel a β s) w := by
    intro w hw
    have hre1 : (1 : ℝ) ≤ (1 + Complex.exp ((s : ℂ) - w)).re := by
      simpa using one_add_t_mul_exp_re_ge_one hw zero_le_one
    have hslit : 1 + Complex.exp ((s : ℂ) - w) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp ((β : ℂ) * z)) w :=
      Complex.differentiable_exp.differentiableAt.comp w
        ((differentiableAt_const _).mul differentiableAt_id)
    have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ 1 + Complex.exp ((s : ℂ) - z)) w :=
      (differentiableAt_const _).add (Complex.differentiable_exp.differentiableAt.comp w
        ((differentiableAt_const _).sub differentiableAt_id))
    have hlog := (Complex.differentiableAt_log hslit).comp w h2
    have h3 : DifferentiableAt ℂ
        (fun z : ℂ ↦ Complex.exp (-(a : ℂ) * Complex.log (1 + Complex.exp ((s : ℂ) - z)))) w :=
      Complex.differentiable_exp.differentiableAt.comp w
        ((differentiableAt_const _).mul hlog)
    exact h1.mul ((differentiableAt_const _).sub h3)
  refine ⟨fun w hw ↦
      (hdiff_strip w (Quadrature.openStrip_subset_closedStrip _ hw)).differentiableWithinAt,
    fun w hw ↦ (hdiff_strip w hw).continuousAt.continuousWithinAt, ?_, ?_⟩
  · intro w hw _
    have hre1 : (1 : ℝ) ≤ (1 + Complex.exp ((s : ℂ) - w)).re := by
      simpa using one_add_t_mul_exp_re_ge_one hw zero_le_one
    have hnorm_u : 1 ≤ ‖1 + Complex.exp ((s : ℂ) - w)‖ :=
      hre1.trans (Complex.re_le_norm _)
    have hsub_le : ‖1 - Complex.exp (-(a : ℂ) * Complex.log (1 + Complex.exp ((s : ℂ) - w)))‖ ≤
        max 2 a := by
      calc ‖1 - Complex.exp (-(a : ℂ) * Complex.log (1 + Complex.exp ((s : ℂ) - w)))‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(a : ℂ) * Complex.log (1 + Complex.exp ((s : ℂ) - w)))‖ :=
            norm_sub_le _ _
        _ ≤ 1 + 1 := by
            rw [norm_one]; exact add_le_add le_rfl (norm_cexp_neg_mul_log_le_one ha hnorm_u)
        _ = 2 := by norm_num
        _ ≤ max 2 a := le_max_left 2 a
    rw [genSigmoidStripKernel_def, norm_mul, Complex.norm_exp]
    have hre_β : ((β : ℂ) * w).re = β * w.re := by simp [Complex.mul_re]
    rw [hre_β, mul_comm]
    exact mul_le_mul_of_nonneg_right hsub_le (Real.exp_pos _).le
  · intro w hw _
    let z : ℂ := (s : ℂ) - w
    let φ : ℝ → ℂ := fun t ↦ 1 - Complex.exp (-(a : ℂ) * Complex.log (1 + (t : ℂ) * Complex.exp z))
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt φ
          ((a : ℂ) * Complex.exp (-(a : ℂ) * Complex.log (1 + (t : ℂ) * Complex.exp z)) *
            (Complex.exp z / (1 + (t : ℂ) * Complex.exp z)))
          (Set.Icc (0 : ℝ) 1) t := by
      intro t ht
      have hre_t : (1 : ℝ) ≤ (1 + (t : ℂ) * Complex.exp z).re :=
        one_add_t_mul_exp_re_ge_one hw ht.1
      have hslit_t : 1 + (t : ℂ) * Complex.exp z ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
      have hu_deriv : HasDerivAt (fun r : ℝ ↦ (1 : ℂ) + (r : ℂ) * Complex.exp z)
          (Complex.exp z) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (Complex.exp z)).const_add (1 : ℂ)
      have hlog_deriv := (Complex.hasDerivAt_log hslit_t).comp t hu_deriv
      have hexp_deriv := (hlog_deriv.const_mul (-(a : ℂ))).cexp
      have hsub_deriv := hexp_deriv.const_sub (1 : ℂ)
      convert hsub_deriv.hasDerivWithinAt using 1
      · rfl
      · dsimp only [Function.comp_def]; rw [div_eq_mul_inv]; ring
    have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(a : ℂ) * Complex.exp (-(a : ℂ) * Complex.log (1 + (t : ℂ) * Complex.exp z)) *
          (Complex.exp z / (1 + (t : ℂ) * Complex.exp z))‖ ≤ a * Real.exp (-w.re) := by
      intro t ht
      have hre_t : (1 : ℝ) ≤ (1 + (t : ℂ) * Complex.exp z).re :=
        one_add_t_mul_exp_re_ge_one hw ht.1
      have hnorm_u : 1 ≤ ‖1 + (t : ℂ) * Complex.exp z‖ := hre_t.trans (Complex.re_le_norm _)
      have hnorm_z : ‖Complex.exp z‖ ≤ Real.exp (-w.re) := by
        rw [Complex.norm_exp]
        have hre_z : z.re = s - w.re := by simp [z]
        rw [hre_z]; exact Real.exp_le_exp.mpr (by linarith)
      rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le]
      have h1 := norm_cexp_neg_mul_log_le_one ha hnorm_u
      have h2 : ‖Complex.exp z‖ / ‖1 + (t : ℂ) * Complex.exp z‖ ≤ Real.exp (-w.re) :=
        (div_le_self (norm_nonneg _) hnorm_u).trans hnorm_z
      calc a * ‖Complex.exp (-(a : ℂ) * Complex.log (1 + (t : ℂ) * Complex.exp z))‖ *
            (‖Complex.exp z‖ / ‖1 + (t : ℂ) * Complex.exp z‖)
          ≤ a * 1 * Real.exp (-w.re) := by gcongr
        _ = a * Real.exp (-w.re) := by ring
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    rw [hφ0, sub_zero, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
    dsimp [φ, z] at hmvt
    rw [one_mul] at hmvt
    rw [genSigmoidStripKernel_def, norm_mul, Complex.norm_exp]
    have hre_β : ((β : ℂ) * w).re = β * w.re := by simp [Complex.mul_re]
    rw [hre_β]
    calc Real.exp (β * w.re) *
          ‖1 - Complex.exp (-(a : ℂ) * Complex.log (1 + Complex.exp ((s : ℂ) - w)))‖
        ≤ Real.exp (β * w.re) * (a * Real.exp (-w.re)) :=
          mul_le_mul_of_nonneg_left hmvt (Real.exp_pos _).le
      _ = a * Real.exp (-(1 - β) * w.re) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 1; ring
      _ ≤ max 2 a * Real.exp (-(1 - β) * w.re) :=
          mul_le_mul_of_nonneg_right (le_max_right 2 a) (Real.exp_pos _).le

private lemma genSigmoidStripKernel_ofReal_re (a β s u : ℝ) :
    (genSigmoidStripKernel a β s u).re = Real.exp (β * u) * (1 - genFermiLogistic a u s) := by
  have h1 : (1 : ℂ) + Complex.exp ((s : ℂ) - (u : ℂ)) = ((1 + Real.exp (s - u) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add]
  have h2 : Complex.log ((1 + Real.exp (s - u) : ℝ) : ℂ) =
      ((Real.log (1 + Real.exp (s - u)) : ℝ) : ℂ) :=
    (Complex.ofReal_log (by positivity)).symm
  have h3 : Complex.exp (-(a : ℂ) * ((Real.log (1 + Real.exp (s - u)) : ℝ) : ℂ)) =
      ((genFermiLogistic a u s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, genFermiLogistic_def,
      Real.rpow_def_of_pos (by positivity), mul_comm]
  rw [genSigmoidStripKernel_def, h1, h2, h3, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma genSigmoidNormIntegral_pos {a β : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < genSigmoidNormIntegral a β := by
  let g : ℝ → ℝ := fun v ↦ Real.exp (-β * v) * (1 - (1 + Real.exp v) ^ (-a))
  have hg_eq : ∀ v : ℝ, g v = Real.exp (-β * v) * (1 - genFermiLogistic a 0 v) := fun v ↦ by
    simp [g, genFermiLogistic_def]
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.sub ((continuous_const.add Real.continuous_exp).rpow_const
        fun v ↦ Or.inl (by positivity : (1 : ℝ) + Real.exp v ≠ 0)))
  have hg_pos : ∀ v : ℝ, 0 < g v := fun v ↦ by
    rw [hg_eq]; exact mul_pos (Real.exp_pos _) (one_sub_genFermiLogistic_bounds ha 0 v).1
  have hdom_Iic : IntegrableOn g (Set.Iic 0) :=
    ((integrableOn_exp_mul_Iic (sub_pos.mpr hβ1) 0).const_mul a).mono'
      hg_cont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Iic fun v _ ↦ by
        rw [Real.norm_of_nonneg (hg_pos v).le, hg_eq]
        calc Real.exp (-β * v) * (1 - genFermiLogistic a 0 v)
            ≤ Real.exp (-β * v) * (a * Real.exp (v - 0)) :=
              mul_le_mul_of_nonneg_left (one_sub_genFermiLogistic_bounds ha 0 v).2
                (Real.exp_pos _).le
          _ = a * Real.exp ((1 - β) * v) := by
              rw [sub_zero, mul_left_comm, ← Real.exp_add]; congr 1; ring)
  have hdom_Ioi : IntegrableOn g (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ0) 0).mono'
      hg_cont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun v _ ↦ by
        rw [Real.norm_of_nonneg (hg_pos v).le, hg_eq]
        have hle1 : 1 - genFermiLogistic a 0 v ≤ 1 := by
          linarith [(genFermiLogistic_mem_Ioo ha 0 v).1]
        exact mul_le_of_le_one_right (Real.exp_pos _).le hle1)
  have hg_int : Integrable g := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hdom_Iic.union hdom_Ioi
  exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hg_cont hg_int
    (fun v ↦ (hg_pos v).le) (hg_pos 0).ne'

private lemma integral_re_genSigmoidStripKernel (a β s : ℝ) :
    ∫ u : ℝ, (genSigmoidStripKernel a β s u).re =
      Real.exp (β * s) * genSigmoidNormIntegral a β := by
  rw [← MeasureTheory.integral_sub_left_eq_self
      (fun v : ℝ ↦ (genSigmoidStripKernel a β s v).re) volume s,
    genSigmoidNormIntegral_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [genSigmoidStripKernel_ofReal_re, genFermiLogistic_def, sub_sub_cancel]
  calc Real.exp (β * (s - v)) * (1 - (1 + Real.exp v) ^ (-a))
      = (Real.exp (β * s) * Real.exp (-β * v)) * (1 - (1 + Real.exp v) ^ (-a)) := by
          rw [← Real.exp_add]; congr 2; ring
    _ = Real.exp (β * s) * (Real.exp (-β * v) * (1 - (1 + Real.exp v) ^ (-a))) := by ring

private noncomputable def genSigmoidSincA0 (a β : ℝ) (n : ℕ) : ℝ :=
  if 4 ≤ n then
    (genSigmoidNormIntegral a β)⁻¹ * Approximation.stengerStep β (Real.pi / 3) (n - 3) *
      ∑ j ∈ Finset.Icc (-(Approximation.stengerM1 β (Real.pi / 3) (n - 3) : ℤ))
          (Approximation.stengerM2 β (Real.pi / 3) (n - 3) : ℤ),
        Real.exp (β * ((j : ℝ) * Approximation.stengerStep β (Real.pi / 3) (n - 3)))
  else 0

private noncomputable def genSigmoidSincWeight (a β : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  let M₁ := Approximation.stengerM1 β (Real.pi / 3) (n - 3)
  let M₂ := Approximation.stengerM2 β (Real.pi / 3) (n - 3)
  let τ := Approximation.stengerStep β (Real.pi / 3) (n - 3)
  if 4 ≤ n ∧ k.1 < M₁ + M₂ + 1 then
    -(genSigmoidNormIntegral a β)⁻¹ * τ *
      Real.exp (β * (((-(M₁ : ℤ) + (k.1 : ℤ) : ℤ) : ℝ) * τ))
  else 0

private noncomputable def genSigmoidSincCenter (β : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  let M₁ := Approximation.stengerM1 β (Real.pi / 3) (n - 3)
  let τ := Approximation.stengerStep β (Real.pi / 3) (n - 3)
  ((-(M₁ : ℤ) + (k.1 : ℤ) : ℤ) : ℝ) * τ

private lemma genSigmoidApprox_sinc_eq {a β : ℝ} {n : ℕ} (hn : 4 ≤ n) (hβ0 : 0 < β) (hβ1 : β < 1)
    (s : ℝ) :
    genSigmoidApprox a (genSigmoidSincA0 a β n) (genSigmoidSincWeight a β n)
        (genSigmoidSincCenter β n) s =
      (genSigmoidNormIntegral a β)⁻¹ *
        Quadrature.sincQuadTrunc (fun u ↦ (genSigmoidStripKernel a β s u).re)
          (Approximation.stengerStep β (Real.pi / 3) (n - 3))
          (Approximation.stengerM1 β (Real.pi / 3) (n - 3))
          (Approximation.stengerM2 β (Real.pi / 3) (n - 3)) := by
  classical
  let m : ℕ := n - 3
  let M₁ : ℕ := Approximation.stengerM1 β (Real.pi / 3) m
  let M₂ : ℕ := Approximation.stengerM2 β (Real.pi / 3) m
  let τ : ℝ := Approximation.stengerStep β (Real.pi / 3) m
  let N : ℕ := M₁ + M₂ + 1
  have hN_le : N ≤ n := by
    have h := Approximation.stengerM1_add_stengerM2_add_one_le hβ0 hβ1
      (d := Real.pi / 3) (n := m) (by positivity) (by omega)
    omega
  let activeFin : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.1 < N
  have hsum_filter :
      (∑ k : Fin n, genSigmoidSincWeight a β n k *
          genFermiLogistic a (genSigmoidSincCenter β n k) s) =
        ∑ k ∈ activeFin,
          (-(genSigmoidNormIntegral a β)⁻¹ * τ *
              Real.exp (β * (((-(M₁ : ℤ) + (k.1 : ℤ) : ℤ) : ℝ) * τ))) *
            genFermiLogistic a (((-(M₁ : ℤ) + (k.1 : ℤ) : ℤ) : ℝ) * τ) s := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 < N)]
    have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < N),
        genSigmoidSincWeight a β n k * genFermiLogistic a (genSigmoidSincCenter β n k) s) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      change (if 4 ≤ n ∧ k.1 < N then _ else 0) * _ = 0
      simp only [hk, and_false, ↓reduceIte, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [activeFin, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hw : genSigmoidSincWeight a β n k =
        -(genSigmoidNormIntegral a β)⁻¹ * τ *
          Real.exp (β * (((-(M₁ : ℤ) + (k.1 : ℤ) : ℤ) : ℝ) * τ)) := by
      dsimp only [genSigmoidSincWeight, M₁, M₂, τ, N, m]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hn, hk⟩)
    rw [hw]; rfl
  have hbij :
      (∑ k ∈ activeFin,
          (-(genSigmoidNormIntegral a β)⁻¹ * τ *
              Real.exp (β * (((-(M₁ : ℤ) + (k.1 : ℤ) : ℤ) : ℝ) * τ))) *
            genFermiLogistic a (((-(M₁ : ℤ) + (k.1 : ℤ) : ℤ) : ℝ) * τ) s) =
        ∑ j ∈ Finset.Icc (-(M₁ : ℤ)) (M₂ : ℤ),
          (-(genSigmoidNormIntegral a β)⁻¹ * τ * Real.exp (β * ((j : ℝ) * τ))) *
            genFermiLogistic a ((j : ℝ) * τ) s := by
    refine Finset.sum_bij (fun (k : Fin n) _ ↦ -(M₁ : ℤ) + (k.1 : ℤ)) ?_ ?_ ?_ ?_
    · intro k hk; simp only [activeFin, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [Finset.mem_Icc]; omega
    · intro k₁ _ k₂ _ heq; ext; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      let idx : ℕ := (j + (M₁ : ℤ)).toNat
      have hidx_lt : idx < N := by dsimp [idx]; omega
      exact ⟨⟨idx, lt_of_lt_of_le hidx_lt hN_le⟩, by simp [activeFin, hidx_lt],
        by dsimp [idx]; omega⟩
    · intro _ _; rfl
  rw [genSigmoidApprox_def, genSigmoidSincA0]
  simp only [hn, ↓reduceIte]
  rw [hsum_filter, hbij, Quadrature.sincQuadTrunc_def, mul_comm (genSigmoidNormIntegral a β)⁻¹ τ,
    ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [genSigmoidStripKernel_ofReal_re]
  ring

private lemma genSigmoid_sinc_rate_identities {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {m : ℕ}
    (hm : 0 < m) :
    let C : ℝ := Real.pi * Real.sqrt (β * (1 - β) / 6)
    let τ : ℝ := Approximation.stengerStep β (Real.pi / 3) m
    let M₁ : ℕ := Approximation.stengerM1 β (Real.pi / 3) m
    let M₂ : ℕ := Approximation.stengerM2 β (Real.pi / 3) m
    Real.pi * (Real.pi / 3) / τ = C * Real.sqrt (m : ℝ) ∧
      2 * (C * Real.sqrt (m : ℝ)) ≤ (1 - β) * (M₂ : ℝ) * τ ∧
      2 * (C * Real.sqrt (m : ℝ)) ≤ β * (M₁ : ℝ) * τ := by
  intro C τ M₁ M₂
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hτ_pos : 0 < τ := Approximation.stengerStep_pos hβ0 hβ1 (by positivity) hm
  have hτ_sq : τ ^ 2 = 2 * Real.pi * (Real.pi / 3) / (β * (1 - β) * (m : ℝ)) :=
    Approximation.stengerStep_sq hβ0 hβ1 (by positivity)
  have hpi_d : Real.pi * (Real.pi / 3) / τ = C * Real.sqrt (m : ℝ) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, hτ_sq, mul_pow C (Real.sqrt (m : ℝ)), Real.sq_sqrt hm_pos.le]
    dsimp [C]; rw [mul_pow Real.pi (Real.sqrt (β * (1 - β) / 6)), Real.sq_sqrt (by positivity)]
    field_simp [hβ0.ne', h1β.ne', hm_pos.ne']; ring
  have hM₂_ge : β * (m : ℝ) ≤ (M₂ : ℝ) := by
    dsimp [M₂]; rw [Approximation.stengerM2_eq_ceil hβ0 hβ1 (by positivity) hm]
    exact Nat.le_ceil _
  have hM₁_ge : (1 - β) * (m : ℝ) ≤ (M₁ : ℝ) := by
    dsimp [M₁]; rw [Approximation.stengerM1_eq_ceil hβ0 hβ1 (by positivity) hm]
    exact Nat.le_ceil _
  have h2C : 2 * (C * Real.sqrt (m : ℝ)) = β * (1 - β) * (m : ℝ) * τ := by
    rw [← hpi_d]
    have hmul : (Real.pi * (Real.pi / 3) / τ) * τ = Real.pi * (Real.pi / 3) :=
      div_mul_cancel₀ _ hτ_pos.ne'
    have hmul2 : (β * (1 - β) * (m : ℝ) * τ) * τ = 2 * (Real.pi * (Real.pi / 3)) := by
      calc (β * (1 - β) * (m : ℝ) * τ) * τ = (β * (1 - β) * (m : ℝ)) * τ ^ 2 := by ring
        _ = 2 * (Real.pi * (Real.pi / 3)) := by
            rw [hτ_sq]; field_simp [hβ0.ne', h1β.ne', hm_pos.ne']
    exact mul_right_cancel₀ hτ_pos.ne' (by linarith)
  refine ⟨hpi_d, ?_, ?_⟩
  · rw [h2C]; calc β * (1 - β) * (m : ℝ) * τ = (1 - β) * (β * (m : ℝ)) * τ := by ring
      _ ≤ (1 - β) * (M₂ : ℝ) * τ := by gcongr
  · rw [h2C]; calc β * (1 - β) * (m : ℝ) * τ = β * ((1 - β) * (m : ℝ)) * τ := by ring
      _ ≤ β * (M₁ : ℝ) * τ := by gcongr

private lemma sqrt_sub_sqrt_sub_three_le_gen {n : ℕ} (hn : 4 ≤ n) :
    Real.sqrt (n : ℝ) ≤ Real.sqrt ((n - 3 : ℕ) : ℝ) + 3 / 2 := by
  have hsqrt1 : 1 ≤ Real.sqrt ((n - 3 : ℕ) : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n - 3))
  have hn_eq : (n : ℝ) = ((n - 3 : ℕ) : ℝ) + 3 := by exact_mod_cast (by omega : n = n - 3 + 3)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (by positivity), hn_eq]; nlinarith

/-- **Root-exponential convergence for arbitrary power activations `a > 0` on `(-∞, 0]`**:
for every `a > 0` and `0 < β < 1`, there exist `C > 0`, `M > 0`, and degree-`n` generalized
Fermi--Dirac sigmoid approximants `genSigmoidApproxBCF a (a₀ n) (b n) (s₀ n) ha.le` converging
uniformly on `(-∞, 0]` to `transplantedBranchPower β hβ0` ($s \mapsto e^{\beta s}$) at rate
`M * Real.exp (-C * Real.sqrt n)`. -/
theorem exists_rootExp_genSigmoidApprox_branchPower {a β : ℝ} (ha : 0 < a) (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    ∃ C > 0, ∃ M > 0, ∃ (a₀ : ℕ → ℝ) (b s₀ : ∀ n : ℕ, Fin n → ℝ),
      ∀ n : ℕ,
        ‖transplantedBranchPower β hβ0 - genSigmoidApproxBCF a (a₀ n) (b n) (s₀ n) ha.le‖ ≤
          M * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  let C : ℝ := Real.pi * Real.sqrt (β * (1 - β) / 6)
  have hC_pos : 0 < C := mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))
  have hI_pos : 0 < genSigmoidNormIntegral a β := genSigmoidNormIntegral_pos ha hβ0 hβ1
  let C₀ : ℝ := max 2 a
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le two_pos (le_max_left 2 a)
  let K : ℝ := (genSigmoidNormIntegral a β)⁻¹ *
    ((2 * C₀ * (β⁻¹ + (1 - β)⁻¹)) / (1 - Real.exp (-2 * C)) +
      C₀ / (1 - β) + C₀ / β)
  have hK_pos : 0 < K := by
    have h1m : 0 < 1 - Real.exp (-2 * C) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    positivity
  let M : ℝ := max (K * Real.exp ((3 / 2) * C)) (Real.exp (2 * C))
  refine ⟨C, hC_pos, M, lt_max_of_lt_right (Real.exp_pos _),
    genSigmoidSincA0 a β, genSigmoidSincWeight a β, genSigmoidSincCenter β, fun n ↦ ?_⟩
  by_cases hn4 : 4 ≤ n
  · let m : ℕ := n - 3
    have hm : 0 < m := by omega
    let τ : ℝ := Approximation.stengerStep β (Real.pi / 3) m
    let M₁ : ℕ := Approximation.stengerM1 β (Real.pi / 3) m
    let M₂ : ℕ := Approximation.stengerM2 β (Real.pi / 3) m
    have hτ_pos : 0 < τ := Approximation.stengerStep_pos hβ0 hβ1 (by positivity) hm
    obtain ⟨hpi_d, htail2, htail1⟩ := genSigmoid_sinc_rate_identities hβ0 hβ1 hm
    have hCm_ge : C ≤ C * Real.sqrt (m : ℝ) := by
      have hm1 : 1 ≤ Real.sqrt (m : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
      nlinarith
    have h_large :
        ‖transplantedBranchPower β hβ0 -
            genSigmoidApproxBCF a (genSigmoidSincA0 a β n) (genSigmoidSincWeight a β n)
              (genSigmoidSincCenter β n) ha.le‖ ≤
          K * Real.exp (-C * Real.sqrt (m : ℝ)) := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun s ↦ ?_
      rw [sub_apply, transplantedBranchPower_apply,
        genSigmoidApproxBCF_apply, genSigmoidApprox_sinc_eq hn4 hβ0 hβ1 s.1]
      have hint_eq : Real.exp (β * s.1) =
          (genSigmoidNormIntegral a β)⁻¹ * ∫ u : ℝ, (genSigmoidStripKernel a β s.1 u).re := by
        rw [integral_re_genSigmoidStripKernel, mul_comm (Real.exp _),
          inv_mul_cancel_left₀ hI_pos.ne']
      rw [hint_eq, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hI_pos)]
      have hstrip := hasBiExpStripDecay_genSigmoidStripKernel (β := β) ha s.2
      have hquad := Quadrature.abs_integral_re_sub_sincQuadTrunc_le hstrip
        (by positivity : 0 < Real.pi / 3) hβ0 h1β hC₀_pos.le hτ_pos M₁ M₂
      have hL1 : Quadrature.stripBoundaryL1 (genSigmoidStripKernel a β s.1) (Real.pi / 3) ≤
          2 * C₀ * (β⁻¹ + (1 - β)⁻¹) :=
        hstrip.stripBoundaryL1_le (by positivity) hβ0 h1β
      have h1m_pos : 0 < 1 - Real.exp (-2 * C) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hsinh_bound :
          Real.exp (-Real.pi * (Real.pi / 3) / τ) / (2 * Real.sinh (Real.pi * (Real.pi / 3) / τ)) ≤
            Real.exp (-C * Real.sqrt (m : ℝ)) / (1 - Real.exp (-2 * C)) := by
        have harg : Real.pi * (Real.pi / 3) / τ = C * Real.sqrt (m : ℝ) := hpi_d
        have hneg_arg : -Real.pi * (Real.pi / 3) / τ = -(C * Real.sqrt (m : ℝ)) := by
          rw [← harg]; ring
        rw [harg, hneg_arg, Real.sinh_eq]
        set x : ℝ := C * Real.sqrt (m : ℝ)
        have h1mx_pos : 0 < 1 - Real.exp (-2 * x) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by dsimp [x]; linarith))
        have hdenom_eq : 2 * ((Real.exp x - Real.exp (-x)) / 2) =
            Real.exp x * (1 - Real.exp (-2 * x)) := by
          rw [mul_div_cancel₀ _ two_ne_zero, mul_sub, mul_one, ← Real.exp_add]
          congr 2; ring
        rw [hdenom_eq, div_mul_eq_div_div, ← Real.exp_sub]
        have hsub2 : -x - x = -2 * x := by ring
        rw [hsub2]
        have hnum_le : Real.exp (-2 * x) ≤ Real.exp (-C * Real.sqrt (m : ℝ)) :=
          Real.exp_le_exp.mpr (by dsimp [x]; nlinarith [Real.sqrt_nonneg (m : ℝ)])
        have hden_ge : 1 - Real.exp (-2 * C) ≤ 1 - Real.exp (-2 * x) :=
          sub_le_sub_left (Real.exp_le_exp.mpr (by dsimp [x]; linarith)) 1
        exact div_le_div₀ (Real.exp_pos _).le hnum_le h1m_pos hden_ge
      have hexp_t2 : Real.exp (-(1 - β) * (M₂ : ℝ) * τ) ≤ Real.exp (-C * Real.sqrt (m : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (m : ℝ)])
      have hexp_t1 : Real.exp (-β * (M₁ : ℝ) * τ) ≤ Real.exp (-C * Real.sqrt (m : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (m : ℝ)])
      have hterm1 :
          (Real.exp (-Real.pi * (Real.pi / 3) / τ) /
                (2 * Real.sinh (Real.pi * (Real.pi / 3) / τ))) *
              Quadrature.stripBoundaryL1 (genSigmoidStripKernel a β s.1) (Real.pi / 3) ≤
            (Real.exp (-C * Real.sqrt (m : ℝ)) / (1 - Real.exp (-2 * C))) *
              (2 * C₀ * (β⁻¹ + (1 - β)⁻¹)) :=
        mul_le_mul hsinh_bound hL1 (Quadrature.stripBoundaryL1_nonneg _ _)
          (div_nonneg (Real.exp_pos _).le h1m_pos.le)
      have hterm2 :
          (C₀ / (1 - β)) * Real.exp (-(1 - β) * (M₂ : ℝ) * τ) ≤
            (C₀ / (1 - β)) * Real.exp (-C * Real.sqrt (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_t2 (by positivity)
      have hterm3 :
          (C₀ / β) * Real.exp (-β * (M₁ : ℝ) * τ) ≤
            (C₀ / β) * Real.exp (-C * Real.sqrt (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_t1 (by positivity)
      have hsum_quad :
          |(∫ u : ℝ, (genSigmoidStripKernel a β s.1 u).re) -
              Quadrature.sincQuadTrunc (fun u ↦ (genSigmoidStripKernel a β s.1 u).re) τ M₁ M₂| ≤
            ((2 * C₀ * (β⁻¹ + (1 - β)⁻¹)) / (1 - Real.exp (-2 * C)) +
              C₀ / (1 - β) + C₀ / β) * Real.exp (-C * Real.sqrt (m : ℝ)) := by
        calc |(∫ u : ℝ, (genSigmoidStripKernel a β s.1 u).re) -
                Quadrature.sincQuadTrunc (fun u ↦ (genSigmoidStripKernel a β s.1 u).re) τ M₁ M₂|
            ≤ (Real.exp (-Real.pi * (Real.pi / 3) / τ) /
                  (2 * Real.sinh (Real.pi * (Real.pi / 3) / τ))) *
                Quadrature.stripBoundaryL1 (genSigmoidStripKernel a β s.1) (Real.pi / 3) +
              (C₀ / (1 - β)) * Real.exp (-(1 - β) * (M₂ : ℝ) * τ) +
              (C₀ / β) * Real.exp (-β * (M₁ : ℝ) * τ) := hquad
          _ ≤ (Real.exp (-C * Real.sqrt (m : ℝ)) / (1 - Real.exp (-2 * C))) *
                (2 * C₀ * (β⁻¹ + (1 - β)⁻¹)) +
              (C₀ / (1 - β)) * Real.exp (-C * Real.sqrt (m : ℝ)) +
              (C₀ / β) * Real.exp (-C * Real.sqrt (m : ℝ)) :=
              add_le_add (add_le_add hterm1 hterm2) hterm3
          _ = ((2 * C₀ * (β⁻¹ + (1 - β)⁻¹)) / (1 - Real.exp (-2 * C)) +
                C₀ / (1 - β) + C₀ / β) * Real.exp (-C * Real.sqrt (m : ℝ)) := by ring
      calc (genSigmoidNormIntegral a β)⁻¹ *
            |(∫ u : ℝ, (genSigmoidStripKernel a β s.1 u).re) -
                Quadrature.sincQuadTrunc (fun u ↦ (genSigmoidStripKernel a β s.1 u).re) τ M₁ M₂|
          ≤ (genSigmoidNormIntegral a β)⁻¹ *
              (((2 * C₀ * (β⁻¹ + (1 - β)⁻¹)) / (1 - Real.exp (-2 * C)) +
                C₀ / (1 - β) + C₀ / β) * Real.exp (-C * Real.sqrt (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_quad (inv_pos.mpr hI_pos).le
        _ = K * Real.exp (-C * Real.sqrt (m : ℝ)) := by dsimp [K]; ring
    have hsqrt := sqrt_sub_sqrt_sub_three_le_gen hn4
    have hexp_n : Real.exp (-C * Real.sqrt (m : ℝ)) ≤
        Real.exp ((3 / 2) * C) * Real.exp (-C * Real.sqrt (n : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp [m]; nlinarith)
    calc ‖transplantedBranchPower β hβ0 -
            genSigmoidApproxBCF a (genSigmoidSincA0 a β n) (genSigmoidSincWeight a β n)
              (genSigmoidSincCenter β n) ha.le‖
        ≤ K * Real.exp (-C * Real.sqrt (m : ℝ)) := h_large
      _ ≤ (K * Real.exp ((3 / 2) * C)) * Real.exp (-C * Real.sqrt (n : ℝ)) := by
          calc K * Real.exp (-C * Real.sqrt (m : ℝ))
              ≤ K * (Real.exp ((3 / 2) * C) * Real.exp (-C * Real.sqrt (n : ℝ))) :=
                mul_le_mul_of_nonneg_left hexp_n hK_pos.le
            _ = (K * Real.exp ((3 / 2) * C)) * Real.exp (-C * Real.sqrt (n : ℝ)) := by ring
      _ ≤ M * Real.exp (-C * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hzero : genSigmoidApproxBCF a (genSigmoidSincA0 a β n) (genSigmoidSincWeight a β n)
        (genSigmoidSincCenter β n) ha.le = 0 := by
      ext s
      simp only [genSigmoidApproxBCF_apply, FunLike.coe_zero, Pi.zero_apply,
        genSigmoidApprox_def, genSigmoidSincA0, genSigmoidSincWeight, hn4, false_and, ↓reduceIte,
        zero_mul, Finset.sum_const_zero, add_zero]
    rw [hzero, sub_zero]
    have hnorm1 : ‖transplantedBranchPower β hβ0‖ ≤ 1 := by
      rw [← logPullbackBCF_branchPower β hβ0, LinearIsometry.norm_map, norm_branchPower]
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,
      by linarith [show (n : ℝ) ≤ 4 by exact_mod_cast (by omega : n ≤ 4)]⟩
    have h1 : (1 : ℝ) ≤ Real.exp (2 * C) * Real.exp (-C * Real.sqrt (n : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    exact hnorm1.trans
      (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))

/-- **Asymptotic root-exponential convergence for arbitrary power activations `a > 0` on
`(-∞, 0]`** in `Asymptotics.IsBigO` form. -/
theorem isBigO_transplantedBranchPower_sub_genSigmoidApprox {a β : ℝ} (ha : 0 < a)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (C : ℝ) (a₀ : ℕ → ℝ) (b s₀ : ∀ n : ℕ, Fin n → ℝ), 0 < C ∧
      (fun n : ℕ ↦
        ‖transplantedBranchPower β hβ0 - genSigmoidApproxBCF a (a₀ n) (b n) (s₀ n) ha.le‖)
        =O[Filter.atTop] (fun n : ℕ ↦ Real.exp (-C * Real.sqrt (n : ℝ))) := by
  obtain ⟨C, hC, M, _, a₀, b, s₀, hM⟩ :=
    exists_rootExp_genSigmoidApprox_branchPower ha hβ0 hβ1
  refine ⟨C, a₀, b, s₀, hC, Asymptotics.IsBigO.of_bound M (Eventually.of_forall fun n ↦ ?_)⟩
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hM n

/-- **Root-exponential convergence for generalized power-pole rational sums `(x + ε_k)^(-a)` on
`[0, 1]`** (`a > 0`, `0 < β < 1`) via isometric logarithmic pullback equivalence. -/
theorem exists_rootExp_powerPoleApprox_branchPower {a β : ℝ} (ha : 0 < a) (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    ∃ C > 0, ∃ M > 0, ∃ (a₀ : ℕ → ℝ) (c ε : ∀ n : ℕ, Fin n → ℝ)
      (hε : ∀ (n : ℕ) (k : Fin n), 0 < ε n k),
      ∀ n : ℕ,
        ‖branchPower β hβ0 - powerPoleApproxMap a (a₀ n) (c n) (ε n) (hε n)‖ ≤
          M * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  obtain ⟨C, hC, M, hM_pos, a₀, b, s₀, hM⟩ :=
    exists_rootExp_genSigmoidApprox_branchPower ha hβ0 hβ1
  refine ⟨C, hC, M, hM_pos, a₀,
    fun n k ↦ b n k * Real.exp (a * s₀ n k),
    fun n k ↦ Real.exp (s₀ n k),
    fun n k ↦ Real.exp_pos (s₀ n k), fun n ↦ ?_⟩
  have heq := norm_sub_genSigmoidApproxBCF_eq_norm_sub_powerPoleApproxMap_exp
    (branchPower β hβ0) ha.le (a₀ n) (b n) (s₀ n)
  rw [logPullbackBCF_branchPower] at heq
  rw [← heq]; exact hM n

/-- Specialization at `β = 1 / 2`: root-exponential convergence of generalized sigmoids
`(1 + exp(s - s_k))^(-a)` (`a > 0`) to `transplantedSqrt` ($F(s) = e^{s/2}$) on `(-∞, 0]`. -/
theorem exists_rootExp_genSigmoidApprox_transplantedSqrt {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∃ M > 0, ∃ (a₀ : ℕ → ℝ) (b s₀ : ∀ n : ℕ, Fin n → ℝ),
      ∀ n : ℕ,
        ‖transplantedSqrt - genSigmoidApproxBCF a (a₀ n) (b n) (s₀ n) ha.le‖ ≤
          M * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  obtain ⟨C, hC, M, hM_pos, a₀, b, s₀, hM⟩ :=
    exists_rootExp_genSigmoidApprox_branchPower (β := 1 / 2) ha (by norm_num) (by norm_num)
  rw [transplantedBranchPower_one_half] at hM
  exact ⟨C, hC, M, hM_pos, a₀, b, s₀, hM⟩

/-- Specialization at `β = 1 / 2`: root-exponential convergence of generalized power poles
`(x + ε_k)^(-a)` (`a > 0`) to `modelSqrt` ($f(x) = \sqrt{x}$) on `[0, 1]`. -/
theorem exists_rootExp_powerPoleApprox_modelSqrt {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∃ M > 0, ∃ (a₀ : ℕ → ℝ) (c ε : ∀ n : ℕ, Fin n → ℝ)
      (hε : ∀ (n : ℕ) (k : Fin n), 0 < ε n k),
      ∀ n : ℕ,
        ‖modelSqrt - powerPoleApproxMap a (a₀ n) (c n) (ε n) (hε n)‖ ≤
          M * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  obtain ⟨C, hC, M, hM_pos, a₀, c, ε, hε, hM⟩ :=
    exists_rootExp_powerPoleApprox_branchPower (β := 1 / 2) ha (by norm_num) (by norm_num)
  rw [branchPower_one_half] at hM
  exact ⟨C, hC, M, hM_pos, a₀, c, ε, hε, hM⟩

end PowerPoleActivations

/-! ### 2. Radial Basis Function Translates and Gaussian Kernel Bridge -/

section RadialBasisFunctions

/-- Linear combination of shifted 1D Gaussian radial basis functions
$\sum_{k=0}^{n-1} c_k e^{-t(s - s_{0,k})^2}$ with shape parameter $t \in \mathbb{R}$. -/
noncomputable def gaussianRBFApprox {n : ℕ} (t : ℝ) (c s₀ : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∑ k : Fin n, c k * Real.exp (-t * (s - s₀ k) ^ 2)

theorem gaussianRBFApprox_def {n : ℕ} (t : ℝ) (c s₀ : Fin n → ℝ) (s : ℝ) :
    gaussianRBFApprox t c s₀ s = ∑ k : Fin n, c k * Real.exp (-t * (s - s₀ k) ^ 2) := by rfl

@[simp, grind =]
theorem gaussianRBFApprox_zero_centers (t : ℝ) (c s₀ : Fin 0 → ℝ) (s : ℝ) :
    gaussianRBFApprox t c s₀ s = 0 := by simp [gaussianRBFApprox_def]

/-- Every 1D Gaussian RBF approximant `gaussianRBFApprox t c s₀` is globally $C^\infty$ on
$\mathbb{R}$. -/
theorem contDiff_gaussianRBFApprox {n : ℕ} (t : ℝ) (c s₀ : Fin n → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (gaussianRBFApprox t c s₀) := by
  rw [show gaussianRBFApprox t c s₀ =
      fun s ↦ ∑ k : Fin n, c k * Real.exp (-t * (s - s₀ k) ^ 2) from rfl]
  refine ContDiff.sum fun k _ ↦ contDiff_const.mul (Real.contDiff_exp.comp ?_)
  exact contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)

/-- Bundled bounded continuous map in $C_b(\mathbb{R}, \mathbb{R})$ associated with
`gaussianRBFApprox t c s₀` for shape parameter $t \ge 0$. -/
noncomputable def gaussianRBFApproxBCF {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (c s₀ : Fin n → ℝ) :
    ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (gaussianRBFApprox t c s₀)
    (contDiff_gaussianRBFApprox t c s₀).continuous
    (∑ k : Fin n, |c k|)
    (fun s ↦ by
      rw [Real.norm_eq_abs, gaussianRBFApprox_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _))))

@[simp, grind =]
theorem gaussianRBFApproxBCF_apply {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (c s₀ : Fin n → ℝ) (s : ℝ) :
    gaussianRBFApproxBCF ht c s₀ s = gaussianRBFApprox t c s₀ s := by rfl

/-- Canonical embedding of a real coordinate $s \in \mathbb{R}$ into 1D Euclidean space
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def euclidean1DPt (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ s)

theorem euclidean1DPt_def (s : ℝ) :
    euclidean1DPt s = (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ s) := by rfl

theorem euclidean1DPt_injective : Function.Injective euclidean1DPt := by
  intro s₁ s₂ h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  simpa [euclidean1DPt_def] using h0

private lemma norm_euclidean1DPt_sub_sq (s₁ s₂ : ℝ) :
    ‖euclidean1DPt s₁ - euclidean1DPt s₂‖ ^ 2 = (s₁ - s₂) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [euclidean1DPt_def, Real.norm_eq_abs, sq_abs]

/-- `gaussianRBFApprox t c s₀ s` equals a linear combination of translates of the canonical
multivariate Gaussian kernel `RadialBasis.gaussianKernel t` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem gaussianRBFApprox_eq_sum_gaussianKernel {n : ℕ} (t : ℝ) (c s₀ : Fin n → ℝ) (s : ℝ) :
    gaussianRBFApprox t c s₀ s =
      ∑ k : Fin n,
        c k * RadialBasis.gaussianKernel t (euclidean1DPt s) (euclidean1DPt (s₀ k)) := by
  rw [gaussianRBFApprox_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RadialBasis.gaussianKernel_def, norm_euclidean1DPt_sub_sq]

/-- Gaussian RBF Gram / interpolation matrix
$G_{ij} = \mathrm{gaussianKernel}(t, \mathrm{pt}(s_{0,i}), \mathrm{pt}(s_{0,j}))$ at 1D centers
$s_0 : \mathrm{Fin}\,n \to \mathbb{R}$. -/
noncomputable def gaussianRBFGramMatrix {n : ℕ} (t : ℝ) (s₀ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ RadialBasis.gaussianKernel t (euclidean1DPt (s₀ i)) (euclidean1DPt (s₀ j))

theorem gaussianRBFGramMatrix_def {n : ℕ} (t : ℝ) (s₀ : Fin n → ℝ) (i j : Fin n) :
    gaussianRBFGramMatrix t s₀ i j =
      RadialBasis.gaussianKernel t (euclidean1DPt (s₀ i)) (euclidean1DPt (s₀ j)) := by rfl

/-- **Strict positive definiteness of the 1D Gaussian RBF Gram matrix**: for every shape parameter
$t > 0$ and injective center tuple $s_0 : \mathrm{Fin}\,n \to \mathbb{R}$, the interpolation matrix
`gaussianRBFGramMatrix t s₀` is strictly positive definite (`Matrix.PosDef`). -/
theorem gaussianRBF_gramMatrix_posDef {n : ℕ} {t : ℝ} (ht : 0 < t) {s₀ : Fin n → ℝ}
    (hs₀ : Function.Injective s₀) :
    (gaussianRBFGramMatrix t s₀).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun c hc ↦ ?_⟩
  · ext i j
    simp [gaussianRBFGramMatrix_def, RadialBasis.gaussianKernel_symm]
  · cases n with
    | zero => exact False.elim (hc (Subsingleton.elim c 0))
    | succ m =>
      have hcpd := (Matrix.isStrictlyCPD_iff.mp
        (RadialBasis.isStrictlyCPD_bot_gaussianKernel
          (V := EuclideanSpace ℝ (Fin 1)) ht)).2 m
        (fun i ↦ euclidean1DPt (s₀ i)) (euclidean1DPt_injective.comp hs₀) c hc (by simp)
      have hquad : star c ⬝ᵥ ((gaussianRBFGramMatrix t s₀) *ᵥ c) =
          ∑ i, ∑ j, c i * c j *
            RadialBasis.gaussianKernel t (euclidean1DPt (s₀ i)) (euclidean1DPt (s₀ j)) := by
        simp only [dotProduct, star_trivial, Matrix.mulVec, gaussianRBFGramMatrix_def,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rwa [hquad]

/-- For $t > 0$ and injective centers $s_0 : \mathrm{Fin}\,n \to \mathbb{R}$, the Gaussian RBF
Gram matrix has unit determinant (`IsUnit (gaussianRBFGramMatrix t s₀).det`). -/
theorem isUnit_det_gaussianRBFGramMatrix {n : ℕ} {t : ℝ} (ht : 0 < t) {s₀ : Fin n → ℝ}
    (hs₀ : Function.Injective s₀) :
    IsUnit (gaussianRBFGramMatrix t s₀).det :=
  IsUnit.mk0 _ (gaussianRBF_gramMatrix_posDef ht hs₀).det_pos.ne'

/-- **Unique Gaussian RBF interpolation at distinct centers**: for $t > 0$, injective centers
$s_0 : \mathrm{Fin}\,n \to \mathbb{R}$, and arbitrary target values $y : \mathrm{Fin}\,n \to
\mathbb{R}$, there exists a unique coefficient vector $c : \mathrm{Fin}\,n \to \mathbb{R}$ such
that `gaussianRBFApprox t c s₀ (s₀ i) = y i` for all $i$. -/
theorem existsUnique_gaussianRBF_interp {n : ℕ} {t : ℝ} (ht : 0 < t) {s₀ : Fin n → ℝ}
    (hs₀ : Function.Injective s₀) (y : Fin n → ℝ) :
    ∃! c : Fin n → ℝ, ∀ i : Fin n, gaussianRBFApprox t c s₀ (s₀ i) = y i := by
  have heval : ∀ c : Fin n → ℝ,
      (fun i : Fin n ↦ gaussianRBFApprox t c s₀ (s₀ i)) =
        (gaussianRBFGramMatrix t s₀) *ᵥ c := by
    intro c; ext i
    rw [gaussianRBFApprox_eq_sum_gaussianKernel, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gaussianRBFGramMatrix_def, mul_comm]
  refine ⟨(gaussianRBFGramMatrix t s₀)⁻¹ *ᵥ y, fun i ↦ ?_, fun c hc ↦ ?_⟩
  · have hmul : (gaussianRBFGramMatrix t s₀) *ᵥ ((gaussianRBFGramMatrix t s₀)⁻¹ *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_det_gaussianRBFGramMatrix ht hs₀),
        Matrix.one_mulVec]
    exact congrFun ((heval _).trans hmul) i
  · have hmul : (gaussianRBFGramMatrix t s₀) *ᵥ c = y := (heval c).symm.trans (funext hc)
    calc c = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
      _ = ((gaussianRBFGramMatrix t s₀)⁻¹ * gaussianRBFGramMatrix t s₀) *ᵥ c := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_det_gaussianRBFGramMatrix ht hs₀)]
      _ = (gaussianRBFGramMatrix t s₀)⁻¹ *ᵥ y := by rw [← Matrix.mulVec_mulVec, hmul]

/-- Even radial profile $r \mapsto \frac{1}{4}\mathrm{sech}^2(r / 2)$ underlying `scaleActivity`. -/
noncomputable def scaleActivityRadialProfile (r : ℝ) : ℝ :=
  1 / (4 * Real.cosh (r / 2) ^ 2)

theorem scaleActivityRadialProfile_def (r : ℝ) :
    scaleActivityRadialProfile r = 1 / (4 * Real.cosh (r / 2) ^ 2) := by rfl

/-- Global $C^\infty$ smoothness of `scaleActivityRadialProfile` on $\mathbb{R}$. -/
theorem contDiff_scaleActivityRadialProfile :
    ContDiff ℝ (⊤ : ℕ∞) scaleActivityRadialProfile := by
  have hcosh : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ Real.cosh (r / 2)) := by
    rw [show (fun r : ℝ ↦ Real.cosh (r / 2)) =
        fun r : ℝ ↦ (Real.exp (r / 2) + Real.exp (-(r / 2))) / 2 from
      funext fun r ↦ Real.cosh_eq (r / 2)]
    exact ((Real.contDiff_exp.comp (contDiff_id.div_const 2)).add
      (Real.contDiff_exp.comp (contDiff_id.div_const 2).neg)).div_const 2
  rw [show scaleActivityRadialProfile = fun r : ℝ ↦ 1 / (4 * Real.cosh (r / 2) ^ 2) from rfl]
  refine contDiff_const.div (contDiff_const.mul (hcosh.pow 2)) fun r ↦ ?_
  positivity [Real.cosh_pos (r / 2)]

/-- **Even radial profile representation of `scaleActivity`**: the logistic scale-activity kernel
`scaleActivity s₀ s` depends solely on the Euclidean distance $|s - s_0|$ via the even globally
smooth radial profile $r \mapsto \frac{1}{4}\mathrm{sech}^2(r / 2)$. -/
theorem scaleActivity_eq_even_radial (s₀ s : ℝ) :
    scaleActivity s₀ s = (fun r : ℝ ↦ 1 / (4 * Real.cosh (r / 2) ^ 2)) |s - s₀| := by
  rw [scaleActivity_eq_inv_four_mul_cosh_sq]
  rcases le_total 0 (s - s₀) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; dsimp only; rw [neg_div, Real.cosh_neg]

end RadialBasisFunctions

/-! ### 3. Lebesgue's (1898) ReLU Proof of the Weierstrass Approximation Theorem -/

section LebesgueReLUWeierstrass

/-- Lebesgue's recursive polynomial sequence `P₀ = 0`,
`P_{m+1} = P_m + (1 / 2) * (X ^ 2 - P_m ^ 2)` converging uniformly to `|t|` on `[-1, 1]`. -/
noncomputable def lebesgueAbsPoly : ℕ → Polynomial ℝ
  | 0 => 0
  | m + 1 =>
      lebesgueAbsPoly m + Polynomial.C (1 / 2 : ℝ) * (Polynomial.X ^ 2 - lebesgueAbsPoly m ^ 2)

theorem lebesgueAbsPoly_zero : lebesgueAbsPoly 0 = 0 := by rfl

theorem lebesgueAbsPoly_succ (m : ℕ) :
    lebesgueAbsPoly (m + 1) = lebesgueAbsPoly m +
      Polynomial.C (1 / 2 : ℝ) * (Polynomial.X ^ 2 - lebesgueAbsPoly m ^ 2) := by rfl

private lemma lebesgueAbsPoly_eval_step (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (0 ≤ (lebesgueAbsPoly m).eval t ∧ (lebesgueAbsPoly m).eval t ≤ |t|) ∧
      |t| - (lebesgueAbsPoly m).eval t ≤ |t| * (1 - |t| / 2) ^ m := by
  have htabs : |t| ≤ 1 := abs_le.mpr ht
  induction m with
  | zero => simp [lebesgueAbsPoly_zero]
  | succ m ih =>
    rcases ih with ⟨⟨hp0, hple⟩, hgeom⟩; rw [lebesgueAbsPoly_succ]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X]
    set p : ℝ := (lebesgueAbsPoly m).eval t
    have hsq : p ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith
    have hfact : |t| - (p + 1 / 2 * (t ^ 2 - p ^ 2)) = (|t| - p) * (1 - (|t| + p) / 2) := by
      rw [← sq_abs t]; ring
    have hrem_nn : 0 ≤ 1 - (|t| + p) / 2 := by linarith
    refine ⟨⟨by linarith, by linarith [hfact, mul_nonneg (sub_nonneg.mpr hple) hrem_nn]⟩, ?_⟩
    rw [hfact, pow_succ, ← mul_assoc]
    exact mul_le_mul hgeom (by linarith) hrem_nn
      (mul_nonneg (abs_nonneg t) (pow_nonneg (by linarith) m))

/-- Explicit uniform error bound `|((lebesgueAbsPoly m).eval t) - (|t|)| ≤ 2 / (m + 1)` on
`[-1, 1]`. -/
theorem abs_lebesgueAbsPoly_sub_abs_le (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |((lebesgueAbsPoly m).eval t) - (|t|)| ≤ 2 / ((m : ℝ) + 1) := by
  obtain ⟨⟨_, hle⟩, hgeom⟩ := lebesgueAbsPoly_eval_step m ht
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  set u : ℝ := |t|; have hu1 : u ≤ 1 := abs_le.mpr ht
  have h1p_pos : 0 < 1 + u / 2 := by positivity [abs_nonneg t]
  have h1m_le : 1 - u / 2 ≤ (1 + u / 2)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1p_pos]; nlinarith [sq_nonneg u]
  have hpow1 : (1 - u / 2) ^ m ≤ ((1 + u / 2)⁻¹) ^ m :=
    pow_le_pow_left₀ (by linarith) h1m_le m
  have hpow2 : ((1 + u / 2)⁻¹) ^ m ≤ (1 + (m : ℝ) * (u / 2))⁻¹ := by
    rw [inv_pow]
    exact (inv_le_inv₀ (pow_pos h1p_pos m) (by positivity [abs_nonneg t])).mpr
      (by have := one_add_mul_le_pow (by linarith [abs_nonneg t] : (-2 : ℝ) ≤ u / 2) m; linarith)
  have hrat : u * (1 + (m : ℝ) * (u / 2))⁻¹ ≤ 2 / ((m : ℝ) + 1) := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity [abs_nonneg t]) (by positivity)]
    nlinarith [hu1]
  exact hgeom.trans ((mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (abs_nonneg t)).trans hrat)

/-- Uniform polynomial approximation of `|u|` on `[-R, R]`. -/
theorem exists_poly_approx_abs_Icc (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Polynomial ℝ, ∀ u ∈ Set.Icc (-R) R, |(|u|) - P.eval u| < δ := by
  let R' : ℝ := max R 1; have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * R' / δ)
  refine ⟨Polynomial.C R' * (lebesgueAbsPoly m).comp (Polynomial.C R'⁻¹ * Polynomial.X),
    fun u hu ↦ ?_⟩
  let t : ℝ := R'⁻¹ * u
  have hu' : u ∈ Set.Icc (-R') R' :=
    ⟨(neg_le_neg (le_max_left R 1)).trans hu.1, hu.2.trans (le_max_left R 1)⟩
  have ht : t ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(le_inv_mul_iff₀ hR').mpr (by linarith [hu'.1]),
      (inv_mul_le_iff₀ hR').mpr (by linarith [hu'.2])⟩
  have hu_eq : u = R' * t := by dsimp [t]; rw [mul_inv_cancel_left₀ hR'.ne']
  have hscale : |(Polynomial.C R' *
      (lebesgueAbsPoly m).comp (Polynomial.C R'⁻¹ * Polynomial.X)).eval u - (|u|)| =
      R' * |((lebesgueAbsPoly m).eval t) - (|t|)| := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
    change |R' * (lebesgueAbsPoly m).eval t - (|u|)| = _
    rw [hu_eq, abs_mul, abs_of_pos hR', ← mul_sub, abs_mul, abs_of_pos hR']
  rw [abs_sub_comm, hscale]
  have hdiv : R' * (2 / ((m : ℝ) + 1)) < δ := by
    rw [← mul_div_assoc, mul_comm R' 2]
    exact (div_lt_iff₀ (by positivity)).mpr
      (by nlinarith [(div_lt_iff₀ hδ).mp (lt_trans hm (lt_add_one _))])
  exact (mul_le_mul_of_nonneg_left (abs_lebesgueAbsPoly_sub_abs_le m ht) hR'.le).trans_lt hdiv

/-- Uniform polynomial approximation of `FreeKnotSpline.relu` on `[-R, R]`. -/
theorem exists_poly_approx_relu_Icc (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Polynomial ℝ, ∀ u ∈ Set.Icc (-R) R, |FreeKnotSpline.relu u - P.eval u| < δ := by
  obtain ⟨Q, hQ⟩ := exists_poly_approx_abs_Icc R (by linarith : 0 < 2 * δ)
  refine ⟨Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + Q), fun u hu ↦ ?_⟩
  have hrelu : FreeKnotSpline.relu u = (u + |u|) / 2 := by
    rw [FreeKnotSpline.relu_def]; rcases le_total 0 u with h | h
    · rw [max_eq_right h, abs_of_nonneg h]; ring
    · rw [max_eq_left h, abs_of_nonpos h]; ring
  have heval : (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + Q)).eval u = (u + Q.eval u) / 2 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X]
    ring
  rw [hrelu, heval, show (u + |u|) / 2 - (u + Q.eval u) / 2 = (|u| - Q.eval u) / 2 by ring,
    abs_div, show |(2 : ℝ)| = 2 by norm_num]
  linarith [hQ u hu]

/-- Uniform approximation of any continuous function `f : C(Set.Icc a b, ℝ)` (`a ≤ b`) on
`[a, b]` by a shallow ReLU neural network in `FreeKnotSpline.rawShallowReLUNetworkSpace m`. -/
theorem exists_rawShallowReLU_approx_continuousOn_Icc {a b : ℝ} (hab : a ≤ b)
    (f : C(Set.Icc a b, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (g : ℝ → ℝ),
      g ∈ FreeKnotSpline.rawShallowReLUNetworkSpace m ∧
        ∀ x (hx : x ∈ Set.Icc a b), |f ⟨x, hx⟩ - g x| < ε := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨0, fun _ ↦ f ⟨a, left_mem_Icc.mpr le_rfl⟩, ?_, fun x hx ↦ ?_⟩
    · rw [FreeKnotSpline.mem_rawShallowReLUNetworkSpace_iff]
      exact ⟨f ⟨a, left_mem_Icc.mpr le_rfl⟩, Fin.elim0, Fin.elim0, Fin.elim0, by simp⟩
    · have hxa : x = a := le_antisymm hx.2 hx.1; subst hxa; simpa using hε
  · obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
    let knots : Fin (n + 2) → ℝ := FreeKnotSpline.uniformKnots a b n
    have hsub := FreeKnotSpline.isStrictIntervalSubdivision_uniformKnots hlt n
    let u : Fin (n + 2) → ℝ := fun j ↦ f ⟨knots j,
      ⟨(FreeKnotSpline.uniformKnots_zero a b n).symm ▸ hsub.strictMono.monotone (Fin.zero_le j),
        (FreeKnotSpline.uniformKnots_last a b n).symm ▸ hsub.strictMono.monotone (Fin.le_last j)⟩⟩
    let c : Fin (n + 2) → ℝ := (FreeKnotSpline.reluToNodalEquiv hsub.strictMono).symm u
    refine ⟨n + 1, FreeKnotSpline.reluExpansion knots c, ?_, fun x hx ↦ ?_⟩
    · rw [FreeKnotSpline.mem_rawShallowReLUNetworkSpace_iff]
      refine ⟨c 0, fun j ↦ c j.succ, fun _ ↦ (1 : ℝ), fun j ↦ knots j.castSucc, funext fun x ↦ ?_⟩
      simp only [one_mul]; exact FreeKnotSpline.reluExpansion_eq_add_sum knots c x
    · have hx_sub : x ∈ Set.Icc (knots 0) (knots (Fin.last (n + 1))) := by
        dsimp only [knots]
        rwa [FreeKnotSpline.uniformKnots_zero, FreeKnotSpline.uniformKnots_last]
      have hiUnion : (⋃ k : Fin (n + 1), Set.Icc (knots k.castSucc) (knots k.succ)) =
          Set.Icc (knots 0) (knots (Fin.last (n + 1))) := by
        dsimp only [knots]; rw [FreeKnotSpline.uniformKnots_zero, FreeKnotSpline.uniformKnots_last]
        exact hsub.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos n)
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hiUnion.symm ▸ hx_sub)
      rw [FreeKnotSpline.reluExpansion_reluToNodalEquiv_symm_eq_nodalSpline
          hsub.strictMono u hx_sub,
        FreeKnotSpline.nodalSpline_eq_secantAffineMap hsub.strictMono u k hk,
        TauCeti.secantAffineMap_apply]
      have hcell_pos : 0 < knots k.succ - knots k.castSucc :=
        sub_pos.mpr (hsub.strictMono k.castSucc_lt_succ)
      let t : ℝ := (knots k.succ - knots k.castSucc)⁻¹ * (x - knots k.castSucc)
      have ht0 : 0 ≤ t := mul_nonneg (inv_pos.mpr hcell_pos).le (sub_nonneg.mpr hk.1)
      have ht1 : t ≤ 1 := by
        dsimp [t]; rw [inv_mul_le_iff₀ hcell_pos, mul_one]; linarith [hk.2]
      have hcell_lt : knots k.succ - knots k.castSucc < δ := by
        rw [show knots k.succ - knots k.castSucc = (b - a) / ((n : ℝ) + 1) by
          simp only [knots, FreeKnotSpline.uniformKnots_apply, Fin.val_succ, Fin.val_castSucc,
            Nat.cast_add, Nat.cast_one]; ring]
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
          (by linarith [(div_lt_iff₀ hδ).mp (lt_trans hn (lt_add_one _))])
      have he1 : |f ⟨x, hx⟩ - u k.castSucc| < ε := hδ_unif <| by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk.1)]
        exact (sub_le_sub_right hk.2 _).trans_lt hcell_lt
      have he2 : |f ⟨x, hx⟩ - u k.succ| < ε := hδ_unif <| by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hk.2)]
        exact (sub_le_sub_left hk.1 _).trans_lt hcell_lt
      change |f ⟨x, hx⟩ - (u k.castSucc + t • (u k.succ - u k.castSucc))| < ε
      rw [show f ⟨x, hx⟩ - (u k.castSucc + t • (u k.succ - u k.castSucc)) =
          (1 - t) * (f ⟨x, hx⟩ - u k.castSucc) + t * (f ⟨x, hx⟩ - u k.succ) by
        rw [smul_eq_mul]; ring]
      have hle_comb : |(1 - t) * (f ⟨x, hx⟩ - u k.castSucc) + t * (f ⟨x, hx⟩ - u k.succ)| ≤
          (1 - t) * |f ⟨x, hx⟩ - u k.castSucc| + t * |f ⟨x, hx⟩ - u k.succ| :=
        (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0])
      refine hle_comb.trans_lt ?_
      rcases eq_or_lt_of_le ht0 with ht_z | ht_pos
      · rw [← ht_z]; linarith [he1]
      · rcases eq_or_lt_of_le ht1 with ht_o | ht_lt
        · rw [ht_o]; linarith [he2]
        · linarith [add_lt_add (mul_lt_mul_of_pos_left he1 (sub_pos.mpr ht_lt))
            (mul_lt_mul_of_pos_left he2 ht_pos)]

/-- **Lebesgue's (1898) ReLU proof of the Weierstrass approximation theorem**: every continuous
function `f : C(Set.Icc a b, ℝ)` (`a ≤ b`) is approximated within `ε / 2` by a shallow ReLU
network `g ∈ FreeKnotSpline.rawShallowReLUNetworkSpace m`, and `g` is approximated within `ε / 2`
by a polynomial `P : Polynomial ℝ`, yielding `‖f - P.toContinuousMapOn (Set.Icc a b)‖ < ε`. -/
theorem lebesgue_relu_weierstrass {a b : ℝ} (hab : a ≤ b) (f : C(Set.Icc a b, ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (g : ℝ → ℝ) (P : Polynomial ℝ),
      g ∈ FreeKnotSpline.rawShallowReLUNetworkSpace m ∧
      (∀ x (hx : x ∈ Set.Icc a b), |f ⟨x, hx⟩ - g x| < ε / 2) ∧
      (∀ x ∈ Set.Icc a b, |g x - P.eval x| < ε / 2) ∧
      ‖f - P.toContinuousMapOn (Set.Icc a b)‖ < ε := by
  obtain ⟨m, g, hg_mem, hg_approx⟩ :=
    exists_rawShallowReLU_approx_continuousOn_Icc hab f (half_pos hε)
  obtain ⟨c₀, c, ω, β, rfl⟩ := (FreeKnotSpline.mem_rawShallowReLUNetworkSpace_iff).mp hg_mem
  have hP_exists : ∃ P : Polynomial ℝ, ∀ x ∈ Set.Icc a b,
      |(c₀ + ∑ i : Fin m, c i * FreeKnotSpline.relu (ω i * x - β i)) - P.eval x| < ε / 2 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨Polynomial.C c₀, fun _ _ ↦ by simpa using half_pos hε⟩
    · let M : ℝ := max |a| |b|
      let R : Fin m → ℝ := fun i ↦ |ω i| * M + |β i| + 1
      let δ : Fin m → ℝ := fun i ↦ (ε / 2) / ((m : ℝ) * (|c i| + 1))
      have hδ : ∀ i : Fin m, 0 < δ i := fun i ↦ by positivity
      choose Q hQ using fun i : Fin m ↦ exists_poly_approx_relu_Icc (R i) (hδ i)
      refine ⟨Polynomial.C c₀ + ∑ i : Fin m, Polynomial.C (c i) *
          (Q i).comp (Polynomial.C (ω i) * Polynomial.X - Polynomial.C (β i)), fun x hx ↦ ?_⟩
      have hxM : |x| ≤ M := abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
        by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
      have hu_mem : ∀ i : Fin m, ω i * x - β i ∈ Set.Icc (-R i) (R i) := fun i ↦ abs_le.mp <|
        (abs_sub _ _).trans <| by
          rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left hxM (abs_nonneg (ω i))]
      have heval_sum : (Polynomial.C c₀ + ∑ i : Fin m, Polynomial.C (c i) *
            (Q i).comp (Polynomial.C (ω i) * Polynomial.X - Polynomial.C (β i))).eval x =
            c₀ + ∑ i : Fin m, c i * (Q i).eval (ω i * x - β i) := by
        rw [Polynomial.eval_add, Polynomial.eval_C, show (∑ i : Fin m, Polynomial.C (c i) *
              (Q i).comp (Polynomial.C (ω i) * Polynomial.X - Polynomial.C (β i))).eval x =
            ∑ i : Fin m, (Polynomial.C (c i) *
              (Q i).comp (Polynomial.C (ω i) * Polynomial.X - Polynomial.C (β i))).eval x from
            map_sum (Polynomial.evalRingHom x) _ _]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp
      rw [heval_sum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin m,
          |c i * FreeKnotSpline.relu (ω i * x - β i) - c i * (Q i).eval (ω i * x - β i)| <
            (ε / 2) / (m : ℝ) := fun i ↦ by
        rw [← mul_sub, abs_mul]
        calc |c i| * |FreeKnotSpline.relu (ω i * x - β i) - (Q i).eval (ω i * x - β i)|
            ≤ |c i| * δ i := mul_le_mul_of_nonneg_left (hQ i _ (hu_mem i)).le (abs_nonneg _)
          _ < (|c i| + 1) * δ i := mul_lt_mul_of_pos_right (lt_add_one _) (hδ i)
          _ = (ε / 2) / (m : ℝ) := by
              dsimp [δ]; field_simp [(by positivity : |c i| + 1 ≠ 0), (Nat.cast_ne_zero.mpr hm.ne')]
      calc |∑ i : Fin m, (c i * FreeKnotSpline.relu (ω i * x - β i) -
              c i * (Q i).eval (ω i * x - β i))|
          ≤ ∑ i : Fin m, |c i * FreeKnotSpline.relu (ω i * x - β i) -
              c i * (Q i).eval (ω i * x - β i)| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _i : Fin m, (ε / 2) / (m : ℝ) :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i _ ↦ hterm i
        _ = ε / 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  obtain ⟨P, hP⟩ := hP_exists
  refine ⟨m, fun x ↦ c₀ + ∑ i : Fin m, c i * FreeKnotSpline.relu (ω i * x - β i), P, hg_mem,
    hg_approx, hP, (ContinuousMap.norm_lt_iff _ hε).mpr fun x ↦ ?_⟩
  rw [ContinuousMap.sub_apply, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
    Real.norm_eq_abs]
  exact (abs_sub_le _ _ _).trans_lt (by linarith [hg_approx x.1 x.2, hP x.1 x.2])

end LebesgueReLUWeierstrass

end Papers.arxiv_2303_01967

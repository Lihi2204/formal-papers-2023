module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Ramirez, Juan M. Restrepo, Valerio
   Lucarini, David Weston, "Probabilistic Measures for Biological Adaptation and Resilience",
   arXiv:2307.06974 (v3), https://arxiv.org/abs/2307.06974, DOI:
   https://doi.org/10.1103/PhysRevE.109.024413. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import Papers.arxiv_2307_06974.LinearResponse

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# One-Dimensional Ornstein–Uhlenbeck Diffusion Model (`arXiv:2307.06974v3`)

Constructs the concrete unit-noise ($\sigma = 1$) one-dimensional Ornstein–Uhlenbeck diffusion on
`StateSpace 1` with drift $F_{\epsilon,\alpha}(x) = -e^{\alpha^{(0)}}(x^{(0)} - \epsilon^{(0)})$,
Gaussian stationary density $\bar{p}_{\epsilon,\alpha}$, exact Fokker–Planck stationarity
$\mathcal{L}^*_{\epsilon,\alpha}[\bar{p}_{\epsilon,\alpha}] = 0$, Markov transition semigroup
`ouSemigroup1D`, Feller continuity, and ergodicity, together with a polynomial-Gaussian
integrability helper for Proposition 3.1 and linear-response witnesses.

All results in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2307_06974.ouDrift1D`: drift $F_{\epsilon,\alpha}(x) = -e^\alpha(x - \epsilon)$
  on `StateSpace 1`.
* `Papers.arxiv_2307_06974.ouStationaryDensity1D`,
  `Papers.arxiv_2307_06974.fokkerPlanckOperator_ouStationaryDensity1D_eq_zero`: normalized
  Gaussian stationary density and exact Fokker–Planck equilibrium.
* `Papers.arxiv_2307_06974.ouSemigroup1D`,
  `Papers.arxiv_2307_06974.isMarkovSemigroup_ouSemigroup1D`,
  `Papers.arxiv_2307_06974.continuous_integral_ouSemigroup1D`,
  `Papers.arxiv_2307_06974.tendsto_integral_ouSemigroup1D`: Markov semigroup lifted from
  `ProbabilityTheory.ornsteinUhlenbeckKernel`, Feller continuity, and ergodic convergence.
* `Papers.arxiv_2307_06974.integrable_of_bound_poly_gauss1D`: polynomial-Gaussian domination
  integrability lemma on `StateSpace 1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2307_06974

section OrnsteinUhlenbeckModel

private def e1 : StateSpace 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma e1_apply (x : StateSpace 1) : e1 x = x 0 := rfl

private lemma e1_symm_eq (u : ℝ) : e1.symm u = WithLp.toLp 2 (fun _ : Fin 1 ↦ u) := rfl

private lemma continuous_e1_symm : Continuous (e1.symm : ℝ → StateSpace 1) := by
  rw [show (e1.symm : ℝ → StateSpace 1) = fun u ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u) from
    funext e1_symm_eq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)

private lemma measurePreserving_e1 : MeasurePreserving e1 volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma eucPartial_zero_comp {d : ℕ} {g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {g' : ℝ} (i : Fin d) (hg : HasDerivAt g g' (x i)) :
    eucPartial i (fun y : EuclideanSpace ℝ (Fin d) ↦ g (y i)) x = g' := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i 1)
  have hL_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) = L := by
    ext y; simp [L, EuclideanSpace.inner_single_left]
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) L x := by
    simpa only [← hL_eq] using L.hasFDerivAt
  have hcomp := (hg.hasFDerivAt.comp x hL).fderiv
  change fderiv ℝ (g ∘ fun y ↦ y i) x (EuclideanSpace.single i 1) = g'
  rw [hcomp]; simp [L]

private lemma integrable_abs_pow_mul_exp_neg_half_sq (k : ℕ) :
    Integrable (fun u : ℝ ↦ |u| ^ k * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume := by
  let C : ℝ := 1 + 4 ^ k * (Nat.factorial k : ℝ)
  have hdom : Integrable (fun u : ℝ ↦ C * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun u ↦ ?_)
  have hpow : (u ^ 2 / 4) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (u ^ 2 / 4) :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  have h2k : u ^ (2 * k) ≤ (4 ^ k * (Nat.factorial k : ℝ)) * Real.exp (u ^ 2 / 4) := by
    have hk_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h4k : u ^ (2 * k) = 4 ^ k * (u ^ 2 / 4) ^ k := by
      rw [pow_mul, ← mul_pow, mul_div_cancel₀ _ (by norm_num)]
    rw [h4k]
    calc 4 ^ k * (u ^ 2 / 4) ^ k
        = 4 ^ k * ((Nat.factorial k : ℝ) * ((u ^ 2 / 4) ^ k / (Nat.factorial k : ℝ))) := by
          field_simp
      _ ≤ 4 ^ k * ((Nat.factorial k : ℝ) * Real.exp (u ^ 2 / 4)) := by gcongr
      _ = (4 ^ k * (Nat.factorial k : ℝ)) * Real.exp (u ^ 2 / 4) := by ring
  have hk_le : |u| ^ k ≤ 1 + u ^ (2 * k) := by
    by_cases hu : |u| ≤ 1
    · exact le_add_of_le_of_nonneg (pow_le_one₀ (abs_nonneg _) hu)
        ((pow_nonneg (sq_nonneg u) k).trans_eq (by rw [← pow_mul, mul_comm]))
    · have hu1 : 1 ≤ |u| := le_of_not_ge hu
      have hev : u ^ (2 * k) = |u| ^ (2 * k) := by
        rw [pow_mul, ← sq_abs u, ← pow_mul]
      rw [hev]
      exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ hu1 (by omega))
  have hexp_eq : Real.exp (u ^ 2 / 4) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) =
      Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_le : Real.exp (-(1 / 2 : ℝ) * u ^ 2) ≤ Real.exp (-(1 / 4 : ℝ) * u ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) k)
    (Real.exp_pos _).le)]
  calc |u| ^ k * Real.exp (-(1 / 2 : ℝ) * u ^ 2)
      ≤ (1 + u ^ (2 * k)) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
        mul_le_mul_of_nonneg_right hk_le (Real.exp_pos _).le
    _ = Real.exp (-(1 / 2 : ℝ) * u ^ 2) + u ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
        ring
    _ ≤ Real.exp (-(1 / 4 : ℝ) * u ^ 2) +
          (4 ^ k * (Nat.factorial k : ℝ)) * Real.exp (u ^ 2 / 4) *
            Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
        gcongr
    _ = C * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
        rw [mul_assoc, hexp_eq]; dsimp [C]; ring

/-- Any continuous function $f : \mathbb{R}^1 \to \mathbb{R}$ dominated by
$C(1 + |x^{(0)}|^k) e^{-x^{(0)2}/2}$ is Lebesgue-integrable on `StateSpace 1`. -/
theorem integrable_of_bound_poly_gauss1D {f : StateSpace 1 → ℝ} (hf : Continuous f)
    (C : ℝ) (k : ℕ)
    (hb : ∀ x : StateSpace 1,
      |f x| ≤ C * (1 + |x 0| ^ k) * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) :
    Integrable f volume := by
  have hdom_r : Integrable
      (fun u : ℝ ↦ C * (Real.exp (-(1 / 2 : ℝ) * u ^ 2) +
        |u| ^ k * Real.exp (-(1 / 2 : ℝ) * u ^ 2))) volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).add
      (integrable_abs_pow_mul_exp_neg_half_sq k)).const_mul C
  have hdom : Integrable
      (fun x : StateSpace 1 ↦ C * (Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) +
        |x 0| ^ k * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2))) volume := by
    have hcomp := (measurePreserving_e1.integrable_comp_emb e1.measurableEmbedding).mpr hdom_r
    simpa only [Function.comp_def, e1_apply] using hcomp
  refine hdom.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |f x| ≤ C * (1 + |x 0| ^ k) * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) := hb x
    _ = C * (Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) +
          |x 0| ^ k * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) := by ring

/-- Drift $F_{\epsilon,\alpha}(x) = -e^{\alpha^{(0)}}(x^{(0)} - \epsilon^{(0)})$ of the
one-dimensional Ornstein–Uhlenbeck diffusion on `StateSpace 1`. -/
noncomputable def ouDrift1D (ε : StressorSpace 1) (α : AdaptationSpace 1)
    (x : StateSpace 1) : StateSpace 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ -Real.exp (α 0) * (x 0 - ε 0))

/-- Definitional equality for `ouDrift1D`. -/
theorem ouDrift1D_def (ε : StressorSpace 1) (α : AdaptationSpace 1) :
    ouDrift1D ε α =
      fun x : StateSpace 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ -Real.exp (α 0) * (x 0 - ε 0)) := by
  unfold ouDrift1D; rfl

/-- Coordinate evaluation of `ouDrift1D`. -/
@[simp, grind =]
theorem ouDrift1D_apply (ε : StressorSpace 1) (α : AdaptationSpace 1) (x : StateSpace 1)
    (j : Fin 1) :
    ouDrift1D ε α x j = -Real.exp (α 0) * (x 0 - ε 0) := by
  unfold ouDrift1D; rfl

/-- Normalized Gibbs–Boltzmann Gaussian stationary density
$\bar{p}_{\epsilon,\alpha}(x) = \pi^{-1/2} e^{\alpha/2} \exp(-e^\alpha(x - \epsilon)^2)$ of the
unit-noise ($\sigma = 1$) Ornstein–Uhlenbeck diffusion. -/
noncomputable def ouStationaryDensity1D (ε : StressorSpace 1) (α : AdaptationSpace 1)
    (x : StateSpace 1) : ℝ :=
  (1 / Real.sqrt Real.pi) * Real.exp (α 0 / 2 - Real.exp (α 0) * (x 0 - ε 0) ^ 2)

/-- Definitional equality for `ouStationaryDensity1D`. -/
theorem ouStationaryDensity1D_def (ε : StressorSpace 1) (α : AdaptationSpace 1) :
    ouStationaryDensity1D ε α = fun x : StateSpace 1 ↦
      (1 / Real.sqrt Real.pi) * Real.exp (α 0 / 2 - Real.exp (α 0) * (x 0 - ε 0) ^ 2) := by
  unfold ouStationaryDensity1D; rfl

/-- Pointwise evaluation of `ouStationaryDensity1D`. -/
@[simp, grind =]
theorem ouStationaryDensity1D_apply (ε : StressorSpace 1) (α : AdaptationSpace 1)
    (x : StateSpace 1) :
    ouStationaryDensity1D ε α x =
      (1 / Real.sqrt Real.pi) * Real.exp (α 0 / 2 - Real.exp (α 0) * (x 0 - ε 0) ^ 2) := by
  unfold ouStationaryDensity1D; rfl

/-- Positivity of `ouStationaryDensity1D`. -/
theorem ouStationaryDensity1D_pos (ε : StressorSpace 1) (α : AdaptationSpace 1)
    (x : StateSpace 1) :
    0 < ouStationaryDensity1D ε α x := by
  rw [ouStationaryDensity1D_apply]; positivity

/-- Continuity of `ouStationaryDensity1D`. -/
theorem continuous_ouStationaryDensity1D (ε : StressorSpace 1) (α : AdaptationSpace 1) :
    Continuous (ouStationaryDensity1D ε α) := by
  rw [ouStationaryDensity1D_def]; fun_prop

/-- Normalization $\int_{\mathbb{R}^1} \bar{p}_{\epsilon,\alpha}(x)\,\mathrm{d}x = 1$. -/
theorem integral_ouStationaryDensity1D_eq_one (ε : StressorSpace 1) (α : AdaptationSpace 1) :
    ∫ x, ouStationaryDensity1D ε α x = 1 := by
  let g : ℝ → ℝ := fun u ↦
    ((1 / Real.sqrt Real.pi) * Real.exp (α 0 / 2)) *
      Real.exp (-Real.exp (α 0) * (u - ε 0) ^ 2)
  have hcomp : (fun x : StateSpace 1 ↦ ouStationaryDensity1D ε α x) = fun x ↦ g (e1 x) := by
    ext x; dsimp [g]; rw [ouStationaryDensity1D_apply, e1_apply, sub_eq_add_neg, Real.exp_add]; ring
  rw [hcomp, measurePreserving_e1.integral_comp']
  dsimp [g]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-Real.exp (α 0) * u ^ 2)) (ε 0),
    integral_gaussian (Real.exp (α 0))]
  have hsqrt : Real.exp (α 0 / 2) = Real.sqrt (Real.exp (α 0)) := by
    rw [← Real.sqrt_sq (Real.exp_pos _).le, sq, ← Real.exp_add]; congr 1; ring
  rw [hsqrt, Real.sqrt_div Real.pi_pos.le, one_div]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr (Real.exp_pos _)).ne']

/-- Exact Fokker–Planck stationarity $\mathcal{L}^*_{\epsilon,\alpha}[\bar{p}_{\epsilon,\alpha}]
= 0$ for `ouDrift1D` and $\sigma = 1$. -/
theorem fokkerPlanckOperator_ouStationaryDensity1D_eq_zero
    (ε : StressorSpace 1) (α : AdaptationSpace 1) (x : StateSpace 1) :
    fokkerPlanckOperator ouDrift1D 1 ε α (ouStationaryDensity1D ε α) x = 0 := by
  have hp_deriv : ∀ y : StateSpace 1,
      eucPartial 0 (ouStationaryDensity1D ε α) y =
        -2 * Real.exp (α 0) * (y 0 - ε 0) * ouStationaryDensity1D ε α y := by
    intro y
    let g : ℝ → ℝ := fun t ↦
      (1 / Real.sqrt Real.pi) * Real.exp (α 0 / 2 - Real.exp (α 0) * (t - ε 0) ^ 2)
    have hg : HasDerivAt g (-2 * Real.exp (α 0) * (y 0 - ε 0) * g (y 0)) (y 0) := by
      have harg : HasDerivAt (fun t : ℝ ↦ α 0 / 2 - Real.exp (α 0) * (t - ε 0) ^ 2)
          (-2 * Real.exp (α 0) * (y 0 - ε 0)) (y 0) := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t - ε 0) 1 (y 0) :=
          (hasDerivAt_id (y 0)).sub_const (ε 0)
        exact (((h1.pow 2).const_mul (Real.exp (α 0))).const_sub (α 0 / 2)).congr_deriv
          (by ring)
      exact ((harg.exp).const_mul (1 / Real.sqrt Real.pi)).congr_deriv (by dsimp [g]; ring)
    have hfun : ouStationaryDensity1D ε α = fun y ↦ g (y 0) := by
      ext y; simp [ouStationaryDensity1D_apply, g]
    rw [hfun, eucPartial_zero_comp 0 hg]
  have hcur : (fun y : StateSpace 1 ↦ ouStationaryDensity1D ε α y * ouDrift1D ε α y 0) =
      fun y ↦ (1 / 2 : ℝ) * eucPartial 0 (ouStationaryDensity1D ε α) y := by
    ext y; rw [hp_deriv y, ouDrift1D_apply]; ring
  rw [fokkerPlanckOperator_apply, eucDiv_apply, eucLaplacian_apply, Fin.sum_univ_one,
    Fin.sum_univ_one]
  simp only [PiLp.smul_apply, smul_eq_mul, hcur, eucHessian_apply]
  have hp_cd : ContDiff ℝ 2 (ouStationaryDensity1D ε α) := by
    let coord0 : StateSpace 1 →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hcoord0 : (fun y : StateSpace 1 ↦ y 0) = coord0 := by
      ext y; simp [coord0, EuclideanSpace.inner_single_left]
    have hp_eq : ouStationaryDensity1D ε α = fun y ↦
        (1 / Real.sqrt Real.pi) * Real.exp (α 0 / 2 - Real.exp (α 0) * (coord0 y - ε 0) ^ 2) := by
      ext y; simp [ouStationaryDensity1D_apply, ← hcoord0]
    rw [hp_eq]
    exact contDiff_const.mul (ContDiff.exp (contDiff_const.sub (contDiff_const.mul
      ((coord0.contDiff.sub contDiff_const).pow 2))))
  have hd : DifferentiableAt ℝ (eucPartial 0 (ouStationaryDensity1D ε α)) x :=
    ((contDiff_one_eucPartial hp_cd 0).contDiffAt (x := x)).differentiableAt one_ne_zero
  have hmul : eucPartial 0 (fun y ↦ (1 / 2 : ℝ) * eucPartial 0 (ouStationaryDensity1D ε α) y) x =
      (1 / 2 : ℝ) * eucPartial 0 (eucPartial 0 (ouStationaryDensity1D ε α)) x := by
    simpa [eucPartial_apply] using eucPartial_mul 0 (differentiableAt_const (1 / 2 : ℝ)) hd
  rw [hmul]; ring

/-- Transition kernel semigroup $P_{\epsilon,\alpha}(t)$ of the 1D Ornstein–Uhlenbeck SDE on
`StateSpace 1`, lifted from `ProbabilityTheory.ornsteinUhlenbeckKernel`. -/
noncomputable def ouSemigroup1D (ε : StressorSpace 1) (α : AdaptationSpace 1) (t : ℝ) :
    Kernel (StateSpace 1) (StateSpace 1) :=
  ((ornsteinUhlenbeckKernel (Real.exp (α 0)) (ε 0) 1 t).map e1.symm).comap e1 e1.measurable

private lemma ouSemigroup1D_apply_map (ε : StressorSpace 1) (α : AdaptationSpace 1) (t : ℝ)
    (x : StateSpace 1) :
    ouSemigroup1D ε α t x =
      (ornsteinUhlenbeckKernel (Real.exp (α 0)) (ε 0) 1 t (x 0)).map e1.symm := by
  rw [ouSemigroup1D, Kernel.comap_apply, Kernel.map_apply _ e1.symm.measurable, e1_apply]

/-- Pointwise evaluation of `ouSemigroup1D` as the pushed-forward Gaussian kernel. -/
theorem ouSemigroup1D_apply (ε : StressorSpace 1) (α : AdaptationSpace 1) (t : ℝ)
    (x : StateSpace 1) :
    ouSemigroup1D ε α t x =
      (ornsteinUhlenbeckKernel (Real.exp (α 0)) (ε 0) 1 t (x 0)).map
        (fun u : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u)) := by
  rw [ouSemigroup1D_apply_map, show (e1.symm : ℝ → StateSpace 1) =
    fun u ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u) from funext e1_symm_eq]

/-- Standard-Gaussian expectation representation of `ouSemigroup1D`. -/
theorem integral_ouSemigroup1D (ε : StressorSpace 1) (α : AdaptationSpace 1) (t : ℝ)
    (S : StateSpace 1 → ℝ) (x : StateSpace 1) :
    ∫ y, S y ∂(ouSemigroup1D ε α t x) =
      ∫ w, S (WithLp.toLp 2 (fun _ : Fin 1 ↦
        ornsteinUhlenbeckMean (Real.exp (α 0)) (ε 0) t (x 0) +
          Real.sqrt (ornsteinUhlenbeckVar (Real.exp (α 0)) 1 t) * w)) ∂(gaussianReal 0 1) := by
  rw [ouSemigroup1D_apply_map, e1.symm.measurableEmbedding.integral_map S]
  exact ornsteinUhlenbeckSemigroup_eq_integral_gaussianReal (Real.exp (α 0)) (ε 0) 1 t
    (fun u ↦ S (e1.symm u)) (x 0)

/-- For every horizon $t \in \mathbb{R}$, `ouSemigroup1D ε α t` is a Markov kernel. -/
theorem isMarkovKernel_ouSemigroup1D (ε : StressorSpace 1) (α : AdaptationSpace 1) (t : ℝ) :
    IsMarkovKernel (ouSemigroup1D ε α t) := by
  have : IsMarkovKernel ((ornsteinUhlenbeckKernel (Real.exp (α 0)) (ε 0) 1 t).map e1.symm) :=
    Kernel.IsMarkovKernel.map _ e1.symm.measurable
  rw [ouSemigroup1D]; exact Kernel.IsMarkovKernel.comap _ e1.measurable

/-- Every `ouSemigroup1D ε α` is a genuine continuous-time Markov semigroup. -/
theorem isMarkovSemigroup_ouSemigroup1D (ε : StressorSpace 1) (α : AdaptationSpace 1) :
    IsMarkovSemigroup (ouSemigroup1D ε α) := by
  refine ⟨fun t _ ↦ isMarkovKernel_ouSemigroup1D ε α t, ?_, fun s hs t ht ↦ ?_⟩
  · ext x : 1
    rw [ouSemigroup1D_apply_map, ornsteinUhlenbeckKernel_zero, Kernel.id_apply, Kernel.id_apply,
      Measure.map_dirac' e1.symm.measurable]
    congr 1; ext j; fin_cases j; rfl
  · ext x : 1
    rw [ouSemigroup1D_apply_map, ornsteinUhlenbeckKernel_add (Real.exp_pos _) hs ht (ε 0) 1,
      Kernel.comp_apply, Kernel.comp_apply, ouSemigroup1D_apply_map,
      Measure.map_bind (Kernel.aemeasurable _) e1.symm.measurable.aemeasurable,
      Measure.bind_map e1.symm.measurable.aemeasurable (Kernel.aemeasurable _)]
    simp only [ouSemigroup1D_apply_map, ← e1_apply, MeasurableEquiv.apply_symm_apply]

private lemma continuous_ouKernelArg (ε : StressorSpace 1) (α : AdaptationSpace 1) (w : ℝ) :
    Continuous (fun p : ℝ × StateSpace 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦
      ornsteinUhlenbeckMean (Real.exp (α 0)) (ε 0) p.1 (p.2 0) +
        Real.sqrt (ornsteinUhlenbeckVar (Real.exp (α 0)) 1 p.1) * w)) := by
  have hm_cont : Continuous (fun p : ℝ × StateSpace 1 ↦
      ornsteinUhlenbeckMean (Real.exp (α 0)) (ε 0) p.1 (p.2 0)) := by
    simp only [ornsteinUhlenbeckMean_def]
    exact continuous_const.add
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd).sub
          continuous_const))
  have hv_cont : Continuous (fun p : ℝ × StateSpace 1 ↦
      Real.sqrt (ornsteinUhlenbeckVar (Real.exp (α 0)) 1 p.1)) := by
    simp only [ornsteinUhlenbeckVar_def]
    exact Real.continuous_sqrt.comp (NNReal.continuous_coe.comp (continuous_real_toNNReal.comp
      (continuous_const.mul (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst))))))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ hm_cont.add (hv_cont.mul continuous_const))

/-- Feller continuity of `ouSemigroup1D` in $(t, x)$ for bounded continuous observables. -/
theorem continuous_integral_ouSemigroup1D (ε : StressorSpace 1) (α : AdaptationSpace 1)
    {f : StateSpace 1 → ℝ} (hf : Continuous f) {M : ℝ} (hbdd : ∀ y, |f y| ≤ M) :
    Continuous (fun p : ℝ × StateSpace 1 ↦ ∫ y, f y ∂(ouSemigroup1D ε α p.1 p.2)) := by
  have heq : (fun p : ℝ × StateSpace 1 ↦ ∫ y, f y ∂(ouSemigroup1D ε α p.1 p.2)) =
      fun p ↦ ∫ w, f (WithLp.toLp 2 (fun _ : Fin 1 ↦
        ornsteinUhlenbeckMean (Real.exp (α 0)) (ε 0) p.1 (p.2 0) +
          Real.sqrt (ornsteinUhlenbeckVar (Real.exp (α 0)) 1 p.1) * w)) ∂(gaussianReal 0 1) :=
    funext fun p ↦ integral_ouSemigroup1D ε α p.1 f p.2
  rw [heq]
  refine continuous_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
  · intro p
    have hcont_w : Continuous (fun w : ℝ ↦ f (WithLp.toLp 2 (fun _ : Fin 1 ↦
        ornsteinUhlenbeckMean (Real.exp (α 0)) (ε 0) p.1 (p.2 0) +
          Real.sqrt (ornsteinUhlenbeckVar (Real.exp (α 0)) 1 p.1) * w))) :=
      hf.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ continuous_const.add (continuous_const.mul continuous_id)))
    exact hcont_w.aestronglyMeasurable
  · exact fun p ↦ Filter.Eventually.of_forall fun w ↦ by simpa [Real.norm_eq_abs] using hbdd _
  · exact Filter.Eventually.of_forall fun w ↦ hf.comp (continuous_ouKernelArg ε α w)

/-- Ergodicity of `ouSemigroup1D` toward `lebesgueDensityMeasure (ouStationaryDensity1D ε α)`
for bounded continuous observables. -/
theorem tendsto_integral_ouSemigroup1D (ε : StressorSpace 1) (α : AdaptationSpace 1)
    {S : StateSpace 1 → ℝ} (hS_cont : Continuous S) {M : ℝ} (hbdd : ∀ y, |S y| ≤ M)
    (x : StateSpace 1) :
    Tendsto (fun t ↦ ∫ y, S y ∂(ouSemigroup1D ε α t x)) atTop
      (𝓝 (∫ y, S y ∂(lebesgueDensityMeasure (ouStationaryDensity1D ε α)))) := by
  let γ : ℝ := Real.exp (α 0)
  let μ : ℝ := ε 0
  have hγ : 0 < γ := Real.exp_pos _
  let v_inf : ℝ := 1 / (2 * γ)
  have hv_nonneg : 0 ≤ v_inf := by positivity
  have heq : (fun t ↦ ∫ y, S y ∂(ouSemigroup1D ε α t x)) =
      fun t ↦ ∫ w, S (WithLp.toLp 2 (fun _ : Fin 1 ↦
        ornsteinUhlenbeckMean γ μ t (x 0) +
          Real.sqrt (ornsteinUhlenbeckVar γ 1 t) * w)) ∂(gaussianReal 0 1) :=
    funext fun t ↦ integral_ouSemigroup1D ε α t S x
  have hm_tend : Tendsto (fun t ↦ ornsteinUhlenbeckMean γ μ t (x 0)) atTop (𝓝 μ) := by
    have h1 : Tendsto (fun t : ℝ ↦ -γ * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ)
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-γ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa [ornsteinUhlenbeckMean_apply] using tendsto_const_nhds.add (h2.mul_const (x 0 - μ))
  have hv_tend : Tendsto (fun t ↦ Real.sqrt (ornsteinUhlenbeckVar γ 1 t)) atTop
      (𝓝 (Real.sqrt v_inf)) := by
    refine Real.continuous_sqrt.continuousAt.tendsto.comp ?_
    have h1 : Tendsto (fun t : ℝ ↦ -2 * γ * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * γ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    have hraw : Tendsto (fun t : ℝ ↦ (1 ^ 2 / (2 * γ)) * (1 - Real.exp (-2 * γ * t))) atTop
        (𝓝 v_inf) := by
      have h0 : Tendsto (fun t : ℝ ↦ (1 ^ 2 / (2 * γ)) * (1 - Real.exp (-2 * γ * t))) atTop
          (𝓝 ((1 ^ 2 / (2 * γ)) * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub h2)
      simpa [v_inf] using h0
    have hnn := continuous_real_toNNReal.continuousAt.tendsto.comp hraw
    have hcoe := NNReal.continuous_coe.continuousAt.tendsto.comp hnn
    simpa only [Function.comp_def, ornsteinUhlenbeckVar_def, Real.coe_toNNReal v_inf hv_nonneg]
      using hcoe
  have hlim_eq : ∫ w, S (WithLp.toLp 2 (fun _ : Fin 1 ↦ μ + Real.sqrt v_inf * w))
      ∂(gaussianReal 0 1) =
      ∫ y, S y ∂(lebesgueDensityMeasure (ouStationaryDensity1D ε α)) := by
    have hmap : ornsteinUhlenbeckStationaryMeasure γ μ 1 =
        (gaussianReal 0 1).map (fun w : ℝ ↦ μ + Real.sqrt v_inf * w) := by
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul,
        ornsteinUhlenbeckStationaryMeasure_def]
      simp only [mul_zero, add_zero, mul_one]
      congr 1; apply NNReal.coe_injective
      rw [NNReal.coe_mk, Real.sq_sqrt hv_nonneg]
      simpa [v_inf] using (Real.coe_toNNReal _ (by positivity)).symm
    have hmap_int : ∫ w, S (e1.symm (μ + Real.sqrt v_inf * w)) ∂(gaussianReal 0 1) =
        ∫ u, S (e1.symm u) ∂(ornsteinUhlenbeckStationaryMeasure γ μ 1) := by
      rw [hmap]
      change ∫ w, (S ∘ e1.symm) (μ + Real.sqrt v_inf * w) ∂(gaussianReal 0 1) =
        ∫ u, (S ∘ e1.symm) u ∂((gaussianReal 0 1).map (fun w : ℝ ↦ μ + Real.sqrt v_inf * w))
      exact (integral_map (by fun_prop)
        (hS_cont.comp continuous_e1_symm).aestronglyMeasurable).symm
    change ∫ w, S (e1.symm (μ + Real.sqrt v_inf * w)) ∂(gaussianReal 0 1) = _
    rw [hmap_int, ornsteinUhlenbeckStationaryMeasure_def]
    have hv_ne : Real.toNNReal (1 ^ 2 / (2 * γ)) ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
    rw [gaussianReal_of_var_ne_zero μ hv_ne, gaussianPDF_def,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDFReal μ _).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← stationaryMean_eq_integral_lebesgueDensityMeasure (continuous_ouStationaryDensity1D ε α)
        (ouStationaryDensity1D_pos ε α) (integral_ouStationaryDensity1D_eq_one ε α) S,
      stationaryMean_apply]
    have hpdf : ∀ u : ℝ, gaussianPDFReal μ (Real.toNNReal (1 ^ 2 / (2 * γ))) u =
        ouStationaryDensity1D ε α (e1.symm u) := fun u ↦ by
      rw [gaussianPDFReal_def, Real.coe_toNNReal _ (by positivity), ouStationaryDensity1D_apply]
      dsimp only
      have harg1 : 2 * Real.pi * (1 ^ 2 / (2 * γ)) = Real.pi / γ := by field_simp
      have hsqrt1 : (Real.sqrt (Real.pi / γ))⁻¹ =
          (1 / Real.sqrt Real.pi) * Real.exp (α 0 / 2) := by
        have hsqrt_g : Real.exp (α 0 / 2) = Real.sqrt γ := by
          rw [← Real.sqrt_sq (Real.exp_pos _).le, sq, ← Real.exp_add]
          dsimp [γ]; congr 1; ring
        rw [hsqrt_g, Real.sqrt_div Real.pi_pos.le, inv_div]; ring
      have harg2 : -(u - μ) ^ 2 / (2 * (1 ^ 2 / (2 * γ))) =
          -(γ * (u - μ) ^ 2) := by field_simp
      rw [harg1, hsqrt1, mul_assoc, ← Real.exp_add, harg2]
      have heu : (e1.symm u) 0 = u := rfl
      rw [heu]; dsimp [μ, γ]; ring_nf
    have heq_u : ∫ u : ℝ, (ENNReal.ofReal (gaussianPDFReal μ (1 ^ 2 / (2 * γ)).toNNReal u)).toReal •
        S (e1.symm u) =
        ∫ u : ℝ, S (e1.symm u) * ouStationaryDensity1D ε α (e1.symm u) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul, hpdf u, mul_comm]
    rw [heq_u]
    exact measurePreserving_e1.symm.integral_comp'
      (g := fun y : StateSpace 1 ↦ S y * ouStationaryDensity1D ε α y)
  rw [heq, ← hlim_eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
    (Filter.Eventually.of_forall fun t ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun w ↦ by
      simpa [Real.norm_eq_abs] using hbdd _)
    (integrable_const M)
    (Filter.Eventually.of_forall fun w ↦ ?_)
  · exact (hS_cont.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun _ ↦ continuous_const.add (continuous_const.mul continuous_id)))
      ).aestronglyMeasurable
  · have harg : Tendsto (fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦
        ornsteinUhlenbeckMean γ μ t (x 0) + Real.sqrt (ornsteinUhlenbeckVar γ 1 t) * w))
        atTop (𝓝 (WithLp.toLp 2 (fun _ : Fin 1 ↦ μ + Real.sqrt v_inf * w))) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr fun _ ↦ hm_tend.add (hv_tend.mul_const w))
    exact hS_cont.continuousAt.tendsto.comp harg

end OrnsteinUhlenbeckModel

end Papers.arxiv_2307_06974

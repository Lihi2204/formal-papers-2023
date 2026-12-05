module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Matt Jacobs, "Optimal
   Transport of Linear Systems over Equilibrium Measures", arXiv:2312.10197 (v1),
   https://arxiv.org/abs/2312.10197v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10197.Defs

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Point-to-Point Optimal Control Attainment and Equilibrium Control Reversal

This module establishes the well-posedness and attainment of the point-to-point linear
time-invariant (LTI) optimal control problem together with the equilibrium negated-control
reversal lemma under standard Lean axioms:

1. **Affine minorants and coercive quadratic lower bounds**:
   using geometric Hahn–Banach separation (`ConvexOn.exists_affine_le_of_lt`) and midpoint uniform
   strong convexity in the control variable, `SatisfiesRunningCostAssumption` automatically yields
   both a continuous affine minorant and a pointwise coercive quadratic lower bound
   $c_1 \|u\|_2^2 - C_1 \|\gamma\|_2 - C_2 \le L(\gamma, u)$ with $c_1 > 0$, without requiring the
   quadratic growth constant $\theta \in \mathbb{R}$ in `SatisfiesRunningCostAssumption` to be
   positive.
2. **Duhamel trajectory linearity, $L^2$-congruence, and uniform norm estimates**:
   invariance of `duhamelTrajectory` on $[0, 1]$ under almost-everywhere equality on $(0, 1]$,
   superposition under linear combinations of initial states and $L^2$ controls, and uniform
   supremum bounds on $[0, 1]$ controlled by the $L^2((0, 1]; \mathbb{R}^m)$ control norm.
3. **Running-cost integrability, boundedness below, and a priori $L^2$ energy bounds**:
   automatic strong measurability and integrability of the negative part of $t \mapsto
   L(\gamma(t), u(t))$ along every admissible pair, equivalence between Bochner integrability and
   finiteness of $\int_{(0, 1]} \mathrm{ofReal}(L(\gamma(t), u(t)))\,dt$, boundedness below of the
   point-to-point optimal control objective (`bddBelow_optimalControlCost`), and explicit a priori
   $L^2$ control bounds on sublevel sets of `trajectoryCost`.
4. **Fleming–Rishel existence and uniqueness of optimal controls**:
   attainment (`exists_isOptimalControlPair`) of `optimalControlCost A B L x y` on the Hilbert
   space $L^2((0, 1]; \mathbb{R}^m)$ via Mazur's convex weak lower semicontinuity theorem, Fatou's
   lemma, and Tonelli's direct method (`TauCeti.exists_isMinOn_of_convex_epigraph`), together with
   almost-everywhere uniqueness of the optimal control and pointwise uniqueness of the optimal
   trajectory on $[0, 1]$ (`ae_eq_of_isOptimalControlPair`).
5. **Equilibrium negated-control reversal and endpoint discrepancy counterexample**:
   for equilibrium endpoints $x, y \in E = \ker A$ and an admissible pair $(\gamma, u)$ steering
   $x$ to $y$, the reflected curve $\tilde{\gamma}(t) = -\gamma(t) + x + y$ and negated input $-u$
   satisfy $\dot{\tilde{\gamma}} = A \tilde{\gamma} - B u$ almost everywhere and steer $y$ to $x$
   (`isAdmissiblePair_reflect_neg_control`), accompanied by a concrete counterexample on the
   controllable two-dimensional double integrator (`counterexample_reflect_endpoints_eq_rev`) to
   the unreversed endpoints printed in the display equation.

## Main declarations

- `Papers.arxiv_2312_10197.exists_affine_minorant_of_satisfiesRunningCostAssumption`
- `Papers.arxiv_2312_10197.exists_coercive_lower_bound_of_satisfiesRunningCostAssumption`
- `Papers.arxiv_2312_10197.duhamelTrajectory_congr_ae`,
  `Papers.arxiv_2312_10197.duhamelTrajectory_smul_add_smul`,
  `Papers.arxiv_2312_10197.IsAdmissiblePair.smul_add_smul`,
  `Papers.arxiv_2312_10197.exists_duhamelTrajectory_norm_bound`
- `Papers.arxiv_2312_10197.aestronglyMeasurable_runningCost_of_isAdmissiblePair`,
  `Papers.arxiv_2312_10197.integrableOn_runningCost_iff_lintegral_lt_top`,
  `Papers.arxiv_2312_10197.exists_trajectoryCost_coercive_bound`,
  `Papers.arxiv_2312_10197.bddBelow_optimalControlCost`,
  `Papers.arxiv_2312_10197.exists_control_norm_sq_bound_of_trajectoryCost_le`
- `Papers.arxiv_2312_10197.exists_isOptimalControlPair`,
  `Papers.arxiv_2312_10197.trajectoryCost_convex_combination_le`,
  `Papers.arxiv_2312_10197.ae_eq_of_isOptimalControlPair`
- `Papers.arxiv_2312_10197.isAdmissiblePair_reflect_neg_control`,
  `Papers.arxiv_2312_10197.ae_hasDerivAt_and_endpoints_reflect_neg_control`,
  `Papers.arxiv_2312_10197.counterexample_reflect_endpoints_eq_rev`

## Source correspondence

Formalizes the optimal control well-posedness theorem and equilibrium control-reversal lemma in
Section 3 (`\label{sec:asys}`, lines 239–263) of `autosam.tex`
(`arXiv:2312.10197v1`):
- Lines 241–244 (Fleming–Rishel optimal control attainment):
  `bddBelow_optimalControlCost`, `exists_isOptimalControlPair`, `ae_eq_of_isOptimalControlPair`.
- Lines 246–263, Eqs. (11)–(14):
  `isAdmissiblePair_reflect_neg_control`, `ae_hasDerivAt_and_endpoints_reflect_neg_control`,
  `counterexample_reflect_endpoints_eq_rev`.

## Formalization Notes

In the equilibrium negated-control reversal lemma (`autosam.tex`, `arXiv:2312.10197v1`,
lines 247–260), the prose preceding the lemma (line 246) notes that negating the control achieves
the state transition in the opposite direction from $y$ to $x$, whereas Eq. (14) (`\label{eq:rev}`,
line 257) writes $\tilde{\gamma}(0) = x, \tilde{\gamma}(1) = y$ for
$\tilde{\gamma}(t) = -\gamma(t) + x + y$. Since $\gamma(0) = x$ and $\gamma(1) = y$, direct
evaluation yields $\tilde{\gamma}(0) = y$ and $\tilde{\gamma}(1) = x$; see
`isAdmissiblePair_reflect_neg_control` for the reversed-endpoint statement and
`counterexample_reflect_endpoints_eq_rev` for a counterexample to the literal display endpoints on
the two-dimensional double integrator whenever $x \ne y$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2312_10197

/-! ### Affine minorants and coercive quadratic lower bounds -/

/-- Every running cost $L$ satisfying `SatisfiesRunningCostAssumption` admits a continuous affine
minorant $(\gamma, u) \mapsto \ell(\gamma, u) + c_0 \le L(\gamma, u)$ on
$\mathbb{R}^d \times \mathbb{R}^m$. -/
theorem exists_affine_minorant_of_satisfiesRunningCostAssumption {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : SatisfiesRunningCostAssumption A L) :
    ∃ (ℓ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (c₀ : ℝ),
      ∀ γ u, ℓ (γ, u) + c₀ ≤ L (γ, u) := by
  have hlsc : LowerSemicontinuousOn L univ :=
    hL.continuous.lowerSemicontinuous.lowerSemicontinuousOn univ
  obtain ⟨ℓ, c₀, hle, _⟩ := hL.convexOn_univ.exists_affine_le_of_lt (𝕜 := ℝ)
    (mem_univ (0, 0)) (sub_lt_self (L (0, 0)) zero_lt_one) isClosed_univ hlsc
  exact ⟨ℓ, c₀, fun γ u ↦ by simpa using hle ⟨(γ, u), mem_univ _⟩⟩

/-- Uniform strong convexity in the control variable combined with global convexity under
`SatisfiesRunningCostAssumption` automatically implies a pointwise coercive quadratic lower bound
$c_1 \|u\|_2^2 - C_1 \|\gamma\|_2 - C_2 \le L(\gamma, u)$ with $c_1 > 0$ and $C_1 \ge 0$, without
requiring positivity of the constant $\theta$ in `SatisfiesRunningCostAssumption`. -/
theorem exists_coercive_lower_bound_of_satisfiesRunningCostAssumption {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : SatisfiesRunningCostAssumption A L) :
    ∃ c₁ C₁ C₂ : ℝ, 0 < c₁ ∧ 0 ≤ C₁ ∧ ∀ γ u, c₁ * ‖u‖ ^ 2 - C₁ * ‖γ‖ - C₂ ≤ L (γ, u) := by
  obtain ⟨ℓ, c₀, haff⟩ := exists_affine_minorant_of_satisfiesRunningCostAssumption hL
  obtain ⟨_, ⟨lam, hlam, hsc⟩, _⟩ := satisfiesRunningCostAssumption_iff.mp hL
  refine ⟨lam / 8, ‖ℓ‖, L (0, 0) - 2 * c₀ + 2 * ‖ℓ‖ ^ 2 / lam, by positivity, norm_nonneg ℓ, ?_⟩
  intro γ u
  have hmid := hsc γ 0 u 0 (1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [smul_zero, add_zero, sub_zero] at hmid
  have hlow := haff ((1 / 2 : ℝ) • γ) ((1 / 2 : ℝ) • u)
  have hℓ_half : ℓ ((1 / 2 : ℝ) • γ, (1 / 2 : ℝ) • u) = (1 / 2 : ℝ) * ℓ (γ, u) := by
    change ℓ ((1 / 2 : ℝ) • (γ, u)) = (1 / 2 : ℝ) * ℓ (γ, u)
    rw [map_smul, smul_eq_mul]
  have hℓ_split : -‖ℓ‖ * ‖γ‖ - ‖ℓ‖ * ‖u‖ ≤ ℓ (γ, u) := by
    have hsum : (γ, u) = (γ, (0 : EuclideanSpace ℝ (Fin m))) +
        ((0 : EuclideanSpace ℝ (Fin d)), u) := by simp
    have h1 : |ℓ (γ, 0)| ≤ ‖ℓ‖ * ‖γ‖ := by
      have hop := ℓ.le_opNorm (γ, (0 : EuclideanSpace ℝ (Fin m)))
      simpa [Real.norm_eq_abs, Prod.norm_def] using hop
    have h2 : |ℓ (0, u)| ≤ ‖ℓ‖ * ‖u‖ := by
      have hop := ℓ.le_opNorm ((0 : EuclideanSpace ℝ (Fin d)), u)
      simpa [Real.norm_eq_abs, Prod.norm_def] using hop
    rw [hsum, map_add]
    linarith [neg_abs_le (ℓ (γ, 0)), neg_abs_le (ℓ (0, u))]
  have hyoung : ‖ℓ‖ * ‖u‖ ≤ (lam / 8) * ‖u‖ ^ 2 + 2 * ‖ℓ‖ ^ 2 / lam := by
    have hsq : 0 ≤ (lam / 8) * (‖u‖ - 4 * ‖ℓ‖ / lam) ^ 2 := by positivity
    have hid : (lam / 8) * (‖u‖ - 4 * ‖ℓ‖ / lam) ^ 2 =
        (lam / 8) * ‖u‖ ^ 2 - ‖ℓ‖ * ‖u‖ + 2 * ‖ℓ‖ ^ 2 / lam := by
      field_simp [hlam.ne']
      ring
    linarith
  linarith

/-! ### Duhamel trajectory congruence, superposition, and uniform norm bounds -/

/-- Almost-everywhere equal controls on $(0, 1]$ generate identical Duhamel trajectories at every
time $t \in [0, 1]$. -/
theorem duhamelTrajectory_congr_ae {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : u₁ =ᵐ[volume.restrict (Ioc 0 1)] u₂) :
    ∀ t ∈ Icc (0 : ℝ) 1, duhamelTrajectory A B x u₁ t = duhamelTrajectory A B x u₂ t := by
  intro t ht
  apply WithLp.ofLp_injective 2
  rw [ofLp_duhamelTrajectory, ofLp_duhamelTrajectory]
  congr 1
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  have hu_sub : u₁ =ᵐ[volume.restrict (Ioc 0 t)] u₂ :=
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hu
  refine integral_congr_ae (hu_sub.mono fun s hs ↦ ?_)
  dsimp only
  rw [hs]

private lemma integrableOn_exp_mulVec_of_memLp {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 1))) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IntegrableOn
      (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ (u s).ofLp)) (Ioc 0 t) volume := by
  have hu1 : IntegrableOn u (Ioc 0 1) volume := hu.integrable one_le_two
  have hu_t : IntegrableOn u (Ioc 0 t) volume := hu1.mono_set (Ioc_subset_Ioc_right ht.2)
  let ofLpCLM : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap
  have hbu : IntegrableOn (fun s ↦ B *ᵥ (u s).ofLp) (Ioc 0 t) volume :=
    (B.mulVecLin.toContinuousLinearMap.comp ofLpCLM).integrable_comp hu_t
  have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • A) :=
    (continuous_iff_continuousAt.mpr fun r ↦
      (hasDerivAt_exp_smul_const A r).continuousAt).comp (continuous_const.sub continuous_id)
  rw [IntegrableOn, integrable_pi_iff]
  intro i
  change Integrable (fun s ↦ ∑ j : Fin d,
    NormedSpace.exp ((t - s) • A) i j * (B *ᵥ (u s).ofLp) j) (volume.restrict (Ioc 0 t))
  refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have hg_j : Integrable (fun s ↦ (B *ᵥ (u s).ofLp) j) (volume.restrict (Ioc 0 t)) :=
    (integrable_pi_iff.mp hbu) j
  have hEntry : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j :=
    (LinearMap.mk (R := ℝ) (AddHom.mk (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) fun _ _ ↦ rfl)
      fun _ _ ↦ rfl).continuous_of_finiteDimensional
  have hc_ij : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • A) i j :=
    hEntry.comp hexp
  obtain ⟨C, hC⟩ := isCompact_Icc (a := (0 : ℝ)) (b := t).bddAbove_image
    (continuous_norm.comp hc_ij).continuousOn
  refine (hg_j.norm.const_mul (max C 0)).mono'
    (hc_ij.aestronglyMeasurable.mul hg_j.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hCs : ‖NormedSpace.exp ((t - s) • A) i j‖ ≤ max C 0 :=
    (hC (mem_image_of_mem _ (Ioc_subset_Icc_self hs))).trans (le_max_left C 0)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hCs (norm_nonneg _)

/-- Linear superposition of `duhamelTrajectory` on $[0, 1]$ with respect to initial states and
square-integrable control inputs. -/
theorem duhamelTrajectory_smul_add_smul {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (a b : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin d))
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioc 0 1)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioc 0 1))) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      duhamelTrajectory A B (a • x₁ + b • x₂) (a • u₁ + b • u₂) t =
        a • duhamelTrajectory A B x₁ u₁ t + b • duhamelTrajectory A B x₂ u₂ t := by
  intro t ht
  have hint₁ : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ (u₁ s).ofLp)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (integrableOn_exp_mulVec_of_memLp A B hu₁ ht)
  have hint₂ : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ (u₂ s).ofLp)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (integrableOn_exp_mulVec_of_memLp A B hu₂ ht)
  apply WithLp.ofLp_injective 2
  change (duhamelTrajectory A B (a • x₁ + b • x₂) (a • u₁ + b • u₂) t).ofLp =
    a • (duhamelTrajectory A B x₁ u₁ t).ofLp + b • (duhamelTrajectory A B x₂ u₂ t).ofLp
  rw [ofLp_duhamelTrajectory, ofLp_duhamelTrajectory, ofLp_duhamelTrajectory]
  have hcongr : (∫ s in (0 : ℝ)..t,
      NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ ((a • u₁ + b • u₂) s).ofLp)) =
      a • (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ (u₁ s).ofLp)) +
      b • (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ (u₂ s).ofLp)) := by
    calc
      (∫ s in (0 : ℝ)..t,
          NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ ((a • u₁ + b • u₂) s).ofLp)) =
          ∫ s in (0 : ℝ)..t,
            ((a • fun r ↦ NormedSpace.exp ((t - r) • A) *ᵥ (B *ᵥ (u₁ r).ofLp)) s +
              (b • fun r ↦ NormedSpace.exp ((t - r) • A) *ᵥ (B *ᵥ (u₂ r).ofLp)) s) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        change NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ (a • (u₁ s).ofLp + b • (u₂ s).ofLp)) =
          a • (NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ (u₁ s).ofLp)) +
            b • (NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ (u₂ s).ofLp))
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      _ = (∫ s in (0 : ℝ)..t,
            (a • fun r ↦ NormedSpace.exp ((t - r) • A) *ᵥ (B *ᵥ (u₁ r).ofLp)) s) +
          ∫ s in (0 : ℝ)..t,
            (b • fun r ↦ NormedSpace.exp ((t - r) • A) *ᵥ (B *ᵥ (u₂ r).ofLp)) s :=
        intervalIntegral.integral_add (hint₁.smul a) (hint₂.smul b)
      _ = a • (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ (u₁ s).ofLp)) +
          b • (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ (u₂ s).ofLp)) := by
        dsimp only [Pi.smul_apply]
        rw [intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  rw [hcongr]
  change NormedSpace.exp (t • A) *ᵥ (a • x₁.ofLp + b • x₂.ofLp) + _ = _
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [smul_add]
  abel

/-- Admissible LTI trajectory-control pairs are closed under arbitrary real linear combinations. -/
theorem IsAdmissiblePair.smul_add_smul {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ} {x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin d)}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin d)} {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hadm₁ : IsAdmissiblePair A B x₁ y₁ γ₁ u₁)
    (hadm₂ : IsAdmissiblePair A B x₂ y₂ γ₂ u₂) (a b : ℝ) :
    IsAdmissiblePair A B (a • x₁ + b • x₂) (a • y₁ + b • y₂)
      (fun t ↦ a • γ₁ t + b • γ₂ t) (a • u₁ + b • u₂) := by
  obtain ⟨hu₁, hγ₁, hy₁_eq⟩ := isAdmissiblePair_iff_duhamel.mp hadm₁
  obtain ⟨hu₂, hγ₂, hy₂_eq⟩ := isAdmissiblePair_iff_duhamel.mp hadm₂
  rw [isAdmissiblePair_iff_duhamel]
  refine ⟨(hu₁.const_smul a).add (hu₂.const_smul b), fun t ht ↦ ?_, ?_⟩
  · rw [duhamelTrajectory_smul_add_smul A B a b x₁ x₂ hu₁ hu₂ t ht, hγ₁ t ht, hγ₂ t ht]
  · rw [duhamelTrajectory_smul_add_smul A B a b x₁ x₂ hu₁ hu₂ 1 (right_mem_Icc.mpr zero_le_one),
      hy₁_eq, hy₂_eq]

private lemma norm_sq_L2_eq_integral {m : ℕ}
    (w : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    ‖w‖ ^ 2 = ∫ s in Ioc (0 : ℝ) 1, ‖w s‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq w, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

private lemma integral_norm_le_L2_norm {m : ℕ}
    (w : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    ∫ s in Ioc (0 : ℝ) 1, ‖w s‖ ≤ ‖w‖ := by
  have hμ1 : ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) = 1 := by
    simp [Real.volume_real_Ioc_of_le zero_le_one]
  have hw1 : IntegrableOn (fun s ↦ ‖w s‖) (Ioc 0 1) volume :=
    (Lp.memLp w).norm.integrable one_le_two
  have hw2 : IntegrableOn (fun s ↦ ‖w s‖ ^ 2) (Ioc 0 1) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  set m_w : ℝ := ∫ s in Ioc (0 : ℝ) 1, ‖w s‖
  have hm_nonneg : 0 ≤ m_w := integral_nonneg fun _ ↦ norm_nonneg _
  have hvar_nonneg : 0 ≤ ∫ s in Ioc (0 : ℝ) 1, (‖w s‖ - m_w) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hvar_eq : ∫ s in Ioc (0 : ℝ) 1, (‖w s‖ - m_w) ^ 2 = ‖w‖ ^ 2 - m_w ^ 2 := by
    calc
      ∫ s in Ioc (0 : ℝ) 1, (‖w s‖ - m_w) ^ 2 =
          ∫ s in Ioc (0 : ℝ) 1, ((‖w s‖ ^ 2 - (2 * m_w) * ‖w s‖) + m_w ^ 2 * (1 : ℝ)) :=
        integral_congr_ae (.of_forall fun _ ↦ by ring)
      _ = (∫ s in Ioc (0 : ℝ) 1, (‖w s‖ ^ 2 - (2 * m_w) * ‖w s‖)) +
          ∫ _ in Ioc (0 : ℝ) 1, m_w ^ 2 * (1 : ℝ) :=
        integral_add (Integrable.sub' hw2 (hw1.const_mul (2 * m_w)))
          ((integrable_const (1 : ℝ)).const_mul (m_w ^ 2))
      _ = ((∫ s in Ioc (0 : ℝ) 1, ‖w s‖ ^ 2) -
            (2 * m_w) * ∫ s in Ioc (0 : ℝ) 1, ‖w s‖) +
          m_w ^ 2 * ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) := by
        rw [integral_sub hw2 (hw1.const_mul (2 * m_w)), integral_const_mul, integral_const_mul]
      _ = ‖w‖ ^ 2 - m_w ^ 2 := by
        rw [hμ1, ← norm_sq_L2_eq_integral w]
        ring
  nlinarith [norm_nonneg w]

/-- Uniform supremum estimates on $[0, 1]$ for `duhamelTrajectory`: there exist constants
$K_0, K_1 \ge 0$ depending only on $(A, B)$ such that for all $x \in \mathbb{R}^d$, all
$u_1, u_2 \in L^2((0, 1]; \mathbb{R}^m)$, and all $t \in [0, 1]$,
$\|\gamma_{x, u_1}(t) - \gamma_{x, u_2}(t)\|_2 \le K_1 \|u_1 - u_2\|_{L^2}$ and
$\|\gamma_{x, u_1}(t)\|_2 \le K_0 \|x\|_2 + K_1 \|u_1\|_{L^2}$. -/
theorem exists_duhamelTrajectory_norm_bound {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) :
    ∃ K₀ K₁ : ℝ, 0 ≤ K₀ ∧ 0 ≤ K₁ ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)},
        MemLp u₁ 2 (volume.restrict (Ioc 0 1)) →
        MemLp u₂ 2 (volume.restrict (Ioc 0 1)) →
        ∀ t ∈ Icc (0 : ℝ) 1,
          ‖duhamelTrajectory A B x u₁ t - duhamelTrajectory A B x u₂ t‖ ≤
            K₁ * (∫ s in Ioc (0 : ℝ) 1, ‖u₁ s - u₂ s‖ ^ 2) ^ (1 / 2 : ℝ)) ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin m)},
        MemLp u 2 (volume.restrict (Ioc 0 1)) →
        ∀ t ∈ Icc (0 : ℝ) 1,
          ‖duhamelTrajectory A B x u t‖ ≤
            K₀ * ‖x‖ + K₁ * (∫ s in Ioc (0 : ℝ) 1, ‖u s‖ ^ 2) ^ (1 / 2 : ℝ) := by
  let propCLM : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    { toFun := matApply
      map_add' := fun M N ↦ by
        ext v i
        simp only [add_apply, WithLp.ofLp_add, Pi.add_apply, ofLp_matApply]
        rw [Matrix.add_mulVec, Pi.add_apply]
      map_smul' := fun r M ↦ by
        ext v i
        simp only [FunLike.coe_smul, Pi.smul_apply, WithLp.ofLp_smul,
          RingHom.id_apply, ofLp_matApply, smul_eq_mul]
        rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] }
  have hexp : Continuous fun r : ℝ ↦ propCLM (NormedSpace.exp (r • A)) :=
    propCLM.continuous_of_finiteDimensional.comp
      (continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_exp_smul_const A r).continuousAt)
  let kerCLM : ℝ → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun r ↦ (propCLM (NormedSpace.exp (r • A))).comp (matApply B)
  have hker_cont : Continuous kerCLM :=
    hexp.clm_comp continuous_const
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1).bddAbove_image
    (continuous_norm.comp hexp).continuousOn
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1).bddAbove_image
    (continuous_norm.comp hker_cont).continuousOn
  set K₀ := max M₀ 0
  set K₁ := max M₁ 0
  have hK₀ : 0 ≤ K₀ := le_max_right M₀ 0
  have hK₁ : 0 ≤ K₁ := le_max_right M₁ 0
  have hzero_u : ∀ {v : ℝ → EuclideanSpace ℝ (Fin m)},
      MemLp v 2 (volume.restrict (Ioc 0 1)) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖duhamelTrajectory A B 0 v t‖ ≤
          K₁ * (∫ s in Ioc (0 : ℝ) 1, ‖v s‖ ^ 2) ^ (1 / 2 : ℝ) := by
    intro v hv t ht
    let toLpCLM : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap
    have hint_coord : IntegrableOn
        (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ (v s).ofLp)) (Ioc 0 t) volume :=
      integrableOn_exp_mulVec_of_memLp A B hv ht
    have hduh_eq : duhamelTrajectory A B 0 v t =
        ∫ s in Ioc (0 : ℝ) t, kerCLM (t - s) (v s) := by
      have hcomm := toLpCLM.integral_comp_comm hint_coord
      calc
        duhamelTrajectory A B 0 v t =
            toLpCLM (∫ s in Ioc (0 : ℝ) t,
              NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ (v s).ofLp)) := by
          apply WithLp.ofLp_injective 2
          rw [ofLp_duhamelTrajectory, intervalIntegral.integral_of_le ht.1]
          simp [toLpCLM]
        _ = ∫ s in Ioc (0 : ℝ) t,
              toLpCLM (NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ (v s).ofLp)) := hcomm.symm
        _ = ∫ s in Ioc (0 : ℝ) t, kerCLM (t - s) (v s) := rfl
    rw [hduh_eq]
    have hv_norm_int_01 : IntegrableOn (fun s ↦ ‖v s‖) (Ioc 0 1) volume :=
      hv.norm.integrable one_le_two
    have hv_norm_int_0t : IntegrableOn (fun s ↦ ‖v s‖) (Ioc 0 t) volume :=
      hv_norm_int_01.mono_set (Ioc_subset_Ioc_right ht.2)
    have hpt : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖kerCLM (t - s) (v s)‖ ≤ K₁ * ‖v s‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hts : t - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht.2]⟩
      have hK_le : ‖kerCLM (t - s)‖ ≤ K₁ :=
        (hM₁ (mem_image_of_mem _ hts)).trans (le_max_left M₁ 0)
      exact (kerCLM (t - s)).le_opNorm (v s) |>.trans
        (mul_le_mul_of_nonneg_right hK_le (norm_nonneg (v s)))
    have hstep1 : ‖∫ s in Ioc (0 : ℝ) t, kerCLM (t - s) (v s)‖ ≤
        K₁ * ∫ s in Ioc (0 : ℝ) 1, ‖v s‖ := by
      calc
        ‖∫ s in Ioc (0 : ℝ) t, kerCLM (t - s) (v s)‖ ≤
            ∫ s in Ioc (0 : ℝ) t, ‖kerCLM (t - s) (v s)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioc (0 : ℝ) t, K₁ * ‖v s‖ :=
            integral_mono_ae (toLpCLM.integrable_comp hint_coord).norm (hv_norm_int_0t.const_mul K₁)
              hpt
        _ = K₁ * ∫ s in Ioc (0 : ℝ) t, ‖v s‖ := integral_const_mul K₁ _
        _ ≤ K₁ * ∫ s in Ioc (0 : ℝ) 1, ‖v s‖ :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set hv_norm_int_01 (.of_forall fun _ ↦ norm_nonneg _)
                (Eventually.of_forall (Ioc_subset_Ioc_right ht.2))) hK₁
    set w := hv.toLp v
    have h_l1 : ∫ s in Ioc (0 : ℝ) 1, ‖v s‖ = ∫ s in Ioc (0 : ℝ) 1, ‖w s‖ := by
      refine integral_congr_ae (hv.coeFn_toLp.symm.mono fun s hs ↦ ?_)
      dsimp only
      rw [hs]
    have h_l2 : ∫ s in Ioc (0 : ℝ) 1, ‖v s‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [norm_sq_L2_eq_integral w]
      refine integral_congr_ae (hv.coeFn_toLp.symm.mono fun s hs ↦ ?_)
      dsimp only
      rw [hs]
    have h_rpow : (‖w‖ ^ 2) ^ (1 / 2 : ℝ) = ‖w‖ := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg w)]
    rw [h_l2, h_rpow]
    exact hstep1.trans (mul_le_mul_of_nonneg_left (h_l1.trans_le (integral_norm_le_L2_norm w)) hK₁)
  refine ⟨K₀, K₁, hK₀, hK₁, ?_, ?_⟩
  · intro x u₁ u₂ hu₁ hu₂ t ht
    have hdiff : duhamelTrajectory A B x u₁ t - duhamelTrajectory A B x u₂ t =
        duhamelTrajectory A B 0 (u₁ - u₂) t := by
      have hlin := duhamelTrajectory_smul_add_smul A B 1 (-1) x x hu₁ hu₂ t ht
      simpa [sub_eq_add_neg] using hlin.symm
    rw [hdiff]
    exact hzero_u (hu₁.sub hu₂) t ht
  · intro x u hu t ht
    have hsplit : duhamelTrajectory A B x u t =
        propCLM (NormedSpace.exp (t • A)) x + duhamelTrajectory A B 0 u t := by
      have h0_lp : MemLp (0 : ℝ → EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc 0 1)) :=
        MemLp.zero
      have hlin := duhamelTrajectory_smul_add_smul A B 1 1 x 0 h0_lp hu t ht
      have hx0 : duhamelTrajectory A B x 0 t = propCLM (NormedSpace.exp (t • A)) x := by
        apply WithLp.ofLp_injective 2
        rw [ofLp_duhamelTrajectory]
        simp [propCLM]
      simpa [hx0] using hlin
    rw [hsplit]
    have hKt : ‖propCLM (NormedSpace.exp (t • A))‖ ≤ K₀ :=
      (hM₀ (mem_image_of_mem _ ht)).trans (le_max_left M₀ 0)
    have hx_bound : ‖propCLM (NormedSpace.exp (t • A)) x‖ ≤ K₀ * ‖x‖ :=
      (propCLM (NormedSpace.exp (t • A))).le_opNorm x |>.trans
        (mul_le_mul_of_nonneg_right hKt (norm_nonneg x))
    exact (norm_add_le _ _).trans (add_le_add hx_bound (hzero_u hu t ht))

/-! ### Running-cost integrability, boundedness below, and a priori control bounds -/

/-- Along any admissible trajectory-control pair $(\gamma, u)$ and running cost satisfying
`SatisfiesRunningCostAssumption`, $t \mapsto L(\gamma(t), u(t))$ is almost everywhere strongly
measurable on $(0, 1]$. -/
theorem aestronglyMeasurable_runningCost_of_isAdmissiblePair {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hL : SatisfiesRunningCostAssumption A L) (hadm : IsAdmissiblePair A B x y γ u) :
    AEStronglyMeasurable (fun t ↦ L (γ t, u t)) (volume.restrict (Ioc 0 1)) := by
  obtain ⟨hγ_ac, hu_lp, _, _, _⟩ := isAdmissiblePair_iff.mp hadm
  have hγ_cont : ContinuousOn γ (Ioc 0 1) :=
    hγ_ac.continuousOn.mono (Ioc_subset_Icc_self.trans (by rw [uIcc_of_le (zero_le_one' ℝ)]))
  have hγ_meas : AEStronglyMeasurable γ (volume.restrict (Ioc 0 1)) :=
    hγ_cont.aestronglyMeasurable measurableSet_Ioc
  exact hL.continuous.comp_aestronglyMeasurable (hγ_meas.prodMk hu_lp.aestronglyMeasurable)

/-- Under `SatisfiesRunningCostAssumption`, for every admissible pair $(\gamma, u)$, the negative
part $\max(-L(\gamma(t), u(t)), 0)$ is automatically integrable on $(0, 1]$, so Bochner
integrability of $t \mapsto L(\gamma(t), u(t))$ on $(0, 1]$ is equivalent to finiteness of the
nonnegative Lebesgue integral $\int_{(0, 1]} \mathrm{ofReal}(L(\gamma(t), u(t)))\,dt < \infty$. -/
theorem integrableOn_runningCost_iff_lintegral_lt_top {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hL : SatisfiesRunningCostAssumption A L) (hadm : IsAdmissiblePair A B x y γ u) :
    IntegrableOn (fun t ↦ max (-L (γ t, u t)) 0) (Ioc 0 1) volume ∧
      (IntegrableOn (fun t ↦ L (γ t, u t)) (Ioc 0 1) volume ↔
        (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (L (γ t, u t))) < ⊤) := by
  obtain ⟨c₁, C₁, C₂, hc₁, hC₁, hcoerc⟩ :=
    exists_coercive_lower_bound_of_satisfiesRunningCostAssumption hL
  obtain ⟨hγ_ac, _, _, _, _⟩ := isAdmissiblePair_iff.mp hadm
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    simpa [uIcc_of_le (zero_le_one' ℝ)] using hγ_ac.continuousOn
  have hmaj_cont : ContinuousOn (fun t ↦ C₁ * ‖γ t‖ + |C₂|) (Icc 0 1) :=
    (continuousOn_const.mul (continuous_norm.comp_continuousOn hγ_cont)).add continuousOn_const
  have hmaj_int : IntegrableOn (fun t ↦ C₁ * ‖γ t‖ + |C₂|) (Ioc 0 1) volume :=
    hmaj_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hL_meas := aestronglyMeasurable_runningCost_of_isAdmissiblePair hL hadm
  have hneg_meas : AEStronglyMeasurable
      (fun t ↦ max (-L (γ t, u t)) 0) (volume.restrict (Ioc 0 1)) :=
    hL_meas.neg.sup aestronglyMeasurable_const
  have hneg_bound : ∀ t, max (-L (γ t, u t)) 0 ≤ C₁ * ‖γ t‖ + |C₂| := by
    intro t
    have hlow := hcoerc (γ t) (u t)
    have hpos : 0 ≤ c₁ * ‖u t‖ ^ 2 := by positivity
    have hneg_le : -L (γ t, u t) ≤ C₁ * ‖γ t‖ + |C₂| := by linarith [le_abs_self C₂]
    exact max_le hneg_le (by positivity)
  have hneg_int : IntegrableOn (fun t ↦ max (-L (γ t, u t)) 0) (Ioc 0 1) volume := by
    refine hmaj_int.mono' hneg_meas (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact hneg_bound t
  refine ⟨hneg_int, ?_⟩
  constructor
  · intro hint
    have hle : ∀ t, ENNReal.ofReal (L (γ t, u t)) ≤ ‖L (γ t, u t)‖ₑ := fun t ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    exact (lintegral_mono hle).trans_lt hint.2
  · intro hfin
    have hpos_meas : AEStronglyMeasurable
        (fun t ↦ max (L (γ t, u t)) 0) (volume.restrict (Ioc 0 1)) :=
      hL_meas.sup aestronglyMeasurable_const
    have hpos_nonneg : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc 0 1)]
        fun t ↦ max (L (γ t, u t)) 0 :=
      .of_forall fun _ ↦ le_max_right _ _
    have hpos_int : IntegrableOn (fun t ↦ max (L (γ t, u t)) 0) (Ioc 0 1) volume := by
      refine ⟨hpos_meas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hpos_nonneg]
      simpa [ENNReal.ofReal_eq_zero] using hfin
    refine (hpos_int.add hneg_int).mono' hL_meas (.of_forall fun t ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rcases le_total 0 (L (γ t, u t)) with hge | hle
    · rw [abs_of_nonneg hge]
      linarith [le_max_left (L (γ t, u t)) 0, le_max_right (-L (γ t, u t)) 0]
    · rw [abs_of_nonpos hle]
      linarith [le_max_right (L (γ t, u t)) 0, le_max_left (-L (γ t, u t)) 0]

/-- Uniform coercive $L^2$ control lower bound on `trajectoryCost` for admissible pairs starting
at $x$ under `SatisfiesRunningCostAssumption`. -/
theorem exists_trajectoryCost_coercive_bound {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : SatisfiesRunningCostAssumption A L) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ α β : ℝ, 0 < α ∧ ∀ {y : EuclideanSpace ℝ (Fin d)}
      {γ : ℝ → EuclideanSpace ℝ (Fin d)} {u : ℝ → EuclideanSpace ℝ (Fin m)},
      IsAdmissiblePair A B x y γ u →
      IntegrableOn (fun t ↦ L (γ t, u t)) (Ioc 0 1) volume →
      α * (∫ t in Ioc (0 : ℝ) 1, ‖u t‖ ^ 2) - β ≤ trajectoryCost L γ u := by
  obtain ⟨c₁, C₁, C₂, hc₁, hC₁, hcoerc⟩ :=
    exists_coercive_lower_bound_of_satisfiesRunningCostAssumption hL
  obtain ⟨K₀, K₁, _, hK₁, _, hduh_norm⟩ := exists_duhamelTrajectory_norm_bound A B
  refine ⟨c₁ / 2, C₁ * K₀ * ‖x‖ + C₂ + (C₁ * K₁) ^ 2 / (2 * c₁), half_pos hc₁, ?_⟩
  intro y γ u hadm hint
  have hu : MemLp u 2 (volume.restrict (Ioc 0 1)) := (isAdmissiblePair_iff.mp hadm).2.1
  have hγ_duh := eq_duhamelTrajectory_of_isAdmissiblePair hadm
  set E_u : ℝ := ∫ s in Ioc (0 : ℝ) 1, ‖u s‖ ^ 2
  have hEu_nonneg : 0 ≤ E_u := integral_nonneg fun _ ↦ sq_nonneg _
  set R_u : ℝ := E_u ^ (1 / 2 : ℝ)
  have hRu_sq : R_u ^ 2 = E_u := by
    dsimp only [R_u]
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hEu_nonneg]
  have hu_sq_int : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ioc 0 1) volume :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hconst_int : IntegrableOn
      (fun _ : ℝ ↦ C₁ * (K₀ * ‖x‖ + K₁ * R_u) + C₂) (Ioc 0 1) volume :=
    integrable_const _
  have hlow_int : IntegrableOn
      (fun t ↦ c₁ * ‖u t‖ ^ 2 - (C₁ * (K₀ * ‖x‖ + K₁ * R_u) + C₂)) (Ioc 0 1) volume :=
    (hu_sq_int.const_mul c₁).sub hconst_int
  have hpt : ∀ᵐ t ∂volume.restrict (Ioc 0 1),
      c₁ * ‖u t‖ ^ 2 - (C₁ * (K₀ * ‖x‖ + K₁ * R_u) + C₂) ≤ L (γ t, u t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have hnorm_t : ‖γ t‖ ≤ K₀ * ‖x‖ + K₁ * R_u := by
      rw [hγ_duh t ht_Icc]
      exact hduh_norm x hu t ht_Icc
    have hC₁_mul : C₁ * ‖γ t‖ ≤ C₁ * (K₀ * ‖x‖ + K₁ * R_u) :=
      mul_le_mul_of_nonneg_left hnorm_t hC₁
    linarith [hcoerc (γ t) (u t)]
  have hint_le := integral_mono_ae hlow_int hint hpt
  have hμ1 : ∫ _ in Ioc (0 : ℝ) 1, (C₁ * (K₀ * ‖x‖ + K₁ * R_u) + C₂) =
      C₁ * (K₀ * ‖x‖ + K₁ * R_u) + C₂ := by
    simp [Real.volume_real_Ioc_of_le zero_le_one]
  rw [integral_sub (hu_sq_int.const_mul c₁) hconst_int, integral_const_mul, hμ1,
    ← trajectoryCost_def] at hint_le
  change c₁ * E_u - (C₁ * (K₀ * ‖x‖ + K₁ * R_u) + C₂) ≤ trajectoryCost L γ u at hint_le
  have hyoung : C₁ * K₁ * R_u ≤ (c₁ / 2) * E_u + (C₁ * K₁) ^ 2 / (2 * c₁) := by
    have hsq : 0 ≤ (c₁ / 2) * (R_u - C₁ * K₁ / c₁) ^ 2 := by positivity
    have hid : (c₁ / 2) * (R_u - C₁ * K₁ / c₁) ^ 2 =
        (c₁ / 2) * R_u ^ 2 - C₁ * K₁ * R_u + (C₁ * K₁) ^ 2 / (2 * c₁) := by
      field_simp [hc₁.ne']
      ring
    rw [hRu_sq] at hid
    linarith
  linarith

/-- Under `SatisfiesRunningCostAssumption`, the set of finite admissible running costs between any
endpoints $x, y \in \mathbb{R}^d$ is bounded below (even without controllability). -/
theorem bddBelow_optimalControlCost {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : SatisfiesRunningCostAssumption A L) (x y : EuclideanSpace ℝ (Fin d)) :
    BddBelow {J : ℝ | ∃ γ u, IsAdmissiblePair A B x y γ u ∧
      IntegrableOn (fun t ↦ L (γ t, u t)) (Ioc 0 1) volume ∧ trajectoryCost L γ u = J} := by
  obtain ⟨α, β, hα, hbound⟩ := exists_trajectoryCost_coercive_bound (B := B) hL x
  refine ⟨-β, ?_⟩
  rintro J ⟨γ, u, hadm, hint, rfl⟩
  have hnonneg : 0 ≤ α * ∫ t in Ioc (0 : ℝ) 1, ‖u t‖ ^ 2 :=
    mul_nonneg hα.le (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith [hbound hadm hint]

/-- Sublevel sets of `trajectoryCost` over admissible pairs starting at $x$ obey an explicit
a priori $L^2((0, 1]; \mathbb{R}^m)$ control energy bound. -/
theorem exists_control_norm_sq_bound_of_trajectoryCost_le {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : SatisfiesRunningCostAssumption A L)
    (x : EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {y : EuclideanSpace ℝ (Fin d)}
      {γ : ℝ → EuclideanSpace ℝ (Fin d)} {u : ℝ → EuclideanSpace ℝ (Fin m)},
      IsAdmissiblePair A B x y γ u →
      IntegrableOn (fun t ↦ L (γ t, u t)) (Ioc 0 1) volume →
      trajectoryCost L γ u ≤ M →
      ∫ t in Ioc (0 : ℝ) 1, ‖u t‖ ^ 2 ≤ R := by
  obtain ⟨α, β, hα, hbound⟩ := exists_trajectoryCost_coercive_bound (B := B) hL x
  refine ⟨max ((M + β) / α) 0, le_max_right _ _, ?_⟩
  intro y γ u hadm hint hle
  have h1 : (∫ t in Ioc (0 : ℝ) 1, ‖u t‖ ^ 2) ≤ (M + β) / α :=
    (le_div_iff₀ hα).mpr (by linarith [hbound hadm hint])
  exact h1.trans (le_max_left _ _)

/-! ### Fleming–Rishel existence and uniqueness of optimal control pairs -/

/-- Strong convexity of `trajectoryCost` along convex combinations of admissible trajectory-control
pairs under `SatisfiesRunningCostAssumption`. -/
theorem trajectoryCost_convex_combination_le {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : SatisfiesRunningCostAssumption A L) :
    ∃ lam : ℝ, 0 < lam ∧
      ∀ {x₀ y₀ x₁ y₁ : EuclideanSpace ℝ (Fin d)}
        {γ₀ γ₁ : ℝ → EuclideanSpace ℝ (Fin d)}
        {u₀ u₁ : ℝ → EuclideanSpace ℝ (Fin m)} {α : ℝ},
        IsAdmissiblePair A B x₀ y₀ γ₀ u₀ →
        IntegrableOn (fun t ↦ L (γ₀ t, u₀ t)) (Ioc 0 1) volume →
        IsAdmissiblePair A B x₁ y₁ γ₁ u₁ →
        IntegrableOn (fun t ↦ L (γ₁ t, u₁ t)) (Ioc 0 1) volume →
        α ∈ Ioo (0 : ℝ) 1 →
        IntegrableOn
          (fun t ↦ L (α • γ₀ t + (1 - α) • γ₁ t, α • u₀ t + (1 - α) • u₁ t))
          (Ioc 0 1) volume ∧
          trajectoryCost L (fun t ↦ α • γ₀ t + (1 - α) • γ₁ t) (α • u₀ + (1 - α) • u₁) ≤
            α * trajectoryCost L γ₀ u₀ + (1 - α) * trajectoryCost L γ₁ u₁ -
              α * (1 - α) * lam / 2 * ∫ t in Ioc (0 : ℝ) 1, ‖u₀ t - u₁ t‖ ^ 2 := by
  obtain ⟨_, ⟨lam, hlam, hsc⟩, _⟩ := satisfiesRunningCostAssumption_iff.mp hL
  refine ⟨lam, hlam, ?_⟩
  intro x₀ y₀ x₁ y₁ γ₀ γ₁ u₀ u₁ α hadm₀ hint₀ hadm₁ hint₁ hα
  have hadm_α : IsAdmissiblePair A B (α • x₀ + (1 - α) • x₁) (α • y₀ + (1 - α) • y₁)
      (fun t ↦ α • γ₀ t + (1 - α) • γ₁ t) (α • u₀ + (1 - α) • u₁) :=
    hadm₀.smul_add_smul hadm₁ α (1 - α)
  have hu₀ : MemLp u₀ 2 (volume.restrict (Ioc 0 1)) := (isAdmissiblePair_iff.mp hadm₀).2.1
  have hu₁ : MemLp u₁ 2 (volume.restrict (Ioc 0 1)) := (isAdmissiblePair_iff.mp hadm₁).2.1
  have hdiff_int : IntegrableOn (fun t ↦ ‖u₀ t - u₁ t‖ ^ 2) (Ioc 0 1) volume :=
    (memLp_two_iff_integrable_sq_norm (hu₀.sub hu₁).aestronglyMeasurable).mp (hu₀.sub hu₁)
  obtain ⟨hneg_int, _⟩ := integrableOn_runningCost_iff_lintegral_lt_top hL hadm_α
  have hrhs_int : IntegrableOn
      (fun t ↦ (α * L (γ₀ t, u₀ t) + (1 - α) * L (γ₁ t, u₁ t)) -
        α * (1 - α) * lam / 2 * ‖u₀ t - u₁ t‖ ^ 2) (Ioc 0 1) volume :=
    ((hint₀.const_mul α).add (hint₁.const_mul (1 - α))).sub
      (hdiff_int.const_mul (α * (1 - α) * lam / 2))
  have hpt : ∀ t, L (α • γ₀ t + (1 - α) • γ₁ t, α • u₀ t + (1 - α) • u₁ t) ≤
      (α * L (γ₀ t, u₀ t) + (1 - α) * L (γ₁ t, u₁ t)) -
        α * (1 - α) * lam / 2 * ‖u₀ t - u₁ t‖ ^ 2 :=
    fun t ↦ hsc (γ₀ t) (γ₁ t) (u₀ t) (u₁ t) α hα
  have hint_α : IntegrableOn
      (fun t ↦ L (α • γ₀ t + (1 - α) • γ₁ t, α • u₀ t + (1 - α) • u₁ t))
      (Ioc 0 1) volume := by
    have hmeas := aestronglyMeasurable_runningCost_of_isAdmissiblePair hL hadm_α
    refine (hrhs_int.norm.add hneg_int.norm).mono' hmeas (.of_forall fun t ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply, Pi.smul_apply]
    set val := L (α • γ₀ t + (1 - α) • γ₁ t, α • u₀ t + (1 - α) • u₁ t)
    set hi := (α * L (γ₀ t, u₀ t) + (1 - α) * L (γ₁ t, u₁ t)) -
      α * (1 - α) * lam / 2 * ‖u₀ t - u₁ t‖ ^ 2
    have hval_hi : val ≤ hi := hpt t
    rcases le_total 0 val with hge | hle
    · rw [abs_of_nonneg hge]
      linarith [le_abs_self hi, abs_nonneg (max (-val) 0)]
    · rw [abs_of_nonpos hle]
      linarith [le_max_left (-val) 0, le_abs_self (max (-val) 0), abs_nonneg hi]
  refine ⟨hint_α, ?_⟩
  rw [trajectoryCost_def, trajectoryCost_def, trajectoryCost_def]
  calc
    (∫ t in Ioc (0 : ℝ) 1, L (α • γ₀ t + (1 - α) • γ₁ t, (α • u₀ + (1 - α) • u₁) t)) ≤
        ∫ t in Ioc (0 : ℝ) 1, ((α * L (γ₀ t, u₀ t) + (1 - α) * L (γ₁ t, u₁ t)) -
          α * (1 - α) * lam / 2 * ‖u₀ t - u₁ t‖ ^ 2) :=
      integral_mono hint_α hrhs_int fun t ↦ hpt t
    _ = (∫ t in Ioc (0 : ℝ) 1, (α * L (γ₀ t, u₀ t) + (1 - α) * L (γ₁ t, u₁ t))) -
        ∫ t in Ioc (0 : ℝ) 1, α * (1 - α) * lam / 2 * ‖u₀ t - u₁ t‖ ^ 2 :=
      integral_sub ((hint₀.const_mul α).add (hint₁.const_mul (1 - α)))
        (hdiff_int.const_mul (α * (1 - α) * lam / 2))
    _ = α * (∫ t in Ioc (0 : ℝ) 1, L (γ₀ t, u₀ t)) +
        (1 - α) * (∫ t in Ioc (0 : ℝ) 1, L (γ₁ t, u₁ t)) -
        α * (1 - α) * lam / 2 * ∫ t in Ioc (0 : ℝ) 1, ‖u₀ t - u₁ t‖ ^ 2 := by
      rw [integral_add (hint₀.const_mul α) (hint₁.const_mul (1 - α)),
        integral_const_mul, integral_const_mul, integral_const_mul]

/-- Point-to-point optimal control attainment: for every controllable LTI system $(A, B)$, running
cost $L$ satisfying `SatisfiesRunningCostAssumption`, and endpoints $x, y \in \mathbb{R}^d$, there
exists an optimal control pair $(\gamma, u)$ achieving `optimalControlCost A B L x y`. -/
theorem exists_isOptimalControlPair {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hctrl : Matrix.IsControllable A B) (hL : SatisfiesRunningCostAssumption A L)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∃ γ u, IsOptimalControlPair A B L x y γ u ∧
      optimalControlCost A B L x y = trajectoryCost L γ u := by
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let H := Lp (EuclideanSpace ℝ (Fin m)) 2 μ
  obtain ⟨ℓ, c₀, haff⟩ := exists_affine_minorant_of_satisfiesRunningCostAssumption hL
  obtain ⟨K₀, K₁, _, hK₁, hduh_diff, hduh_norm⟩ := exists_duhamelTrajectory_norm_bound A B
  -- Decompose L(γ, u) = L_pos(γ, u) + (ℓ(γ, u) + c₀) with L_pos ≥ 0
  let mAff : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦ ℓ p + c₀
  let LPos : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦ L p - mAff p
  have hLPos_nonneg : ∀ p, 0 ≤ LPos p := fun p ↦ sub_nonneg.mpr (haff p.1 p.2)
  have hLPos_cont : Continuous LPos :=
    hL.continuous.sub (ℓ.continuous.add continuous_const)
  -- Uniform norm bound on duhamelTrajectory differences on H
  have hduh_lip : ∀ (w₁ w₂ : H), ∀ t ∈ Icc (0 : ℝ) 1,
      ‖duhamelTrajectory A B x w₁ t - duhamelTrajectory A B x w₂ t‖ ≤ K₁ * ‖w₁ - w₂‖ := by
    intro w₁ w₂ t ht
    have h1 := hduh_diff x (Lp.memLp w₁) (Lp.memLp w₂) t ht
    have h2 : ∫ s in Ioc (0 : ℝ) 1, ‖(w₁ : ℝ → _) s - (w₂ : ℝ → _) s‖ ^ 2 = ‖w₁ - w₂‖ ^ 2 := by
      rw [norm_sq_L2_eq_integral (w₁ - w₂)]
      refine integral_congr_ae ((Lp.coeFn_sub w₁ w₂).symm.mono fun s hs ↦ ?_)
      rw [Pi.sub_apply] at hs
      dsimp only
      rw [hs]
    have h3 : (‖w₁ - w₂‖ ^ 2) ^ (1 / 2 : ℝ) = ‖w₁ - w₂‖ := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
    rwa [h2, h3] at h1
  -- Continuity of endpoint map w ↦ duhamelTrajectory A B x w 1 on H
  have hcont_end : Continuous (fun w : H ↦ duhamelTrajectory A B x w 1) := by
    refine Metric.continuous_iff.mpr fun w ε hε ↦ ⟨ε / (K₁ + 1), by positivity, fun w' hw' ↦ ?_⟩
    rw [dist_eq_norm] at hw' ⊢
    have hbound := hduh_lip w' w 1 (right_mem_Icc.mpr zero_le_one)
    have hlt : K₁ * ‖w' - w‖ < (K₁ + 1) * (ε / (K₁ + 1)) := by
      calc
        K₁ * ‖w' - w‖ ≤ (K₁ + 1) * ‖w' - w‖ := by nlinarith [norm_nonneg (w' - w)]
        _ < (K₁ + 1) * (ε / (K₁ + 1)) := mul_lt_mul_of_pos_left hw' (by positivity)
    exact hbound.trans_lt (by field_simp [show K₁ + 1 ≠ 0 by positivity] at hlt ⊢; exact hlt)
  -- Admissible closed convex subset C_xy ⊆ H
  let C_xy : Set H := {w : H | duhamelTrajectory A B x w 1 = y}
  have hC_closed : IsClosed C_xy := isClosed_singleton.preimage hcont_end
  have hC_conv : Convex ℝ C_xy := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    change duhamelTrajectory A B x (a • w₁ + b • w₂ : H) 1 = y
    have hae : ((a • w₁ + b • w₂ : H) : ℝ → _) =ᵐ[μ] a • (w₁ : ℝ → _) + b • (w₂ : ℝ → _) := by
      filter_upwards [Lp.coeFn_add (a • w₁) (b • w₂), Lp.coeFn_smul a w₁, Lp.coeFn_smul b w₂]
        with s hadd ha_s hb_s
      rw [hadd, Pi.add_apply, ha_s, hb_s]
      rfl
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    rw [duhamelTrajectory_congr_ae A B x hae 1 h1]
    have hlin := duhamelTrajectory_smul_add_smul A B a b x x (Lp.memLp w₁) (Lp.memLp w₂) 1 h1
    have hxx : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
    rw [hxx] at hlin
    rw [hlin, hw₁, hw₂, ← add_smul, hab, one_smul]
  -- Nonemptiness of C_xy and finite-cost Gramian witness w₀ ∈ C_xy
  set u₀ := continuousGramianControl A B x y
  have hadm₀ := isAdmissiblePair_continuousGramianControl_of_isControllable hctrl x y
  obtain ⟨hu₀_lp, _, hy₀_end⟩ := isAdmissiblePair_iff_duhamel.mp hadm₀
  let w₀ : H := hu₀_lp.toLp u₀
  have hw₀_mem : w₀ ∈ C_xy := by
    change duhamelTrajectory A B x w₀ 1 = y
    rw [duhamelTrajectory_congr_ae A B x hu₀_lp.coeFn_toLp 1 (right_mem_Icc.mpr zero_le_one)]
    exact hy₀_end
  have hC_ne : C_xy.Nonempty := ⟨w₀, hw₀_mem⟩
  -- Continuous affine part IAff(w) := ∫ t, mAff(γ_w t, w t) ∂μ and nonnegative part JPos(w)
  have hmAff_int : ∀ w : H,
      Integrable (fun t ↦ mAff (duhamelTrajectory A B x w t, w t)) μ := by
    intro w
    have hγ_ac := absolutelyContinuousOnInterval_duhamelTrajectory A B x (Lp.memLp w)
    have hγ_cont : ContinuousOn (duhamelTrajectory A B x w) (Icc 0 1) := by
      simpa [uIcc_of_le (zero_le_one' ℝ)] using hγ_ac.continuousOn
    have hγ_int : Integrable (duhamelTrajectory A B x w) μ :=
      hγ_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hw_int : Integrable w μ := (Lp.memLp w).integrable one_le_two
    exact (ℓ.integrable_comp (hγ_int.prodMk hw_int)).add (integrable_const c₀)
  let IAff : H → ℝ := fun w ↦ ∫ t, mAff (duhamelTrajectory A B x w t, w t) ∂μ
  let JPos : H → ℝ≥0∞ :=
    fun w ↦ ∫⁻ t, ENNReal.ofReal (LPos (duhamelTrajectory A B x w t, w t)) ∂μ
  let Φ : H → EReal := fun w ↦ (JPos w).toEReal + (IAff w : EReal)
  -- Measurability of L and LPos along (duhamelTrajectory A B x w, w)
  have hL_meas_H : ∀ w : H,
      AEStronglyMeasurable (fun t ↦ L (duhamelTrajectory A B x w t, w t)) μ := by
    intro w
    have hγ_ac := absolutelyContinuousOnInterval_duhamelTrajectory A B x (Lp.memLp w)
    have hγ_cont : ContinuousOn (duhamelTrajectory A B x w) (Ioc 0 1) :=
      hγ_ac.continuousOn.mono (Ioc_subset_Icc_self.trans (by rw [uIcc_of_le (zero_le_one' ℝ)]))
    exact hL.continuous.comp_aestronglyMeasurable
      ((hγ_cont.aestronglyMeasurable measurableSet_Ioc).prodMk (Lp.aestronglyMeasurable w))
  have hLPos_meas_H : ∀ w : H,
      AEMeasurable (fun t ↦ ENNReal.ofReal (LPos (duhamelTrajectory A B x w t, w t))) μ := by
    intro w
    have hγ_ac := absolutelyContinuousOnInterval_duhamelTrajectory A B x (Lp.memLp w)
    have hγ_cont : ContinuousOn (duhamelTrajectory A B x w) (Ioc 0 1) :=
      hγ_ac.continuousOn.mono (Ioc_subset_Icc_self.trans (by rw [uIcc_of_le (zero_le_one' ℝ)]))
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((hLPos_cont.comp_aestronglyMeasurable
        ((hγ_cont.aestronglyMeasurable measurableSet_Ioc).prodMk
          (Lp.aestronglyMeasurable w))).aemeasurable)
  -- Bridge between Φ w, Integrable, and trajectoryCost
  have hΦ_ne_bot : ∀ w : H, Φ w ≠ ⊥ := by
    intro w
    dsimp [Φ]
    intro hbot
    rcases eq_or_ne (JPos w) ⊤ with htop | hntop
    · simp [htop] at hbot
    · have hcoe : (JPos w).toEReal = ((JPos w).toReal : EReal) := by
        rw [← ENNReal.coe_toNNReal hntop]
        rfl
      rw [hcoe, ← EReal.coe_add] at hbot
      exact EReal.coe_ne_bot _ hbot
  have hΦ_iff_int : ∀ w : H, Φ w ≠ ⊤ ↔
      Integrable (fun t ↦ L (duhamelTrajectory A B x w t, w t)) μ := by
    intro w
    have htop_iff : Φ w ≠ ⊤ ↔ JPos w < ⊤ := by
      dsimp [Φ]
      constructor
      · intro hne
        by_contra! hge
        have htop : JPos w = ⊤ := top_unique hge
        simp [htop] at hne
      · intro hlt
        have hcoe : (JPos w).toEReal = ((JPos w).toReal : EReal) := by
          rw [← ENNReal.coe_toNNReal hlt.ne]
          rfl
        rw [hcoe, ← EReal.coe_add]
        exact EReal.coe_ne_top _
    have hLPos_ae_nonneg : (0 : ℝ → ℝ) ≤ᵐ[μ]
        fun t ↦ LPos (duhamelTrajectory A B x w t, w t) :=
      .of_forall fun _ ↦ hLPos_nonneg _
    rw [htop_iff]
    constructor
    · intro hlt
      have hLPos_int : Integrable (fun t ↦ LPos (duhamelTrajectory A B x w t, w t)) μ := by
        refine ⟨(hL_meas_H w).sub (hmAff_int w).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal hLPos_ae_nonneg]
        exact hlt
      have heq : (fun t ↦ L (duhamelTrajectory A B x w t, w t)) =
          fun t ↦ LPos (duhamelTrajectory A B x w t, w t) +
            mAff (duhamelTrajectory A B x w t, w t) := by
        ext t; simp [LPos]
      rw [heq]
      exact hLPos_int.add (hmAff_int w)
    · intro hint
      have hLPos_int : Integrable (fun t ↦ LPos (duhamelTrajectory A B x w t, w t)) μ :=
        hint.sub (hmAff_int w)
      exact (hasFiniteIntegral_iff_ofReal hLPos_ae_nonneg).mp hLPos_int.2
  have hΦ_eq_cost : ∀ w : H,
      Integrable (fun t ↦ L (duhamelTrajectory A B x w t, w t)) μ →
      Φ w = (trajectoryCost L (duhamelTrajectory A B x w) w : EReal) := by
    intro w hint
    have hlt : JPos w < ⊤ := by
      have hne := (hΦ_iff_int w).mpr hint
      dsimp [Φ] at hne
      by_contra! hge
      simp [top_unique hge] at hne
    have hcoe : (JPos w).toEReal = ((JPos w).toReal : EReal) := by
      rw [← ENNReal.coe_toNNReal hlt.ne]
      rfl
    have hLPos_int : Integrable (fun t ↦ LPos (duhamelTrajectory A B x w t, w t)) μ :=
      hint.sub (hmAff_int w)
    have htoReal : (JPos w).toReal =
        ∫ t, LPos (duhamelTrajectory A B x w t, w t) ∂μ := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ hLPos_nonneg _)
        hLPos_int.aestronglyMeasurable]
    dsimp [Φ]
    rw [hcoe, ← EReal.coe_add, htoReal, trajectoryCost_def]
    congr 1
    calc
      (∫ t, LPos (duhamelTrajectory A B x w t, w t) ∂μ) + IAff w =
          ∫ t, (LPos (duhamelTrajectory A B x w t, w t) +
            mAff (duhamelTrajectory A B x w t, w t)) ∂μ :=
        (integral_add hLPos_int (hmAff_int w)).symm
      _ = ∫ t, L (duhamelTrajectory A B x w t, w t) ∂μ := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        simp [LPos]
  -- Continuity of IAff : H → ℝ
  have hIAff_cont : Continuous IAff := by
    refine Metric.continuous_iff.mpr fun w ε hε ↦ ?_
    set C_lip := ‖ℓ‖ * (K₁ + 1) + 1
    refine ⟨ε / C_lip, by positivity, fun w' hw' ↦ ?_⟩
    rw [dist_eq_norm] at hw'
    rw [Real.dist_eq]
    have hsub_eq : IAff w' - IAff w =
        ∫ t, ℓ (duhamelTrajectory A B x w' t - duhamelTrajectory A B x w t,
          (w' : ℝ → _) t - (w : ℝ → _) t) ∂μ := by
      dsimp [IAff, mAff]
      rw [← integral_sub (hmAff_int w') (hmAff_int w)]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      have hlin : ℓ (duhamelTrajectory A B x w' t, w' t) -
          ℓ (duhamelTrajectory A B x w t, w t) =
          ℓ (duhamelTrajectory A B x w' t - duhamelTrajectory A B x w t,
            (w' : ℝ → _) t - (w : ℝ → _) t) := by
        rw [← map_sub]
        rfl
      linarith
    rw [hsub_eq, ← Real.norm_eq_abs]
    have hγ_diff_int : Integrable
        (fun t ↦ duhamelTrajectory A B x w' t - duhamelTrajectory A B x w t) μ := by
      have hc₁ := (absolutelyContinuousOnInterval_duhamelTrajectory A B x
        (Lp.memLp w')).continuousOn
      have hc₂ := (absolutelyContinuousOnInterval_duhamelTrajectory A B x
        (Lp.memLp w)).continuousOn
      rw [uIcc_of_le zero_le_one] at hc₁ hc₂
      exact (hc₁.sub hc₂).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hw_diff_int : Integrable (fun t ↦ (w' : ℝ → _) t - (w : ℝ → _) t) μ :=
      ((Lp.memLp w').integrable one_le_two).sub ((Lp.memLp w).integrable one_le_two)
    have hℓ_int := ℓ.integrable_comp (hγ_diff_int.prodMk hw_diff_int)
    have hw_norm_int : Integrable (fun t ↦ ‖(w' : ℝ → _) t - (w : ℝ → _) t‖) μ :=
      hw_diff_int.norm
    have hpt : ∀ᵐ t ∂μ,
        ‖ℓ (duhamelTrajectory A B x w' t - duhamelTrajectory A B x w t,
          (w' : ℝ → _) t - (w : ℝ → _) t)‖ ≤
          ‖ℓ‖ * (K₁ * ‖w' - w‖ + ‖(w' : ℝ → _) t - (w : ℝ → _) t‖) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      set dγ := duhamelTrajectory A B x w' t - duhamelTrajectory A B x w t
      set dw := (w' : ℝ → _) t - (w : ℝ → _) t
      have hsplit : (dγ, dw) = (dγ, (0 : EuclideanSpace ℝ (Fin m))) +
          ((0 : EuclideanSpace ℝ (Fin d)), dw) := by simp
      have h1 : ‖ℓ (dγ, 0)‖ ≤ ‖ℓ‖ * ‖dγ‖ := by
        simpa [Prod.norm_def] using ℓ.le_opNorm (dγ, (0 : EuclideanSpace ℝ (Fin m)))
      have h2 : ‖ℓ (0, dw)‖ ≤ ‖ℓ‖ * ‖dw‖ := by
        simpa [Prod.norm_def] using ℓ.le_opNorm ((0 : EuclideanSpace ℝ (Fin d)), dw)
      have hdγ : ‖dγ‖ ≤ K₁ * ‖w' - w‖ := hduh_lip w' w t (Ioc_subset_Icc_self ht)
      rw [hsplit, map_add]
      exact (norm_add_le _ _).trans (by nlinarith [norm_nonneg ℓ])
    have hint_maj : Integrable
        (fun t ↦ ‖ℓ‖ * (K₁ * ‖w' - w‖ + ‖(w' : ℝ → _) t - (w : ℝ → _) t‖)) μ :=
      ((integrable_const (K₁ * ‖w' - w‖)).add hw_norm_int).const_mul ‖ℓ‖
    have hstep1 : ‖∫ t, ℓ (duhamelTrajectory A B x w' t - duhamelTrajectory A B x w t,
        (w' : ℝ → _) t - (w : ℝ → _) t) ∂μ‖ ≤ ‖ℓ‖ * (K₁ + 1) * ‖w' - w‖ := by
      have hl1 : ∫ t, ‖(w' : ℝ → _) t - (w : ℝ → _) t‖ ∂μ ≤ ‖w' - w‖ := by
        have heq : ∫ t, ‖(w' : ℝ → _) t - (w : ℝ → _) t‖ ∂μ =
            ∫ t, ‖(w' - w : H) t‖ ∂μ := by
          refine integral_congr_ae ((Lp.coeFn_sub w' w).symm.mono fun t ht ↦ ?_)
          rw [Pi.sub_apply] at ht
          dsimp only
          rw [ht]
        exact heq.trans_le (integral_norm_le_L2_norm (w' - w))
      have hμ1 : ∫ _ : ℝ, K₁ * ‖w' - w‖ ∂μ = K₁ * ‖w' - w‖ := by
        simp [μ, Real.volume_real_Ioc_of_le zero_le_one]
      calc
        ‖∫ t, ℓ (duhamelTrajectory A B x w' t - duhamelTrajectory A B x w t,
            (w' : ℝ → _) t - (w : ℝ → _) t) ∂μ‖ ≤
            ∫ t, ‖ℓ (duhamelTrajectory A B x w' t - duhamelTrajectory A B x w t,
              (w' : ℝ → _) t - (w : ℝ → _) t)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ t, ‖ℓ‖ * (K₁ * ‖w' - w‖ + ‖(w' : ℝ → _) t - (w : ℝ → _) t‖) ∂μ :=
            integral_mono_ae hℓ_int.norm hint_maj hpt
        _ = ‖ℓ‖ * ((K₁ * ‖w' - w‖) + ∫ t, ‖(w' : ℝ → _) t - (w : ℝ → _) t‖ ∂μ) := by
            rw [integral_const_mul, integral_add (integrable_const _) hw_norm_int, hμ1]
        _ ≤ ‖ℓ‖ * (K₁ + 1) * ‖w' - w‖ := by nlinarith [norm_nonneg ℓ]
    have hlt : ‖ℓ‖ * (K₁ + 1) * ‖w' - w‖ < C_lip * (ε / C_lip) := by
      calc
        ‖ℓ‖ * (K₁ + 1) * ‖w' - w‖ ≤ C_lip * ‖w' - w‖ := by
          dsimp [C_lip]; nlinarith [norm_nonneg (w' - w)]
        _ < C_lip * (ε / C_lip) := mul_lt_mul_of_pos_left hw' (by dsimp [C_lip]; positivity)
    have hC_ne : C_lip ≠ 0 := by dsimp [C_lip]; positivity
    exact hstep1.trans_lt (by field_simp [hC_ne] at hlt ⊢; exact hlt)
  -- Norm lower semicontinuity of Φ : H → EReal via Lp convergence in measure + Fatou's lemma
  have hΦ_lsc : LowerSemicontinuous Φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    rw [← isSeqClosed_iff_isClosed]
    intro seq w hseq hlim
    induction a with
    | top => exact mem_preimage.mpr (mem_Iic.mpr le_top)
    | bot =>
      exfalso
      exact hΦ_ne_bot (seq 0) (le_bot_iff.mp (hseq 0))
    | coe r =>
      have hinm : TendstoInMeasure μ (fun n ↦ (seq n : ℝ → _)) atTop w :=
        tendstoInMeasure_of_tendsto_Lp hlim
      obtain ⟨σ, hσ, hae_lim⟩ := hinm.exists_seq_tendsto_ae
      have hJ_le : ∀ k, JPos (seq (σ k)) ≤ ENNReal.ofReal (r - IAff (seq (σ k))) := by
        intro k
        have hk : Φ (seq (σ k)) ≤ (r : EReal) := hseq (σ k)
        have hntop : JPos (seq (σ k)) ≠ ⊤ := by
          intro htop
          dsimp [Φ] at hk
          simp [htop] at hk
        have hcoe : (JPos (seq (σ k))).toEReal = ((JPos (seq (σ k))).toReal : EReal) := by
          rw [← ENNReal.coe_toNNReal hntop]
          rfl
        dsimp [Φ] at hk
        rw [hcoe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hk
        rw [← ENNReal.ofReal_toReal hntop]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hr_sub_nonneg : ∀ k, 0 ≤ r - IAff (seq (σ k)) := by
        intro k
        have hk : Φ (seq (σ k)) ≤ (r : EReal) := hseq (σ k)
        have hntop : JPos (seq (σ k)) ≠ ⊤ := by
          intro htop; dsimp [Φ] at hk; simp [htop] at hk
        have hcoe : (JPos (seq (σ k))).toEReal = ((JPos (seq (σ k))).toReal : EReal) := by
          rw [← ENNReal.coe_toNNReal hntop]; rfl
        dsimp [Φ] at hk
        rw [hcoe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hk
        linarith [ENNReal.toReal_nonneg (a := JPos (seq (σ k)))]
      have hIAff_sub : Tendsto (fun k ↦ r - IAff (seq (σ k))) atTop (𝓝 (r - IAff w)) :=
        tendsto_const_nhds.sub ((hIAff_cont.tendsto w).comp (hlim.comp hσ.tendsto_atTop))
      have hrw_nonneg : 0 ≤ r - IAff w := ge_of_tendsto' hIAff_sub hr_sub_nonneg
      have hpt_lim : ∀ᵐ t ∂μ, Tendsto
          (fun k ↦ ENNReal.ofReal (LPos (duhamelTrajectory A B x (seq (σ k)) t, seq (σ k) t)))
          atTop
          (𝓝 (ENNReal.ofReal (LPos (duhamelTrajectory A B x w t, w t)))) := by
        filter_upwards [hae_lim, ae_restrict_mem measurableSet_Ioc] with t ht_w ht_mem
        have ht_γ : Tendsto
            (fun k ↦ duhamelTrajectory A B x (seq (σ k)) t) atTop
            (𝓝 (duhamelTrajectory A B x w t)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          have hnorm0 : Tendsto (fun k ↦ K₁ * ‖seq (σ k) - w‖) atTop (𝓝 0) := by
            simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp
              (hlim.comp hσ.tendsto_atTop)).const_mul K₁)
          exact squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun k ↦ hduh_lip (seq (σ k)) w t (Ioc_subset_Icc_self ht_mem)) hnorm0
        exact (ENNReal.continuous_ofReal.comp hLPos_cont).continuousAt.tendsto.comp
          (ht_γ.prodMk_nhds ht_w)
      have hfatou : JPos w ≤ liminf (fun k ↦ JPos (seq (σ k))) atTop := by
        calc
          JPos w = ∫⁻ t, liminf
              (fun k ↦ ENNReal.ofReal
                (LPos (duhamelTrajectory A B x (seq (σ k)) t, seq (σ k) t))) atTop ∂μ :=
            lintegral_congr_ae (hpt_lim.mono fun _ ht ↦ ht.liminf_eq.symm)
          _ ≤ liminf (fun k ↦ JPos (seq (σ k))) atTop :=
            lintegral_liminf_le' fun k ↦ hLPos_meas_H (seq (σ k))
      have hrhs_lim : Tendsto (fun k ↦ ENNReal.ofReal (r - IAff (seq (σ k)))) atTop
          (𝓝 (ENNReal.ofReal (r - IAff w))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp hIAff_sub
      have hJw_le : JPos w ≤ ENNReal.ofReal (r - IAff w) :=
        hfatou.trans ((liminf_le_liminf (.of_forall hJ_le)).trans_eq hrhs_lim.liminf_eq)
      have hJw_ntop : JPos w ≠ ⊤ := (hJw_le.trans_lt ENNReal.ofReal_lt_top).ne
      have hcoe : (JPos w).toEReal = ((JPos w).toReal : EReal) := by
        rw [← ENNReal.coe_toNNReal hJw_ntop]
        rfl
      have htoReal_le : (JPos w).toReal ≤ r - IAff w := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJw_le
        rwa [ENNReal.toReal_ofReal hrw_nonneg] at h
      change Φ w ≤ (r : EReal)
      dsimp [Φ]
      rw [hcoe, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  -- Convex real epigraph of Φ : H → EReal
  have hΦ_conv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ (p.2 : EReal)} := by
    rintro ⟨w₁, r₁⟩ hr₁ ⟨w₂, r₂⟩ hr₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hr₁ hr₂ ⊢
    have hint₁ : Integrable (fun t ↦ L (duhamelTrajectory A B x w₁ t, w₁ t)) μ :=
      (hΦ_iff_int w₁).mp (hr₁.trans_lt (EReal.coe_lt_top r₁)).ne
    have hint₂ : Integrable (fun t ↦ L (duhamelTrajectory A B x w₂ t, w₂ t)) μ :=
      (hΦ_iff_int w₂).mp (hr₂.trans_lt (EReal.coe_lt_top r₂)).ne
    have hcost₁ : trajectoryCost L (duhamelTrajectory A B x w₁) w₁ ≤ r₁ := by
      rw [hΦ_eq_cost w₁ hint₁, EReal.coe_le_coe_iff] at hr₁
      exact hr₁
    have hcost₂ : trajectoryCost L (duhamelTrajectory A B x w₂) w₂ ≤ r₂ := by
      rw [hΦ_eq_cost w₂ hint₂, EReal.coe_le_coe_iff] at hr₂
      exact hr₂
    set w := a • w₁ + b • w₂
    have hae_w : (w : ℝ → _) =ᵐ[μ] a • (w₁ : ℝ → _) + b • (w₂ : ℝ → _) := by
      filter_upwards [Lp.coeFn_add (a • w₁) (b • w₂), Lp.coeFn_smul a w₁, Lp.coeFn_smul b w₂]
        with s hadd ha_s hb_s
      change ((a • w₁ + b • w₂ : H) : ℝ → _) s = _
      rw [hadd, Pi.add_apply, ha_s, hb_s]
      rfl
    have hγ_comb : ∀ t ∈ Icc (0 : ℝ) 1,
        duhamelTrajectory A B x w t =
          a • duhamelTrajectory A B x w₁ t + b • duhamelTrajectory A B x w₂ t := by
      intro t ht
      rw [duhamelTrajectory_congr_ae A B x hae_w t ht]
      have hlin := duhamelTrajectory_smul_add_smul A B a b x x (Lp.memLp w₁) (Lp.memLp w₂) t ht
      have hxx : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
      rwa [hxx] at hlin
    have hpt_ae : ∀ᵐ t ∂μ,
        L (duhamelTrajectory A B x w t, w t) ≤
          a * L (duhamelTrajectory A B x w₁ t, w₁ t) +
            b * L (duhamelTrajectory A B x w₂ t, w₂ t) := by
      filter_upwards [hae_w, ae_restrict_mem measurableSet_Ioc] with t hwt ht_mem
      rw [hγ_comb t (Ioc_subset_Icc_self ht_mem), hwt]
      have hcvx := hL.convexOn_univ.2
        (mem_univ (duhamelTrajectory A B x w₁ t, w₁ t))
        (mem_univ (duhamelTrajectory A B x w₂ t, w₂ t)) ha hb hab
      simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hcvx
    have hrhs_int : Integrable
        (fun t ↦ a * L (duhamelTrajectory A B x w₁ t, w₁ t) +
          b * L (duhamelTrajectory A B x w₂ t, w₂ t)) μ :=
      (hint₁.const_mul a).add (hint₂.const_mul b)
    have hint_w : Integrable (fun t ↦ L (duhamelTrajectory A B x w t, w t)) μ := by
      refine (hrhs_int.norm.add (hmAff_int w).norm).mono' (hL_meas_H w) ?_
      filter_upwards [hpt_ae] with t hup
      set val := L (duhamelTrajectory A B x w t, w t)
      set lo := mAff (duhamelTrajectory A B x w t, w t)
      set hi := a * L (duhamelTrajectory A B x w₁ t, w₁ t) +
        b * L (duhamelTrajectory A B x w₂ t, w₂ t)
      have hlo : lo ≤ val := haff _ _
      simp only [Real.norm_eq_abs, Pi.add_apply]
      rcases le_total 0 val with hge | hle
      · rw [abs_of_nonneg hge]
        linarith [le_abs_self hi, abs_nonneg lo]
      · rw [abs_of_nonpos hle]
        linarith [neg_abs_le lo, abs_nonneg hi]
    rw [hΦ_eq_cost w hint_w, EReal.coe_le_coe_iff, trajectoryCost_def]
    have hmono := integral_mono_ae hint_w hrhs_int hpt_ae
    rw [integral_add (hint₁.const_mul a) (hint₂.const_mul b),
      integral_const_mul, integral_const_mul, ← trajectoryCost_def, ← trajectoryCost_def] at hmono
    exact hmono.trans (add_le_add (mul_le_mul_of_nonneg_left hcost₁ ha)
      (mul_le_mul_of_nonneg_left hcost₂ hb))
  -- Global norm coercivity of Φ : H → EReal
  obtain ⟨α_c, β_c, hα_c, hcoerc_traj⟩ := exists_trajectoryCost_coercive_bound (B := B) hL x
  have hΦ_coerc : TauCeti.IsNormCoercive Φ := by
    refine TauCeti.isNormCoercive_of_rpow_norm_le (α := α_c) (β := β_c) (p := 2)
      hα_c (by norm_num) fun w ↦ ?_
    rcases eq_or_ne (Φ w) ⊤ with htop | hntop
    · rw [htop]; exact le_top
    · have hint := (hΦ_iff_int w).mp hntop
      have hadm_w := isAdmissiblePair_duhamelTrajectory A B x (duhamelTrajectory A B x w 1)
        (Lp.memLp w) rfl
      rw [hΦ_eq_cost w hint, EReal.coe_le_coe_iff, Real.rpow_two, norm_sq_L2_eq_integral w]
      exact hcoerc_traj hadm_w hint
  -- Apply Tonelli's direct method on the Hilbert space H
  obtain ⟨w_star, hw_star_mem, hmin_star, -⟩ := TauCeti.exists_isMinOn_of_convex_epigraph
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    hC_ne hC_closed hC_conv hΦ_conv hΦ_lsc (Or.inr (hΦ_coerc.isNormCoerciveOn C_xy))
  -- Verify finiteness of Φ w₀ (hence Φ w_star < ⊤) using continuousGramianControl
  have hw₀_int : Integrable (fun t ↦ L (duhamelTrajectory A B x w₀ t, w₀ t)) μ := by
    have hγ₀_cont : ContinuousOn (duhamelTrajectory A B x u₀) (Icc 0 1) := by
      simpa [uIcc_of_le (zero_le_one' ℝ)] using hadm₀.1.continuousOn
    have hu₀_cont : ContinuousOn u₀ (Icc 0 1) :=
      (continuous_continuousGramianControl A B x y).continuousOn
    have hint_u₀ : Integrable (fun t ↦ L (duhamelTrajectory A B x u₀ t, u₀ t)) μ :=
      (hL.continuous.comp_continuousOn (hγ₀_cont.prodMk hu₀_cont)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    refine hint_u₀.congr ?_
    filter_upwards [hu₀_lp.coeFn_toLp, ae_restrict_mem measurableSet_Ioc] with t htw ht_mem
    have hγ_eq := duhamelTrajectory_congr_ae A B x hu₀_lp.coeFn_toLp t (Ioc_subset_Icc_self ht_mem)
    rw [hγ_eq, htw]
  have hw_star_ntop : Φ w_star ≠ ⊤ := by
    have hle : Φ w_star ≤ Φ w₀ := isMinOn_iff.mp hmin_star w₀ hw₀_mem
    exact (hle.trans_lt ((hΦ_iff_int w₀).mpr hw₀_int).lt_top).ne
  have hw_star_int : Integrable (fun t ↦ L (duhamelTrajectory A B x w_star t, w_star t)) μ :=
    (hΦ_iff_int w_star).mp hw_star_ntop
  set u_star : ℝ → EuclideanSpace ℝ (Fin m) := (w_star : ℝ → EuclideanSpace ℝ (Fin m))
  set γ_star : ℝ → EuclideanSpace ℝ (Fin d) := duhamelTrajectory A B x u_star
  have hadm_star : IsAdmissiblePair A B x y γ_star u_star :=
    isAdmissiblePair_duhamelTrajectory A B x y (Lp.memLp w_star) hw_star_mem
  have hopt_star : IsOptimalControlPair A B L x y γ_star u_star := by
    rw [isOptimalControlPair_iff]
    refine ⟨hadm_star, hw_star_int, fun γ' u' hadm' hint' ↦ ?_⟩
    obtain ⟨hu'_lp, hγ'_eq, hy'_end⟩ := isAdmissiblePair_iff_duhamel.mp hadm'
    let w' : H := hu'_lp.toLp u'
    have hw'_mem : w' ∈ C_xy := by
      change duhamelTrajectory A B x w' 1 = y
      rw [duhamelTrajectory_congr_ae A B x hu'_lp.coeFn_toLp 1 (right_mem_Icc.mpr zero_le_one)]
      exact hy'_end
    have hae_cost : (fun t ↦ L (γ' t, u' t)) =ᵐ[μ]
        fun t ↦ L (duhamelTrajectory A B x w' t, w' t) := by
      filter_upwards [hu'_lp.coeFn_toLp, ae_restrict_mem measurableSet_Ioc] with t htw ht_mem
      have ht_Icc := Ioc_subset_Icc_self ht_mem
      rw [hγ'_eq t ht_Icc, ← duhamelTrajectory_congr_ae A B x hu'_lp.coeFn_toLp t ht_Icc, htw]
    have hw'_int : Integrable (fun t ↦ L (duhamelTrajectory A B x w' t, w' t)) μ :=
      hint'.congr hae_cost
    have hcost_eq : trajectoryCost L (duhamelTrajectory A B x w') w' = trajectoryCost L γ' u' := by
      rw [trajectoryCost_def, trajectoryCost_def]
      exact integral_congr_ae hae_cost.symm
    have hmin_le : Φ w_star ≤ Φ w' := isMinOn_iff.mp hmin_star w' hw'_mem
    rw [hΦ_eq_cost w_star hw_star_int, hΦ_eq_cost w' hw'_int, EReal.coe_le_coe_iff, hcost_eq]
      at hmin_le
    exact hmin_le
  exact ⟨γ_star, u_star, hopt_star, optimalControlCost_eq_of_isOptimalControlPair hopt_star⟩

/-- Uniqueness of optimal control pairs: under `SatisfiesRunningCostAssumption`, any two optimal
control pairs $(\gamma_1, u_1)$ and $(\gamma_2, u_2)$ between $x$ and $y$ have almost-everywhere
equal controls on $(0, 1]$ and identical trajectories everywhere on $[0, 1]$. -/
theorem ae_eq_of_isOptimalControlPair {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hL : SatisfiesRunningCostAssumption A L)
    (hopt₁ : IsOptimalControlPair A B L x y γ₁ u₁)
    (hopt₂ : IsOptimalControlPair A B L x y γ₂ u₂) :
    u₁ =ᵐ[volume.restrict (Ioc 0 1)] u₂ ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t = γ₂ t := by
  obtain ⟨hadm₁, hint₁, hmin₁⟩ := isOptimalControlPair_iff.mp hopt₁
  obtain ⟨hadm₂, hint₂, hmin₂⟩ := isOptimalControlPair_iff.mp hopt₂
  obtain ⟨lam, hlam, hconv_cost⟩ := trajectoryCost_convex_combination_le (B := B) hL
  obtain ⟨hmid_int, hmid_ineq⟩ := hconv_cost hadm₁ hint₁ hadm₂ hint₂
    (α := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hadm_mid : IsAdmissiblePair A B x y
      (fun t ↦ (1 / 2 : ℝ) • γ₁ t + (1 - 1 / 2 : ℝ) • γ₂ t)
      ((1 / 2 : ℝ) • u₁ + (1 - 1 / 2 : ℝ) • u₂) := by
    have h := hadm₁.smul_add_smul hadm₂ (1 / 2) (1 - 1 / 2)
    have hxx : (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • x = x := by
      rw [← add_smul]; norm_num
    have hyy : (1 / 2 : ℝ) • y + (1 - 1 / 2 : ℝ) • y = y := by
      rw [← add_smul]; norm_num
    rwa [hxx, hyy] at h
  have hle₁ := hmin₁ _ _ hadm_mid hmid_int
  have hle₂ := hmin₂ γ₁ u₁ hadm₁ hint₁
  have hint_nonpos : ∫ t in Ioc (0 : ℝ) 1, ‖u₁ t - u₂ t‖ ^ 2 ≤ 0 := by
    have hmul : (1 / 2 : ℝ) * (1 - 1 / 2) * lam / 2 *
        ∫ t in Ioc (0 : ℝ) 1, ‖u₁ t - u₂ t‖ ^ 2 ≤ 0 := by linarith
    have hpos : 0 < (1 / 2 : ℝ) * (1 - 1 / 2) * lam / 2 := by positivity
    nlinarith
  have hu₁_lp : MemLp u₁ 2 (volume.restrict (Ioc 0 1)) := (isAdmissiblePair_iff.mp hadm₁).2.1
  have hu₂_lp : MemLp u₂ 2 (volume.restrict (Ioc 0 1)) := (isAdmissiblePair_iff.mp hadm₂).2.1
  have hdiff_int : IntegrableOn (fun t ↦ ‖u₁ t - u₂ t‖ ^ 2) (Ioc 0 1) volume :=
    (memLp_two_iff_integrable_sq_norm (hu₁_lp.sub hu₂_lp).aestronglyMeasurable).mp
      (hu₁_lp.sub hu₂_lp)
  have hint_zero : ∫ t in Ioc (0 : ℝ) 1, ‖u₁ t - u₂ t‖ ^ 2 = 0 :=
    le_antisymm hint_nonpos (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae_sq_zero : (fun t ↦ ‖u₁ t - u₂ t‖ ^ 2) =ᵐ[volume.restrict (Ioc 0 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hdiff_int).mp hint_zero
  have hu_ae : u₁ =ᵐ[volume.restrict (Ioc 0 1)] u₂ := by
    filter_upwards [hae_sq_zero] with t ht
    have hnorm0 : ‖u₁ t - u₂ t‖ = 0 := sq_eq_zero_iff.mp ht
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  refine ⟨hu_ae, fun t ht ↦ ?_⟩
  rw [eq_duhamelTrajectory_of_isAdmissiblePair hadm₁ t ht,
    eq_duhamelTrajectory_of_isAdmissiblePair hadm₂ t ht,
    duhamelTrajectory_congr_ae A B x hu_ae t ht]

/-! ### Equilibrium negated-control reversal and endpoint discrepancy counterexample -/

/-- Equilibrium negated-control reversal: if $x, y \in E = \ker A$ and $(\gamma, u)$ is an
admissible pair steering $x$ to $y$, then the reflected trajectory
$\tilde{\gamma}(t) = -\gamma(t) + x + y$ and negated control $-u$ form an admissible pair steering
$y$ to $x$ in the opposite direction. -/
theorem isAdmissiblePair_reflect_neg_control {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ equilibriumSubspace A) (hy : y ∈ equilibriumSubspace A)
    (hadm : IsAdmissiblePair A B x y γ u) :
    IsAdmissiblePair A B y x (fun t ↦ -γ t + x + y) (-u) := by
  obtain ⟨hu, hγ_duh, hy_end⟩ := isAdmissiblePair_iff_duhamel.mp hadm
  have hduh_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      -duhamelTrajectory A B x u t + x + y = duhamelTrajectory A B y (-u) t := by
    intro t ht
    apply WithLp.ofLp_injective 2
    change -(duhamelTrajectory A B x u t).ofLp + x.ofLp + y.ofLp =
      (duhamelTrajectory A B y (-u) t).ofLp
    rw [ofLp_duhamelTrajectory, ofLp_duhamelTrajectory,
      exp_smul_mulVec_of_mem_equilibriumSubspace hx t,
      exp_smul_mulVec_of_mem_equilibriumSubspace hy t]
    have hint_neg : (∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ ((-u) s).ofLp)) =
        -∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ (u s).ofLp) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      change NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ (-(u s).ofLp)) = _
      rw [Matrix.mulVec_neg, Matrix.mulVec_neg]
    rw [hint_neg]
    abel
  rw [isAdmissiblePair_iff_duhamel]
  refine ⟨hu.neg, fun t ht ↦ ?_, ?_⟩
  · rw [hγ_duh t ht, hduh_eq t ht]
  · rw [← hduh_eq 1 (right_mem_Icc.mpr zero_le_one), hy_end]
    abel

/-- Explicit almost-everywhere differential equation $\dot{\tilde{\gamma}}(t) = A\tilde{\gamma}(t)
- B u(t)$ and reversed boundary values $\tilde{\gamma}(0) = y$, $\tilde{\gamma}(1) = x$ for
$\tilde{\gamma}(t) = -\gamma(t) + x + y$ when $x, y \in E$. -/
theorem ae_hasDerivAt_and_endpoints_reflect_neg_control {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ equilibriumSubspace A) (hy : y ∈ equilibriumSubspace A)
    (hadm : IsAdmissiblePair A B x y γ u) :
    (∀ᵐ t, t ∈ Ioo 0 1 →
      HasDerivAt (fun s ↦ -γ s + x + y) (matApply A (-γ t + x + y) - matApply B (u t)) t) ∧
      (-γ 0 + x + y = y) ∧ (-γ 1 + x + y = x) := by
  have hadm_rev := isAdmissiblePair_reflect_neg_control hx hy hadm
  obtain ⟨_, _, hderiv_rev, hend0, hend1⟩ := isAdmissiblePair_iff.mp hadm_rev
  refine ⟨?_, hend0, hend1⟩
  filter_upwards [hderiv_rev] with t ht ht_mem
  simpa [sub_eq_add_neg] using ht ht_mem

/-- Counterexample on the controllable two-dimensional double integrator to the unreversed
boundary conditions $\tilde{\gamma}(0) = x, \tilde{\gamma}(1) = y$: for distinct equilibrium
configurations $x = 0$ and $y = (1, 0, 0, 0)^\top$ in $E_{\mathrm{di}}$ and an admissible pair
$(\gamma, u)$ steering $x$ to $y$, the reflected trajectory $\tilde{\gamma}(t) = -\gamma(t) + x + y$
satisfies $\dot{\tilde{\gamma}} = A_{\mathrm{di}} \tilde{\gamma} - B_{\mathrm{di}} u$ almost
everywhere with $\tilde{\gamma}(0) = y$ and $\tilde{\gamma}(1) = x$, so
$\neg (\tilde{\gamma}(0) = x \wedge \tilde{\gamma}(1) = y)$. -/
theorem counterexample_reflect_endpoints_eq_rev :
    Matrix.IsControllable doubleIntegrator2DA doubleIntegrator2DB ∧
      ∃ (x y : EuclideanSpace ℝ (Fin 4))
        (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (u : ℝ → EuclideanSpace ℝ (Fin 2)),
        x ∈ equilibriumSubspace doubleIntegrator2DA ∧
          y ∈ equilibriumSubspace doubleIntegrator2DA ∧
          x ≠ y ∧
          IsAdmissiblePair doubleIntegrator2DA doubleIntegrator2DB x y γ u ∧
          IsAdmissiblePair doubleIntegrator2DA doubleIntegrator2DB y x
            (fun t ↦ -γ t + x + y) (-u) ∧
          (-γ 0 + x + y = y) ∧
          (-γ 1 + x + y = x) ∧
          ¬ (-γ 0 + x + y = x ∧ -γ 1 + x + y = y) := by
  refine ⟨isControllable_doubleIntegrator2D, ?_⟩
  let x : EuclideanSpace ℝ (Fin 4) := 0
  let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
  have hx : x ∈ equilibriumSubspace doubleIntegrator2DA := Submodule.zero_mem _
  have hy : y ∈ equilibriumSubspace doubleIntegrator2DA := by
    rw [mem_equilibriumSubspace_doubleIntegrator2DA_iff]
    exact ⟨rfl, rfl⟩
  have hxy : x ≠ y := by
    intro h
    have h0 : x.ofLp 0 = y.ofLp 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [x, y] at h0
  let u := continuousGramianControl doubleIntegrator2DA doubleIntegrator2DB x y
  let γ := duhamelTrajectory doubleIntegrator2DA doubleIntegrator2DB x u
  have hadm : IsAdmissiblePair doubleIntegrator2DA doubleIntegrator2DB x y γ u :=
    isAdmissiblePair_continuousGramianControl_of_isControllable
      isControllable_doubleIntegrator2D x y
  have hadm_rev : IsAdmissiblePair doubleIntegrator2DA doubleIntegrator2DB y x
      (fun t ↦ -γ t + x + y) (-u) :=
    isAdmissiblePair_reflect_neg_control hx hy hadm
  obtain ⟨_, hend0, hend1⟩ := ae_hasDerivAt_and_endpoints_reflect_neg_control hx hy hadm
  refine ⟨x, y, γ, u, hx, hy, hxy, hadm, hadm_rev, hend0, hend1, ?_⟩
  rintro ⟨h0_eq_x, _⟩
  exact hxy (h0_eq_x.symm.trans hend0)

end Papers.arxiv_2312_10197

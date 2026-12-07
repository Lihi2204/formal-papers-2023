module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Sau, "Concentration and local
   smoothness of the averaging process", arXiv:2311.14176, https://arxiv.org/abs/2311.14176,
   DOI: https://doi.org/10.1214/24-ejp1154. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.DiscreteTorus.SpectralKernel
public import Papers.arxiv_2311_14176.KolmogorovDuality

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# $L^p$ Mixing Bounds, Aldous–Lanoue $L^2$ Dissipation, and Poincaré Decay

Formalizes the Section 1 $L^p(\pi)$ mixing distances, worst-case Dirac reduction via torus
translation invariance, general random-walk comparison bounds (`eq:general-lb`, `eq:general-ub`),
variance decomposition (`eq:identity-l2`), Aldous–Lanoue $L^2$ Dirichlet dissipation
(`eq:infinitesimal-AL`), convexity lower bound (`eq:dir-form-trivial-lb`), discrete torus
Poincaré inequality via Plancherel/DFT, and exponential $L^2$ ergodicity (`eq:conv-qualitative`)
for the averaging process $\mathrm{Avg}(\mathbb{T}^d_N)$.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.14176».avgLpMoment`, `Papers.«arxiv-2311.14176».avgLpDist`,
  `Papers.«arxiv-2311.14176».rwLpDist`, `Papers.«arxiv-2311.14176».avgFluctuationL2Sq`,
  `Papers.«arxiv-2311.14176».avgMixingTime`: $L^p(\pi)$ distances, variance functional, and
  mixing time (`eq:wasserstein`).
* `Papers.«arxiv-2311.14176».avgLpDist_pi_single_eq_zero`,
  `Papers.«arxiv-2311.14176».avgLpDist_le_pi_single_zero`,
  `Papers.«arxiv-2311.14176».csup_avgLpDist_eq_pi_single_zero`: worst-case reduction to
  $\delta_0$ (`eq:worst-case`).
* `Papers.«arxiv-2311.14176».rwLpDist_le_avgLpDist`,
  `Papers.«arxiv-2311.14176».avgLpDist_le_rwLpDist_add_sqrt_avgFluctuationL2Sq`,
  `Papers.«arxiv-2311.14176».avgLpMoment_two_eq_add_avgFluctuationL2Sq`: comparison bounds and
  $L^2$ variance identity (`eq:general-lb`, `eq:general-ub`, `eq:identity-l2`).
* `Papers.«arxiv-2311.14176».avgGenerator_l2Sq`,
  `Papers.«arxiv-2311.14176».hasDerivWithinAt_avgLpMoment_two`,
  `Papers.«arxiv-2311.14176».torusDirichletForm_heatKernel_le_integral_etaProcess`:
  Aldous–Lanoue $L^2$ dissipation (`eq:infinitesimal-AL`) and convexity lower bound
  (`eq:dir-form-trivial-lb`).
* `Papers.«arxiv-2311.14176».torusSpectralGap_mul_l2Sq_le_torusDirichletForm`,
  `Papers.«arxiv-2311.14176».avgLpMoment_two_le_exp_neg_torusSpectralGap`,
  `Papers.«arxiv-2311.14176».avgLpMoment_two_eq_integral_Ioi_dirichlet`,
  `Papers.«arxiv-2311.14176».ae_tendsto_etaProcess_atTop`: discrete torus Poincaré inequality,
  exponential $L^2$ decay, improper dissipation integral, and almost-sure convergence
  (`eq:conv-qualitative`).

## Source correspondence

* `main.tex` (`arXiv:2311.14176v2`), Sections 1.2–1.4
  (`eq:conv-qualitative`, `eq:wasserstein`, `eq:worst-case`, `eq:general-lb`, `eq:general-ub`,
  `eq:identity-l2`, `eq:infinitesimal-AL`, `eq:dir-form-trivial-lb`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14176

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped BigOperators ComplexConjugate Matrix

/-! ### 1. $L^p$ Distances, Fluctuation Variance, and Mixing Time -/

/-- Mean $L^p(\pi)$ relative moment $\mathbb{E}[\|\eta_t^\xi / \pi - 1\|_p^p]$ (`eq:wasserstein`,
`main.tex` line 189). -/
def avgLpMoment (d N : ℕ) [NeZero N] (p : ℝ) (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ) : ℝ :=
  ∑ x : Fin d → ZMod N, torusUniform d N x *
    ∫ ω, |etaProcess d N ξ t ω x / torusUniform d N x - 1| ^ p ∂avgEnvLaw d N

/-- Definitional expansion of `avgLpMoment`. -/
theorem avgLpMoment_def (d N : ℕ) [NeZero N] (p : ℝ) (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ) :
    avgLpMoment d N p ξ t = ∑ x : Fin d → ZMod N, torusUniform d N x *
      ∫ ω, |etaProcess d N ξ t ω x / torusUniform d N x - 1| ^ p ∂avgEnvLaw d N := by rfl

/-- Nonnegativity `0 ≤ avgLpMoment d N p ξ t`. -/
theorem avgLpMoment_nonneg (d N : ℕ) [NeZero N] (p : ℝ) (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ) :
    0 ≤ avgLpMoment d N p ξ t :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (torusUniform_pos x).le
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)

/-- Mean $L^p(\pi)$ distance to equilibrium $\mathbb{E}[\|\eta_t^\xi / \pi - 1\|_p^p]^{1/p}$
(`eq:wasserstein`, `main.tex` line 189). -/
def avgLpDist (d N : ℕ) [NeZero N] (p : ℝ) (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ) : ℝ :=
  (avgLpMoment d N p ξ t) ^ (1 / p)

/-- Definitional expansion of `avgLpDist`. -/
theorem avgLpDist_def (d N : ℕ) [NeZero N] (p : ℝ) (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ) :
    avgLpDist d N p ξ t = (avgLpMoment d N p ξ t) ^ (1 / p) := by rfl

/-- Nonnegativity `0 ≤ avgLpDist d N p ξ t`. -/
theorem avgLpDist_nonneg (d N : ℕ) [NeZero N] (p : ℝ) (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ) :
    0 ≤ avgLpDist d N p ξ t := Real.rpow_nonneg (avgLpMoment_nonneg d N p ξ t) (1 / p)

/-- Deterministic $L^p(\pi)$ distance to equilibrium $\|\pi_t^\xi / \pi - 1\|_p$ for the lazy
simple random walk. -/
def rwLpDist (d N : ℕ) [NeZero N] (p : ℝ) (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ) : ℝ :=
  (∑ x : Fin d → ZMod N, torusUniform d N x *
    |(ξ ᵥ* heatKernelMatrix (torusSrwRate d N) t) x / torusUniform d N x - 1| ^ p) ^ (1 / p)

/-- Definitional expansion of `rwLpDist`. -/
theorem rwLpDist_def (d N : ℕ) [NeZero N] (p : ℝ) (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ) :
    rwLpDist d N p ξ t = (∑ x : Fin d → ZMod N, torusUniform d N x *
      |(ξ ᵥ* heatKernelMatrix (torusSrwRate d N) t) x / torusUniform d N x - 1| ^ p) ^ (1 / p) :=
  by rfl

/-- Nonnegativity `0 ≤ rwLpDist d N p ξ t`. -/
theorem rwLpDist_nonneg (d N : ℕ) [NeZero N] (p : ℝ) (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ) :
    0 ≤ rwLpDist d N p ξ t :=
  Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦
    mul_nonneg (torusUniform_pos x).le (Real.rpow_nonneg (abs_nonneg _) p)) (1 / p)

/-- Mean $L^2(\pi)$ fluctuation $\mathbb{E}[\|\eta_t^\xi / \pi - \pi_t^\xi / \pi\|_2^2]$
around the annealed mean. -/
def avgFluctuationL2Sq (d N : ℕ) [NeZero N] (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ) : ℝ :=
  ∑ x : Fin d → ZMod N, torusUniform d N x * ∫ ω, (etaProcess d N ξ t ω x / torusUniform d N x -
    (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) t) x / torusUniform d N x) ^ 2 ∂avgEnvLaw d N

/-- Definitional expansion of `avgFluctuationL2Sq`. -/
theorem avgFluctuationL2Sq_def (d N : ℕ) [NeZero N] (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ) :
    avgFluctuationL2Sq d N ξ t = ∑ x : Fin d → ZMod N, torusUniform d N x *
      ∫ ω, (etaProcess d N ξ t ω x / torusUniform d N x -
        (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) t) x / torusUniform d N x) ^ 2
        ∂avgEnvLaw d N := by rfl

/-- Nonnegativity `0 ≤ avgFluctuationL2Sq d N ξ t`. -/
theorem avgFluctuationL2Sq_nonneg (d N : ℕ) [NeZero N] (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ) :
    0 ≤ avgFluctuationL2Sq d N ξ t :=
  Finset.sum_nonneg fun x _ ↦
    mul_nonneg (torusUniform_pos x).le (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Worst-case $L^p(\pi)$ mixing time of $\mathrm{Avg}(\mathbb{T}^d_N)$: the infimum of `t ≥ 0` for
which the worst-case $L^p(\pi)$ distance falls strictly below `1 / 2` (`main.tex` line 191). -/
def avgMixingTime (d N : ℕ) [NeZero N] (p : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∀ ξ : (Fin d → ZMod N) → ℝ, IsProbDist ξ → avgLpDist d N p ξ t < 1 / 2}

/-- Definitional expansion of `avgMixingTime`. -/
theorem avgMixingTime_def (d N : ℕ) [NeZero N] (p : ℝ) :
    avgMixingTime d N p = sInf {t : ℝ | 0 ≤ t ∧
      ∀ ξ : (Fin d → ZMod N) → ℝ, IsProbDist ξ → avgLpDist d N p ξ t < 1 / 2} := by rfl

/-- Nonnegativity `0 ≤ avgMixingTime d N p`. -/
theorem avgMixingTime_nonneg (d N : ℕ) [NeZero N] (p : ℝ) : 0 ≤ avgMixingTime d N p :=
  Real.sInf_nonneg fun _ ht ↦ ht.1

/-! ### 2. Torus Translation Invariance and Worst-Case Initial Condition -/

private lemma vecMul_pi_single_apply {V : Type*} [Fintype V] [DecidableEq V]
    (x y : V) (M : Matrix V V ℝ) :
    ((Pi.single x (1 : ℝ) : V → ℝ) ᵥ* M) y = M x y := by
  change ∑ u : V, (Pi.single x (1 : ℝ) : V → ℝ) u * M u y = M x y
  rw [Finset.sum_eq_single x (fun u _ hu ↦ by simp [hu])
    (fun hx ↦ False.elim (hx (Finset.mem_univ x)))]; simp

private lemma measurable_etaProcess_coord (d N : ℕ) [NeZero N]
    (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ) (x : Fin d → ZMod N) :
    Measurable fun ω ↦ etaProcess d N ξ t ω x := by
  simp_rw [etaProcess_def]
  have hcont : Continuous fun M : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ ↦ (ξ ᵥ* M) x := by
    simp only [Matrix.vecMul, dotProduct]; fun_prop
  exact hcont.measurable.comp (measurable_etaTransition d N 0 t)

private lemma integrable_etaProcess_coord (d N : ℕ) [NeZero N]
    (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ) (x : Fin d → ZMod N) :
    Integrable (fun ω ↦ etaProcess d N ξ t ω x) (avgEnvLaw d N) := by
  simp_rw [etaProcess_def]
  exact integrable_comp_etaTransition d N (F := fun M ↦ (ξ ᵥ* M) x)
    (by simp only [Matrix.vecMul, dotProduct]; fun_prop) 0 t

private lemma integrable_abs_sub_rpow_etaProcess (d N : ℕ) [NeZero N] {p : ℝ} (hp : 0 ≤ p)
    (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ) (c : (Fin d → ZMod N) → ℝ) (x : Fin d → ZMod N) :
    Integrable (fun ω ↦ |etaProcess d N ξ t ω x / torusUniform d N x - c x| ^ p)
      (avgEnvLaw d N) := by
  simp_rw [etaProcess_def]
  refine integrable_comp_etaTransition d N (F := fun M ↦
    |(ξ ᵥ* M) x / torusUniform d N x - c x| ^ p) ?_ 0 t
  have hcont : Continuous fun M : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ ↦
      |(ξ ᵥ* M) x / torusUniform d N x - c x| := by
    simp only [Matrix.vecMul, dotProduct]; fun_prop
  exact hcont.rpow_const fun _ ↦ Or.inr hp

private lemma integral_etaTransition_translate (d N : ℕ) [NeZero N] (x : Fin d → ZMod N) (t : ℝ)
    {F : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ} (hmF : Measurable F) :
    ∫ ω, F (Matrix.of fun u v ↦ etaTransition d N 0 t ω (u + x) (v + x)) ∂avgEnvLaw d N =
      ∫ ω, F (etaTransition d N 0 t ω) ∂avgEnvLaw d N := by
  have hmΦ : Measurable fun ω ↦ Matrix.of fun u v ↦ etaTransition d N 0 t ω (u + x) (v + x) :=
    measurable_pi_iff.mpr fun u ↦ measurable_pi_iff.mpr fun v ↦
      (Matrix.measurable_apply (i := u + x) (j := v + x)).comp (measurable_etaTransition d N 0 t)
  rw [← integral_map hmΦ.aemeasurable hmF.aestronglyMeasurable,
    ← integral_map (measurable_etaTransition d N 0 t).aemeasurable hmF.aestronglyMeasurable,
    map_etaTransition_translate]

/-- Torus vertex translation invariance of `avgLpMoment` on Dirac initial conditions (`main.tex`
lines 222–223). -/
theorem avgLpMoment_pi_single_eq_zero (d N : ℕ) [NeZero N] (x : Fin d → ZMod N) (p t : ℝ) :
    avgLpMoment d N p (Pi.single x 1) t = avgLpMoment d N p (Pi.single 0 1) t := by
  rw [avgLpMoment_def, avgLpMoment_def]
  refine (Fintype.sum_equiv (Equiv.addRight x) _ _ fun y ↦ ?_).symm
  simp only [Equiv.coe_addRight, torusUniform_apply]
  congr 1
  let F : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ :=
    fun M ↦ |M 0 y / ((N : ℝ) ^ d)⁻¹ - 1| ^ p
  have hmF : Measurable F := (continuous_abs.measurable.comp
    (((Matrix.measurable_apply (i := (0 : Fin d → ZMod N)) (j := y)).div_const _).sub_const
      1)).pow_const p
  have h := (integral_etaTransition_translate d N x t hmF).symm
  simpa only [F, Matrix.of_apply, zero_add, etaProcess_pi_single, etaKernel_def] using h

/-- Torus vertex translation invariance of `avgLpDist` on Dirac initial conditions. -/
theorem avgLpDist_pi_single_eq_zero (d N : ℕ) [NeZero N] (x : Fin d → ZMod N) (p t : ℝ) :
    avgLpDist d N p (Pi.single x 1) t = avgLpDist d N p (Pi.single 0 1) t := by
  rw [avgLpDist_def, avgLpDist_def, avgLpMoment_pi_single_eq_zero]

/-- Torus vertex translation invariance of `avgFluctuationL2Sq` on Dirac initial conditions. -/
theorem avgFluctuationL2Sq_pi_single_eq_zero (d N : ℕ) [NeZero N] (x : Fin d → ZMod N) (t : ℝ) :
    avgFluctuationL2Sq d N (Pi.single x 1) t = avgFluctuationL2Sq d N (Pi.single 0 1) t := by
  rw [avgFluctuationL2Sq_def, avgFluctuationL2Sq_def]
  refine (Fintype.sum_equiv (Equiv.addRight x) _ _ fun y ↦ ?_).symm
  simp only [Equiv.coe_addRight, torusUniform_apply]
  congr 1
  let m0y : ℝ := heatKernelMatrix (torusSrwRate d N) t 0 y / ((N : ℝ) ^ d)⁻¹
  let F : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ :=
    fun M ↦ (M 0 y / ((N : ℝ) ^ d)⁻¹ - m0y) ^ 2
  have hmF : Measurable F :=
    (((Matrix.measurable_apply (i := (0 : Fin d → ZMod N)) (j := y)).div_const _).sub_const
      m0y).pow_const 2
  have h := (integral_etaTransition_translate d N x t hmF).symm
  have hrw_x : ((Pi.single x 1 : (Fin d → ZMod N) → ℝ) ᵥ* heatKernelMatrix (torusSrwRate d N) t)
      (y + x) = heatKernelMatrix (torusSrwRate d N) t 0 y := by
    rw [vecMul_pi_single_apply]; simpa using heatKernelMatrix_torusSrwRate_add_right t 0 y x
  have hrw_0 : ((Pi.single 0 1 : (Fin d → ZMod N) → ℝ) ᵥ* heatKernelMatrix (torusSrwRate d N) t)
      y = heatKernelMatrix (torusSrwRate d N) t 0 y := vecMul_pi_single_apply 0 y _
  simpa only [F, m0y, Matrix.of_apply, zero_add, hrw_x, hrw_0, etaProcess_pi_single,
    etaKernel_def] using h

private lemma convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun u : ℝ ↦ |u| ^ p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hle : |a • x + b • y| ≤ a * |x| + b * |y| := by
    simpa [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x) (b * y)
  exact (Real.rpow_le_rpow (abs_nonneg _) hle (zero_le_one.trans hp)).trans
    ((convexOn_rpow hp).2 (Set.mem_Ici.mpr (abs_nonneg x))
      (Set.mem_Ici.mpr (abs_nonneg y)) ha hb hab)

/-- Convexity reduction to a Dirac initial distribution at the origin (`1 ≤ p`). -/
theorem avgLpDist_le_pi_single_zero (d N : ℕ) [NeZero N] {p : ℝ} (hp : 1 ≤ p)
    {ξ : (Fin d → ZMod N) → ℝ} (hξ : IsProbDist ξ) (t : ℝ) :
    avgLpDist d N p ξ t ≤ avgLpDist d N p (Pi.single 0 1) t := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hmom_le : avgLpMoment d N p ξ t ≤ avgLpMoment d N p (Pi.single 0 1) t := by
    have hpt : ∀ (y : Fin d → ZMod N) (ω : AvgEnv d N),
        |etaProcess d N ξ t ω y / torusUniform d N y - 1| ^ p ≤
          ∑ x : Fin d → ZMod N, ξ x *
            |etaProcess d N (Pi.single x 1) t ω y / torusUniform d N y - 1| ^ p := by
      intro y ω
      have hlin : etaProcess d N ξ t ω y / torusUniform d N y - 1 =
          ∑ x : Fin d → ZMod N,
            ξ x * (etaProcess d N (Pi.single x 1) t ω y / torusUniform d N y - 1) := by
        rw [etaProcess_eq_sum_etaKernel]
        have h1 : (1 : ℝ) = ∑ x : Fin d → ZMod N, ξ x := hξ.sum_eq_one.symm
        conv_lhs => rw [h1]
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [etaProcess_pi_single]; ring
      rw [hlin]
      simpa [smul_eq_mul] using (convexOn_abs_rpow hp).map_sum_le (t := Finset.univ)
        (fun x _ ↦ hξ.nonneg x) hξ.sum_eq_one (fun x _ ↦ Set.mem_univ _)
    have hint_le : ∀ y : Fin d → ZMod N,
        (∫ ω, |etaProcess d N ξ t ω y / torusUniform d N y - 1| ^ p ∂avgEnvLaw d N) ≤
          ∑ x : Fin d → ZMod N, ξ x *
            ∫ ω, |etaProcess d N (Pi.single x 1) t ω y / torusUniform d N y - 1| ^ p
              ∂avgEnvLaw d N := fun y ↦ by
      have hint_x : ∀ x ∈ (Finset.univ : Finset (Fin d → ZMod N)),
          Integrable (fun ω ↦
            ξ x * |etaProcess d N (Pi.single x 1) t ω y / torusUniform d N y - 1| ^ p)
            (avgEnvLaw d N) := fun x _ ↦
        (integrable_abs_sub_rpow_etaProcess d N hp0 (Pi.single x 1) t (fun _ ↦ 1) y).const_mul _
      have hmono := integral_mono
        (integrable_abs_sub_rpow_etaProcess d N hp0 ξ t (fun _ ↦ 1) y)
        (integrable_finsetSum Finset.univ hint_x) (hpt y)
      rw [integral_finsetSum Finset.univ hint_x] at hmono
      simpa only [integral_const_mul] using hmono
    calc
      avgLpMoment d N p ξ t
        ≤ ∑ y : Fin d → ZMod N, torusUniform d N y * ∑ x : Fin d → ZMod N, ξ x *
            ∫ ω, |etaProcess d N (Pi.single x 1) t ω y / torusUniform d N y - 1| ^ p
              ∂avgEnvLaw d N :=
          Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (hint_le y) (torusUniform_pos y).le
      _ = ∑ x : Fin d → ZMod N, ξ x * avgLpMoment d N p (Pi.single x 1) t := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [avgLpMoment_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ = ∑ x : Fin d → ZMod N, ξ x * avgLpMoment d N p (Pi.single 0 1) t :=
          Finset.sum_congr rfl fun x _ ↦ by rw [avgLpMoment_pi_single_eq_zero]
      _ = avgLpMoment d N p (Pi.single 0 1) t := by rw [← Finset.sum_mul, hξ.sum_eq_one, one_mul]
  exact Real.rpow_le_rpow (avgLpMoment_nonneg d N p ξ t) hmom_le (by positivity)

/-- Worst-case initial-condition reduction to Dirac masses (`eq:worst-case`, `main.tex`
line 219). -/
theorem csup_avgLpDist_eq_csup_pi_single (d N : ℕ) [NeZero N] {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    sSup {avgLpDist d N p ξ t | (ξ : (Fin d → ZMod N) → ℝ) (_ : IsProbDist ξ)} =
      sSup {avgLpDist d N p (Pi.single x 1) t | x : Fin d → ZMod N} := by
  have h1 : sSup {avgLpDist d N p ξ t | (ξ : (Fin d → ZMod N) → ℝ) (_ : IsProbDist ξ)} =
      avgLpDist d N p (Pi.single 0 1) t := by
    refine le_antisymm (csSup_le ⟨_, ⟨Pi.single 0 1, isProbDist_pi_single 0, rfl⟩⟩ ?_)
      (le_csSup ⟨avgLpDist d N p (Pi.single 0 1) t, ?_⟩
        ⟨Pi.single 0 1, isProbDist_pi_single 0, rfl⟩)
    · rintro _ ⟨ξ, hξ, rfl⟩; exact avgLpDist_le_pi_single_zero d N hp hξ t
    · rintro _ ⟨ξ, hξ, rfl⟩; exact avgLpDist_le_pi_single_zero d N hp hξ t
  have h2 : sSup {avgLpDist d N p (Pi.single x 1) t | x : Fin d → ZMod N} =
      avgLpDist d N p (Pi.single 0 1) t := by
    refine le_antisymm (csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_)
      (le_csSup ⟨avgLpDist d N p (Pi.single 0 1) t, ?_⟩ ⟨0, rfl⟩)
    · rintro _ ⟨x, rfl⟩; exact (avgLpDist_pi_single_eq_zero d N x p t).le
    · rintro _ ⟨x, rfl⟩; exact (avgLpDist_pi_single_eq_zero d N x p t).le
  rw [h1, h2]

/-- Worst-case $L^p(\pi)$ distance over all initial distributions equals the distance starting
from a unit mass at `0` (`eq:worst-case`, `main.tex` lines 219–223). -/
theorem csup_avgLpDist_eq_pi_single_zero (d N : ℕ) [NeZero N] {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    sSup {avgLpDist d N p ξ t | (ξ : (Fin d → ZMod N) → ℝ) (_ : IsProbDist ξ)} =
      avgLpDist d N p (Pi.single 0 1) t := by
  rw [csup_avgLpDist_eq_csup_pi_single d N hp t]
  refine le_antisymm (csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_)
    (le_csSup ⟨avgLpDist d N p (Pi.single 0 1) t, ?_⟩ ⟨0, rfl⟩)
  · rintro _ ⟨x, rfl⟩; exact (avgLpDist_pi_single_eq_zero d N x p t).le
  · rintro _ ⟨x, rfl⟩; exact (avgLpDist_pi_single_eq_zero d N x p t).le

/-! ### 3. General $L^p$ Comparison Bounds and $L^2$ Identity -/

/-- General $L^p(\pi)$ lower bound comparing the averaging process to its annealed random walk
mean (`eq:general-lb`, `main.tex` line 231, valid for all `1 ≤ p` and `0 ≤ t`). -/
theorem rwLpDist_le_avgLpDist (d N : ℕ) [NeZero N] {p : ℝ} (hp : 1 ≤ p)
    (ξ : (Fin d → ZMod N) → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    rwLpDist d N p ξ t ≤ avgLpDist d N p ξ t := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hpt : ∀ x : Fin d → ZMod N,
      |(ξ ᵥ* heatKernelMatrix (torusSrwRate d N) t) x / torusUniform d N x - 1| ^ p ≤
        ∫ ω, |etaProcess d N ξ t ω x / torusUniform d N x - 1| ^ p ∂avgEnvLaw d N := fun x ↦ by
    let g : AvgEnv d N → ℝ := fun ω ↦ etaProcess d N ξ t ω x / torusUniform d N x - 1
    have hc := integrable_etaProcess_coord d N ξ t x
    have hmean : ∫ ω, g ω ∂avgEnvLaw d N =
        (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) t) x / torusUniform d N x - 1 := by
      rw [integral_sub (hc.div_const _) (integrable_const 1), integral_div,
        integral_etaProcess_eq_vecMul_heatKernelMatrix d N ξ ht x, integral_const]; simp
    have hj := (convexOn_abs_rpow hp).map_integral_le (μ := avgEnvLaw d N)
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp0).continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
      ((hc.div_const _).sub (integrable_const 1))
      (integrable_abs_sub_rpow_etaProcess d N hp0 ξ t (fun _ ↦ 1) x)
    exact (hmean ▸ hj : _)
  rw [rwLpDist_def, avgLpDist_def]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦ mul_nonneg (torusUniform_pos x).le
    (Real.rpow_nonneg (abs_nonneg _) p)) ?_ (by positivity)
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) (torusUniform_pos x).le

/-- Specialization of `rwLpDist_le_avgLpDist` to `ξ = Pi.single 0 1` (`eq:general-lb`). -/
theorem rwLpDist_pi_single_zero_le_avgLpDist (d N : ℕ) [NeZero N] {p : ℝ} (hp : 1 ≤ p)
    {t : ℝ} (ht : 0 ≤ t) :
    rwLpDist d N p (Pi.single 0 1) t ≤ avgLpDist d N p (Pi.single 0 1) t :=
  rwLpDist_le_avgLpDist d N hp (Pi.single 0 1) ht

private lemma lp_integral_add_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℝ} (hp : 1 ≤ p) {f g : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hfp : Integrable (fun ω ↦ |f ω| ^ p) μ) (hgp : Integrable (fun ω ↦ |g ω| ^ p) μ)
    (hfgp : Integrable (fun ω ↦ |f ω + g ω| ^ p) μ) :
    (∫ ω, |f ω + g ω| ^ p ∂μ) ^ (1 / p) ≤
      (∫ ω, |f ω| ^ p ∂μ) ^ (1 / p) + (∫ ω, |g ω| ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hl_eq : ∀ (u : Ω → ℝ), Integrable (fun ω ↦ |u ω| ^ p) μ →
      ∫⁻ ω, ‖u ω‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ ω, |u ω| ^ p ∂μ) := fun u hu ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal hu (Filter.Eventually.of_forall fun ω ↦ by positivity)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0]
  have hrp : ∀ (u : Ω → ℝ), Integrable (fun ω ↦ |u ω| ^ p) μ →
      (∫ ω, |u ω| ^ p ∂μ) ^ (1 / p) = ((∫⁻ ω, ‖u ω‖ₑ ^ p ∂μ) ^ (1 / p)).toReal := fun u hu ↦ by
    have hint_nn : 0 ≤ ∫ ω, |u ω| ^ p ∂μ :=
      integral_nonneg (f := fun ω ↦ |u ω| ^ p) fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p
    rw [hl_eq u hu, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hint_nn]
  have htri : (∫⁻ ω, ‖f ω + g ω‖ₑ ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ) ^ (1 / p) + (∫⁻ ω, ‖g ω‖ₑ ^ p ∂μ) ^ (1 / p) := by
    simpa only [eLpNorm'_eq_lintegral_eNorm, Pi.add_apply] using eLpNorm'_add_le hf_meas hg_meas hp
  have hfin : ∀ u : Ω → ℝ, Integrable (fun ω ↦ |u ω| ^ p) μ →
      (∫⁻ ω, ‖u ω‖ₑ ^ p ∂μ) ^ (1 / p) ≠ ⊤ := fun u hu ↦ by
    rw [hl_eq u hu]; exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hne_top : (∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ) ^ (1 / p) ≠ ⊤ ∧
      (∫⁻ ω, ‖g ω‖ₑ ^ p ∂μ) ^ (1 / p) ≠ ⊤ := ⟨hfin f hfp, hfin g hgp⟩
  rw [hrp (fun ω ↦ f ω + g ω) hfgp, hrp f hfp, hrp g hgp]
  exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr hne_top) htri)
    (ENNReal.add_ne_top.mpr hne_top)).mpr htri).trans_eq (ENNReal.toReal_add hne_top.1 hne_top.2)

/-- General $L^p(\pi)$ upper bound for `p ∈ [1, 2]` (`eq:general-ub`, `main.tex` line 235):
`avgLpDist d N p ξ t ≤ rwLpDist d N p ξ t + Real.sqrt (avgFluctuationL2Sq d N ξ t)`. -/
theorem avgLpDist_le_rwLpDist_add_sqrt_avgFluctuationL2Sq (d N : ℕ) [NeZero N] {p : ℝ}
    (hp : p ∈ Set.Icc 1 2) (ξ : (Fin d → ZMod N) → ℝ) (t : ℝ) :
    avgLpDist d N p ξ t ≤ rwLpDist d N p ξ t + Real.sqrt (avgFluctuationL2Sq d N ξ t) := by
  have hp1 : 1 ≤ p := hp.1
  have hp2 : p ≤ 2 := hp.2
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  let b : (Fin d → ZMod N) → ℝ := fun x ↦
    (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) t) x / torusUniform d N x
  let B : (Fin d → ZMod N) → ℝ := fun x ↦ b x - 1
  let A : (Fin d → ZMod N) → AvgEnv d N → ℝ := fun x ω ↦
    etaProcess d N ξ t ω x / torusUniform d N x - b x
  let w : (Fin d → ZMod N) → ℝ := fun x ↦
    (∫ ω, |etaProcess d N ξ t ω x / torusUniform d N x - 1| ^ p ∂avgEnvLaw d N) ^ (1 / p)
  let u : (Fin d → ZMod N) → ℝ := fun x ↦ |B x|
  let v : (Fin d → ZMod N) → ℝ := fun x ↦ (∫ ω, |A x ω| ^ p ∂avgEnvLaw d N) ^ (1 / p)
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ Real.rpow_nonneg
    (integral_nonneg (f := fun ω ↦ |etaProcess d N ξ t ω x / torusUniform d N x - 1| ^ p)
      fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (1 / p)
  have hv_nn : ∀ x, 0 ≤ v x := fun x ↦ Real.rpow_nonneg
    (integral_nonneg (f := fun ω ↦ |A x ω| ^ p) fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (1 / p)
  have hpt_mink : ∀ x : Fin d → ZMod N, w x ≤ u x + v x := fun x ↦ by
    have hAB_eq : ∀ ω, A x ω + B x = etaProcess d N ξ t ω x / torusUniform d N x - 1 :=
      fun ω ↦ by dsimp only [A, B]; ring
    have hA_meas : AEStronglyMeasurable (A x) (avgEnvLaw d N) :=
      (((measurable_etaProcess_coord d N ξ t x).div_const _).sub_const _).aestronglyMeasurable
    have hB_meas : AEStronglyMeasurable (fun _ : AvgEnv d N ↦ B x) (avgEnvLaw d N) :=
      aestronglyMeasurable_const
    have hAB_int : Integrable (fun ω ↦ |A x ω + B x| ^ p) (avgEnvLaw d N) := by
      simp_rw [hAB_eq]; exact integrable_abs_sub_rpow_etaProcess d N hp_pos.le ξ t (fun _ ↦ 1) x
    have hmink := lp_integral_add_le (avgEnvLaw d N) hp1 hA_meas hB_meas
      (integrable_abs_sub_rpow_etaProcess d N hp_pos.le ξ t b x)
      (integrable_const (|B x| ^ p)) hAB_int
    have hBu : (∫ _ : AvgEnv d N, |B x| ^ p ∂avgEnvLaw d N) ^ (1 / p) = u x := by
      simp only [integral_const, probReal_univ, one_smul, u]
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have hw_eq : (∫ ω, |A x ω + B x| ^ p ∂avgEnvLaw d N) ^ (1 / p) = w x := by
      simp_rw [hAB_eq]; rfl
    change (∫ ω, |A x ω + B x| ^ p ∂avgEnvLaw d N) ^ (1 / p) ≤ v x +
      (∫ _ : AvgEnv d N, |B x| ^ p ∂avgEnvLaw d N) ^ (1 / p) at hmink
    rw [hw_eq, hBu] at hmink
    exact hmink.trans_eq (add_comm _ _)
  have hstep1 : avgLpDist d N p ξ t ≤ rwLpDist d N p ξ t +
      (∑ x : Fin d → ZMod N, torusUniform d N x *
        ∫ ω, |A x ω| ^ p ∂avgEnvLaw d N) ^ (1 / p) := by
    have hrpow_mul : ∀ (y : ℝ), 0 ≤ y → ∀ x : Fin d → ZMod N,
        torusUniform d N x * y ^ p = (torusUniform d N x ^ (1 / p) * y) ^ p := fun y hy x ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg (torusUniform_pos x).le _) hy,
        ← Real.rpow_mul (torusUniform_pos x).le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hpi_nn : ∀ x : Fin d → ZMod N, 0 ≤ torusUniform d N x ^ (1 / p) := fun x ↦
      Real.rpow_nonneg (torusUniform_pos x).le (1 / p)
    have hlhs_eq : avgLpDist d N p ξ t =
        (∑ x : Fin d → ZMod N, |torusUniform d N x ^ (1 / p) * w x| ^ p) ^ (1 / p) := by
      rw [avgLpDist_def, avgLpMoment_def]; congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hnn : 0 ≤ ∫ ω, |etaProcess d N ξ t ω x / torusUniform d N x - 1| ^ p ∂avgEnvLaw d N :=
        integral_nonneg (f := fun ω ↦ |etaProcess d N ξ t ω x / torusUniform d N x - 1| ^ p)
          fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
      rw [abs_of_nonneg (mul_nonneg (hpi_nn x) (hw_nn x)), ← hrpow_mul (w x) (hw_nn x) x]
      congr 2; dsimp only [w]
      rw [← Real.rpow_mul hnn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hsum_le : (∑ x : Fin d → ZMod N, |torusUniform d N x ^ (1 / p) * w x| ^ p) ^ (1 / p) ≤
        (∑ x : Fin d → ZMod N, |torusUniform d N x ^ (1 / p) * u x +
          torusUniform d N x ^ (1 / p) * v x| ^ p) ^ (1 / p) := by
      refine Real.rpow_le_rpow
        (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        (Finset.sum_le_sum fun x _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le)
        (by positivity)
      rw [abs_of_nonneg (mul_nonneg (hpi_nn x) (hw_nn x)),
        abs_of_nonneg (add_nonneg (mul_nonneg (hpi_nn x) (abs_nonneg _))
          (mul_nonneg (hpi_nn x) (hv_nn x))), ← mul_add]
      exact mul_le_mul_of_nonneg_left (hpt_mink x) (hpi_nn x)
    have hmink2 := Real.Lp_add_le (s := Finset.univ)
      (f := fun x ↦ torusUniform d N x ^ (1 / p) * u x)
      (g := fun x ↦ torusUniform d N x ^ (1 / p) * v x) hp1
    have hrw_eq : (∑ x : Fin d → ZMod N, |torusUniform d N x ^ (1 / p) * u x| ^ p) ^ (1 / p) =
        rwLpDist d N p ξ t := by
      rw [rwLpDist_def]; congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [abs_of_nonneg (mul_nonneg (hpi_nn x) (abs_nonneg _)), ← hrpow_mul (u x) (abs_nonneg _) x]
    have hv_eq : (∑ x : Fin d → ZMod N, |torusUniform d N x ^ (1 / p) * v x| ^ p) ^ (1 / p) =
        (∑ x : Fin d → ZMod N, torusUniform d N x *
          ∫ ω, |A x ω| ^ p ∂avgEnvLaw d N) ^ (1 / p) := by
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hAnn : 0 ≤ ∫ ω, |A x ω| ^ p ∂avgEnvLaw d N :=
        integral_nonneg (f := fun ω ↦ |A x ω| ^ p) fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
      rw [abs_of_nonneg (mul_nonneg (hpi_nn x) (hv_nn x)), ← hrpow_mul (v x) (hv_nn x) x]
      congr 1; dsimp only [v]
      rw [← Real.rpow_mul hAnn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [hlhs_eq]; exact hsum_le.trans (hmink2.trans_eq (by rw [hrw_eq, hv_eq]))
  have hstep2 : (∑ x : Fin d → ZMod N, torusUniform d N x *
      ∫ ω, |A x ω| ^ p ∂avgEnvLaw d N) ^ (1 / p) ≤ Real.sqrt (avgFluctuationL2Sq d N ξ t) := by
    let r : ℝ := 2 / p
    have hr : 1 ≤ r := (one_le_div hp_pos).mpr hp2
    have hr_int : ∀ x : Fin d → ZMod N,
        (∫ ω, |A x ω| ^ p ∂avgEnvLaw d N) ^ r ≤ ∫ ω, (A x ω) ^ 2 ∂avgEnvLaw d N := fun x ↦ by
      have hg_comp : ∀ ω, (|A x ω| ^ p) ^ r = (A x ω) ^ 2 := fun ω ↦ by
        rw [← Real.rpow_mul (abs_nonneg (A x ω))]
        simp only [r, mul_div_cancel₀ 2 hp_pos.ne', Real.rpow_two, sq_abs]
      have h2_int : Integrable (fun ω ↦ (|A x ω| ^ p) ^ r) (avgEnvLaw d N) := by
        simp_rw [hg_comp]
        have h := integrable_abs_sub_rpow_etaProcess d N (by norm_num : (0 : ℝ) ≤ 2) ξ t b x
        simpa only [Real.rpow_two, sq_abs] using h
      have hj := (convexOn_rpow hr).map_integral_le (μ := avgEnvLaw d N)
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_le_one.trans hr)) isClosed_Ici
        (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)
        (integrable_abs_sub_rpow_etaProcess d N hp_pos.le ξ t b x) h2_int
      change (∫ ω, |A x ω| ^ p ∂avgEnvLaw d N) ^ r ≤
        ∫ ω, (|A x ω| ^ p) ^ r ∂avgEnvLaw d N at hj
      simpa only [hg_comp] using hj
    have hsum_jens : (∑ x : Fin d → ZMod N, torusUniform d N x *
        ∫ ω, |A x ω| ^ p ∂avgEnvLaw d N) ^ r ≤ avgFluctuationL2Sq d N ξ t := by
      have hconv := (convexOn_rpow hr).map_sum_le (t := Finset.univ)
        (p := fun x : Fin d → ZMod N ↦ ∫ ω, |A x ω| ^ p ∂avgEnvLaw d N)
        (fun x _ ↦ (torusUniform_pos x).le) (isProbDist_torusUniform d N).sum_eq_one
        (fun x _ ↦ Set.mem_Ici.mpr (integral_nonneg (f := fun ω ↦ |A x ω| ^ p)
          fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))
      simp only [smul_eq_mul] at hconv
      refine hconv.trans ?_
      rw [avgFluctuationL2Sq_def]
      exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hr_int x) (torusUniform_pos x).le
    have hnn : 0 ≤ ∑ x : Fin d → ZMod N, torusUniform d N x *
        ∫ ω, |A x ω| ^ p ∂avgEnvLaw d N :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (torusUniform_pos x).le
        (integral_nonneg (f := fun ω ↦ |A x ω| ^ p) fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    have hsqrt := Real.rpow_le_rpow (Real.rpow_nonneg hnn r) hsum_jens
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul hnn, show r * (1 / 2 : ℝ) = 1 / p by simp only [r]; field_simp [hp_pos.ne'],
      ← Real.sqrt_eq_rpow] at hsqrt
    exact hsqrt
  exact hstep1.trans (add_le_add le_rfl hstep2)

/-- Specialization of `avgLpDist_le_rwLpDist_add_sqrt_avgFluctuationL2Sq` to `ξ = Pi.single 0 1`
(`eq:general-ub`). -/
theorem avgLpDist_pi_single_zero_le_rwLpDist_add_sqrt_avgFluctuationL2Sq (d N : ℕ) [NeZero N]
    {p : ℝ} (hp : p ∈ Set.Icc 1 2) (t : ℝ) :
    avgLpDist d N p (Pi.single 0 1) t ≤
      rwLpDist d N p (Pi.single 0 1) t + Real.sqrt (avgFluctuationL2Sq d N (Pi.single 0 1) t) :=
  avgLpDist_le_rwLpDist_add_sqrt_avgFluctuationL2Sq d N hp (Pi.single 0 1) t

/-- Exact $L^2(\pi)$ orthogonal variance decomposition (`eq:identity-l2`, `main.tex` line 259):
`avgLpMoment d N 2 ξ t = rwLpDist d N 2 ξ t ^ 2 + avgFluctuationL2Sq d N ξ t`. -/
theorem avgLpMoment_two_eq_add_avgFluctuationL2Sq (d N : ℕ) [NeZero N]
    (ξ : (Fin d → ZMod N) → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    avgLpMoment d N 2 ξ t = rwLpDist d N 2 ξ t ^ 2 + avgFluctuationL2Sq d N ξ t := by
  let b : (Fin d → ZMod N) → ℝ := fun x ↦
    (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) t) x / torusUniform d N x
  have hrw_sq :
      rwLpDist d N 2 ξ t ^ 2 = ∑ x : Fin d → ZMod N, torusUniform d N x * (b x - 1) ^ 2 := by
    rw [rwLpDist_def]
    have hnn : 0 ≤ ∑ x : Fin d → ZMod N, torusUniform d N x * |b x - 1| ^ (2 : ℝ) :=
      Finset.sum_nonneg fun x _ ↦
        mul_nonneg (torusUniform_pos x).le (Real.rpow_nonneg (abs_nonneg _) 2)
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn,
      show (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.rpow_two, sq_abs]
  have hterm : ∀ x : Fin d → ZMod N,
      (∫ ω, |etaProcess d N ξ t ω x / torusUniform d N x - 1| ^ (2 : ℝ) ∂avgEnvLaw d N) =
        (b x - 1) ^ 2 +
          ∫ ω, (etaProcess d N ξ t ω x / torusUniform d N x - b x) ^ 2 ∂avgEnvLaw d N := fun x ↦ by
    let Y : AvgEnv d N → ℝ := fun ω ↦ etaProcess d N ξ t ω x / torusUniform d N x
    have hY_int : Integrable Y (avgEnvLaw d N) :=
      (integrable_etaProcess_coord d N ξ t x).div_const _
    have hY_mean : ∫ ω, Y ω ∂avgEnvLaw d N = b x := by
      rw [integral_div]; exact congrArg (· / torusUniform d N x)
        (integral_etaProcess_eq_vecMul_heatKernelMatrix d N ξ ht x)
    have hY_sq : Integrable (fun ω ↦ (Y ω - b x) ^ 2) (avgEnvLaw d N) := by
      have h := integrable_abs_sub_rpow_etaProcess d N (by norm_num : (0 : ℝ) ≤ 2) ξ t b x
      simpa only [Real.rpow_two, sq_abs] using h
    have hcross_int : Integrable (fun ω ↦ 2 * (b x - 1) * (Y ω - b x)) (avgEnvLaw d N) :=
      (hY_int.sub (integrable_const (b x))).const_mul (2 * (b x - 1))
    have hcross0 : ∫ ω, 2 * (b x - 1) * (Y ω - b x) ∂avgEnvLaw d N = 0 := by
      rw [integral_const_mul, integral_sub hY_int (integrable_const (b x)), hY_mean, integral_const]
      simp
    have hexpand : (fun ω ↦ |Y ω - 1| ^ (2 : ℝ)) =
        fun ω ↦ ((b x - 1) ^ 2 + (Y ω - b x) ^ 2) + 2 * (b x - 1) * (Y ω - b x) := funext fun ω ↦ by
      rw [Real.rpow_two, sq_abs]; ring
    rw [hexpand, integral_add (f := fun ω ↦ (b x - 1) ^ 2 + (Y ω - b x) ^ 2)
        (g := fun ω ↦ 2 * (b x - 1) * (Y ω - b x)) ((integrable_const ((b x - 1) ^ 2)).add hY_sq)
        hcross_int, hcross0, add_zero,
      integral_add (f := fun _ ↦ (b x - 1) ^ 2) (g := fun ω ↦ (Y ω - b x) ^ 2)
        (integrable_const _) hY_sq, integral_const]
    simp [Y]
  rw [avgLpMoment_def, hrw_sq, avgFluctuationL2Sq_def]
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]; rfl

/-- Specialization of `avgLpMoment_two_eq_add_avgFluctuationL2Sq` to `ξ = Pi.single 0 1`
(`eq:identity-l2`). -/
theorem avgLpMoment_two_pi_single_zero_eq_add_avgFluctuationL2Sq (d N : ℕ) [NeZero N]
    {t : ℝ} (ht : 0 ≤ t) :
    avgLpMoment d N 2 (Pi.single 0 1) t =
      rwLpDist d N 2 (Pi.single 0 1) t ^ 2 + avgFluctuationL2Sq d N (Pi.single 0 1) t :=
  avgLpMoment_two_eq_add_avgFluctuationL2Sq d N (Pi.single 0 1) ht

/-! ### 4. Aldous–Lanoue $L^2$ Dissipation and Poincaré Exponential Convergence -/

private lemma avgL2Sq_edge_diff (d N : ℕ) [NeZero N] {x y : Fin d → ZMod N} (hxy : x ≠ y)
    (η : (Fin d → ZMod N) → ℝ) :
    (∑ z : Fin d → ZMod N,
        torusUniform d N z * (edgeAvgUpdate x y η z / torusUniform d N z - 1) ^ 2) -
      ∑ z : Fin d → ZMod N, torusUniform d N z * (η z / torusUniform d N z - 1) ^ 2 =
      -(1 / (2 * (N : ℝ) ^ d)) * (η x / torusUniform d N x - η y / torusUniform d N y) ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  have hzero : ∀ z ∈ (Finset.univ : Finset (Fin d → ZMod N)), z ∉ ({x, y} : Finset _) →
      torusUniform d N z * (edgeAvgUpdate x y η z / torusUniform d N z - 1) ^ 2 -
        torusUniform d N z * (η z / torusUniform d N z - 1) ^ 2 = 0 := fun z _ hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    simp [edgeAvgUpdate_apply, hz.1, hz.2]
  rw [← Finset.sum_subset (s₁ := {x, y}) (Finset.subset_univ _) hzero, Finset.sum_pair hxy]
  simp only [edgeAvgUpdate_apply, true_or, or_true, ↓reduceIte, torusUniform_apply]
  have hNd : ((N : ℝ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne N))
  field_simp [hNd]; ring

/-- Infinitesimal generator of $\mathrm{Avg}(\mathbb{T}^d_N)$ acting on the $L^2(\pi)$ variance
equals minus the Dirichlet form (`eq:infinitesimal-AL`, `main.tex` line 287). -/
theorem avgGenerator_l2Sq (d N : ℕ) [NeZero N] (η : (Fin d → ZMod N) → ℝ) :
    avgGenerator d N
        (fun ζ ↦ ∑ x : Fin d → ZMod N, torusUniform d N x * (ζ x / torusUniform d N x - 1) ^ 2)
        η =
      -torusDirichletForm d N (fun x ↦ η x / torusUniform d N x) := by
  rw [avgGenerator_def, torusDirichletForm_def]
  have hinner : ∀ x : Fin d → ZMod N,
      (∑ y ∈ (discreteTorusGraph d N).neighborFinset x,
        ((∑ z : Fin d → ZMod N,
            torusUniform d N z * (edgeAvgUpdate x y η z / torusUniform d N z - 1) ^ 2) -
          ∑ z : Fin d → ZMod N, torusUniform d N z * (η z / torusUniform d N z - 1) ^ 2)) =
        -(1 / (2 * (N : ℝ) ^ d)) * ∑ y ∈ (discreteTorusGraph d N).neighborFinset x,
          (η x / torusUniform d N x - η y / torusUniform d N y) ^ 2 := fun x ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    exact avgL2Sq_edge_diff d N ((discreteTorusGraph d N).ne_of_adj
      ((mem_neighborFinset _ _ _).mp hy)) η
  simp_rw [hinner, ← Finset.mul_sum]; ring

private lemma avgLpMoment_two_eq_integral (d N : ℕ) [NeZero N]
    (ξ : (Fin d → ZMod N) → ℝ) (s : ℝ) :
    avgLpMoment d N 2 ξ s = ∫ ω, (∑ x : Fin d → ZMod N, torusUniform d N x *
      (etaProcess d N ξ s ω x / torusUniform d N x - 1) ^ 2) ∂avgEnvLaw d N := by
  have hint_x : ∀ x ∈ (Finset.univ : Finset (Fin d → ZMod N)),
      Integrable (fun ω ↦ torusUniform d N x *
        (etaProcess d N ξ s ω x / torusUniform d N x - 1) ^ 2) (avgEnvLaw d N) := fun x _ ↦ by
    have h := (integrable_abs_sub_rpow_etaProcess d N (by norm_num : (0 : ℝ) ≤ 2) ξ s
      (fun _ ↦ 1) x).const_mul (torusUniform d N x)
    simpa only [Real.rpow_two, sq_abs] using h
  rw [avgLpMoment_def, integral_finsetSum Finset.univ hint_x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    change |etaProcess d N ξ s ω x / torusUniform d N x - 1| ^ (2 : ℝ) =
      (etaProcess d N ξ s ω x / torusUniform d N x - 1) ^ 2
    rw [Real.rpow_two, sq_abs])

private lemma continuous_l2Sq_observable (d N : ℕ) [NeZero N] :
    Continuous fun ζ : (Fin d → ZMod N) → ℝ ↦
      ∑ x : Fin d → ZMod N, torusUniform d N x * (ζ x / torusUniform d N x - 1) ^ 2 :=
  continuous_finsetSum Finset.univ fun x _ ↦ by fun_prop

private lemma continuous_torusDirichletForm_etaProcess (d N : ℕ) [NeZero N]
    (ξ : (Fin d → ZMod N) → ℝ) :
    Continuous fun M : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ ↦
      torusDirichletForm d N (fun x ↦ (ξ ᵥ* M) x / torusUniform d N x) := by
  simp only [torusDirichletForm_def]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun x _ ↦
    continuous_finsetSum _ fun y _ ↦ ?_)
  simp only [Matrix.vecMul, dotProduct]; fun_prop

/-- Aldous–Lanoue $L^2(\pi)$ dissipation derivative within `[0, ∞)` (`eq:infinitesimal-AL`,
`main.tex` line 287). -/
theorem hasDerivWithinAt_avgLpMoment_two (d N : ℕ) [NeZero N]
    (ξ : (Fin d → ZMod N) → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ avgLpMoment d N 2 ξ s)
      (-∫ ω, torusDirichletForm d N
        (fun x ↦ etaProcess d N ξ t ω x / torusUniform d N x) ∂avgEnvLaw d N) (Set.Ici 0) t := by
  rw [funext (avgLpMoment_two_eq_integral d N ξ)]
  have hd := hasDerivWithinAt_integral_etaProcess d N (continuous_l2Sq_observable d N) ξ ht
  simp_rw [avgGenerator_l2Sq, integral_neg] at hd
  exact hd

/-- Two-sided Aldous–Lanoue $L^2(\pi)$ dissipation derivative at any `0 < t`. -/
theorem hasDerivAt_avgLpMoment_two (d N : ℕ) [NeZero N]
    (ξ : (Fin d → ZMod N) → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ avgLpMoment d N 2 ξ s)
      (-∫ ω, torusDirichletForm d N
        (fun x ↦ etaProcess d N ξ t ω x / torusUniform d N x) ∂avgEnvLaw d N) t :=
  (hasDerivWithinAt_avgLpMoment_two d N ξ ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Integral form of Aldous–Lanoue $L^2(\pi)$ dissipation on `[t₁, t₂]` (`0 ≤ t₁ ≤ t₂`). -/
theorem avgLpMoment_two_sub_eq_neg_integral (d N : ℕ) [NeZero N]
    (ξ : (Fin d → ZMod N) → ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    avgLpMoment d N 2 ξ t₂ - avgLpMoment d N 2 ξ t₁ = -∫ s in t₁..t₂,
      ∫ ω, torusDirichletForm d N
        (fun x ↦ etaProcess d N ξ s ω x / torusUniform d N x) ∂avgEnvLaw d N := by
  let E : ℝ → ℝ := fun s ↦ ∫ ω, torusDirichletForm d N
    (fun x ↦ etaProcess d N ξ s ω x / torusUniform d N x) ∂avgEnvLaw d N
  have h1 := integral_etaProcess_sub_eq_integral_avgGenerator d N
    (continuous_l2Sq_observable d N) ξ ht₁
  have h2 := integral_etaProcess_sub_eq_integral_avgGenerator d N
    (continuous_l2Sq_observable d N) ξ (ht₁.trans ht₁₂)
  simp_rw [avgGenerator_l2Sq, integral_neg, ← avgLpMoment_two_eq_integral] at h1 h2
  have hcont : ContinuousOn E (Set.Ici 0) := by
    simpa only [E, etaProcess_def] using
      continuousOn_integral_etaTransition d N (continuous_torusDirichletForm_etaProcess d N ξ)
  have hi1 : IntervalIntegrable E volume 0 t₁ :=
    (hcont.mono (fun s hs ↦ by rw [Set.uIcc_of_le ht₁] at hs; exact hs.1)).intervalIntegrable
  have hi2 : IntervalIntegrable E volume t₁ t₂ :=
    (hcont.mono (fun s hs ↦ by
      rw [Set.uIcc_of_le ht₁₂] at hs; exact ht₁.trans hs.1)).intervalIntegrable
  have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have h1' : avgLpMoment d N 2 ξ t₁ -
      ∑ x : Fin d → ZMod N, torusUniform d N x * (ξ x / torusUniform d N x - 1) ^ 2 =
      -∫ s in (0 : ℝ)..t₁, E s := by
    simpa only [E, intervalIntegral.integral_neg] using h1
  have h2' : avgLpMoment d N 2 ξ t₂ -
      ∑ x : Fin d → ZMod N, torusUniform d N x * (ξ x / torusUniform d N x - 1) ^ 2 =
      -∫ s in (0 : ℝ)..t₂, E s := by
    simpa only [E, intervalIntegral.integral_neg] using h2
  change avgLpMoment d N 2 ξ t₂ - avgLpMoment d N 2 ξ t₁ = -∫ s in t₁..t₂, E s
  linarith [h1', h2', hadj]

/-- Trivial convexity lower bound on the mean Dirichlet form along the averaging process
(`eq:dir-form-trivial-lb`, `main.tex` line 296). -/
theorem torusDirichletForm_heatKernel_le_integral_etaProcess (d N : ℕ) [NeZero N]
    (ξ : (Fin d → ZMod N) → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    torusDirichletForm d N
        (fun x ↦ (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) t) x / torusUniform d N x) ≤
      ∫ ω, torusDirichletForm d N
        (fun x ↦ etaProcess d N ξ t ω x / torusUniform d N x) ∂avgEnvLaw d N := by
  let Ψ : AvgEnv d N → (Fin d → ZMod N) → ℝ :=
    fun ω x ↦ etaProcess d N ξ t ω x / torusUniform d N x
  have hInt : ∀ x, Integrable (fun ω ↦ Ψ ω x) (avgEnvLaw d N) := fun x ↦
    (integrable_etaProcess_coord d N ξ t x).div_const _
  have hIntSq : ∀ x y, Integrable (fun ω ↦ (Ψ ω x - Ψ ω y) ^ 2) (avgEnvLaw d N) := fun x y ↦ by
    simp_rw [Ψ, etaProcess_def]
    refine integrable_comp_etaTransition d N
      (F := fun M ↦ ((ξ ᵥ* M) x / torusUniform d N x - (ξ ᵥ* M) y / torusUniform d N y) ^ 2)
      ?_ 0 t
    simp only [Matrix.vecMul, dotProduct]; fun_prop
  have hj := torusDirichletForm_integral_le (avgEnvLaw d N) Ψ hInt hIntSq
  have hmean : (fun x ↦ ∫ ω, Ψ ω x ∂avgEnvLaw d N) =
      fun x ↦ (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) t) x / torusUniform d N x := by
    ext x; dsimp only [Ψ]
    rw [integral_div, integral_etaProcess_eq_vecMul_heatKernelMatrix d N ξ ht x]
  rwa [hmean] at hj

/-- Specialization of `torusDirichletForm_heatKernel_le_integral_etaProcess` to `ξ = Pi.single 0 1`
(`eq:dir-form-trivial-lb`). -/
theorem torusDirichletForm_heatKernel_pi_single_zero_le_integral_etaProcess (d N : ℕ) [NeZero N]
    {t : ℝ} (ht : 0 ≤ t) :
    torusDirichletForm d N
        (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) ≤
      ∫ ω, torusDirichletForm d N (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x)
        ∂avgEnvLaw d N := by
  have h := torusDirichletForm_heatKernel_le_integral_etaProcess d N (Pi.single 0 1) ht
  have h1 : (fun x ↦ ((Pi.single 0 1 : (Fin d → ZMod N) → ℝ) ᵥ*
      heatKernelMatrix (torusSrwRate d N) t) x / torusUniform d N x) =
      fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x := by
    ext x; rw [vecMul_pi_single_apply]
  have h2 : (fun ω ↦ torusDirichletForm d N
      (fun x ↦ etaProcess d N (Pi.single 0 1) t ω x / torusUniform d N x)) =
      fun ω ↦ torusDirichletForm d N (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x) := by
    ext ω; congr 1; ext x; rw [etaProcess_pi_single]
  rwa [h1, h2] at h

private lemma cos_two_pi_mul_le_cos_two_pi {N k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ N) :
    Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) ≤ Real.cos (2 * Real.pi / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr (by omega)
  have h2k_r : 2 * (k : ℝ) ≤ N := by exact_mod_cast h2k
  refine Real.strictAntiOn_cos.antitoneOn ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩ ?_
  · rw [div_le_iff₀ hN_pos]; nlinarith [Real.pi_pos]
  · rw [div_le_iff₀ hN_pos]; nlinarith [Real.pi_pos]
  · refine div_le_div_of_nonneg_right ?_ hN_pos.le
    calc 2 * Real.pi = 2 * Real.pi * 1 := (mul_one _).symm
      _ ≤ 2 * Real.pi * (k : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hk1) (by positivity)

/-- Every nonzero frequency eigenvalue dominates the 1D torus spectral gap. -/
theorem torusSpectralGap_le_torusEigenvalue {d N : ℕ} [NeZero N] {m : Fin d → ZMod N}
    (hm : m ≠ 0) : torusSpectralGap N ≤ torusEigenvalue d N m := by
  have h1d : ∀ j : ℕ, 1 ≤ j → j < N →
      torusSpectralGap N ≤ torusEigenvalue1D N j := fun j hj1 hjN ↦ by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    rw [torusSpectralGap_def, torusEigenvalue1D_def, torusEigenvalue1D_def, Nat.cast_one, mul_one]
    refine sub_le_sub_left ?_ 1
    by_cases h2j : 2 * j ≤ N
    · exact cos_two_pi_mul_le_cos_two_pi hj1 h2j
    · let k : ℕ := N - j
      have hk_cast : (k : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub hjN.le
      rw [show 2 * Real.pi * (j : ℝ) / (N : ℝ) =
          2 * Real.pi - 2 * Real.pi * (k : ℝ) / (N : ℝ) by
        rw [hk_cast]; field_simp [hN_pos.ne']; ring, Real.cos_two_pi_sub]
      exact cos_two_pi_mul_le_cos_two_pi (by omega) (by omega)
  obtain ⟨i, hi⟩ : ∃ i : Fin d, m i ≠ 0 := by by_contra! h; exact hm (funext h)
  have hgap : torusSpectralGap N ≤ torusEigenvalue1D N (m i).val :=
    h1d (m i).val (Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero (m i)).mpr hi)) (ZMod.val_lt (m i))
  exact hgap.trans (by
    rw [torusEigenvalue_def]
    exact Finset.single_le_sum (fun k _ ↦ torusEigenvalue1D_nonneg N (m k).val) (Finset.mem_univ i))

private lemma torusEigenvalue1D_val_eq_one_sub_re {N : ℕ} [NeZero N] (z : ZMod N) :
    torusEigenvalue1D N z.val = 1 - (ZMod.stdAddChar z).re := by
  by_cases hN1 : N = 1
  · subst hN1; rw [Subsingleton.elim z 0]; simp [torusEigenvalue1D_def]
  · have _ : Fact (1 < N) := ⟨by have := NeZero.pos N; omega⟩
    have hz : z = (((z.val : ℕ) : ℤ) : ZMod N) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    conv_rhs => rw [hz, ZMod.stdAddChar_coe, Int.cast_natCast]
    rw [show (2 * Real.pi * Complex.I * ((z.val : ℕ) : ℂ) / (N : ℂ)) =
        (((2 * Real.pi * (z.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, torusEigenvalue1D_def]

private lemma piDFT_finset_sum {d N : ℕ} [NeZero N] (s : Finset (Fin d))
    (F : Fin d → (Fin d → ZMod N) → ℂ) (m : Fin d → ZMod N) :
    ZMod.piDFT (∑ i ∈ s, F i) m = ∑ i ∈ s, ZMod.piDFT (F i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ZMod.piDFT_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma piDFT_sub {d N : ℕ} [NeZero N] (g₁ g₂ : (Fin d → ZMod N) → ℂ)
    (m : Fin d → ZMod N) :
    ZMod.piDFT (g₁ - g₂) m = ZMod.piDFT g₁ m - ZMod.piDFT g₂ m := by
  rw [sub_eq_add_neg, ZMod.piDFT_add, show -g₂ = (-1 : ℂ) • g₂ by ext x; simp, ZMod.piDFT_smul]
  simp [sub_eq_add_neg]

private lemma piDFT_neg_jumpGenerator (d N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (ψ : (Fin d → ZMod N) → ℝ) (m : Fin d → ZMod N) :
    ZMod.piDFT (fun x ↦ (-jumpGenerator (torusSrwRate d N) ψ x : ℂ)) m =
      ((torusEigenvalue d N m : ℝ) : ℂ) * ZMod.piDFT (fun x ↦ (ψ x : ℂ)) m := by
  let f : EuclideanSpace ℂ (Fin d → ZMod N) := WithLp.toLp 2 fun x ↦ (ψ x : ℂ)
  have hgen : (fun x : Fin d → ZMod N ↦ (-jumpGenerator (torusSrwRate d N) ψ x : ℂ)) =
      ∑ i : Fin d, (⇑f - (1 / 2 : ℂ) • (⇑(ZMod.piTranslate (-Pi.single i 1) f) +
        ⇑(ZMod.piTranslate (Pi.single i 1) f))) := by
    ext x
    rw [Finset.sum_apply, jumpGenerator_torusSrwRate_eq_sum_coord hN ψ x]
    push_cast
    simp_rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, ZMod.piTranslate_apply, f]
    have hplus : ∀ i : Fin d, x - -Pi.single i (1 : ZMod N) = Function.update x i (x i + 1) :=
      fun i ↦ by ext j; by_cases hji : j = i <;> simp [hji, sub_neg_eq_add]
    have hminus : ∀ i : Fin d, x - Pi.single i (1 : ZMod N) = Function.update x i (x i - 1) :=
      fun i ↦ by ext j; by_cases hji : j = i <;> simp [hji]
    simp_rw [hplus, hminus]
    rw [Finset.mul_sum (s := Finset.univ) (a := (1 / 2 : ℂ))
      (f := fun i : Fin d ↦ (ψ (Function.update x i (x i + 1)) : ℂ) +
        (ψ (Function.update x i (x i - 1)) : ℂ) - 2 * (ψ x : ℂ)),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hgen, piDFT_finset_sum, torusEigenvalue_def]; push_cast; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [piDFT_sub, ZMod.piDFT_smul, ZMod.piDFT_add, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    ZMod.piDFT_piTranslate, ZMod.piDFT_piTranslate]
  have hchar : (1 : ℂ) - (1 / 2 : ℂ) * (star (ZMod.piAddChar N m (-Pi.single i 1)) +
      star (ZMod.piAddChar N m (Pi.single i 1))) =
      ((torusEigenvalue1D N (m i).val : ℝ) : ℂ) := by
    have h1 : star (ZMod.piAddChar N m (-Pi.single i 1)) = ZMod.stdAddChar (m i) := by
      rw [ZMod.star_piAddChar, ZMod.piAddChar_apply, neg_dotProduct, dotProduct_neg, neg_neg,
        dotProduct_single, mul_one]
    have h2 : star (ZMod.piAddChar N m (Pi.single i 1)) = star (ZMod.stdAddChar (m i)) := by
      rw [ZMod.piAddChar_apply, dotProduct_single, mul_one]
    rw [h1, h2, RCLike.star_def, Complex.add_conj, torusEigenvalue1D_val_eq_one_sub_re]
    push_cast; ring
  rw [← hchar]; ring

private lemma jumpGenerator_torusSrwRate_two_eq_sum_coord (d : ℕ)
    (ψ : (Fin d → ZMod 2) → ℝ) (x : Fin d → ZMod 2) :
    jumpGenerator (torusSrwRate d 2) ψ x =
      (1 / 2 : ℝ) * ∑ i : Fin d, (ψ (Function.update x i (x i + 1)) - ψ x) := by
  rw [jumpGenerator_torusSrwRate_eq_sum_neighborFinset]
  congr 1
  have h1m1 : (-1 : ZMod 2) = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  let e : Fin d ≃ (discreteTorusGraph d 2).neighborFinset x :=
    (Equiv.ofBijective
      (fun i : Fin d ↦ (⟨Function.update x i (x i + 1),
        discreteTorusGraph_update_mem_neighborSet (by norm_num) x (i, true)⟩ :
        (discreteTorusGraph d 2).neighborSet x))
      ⟨fun i₁ i₂ h ↦ by
        have hval := congrArg Subtype.val h
        by_contra hne
        have hi := congrFun hval i₁
        simp only [Function.update_self, Function.update_of_ne hne, add_eq_left] at hi
        exact h10 hi,
       fun ⟨y, hy⟩ ↦ by
        rw [mem_neighborSet, discreteTorusGraph_adj] at hy
        rcases hy with ⟨i, s, hs, _, rfl⟩
        refine ⟨i, Subtype.ext ?_⟩
        change Function.update x i (x i + 1) = Function.update x i (x i + s)
        rcases hs with rfl | rfl <;> [rfl; rw [h1m1]]⟩).trans
      (Equiv.subtypeEquivRight fun _ ↦
        (mem_neighborSet _ _ _).trans (mem_neighborFinset _ _ _).symm)
  rw [← Finset.sum_attach ((discreteTorusGraph d 2).neighborFinset x)]
  exact (Fintype.sum_equiv e
    (fun i ↦ ψ (Function.update x i (x i + 1)) - ψ x)
    (fun y ↦ ψ y.1 - ψ x) fun _ ↦ rfl).symm

private lemma piDFT_neg_jumpGenerator_two (d : ℕ) (ψ : (Fin d → ZMod 2) → ℝ)
    (m : Fin d → ZMod 2) :
    ZMod.piDFT (fun x ↦ (-jumpGenerator (torusSrwRate d 2) ψ x : ℂ)) m =
      ((torusEigenvalue d 2 m / 2 : ℝ) : ℂ) * ZMod.piDFT (fun x ↦ (ψ x : ℂ)) m := by
  let f : EuclideanSpace ℂ (Fin d → ZMod 2) := WithLp.toLp 2 fun x ↦ (ψ x : ℂ)
  have h1m1 : (-1 : ZMod 2) = 1 := by decide
  have hgen : (fun x : Fin d → ZMod 2 ↦ (-jumpGenerator (torusSrwRate d 2) ψ x : ℂ)) =
      ∑ i : Fin d, ((1 / 2 : ℂ) • (⇑f - ⇑(ZMod.piTranslate (Pi.single i 1) f))) := by
    ext x
    rw [Finset.sum_apply, jumpGenerator_torusSrwRate_two_eq_sum_coord d ψ x]
    push_cast
    simp_rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ZMod.piTranslate_apply, f]
    have hstep : ∀ i : Fin d, x - Pi.single i (1 : ZMod 2) = Function.update x i (x i + 1) :=
      fun i ↦ by
        ext j
        by_cases hji : j = i
        · subst hji; simp [sub_eq_add_neg, h1m1]
        · simp [hji]
    simp_rw [hstep]
    rw [Finset.mul_sum (s := Finset.univ) (a := (1 / 2 : ℂ))
      (f := fun i : Fin d ↦ (ψ (Function.update x i (x i + 1)) : ℂ) - (ψ x : ℂ)),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hgen, piDFT_finset_sum, torusEigenvalue_def, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ZMod.piDFT_smul, Pi.smul_apply, smul_eq_mul, piDFT_sub, ZMod.piDFT_piTranslate]
  have hchar : (1 / 2 : ℂ) * (1 - star (ZMod.piAddChar 2 m (Pi.single i 1))) =
      ((torusEigenvalue1D 2 (m i).val : ℝ) : ℂ) / 2 := by
    have hneg1 : (-Pi.single i (1 : ZMod 2) : Fin d → ZMod 2) = Pi.single i 1 := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [h1m1]
      · simp [hji]
    have h1 : star (ZMod.piAddChar 2 m (Pi.single i 1)) = ZMod.stdAddChar (m i) := by
      rw [← hneg1, ZMod.star_piAddChar, ZMod.piAddChar_apply, neg_dotProduct, dotProduct_neg,
        neg_neg, dotProduct_single, mul_one]
    have h2 : star (ZMod.piAddChar 2 m (Pi.single i 1)) = star (ZMod.stdAddChar (m i)) := by
      rw [ZMod.piAddChar_apply, dotProduct_single, mul_one]
    have hre : star (ZMod.piAddChar 2 m (Pi.single i 1)) +
        star (ZMod.piAddChar 2 m (Pi.single i 1)) =
        2 * ((ZMod.stdAddChar (m i)).re : ℂ) := by
      rw [congrArg₂ (· + ·) h1 h2, RCLike.star_def, Complex.add_conj]
      push_cast; ring
    have hstar : star (ZMod.piAddChar 2 m (Pi.single i 1)) =
        ((ZMod.stdAddChar (m i)).re : ℂ) := by
      rw [← two_mul] at hre
      exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) hre
    rw [hstar, torusEigenvalue1D_val_eq_one_sub_re]
    push_cast; ring
  rw [← hchar]; ring

private lemma torusDirichletForm_two_eq_sum_piDFT (d : ℕ) (ψ : (Fin d → ZMod 2) → ℝ) :
    torusDirichletForm d 2 ψ = (1 / 2 : ℝ) * ((2 : ℝ) ^ d)⁻¹ ^ 2 * ∑ m : Fin d → ZMod 2,
      torusEigenvalue d 2 m * ‖ZMod.piDFT (fun x ↦ (ψ x : ℂ)) m‖ ^ 2 := by
  let f : EuclideanSpace ℂ (Fin d → ZMod 2) := WithLp.toLp 2 fun x ↦ (ψ x : ℂ)
  let g : EuclideanSpace ℂ (Fin d → ZMod 2) :=
    WithLp.toLp 2 fun x ↦ (-jumpGenerator (torusSrwRate d 2) ψ x : ℂ)
  have hinner : inner ℂ f g = ((∑ x : Fin d → ZMod 2,
      ψ x * (-jumpGenerator (torusSrwRate d 2) ψ x) : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [f, g, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul]
    push_cast; ring
  have hplanch := ZMod.inner_eq_inv_mul_sum_piDFT g f
  rw [Fintype.card_fin, Nat.cast_ofNat] at hplanch
  have hdir_c : ((torusDirichletForm d 2 ψ : ℝ) : ℂ) = ((2 : ℂ) ^ d)⁻¹ * inner ℂ f g := by
    rw [← torusDirichletForm_eq_neg_sum_mul_jumpGenerator, hinner]; push_cast; rfl
  have hrhs_c : ((2 : ℂ) ^ d)⁻¹ * (((2 : ℂ) ^ d)⁻¹ *
      ∑ m : Fin d → ZMod 2, ZMod.piDFT (⇑g) m * star (ZMod.piDFT (⇑f) m)) =
      (((1 / 2 : ℝ) * ((2 : ℝ) ^ d)⁻¹ ^ 2 * ∑ m : Fin d → ZMod 2,
        torusEigenvalue d 2 m * ‖ZMod.piDFT (⇑f) m‖ ^ 2 : ℝ) : ℂ) := by
    have hsum : ∑ m : Fin d → ZMod 2, ZMod.piDFT (⇑g) m * star (ZMod.piDFT (⇑f) m) =
        (1 / 2 : ℂ) * ∑ m : Fin d → ZMod 2,
          ((torusEigenvalue d 2 m * ‖ZMod.piDFT (⇑f) m‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change ZMod.piDFT (fun x ↦ (-jumpGenerator (torusSrwRate d 2) ψ x : ℂ)) m *
        star (ZMod.piDFT (⇑f) m) = _
      rw [piDFT_neg_jumpGenerator_two d ψ m, mul_assoc, RCLike.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hsum]; push_cast; ring
  exact Complex.ofReal_injective (by rw [hdir_c, hplanch, hrhs_c])

/-- Plancherel/DFT expansion of `torusDirichletForm d N ψ` for `3 ≤ N`. -/
theorem torusDirichletForm_eq_sum_piDFT (d N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (ψ : (Fin d → ZMod N) → ℝ) :
    torusDirichletForm d N ψ = ((N : ℝ) ^ d)⁻¹ ^ 2 * ∑ m : Fin d → ZMod N,
      torusEigenvalue d N m * ‖ZMod.piDFT (fun x ↦ (ψ x : ℂ)) m‖ ^ 2 := by
  let f : EuclideanSpace ℂ (Fin d → ZMod N) := WithLp.toLp 2 fun x ↦ (ψ x : ℂ)
  let g : EuclideanSpace ℂ (Fin d → ZMod N) :=
    WithLp.toLp 2 fun x ↦ (-jumpGenerator (torusSrwRate d N) ψ x : ℂ)
  have hinner : inner ℂ f g = ((∑ x : Fin d → ZMod N,
      ψ x * (-jumpGenerator (torusSrwRate d N) ψ x) : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [f, g, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul]
    push_cast; ring
  have hplanch := ZMod.inner_eq_inv_mul_sum_piDFT g f
  rw [Fintype.card_fin] at hplanch
  have hdir_c : ((torusDirichletForm d N ψ : ℝ) : ℂ) = ((N : ℂ) ^ d)⁻¹ * inner ℂ f g := by
    rw [← torusDirichletForm_eq_neg_sum_mul_jumpGenerator, hinner]; push_cast; rfl
  have hrhs_c : ((N : ℂ) ^ d)⁻¹ * (((N : ℂ) ^ d)⁻¹ *
      ∑ m : Fin d → ZMod N, ZMod.piDFT (⇑g) m * star (ZMod.piDFT (⇑f) m)) =
      ((((N : ℝ) ^ d)⁻¹ ^ 2 * ∑ m : Fin d → ZMod N,
        torusEigenvalue d N m * ‖ZMod.piDFT (⇑f) m‖ ^ 2 : ℝ) : ℂ) := by
    have hsum : ∑ m : Fin d → ZMod N, ZMod.piDFT (⇑g) m * star (ZMod.piDFT (⇑f) m) =
        ∑ m : Fin d → ZMod N, ((torusEigenvalue d N m * ‖ZMod.piDFT (⇑f) m‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change ZMod.piDFT (fun x ↦ (-jumpGenerator (torusSrwRate d N) ψ x : ℂ)) m *
        star (ZMod.piDFT (⇑f) m) = _
      rw [piDFT_neg_jumpGenerator d N hN ψ m, mul_assoc, RCLike.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [hsum]; push_cast; ring
  exact Complex.ofReal_injective (by rw [hdir_c, hplanch, hrhs_c])

private lemma l2Sq_eq_sum_piDFT (d N : ℕ) [NeZero N] {η : (Fin d → ZMod N) → ℝ}
    (hη : IsProbDist η) :
    ∑ x : Fin d → ZMod N, torusUniform d N x * (η x / torusUniform d N x - 1) ^ 2 =
      ((N : ℝ) ^ d)⁻¹ ^ 2 * ∑ m ∈ Finset.univ.erase (0 : Fin d → ZMod N),
        ‖ZMod.piDFT (fun x ↦ ((η x / torusUniform d N x : ℝ) : ℂ)) m‖ ^ 2 := by
  let ψ : (Fin d → ZMod N) → ℝ := fun x ↦ η x / torusUniform d N x
  let f : EuclideanSpace ℂ (Fin d → ZMod N) := WithLp.toLp 2 fun x ↦ (ψ x : ℂ)
  let h : EuclideanSpace ℂ (Fin d → ZMod N) := WithLp.toLp 2 fun x ↦ ((ψ x - 1 : ℝ) : ℂ)
  have hconst : ∀ m : Fin d → ZMod N,
      ZMod.piDFT (fun _ : Fin d → ZMod N ↦ (1 : ℂ)) m = if m = 0 then ((N : ℂ) ^ d) else 0 := by
    intro m; rw [ZMod.piDFT_apply]; simp_rw [mul_one, ZMod.star_piAddChar]
    have hm0 : ZMod.piAddChar (ι := Fin d) N (-m) = 0 ↔ m = 0 := by
      rw [← ZMod.piAddChar_zero_left N (ι := Fin d), (ZMod.piAddChar_injective N).eq_iff,
        neg_eq_zero]
    rw [AddChar.sum_eq_ite _]; simp only [hm0, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    split_ifs <;> simp
  have hf0 : ZMod.piDFT (⇑h) 0 = 0 := by
    rw [ZMod.piDFT_apply]; simp_rw [ZMod.piAddChar_zero_left, AddChar.zero_apply, star_one, one_mul]
    rw [← Complex.ofReal_sum]
    have hsum : ∑ x : Fin d → ZMod N, (ψ x - 1) = 0 := by
      simp only [ψ, torusUniform_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, div_inv_eq_mul,
        ← Finset.sum_mul, hη.sum_eq_one, one_mul, Nat.cast_pow]; ring
    rw [hsum, Complex.ofReal_zero]
  have hf_ne : ∀ {m : Fin d → ZMod N}, m ≠ 0 → ZMod.piDFT (⇑h) m = ZMod.piDFT (⇑f) m := by
    intro m hm
    have heq : (⇑h : (Fin d → ZMod N) → ℂ) = ⇑f + (-1 : ℂ) • fun _ ↦ (1 : ℂ) := by
      ext x; simp [h, f, sub_eq_add_neg]
    rw [heq, ZMod.piDFT_add, ZMod.piDFT_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hconst m,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hm, mul_zero, add_zero]
  have hplanch := ZMod.sum_norm_piDFT_sq_eq h
  rw [Fintype.card_fin, EuclideanSpace.norm_sq_eq] at hplanch
  have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) d
  have hlhs : (N : ℝ) ^ d * ∑ x : Fin d → ZMod N, ‖h x‖ ^ 2 =
      ((N : ℝ) ^ d) ^ 2 * ∑ x : Fin d → ZMod N, torusUniform d N x * (ψ x - 1) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [h, Complex.norm_real, Real.norm_eq_abs, sq_abs, torusUniform_apply]
    field_simp [hNd_pos.ne']
  have hrhs : ∑ m : Fin d → ZMod N, ‖ZMod.piDFT (⇑h) m‖ ^ 2 =
      ∑ m ∈ Finset.univ.erase (0 : Fin d → ZMod N), ‖ZMod.piDFT (⇑f) m‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d → ZMod N)), hf0, norm_zero,
      zero_pow (by norm_num), zero_add]
    exact Finset.sum_congr rfl fun m hm ↦ by rw [hf_ne (Finset.ne_of_mem_erase hm)]
  rw [hrhs, hlhs] at hplanch
  calc
    ∑ x : Fin d → ZMod N, torusUniform d N x * (ψ x - 1) ^ 2
      = ((N : ℝ) ^ d)⁻¹ ^ 2 * (((N : ℝ) ^ d) ^ 2 *
          ∑ x : Fin d → ZMod N, torusUniform d N x * (ψ x - 1) ^ 2) := by
        field_simp [hNd_pos.ne']
    _ = ((N : ℝ) ^ d)⁻¹ ^ 2 * ∑ m ∈ Finset.univ.erase (0 : Fin d → ZMod N),
          ‖ZMod.piDFT (⇑f) m‖ ^ 2 := by rw [← hplanch]

private lemma torusSpectralGap_two : torusSpectralGap 2 = 2 := by
  rw [torusSpectralGap_def, torusEigenvalue1D_def]
  have harg : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi := by push_cast; ring
  rw [harg, Real.cos_pi]; norm_num

private lemma l2Sq_le_torusDirichletForm_two (d : ℕ) {η : (Fin d → ZMod 2) → ℝ}
    (hη : IsProbDist η) :
    (1 : ℝ) *
        (∑ x : Fin d → ZMod 2, torusUniform d 2 x * (η x / torusUniform d 2 x - 1) ^ 2) ≤
      torusDirichletForm d 2 (fun x ↦ η x / torusUniform d 2 x) := by
  rw [l2Sq_eq_sum_piDFT d 2 hη, Nat.cast_ofNat, torusDirichletForm_two_eq_sum_piDFT d _,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d → ZMod 2)), torusEigenvalue_zero,
    zero_mul, zero_add]
  have hreassoc : (1 : ℝ) * (((2 : ℝ) ^ d)⁻¹ ^ 2 *
      ∑ m ∈ Finset.univ.erase (0 : Fin d → ZMod 2),
        ‖ZMod.piDFT (fun x ↦ ((η x / torusUniform d 2 x : ℝ) : ℂ)) m‖ ^ 2) =
      (1 / 2 : ℝ) * ((2 : ℝ) ^ d)⁻¹ ^ 2 * (torusSpectralGap 2 *
        ∑ m ∈ Finset.univ.erase (0 : Fin d → ZMod 2),
          ‖ZMod.piDFT (fun x ↦ ((η x / torusUniform d 2 x : ℝ) : ℂ)) m‖ ^ 2) := by
    rw [torusSpectralGap_two]; ring
  rw [hreassoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right
    (torusSpectralGap_le_torusEigenvalue (Finset.ne_of_mem_erase hm)) (sq_nonneg _)

/-- Discrete torus Poincaré inequality for `3 ≤ N` (`torusSpectralGap N` times the $L^2(\pi)$
variance is bounded by `torusDirichletForm`). -/
theorem torusSpectralGap_mul_l2Sq_le_torusDirichletForm (d N : ℕ) [NeZero N] (hN : 3 ≤ N)
    {η : (Fin d → ZMod N) → ℝ} (hη : IsProbDist η) :
    torusSpectralGap N *
        (∑ x : Fin d → ZMod N, torusUniform d N x * (η x / torusUniform d N x - 1) ^ 2) ≤
      torusDirichletForm d N (fun x ↦ η x / torusUniform d N x) := by
  rw [l2Sq_eq_sum_piDFT d N hη, torusDirichletForm_eq_sum_piDFT d N hN _,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d → ZMod N)), torusEigenvalue_zero,
    zero_mul, zero_add]
  have hreassoc : torusSpectralGap N * (((N : ℝ) ^ d)⁻¹ ^ 2 *
      ∑ m ∈ Finset.univ.erase (0 : Fin d → ZMod N),
        ‖ZMod.piDFT (fun x ↦ ((η x / torusUniform d N x : ℝ) : ℂ)) m‖ ^ 2) =
      ((N : ℝ) ^ d)⁻¹ ^ 2 * (torusSpectralGap N *
        ∑ m ∈ Finset.univ.erase (0 : Fin d → ZMod N),
          ‖ZMod.piDFT (fun x ↦ ((η x / torusUniform d N x : ℝ) : ℂ)) m‖ ^ 2) := by ring
  rw [hreassoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right
    (torusSpectralGap_le_torusEigenvalue (Finset.ne_of_mem_erase hm)) (sq_nonneg _)

private lemma avgLpMoment_two_le_exp_neg_of_poincare (d N : ℕ) [NeZero N] {γ : ℝ}
    (hpoinc_pt : ∀ {η : (Fin d → ZMod N) → ℝ}, IsProbDist η →
      γ * (∑ x : Fin d → ZMod N, torusUniform d N x * (η x / torusUniform d N x - 1) ^ 2) ≤
        torusDirichletForm d N (fun x ↦ η x / torusUniform d N x))
    {ξ : (Fin d → ZMod N) → ℝ} (hξ : IsProbDist ξ) {t : ℝ} (ht : 0 ≤ t) :
    avgLpMoment d N 2 ξ t ≤ avgLpMoment d N 2 ξ 0 * Real.exp (-γ * t) := by
  let V : ℝ → ℝ := fun s ↦ avgLpMoment d N 2 ξ s
  let W : ℝ → ℝ := fun s ↦ V s * Real.exp (γ * s)
  have hpoinc : ∀ s : ℝ, γ * V s ≤ ∫ ω, torusDirichletForm d N
      (fun x ↦ etaProcess d N ξ s ω x / torusUniform d N x) ∂avgEnvLaw d N := fun s ↦ by
    have hint_l2 : Integrable (fun ω ↦ ∑ x : Fin d → ZMod N,
        torusUniform d N x * (etaProcess d N ξ s ω x / torusUniform d N x - 1) ^ 2)
        (avgEnvLaw d N) :=
      integrable_finsetSum Finset.univ fun x _ ↦ by
        have h := (integrable_abs_sub_rpow_etaProcess d N (by norm_num : (0 : ℝ) ≤ 2) ξ s
          (fun _ ↦ 1) x).const_mul (torusUniform d N x)
        simpa only [Real.rpow_two, sq_abs] using h
    have hint_dir : Integrable (fun ω ↦ torusDirichletForm d N
        (fun x ↦ etaProcess d N ξ s ω x / torusUniform d N x)) (avgEnvLaw d N) := by
      simp_rw [etaProcess_def]
      exact integrable_comp_etaTransition d N (continuous_torusDirichletForm_etaProcess d N ξ) 0 s
    have hV_eq : γ * V s = ∫ ω, γ * ∑ x : Fin d → ZMod N,
        torusUniform d N x * (etaProcess d N ξ s ω x / torusUniform d N x - 1) ^ 2
        ∂avgEnvLaw d N := by
      dsimp only [V]; rw [integral_const_mul, avgLpMoment_two_eq_integral]
    rw [hV_eq]
    exact integral_mono (hint_l2.const_mul _) hint_dir fun ω ↦
      hpoinc_pt (isProbDist_etaProcess d N hξ s ω)
  have hW_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt W
        ((-∫ ω, torusDirichletForm d N
            (fun x ↦ etaProcess d N ξ s ω x / torusUniform d N x) ∂avgEnvLaw d N +
          γ * V s) * Real.exp (γ * s)) (Set.Ici 0) s :=
    fun s hs ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ γ * r) γ s := by
        simpa using (hasDerivAt_id' s).const_mul γ
      have hexp : HasDerivWithinAt (fun r ↦ Real.exp (γ * r))
          (Real.exp (γ * s) * γ) (Set.Ici 0) s :=
        hlin.exp.hasDerivWithinAt
      exact ((hasDerivWithinAt_avgLpMoment_two d N ξ hs).mul hexp).congr_deriv (by ring)
  have hW_anti : AntitoneOn W (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs ↦ (hW_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hW_deriv s (interior_subset hs)).mono interior_subset)
      (fun s _ ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith [hpoinc s]) (Real.exp_nonneg _))
  have hle : W t ≤ W 0 := hW_anti (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [W, mul_zero, Real.exp_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (-γ * t))
  rw [mul_assoc, ← Real.exp_add, show γ * t + -γ * t = 0 by ring, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Exponential $L^2(\pi)$ contraction at rate `torusSpectralGap N` for `3 ≤ N` (`0 ≤ t`). -/
theorem avgLpMoment_two_le_exp_neg_torusSpectralGap (d N : ℕ) [NeZero N] (hN : 3 ≤ N)
    {ξ : (Fin d → ZMod N) → ℝ} (hξ : IsProbDist ξ) {t : ℝ} (ht : 0 ≤ t) :
    avgLpMoment d N 2 ξ t ≤
      avgLpMoment d N 2 ξ 0 * Real.exp (-torusSpectralGap N * t) :=
  avgLpMoment_two_le_exp_neg_of_poincare d N
    (torusSpectralGap_mul_l2Sq_le_torusDirichletForm d N hN) hξ ht

private lemma avgLpMoment_two_le_exp_neg_two (d : ℕ) {ξ : (Fin d → ZMod 2) → ℝ}
    (hξ : IsProbDist ξ) {t : ℝ} (ht : 0 ≤ t) :
    avgLpMoment d 2 2 ξ t ≤ avgLpMoment d 2 2 ξ 0 * Real.exp (-t) := by
  have h := avgLpMoment_two_le_exp_neg_of_poincare d 2 (l2Sq_le_torusDirichletForm_two d) hξ ht
  rwa [neg_mul, one_mul] at h

private def torusDecayRate (N : ℕ) : ℝ := if N = 2 then 1 else torusSpectralGap N

private lemma torusDecayRate_pos {N : ℕ} (hN : 2 ≤ N) : 0 < torusDecayRate N := by
  unfold torusDecayRate
  split_ifs
  · exact zero_lt_one
  · exact torusSpectralGap_pos hN

private lemma avgLpMoment_two_le_exp_neg_of_two_le (d N : ℕ) [NeZero N] (hN : 2 ≤ N)
    {ξ : (Fin d → ZMod N) → ℝ} (hξ : IsProbDist ξ) {t : ℝ} (ht : 0 ≤ t) :
    avgLpMoment d N 2 ξ t ≤
      avgLpMoment d N 2 ξ 0 * Real.exp (-torusDecayRate N * t) := by
  by_cases hN2 : N = 2
  · subst hN2
    simp only [torusDecayRate, ↓reduceIte, neg_mul, one_mul]
    exact avgLpMoment_two_le_exp_neg_two d hξ ht
  · simp only [torusDecayRate, hN2, ↓reduceIte]
    exact avgLpMoment_two_le_exp_neg_torusSpectralGap d N (by omega) hξ ht

private lemma isProbDist_eq_torusUniform_one (d : ℕ) {ξ : (Fin d → ZMod 1) → ℝ}
    (hξ : IsProbDist ξ) : ξ = torusUniform d 1 := by
  ext x
  have h1 : ξ x = 1 := by
    have hsum := hξ.sum_eq_one
    rw [Finset.sum_eq_single x (fun y _ hy ↦ absurd (Subsingleton.elim y x) hy)
      (fun hx ↦ absurd (Finset.mem_univ x) hx)] at hsum
    exact hsum
  simp [torusUniform_apply, h1]

private lemma avgLpMoment_one_two_eq_zero (d : ℕ) {ξ : (Fin d → ZMod 1) → ℝ}
    (hξ : IsProbDist ξ) (t : ℝ) : avgLpMoment d 1 2 ξ t = 0 := by
  rw [isProbDist_eq_torusUniform_one d hξ, avgLpMoment_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have h0 : ∀ ω, |etaProcess d 1 (torusUniform d 1) t ω x / torusUniform d 1 x - 1| ^ (2 : ℝ) =
      0 := fun ω ↦ by
    rw [etaProcess_torusUniform, div_self (torusUniform_ne_zero x), sub_self, abs_zero]
    exact Real.zero_rpow (by norm_num)
  simp only [h0, integral_zero, mul_zero]

private lemma tendsto_avgLpMoment_two_atTop_zero_of_two_le (d N : ℕ) [NeZero N] (hN : 2 ≤ N)
    {ξ : (Fin d → ZMod N) → ℝ} (hξ : IsProbDist ξ) :
    Filter.Tendsto (fun t ↦ avgLpMoment d N 2 ξ t) Filter.atTop (nhds 0) := by
  have hgap : 0 < torusDecayRate N := torusDecayRate_pos hN
  have hlin : Filter.Tendsto (fun t : ℝ ↦ torusDecayRate N * t) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b / torusDecayRate N, fun t ht ↦ by
      have := mul_le_mul_of_nonneg_left ht hgap.le; rwa [mul_div_cancel₀ _ hgap.ne'] at this⟩
  have hexp0 : Filter.Tendsto (fun t ↦ avgLpMoment d N 2 ξ 0 * Real.exp (-torusDecayRate N * t))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-torusDecayRate N * t))
        Filter.atTop (nhds 0) :=
      (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hlin)).congr
        fun t ↦ by simp [neg_mul]
    simpa using h0.const_mul (avgLpMoment d N 2 ξ 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
    (Filter.Eventually.of_forall fun t ↦ avgLpMoment_nonneg d N 2 ξ t) ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  exact avgLpMoment_two_le_exp_neg_of_two_le d N hN hξ ht

/-- Qualitative long-time $L^2(\pi)$ convergence $\mathbb{E}[\|\eta_t^\xi / \pi - 1\|_2^2] \to 0$
(`eq:conv-qualitative`, `main.tex` line 178) for all `N ≥ 1`. -/
theorem tendsto_avgLpMoment_two_atTop_zero (d N : ℕ) [NeZero N]
    {ξ : (Fin d → ZMod N) → ℝ} (hξ : IsProbDist ξ) :
    Filter.Tendsto (fun t ↦ avgLpMoment d N 2 ξ t) Filter.atTop (nhds 0) := by
  by_cases hN1 : N = 1
  · subst hN1
    simp_rw [avgLpMoment_one_two_eq_zero d hξ]
    exact tendsto_const_nhds
  · exact tendsto_avgLpMoment_two_atTop_zero_of_two_le d N (by have := NeZero.pos N; omega) hξ

/-- Integrability on `(t, ∞)` of the mean Dirichlet form along `etaProcess` (`3 ≤ N`, `0 ≤ t`). -/
theorem integrableOn_Ioi_integral_torusDirichletForm (d N : ℕ) [NeZero N] (hN : 3 ≤ N)
    {ξ : (Fin d → ZMod N) → ℝ} (hξ : IsProbDist ξ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ ∫ ω, torusDirichletForm d N
      (fun x ↦ etaProcess d N ξ s ω x / torusUniform d N x) ∂avgEnvLaw d N) (Set.Ioi t) :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
    (g := fun s ↦ -avgLpMoment d N 2 ξ s)
    (((hasDerivWithinAt_avgLpMoment_two d N ξ ht).neg.mono
      (Set.Ici_subset_Ici.mpr ht)).continuousWithinAt)
    (fun s hs ↦ ((hasDerivAt_avgLpMoment_two d N ξ (lt_of_le_of_lt ht hs)).neg).congr_deriv
      (neg_neg _))
    (fun _ _ ↦ integral_nonneg fun _ ↦ torusDirichletForm_nonneg d N _)
    (by simpa using (tendsto_avgLpMoment_two_atTop_zero_of_two_le d N (by omega) hξ).neg)

/-- Improper integral dissipation identity on `(t, ∞)` (`3 ≤ N`, `0 ≤ t`, `main.tex` line 357):
`avgLpMoment d N 2 ξ t = ∫ s in Set.Ioi t, ∫ ω, torusDirichletForm ...`. -/
theorem avgLpMoment_two_eq_integral_Ioi_dirichlet (d N : ℕ) [NeZero N] (hN : 3 ≤ N)
    {ξ : (Fin d → ZMod N) → ℝ} (hξ : IsProbDist ξ) {t : ℝ} (ht : 0 ≤ t) :
    avgLpMoment d N 2 ξ t = ∫ s in Set.Ioi t, ∫ ω, torusDirichletForm d N
      (fun x ↦ etaProcess d N ξ s ω x / torusUniform d N x) ∂avgEnvLaw d N := by
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
    (g := fun s ↦ -avgLpMoment d N 2 ξ s) (a := t) (l := 0)
    (((hasDerivWithinAt_avgLpMoment_two d N ξ ht).neg.mono
      (Set.Ici_subset_Ici.mpr ht)).continuousWithinAt)
    (fun s hs ↦ ((hasDerivAt_avgLpMoment_two d N ξ (lt_of_le_of_lt ht hs)).neg).congr_deriv
      (neg_neg _))
    (fun _ _ ↦ integral_nonneg fun _ ↦ torusDirichletForm_nonneg d N _)
    (by simpa using (tendsto_avgLpMoment_two_atTop_zero_of_two_le d N (by omega) hξ).neg)
  simpa using hint.symm

/-- Almost-sure long-time convergence $\eta_t^\xi \to \pi$ as $t \to \infty$
(`eq:conv-qualitative`, `main.tex` lines 177–179) for all `N ≥ 1` and any `ξ` with
`IsProbDist ξ`. -/
theorem ae_tendsto_etaProcess_atTop (d N : ℕ) [NeZero N]
    {ξ : (Fin d → ZMod N) → ℝ} (hξ : IsProbDist ξ) :
    ∀ᵐ ω ∂avgEnvLaw d N,
      Filter.Tendsto (fun t : ℝ ↦ etaProcess d N ξ t ω) Filter.atTop (nhds (torusUniform d N)) := by
  by_cases hN1 : N = 1
  · subst hN1
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    simp_rw [isProbDist_eq_torusUniform_one d hξ, etaProcess_torusUniform]
    exact tendsto_const_nhds
  have hN2 : 2 ≤ N := by have := NeZero.pos N; omega
  let V : AvgEnv d N → ℝ → ℝ := fun ω t ↦ ∑ x : Fin d → ZMod N,
    torusUniform d N x * (etaProcess d N ξ t ω x / torusUniform d N x - 1) ^ 2
  have hV_nn : ∀ ω t, 0 ≤ V ω t := fun _ _ ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (torusUniform_pos x).le (sq_nonneg _)
  have hV_meas : ∀ n : ℕ, Measurable (fun ω ↦ V ω (n : ℝ)) := fun _ ↦
    Finset.measurable_fun_sum Finset.univ fun x _ ↦ by
      simp_rw [etaProcess_def]
      exact (Continuous.measurable (f := fun M : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ ↦
        torusUniform d N x * ((ξ ᵥ* M) x / torusUniform d N x - 1) ^ 2)
        (by simp only [Matrix.vecMul, dotProduct]; fun_prop)).comp
        (measurable_etaTransition d N 0 _)
  have hV_int : ∀ n : ℕ, Integrable (fun ω ↦ V ω (n : ℝ)) (avgEnvLaw d N) := fun n ↦
    integrable_finsetSum Finset.univ fun x _ ↦ by
      have h := (integrable_abs_sub_rpow_etaProcess d N (by norm_num : (0 : ℝ) ≤ 2) ξ (n : ℝ)
        (fun _ ↦ 1) x).const_mul (torusUniform d N x)
      simpa only [Real.rpow_two, sq_abs] using h
  have hgap : 0 < torusDecayRate N := torusDecayRate_pos hN2
  let r : ℝ := Real.exp (-torusDecayRate N)
  have hr_nn : 0 ≤ r := Real.exp_nonneg _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let S : ℕ → AvgEnv d N → ENNReal := fun M ω ↦
    ∑ n ∈ Finset.range M, ENNReal.ofReal (V ω (n : ℝ))
  have hS_meas : ∀ M : ℕ, Measurable (S M) := fun M ↦
    Finset.measurable_sum (Finset.range M) fun n _ ↦ (hV_meas n).ennreal_ofReal
  have hS_mono : Monotone S := fun M₁ M₂ hM ω ↦
    Finset.sum_le_sum_of_subset (Finset.range_mono hM)
  let B_sum : ENNReal := ENNReal.ofReal (avgLpMoment d N 2 ξ 0 / (1 - r))
  have hS_lint : ∀ M : ℕ, (∫⁻ ω, S M ω ∂avgEnvLaw d N) ≤ B_sum := fun M ↦ by
    have hsplit : (∫⁻ ω, S M ω ∂avgEnvLaw d N) =
        ∑ n ∈ Finset.range M, ∫⁻ ω, ENNReal.ofReal (V ω (n : ℝ)) ∂avgEnvLaw d N := by
      induction M with
      | zero => simp [S]
      | succ M ih =>
        have hstep : S (M + 1) = fun ω ↦ S M ω + ENNReal.ofReal (V ω (M : ℝ)) := by
          ext ω; simp [S, Finset.sum_range_succ]
        rw [hstep, lintegral_add_left (hS_meas M), ih, Finset.sum_range_succ]
    rw [hsplit]
    have hterm : ∀ n ∈ Finset.range M,
        (∫⁻ ω, ENNReal.ofReal (V ω (n : ℝ)) ∂avgEnvLaw d N) ≤
          ENNReal.ofReal (avgLpMoment d N 2 ξ 0 * r ^ n) := fun n _ ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hV_int n) (ae_of_all _ fun ω ↦ hV_nn ω n),
        ← avgLpMoment_two_eq_integral]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle := avgLpMoment_two_le_exp_neg_of_two_le d N hN2 hξ (Nat.cast_nonneg n)
      have hpow : Real.exp (-torusDecayRate N * (n : ℝ)) = r ^ n := by
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      rwa [hpow] at hle
    calc
      ∑ n ∈ Finset.range M, ∫⁻ ω, ENNReal.ofReal (V ω (n : ℝ)) ∂avgEnvLaw d N
        ≤ ∑ n ∈ Finset.range M, ENNReal.ofReal (avgLpMoment d N 2 ξ 0 * r ^ n) :=
            Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (∑ n ∈ Finset.range M, avgLpMoment d N 2 ξ 0 * r ^ n) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦
              mul_nonneg (avgLpMoment_nonneg d N 2 ξ 0) (pow_nonneg hr_nn n)]
      _ ≤ B_sum := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (sum_le_hasSum (Finset.range M) (fun n _ ↦ pow_nonneg hr_nn n)
                (hasSum_geometric_of_lt_one hr_nn hr_lt1))
              (avgLpMoment_nonneg d N 2 ξ 0)
  have hsup_lint : (∫⁻ ω, ⨆ M : ℕ, S M ω ∂avgEnvLaw d N) < ⊤ := by
    rw [lintegral_iSup hS_meas hS_mono]
    exact lt_of_le_of_lt (iSup_le hS_lint) ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.iSup hS_meas) hsup_lint.ne] with ω hω_fin
  have hsum_ω : Summable (fun n : ℕ ↦ V ω (n : ℝ)) := by
    refine summable_of_sum_range_le (fun n ↦ hV_nn ω n)
      (c := (⨆ M : ℕ, S M ω).toReal) fun M ↦ ?_
    have hle_enn : ENNReal.ofReal (∑ n ∈ Finset.range M, V ω (n : ℝ)) ≤ ⨆ K : ℕ, S K ω := by
      have heq : ENNReal.ofReal (∑ n ∈ Finset.range M, V ω (n : ℝ)) = S M ω := by
        dsimp only [S]
        exact ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hV_nn ω n
      exact heq.trans_le (le_iSup (fun K ↦ S K ω) M)
    have hnonneg : 0 ≤ ∑ n ∈ Finset.range M, V ω (n : ℝ) :=
      Finset.sum_nonneg fun n _ ↦ hV_nn ω n
    calc
      ∑ n ∈ Finset.range M, V ω (n : ℝ)
        = (ENNReal.ofReal (∑ n ∈ Finset.range M, V ω (n : ℝ))).toReal :=
            (ENNReal.toReal_ofReal hnonneg).symm
      _ ≤ (⨆ K : ℕ, S K ω).toReal := ENNReal.toReal_mono hω_fin.ne hle_enn
  have hlim_nat : Filter.Tendsto (fun n : ℕ ↦ V ω (n : ℝ)) Filter.atTop (nhds 0) :=
    hsum_ω.tendsto_atTop_zero
  have hfloor_top : Filter.Tendsto (fun t : ℝ ↦ Nat.floor t) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun K ↦
      (Filter.eventually_ge_atTop (K : ℝ)).mono fun _ ht ↦ Nat.le_floor ht
  have hlim_V : Filter.Tendsto (fun t : ℝ ↦ V ω t) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hlim_nat.comp hfloor_top)
      (Filter.Eventually.of_forall fun t ↦ hV_nn ω t) ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact l2Sq_etaProcess_antitoneOn d N ξ ω (Nat.cast_nonneg _) ht (Nat.floor_le ht)
  rw [tendsto_pi_nhds]
  intro x
  have hπx : 0 < torusUniform d N x := torusUniform_pos x
  have hcoord_le : ∀ t : ℝ, (etaProcess d N ξ t ω x - torusUniform d N x) ^ 2 ≤
      torusUniform d N x * V ω t := fun t ↦ by
    have hmem : torusUniform d N x * (etaProcess d N ξ t ω x / torusUniform d N x - 1) ^ 2 ≤
      V ω t :=
      Finset.single_le_sum
        (f := fun y ↦ torusUniform d N y * (etaProcess d N ξ t ω y / torusUniform d N y - 1) ^ 2)
        (fun y _ ↦ mul_nonneg (torusUniform_pos y).le (sq_nonneg _)) (Finset.mem_univ x)
    have hid : (etaProcess d N ξ t ω x - torusUniform d N x) ^ 2 =
        torusUniform d N x * (torusUniform d N x *
          (etaProcess d N ξ t ω x / torusUniform d N x - 1) ^ 2) := by
      field_simp [hπx.ne']
    rw [hid]
    exact mul_le_mul_of_nonneg_left hmem hπx.le
  have hsq0 : Filter.Tendsto (fun t : ℝ ↦ (etaProcess d N ξ t ω x - torusUniform d N x) ^ 2)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hlim_V.const_mul (torusUniform d N x))
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall hcoord_le)
  have habs0 : Filter.Tendsto (fun t : ℝ ↦ |etaProcess d N ξ t ω x - torusUniform d N x|)
      Filter.atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq0
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h
  rw [Metric.tendsto_nhds] at habs0 ⊢
  intro ε hε
  filter_upwards [habs0 ε hε] with t ht
  simpa [Real.dist_eq] using ht

end Papers.arxiv_2311_14176
end

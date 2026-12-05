module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago M. P. de Abreu, Ricardo Miranda
   Martins, "Sharp estimates for the number of limit cycles in discontinuous generalized
   Li\'enard equations", arXiv:2307.09599, https://arxiv.org/abs/2307.09599. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09599.RegularizedAveraging
public import Papers.arxiv_2307_09599.RegularizedLienard

import PaperLib.Dynamics.FixedPoints.RealDegree
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2307_09599.LiftHelpers
import Papers.arxiv_2307_09599.TwoZoneFlow
import Papers.arxiv_2307_09599.TwoZoneUniqueness

/-!
# Regularized Limit-Cycle Existence, Lifting, and Center-Circle Bifurcation

Establishes the dynamical bridge between simple positive zeros of $F_{0,w}(r)$ and isolated
regularized limit cycles of the Sotomayor–Teixeira regularized generalized Liénard system
`\eqref{miranda-syst2}` (`main.tex:90-102`):
1. Existence and local uniqueness of $2\pi$-periodic regularized radial solutions near simple zeros
   of $F_{0,w}(r)$ via 1D Brouwer degree homotopy invariance and `RegularizedLienard`.
2. Everywhere-$C^1$ forward and reverse orbit lifts between `IsRegularizedRadialSol` and
   `IsRegularizedPeriodicOrbit`, yielding isolated `IsRegularizedLimitCycle`s and
   `RegularizedBifurcatesFromCenterCircle` families.

## Main declarations

* `Papers.«arxiv-2307.09599».regularized_simple_root_radial_exists`
* `Papers.«arxiv-2307.09599».lift_regularizedRadialSol_to_periodicOrbit`
* `Papers.«arxiv-2307.09599».regPeriodicOrbit_in_annulus_eq_radial_range`
* `Papers.«arxiv-2307.09599».lifting_regularizedRadialSol_to_limitCycle`
* `Papers.«arxiv-2307.09599».regularized_bifurcatesFromCenterCircle_of_simple_root`
* `Papers.«arxiv-2307.09599».regularized_bifurcatesFromCenterCircle_of_forall_simple_roots`

## Source correspondence

* `main.tex` (`arXiv:2307.09599`), `\eqref{miranda-syst2}` and
  Theorem 1 `\label{martins-mereu}` (`main.tex:90-102`).

## Formalization notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Polynomial Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2307_09599

/-! ### 1. Existence and Local Uniqueness of Regularized Radial Solutions -/

private lemma regAvgFunc_twoZone_eq (f g : ℝ[X]) {w : ℝ} (hw : 0 < w) (z : ℝ) :
    (1 / (2 * Real.pi)) *
      ((∫ θ in (0 : ℝ)..Real.pi, regularizedAvgIntegrand f g w z θ) +
        (∫ θ in Real.pi..(2 * Real.pi), regularizedAvgIntegrand f g w z θ)) =
      regularizedAveragedFunc f g w z := by
  have hc : Continuous (fun θ ↦ regularizedAvgIntegrand f g w z θ) := by
    simp_rw [regularizedAvgIntegrand_apply]
    exact Real.continuous_sin.mul
      ((reg_continuous_perturbation f g hw).comp (continuous_const.prodMk continuous_id))
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), regularizedAveragedFunc_def]

private lemma reg_poincare_existence {f g : ℝ[X]} {w a δmax ε₁ MA MdA KR : ℝ}
    (hw : 0 < w) (hδmax : 0 < δmax) (hrmin : 0 < a - δmax)
    (hε₁ : 0 < ε₁) (hMA : 0 ≤ MA) (hMdA : 0 ≤ MdA) (hKR : 0 ≤ KR)
    (hMA_bd : ∀ r θ : ℝ, r ∈ Set.Icc (a - δmax) (a + δmax) →
      |regularizedPerturbation f g w r θ| ≤ MA)
    (hMdA_lip : ∀ θ : ℝ, ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax),
      |regularizedPerturbation f g w r₁ θ - regularizedPerturbation f g w r₂ θ| ≤ MdA * |r₁ - r₂|)
    (hang_bd : ∀ ε r θ : ℝ, |ε| < ε₁ → r ∈ Set.Icc (a - δmax) (a + δmax) →
      regularizedAngularRHS f g w ε r θ ≤ -1 / 2 ∧
        1 / 2 ≤ -regularizedAngularRHS f g w ε r θ ∧
        -regularizedAngularRHS f g w ε r θ ≤ 1 + (ε₁ / (a - δmax)) * MA ∧
        (a - δmax) / 2 ≤ r + ε * Real.cos θ * regularizedPerturbation f g w r θ ∧
        r + ε * Real.cos θ * regularizedPerturbation f g w r θ ≠ 0)
    (hR_lip : ∀ ε θ, |ε| < ε₁ → ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax),
      |regularizedRemainder f g w ε r₁ θ - regularizedRemainder f g w ε r₂ θ| ≤ KR * |r₁ - r₂|)
    {f' : ℝ} (hfa : regularizedAveragedFunc f g w a = 0)
    (hd : HasDerivAt (regularizedAveragedFunc f g w) f' a) (hf' : f' ≠ 0)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ < δmax / 2) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      ∃ ρ : ℝ → ℝ, IsRegularizedRadialSol f g w ε ρ ∧
        |ρ 0 - a| < δ ∧ ∀ θ : ℝ, ρ θ ∈ Set.Ioo (a - δ) (a + δ) := by
  let τ : ℝ := Real.pi; let T : ℝ := 2 * Real.pi
  have hτ : 0 < τ := Real.pi_pos
  have hτT : τ < T := by dsimp [τ, T]; linarith [Real.pi_pos]
  have hT : 0 < T := hτ.trans hτT
  let G : ℝ → ℝ → ℝ → ℝ := fun ε θ r ↦ regularizedThetaReparamRHS f g w ε r θ
  let F : ℝ → ℝ → ℝ := fun θ r ↦ regularizedAvgIntegrand f g w r θ
  let R : ℝ → ℝ → ℝ → ℝ := fun ε θ r ↦ regularizedRemainder f g w ε r θ
  let MR : ℝ := MA ^ 2 / ((a - δmax) / 2)
  have hMR_nn : 0 ≤ MR := by positivity
  let CG : ℝ := MA + ε₁ * MR
  let KG : ℝ := MdA + ε₁ * KR
  have hCG_nn : 0 ≤ CG := by positivity
  have hKG_nn : 0 ≤ KG := by positivity
  have hG_eq : ∀ ε θ r, |ε| < ε₁ → θ ∈ Set.Icc 0 T → r ∈ Set.Icc (a - δmax) (a + δmax) →
      G ε θ r = ε * F θ r + ε ^ 2 * R ε θ r := fun ε θ r hε _ hr ↦
    regularizedThetaReparamRHS_eq_firstOrder_add_remainder
      (hrmin.trans_le hr.1).ne' (hang_bd ε r θ hε hr).2.2.2.2
  have hG_cont : ∀ ε, |ε| < ε₁ →
      ContinuousOn (fun p : ℝ × ℝ ↦ G ε p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)) :=
    fun ε hε ↦ (reg_continuousOn_thetaReparamRHS hw hrmin fun r hr θ ↦ by
      linarith [(hang_bd ε r θ hε hr).1]).comp (continuousOn_snd.prodMk continuousOn_fst)
      fun p hp ↦ ⟨hp.2, Set.mem_univ _⟩
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)) := by
    refine Continuous.continuousOn ?_
    simp_rw [F, regularizedAvgIntegrand_apply]
    exact (Real.continuous_sin.comp continuous_fst).mul
      ((reg_continuous_perturbation f g hw).comp (continuous_snd.prodMk continuous_fst))
  have hF_bd : ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc (a - δmax) (a + δmax), |F θ r| ≤ MA :=
    fun θ _ r hr ↦ by
      dsimp [F]
      rw [regularizedAvgIntegrand_apply, abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one θ) (hMA_bd r θ hr) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)
  have hR_bd : ∀ ε θ r, |ε| < ε₁ → θ ∈ Set.Icc 0 T → r ∈ Set.Icc (a - δmax) (a + δmax) →
      |R ε θ r| ≤ MR := fun ε θ r hε _ hr ↦
    regularizedRemainder_bound hrmin hMA_bd (fun r' hr' θ' ↦ (hang_bd ε r' θ' hε hr').2.2.2.1) hr
  have hF_lip : ∀ θ ∈ Set.Icc 0 T, ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax), |F θ r₁ - F θ r₂| ≤ MdA * |r₁ - r₂| :=
    fun θ _ r₁ hr₁ r₂ hr₂ ↦ by
      dsimp [F]
      rw [regularizedAvgIntegrand_apply, regularizedAvgIntegrand_apply, ← mul_sub, abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one θ) (hMdA_lip θ r₁ hr₁ r₂ hr₂) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)
  have hG_norm : ∀ {ε θ r}, |ε| < ε₁ → θ ∈ Set.Icc 0 T →
      r ∈ Set.Icc (a - δmax) (a + δmax) → |G ε θ r| ≤ |ε| * CG :=
    fun hε hθ hr ↦ twoZone_G_norm_le hε₁ hG_eq hF_bd hR_bd hε hθ hr
  have hG_lip : ∀ {ε θ}, |ε| < ε₁ → θ ∈ Set.Icc 0 T →
      LipschitzOnWith (Real.toNNReal (|ε| * KG)) (G ε θ) (Set.Icc (a - δmax) (a + δmax)) :=
    fun hε hθ ↦ twoZone_G_lip hε₁ hMdA hKR hG_eq hF_lip (fun ε' θ' hε' _ ↦ hR_lip ε' θ' hε') hε hθ
  let F₀ : ℝ → ℝ := regularizedAveragedFunc f g w
  have hF₀_cont : Continuous F₀ := continuous_regularizedAveragedFunc f g hw
  have hnhds : Set.Ioo (a - δmax) (a + δmax) ∈ nhds a :=
    Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨r₀, hr₀_pos, hcl_sub, _, huniq₀, _⟩ :=
    Dynamics.exists_Ioo_subset_and_brouwerDegree_ne_zero_of_hasDerivAt
      hnhds hF₀_cont.continuousOn hfa hd hf'
  rw [closure_Ioo (by linarith)] at hcl_sub huniq₀
  let r : ℝ := min r₀ (δ / 2)
  have hr_pos : 0 < r := lt_min hr₀_pos (half_pos hδ_pos)
  have hr_r₀ : r ≤ r₀ := min_le_left _ _
  have hr_half : r ≤ δ / 2 := min_le_right _ _
  have hr_dmax : r < δmax / 2 := (hr_half.trans (half_lt_self hδ_pos).le).trans_lt hδ_half
  have hdeg₀ : Dynamics.brouwerDegree1D F₀ (Set.Ioo (a - r) (a + r)) 0 ≠ 0 :=
    Dynamics.brouwerDegree_Ioo_ne_zero_of_hasDerivAt ⟨by linarith, by linarith⟩
      hF₀_cont.continuousOn hfa
      (fun z hz ↦ huniq₀ z ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩) hd hf'
  let m₀ := min |F₀ (a - r)| |F₀ (a + r)|
  have hm₀_pos : 0 < m₀ := lt_min
    (abs_pos.mpr (huniq₀ (a - r) ⟨⟨by linarith, by linarith⟩, by simp [hr_pos.ne']⟩))
    (abs_pos.mpr (huniq₀ (a + r) ⟨⟨by linarith, by linarith⟩, by simp [hr_pos.ne']⟩))
  let Cerr : ℝ := 2 * MdA * CG * T + MR
  have hCerr_nn : 0 ≤ Cerr := by positivity
  let ε₀ := min ε₁ (min (δmax / (4 * (CG * T + 1)))
    (min (m₀ / (2 * (Cerr + 1))) (δ / (4 * (CG * T + 1)))))
  refine ⟨ε₀, lt_min hε₁ (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
    fun ε hε_ne hε ↦ ?_⟩
  have hε_1 : |ε| < ε₁ := lt_of_lt_of_le hε (min_le_left _ _)
  have hε_step : |ε| * CG * T ≤ δmax / 4 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (CG * T + 1))).mp
      ((lt_of_lt_of_le hε (min_le_right _ _)).trans_le (min_le_left _ _))
    nlinarith only [h1, abs_nonneg ε]
  have hε_err : Cerr * |ε| < m₀ / 2 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Cerr + 1))).mp
      (((lt_of_lt_of_le hε (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le
        (min_le_left _ _))
    nlinarith only [h1, abs_nonneg ε]
  have hε_box : 2 * (|ε| * CG * T) < δ / 2 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (CG * T + 1))).mp
      (((lt_of_lt_of_le hε (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le
        (min_le_right _ _))
    nlinarith only [h1, abs_nonneg ε]
  let SolProp : ℝ → Prop := fun z ↦ ∃ (ρ₁ ρ₂ : ℝ → ℝ), ρ₁ 0 = z ∧
    ContinuousOn ρ₁ (Set.Icc 0 τ) ∧
    (∀ θ ∈ Set.Ioo 0 τ, HasDerivAt ρ₁ (G ε θ (ρ₁ θ)) θ) ∧
    (∀ θ ∈ Set.Icc 0 τ, |ρ₁ θ - z| ≤ |ε| * CG * T) ∧ ρ₂ τ = ρ₁ τ ∧
    ContinuousOn ρ₂ (Set.Icc τ T) ∧
    (∀ θ ∈ Set.Ioo τ T, HasDerivAt ρ₂ (G ε θ (ρ₂ θ)) θ) ∧
    (∀ θ ∈ Set.Icc τ T, |ρ₂ θ - ρ₁ τ| ≤ |ε| * CG * T)
  have hSol : ∀ z ∈ Set.Icc (a - r) (a + r), SolProp z := fun z hz ↦
    exists_twoZone_of_init hτ hτT hδmax hCG_nn hKG_nn hG_cont hG_cont hG_norm hG_norm
      hG_lip hG_lip hε_1 ⟨by linarith [hz.1], by linarith [hz.2]⟩ hε_step
  classical
  let Pend : ℝ → ℝ := fun z ↦
    if hz : SolProp z then (Classical.choose (Classical.choose_spec hz)) T else z
  let Pε : ℝ → ℝ := fun z ↦ (Pend z - z) / (ε * T)
  have hP_cont : ContinuousOn Pε (Set.Icc (a - r) (a + r)) := by
    refine ContinuousOn.div_const (ContinuousOn.sub ?_ continuousOn_id) _
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (Real.exp (2 * (|ε| * KG * T))))
      fun z₁ hz₁ z₂ hz₂ ↦ ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (Real.exp_nonneg _)]
    simp only [Pend, hSol z₁ hz₁, hSol z₂ hz₂, ↓reduceDIte]
    have hs1 := Classical.choose_spec (Classical.choose_spec (hSol z₁ hz₁))
    have hs2 := Classical.choose_spec (Classical.choose_spec (hSol z₂ hz₂))
    refine (twoZone_init_lip hτ hτT hKG_nn hG_cont hG_cont hG_lip hG_lip
      hε_1 hs1.1 hs2.1 hs1.2.1 hs2.2.1 hs1.2.2.1 hs2.2.2.1
      (fun θ hθ ↦ ⟨by linarith [hz₁.1, (abs_le.mp (hs1.2.2.2.1 θ hθ)).1, hε_step, hδmax],
        by linarith [hz₁.2, (abs_le.mp (hs1.2.2.2.1 θ hθ)).2, hε_step, hδmax]⟩)
      (fun θ hθ ↦ ⟨by linarith [hz₂.1, (abs_le.mp (hs2.2.2.2.1 θ hθ)).1, hε_step, hδmax],
        by linarith [hz₂.2, (abs_le.mp (hs2.2.2.2.1 θ hθ)).2, hε_step, hδmax]⟩)
      hs1.2.2.2.2.1 hs2.2.2.2.2.1 hs1.2.2.2.2.2.1 hs2.2.2.2.2.2.1
      hs1.2.2.2.2.2.2.1 hs2.2.2.2.2.2.2.1
      (fun θ hθ ↦ ⟨by linarith [hz₁.1, (abs_le.mp (hs1.2.2.2.1 τ ⟨hτ.le, le_rfl⟩)).1,
        (abs_le.mp (hs1.2.2.2.2.2.2.2 θ hθ)).1, hε_step], by linarith [hz₁.2,
        (abs_le.mp (hs1.2.2.2.1 τ ⟨hτ.le, le_rfl⟩)).2,
        (abs_le.mp (hs1.2.2.2.2.2.2.2 θ hθ)).2, hε_step]⟩)
      (fun θ hθ ↦ ⟨by linarith [hz₂.1, (abs_le.mp (hs2.2.2.2.1 τ ⟨hτ.le, le_rfl⟩)).1,
        (abs_le.mp (hs2.2.2.2.2.2.2.2 θ hθ)).1, hε_step], by linarith [hz₂.2,
        (abs_le.mp (hs2.2.2.2.1 τ ⟨hτ.le, le_rfl⟩)).2,
        (abs_le.mp (hs2.2.2.2.2.2.2.2 θ hθ)).2, hε_step]⟩)).2 T ⟨hτT.le, le_rfl⟩
  have hP_err : ∀ z ∈ Set.Icc (a - r) (a + r), |Pε z - F₀ z| < m₀ := fun z hz ↦ by
    have hsp := Classical.choose_spec (Classical.choose_spec (hSol z hz))
    have hbd := poincare_error_bound hτ hτT hδmax hMdA hCG_nn
      hG_eq hG_eq hG_cont hG_cont hF_cont hF_cont hR_bd hR_bd hF_lip hF_lip
      hε_1 ⟨by linarith [hz.1], by linarith [hz.2]⟩ hε_step
      hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1
      hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2
    rw [show (1 / T) * ((∫ θ in (0 : ℝ)..τ, F θ z) + (∫ θ in τ..T, F θ z)) = F₀ z from
      regAvgFunc_twoZone_eq f g hw z] at hbd
    have hεT_pos : 0 < |ε| * T := mul_pos hε_ne hT
    have heq : Pε z - F₀ z = ((Pend z - z) - ε * T * F₀ z) / (ε * T) := by
      dsimp only [Pε]; field_simp [abs_pos.mp hε_ne, hT.ne']
    rw [heq, abs_div, abs_mul, abs_of_pos hT]
    have hPend_eq : Pend z = (Classical.choose (Classical.choose_spec (hSol z hz))) T := by
      simp only [Pend, hSol z hz, ↓reduceDIte]
    rw [hPend_eq]
    have hdiv_le : |(Classical.choose (Classical.choose_spec (hSol z hz))) T - z -
        ε * T * F₀ z| / (|ε| * T) ≤ Cerr * |ε| := by
      rw [div_le_iff₀ hεT_pos]
      calc |(Classical.choose (Classical.choose_spec (hSol z hz))) T - z - ε * T * F₀ z|
          ≤ T * Cerr * ε ^ 2 := hbd
        _ = Cerr * |ε| * (|ε| * T) := by rw [← sq_abs, sq]; ring
    linarith
  let V := Set.Ioo (a - r) (a + r)
  have hclV : closure V = Set.Icc (a - r) (a + r) := closure_Ioo (by linarith)
  let H : ℝ → ℝ → ℝ := fun t z ↦ (1 - t) * F₀ z + t * Pε z
  have hH_cont : ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure V) := by
    rw [hclV]
    exact ((continuousOn_const.sub continuousOn_fst).mul
      (hF₀_cont.continuousOn.comp continuousOn_snd fun _ hp ↦ Set.mem_univ _)).add
      (continuousOn_fst.mul (hP_cont.comp continuousOn_snd
        fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 1 ×ˢ Set.Icc (a - r) (a + r)) ↦ hp.2))
  have hdegP : Dynamics.brouwerDegree1D Pε V 0 ≠ 0 := by
    have hhom := Dynamics.brouwerDegree1D_homotopy_invariant (y := fun _ : ℝ ↦ (0 : ℝ))
      isOpen_Ioo (Metric.isBounded_Ioo _ _) hH_cont continuousOn_const
      (fun t ht ⟨z, hz_fr, hHz⟩ ↦ by
        rw [frontier_Ioo (by linarith)] at hz_fr
        have hz_cl : z ∈ Set.Icc (a - r) (a + r) := by
          rcases hz_fr with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
        have hm_le : m₀ ≤ |F₀ z| := by
          rcases hz_fr with rfl | rfl
          · exact min_le_left _ _
          · exact min_le_right _ _
        have hdiff : |H t z - F₀ z| ≤ |Pε z - F₀ z| := by
          have hrew : H t z - F₀ z = t * (Pε z - F₀ z) := by dsimp [H]; ring
          rw [hrew, abs_mul, abs_of_nonneg ht.1]
          exact mul_le_of_le_one_left (abs_nonneg _) ht.2
        have hne0 : H t z ≠ 0 := fun h0 ↦ by
          rw [h0, zero_sub, abs_neg] at hdiff; linarith [hP_err z hz_cl]
        exact hne0 hHz) ⟨zero_le_one, le_rfl⟩
    have hH1 : H 1 = Pε := funext fun z ↦ by simp [H]
    have hH0 : H 0 = F₀ := funext fun z ↦ by simp [H]
    rw [hH1, hH0] at hhom; exact hhom ▸ hdeg₀
  obtain ⟨z, hzV, hPz⟩ := Dynamics.mem_image_of_brouwerDegree1D_ne_zero
    (Metric.isBounded_Ioo _ _) (by rw [hclV]; exact hP_cont) hdegP
  have hPend_fix : Pend z = z := by
    have hdiv : (Pend z - z) / (ε * T) = 0 := hPz
    have hmul : ε * T ≠ 0 := mul_ne_zero (abs_pos.mp hε_ne) hT.ne'
    linarith [(div_eq_zero_iff.mp hdiv).resolve_right hmul]
  have hz_Icc : z ∈ Set.Icc (a - r) (a + r) := ⟨hzV.1.le, hzV.2.le⟩
  have hsp := Classical.choose_spec (Classical.choose_spec (hSol z hz_Icc))
  have hPend_eq : Pend z = (Classical.choose (Classical.choose_spec (hSol z hz_Icc))) T := by
    simp only [Pend, hSol z hz_Icc, ↓reduceDIte]
  obtain ⟨ρ, hρ_sol, hρ_0, hρ_bd⟩ := build_periodic_of_fixed hτ hτT hCG_nn
    hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1
    hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2 (hPend_eq.symm.trans hPend_fix)
  have hρ_mem : ∀ θ : ℝ, ρ θ ∈ Set.Ioo (a - δ) (a + δ) := fun θ ↦ by
    have h1 := abs_le.mp (hρ_bd θ)
    exact ⟨by linarith [hzV.1, h1.1], by linarith [hzV.2, h1.2]⟩
  have hρ_max : ∀ θ : ℝ, ρ θ ∈ Set.Icc (a - δmax) (a + δmax) := fun θ ↦
    ⟨by linarith [(hρ_mem θ).1, hδ_half], by linarith [(hρ_mem θ).2, hδ_half]⟩
  refine ⟨ρ, isRegularizedRadialSol_of_twoZonePeriodicSol
    (reg_continuousOn_thetaReparamRHS hw hrmin fun r' hr' θ' ↦
      by linarith [(hang_bd ε r' θ' hε_1 hr').1])
    hρ_max hρ_sol, ?_, hρ_mem⟩
  rw [hρ_0, abs_lt]; exact ⟨by linarith [hzV.1], by linarith [hzV.2]⟩

/-- Existence and local uniqueness of a $2\pi$-periodic regularized radial solution near any
simple positive zero $a > 0$ of `regularizedAveragedFunc f g w`. -/
theorem regularized_simple_root_radial_exists {f g : ℝ[X]} {w a f' : ℝ}
    (hw : 0 < w) (ha_pos : 0 < a) (hfa : regularizedAveragedFunc f g w a = 0)
    (hd : HasDerivAt (regularizedAveragedFunc f g w) f' a) (hf' : f' ≠ 0) :
    ∃ δ₀ ∈ Set.Ioo 0 (a / 2), ∀ δ ∈ Set.Ioc 0 δ₀, ∃ ε₀ > 0,
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        (∃ ρ : ℝ → ℝ, IsRegularizedRadialSol f g w ε ρ ∧
          |ρ 0 - a| < δ ∧ ∀ θ : ℝ, ρ θ ∈ Set.Ioo (a - δ) (a + δ)) ∧
        (∀ ρ₁ ρ₂ : ℝ → ℝ, IsRegularizedRadialSol f g w ε ρ₁ →
          IsRegularizedRadialSol f g w ε ρ₂ →
          (∀ θ : ℝ, ρ₁ θ ∈ Set.Icc (a - δ) (a + δ)) →
          (∀ θ : ℝ, ρ₂ θ ∈ Set.Icc (a - δ) (a + δ)) → ρ₁ = ρ₂) := by
  let δmax : ℝ := a / 2
  have hδmax : 0 < δmax := half_pos ha_pos
  have hrmin : 0 < a - δmax := by dsimp [δmax]; linarith
  have hrmax : a - δmax < a + δmax := by dsimp [δmax]; linarith
  obtain ⟨ε₁, hε₁, MA, hMA, MdA, hMdA, _, _, KR, hKR, _, hMA_bd, hMdA_lip, _, hang_bd,
    _, hR_lip⟩ := exists_reg_annulus_bounds f g hw hrmin hrmax
  obtain ⟨δu, hδu_mem, εu, hεu, huniq⟩ := regularized_radial_uniqueness_near_simple_root
    hw hδmax hrmin hε₁ hMdA hKR hMdA_lip (fun ε r θ hε hr ↦
      ⟨by linarith [(hang_bd ε r θ hε hr).1], (hang_bd ε r θ hε hr).2.2.2.2⟩)
    hR_lip hd hf'
  have hδu_half : δu < a / 2 := hδu_mem.2.trans (by dsimp [δmax]; linarith)
  refine ⟨δu, ⟨hδu_mem.1, hδu_half⟩, fun δ hδ ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hex⟩ := reg_poincare_existence hw hδmax hrmin hε₁ hMA hMdA hKR
    hMA_bd hMdA_lip hang_bd hR_lip hfa hd hf' hδ.1 (hδ.2.trans_lt hδu_mem.2)
  refine ⟨min ε₀ εu, lt_min hε₀ hεu, fun ε hε_ne hε ↦
    ⟨hex ε hε_ne (lt_of_lt_of_le hε (min_le_left _ _)), fun ρ₁ ρ₂ hs₁ hs₂ hm₁ hm₂ ↦
      huniq ε hε_ne (lt_of_lt_of_le hε (min_le_right _ _)) ρ₁ ρ₂ hs₁ hs₂
        (fun θ ↦ ⟨by linarith [(hm₁ θ).1, hδ.2], by linarith [(hm₁ θ).2, hδ.2]⟩)
        (fun θ ↦ ⟨by linarith [(hm₂ θ).1, hδ.2], by linarith [(hm₂ θ).2, hδ.2]⟩)⟩⟩

/-! ### 2. Forward Lift, Reverse Lift, and Isolated Regularized Limit Cycles -/

private lemma periodic_add_two_pi_int {T : ℝ} (f' : ℝ → ℝ) (hp : ∀ s : ℝ, f' (s + T) = f' s)
    (m : ℤ) (s : ℝ) : f' (s + (m : ℝ) * T) = f' s := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
      push_cast at ih ⊢
      rw [show s + ((i : ℝ) + 1) * T = (s + (i : ℝ) * T) + T by ring, hp, ih]
  | pred i ih =>
      push_cast at ih ⊢
      rw [← hp (s + (-(i : ℝ) - 1) * T),
        show s + (-(i : ℝ) - 1) * T + T = s + (-(i : ℝ)) * T by ring, ih]

/-- Forward lift of a $2\pi$-periodic regularized radial solution inside $(r_{\min}, r_{\max})$ to
a planar periodic orbit `IsRegularizedPeriodicOrbit` inside the corresponding annulus. -/
theorem lift_regularizedRadialSol_to_periodicOrbit {f g : ℝ[X]} {w rmin rmax ε : ℝ}
    (hw : 0 < w) (hrmin : 0 < rmin) (hrmax : rmin < rmax) {ε₁ MA : ℝ} (hε : |ε| < ε₁)
    (hang_bd : ∀ ε r θ : ℝ, |ε| < ε₁ → r ∈ Set.Icc rmin rmax →
      regularizedAngularRHS f g w ε r θ ≤ -1 / 2 ∧
        1 / 2 ≤ -regularizedAngularRHS f g w ε r θ ∧
        -regularizedAngularRHS f g w ε r θ ≤ 1 + (ε₁ / rmin) * MA)
    {ρ : ℝ → ℝ} (hρ : IsRegularizedRadialSol f g w ε ρ)
    (hρ_mem : ∀ θ : ℝ, ρ θ ∈ Set.Ioo rmin rmax) :
    IsRegularizedPeriodicOrbit f g w ε (Set.range (fun θ ↦ polarToCart (ρ θ) θ)) ∧
      Set.range (fun θ ↦ polarToCart (ρ θ) θ) ⊆
        {p : ℝ × ℝ | rmin ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < rmax ^ 2} := by
  let Mω := 1 + (ε₁ / rmin) * MA
  have hMω : 1 / 2 ≤ Mω := by
    have := hang_bd ε (ρ 0) 0 hε (Set.Ioo_subset_Icc_self (hρ_mem 0))
    linarith [this.2.1, this.2.2]
  let ψ : ℝ → ℝ := fun s ↦ (regularizedAngularRHS f g w ε (ρ s) s)⁻¹
  have hψ_bounds : ∀ s : ℝ, -2 ≤ ψ s ∧ ψ s ≤ -(1 / Mω) := fun s ↦ by
    obtain ⟨_, _, h3⟩ := hang_bd ε (ρ s) s hε (Set.Ioo_subset_Icc_self (hρ_mem s))
    have hneg : regularizedAngularRHS f g w ε (ρ s) s < 0 :=
      by linarith [(hang_bd ε (ρ s) s hε (Set.Ioo_subset_Icc_self (hρ_mem s))).1]
    have h1 : (-regularizedAngularRHS f g w ε (ρ s) s)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (neg_pos.mpr hneg) (by norm_num : (0 : ℝ) < 2)]
      linarith [(hang_bd ε (ρ s) s hε (Set.Ioo_subset_Icc_self (hρ_mem s))).2.1]
    have h2 : 1 / Mω ≤ (-regularizedAngularRHS f g w ε (ρ s) s)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by positivity : (0 : ℝ) < Mω) (neg_pos.mpr hneg)]; exact h3
    rw [inv_neg] at h1 h2; change -2 ≤ ψ s ∧ ψ s ≤ -(1 / Mω); exact ⟨by linarith, by linarith⟩
  have hψ_per : ∀ s : ℝ, ψ (s + 2 * Real.pi) = ψ s := fun s ↦ by
    dsimp [ψ]; rw [hρ.2.2 s]
    simp [regularizedAngularRHS_apply, regularizedPerturbation_apply, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  have hψ_cont : Continuous ψ := by
    refine Continuous.inv₀ ?_ fun s ↦
      by linarith [(hang_bd ε (ρ s) s hε (Set.Ioo_subset_Icc_self (hρ_mem s))).1]
    simp_rw [regularizedAngularRHS_apply]
    exact continuous_const.sub (((continuous_const.div hρ.1
      fun s ↦ (hrmin.trans (hρ_mem s).1).ne').mul Real.continuous_cos).mul
      ((reg_continuous_perturbation f g hw).comp (hρ.1.prodMk continuous_id)))
  have hψ_int : ∀ a b : ℝ, IntervalIntegrable ψ volume a b := fun a b ↦
    hψ_cont.intervalIntegrable a b
  let τ : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..θ, ψ s
  have hτ_cont : Continuous τ := intervalIntegral.continuous_primitive hψ_int 0
  have hτ_lip : ∀ θ₁ θ₂ : ℝ, θ₁ ≤ θ₂ →
      -2 * (θ₂ - θ₁) ≤ τ θ₂ - τ θ₁ ∧ τ θ₂ - τ θ₁ ≤ -(1 / Mω) * (θ₂ - θ₁) := fun θ₁ θ₂ hle ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hψ_int 0 θ₁) (hψ_int θ₁ θ₂)
    have hdiff : τ θ₂ - τ θ₁ = ∫ s in θ₁..θ₂, ψ s := by dsimp [τ]; linarith
    rw [hdiff]
    have h1 := intervalIntegral.integral_mono_on hle
      (intervalIntegrable_const (c := -2)) (hψ_int θ₁ θ₂) fun s _ ↦ (hψ_bounds s).1
    have h2 := intervalIntegral.integral_mono_on hle
      (hψ_int θ₁ θ₂) (intervalIntegrable_const (c := -(1 / Mω))) fun s _ ↦ (hψ_bounds s).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨Θ, hΘ_cont, _, hτΘ, hΘτ, _, hΘ_deriv⟩ :=
    exists_biLipschitz_inverse (by positivity : (0 : ℝ) < 1 / Mω) hτ_cont hτ_lip
  let T := τ (-2 * Real.pi)
  have hT_pos : 0 < T := by
    have h := (hτ_lip (-2 * Real.pi) 0 (by linarith [Real.pi_pos])).2
    have hτ0 : τ 0 = 0 := by simp [τ]
    have hp : 0 < (1 / Mω) * (0 - -2 * Real.pi) :=
      mul_pos (div_pos zero_lt_one (by linarith)) (by linarith [Real.pi_pos])
    linarith [hτ0 ▸ h]
  have hτ_add_two_pi : ∀ θ : ℝ, τ (θ + 2 * Real.pi) = τ (2 * Real.pi) + τ θ := fun θ ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hψ_int 0 (2 * Real.pi)) (hψ_int (2 * Real.pi) (θ + 2 * Real.pi))
    have hcomp := intervalIntegral.integral_comp_add_right ψ (2 * Real.pi) (a := 0) (b := θ)
    have hper_int : (∫ s in (0 : ℝ)..θ, ψ (s + 2 * Real.pi)) = ∫ s in (0 : ℝ)..θ, ψ s :=
      intervalIntegral.integral_congr fun s _ ↦ hψ_per s
    rw [zero_add] at hcomp; dsimp [τ] at hadj hcomp hper_int ⊢; linarith
  have hτ_shift : ∀ θ : ℝ, τ (θ - 2 * Real.pi) = τ θ + T := fun θ ↦ by
    have h0 := hτ_add_two_pi (-2 * Real.pi)
    have hz : τ (-2 * Real.pi + 2 * Real.pi) = 0 := by
      rw [show -2 * Real.pi + 2 * Real.pi = 0 by ring]; simp [τ]
    have h1 := hτ_add_two_pi (θ - 2 * Real.pi)
    rw [show θ - 2 * Real.pi + 2 * Real.pi = θ by ring] at h1
    dsimp [T]; linarith
  have hΘ_shift : ∀ t : ℝ, Θ (t + T) = Θ t - 2 * Real.pi := fun t ↦ by
    have hinj : Function.Injective τ := fun a b hab ↦ by
      have h := congrArg Θ hab; rwa [hΘτ, hΘτ] at h
    exact hinj (by rw [hτΘ, hτ_shift, hτΘ])
  let γ : ℝ → ℝ × ℝ := fun t ↦ polarToCart (ρ (Θ t)) (Θ t)
  have hγ_cont : Continuous γ :=
    ((hρ.1.comp hΘ_cont).mul (Real.continuous_cos.comp hΘ_cont)).prodMk
      ((hρ.1.comp hΘ_cont).mul (Real.continuous_sin.comp hΘ_cont))
  have hγ_per : Function.Periodic γ T := fun t ↦ by
    dsimp [γ]; rw [hΘ_shift t]
    have hρp : ρ (Θ t) = ρ (Θ t - 2 * Real.pi) := by
      have h := hρ.2.2 (Θ t - 2 * Real.pi); rwa [sub_add_cancel] at h
    rw [← hρp]; simp only [Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  have hγ_nontriv : ∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂ := ⟨τ 0, τ (-Real.pi), fun heq ↦ by
    have h1 := congrArg Prod.fst heq; dsimp [γ] at h1; rw [hΘτ, hΘτ] at h1
    simp only [Real.cos_zero, mul_one, Real.cos_neg, Real.cos_pi, mul_neg] at h1
    linarith [(hρ_mem 0).1, (hρ_mem (-Real.pi)).1]⟩
  have hrange_eq : Set.range γ = Set.range (fun θ ↦ polarToCart (ρ θ) θ) := by
    ext p; exact ⟨fun ⟨t, ht⟩ ↦ ⟨Θ t, ht⟩, fun ⟨θ, hθ⟩ ↦ ⟨τ θ, by dsimp [γ]; rw [hΘτ]; exact hθ⟩⟩
  have hγ_deriv : ∀ t : ℝ,
      HasDerivAt γ (regularizedLienardVectorField f g w ε (γ t)) t := fun t ↦ by
    let θ := Θ t
    have hτd : HasDerivAt τ (ψ θ) θ :=
      intervalIntegral.integral_hasDerivAt_right (hψ_int 0 θ)
        (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 θ)) hψ_cont.continuousAt
    have hψ_ne : ψ θ ≠ 0 :=
      ne_of_lt ((hψ_bounds θ).2.trans_lt (neg_lt_zero.mpr (by positivity)))
    have hΘd : HasDerivAt Θ (regularizedAngularRHS f g w ε (ρ θ) θ) t := by
      simpa [ψ, inv_inv] using hΘ_deriv t (ψ θ) hψ_ne hτd
    have hr_pos : 0 < ρ θ := hrmin.trans (hρ_mem θ).1
    have hang_ne : regularizedAngularRHS f g w ε (ρ θ) θ ≠ 0 :=
      by linarith [(hang_bd ε (ρ θ) θ hε (Set.Ioo_subset_Icc_self (hρ_mem θ))).1]
    have hrt : HasDerivAt (fun s : ℝ ↦ ρ (Θ s)) (regularizedRadialRHS f g w ε (ρ θ) θ) t := by
      have hc := (hρ.2.1 θ).comp t hΘd
      have hid : regularizedThetaReparamRHS f g w ε (ρ θ) θ *
          regularizedAngularRHS f g w ε (ρ θ) θ = regularizedRadialRHS f g w ε (ρ θ) θ := by
        rw [regularizedThetaReparamRHS_apply]; exact div_mul_cancel₀ _ hang_ne
      rwa [hid] at hc
    have hcost := (Real.hasDerivAt_cos θ).comp t hΘd
    have hsint := (Real.hasDerivAt_sin θ).comp t hΘd
    have hd1 : HasDerivAt (fun s ↦ (γ s).1) (regularizedLienardVectorField f g w ε (γ t)).1 t := by
      refine (hrt.mul hcost).congr_deriv ?_
      have hj := reg_polar_cart_jacobian_fst f g (w := w) (ε := ε) (r := ρ θ) (θ := θ) hr_pos.ne'
      dsimp only [γ, θ] at hj ⊢
      simp only [Function.comp_apply, regularizedLienardVectorField_apply, polarToCart_apply]
      linarith [hj]
    have hd2 : HasDerivAt (fun s ↦ (γ s).2) (regularizedLienardVectorField f g w ε (γ t)).2 t := by
      refine (hrt.mul hsint).congr_deriv ?_
      have hj := reg_polar_cart_jacobian_snd f g (w := w) (ε := ε) (r := ρ θ) (θ := θ) hr_pos.ne'
      dsimp only [γ, θ] at hj ⊢
      simp only [Function.comp_apply, regularizedLienardVectorField_apply, polarToCart_apply,
        regularizedPerturbation_apply] at hj ⊢
      linarith [hj]
    exact hd1.prodMk hd2
  refine ⟨⟨γ, T, hT_pos, ⟨hγ_cont, hγ_deriv⟩, hγ_per, hγ_nontriv, hrange_eq⟩, ?_⟩
  rintro p ⟨θ, rfl⟩; dsimp only
  have hmem := hρ_mem θ; have hr_pos : 0 < ρ θ := hrmin.trans hmem.1
  have hsq : (polarToCart (ρ θ) θ).1 ^ 2 + (polarToCart (ρ θ) θ).2 ^ 2 = (ρ θ) ^ 2 := by
    simp only [polarToCart_apply]; calc _ = (ρ θ) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = (ρ θ) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [Set.mem_ofPred_eq, hsq]
  exact ⟨sq_lt_sq.mpr (by rw [abs_of_pos hrmin, abs_of_pos hr_pos]; exact hmem.1),
    sq_lt_sq.mpr (by rw [abs_of_pos hr_pos, abs_of_pos (hrmin.trans hrmax)]; exact hmem.2)⟩

private lemma reg_clamp_lip (rmin rmax : ℝ) (r₁ r₂ : ℝ) :
    |max rmin (min rmax r₁) - max rmin (min rmax r₂)| ≤ |r₁ - r₂| := by
  have hm : ∀ x y : ℝ, max rmin (min rmax x) ≤ max rmin (min rmax y) + |x - y| := fun x y ↦ by
    have hxy : x ≤ y + |x - y| := by linarith [(abs_le.mp (le_rfl : |x - y| ≤ |x - y|)).2]
    refine max_le (by linarith [le_max_left rmin (min rmax y), abs_nonneg (x - y)])
      ((min_le_min le_rfl hxy).trans ?_)
    by_cases hy : y ≤ rmax
    · exact (min_le_right _ _).trans (by
        have : y ≤ max rmin (min rmax y) :=
          (min_eq_right hy).symm.le.trans (le_max_right _ _)
        linarith)
    · exact (min_le_left rmax _).trans (by
        have : rmax ≤ max rmin (min rmax y) :=
          (min_eq_left (le_of_not_ge hy)).symm.le.trans (le_max_right _ _)
        linarith [abs_nonneg (x - y)])
  rw [abs_le]
  exact ⟨by have h := hm r₂ r₁; rw [abs_sub_comm] at h; linarith, by linarith [hm r₁ r₂]⟩

/-- Reverse lift inside a radial annulus: any periodic orbit of `regularizedLienardVectorField`
contained in $\{r_{\min}^2 < x^2 + y^2 < r_{\max}^2\}$ coincides with the polar graph of a
$2\pi$-periodic regularized radial solution `IsRegularizedRadialSol`. -/
theorem regPeriodicOrbit_in_annulus_eq_radial_range {f g : ℝ[X]} {w rmin rmax ε : ℝ}
    (hw : 0 < w) (hrmin : 0 < rmin) (hrmax : rmin < rmax)
    {ε₁ MA L : ℝ} (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ rmin / (2 * (MA + 1)))
    (hMA : 0 ≤ MA) (hL : 0 ≤ L) (hε : |ε| < ε₁)
    (hMA_bd : ∀ r θ : ℝ, r ∈ Set.Icc rmin rmax → |regularizedPerturbation f g w r θ| ≤ MA)
    (hcart_bd : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ rmax ^ 2 →
      |x * f.eval x * y + regularizedSign w y * x * g.eval x| ≤ Real.sqrt (x ^ 2 + y ^ 2) * MA)
    (hang_bd : ∀ ε r θ : ℝ, |ε| < ε₁ → r ∈ Set.Icc rmin rmax →
      regularizedAngularRHS f g w ε r θ ≤ -1 / 2)
    (hlip_rhs : ∀ ε θ r₁ r₂ : ℝ, |ε| < ε₁ →
      r₁ ∈ Set.Icc rmin rmax → r₂ ∈ Set.Icc rmin rmax →
      |regularizedThetaReparamRHS f g w ε r₁ θ - regularizedThetaReparamRHS f g w ε r₂ θ| ≤
        L * |r₁ - r₂|)
    {Γ' : Set (ℝ × ℝ)} (hΓ' : IsRegularizedPeriodicOrbit f g w ε Γ')
    (hΓ'_sub : Γ' ⊆ {p : ℝ × ℝ | rmin ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < rmax ^ 2}) :
    ∃ ρ' : ℝ → ℝ, IsRegularizedRadialSol f g w ε ρ' ∧
      (∀ θ : ℝ, ρ' θ ∈ Set.Ioo rmin rmax) ∧
      Set.range (fun θ ↦ polarToCart (ρ' θ) θ) = Γ' := by
  obtain ⟨γ', T', hT'_pos, hγ'_sol, hγ'_per, _, hγ'_range⟩ := hΓ'
  have hγ'_ann : ∀ t : ℝ, rmin ^ 2 < (γ' t).1 ^ 2 + (γ' t).2 ^ 2 ∧
      (γ' t).1 ^ 2 + (γ' t).2 ^ 2 < rmax ^ 2 := fun t ↦ hΓ'_sub (hγ'_range ▸ ⟨t, rfl⟩)
  let r' : ℝ → ℝ := fun t ↦ Real.sqrt ((γ' t).1 ^ 2 + (γ' t).2 ^ 2)
  have hr'_cont : Continuous r' :=
    (((continuous_fst.comp hγ'_sol.1).pow 2).add ((continuous_snd.comp hγ'_sol.1).pow 2)).sqrt
  have hr'_sq : ∀ t : ℝ, (r' t) ^ 2 = (γ' t).1 ^ 2 + (γ' t).2 ^ 2 :=
    fun t ↦ Real.sq_sqrt (by positivity)
  have hr'_mem : ∀ t : ℝ, r' t ∈ Set.Ioo rmin rmax := fun t ↦ ⟨by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg rmin) (hγ'_ann t).1
    rwa [Real.sqrt_sq hrmin.le] at h1, by
    have h2 := Real.sqrt_lt_sqrt (by positivity) (hγ'_ann t).2
    rwa [Real.sqrt_sq (hrmin.trans hrmax).le] at h2⟩
  have hr'_per : Function.Periodic r' T' := fun t ↦ by dsimp [r']; rw [hγ'_per t]
  let Mω := 1 + (ε₁ / rmin) * MA
  have hMω : 1 / 2 ≤ Mω := by dsimp [Mω]; linarith [show 0 ≤ (ε₁ / rmin) * MA by positivity]
  let Ω' : ℝ → ℝ := fun t ↦ -1 - (ε / (r' t) ^ 2) *
    ((γ' t).1 * f.eval (γ' t).1 * (γ' t).2 +
      regularizedSign w (γ' t).2 * (γ' t).1 * g.eval (γ' t).1)
  have hΩ'_bounds : ∀ t : ℝ, -Mω ≤ Ω' t ∧ Ω' t ≤ -1 / 2 := fun t ↦ by
    have hrm := hr'_mem t; have hr_pos : 0 < r' t := hrmin.trans hrm.1
    have hc := hcart_bd (γ' t).1 (γ' t).2 (hγ'_ann t).2.le
    have hdiv_le : |(ε / (r' t) ^ 2) * ((γ' t).1 * f.eval (γ' t).1 * (γ' t).2 +
        regularizedSign w (γ' t).2 * (γ' t).1 * g.eval (γ' t).1)| ≤ (ε₁ / rmin) * MA := by
      rw [abs_mul, abs_div, abs_pow, abs_of_pos hr_pos]
      have hnum : |ε| * |(γ' t).1 * f.eval (γ' t).1 * (γ' t).2 +
          regularizedSign w (γ' t).2 * (γ' t).1 * g.eval (γ' t).1| ≤ ε₁ * (r' t * MA) :=
        mul_le_mul hε.le hc (abs_nonneg _) hε₁.le
      calc |ε| / (r' t) ^ 2 * _
          = (|ε| * |(γ' t).1 * f.eval (γ' t).1 * (γ' t).2 +
              regularizedSign w (γ' t).2 * (γ' t).1 * g.eval (γ' t).1|) / (r' t) ^ 2 := by ring
        _ ≤ (ε₁ * (r' t * MA)) / (r' t) ^ 2 :=
            div_le_div₀ (by positivity) hnum (sq_pos_of_pos hr_pos) le_rfl
        _ = (ε₁ * MA) / r' t := by rw [sq]; field_simp [hr_pos.ne']
        _ ≤ (ε₁ * MA) / rmin := div_le_div₀ (by positivity) le_rfl hrmin hrm.1.le
        _ = (ε₁ / rmin) * MA := by ring
    have hhalf : (ε₁ / rmin) * MA ≤ 1 / 2 := by
      have h1 : ε₁ * MA ≤ rmin / 2 := by
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (MA + 1))).mp hε₁_le
        nlinarith [hrmin.le, hMA]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hrmin two_pos]; linarith
    have hab := abs_le.mp hdiv_le; dsimp only [Ω', Mω]; exact ⟨by linarith, by linarith⟩
  have hΩ'_cont : Continuous Ω' := by
    refine continuous_const.sub ((continuous_const.div (hr'_cont.pow 2)
      fun t ↦ pow_ne_zero 2 (hrmin.trans (hr'_mem t).1).ne').mul ?_)
    exact (((continuous_fst.comp hγ'_sol.1).mul (f.continuous.comp
      (continuous_fst.comp hγ'_sol.1))).mul (continuous_snd.comp hγ'_sol.1)).add
      ((((regularizedSign_continuous hw).comp (continuous_snd.comp hγ'_sol.1)).mul
        (continuous_fst.comp hγ'_sol.1)).mul (g.continuous.comp (continuous_fst.comp hγ'_sol.1)))
  have hΩ'_per : Function.Periodic Ω' T' := fun t ↦ by dsimp [Ω']; rw [hγ'_per t, hr'_per t]
  have hΩ'_int : ∀ a b : ℝ, IntervalIntegrable Ω' volume a b := fun a b ↦
    hΩ'_cont.intervalIntegrable a b
  have hunit0 : ((γ' 0).1 / r' 0) ^ 2 + ((γ' 0).2 / r' 0) ^ 2 = 1 := by
    have hr0_ne : r' 0 ≠ 0 := (hrmin.trans (hr'_mem 0).1).ne'
    have hsq0 := hr'_sq 0; field_simp [hr0_ne]; linarith
  obtain ⟨θ₀, _, hcos0, hsin0⟩ := exists_unit_cos_sin hunit0
  let θ' : ℝ → ℝ := fun t ↦ θ₀ + ∫ s in (0 : ℝ)..t, Ω' s
  have hθ'_cont : Continuous θ' :=
    continuous_const.add (intervalIntegral.continuous_primitive hΩ'_int 0)
  have hθ'_deriv : ∀ t : ℝ, HasDerivAt θ' (Ω' t) t := fun t ↦ by
    simpa [θ'] using (intervalIntegral.integral_hasDerivAt_right (hΩ'_int 0 t)
      (hΩ'_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hΩ'_cont.continuousAt).const_add θ₀
  have hθ'_lip : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
      -Mω * (t₂ - t₁) ≤ θ' t₂ - θ' t₁ ∧ θ' t₂ - θ' t₁ ≤ -(1 / 2) * (t₂ - t₁) := fun t₁ t₂ hle ↦ by
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (hΩ'_int 0 t₁) (hΩ'_int t₁ t₂)).symm
    have hdiff : θ' t₂ - θ' t₁ = ∫ s in t₁..t₂, Ω' s := by dsimp [θ']; linarith
    rw [hdiff]
    have h1 := intervalIntegral.integral_mono_on hle
      (intervalIntegrable_const (c := -Mω)) (hΩ'_int t₁ t₂) fun s _ ↦ (hΩ'_bounds s).1
    have h2 := intervalIntegral.integral_mono_on hle
      (hΩ'_int t₁ t₂) (intervalIntegrable_const (c := -(1 / 2)))
      fun s _ ↦ by linarith [(hΩ'_bounds s).2]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hθ'_shift : ∀ t : ℝ, θ' (t + T') = θ' t + (θ' T' - θ' 0) := fun t ↦ by
    have h1 : θ' (t + T') - θ' t = ∫ s in t..(t + T'), Ω' s := by
      have := (intervalIntegral.integral_add_adjacent_intervals
        (hΩ'_int 0 t) (hΩ'_int t (t + T'))).symm
      dsimp [θ']; linarith
    have h2 : θ' T' - θ' 0 = ∫ s in (0 : ℝ)..T', Ω' s := by simp [θ']
    have hcomp := intervalIntegral.integral_comp_add_right Ω' t (a := 0) (b := T')
    have htail : (∫ x in T'..(t + T'), Ω' x) = ∫ x in (0 : ℝ)..t, Ω' x := by
      have hsub := intervalIntegral.integral_comp_add_right Ω' T' (a := 0) (b := t)
      have hcongr : (∫ x in (0 : ℝ)..t, Ω' (x + T')) = ∫ x in (0 : ℝ)..t, Ω' x :=
        intervalIntegral.integral_congr fun x _ ↦ hΩ'_per x
      rw [zero_add, hcongr] at hsub; simpa [add_comm] using hsub.symm
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      (hΩ'_int 0 t) (hΩ'_int t (t + T'))
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      (hΩ'_int 0 T') (hΩ'_int T' (t + T'))
    rw [zero_add, add_comm T' t] at hcomp; linarith
  have hP_bd : ∀ w' : ℝ,
      |f.eval (γ' w').1 * (γ' w').2 + regularizedSign w (γ' w').2 * g.eval (γ' w').1| ≤ MA :=
    fun w' ↦ by
      have hrw_ne : r' w' ≠ 0 := (hrmin.trans (hr'_mem w').1).ne'
      have hunit_w : ((γ' w').1 / r' w') ^ 2 + ((γ' w').2 / r' w') ^ 2 = 1 := by
        have hsq_w := hr'_sq w'; field_simp [hrw_ne]; linarith
      obtain ⟨φ, _, hcosφ, hsinφ⟩ := exists_unit_cos_sin hunit_w
      have hbd := hMA_bd (r' w') φ (Set.Ioo_subset_Icc_self (hr'_mem w'))
      rw [regularizedPerturbation_apply, show r' w' * Real.cos φ = (γ' w').1 by
        rw [hcosφ]; field_simp [hrw_ne], show r' w' * Real.sin φ = (γ' w').2 by
        rw [hsinφ]; field_simp [hrw_ne]] at hbd
      exact hbd
  let u : ℝ → ℝ := fun t ↦ (γ' t).1 * Real.sin (θ' t) - (γ' t).2 * Real.cos (θ' t)
  let v : ℝ → ℝ := fun t ↦ (γ' t).1 * Real.cos (θ' t) + (γ' t).2 * Real.sin (θ' t)
  have hu_cont : Continuous u :=
    ((continuous_fst.comp hγ'_sol.1).mul (Real.continuous_sin.comp hθ'_cont)).sub
      ((continuous_snd.comp hγ'_sol.1).mul (Real.continuous_cos.comp hθ'_cont))
  have hv_cont : Continuous v :=
    ((continuous_fst.comp hγ'_sol.1).mul (Real.continuous_cos.comp hθ'_cont)).add
      ((continuous_snd.comp hγ'_sol.1).mul (Real.continuous_sin.comp hθ'_cont))
  let A_u : ℝ → ℝ := fun t ↦
    -(ε * (f.eval (γ' t).1 * (γ' t).2 +
      regularizedSign w (γ' t).2 * g.eval (γ' t).1) * (γ' t).2) / (r' t) ^ 2
  have hA_u_bd : ∀ t : ℝ, |A_u t| ≤ 1 := fun t ↦ by
    have hrm := hr'_mem t; have hr_pos : 0 < r' t := hrmin.trans hrm.1
    have hy_le : |(γ' t).2| ≤ r' t := (Real.sqrt_sq_eq_abs _).symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
    have hhalf : (ε₁ / rmin) * MA ≤ 1 / 2 := by
      have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (MA + 1))).mp hε₁_le
      have h1 : ε₁ * MA ≤ rmin / 2 := by nlinarith [hrmin.le, hMA]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hrmin two_pos]; linarith
    dsimp [A_u]; rw [abs_div, abs_neg, abs_mul, abs_mul, abs_pow, abs_of_pos hr_pos]
    have hnum : |ε| * |f.eval (γ' t).1 * (γ' t).2 +
        regularizedSign w (γ' t).2 * g.eval (γ' t).1| * |(γ' t).2| ≤ ε₁ * MA * r' t :=
      mul_le_mul (mul_le_mul hε.le (hP_bd t) (abs_nonneg _) hε₁.le) hy_le (abs_nonneg _)
        (mul_nonneg hε₁.le hMA)
    calc _ ≤ (ε₁ * MA * r' t) / (r' t) ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hr_pos) le_rfl
      _ = (ε₁ * MA) / r' t := by rw [sq]; field_simp [hr_pos.ne']
      _ ≤ (ε₁ * MA) / rmin := div_le_div₀ (by positivity) le_rfl hrmin hrm.1.le
      _ = (ε₁ / rmin) * MA := by ring
      _ ≤ 1 / 2 := hhalf
      _ ≤ 1 := by norm_num
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (A_u t * u t) t := fun t ↦ by
    have hγd := hγ'_sol.2 t; have hθd := hθ'_deriv t
    have h1 := (by simpa using hγd.hasFDerivAt.fst.hasDerivAt :
      HasDerivAt (fun s ↦ (γ' s).1) (regularizedLienardVectorField f g w ε (γ' t)).1 t).mul
      ((Real.hasDerivAt_sin (θ' t)).comp t hθd)
    have h2 := (by simpa using hγd.hasFDerivAt.snd.hasDerivAt :
      HasDerivAt (fun s ↦ (γ' s).2) (regularizedLienardVectorField f g w ε (γ' t)).2 t).mul
      ((Real.hasDerivAt_cos (θ' t)).comp t hθd)
    refine (h1.sub h2).congr_deriv ?_
    have hr_ne : r' t ≠ 0 := (hrmin.trans (hr'_mem t).1).ne'; have hsq := hr'_sq t
    rw [regularizedLienardVectorField_apply]
    dsimp [Ω', A_u, u]; field_simp [hr_ne]; rw [hsq]; ring
  have hu0 : u 0 = 0 := by
    dsimp [u, θ']; simp only [intervalIntegral.integral_same, add_zero]
    have hr0_ne : r' 0 ≠ 0 := (hrmin.trans (hr'_mem 0).1).ne'
    rw [hcos0, hsin0]; field_simp [hr0_ne]; ring
  have hu_all : ∀ t : ℝ, u t = 0 := fun t ↦ by
    rcases le_total 0 t with h0t | ht0
    · exact gronwall_unique_of_lip (K := 1) h0t hu_cont.continuousOn continuousOn_const hu0
        (v := fun s r ↦ A_u s * r) (fun s _ ↦ hu_deriv s)
        (fun s _ ↦ by simpa using hasDerivAt_const s (0 : ℝ))
        (fun s _ ↦ by simpa only [mul_zero, sub_zero, abs_mul] using
          mul_le_mul_of_nonneg_right (hA_u_bd s) (abs_nonneg _)) t ⟨h0t, le_rfl⟩
    · let z : ℝ → ℝ := fun s ↦ u (-s)
      have hz_d : ∀ s : ℝ, HasDerivAt z (-A_u (-s) * z s) s := fun s ↦ by
        have hd : HasDerivAt z (A_u (-s) * u (-s) * -1) s := by
          simpa only [Function.comp_def, z] using (hu_deriv (-s)).comp s (hasDerivAt_neg s)
        exact hd.congr_deriv (by dsimp [z]; ring)
      have hz_eq := gronwall_unique_of_lip (K := 1) (neg_nonneg.mpr ht0)
        (hu_cont.comp continuous_neg).continuousOn continuousOn_const
        (show z 0 = (0 : ℝ) by simp [z, hu0])
        (v := fun s r ↦ -A_u (-s) * r) (fun s _ ↦ hz_d s)
        (fun s _ ↦ by simpa using hasDerivAt_const s (0 : ℝ))
        (fun s _ ↦ by simpa only [mul_zero, sub_zero, abs_mul, abs_neg] using
          mul_le_mul_of_nonneg_right (hA_u_bd (-s)) (abs_nonneg _))
        (-t) ⟨neg_nonneg.mpr ht0, le_rfl⟩
      simpa [z, neg_neg] using hz_eq
  have hv_sq : ∀ t : ℝ, (v t) ^ 2 = (r' t) ^ 2 := fun t ↦ by
    have h1 : (u t) ^ 2 + (v t) ^ 2 = (r' t) ^ 2 := by
      dsimp [u, v]
      calc _ = ((γ' t).1 ^ 2 + (γ' t).2 ^ 2) * (Real.sin (θ' t) ^ 2 + Real.cos (θ' t) ^ 2) := by
            ring
        _ = (r' t) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one, hr'_sq]
    rw [hu_all t, zero_pow (by norm_num : 2 ≠ 0), zero_add] at h1; exact h1
  have hv0 : v 0 = r' 0 := by
    dsimp [v, θ']; simp only [intervalIntegral.integral_same, add_zero]
    have hr0_ne : r' 0 ≠ 0 := (hrmin.trans (hr'_mem 0).1).ne'; have hsq0 := hr'_sq 0
    rw [hcos0, hsin0]; field_simp [hr0_ne]; linarith
  have hv_all : ∀ t : ℝ, v t = r' t := fun t ↦ by
    by_contra hne
    have hneg : v t = -r' t := (sq_eq_sq_iff_eq_or_eq_neg.mp (hv_sq t)).resolve_left hne
    have hvt_neg : v t < 0 := by linarith [hrmin.trans (hr'_mem t).1]
    have hv0_pos : 0 < v 0 := by linarith [hrmin.trans (hr'_mem 0).1]
    obtain ⟨s₀, _, hs₀⟩ := intermediate_value_uIcc hv_cont.continuousOn
      (Set.mem_uIcc.mpr (Or.inr ⟨hvt_neg.le, hv0_pos.le⟩))
    have hsq0 := hv_sq s₀; rw [hs₀, zero_pow (by norm_num : 2 ≠ 0)] at hsq0
    exact (hrmin.trans (hr'_mem s₀).1).ne' (sq_eq_zero_iff.mp hsq0.symm)
  have hγ'_polar : ∀ t : ℝ, γ' t = polarToCart (r' t) (θ' t) := fun t ↦ by
    have hut := hu_all t; have hvt := hv_all t; dsimp [u, v] at hut hvt
    have hsc := Real.sin_sq_add_cos_sq (θ' t); rw [polarToCart_apply]; ext
    · calc (γ' t).1 = (γ' t).1 * (Real.sin (θ' t) ^ 2 + Real.cos (θ' t) ^ 2) := by rw [hsc, mul_one]
        _ = v t * Real.cos (θ' t) + u t * Real.sin (θ' t) := by dsimp only [u, v]; ring
        _ = r' t * Real.cos (θ' t) := by dsimp only [u, v]; rw [hvt, hut]; ring
    · calc (γ' t).2 = (γ' t).2 * (Real.sin (θ' t) ^ 2 + Real.cos (θ' t) ^ 2) := by rw [hsc, mul_one]
        _ = v t * Real.sin (θ' t) - u t * Real.cos (θ' t) := by dsimp only [u, v]; ring
        _ = r' t * Real.sin (θ' t) := by dsimp only [u, v]; rw [hvt, hut]; ring
  have hex_int : ∃ m : ℤ, θ' T' - θ' 0 = (m : ℝ) * (2 * Real.pi) := by
    have hcos_per : Real.cos (θ' T') = Real.cos (θ' 0) := by
      have h1 := congrArg Prod.fst (hγ'_per 0)
      have hrp : r' T' = r' 0 := by simpa [zero_add] using hr'_per 0
      rw [zero_add, hγ'_polar T', hγ'_polar 0, hrp] at h1
      exact mul_left_cancel₀ (hrmin.trans (hr'_mem 0).1).ne' h1
    have hsin_per : Real.sin (θ' T') = Real.sin (θ' 0) := by
      have h1 := congrArg Prod.snd (hγ'_per 0)
      have hrp : r' T' = r' 0 := by simpa [zero_add] using hr'_per 0
      rw [zero_add, hγ'_polar T', hγ'_polar 0, hrp] at h1
      exact mul_left_cancel₀ (hrmin.trans (hr'_mem 0).1).ne' h1
    rw [Real.cos_eq_cos_iff] at hcos_per
    rcases hcos_per with ⟨m, hm | hm⟩
    · refine ⟨-m, ?_⟩; push_cast; linarith
    · rw [Real.sin_eq_sin_iff] at hsin_per
      rcases hsin_per with ⟨n, hn | hn⟩
      · refine ⟨-n, ?_⟩; push_cast; linarith
      · exfalso
        have hdiff : ((2 * m - 2 * n - 1 : ℤ) : ℝ) * Real.pi = 0 := by push_cast; linarith
        have hzi : (2 * m - 2 * n - 1 : ℤ) = 0 :=
          by exact_mod_cast (mul_eq_zero.mp hdiff).resolve_right Real.pi_ne_zero
        omega
  obtain ⟨m, hm_shift⟩ := hex_int
  have hm_neg : m < 0 := by
    have hneg_diff : θ' T' - θ' 0 < 0 := by
      linarith [(hθ'_lip 0 T' hT'_pos.le).2]
    rw [hm_shift] at hneg_diff
    exact_mod_cast (by nlinarith [Real.pi_pos] : (m : ℝ) < 0)
  let k_turn : ℕ := Int.natAbs m
  have hk_pos : 1 ≤ k_turn := by dsimp [k_turn]; omega
  have hθ'_turn : ∀ t : ℝ, θ' (t + T') = θ' t - (k_turn : ℝ) * (2 * Real.pi) := fun t ↦ by
    have hm_cast : (m : ℝ) = -(k_turn : ℝ) := by
      exact_mod_cast (by dsimp [k_turn]; omega : m = -(k_turn : ℤ))
    rw [hθ'_shift t, hm_shift, hm_cast]; ring
  obtain ⟨τ', hτ'_cont, _, hθ'τ', hτ'θ', _, hτ'_deriv⟩ :=
    exists_biLipschitz_inverse (by norm_num : (0 : ℝ) < 1 / 2) hθ'_cont hθ'_lip
  have hτ'_turn : ∀ θ : ℝ, τ' (θ - (k_turn : ℝ) * (2 * Real.pi)) = τ' θ + T' := fun θ ↦ by
    have hinj : Function.Injective θ' := fun a b hab ↦ by
      have h := congrArg τ' hab; rwa [hτ'θ', hτ'θ'] at h
    exact hinj (by rw [hθ'τ', hθ'_turn, hθ'τ'])
  let ρ' : ℝ → ℝ := fun θ ↦ r' (τ' θ)
  have hρ'_cont : Continuous ρ' := hr'_cont.comp hτ'_cont
  have hρ'_mem : ∀ θ : ℝ, ρ' θ ∈ Set.Ioo rmin rmax := fun θ ↦ hr'_mem (τ' θ)
  have hρ'_kper : ∀ θ : ℝ, ρ' (θ - (k_turn : ℝ) * (2 * Real.pi)) = ρ' θ := fun θ ↦ by
    dsimp [ρ']; rw [hτ'_turn θ, hr'_per]
  have hρ'_deriv : ∀ θ : ℝ, HasDerivAt ρ' (regularizedThetaReparamRHS f g w ε (ρ' θ) θ) θ :=
    fun θ ↦ by
      let t := τ' θ; have hθ't : θ' t = θ := hθ'τ' θ
      have hγd := hγ'_sol.2 t; have hθd := hθ'_deriv t
      have hΩ_eq : Ω' t = regularizedAngularRHS f g w ε (ρ' θ) θ := by
        have hgt := hγ'_polar t
        dsimp only [Ω', ρ']
        rw [hgt, hθ't, regularizedAngularRHS_apply, regularizedPerturbation_apply]
        simp only [polarToCart_apply]
        have halg (r c s sgn fv gv : ℝ) (hr : r ≠ 0) :
            -1 - ε / r ^ 2 * (r * c * fv * (r * s) + sgn * (r * c) * gv) =
              -1 - ε / r * c * (fv * (r * s) + sgn * gv) := by
          field_simp [hr]
        exact halg (r' t) (Real.cos θ) (Real.sin θ) _ _ _ (hrmin.trans (hr'_mem t).1).ne'
      have hΩ_ne : Ω' t ≠ 0 := by
        rw [hΩ_eq]; linarith [hang_bd ε (ρ' θ) θ hε (Set.Ioo_subset_Icc_self (hρ'_mem θ))]
      have hτd : HasDerivAt τ' (Ω' t)⁻¹ θ := hτ'_deriv θ (Ω' t) hΩ_ne hθd
      have hrd : HasDerivAt r' (regularizedRadialRHS f g w ε (ρ' θ) θ) t := by
        have h1 := (by simpa using hγd.hasFDerivAt.fst.hasDerivAt :
          HasDerivAt (fun s ↦ (γ' s).1) (regularizedLienardVectorField f g w ε (γ' t)).1 t).mul
          ((Real.hasDerivAt_cos (θ' t)).comp t hθd)
        have h2 := (by simpa using hγd.hasFDerivAt.snd.hasDerivAt :
          HasDerivAt (fun s ↦ (γ' s).2) (regularizedLienardVectorField f g w ε (γ' t)).2 t).mul
          ((Real.hasDerivAt_sin (θ' t)).comp t hθd)
        have hsum := (h1.add h2).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ (hv_all s).symm)
        refine hsum.congr_deriv ?_
        have hgt := hγ'_polar t; dsimp only [Function.comp_apply]; rw [hgt, hθ't]
        rw [regularizedLienardVectorField_apply, polarToCart_apply, regularizedRadialRHS_apply,
          regularizedPerturbation_apply]
        have hr_eq : r' t = ρ' θ := rfl; rw [← hr_eq]; ring
      refine (hrd.comp θ hτd).congr_deriv ?_
      rw [regularizedThetaReparamRHS_apply, ← hΩ_eq, div_eq_mul_inv]
  let clamp : ℝ → ℝ := fun r ↦ max rmin (min rmax r)
  let v_clamp : ℝ → ℝ → ℝ := fun θ r ↦ regularizedThetaReparamRHS f g w ε (clamp r) θ
  have hv_clamp_lip : ∀ θ r₁ r₂ : ℝ, |v_clamp θ r₁ - v_clamp θ r₂| ≤ L * |r₁ - r₂| := fun θ r₁ r₂ ↦
    (hlip_rhs ε θ (clamp r₁) (clamp r₂) hε ⟨le_max_left _ _, max_le hrmax.le (min_le_left _ _)⟩
      ⟨le_max_left _ _, max_le hrmax.le (min_le_left _ _)⟩).trans
      (mul_le_mul_of_nonneg_left (reg_clamp_lip rmin rmax r₁ r₂) hL)
  have hshift_deriv : ∀ (m : ℤ) (θ : ℝ),
      HasDerivAt (fun s ↦ ρ' (s + (m : ℝ) * (2 * Real.pi)))
        (v_clamp θ (ρ' (θ + (m : ℝ) * (2 * Real.pi)))) θ := fun m θ ↦ by
    have hd := hρ'_deriv (θ + (m : ℝ) * (2 * Real.pi))
    have hcl : clamp (ρ' (θ + (m : ℝ) * (2 * Real.pi))) = ρ' (θ + (m : ℝ) * (2 * Real.pi)) := by
      have hm := Set.Ioo_subset_Icc_self (hρ'_mem (θ + (m : ℝ) * (2 * Real.pi)))
      dsimp [clamp]; rw [min_eq_right hm.2, max_eq_right hm.1]
    have hrhs : regularizedThetaReparamRHS f g w ε (ρ' (θ + (m : ℝ) * (2 * Real.pi)))
        (θ + (m : ℝ) * (2 * Real.pi)) = v_clamp θ (ρ' (θ + (m : ℝ) * (2 * Real.pi))) := by
      dsimp [v_clamp]; rw [hcl]
      simp [regularizedThetaReparamRHS_apply, regularizedRadialRHS_apply,
        regularizedAngularRHS_apply, regularizedPerturbation_apply,
        Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    rw [hrhs] at hd
    simpa only [Function.comp_def, mul_one] using
      hd.comp θ ((hasDerivAt_id' θ).add_const ((m : ℝ) * (2 * Real.pi)))
  have hnoncross_shift : ∀ m₁ m₂ : ℤ,
      (ρ' ((m₁ : ℝ) * (2 * Real.pi)) = ρ' ((m₂ : ℝ) * (2 * Real.pi)) →
        ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          ρ' (θ + (m₁ : ℝ) * (2 * Real.pi)) = ρ' (θ + (m₂ : ℝ) * (2 * Real.pi))) ∧
      (ρ' ((m₁ : ℝ) * (2 * Real.pi)) < ρ' ((m₂ : ℝ) * (2 * Real.pi)) →
        ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          ρ' (θ + (m₁ : ℝ) * (2 * Real.pi)) < ρ' (θ + (m₂ : ℝ) * (2 * Real.pi))) := fun m₁ m₂ ↦ by
    simpa only [zero_add] using noncrossing_two_zone (τ := Real.pi) (T := 2 * Real.pi)
      Real.pi_pos (by linarith [Real.pi_pos]) (v₁ := v_clamp) (v₂ := v_clamp)
      (show ContinuousOn (fun s ↦ ρ' (s + (m₁ : ℝ) * (2 * Real.pi)))
          (Set.Icc 0 (2 * Real.pi)) from
        (hρ'_cont.comp (continuous_id.add continuous_const)).continuousOn)
      (show ContinuousOn (fun s ↦ ρ' (s + (m₂ : ℝ) * (2 * Real.pi)))
          (Set.Icc 0 (2 * Real.pi)) from
        (hρ'_cont.comp (continuous_id.add continuous_const)).continuousOn)
      (fun θ _ ↦ hshift_deriv m₁ θ) (fun θ _ ↦ hshift_deriv m₂ θ)
      (fun θ _ ↦ hshift_deriv m₁ θ) (fun θ _ ↦ hshift_deriv m₂ θ)
      (fun θ _ r₁ r₂ ↦ hv_clamp_lip θ r₁ r₂) (fun θ _ r₁ r₂ ↦ hv_clamp_lip θ r₁ r₂)
  have hstep_fwd : ∀ m₁ m₂ : ℤ,
      ρ' ((m₁ : ℝ) * (2 * Real.pi)) < ρ' ((m₂ : ℝ) * (2 * Real.pi)) →
      ρ' (((m₁ + 1 : ℤ) : ℝ) * (2 * Real.pi)) < ρ' (((m₂ + 1 : ℤ) : ℝ) * (2 * Real.pi)) :=
    fun m₁ m₂ hltm ↦ by
      have h := (hnoncross_shift m₁ m₂).2 hltm (2 * Real.pi) ⟨by positivity, le_rfl⟩
      push_cast at h ⊢; convert h using 2 <;> ring
  have h2pi_eq0 : ρ' 0 = ρ' (-2 * Real.pi) := by
    rcases lt_trichotomy (ρ' 0) (ρ' (-2 * Real.pi)) with hlt | heq | hgt
    · exfalso
      have hstep : ∀ j : ℕ, ρ' ((j : ℝ) * (2 * Real.pi)) <
          ρ' (((j : ℤ) - 1 : ℝ) * (2 * Real.pi)) := fun j ↦ by
        induction j with
        | zero => simpa [neg_mul] using hlt
        | succ k ih =>
            have h := hstep_fwd (k : ℤ) ((k : ℤ) - 1) (by push_cast; exact ih)
            push_cast at h ⊢; convert h using 2; ring
      have hmono : ∀ n : ℕ, 1 ≤ n → ρ' ((n : ℝ) * (2 * Real.pi)) < ρ' 0 := fun n hn ↦ by
        induction n with
        | zero => omega
        | succ n ih =>
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | hpos
            · simpa using hstep 1
            · have hnext : ρ' (((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) <
                  ρ' ((n : ℝ) * (2 * Real.pi)) := by
                push_cast; convert hstep (n + 1) using 2 <;> push_cast <;> ring
              exact hnext.trans (ih hpos)
      have hk_eq := hρ'_kper ((k_turn : ℝ) * (2 * Real.pi))
      rw [sub_self] at hk_eq; linarith [hmono k_turn hk_pos]
    · exact heq
    · exfalso
      have hstep : ∀ j : ℕ, ρ' (((j : ℤ) - 1 : ℝ) * (2 * Real.pi)) <
          ρ' ((j : ℝ) * (2 * Real.pi)) := fun j ↦ by
        induction j with
        | zero => simpa [neg_mul] using hgt
        | succ k ih =>
            have h := hstep_fwd ((k : ℤ) - 1) (k : ℤ) (by push_cast; exact ih)
            push_cast at h ⊢; convert h using 2; ring
      have hmono : ∀ n : ℕ, 1 ≤ n → ρ' 0 < ρ' ((n : ℝ) * (2 * Real.pi)) := fun n hn ↦ by
        induction n with
        | zero => omega
        | succ n ih =>
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | hpos
            · simpa using hstep 1
            · have hnext : ρ' ((n : ℝ) * (2 * Real.pi)) <
                  ρ' (((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) := by
                push_cast; convert hstep (n + 1) using 2 <;> push_cast <;> ring
              exact (ih hpos).trans hnext
      have hk_eq := hρ'_kper ((k_turn : ℝ) * (2 * Real.pi))
      rw [sub_self] at hk_eq; linarith [hmono k_turn hk_pos]
  have hper_Icc : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ρ' θ = ρ' (θ - 2 * Real.pi) := by
    have h := (hnoncross_shift 0 (-1)).1 (by simpa [neg_mul] using h2pi_eq0)
    intro θ hθ; have h1 := h θ hθ; push_cast at h1; simpa [sub_eq_add_neg, neg_mul] using h1
  have hshift_nat : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) (2 * Real.pi) →
      ρ' (s + (n : ℝ) * (2 * Real.pi)) = ρ' s := fun n ↦ by
    induction n with
    | zero => intro s _; simp
    | succ n ih =>
        have h0_eq : ρ' (((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) = ρ' 0 := by
          have hrew : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = 2 * Real.pi + (n : ℝ) * (2 * Real.pi) :=
            by push_cast; ring
          rw [hrew, ih (2 * Real.pi) ⟨by positivity, le_rfl⟩]
          simpa using hper_Icc (2 * Real.pi) ⟨by positivity, le_rfl⟩
        have h := (hnoncross_shift ((n + 1 : ℕ) : ℤ) 0).1 (by push_cast; simpa using h0_eq)
        intro s hs; have h1 := h s hs; push_cast at h1; simpa using h1
  have hρ'_kshift : ∀ (j : ℕ) (w' : ℝ),
      ρ' (w' + (j : ℝ) * ((k_turn : ℝ) * (2 * Real.pi))) = ρ' w' := fun j w' ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
        have h1 := hρ'_kper (w' + ((j + 1 : ℕ) : ℝ) * ((k_turn : ℝ) * (2 * Real.pi)))
        rw [show w' + ((j + 1 : ℕ) : ℝ) * ((k_turn : ℝ) * (2 * Real.pi)) -
          (k_turn : ℝ) * (2 * Real.pi) = w' + (j : ℝ) * ((k_turn : ℝ) * (2 * Real.pi)) by
          push_cast; ring] at h1
        exact h1.symm.trans ih
  have hρ'_per : ∀ θ : ℝ, ρ' (θ + 2 * Real.pi) = ρ' θ := fun θ ↦ by
    have hk_pos_real : 0 < (k_turn : ℝ) * (2 * Real.pi) := by
      have : (1 : ℝ) ≤ (k_turn : ℝ) := by exact_mod_cast hk_pos
      positivity
    let j : ℕ := Int.toNat ⌈max 0 (-θ) / ((k_turn : ℝ) * (2 * Real.pi))⌉
    let shift := (j : ℝ) * ((k_turn : ℝ) * (2 * Real.pi))
    have hshift_ge : -θ ≤ shift := by
      have hnonneg := Int.ceil_nonneg (div_nonneg (le_max_left (0 : ℝ) (-θ)) hk_pos_real.le)
      have hj_eq : (j : ℝ) = (⌈max 0 (-θ) / ((k_turn : ℝ) * (2 * Real.pi))⌉ : ℝ) := by
        dsimp only [j]; exact_mod_cast Int.toNat_of_nonneg hnonneg
      have h1 : max 0 (-θ) / ((k_turn : ℝ) * (2 * Real.pi)) ≤ (j : ℝ) := by
        rw [hj_eq]; exact Int.le_ceil _
      exact (le_max_right 0 (-θ)).trans ((div_le_iff₀ hk_pos_real).mp h1)
    let w' := θ + shift
    have hw_nn : 0 ≤ w' := by dsimp [w']; linarith
    have h2pi : 0 < 2 * Real.pi := by positivity
    let n : ℕ := Int.toNat ⌊w' / (2 * Real.pi)⌋
    have hn_cast : (n : ℝ) = (⌊w' / (2 * Real.pi)⌋ : ℝ) := by
      dsimp [n]
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (div_nonneg hw_nn h2pi.le))
    let s := w' - (n : ℝ) * (2 * Real.pi)
    have hs_mem : s ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have hfl := (le_div_iff₀ h2pi).mp (Int.floor_le (w' / (2 * Real.pi)))
      have hlt := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (w' / (2 * Real.pi)))
      dsimp [s]; rw [hn_cast]; exact ⟨by linarith, by linarith⟩
    have h1 := hρ'_kshift j (θ + 2 * Real.pi)
    have h2 := hρ'_kshift j θ
    rw [show θ + 2 * Real.pi + shift = s + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by
      dsimp [w', s, shift]; push_cast; ring, hshift_nat (n + 1) s hs_mem] at h1
    change ρ' w' = ρ' θ at h2
    rw [show w' = s + (n : ℝ) * (2 * Real.pi) by dsimp [s]; ring, hshift_nat n s hs_mem] at h2
    exact h1.symm.trans h2
  refine ⟨ρ', ⟨hρ'_cont, hρ'_deriv, hρ'_per⟩, hρ'_mem, ?_⟩
  rw [← hγ'_range]; ext p; constructor
  · rintro ⟨θ, rfl⟩; refine ⟨τ' θ, ?_⟩
    dsimp [ρ']; rw [hγ'_polar (τ' θ), hθ'τ' θ, polarToCart_apply]
  · rintro ⟨t, rfl⟩; refine ⟨θ' t, ?_⟩; dsimp [ρ']; rw [hτ'θ' t, hγ'_polar t, polarToCart_apply]

/-- Lifts a simple positive zero $a > 0$ of $F_{0,w}$ to a unique isolated regularized limit cycle
$\Gamma$ inside the $\delta$-annulus around radius $a$. -/
theorem lifting_regularizedRadialSol_to_limitCycle {f g : ℝ[X]} {w a f' : ℝ}
    (hw : 0 < w) (ha_pos : 0 < a) (hfa : regularizedAveragedFunc f g w a = 0)
    (hd : HasDerivAt (regularizedAveragedFunc f g w) f' a) (hf' : f' ≠ 0) :
    ∃ δ₀ ∈ Set.Ioo 0 (a / 2), ∀ δ ∈ Set.Ioc 0 δ₀, ∃ ε₀ > 0,
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        ∃ Γ : Set (ℝ × ℝ), IsRegularizedLimitCycle f g w ε Γ ∧
          Γ ⊆ {p : ℝ × ℝ | (a - δ) ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < (a + δ) ^ 2} ∧
          ∀ Γ' : Set (ℝ × ℝ), IsRegularizedPeriodicOrbit f g w ε Γ' →
            Γ' ⊆ {p : ℝ × ℝ | (a - δ) ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < (a + δ) ^ 2} →
            Γ' = Γ := by
  obtain ⟨δ₀, hδ₀_mem, hrad⟩ := regularized_simple_root_radial_exists hw ha_pos hfa hd hf'
  refine ⟨δ₀, hδ₀_mem, fun δ hδ ↦ ?_⟩
  have hrmin : 0 < a - δ := by linarith [hδ.2, hδ₀_mem.2]
  have hrmax : a - δ < a + δ := by linarith [hδ.1]
  obtain ⟨ε₁, hε₁, MA, hMA, _, _, L, hL, _, _, _, hMA_bd, _, hcart_bd, hang_bd, hlip_rhs, _⟩ :=
    exists_reg_annulus_bounds f g hw hrmin hrmax
  let ε₁' := min ε₁ (a - δ) / (2 * (MA + 1))
  have hε₁' : 0 < ε₁' := div_pos (lt_min hε₁ hrmin) (by positivity)
  have hε₁'_le_rmin : ε₁' ≤ (a - δ) / (2 * (MA + 1)) :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  have hε₁'_le_ε₁ : ε₁' ≤ ε₁ :=
    (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (div_le_self hε₁.le (by linarith))
  obtain ⟨ε₂, hε₂, hsol⟩ := hrad δ hδ
  refine ⟨min ε₁' ε₂, lt_min hε₁' hε₂, fun ε hε_ne hε ↦ ?_⟩
  have hε_1' : |ε| < ε₁' := lt_of_lt_of_le hε (min_le_left _ _)
  have hε_1 : |ε| < ε₁ := lt_of_lt_of_le hε_1' hε₁'_le_ε₁
  have hε_2 : |ε| < ε₂ := lt_of_lt_of_le hε (min_le_right _ _)
  obtain ⟨⟨ρ, hρ_sol, _, hρ_mem⟩, hρ_uniq⟩ := hsol ε hε_ne hε_2
  let Γ := Set.range (fun θ ↦ polarToCart (ρ θ) θ)
  obtain ⟨hΓ_per, hΓ_sub⟩ := lift_regularizedRadialSol_to_periodicOrbit hw hrmin hrmax hε_1
    (fun ε' r θ hε' hr ↦
      ⟨(hang_bd ε' r θ hε' hr).1, (hang_bd ε' r θ hε' hr).2.1, (hang_bd ε' r θ hε' hr).2.2.1⟩)
    hρ_sol hρ_mem
  let W := {p : ℝ × ℝ | (a - δ) ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < (a + δ) ^ 2}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
  have huniq_ann : ∀ Γ' : Set (ℝ × ℝ), IsRegularizedPeriodicOrbit f g w ε Γ' → Γ' ⊆ W → Γ' = Γ :=
    fun Γ' hΓ'_per hΓ'_W ↦ by
      obtain ⟨ρ', hρ'_sol, hρ'_mem, hρ'_range⟩ := regPeriodicOrbit_in_annulus_eq_radial_range
        hw hrmin hrmax hε₁' hε₁'_le_rmin hMA hL hε_1' hMA_bd hcart_bd
        (fun ε' r θ hε' hr ↦ (hang_bd ε' r θ (hε'.trans_le hε₁'_le_ε₁) hr).1)
        (fun ε' θ r₁ r₂ hε' hr₁ hr₂ ↦ hlip_rhs ε' θ r₁ r₂ (hε'.trans_le hε₁'_le_ε₁) hr₁ hr₂)
        hΓ'_per hΓ'_W
      rw [← hρ'_range, hρ_uniq ρ' ρ hρ'_sol hρ_sol
        (fun θ ↦ Set.Ioo_subset_Icc_self (hρ'_mem θ))
        (fun θ ↦ Set.Ioo_subset_Icc_self (hρ_mem θ))]
  exact ⟨Γ, ⟨hΓ_per, W, hW_open, hΓ_sub, huniq_ann⟩, hΓ_sub, huniq_ann⟩

/-- Single-root bifurcation theorem for `regularizedLienardVectorField`. -/
theorem regularized_bifurcatesFromCenterCircle_of_simple_root {f g : ℝ[X]} {w a f' : ℝ}
    (hw : 0 < w) (ha_pos : 0 < a) (hfa : regularizedAveragedFunc f g w a = 0)
    (hd : HasDerivAt (regularizedAveragedFunc f g w) f' a) (hf' : f' ≠ 0) :
    ∃ Γ : ℝ → Set (ℝ × ℝ), RegularizedBifurcatesFromCenterCircle f g w a Γ := by
  obtain ⟨δ₀, hδ₀_mem, hlim⟩ := lifting_regularizedRadialSol_to_limitCycle hw ha_pos hfa hd hf'
  obtain ⟨ε_base, hε_base, hΓ_base⟩ := hlim δ₀ ⟨hδ₀_mem.1, le_rfl⟩
  classical
  let Γ : ℝ → Set (ℝ × ℝ) := fun ε ↦
    if h : 0 < |ε| ∧ |ε| < ε_base then Classical.choose (hΓ_base ε h.1 h.2) else ∅
  refine ⟨Γ, fun δ hδ ↦ ?_⟩
  let δ' := min δ δ₀
  obtain ⟨ε', hε', hΓ'⟩ := hlim δ' ⟨lt_min hδ hδ₀_mem.1, min_le_right _ _⟩
  refine ⟨min ε_base ε', lt_min hε_base hε', fun ε hε_ne hε ↦ ?_⟩
  have hε_b : |ε| < ε_base := lt_of_lt_of_le hε (min_le_left _ _)
  have hΓ_eq : Γ ε = Classical.choose (hΓ_base ε hε_ne hε_b) := by
    simp only [Γ, hε_ne, hε_b, and_self, ↓reduceDIte]
  have hspec_base := Classical.choose_spec (hΓ_base ε hε_ne hε_b)
  obtain ⟨Γ₁, hΓ₁_lc, hΓ₁_sub, _⟩ := hΓ' ε hε_ne (lt_of_lt_of_le hε (min_le_right _ _))
  have hΓ₁_sub_base : Γ₁ ⊆
      {p : ℝ × ℝ | (a - δ₀) ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < (a + δ₀) ^ 2} :=
    fun p hp ↦ by
      have h := hΓ₁_sub hp; have hδ'_le : δ' ≤ δ₀ := min_le_right _ _
      have h1 : 0 < a - δ₀ := by linarith [hδ₀_mem.2]
      have h2 : 0 < a - δ' := by linarith
      refine ⟨lt_of_le_of_lt (sq_le_sq.mpr ?_) h.1, lt_of_lt_of_le h.2 (sq_le_sq.mpr ?_)⟩
      · rw [abs_of_pos h1, abs_of_pos h2]; linarith
      · rw [abs_of_pos (by linarith [lt_min hδ hδ₀_mem.1]), abs_of_pos (by linarith [hδ₀_mem.1])]
        linarith
  have hΓ_ident : Γ ε = Γ₁ := by
    rw [hΓ_eq]; exact (hspec_base.2.2 Γ₁ hΓ₁_lc.1 hΓ₁_sub_base).symm
  rw [hΓ_ident]; refine ⟨hΓ₁_lc, fun p hp ↦ ?_⟩
  have h := hΓ₁_sub hp; have hδ'_le : δ' ≤ δ := min_le_left _ _
  have h2 : 0 < a - δ' := by linarith [min_le_right δ δ₀, hδ₀_mem.2]
  have hsum_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := lt_of_lt_of_le (sq_pos_of_pos h2) h.1.le
  have hlo : a - δ' < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    have := Real.sqrt_lt_sqrt (sq_nonneg _) h.1; rwa [Real.sqrt_sq h2.le] at this
  have hhi : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < a + δ' := by
    have := Real.sqrt_lt_sqrt hsum_pos.le h.2
    rwa [Real.sqrt_sq (by linarith [lt_min hδ hδ₀_mem.1])] at this
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Multi-root bifurcation theorem for `regularizedLienardVectorField`. -/
theorem regularized_bifurcatesFromCenterCircle_of_forall_simple_roots {f g : ℝ[X]} {w : ℝ} {k : ℕ}
    {a f' : Fin k → ℝ} (hw : 0 < w) (ha_inj : Function.Injective a)
    (ha_pos : ∀ i : Fin k, 0 < a i)
    (hfa : ∀ i : Fin k, regularizedAveragedFunc f g w (a i) = 0)
    (hd : ∀ i : Fin k, HasDerivAt (regularizedAveragedFunc f g w) (f' i) (a i))
    (hf' : ∀ i : Fin k, f' i ≠ 0) :
    ∃ Γ : Fin k → ℝ → Set (ℝ × ℝ),
      (∀ i : Fin k, RegularizedBifurcatesFromCenterCircle f g w (a i) (Γ i)) ∧
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        ∀ i j : Fin k, i ≠ j → Disjoint (Γ i ε) (Γ j ε) := by
  have hex : ∀ i : Fin k, ∃ Γi, RegularizedBifurcatesFromCenterCircle f g w (a i) Γi := fun i ↦
    regularized_bifurcatesFromCenterCircle_of_simple_root hw (ha_pos i) (hfa i) (hd i) (hf' i)
  choose Γ hΓ_bif using hex
  by_cases hk : k = 0
  · subst hk; exact ⟨Γ, hΓ_bif, 1, zero_lt_one, fun _ _ _ i ↦ i.elim0⟩
  have huniv : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hk⟩,
    Finset.mem_univ _⟩
  let offDiag := (Finset.univ : Finset (Fin k)).offDiag
  by_cases hoff : offDiag.Nonempty
  · let sep := offDiag.inf' hoff fun p ↦ |a p.1 - a p.2| / 3
    have hsep_pos : 0 < sep := (Finset.lt_inf'_iff hoff).mpr fun p hp ↦ by
      rw [Finset.mem_offDiag] at hp
      have := abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hp.2.2 (ha_inj heq))
      positivity
    have hex_ε : ∀ i : Fin k, ∃ εi > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < εi →
        IsRegularizedLimitCycle f g w ε (Γ i ε) ∧
          ∀ p ∈ Γ i ε, |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - a i| < sep :=
      fun i ↦ hΓ_bif i sep hsep_pos
    choose εi hεi_pos hεi_spec using hex_ε
    let ε₀ := Finset.univ.inf' huniv εi
    refine ⟨Γ, hΓ_bif, ε₀, (Finset.lt_inf'_iff huniv).mpr fun i _ ↦ hεi_pos i,
      fun ε hε_ne hε i j hij ↦ ?_⟩
    rw [Set.disjoint_left]; intro p hpi hpj
    have h1 := (hεi_spec i ε hε_ne (hε.trans_le (Finset.inf'_le εi (Finset.mem_univ i)))).2 p hpi
    have h2 := (hεi_spec j ε hε_ne (hε.trans_le (Finset.inf'_le εi (Finset.mem_univ j)))).2 p hpj
    have hsep_ij : sep ≤ |a i - a j| / 3 := by
      dsimp only [sep]
      exact Finset.inf'_le (s := offDiag) (fun p : Fin k × Fin k ↦ |a p.1 - a p.2| / 3)
        (b := (i, j)) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)
    have htri : |a i - a j| ≤ |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - a i| +
        |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - a j| := by
      calc |a i - a j| = |(Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - a j) -
            (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - a i)| := by ring_nf
        _ ≤ _ := abs_sub _ _
        _ = _ := add_comm _ _
    have hpos_ij : 0 < |a i - a j| := abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hij (ha_inj heq))
    linarith
  · refine ⟨Γ, hΓ_bif, 1, zero_lt_one, fun _ _ _ i j hij ↦ False.elim ?_⟩
    exact hoff ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩⟩

end Papers.arxiv_2307_09599

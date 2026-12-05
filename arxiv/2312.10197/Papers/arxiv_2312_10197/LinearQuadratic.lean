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

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2312_10197.Examples

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2312_10197.OptimalControl
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Linear-Quadratic (LQ) Running Costs and Quadratic Cost Structure

Formalizes the linear-quadratic (LQ) optimal control cost reductions in Section 4 (`\label{sec:eg}`,
lines 471–503) of `arXiv:2312.10197v1` under standard Lean axioms:

1. **LQ running cost and Assumption 1 verification**:
   `lqRunningCost` ($L(\gamma, u) = \langle \gamma, Q \gamma \rangle + \langle u, R u \rangle$) and
   `satisfiesRunningCostAssumption_lqRunningCost` whenever $Q \succeq 0$, $R \succ 0$, and
   $Q P_E^\perp x = Q x$.
2. **Pomet's quadratic representation (`\cite{hindawi2011mass}[Theorem 2.2]`)**:
   `exists_quadratic_representation_lqCost` proving from first principles via Lax–Milgram on the
   zero-endpoint $L^2$ control subspace that
   $c(x, y) = \langle x, D x \rangle - \langle x, E y \rangle + \langle y, F y \rangle$ with
   positive definite $D, F \in \mathbb{R}^{d \times d}$.
3. **Scalar last-coordinate reductions and 3D index counterexample**:
   `optimalControlCost_lqRunningCost_lastCoordState` for general $d \ge 1$,
   `optimalControlCost_lqRunningCost_lastCoordState_fin_two` for $d = 2$, and
   `counterexample_lq_entry_index_d3` showing that $D_{22} \ne D_{33}$ when $d = 3$.

## Main declarations

- `Papers.arxiv_2312_10197.lqRunningCost`
- `Papers.arxiv_2312_10197.satisfiesRunningCostAssumption_lqRunningCost`
- `Papers.arxiv_2312_10197.exists_quadratic_representation_lqCost`
- `Papers.arxiv_2312_10197.optimalControlCost_lqRunningCost_lastCoordState`
- `Papers.arxiv_2312_10197.optimalControlCost_lqRunningCost_lastCoordState_fin_two`
- `Papers.arxiv_2312_10197.counterexample_lq_entry_index_d3`

## Source correspondence

Formalizes Section 4 (`\label{sec:eg}`, lines 471–503) of
`autosam.tex` (`arXiv:2312.10197v1`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2312_10197

/-- Linear-quadratic (LQ) running cost
$L(\gamma, u) = \langle \gamma, Q \gamma \rangle + \langle u, R u \rangle$. -/
def lqRunningCost {d m : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  p.1.ofLp ⬝ᵥ (Q *ᵥ p.1.ofLp) + p.2.ofLp ⬝ᵥ (R *ᵥ p.2.ofLp)

/-- Defining quadratic-form formula for `lqRunningCost`. -/
theorem lqRunningCost_def {d m : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) :
    lqRunningCost Q R p =
      p.1.ofLp ⬝ᵥ (Q *ᵥ p.1.ofLp) + p.2.ofLp ⬝ᵥ (R *ᵥ p.2.ofLp) := rfl

/-- Evaluation of `lqRunningCost` on a state-control pair `(γ, u)`. -/
@[simp, grind =]
theorem lqRunningCost_apply {d m : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (γ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin m)) :
    lqRunningCost Q R (γ, u) =
      γ.ofLp ⬝ᵥ (Q *ᵥ γ.ofLp) + u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) := rfl

private lemma posSemidef_dotProduct_mulVec_nonneg {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosSemidef) (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v

private lemma symm_dotProduct_mulVec_comm {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsSymm) (u v : Fin k → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [← Matrix.dotProduct_transpose_mulVec, hM.eq, dotProduct_comm]

private lemma quadForm_convex_comb {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsSymm) (u v : Fin k → ℝ) (α : ℝ) :
    (α • u + (1 - α) • v) ⬝ᵥ (M *ᵥ (α • u + (1 - α) • v)) =
      α * (u ⬝ᵥ (M *ᵥ u)) + (1 - α) * (v ⬝ᵥ (M *ᵥ v)) -
        α * (1 - α) * ((u - v) ⬝ᵥ (M *ᵥ (u - v))) := by
  have hcross := symm_dotProduct_mulVec_comm hM v u
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
    add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    hcross]
  ring

private lemma posDef_exists_coercive_const {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : EuclideanSpace ℝ (Fin m), c * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) := by
  by_cases hm : m = 0
  · subst hm; exact ⟨1, zero_lt_one, fun u ↦ by simp [Subsingleton.elim u 0]⟩
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
    let f : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦ w.ofLp ⬝ᵥ (R *ᵥ w.ofLp)
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1).exists_isMinOn
        (NormedSpace.sphere_nonempty.mpr zero_le_one)
        (by unfold f; fun_prop : Continuous f).continuousOn
    have hw₀_norm : ‖w₀‖ = 1 := by simpa using hw₀_mem
    have hw₀_ne : w₀.ofLp ≠ 0 := fun h0 ↦ by
      have : w₀ = 0 := WithLp.ofLp_injective 2 h0
      simp [this] at hw₀_norm
    refine ⟨f w₀, by simpa [f] using (Matrix.posDef_iff_dotProduct_mulVec.mp hR).2 hw₀_ne,
      fun u ↦ ?_⟩
    by_cases hu : u = 0
    · simp [hu]
    · have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hfw : f w₀ ≤ f (‖u‖⁻¹ • u) :=
        hw₀_min (by simp [norm_smul, inv_mul_cancel₀ hunorm.ne'])
      have hfw_eq : f (‖u‖⁻¹ • u) = (‖u‖⁻¹) ^ 2 * (u.ofLp ⬝ᵥ (R *ᵥ u.ofLp)) := by
        have hw_lp : (‖u‖⁻¹ • u).ofLp = ‖u‖⁻¹ • u.ofLp := rfl
        simp only [f, hw_lp, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [hfw_eq] at hfw
      have hmul := mul_le_mul_of_nonneg_left hfw (sq_nonneg ‖u‖)
      have hcancel : ‖u‖ ^ 2 * ((‖u‖⁻¹) ^ 2 * (u.ofLp ⬝ᵥ (R *ᵥ u.ofLp))) =
          u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) := by field_simp [hunorm.ne']
      linarith

/-- Whenever $Q \succeq 0$, $R \succ 0$, and $Q P_E^\perp = Q$, `lqRunningCost Q R` satisfies
`SatisfiesRunningCostAssumption A`. -/
theorem satisfiesRunningCostAssumption_lqRunningCost {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQ_orth : ∀ x : EuclideanSpace ℝ (Fin d), Q *ᵥ (projEquilibriumOrth A x).ofLp = Q *ᵥ x.ofLp) :
    SatisfiesRunningCostAssumption A (lqRunningCost Q R) := by
  obtain ⟨cR, hcR_pos, hcR_bound⟩ := posDef_exists_coercive_const hR
  refine ⟨⟨0, fun γ u ↦ ?_⟩, ⟨2 * cR, by positivity, fun γ η u v α hα ↦ ?_⟩, fun γ u ↦ ?_⟩
  · simp only [lqRunningCost_apply, zero_mul]
    linarith [posSemidef_dotProduct_mulVec_nonneg hQ γ.ofLp,
      posSemidef_dotProduct_mulVec_nonneg hR.posSemidef u.ofLp]
  · have hα_pos : 0 < α := hα.1
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
    have hQ_comb := quadForm_convex_comb hQ.isHermitian.isSymm γ.ofLp η.ofLp α
    have hR_comb := quadForm_convex_comb hR.isHermitian.isSymm u.ofLp v.ofLp α
    have hQ_diff := posSemidef_dotProduct_mulVec_nonneg hQ (γ.ofLp - η.ofLp)
    have hR_diff := hcR_bound (u - v)
    simp only [lqRunningCost_apply]
    change (α • γ.ofLp + (1 - α) • η.ofLp) ⬝ᵥ (Q *ᵥ (α • γ.ofLp + (1 - α) • η.ofLp)) +
        (α • u.ofLp + (1 - α) • v.ofLp) ⬝ᵥ (R *ᵥ (α • u.ofLp + (1 - α) • v.ofLp)) ≤ _
    rw [hQ_comb, hR_comb]
    have h1 : 0 ≤ α * (1 - α) * ((γ.ofLp - η.ofLp) ⬝ᵥ (Q *ᵥ (γ.ofLp - η.ofLp))) := by positivity
    have h2 : α * (1 - α) * (cR * ‖u - v‖ ^ 2) ≤
        α * (1 - α) * ((u.ofLp - v.ofLp) ⬝ᵥ (R *ᵥ (u.ofLp - v.ofLp))) :=
      mul_le_mul_of_nonneg_left hR_diff (by positivity)
    linarith
  · simp only [lqRunningCost_apply]; congr 1
    calc
      γ.ofLp ⬝ᵥ (Q *ᵥ γ.ofLp) = γ.ofLp ⬝ᵥ (Q *ᵥ (projEquilibriumOrth A γ).ofLp) := by rw [hQ_orth]
      _ = (projEquilibriumOrth A γ).ofLp ⬝ᵥ (Q *ᵥ γ.ofLp) :=
        symm_dotProduct_mulVec_comm hQ.isHermitian.isSymm γ.ofLp (projEquilibriumOrth A γ).ofLp
      _ = (projEquilibriumOrth A γ).ofLp ⬝ᵥ (Q *ᵥ (projEquilibriumOrth A γ).ofLp) := by rw [hQ_orth]

private lemma integrableOn_matQuad_of_continuousOn {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    {f g : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    IntegrableOn (fun t : ℝ ↦ (f t).ofLp ⬝ᵥ (Q *ᵥ (g t).ofLp)) (Ioc 0 1) volume := by
  let ofLpCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearMap
  exact (((Continuous.dotProduct continuous_fst continuous_snd).comp_continuousOn
    ((ofLpCLM.continuous.comp_continuousOn hf).prodMk
      ((Q.mulVecLin.toContinuousLinearMap.comp ofLpCLM).continuous.comp_continuousOn
        hg))).integrableOn_Icc).mono_set Ioc_subset_Icc_self

private lemma abs_dotProduct_mulVec_le {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (u v : EuclideanSpace ℝ (Fin k)) :
    |u.ofLp ⬝ᵥ (M *ᵥ v.ofLp)| ≤ ‖matApply M‖ * ‖u‖ * ‖v‖ := by
  rw [show u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = ⟪u, matApply M v⟫ by
    simp [PiLp.inner_apply, dotProduct, mul_comm]]
  calc
    |⟪u, matApply M v⟫| ≤ ‖u‖ * ‖matApply M v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖matApply M‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((matApply M).le_opNorm v) (norm_nonneg u)
    _ = ‖matApply M‖ * ‖u‖ * ‖v‖ := by ring

private lemma integrableOn_matQuad_of_memLp {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ)
    {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 1)))
    (hv : MemLp v 2 (volume.restrict (Ioc 0 1))) :
    IntegrableOn (fun t : ℝ ↦ (u t).ofLp ⬝ᵥ (R *ᵥ (v t).ofLp)) (Ioc 0 1) volume := by
  let ofLpCLM : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap
  have haesm : AEStronglyMeasurable
      (fun t : ℝ ↦ (u t).ofLp ⬝ᵥ (R *ᵥ (v t).ofLp)) (volume.restrict (Ioc 0 1)) :=
    (Continuous.dotProduct continuous_fst continuous_snd).comp_aestronglyMeasurable
      ((ofLpCLM.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).prodMk
        ((R.mulVecLin.toContinuousLinearMap.comp ofLpCLM).continuous.comp_aestronglyMeasurable
          hv.aestronglyMeasurable))
  refine (((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu).add
    ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv) |>.const_mul
      ‖matApply R‖).mono' haesm (.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  have hdot := abs_dotProduct_mulVec_le R (u t) (v t)
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖u t‖ - ‖v t‖), norm_nonneg (matApply R)]

private lemma l2_integral_sq_norm_Ioc01 {m : ℕ}
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    ∫ t in Ioc (0 : ℝ) 1, ‖u t‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq u, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]

private lemma continuous_memLp_Ioc01 {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    (((hf.norm.pow 2).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)

private lemma l2_integral_norm_mul_le {m : ℕ}
    (u v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    IntegrableOn (fun t : ℝ ↦ ‖u t‖ * ‖v t‖) (Ioc 0 1) volume ∧
      ∫ t in Ioc (0 : ℝ) 1, ‖u t‖ * ‖v t‖ ≤ ‖u‖ * ‖v‖ := by
  have h1 : IntegrableOn (fun t : ℝ ↦ ‖u t‖ ^ 2) (Ioc 0 1) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have h2 : IntegrableOn (fun t : ℝ ↦ ‖v t‖ ^ 2) (Ioc 0 1) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have h3 : IntegrableOn (fun t : ℝ ↦ ‖u t‖ * ‖v t‖) (Ioc 0 1) volume :=
    (h1.add h2).mono' ((Lp.aestronglyMeasurable u).norm.mul (Lp.aestronglyMeasurable v).norm)
      (.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (‖u t‖ - ‖v t‖)])
  refine ⟨h3, ?_⟩
  have hq1 : 0 ≤ ∫ t in Ioc (0 : ℝ) 1, (‖v‖ * ‖u t‖ - ‖u‖ * ‖v t‖) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h1' : IntegrableOn (fun t : ℝ ↦ ‖v‖ ^ 2 * ‖u t‖ ^ 2) (Ioc 0 1) volume := h1.const_mul _
  have h3' : IntegrableOn (fun t : ℝ ↦ 2 * ‖v‖ * ‖u‖ * (‖u t‖ * ‖v t‖)) (Ioc 0 1) volume := by
    rw [IntegrableOn]
    simpa only [mul_assoc] using h3.const_mul (2 * ‖v‖ * ‖u‖)
  have h2' : IntegrableOn (fun t : ℝ ↦ ‖u‖ ^ 2 * ‖v t‖ ^ 2) (Ioc 0 1) volume := h2.const_mul _
  have h13' : IntegrableOn
      (fun t : ℝ ↦ ‖v‖ ^ 2 * ‖u t‖ ^ 2 - 2 * ‖v‖ * ‖u‖ * (‖u t‖ * ‖v t‖))
      (Ioc 0 1) volume := h1'.sub h3'
  have hint_eq : (∫ t in Ioc (0 : ℝ) 1, (‖v‖ * ‖u t‖ - ‖u‖ * ‖v t‖) ^ 2) =
      (∫ t in Ioc (0 : ℝ) 1, (‖v‖ ^ 2 * ‖u t‖ ^ 2 - 2 * ‖v‖ * ‖u‖ * (‖u t‖ * ‖v t‖))) +
        ∫ t in Ioc (0 : ℝ) 1, ‖u‖ ^ 2 * ‖v t‖ ^ 2 := by
    rw [← integral_add h13' h2']
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    ring
  rw [hint_eq, integral_sub h1' h3', integral_const_mul, integral_const_mul, integral_const_mul,
    l2_integral_sq_norm_Ioc01 u, l2_integral_sq_norm_Ioc01 v] at hq1
  by_cases hu0 : ‖u‖ = 0
  · have hae0 : ∀ᵐ t ∂volume.restrict (Ioc 0 1), ‖u t‖ = 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) h1).mp
        (by rw [l2_integral_sq_norm_Ioc01 u, hu0]; ring)] with t ht using sq_eq_zero_iff.mp ht
    rw [integral_eq_zero_of_ae (by filter_upwards [hae0] with t ht; simp [ht]), hu0, zero_mul]
  · by_cases hv0 : ‖v‖ = 0
    · have hae0 : ∀ᵐ t ∂volume.restrict (Ioc 0 1), ‖v t‖ = 0 := by
        filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) h2).mp
          (by rw [l2_integral_sq_norm_Ioc01 v, hv0]; ring)] with t ht using sq_eq_zero_iff.mp ht
      rw [integral_eq_zero_of_ae (by filter_upwards [hae0] with t ht; simp [ht]), hv0, mul_zero]
    · have : 0 < 2 * ‖v‖ * ‖u‖ := by have := norm_nonneg u; have := norm_nonneg v; positivity
      nlinarith

private lemma duhamelTrajectory_lp_add {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (u v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    duhamelTrajectory A B 0 (u + v) t =
      duhamelTrajectory A B 0 u t + duhamelTrajectory A B 0 v t := by
  have h := duhamelTrajectory_smul_add_smul A B 1 1 0 0 (Lp.memLp u) (Lp.memLp v) t ht
  simpa only [smul_zero, add_zero, one_smul] using h

private lemma duhamelTrajectory_lp_smul {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (c : ℝ) (u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    duhamelTrajectory A B 0 (c • u) t = c • duhamelTrajectory A B 0 u t := by
  have h := duhamelTrajectory_smul_add_smul A B c 0 0 0 (Lp.memLp u) (Lp.memLp 0) t ht
  simpa only [smul_zero, zero_smul, add_zero] using h

private lemma lqTraj_norm_le {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖duhamelTrajectory A B 0 u t‖ ≤
      (exists_duhamelTrajectory_norm_bound A B).choose_spec.choose * ‖u‖ := by
  have hb :=
    (exists_duhamelTrajectory_norm_bound A B).choose_spec.choose_spec.2.2.2 0 (Lp.memLp u) t ht
  rw [l2_integral_sq_norm_Ioc01 u, show (‖u‖ ^ 2) ^ (1 / 2 : ℝ) = ‖u‖ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg u)]; norm_num] at hb
  simpa using hb

private lemma lqTraj_continuousOn {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    ContinuousOn (duhamelTrajectory A B x u) (Icc 0 1) := by
  simpa [uIcc_of_le (zero_le_one' ℝ)] using
    (absolutelyContinuousOnInterval_duhamelTrajectory A B x (Lp.memLp u)).continuousOn

private lemma lqExp_continuousOn {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t : ℝ ↦ WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x.ofLp)) (Icc 0 1) := by
  rw [show (fun t : ℝ ↦ WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x.ofLp)) =
      duhamelTrajectory A B x (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin m))) from
    funext fun t ↦ WithLp.ofLp_injective 2 (by ext i; simp [ofLp_duhamelTrajectory])]
  simpa [uIcc_of_le (zero_le_one' ℝ)] using
    (absolutelyContinuousOnInterval_duhamelTrajectory A B x
      (continuous_memLp_Ioc01
        (continuous_const (y := (0 : EuclideanSpace ℝ (Fin m)))))).continuousOn

private lemma lqBilin_integrableOn {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    IntegrableOn
      (fun t : ℝ ↦ (duhamelTrajectory A B 0 u t).ofLp ⬝ᵥ (Q *ᵥ (duhamelTrajectory A B 0 v t).ofLp) +
        (u t).ofLp ⬝ᵥ (R *ᵥ (v t).ofLp)) (Ioc 0 1) volume :=
  (integrableOn_matQuad_of_continuousOn Q (lqTraj_continuousOn A B 0 u)
    (lqTraj_continuousOn A B 0 v)).add
    (integrableOn_matQuad_of_memLp R (Lp.memLp u) (Lp.memLp v))

private lemma lqBilin_integral_add_right {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u v₁ v₂ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    (∫ t in Ioc (0 : ℝ) 1,
      ((duhamelTrajectory A B 0 u t).ofLp ⬝ᵥ
          (Q *ᵥ (duhamelTrajectory A B 0
            (v₁ + v₂ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) t).ofLp) +
        (u t).ofLp ⬝ᵥ (R *ᵥ ((v₁ + v₂) t).ofLp))) =
    (∫ t in Ioc (0 : ℝ) 1,
      ((duhamelTrajectory A B 0 u t).ofLp ⬝ᵥ (Q *ᵥ (duhamelTrajectory A B 0 v₁ t).ofLp) +
        (u t).ofLp ⬝ᵥ (R *ᵥ (v₁ t).ofLp))) +
    (∫ t in Ioc (0 : ℝ) 1,
      ((duhamelTrajectory A B 0 u t).ofLp ⬝ᵥ (Q *ᵥ (duhamelTrajectory A B 0 v₂ t).ofLp) +
        (u t).ofLp ⬝ᵥ (R *ᵥ (v₂ t).ofLp))) := by
  rw [← integral_add (lqBilin_integrableOn A B Q R u v₁) (lqBilin_integrableOn A B Q R u v₂)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, Lp.coeFn_add v₁ v₂] with t ht hv
  have hlin :=
    (duhamelTrajectory_congr_ae A B 0 (Lp.coeFn_add v₁ v₂) t (Ioc_subset_Icc_self ht)).trans
      (duhamelTrajectory_lp_add A B v₁ v₂ t (Ioc_subset_Icc_self ht))
  rw [hlin, hv]
  simp only [Pi.add_apply, WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add]
  ring

private lemma lqBilin_integral_smul_right {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) (u v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    (∫ t in Ioc (0 : ℝ) 1,
      ((duhamelTrajectory A B 0 u t).ofLp ⬝ᵥ
          (Q *ᵥ (duhamelTrajectory A B 0
            (c • v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) t).ofLp) +
        (u t).ofLp ⬝ᵥ (R *ᵥ ((c • v) t).ofLp))) =
    c * (∫ t in Ioc (0 : ℝ) 1,
      ((duhamelTrajectory A B 0 u t).ofLp ⬝ᵥ (Q *ᵥ (duhamelTrajectory A B 0 v t).ofLp) +
        (u t).ofLp ⬝ᵥ (R *ᵥ (v t).ofLp))) := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, Lp.coeFn_smul c v] with t ht hv
  have hlin :=
    (duhamelTrajectory_congr_ae A B 0 (Lp.coeFn_smul c v) t (Ioc_subset_Icc_self ht)).trans
      (duhamelTrajectory_lp_smul A B c v t (Ioc_subset_Icc_self ht))
  rw [hlin, hv]
  simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul, Matrix.mulVec_smul, dotProduct_smul]
  ring

private lemma lqBilin_integral_add_left {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u₁ u₂ v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    (∫ t in Ioc (0 : ℝ) 1,
      ((duhamelTrajectory A B 0
          (u₁ + u₂ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) t).ofLp ⬝ᵥ
          (Q *ᵥ (duhamelTrajectory A B 0 v t).ofLp) +
        ((u₁ + u₂) t).ofLp ⬝ᵥ (R *ᵥ (v t).ofLp))) =
    (∫ t in Ioc (0 : ℝ) 1,
      ((duhamelTrajectory A B 0 u₁ t).ofLp ⬝ᵥ (Q *ᵥ (duhamelTrajectory A B 0 v t).ofLp) +
        (u₁ t).ofLp ⬝ᵥ (R *ᵥ (v t).ofLp))) +
    (∫ t in Ioc (0 : ℝ) 1,
      ((duhamelTrajectory A B 0 u₂ t).ofLp ⬝ᵥ (Q *ᵥ (duhamelTrajectory A B 0 v t).ofLp) +
        (u₂ t).ofLp ⬝ᵥ (R *ᵥ (v t).ofLp))) := by
  rw [← integral_add (lqBilin_integrableOn A B Q R u₁ v) (lqBilin_integrableOn A B Q R u₂ v)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, Lp.coeFn_add u₁ u₂] with t ht hu
  have hlin :=
    (duhamelTrajectory_congr_ae A B 0 (Lp.coeFn_add u₁ u₂) t (Ioc_subset_Icc_self ht)).trans
      (duhamelTrajectory_lp_add A B u₁ u₂ t (Ioc_subset_Icc_self ht))
  rw [hlin, hu]
  simp only [Pi.add_apply, WithLp.ofLp_add, add_dotProduct]
  ring

private lemma lqBilin_integral_smul_left {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) (u v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    (∫ t in Ioc (0 : ℝ) 1,
      ((duhamelTrajectory A B 0
          (c • u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) t).ofLp ⬝ᵥ
          (Q *ᵥ (duhamelTrajectory A B 0 v t).ofLp) +
        ((c • u) t).ofLp ⬝ᵥ (R *ᵥ (v t).ofLp))) =
    c * (∫ t in Ioc (0 : ℝ) 1,
      ((duhamelTrajectory A B 0 u t).ofLp ⬝ᵥ (Q *ᵥ (duhamelTrajectory A B 0 v t).ofLp) +
        (u t).ofLp ⬝ᵥ (R *ᵥ (v t).ofLp))) := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, Lp.coeFn_smul c u] with t ht hu
  have hlin :=
    (duhamelTrajectory_congr_ae A B 0 (Lp.coeFn_smul c u) t (Ioc_subset_Icc_self ht)).trans
      (duhamelTrajectory_lp_smul A B c u t (Ioc_subset_Icc_self ht))
  rw [hlin, hu]
  simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul, smul_dotProduct]
  ring

private noncomputable def lqControlBilinForm {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) →L[ℝ] ℝ :=
  let H := Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))
  let K₁ := (exists_duhamelTrajectory_norm_bound A B).choose_spec.choose
  have hK₁ : 0 ≤ K₁ := (exists_duhamelTrajectory_norm_bound A B).choose_spec.choose_spec.2.1
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ∫ t in Ioc (0 : ℝ) 1,
            ((duhamelTrajectory A B 0 u t).ofLp ⬝ᵥ (Q *ᵥ (duhamelTrajectory A B 0 v t).ofLp) +
              (u t).ofLp ⬝ᵥ (R *ᵥ (v t).ofLp))
          map_add' := fun v₁ v₂ ↦ lqBilin_integral_add_right A B Q R u v₁ v₂
          map_smul' := fun c v ↦ by
            simpa only [RingHom.id_apply, smul_eq_mul] using
              lqBilin_integral_smul_right A B Q R c u v }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        exact lqBilin_integral_add_left A B Q R u₁ u₂ v
      map_smul' := fun c u ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          RingHom.id_apply, smul_eq_mul]
        exact lqBilin_integral_smul_left A B Q R c u v }
    (‖matApply Q‖ * K₁ ^ 2 + ‖matApply R‖) fun (u v : H) ↦ by
      obtain ⟨h3, h3_le⟩ := l2_integral_norm_mul_le u v
      calc
        |∫ t in Ioc (0 : ℝ) 1,
            ((duhamelTrajectory A B 0 u t).ofLp ⬝ᵥ (Q *ᵥ (duhamelTrajectory A B 0 v t).ofLp) +
              (u t).ofLp ⬝ᵥ (R *ᵥ (v t).ofLp))| ≤
            ∫ t in Ioc (0 : ℝ) 1,
              |(duhamelTrajectory A B 0 u t).ofLp ⬝ᵥ (Q *ᵥ (duhamelTrajectory A B 0 v t).ofLp) +
                (u t).ofLp ⬝ᵥ (R *ᵥ (v t).ofLp)| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Ioc (0 : ℝ) 1,
              (‖matApply Q‖ * K₁ ^ 2 * (‖u‖ * ‖v‖) + ‖matApply R‖ * (‖u t‖ * ‖v t‖)) := by
          refine integral_mono_ae (lqBilin_integrableOn A B Q R u v).norm
            ((integrable_const _).add (h3.const_mul _)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht_icc := Ioc_subset_Icc_self ht
          have hq := abs_dotProduct_mulVec_le Q
            (duhamelTrajectory A B 0 u t) (duhamelTrajectory A B 0 v t)
          have hr := abs_dotProduct_mulVec_le R (u t) (v t)
          have hbu : ‖duhamelTrajectory A B 0 u t‖ ≤ K₁ * ‖u‖ := lqTraj_norm_le A B u t ht_icc
          have hbv : ‖duhamelTrajectory A B 0 v t‖ ≤ K₁ * ‖v‖ := lqTraj_norm_le A B v t ht_icc
          have hq_le : |(duhamelTrajectory A B 0 u t).ofLp ⬝ᵥ
              (Q *ᵥ (duhamelTrajectory A B 0 v t).ofLp)| ≤
              ‖matApply Q‖ * K₁ ^ 2 * (‖u‖ * ‖v‖) := by
            calc
              |(duhamelTrajectory A B 0 u t).ofLp ⬝ᵥ
                  (Q *ᵥ (duhamelTrajectory A B 0 v t).ofLp)| ≤
                  ‖matApply Q‖ * ‖duhamelTrajectory A B 0 u t‖ *
                    ‖duhamelTrajectory A B 0 v t‖ := hq
              _ ≤ ‖matApply Q‖ * (K₁ * ‖u‖) * (K₁ * ‖v‖) := by gcongr
              _ = ‖matApply Q‖ * K₁ ^ 2 * (‖u‖ * ‖v‖) := by ring
          exact (abs_add_le _ _).trans (add_le_add hq_le (by linarith))
        _ = (∫ _ in Ioc (0 : ℝ) 1, ‖matApply Q‖ * K₁ ^ 2 * (‖u‖ * ‖v‖)) +
            ‖matApply R‖ * ∫ t in Ioc (0 : ℝ) 1, ‖u t‖ * ‖v t‖ := by
          rw [integral_add (integrable_const _) (h3.const_mul _),
            integral_const_mul (μ := volume.restrict (Ioc 0 1)) ‖matApply R‖]
        _ ≤ ‖matApply Q‖ * K₁ ^ 2 * (‖u‖ * ‖v‖) + ‖matApply R‖ * (‖u‖ * ‖v‖) := by
          rw [show (∫ _ in Ioc (0 : ℝ) 1, ‖matApply Q‖ * K₁ ^ 2 * (‖u‖ * ‖v‖)) =
              ‖matApply Q‖ * K₁ ^ 2 * (‖u‖ * ‖v‖) by simp]
          gcongr
        _ = (‖matApply Q‖ * K₁ ^ 2 + ‖matApply R‖) * ‖u‖ * ‖v‖ := by ring

private noncomputable def lqEndMap {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) :
    Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
  let lm : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d) :=
    { toFun := fun u ↦ duhamelTrajectory A B 0 u 1
      map_add' := fun u v ↦
        (duhamelTrajectory_congr_ae A B 0 (Lp.coeFn_add u v) 1
          (right_mem_Icc.mpr zero_le_one)).trans
          (duhamelTrajectory_lp_add A B u v 1 (right_mem_Icc.mpr zero_le_one))
      map_smul' := fun c u ↦
        (duhamelTrajectory_congr_ae A B 0 (Lp.coeFn_smul c u) 1
          (right_mem_Icc.mpr zero_le_one)).trans
          (duhamelTrajectory_lp_smul A B c u 1 (right_mem_Icc.mpr zero_le_one)) }
  lm.mkContinuous (exists_duhamelTrajectory_norm_bound A B).choose_spec.choose
    fun u ↦ lqTraj_norm_le A B u 1 (right_mem_Icc.mpr zero_le_one)

private noncomputable def lqSteerH {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) where
  toFun p := (continuous_memLp_Ioc01 (continuous_minEnergyOptimalControl A B p.1 p.2)).toLp _
  map_add' p₁ p₂ := by
    have h12 := continuous_memLp_Ioc01
      (continuous_minEnergyOptimalControl A B (p₁ + p₂).1 (p₁ + p₂).2)
    have h1 := continuous_memLp_Ioc01 (continuous_minEnergyOptimalControl A B p₁.1 p₁.2)
    have h2 := continuous_memLp_Ioc01 (continuous_minEnergyOptimalControl A B p₂.1 p₂.2)
    rw [Lp.ext_iff]
    filter_upwards [h12.coeFn_toLp, h1.coeFn_toLp, h2.coeFn_toLp,
      Lp.coeFn_add (h1.toLp _) (h2.toLp _)] with t ht12 ht1 ht2 hadd
    rw [ht12, hadd, Pi.add_apply, ht1, ht2]
    apply WithLp.ofLp_injective 2; ext i
    simp [ofLp_minEnergyOptimalControl, Matrix.mulVec_add, Matrix.mulVec_sub]; ring
  map_smul' c p := by
    have hcp := continuous_memLp_Ioc01 (continuous_minEnergyOptimalControl A B (c • p).1 (c • p).2)
    have hp := continuous_memLp_Ioc01 (continuous_minEnergyOptimalControl A B p.1 p.2)
    rw [Lp.ext_iff]
    filter_upwards [hcp.coeFn_toLp, hp.coeFn_toLp, Lp.coeFn_smul c (hp.toLp _)] with t ht1 ht2 hsm
    rw [ht1, RingHom.id_apply, hsm, Pi.smul_apply, ht2]
    apply WithLp.ofLp_injective 2; ext i
    simp [ofLp_minEnergyOptimalControl, Matrix.mulVec_smul, Matrix.mulVec_sub]; ring

private noncomputable def lqCrossTerm {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) : ℝ :=
  ∫ t in Ioc (0 : ℝ) 1,
    (NormedSpace.exp (t • A) *ᵥ x.ofLp) ⬝ᵥ (Q *ᵥ (duhamelTrajectory A B 0 u t).ofLp)

private lemma lqCrossTerm_add_left {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin d))
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    lqCrossTerm A B Q (x₁ + x₂) u = lqCrossTerm A B Q x₁ u + lqCrossTerm A B Q x₂ u := by
  dsimp only [lqCrossTerm]
  rw [← integral_add
    (integrableOn_matQuad_of_continuousOn Q
      (lqExp_continuousOn A B x₁) (lqTraj_continuousOn A B 0 u))
    (integrableOn_matQuad_of_continuousOn Q
      (lqExp_continuousOn A B x₂) (lqTraj_continuousOn A B 0 u))]
  refine integral_congr_ae (.of_forall fun _ ↦ ?_)
  simp [Matrix.mulVec_add, add_dotProduct]

private lemma lqCrossTerm_smul_left {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    lqCrossTerm A B Q (c • x) u = c * lqCrossTerm A B Q x u := by
  dsimp only [lqCrossTerm]; rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun _ ↦ ?_); simp [Matrix.mulVec_smul, smul_dotProduct]

private lemma lqCrossTerm_add_right {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (u₁ u₂ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    lqCrossTerm A B Q x (u₁ + u₂) = lqCrossTerm A B Q x u₁ + lqCrossTerm A B Q x u₂ := by
  dsimp only [lqCrossTerm]
  rw [← integral_add
    (integrableOn_matQuad_of_continuousOn Q
      (lqExp_continuousOn A B x) (lqTraj_continuousOn A B 0 u₁))
    (integrableOn_matQuad_of_continuousOn Q
      (lqExp_continuousOn A B x) (lqTraj_continuousOn A B 0 u₂))]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [duhamelTrajectory_congr_ae A B 0 (Lp.coeFn_add u₁ u₂) t (Ioc_subset_Icc_self ht),
    duhamelTrajectory_lp_add A B u₁ u₂ t (Ioc_subset_Icc_self ht)]
  simp [Matrix.mulVec_add, dotProduct_add]

private lemma lqCrossTerm_smul_right {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    lqCrossTerm A B Q x (c • u) = c * lqCrossTerm A B Q x u := by
  dsimp only [lqCrossTerm]; rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [duhamelTrajectory_congr_ae A B 0 (Lp.coeFn_smul c u) t (Ioc_subset_Icc_self ht),
    duhamelTrajectory_lp_smul A B c u t (Ioc_subset_Icc_self ht)]
  simp [Matrix.mulVec_smul, dotProduct_smul]

private lemma lqCrossTerm_abs_le {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    |lqCrossTerm A B Q x u| ≤
      ‖matApply Q‖ * (exists_duhamelTrajectory_norm_bound A B).choose * ‖x‖ *
        (exists_duhamelTrajectory_norm_bound A B).choose_spec.choose * ‖u‖ := by
  let K₀ := (exists_duhamelTrajectory_norm_bound A B).choose
  let K₁ := (exists_duhamelTrajectory_norm_bound A B).choose_spec.choose
  have hK₀ : 0 ≤ K₀ := (exists_duhamelTrajectory_norm_bound A B).choose_spec.choose_spec.1
  have hK₁ : 0 ≤ K₁ := (exists_duhamelTrajectory_norm_bound A B).choose_spec.choose_spec.2.1
  have hi := integrableOn_matQuad_of_continuousOn Q (lqExp_continuousOn A B x)
    (lqTraj_continuousOn A B 0 u)
  calc
    |lqCrossTerm A B Q x u| ≤
        ∫ t in Ioc (0 : ℝ) 1,
          |(NormedSpace.exp (t • A) *ᵥ x.ofLp) ⬝ᵥ (Q *ᵥ (duhamelTrajectory A B 0 u t).ofLp)| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _ in Ioc (0 : ℝ) 1, ‖matApply Q‖ * K₀ * ‖x‖ * K₁ * ‖u‖ := by
      refine setIntegral_mono_on hi.norm (integrableOn_const (by simp))
        measurableSet_Ioc fun t ht ↦ ?_
      have ht_icc := Ioc_subset_Icc_self ht
      have hexp_b : ‖WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x.ofLp)‖ ≤ K₀ * ‖x‖ := by
        have hb := (exists_duhamelTrajectory_norm_bound A B).choose_spec.choose_spec.2.2.2 x
          (continuous_memLp_Ioc01
            (continuous_const (y := (0 : EuclideanSpace ℝ (Fin m))))) t ht_icc
        have hduh0 : duhamelTrajectory A B x (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin m))) t =
            WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x.ofLp) :=
          WithLp.ofLp_injective 2 (by ext i; simp [ofLp_duhamelTrajectory])
        simpa [K₀, hduh0] using hb
      have hq := abs_dotProduct_mulVec_le Q
        (WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x.ofLp)) (duhamelTrajectory A B 0 u t)
      dsimp only [WithLp.ofLp_toLp] at hq
      have hbw : ‖duhamelTrajectory A B 0 u t‖ ≤ K₁ * ‖u‖ := lqTraj_norm_le A B u t ht_icc
      calc
        |(NormedSpace.exp (t • A) *ᵥ x.ofLp) ⬝ᵥ
            (Q *ᵥ (duhamelTrajectory A B 0 u t).ofLp)| ≤
            ‖matApply Q‖ * ‖WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x.ofLp)‖ *
              ‖duhamelTrajectory A B 0 u t‖ := hq
        _ ≤ ‖matApply Q‖ * (K₀ * ‖x‖) * (K₁ * ‖u‖) := by gcongr
        _ = ‖matApply Q‖ * K₀ * ‖x‖ * K₁ * ‖u‖ := by ring
    _ = ‖matApply Q‖ * K₀ * ‖x‖ * K₁ * ‖u‖ := by simp

private noncomputable def lqRhsLin {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      StrongDual ℝ (LinearMap.ker (lqEndMap A B).toLinearMap) :=
  let H₀ := LinearMap.ker (lqEndMap A B).toLinearMap
  let B_lq := lqControlBilinForm A B Q R
  let K₀ := (exists_duhamelTrajectory_norm_bound A B).choose
  let K₁ := (exists_duhamelTrajectory_norm_bound A B).choose_spec.choose
  { toFun := fun p ↦
      let lin : H₀ →ₗ[ℝ] ℝ :=
        { toFun := fun w ↦ -(B_lq (lqSteerH A B p) w.1 + lqCrossTerm A B Q p.1 w.1)
          map_add' := fun w₁ w₂ ↦ by
            rw [Submodule.coe_add, map_add, lqCrossTerm_add_right]; ring
          map_smul' := fun c w ↦ by
            rw [Submodule.coe_smul, map_smul, lqCrossTerm_smul_right]
            simp only [RingHom.id_apply, smul_eq_mul]; ring }
      lin.mkContinuous (‖B_lq (lqSteerH A B p)‖ + ‖matApply Q‖ * K₀ * ‖p.1‖ * K₁) fun w ↦ by
        change |-(B_lq (lqSteerH A B p) w.1 + lqCrossTerm A B Q p.1 w.1)| ≤ _
        rw [abs_neg]
        calc
          |B_lq (lqSteerH A B p) w.1 + lqCrossTerm A B Q p.1 w.1| ≤
              |B_lq (lqSteerH A B p) w.1| + |lqCrossTerm A B Q p.1 w.1| := abs_add_le _ _
          _ ≤ ‖B_lq (lqSteerH A B p)‖ * ‖w‖ + ‖matApply Q‖ * K₀ * ‖p.1‖ * K₁ * ‖w‖ :=
            add_le_add ((B_lq (lqSteerH A B p)).le_opNorm w.1) (lqCrossTerm_abs_le A B Q p.1 w.1)
          _ = (‖B_lq (lqSteerH A B p)‖ + ‖matApply Q‖ * K₀ * ‖p.1‖ * K₁) * ‖w‖ := by ring
    map_add' := fun p₁ p₂ ↦ by
      ext w
      change -(B_lq (lqSteerH A B (p₁ + p₂)) w.1 + lqCrossTerm A B Q (p₁ + p₂).1 w.1) =
        -(B_lq (lqSteerH A B p₁) w.1 + lqCrossTerm A B Q p₁.1 w.1) +
        -(B_lq (lqSteerH A B p₂) w.1 + lqCrossTerm A B Q p₂.1 w.1)
      have hsteer : lqSteerH A B (p₁ + p₂) = lqSteerH A B p₁ + lqSteerH A B p₂ :=
        (lqSteerH A B).map_add p₁ p₂
      rw [hsteer, map_add, add_apply, Prod.fst_add, lqCrossTerm_add_left]; ring
    map_smul' := fun c p ↦ by
      ext w
      change -(B_lq (lqSteerH A B (c • p)) w.1 + lqCrossTerm A B Q (c • p.1) w.1) =
        c * -(B_lq (lqSteerH A B p) w.1 + lqCrossTerm A B Q p.1 w.1)
      have hsteer : lqSteerH A B (c • p) = c • lqSteerH A B p := (lqSteerH A B).map_smul c p
      rw [hsteer, map_smul, smul_apply, smul_eq_mul, lqCrossTerm_smul_left]; ring }

private lemma bilinear_form_exists_matrix_repr {d : ℕ}
    (Φ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ)
    (hΦ_symm : ∀ p₁ p₂, Φ p₁ p₂ = Φ p₂ p₁)
    (hΦ_add : ∀ p₁ p₂ p₃, Φ p₁ (p₂ + p₃) = Φ p₁ p₂ + Φ p₁ p₃)
    (hΦ_smul : ∀ (c : ℝ) p₁ p₂, Φ p₁ (c • p₂) = c * Φ p₁ p₂) :
    ∃ D E F : Matrix (Fin d) (Fin d) ℝ,
      D.IsSymm ∧ F.IsSymm ∧
      (∀ x : EuclideanSpace ℝ (Fin d), x.ofLp ⬝ᵥ (D *ᵥ x.ofLp) = Φ (x, 0) (x, 0)) ∧
      (∀ y : EuclideanSpace ℝ (Fin d), y.ofLp ⬝ᵥ (F *ᵥ y.ofLp) = Φ (0, y) (0, y)) ∧
      ∀ x y : EuclideanSpace ℝ (Fin d),
        Φ (x, y) (x, y) =
          x.ofLp ⬝ᵥ (D *ᵥ x.ofLp) - x.ofLp ⬝ᵥ (E *ᵥ y.ofLp) + y.ofLp ⬝ᵥ (F *ᵥ y.ofLp) := by
  have hΦ_add_left : ∀ p₁ p₂ p₃, Φ (p₁ + p₂) p₃ = Φ p₁ p₃ + Φ p₂ p₃ := fun p₁ p₂ p₃ ↦ by
    rw [hΦ_symm (p₁ + p₂) p₃, hΦ_add, hΦ_symm p₃ p₁, hΦ_symm p₃ p₂]
  have hΦ_smul_left : ∀ (c : ℝ) p₁ p₂, Φ (c • p₁) p₂ = c * Φ p₁ p₂ := fun c p₁ p₂ ↦ by
    rw [hΦ_symm (c • p₁) p₂, hΦ_smul, hΦ_symm p₂ p₁]
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (Pi.single i 1)
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ Φ (e i, 0) (e j, 0)
  let E : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ -(2 * Φ (e i, 0) (0, e j))
  let F : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ Φ (0, e i) (0, e j)
  have hx_decomp : ∀ x : EuclideanSpace ℝ (Fin d), x = ∑ i : Fin d, x.ofLp i • e i := fun x ↦
    WithLp.ofLp_injective 2 (by ext j; simp [e, Pi.single_apply])
  have hsum_left : ∀ (S : Finset (Fin d)) (c : Fin d → ℝ)
      (v : Fin d → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      Φ (∑ i ∈ S, c i • v i) q = ∑ i ∈ S, c i * Φ (v i) q := by
    intro S c v q; induction S using Finset.induction_on with
    | empty => simpa using hΦ_smul_left 0 0 q
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, hΦ_add_left, hΦ_smul_left, ih, Finset.sum_insert ha]
  have hsum_right : ∀ (S : Finset (Fin d)) (c : Fin d → ℝ)
      (v : Fin d → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      Φ q (∑ j ∈ S, c j • v j) = ∑ j ∈ S, c j * Φ q (v j) := by
    intro S c v q; induction S using Finset.induction_on with
    | empty => simpa using hΦ_smul 0 q 0
    | insert a s ha ih => rw [Finset.sum_insert ha, hΦ_add, hΦ_smul, ih, Finset.sum_insert ha]
  have hp_fst : ∀ x : EuclideanSpace ℝ (Fin d),
      (x, (0 : EuclideanSpace ℝ (Fin d))) = ∑ i : Fin d, x.ofLp i • (e i, 0) := fun x ↦ by
    have hsum : ∀ S : Finset (Fin d),
        (∑ i ∈ S, x.ofLp i • e i, (0 : EuclideanSpace ℝ (Fin d))) =
          ∑ i ∈ S, x.ofLp i • (e i, 0) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [Prod.smul_mk]
    rw [← hsum, ← hx_decomp x]
  have hp_snd : ∀ y : EuclideanSpace ℝ (Fin d),
      ((0 : EuclideanSpace ℝ (Fin d)), y) = ∑ j : Fin d, y.ofLp j • (0, e j) := fun y ↦ by
    have hsum : ∀ S : Finset (Fin d),
        ((0 : EuclideanSpace ℝ (Fin d)), ∑ j ∈ S, y.ofLp j • e j) =
          ∑ j ∈ S, y.ofLp j • (0, e j) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [Prod.smul_mk]
    rw [← hsum, ← hx_decomp y]
  have hD_eval : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d),
      x₁.ofLp ⬝ᵥ (D *ᵥ x₂.ofLp) = Φ (x₁, 0) (x₂, 0) := fun x₁ x₂ ↦ by
    rw [hp_fst x₁, hp_fst x₂, hsum_left]; simp_rw [hsum_right, dotProduct, Matrix.mulVec,
      dotProduct, D, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hE_eval : ∀ x y : EuclideanSpace ℝ (Fin d),
      x.ofLp ⬝ᵥ (E *ᵥ y.ofLp) = -(2 * Φ (x, 0) (0, y)) := fun x y ↦ by
    rw [hp_fst x, hp_snd y, hsum_left]
    simp only [hsum_right, dotProduct, Matrix.mulVec, E, Matrix.of_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hF_eval : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin d),
      y₁.ofLp ⬝ᵥ (F *ᵥ y₂.ofLp) = Φ (0, y₁) (0, y₂) := fun y₁ y₂ ↦ by
    rw [hp_snd y₁, hp_snd y₂, hsum_left]; simp_rw [hsum_right, dotProduct, Matrix.mulVec,
      dotProduct, F, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨D, E, F, by ext i j; simp [D, hΦ_symm (e j, 0) (e i, 0)],
    by ext i j; simp [F, hΦ_symm (0, e j) (0, e i)],
    fun x ↦ hD_eval x x, fun y ↦ hF_eval y y, fun x y ↦ ?_⟩
  rw [show (x, y) = (x, (0 : EuclideanSpace ℝ (Fin d))) + ((0 : EuclideanSpace ℝ (Fin d)), y) from
      Prod.ext (add_zero x).symm (zero_add y).symm,
    hΦ_add_left, hΦ_add, hΦ_add, hΦ_symm (0, y) (x, 0), hD_eval x x, hE_eval x y, hF_eval y y]
  ring

/-- Pomet's quadratic representation (`\cite{hindawi2011mass}[Theorem 2.2]`): for any controllable
LTI system $(A, B)$ with $Q \succeq 0$ and $R \succ 0$, there exist positive definite matrices
$D, F \in \mathbb{R}^{d \times d}$ and a matrix $E \in \mathbb{R}^{d \times d}$ such that
$c(x, y) = \langle x, D x \rangle - \langle x, E y \rangle + \langle y, F y \rangle$ for all
$x, y \in \mathbb{R}^d$. -/
theorem exists_quadratic_representation_lqCost {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) (hQ : Q.PosSemidef) (hR : R.PosDef) :
    ∃ D E F : Matrix (Fin d) (Fin d) ℝ,
      D.PosDef ∧ F.PosDef ∧
      ∀ x y : EuclideanSpace ℝ (Fin d),
        optimalControlCost A B (lqRunningCost Q R) x y =
          x.ofLp ⬝ᵥ (D *ᵥ x.ofLp) - x.ofLp ⬝ᵥ (E *ᵥ y.ofLp) + y.ofLp ⬝ᵥ (F *ᵥ y.ofLp) := by
  let H := Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc (0 : ℝ) 1))
  let H₀ := LinearMap.ker (lqEndMap A B).toLinearMap
  have : CompleteSpace H₀ := (lqEndMap A B).isClosed_ker.completeSpace_coe
  obtain ⟨cR, hcR_pos, hcR_bound⟩ := posDef_exists_coercive_const hR
  let B_lq := lqControlBilinForm A B Q R
  have hB_coercive : ∀ u : H, cR * ‖u‖ ^ 2 ≤ B_lq u u := fun u ↦ by
    have hu2 : IntegrableOn (fun t : ℝ ↦ ‖u t‖ ^ 2) (Ioc 0 1) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    calc
      cR * ‖u‖ ^ 2 = ∫ t in Ioc (0 : ℝ) 1, cR * ‖u t‖ ^ 2 := by
        rw [integral_const_mul, l2_integral_sq_norm_Ioc01 u]
      _ ≤ B_lq u u := by
        refine integral_mono_ae (hu2.const_mul cR) (lqBilin_integrableOn A B Q R u u)
          (.of_forall fun t ↦ ?_)
        linarith [posSemidef_dotProduct_mulVec_nonneg hQ (duhamelTrajectory A B 0 u t).ofLp,
          hcR_bound (u t)]
  let B₀ : H₀ →L[ℝ] H₀ →L[ℝ] ℝ := ((B_lq.comp H₀.subtypeL).flip.comp H₀.subtypeL).flip
  have hB₀_coercive : IsCoercive B₀ := ⟨cR, hcR_pos, fun w ↦ by
    have h := hB_coercive w.1; rw [sq, ← mul_assoc] at h; exact h⟩
  let optCtrlH : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →ₗ[ℝ] H :=
    lqSteerH A B +
      H₀.subtype.comp (hB₀_coercive.solutionOfFunctional.toLinearMap.comp (lqRhsLin A B Q R))
  have hopt_end : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      duhamelTrajectory A B p.1 (optCtrlH p) 1 = p.2 := fun p ↦ by
    let w₀ := hB₀_coercive.solutionOfFunctional (lqRhsLin A B Q R p)
    have hsteer : duhamelTrajectory A B p.1 (lqSteerH A B p) 1 = p.2 :=
      (duhamelTrajectory_congr_ae A B p.1
        (MemLp.coeFn_toLp (continuous_memLp_Ioc01 (continuous_minEnergyOptimalControl A B p.1 p.2)))
        1 (right_mem_Icc.mpr zero_le_one)).trans
        (isAdmissiblePair_minEnergyOptimalControl hctrl p.1 p.2).2.2.2.2
    have hsup := duhamelTrajectory_smul_add_smul A B 1 1 p.1 0
      (Lp.memLp (lqSteerH A B p)) (Lp.memLp w₀.1) 1 (right_mem_Icc.mpr zero_le_one)
    simp only [one_smul, add_zero] at hsup
    have hw₀ : duhamelTrajectory A B 0 w₀.1 1 = 0 := w₀.2
    calc
      duhamelTrajectory A B p.1 (optCtrlH p) 1 =
          duhamelTrajectory A B p.1 ((lqSteerH A B p : ℝ → EuclideanSpace ℝ (Fin m)) + w₀.1) 1 :=
        duhamelTrajectory_congr_ae A B p.1 (Lp.coeFn_add (lqSteerH A B p) w₀.1) 1
          (right_mem_Icc.mpr zero_le_one)
      _ = duhamelTrajectory A B p.1 (lqSteerH A B p) 1 + duhamelTrajectory A B 0 w₀.1 1 := hsup
      _ = p.2 := by rw [hsteer, hw₀, add_zero]
  have hopt_cost_eq : ∀ x y : EuclideanSpace ℝ (Fin d),
      optimalControlCost A B (lqRunningCost Q R) x y =
        trajectoryCost (lqRunningCost Q R)
          (duhamelTrajectory A B x (optCtrlH (x, y))) (optCtrlH (x, y)) := by
    intro x y
    let u₀ : H := optCtrlH (x, y)
    let γ₀ := duhamelTrajectory A B x u₀
    have hadm₀ := isAdmissiblePair_duhamelTrajectory A B x y (Lp.memLp u₀) (hopt_end (x, y))
    have hγ₀_cont : ContinuousOn γ₀ (Icc 0 1) := by
      simpa [uIcc_of_le (zero_le_one' ℝ)] using hadm₀.1.continuousOn
    have hint₀ : IntegrableOn (fun t ↦ lqRunningCost Q R (γ₀ t, u₀ t)) (Ioc 0 1) volume :=
      (integrableOn_matQuad_of_continuousOn Q hγ₀_cont hγ₀_cont).add
        (integrableOn_matQuad_of_memLp R (Lp.memLp u₀) (Lp.memLp u₀))
    refine optimalControlCost_eq_of_isOptimalControlPair
      ⟨hadm₀, hint₀, fun γ' u' hadm' _ ↦ ?_⟩
    let u'H : H := (hadm'.2.1).toLp u'
    let w : H := u'H - u₀
    have hw_mem : w ∈ H₀ := by
      change lqEndMap A B (u'H - u₀) = 0; rw [map_sub, sub_eq_zero]
      have h1 : lqEndMap A B u'H = duhamelTrajectory A B 0 u' 1 :=
        duhamelTrajectory_congr_ae A B 0 (MemLp.coeFn_toLp _) 1 (right_mem_Icc.mpr zero_le_one)
      have h2 : lqEndMap A B u₀ = duhamelTrajectory A B 0 u₀ 1 := rfl
      have hsub' : duhamelTrajectory A B x u' 1 =
          WithLp.toLp 2 (NormedSpace.exp ((1 : ℝ) • A) *ᵥ x.ofLp) +
            duhamelTrajectory A B 0 u' 1 :=
        WithLp.ofLp_injective 2 (by ext i; simp [ofLp_duhamelTrajectory])
      have hsub₀ : duhamelTrajectory A B x u₀ 1 =
          WithLp.toLp 2 (NormedSpace.exp ((1 : ℝ) • A) *ᵥ x.ofLp) +
            duhamelTrajectory A B 0 u₀ 1 :=
        WithLp.ofLp_injective 2 (by ext i; simp [ofLp_duhamelTrajectory])
      rw [h1, h2]
      apply add_left_cancel (a := WithLp.toLp 2 (NormedSpace.exp ((1 : ℝ) • A) *ᵥ x.ofLp))
      rw [← hsub', ← hsub₀, (isAdmissiblePair_iff_duhamel.mp hadm').2.2, hopt_end (x, y)]
    have horth : B_lq u₀ w + lqCrossTerm A B Q x w = 0 := by
      have hlax := hB₀_coercive.apply_solutionOfFunctional_eq (lqRhsLin A B Q R (x, y)) ⟨w, hw_mem⟩
      change B_lq (hB₀_coercive.solutionOfFunctional (lqRhsLin A B Q R (x, y))).1 w =
        -(B_lq (lqSteerH A B (x, y)) w + lqCrossTerm A B Q x w) at hlax
      have hu₀_eq : u₀ = lqSteerH A B (x, y) +
          (hB₀_coercive.solutionOfFunctional (lqRhsLin A B Q R (x, y))).1 := rfl
      rw [hu₀_eq, map_add, add_apply]; linarith
    have hae_eq : (fun t ↦ lqRunningCost Q R (γ' t, u' t)) =ᵐ[volume.restrict (Ioc 0 1)]
        fun t ↦ lqRunningCost Q R (γ₀ t, u₀ t) +
          2 * (((duhamelTrajectory A B 0 u₀ t).ofLp ⬝ᵥ
              (Q *ᵥ (duhamelTrajectory A B 0 w t).ofLp) +
            (u₀ t).ofLp ⬝ᵥ (R *ᵥ (w t).ofLp)) +
            (NormedSpace.exp (t • A) *ᵥ x.ofLp) ⬝ᵥ
              (Q *ᵥ (duhamelTrajectory A B 0 w t).ofLp)) +
          ((duhamelTrajectory A B 0 w t).ofLp ⬝ᵥ (Q *ᵥ (duhamelTrajectory A B 0 w t).ofLp) +
            (w t).ofLp ⬝ᵥ (R *ᵥ (w t).ofLp)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, MemLp.coeFn_toLp hadm'.2.1,
        Lp.coeFn_sub u'H u₀] with t ht hu' hw_t
      have ht_icc := Ioc_subset_Icc_self ht
      have hγt : γ' t = γ₀ t + duhamelTrajectory A B 0 w t := by
        have h1 := duhamelTrajectory_congr_ae A B x (MemLp.coeFn_toLp hadm'.2.1) t ht_icc
        have hsup := duhamelTrajectory_smul_add_smul A B 1 1 x 0 (Lp.memLp u₀) (Lp.memLp w) t ht_icc
        simp only [one_smul, add_zero] at hsup
        have hu_ae : ((u₀ : ℝ → EuclideanSpace ℝ (Fin m)) + w) =ᵐ[
            volume.restrict (Ioc 0 1)] u'H := by
          dsimp only [w]
          filter_upwards [Lp.coeFn_sub u'H u₀] with s h2
          rw [Pi.add_apply, h2, Pi.sub_apply]; abel
        exact ((eq_duhamelTrajectory_of_isAdmissiblePair hadm' t ht_icc).trans h1.symm).trans
          ((duhamelTrajectory_congr_ae A B x hu_ae t ht_icc).symm.trans hsup)
      have hu't : u' t = u₀ t + w t := by
        have : u'H t = u' t := hu'
        have hw' : w t = u'H t - u₀ t := hw_t
        rw [← this, hw']; abel
      have hγ₀_split : (γ₀ t).ofLp =
          NormedSpace.exp (t • A) *ᵥ x.ofLp + (duhamelTrajectory A B 0 u₀ t).ofLp := by
        simp [γ₀, ofLp_duhamelTrajectory]
      simp only [lqRunningCost_apply, hγt, hu't, WithLp.ofLp_add, Matrix.mulVec_add,
        dotProduct_add, add_dotProduct]
      rw [symm_dotProduct_mulVec_comm hQ.isHermitian.isSymm (duhamelTrajectory A B 0 w t).ofLp
          (γ₀ t).ofLp,
        symm_dotProduct_mulVec_comm hR.isHermitian.isSymm (w t).ofLp (u₀ t).ofLp,
        hγ₀_split, add_dotProduct, add_dotProduct]; ring
    have hint_mid : IntegrableOn
        (fun t ↦ (NormedSpace.exp (t • A) *ᵥ x.ofLp) ⬝ᵥ
          (Q *ᵥ (duhamelTrajectory A B 0 w t).ofLp)) (Ioc 0 1) volume :=
      integrableOn_matQuad_of_continuousOn Q (lqExp_continuousOn A B x)
        (lqTraj_continuousOn A B 0 w)
    have hint_mid2 : IntegrableOn
        (fun t ↦ ((duhamelTrajectory A B 0 u₀ t).ofLp ⬝ᵥ
            (Q *ᵥ (duhamelTrajectory A B 0 w t).ofLp) +
          (u₀ t).ofLp ⬝ᵥ (R *ᵥ (w t).ofLp)) +
          (NormedSpace.exp (t • A) *ᵥ x.ofLp) ⬝ᵥ
            (Q *ᵥ (duhamelTrajectory A B 0 w t).ofLp)) (Ioc 0 1) volume :=
      (lqBilin_integrableOn A B Q R u₀ w).add hint_mid
    have hint12 : IntegrableOn
        (fun t ↦ lqRunningCost Q R (γ₀ t, u₀ t) +
          2 * (((duhamelTrajectory A B 0 u₀ t).ofLp ⬝ᵥ
              (Q *ᵥ (duhamelTrajectory A B 0 w t).ofLp) +
            (u₀ t).ofLp ⬝ᵥ (R *ᵥ (w t).ofLp)) +
            (NormedSpace.exp (t • A) *ᵥ x.ofLp) ⬝ᵥ
              (Q *ᵥ (duhamelTrajectory A B 0 w t).ofLp))) (Ioc 0 1) volume :=
      hint₀.add (hint_mid2.const_mul 2)
    have hcost_expand : trajectoryCost (lqRunningCost Q R) γ' u' =
        trajectoryCost (lqRunningCost Q R) γ₀ u₀ +
          2 * (B_lq u₀ w + lqCrossTerm A B Q x w) + B_lq w w := by
      rw [trajectoryCost_def, trajectoryCost_def, integral_congr_ae hae_eq,
        integral_add hint12 (lqBilin_integrableOn A B Q R w w),
        integral_add hint₀ (hint_mid2.const_mul 2),
        integral_const_mul, integral_add (lqBilin_integrableOn A B Q R u₀ w) hint_mid]
      exact rfl
    have hw2_nonneg : 0 ≤ cR * ‖w‖ ^ 2 := by positivity
    have : 0 ≤ B_lq w w := by linarith [hB_coercive w]
    linarith
  let optTraj : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d) := fun p t ↦ duhamelTrajectory A B p.1 (optCtrlH p) t
  have hoptt_add : ∀ p₁ p₂ t, t ∈ Icc (0 : ℝ) 1 →
      optTraj (p₁ + p₂) t = optTraj p₁ t + optTraj p₂ t := fun p₁ p₂ t ht ↦ by
    have hu_ae : ((optCtrlH (p₁ + p₂) : H) : ℝ → EuclideanSpace ℝ (Fin m)) =ᵐ[
        volume.restrict (Ioc 0 1)] fun s ↦ (optCtrlH p₁) s + (optCtrlH p₂) s := by
      rw [optCtrlH.map_add]; exact Lp.coeFn_add (optCtrlH p₁) (optCtrlH p₂)
    have h1 := duhamelTrajectory_congr_ae A B (p₁ + p₂).1 hu_ae t ht
    have h2 := duhamelTrajectory_smul_add_smul A B 1 1 p₁.1 p₂.1
      (Lp.memLp (optCtrlH p₁)) (Lp.memLp (optCtrlH p₂)) t ht
    simp only [one_smul] at h2
    exact h1.trans h2
  have hoptt_smul : ∀ (c : ℝ) p t, t ∈ Icc (0 : ℝ) 1 →
      optTraj (c • p) t = c • optTraj p t := fun c p t ht ↦ by
    have hu_ae : ((optCtrlH (c • p) : H) : ℝ → EuclideanSpace ℝ (Fin m)) =ᵐ[
        volume.restrict (Ioc 0 1)] fun s ↦ c • (optCtrlH p) s := by
      rw [optCtrlH.map_smul]; exact Lp.coeFn_smul c (optCtrlH p)
    have h1 := duhamelTrajectory_congr_ae A B (c • p).1 hu_ae t ht
    have h2 := duhamelTrajectory_smul_add_smul A B c 0 p.1 0
      (Lp.memLp (optCtrlH p)) (Lp.memLp 0) t ht
    simp only [zero_smul, add_zero] at h2
    exact h1.trans h2
  let Φ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p₁ p₂ ↦ ∫ t in Ioc (0 : ℝ) 1,
      ((optTraj p₁ t).ofLp ⬝ᵥ (Q *ᵥ (optTraj p₂ t).ofLp) +
        ((optCtrlH p₁) t).ofLp ⬝ᵥ (R *ᵥ ((optCtrlH p₂) t).ofLp))
  have hΦ_int : ∀ p₁ p₂, IntegrableOn
      (fun t : ℝ ↦ (optTraj p₁ t).ofLp ⬝ᵥ (Q *ᵥ (optTraj p₂ t).ofLp) +
        ((optCtrlH p₁) t).ofLp ⬝ᵥ (R *ᵥ ((optCtrlH p₂) t).ofLp)) (Ioc 0 1) volume := fun p₁ p₂ ↦
    (integrableOn_matQuad_of_continuousOn Q (lqTraj_continuousOn A B p₁.1 (optCtrlH p₁))
      (lqTraj_continuousOn A B p₂.1 (optCtrlH p₂))).add
      (integrableOn_matQuad_of_memLp R (Lp.memLp (optCtrlH p₁)) (Lp.memLp (optCtrlH p₂)))
  obtain ⟨D, E, F, hD_symm, hF_symm, hD_diag_form, hF_diag_form, hΦ_repr⟩ :=
    bilinear_form_exists_matrix_repr Φ
      (fun _ _ ↦ integral_congr_ae (.of_forall fun _ ↦ by
        dsimp only
        rw [symm_dotProduct_mulVec_comm hQ.isHermitian.isSymm,
          symm_dotProduct_mulVec_comm hR.isHermitian.isSymm]))
      (fun p₁ p₂ p₃ ↦ by
        dsimp only [Φ]; rw [← integral_add (hΦ_int p₁ p₂) (hΦ_int p₁ p₃)]
        have hu_ae : ((optCtrlH (p₂ + p₃) : H) : ℝ → EuclideanSpace ℝ (Fin m)) =ᵐ[
            volume.restrict (Ioc 0 1)] fun t ↦ (optCtrlH p₂) t + (optCtrlH p₃) t := by
          rw [optCtrlH.map_add]; exact Lp.coeFn_add (optCtrlH p₂) (optCtrlH p₃)
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hu_ae] with t ht hu
        rw [hoptt_add p₂ p₃ t (Ioc_subset_Icc_self ht)]
        simp only [hu, WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add]; ring)
      (fun c p₁ p₂ ↦ by
        dsimp only [Φ]; rw [← integral_const_mul]
        have hu_ae : ((optCtrlH (c • p₂) : H) : ℝ → EuclideanSpace ℝ (Fin m)) =ᵐ[
            volume.restrict (Ioc 0 1)] fun t ↦ c • (optCtrlH p₂) t := by
          rw [optCtrlH.map_smul]; exact Lp.coeFn_smul c (optCtrlH p₂)
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hu_ae] with t ht hu
        rw [hoptt_smul c p₂ t (Ioc_subset_Icc_self ht)]
        simp only [hu, WithLp.ofLp_smul, smul_eq_mul, Matrix.mulVec_smul, dotProduct_smul]; ring)
  have hΦ_diag_lower : ∀ p, cR * ‖optCtrlH p‖ ^ 2 ≤ Φ p p := fun p ↦ by
    have hu2 : IntegrableOn (fun t : ℝ ↦ ‖(optCtrlH p) t‖ ^ 2) (Ioc 0 1) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (optCtrlH p))).mp
        (Lp.memLp (optCtrlH p))
    calc
      cR * ‖optCtrlH p‖ ^ 2 = ∫ t in Ioc (0 : ℝ) 1, cR * ‖(optCtrlH p) t‖ ^ 2 := by
        rw [integral_const_mul, l2_integral_sq_norm_Ioc01 (optCtrlH p)]
      _ ≤ Φ p p := by
        refine integral_mono_ae (hu2.const_mul cR) (hΦ_int p p) (.of_forall fun t ↦ ?_)
        linarith [posSemidef_dotProduct_mulVec_nonneg hQ (optTraj p t).ofLp,
          hcR_bound ((optCtrlH p) t)]
  refine ⟨D, E, F,
    Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hD_symm, fun v hv ↦ ?_⟩,
    Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hF_symm, fun v hv ↦ ?_⟩,
    fun x y ↦ by rw [hopt_cost_eq x y, trajectoryCost_def]; exact hΦ_repr x y⟩
  · rw [star_trivial]
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
    have hx_ne : x ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
    have hpos_ctrl : 0 < ‖optCtrlH (x, 0)‖ := by
      rw [norm_pos_iff]; intro hu0
      have hend := hopt_end (x, 0)
      have hduh0 : duhamelTrajectory A B x (0 : H) 1 =
          WithLp.toLp 2 (NormedSpace.exp A *ᵥ x.ofLp) :=
        WithLp.ofLp_injective 2 (by
          rw [duhamelTrajectory_congr_ae A B x (Lp.coeFn_zero _ _ _) 1
            (right_mem_Icc.mpr zero_le_one)]
          ext i; simp [ofLp_duhamelTrajectory])
      rw [hu0, hduh0] at hend
      have hexp_eq : NormedSpace.exp A *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp hend
      have hinv : NormedSpace.exp ((-1 : ℝ) • A) * NormedSpace.exp A = 1 := by
        simpa [← add_smul, NormedSpace.exp_zero] using
          (Matrix.exp_add_of_commute ((-1 : ℝ) • A) A ((Commute.refl A).smul_left (-1))).symm
      exact hx_ne (WithLp.ofLp_injective 2 (by
        calc x.ofLp = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp := (Matrix.one_mulVec _).symm
          _ = (NormedSpace.exp ((-1 : ℝ) • A) * NormedSpace.exp A) *ᵥ x.ofLp := by rw [hinv]
          _ = NormedSpace.exp ((-1 : ℝ) • A) *ᵥ (NormedSpace.exp A *ᵥ x.ofLp) :=
            (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hexp_eq, Matrix.mulVec_zero]))
    rw [hD_diag_form x]; have : 0 < cR * ‖optCtrlH (x, 0)‖ ^ 2 := by positivity
    linarith [hΦ_diag_lower (x, 0)]
  · rw [star_trivial]
    let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
    have hy_ne : y ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
    have hpos_ctrl : 0 < ‖optCtrlH (0, y)‖ := by
      rw [norm_pos_iff]; intro hu0
      have hend := hopt_end (0, y)
      have hduh0 : duhamelTrajectory A B 0 (0 : H) 1 = 0 :=
        WithLp.ofLp_injective 2 (by
          rw [duhamelTrajectory_congr_ae A B 0 (Lp.coeFn_zero _ _ _) 1
            (right_mem_Icc.mpr zero_le_one)]
          ext i; simp [ofLp_duhamelTrajectory])
      rw [hu0, hduh0] at hend; exact hy_ne hend.symm
    rw [hF_diag_form y]; have : 0 < cR * ‖optCtrlH (0, y)‖ ^ 2 := by positivity
    linarith [hΦ_diag_lower (0, y)]

private lemma single_dotProduct_mulVec_single_idx {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (i : n) (a b : ℝ) :
    Pi.single i a ⬝ᵥ (M *ᵥ Pi.single i b) = M i i * (a * b) := by
  simp only [dotProduct, Pi.single_apply, Matrix.mulVec]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]; rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; ring
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro j _ hj; simp [hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Scalar last-coordinate reduction of the LQ optimal control cost for general state dimension
$d \ge 1$: $c([0,\dots,s_1]^\top, [0,\dots,s_2]^\top) = D_{d-1, d-1} s_1^2 - E_{d-1, d-1} s_1 s_2 +
F_{d-1, d-1} s_2^2$ with $D_{d-1, d-1} > 0$ and $F_{d-1, d-1} > 0$. -/
theorem optimalControlCost_lqRunningCost_lastCoordState {d m : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) (hQ : Q.PosSemidef) (hR : R.PosDef) :
    let idx : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
    ∃ D E F : Matrix (Fin d) (Fin d) ℝ,
      0 < D idx idx ∧ 0 < F idx idx ∧
      ∀ s₁ s₂ : ℝ,
        optimalControlCost A B (lqRunningCost Q R)
            (lastCoordState d s₁) (lastCoordState d s₂) =
          D idx idx * s₁ ^ 2 - E idx idx * s₁ * s₂ + F idx idx * s₂ ^ 2 := by
  intro idx
  obtain ⟨D, E, F, hD, hF, hrep⟩ := exists_quadratic_representation_lqCost hctrl hQ hR
  refine ⟨D, E, F, hD.diag_pos, hF.diag_pos, fun s₁ s₂ ↦ ?_⟩
  rw [hrep]; simp only [ofLp_lastCoordState, single_dotProduct_mulVec_single_idx]; ring

/-- Two-dimensional specialization ($d = 2$, 1-based entry $(2, 2)$ corresponding to 0-based index
$(1, 1)$) of `optimalControlCost_lqRunningCost_lastCoordState`. -/
theorem optimalControlCost_lqRunningCost_lastCoordState_fin_two {m : ℕ}
    {A : Matrix (Fin 2) (Fin 2) ℝ} {B : Matrix (Fin 2) (Fin m) ℝ}
    {Q : Matrix (Fin 2) (Fin 2) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) (hQ : Q.PosSemidef) (hR : R.PosDef) :
    ∃ D E F : Matrix (Fin 2) (Fin 2) ℝ,
      0 < D 1 1 ∧ 0 < F 1 1 ∧
      ∀ s₁ s₂ : ℝ,
        optimalControlCost A B (lqRunningCost Q R)
            (WithLp.toLp 2 ![0, s₁]) (WithLp.toLp 2 ![0, s₂]) =
          D 1 1 * s₁ ^ 2 - E 1 1 * s₁ * s₂ + F 1 1 * s₂ ^ 2 := by
  obtain ⟨D, E, F, hD1, hF1, hrep⟩ :=
    optimalControlCost_lqRunningCost_lastCoordState (d := 2) hctrl hQ hR
  refine ⟨D, E, F, hD1, hF1, fun s₁ s₂ ↦ ?_⟩
  have h1 : lastCoordState 2 s₁ = WithLp.toLp 2 ![0, s₁] :=
    WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [lastCoordState_def])
  have h2 : lastCoordState 2 s₂ = WithLp.toLp 2 ![0, s₂] :=
    WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [lastCoordState_def])
  rw [← h1, ← h2]; exact hrep s₁ s₂

/-- Three-dimensional witness (`d = 3`) showing that the $(2, 2)$ subscript in the scalar LQ
formula (line 499) is specific to $d = 2$ and differs from the $(d, d)$ entry $(3, 3)$ (0-based
`(2, 2)`) when $d = 3$: for $A = 0$, $B = I_3$, $Q = 0$, and $R = \mathrm{diag}(1, 1, 2)$, every
quadratic representation satisfies $D_{11} = 1 \ne 2 = D_{22}$. -/
theorem counterexample_lq_entry_index_d3 :
    let A : Matrix (Fin 3) (Fin 3) ℝ := 0
    let B : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Q : Matrix (Fin 3) (Fin 3) ℝ := 0
    let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 2]
    Matrix.IsControllable A B ∧
      Q.PosSemidef ∧
      R.PosDef ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        Q *ᵥ (projEquilibriumOrth A x).ofLp = Q *ᵥ x.ofLp) ∧
      ∀ D E F : Matrix (Fin 3) (Fin 3) ℝ,
        (∀ x y : EuclideanSpace ℝ (Fin 3),
          optimalControlCost A B (lqRunningCost Q R) x y =
            x.ofLp ⬝ᵥ (D *ᵥ x.ofLp) - x.ofLp ⬝ᵥ (E *ᵥ y.ofLp) +
              y.ofLp ⬝ᵥ (F *ᵥ y.ofLp)) →
        D 1 1 ≠ D 2 2 := by
  intro A B Q R
  have hctrl : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_iff_exists_posDef_controllabilityGramian]
    refine ⟨1, ?_⟩
    rw [show Matrix.controllabilityGramian A B 1 = 1 by
      simp [A, B, Matrix.controllabilityGramian_def]]
    exact Matrix.PosDef.one
  have hR : R.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  refine ⟨hctrl, Matrix.PosSemidef.zero, hR, fun x ↦ by simp [Q], fun D E F hrep ↦ ?_⟩
  have hcost_x0 : ∀ x : EuclideanSpace ℝ (Fin 3),
      optimalControlCost A B (lqRunningCost Q R) x 0 = x.ofLp ⬝ᵥ (R *ᵥ x.ofLp) := by
    intro x
    let u_const : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ -x
    have hadm : IsAdmissiblePair A B x 0 (duhamelTrajectory A B x u_const) u_const :=
      isAdmissiblePair_duhamelTrajectory A B x 0 (continuous_memLp_Ioc01 continuous_const)
        (WithLp.ofLp_injective 2 (by ext i; simp [A, B, u_const, ofLp_duhamelTrajectory]))
    have hpt0 : ∀ s : ℝ, lqRunningCost Q R (duhamelTrajectory A B x u_const s, u_const s) =
        x.ofLp ⬝ᵥ (R *ᵥ x.ofLp) := fun _ ↦ by
      simp [lqRunningCost_apply, Q, u_const, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
    have hcost0 : trajectoryCost (lqRunningCost Q R)
        (duhamelTrajectory A B x u_const) u_const = x.ofLp ⬝ᵥ (R *ᵥ x.ofLp) := by
      simp [trajectoryCost_def, hpt0]
    rw [optimalControlCost_eq_of_isOptimalControlPair
      ⟨hadm, by simp_rw [hpt0]; exact integrableOn_const (by simp), fun γ' u' hadm' _ ↦ ?_⟩, hcost0]
    have hu'_int : IntervalIntegrable u' volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (hadm'.2.1.integrable one_le_two)
    have hend' : ∫ s in (0 : ℝ)..1, (u' s).ofLp = -x.ofLp := by
      have h1 := endpoint_eq_of_isAdmissiblePair hadm'
      simp only [A, B, smul_zero, NormedSpace.exp_zero, Matrix.one_mulVec] at h1
      ext i; have hi := congrFun h1 i; simp only [Pi.add_apply, PiLp.zero_apply] at hi
      change (∫ s in (0 : ℝ)..1, (u' s).ofLp) i = -x.ofLp i; linarith
    let ofLpCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearMap
    have havg : ∫ s in (0 : ℝ)..1, u' s = -x :=
      WithLp.ofLp_injective 2 (by
        change ofLpCLM (∫ s in (0 : ℝ)..1, u' s) = -x.ofLp
        rw [← ofLpCLM.intervalIntegral_comp_comm hu'_int]; exact hend')
    let φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (LinearMap.mk (AddHom.mk (fun v : EuclideanSpace ℝ (Fin 3) ↦ (-x).ofLp ⬝ᵥ (R *ᵥ v.ofLp))
        (fun v₁ v₂ ↦ by simp [Matrix.mulVec_add, dotProduct_add]))
        (fun c v ↦ by simp [Matrix.mulVec_smul, dotProduct_smul])).toContinuousLinearMap
    have hcross_zero : ∫ s in Ioc (0 : ℝ) 1, (-x).ofLp ⬝ᵥ (R *ᵥ (u' s - (-x)).ofLp) = 0 := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      change ∫ s in (0 : ℝ)..1, φ (u' s - (-x)) = 0
      rw [φ.intervalIntegral_comp_comm (hu'_int.sub intervalIntegrable_const),
        intervalIntegral.integral_sub hu'_int intervalIntegrable_const, havg,
        intervalIntegral.integral_const, sub_zero, one_smul, sub_self, map_zero]
    have hu_diff : MemLp (fun s ↦ u' s - (-x)) 2 (volume.restrict (Ioc 0 1)) :=
      hadm'.2.1.sub (continuous_memLp_Ioc01 continuous_const)
    have hdiff_int : IntegrableOn
        (fun s ↦ (u' s - (-x)).ofLp ⬝ᵥ (R *ᵥ (u' s - (-x)).ofLp)) (Ioc 0 1) volume :=
      integrableOn_matQuad_of_memLp R hu_diff hu_diff
    have hcross_int : IntegrableOn
        (fun s ↦ 2 * ((-x).ofLp ⬝ᵥ (R *ᵥ (u' s - (-x)).ofLp))) (Ioc 0 1) volume :=
      (integrableOn_matQuad_of_memLp R
        (continuous_memLp_Ioc01 continuous_const) hu_diff).const_mul 2
    have hsq_nonneg : 0 ≤ ∫ s in Ioc (0 : ℝ) 1,
        (u' s - (-x)).ofLp ⬝ᵥ (R *ᵥ (u' s - (-x)).ofLp) :=
      integral_nonneg fun s ↦ posSemidef_dotProduct_mulVec_nonneg hR.posSemidef _
    have hcost' : trajectoryCost (lqRunningCost Q R) γ' u' =
        x.ofLp ⬝ᵥ (R *ᵥ x.ofLp) +
          2 * (∫ s in Ioc (0 : ℝ) 1, (-x).ofLp ⬝ᵥ (R *ᵥ (u' s - (-x)).ofLp)) +
          ∫ s in Ioc (0 : ℝ) 1, (u' s - (-x)).ofLp ⬝ᵥ (R *ᵥ (u' s - (-x)).ofLp) := by
      rw [trajectoryCost_def]
      simp_rw [show ∀ s : ℝ, lqRunningCost Q R (γ' s, u' s) =
          (x.ofLp ⬝ᵥ (R *ᵥ x.ofLp) +
            2 * ((-x).ofLp ⬝ᵥ (R *ᵥ (u' s - (-x)).ofLp))) +
            (u' s - (-x)).ofLp ⬝ᵥ (R *ᵥ (u' s - (-x)).ofLp) from fun s ↦ by
          have hu's : (u' s).ofLp = (-x).ofLp + (u' s - (-x)).ofLp := by
            change (u' s).ofLp = (-x).ofLp + ((u' s).ofLp - (-x).ofLp); abel
          simp only [lqRunningCost_apply, Q, Matrix.zero_mulVec, dotProduct_zero, zero_add]
          rw [hu's]; simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
          rw [symm_dotProduct_mulVec_comm hR.isHermitian.isSymm (u' s - (-x)).ofLp (-x).ofLp]
          have hneg : (-x).ofLp = -x.ofLp := rfl
          simp only [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]; ring]
      have h12 : IntegrableOn
          (fun s ↦ x.ofLp ⬝ᵥ (R *ᵥ x.ofLp) + 2 * ((-x).ofLp ⬝ᵥ (R *ᵥ (u' s - (-x)).ofLp)))
          (Ioc 0 1) volume := (integrable_const _).add hcross_int
      rw [integral_add h12 hdiff_int, integral_add (integrable_const _) hcross_int,
        integral_const_mul]
      simp
    rw [hcost0, hcost', hcross_zero]; linarith
  have hD_diag : ∀ i : Fin 3, D i i = R i i := fun i ↦ by
    have h1 := hrep (WithLp.toLp 2 (Pi.single i 1)) 0
    rw [hcost_x0] at h1
    simp only [single_dotProduct_mulVec_single_idx, mul_one,
      show (0 : EuclideanSpace ℝ (Fin 3)).ofLp = 0 from rfl, Matrix.mulVec_zero, dotProduct_zero,
      sub_zero, add_zero] at h1
    exact h1.symm
  rw [hD_diag 1, hD_diag 2]; simp [R]

end Papers.arxiv_2312_10197

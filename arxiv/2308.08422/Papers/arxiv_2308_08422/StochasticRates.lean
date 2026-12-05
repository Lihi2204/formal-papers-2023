module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Norkin, Alois Pichler, Anton
   Kozyriev, "Constrained Global Optimization by Smoothing", arXiv:2308.08422,
   https://arxiv.org/abs/2308.08422. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Projected Gradient Rates and Infinite i.i.d. Trajectory Infrastructure

Shared probabilistic trajectory, projected stochastic gradient descent, convex averaging, and
harmonic-sum infrastructure for Section 4 of Norkin–Pichler–Kozyriev (`arXiv:2308.08422`).

## Main declarations

- `iidSeqMeasure`, `isProbabilityMeasure_iidSeqMeasure`, `iidSeqMeasure_map_fin`,
  `integral_prefix_step_iidSeqMeasure`: infinite i.i.d. sequence measure `Measure.infinitePi` and
  one-step prefix conditioning for functions depending on `ω 0, ..., ω (t - 1)` and `ω t`.
- `projSGDIterate`, `projSGDIterate_mem`, `projSGDIterate_factors_fin`, `weightedAvgIterate`,
  `unifAvgIterate`, `convexOn_weightedAvgIterate`, `convexOn_unifAvgIterate`: projected SGD
  trajectory on a closed convex set and Jensen's inequality for weighted and uniform averages.
- `norm_sub_metricProj_sub_smul_sq_le`, `projSGDIterate_telescope_le`,
  `projSGDIterate_telescope_le_of_unbiased`: pointwise one-step projected descent and generic
  telescoping convergence bounds.
- `sum_inv_succ_le_one_add_log`, `two_mul_sqrt_sub_one_le_sum_inv_sqrt_succ`: partial sum
  bounds for harmonic and inverse-square-root step schedules.

## Axiom status

All declarations in this file rely solely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2308_08422

open MeasureTheory Finset
open scoped InnerProductSpace

/-! ### Infinite i.i.d. sequence measure and prefix conditioning -/

section IIDSequence
variable {B : Type*} [MeasurableSpace B]

/-- Infinite i.i.d. product measure on sequences `ℕ → B` with common marginal `ν`. -/
noncomputable def iidSeqMeasure (ν : Measure B) : Measure (ℕ → B) :=
  Measure.infinitePi (fun _ : ℕ ↦ ν)
/-- Definitional unfolding of `iidSeqMeasure`. -/
theorem iidSeqMeasure_def (ν : Measure B) :
    iidSeqMeasure ν = Measure.infinitePi (fun _ : ℕ ↦ ν) := by rfl
/-- `iidSeqMeasure ν` is a probability measure whenever `ν` is a probability measure. -/
instance isProbabilityMeasure_iidSeqMeasure (ν : Measure B) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (iidSeqMeasure ν) := by rw [iidSeqMeasure_def]; infer_instance

/-- Restricting `iidSeqMeasure ν` to the first `m` coordinates yields `Measure.pi`. -/
theorem iidSeqMeasure_map_fin (ν : Measure B) [IsProbabilityMeasure ν] (m : ℕ) :
    (iidSeqMeasure ν).map (fun ω (i : Fin m) ↦ ω i.1) = Measure.pi (fun _ : Fin m ↦ ν) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun (ω : ℕ → B) (i : Fin m) ↦ ω i.1) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  let t : ℕ → Set B := fun k ↦ if hk : k < m then s ⟨k, hk⟩ else Set.univ
  have hpre : (fun (ω : ℕ → B) (i : Fin m) ↦ ω i.1) ⁻¹' (Set.univ.pi s) =
      (Finset.range m : Set ℕ).pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe,
      Finset.mem_range, t]
    exact ⟨fun h k hk ↦ by simpa [hk] using h ⟨k, hk⟩,
      fun h i ↦ by simpa [i.isLt] using h i.1 i.2⟩
  rw [Measure.map_apply hmeas (.univ_pi hs), hpre, iidSeqMeasure_def,
    Measure.infinitePi_pi _ fun k _ ↦ by
      dsimp only [t]; split_ifs with hlt
      · exact hs ⟨k, hlt⟩
      · exact .univ]
  have hprod : ∏ k ∈ Finset.range m, ν (t k) =
      ∏ k ∈ Finset.range m, if hk : k < m then ν (s ⟨k, hk⟩) else 1 :=
    Finset.prod_congr rfl fun k hk ↦ by simp [t, Finset.mem_range.mp hk]
  rw [hprod, ← Fin.prod_univ_eq_prod_range fun k ↦ if hk : k < m then ν (s ⟨k, hk⟩) else 1]
  simp

/-- Prefix projection onto `Fin m → B` is measure-preserving under `iidSeqMeasure ν`. -/
theorem measurePreserving_prefix_iidSeqMeasure (ν : Measure B) [IsProbabilityMeasure ν]
    (m : ℕ) :
    MeasurePreserving (fun ω (i : Fin m) ↦ ω i.1) (iidSeqMeasure ν)
      (Measure.pi (fun _ : Fin m ↦ ν)) where
  measurable := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  map_eq := iidSeqMeasure_map_fin ν m

/-- Joint prefix-and-step projection `ω ↦ (fun i : Fin t ↦ ω i.1, ω t)` is measure-preserving
from `iidSeqMeasure ν` to `(Measure.pi (fun _ : Fin t ↦ ν)).prod ν`. -/
theorem measurePreserving_prefixStep_iidSeqMeasure (ν : Measure B) [IsProbabilityMeasure ν]
    (t : ℕ) :
    MeasurePreserving (fun ω : ℕ → B ↦ (fun i : Fin t ↦ ω i.1, ω t)) (iidSeqMeasure ν)
      ((Measure.pi (fun _ : Fin t ↦ ν)).prod ν) := by
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ B) (Fin.last t)
  let e := e1.trans MeasurableEquiv.prodComm
  have he : MeasurePreserving e (Measure.pi (fun _ : Fin (t + 1) ↦ ν))
      ((Measure.pi (fun _ : Fin t ↦ ν)).prod ν) :=
    Measure.measurePreserving_swap.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ ν) (Fin.last t))
  have hcomp : (fun ω : ℕ → B ↦ (fun i : Fin t ↦ ω i.1, ω t)) =
      e ∘ (fun ω (i : Fin (t + 1)) ↦ ω i.1) := by
    funext ω; refine Prod.ext (funext fun i ↦ ?_) ?_ <;> (simp [e, e1]; rfl)
  rw [hcomp]
  exact he.comp (measurePreserving_prefix_iidSeqMeasure ν (t + 1))

/-- Integrability of `ω ↦ g (X₀ (ω |_[0,t))) (ω t)` under `iidSeqMeasure ν` is equivalent to
joint integrability on `(Measure.pi (fun _ : Fin t ↦ ν)).prod ν`. -/
theorem integrable_prefix_step_iidSeqMeasure_iff {E : Type*} [MeasurableSpace E] (ν : Measure B)
    [IsProbabilityMeasure ν] (t : ℕ) {X₀ : (Fin t → B) → E} (hX₀ : Measurable X₀)
    {g : E → B → ℝ} (hg : Measurable (Function.uncurry g)) :
    Integrable (fun ω ↦ g (X₀ (fun i : Fin t ↦ ω i.1)) (ω t)) (iidSeqMeasure ν) ↔
      Integrable (fun p : (Fin t → B) × B ↦ g (X₀ p.1) p.2)
        ((Measure.pi (fun _ : Fin t ↦ ν)).prod ν) :=
  (measurePreserving_prefixStep_iidSeqMeasure ν t).integrable_comp
    (hg.comp ((hX₀.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable

/-- Conditional expectation `ω ↦ ∫ b, g (X ω) b ∂ν` is integrable when `g (X ω) (ω t)` is
integrable and `X` factors measurably through `Fin t`. -/
theorem integrable_integral_prefix_step_iidSeqMeasure {E : Type*} [MeasurableSpace E]
    (ν : Measure B) [IsProbabilityMeasure ν] (t : ℕ) {X : (ℕ → B) → E}
    (hX : ∃ X₀ : (Fin t → B) → E, Measurable X₀ ∧ X = fun ω ↦ X₀ (fun i : Fin t ↦ ω i.1))
    {g : E → B → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_int : Integrable (fun ω ↦ g (X ω) (ω t)) (iidSeqMeasure ν)) :
    Integrable (fun ω ↦ ∫ b, g (X ω) b ∂ν) (iidSeqMeasure ν) := by
  rcases hX with ⟨X₀, hX₀, rfl⟩
  exact (measurePreserving_prefix_iidSeqMeasure ν t).integrable_comp_of_integrable
    ((integrable_prefix_step_iidSeqMeasure_iff ν t hX₀ hg_meas).mp hg_int).integral_prod_left

/-- **One-step prefix conditioning under `iidSeqMeasure`**: when `X : (ℕ → B) → E` factors
measurably through the first `t` coordinates `fun i : Fin t ↦ ω i.1`, integrating `g (X ω) (ω t)`
factors as an outer expectation over `ω` and an inner expectation over `b ~ ν`. -/
theorem integral_prefix_step_iidSeqMeasure {E : Type*} [MeasurableSpace E] (ν : Measure B)
    [IsProbabilityMeasure ν] (t : ℕ) {X : (ℕ → B) → E}
    (hX : ∃ X₀ : (Fin t → B) → E, Measurable X₀ ∧ X = fun ω ↦ X₀ (fun i : Fin t ↦ ω i.1))
    {g : E → B → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_int : Integrable (fun ω ↦ g (X ω) (ω t)) (iidSeqMeasure ν)) :
    ∫ ω, g (X ω) (ω t) ∂(iidSeqMeasure ν) =
      ∫ ω, (∫ b, g (X ω) b ∂ν) ∂(iidSeqMeasure ν) := by
  rcases hX with ⟨X₀, hX₀, rfl⟩
  have hgm : Measurable (fun p : (Fin t → B) × B ↦ g (X₀ p.1) p.2) :=
    hg_meas.comp ((hX₀.comp measurable_fst).prodMk measurable_snd)
  have hprod := (integrable_prefix_step_iidSeqMeasure_iff ν t hX₀ hg_meas).mp hg_int
  have hmp1 := measurePreserving_prefixStep_iidSeqMeasure ν t
  have hmp0 := measurePreserving_prefix_iidSeqMeasure ν t
  have h1 : ∫ ω, g (X₀ (fun i : Fin t ↦ ω i.1)) (ω t) ∂(iidSeqMeasure ν) =
      ∫ p, g (X₀ p.1) p.2 ∂((Measure.pi (fun _ : Fin t ↦ ν)).prod ν) := by
    rw [← hmp1.map_eq, integral_map hmp1.measurable.aemeasurable
      (hmp1.map_eq ▸ hgm.aestronglyMeasurable)]
  have h2 : ∫ x, (∫ b, g (X₀ x) b ∂ν) ∂(Measure.pi (fun _ : Fin t ↦ ν)) =
      ∫ ω, (∫ b, g (X₀ (fun i : Fin t ↦ ω i.1)) b ∂ν) ∂(iidSeqMeasure ν) := by
    rw [← hmp0.map_eq, integral_map hmp0.measurable.aemeasurable
      (hmp0.map_eq ▸ hgm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable)]
  exact h1.trans ((integral_prod _ hprod).trans h2)

end IIDSequence

/-! ### Projected SGD trajectory, convex averaging, and Jensen's inequality -/

section Trajectory
variable {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Projected stochastic gradient iterate sequence starting at `x₁` with step sizes `ρ` and
stochastic gradient estimator `est`, projected onto `X` via `Optimization.metricProj`. -/
noncomputable def projSGDIterate (X : Set E) (x₁ : E) (ρ : ℕ → ℝ) (est : ℕ → E → B → E) :
    ℕ → (ℕ → B) → E
  | 0, _ => x₁
  | t + 1, ω =>
      let x := projSGDIterate X x₁ ρ est t ω
      Optimization.metricProj X (x - ρ t • est t x (ω t))
/-- Definitional unfolding of `projSGDIterate`. -/
theorem projSGDIterate_def (X : Set E) (x₁ : E) (ρ : ℕ → ℝ) (est : ℕ → E → B → E) :
    projSGDIterate X x₁ ρ est =
      Nat.rec (fun _ ↦ x₁) (fun t rec ω ↦
        Optimization.metricProj X (rec ω - ρ t • est t (rec ω) (ω t))) := by
  funext t ω; induction t with | zero => rfl | succ t ih => simp only [projSGDIterate, ih]
/-- Base-case evaluation `projSGDIterate ... 0 ω = x₁`. -/
@[simp] theorem projSGDIterate_zero (X : Set E) (x₁ : E) (ρ : ℕ → ℝ) (est : ℕ → E → B → E)
    (ω : ℕ → B) : projSGDIterate X x₁ ρ est 0 ω = x₁ := by rfl
/-- Recursive step evaluation for `projSGDIterate ... (t + 1) ω`. -/
@[simp] theorem projSGDIterate_succ (X : Set E) (x₁ : E) (ρ : ℕ → ℝ) (est : ℕ → E → B → E)
    (t : ℕ) (ω : ℕ → B) :
    projSGDIterate X x₁ ρ est (t + 1) ω =
      Optimization.metricProj X (projSGDIterate X x₁ ρ est t ω -
        ρ t • est t (projSGDIterate X x₁ ρ est t ω) (ω t)) := by rfl
/-- Every iterate `projSGDIterate X x₁ ρ est t ω` lies in `X` when `x₁ ∈ X` and `X` is closed
and convex. -/
theorem projSGDIterate_mem {X : Set E} {x₁ : E} (hx₁ : x₁ ∈ X) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (ρ : ℕ → ℝ) (est : ℕ → E → B → E) (t : ℕ) (ω : ℕ → B) :
    projSGDIterate X x₁ ρ est t ω ∈ X := by
  cases t with
  | zero => exact hx₁
  | succ _ => exact Optimization.metricProj_mem ⟨x₁, hx₁⟩ hclosed hconv _

/-- The `t`-th projected SGD iterate factors measurably through `fun i : Fin t ↦ ω i.1`
whenever each `est τ` (`τ < t`) is jointly measurable. -/
theorem projSGDIterate_factors_fin [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace B] (X : Set E) (x₁ : E) (ρ : ℕ → ℝ)
    (est : ℕ → E → B → E) (t : ℕ) (hest : ∀ τ < t, Measurable (Function.uncurry (est τ))) :
    ∃ X₀ : (Fin t → B) → E,
      Measurable X₀ ∧ projSGDIterate X x₁ ρ est t = fun ω ↦ X₀ (fun i : Fin t ↦ ω i.1) := by
  induction t with
  | zero => exact ⟨fun _ ↦ x₁, measurable_const, by funext ω; rfl⟩
  | succ t ih =>
      rcases ih fun τ hτ ↦ hest τ (Nat.lt_succ_of_lt hτ) with ⟨X₀, hX₀, hEq⟩
      let X₁ : (Fin (t + 1) → B) → E := fun f ↦
        let x := X₀ (fun i : Fin t ↦ f i.castSucc)
        Optimization.metricProj X (x - ρ t • est t x (f (Fin.last t)))
      refine ⟨X₁, ?_, ?_⟩
      · have hx : Measurable (fun f : Fin (t + 1) → B ↦ X₀ (fun i : Fin t ↦ f i.castSucc)) :=
          hX₀.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castSucc i))
        have hest_t := (hest t (Nat.lt_succ_self t)).comp
          (hx.prodMk (measurable_pi_apply (Fin.last t)))
        exact (Optimization.continuous_metricProj X).measurable.comp
          (hx.sub (hest_t.const_smul _))
      · ext ω; simp [X₁, projSGDIterate_succ, congrFun hEq ω]

/-- The `t`-th projected SGD iterate is continuous as a function of `Fin t → B` whenever each
`est τ` (`τ < t`) is jointly continuous. -/
theorem projSGDIterate_factors_fin_continuous [TopologicalSpace B] (X : Set E) (x₁ : E)
    (ρ : ℕ → ℝ) (est : ℕ → E → B → E) (t : ℕ)
    (hest : ∀ τ < t, Continuous (Function.uncurry (est τ))) :
    ∃ X₀ : (Fin t → B) → E,
      Continuous X₀ ∧ projSGDIterate X x₁ ρ est t = fun ω ↦ X₀ (fun i : Fin t ↦ ω i.1) := by
  induction t with
  | zero => exact ⟨fun _ ↦ x₁, continuous_const, by funext ω; rfl⟩
  | succ t ih =>
      rcases ih fun τ hτ ↦ hest τ (Nat.lt_succ_of_lt hτ) with ⟨X₀, hX₀, hEq⟩
      let X₁ : (Fin (t + 1) → B) → E := fun f ↦
        let x := X₀ (fun i : Fin t ↦ f i.castSucc)
        Optimization.metricProj X (x - ρ t • est t x (f (Fin.last t)))
      refine ⟨X₁, ?_, ?_⟩
      · have hx : Continuous (fun f : Fin (t + 1) → B ↦ X₀ (fun i : Fin t ↦ f i.castSucc)) :=
          hX₀.comp (continuous_pi fun i ↦ continuous_apply (Fin.castSucc i))
        have hest_t := (hest t (Nat.lt_succ_self t)).comp
          (hx.prodMk (continuous_apply (Fin.last t)))
        exact (Optimization.continuous_metricProj X).comp (hx.sub (hest_t.const_smul (ρ t)))
      · ext ω; simp [X₁, projSGDIterate_succ, congrFun hEq ω]

/-- The `t`-th projected SGD iterate is measurable on `ℕ → B`. -/
theorem measurable_projSGDIterate [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace B] (X : Set E) (x₁ : E) (ρ : ℕ → ℝ) (est : ℕ → E → B → E) (t : ℕ)
    (hest : ∀ τ < t, Measurable (Function.uncurry (est τ))) :
    Measurable (projSGDIterate X x₁ ρ est t) := by
  rcases projSGDIterate_factors_fin X x₁ ρ est t hest with ⟨X₀, hX₀, hEq⟩
  rw [hEq]; exact hX₀.comp (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)

end Trajectory

section Averaging
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Weighted average `(∑ t < T, w t)⁻¹ • ∑ t < T, w t • x t` of a trajectory `x : ℕ → E`. -/
noncomputable def weightedAvgIterate (w : ℕ → ℝ) (x : ℕ → E) (T : ℕ) : E :=
  (∑ t ∈ Finset.range T, w t)⁻¹ • ∑ t ∈ Finset.range T, w t • x t
/-- Definitional unfolding of `weightedAvgIterate`. -/
theorem weightedAvgIterate_def (w : ℕ → ℝ) (x : ℕ → E) (T : ℕ) :
    weightedAvgIterate w x T =
      (∑ t ∈ Finset.range T, w t)⁻¹ • ∑ t ∈ Finset.range T, w t • x t := by rfl
/-- Zero-horizon weighted average is `0`. -/
@[simp] theorem weightedAvgIterate_zero (w : ℕ → ℝ) (x : ℕ → E) :
    weightedAvgIterate w x 0 = 0 := by simp [weightedAvgIterate_def]
/-- `weightedAvgIterate w x T` coincides with `Finset.centerMass` on `Finset.range T`. -/
theorem weightedAvgIterate_eq_centerMass (w : ℕ → ℝ) (x : ℕ → E) (T : ℕ) :
    weightedAvgIterate w x T = (Finset.range T).centerMass w x := by rfl

/-- Uniform average `(T : ℝ)⁻¹ • ∑ t < T, x t` of a trajectory `x : ℕ → E`. -/
noncomputable def unifAvgIterate (x : ℕ → E) (T : ℕ) : E :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, x t
/-- Definitional unfolding of `unifAvgIterate`. -/
theorem unifAvgIterate_def (x : ℕ → E) (T : ℕ) :
    unifAvgIterate x T = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, x t := by rfl
/-- Zero-horizon uniform average is `0`. -/
@[simp] theorem unifAvgIterate_zero (x : ℕ → E) : unifAvgIterate x 0 = 0 := by
  simp [unifAvgIterate_def]
/-- `unifAvgIterate x T` is `weightedAvgIterate` with constant unit weights `fun _ ↦ 1`. -/
theorem unifAvgIterate_eq_weightedAvgIterate (x : ℕ → E) (T : ℕ) :
    unifAvgIterate x T = weightedAvgIterate (fun _ ↦ 1) x T := by
  simp [unifAvgIterate_def, weightedAvgIterate_def]

/-- Weighted average of points in a convex set `X` lies in `X`. -/
theorem weightedAvgIterate_mem {X : Set E} (hconv : Convex ℝ X) {w : ℕ → ℝ} {x : ℕ → E}
    {T : ℕ} (hw₀ : ∀ t < T, 0 ≤ w t) (hw₁ : 0 < ∑ t ∈ Finset.range T, w t)
    (hx : ∀ t < T, x t ∈ X) : weightedAvgIterate w x T ∈ X :=
  hconv.centerMass_mem (fun t ht ↦ hw₀ t (Finset.mem_range.mp ht)) hw₁
    (fun t ht ↦ hx t (Finset.mem_range.mp ht))

/-- Uniform average of `T ≥ 1` points in a convex set `X` lies in `X`. -/
theorem unifAvgIterate_mem {X : Set E} (hconv : Convex ℝ X) {x : ℕ → E} {T : ℕ} (hT : 1 ≤ T)
    (hx : ∀ t < T, x t ∈ X) : unifAvgIterate x T ∈ X := by
  rw [unifAvgIterate_eq_weightedAvgIterate]
  exact weightedAvgIterate_mem hconv (fun _ _ ↦ zero_le_one) (by simp; omega) hx

/-- **Jensen's inequality for `weightedAvgIterate`**: for convex `F` on `X`, nonnegative
weights of positive sum, and iterates in `X`,
`F (weightedAvgIterate w x T) ≤ (∑ t < T, w t)⁻¹ * ∑ t < T, w t * F (x t)`. -/
theorem convexOn_weightedAvgIterate {X : Set E} {F : E → ℝ} (hF : ConvexOn ℝ X F)
    {w : ℕ → ℝ} {x : ℕ → E} {T : ℕ} (hw₀ : ∀ t < T, 0 ≤ w t)
    (hw₁ : 0 < ∑ t ∈ Finset.range T, w t) (hx : ∀ t < T, x t ∈ X) :
    F (weightedAvgIterate w x T) ≤
      (∑ t ∈ Finset.range T, w t)⁻¹ * ∑ t ∈ Finset.range T, w t * F (x t) := by
  simpa [weightedAvgIterate_eq_centerMass, Finset.centerMass, smul_eq_mul] using
    hF.map_centerMass_le (fun t ht ↦ hw₀ t (Finset.mem_range.mp ht)) hw₁
      (fun t ht ↦ hx t (Finset.mem_range.mp ht))

/-- **Jensen's inequality for `unifAvgIterate`**: for convex `F` on `X`, `1 ≤ T`, and
iterates in `X`, `F (unifAvgIterate x T) ≤ (T : ℝ)⁻¹ * ∑ t < T, F (x t)`. -/
theorem convexOn_unifAvgIterate {X : Set E} {F : E → ℝ} (hF : ConvexOn ℝ X F) {x : ℕ → E}
    {T : ℕ} (hT : 1 ≤ T) (hx : ∀ t < T, x t ∈ X) :
    F (unifAvgIterate x T) ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, F (x t) := by
  rw [unifAvgIterate_eq_weightedAvgIterate]
  simpa using convexOn_weightedAvgIterate hF (fun _ _ ↦ zero_le_one) (by simp; omega) hx

/-- Expectation-level Jensen's inequality for `weightedAvgIterate`. -/
theorem integral_weightedAvgIterate_le_of_convexOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Set E} {F : E → ℝ} (hF : ConvexOn ℝ X F) {w : ℕ → ℝ} {x : ℕ → Ω → E} {T : ℕ}
    (hw₀ : ∀ t < T, 0 ≤ w t) (hw₁ : 0 < ∑ t ∈ Finset.range T, w t)
    (hx : ∀ ω, ∀ t < T, x t ω ∈ X)
    (havg_int : Integrable (fun ω ↦ F (weightedAvgIterate w (fun t ↦ x t ω) T)) P)
    (hx_int : ∀ t < T, Integrable (fun ω ↦ F (x t ω)) P) :
    ∫ ω, F (weightedAvgIterate w (fun t ↦ x t ω) T) ∂P ≤
      (∑ t ∈ Finset.range T, w t)⁻¹ * ∑ t ∈ Finset.range T, w t * ∫ ω, F (x t ω) ∂P := by
  have hterm : ∀ t ∈ Finset.range T, Integrable (fun ω ↦ w t * F (x t ω)) P := fun t ht ↦
    (hx_int t (Finset.mem_range.mp ht)).const_mul (w t)
  refine (integral_mono havg_int ((integrable_finsetSum (Finset.range T) hterm).const_mul _)
    fun ω ↦ convexOn_weightedAvgIterate hF hw₀ hw₁ (hx ω)).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum (Finset.range T) hterm]
  exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _)

/-- Expectation-level Jensen's inequality for `unifAvgIterate`. -/
theorem integral_unifAvgIterate_le_of_convexOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Set E} {F : E → ℝ} (hF : ConvexOn ℝ X F) {x : ℕ → Ω → E} {T : ℕ} (hT : 1 ≤ T)
    (hx : ∀ ω, ∀ t < T, x t ω ∈ X)
    (havg_int : Integrable (fun ω ↦ F (unifAvgIterate (fun t ↦ x t ω) T)) P)
    (hx_int : ∀ t < T, Integrable (fun ω ↦ F (x t ω)) P) :
    ∫ ω, F (unifAvgIterate (fun t ↦ x t ω) T) ∂P ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, F (x t ω) ∂P := by
  simpa [unifAvgIterate_eq_weightedAvgIterate] using
    integral_weightedAvgIterate_le_of_convexOn hF (fun _ _ ↦ zero_le_one) (by simp; omega) hx
      (by simpa [unifAvgIterate_eq_weightedAvgIterate] using havg_int) hx_int

end Averaging

/-! ### One-step projected descent and generic telescoping convergence bounds -/

section TelescopingDescent

/-- **Deterministic one-step projected descent inequality**: for any `xStar ∈ X`,
`‖xStar - Optimization.metricProj X (x - ρ • η)‖ ^ 2 ≤
  ‖xStar - x‖ ^ 2 + 2 * ρ * ⟪η, xStar - x⟫_ℝ + ρ ^ 2 * ‖η‖ ^ 2`. -/
theorem norm_sub_metricProj_sub_smul_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} {xStar : E} (hxStar : xStar ∈ X)
    (x : E) (ρ : ℝ) (η : E) :
    ‖xStar - Optimization.metricProj X (x - ρ • η)‖ ^ 2 ≤
      ‖xStar - x‖ ^ 2 + 2 * ρ * ⟪η, xStar - x⟫_ℝ + ρ ^ 2 * ‖η‖ ^ 2 := by
  have hlip := (Optimization.lipschitzWith_one_metricProj X).dist_le_mul xStar (x - ρ • η)
  rw [Optimization.metricProj_eq_self hxStar, NNReal.coe_one, one_mul, dist_eq_norm,
    dist_eq_norm] at hlip
  refine (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans_eq ?_
  rw [show xStar - (x - ρ • η) = (xStar - x) + ρ • η by abel, norm_add_sq_real,
    real_inner_smul_right, real_inner_comm (xStar - x) η, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

/-- Generic real telescoping inequality: if `u t ≤ c * (a t - a (t + 1)) + b t` for all `t < T`,
`0 ≤ c`, and `0 ≤ a T`, then `∑ t < T, u t ≤ c * a 0 + ∑ t < T, b t`. -/
theorem sum_le_telescope_of_step_le {u a b : ℕ → ℝ} {c : ℝ} {T : ℕ}
    (hc : 0 ≤ c) (haT : 0 ≤ a T) (hstep : ∀ t < T, u t ≤ c * (a t - a (t + 1)) + b t) :
    ∑ t ∈ Finset.range T, u t ≤ c * a 0 + ∑ t ∈ Finset.range T, b t := by
  have hsum := Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub' a T] at hsum
  linarith [mul_nonneg hc haT]

section StochasticDescent
variable {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace B]

/-- One-step expected projected descent inequality at `z ∈ X` from an unbiased (up to `c⁻¹`)
stochastic gradient and second-moment bound `V`. -/
theorem one_step_expected_descent_of_unbiased (ν : Measure B) [IsProbabilityMeasure ν]
    {X : Set E} {xStar : E} (hxStar : xStar ∈ X) {F : E → ℝ} {est : E → B → E} {z g : E}
    {c ρ V : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hest_meas : Measurable (est z))
    (hest_int : Integrable (est z) ν) (hsq_int : Integrable (fun b ↦ ‖est z b‖ ^ 2) ν)
    (hunbiased : ∫ b, est z b ∂ν = c⁻¹ • g) (hconv_grad : ⟪g, xStar - z⟫_ℝ ≤ F xStar - F z)
    (hvar : ∫ b, ‖est z b‖ ^ 2 ∂ν ≤ V) :
    2 * ρ * (F z - F xStar) ≤
      c * (‖xStar - z‖ ^ 2 -
        ∫ b, ‖xStar - Optimization.metricProj X (z - ρ • est z b)‖ ^ 2 ∂ν) +
        ρ ^ 2 * c * V := by
  have h1 : Integrable (fun _ : B ↦ ‖xStar - z‖ ^ 2) ν := integrable_const _
  have h2 : Integrable (fun b ↦ 2 * ρ * ⟪est z b, xStar - z⟫_ℝ) ν :=
    (hest_int.inner_const (xStar - z)).const_mul (2 * ρ)
  have h3 : Integrable (fun b ↦ ρ ^ 2 * ‖est z b‖ ^ 2) ν := hsq_int.const_mul (ρ ^ 2)
  have h12 : Integrable (fun b ↦ ‖xStar - z‖ ^ 2 + 2 * ρ * ⟪est z b, xStar - z⟫_ℝ) ν :=
    h1.add h2
  have hrhs_int : Integrable
      (fun b ↦ ‖xStar - z‖ ^ 2 + 2 * ρ * ⟪est z b, xStar - z⟫_ℝ + ρ ^ 2 * ‖est z b‖ ^ 2) ν :=
    h12.add h3
  have hlhs_meas : Measurable
      (fun b ↦ ‖xStar - Optimization.metricProj X (z - ρ • est z b)‖ ^ 2) :=
    ((continuous_const.sub continuous_id).norm.pow 2).measurable.comp
      ((Optimization.continuous_metricProj X).measurable.comp
        (measurable_const.sub (hest_meas.const_smul ρ)))
  have hlhs_int : Integrable
      (fun b ↦ ‖xStar - Optimization.metricProj X (z - ρ • est z b)‖ ^ 2) ν :=
    hrhs_int.mono' hlhs_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun b ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_sub_metricProj_sub_smul_sq_le hxStar z ρ (est z b))
  have hint := integral_mono hlhs_int hrhs_int fun b ↦
    norm_sub_metricProj_sub_smul_sq_le hxStar z ρ (est z b)
  rw [integral_add h12 h3, integral_add h1 h2] at hint
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul] at hint
  have hinner_eq : ∫ b, ⟪est z b, xStar - z⟫_ℝ ∂ν = c⁻¹ * ⟪g, xStar - z⟫_ℝ := by
    rw [show (fun b ↦ ⟪est z b, xStar - z⟫_ℝ) = (fun b ↦ ⟪xStar - z, est z b⟫_ℝ) from
      funext fun b ↦ real_inner_comm _ _]
    rw [integral_inner hest_int (xStar - z), hunbiased, real_inner_smul_right,
      real_inner_comm (xStar - z) g]
  have hinner_le : ∫ b, ⟪est z b, xStar - z⟫_ℝ ∂ν ≤ c⁻¹ * (F xStar - F z) := by
    rw [hinner_eq]; exact mul_le_mul_of_nonneg_left hconv_grad (inv_nonneg.mpr hc.le)
  have hcomb : ∫ b, ‖xStar - Optimization.metricProj X (z - ρ • est z b)‖ ^ 2 ∂ν ≤
      ‖xStar - z‖ ^ 2 + 2 * ρ * (c⁻¹ * (F xStar - F z)) + ρ ^ 2 * V := by
    linarith [mul_le_mul_of_nonneg_left hinner_le (by positivity : 0 ≤ 2 * ρ),
      mul_le_mul_of_nonneg_left hvar (sq_nonneg ρ)]
  have hmul := mul_le_mul_of_nonneg_left hcomb hc.le
  have hcc : c * (2 * ρ * (c⁻¹ * (F xStar - F z))) = 2 * ρ * (F xStar - F z) := by
    field_simp [hc.ne']
  linarith

/-- **Generic projected-SGD telescoping convergence bound**: under a one-step expected descent
inequality at every `z ∈ X` for `t < T`, summing over `t < T` yields
`2 * ∑ t < T, ρ t * (𝔼[F t (x_t)] - F t xStar) ≤ c * ‖xStar - x₁‖ ^ 2 + c * ∑ t < T, ...`. -/
theorem projSGDIterate_telescope_le (ν : Measure B) [IsProbabilityMeasure ν]
    {X : Set E} {x₁ xStar : E} (hx₁ : x₁ ∈ X) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (ρ : ℕ → ℝ) (est : ℕ → E → B → E) (F : ℕ → E → ℝ) (V : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    {T : ℕ} (hest_meas : ∀ t < T, Measurable (Function.uncurry (est t)))
    (hF_int : ∀ t < T,
      Integrable (fun ω ↦ F t (projSGDIterate X x₁ ρ est t ω)) (iidSeqMeasure ν))
    (hdist_int : ∀ t ≤ T,
      Integrable (fun ω ↦ ‖xStar - projSGDIterate X x₁ ρ est t ω‖ ^ 2) (iidSeqMeasure ν))
    (hstep : ∀ t < T, ∀ z ∈ X, 2 * ρ t * (F t z - F t xStar) ≤
      c * (‖xStar - z‖ ^ 2 -
        ∫ b, ‖xStar - Optimization.metricProj X (z - ρ t • est t z b)‖ ^ 2 ∂ν) +
        (ρ t) ^ 2 * c * V t) :
    2 * ∑ t ∈ Finset.range T,
        ρ t * (∫ ω, F t (projSGDIterate X x₁ ρ est t ω) ∂(iidSeqMeasure ν) - F t xStar) ≤
      c * ‖xStar - x₁‖ ^ 2 + c * ∑ t ∈ Finset.range T, (ρ t) ^ 2 * V t := by
  let P := iidSeqMeasure ν
  let x := projSGDIterate X x₁ ρ est
  let a : ℕ → ℝ := fun t ↦ ∫ ω, ‖xStar - x t ω‖ ^ 2 ∂P
  let u : ℕ → ℝ := fun t ↦ 2 * ρ t * (∫ ω, F t (x t ω) ∂P - F t xStar)
  let b : ℕ → ℝ := fun t ↦ c * ((ρ t) ^ 2 * V t)
  have ha0 : a 0 = ‖xStar - x₁‖ ^ 2 := by simp [a, x, P, integral_const]
  have hstep_exp : ∀ t < T, u t ≤ c * (a t - a (t + 1)) + b t := fun t ht ↦ by
    let g : E → B → ℝ := fun z s ↦
      ‖xStar - Optimization.metricProj X (z - ρ t • est t z s)‖ ^ 2
    have hg_meas : Measurable (Function.uncurry g) :=
      ((continuous_const.sub continuous_id).norm.pow 2).measurable.comp
        ((Optimization.continuous_metricProj X).measurable.comp
          (measurable_fst.sub ((hest_meas t ht).const_smul (ρ t))))
    have hfac := projSGDIterate_factors_fin X x₁ ρ est t
      (fun τ hτ ↦ hest_meas τ (lt_trans hτ ht))
    have hg_int : Integrable (fun ω ↦ g (x t ω) (ω t)) P := by
      simpa [g, x, projSGDIterate_succ] using hdist_int (t + 1) ht
    have hcond_eq : a (t + 1) = ∫ ω, (∫ s, g (x t ω) s ∂ν) ∂P := by
      simpa [a, x, g, projSGDIterate_succ] using
        integral_prefix_step_iidSeqMeasure ν t hfac hg_meas hg_int
    have hcond_int : Integrable (fun ω ↦ ∫ s, g (x t ω) s ∂ν) P :=
      integrable_integral_prefix_step_iidSeqMeasure ν t hfac hg_meas hg_int
    have hdiff_int : Integrable (fun ω ↦ ‖xStar - x t ω‖ ^ 2 - ∫ s, g (x t ω) s ∂ν) P :=
      (hdist_int t ht.le).sub hcond_int
    have hlhs_int : Integrable (fun ω ↦ 2 * ρ t * (F t (x t ω) - F t xStar)) P :=
      ((hF_int t ht).sub (integrable_const _)).const_mul (2 * ρ t)
    have hrhs_int : Integrable
        (fun ω ↦ c * (‖xStar - x t ω‖ ^ 2 - ∫ s, g (x t ω) s ∂ν) + b t) P :=
      (hdiff_int.const_mul c).add (integrable_const _)
    have hint := integral_mono hlhs_int hrhs_int fun ω ↦ by
      simpa [b, mul_assoc, mul_left_comm, mul_comm] using
        hstep t ht (x t ω) (projSGDIterate_mem hx₁ hclosed hconv ρ est t ω)
    have hlhs_eq : ∫ ω, 2 * ρ t * (F t (x t ω) - F t xStar) ∂P = u t := by
      dsimp only [u, x, P]
      rw [integral_const_mul, integral_sub (hF_int t ht) (integrable_const _)]
      simp [integral_const]
    have hrhs_eq : ∫ ω, (c * (‖xStar - x t ω‖ ^ 2 - ∫ s, g (x t ω) s ∂ν) + b t) ∂P =
        c * (a t - a (t + 1)) + b t := by
      dsimp only [a, x, P]
      rw [integral_add (hdiff_int.const_mul c) (integrable_const _), integral_const_mul,
        integral_sub (hdist_int t ht.le) hcond_int, ← hcond_eq]
      simp [a, x, P, integral_const]
    linarith
  have htel := sum_le_telescope_of_step_le hc (integral_nonneg fun _ ↦ sq_nonneg _) hstep_exp
  rw [ha0, ← Finset.mul_sum] at htel
  simpa [u, b, ← Finset.mul_sum, mul_assoc] using htel

/-- **Generic projected-SGD telescoping convergence bound from unbiasedness and variance**:
combines `one_step_expected_descent_of_unbiased` and `projSGDIterate_telescope_le`. -/
theorem projSGDIterate_telescope_le_of_unbiased (ν : Measure B) [IsProbabilityMeasure ν]
    {X : Set E} {x₁ xStar : E} (hx₁ : x₁ ∈ X) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (hxStar : xStar ∈ X) (ρ : ℕ → ℝ) (est : ℕ → E → B → E) (F : ℕ → E → ℝ)
    (g : ℕ → E → E) (V : ℕ → ℝ) {c : ℝ} (hc : 0 < c) {T : ℕ} (hρ : ∀ t < T, 0 ≤ ρ t)
    (hest_meas : ∀ t < T, Measurable (Function.uncurry (est t)))
    (hF_int : ∀ t < T,
      Integrable (fun ω ↦ F t (projSGDIterate X x₁ ρ est t ω)) (iidSeqMeasure ν))
    (hdist_int : ∀ t ≤ T,
      Integrable (fun ω ↦ ‖xStar - projSGDIterate X x₁ ρ est t ω‖ ^ 2) (iidSeqMeasure ν))
    (hest_int : ∀ t < T, ∀ z ∈ X, Integrable (est t z) ν)
    (hsq_int : ∀ t < T, ∀ z ∈ X, Integrable (fun b ↦ ‖est t z b‖ ^ 2) ν)
    (hunbiased : ∀ t < T, ∀ z ∈ X, ∫ b, est t z b ∂ν = c⁻¹ • g t z)
    (hconv_grad : ∀ t < T, ∀ z ∈ X, ⟪g t z, xStar - z⟫_ℝ ≤ F t xStar - F t z)
    (hvar : ∀ t < T, ∀ z ∈ X, ∫ b, ‖est t z b‖ ^ 2 ∂ν ≤ V t) :
    2 * ∑ t ∈ Finset.range T,
        ρ t * (∫ ω, F t (projSGDIterate X x₁ ρ est t ω) ∂(iidSeqMeasure ν) - F t xStar) ≤
      c * ‖xStar - x₁‖ ^ 2 + c * ∑ t ∈ Finset.range T, (ρ t) ^ 2 * V t :=
  projSGDIterate_telescope_le ν hx₁ hclosed hconv ρ est F V hc.le hest_meas hF_int hdist_int
    fun t ht z hz ↦ one_step_expected_descent_of_unbiased ν hxStar hc (hρ t ht)
      ((hest_meas t ht).comp (measurable_const.prodMk measurable_id)) (hest_int t ht z hz)
      (hsq_int t ht z hz) (hunbiased t ht z hz) (hconv_grad t ht z hz) (hvar t ht z hz)

end StochasticDescent
end TelescopingDescent

/-! ### Harmonic and inverse-square-root partial sum bounds -/

section HarmonicSums

/-- Harmonic sum logarithmic upper bound: for `1 ≤ t`,
`∑ τ < t, ((τ + 1 : ℝ)⁻¹) ≤ 1 + Real.log t`. -/
theorem sum_inv_succ_le_one_add_log (t : ℕ) (ht : 1 ≤ t) :
    ∑ τ ∈ Finset.range t, ((τ + 1 : ℝ)⁻¹) ≤ 1 + Real.log t := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      rw [Finset.sum_range_succ]
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      have hinv : 1 - (((k : ℝ) + 1) / (k : ℝ))⁻¹ = ((k : ℝ) + 1)⁻¹ := by
        field_simp [hk_pos.ne', hk1_pos.ne']; ring
      rw [hinv, Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
      have hcast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; rfl
      rw [hcast]; linarith

/-- Strong inverse-square-root partial sum lower bound: for all `t : ℕ`,
`2 * (Real.sqrt (t + 1) - 1) ≤ ∑ τ < t, (Real.sqrt (τ + 1))⁻¹`. -/
theorem two_mul_sqrt_add_one_sub_one_le_sum_inv_sqrt_succ (t : ℕ) :
    2 * (Real.sqrt (t + 1) - 1) ≤ ∑ τ ∈ Finset.range t, (Real.sqrt (τ + 1))⁻¹ := by
  induction t with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hpos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hle : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt ((k : ℝ) + 2) :=
        Real.sqrt_le_sqrt (by linarith)
      have hmul : (Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1)) *
          (2 * Real.sqrt ((k : ℝ) + 1)) ≤ 1 := by
        calc
          (Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1)) *
              (2 * Real.sqrt ((k : ℝ) + 1))
            ≤ (Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1)) *
                (Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hle)
          _ = (Real.sqrt ((k : ℝ) + 2)) ^ 2 - (Real.sqrt ((k : ℝ) + 1)) ^ 2 := by ring
          _ = 1 := by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
      have hstep : 2 * (Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1)) ≤
          (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
        rw [← one_div, le_div_iff₀ hpos]; linarith
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast]; linarith

/-- Inverse-square-root partial sum lower bound: for `1 ≤ t`,
`2 * (Real.sqrt t - 1) ≤ ∑ τ < t, (Real.sqrt (τ + 1))⁻¹`. -/
theorem two_mul_sqrt_sub_one_le_sum_inv_sqrt_succ (t : ℕ) (ht : 1 ≤ t) :
    2 * (Real.sqrt t - 1) ≤ ∑ τ ∈ Finset.range t, (Real.sqrt (τ + 1))⁻¹ := by
  have h0 := two_mul_sqrt_add_one_sub_one_le_sum_inv_sqrt_succ (t - 1)
  have hcast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
    have : t - 1 + 1 = t := Nat.sub_add_cancel ht
    exact_mod_cast this
  rw [hcast] at h0
  exact h0.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le t 1))
    fun _ _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))

end HarmonicSums

end Papers.arxiv_2308_08422

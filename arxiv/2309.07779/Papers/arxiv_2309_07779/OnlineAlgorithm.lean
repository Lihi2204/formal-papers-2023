module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Peter Oswald, "Convergence
   analysis of online algorithms for vector-valued kernel regression", arXiv:2309.07779 (v5),
   https://arxiv.org/abs/2309.07779v5. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.StepSize
public import Papers.arxiv_2309_07779.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Online Learning Algorithm, Schedule Identities, Measurability, and Error Expansions

This module defines the regularization schedule `α_m`, complementary weight `1 - α_m`, polynomial
step-size schedule `μ_m`, single update step `onlineStep`, recursive iterates `onlineSeq`, and
pointwise one-step error decompositions for `arXiv:2309.07779v5` (*Convergence analysis of online
algorithms for vector-valued kernel regression*, Michael Griebel & Peter Oswald).

## Main declarations

* `Papers.arxiv_2309_07779.regParam`, `Papers.arxiv_2309_07779.oneSubRegParam`,
  `Papers.arxiv_2309_07779.stepParam`: `α_m = (m + 1) / (m + 2)`, `1 - α_m = 1 / (m + 2)`, and
  `μ_m = A / (m + 1) ^ t`.
* `Papers.arxiv_2309_07779.onlineStep`, `Papers.arxiv_2309_07779.onlineSeq`,
  `Papers.arxiv_2309_07779.onlineRKHSSeq`,
  `Papers.arxiv_2309_07779.ofFeature_onlineSeq_eq_onlineRKHSSeq`,
  `Papers.arxiv_2309_07779.ofFeature_onlineSeq_succ_apply`: online feature update
  `u^{(m+1)} = α_m (u^{(m)} + μ_m R_{ω_m}(y_m - R_{ω_m}^* u^{(m)}))` and its
  equivalent RKHS recursion `f^{(m+1)}(ω) = α_m (f^{(m)}(ω) + μ_m K(ω, ω_m)(y_m - f^{(m)}(ω_m)))`.
* `Papers.arxiv_2309_07779.onlineSeq_factors_fin`,
  `Papers.arxiv_2309_07779.measurable_onlineSeq`: finite-prefix Borel factorization of `u^{(m)}`
  on `(Fin m → Ω × Y)` establishing independence of `u^{(m)}` from sample `(ω_m, y_m)`.
* `Papers.arxiv_2309_07779.onlineErr`, `Papers.arxiv_2309_07779.noiselessStepErr`,
  `Papers.arxiv_2309_07779.onlineErr_succ_eq`, `Papers.arxiv_2309_07779.norm_sub_smul_sq_eq`,
  `Papers.arxiv_2309_07779.cross_noise_term_le`,
  `Papers.arxiv_2309_07779.noiselessStepErr_norm_sq_eq`: pointwise deterministic and noisy
  one-step squared-norm decompositions.

## Source correspondence

Corresponds to `CA_LearningPaper_Revision_Accepted_final.tex` lines 272–289 and lines 714–760.

## Formalization notes

None for the schedule definitions, measurability, and pointwise identities in this module.
-/

public section

namespace Papers.arxiv_2309_07779

open Filter MeasureTheory TopologicalSpace Topology
open scoped RealInnerProductSpace

section Parameters

/-- Regularization parameter `α_m = (m + 1) / (m + 2)`. -/
noncomputable def regParam (m : ℕ) : ℝ :=
  ((m : ℝ) + 1) / ((m : ℝ) + 2)

/-- Complementary regularization factor `1 - α_m = 1 / (m + 2)`. -/
noncomputable def oneSubRegParam (m : ℕ) : ℝ :=
  1 / ((m : ℝ) + 2)

/-- Step-size schedule `μ_m = A / (m + 1) ^ t` expressed via `ProbabilityTheory.polyStepSize`. -/
noncomputable def stepParam (A t : ℝ) (m : ℕ) : ℝ :=
  ProbabilityTheory.polyStepSize A 1 t m

@[simp]
theorem regParam_apply (m : ℕ) : regParam m = ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
  rw [regParam]

@[simp]
theorem oneSubRegParam_apply (m : ℕ) : oneSubRegParam m = 1 / ((m : ℝ) + 2) := by
  rw [oneSubRegParam]

@[simp]
theorem stepParam_apply (A t : ℝ) (m : ℕ) : stepParam A t m = A / ((m : ℝ) + 1) ^ t := by
  rw [stepParam, ProbabilityTheory.polyStepSize_apply]

theorem regParam_pos (m : ℕ) : 0 < regParam m := by
  rw [regParam_apply]
  positivity

theorem regParam_le_one (m : ℕ) : regParam m ≤ 1 := by
  rw [regParam_apply, div_le_one (by positivity)]
  linarith

theorem oneSubRegParam_pos (m : ℕ) : 0 < oneSubRegParam m := by
  rw [oneSubRegParam_apply]
  positivity

theorem regParam_add_oneSubRegParam (m : ℕ) : regParam m + oneSubRegParam m = 1 := by
  rw [regParam_apply, oneSubRegParam_apply]
  have h : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem one_sub_regParam (m : ℕ) : 1 - regParam m = oneSubRegParam m := by
  linarith [regParam_add_oneSubRegParam m]

theorem regParam_eq_mul_oneSubRegParam (m : ℕ) :
    regParam m = ((m : ℝ) + 1) * oneSubRegParam m := by
  rw [regParam_apply, oneSubRegParam_apply]
  ring

theorem regParam_mul_prev_oneSubRegParam (m : ℕ) :
    regParam m * ((m : ℝ) + 1)⁻¹ = oneSubRegParam m := by
  rw [regParam_apply, oneSubRegParam_apply]
  have h : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem regParam_div_oneSubRegParam (m : ℕ) :
    regParam m / oneSubRegParam m = (m : ℝ) + 1 := by
  rw [regParam_apply, oneSubRegParam_apply]
  have h : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp

theorem stepParam_pos {A : ℝ} (hA : 0 < A) (t : ℝ) (m : ℕ) : 0 < stepParam A t m := by
  rw [stepParam]
  exact ProbabilityTheory.polyStepSize_pos hA one_pos m

theorem stepParam_le {A t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (m : ℕ) : stepParam A t m ≤ A := by
  rw [stepParam_apply]
  have h1 : 1 ≤ ((m : ℝ) + 1) ^ t := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m]) ht
  exact div_le_self hA h1

end Parameters

section Iterates

variable {Ω Y V : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Single online gradient-regularization step in the feature space `V`:
`α • (v + μ • R_ω (y - R_ω^* v))`. -/
noncomputable def onlineStep (R : Ω → Y →L[ℝ] V) (α μ : ℝ) (z : Ω × Y) (v : V) : V :=
  α • (v + μ • R z.1 (z.2 - (R z.1).adjoint v))

theorem onlineStep_def (R : Ω → Y →L[ℝ] V) (α μ : ℝ) (z : Ω × Y) (v : V) :
    onlineStep R α μ z v = α • (v + μ • R z.1 (z.2 - (R z.1).adjoint v)) := by
  rw [onlineStep]

/-- Online learning sequence `u^{(m)}` generated recursively from initial point `u₀` and samples
`samples : ℕ → Ω × Y`. -/
noncomputable def onlineSeq (R : Ω → Y →L[ℝ] V) (α μ : ℕ → ℝ) (u₀ : V)
    (samples : ℕ → Ω × Y) : ℕ → V
  | 0 => u₀
  | m + 1 => onlineStep R (α m) (μ m) (samples m) (onlineSeq R α μ u₀ samples m)

@[simp]
theorem onlineSeq_zero (R : Ω → Y →L[ℝ] V) (α μ : ℕ → ℝ) (u₀ : V) (samples : ℕ → Ω × Y) :
    onlineSeq R α μ u₀ samples 0 = u₀ := by
  rw [onlineSeq]

@[simp]
theorem onlineSeq_succ (R : Ω → Y →L[ℝ] V) (α μ : ℕ → ℝ) (u₀ : V) (samples : ℕ → Ω × Y)
    (m : ℕ) :
    onlineSeq R α μ u₀ samples (m + 1) =
      onlineStep R (α m) (μ m) (samples m) (onlineSeq R α μ u₀ samples m) := by
  rw [onlineSeq]

/-- Intrinsic RKHS learning sequence `f^{(m)}` generated directly in `FeatureRKHS R`: `f^{(m+1)}
= α_m • (f^{(m)} + μ_m • K_{ω_m}(y_m - f^{(m)}(ω_m)))`. -/
noncomputable def onlineRKHSSeq (R : Ω → Y →L[ℝ] V)
    [Fact (Function.Injective (evalFeature R))]
    (α μ : ℕ → ℝ) (f₀ : FeatureRKHS R) (samples : ℕ → Ω × Y) : ℕ → FeatureRKHS R
  | 0 => f₀
  | m + 1 =>
      let f := onlineRKHSSeq R α μ f₀ samples m
      α m • (f + μ m • RKHS.kerFun (FeatureRKHS R) (samples m).1
        ((samples m).2 - f (samples m).1))

@[simp]
theorem onlineRKHSSeq_zero (R : Ω → Y →L[ℝ] V)
    [Fact (Function.Injective (evalFeature R))]
    (α μ : ℕ → ℝ) (f₀ : FeatureRKHS R) (samples : ℕ → Ω × Y) :
    onlineRKHSSeq R α μ f₀ samples 0 = f₀ := by
  rw [onlineRKHSSeq]

@[simp]
theorem onlineRKHSSeq_succ (R : Ω → Y →L[ℝ] V)
    [Fact (Function.Injective (evalFeature R))]
    (α μ : ℕ → ℝ) (f₀ : FeatureRKHS R) (samples : ℕ → Ω × Y) (m : ℕ) :
    onlineRKHSSeq R α μ f₀ samples (m + 1) =
      α m • (onlineRKHSSeq R α μ f₀ samples m +
        μ m • RKHS.kerFun (FeatureRKHS R) (samples m).1
          ((samples m).2 - onlineRKHSSeq R α μ f₀ samples m (samples m).1)) := by
  rw [onlineRKHSSeq]

/-- Pointwise evaluation of the intrinsic RKHS update:
`f^{(m+1)}(ω) = α_m • (f^{(m)}(ω) + μ_m • K(ω, ω_m)(y_m - f^{(m)}(ω_m)))`. -/
theorem onlineRKHSSeq_succ_apply (R : Ω → Y →L[ℝ] V)
    [Fact (Function.Injective (evalFeature R))]
    (α μ : ℕ → ℝ) (f₀ : FeatureRKHS R) (samples : ℕ → Ω × Y) (m : ℕ) (ω : Ω) :
    onlineRKHSSeq R α μ f₀ samples (m + 1) ω =
      α m • (onlineRKHSSeq R α μ f₀ samples m ω +
        μ m • RKHS.kernel (FeatureRKHS R) ω (samples m).1
          ((samples m).2 - onlineRKHSSeq R α μ f₀ samples m (samples m).1)) := by
  rw [onlineRKHSSeq_succ, rkhs_kernel_eq_opKernel]
  simp only [featureRKHS_coe_apply, rkhs_kerFun_eq, toFeature_smul, toFeature_add,
    toFeature_ofFeature, map_smul, map_add, opKernel_apply]

/-- Exact equivalence between feature-space iterates and intrinsic RKHS
iterates: `ofFeature R (u^{(m)}) = f^{(m)}` for all `m`. -/
theorem ofFeature_onlineSeq_eq_onlineRKHSSeq (R : Ω → Y →L[ℝ] V)
    [Fact (Function.Injective (evalFeature R))] (α μ : ℕ → ℝ) (u₀ : V)
    (samples : ℕ → Ω × Y) (m : ℕ) :
    ofFeature R (onlineSeq R α μ u₀ samples m) =
      onlineRKHSSeq R α μ (ofFeature R u₀) samples m := by
  induction m with
  | zero =>
      rw [onlineSeq_zero, onlineRKHSSeq_zero]
  | succ m ih =>
      rw [onlineSeq_succ, onlineStep_def, onlineRKHSSeq_succ, ← ih]
      ext
      simp only [toFeature_ofFeature, toFeature_smul, toFeature_add, rkhs_kerFun_eq,
        featureRKHS_coe_apply]

/-- Equivalent RKHS recursion: for `f^{(m)} := ofFeature R u^{(m)}` under
`Fact (Function.Injective (evalFeature R))`,
`f^{(m+1)}(ω) = α_m • (f^{(m)}(ω) + μ_m • K(ω, ω_m)(y_m - f^{(m)}(ω_m)))`. -/
theorem ofFeature_onlineSeq_succ_apply (R : Ω → Y →L[ℝ] V)
    [Fact (Function.Injective (evalFeature R))] (α μ : ℕ → ℝ) (u₀ : V)
    (samples : ℕ → Ω × Y) (m : ℕ) (ω : Ω) :
    let f : ℕ → FeatureRKHS R := fun k ↦ ofFeature R (onlineSeq R α μ u₀ samples k)
    (f (m + 1)) ω = α m • ((f m) ω +
      μ m • RKHS.kernel (FeatureRKHS R) ω (samples m).1 ((samples m).2 - (f m) (samples m).1)) := by
  intro f
  dsimp only [f]
  rw [onlineSeq_succ, onlineStep_def, rkhs_kernel_eq_opKernel]
  simp only [featureRKHS_coe_apply, toFeature_ofFeature, map_smul, map_add, opKernel_apply]

section Measurability

variable [MeasurableSpace Ω] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SeparableSpace V] [MeasurableSpace V] [BorelSpace V]

theorem stronglyMeasurable_onlineStep {R : Ω → Y →L[ℝ] V}
    (hmeas : IsWeaklyMeasurableFeature R) (α μ : ℝ) :
    StronglyMeasurable (fun p : (Ω × Y) × V ↦ onlineStep R α μ p.1 p.2) := by
  have heq : (fun p : (Ω × Y) × V ↦ onlineStep R α μ p.1 p.2) =
      fun p : (Ω × Y) × V ↦ α • (p.2 + μ • R p.1.1 (p.1.2 - (R p.1.1).adjoint p.2)) := by
    funext p; exact onlineStep_def R α μ p.1 p.2
  rw [heq]
  have hres : Measurable (fun p : (Ω × Y) × V ↦ p.1.2 - (R p.1.1).adjoint p.2) := by
    have hy : Measurable (fun p : (Ω × Y) × V ↦ p.1.2) := measurable_snd.comp measurable_fst
    have hadj : Measurable (fun p : (Ω × Y) × V ↦ (R p.1.1).adjoint p.2) :=
      (measurable_evalFeature_uncurry hmeas).comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd)
    exact hy.sub hadj
  have hR : StronglyMeasurable (fun p : (Ω × Y) × V ↦
      R p.1.1 (p.1.2 - (R p.1.1).adjoint p.2)) :=
    (stronglyMeasurable_feature_uncurry hmeas).comp_measurable
      ((measurable_fst.comp measurable_fst).prodMk hres)
  have hv : StronglyMeasurable (fun p : (Ω × Y) × V ↦ p.2) :=
    continuous_id.stronglyMeasurable.comp_measurable measurable_snd
  exact (hv.add (hR.const_smul μ)).const_smul α

theorem measurable_onlineStep {R : Ω → Y →L[ℝ] V}
    (hmeas : IsWeaklyMeasurableFeature R) (α μ : ℝ) :
    Measurable (fun p : (Ω × Y) × V ↦ onlineStep R α μ p.1 p.2) :=
  (stronglyMeasurable_onlineStep hmeas α μ).measurable

private noncomputable def onlinePrefixMap (R : Ω → Y →L[ℝ] V) (α μ : ℕ → ℝ) (u₀ : V) :
    (m : ℕ) → (Fin m → Ω × Y) → V
  | 0, _ => u₀
  | m + 1, z => onlineStep R (α m) (μ m) (z ⟨m, Nat.lt_succ_self m⟩)
      (onlinePrefixMap R α μ u₀ m (fun i ↦ z ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self m)⟩))

private lemma measurable_onlinePrefixMap {R : Ω → Y →L[ℝ] V}
    (hmeas : IsWeaklyMeasurableFeature R) (α μ : ℕ → ℝ) (u₀ : V) :
    ∀ m : ℕ, Measurable (onlinePrefixMap R α μ u₀ m)
  | 0 => measurable_const
  | m + 1 => by
      have hm := measurable_onlinePrefixMap hmeas α μ u₀ m
      have hproj : Measurable (fun z : Fin (m + 1) → Ω × Y ↦ z ⟨m, Nat.lt_succ_self m⟩) :=
        measurable_pi_apply _
      have hsub : Measurable (fun z : Fin (m + 1) → Ω × Y ↦
          (fun i : Fin m ↦ z ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self m)⟩)) :=
        Measurable.of_eval fun i ↦
          measurable_pi_apply (⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self m)⟩ : Fin (m + 1))
      exact (measurable_onlineStep hmeas (α m) (μ m)).comp (hproj.prodMk (hm.comp hsub))

omit [MeasurableSpace Ω] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SeparableSpace V] [MeasurableSpace V] [BorelSpace V] in
private lemma onlineSeq_eq_onlinePrefixMap (R : Ω → Y →L[ℝ] V) (α μ : ℕ → ℝ) (u₀ : V)
    (samples : ℕ → Ω × Y) :
    ∀ m : ℕ, onlineSeq R α μ u₀ samples m =
      onlinePrefixMap R α μ u₀ m (fun i : Fin m ↦ samples i.1)
  | 0 => by rw [onlineSeq_zero, onlinePrefixMap]
  | m + 1 => by
      rw [onlineSeq_succ, onlinePrefixMap, onlineSeq_eq_onlinePrefixMap R α μ u₀ samples m]

theorem onlineSeq_factors_fin {R : Ω → Y →L[ℝ] V} (hmeas : IsWeaklyMeasurableFeature R)
    (α μ : ℕ → ℝ) (u₀ : V) (m : ℕ) :
    ∃ F : (Fin m → Ω × Y) → V, Measurable F ∧
      ∀ samples : ℕ → Ω × Y, onlineSeq R α μ u₀ samples m = F (fun i : Fin m ↦ samples i.1) :=
  ⟨onlinePrefixMap R α μ u₀ m, measurable_onlinePrefixMap hmeas α μ u₀ m,
    fun samples ↦ onlineSeq_eq_onlinePrefixMap R α μ u₀ samples m⟩

theorem measurable_onlineSeq {R : Ω → Y →L[ℝ] V} (hmeas : IsWeaklyMeasurableFeature R)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (α μ : ℕ → ℝ) (u₀ : V)
    {samples : ℕ → Ω₀ → Ω × Y} (hs : ∀ k, Measurable (samples k)) (m : ℕ) :
    Measurable (fun ω₀ ↦ onlineSeq R α μ u₀ (fun k ↦ samples k ω₀) m) := by
  obtain ⟨F, hFm, hFeq⟩ := onlineSeq_factors_fin hmeas α μ u₀ m
  have heq : (fun ω₀ ↦ onlineSeq R α μ u₀ (fun k ↦ samples k ω₀) m) =
      F ∘ (fun ω₀ (i : Fin m) ↦ samples i.1 ω₀) := by
    funext ω₀
    exact hFeq (fun k ↦ samples k ω₀)
  rw [heq]
  exact hFm.comp (Measurable.of_eval fun i ↦ hs i.1)

end Measurability

section ErrorExpansion

/-- Error vector `e^{(m)} = u - u^{(m)}` for the online iterates. -/
noncomputable def onlineErr (R : Ω → Y →L[ℝ] V) (α μ : ℕ → ℝ) (u₀ u : V)
    (samples : ℕ → Ω × Y) (m : ℕ) : V :=
  u - onlineSeq R α μ u₀ samples m

theorem onlineErr_def (R : Ω → Y →L[ℝ] V) (α μ : ℕ → ℝ) (u₀ u : V)
    (samples : ℕ → Ω × Y) (m : ℕ) :
    onlineErr R α μ u₀ u samples m = u - onlineSeq R α μ u₀ samples m := by
  rw [onlineErr]

@[simp]
theorem onlineErr_zero (R : Ω → Y →L[ℝ] V) (α μ : ℕ → ℝ) (u₀ u : V)
    (samples : ℕ → Ω × Y) :
    onlineErr R α μ u₀ u samples 0 = u - u₀ := by
  rw [onlineErr_def, onlineSeq_zero]

/-- Noiseless one-step error update `\bar{e}^{(m+1)} = α (e - μ P_ω e) + (1 - α) u`. -/
noncomputable def noiselessStepErr (R : Ω → Y →L[ℝ] V) (α μ : ℝ) (u : V) (ω : Ω) (e : V) : V :=
  α • (e - μ • pointCovOp R ω e) + (1 - α) • u

theorem noiselessStepErr_def (R : Ω → Y →L[ℝ] V) (α μ : ℝ) (u : V) (ω : Ω) (e : V) :
    noiselessStepErr R α μ u ω e = α • (e - μ • pointCovOp R ω e) + (1 - α) • u := by
  rw [noiselessStepErr]

/-- Pointwise decomposition of `e^{(m+1)}` into its noiseless step `\bar{e}^{(m+1)}` and the
noise term `- α_m μ_m R_{ω_m} (y_m - R_{ω_m}^* u)`. -/
theorem onlineErr_succ_eq (R : Ω → Y →L[ℝ] V) (α μ : ℕ → ℝ) (u₀ u : V)
    (samples : ℕ → Ω × Y) (m : ℕ) :
    onlineErr R α μ u₀ u samples (m + 1) =
      noiselessStepErr R (α m) (μ m) u (samples m).1 (onlineErr R α μ u₀ u samples m) -
        (α m * μ m) • R (samples m).1 ((samples m).2 - (R (samples m).1).adjoint u) := by
  rw [onlineErr_def, onlineSeq_succ, onlineStep_def, noiselessStepErr_def, onlineErr_def]
  set v := onlineSeq R α μ u₀ samples m
  set z := samples m
  have hres : z.2 - (R z.1).adjoint v =
      (R z.1).adjoint (u - v) + (z.2 - (R z.1).adjoint u) := by
    rw [map_sub]; abel
  rw [hres, map_add]
  simp only [smul_add, smul_sub, sub_smul, one_smul, smul_smul, pointCovOp_apply]
  abel

omit [CompleteSpace V] in
/-- Pointwise squared-norm identity `‖\bar{e} - c η‖^2 = ‖\bar{e}‖^2 - 2 c ⟪η, \bar{e}⟫ +
c^2 ‖η‖^2`. -/
theorem norm_sub_smul_sq_eq (eBar η : V) (c : ℝ) :
    ‖eBar - c • η‖ ^ 2 = ‖eBar‖ ^ 2 - 2 * c * ⟪η, eBar⟫ + c ^ 2 * ‖η‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm eBar η, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- Pointwise split of `-2 α μ ⟪R_ω ε, \bar{e}^{(m+1)}⟫` separating the deterministic projection
`w = α e + (1 - α) u` from the sample-dependent `P_ω e` term, plus AM–GM upper bound. -/
theorem cross_noise_term_le (R : Ω → Y →L[ℝ] V) (α μ : ℝ) (u e : V) (ω : Ω) (η : V) :
    -2 * (α * μ) * ⟪η, noiselessStepErr R α μ u ω e⟫ ≤
      -2 * (α * μ) * ⟪η, α • e + (1 - α) • u⟫ +
        (α * μ) ^ 2 * (‖η‖ ^ 2 + ‖pointCovOp R ω e‖ ^ 2) := by
  have hsplit : noiselessStepErr R α μ u ω e =
      (α • e + (1 - α) • u) - (α * μ) • pointCovOp R ω e := by
    rw [noiselessStepErr_def, smul_sub, smul_smul]
    abel
  rw [hsplit, inner_sub_right, inner_smul_right]
  have ham : 2 * ⟪η, pointCovOp R ω e⟫ ≤ ‖η‖ ^ 2 + ‖pointCovOp R ω e‖ ^ 2 := by
    have hcs : ⟪η, pointCovOp R ω e⟫ ≤ ‖η‖ * ‖pointCovOp R ω e‖ := real_inner_le_norm _ _
    nlinarith [sq_nonneg (‖η‖ - ‖pointCovOp R ω e‖)]
  have hmul : (α * μ) ^ 2 * (2 * ⟪η, pointCovOp R ω e⟫) ≤
      (α * μ) ^ 2 * (‖η‖ ^ 2 + ‖pointCovOp R ω e‖ ^ 2) :=
    mul_le_mul_of_nonneg_left ham (sq_nonneg _)
  linarith

/-- Pointwise algebraic expansion of `‖\bar{e}^{(m+1)}‖^2` (`CA_LearningPaper...` line 752). -/
theorem noiselessStepErr_norm_sq_eq (R : Ω → Y →L[ℝ] V) (α μ : ℝ) (u : V) (ω : Ω) (e : V) :
    ‖noiselessStepErr R α μ u ω e‖ ^ 2 =
      (1 - α) ^ 2 * ‖u‖ ^ 2 +
        2 * α * (1 - α) * ⟪u, e - μ • pointCovOp R ω e⟫ +
        α ^ 2 * (‖e‖ ^ 2 - 2 * μ * ⟪e, pointCovOp R ω e⟫ + μ ^ 2 * ‖pointCovOp R ω e‖ ^ 2) := by
  rw [noiselessStepErr_def, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_comm (e - μ • pointCovOp R ω e) u]
  have hinner : ‖e - μ • pointCovOp R ω e‖ ^ 2 =
      ‖e‖ ^ 2 - 2 * μ * ⟪e, pointCovOp R ω e⟫ + μ ^ 2 * ‖pointCovOp R ω e‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hinner]
  ring

end ErrorExpansion

end Iterates

end Papers.arxiv_2309_07779

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Reaction-Diffusion Gradient Flows, Fisher Information, and Energy Dissipation (§2.1)

Formalization of §2.1 scalar and multi-species reaction-diffusion gradient flows on the spatial
density manifold, homogeneous Neumann Gauss–Green integration by parts, first $L^2$ variational
derivatives, generalized Fisher information functionals, total mass conservation, and energy
dissipation laws from `arXiv:2306.06287`, under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_06287

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace RealInnerProductSpace Topology

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x from
      funext fun x ↦ Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    simp only [Finset.sum_insert hat]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum' t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_fderivDivergence' {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) :
    Continuous (fderivDivergence F) := by
  rw [fderivDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hF).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-! ### 1. Spatial Density Manifold `ℳ`, Gauss–Green Neumann IBP & Integral Functional Variation -/

section DensityAndIBP

/-- Non-negative $H^1(\Omega)$ spatial density manifold
$\mathcal{M} = \{\rho \in W^{1,2}(\Omega) : \rho \ge 0\}$. -/
def densitySet {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Set (TauCeti.W1p volume Ω 2) :=
  {ρ | 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
    (TauCeti.W1p.value ρ : EuclideanSpace ℝ (Fin d) → ℝ)}

/-- Definitional unfolding of `densitySet`. -/
theorem densitySet_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    densitySet Ω = {ρ | 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      (TauCeti.W1p.value ρ : EuclideanSpace ℝ (Fin d) → ℝ)} := rfl

/-- Membership characterization for `densitySet`. -/
@[simp, grind =] theorem mem_densitySet_iff {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {ρ : TauCeti.W1p volume Ω 2} :
    ρ ∈ densitySet Ω ↔ 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      (TauCeti.W1p.value ρ : EuclideanSpace ℝ (Fin d) → ℝ) := Iff.rfl

/-- The zero Sobolev function lies in `densitySet`. -/
theorem zero_mem_densitySet {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (0 : TauCeti.W1p volume Ω 2) ∈ densitySet Ω := by
  rw [mem_densitySet_iff]
  have h0 : TauCeti.W1p.value ((0 : ℝ) • (0 : TauCeti.W1p volume Ω 2)) =
      TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) := by rw [zero_smul]
  filter_upwards [TauCeti.W1p.value_smul_ae 0 (0 : TauCeti.W1p volume Ω 2)] with x hx
  change 0 ≤ (TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) x
  rw [← h0, hx, Pi.smul_apply, zero_smul]

/-- Scaling by a nonnegative real preserves membership in `densitySet`. -/
theorem smul_mem_densitySet {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {c : ℝ} (hc : 0 ≤ c)
    {ρ : TauCeti.W1p volume Ω 2} (hρ : ρ ∈ densitySet Ω) : c • ρ ∈ densitySet Ω := by
  rw [mem_densitySet_iff] at hρ ⊢
  filter_upwards [TauCeti.W1p.value_smul_ae c ρ, hρ] with x hx hnn
  rw [hx, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hc hnn

/-- Addition preserves membership in `densitySet`. -/
theorem add_mem_densitySet {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ρ₁ ρ₂ : TauCeti.W1p volume Ω 2} (h₁ : ρ₁ ∈ densitySet Ω) (h₂ : ρ₂ ∈ densitySet Ω) :
    ρ₁ + ρ₂ ∈ densitySet Ω := by
  rw [mem_densitySet_iff] at h₁ h₂ ⊢
  filter_upwards [TauCeti.W1p.value_add_ae ρ₁ ρ₂, h₁, h₂] with x hx hnn₁ hnn₂
  rw [hx, Pi.add_apply]; exact add_nonneg hnn₁ hnn₂

/-- The spatial density cone `densitySet Ω` is convex. -/
theorem convex_densitySet {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (densitySet Ω) := fun _ h₁ _ h₂ _ _ ha hb _ ↦
  add_mem_densitySet (smul_mem_densitySet ha h₁) (smul_mem_densitySet hb h₂)

/-- Integral functional $\mathcal{E}(\rho) = \int_\Omega e(\rho(x))\,dx$. -/
def integralFunctional {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (e : ℝ → ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := ∫ x in Ω, e (ρ x)

/-- Definitional unfolding of `integralFunctional`. -/
theorem integralFunctional_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (e : ℝ → ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : integralFunctional Ω e ρ = ∫ x in Ω, e (ρ x) := rfl

/-- Pointwise evaluation of `integralFunctional`. -/
@[simp, grind =] theorem integralFunctional_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (e : ℝ → ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    integralFunctional Ω e ρ = ∫ x in Ω, e (ρ x) := rfl

section
variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
  (E : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
  (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
  (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)

/-- First $L^2$ variational derivative relation. -/
def HasL2Variation : Prop :=
  HasDerivAt (fun s ↦ E (ρ s)) (∫ x in Ω, varE (ρ t) x * deriv (fun s ↦ ρ s x) t) t

/-- Definitional unfolding of `HasL2Variation`. -/
theorem hasL2Variation_def : HasL2Variation Ω E varE ρ t =
    HasDerivAt (fun s ↦ E (ρ s)) (∫ x in Ω, varE (ρ t) x * deriv (fun s ↦ ρ s x) t) t := rfl
end

/-- Equivalence characterization for `HasL2Variation`. -/
@[simp, grind =] theorem hasL2Variation_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (E : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    HasL2Variation Ω E varE ρ t ↔
      HasDerivAt (fun s ↦ E (ρ s)) (∫ x in Ω, varE (ρ t) x * deriv (fun s ↦ ρ s x) t) t :=
  Iff.rfl

private lemma isFiniteMeasure_restrict_of_isBounded {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hΩ.isCompact_closure.measure_lt_top⟩

private lemma hasDerivAt_uncurry_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ → E → ℝ} (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (s : ℝ) (x : E) :
    HasDerivAt (fun u ↦ ρ u x) (fderiv ℝ (Function.uncurry ρ) (s, x) (1, 0)) s := by
  have hdiff := (hρ.differentiable one_ne_zero (s, x)).hasFDerivAt
  have hmk : HasFDerivAt (fun u : ℝ ↦ (u, x)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) s :=
    (hasFDerivAt_id s).prodMk (hasFDerivAt_const x s)
  refine (hdiff.comp s hmk).hasDerivAt.congr_deriv ?_; simp

/-- Chain-rule $L^2$ variation of `integralFunctional` along a $C^1$ space-time curve. -/
theorem integralFunctional_hasL2Variation {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {e : ℝ → ℝ} (he : ContDiff ℝ 1 e)
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (t : ℝ) :
    HasL2Variation Ω (integralFunctional Ω e) (fun u x ↦ deriv e (u x)) ρ t := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_of_isBounded hΩb
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦ e (ρ s x)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦
    deriv e (ρ s x) * fderiv ℝ (Function.uncurry ρ) (s, x) (1, 0)
  have hF_cont : Continuous (Function.uncurry F) := he.continuous.comp hρ.continuous
  have hF'_cont : Continuous (Function.uncurry F') :=
    ((he.continuous_deriv le_rfl).comp hρ.continuous).mul
      ((hρ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    hΩb.isCompact_closure).exists_bound_of_continuousOn hF'_cont.continuousOn
  have hF_int : Integrable (F t) (volume.restrict Ω) := by
    obtain ⟨M, hM⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn
      (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    refine Integrable.mono' (integrable_const M)
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hΩm] with x hx using hM x (subset_closure hx)
  have h_bound : ∀ᵐ x ∂volume.restrict Ω, ∀ s ∈ ball t 1, ‖F' s x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hΩm] with x hx s hs
    rw [mem_ball, Real.dist_eq, abs_sub_lt_iff] at hs
    exact hC (s, x) ⟨⟨by linarith, by linarith⟩, subset_closure hx⟩
  have h_diff : ∀ᵐ x ∂volume.restrict Ω, ∀ s ∈ ball t 1, HasDerivAt (F · x) (F' s x) s :=
    ae_of_all _ fun x s _ ↦
      (he.differentiable one_ne_zero (ρ s x)).hasDerivAt.comp s (hasDerivAt_uncurry_fst hρ s x)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (ball_mem_nhds t zero_lt_one) (Eventually.of_forall fun s ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    hF_int (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    h_bound (integrable_const C) h_diff).2
  rw [hasL2Variation_iff]
  refine hres.congr_deriv (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  simp only [F', (hasDerivAt_uncurry_fst hρ t x).deriv]

/-- Directional first variation of `integralFunctional` along `ρ + ε * η` at `0`. -/
theorem integralFunctional_hasDerivAt_add_smul {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {e : ℝ → ℝ} (he : ContDiff ℝ 1 e)
    {ρ η : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContinuousOn ρ (closure Ω))
    (hη : ContinuousOn η (closure Ω)) :
    HasDerivAt (fun ε ↦ integralFunctional Ω e (fun x ↦ ρ x + ε * η x))
      (∫ x in Ω, deriv e (ρ x) * η x) 0 := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_of_isBounded hΩb
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc (-1 : ℝ) 1 ×ˢ closure Ω
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε x ↦ e (ρ x + ε * η x)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε x ↦ deriv e (ρ x + ε * η x) * η x
  have hlin : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ρ p.2 + p.1 * η p.2) K :=
    (hρ.comp continuousOn_snd fun _ (hp : _ ∈ K) ↦ hp.2).add
      (continuousOn_fst.mul (hη.comp continuousOn_snd fun _ (hp : _ ∈ K) ↦ hp.2))
  have hF'_cont : ContinuousOn (Function.uncurry F') K :=
    ((he.continuous_deriv le_rfl).continuousOn.comp hlin (fun _ _ ↦ mem_univ _)).mul
      (hη.comp continuousOn_snd fun _ (hp : _ ∈ K) ↦ hp.2)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    hΩb.isCompact_closure).exists_bound_of_continuousOn hF'_cont
  have hae_meas : ∀ ε : ℝ, AEStronglyMeasurable (F ε) (volume.restrict Ω) := fun ε ↦
    ((he.continuous.continuousOn.comp (hρ.add (continuousOn_const.mul hη))
      fun _ _ ↦ mem_univ _).aestronglyMeasurable isClosed_closure.measurableSet).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have hF_int : Integrable (F 0) (volume.restrict Ω) := by
    obtain ⟨M, hM⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn
      (he.continuous.continuousOn.comp hρ fun _ _ ↦ mem_univ _)
    refine Integrable.mono' (integrable_const M) (hae_meas 0) ?_
    filter_upwards [ae_restrict_mem hΩm] with x hx using by simpa [F] using hM x (subset_closure hx)
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict Ω) :=
    (((he.continuous_deriv le_rfl).continuousOn.comp hρ fun _ _ ↦ mem_univ _).mul hη
      |>.congr (fun _ _ ↦ by simp [F']) |>.aestronglyMeasurable
      isClosed_closure.measurableSet).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have h_bound : ∀ᵐ x ∂volume.restrict Ω, ∀ ε ∈ ball (0 : ℝ) 1, ‖F' ε x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hΩm] with x hx ε hε
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε
    exact hC (ε, x) ⟨⟨hε.1.le, hε.2.le⟩, subset_closure hx⟩
  have h_diff : ∀ᵐ x ∂volume.restrict Ω, ∀ ε ∈ ball (0 : ℝ) 1, HasDerivAt (F · x) (F' ε x) ε :=
    ae_of_all _ fun x ε _ ↦ (he.differentiable one_ne_zero (ρ x + ε * η x)).hasDerivAt.comp ε
      (by simpa using ((hasDerivAt_id ε).mul_const (η x)).const_add (ρ x))
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (ball_mem_nhds 0 zero_lt_one) (Eventually.of_forall hae_meas) hF_int hF'_meas h_bound
    (integrable_const C) h_diff).2
  simpa [integralFunctional_apply, F, F'] using hres

private lemma hasDerivAt_posSq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ if s ≤ 0 then (0 : ℝ) else s ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le, mul_zero]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ by simp [le_of_lt hs])
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun s : ℝ ↦ |s|) (fun s ↦ ?_) ?_
    · by_cases hs : s ≤ 0
      · simp [hs]
      · have hsp : 0 < s := lt_of_not_ge hs
        simp only [hs, ↓reduceIte, le_rfl, zero_add, sub_zero, smul_eq_mul, norm_mul, norm_inv,
          norm_pow, Real.norm_eq_abs, abs_of_pos hsp]
        rw [sq, ← mul_assoc, inv_mul_cancel₀ hsp.ne', one_mul]
    · simpa only [abs_zero] using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  · rw [max_eq_left ht.le]
    simpa using (hasDerivAt_pow 2 t).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by simp [not_le.mpr hs])

private lemma contDiff_posSq :
    ContDiff ℝ 1 (fun s : ℝ ↦ if s ≤ 0 then (0 : ℝ) else s ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posSq t).differentiableAt, ?_⟩
  rw [show deriv (fun s : ℝ ↦ if s ≤ 0 then 0 else s ^ 2) = fun s ↦ 2 * max s 0 from
    funext fun t ↦ (hasDerivAt_posSq t).deriv]
  exact continuous_const.mul (continuous_id.max continuous_const)

private lemma integrableOn_of_continuous_of_isGaussGreen {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : Continuous h) : IntegrableOn h Ω volume := by
  by_cases hd : d = 0
  · subst hd
    have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono fun x _ ↦ by simp [Subsingleton.elim x 0]).trans_lt
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1).measure_lt_top⟩
    exact Integrable.mono' (integrable_const ‖h 0‖) hh.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp [Subsingleton.elim x 0])
  · have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    have hint_id : IntegrableOn (fderivDivergence (fun y : EuclideanSpace ℝ (Fin d) ↦ y))
        Ω volume := (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 _ contDiff_id |>.1
    have hd_cast_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hfin : IsFiniteMeasure (volume.restrict Ω) := by
      have hc : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (d : ℝ)) Ω volume :=
        hint_id.congr (ae_of_all _ fun x ↦ fderivDivergence_id x)
      rw [IntegrableOn, integrable_const_iff, or_iff_right hd_cast_pos.ne'] at hc; exact hc
    let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
    let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
      {x | (k : ℝ) ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 < (k : ℝ) + 1}
    have hB_meas : ∀ k : ℕ, MeasurableSet (B k) := fun k ↦
      (measurableSet_le measurable_const (continuous_norm.measurable.pow_const 2)).inter
        (measurableSet_lt (continuous_norm.measurable.pow_const 2) measurable_const)
    have hB_disj : ∀ i j : ℕ, i ≠ j → Disjoint (B i) (B j) := fun i j hij ↦
      Set.disjoint_left.mpr fun x hi hj ↦ by
        dsimp only [B, mem_ofPred_eq] at hi hj
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [hi.2, hj.1]
        · have hji' : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [hi.1, hj.2]
    let ψ : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else s ^ 2
    have hψ_nn : ∀ s : ℝ, 0 ≤ ψ s := fun s ↦ by dsimp only [ψ]; split_ifs <;> positivity
    let c : ℕ → ℝ := fun k ↦ if k = 0 ∨ μ (B k) = 0 then 0 else (μ (B k)).toReal⁻¹
    have hc_nn : ∀ k : ℕ, 0 ≤ c k := fun k ↦ by dsimp only [c]; split_ifs <;> positivity
    let g : ℝ → ℝ := fun t ↦ ∑' k : ℕ, c k * ψ (t - ((k : ℝ) - 1))
    have hg_loc : ∀ N : ℕ, ∀ t < (N : ℝ),
        g t = ∑ k ∈ Finset.range (N + 1), c k * ψ (t - ((k : ℝ) - 1)) := fun N t ht ↦
      tsum_eq_sum fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        have hkn : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
        simp [ψ, show t - ((k : ℝ) - 1) ≤ 0 by linarith]
    have ht_ub : ∀ t : ℝ, t < ((Nat.floor (max t 0) + 1 : ℕ) : ℝ) := fun t ↦
      (le_max_left t 0).trans_lt (by push_cast; exact Nat.lt_floor_add_one (max t 0))
    have hg_cd : ContDiff ℝ 1 g := by
      rw [contDiff_iff_contDiffAt]; intro t
      refine ContDiffAt.congr_of_eventuallyEq
        ((ContDiff.sum fun k _ ↦ contDiff_const.mul
          (contDiff_posSq.comp (contDiff_id.sub contDiff_const))).contDiffAt)
        (eventually_of_mem (Iio_mem_nhds (ht_ub t)) (hg_loc (Nat.floor (max t 0) + 1)))
    have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t ↦ by
      rw [hg_loc _ t (ht_ub t)]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc_nn k) (hψ_nn _)
    have hdg_nn : ∀ t : ℝ, 0 ≤ deriv g t := fun t ↦ by
      let S := Finset.range (Nat.floor (max t 0) + 1 + 1)
      rw [Filter.EventuallyEq.deriv_eq
        (eventually_of_mem (Iio_mem_nhds (ht_ub t)) (hg_loc (Nat.floor (max t 0) + 1)))]
      have hterm : ∀ k ∈ S, HasDerivAt (fun s ↦ c k * ψ (s - ((k : ℝ) - 1)))
          (c k * (2 * max (t - ((k : ℝ) - 1)) 0)) t := fun k _ ↦ by
        have hsub : HasDerivAt (fun s : ℝ ↦ s - ((k : ℝ) - 1)) 1 t :=
          (hasDerivAt_id t).sub_const ((k : ℝ) - 1)
        have hψd : HasDerivAt (fun s ↦ ψ (s - ((k : ℝ) - 1)))
            (2 * max (t - ((k : ℝ) - 1)) 0) t := by
          change HasDerivAt (ψ ∘ fun s : ℝ ↦ s - ((k : ℝ) - 1)) _ t
          exact ((hasDerivAt_posSq (t - ((k : ℝ) - 1))).comp t hsub).congr_deriv (mul_one _)
        exact hψd.const_mul (c k)
      rw [(HasDerivAt.fun_sum hterm).deriv]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc_nn k) (by positivity)
    let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ g (‖x‖ ^ 2) • x
    have hF_cd : ContDiff ℝ 1 F := ((hg_cd.comp (contDiff_norm_sq ℝ)).of_le le_rfl).smul contDiff_id
    have hint_F : Integrable (fderivDivergence F) μ :=
      (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 F hF_cd |>.1
    have hdiv_eq : ∀ x, fderivDivergence F x =
        2 * deriv g (‖x‖ ^ 2) * ‖x‖ ^ 2 + g (‖x‖ ^ 2) * (d : ℝ) := fun x ↦ by
      dsimp only [F]
      rw [TauCeti.PDE.fderivDivergence_smul_eq (φ := fun y ↦ g (‖y‖ ^ 2))
        (F := fun y : EuclideanSpace ℝ (Fin d) ↦ y) (hg_cd.comp (contDiff_norm_sq ℝ))
        contDiff_id x, fderivDivergence_id]
      have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ g (‖y‖ ^ 2)) x =
          (2 * deriv g (‖x‖ ^ 2)) • x := by
        have hcomp := (hg_cd.differentiable one_ne_zero (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x
          (hasStrictFDerivAt_norm_sq x).hasFDerivAt
        refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
        rw [show (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
            ((2 * deriv g (‖x‖ ^ 2)) • x) = deriv g (‖x‖ ^ 2) • (2 • innerSL ℝ x) by
          ext v; simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
            smul_apply, innerSL_apply_apply, smul_eq_mul]; ring]
        exact hcomp
      rw [hgrad, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hdiv_nn : ∀ x, 0 ≤ fderivDivergence F x := fun x ↦ by
      rw [hdiv_eq]
      exact add_nonneg (mul_nonneg (mul_nonneg two_pos.le (hdg_nn _)) (sq_nonneg _))
        (mul_nonneg (hg_nn _) hd_cast_pos.le)
    have hdiv_ge : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ B k, c k ≤ fderivDivergence F x := by
      intro k hk x hx
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hgx : g (‖x‖ ^ 2) ≤ fderivDivergence F x := by
        rw [hdiv_eq]
        linarith [le_mul_of_one_le_right (hg_nn (‖x‖ ^ 2)) hd1,
          mul_nonneg (mul_nonneg two_pos.le (hdg_nn (‖x‖ ^ 2))) (sq_nonneg ‖x‖)]
      refine le_trans ?_ hgx
      let N : ℕ := max (k + 1) (Nat.floor (‖x‖ ^ 2) + 1)
      have hltN : ‖x‖ ^ 2 < (N : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast le_max_right (k + 1) _)
      rw [hg_loc N (‖x‖ ^ 2) hltN]
      have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr
        (Nat.lt_succ_of_le (le_trans (Nat.le_succ k) (le_max_left (k + 1) _)))
      have hsingle := Finset.single_le_sum (s := Finset.range (N + 1))
        (f := fun j ↦ c j * ψ (‖x‖ ^ 2 - ((j : ℝ) - 1)))
        (fun j _ ↦ mul_nonneg (hc_nn j) (hψ_nn _)) hk_mem
      have hψ1 : 1 ≤ ψ (‖x‖ ^ 2 - ((k : ℝ) - 1)) := by
        have hge1 : 1 ≤ ‖x‖ ^ 2 - ((k : ℝ) - 1) := by linarith [hx.1]
        dsimp only [ψ]; rw [ite_eq_right_iff.mpr fun hle ↦ by linarith]; nlinarith
      exact (le_mul_of_one_le_right (hc_nn k) hψ1).trans hsingle
    have hfin_nz : ∃ N : ℕ, ∀ k ≥ N, μ (B k) = 0 := by
      by_contra hinf; push Not at hinf
      have hstep : ∀ n : ℕ, ∃ k ≥ n, 1 ≤ k ∧ μ (B k) ≠ 0 := fun n ↦ by
        obtain ⟨k, hk1, hk2⟩ := hinf (max n 1)
        exact ⟨k, le_trans (le_max_left n 1) hk1, le_trans (le_max_right n 1) hk1, hk2⟩
      let seq : ℕ → ℕ := Nat.rec (Classical.choose (hstep 1))
        fun _ prev ↦ Classical.choose (hstep (prev + 1))
      have hseq_prop : ∀ m : ℕ, 1 ≤ seq m ∧ μ (B (seq m)) ≠ 0 := fun m ↦ by
        induction m with
        | zero => exact (Classical.choose_spec (hstep 1)).2
        | succ m _ => exact (Classical.choose_spec (hstep (seq m + 1))).2
      have hseq_strict : StrictMono seq := strictMono_nat_of_lt_succ fun m ↦
        Nat.lt_of_succ_le (Classical.choose_spec (hstep (seq m + 1))).1
      let M : ℕ := Nat.floor (∫ x, fderivDivergence F x ∂μ) + 2
      have hsum_int : (∑ j ∈ Finset.range M, ∫ x in B (seq j), fderivDivergence F x ∂μ) =
          ∫ x in ⋃ j ∈ Finset.range M, B (seq j), fderivDivergence F x ∂μ :=
        (integral_biUnion_finset (Finset.range M) (fun j _ ↦ hB_meas (seq j))
          (fun a _ b _ hab ↦ hB_disj _ _ (hseq_strict.injective.ne hab))
          fun j _ ↦ hint_F.integrableOn).symm
      have hge_one : ∀ j ∈ Finset.range M, 1 ≤ ∫ x in B (seq j), fderivDivergence F x ∂μ := by
        intro j _; obtain ⟨hk1, hμne⟩ := hseq_prop j
        have hμpos : 0 < (μ (B (seq j))).toReal :=
          ENNReal.toReal_pos hμne (measure_lt_top μ _).ne
        calc (1 : ℝ) = c (seq j) * (μ (B (seq j))).toReal := by
              simp [c, Nat.ne_of_gt hk1, hμne, inv_mul_cancel₀ hμpos.ne']
          _ = ∫ x in B (seq j), c (seq j) ∂μ := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
          _ ≤ ∫ x in B (seq j), fderivDivergence F x ∂μ := setIntegral_mono_on
              (integrableOn_const (measure_lt_top μ _).ne) hint_F.integrableOn
              (hB_meas (seq j)) (hdiv_ge (seq j) hk1)
      have hM_le : (M : ℝ) ≤ ∫ x, fderivDivergence F x ∂μ := calc
        (M : ℝ) = ∑ j ∈ Finset.range M, (1 : ℝ) := by simp
        _ ≤ ∑ j ∈ Finset.range M, ∫ x in B (seq j), fderivDivergence F x ∂μ :=
            Finset.sum_le_sum hge_one
        _ = ∫ x in ⋃ j ∈ Finset.range M, B (seq j), fderivDivergence F x ∂μ := hsum_int
        _ ≤ ∫ x, fderivDivergence F x ∂μ := setIntegral_le_integral hint_F (ae_of_all _ hdiv_nn)
      have hlt := Nat.lt_floor_add_one (∫ x, fderivDivergence F x ∂μ)
      push_cast [M] at hM_le; linarith
    obtain ⟨N, hN⟩ := hfin_nz
    have hcompl : μ (closedBall (0 : EuclideanSpace ℝ (Fin d)) √(N : ℝ))ᶜ = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_)
        (measure_iUnion_null fun k ↦ measure_iUnion_null fun hk ↦ hN k hk)
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
      have hsq : (N : ℝ) < ‖x‖ ^ 2 := by
        have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg N]) hx
        rwa [Real.sq_sqrt (Nat.cast_nonneg N)] at h1
      exact mem_iUnion.mpr ⟨Nat.floor (‖x‖ ^ 2), mem_iUnion.mpr ⟨Nat.le_floor hsq.le,
        ⟨Nat.floor_le (sq_nonneg ‖x‖), Nat.lt_floor_add_one _⟩⟩⟩
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
      √(N : ℝ)).exists_bound_of_continuousOn hh.continuousOn
    refine Integrable.mono' (integrable_const C) hh.aestronglyMeasurable ?_
    rw [ae_iff]
    exact measure_mono_null (fun x (hx : ¬ ‖h x‖ ≤ C) ↦
      show x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin d)) √(N : ℝ))ᶜ from
        fun hcb ↦ hx (hC x hcb)) hcompl

/-- Gauss–Green integration by parts with homogeneous Neumann boundary condition:
$\int_\Omega \varphi\,\mathrm{div}\,F = -\int_\Omega \langle \nabla\varphi, F\rangle$. -/
theorem integral_mul_fderivDivergence_eq_neg_integral_inner_gradient {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) (hbc : ∀ x ∈ frontier Ω, ⟪F x, D.outwardNormal x⟫_ℝ = 0) :
    ∫ x in Ω, φ x * fderivDivergence F x = - ∫ x in Ω, ⟪gradient φ x, F x⟫_ℝ := by
  have hgg := (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 (fun y ↦ φ y • F y) (hφ.smul hF)
  have hbd_zero : ∫ x in frontier Ω, ⟪φ x • F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [real_inner_smul_left, hbc x hx, mul_zero]
  have hprod_eq : (fun x ↦ fderivDivergence (fun y ↦ φ y • F y) x) =
      fun x ↦ ⟪gradient φ x, F x⟫_ℝ + φ x * fderivDivergence F x :=
    funext fun x ↦ TauCeti.PDE.fderivDivergence_smul_eq hφ hF x
  have hgrad_cont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  have hint_inner : IntegrableOn (fun x ↦ ⟪gradient φ x, F x⟫_ℝ) Ω volume :=
    integrableOn_of_continuous_of_isGaussGreen hD (hgrad_cont.inner hF.continuous)
  have hint_mul : IntegrableOn (fun x ↦ φ x * fderivDivergence F x) Ω volume :=
    integrableOn_of_continuous_of_isGaussGreen hD
      (hφ.continuous.mul (continuous_fderivDivergence' hF))
  have hsum_zero :
      (∫ x in Ω, ⟪gradient φ x, F x⟫_ℝ) + (∫ x in Ω, φ x * fderivDivergence F x) = 0 := by
    rw [← integral_add hint_inner hint_mul, ← hprod_eq]; exact hgg.2.2.trans hbd_zero
  linarith

/-- Under homogeneous Neumann boundary conditions $F \cdot \nu = 0$ on $\partial\Omega$,
$\int_\Omega \mathrm{div}\,F = 0$. -/
theorem integral_fderivDivergence_eq_zero_of_neumann {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    (hbc : ∀ x ∈ frontier Ω, ⟪F x, D.outwardNormal x⟫_ℝ = 0) :
    ∫ x in Ω, fderivDivergence F x = 0 := by
  rw [(isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 F hF |>.2.2]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hbc x hx

end DensityAndIBP

/-! ### 2. Scalar Gradient Flow, Generalized Fisher Information, and Energy Dissipation Law -/

section ScalarGradientFlow

section
variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (V₁ V₂ : ℝ → ℝ)
  (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
  (gradδE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (δE : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Scalar generalized Fisher information functional
$\mathcal{I}(\rho) = \int_\Omega (\|\nabla\delta E\|^2 V_1(\rho) + (\delta E)^2 V_2(\rho))\,dx$. -/
def scalarFisherInfo : ℝ := ∫ x in Ω, (‖gradδE x‖ ^ 2 * V₁ (ρ x) + (δE x) ^ 2 * V₂ (ρ x))

/-- Definitional unfolding of `scalarFisherInfo`. -/
theorem scalarFisherInfo_def : scalarFisherInfo Ω V₁ V₂ ρ gradδE δE =
    ∫ x in Ω, (‖gradδE x‖ ^ 2 * V₁ (ρ x) + (δE x) ^ 2 * V₂ (ρ x)) := rfl

/-- Pointwise evaluation of `scalarFisherInfo`. -/
@[simp, grind =] theorem scalarFisherInfo_apply : scalarFisherInfo Ω V₁ V₂ ρ gradδE δE =
    ∫ x in Ω, (‖gradδE x‖ ^ 2 * V₁ (ρ x) + (δE x) ^ 2 * V₂ (ρ x)) := rfl
end

/-- Nonnegativity of `scalarFisherInfo` when `V₁, V₂ ≥ 0` on `Ω`. -/
theorem scalarFisherInfo_nonneg {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) {V₁ V₂ : ℝ → ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradδE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δE : EuclideanSpace ℝ (Fin d) → ℝ} (hV₁ : ∀ x ∈ Ω, 0 ≤ V₁ (ρ x))
    (hV₂ : ∀ x ∈ Ω, 0 ≤ V₂ (ρ x)) : 0 ≤ scalarFisherInfo Ω V₁ V₂ ρ gradδE δE :=
  setIntegral_nonneg hΩ fun x hx ↦
    add_nonneg (mul_nonneg (sq_nonneg _) (hV₁ x hx)) (mul_nonneg (sq_nonneg _) (hV₂ x hx))

section
variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
  (V₁ V₂ : ℝ → ℝ) (ρ_t δE ρ : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Scalar reaction-diffusion gradient flow equation
$\partial_t\rho = \nabla\cdot(V_1(\rho)\nabla\delta E) - V_2(\rho)\delta E$ with Neumann BC. -/
def IsScalarGradientFlow : Prop :=
  (∀ x ∈ Ω, ρ_t x = fderivDivergence (fun y ↦ V₁ (ρ y) • gradient δE y) x - V₂ (ρ x) * δE x) ∧
    (∀ x ∈ frontier Ω, ⟪V₁ (ρ x) • gradient δE x, D.outwardNormal x⟫_ℝ = 0)

/-- Definitional unfolding of `IsScalarGradientFlow`. -/
theorem isScalarGradientFlow_def : IsScalarGradientFlow Ω D V₁ V₂ ρ_t δE ρ =
    ((∀ x ∈ Ω, ρ_t x = fderivDivergence (fun y ↦ V₁ (ρ y) • gradient δE y) x -
      V₂ (ρ x) * δE x) ∧
      (∀ x ∈ frontier Ω, ⟪V₁ (ρ x) • gradient δE x, D.outwardNormal x⟫_ℝ = 0)) := rfl
end

/-- Characterization of `IsScalarGradientFlow`. -/
@[simp, grind =] theorem isScalarGradientFlow_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} {V₁ V₂ : ℝ → ℝ} {ρ_t δE ρ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsScalarGradientFlow Ω D V₁ V₂ ρ_t δE ρ ↔
      (∀ x ∈ Ω, ρ_t x = fderivDivergence (fun y ↦ V₁ (ρ y) • gradient δE y) x -
        V₂ (ρ x) * δE x) ∧
        (∀ x ∈ frontier Ω, ⟪V₁ (ρ x) • gradient δE x, D.outwardNormal x⟫_ℝ = 0) := Iff.rfl

/-- Exact scalar energy dissipation identity $\frac{d}{dt} E(t) = -\mathcal{I}(\rho)$. -/
theorem scalar_energy_dissipation_eq_neg_fisher {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D)
    {V₁ V₂ : ℝ → ℝ} {ρ_t δE ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hflow : IsScalarGradientFlow Ω D V₁ V₂ ρ_t δE ρ) (hδE : ContDiff ℝ 2 δE)
    (hV₁ : ContDiff ℝ 1 (fun x ↦ V₁ (ρ x))) {E_curve : ℝ → ℝ} {t : ℝ}
    (hcurve : HasDerivAt E_curve (∫ x in Ω, δE x * ρ_t x) t)
    (hFisher_int : IntegrableOn
      (fun x ↦ ‖gradient δE x‖ ^ 2 * V₁ (ρ x) + (δE x) ^ 2 * V₂ (ρ x)) Ω volume) :
    HasDerivAt E_curve (-scalarFisherInfo Ω V₁ V₂ ρ (gradient δE) δE) t := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ V₁ (ρ y) • gradient δE y
  have hgrad_cd : ContDiff ℝ 1 (gradient δE) := TauCeti.PDE.contDiff_gradient (k := 1) hδE
  have hF_cd : ContDiff ℝ 1 F := hV₁.smul hgrad_cd
  have hδE1 : ContDiff ℝ 1 δE := hδE.of_le one_le_two
  have hibp := integral_mul_fderivDivergence_eq_neg_integral_inner_gradient hD hδE1 hF_cd hflow.2
  have hint_inner : IntegrableOn (fun x ↦ ‖gradient δE x‖ ^ 2 * V₁ (ρ x)) Ω volume :=
    integrableOn_of_continuous_of_isGaussGreen hD
      ((hgrad_cd.continuous.norm.pow 2).mul hV₁.continuous)
  have hint_reac : IntegrableOn (fun x ↦ (δE x) ^ 2 * V₂ (ρ x)) Ω volume :=
    (hFisher_int.sub hint_inner).congr (ae_of_all _ fun x ↦ by simp)
  have hint_diff_mul : IntegrableOn (fun x ↦ δE x * fderivDivergence F x) Ω volume :=
    integrableOn_of_continuous_of_isGaussGreen hD
      (hδE1.continuous.mul (continuous_fderivDivergence' hF_cd))
  have hinner_eq : (∫ x in Ω, ⟪gradient δE x, F x⟫_ℝ) =
      ∫ x in Ω, ‖gradient δE x‖ ^ 2 * V₁ (ρ x) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [F, real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_comm _ _)
  have hcongr : (∫ x in Ω, δE x * ρ_t x) =
      (∫ x in Ω, δE x * fderivDivergence F x) - (∫ x in Ω, (δE x) ^ 2 * V₂ (ρ x)) := by
    rw [← integral_sub hint_diff_mul hint_reac]
    exact setIntegral_congr_fun hΩ fun x hx ↦ by rw [hflow.1 x hx]; ring
  rw [hcongr, hibp, hinner_eq] at hcurve
  rw [scalarFisherInfo_apply, integral_add hint_inner hint_reac]
  convert hcurve using 2; ring

/-- Non-positivity of energy dissipation along the scalar gradient flow when `V₁, V₂ ≥ 0`. -/
theorem scalar_energy_dissipation_le_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D)
    {V₁ V₂ : ℝ → ℝ} {ρ_t δE ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hflow : IsScalarGradientFlow Ω D V₁ V₂ ρ_t δE ρ) (hδE : ContDiff ℝ 2 δE)
    (hV₁ : ContDiff ℝ 1 (fun x ↦ V₁ (ρ x))) {E_curve : ℝ → ℝ} {t : ℝ}
    (hcurve : HasDerivAt E_curve (∫ x in Ω, δE x * ρ_t x) t)
    (hFisher_int : IntegrableOn
      (fun x ↦ ‖gradient δE x‖ ^ 2 * V₁ (ρ x) + (δE x) ^ 2 * V₂ (ρ x)) Ω volume)
    (hV₁_nn : ∀ x ∈ Ω, 0 ≤ V₁ (ρ x)) (hV₂_nn : ∀ x ∈ Ω, 0 ≤ V₂ (ρ x)) :
    deriv E_curve t ≤ 0 := by
  have hd := scalar_energy_dissipation_eq_neg_fisher hΩ hD hflow hδE hV₁ hcurve hFisher_int
  rw [hd.deriv, neg_nonpos]; exact scalarFisherInfo_nonneg hΩ hV₁_nn hV₂_nn

end ScalarGradientFlow

/-! ### 3. System Gradient Flow, Mass Conservation, System Fisher Info, and Energy Law -/

section SystemGradientFlow

/-- Column-sum-zero condition $\sum_{i=1}^M \gamma_{i,p} = 0$ for total mass conservation. -/
def IsMassConservingMatrix {M R : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) : Prop :=
  ∀ p : Fin R, ∑ i : Fin M, Γ i p = 0

/-- Definitional unfolding of `IsMassConservingMatrix`. -/
theorem isMassConservingMatrix_def {M R : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) :
    IsMassConservingMatrix Γ = (∀ p : Fin R, ∑ i : Fin M, Γ i p = 0) := rfl

/-- Characterization of `IsMassConservingMatrix`. -/
@[simp, grind =] theorem isMassConservingMatrix_iff {M R : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) :
    IsMassConservingMatrix Γ ↔ ∀ p : Fin R, ∑ i : Fin M, Γ i p = 0 := Iff.rfl

section
variable {d M R : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
  (V₁ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ) (Γ : Matrix (Fin M) (Fin R) ℝ)
  (ρ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
  (gradδE : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (δE : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)

/-- System generalized Fisher information functional $\bm{\mathcal{I}}(\bm\rho)$. -/
def systemFisherInfo : ℝ :=
  ∫ x in Ω, ((∑ i : Fin M, ‖gradδE i x‖ ^ 2 * V₁ i (ρ i x)) +
    ∑ p : Fin R, (∑ j : Fin M, Γ j p * δE j x) ^ 2 * V₂ p (fun i ↦ ρ i x))

/-- Definitional unfolding of `systemFisherInfo`. -/
theorem systemFisherInfo_def : systemFisherInfo Ω V₁ V₂ Γ ρ gradδE δE =
    ∫ x in Ω, ((∑ i : Fin M, ‖gradδE i x‖ ^ 2 * V₁ i (ρ i x)) +
      ∑ p : Fin R, (∑ j : Fin M, Γ j p * δE j x) ^ 2 * V₂ p (fun i ↦ ρ i x)) := rfl

/-- Pointwise evaluation of `systemFisherInfo`. -/
@[simp, grind =] theorem systemFisherInfo_apply : systemFisherInfo Ω V₁ V₂ Γ ρ gradδE δE =
    ∫ x in Ω, ((∑ i : Fin M, ‖gradδE i x‖ ^ 2 * V₁ i (ρ i x)) +
      ∑ p : Fin R, (∑ j : Fin M, Γ j p * δE j x) ^ 2 * V₂ p (fun i ↦ ρ i x)) := rfl
end

/-- Nonnegativity of `systemFisherInfo` when `V₁, V₂ ≥ 0` on `Ω`. -/
theorem systemFisherInfo_nonneg {d M R : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) {V₁ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    {Γ : Matrix (Fin M) (Fin R) ℝ} {ρ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradδE : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δE : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₁ : ∀ i : Fin M, ∀ x ∈ Ω, 0 ≤ V₁ i (ρ i x))
    (hV₂ : ∀ p : Fin R, ∀ x ∈ Ω, 0 ≤ V₂ p (fun i ↦ ρ i x)) :
    0 ≤ systemFisherInfo Ω V₁ V₂ Γ ρ gradδE δE :=
  setIntegral_nonneg hΩ fun x hx ↦ add_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hV₁ i x hx))
    (Finset.sum_nonneg fun p _ ↦ mul_nonneg (sq_nonneg _) (hV₂ p x hx))

section
variable {d M R : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
  (Γ : Matrix (Fin M) (Fin R) ℝ) (V₁ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
  (ρ_t δE ρ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)

/-- System reaction-diffusion gradient flow equation with $M$ species, $R$ reactions, and
homogeneous Neumann boundary conditions. -/
def IsSystemGradientFlow : Prop :=
  (∀ i : Fin M, ∀ x ∈ Ω,
    ρ_t i x = fderivDivergence (fun y ↦ V₁ i (ρ i y) • gradient (δE i) y) x -
      ∑ p : Fin R, V₂ p (fun k ↦ ρ k x) * Γ i p * (∑ j : Fin M, Γ j p * δE j x)) ∧
    (∀ i : Fin M, ∀ x ∈ frontier Ω,
      ⟪V₁ i (ρ i x) • gradient (δE i) x, D.outwardNormal x⟫_ℝ = 0)

/-- Definitional unfolding of `IsSystemGradientFlow`. -/
theorem isSystemGradientFlow_def : IsSystemGradientFlow Ω D Γ V₁ V₂ ρ_t δE ρ =
    ((∀ i : Fin M, ∀ x ∈ Ω,
      ρ_t i x = fderivDivergence (fun y ↦ V₁ i (ρ i y) • gradient (δE i) y) x -
        ∑ p : Fin R, V₂ p (fun k ↦ ρ k x) * Γ i p * (∑ j : Fin M, Γ j p * δE j x)) ∧
      (∀ i : Fin M, ∀ x ∈ frontier Ω,
        ⟪V₁ i (ρ i x) • gradient (δE i) x, D.outwardNormal x⟫_ℝ = 0)) := rfl
end

/-- Characterization of `IsSystemGradientFlow`. -/
@[simp, grind =] theorem isSystemGradientFlow_iff {d M R : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {Γ : Matrix (Fin M) (Fin R) ℝ} {V₁ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    {ρ_t δE ρ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSystemGradientFlow Ω D Γ V₁ V₂ ρ_t δE ρ ↔
      (∀ i : Fin M, ∀ x ∈ Ω,
        ρ_t i x = fderivDivergence (fun y ↦ V₁ i (ρ i y) • gradient (δE i) y) x -
          ∑ p : Fin R, V₂ p (fun k ↦ ρ k x) * Γ i p * (∑ j : Fin M, Γ j p * δE j x)) ∧
        (∀ i : Fin M, ∀ x ∈ frontier Ω,
          ⟪V₁ i (ρ i x) • gradient (δE i) x, D.outwardNormal x⟫_ℝ = 0) := Iff.rfl

/-- Total mass conservation rate $\sum_{i=1}^M \int_\Omega \partial_t\rho_i\,dx = 0$ under
`IsMassConservingMatrix Γ` and homogeneous Neumann boundary conditions. -/
theorem system_total_mass_deriv_eq_zero {d M R : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D)
    {Γ : Matrix (Fin M) (Fin R) ℝ} (hΓ : IsMassConservingMatrix Γ)
    {V₁ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    {ρ_t δE ρ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    (hflow : IsSystemGradientFlow Ω D Γ V₁ V₂ ρ_t δE ρ)
    (hflux : ∀ i : Fin M, ContDiff ℝ 1 (fun y ↦ V₁ i (ρ i y) • gradient (δE i) y))
    (hρt_int : ∀ i : Fin M, IntegrableOn (ρ_t i) Ω volume) :
    ∑ i : Fin M, ∫ x in Ω, ρ_t i x = 0 := by
  rw [← integral_finset_sum' Finset.univ fun i _ ↦ hρt_int i]
  have hcongr : (∫ x in Ω, ∑ i : Fin M, ρ_t i x) =
      ∫ x in Ω, ∑ i : Fin M, fderivDivergence (fun y ↦ V₁ i (ρ i y) • gradient (δE i) y) x := by
    refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    simp_rw [hflow.1 _ x hx, Finset.sum_sub_distrib]
    have hreac_zero : ∑ i : Fin M, ∑ p : Fin R,
          V₂ p (fun k ↦ ρ k x) * Γ i p * (∑ j : Fin M, Γ j p * δE j x) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hfac : (∑ i : Fin M, V₂ p (fun k ↦ ρ k x) * Γ i p * (∑ j : Fin M, Γ j p * δE j x)) =
          (∑ i : Fin M, Γ i p) * (V₂ p (fun k ↦ ρ k x) * ∑ j : Fin M, Γ j p * δE j x) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfac, hΓ p, zero_mul]
    rw [hreac_zero, sub_zero]
  have hdiv_int : ∀ i : Fin M,
      IntegrableOn (fderivDivergence (fun y ↦ V₁ i (ρ i y) • gradient (δE i) y)) Ω volume :=
    fun i ↦ (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 _ (hflux i) |>.1
  rw [hcongr, integral_finset_sum' Finset.univ fun i _ ↦ hdiv_int i]
  exact Finset.sum_eq_zero fun i _ ↦
    integral_fderivDivergence_eq_zero_of_neumann hD (hflux i) (hflow.2 i)

/-- Exact system energy dissipation identity
$\frac{d}{dt}\sum_i E_i(t) = -\bm{\mathcal{I}}(\bm\rho)$. -/
theorem system_energy_dissipation_eq_neg_fisher {d M R : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) {Γ : Matrix (Fin M) (Fin R) ℝ}
    {V₁ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    {ρ_t δE ρ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    (hflow : IsSystemGradientFlow Ω D Γ V₁ V₂ ρ_t δE ρ)
    (hδE : ∀ i : Fin M, ContDiff ℝ 2 (δE i))
    (hV₁ : ∀ i : Fin M, ContDiff ℝ 1 (fun x ↦ V₁ i (ρ i x)))
    (hρt_int : ∀ i : Fin M, IntegrableOn (fun x ↦ δE i x * ρ_t i x) Ω volume)
    {E_curve : ℝ → ℝ} {t : ℝ}
    (hcurve : HasDerivAt E_curve (∑ i : Fin M, ∫ x in Ω, δE i x * ρ_t i x) t) :
    HasDerivAt E_curve (-systemFisherInfo Ω V₁ V₂ Γ ρ (fun i ↦ gradient (δE i)) δE) t := by
  let F : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun i y ↦ V₁ i (ρ i y) • gradient (δE i) y
  have hgrad_cd : ∀ i : Fin M, ContDiff ℝ 1 (gradient (δE i)) := fun i ↦
    TauCeti.PDE.contDiff_gradient (k := 1) (hδE i)
  have hF_cd : ∀ i : Fin M, ContDiff ℝ 1 (F i) := fun i ↦ (hV₁ i).smul (hgrad_cd i)
  have hint_diff : ∀ i : Fin M, IntegrableOn (fun x ↦ δE i x * fderivDivergence (F i) x) Ω volume :=
    fun i ↦ integrableOn_of_continuous_of_isGaussGreen hD
      (((hδE i).of_le one_le_two).continuous.mul (continuous_fderivDivergence' (hF_cd i)))
  have hint_grad : ∀ i : Fin M, IntegrableOn (fun x ↦ ‖gradient (δE i) x‖ ^ 2 * V₁ i (ρ i x))
      Ω volume := fun i ↦
    integrableOn_of_continuous_of_isGaussGreen hD
      (((hgrad_cd i).continuous.norm.pow 2).mul (hV₁ i).continuous)
  have hint_sum_diff := integrable_finset_sum' Finset.univ fun i _ ↦ hint_diff i
  have hint_sum_lhs := integrable_finset_sum' Finset.univ fun i _ ↦ hρt_int i
  have hreac_id : ∀ x ∈ Ω, (∑ i : Fin M, δE i x * ρ_t i x) =
      (∑ i : Fin M, δE i x * fderivDivergence (F i) x) -
        ∑ p : Fin R, (∑ j : Fin M, Γ j p * δE j x) ^ 2 * V₂ p (fun k ↦ ρ k x) := by
    intro x hx; simp_rw [hflow.1 _ x hx, mul_sub, Finset.sum_sub_distrib]
    congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    calc (∑ i : Fin M, ∑ j : Fin M,
          δE i x * (V₂ p (fun k ↦ ρ k x) * Γ i p * (Γ j p * δE j x)))
        = ∑ i : Fin M, (Γ i p * δE i x) *
            (V₂ p (fun k ↦ ρ k x) * ∑ j : Fin M, Γ j p * δE j x) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i : Fin M, Γ i p * δE i x) *
            (V₂ p (fun k ↦ ρ k x) * ∑ j : Fin M, Γ j p * δE j x) := (Finset.sum_mul ..).symm
      _ = (∑ j : Fin M, Γ j p * δE j x) ^ 2 * V₂ p (fun k ↦ ρ k x) := by ring
  have hint_reac : IntegrableOn (fun x ↦ ∑ p : Fin R, (∑ j : Fin M, Γ j p * δE j x) ^ 2 *
      V₂ p (fun k ↦ ρ k x)) Ω volume :=
    IntegrableOn.congr_fun (hint_sum_diff.sub hint_sum_lhs)
      (fun x hx ↦ by simp only [Pi.sub_apply]; linarith [hreac_id x hx]) hΩ
  have hibp_sum : (∫ x in Ω, ∑ i : Fin M, δE i x * fderivDivergence (F i) x) =
      - ∫ x in Ω, ∑ i : Fin M, ‖gradient (δE i) x‖ ^ 2 * V₁ i (ρ i x) := by
    rw [integral_finset_sum' Finset.univ fun i _ ↦ hint_diff i,
      integral_finset_sum' Finset.univ fun i _ ↦ hint_grad i, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_mul_fderivDivergence_eq_neg_integral_inner_gradient hD
      ((hδE i).of_le one_le_two) (hF_cd i) (hflow.2 i)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [F, real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_comm _ _)
  rw [← integral_finset_sum' Finset.univ fun i _ ↦ hρt_int i, setIntegral_congr_fun hΩ hreac_id,
    integral_sub hint_sum_diff hint_reac, hibp_sum] at hcurve
  rw [systemFisherInfo_apply,
    integral_add (integrable_finset_sum' Finset.univ fun i _ ↦ hint_grad i) hint_reac]
  convert hcurve using 2; ring

/-- Non-positivity of system energy dissipation when all mobilities `V₁`, `V₂` are nonnegative. -/
theorem system_energy_dissipation_le_zero {d M R : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) {Γ : Matrix (Fin M) (Fin R) ℝ}
    {V₁ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    {ρ_t δE ρ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    (hflow : IsSystemGradientFlow Ω D Γ V₁ V₂ ρ_t δE ρ) (hδE : ∀ i : Fin M, ContDiff ℝ 2 (δE i))
    (hV₁ : ∀ i : Fin M, ContDiff ℝ 1 (fun x ↦ V₁ i (ρ i x)))
    (hρt_int : ∀ i : Fin M, IntegrableOn (fun x ↦ δE i x * ρ_t i x) Ω volume)
    (hV₁_nn : ∀ i : Fin M, ∀ x ∈ Ω, 0 ≤ V₁ i (ρ i x))
    (hV₂_nn : ∀ p : Fin R, ∀ x ∈ Ω, 0 ≤ V₂ p (fun k ↦ ρ k x)) {E_curve : ℝ → ℝ} {t : ℝ}
    (hcurve : HasDerivAt E_curve (∑ i : Fin M, ∫ x in Ω, δE i x * ρ_t i x) t) :
    deriv E_curve t ≤ 0 := by
  have hd := system_energy_dissipation_eq_neg_fisher hΩ hD hflow hδE hV₁ hρt_int hcurve
  rw [hd.deriv, neg_nonpos]; exact systemFisherInfo_nonneg hΩ hV₁_nn hV₂_nn

end SystemGradientFlow

end Papers.arxiv_2306_06287

end

end

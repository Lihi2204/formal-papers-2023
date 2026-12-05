module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, "Convex Environmental
   Contours for Non-Stationary Processes", arXiv:2305.09239, https://arxiv.org/abs/2305.09239.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.Diffusion.BakryEmery
public import Papers.arxiv_2305_09239.OrnsteinUhlenbeckContours
public import Papers.arxiv_2305_09239.OrnsteinUhlenbeckExample
public import Papers.arxiv_2305_09239.OrnsteinUhlenbeckHittingTime
public import Papers.arxiv_2305_09239.ProcessContours
public import TauCeti.Probability.BrownianMotion.Filtered

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Process.HittingTime

/-!
# Multidimensional Ornstein–Uhlenbeck Contours (`main.tex:884`)

Formalization of the $d$-dimensional Ornstein–Uhlenbeck return-period contour extension from
Section 6 (`\label{sec:thex}`, `main.tex:884, 890`) of Åsmund Hausken Sande, *Convex Environmental
Contours for Non-Stationary Processes* (`arXiv:2305.09239`):

- Every unit-vector projection `directionalBrownianProj u W` (`u ∈ S^{ι}`) of a continuous
  filtered independent pre-Brownian motion `IsFilteredIndepPreBrownian ℱ W P` is a continuous
  one-dimensional filtered pre-Brownian motion `IsFilteredPreBrownianReal`
  (`isFilteredPreBrownianReal_directionalBrownianProj`, `continuous_directionalBrownianProj`).
- For the $d$-dimensional standardized Ornstein–Uhlenbeck process
  `V t ω := (WithLp.equiv 2 (Fin d → ℝ)).symm` applied to
  `fun i ↦ ornsteinUhlenbeckPathwise θ 0 √(2*θ) 0 (W i) t ω`, every directional projection
  `⟪u, V t ω⟫_ℝ` equals the 1D OU process driven by `directionalBrownianProj u W`
  (`inner_ornsteinUhlenbeckPathwise_vec`).
- Applying the unconditional 1D Ricciardi–Sato identity
  (`lintegral_hittingAfter_Ici_ornsteinUhlenbeckPathwise`) proves that for all `d : ℕ` and
  `u ∈ S^{d-1}`, $\mathbb{E}[\tau_{\Pi^+(u, b)}] = \mathrm{ouMeanHittingTime}\;\theta\;b$, so
  `C_T(u) = R` is constant on `S^{d-1}` (equal to the 1D radius), `Metric.closedBall 0 R` is a
  proper and valid return-period contour, and its boundary $\partial\mathcal{B}$ equals
  `Metric.sphere 0 R` (and `{±R}` when $d = 1$), both for general filtered independent
  pre-Brownian motions and on the canonical product Wiener space
  `(piGluedWienerProcess (Fin d), piGluedWienerMeasure (Fin d))`.

## Main declarations

* `isFilteredPreBrownianReal_directionalBrownianProj`, `continuous_directionalBrownianProj`:
  unit-direction projection of a filtered independent pre-Brownian motion.
* `inner_ornsteinUhlenbeckPathwise_vec`: directional projection identity for multidimensional
  pathwise Ornstein–Uhlenbeck processes.
* `lintegral_firstHittingTime_upperHalfSpace_ornsteinUhlenbeckPathwise_vec`,
  `returnPeriodThreshold_ornsteinUhlenbeckPathwise_vec`,
  `returnPeriodThreshold_ornsteinUhlenbeckPathwise_vec_const`:
  exact expected half-space hitting time and sphere-constant $C_T$ equal to the 1D radius.
* `frontier_closedBall_zero`, `frontier_closedBall_zero_fin_one`,
  `isProperReturnPeriodContour_ou_vec`, `isValidReturnPeriodContour_ou_vec`,
  `exists_isProperReturnPeriodContour_ou_vec`, `exists_isValidReturnPeriodContour_ou_vec`:
  proper/valid spherical return-period contours for general dimension `d`.
* `lintegral_firstHittingTime_upperHalfSpace_ou_piGluedWiener`,
  `returnPeriodThreshold_ou_piGluedWiener`, `isProperReturnPeriodContour_ou_piGluedWiener`,
  `isValidReturnPeriodContour_ou_piGluedWiener`,
  `exists_isProperReturnPeriodContour_ou_piGluedWiener`,
  `exists_isValidReturnPeriodContour_ou_piGluedWiener`:
  unconditional realizations on canonical product Wiener space.

## Source correspondence

* Section 6 (`main.tex:884`): `isFilteredPreBrownianReal_directionalBrownianProj`,
  `inner_ornsteinUhlenbeckPathwise_vec`,
  `lintegral_firstHittingTime_upperHalfSpace_ornsteinUhlenbeckPathwise_vec`,
  `returnPeriodThreshold_ornsteinUhlenbeckPathwise_vec`,
  `returnPeriodThreshold_ornsteinUhlenbeckPathwise_vec_const`,
  `frontier_closedBall_zero`, `isProperReturnPeriodContour_ou_vec`,
  `isValidReturnPeriodContour_ou_vec`, `exists_isProperReturnPeriodContour_ou_vec`,
  `exists_isValidReturnPeriodContour_ou_vec`, and canonical `piGluedWiener` specializations.
* Section 6 (`main.tex:890`): `frontier_closedBall_zero_fin_one`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2305_09239

/-! ### 1. Filtered directional projections of multidimensional pre-Brownian motions -/

section FilteredProjection

private lemma hasLaw_finset_sum_gaussianReal {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ι → Ω → ℝ}
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P)
    {m : ι → ℝ} {v : ι → ℝ≥0} (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal (m i) (v i)) P)
    (S : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ S, Z i ω) (gaussianReal (∑ i ∈ S, m i) (∑ i ∈ S, v i)) P := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, gaussianReal_zero_var]
    refine ⟨measurable_const.aemeasurable, ?_⟩
    exact (Measure.map_const P 0).trans (by simp)
  | insert a s has ih =>
    have hind_pair : IndepFun (Z a) (fun ω ↦ ∑ i ∈ s, Z i ω) P := by
      have hind_fs :=
        hZ_indep.indepFun_finset {a} s (Finset.disjoint_singleton_left.mpr has) hZ_meas
      have hm_l :
          Measurable (fun f : ({a} : Finset ι) → ℝ ↦ f ⟨a, Finset.mem_singleton_self a⟩) :=
        measurable_pi_apply _
      have hm_r : Measurable (fun f : s → ℝ ↦ ∑ i : s, f i) :=
        Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
      have hcomp := hind_fs.comp hm_l hm_r
      refine hcomp.congr (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun ω ↦ ?_)
      change (∑ i : s, Z i.1 ω) = ∑ i ∈ s, Z i ω
      exact Finset.sum_coe_sort s fun i ↦ Z i ω
    have hsum_add := gaussianReal_add_gaussianReal_of_indepFun hind_pair (hZ_law a) ih
    have hsum_eq : (fun ω ↦ ∑ i ∈ insert a s, Z i ω) = Z a + (fun ω ↦ ∑ i ∈ s, Z i ω) := by
      ext ω
      simp [Finset.sum_insert has]
    rw [hsum_eq, Finset.sum_insert has, Finset.sum_insert has]
    exact ⟨((hZ_meas a).add (Finset.measurable_sum s fun i _ ↦ hZ_meas i)).aemeasurable, hsum_add⟩

/-- For every unit direction `u ∈ S^{ι}`, the scalar projection `directionalBrownianProj u W` of
a filtered independent pre-Brownian motion `IsFilteredIndepPreBrownian ℱ W P` is a 1D filtered
pre-Brownian motion `IsFilteredPreBrownianReal ℱ (directionalBrownianProj u W) P`
(`main.tex:884`). -/
theorem isFilteredPreBrownianReal_directionalBrownianProj
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {u : EuclideanSpace ℝ ι} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    IsFilteredPreBrownianReal ℱ (directionalBrownianProj u W) P := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
  have hX_adap : Adapted ℱ (directionalBrownianProj u W) := fun t ↦ by
    simp_rw [directionalBrownianProj_def]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ (hW.2.2.1 i t).const_mul (u i)
  have hX_zero : ∀ᵐ ω ∂P, directionalBrownianProj u W 0 ω = 0 := by
    have hae : ∀ᵐ ω ∂P, ∀ i : ι, W i 0 ω = 0 :=
      ae_all_iff.mpr fun i ↦ (hW.2.1 i).eval_zero_ae_eq_zero
    filter_upwards [hae] with ω hω
    simp [directionalBrownianProj_apply, hω]
  refine hX_adap.isFilteredPreBrownianReal hX_zero (fun s t hst ↦ ?_) (fun s t hst ↦ ?_)
  · let Z : ι → Ω → ℝ := fun i ω ↦ u i * (W i t ω - W i s ω)
    have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
      measurable_const.mul
        (((hW.2.2.1 i t).mono (ℱ.le t) le_rfl).sub ((hW.2.2.1 i s).mono (ℱ.le s) le_rfl))
    have hZ_indep : iIndepFun Z P :=
      (hW.2.2.2 hst).1.comp (fun i x ↦ u i * x) fun _ ↦ measurable_const.mul measurable_id
    let v : ι → ℝ≥0 := fun i ↦ NNReal.mk ((u i) ^ 2) (sq_nonneg (u i)) * (t - s)
    have hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 (v i)) P := fun i ↦ by
      have hsub : HasLaw (W i t - W i s) (gaussianReal 0 (t - s)) P :=
        (hW.2.1 i).hasLaw_sub_of_le hst
      simpa [Z, mul_zero, v] using gaussianReal_const_mul hsub (u i)
    have hsum := hasLaw_finset_sum_gaussianReal hZ_meas hZ_indep hZ_law Finset.univ
    have heq_fn : (fun ω ↦ ∑ i ∈ Finset.univ, Z i ω) =
        directionalBrownianProj u W t - directionalBrownianProj u W s := by
      ext ω
      simp only [Z, Pi.sub_apply, directionalBrownianProj_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hvar : (∑ i ∈ Finset.univ, v i) = t - s := by
      simp_rw [v, ← Finset.sum_mul]
      have hsum1 : (∑ i ∈ Finset.univ, NNReal.mk ((u i) ^ 2) (sq_nonneg (u i))) = 1 := by
        apply NNReal.eq
        push_cast
        have hsq : ∑ i : ι, (u i) ^ 2 = ‖u‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
        rw [hsq, hu_norm, one_pow]
      rw [hsum1, one_mul]
    simpa [heq_fn, hvar] using hsum
  · refine indep_of_indep_of_le_left (hW.2.2.2 hst).2 ?_
    have heq : directionalBrownianProj u W t - directionalBrownianProj u W s =
        (fun v : ι → ℝ ↦ ∑ i : ι, u i * v i) ∘ (fun ω i ↦ W i t ω - W i s ω) := by
      ext ω
      simp only [Function.comp_apply, Pi.sub_apply, directionalBrownianProj_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [heq, ← MeasurableSpace.comap_comp]
    have hm : Measurable (fun v : ι → ℝ ↦ ∑ i : ι, u i * v i) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
    exact MeasurableSpace.comap_mono hm.comap_le

/-- Pathwise continuity of `directionalBrownianProj u W` when all coordinates of `W` have
continuous sample paths. -/
theorem continuous_directionalBrownianProj {ι Ω : Type*} [Fintype ι] {W : ι → ℝ≥0 → Ω → ℝ}
    (hWc : ∀ i ω, Continuous (fun t ↦ W i t ω)) (u : EuclideanSpace ℝ ι) (ω : Ω) :
    Continuous (fun t ↦ directionalBrownianProj u W t ω) := by
  simp_rw [directionalBrownianProj_apply]
  exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (hWc i ω)

/-- Directional projection identity for multidimensional Doob pathwise Ornstein–Uhlenbeck
processes started at `0` (`main.tex:884`):
$\langle u, V_t(\omega) \rangle = X_t^{\mathrm{OU}}(\langle u, W \rangle)(\omega)$. -/
theorem inner_ornsteinUhlenbeckPathwise_vec {ι Ω : Type*} [Fintype ι]
    (θ σ : ℝ) {W : ι → ℝ≥0 → Ω → ℝ} (hWc : ∀ i ω, Continuous (fun t ↦ W i t ω))
    (u : EuclideanSpace ℝ ι) (t : ℝ≥0) (ω : Ω) :
    ⟪u, (WithLp.equiv 2 (ι → ℝ)).symm
        (fun i ↦ ornsteinUhlenbeckPathwise θ 0 σ 0 (W i) t ω)⟫_ℝ =
      ornsteinUhlenbeckPathwise θ 0 σ 0 (directionalBrownianProj u W) t ω := by
  rw [PiLp.inner_apply]
  simp_rw [RCLike.inner_apply, conj_trivial]
  change (∑ i : ι, ornsteinUhlenbeckPathwise θ 0 σ 0 (W i) t ω * u i) =
    ornsteinUhlenbeckPathwise θ 0 σ 0 (directionalBrownianProj u W) t ω
  simp only [ornsteinUhlenbeckPathwise_apply, directionalBrownianProj_apply,
    zero_add, sub_zero, mul_zero, add_zero]
  have hint_int : ∀ i ∈ (Finset.univ : Finset ι), IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (-θ * ((t : ℝ) - s)) * (W i s.toNNReal ω - W i 0 ω))
      volume 0 (t : ℝ) := fun i _ ↦ by
    have hc : Continuous (fun s : ℝ ↦ W i s.toNNReal ω) :=
      (hWc i ω).comp continuous_real_toNNReal
    exact (by fun_prop : Continuous fun s : ℝ ↦
      Real.exp (-θ * ((t : ℝ) - s)) * (W i s.toNNReal ω - W i 0 ω)).intervalIntegrable 0 (t : ℝ)
  have hsum_int :
      (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-θ * ((t : ℝ) - s)) *
        ((∑ i : ι, u i * W i s.toNNReal ω) - ∑ i : ι, u i * W i 0 ω)) =
      ∑ i : ι, u i * ∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (-θ * ((t : ℝ) - s)) * (W i s.toNNReal ω - W i 0 ω) := by
    have heq :
        (fun s : ℝ ↦ Real.exp (-θ * ((t : ℝ) - s)) *
          ((∑ i : ι, u i * W i s.toNNReal ω) - ∑ i : ι, u i * W i 0 ω)) =
        fun s : ℝ ↦ ∑ i : ι,
          u i * (Real.exp (-θ * ((t : ℝ) - s)) * (W i s.toNNReal ω - W i 0 ω)) := by
      ext s
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [heq, intervalIntegral.integral_finsetSum fun i hi ↦ (hint_int i hi).const_mul (u i)]
    refine Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul (u i) _
  rw [hsum_int]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

end FilteredProjection

/-! ### 2. $d$-dimensional Ornstein–Uhlenbeck return-period contours -/

section MultidimOUContours

private lemma hittingAfter_vec_eq_of_mem_iff {Ω α β : Type*} {V : ℝ≥0 → Ω → α}
    {W : ℝ≥0 → Ω → β} {F : Set α} {G : Set β}
    (hmem : ∀ s : ℝ≥0, ∀ ω : Ω, V s ω ∈ F ↔ W s ω ∈ G) (ω : Ω) :
    MeasureTheory.hittingAfter V F 0 ω = MeasureTheory.hittingAfter W G 0 ω := by
  have hlt : ∀ t : ℝ≥0,
      MeasureTheory.hittingAfter V F 0 ω < (t : WithTop ℝ≥0) ↔
        MeasureTheory.hittingAfter W G 0 ω < (t : WithTop ℝ≥0) := fun t ↦ by
    rw [MeasureTheory.hittingAfter_lt_iff, MeasureTheory.hittingAfter_lt_iff]
    simp only [hmem]
  have hle : ∀ (f g : WithTop ℝ≥0),
      (∀ t : ℝ≥0, f < (t : WithTop ℝ≥0) → g < (t : WithTop ℝ≥0)) → g ≤ f := by
    intro f g hfg
    by_contra hnot
    rw [not_le] at hnot
    cases hf : f with
    | top => rw [hf] at hnot; exact not_le.mpr hnot le_top
    | coe t =>
      have hg_lt : g < ((t + 1 : ℝ≥0) : WithTop ℝ≥0) :=
        hfg (t + 1) (hf ▸ WithTop.coe_lt_coe.mpr (lt_add_one t))
      cases hg : g with
      | top => rw [hg] at hg_lt; exact not_top_lt hg_lt
      | coe s =>
        rw [hf, hg, WithTop.coe_lt_coe] at hnot
        have hs := hfg s (hf ▸ WithTop.coe_lt_coe.mpr hnot)
        rw [hg] at hs
        exact lt_irrefl _ hs
  exact le_antisymm (hle _ _ fun t ht ↦ (hlt t).mpr ht) (hle _ _ fun t ht ↦ (hlt t).mp ht)

/-- **Multidimensional Ricciardi–Sato directional mean hitting-time identity** (`main.tex:884`):
for any dimension `d`, continuous filtered independent pre-Brownian motion `(ℱ, W, P)`, `θ > 0`,
unit direction `u ∈ S^{d-1}`, and barrier `b : ℝ`, the standardized $d$-dimensional pathwise
Ornstein–Uhlenbeck process starting at `0` satisfies
$\mathbb{E}[\tau_{\Pi^+(u, b)}] = \mathrm{ouMeanHittingTime}\;\theta\;b$. -/
theorem lintegral_firstHittingTime_upperHalfSpace_ornsteinUhlenbeckPathwise_vec
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ i ω, Continuous (fun t ↦ W i t ω))
    {θ : ℝ} (hθ : 0 < θ) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (b : ℝ) :
    (∫⁻ ω, firstHittingTime
      (fun t ω ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
        (fun i ↦ ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 (W i) t ω))
      (upperHalfSpace u b) ω ∂P) =
      ENNReal.ofReal (ouMeanHittingTime θ b) := by
  let σ : ℝ := Real.sqrt (2 * θ)
  let V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
    (WithLp.equiv 2 (Fin d → ℝ)).symm
      (fun i ↦ ornsteinUhlenbeckPathwise θ 0 σ 0 (W i) t ω)
  let X : ℝ≥0 → Ω → ℝ := ornsteinUhlenbeckPathwise θ 0 σ 0 (directionalBrownianProj u W)
  have heq_hit : ∀ ω, firstHittingTime V (upperHalfSpace u b) ω =
      (MeasureTheory.hittingAfter X (Set.Ici b) 0 ω : ℝ≥0∞) := fun ω ↦ by
    rw [firstHittingTime_apply]
    exact_mod_cast hittingAfter_vec_eq_of_mem_iff (fun s ω' ↦ by
      rw [mem_upperHalfSpace, Set.mem_Ici,
        inner_ornsteinUhlenbeckPathwise_vec θ σ hWc u s ω']) ω
  rw [lintegral_congr heq_hit]
  exact lintegral_hittingAfter_Ici_ornsteinUhlenbeckPathwise
    (isFilteredPreBrownianReal_directionalBrownianProj hW hu)
    (continuous_directionalBrownianProj hWc u) hθ b

/-- Exact evaluation of the return-period threshold $C_T(u)$ for the standardized $d$-dimensional
pathwise Ornstein–Uhlenbeck process (`main.tex:884`): for every `u ∈ S^{d-1}`, `C_T(u) = R`
where `ouMeanHittingTime θ R = t_r`. -/
theorem returnPeriodThreshold_ornsteinUhlenbeckPathwise_vec
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} (P : Measure Ω)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ i ω, Continuous (fun t ↦ W i t ω))
    {θ t_r R : ℝ} (hθ : 0 < θ) (ht_r : 0 < t_r) (hR_eq : ouMeanHittingTime θ R = t_r)
    {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    returnPeriodThreshold P
      (fun t ω ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
        (fun i ↦ ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 (W i) t ω))
      (ENNReal.ofReal t_r) u = R := by
  rw [returnPeriodThreshold_def]
  have hset : {b : ℝ | (∫⁻ ω, firstHittingTime
      (fun t ω ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
        (fun i ↦ ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 (W i) t ω))
      (upperHalfSpace u b) ω ∂P) = ENNReal.ofReal t_r} = {R} := by
    ext b
    simp only [mem_ofPred_eq, mem_singleton_iff]
    rw [lintegral_firstHittingTime_upperHalfSpace_ornsteinUhlenbeckPathwise_vec hW hWc hθ hu b]
    constructor
    · intro hb_eq
      have hpos : 0 < ouMeanHittingTime θ b := by
        by_contra hle
        push Not at hle
        rw [ENNReal.ofReal_of_nonpos hle] at hb_eq
        exact (ENNReal.ofReal_pos.mpr ht_r).ne hb_eq
      have hreal : ouMeanHittingTime θ b = t_r := by
        have htoReal := congrArg ENNReal.toReal hb_eq
        rwa [ENNReal.toReal_ofReal hpos.le, ENNReal.toReal_ofReal ht_r.le] at htoReal
      exact (strictMono_ouMeanHittingTime hθ).injective (hreal.trans hR_eq.symm)
    · rintro rfl
      rw [hR_eq]
  rw [hset, csInf_singleton]

/-- Constancy of $C_T$ on $S^{d-1}$ and equality with the 1-dimensional threshold
(`main.tex:884`): for any unit directions `u, v ∈ S^{d-1}` and any 1D unit direction `u₁ ∈ S^0`,
the $d$-dimensional OU return-period threshold $C_T(u)$ agrees with $C_T(v)$ and with the 1D
Ornstein–Uhlenbeck threshold $C_T^{(1)}(u_1)$. -/
theorem returnPeriodThreshold_ornsteinUhlenbeckPathwise_vec_const
    {d : ℕ} {Ω Ω₁ : Type*} {mΩ : MeasurableSpace Ω} {mΩ₁ : MeasurableSpace Ω₁}
    {ℱ : Filtration ℝ≥0 mΩ} {ℱ₁ : Filtration ℝ≥0 mΩ₁}
    {W : Fin d → ℝ≥0 → Ω → ℝ} {W₁ : ℝ≥0 → Ω₁ → ℝ}
    (P : Measure Ω) (P₁ : Measure Ω₁)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ i ω, Continuous (fun t ↦ W i t ω))
    (hW₁ : IsFilteredPreBrownianReal ℱ₁ W₁ P₁) (hW₁c : ∀ ω, Continuous (fun t ↦ W₁ t ω))
    {θ t_r : ℝ} (hθ : 0 < θ) (ht_r : 0 < t_r)
    {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {u₁ : EuclideanSpace ℝ (Fin 1)}
    (hu₁ : u₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    returnPeriodThreshold P
      (fun t ω ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
        (fun i ↦ ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 (W i) t ω))
      (ENNReal.ofReal t_r) u =
    returnPeriodThreshold P
      (fun t ω ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
        (fun i ↦ ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 (W i) t ω))
      (ENNReal.ofReal t_r) v ∧
    returnPeriodThreshold P
      (fun t ω ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
        (fun i ↦ ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 (W i) t ω))
      (ENNReal.ofReal t_r) u =
    returnPeriodThreshold P₁
      (fun t ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm
        ![ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 W₁ t ω])
      (ENNReal.ofReal t_r) u₁ := by
  obtain ⟨R, ⟨_, hR_eq⟩, _⟩ := existsUnique_ouMeanHittingTime_eq hθ ht_r
  have hu_eq := returnPeriodThreshold_ornsteinUhlenbeckPathwise_vec P hW hWc hθ ht_r hR_eq hu
  have hv_eq := returnPeriodThreshold_ornsteinUhlenbeckPathwise_vec P hW hWc hθ ht_r hR_eq hv
  have h1_eq := returnPeriodThreshold_ornsteinUhlenbeckPathwise P₁ hW₁ hW₁c hθ ht_r hR_eq hu₁
  exact ⟨hu_eq.trans hv_eq.symm, hu_eq.trans h1_eq.symm⟩

/-- Topological boundary characterization for centered closed balls in `EuclideanSpace ℝ (Fin d)`
(`R > 0`, `main.tex:884`): $\partial(\overline{B}(0, R)) = S(0, R)$. -/
theorem frontier_closedBall_zero {d : ℕ} {R : ℝ} (hR : 0 < R) :
    frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) = Metric.sphere 0 R :=
  frontier_closedBall (0 : EuclideanSpace ℝ (Fin d)) hR.ne'

/-- Explicit two-point boundary $\partial\mathcal{B} = \{\pm R\}$ in $d = 1$ (`main.tex:890`). -/
theorem frontier_closedBall_zero_fin_one {R : ℝ} (hR : 0 < R) :
    frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) =
      {(WithLp.equiv 2 (Fin 1 → ℝ)).symm ![R],
       (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![-R]} := by
  rw [frontier_closedBall_zero hR]
  ext u
  rw [Metric.mem_sphere, dist_zero_right, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hu
    have hsq : u 0 ^ 2 = R ^ 2 := by
      have h := EuclideanSpace.real_norm_sq_eq u
      rw [hu, Fin.sum_univ_one] at h
      exact h.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left; ext i; fin_cases i; exact hpos
    · right; ext i; fin_cases i; exact hneg
  · rintro (rfl | rfl)
    · rw [← sq_eq_sq₀ (norm_nonneg _) hR.le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simp
    · rw [← sq_eq_sq₀ (norm_nonneg _) hR.le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simp

/-- Proper return-period contour realization for the standardized $d$-dimensional pathwise
Ornstein–Uhlenbeck process (`main.tex:884`): `Metric.closedBall 0 R` is proper at
`ENNReal.ofReal t_r` whenever `ouMeanHittingTime θ R = t_r`. -/
theorem isProperReturnPeriodContour_ou_vec
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} (P : Measure Ω)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ i ω, Continuous (fun t ↦ W i t ω))
    {θ t_r R : ℝ} (hθ : 0 < θ) (hR : 0 < R) (hR_eq : ouMeanHittingTime θ R = t_r) :
    IsProperReturnPeriodContour P
      (fun t ω ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
        (fun i ↦ ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 (W i) t ω))
      (ENNReal.ofReal t_r) (Metric.closedBall 0 R) := by
  rw [isProperReturnPeriodContour_def]
  refine ⟨isCompact_closedBall 0 R, convex_closedBall 0 R, fun u hu ↦ ?_⟩
  rw [dirSupport_closedBall_zero hR.le hu,
    lintegral_firstHittingTime_upperHalfSpace_ornsteinUhlenbeckPathwise_vec hW hWc hθ hu R,
    hR_eq]

/-- Valid return-period contour realization for the standardized $d$-dimensional pathwise
Ornstein–Uhlenbeck process (`main.tex:884`). -/
theorem isValidReturnPeriodContour_ou_vec
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} (P : Measure Ω)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ i ω, Continuous (fun t ↦ W i t ω))
    {θ t_r R : ℝ} (hθ : 0 < θ) (hR : 0 < R) (hR_eq : ouMeanHittingTime θ R = t_r) :
    IsValidReturnPeriodContour P
      (fun t ω ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
        (fun i ↦ ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 (W i) t ω))
      (ENNReal.ofReal t_r) (Metric.closedBall 0 R) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hint : (interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)).Nonempty :=
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hR)⟩
  exact (isProperReturnPeriodContour_ou_vec P hW hWc hθ hR hR_eq).isValid hint

/-- Existence of a spherical proper return-period contour `Metric.closedBall 0 R` (with
$\partial\mathcal{B} = S(0, R)$ and radius $R$ equal to the 1D threshold solving
`ouMeanHittingTime θ R = t_r`) for the $d$-dimensional standardized Ornstein–Uhlenbeck process
(`main.tex:884`). -/
theorem exists_isProperReturnPeriodContour_ou_vec
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} (P : Measure Ω)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ i ω, Continuous (fun t ↦ W i t ω))
    {θ t_r : ℝ} (hθ : 0 < θ) (ht_r : 0 < t_r) :
    ∃ R > 0, ouMeanHittingTime θ R = t_r ∧
      frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) = Metric.sphere 0 R ∧
      IsProperReturnPeriodContour P
        (fun t ω ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
          (fun i ↦ ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 (W i) t ω))
        (ENNReal.ofReal t_r) (Metric.closedBall 0 R) := by
  obtain ⟨R, ⟨hR_pos, hR_eq⟩, _⟩ := existsUnique_ouMeanHittingTime_eq hθ ht_r
  exact ⟨R, hR_pos, hR_eq, frontier_closedBall_zero hR_pos,
    isProperReturnPeriodContour_ou_vec P hW hWc hθ hR_pos hR_eq⟩

/-- Existence of a spherical valid return-period contour `Metric.closedBall 0 R` for the
$d$-dimensional standardized Ornstein–Uhlenbeck process (`main.tex:884`). -/
theorem exists_isValidReturnPeriodContour_ou_vec
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} (P : Measure Ω)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ i ω, Continuous (fun t ↦ W i t ω))
    {θ t_r : ℝ} (hθ : 0 < θ) (ht_r : 0 < t_r) :
    ∃ R > 0, ouMeanHittingTime θ R = t_r ∧
      frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) = Metric.sphere 0 R ∧
      IsValidReturnPeriodContour P
        (fun t ω ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
          (fun i ↦ ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 (W i) t ω))
        (ENNReal.ofReal t_r) (Metric.closedBall 0 R) := by
  obtain ⟨R, ⟨hR_pos, hR_eq⟩, _⟩ := existsUnique_ouMeanHittingTime_eq hθ ht_r
  exact ⟨R, hR_pos, hR_eq, frontier_closedBall_zero hR_pos,
    isValidReturnPeriodContour_ou_vec P hW hWc hθ hR_pos hR_eq⟩

/-! ### 3. Canonical product Wiener space realizations (`piGluedWienerProcess`) -/

private lemma continuous_piGluedWienerProcess (d : ℕ) (i : Fin d)
    (ω : Fin d → ℕ → C(unitInterval, ℝ)) :
    Continuous (fun t ↦ piGluedWienerProcess (Fin d) i t ω) :=
  continuous_gluedWienerProcess (ω i)

/-- Canonical product Wiener-space $d$-dimensional Ricciardi–Sato directional mean hitting-time
identity (`main.tex:884`). -/
theorem lintegral_firstHittingTime_upperHalfSpace_ou_piGluedWiener
    {d : ℕ} {θ : ℝ} (hθ : 0 < θ) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (b : ℝ) :
    (∫⁻ ω, firstHittingTime
      (fun t ω ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
        (fun i ↦ ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0
          (piGluedWienerProcess (Fin d) i) t ω))
      (upperHalfSpace u b) ω ∂(piGluedWienerMeasure (Fin d))) =
      ENNReal.ofReal (ouMeanHittingTime θ b) :=
  lintegral_firstHittingTime_upperHalfSpace_ornsteinUhlenbeckPathwise_vec
    (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d))
    (continuous_piGluedWienerProcess d) hθ hu b

/-- Exact constant return-period threshold `C_T(u) = R` for the $d$-dimensional standardized
Ornstein–Uhlenbeck process on canonical product Wiener space (`main.tex:884`). -/
theorem returnPeriodThreshold_ou_piGluedWiener
    {d : ℕ} {θ t_r R : ℝ} (hθ : 0 < θ) (ht_r : 0 < t_r)
    (hR_eq : ouMeanHittingTime θ R = t_r)
    {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    returnPeriodThreshold (piGluedWienerMeasure (Fin d))
      (fun t ω ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
        (fun i ↦ ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0
          (piGluedWienerProcess (Fin d) i) t ω))
      (ENNReal.ofReal t_r) u = R :=
  returnPeriodThreshold_ornsteinUhlenbeckPathwise_vec (piGluedWienerMeasure (Fin d))
    (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d))
    (continuous_piGluedWienerProcess d) hθ ht_r hR_eq hu

/-- Proper return-period contour realization for the standardized $d$-dimensional OU process on
canonical product Wiener space (`main.tex:884`). -/
theorem isProperReturnPeriodContour_ou_piGluedWiener
    {d : ℕ} {θ t_r R : ℝ} (hθ : 0 < θ) (hR : 0 < R) (hR_eq : ouMeanHittingTime θ R = t_r) :
    IsProperReturnPeriodContour (piGluedWienerMeasure (Fin d))
      (fun t ω ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
        (fun i ↦ ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0
          (piGluedWienerProcess (Fin d) i) t ω))
      (ENNReal.ofReal t_r) (Metric.closedBall 0 R) :=
  isProperReturnPeriodContour_ou_vec (piGluedWienerMeasure (Fin d))
    (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d))
    (continuous_piGluedWienerProcess d) hθ hR hR_eq

/-- Valid return-period contour realization for the standardized $d$-dimensional OU process on
canonical product Wiener space (`main.tex:884`). -/
theorem isValidReturnPeriodContour_ou_piGluedWiener
    {d : ℕ} {θ t_r R : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (hR_eq : ouMeanHittingTime θ R = t_r) :
    IsValidReturnPeriodContour (piGluedWienerMeasure (Fin d))
      (fun t ω ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
        (fun i ↦ ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0
          (piGluedWienerProcess (Fin d) i) t ω))
      (ENNReal.ofReal t_r) (Metric.closedBall 0 R) :=
  isValidReturnPeriodContour_ou_vec (piGluedWienerMeasure (Fin d))
    (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d))
    (continuous_piGluedWienerProcess d) hθ hR hR_eq

/-- Unconditional existence of a spherical proper return-period contour `Metric.closedBall 0 R`
(with `frontier = Metric.sphere 0 R` and `R` equal to the 1D threshold) for the standardized
$d$-dimensional OU process on canonical product Wiener space (`main.tex:884`). -/
theorem exists_isProperReturnPeriodContour_ou_piGluedWiener
    {d : ℕ} {θ t_r : ℝ} (hθ : 0 < θ) (ht_r : 0 < t_r) :
    ∃ R > 0, ouMeanHittingTime θ R = t_r ∧
      frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) = Metric.sphere 0 R ∧
      IsProperReturnPeriodContour (piGluedWienerMeasure (Fin d))
        (fun t ω ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
          (fun i ↦ ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0
            (piGluedWienerProcess (Fin d) i) t ω))
        (ENNReal.ofReal t_r) (Metric.closedBall 0 R) :=
  exists_isProperReturnPeriodContour_ou_vec (piGluedWienerMeasure (Fin d))
    (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d))
    (continuous_piGluedWienerProcess d) hθ ht_r

/-- Unconditional existence of a spherical valid return-period contour `Metric.closedBall 0 R` for
the standardized $d$-dimensional OU process on canonical product Wiener space (`main.tex:884`). -/
theorem exists_isValidReturnPeriodContour_ou_piGluedWiener
    {d : ℕ} {θ t_r : ℝ} (hθ : 0 < θ) (ht_r : 0 < t_r) :
    ∃ R > 0, ouMeanHittingTime θ R = t_r ∧
      frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) = Metric.sphere 0 R ∧
      IsValidReturnPeriodContour (piGluedWienerMeasure (Fin d))
        (fun t ω ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
          (fun i ↦ ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0
            (piGluedWienerProcess (Fin d) i) t ω))
        (ENNReal.ofReal t_r) (Metric.closedBall 0 R) :=
  exists_isValidReturnPeriodContour_ou_vec (piGluedWienerMeasure (Fin d))
    (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d))
    (continuous_piGluedWienerProcess d) hθ ht_r

end MultidimOUContours

end Papers.arxiv_2305_09239

end

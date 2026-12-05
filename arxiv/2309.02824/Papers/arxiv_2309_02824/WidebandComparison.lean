module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bedin, Andrea Zanella, "Geometry and
   Wideband Performance of a Maximal Ratio Combining Beam", arXiv:2309.02824 (v1),
   https://arxiv.org/abs/2309.02824. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2309_02824.BeamGeometryProb
public import Papers.arxiv_2309_02824.SingleDirectionBeam
public import Papers.arxiv_2309_02824.SystemModel
public import Papers.arxiv_2309_02824.WidebandMRC
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# Wideband Comparison of Single-Direction and MRC Beamforming

Connects Section 4.2 (`singleDirChannelResponse`, `singleDirNoiseVariance`, `singleDirASANRApprox`)
to the canonical array parameter `arrayParamSq` and wideband MRC performance `mrcASANR_eq_ratio`
from Andrea Bedin and Andrea Zanella (`arXiv:2309.02824v1`).

## Main declarations

* `Papers.arxiv_2309_02824.maxComponentIdx`,
  `Papers.arxiv_2309_02824.norm_sq_maxComponentIdx`,
  `Papers.arxiv_2309_02824.measurable_maxComponentIdx` — measurable selector of a path with
  maximum instantaneous squared amplitude.
* `Papers.arxiv_2309_02824.integral_norm_sq_singleDirChannelResponse_fixed_eq` — expected
  wideband single-direction channel power for a fixed path index `1 + (M - 1) * arrayParamSq`.
* `Papers.arxiv_2309_02824.integral_norm_sq_singleDirChannelResponse_eq` — exact expected
  wideband single-direction channel power steered toward the strongest path
  `H_M + arrayParamSq * (M - H_M)`.
* `Papers.arxiv_2309_02824.singleDirASANRExact`,
  `Papers.arxiv_2309_02824.singleDirASANRExact_eq_ratio`,
  `Papers.arxiv_2309_02824.singleDirASANRExact_div_mrcASANR_eq_ratio`,
  `Papers.arxiv_2309_02824.singleDirASANRApprox_div_mrcASANR_eq_ratio` — exact and approximated
  single-direction ASANR ratios wired directly to channel/noise expectations and
  `mrcASANR_eq_ratio`.
* `Papers.arxiv_2309_02824.tendsto_singleDirASANR_channel_ratio`,
  `Papers.arxiv_2309_02824.tendsto_singleDirASANRApprox_div_mrc_of_array` — asymptotic ratio
  convergence `→ 1` as `M → ∞` for fixed array geometry with `0 < arrayParamSq`.
* `Papers.arxiv_2309_02824.joint_singleDir_and_wideband_mrc_witness` — simultaneous joint
  non-vacuity witness instantiating both single-direction and MRC wideband performance.

## Source correspondence

* `MRC_arxiv.tex:407-415` (Section 4.2, Eq. (38)): `maxComponentIdx`,
  `integral_norm_sq_singleDirChannelResponse_fixed_eq`.
* `MRC_arxiv.tex:424-436` (Eqs. (41)-(43)): `integral_norm_sq_singleDirChannelResponse_eq`,
  `singleDirNoiseVariance_maxIdx_const`, `integral_singleDirNoiseVariance_maxIdx`.
* `MRC_arxiv.tex:437-451` (Eqs. (44)-(47)): `singleDirASANRExact`,
  `singleDirASANRExact_eq_ratio`, `singleDirASANRExact_div_mrcASANR_eq_ratio`,
  `singleDirASANRApprox_div_mrcASANR_eq_ratio`, `tendsto_singleDirASANR_channel_ratio`,
  `tendsto_singleDirASANRApprox_div_mrc_of_array`.
* Witness: `joint_singleDir_and_wideband_mrc_witness`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_02824

section MaxIdxSelector

variable {M : ℕ} [NeZero M]

/-- Smallest index `m : Fin M` maximizing the squared modulus `‖v m‖^2`. -/
def maxComponentIdx (v : Fin M → ℂ) : Fin M :=
  let _ := Classical.propDecidable
  let S : Finset (Fin M) := Finset.univ.filter fun m ↦
    ‖v m‖ ^ 2 = Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖v j‖ ^ 2
  S.min' (by
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j ↦ ‖v j‖ ^ 2
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm.symm⟩⟩)

/-- The component selected by `maxComponentIdx v` attains the maximum squared modulus. -/
theorem norm_sq_maxComponentIdx (v : Fin M → ℂ) :
    ‖v (maxComponentIdx v)‖ ^ 2 = Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖v j‖ ^ 2 := by
  let _ := Classical.propDecidable
  let S : Finset (Fin M) := Finset.univ.filter fun m ↦
    ‖v m‖ ^ 2 = Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖v j‖ ^ 2
  exact (Finset.mem_filter.mp (S.min'_mem _)).2

/-- Every component squared modulus is bounded above by `‖v (maxComponentIdx v)‖^2`. -/
theorem le_norm_sq_maxComponentIdx (v : Fin M → ℂ) (j : Fin M) :
    ‖v j‖ ^ 2 ≤ ‖v (maxComponentIdx v)‖ ^ 2 := by
  rw [norm_sq_maxComponentIdx]
  exact Finset.le_sup' (fun i ↦ ‖v i‖ ^ 2) (Finset.mem_univ j)

/-- Characterization of `maxComponentIdx v = m` as the first maximizer in `Fin M`. -/
theorem maxComponentIdx_eq_iff (v : Fin M → ℂ) (m : Fin M) :
    maxComponentIdx v = m ↔
      (∀ j : Fin M, ‖v j‖ ^ 2 ≤ ‖v m‖ ^ 2) ∧
        (∀ j : Fin M, j < m → ‖v j‖ ^ 2 < ‖v m‖ ^ 2) := by
  let _ := Classical.propDecidable
  let S : Finset (Fin M) := Finset.univ.filter fun i ↦
    ‖v i‖ ^ 2 = Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖v j‖ ^ 2
  have hs : S.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j ↦ ‖v j‖ ^ 2
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
  change S.min' hs = m ↔ _
  constructor
  · rintro rfl
    refine ⟨fun j ↦ le_norm_sq_maxComponentIdx v j, fun j hj ↦ ?_⟩
    refine lt_of_le_of_ne (le_norm_sq_maxComponentIdx v j) fun heq ↦ ?_
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      heq.trans (norm_sq_maxComponentIdx v)⟩
    exact absurd (S.min'_le j hjS) (not_le_of_gt hj)
  · rintro ⟨hle, hlt⟩
    have hsup : ‖v m‖ ^ 2 = Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖v j‖ ^ 2 := by
      refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ hle j)
      exact Finset.le_sup' (fun j ↦ ‖v j‖ ^ 2) (Finset.mem_univ m)
    have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hsup⟩
    refine le_antisymm (S.min'_le m hmS) (S.le_min' hs m fun j hjS ↦ ?_)
    by_contra! hjm
    have hj_eq : ‖v j‖ ^ 2 = ‖v m‖ ^ 2 := (Finset.mem_filter.mp hjS).2.trans hsup.symm
    exact (hlt j hjm).ne hj_eq

/-- `maxComponentIdx` is measurable on `Fin M → ℂ`. -/
theorem measurable_maxComponentIdx : Measurable (maxComponentIdx (M := M)) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hpre : (maxComponentIdx (M := M)) ⁻¹' {m} =
      (⋂ j : Fin M, {v : Fin M → ℂ | ‖v j‖ ^ 2 ≤ ‖v m‖ ^ 2}) ∩
        (⋂ j : {j : Fin M // j < m}, {v : Fin M → ℂ | ‖v j.1‖ ^ 2 < ‖v m‖ ^ 2}) := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, maxComponentIdx_eq_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
  rw [hpre]
  exact (MeasurableSet.iInter fun j ↦ measurableSet_le (by fun_prop) (by fun_prop)).inter
    (MeasurableSet.iInter fun j ↦ measurableSet_lt (by fun_prop) (by fun_prop))

end MaxIdxSelector

section SingleDirChannelPower

private lemma norm_exp_neg_I_ofReal' (t : ℝ) : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
  rw [show (-Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma integral_norm_sq_sum_of_ortho' {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℂ) (hf : ∀ i ∈ s, MemLp (f i) 2 P)
    (hortho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ ω, f i ω * star (f j ω) ∂P = 0) :
    ∫ ω, ‖∑ i ∈ s, f i ω‖ ^ 2 ∂P = ∑ i ∈ s, ∫ ω, ‖f i ω‖ ^ 2 ∂P := by
  have hint (i) (hi : i ∈ s) (j) (hj : j ∈ s) : Integrable (fun ω ↦ f i ω * star (f j ω)) P :=
    (hf i hi).integrable_mul (hf j hj).star
  have ho (g : Ω → ℝ) : ((∫ ω, g ω ∂P : ℝ) : ℂ) = ∫ ω, (g ω : ℂ) ∂P := integral_ofReal.symm
  apply Complex.ofReal_injective; rw [ho]
  simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, star_sum,
    Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum s fun i hi ↦ integrable_finsetSum s fun j hj ↦ hint i hi j hj,
    Finset.sum_congr rfl fun i hi ↦ (integral_finsetSum s fun j hj ↦ hint i hi j hj).trans <|
      Finset.sum_eq_single i (fun j hj hne ↦ hortho i hi j hj hne.symm) fun h ↦ absurd hi h]
  simp_rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp [ho]

private lemma integral_exp_mul_conj_exp' {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : Fin M → Ω → ℝ}
    (hθ : ∀ m, HasLaw (θ m) (uniformMeasure 0 (2 * Real.pi)) P) (hθ_ind : iIndepFun θ P)
    {m₁ m₂ : Fin M} (hEq : m₁ ≠ m₂) :
    ∫ ω, Complex.exp (-Complex.I * (θ m₁ ω : ℂ)) *
      star (Complex.exp (-Complex.I * (θ m₂ ω : ℂ))) ∂P = 0 := by
  let e₁ : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (t : ℂ))
  let e₂ : ℝ → ℂ := fun t ↦ star (Complex.exp (-Complex.I * (t : ℂ)))
  have hu : ∫ t, e₁ t ∂uniformMeasure 0 (2 * Real.pi) = 0 := by
    have hcf := charFun_uniformMeasure (a := 0) (b := 2 * Real.pi) (t := -1)
      (by positivity) (by norm_num)
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) = -(2 * Real.pi * Complex.I)
      by push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one] at hcf
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_self,
      zero_div] at hcf
    rw [← hcf, charFun_apply_real]; congr 1; ext t; simp only [e₁]; congr 1; push_cast; ring
  have hm₁ : Measurable e₁ := by fun_prop
  have hm₂ : Measurable e₂ := by fun_prop
  change ∫ ω, (e₁ ∘ θ m₁) ω * (e₂ ∘ θ m₂) ω ∂P = 0
  rw [((hθ_ind.indepFun hEq).comp hm₁ hm₂).integral_fun_mul_eq_mul_integral
      (hm₁.comp_aemeasurable (hθ m₁).aemeasurable).aestronglyMeasurable
      (hm₂.comp_aemeasurable (hθ m₂).aemeasurable).aestronglyMeasurable,
    (hθ m₁).integral_comp hm₁.aestronglyMeasurable, hu, zero_mul]

private lemma measurable_caf_pair {d N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      componentArrayFactor A wl p.1 p.2 := by
  simp_rw [componentArrayFactor_def, antennaPhase_def]; fun_prop

private lemma measurable_caf_apply {d N : ℕ} {α' : Type*} [MeasurableSpace α']
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ)
    {g₁ g₂ : α' → EuclideanSpace ℝ (Fin d)} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    Measurable fun x ↦ componentArrayFactor A wl (g₁ x) (g₂ x) :=
  (measurable_caf_pair A wl).comp (hg₁.prodMk hg₂)

private lemma integral_norm_sq_caf_pair {d N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ_k : Measure (EuclideanSpace ℝ (Fin d))}
    {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)} (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ)
    (hk : ∀ m, HasLaw (k m) μ_k P) (hk_ind : iIndepFun k P) {h m : Fin M} (hmh : h ≠ m) :
    ∫ ω, ‖componentArrayFactor A wl (k h ω) (k m ω)‖ ^ 2 ∂P = arrayParamSq A wl μ_k := by
  have hk_pair := (hk_ind.indepFun hmh).hasLaw_prod (hk h) (hk m)
  rw [show (fun ω ↦ ‖componentArrayFactor A wl (k h ω) (k m ω)‖ ^ 2) =
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖componentArrayFactor A wl p.1 p.2‖ ^ 2) ∘ (fun ω ↦ (k h ω, k m ω)) from rfl,
    hk_pair.integral_comp ((measurable_caf_pair A wl).norm.pow_const 2).aestronglyMeasurable,
    arrayParamSq_def]

private lemma integral_norm_sq_alpha' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : HasLaw f stdComplexGaussianMeasure P) : ∫ ω, ‖f ω‖ ^ 2 ∂P = 1 :=
  (hf.integral_comp (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aestronglyMeasurable).trans
    integral_norm_sq_stdComplexGaussianMeasure

private lemma integrable_norm_sq_alpha' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : HasLaw f stdComplexGaussianMeasure P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
  (hf.memLp (memLp_stdComplexGaussianMeasure 2 (by simp))).integrable_norm_pow (by norm_num)

private lemma integral_norm_sq_singleDir_phase_split {d N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hN : 0 < N)
    {α : Fin M → Ω → ℂ} {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)} {θ : Fin M → Ω → ℝ}
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) {f : ℝ} (hf : f ≠ 0)
    (sel : (Fin M → ℂ) → Fin M) (hsel : Measurable sel)
    (hα : ∀ m, HasLaw (α m) stdComplexGaussianMeasure P)
    (hk : ∀ m, AEMeasurable (k m) P)
    (hθ : ∀ m, HasLaw (θ m) (uniformMeasure 0 (2 * Real.pi)) P) (hθ_ind : iIndepFun θ P)
    (hαkθ : IndepFun (fun ω ↦ (fun m ↦ α m ω, fun m ↦ k m ω)) (fun ω m ↦ θ m ω) P) :
    ∫ ω, ‖singleDirChannelResponse (fun m ↦ α m ω) (fun m ↦ k m ω)
        (fun m ↦ θ m ω / (2 * Real.pi * f)) A wl f (sel fun m ↦ α m ω)‖ ^ 2 ∂P =
      ∑ m : Fin M, ∫ ω, ‖α m ω‖ ^ 2 *
        ‖componentArrayFactor A wl (k (sel fun j ↦ α j ω) ω) (k m ω)‖ ^ 2 ∂P := by
  let hω (ω : Ω) : Fin M := sel fun j ↦ α j ω
  let c (m : Fin M) (ω : Ω) := α m ω * componentArrayFactor A wl (k (hω ω) ω) (k m ω)
  let φ (m : Fin M) (ω : Ω) := Complex.exp (-Complex.I * (θ m ω : ℂ))
  have hc_pair (m : Fin M) :
      Measurable fun p : (Fin M → ℂ) × (Fin M → EuclideanSpace ℝ (Fin d)) ↦
        p.1 m * componentArrayFactor A wl (p.2 (sel p.1)) (p.2 m) := by
    have heq : (fun p : (Fin M → ℂ) × (Fin M → EuclideanSpace ℝ (Fin d)) ↦
        p.1 m * componentArrayFactor A wl (p.2 (sel p.1)) (p.2 m)) =
        fun p ↦ p.1 m * ∑ h : Fin M, if sel p.1 = h then
          componentArrayFactor A wl (p.2 h) (p.2 m) else 0 := by
      ext p; congr 1
      rw [Finset.sum_eq_single (sel p.1)
        (fun h _ hne ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hne)
        (fun habs ↦ absurd (Finset.mem_univ _) habs),
        ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot]
    rw [heq]
    exact (measurable_pi_apply m |>.comp measurable_fst).mul (Finset.measurable_sum Finset.univ
      fun h _ ↦ Measurable.ite ((hsel.comp measurable_fst) (measurableSet_singleton h))
        (measurable_caf_apply A wl (measurable_pi_apply h |>.comp measurable_snd)
          (measurable_pi_apply m |>.comp measurable_snd)) measurable_const)
  have hα_am : AEMeasurable (fun ω m ↦ α m ω) P :=
    aemeasurable_pi_iff.mpr fun m ↦ (hα m).aemeasurable
  have hk_am : AEMeasurable (fun ω m ↦ k m ω) P := aemeasurable_pi_iff.mpr hk
  have hc_mem (m : Fin M) : MemLp (c m) 2 P :=
    ((hα m).memLp (memLp_stdComplexGaussianMeasure 2 (by simp))).mono
      ((hc_pair m).comp_aemeasurable (hα_am.prodMk hk_am)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (norm_componentArrayFactor_le_one hN A wl (k (hω ω) ω) (k m ω)))
  have hφ_meas (m : Fin M) : AEStronglyMeasurable (φ m) P :=
    ((by fun_prop : Measurable fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ))).comp_aemeasurable
      (hθ m).aemeasurable).aestronglyMeasurable
  have hH_eq (ω : Ω) : singleDirChannelResponse (fun m ↦ α m ω) (fun m ↦ k m ω)
      (fun m ↦ θ m ω / (2 * Real.pi * f)) A wl f (sel fun m ↦ α m ω) =
      ∑ m : Fin M, c m ω * φ m ω := by
    rw [singleDirChannelResponse_eq_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show ((2 : ℂ) * Real.pi * f * ((θ m ω / (2 * Real.pi * f) : ℝ) : ℂ)) = (θ m ω : ℂ) by
      push_cast; field_simp [Real.pi_ne_zero, hf]]
    dsimp only [c, φ, hω]; ring
  simp_rw [hH_eq]
  rw [integral_norm_sq_sum_of_ortho' Finset.univ (fun m ω ↦ c m ω * φ m ω)
    (fun m _ ↦ (hc_mem m).mono ((hc_mem m).aestronglyMeasurable.mul (hφ_meas m))
      (ae_of_all P fun ω ↦ by dsimp only [φ]; rw [norm_mul, norm_exp_neg_I_ofReal', mul_one]))
    fun m₁ _ m₂ _ hne ↦ by
      have hind : IndepFun (fun ω ↦ c m₁ ω * star (c m₂ ω))
          (fun ω ↦ φ m₁ ω * star (φ m₂ ω)) P :=
        hαkθ.comp ((hc_pair m₁).mul (continuous_star.measurable.comp (hc_pair m₂)))
          (by fun_prop : Measurable fun q : Fin M → ℝ ↦
            Complex.exp (-Complex.I * (q m₁ : ℂ)) *
              star (Complex.exp (-Complex.I * (q m₂ : ℂ))))
      rw [show (fun ω ↦ (c m₁ ω * φ m₁ ω) * star (c m₂ ω * φ m₂ ω)) = fun ω ↦
          (c m₁ ω * star (c m₂ ω)) * (φ m₁ ω * star (φ m₂ ω)) from funext fun ω ↦ by
            simp only [star_mul]; ring,
        hind.integral_fun_mul_eq_mul_integral
          ((hc_mem m₁).integrable_mul (hc_mem m₂).star).aestronglyMeasurable
          ((hφ_meas m₁).mul (hφ_meas m₂).star),
        integral_exp_mul_conj_exp' hθ hθ_ind hne, mul_zero]]
  refine Finset.sum_congr rfl fun m _ ↦ integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  dsimp only [c, φ]; rw [norm_mul, norm_exp_neg_I_ofReal', mul_one, norm_mul, mul_pow]

/-- Expected wideband single-direction channel power gain when steering toward a fixed path `h`:
`1 + (M - 1) * arrayParamSq A wl μ_k`. -/
theorem integral_norm_sq_singleDirChannelResponse_fixed_eq {d N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) (hM : 1 ≤ M)
    {μ_k : Measure (EuclideanSpace ℝ (Fin d))} {α : Fin M → Ω → ℂ}
    {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)} {θ : Fin M → Ω → ℝ}
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) {f : ℝ} (hf : f ≠ 0) (h : Fin M)
    (hα : ∀ m, HasLaw (α m) stdComplexGaussianMeasure P)
    (hk : ∀ m, HasLaw (k m) μ_k P) (hk_ind : iIndepFun k P)
    (hθ : ∀ m, HasLaw (θ m) (uniformMeasure 0 (2 * Real.pi)) P) (hθ_ind : iIndepFun θ P)
    (hαk : IndepFun (fun ω m ↦ α m ω) (fun ω m ↦ k m ω) P)
    (hαkθ : IndepFun (fun ω ↦ (fun m ↦ α m ω, fun m ↦ k m ω)) (fun ω m ↦ θ m ω) P) :
    ∫ ω, ‖singleDirChannelResponse (fun m ↦ α m ω) (fun m ↦ k m ω)
        (fun m ↦ θ m ω / (2 * Real.pi * f)) A wl f h‖ ^ 2 ∂P =
      1 + ((M : ℝ) - 1) * arrayParamSq A wl μ_k := by
  rw [integral_norm_sq_singleDir_phase_split hN A wl hf (fun _ ↦ h) measurable_const
    hα (fun m ↦ (hk m).aemeasurable) hθ hθ_ind hαkθ]
  have hterm (m : Fin M) : ∫ ω, ‖α m ω‖ ^ 2 *
      ‖componentArrayFactor A wl (k h ω) (k m ω)‖ ^ 2 ∂P =
      if m = h then 1 else arrayParamSq A wl μ_k := by
    by_cases hmh : m = h
    · subst hmh
      simp [componentArrayFactor_self hN, integral_norm_sq_alpha' (hα m)]
    · rw [ite_eq_right_iff.mpr fun habs ↦ absurd habs hmh]
      let g₁ : (Fin M → ℂ) → ℝ := fun v ↦ ‖v m‖ ^ 2
      let g₂ : (Fin M → EuclideanSpace ℝ (Fin d)) → ℝ :=
        fun kv ↦ ‖componentArrayFactor A wl (kv h) (kv m)‖ ^ 2
      have hg₁ : Measurable g₁ := by fun_prop
      have hg₂ : Measurable g₂ :=
        (measurable_caf_apply A wl (measurable_pi_apply h)
          (measurable_pi_apply m)).norm.pow_const 2
      have hind : IndepFun (fun ω ↦ ‖α m ω‖ ^ 2)
          (fun ω ↦ ‖componentArrayFactor A wl (k h ω) (k m ω)‖ ^ 2) P :=
        hαk.comp hg₁ hg₂
      rw [hind.integral_fun_mul_eq_mul_integral
          ((hα m).aemeasurable.norm.pow_const 2).aestronglyMeasurable
          (((measurable_caf_pair A wl).comp_aemeasurable
            ((hk h).aemeasurable.prodMk
              (hk m).aemeasurable)).norm.pow_const 2).aestronglyMeasurable,
        integral_norm_sq_alpha' (hα m), one_mul,
        integral_norm_sq_caf_pair A wl hk hk_ind (Ne.symm hmh)]
  simp_rw [hterm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h), ite_true]
  trans 1 + ∑ _m ∈ Finset.univ.erase h, arrayParamSq A wl μ_k
  · congr 1
    exact Finset.sum_congr rfl fun m hm ↦ ite_eq_right_iff.mpr
      fun habs ↦ absurd habs (Finset.mem_erase.mp hm).1
  · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ h), Finset.card_fin,
      nsmul_eq_mul]
    push_cast [Nat.cast_sub hM]; ring

/-- Exact expected wideband single-direction channel power gain when steering toward the largest
amplitude component `maxComponentIdx (fun m ↦ α m ω)`:
`harmonic M + arrayParamSq A wl μ_k * (M - harmonic M)`. -/
theorem integral_norm_sq_singleDirChannelResponse_eq {d N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) [NeZero M]
    {μ_k : Measure (EuclideanSpace ℝ (Fin d))} {α : Fin M → Ω → ℂ}
    {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)} {θ : Fin M → Ω → ℝ}
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) {f : ℝ} (hf : f ≠ 0)
    (hα : ∀ m, HasLaw (α m) stdComplexGaussianMeasure P) (hα_ind : iIndepFun α P)
    (hk : ∀ m, HasLaw (k m) μ_k P) (hk_ind : iIndepFun k P)
    (hθ : ∀ m, HasLaw (θ m) (uniformMeasure 0 (2 * Real.pi)) P) (hθ_ind : iIndepFun θ P)
    (hαk : IndepFun (fun ω m ↦ α m ω) (fun ω m ↦ k m ω) P)
    (hαkθ : IndepFun (fun ω ↦ (fun m ↦ α m ω, fun m ↦ k m ω)) (fun ω m ↦ θ m ω) P) :
    ∫ ω, ‖singleDirChannelResponse (fun m ↦ α m ω) (fun m ↦ k m ω)
        (fun m ↦ θ m ω / (2 * Real.pi * f)) A wl f (maxComponentIdx fun m ↦ α m ω)‖ ^ 2 ∂P =
      (harmonic M : ℝ) + arrayParamSq A wl μ_k * ((M : ℝ) - (harmonic M : ℝ)) := by
  let hω (ω : Ω) : Fin M := maxComponentIdx fun m ↦ α m ω
  have hα_am : AEMeasurable (fun ω m ↦ α m ω) P :=
    aemeasurable_pi_iff.mpr fun m ↦ (hα m).aemeasurable
  have hk_max : AEMeasurable (fun ω ↦ k (hω ω) ω) P := by
    have hm : Measurable fun p : (Fin M → ℂ) × (Fin M → EuclideanSpace ℝ (Fin d)) ↦
        p.2 (maxComponentIdx p.1) := by
      have heq : (fun p : (Fin M → ℂ) × (Fin M → EuclideanSpace ℝ (Fin d)) ↦
          p.2 (maxComponentIdx p.1)) =
          fun p ↦ ∑ h : Fin M, if maxComponentIdx p.1 = h then p.2 h else 0 := by
        ext p
        rw [Finset.sum_eq_single (maxComponentIdx p.1)
          (fun h _ hne ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hne)
          (fun habs ↦ absurd (Finset.mem_univ _) habs),
          ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun h _ ↦ Measurable.ite
        ((measurable_maxComponentIdx.comp measurable_fst) (measurableSet_singleton h))
        (measurable_pi_apply h |>.comp measurable_snd) measurable_const
    exact hm.comp_aemeasurable (hα_am.prodMk (aemeasurable_pi_iff.mpr fun m ↦ (hk m).aemeasurable))
  have hterm_int (m : Fin M) : Integrable (fun ω ↦
      ‖α m ω‖ ^ 2 * ‖componentArrayFactor A wl (k (hω ω) ω) (k m ω)‖ ^ 2) P := by
    refine (integrable_norm_sq_alpha' (hα m)).mono' (((hα m).aemeasurable.norm.pow_const 2).mul
      (((measurable_caf_pair A wl).comp_aemeasurable
        (hk_max.prodMk (hk m).aemeasurable)).norm.pow_const 2)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := norm_componentArrayFactor_le_one hN A wl (k (hω ω) ω) (k m ω)
    have hsq1 : ‖componentArrayFactor A wl (k (hω ω) ω) (k m ω)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (componentArrayFactor A wl (k (hω ω) ω) (k m ω))]
    exact mul_le_of_le_one_right (sq_nonneg _) hsq1
  let S_max (ω : Ω) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun m ↦ ‖α m ω‖ ^ 2
  let I_ind (h m : Fin M) (ω : Ω) : ℝ :=
    if hω ω = h then ‖α m ω‖ ^ 2 * ‖componentArrayFactor A wl (k h ω) (k m ω)‖ ^ 2 else 0
  let J_ind (h m : Fin M) (ω : Ω) : ℝ := if hω ω = h then ‖α m ω‖ ^ 2 else 0
  have hpoint (ω : Ω) : ∑ m : Fin M, ‖α m ω‖ ^ 2 *
      ‖componentArrayFactor A wl (k (hω ω) ω) (k m ω)‖ ^ 2 =
      S_max ω + ∑ h : Fin M, ∑ m ∈ Finset.univ.erase h, I_ind h m ω := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (hω ω)),
      componentArrayFactor_self hN, norm_one, one_pow, mul_one,
      show ‖α (hω ω) ω‖ ^ 2 = S_max ω from norm_sq_maxComponentIdx fun m ↦ α m ω]
    congr 1; symm; dsimp only [I_ind]
    rw [Finset.sum_eq_single (hω ω)
      (fun h _ hne ↦ Finset.sum_eq_zero fun m _ ↦
        ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hne)
      (fun habs ↦ absurd (Finset.mem_univ _) habs)]
    exact Finset.sum_congr rfl fun m _ ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot
  have hI_int (h m : Fin M) : Integrable (I_ind h m) P := by
    have hm1 : Measurable fun f : Fin M → ℂ ↦ if maxComponentIdx f = h then ‖f m‖ ^ 2 else 0 :=
      Measurable.ite (measurable_maxComponentIdx (measurableSet_singleton h))
        (by fun_prop) measurable_const
    have hae : AEStronglyMeasurable (I_ind h m) P := by
      have heq : I_ind h m = fun ω ↦
          (if hω ω = h then ‖α m ω‖ ^ 2 else 0) *
            ‖componentArrayFactor A wl (k h ω) (k m ω)‖ ^ 2 := by
        ext ω; dsimp [I_ind]; split_ifs <;> ring
      rw [heq]
      exact ((hm1.comp_aemeasurable hα_am).mul (((measurable_caf_pair A wl).comp_aemeasurable
        ((hk h).aemeasurable.prodMk (hk m).aemeasurable)).norm.pow_const 2)).aestronglyMeasurable
    refine (integrable_norm_sq_alpha' (hα m)).mono' hae (ae_of_all P fun ω ↦ ?_)
    dsimp [I_ind]; split_ifs
    · rw [abs_of_nonneg (by positivity)]
      have h1 := norm_componentArrayFactor_le_one hN A wl (k h ω) (k m ω)
      have hsq1 : ‖componentArrayFactor A wl (k h ω) (k m ω)‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (componentArrayFactor A wl (k h ω) (k m ω))]
      exact mul_le_of_le_one_right (sq_nonneg _) hsq1
    · simp
  have hJ_int (h m : Fin M) : Integrable (J_ind h m) P := by
    have hm1 : Measurable fun f : Fin M → ℂ ↦ if maxComponentIdx f = h then ‖f m‖ ^ 2 else 0 :=
      Measurable.ite (measurable_maxComponentIdx (measurableSet_singleton h))
        (by fun_prop) measurable_const
    refine (integrable_norm_sq_alpha' (hα m)).mono'
      (hm1.comp_aemeasurable hα_am).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    dsimp [J_ind]; split_ifs <;> simp
  have hI_eq (h m : Fin M) (hmh : m ≠ h) :
      ∫ ω, I_ind h m ω ∂P = (∫ ω, J_ind h m ω ∂P) * arrayParamSq A wl μ_k := by
    have heq : I_ind h m =
        fun ω ↦ J_ind h m ω * ‖componentArrayFactor A wl (k h ω) (k m ω)‖ ^ 2 := by
      ext ω; dsimp [I_ind, J_ind]; split_ifs <;> ring
    let g₁ : (Fin M → ℂ) → ℝ := fun f ↦ if maxComponentIdx f = h then ‖f m‖ ^ 2 else 0
    let g₂ : (Fin M → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun kv ↦ ‖componentArrayFactor A wl (kv h) (kv m)‖ ^ 2
    have hg₁ : Measurable g₁ :=
      Measurable.ite (measurable_maxComponentIdx (measurableSet_singleton h))
        (by fun_prop) measurable_const
    have hg₂ : Measurable g₂ :=
      (measurable_caf_apply A wl (measurable_pi_apply h)
        (measurable_pi_apply m)).norm.pow_const 2
    have hind : IndepFun (J_ind h m)
        (fun ω ↦ ‖componentArrayFactor A wl (k h ω) (k m ω)‖ ^ 2) P :=
      hαk.comp hg₁ hg₂
    rw [heq, hind.integral_fun_mul_eq_mul_integral (hJ_int h m).aestronglyMeasurable
        (((measurable_caf_pair A wl).comp_aemeasurable
          ((hk h).aemeasurable.prodMk (hk m).aemeasurable)).norm.pow_const 2).aestronglyMeasurable,
      integral_norm_sq_caf_pair A wl hk hk_ind hmh.symm]
  have hJ_sum (ω : Ω) :
      ∑ h : Fin M, ∑ m ∈ Finset.univ.erase h, J_ind h m ω =
        (∑ m : Fin M, ‖α m ω‖ ^ 2) - S_max ω := by
    dsimp only [J_ind]
    rw [Finset.sum_eq_single (hω ω)
      (fun h _ hne ↦ Finset.sum_eq_zero fun m _ ↦
        ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hne)
      (fun habs ↦ absurd (Finset.mem_univ _) habs)]
    have hsplit : S_max ω + ∑ m ∈ Finset.univ.erase (hω ω), ‖α m ω‖ ^ 2 =
        ∑ m : Fin M, ‖α m ω‖ ^ 2 := by
      simpa only [S_max, ← norm_sq_maxComponentIdx fun m ↦ α m ω] using
        Finset.add_sum_erase Finset.univ (fun m ↦ ‖α m ω‖ ^ 2) (Finset.mem_univ (hω ω))
    have hcongr : ∑ m ∈ Finset.univ.erase (hω ω), (if hω ω = hω ω then ‖α m ω‖ ^ 2 else 0) =
        ∑ m ∈ Finset.univ.erase (hω ω), ‖α m ω‖ ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot
    rw [hcongr]; linarith
  have hS_int : Integrable S_max P := integrable_finset_sup_norm_sq_stdComplexGaussian hα_ind hα
  rw [integral_norm_sq_singleDir_phase_split hN A wl hf maxComponentIdx measurable_maxComponentIdx
      hα (fun m ↦ (hk m).aemeasurable) hθ hθ_ind hαkθ,
    ← integral_finsetSum Finset.univ fun m _ ↦ hterm_int m]
  simp_rw [hpoint]
  rw [integral_add hS_int (integrable_finsetSum Finset.univ fun h _ ↦
      integrable_finsetSum (Finset.univ.erase h) fun m _ ↦ hI_int h m),
    integral_finsetSum Finset.univ fun h _ ↦
      integrable_finsetSum (Finset.univ.erase h) fun m _ ↦ hI_int h m]
  have hsum_I :
      ∑ h : Fin M, ∫ ω, ∑ m ∈ Finset.univ.erase h, I_ind h m ω ∂P =
        arrayParamSq A wl μ_k * ∫ ω, ((∑ m : Fin M, ‖α m ω‖ ^ 2) - S_max ω) ∂P := by
    trans ∑ h : Fin M, ∑ m ∈ Finset.univ.erase h, (∫ ω, J_ind h m ω ∂P) * arrayParamSq A wl μ_k
    · refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [integral_finsetSum (Finset.univ.erase h) fun m _ ↦ hI_int h m]
      exact Finset.sum_congr rfl fun m hm ↦ hI_eq h m (Finset.mem_erase.mp hm).1
    · simp_rw [← Finset.sum_mul, ← integral_finsetSum _ fun m _ ↦ hJ_int _ m,
        ← integral_finsetSum Finset.univ fun h _ ↦
          integrable_finsetSum (Finset.univ.erase h) fun m _ ↦ hJ_int h m]
      simp_rw [hJ_sum, mul_comm]
  rw [hsum_I]
  exact integral_max_add_rest_expMeasure hα_ind hα (arrayParamSq A wl μ_k)

end SingleDirChannelPower

section SingleDirAndMRCComparison

/-- Exact single-direction average-signal-to-average-noise ratio
`N * (harmonic M + q * (M - harmonic M)) / σ₀^2`. -/
def singleDirASANRExact (N M : ℕ) (σ₀ q : ℝ) : ℝ :=
  (N : ℝ) * ((harmonic M : ℝ) + q * ((M : ℝ) - (harmonic M : ℝ))) / σ₀ ^ 2

/-- Definitional expansion of `singleDirASANRExact`. -/
theorem singleDirASANRExact_def (N M : ℕ) (σ₀ q : ℝ) :
    singleDirASANRExact N M σ₀ q =
      (N : ℝ) * ((harmonic M : ℝ) + q * ((M : ℝ) - (harmonic M : ℝ))) / σ₀ ^ 2 := (rfl)

/-- Deterministic single-direction noise variance is constant `σ₀^2 / N` for any target
direction, including `k (maxComponentIdx α)`. -/
theorem singleDirNoiseVariance_maxIdx_const {d N M : ℕ} [NeZero M] (hN : 0 < N)
    (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl σ₀ : ℝ) :
    singleDirNoiseVariance (singleDirWeight (k (maxComponentIdx α)) A wl) σ₀ = σ₀ ^ 2 / N :=
  singleDirNoiseVariance_eq hN (k (maxComponentIdx α)) A wl σ₀

/-- Expected single-direction noise variance for random target path `maxComponentIdx α` equals
`σ₀^2 / N`. -/
theorem integral_singleDirNoiseVariance_maxIdx {d N M : ℕ} [NeZero M] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N)
    (α : Fin M → Ω → ℂ) (k : Fin M → Ω → EuclideanSpace ℝ (Fin d))
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl σ₀ : ℝ) :
    ∫ ω, singleDirNoiseVariance
        (singleDirWeight (k (maxComponentIdx fun m ↦ α m ω) ω) A wl) σ₀ ∂P = σ₀ ^ 2 / N := by
  simp_rw [fun ω ↦ singleDirNoiseVariance_eq hN (k (maxComponentIdx fun m ↦ α m ω) ω) A wl σ₀]
  simp [measureReal_def]

/-- Exact single-direction ASANR ratio of expected wideband channel power to expected noise
variance equals `singleDirASANRExact N M σ₀ (arrayParamSq A wl μ_k)`. -/
theorem singleDirASANRExact_eq_ratio {d N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hN : 0 < N) [NeZero M]
    {μ_k : Measure (EuclideanSpace ℝ (Fin d))} {α : Fin M → Ω → ℂ}
    {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)} {θ : Fin M → Ω → ℝ}
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) {f σ₀ : ℝ} (hf : f ≠ 0) (hσ : 0 < σ₀)
    (hα : ∀ m, HasLaw (α m) stdComplexGaussianMeasure P) (hα_ind : iIndepFun α P)
    (hk : ∀ m, HasLaw (k m) μ_k P) (hk_ind : iIndepFun k P)
    (hθ : ∀ m, HasLaw (θ m) (uniformMeasure 0 (2 * Real.pi)) P) (hθ_ind : iIndepFun θ P)
    (hαk : IndepFun (fun ω m ↦ α m ω) (fun ω m ↦ k m ω) P)
    (hαkθ : IndepFun (fun ω ↦ (fun m ↦ α m ω, fun m ↦ k m ω)) (fun ω m ↦ θ m ω) P) :
    (∫ ω, ‖singleDirChannelResponse (fun m ↦ α m ω) (fun m ↦ k m ω)
          (fun m ↦ θ m ω / (2 * Real.pi * f)) A wl f
          (maxComponentIdx fun m ↦ α m ω)‖ ^ 2 ∂P) /
        (∫ ω, singleDirNoiseVariance
          (singleDirWeight (k (maxComponentIdx fun m ↦ α m ω) ω) A wl) σ₀ ∂P) =
      singleDirASANRExact N M σ₀ (arrayParamSq A wl μ_k) := by
  rw [integral_norm_sq_singleDirChannelResponse_eq hN A wl hf hα hα_ind hk hk_ind hθ hθ_ind
      hαk hαkθ, integral_singleDirNoiseVariance_maxIdx hN, singleDirASANRExact_def]
  field_simp [Nat.cast_ne_zero.mpr hN.ne', hσ.ne']

/-- Exact quotient comparing the single-direction ASANR (largest-component steering) directly
against the wideband MRC ASANR `mrcASANR_eq_ratio` on the same multipath channel. -/
theorem singleDirASANRExact_div_mrcASANR_eq_ratio {d N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) [NeZero M]
    {μ_k : Measure (EuclideanSpace ℝ (Fin d))} {α : Fin M → Ω → ℂ}
    {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)} {θ : Fin M → Ω → ℝ}
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) {f σ₀ : ℝ} (hf : f ≠ 0) (hσ : 0 < σ₀)
    (hα : ∀ m, HasLaw (α m) stdComplexGaussianMeasure P) (hα_ind : iIndepFun α P)
    (hk : ∀ m, HasLaw (k m) μ_k P) (hk_ind : iIndepFun k P)
    (hθ : ∀ m, HasLaw (θ m) (uniformMeasure 0 (2 * Real.pi)) P) (hθ_ind : iIndepFun θ P)
    (hαk : IndepFun (fun ω m ↦ α m ω) (fun ω m ↦ k m ω) P)
    (hαkθ : IndepFun (fun ω ↦ (fun m ↦ α m ω, fun m ↦ k m ω)) (fun ω m ↦ θ m ω) P) :
    ((∫ ω, ‖singleDirChannelResponse (fun m ↦ α m ω) (fun m ↦ k m ω)
          (fun m ↦ θ m ω / (2 * Real.pi * f)) A wl f
          (maxComponentIdx fun m ↦ α m ω)‖ ^ 2 ∂P) /
        (∫ ω, singleDirNoiseVariance
          (singleDirWeight (k (maxComponentIdx fun m ↦ α m ω) ω) A wl) σ₀ ∂P)) /
      ((∫ ω, ‖combinedChannelResponse (fun m ↦ α m ω) (fun m ↦ k m ω)
          (fun m ↦ θ m ω / (2 * Real.pi * f)) A wl f‖ ^ 2 ∂P) /
        (∫ ω, mrcNoiseVariance (mrcWeight (fun m ↦ α m ω) (fun m ↦ k m ω) A wl) σ₀ ∂P)) =
      ((harmonic M : ℝ) + arrayParamSq A wl μ_k * ((M : ℝ) - (harmonic M : ℝ))) /
        (2 + ((M : ℝ) - 1) * arrayParamSq A wl μ_k) := by
  have hM : 1 ≤ M := NeZero.one_le
  rw [singleDirASANRExact_eq_ratio hN A wl hf hσ hα hα_ind hk hk_ind hθ hθ_ind hαk hαkθ,
    mrcASANR_eq_ratio hN hM A wl hf hσ hα hα_ind hk hk_ind hθ hθ_ind hαk hαkθ,
    singleDirASANRExact_def, mrcASANR_def]
  have hq : 0 ≤ arrayParamSq A wl μ_k := arrayParamSq_nonneg A wl μ_k
  have hM1 : (0 : ℝ) ≤ (M : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hM)
  have hden : 2 + ((M : ℝ) - 1) * arrayParamSq A wl μ_k ≠ 0 := by positivity
  field_simp [Nat.cast_ne_zero.mpr hN.ne', hσ.ne', hden]

/-- Quotient comparing the approximated single-direction ASANR `singleDirASANRApprox` against the
actual wideband MRC ASANR `(∫ ‖H(f)‖^2) / (∫ σ_n^2)`. -/
theorem singleDirASANRApprox_div_mrcASANR_eq_ratio {d N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) (hM : 1 ≤ M)
    {μ_k : Measure (EuclideanSpace ℝ (Fin d))} {α : Fin M → Ω → ℂ}
    {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)} {θ : Fin M → Ω → ℝ}
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) {f σ₀ : ℝ} (hf : f ≠ 0) (hσ : 0 < σ₀)
    (hα : ∀ m, HasLaw (α m) stdComplexGaussianMeasure P) (hα_ind : iIndepFun α P)
    (hk : ∀ m, HasLaw (k m) μ_k P) (hk_ind : iIndepFun k P)
    (hθ : ∀ m, HasLaw (θ m) (uniformMeasure 0 (2 * Real.pi)) P) (hθ_ind : iIndepFun θ P)
    (hαk : IndepFun (fun ω m ↦ α m ω) (fun ω m ↦ k m ω) P)
    (hαkθ : IndepFun (fun ω ↦ (fun m ↦ α m ω, fun m ↦ k m ω)) (fun ω m ↦ θ m ω) P) :
    singleDirASANRApprox N M σ₀ (arrayParamSq A wl μ_k) /
        ((∫ ω, ‖combinedChannelResponse (fun m ↦ α m ω) (fun m ↦ k m ω)
            (fun m ↦ θ m ω / (2 * Real.pi * f)) A wl f‖ ^ 2 ∂P) /
          (∫ ω, mrcNoiseVariance (mrcWeight (fun m ↦ α m ω) (fun m ↦ k m ω) A wl) σ₀ ∂P)) =
      (Real.log M + Real.eulerMascheroniConstant +
          ((M : ℝ) - 1) * arrayParamSq A wl μ_k) /
        (2 + ((M : ℝ) - 1) * arrayParamSq A wl μ_k) := by
  rw [mrcASANR_eq_ratio hN hM A wl hf hσ hα hα_ind hk hk_ind hθ hθ_ind hαk hαkθ]
  exact singleDirASANRApprox_div_mrcASANR_eq hN hM hσ (arrayParamSq_nonneg A wl μ_k)

/-- Asymptotic convergence `→ 1` of the approximated single-direction-to-MRC ASANR quotient
for any array configuration with `0 < arrayParamSq A wl μ_k`. -/
theorem tendsto_singleDirASANRApprox_div_mrc_of_array {d N : ℕ} (hN : 0 < N)
    {μ_k : Measure (EuclideanSpace ℝ (Fin d))}
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl σ₀ : ℝ) (hσ : 0 < σ₀)
    (hq : 0 < arrayParamSq A wl μ_k) :
    Tendsto (fun M : ℕ ↦ singleDirASANRApprox N M σ₀ (arrayParamSq A wl μ_k) /
        mrcASANR N M σ₀ (arrayParamSq A wl μ_k)) atTop (𝓝 1) := by
  refine (tendsto_singleDirASANRApprox_div_mrc hq).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  exact (singleDirASANRApprox_div_mrcASANR_eq hN hM hσ hq.le).symm

/-- For any family of wideband multipath channels indexed by `M` on a fixed array geometry with
`0 < arrayParamSq A wl μ_k`, the ratio of single-direction ASANR to MRC ASANR converges to `1`. -/
theorem tendsto_singleDirASANR_channel_ratio {d N : ℕ} (hN : 0 < N)
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl f σ₀ : ℝ) (hf : f ≠ 0) (hσ : 0 < σ₀)
    {μ_k : Measure (EuclideanSpace ℝ (Fin d))} (hq : 0 < arrayParamSq A wl μ_k)
    (Ω : ℕ → Type*) [∀ M, MeasurableSpace (Ω M)] (P : ∀ M, Measure (Ω M))
    [∀ M, IsProbabilityMeasure (P M)] (α : ∀ M, Fin M → Ω M → ℂ)
    (k : ∀ M, Fin M → Ω M → EuclideanSpace ℝ (Fin d)) (θ : ∀ M, Fin M → Ω M → ℝ)
    (hα : ∀ M m, HasLaw (α M m) stdComplexGaussianMeasure (P M))
    (hα_ind : ∀ M, iIndepFun (α M) (P M))
    (hk : ∀ M m, HasLaw (k M m) μ_k (P M)) (hk_ind : ∀ M, iIndepFun (k M) (P M))
    (hθ : ∀ M m, HasLaw (θ M m) (uniformMeasure 0 (2 * Real.pi)) (P M))
    (hθ_ind : ∀ M, iIndepFun (θ M) (P M))
    (hαk : ∀ M, IndepFun (fun ω m ↦ α M m ω) (fun ω m ↦ k M m ω) (P M))
    (hαkθ : ∀ M, IndepFun (fun ω ↦ (fun m ↦ α M m ω, fun m ↦ k M m ω))
      (fun ω m ↦ θ M m ω) (P M)) :
    Tendsto (fun M : ℕ ↦
        if hM : 0 < M then
          let _ : NeZero M := ⟨hM.ne'⟩
          ((∫ ω, ‖singleDirChannelResponse (fun m ↦ α M m ω) (fun m ↦ k M m ω)
                (fun m ↦ θ M m ω / (2 * Real.pi * f)) A wl f
                (maxComponentIdx fun m ↦ α M m ω)‖ ^ 2 ∂(P M)) /
              (∫ ω, singleDirNoiseVariance
                (singleDirWeight (k M (maxComponentIdx fun m ↦ α M m ω) ω) A wl) σ₀ ∂(P M))) /
            ((∫ ω, ‖combinedChannelResponse (fun m ↦ α M m ω) (fun m ↦ k M m ω)
                (fun m ↦ θ M m ω / (2 * Real.pi * f)) A wl f‖ ^ 2 ∂(P M)) /
              (∫ ω, mrcNoiseVariance (mrcWeight (fun m ↦ α M m ω) (fun m ↦ k M m ω) A wl) σ₀
                ∂(P M)))
        else 0) atTop (𝓝 1) := by
  refine (tendsto_singleDirASANR_exact_div_mrc hq).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hpos : 0 < M := hM
  simp only [hpos, ↓reduceDIte]
  let _ : NeZero M := ⟨hpos.ne'⟩
  exact (singleDirASANRExact_div_mrcASANR_eq_ratio hN A wl hf hσ (hα M) (hα_ind M)
    (hk M) (hk_ind M) (hθ M) (hθ_ind M) (hαk M) (hαkθ M)).symm

/-- Simultaneous non-vacuity witness instantiating both single-direction and wideband MRC ASANR
formulas on the concrete `N = 2`, `M = 2`, `d = 3`, `wl = 1`, `σ₀ = 1` product model. -/
theorem joint_singleDir_and_wideband_mrc_witness :
    let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let A : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![0, WithLp.toLp 2 ![Real.pi, 0, 0]]
    let μ_k : Measure (EuclideanSpace ℝ (Fin 3)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac e₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac e₂
    let μ_θ : Measure ℝ := uniformMeasure 0 (2 * Real.pi)
    let Ω := (Fin 2 → ℂ) × (Fin 2 → EuclideanSpace ℝ (Fin 3)) × (Fin 2 → ℝ)
    let P : Measure Ω :=
      (Measure.pi fun _ ↦ stdComplexGaussianMeasure).prod
        ((Measure.pi fun _ ↦ μ_k).prod (Measure.pi fun _ ↦ μ_θ))
    let α : Fin 2 → Ω → ℂ := fun m ω ↦ ω.1 m
    let k : Fin 2 → Ω → EuclideanSpace ℝ (Fin 3) := fun m ω ↦ ω.2.1 m
    let θ : Fin 2 → Ω → ℝ := fun m ω ↦ ω.2.2 m
    0 < arrayParamSq A 1 μ_k ∧ arrayParamSq A 1 μ_k = 1 / 2 ∧
      (∫ ω, ‖singleDirChannelResponse (fun m ↦ α m ω) (fun m ↦ k m ω)
        (fun m ↦ θ m ω / (2 * Real.pi)) A 1 1 (maxComponentIdx fun m ↦ α m ω)‖ ^ 2 ∂P) =
        7 / 4 ∧
      (∫ ω, singleDirNoiseVariance
        (singleDirWeight (k (maxComponentIdx fun m ↦ α m ω) ω) A 1) 1 ∂P) = 1 / 2 ∧
      ((∫ ω, ‖singleDirChannelResponse (fun m ↦ α m ω) (fun m ↦ k m ω)
          (fun m ↦ θ m ω / (2 * Real.pi)) A 1 1
          (maxComponentIdx fun m ↦ α m ω)‖ ^ 2 ∂P) /
        (∫ ω, singleDirNoiseVariance
          (singleDirWeight (k (maxComponentIdx fun m ↦ α m ω) ω) A 1) 1 ∂P)) /
        ((∫ ω, ‖combinedChannelResponse (fun m ↦ α m ω) (fun m ↦ k m ω)
            (fun m ↦ θ m ω / (2 * Real.pi)) A 1 1‖ ^ 2 ∂P) /
          (∫ ω, mrcNoiseVariance (mrcWeight (fun m ↦ α m ω) (fun m ↦ k m ω) A 1) 1 ∂P)) =
        7 / 10 := by
  intro e₁ e₂ A μ_k μ_θ Ω P α k θ
  obtain ⟨hμk, hμθ, hP, hα, hα_ind, hk, hk_ind, hθ, hθ_ind, hαk, hαkθ, hpos, har, hmrc_sig,
    hmrc_noise, _⟩ := joint_wideband_mrc_model_witness
  let _ := hμk; let _ := hμθ; let _ := hP
  have hsig : ∫ ω, ‖singleDirChannelResponse (fun m ↦ α m ω) (fun m ↦ k m ω)
      (fun m ↦ θ m ω / (2 * Real.pi)) A 1 1 (maxComponentIdx fun m ↦ α m ω)‖ ^ 2 ∂P = 7 / 4 := by
    have h1 := integral_norm_sq_singleDirChannelResponse_eq (by norm_num) A 1
      (f := 1) one_ne_zero hα hα_ind hk hk_ind hθ hθ_ind hαk hαkθ
    have hh2 : (harmonic 2 : ℝ) = 3 / 2 := by
      simp [harmonic, Finset.sum_range_succ]; norm_num
    simp only [mul_one] at h1
    rw [h1, har, hh2]; norm_num
  have hnoise : ∫ ω, singleDirNoiseVariance
      (singleDirWeight (k (maxComponentIdx fun m ↦ α m ω) ω) A 1) 1 ∂P = 1 / 2 := by
    rw [integral_singleDirNoiseVariance_maxIdx (by norm_num)]; norm_num
  refine ⟨hpos, har, hsig, hnoise, ?_⟩
  rw [hsig, hnoise, hmrc_sig, hmrc_noise]; norm_num

end SingleDirAndMRCComparison

end Papers.arxiv_2309_02824

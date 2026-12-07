module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kern, Leonard Pleschberger,
   "Parabolic Fractal Geometry of Stable L\'evy Processes with Drift", arXiv:2312.13800,
   https://arxiv.org/abs/2312.13800, DOI: https://doi.org/10.4171/jfg/152. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13800.RangeUpperBound
public import PaperLib.MeasureTheory.Geometric.ParabolicHausdorff.Frostman
public import PaperLib.MeasureTheory.Geometric.RieszCapacity

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.MeasurableSpace.Analytic

/-!
# Range Dimension Lower Bounds and Exact Formulas (`arXiv:2312.13800`, Section 6)

This module completes the formalization of Section 6 of Kern–Pleschberger (`arXiv:2312.13800v2`)
under standard Lean axioms. Re-exporting the random-cover upper bounds from
`Papers.arxiv_2312_13800.RangeUpperBound`, it establishes the energy-method lower bounds and
exact almost-sure Hausdorff dimension formulas for the drifted range
`rangeOn (fun t ↦ X t ω + f t) T` of an isotropic `α`-stable Lévy process `X` in `ℝ^d`
(`0 < α ≤ 2`).

## Proof architecture

1. **Difference-kernel conversion (`rangeDiffKernel`, `lemma_converted_kernel_range`)**: pushing a
   Borel probability measure `μ` supported on `graphOn f T` forward along `(t, x) ↦ X_t(ω) + x`
   yields a random Borel probability measure supported on the Suslin set
   `rangeOn (fun t ↦ X t ω + f t) T` whose expected Riesz `β`-energy is bounded by the
   deterministic difference-kernel energy `diffKernelEnergy μ (rangeDiffKernel P X β)` via
   Tonelli's theorem and stationary increments.
2. **A priori difference-kernel estimates (`lemma_kernel_estimate_range`)**: self-similarity
   `X_{|τ|} =ᵈ |τ|^{1/α} X_1`, radial monotonicity, negative moments of order `0 < β < d`, and
   Blumenthal–Getoor tail bounds yield `rangeDiffKernel P X β (τ, δ) ≲ |τ|^{-β/α}` and, on the
   space-dominated region `|τ| ≤ ‖δ‖^α`, `rangeDiffKernel P X β (τ, δ) ≲ ‖δ‖^{-β}`.
3. **Parabolic Frostman synthesis (`thm_range_lower_bound`)**: decomposing `T` into unit time
   slices `T ∩ [m, m + 1)`, applying the parabolic Frostman lemma on `graphOn f (T ∩ [m, m + 1))`
   at exponent `g < φ_α`, and summing over anisotropic dyadic shells shows finite difference-kernel
   energy for every rational `β < (min α 1 · φ_α) ⊓ d`, proving the almost-sure lower bound across
   `α ∈ (0, 2]` and combining with `thm_range_upper_bound` for exact almost-sure equality.

## Main declarations

- `Papers.arxiv_2312_13800.rangeDiffKernel`, `Papers.arxiv_2312_13800.rangeDiffKernel_def`,
  `Papers.arxiv_2312_13800.rangeDiffKernel_apply`: difference kernel
  `κ^β(t, x) = 𝔼[‖sign(t) • X_{|t|} + x‖^{-β}]`.
- `Papers.arxiv_2312_13800.expected_rieszEnergy_map_le_diffKernelEnergy`,
  `Papers.arxiv_2312_13800.lemma_converted_kernel_range`,
  `Papers.arxiv_2312_13800.rieszCapacity_rangeOn_pos_ae_of_diffKernelEnergyCapacity_pos`:
  expected Riesz energy conversion and positive capacity / dimension transfer.
- `Papers.arxiv_2312_13800.lemma_kernel_estimate_range`: two-regime upper bounds on
  `rangeDiffKernel` for `0 < β < d`.
- `Papers.arxiv_2312_13800.thm_range_lower_bound`,
  `Papers.arxiv_2312_13800.thm_range_lower_bound_le_one`,
  `Papers.arxiv_2312_13800.thm_range_lower_bound_one_le`,
  `Papers.arxiv_2312_13800.thm_range_lower_bound_toReal`,
  `Papers.arxiv_2312_13800.thm_range_lower_bound_toReal_le_one`,
  `Papers.arxiv_2312_13800.thm_range_lower_bound_toReal_one_le`: extended-real and `.toReal`
  almost-sure lower bounds on `dimH (rangeOn (fun t ↦ X t ω + f t) T)`.
- `Papers.arxiv_2312_13800.thm_range_dim_eq`,
  `Papers.arxiv_2312_13800.thm_range_dim_toReal_eq`,
  `Papers.arxiv_2312_13800.canonicalStableProcess_rangeOn_bounds_witness`: combined exact range
  dimension identities and intended-domain non-vacuity witness on `canonicalStableProcess d α`.

## Source correspondence

- `\label{thm:Range_dim_X+f_leq_dim_f}`: re-exported from
  `Papers.arxiv_2312_13800.RangeUpperBound`.
- `\label{le:converted_kernel_2}`: `Papers.arxiv_2312_13800.rangeDiffKernel`,
  `Papers.arxiv_2312_13800.expected_rieszEnergy_map_le_diffKernelEnergy`,
  `Papers.arxiv_2312_13800.lemma_converted_kernel_range`,
  `Papers.arxiv_2312_13800.rieszCapacity_rangeOn_pos_ae_of_diffKernelEnergyCapacity_pos`.
- `\label{le:kernel_estimate_2}`: `Papers.arxiv_2312_13800.lemma_kernel_estimate_range`.
- `\label{thm:Main_Theorem_Hausdorff_Range}`, `\label{eq:range_lower_bound}`:
  `Papers.arxiv_2312_13800.thm_range_lower_bound`,
  `Papers.arxiv_2312_13800.thm_range_lower_bound_le_one`,
  `Papers.arxiv_2312_13800.thm_range_lower_bound_one_le`,
  `Papers.arxiv_2312_13800.thm_range_lower_bound_toReal`,
  `Papers.arxiv_2312_13800.thm_range_lower_bound_toReal_le_one`,
  `Papers.arxiv_2312_13800.thm_range_lower_bound_toReal_one_le`,
  `Papers.arxiv_2312_13800.thm_range_dim_eq`,
  `Papers.arxiv_2312_13800.thm_range_dim_toReal_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_13800

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Difference-Kernel Conversion for the Range -/

/-- The converted range difference kernel
`κ^β(t, x) = 𝔼[‖sign(t) • X_{|t|} + x‖^{-β}]` associated with an `ℝ^d`-valued process `X`. -/
noncomputable def rangeDiffKernel {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ∫⁻ ω, edist (Real.sign p.fst • X |p.fst| ω + p.snd) 0 ^ (-β) ∂P

/-- Definitional unfolding of `rangeDiffKernel`. -/
theorem rangeDiffKernel_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    rangeDiffKernel P X β p =
      ∫⁻ ω, edist (Real.sign p.fst • X |p.fst| ω + p.snd) 0 ^ (-β) ∂P := by
  rw [rangeDiffKernel]

@[simp]
theorem rangeDiffKernel_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (τ : ℝ) (δ : EuclideanSpace ℝ (Fin d)) :
    rangeDiffKernel P X β (WithLp.toLp 2 (τ, δ)) =
      ∫⁻ ω, edist (Real.sign τ • X |τ| ω + δ) 0 ^ (-β) ∂P := by
  rw [rangeDiffKernel]; simp

private lemma lintegral_increment_edist_eq_rangeDiffKernel {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (β : ℝ)
    {p q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} (hp : 0 ≤ p.fst) (hq : 0 ≤ q.fst) :
    (∫⁻ ω, edist (X p.fst ω + p.snd) (X q.fst ω + q.snd) ^ (-β) ∂P) =
      rangeDiffKernel P X β (p - q) := by
  have hm_k (δ : EuclideanSpace ℝ (Fin d)) :
      Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ edist (y + δ) 0 ^ (-β)) :=
    ((measurable_id.add measurable_const).edist measurable_const).pow_const _
  have hed : ∀ ω, edist (X p.fst ω + p.snd) (X q.fst ω + q.snd) =
      edist ((X p.fst ω - X q.fst ω) + (p - q).snd) 0 := fun ω ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_zero_right, WithLp.sub_snd]
    congr 2; abel
  simp_rw [hed, rangeDiffKernel_def, WithLp.sub_fst]
  rcases lt_trichotomy p.fst q.fst with hlt | heq | hgt
  · have hneg : p.fst - q.fst < 0 := sub_neg.mpr hlt
    have habs : |p.fst - q.fst| = q.fst - p.fst := by rw [abs_of_neg hneg]; ring
    have hm1 : Measurable (fun ω ↦ X q.fst ω - X p.fst ω) :=
      (hX.isLevyProcess.measurable_eval hq).sub (hX.isLevyProcess.measurable_eval hp)
    have hm2 : Measurable (X (q.fst - p.fst)) :=
      hX.isLevyProcess.measurable_eval (sub_nonneg.mpr hlt.le)
    have hmap : P.map (fun ω ↦ X p.fst ω - X q.fst ω) =
        P.map (fun ω ↦ -X (q.fst - p.fst) ω) :=
      calc P.map (fun ω ↦ X p.fst ω - X q.fst ω)
          = (P.map (fun ω ↦ X q.fst ω - X p.fst ω)).map Neg.neg := by
            rw [Measure.map_map measurable_neg hm1]; congr 1; ext ω; simp
        _ = (P.map (X (q.fst - p.fst))).map Neg.neg := by
            rw [hX.isLevyProcess.map_sub_eq hp hlt.le]
        _ = P.map (fun ω ↦ -X (q.fst - p.fst) ω) := by
            rw [Measure.map_map measurable_neg hm2]; rfl
    have hm_sub : Measurable (fun ω ↦ X p.fst ω - X q.fst ω) :=
      (hX.isLevyProcess.measurable_eval hp).sub (hX.isLevyProcess.measurable_eval hq)
    have hm_neg : Measurable (fun ω ↦ -X (q.fst - p.fst) ω) := hm2.neg
    have hl1 := lintegral_map (μ := P) (hm_k (p - q).snd) hm_sub
    have hl2 := lintegral_map (μ := P) (hm_k (p - q).snd) hm_neg
    rw [← hl1, hmap, hl2, Real.sign_of_neg hneg, habs]
    simp
  · simp [heq]
  · have hpos : 0 < p.fst - q.fst := sub_pos.mpr hgt
    have hm_sub : Measurable (fun ω ↦ X p.fst ω - X q.fst ω) :=
      (hX.isLevyProcess.measurable_eval hp).sub (hX.isLevyProcess.measurable_eval hq)
    have hl1 := lintegral_map (μ := P) (hm_k (p - q).snd) hm_sub
    have hl2 := lintegral_map (μ := P) (hm_k (p - q).snd)
      (hX.isLevyProcess.measurable_eval (sub_nonneg.mpr hgt.le))
    rw [← hl1, hX.isLevyProcess.map_sub_eq hq hgt.le, hl2, Real.sign_of_pos hpos, abs_of_pos hpos]
    simp

/-- Pushing a Borel probability measure `μ` supported on `graphOn f T` forward along
`p ↦ X p.fst ω + p.snd` yields a Borel probability measure supported on
`rangeOn (fun t ↦ X t ω + f t) T` whose expected Riesz `β`-energy is at most
`diffKernelEnergy μ (rangeDiffKernel P X β)`. -/
theorem expected_rieszEnergy_map_le_diffKernelEnergy {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C β : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    {μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure μ]
    (hμ : μ (graphOn f T)ᶜ = 0) :
    (∀ ω : Ω, IsProbabilityMeasure (μ.map (fun p ↦ X p.fst ω + p.snd)) ∧
      (μ.map (fun p ↦ X p.fst ω + p.snd)) (rangeOn (fun t ↦ X t ω + f t) T)ᶜ = 0) ∧
    ∫⁻ ω, rieszKernelEnergy (μ.map (fun p ↦ X p.fst ω + p.snd)) β ∂P ≤
      diffKernelEnergy μ (rangeDiffKernel P X β) := by
  have : IsProbabilityMeasure P := hX.isLevyProcess.isProbabilityMeasure
  let Φ : Ω → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun ω p ↦ X p.fst ω + p.snd
  let Φ₀ : Ω → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun ω p ↦ X (max p.fst 0) ω + p.snd
  have hΦ₀_joint : Measurable (Function.uncurry Φ₀) :=
    (hX.measurable_uncurry.comp
      (((WithLp.continuous_fst 2 ℝ _).measurable.comp measurable_snd).prodMk measurable_fst)).add
      ((WithLp.continuous_snd 2 ℝ _).measurable.comp measurable_snd)
  have hΦ₀_meas : ∀ ω, Measurable (Φ₀ ω) := fun ω ↦
    hΦ₀_joint.comp (measurable_const.prodMk measurable_id)
  have hG_ae : ∀ᵐ p ∂μ, p ∈ graphOn f T := ae_iff.mpr hμ
  have hmap_eq : ∀ ω, μ.map (Φ ω) = μ.map (Φ₀ ω) := fun ω ↦
    Measure.map_congr (hG_ae.mono fun p hp ↦ by
      simp [Φ, Φ₀, max_eq_left (hT0 (mem_graphOn_iff.mp hp).1)])
  refine ⟨fun ω ↦ ?_, ?_⟩
  · have hprob : IsProbabilityMeasure (μ.map (Φ ω)) := by
      rw [hmap_eq ω]
      exact (Measure.isProbabilityMeasure_map_iff (hΦ₀_meas ω).aemeasurable).mpr inferInstance
    refine ⟨hprob, ?_⟩
    rw [hmap_eq ω]
    let Rω := rangeOn (fun t ↦ X t ω + f t) T
    obtain ⟨S, hSRc, hSm, hSae⟩ :=
      ((analyticSet_rangeOn_add_path hX hf hT hT0 ω).nullMeasurableSet
        (μ.map (Φ₀ ω))).compl.exists_measurable_subset_ae_eq
    have hpre_sub : (Φ₀ ω) ⁻¹' S ⊆ (graphOn f T)ᶜ := by
      intro p hpS hpG
      obtain ⟨ht, hsnd⟩ := mem_graphOn_iff.mp hpG
      exact hSRc hpS (mem_rangeOn_iff.mpr ⟨p.fst, ht, by simp [Φ₀, max_eq_left (hT0 ht), hsnd]⟩)
    refine le_bot_iff.mp ?_
    calc (μ.map (Φ₀ ω)) Rωᶜ ≤ (μ.map (Φ₀ ω)) S := (measure_congr hSae).symm.le
      _ = μ ((Φ₀ ω) ⁻¹' S) := Measure.map_apply (hΦ₀_meas ω) hSm
      _ ≤ μ (graphOn f T)ᶜ := measure_mono hpre_sub
      _ = 0 := hμ
  · let Kpull : Ω → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) →
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
      fun ω p q ↦ edist (Φ₀ ω p) (Φ₀ ω q) ^ (-β)
    have hK_meas : Measurable (fun r : Ω × (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ×
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) ↦ Kpull r.1 r.2.1 r.2.2) :=
      ((hΦ₀_joint.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).edist
        (hΦ₀_joint.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).pow_const _
    have hle_pt : ∀ ω, rieszKernelEnergy (μ.map (Φ ω)) β ≤
        ∫⁻ p, ∫⁻ q, Kpull ω p q ∂μ ∂μ := fun ω ↦ by
      rw [hmap_eq ω, rieszKernelEnergy_def]
      exact kernelEnergy_map_le (hΦ₀_meas ω).aemeasurable (rieszEnergyKernel β)
    have hswap1 : (∫⁻ ω, ∫⁻ p, ∫⁻ q, Kpull ω p q ∂μ ∂μ ∂P) =
        ∫⁻ p, ∫⁻ ω, ∫⁻ q, Kpull ω p q ∂μ ∂P ∂μ :=
      lintegral_lintegral_swap ((Measurable.lintegral_prod_right'
        (hK_meas.comp (measurable_fst.fst.prodMk
          (measurable_fst.snd.prodMk measurable_snd)))).aemeasurable)
    have hswap2 : ∀ p, (∫⁻ ω, ∫⁻ q, Kpull ω p q ∂μ ∂P) =
        ∫⁻ q, ∫⁻ ω, Kpull ω p q ∂P ∂μ := fun p ↦
      lintegral_lintegral_swap
        (hK_meas.comp (measurable_fst.prodMk ((measurable_const (a := p)).prodMk measurable_snd))
          |>.aemeasurable)
    calc ∫⁻ ω, rieszKernelEnergy (μ.map (Φ ω)) β ∂P
        ≤ ∫⁻ ω, ∫⁻ p, ∫⁻ q, Kpull ω p q ∂μ ∂μ ∂P := lintegral_mono hle_pt
      _ = ∫⁻ p, ∫⁻ q, ∫⁻ ω, Kpull ω p q ∂P ∂μ ∂μ := by
          rw [hswap1]; exact lintegral_congr hswap2
      _ = ∫⁻ p, ∫⁻ q, rangeDiffKernel P X β (p - q) ∂μ ∂μ := by
          refine lintegral_congr_ae (hG_ae.mono fun p hp ↦ ?_)
          refine lintegral_congr_ae (hG_ae.mono fun q hq ↦ ?_)
          have hp0 : 0 ≤ p.fst := hT0 (mem_graphOn_iff.mp hp).1
          have hq0 : 0 ≤ q.fst := hT0 (mem_graphOn_iff.mp hq).1
          simpa [Kpull, Φ₀, max_eq_left hp0, max_eq_left hq0] using
            lintegral_increment_edist_eq_rangeDiffKernel hX β hp0 hq0
      _ = diffKernelEnergy μ (rangeDiffKernel P X β) := rfl

/-- If `T ⊆ [0, ∞)` is Borel, `f` is Borel measurable, and `μ` is a Borel probability measure
supported on `graphOn f T` with `diffKernelEnergy μ (rangeDiffKernel P X β) < ⊤`, then almost
surely `0 < rieszCapacity β (rangeOn (fun t ↦ X t ω + f t) T)` and
`ENNReal.ofReal β ≤ dimH (rangeOn (fun t ↦ X t ω + f t) T)`. -/
theorem lemma_converted_kernel_range {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C β : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    {μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure μ]
    (hμ : μ (graphOn f T)ᶜ = 0) (hE : diffKernelEnergy μ (rangeDiffKernel P X β) < ⊤) :
    (∀ᵐ ω ∂P, 0 < rieszCapacity β (rangeOn (fun t ↦ X t ω + f t) T)) ∧
    (∀ᵐ ω ∂P, ENNReal.ofReal β ≤ dimH (rangeOn (fun t ↦ X t ω + f t) T)) := by
  have : IsProbabilityMeasure P := hX.isLevyProcess.isProbabilityMeasure
  obtain ⟨hsupp, hE_exp⟩ := expected_rieszEnergy_map_le_diffKernelEnergy hX hf hT hT0 hμ
  let Φ₀ : Ω → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun ω p ↦ X (max p.fst 0) ω + p.snd
  have hΦ₀_joint : Measurable (Function.uncurry Φ₀) :=
    (hX.measurable_uncurry.comp
      (((WithLp.continuous_fst 2 ℝ _).measurable.comp measurable_snd).prodMk measurable_fst)).add
      ((WithLp.continuous_snd 2 ℝ _).measurable.comp measurable_snd)
  let Epull : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ p, ∫⁻ q, edist (Φ₀ ω p) (Φ₀ ω q) ^ (-β) ∂μ ∂μ
  have hEpull_meas : Measurable Epull := by
    have hm1 : Measurable (fun r : (Ω × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) ×
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ edist (Φ₀ r.1.1 r.1.2) (Φ₀ r.1.1 r.2) ^ (-β)) :=
      ((hΦ₀_joint.comp measurable_fst).edist
        (hΦ₀_joint.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).pow_const _
    exact (hm1.lintegral_prod_right').lintegral_prod_right'
  have hG_ae : ∀ᵐ p ∂μ, p ∈ graphOn f T := ae_iff.mpr hμ
  have hmap_eq : ∀ ω, μ.map (fun p ↦ X p.fst ω + p.snd) = μ.map (Φ₀ ω) := fun ω ↦
    Measure.map_congr (hG_ae.mono fun p hp ↦ by
      simp [Φ₀, max_eq_left (hT0 (mem_graphOn_iff.mp hp).1)])
  have hriesz_eq : ∀ ω, rieszKernelEnergy (μ.map (fun p ↦ X p.fst ω + p.snd)) β = Epull ω :=
    fun ω ↦ by
    have hΦ₀_m : Measurable (Φ₀ ω) := hΦ₀_joint.comp (measurable_const.prodMk measurable_id)
    rw [hmap_eq ω, rieszKernelEnergy_eq_lintegral]
    have h1 : ∀ y, (∫⁻ z, edist y z ^ (-β) ∂(μ.map (Φ₀ ω))) =
        ∫⁻ q, edist y (Φ₀ ω q) ^ (-β) ∂μ := fun y ↦
      lintegral_map ((measurable_const.edist measurable_id).pow_const _) hΦ₀_m
    simp_rw [h1]
    have hm_y : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
        ∫⁻ q, edist y (Φ₀ ω q) ^ (-β) ∂μ) :=
      ((measurable_fst.edist (hΦ₀_m.comp measurable_snd)).pow_const _).lintegral_prod_right'
    exact lintegral_map hm_y hΦ₀_m
  have hint_lt : ∫⁻ ω, Epull ω ∂P < ⊤ := by simp_rw [← hriesz_eq]; exact hE_exp.trans_lt hE
  have hcap_ae : ∀ᵐ ω ∂P, 0 < rieszCapacity β (rangeOn (fun t ↦ X t ω + f t) T) := by
    filter_upwards [ae_lt_top hEpull_meas hint_lt.ne] with ω hω_lt
    obtain ⟨hprob, hcompl⟩ := hsupp ω
    let ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
      ⟨μ.map (fun p ↦ X p.fst ω + p.snd), hprob⟩
    refine rieszCapacity_pos_iff_exists_probabilityMeasure.mpr ⟨ν, hcompl, ?_⟩
    change rieszKernelEnergy (μ.map (fun p ↦ X p.fst ω + p.snd)) β < ⊤
    rwa [hriesz_eq ω]
  exact ⟨hcap_ae, hcap_ae.mono fun ω hcap ↦
    ofReal_le_dimH_of_rieszCapacity_pos (analyticSet_rangeOn_add_path hX hf hT hT0 ω) hcap⟩

/-- Positive difference-kernel capacity of `graphOn f T` implies almost-sure positive Riesz
`β`-capacity of `rangeOn (fun t ↦ X t ω + f t) T`. -/
theorem rieszCapacity_rangeOn_pos_ae_of_diffKernelEnergyCapacity_pos
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C β : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    (hcap : 0 < diffKernelEnergyCapacity (rangeDiffKernel P X β) (graphOn f T)) :
    ∀ᵐ ω ∂P, 0 < rieszCapacity β (rangeOn (fun t ↦ X t ω + f t) T) := by
  obtain ⟨μ, hμ, hE⟩ := diffKernelEnergyCapacity_pos_iff_exists_probabilityMeasure.mp hcap
  exact (lemma_converted_kernel_range hX hf hT hT0 hμ hE).1

/-! ### Difference-Kernel A Priori Estimates -/

private lemma exists_dyadic_shell_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) < s ∧ s ≤ (2 : ℝ)⁻¹ ^ k := by
  have htend : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + 1)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) |>.comp
      (tendsto_add_atTop_nat 1)
  have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) < s := (htend.eventually (gt_mem_nhds hs0)).exists
  classical
  let k := Nat.find hex
  refine ⟨k, Nat.find_spec hex, ?_⟩
  cases hk : k with
  | zero => simpa using hs1
  | succ m =>
    exact le_of_not_gt (Nat.find_min hex (Nat.lt_of_lt_of_eq (Nat.lt_succ_self m) hk.symm))

private lemma rangeDiffKernel_eq_rpow_mul_lintegral {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C β : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hβ0 : 0 < β)
    {τ : ℝ} (hτ : 0 < |τ|) (δ : EuclideanSpace ℝ (Fin d)) :
    rangeDiffKernel P X β (WithLp.toLp 2 (τ, δ)) =
      ENNReal.ofReal (|τ| ^ (-β / α)) *
        ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (stableTimeOneDensity d α C x) *
            edist (x + |τ| ^ (-1 / α) • δ) 0 ^ (-β) := by
  let r : ℝ := |τ| ^ (1 / α)
  have hr : 0 < r := Real.rpow_pos_of_pos hτ _
  let δ' : EuclideanSpace ℝ (Fin d) := |τ| ^ (-1 / α) • δ
  have hr_inv : |τ| ^ (-1 / α) = r⁻¹ := by
    dsimp [r]; rw [neg_div, Real.rpow_neg hτ.le]
  have hm_f (v : EuclideanSpace ℝ (Fin d)) :
      Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ edist (y + v) 0 ^ (-β)) :=
    ((measurable_id.add measurable_const).edist measurable_const).pow_const _
  have hmap_sign : P.map (fun ω ↦ Real.sign τ • X |τ| ω) = P.map (X |τ|) := by
    rcases lt_or_gt_of_ne (abs_pos.mp hτ) with hneg | hpos
    · have hfn : (fun ω ↦ Real.sign τ • X |τ| ω) = fun ω ↦ -X |τ| ω := by
        ext ω; simp [Real.sign_of_neg hneg]
      rw [hfn, hX.map_neg (abs_nonneg τ)]
    · have hfn : (fun ω ↦ Real.sign τ • X |τ| ω) = X |τ| := by
        ext ω; simp [Real.sign_of_pos hpos]
      rw [hfn]
  have hm_sign : Measurable (fun ω ↦ Real.sign τ • X |τ| ω) :=
    (continuous_const_smul (Real.sign τ)).measurable.comp
      (hX.isLevyProcess.measurable_eval (abs_nonneg τ))
  have hm_rδ : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ edist (r • x + δ) 0 ^ (-β)) :=
    (hm_f δ).comp (continuous_const_smul r).measurable
  rw [rangeDiffKernel_apply, ← lintegral_map (hm_f δ) hm_sign, hmap_sign,
    hX.map_eq_smul_map_one (abs_nonneg τ),
    lintegral_map (hm_f δ) (continuous_const_smul r).measurable,
    hX.map_one_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_stableTimeOneDensity hX.alpha_pos hX.alpha_le_two hX.scale_pos).ennreal_ofReal
      hm_rδ]
  have hscale : ∀ x : EuclideanSpace ℝ (Fin d),
      edist (r • x + δ) 0 ^ (-β) = ENNReal.ofReal (|τ| ^ (-β / α)) * edist (x + δ') 0 ^ (-β) := by
    intro x
    have hsmul : r • x + δ = r • (x + δ') := by
      dsimp [δ']; rw [hr_inv, smul_add, smul_inv_smul₀ hr.ne']
    have hr_pow : r ^ (-β) = |τ| ^ (-β / α) := by
      dsimp [r]; rw [← Real.rpow_mul hτ.le]; congr 1; ring
    rw [hsmul]
    rcases eq_or_ne (x + δ') 0 with h0 | hne
    · have hc0 : ENNReal.ofReal (|τ| ^ (-β / α)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hτ _)).ne'
      rw [h0, smul_zero, edist_self, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hβ0),
        ENNReal.mul_top hc0]
    · have hu : 0 < ‖x + δ'‖ := norm_pos_iff.mpr hne
      rw [edist_dist, edist_dist, dist_zero_right, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hr.le, ENNReal.ofReal_rpow_of_pos (mul_pos hr hu),
        ENNReal.ofReal_rpow_of_pos hu, Real.mul_rpow hr.le hu.le, hr_pow,
        ENNReal.ofReal_mul (by positivity)]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  simp only [Pi.mul_apply, hscale x]
  ring

private lemma lintegral_closedBall_edist_rpow_neg_le {d : ℕ} [NeZero d] {β : ℝ}
    (hβ0 : 0 < β) (hβd : β < d) :
    ∃ Cb : ℝ, 0 < Cb ∧ ∀ {R : ℝ}, 0 < R →
      (∫⁻ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, edist y 0 ^ (-β)) ≤
        ENNReal.ofReal (Cb * R ^ ((d : ℝ) - β)) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, 0, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, NeZero.pos d⟩) h; simp at h0⟩⟩
  let ωd : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hωd : 0 < ωd := div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
    (Real.Gamma_pos_of_pos (by positivity))
  have hq_lt : (2 : ℝ) ^ (β - (d : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hβd)
  let Cb : ℝ := (2 : ℝ) ^ β * (2 : ℝ) ^ d * ωd * (1 - (2 : ℝ) ^ (β - (d : ℝ)))⁻¹
  refine ⟨Cb, mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr hq_lt)), fun {R} hR ↦ ?_⟩
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦
    Metric.closedBall 0 (R * (2 : ℝ)⁻¹ ^ m) \ Metric.closedBall 0 (R * (2 : ℝ)⁻¹ ^ (m + 1))
  have hcov : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆
      ({0} : Set (EuclideanSpace ℝ (Fin d))) ∪ ⋃ m : ℕ, S m := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hne
    · exact Or.inl rfl
    · have hyR : ‖y‖ / R ≤ 1 := (div_le_one hR).mpr (by simpa using hy)
      obtain ⟨m, hlo, hhi⟩ := exists_dyadic_shell_pos (div_pos (norm_pos_iff.mpr hne) hR) hyR
      refine Or.inr (mem_iUnion.mpr ⟨m, ?_, ?_⟩)
      · rw [Metric.mem_closedBall, dist_zero_right, mul_comm R]
        exact (div_le_iff₀ hR).mp hhi
      · rw [Metric.mem_closedBall, dist_zero_right, not_le, mul_comm R]
        exact (lt_div_iff₀ hR).mp hlo
  have hshell : ∀ m : ℕ, (∫⁻ y in S m, edist y 0 ^ (-β)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ β * (2 : ℝ) ^ d * ωd * R ^ ((d : ℝ) - β)) *
        ENNReal.ofReal ((2 : ℝ) ^ (β - (d : ℝ))) ^ m := fun m ↦ by
    have hS_meas : MeasurableSet (S m) :=
      Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet
    have hval : ∀ y ∈ S m, edist y 0 ^ (-β) ≤
        ENNReal.ofReal ((R * (2 : ℝ)⁻¹ ^ (m + 1)) ^ (-β)) := fun y hy ↦ by
      have hgt : R * (2 : ℝ)⁻¹ ^ (m + 1) < ‖y‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy.2
      have hpos : 0 < R * (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
      rw [edist_zero_right, ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg y),
        ENNReal.ofReal_rpow_of_pos (hpos.trans hgt)]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hpos hgt.le (neg_nonpos.mpr hβ0.le))
    have hvol : volume (S m) ≤
        ENNReal.ofReal ((2 * R * (2 : ℝ)⁻¹ ^ m) ^ d * ωd) := by
      have hsub : S m ⊆ Metric.ball 0 (2 * R * (2 : ℝ)⁻¹ ^ m) := fun y hy ↦ by
        have hle : ‖y‖ ≤ R * (2 : ℝ)⁻¹ ^ m := by simpa using hy.1
        have hpos : 0 < R * (2 : ℝ)⁻¹ ^ m := by positivity
        rw [Metric.mem_ball, dist_zero_right]
        exact hle.trans_lt (by linarith)
      refine (measure_mono hsub).trans_eq ?_
      rw [EuclideanSpace.volume_ball, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
    calc (∫⁻ y in S m, edist y 0 ^ (-β))
        ≤ ∫⁻ _ in S m, ENNReal.ofReal ((R * (2 : ℝ)⁻¹ ^ (m + 1)) ^ (-β)) :=
          setLIntegral_mono' hS_meas hval
      _ = ENNReal.ofReal ((R * (2 : ℝ)⁻¹ ^ (m + 1)) ^ (-β)) * volume (S m) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((R * (2 : ℝ)⁻¹ ^ (m + 1)) ^ (-β)) *
            ENNReal.ofReal ((2 * R * (2 : ℝ)⁻¹ ^ m) ^ d * ωd) := mul_le_mul_right hvol _
      _ = ENNReal.ofReal ((2 : ℝ) ^ β * (2 : ℝ) ^ d * ωd * R ^ ((d : ℝ) - β)) *
            ENNReal.ofReal ((2 : ℝ) ^ (β - (d : ℝ))) ^ m := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h1 : (R * (2 : ℝ)⁻¹ ^ (m + 1)) ^ (-β) =
              R ^ (-β) * (2 : ℝ) ^ β * ((2 : ℝ) ^ β) ^ m := by
            rw [Real.mul_rpow hR.le (by positivity), inv_pow, Real.inv_rpow (by positivity),
              ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two,
              show -(((m + 1 : ℕ) : ℝ) * (-β)) = β + (m : ℝ) * β by push_cast; ring,
              Real.rpow_add zero_lt_two, mul_comm (m : ℝ), Real.rpow_mul zero_le_two,
              Real.rpow_natCast, mul_assoc]
          have h2 : (2 * R * (2 : ℝ)⁻¹ ^ m) ^ d =
              (2 : ℝ) ^ d * R ^ (d : ℝ) * ((2 : ℝ) ^ (-(d : ℝ))) ^ m := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast R d, inv_pow, inv_pow, ← pow_mul,
              mul_comm m d, pow_mul, ← inv_pow, ← Real.rpow_natCast (2 : ℝ) d,
              ← Real.rpow_neg zero_le_two]
          have hR_add : R ^ (-β) * R ^ (d : ℝ) = R ^ ((d : ℝ) - β) := by
            rw [← Real.rpow_add hR]; congr 1; ring
          have h2_add : ((2 : ℝ) ^ β) ^ m * ((2 : ℝ) ^ (-(d : ℝ))) ^ m =
              ((2 : ℝ) ^ (β - (d : ℝ))) ^ m := by
            rw [← mul_pow, ← Real.rpow_add zero_lt_two, sub_eq_add_neg]
          rw [h1, h2]
          calc R ^ (-β) * (2 : ℝ) ^ β * ((2 : ℝ) ^ β) ^ m *
                ((2 : ℝ) ^ d * R ^ (d : ℝ) * ((2 : ℝ) ^ (-(d : ℝ))) ^ m * ωd)
              = (2 : ℝ) ^ β * (2 : ℝ) ^ d * ωd * (R ^ (-β) * R ^ (d : ℝ)) *
                  (((2 : ℝ) ^ β) ^ m * ((2 : ℝ) ^ (-(d : ℝ))) ^ m) := by ring
            _ = (2 : ℝ) ^ β * (2 : ℝ) ^ d * ωd * R ^ ((d : ℝ) - β) *
                  ((2 : ℝ) ^ (β - (d : ℝ))) ^ m := by rw [hR_add, h2_add]
  have h0_null : volume ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by simp
  calc (∫⁻ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, edist y 0 ^ (-β))
      ≤ ∫⁻ y in ({0} : Set (EuclideanSpace ℝ (Fin d))) ∪ ⋃ m : ℕ, S m, edist y 0 ^ (-β) :=
        lintegral_mono_set hcov
    _ ≤ (∫⁻ y in ({0} : Set (EuclideanSpace ℝ (Fin d))), edist y 0 ^ (-β)) +
          ∫⁻ y in ⋃ m : ℕ, S m, edist y 0 ^ (-β) := lintegral_union_le _ _ _
    _ ≤ ∑' m : ℕ, ∫⁻ y in S m, edist y 0 ^ (-β) := by
        rw [setLIntegral_measure_zero _ _ h0_null, zero_add]
        exact lintegral_iUnion_le _ _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ β * (2 : ℝ) ^ d * ωd * R ^ ((d : ℝ) - β)) *
          ENNReal.ofReal ((2 : ℝ) ^ (β - (d : ℝ))) ^ m := tsum_le_tsum hshell
    _ = ENNReal.ofReal (Cb * R ^ ((d : ℝ) - β)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
          ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq_lt),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [Cb]; ring

/-- For any isotropic `α`-stable Lévy process `X` in `ℝ^d` (`0 < α ≤ 2`) and `0 < β < d`, there
exist constants `C₁, C₂ > 0` such that for all `τ, δ` with `0 < |τ|`,
`rangeDiffKernel P X β (τ, δ) ≤ ENNReal.ofReal (C₁ * |τ| ^ (-β / α))`, and if moreover
`|τ| ≤ ‖δ‖ ^ α`, then `rangeDiffKernel P X β (τ, δ) ≤ ENNReal.ofReal (C₂ * ‖δ‖ ^ (-β))`. -/
theorem lemma_kernel_estimate_range {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C β : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hβ0 : 0 < β) (hβd : β < d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (τ : ℝ) (δ : EuclideanSpace ℝ (Fin d)), 0 < |τ| →
        rangeDiffKernel P X β (WithLp.toLp 2 (τ, δ)) ≤
          ENNReal.ofReal (C₁ * |τ| ^ (-β / α)) ∧
        (|τ| ≤ ‖δ‖ ^ α →
          rangeDiffKernel P X β (WithLp.toLp 2 (τ, δ)) ≤
            ENNReal.ofReal (C₂ * ‖δ‖ ^ (-β))) := by
  have hd_pos : 0 < d := Nat.cast_pos.mp (hβ0.trans hβd)
  have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  let p := stableTimeOneDensity d α C
  have hp_int := integrable_norm_rpow_neg_stableTimeOneDensity
    hX.alpha_pos hX.alpha_le_two hX.scale_pos hβ0.le hβd
  obtain ⟨K_bg, hK_bg_pos, hK_bg⟩ :=
    exists_stableTimeOneDensity_le_norm_rpow (d := d) hX.alpha_pos hX.alpha_le_two hX.scale_pos
  obtain ⟨Cb, hCb_pos, hCb⟩ := lintegral_closedBall_edist_rpow_neg_le (d := d) hβ0 hβd
  let M₀ : ℝ := (∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (p x) * edist x 0 ^ (-β)).toReal
  let C₁ : ℝ := 2 * M₀ + 1
  let C₂ : ℝ := (2 : ℝ) ^ β + K_bg * (2 : ℝ) ^ (α + β) * Cb
  refine ⟨C₁, C₂, by positivity, by positivity, fun τ δ hτ ↦ ?_⟩
  rw [rangeDiffKernel_eq_rpow_mul_lintegral hX hβ0 hτ δ]
  let δ' : EuclideanSpace ℝ (Fin d) := |τ| ^ (-1 / α) • δ
  refine ⟨?_, fun hτδ ↦ ?_⟩
  · let A : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ ‖x + δ'‖}
    have hA_meas : MeasurableSet A :=
      measurableSet_le continuous_norm.measurable
        (continuous_id.add continuous_const).norm.measurable
    have h1 : (∫⁻ x in A, ENNReal.ofReal (p x) * edist (x + δ') 0 ^ (-β)) ≤
        ∫⁻ x, ENNReal.ofReal (p x) * edist x 0 ^ (-β) := by
      refine (setLIntegral_mono' hA_meas fun x hx ↦ ?_).trans (setLIntegral_le_lintegral _ _)
      have hed : edist x 0 ≤ edist (x + δ') 0 := by
        simpa [edist_dist, dist_zero_right] using ENNReal.ofReal_le_ofReal hx
      rcases eq_or_ne (edist x 0) 0 with h0 | hne
      · rw [h0, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hβ0)]
        by_cases hp0 : ENNReal.ofReal (p x) = 0
        · simp [hp0]
        · rw [ENNReal.mul_top hp0]; exact le_top
      · rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        gcongr
    have h2 : (∫⁻ x in Aᶜ, ENNReal.ofReal (p x) * edist (x + δ') 0 ^ (-β)) ≤
        ∫⁻ x, ENNReal.ofReal (p x) * edist x 0 ^ (-β) := by
      calc (∫⁻ x in Aᶜ, ENNReal.ofReal (p x) * edist (x + δ') 0 ^ (-β))
          ≤ ∫⁻ x in Aᶜ, ENNReal.ofReal (p (x + δ')) * edist (x + δ') 0 ^ (-β) :=
            setLIntegral_mono' hA_meas.compl fun x hx ↦ by
              have hlt : ‖x + δ'‖ ≤ ‖x‖ := le_of_not_ge hx
              gcongr
              exact stableTimeOneDensity_antitoneOn_norm
                hX.alpha_pos hX.alpha_le_two hX.scale_pos hlt
        _ ≤ ∫⁻ x, ENNReal.ofReal (p (x + δ')) * edist (x + δ') 0 ^ (-β) :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ y, ENNReal.ofReal (p y) * edist y 0 ^ (-β) :=
            lintegral_add_right_eq_self
              (fun y ↦ ENNReal.ofReal (p y) * edist y 0 ^ (-β)) δ'
    have htot : (∫⁻ x, ENNReal.ofReal (p x) * edist (x + δ') 0 ^ (-β)) ≤
        ENNReal.ofReal C₁ := by
      rw [← lintegral_add_compl _ hA_meas]
      calc (∫⁻ x in A, ENNReal.ofReal (p x) * edist (x + δ') 0 ^ (-β)) +
            ∫⁻ x in Aᶜ, ENNReal.ofReal (p x) * edist (x + δ') 0 ^ (-β)
          ≤ (∫⁻ y, ENNReal.ofReal (p y) * edist y 0 ^ (-β)) +
              ∫⁻ y, ENNReal.ofReal (p y) * edist y 0 ^ (-β) := add_le_add h1 h2
        _ = ENNReal.ofReal (2 * M₀) := by
            have hM₀_eq : (∫⁻ y, ENNReal.ofReal (p y) * edist y 0 ^ (-β)) = ENNReal.ofReal M₀ :=
              (ENNReal.ofReal_toReal hp_int.ne).symm
            rw [hM₀_eq, ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, two_mul]
        _ ≤ ENNReal.ofReal C₁ := ENNReal.ofReal_le_ofReal (by dsimp [C₁]; linarith)
    calc ENNReal.ofReal (|τ| ^ (-β / α)) *
          ∫⁻ x, ENNReal.ofReal (p x) * edist (x + δ') 0 ^ (-β)
        ≤ ENNReal.ofReal (|τ| ^ (-β / α)) * ENNReal.ofReal C₁ := mul_le_mul_right htot _
      _ = ENNReal.ofReal (C₁ * |τ| ^ (-β / α)) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
  · have hδ_pos : 0 < ‖δ‖ := by
      by_contra! h0
      have h0' : ‖δ‖ = 0 := le_antisymm h0 (norm_nonneg δ)
      rw [h0', Real.zero_rpow hX.alpha_pos.ne'] at hτδ
      linarith
    have hδ'_eq : ‖δ'‖ = |τ| ^ (-1 / α) * ‖δ‖ := by
      dsimp [δ']; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hδ'_pos : 0 < ‖δ'‖ := by rw [hδ'_eq]; positivity
    let B : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x + δ'‖ ≤ ‖δ'‖ / 2}
    have hB_meas : MeasurableSet B :=
      measurableSet_le (continuous_id.add continuous_const).norm.measurable measurable_const
    have hp_one : (∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (p x)) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal
          (Integrable.of_integral_ne_zero (by
            rw [integral_stableTimeOneDensity_eq_one hX.alpha_pos hX.alpha_le_two hX.scale_pos]
            exact one_ne_zero))
          (ae_of_all _ (stableTimeOneDensity_nonneg d α C)),
        integral_stableTimeOneDensity_eq_one hX.alpha_pos hX.alpha_le_two hX.scale_pos,
        ENNReal.ofReal_one]
    have hout : (∫⁻ x in Bᶜ, ENNReal.ofReal (p x) * edist (x + δ') 0 ^ (-β)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ β * ‖δ'‖ ^ (-β)) := by
      have hbd : ∀ x ∈ Bᶜ, edist (x + δ') 0 ^ (-β) ≤
           ENNReal.ofReal ((2 : ℝ) ^ β * ‖δ'‖ ^ (-β)) := fun x hx ↦ by
        have hgt : ‖δ'‖ / 2 < ‖x + δ'‖ := not_le.mp hx
        rw [edist_zero_right, ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
          ENNReal.ofReal_rpow_of_pos ((half_pos hδ'_pos).trans hgt)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖x + δ'‖ ^ (-β) ≤ (‖δ'‖ / 2) ^ (-β) :=
              Real.rpow_le_rpow_of_nonpos (half_pos hδ'_pos) hgt.le (neg_nonpos.mpr hβ0.le)
          _ = (2 : ℝ) ^ β * ‖δ'‖ ^ (-β) := by
              rw [div_eq_mul_inv, Real.mul_rpow hδ'_pos.le (by positivity),
                Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv, mul_comm]
      calc (∫⁻ x in Bᶜ, ENNReal.ofReal (p x) * edist (x + δ') 0 ^ (-β))
          ≤ ∫⁻ x in Bᶜ, ENNReal.ofReal (p x) * ENNReal.ofReal ((2 : ℝ) ^ β * ‖δ'‖ ^ (-β)) :=
            setLIntegral_mono' hB_meas.compl fun x hx ↦ mul_le_mul_right (hbd x hx) _
        _ ≤ (∫⁻ x, ENNReal.ofReal (p x)) * ENNReal.ofReal ((2 : ℝ) ^ β * ‖δ'‖ ^ (-β)) := by
            rw [lintegral_mul_const _
              (measurable_stableTimeOneDensity hX.alpha_pos hX.alpha_le_two hX.scale_pos
                ).ennreal_ofReal]
            exact mul_le_mul_left (setLIntegral_le_lintegral _ _) _
        _ = ENNReal.ofReal ((2 : ℝ) ^ β * ‖δ'‖ ^ (-β)) := by rw [hp_one, one_mul]
    have hin : (∫⁻ x in B, ENNReal.ofReal (p x) * edist (x + δ') 0 ^ (-β)) ≤
        ENNReal.ofReal (K_bg * (2 : ℝ) ^ (α + β) * Cb * ‖δ'‖ ^ (-α - β)) := by
      have hp_le : ∀ x ∈ B, ENNReal.ofReal (p x) ≤
          ENNReal.ofReal (K_bg * (‖δ'‖ / 2) ^ (-(d : ℝ) - α)) := fun x hx ↦ by
        have h1 : ‖δ'‖ ≤ ‖x + δ'‖ + ‖x‖ := by
          simpa [sub_eq_add_neg, norm_neg] using norm_sub_le (x + δ') x
        have hx_ge : ‖δ'‖ / 2 ≤ ‖x‖ := by dsimp [B] at hx; linarith
        have hx_ne : x ≠ 0 := norm_pos_iff.mp ((half_pos hδ'_pos).trans_le hx_ge)
        refine ENNReal.ofReal_le_ofReal ((hK_bg x hx_ne).trans (mul_le_mul_of_nonneg_left ?_
          hK_bg_pos.le))
        exact Real.rpow_le_rpow_of_nonpos (half_pos hδ'_pos) hx_ge
          (by linarith [Nat.cast_nonneg (α := ℝ) d, hX.alpha_pos])
      have hshift_ball : (∫⁻ x in B, edist (x + δ') 0 ^ (-β)) =
          ∫⁻ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖δ'‖ / 2),
            edist y 0 ^ (-β) := by
        rw [← lintegral_indicator hB_meas,
          ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
        have htr := lintegral_add_right_eq_self (μ := volume)
          (fun y : EuclideanSpace ℝ (Fin d) ↦
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖δ'‖ / 2)).indicator
              (fun z ↦ edist z 0 ^ (-β)) y) δ'
        refine (lintegral_congr fun x ↦ ?_).trans htr
        by_cases hx : ‖x + δ'‖ ≤ ‖δ'‖ / 2
        · have hy : x + δ' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖δ'‖ / 2) := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hx
          rw [indicator_of_mem hx, indicator_of_mem hy]
        · have hy : x + δ' ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖δ'‖ / 2) := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hx
          rw [indicator_of_notMem hx, indicator_of_notMem hy]
      calc (∫⁻ x in B, ENNReal.ofReal (p x) * edist (x + δ') 0 ^ (-β))
          ≤ ∫⁻ x in B, ENNReal.ofReal (K_bg * (‖δ'‖ / 2) ^ (-(d : ℝ) - α)) *
              edist (x + δ') 0 ^ (-β) :=
            setLIntegral_mono' hB_meas fun x hx ↦ mul_le_mul_left (hp_le x hx) _
        _ = ENNReal.ofReal (K_bg * (‖δ'‖ / 2) ^ (-(d : ℝ) - α)) *
              ∫⁻ x in B, edist (x + δ') 0 ^ (-β) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (K_bg * (‖δ'‖ / 2) ^ (-(d : ℝ) - α)) *
              ENNReal.ofReal (Cb * (‖δ'‖ / 2) ^ ((d : ℝ) - β)) := by
            rw [hshift_ball]; exact mul_le_mul_right (hCb (half_pos hδ'_pos)) _
        _ = ENNReal.ofReal (K_bg * (2 : ℝ) ^ (α + β) * Cb * ‖δ'‖ ^ (-α - β)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hmul_pow : (‖δ'‖ / 2) ^ (-(d : ℝ) - α) * (‖δ'‖ / 2) ^ ((d : ℝ) - β) =
                (2 : ℝ) ^ (α + β) * ‖δ'‖ ^ (-α - β) := by
              rw [← Real.rpow_add (half_pos hδ'_pos),
                show -(d : ℝ) - α + ((d : ℝ) - β) = -α - β by ring,
                div_eq_mul_inv, Real.mul_rpow hδ'_pos.le (by positivity),
                Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
                show -(-α - β) = α + β by ring, mul_comm]
            calc K_bg * (‖δ'‖ / 2) ^ (-(d : ℝ) - α) * (Cb * (‖δ'‖ / 2) ^ ((d : ℝ) - β))
                = K_bg * Cb *
                    ((‖δ'‖ / 2) ^ (-(d : ℝ) - α) * (‖δ'‖ / 2) ^ ((d : ℝ) - β)) := by ring
              _ = K_bg * (2 : ℝ) ^ (α + β) * Cb * ‖δ'‖ ^ (-α - β) := by rw [hmul_pow]; ring
    have hscale1 : |τ| ^ (-β / α) * ‖δ'‖ ^ (-β) = ‖δ‖ ^ (-β) := by
      rw [hδ'_eq, Real.mul_rpow (by positivity) hδ_pos.le, ← Real.rpow_mul hτ.le,
        show (-1 / α) * (-β) = β / α by ring, ← mul_assoc, ← Real.rpow_add hτ,
        show -β / α + β / α = 0 by ring, Real.rpow_zero, one_mul]
    have hscale2 : |τ| ^ (-β / α) * ‖δ'‖ ^ (-α - β) ≤ ‖δ‖ ^ (-β) := by
      have h1 : |τ| ^ (-β / α) * ‖δ'‖ ^ (-α - β) = (|τ| * ‖δ‖ ^ (-α)) * ‖δ‖ ^ (-β) := by
        rw [hδ'_eq, Real.mul_rpow (by positivity) hδ_pos.le, ← Real.rpow_mul hτ.le,
          show (-1 / α) * (-α - β) = 1 + β / α by field_simp [hX.alpha_pos.ne']; ring,
          ← mul_assoc, ← Real.rpow_add hτ, show -β / α + (1 + β / α) = 1 by ring, Real.rpow_one,
          show -α - β = (-α) + (-β) by ring, Real.rpow_add hδ_pos, ← mul_assoc]
      have h2 : |τ| * ‖δ‖ ^ (-α) ≤ 1 := by
        calc |τ| * ‖δ‖ ^ (-α) ≤ ‖δ‖ ^ α * ‖δ‖ ^ (-α) :=
              mul_le_mul_of_nonneg_right hτδ (by positivity)
          _ = 1 := by rw [← Real.rpow_add hδ_pos, add_neg_cancel, Real.rpow_zero]
      rw [h1]
      exact mul_le_of_le_one_left (by positivity) h2
    rw [← lintegral_add_compl _ hB_meas, mul_add]
    calc ENNReal.ofReal (|τ| ^ (-β / α)) *
            (∫⁻ x in B, ENNReal.ofReal (p x) * edist (x + δ') 0 ^ (-β)) +
          ENNReal.ofReal (|τ| ^ (-β / α)) *
            (∫⁻ x in Bᶜ, ENNReal.ofReal (p x) * edist (x + δ') 0 ^ (-β))
        ≤ ENNReal.ofReal (|τ| ^ (-β / α)) *
            ENNReal.ofReal (K_bg * (2 : ℝ) ^ (α + β) * Cb * ‖δ'‖ ^ (-α - β)) +
          ENNReal.ofReal (|τ| ^ (-β / α)) *
            ENNReal.ofReal ((2 : ℝ) ^ β * ‖δ'‖ ^ (-β)) :=
          add_le_add (mul_le_mul_right hin _) (mul_le_mul_right hout _)
      _ = ENNReal.ofReal (K_bg * (2 : ℝ) ^ (α + β) * Cb * (|τ| ^ (-β / α) * ‖δ'‖ ^ (-α - β)) +
            (2 : ℝ) ^ β * (|τ| ^ (-β / α) * ‖δ'‖ ^ (-β))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (C₂ * ‖δ‖ ^ (-β)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hscale1]
          have hle := mul_le_mul_of_nonneg_left hscale2
            (by positivity : 0 ≤ K_bg * (2 : ℝ) ^ (α + β) * Cb)
          dsimp [C₂]; linarith

/-! ### Lower Bounds and Exact Dimension Formulas for the Drifted Range -/

private lemma diffKernelEnergy_lt_top_of_parabolicFrostman {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C β θ C_F : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hβ0 : 0 < β) (hβd : β < d)
    (hθ : β / α < θ) {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    (htime : ∀ s ∈ T, ∀ t ∈ T, |t - s| ≤ 1) (hspace : ∀ s ∈ T, ∀ t ∈ T, ‖f t - f s‖ ≤ 1)
    {μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure μ]
    (hμG : μ (graphOn f T)ᶜ = 0) (hCF : 0 < C_F)
    (hFrost : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) {c : ℝ}, c ∈ Ioc 0 1 →
      μ (alphaParabolicCylinder d α t c x) ≤ ENNReal.ofReal (C_F * c ^ θ)) :
    diffKernelEnergy μ (rangeDiffKernel P X β) < ⊤ := by
  have hθ_pos : 0 < θ := (div_pos hβ0 hX.alpha_pos).trans hθ
  obtain ⟨C₁, C₂, hC₁, hC₂, hker⟩ := lemma_kernel_estimate_range hX hβ0 hβd
  let C_ker : ℝ := max C₁ C₂
  have hC_ker_pos : 0 < C_ker := lt_max_of_lt_left hC₁
  have hμ_sing : ∀ p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)), μ {p} = 0 := fun p ↦ by
    refine le_antisymm ?_ bot_le
    have htend : Tendsto (fun c : ℝ ↦ ENNReal.ofReal (C_F * c ^ θ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 := ((Real.continuous_rpow_const hθ_pos.le).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      have h1 : Tendsto (fun c : ℝ ↦ C_F * c ^ θ) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hθ_pos.ne'] using h0.const_mul C_F
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    obtain ⟨c, hc_lt, hc_mem⟩ :=
      ((htend.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hε))).and
        (Ioc_mem_nhdsGT zero_lt_one)).exists
    have hp_mem : p ∈ alphaParabolicCylinder d α p.fst c p.snd := by
      rw [mem_alphaParabolicCylinder_iff]
      refine ⟨⟨le_rfl, ?_⟩, fun j ↦ ⟨le_rfl, ?_⟩⟩
      · change p.fst ≤ p.fst + c; linarith [hc_mem.1]
      · change p.snd j ≤ p.snd j + c ^ (1 / α)
        linarith [Real.rpow_nonneg hc_mem.1.le (1 / α)]
    exact (measure_mono (singleton_subset_iff.mpr hp_mem)).trans
      ((hFrost p.fst p.snd hc_mem).trans hc_lt.le)
  let τk : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k
  let σk : ℕ → ℝ := fun k ↦ (τk k) ^ (1 / α)
  let wk : ℕ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (C_ker * (2 : ℝ) ^ (β / α)) * ENNReal.ofReal ((2 : ℝ) ^ (β / α)) ^ k
  let N_near : ℝ≥0∞ := ((5 * 5 ^ d : ℕ) : ℝ≥0∞)
  have hcell_meas : ∀ (k : ℕ) (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))),
      μ {q | |p.fst - q.fst| ≤ τk k ∧ ‖p.snd - q.snd‖ ≤ σk k} ≤
        N_near * ENNReal.ofReal C_F * ENNReal.ofReal ((2 : ℝ) ^ (-θ)) ^ k := fun k p ↦ by
    have hτk_pos : 0 < τk k := by dsimp [τk]; positivity
    have hτk_le : τk k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hσk_pos : 0 < σk k := Real.rpow_pos_of_pos hτk_pos _
    obtain ⟨z₀, hp_z₀⟩ := mem_iUnion.mp
      ((iUnion_anisoGridCell_eq_univ (d := d) hτk_pos hσk_pos).symm ▸ mem_univ p)
    obtain ⟨S, hScard, hSmem⟩ := card_anisoGridCell_near_le hτk_pos hσk_pos
      (R_t := 1) (R_x := 1) zero_le_one zero_le_one z₀
    have hsub : {q | |p.fst - q.fst| ≤ τk k ∧ ‖p.snd - q.snd‖ ≤ σk k} ⊆
        ⋃ z ∈ S, anisoGridCell d (τk k) (σk k) z := fun q hq ↦ by
      obtain ⟨z, hq_z⟩ := mem_iUnion.mp
        ((iUnion_anisoGridCell_eq_univ (d := d) hτk_pos hσk_pos).symm ▸ mem_univ q)
      exact mem_iUnion₂.mpr ⟨z, hSmem z ⟨p, hp_z₀, q, hq_z,
        by simpa using hq.1, by simpa using hq.2⟩, hq_z⟩
    have hcell_le : ∀ z : ℤ × (Fin d → ℤ),
        μ (anisoGridCell d (τk k) (σk k) z) ≤
          ENNReal.ofReal C_F * ENNReal.ofReal ((2 : ℝ) ^ (-θ)) ^ k := fun z ↦ by
      let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦ (z.2 j : ℝ) * σk k
      have hcyl : anisoGridCell d (τk k) (σk k) z ⊆
          alphaParabolicCylinder d α ((z.1 : ℝ) * τk k) (τk k) x₀ := fun r hr ↦ by
        rw [mem_anisoGridCell_iff] at hr
        rw [mem_alphaParabolicCylinder_iff]
        refine ⟨?_, fun j ↦ ?_⟩
        · change (z.1 : ℝ) * τk k ≤ r.fst ∧ r.fst ≤ (z.1 : ℝ) * τk k + τk k
          exact ⟨hr.1.1, by linarith [hr.1.2]⟩
        · have hj := hr.2 j
          change (z.2 j : ℝ) * σk k ≤ r.snd j ∧ r.snd j ≤ (z.2 j : ℝ) * σk k + σk k
          exact ⟨hj.1, by linarith [hj.2]⟩
      refine (measure_mono hcyl).trans ((hFrost _ x₀ ⟨hτk_pos, hτk_le⟩).trans_eq ?_)
      rw [ENNReal.ofReal_mul hCF.le, ← ENNReal.ofReal_pow (by positivity)]
      congr 2
      dsimp [τk]
      rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-θ)) k, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have hScard5 : S.card ≤ 5 * 5 ^ d := hScard.trans (by norm_num)
    calc μ {q | |p.fst - q.fst| ≤ τk k ∧ ‖p.snd - q.snd‖ ≤ σk k}
        ≤ μ (⋃ z ∈ S, anisoGridCell d (τk k) (σk k) z) := measure_mono hsub
      _ ≤ ∑ z ∈ S, μ (anisoGridCell d (τk k) (σk k) z) := measure_biUnion_finset_le S _
      _ ≤ ∑ _z ∈ S, ENNReal.ofReal C_F * ENNReal.ofReal ((2 : ℝ) ^ (-θ)) ^ k :=
          Finset.sum_le_sum fun z _ ↦ hcell_le z
      _ = (S.card : ℝ≥0∞) * (ENNReal.ofReal C_F * ENNReal.ofReal ((2 : ℝ) ^ (-θ)) ^ k) := by simp
      _ ≤ N_near * ENNReal.ofReal C_F * ENNReal.ofReal ((2 : ℝ) ^ (-θ)) ^ k := by
          rw [mul_assoc]
          exact mul_le_mul_left (by dsimp [N_near]; exact_mod_cast hScard5) _
  let K_tot : ℝ≥0∞ :=
    ENNReal.ofReal (C_ker * (2 : ℝ) ^ (β / α)) * (N_near * ENNReal.ofReal C_F)
  let r_geo : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (β / α - θ))
  let M_pot : ℝ≥0∞ := K_tot * (1 - r_geo)⁻¹
  have hr_lt : r_geo < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hθ))
  have hM_lt : M_pot < ⊤ := by
    have hK_lt : K_tot < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)
    have hinv_lt : (1 - r_geo)⁻¹ < ⊤ :=
      (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hr_lt).ne').lt_top
    exact ENNReal.mul_lt_top hK_lt hinv_lt
  have hG_ae : ∀ᵐ p ∂μ, p ∈ graphOn f T := ae_iff.mpr hμG
  have hpot_le : ∀ p ∈ graphOn f T,
      (∫⁻ q, rangeDiffKernel P X β (p - q) ∂μ) ≤ M_pot := fun p hp ↦ by
    obtain ⟨hpt, hpsnd⟩ := mem_graphOn_iff.mp hp
    have hq_ae : ∀ᵐ q ∂μ, q ∈ graphOn f T ∧ q ≠ p := by
      have hne_ae : ∀ᵐ q ∂μ, q ≠ p := ae_iff.mpr (by simpa using hμ_sing p)
      exact hG_ae.and hne_ae
    let Uk : ℕ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
      fun k ↦ {q | |p.fst - q.fst| ≤ τk k ∧ ‖p.snd - q.snd‖ ≤ σk k}
    have hUk_meas : ∀ k, MeasurableSet (Uk k) := fun k ↦
      (measurableSet_le (continuous_const.sub (WithLp.continuous_fst 2 ℝ _)).abs.measurable
        measurable_const).inter
        (measurableSet_le (continuous_const.sub (WithLp.continuous_snd 2 ℝ _)).norm.measurable
          measurable_const)
    have hpt_bound : ∀ᵐ q ∂μ, rangeDiffKernel P X β (p - q) ≤
        ∑' k : ℕ, (Uk k).indicator (fun _ ↦ wk k) q := hq_ae.mono fun q ⟨hqG, hqp⟩ ↦ by
      obtain ⟨hqt, hqsnd⟩ := mem_graphOn_iff.mp hqG
      have hτ_ne : p.fst - q.fst ≠ 0 := fun h0 ↦ hqp <| by
        have heq_t : q.fst = p.fst := by linarith
        apply WithLp.ofLp_injective 2
        exact Prod.ext heq_t (hqsnd.symm.trans ((congrArg f heq_t).trans hpsnd))
      have hτ_pos : 0 < |p.fst - q.fst| := abs_pos.mpr hτ_ne
      have hτ_le : |p.fst - q.fst| ≤ 1 := htime q.fst hqt p.fst hpt
      have hδ_le : ‖p.snd - q.snd‖ ≤ 1 := by
        rw [← hpsnd, ← hqsnd]; exact hspace q.fst hqt p.fst hpt
      let u : ℝ := max |p.fst - q.fst| (‖p.snd - q.snd‖ ^ α)
      have hu_pos : 0 < u := lt_max_of_lt_left hτ_pos
      have hu_le : u ≤ 1 := max_le hτ_le
        (Real.rpow_le_one (norm_nonneg _) hδ_le hX.alpha_pos.le)
      have hpq_eq : p - q = WithLp.toLp 2 (p.fst - q.fst, p.snd - q.snd) := by
        apply WithLp.ofLp_injective 2; rfl
      have hker_u : rangeDiffKernel P X β (p - q) ≤
          ENNReal.ofReal (C_ker * u ^ (-β / α)) := by
        rw [hpq_eq]
        obtain ⟨hb1, hb2⟩ := hker (p.fst - q.fst) (p.snd - q.snd) hτ_pos
        rcases le_total (‖p.snd - q.snd‖ ^ α) |p.fst - q.fst| with hle | hge
        · rw [show u = |p.fst - q.fst| from max_eq_left hle]
          exact hb1.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
        · have hδ_pos : 0 < ‖p.snd - q.snd‖ := by
            by_contra! h0
            have h0' : ‖p.snd - q.snd‖ = 0 := le_antisymm h0 (norm_nonneg _)
            rw [h0', Real.zero_rpow hX.alpha_pos.ne'] at hge
            linarith
          have hu_pow : u ^ (-β / α) = ‖p.snd - q.snd‖ ^ (-β) := by
            rw [show u = ‖p.snd - q.snd‖ ^ α from max_eq_right hge, ← Real.rpow_mul hδ_pos.le]
            congr 1
            field_simp [hX.alpha_pos.ne']
          rw [hu_pow]
          exact (hb2 hge).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      obtain ⟨k, hlo, hhi⟩ := exists_dyadic_shell_pos hu_pos hu_le
      have hq_Uk : q ∈ Uk k := by
        refine ⟨(le_max_left _ _).trans hhi, ?_⟩
        have h1 : ‖p.snd - q.snd‖ = (‖p.snd - q.snd‖ ^ α) ^ (1 / α) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hX.alpha_pos.ne', Real.rpow_one]
        rw [h1]
        exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) α)
          ((le_max_right _ _).trans hhi) (one_div_nonneg.mpr hX.alpha_pos.le)
      have hwk_ge : ENNReal.ofReal (C_ker * u ^ (-β / α)) ≤ wk k := by
        have hpow_le : u ^ (-β / α) ≤ (2 : ℝ) ^ (β / α) * ((2 : ℝ) ^ (β / α)) ^ k := by
          calc u ^ (-β / α) ≤ ((2 : ℝ)⁻¹ ^ (k + 1)) ^ (-β / α) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hlo.le
                  (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ0.le) hX.alpha_pos.le)
            _ = (2 : ℝ) ^ (β / α) * ((2 : ℝ) ^ (β / α)) ^ k := by
                rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
                  ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two,
                  show -(((k + 1 : ℕ) : ℝ) * (-β / α)) =
                    β / α + (k : ℝ) * (β / α) by push_cast; ring,
                  Real.rpow_add zero_lt_two, mul_comm (k : ℝ),
                  Real.rpow_mul zero_le_two, Real.rpow_natCast]
        calc ENNReal.ofReal (C_ker * u ^ (-β / α))
            ≤ ENNReal.ofReal ((C_ker * (2 : ℝ) ^ (β / α)) * ((2 : ℝ) ^ (β / α)) ^ k) :=
              ENNReal.ofReal_le_ofReal (by
                calc C_ker * u ^ (-β / α)
                    ≤ C_ker * ((2 : ℝ) ^ (β / α) * ((2 : ℝ) ^ (β / α)) ^ k) :=
                      mul_le_mul_of_nonneg_left hpow_le hC_ker_pos.le
                  _ = _ := by ring)
          _ = wk k := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
      exact hker_u.trans (hwk_ge.trans (by
        rw [← indicator_of_mem hq_Uk (fun _ ↦ wk k)]
        exact le_tsum (fun m ↦ (Uk m).indicator (fun _ ↦ wk m) q) k))
    calc (∫⁻ q, rangeDiffKernel P X β (p - q) ∂μ)
        ≤ ∫⁻ q, ∑' k : ℕ, (Uk k).indicator (fun _ ↦ wk k) q ∂μ := lintegral_mono_ae hpt_bound
      _ = ∑' k : ℕ, wk k * μ (Uk k) := by
          rw [lintegral_tsum fun k ↦ (measurable_const.indicator (hUk_meas k)).aemeasurable]
          exact tsum_congr fun k ↦ by rw [lintegral_indicator (hUk_meas k), setLIntegral_const]
      _ ≤ ∑' k : ℕ, wk k *
            (N_near * ENNReal.ofReal C_F * ENNReal.ofReal ((2 : ℝ) ^ (-θ)) ^ k) :=
          tsum_le_tsum fun k ↦ mul_le_mul_right (hcell_meas k p) _
      _ = ∑' k : ℕ, K_tot * r_geo ^ k := by
          refine tsum_congr fun k ↦ ?_
          have hr_k : ENNReal.ofReal ((2 : ℝ) ^ (β / α)) ^ k *
              ENNReal.ofReal ((2 : ℝ) ^ (-θ)) ^ k = r_geo ^ k := by
            rw [← mul_pow, ← ENNReal.ofReal_mul (by positivity),
              ← Real.rpow_add zero_lt_two, ← sub_eq_add_neg]
          dsimp [wk, K_tot]
          calc ENNReal.ofReal (C_ker * (2 : ℝ) ^ (β / α)) *
                ENNReal.ofReal ((2 : ℝ) ^ (β / α)) ^ k *
                (N_near * ENNReal.ofReal C_F * ENNReal.ofReal ((2 : ℝ) ^ (-θ)) ^ k)
              = ENNReal.ofReal (C_ker * (2 : ℝ) ^ (β / α)) * (N_near * ENNReal.ofReal C_F) *
                  (ENNReal.ofReal ((2 : ℝ) ^ (β / α)) ^ k *
                    ENNReal.ofReal ((2 : ℝ) ^ (-θ)) ^ k) := by ring
            _ = ENNReal.ofReal (C_ker * (2 : ℝ) ^ (β / α)) * (N_near * ENNReal.ofReal C_F) *
                  r_geo ^ k := by rw [hr_k]
      _ = M_pot := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  calc diffKernelEnergy μ (rangeDiffKernel P X β)
      ≤ ∫⁻ _p, M_pot ∂μ := lintegral_mono_ae (hG_ae.mono hpot_le)
    _ = M_pot := by simp
    _ < ⊤ := hM_lt

private lemma thm_range_lower_bound_unitTime {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    (htime : ∀ s ∈ T, ∀ t ∈ T, |t - s| ≤ 1) (hspace : ∀ s ∈ T, ∀ t ∈ T, ‖f t - f s‖ ≤ 1) :
    ∀ᵐ ω ∂P,
      (ENNReal.ofReal (min α 1) * parabolicHausdorffDim d α (graphOn f T)) ⊓ (d : ℝ≥0∞) ≤
        dimH (rangeOn (fun t ↦ X t ω + f t) T) := by
  let L : ℝ≥0∞ :=
    (ENNReal.ofReal (min α 1) * parabolicHausdorffDim d α (graphOn f T)) ⊓ (d : ℝ≥0∞)
  have mα_pos : 0 < min α 1 := lt_min hX.alpha_pos zero_lt_one
  have hrat : ∀ q : ℚ, 0 < (q : ℝ) → ENNReal.ofReal (q : ℝ) < L →
      ∀ᵐ ω ∂P, ENNReal.ofReal (q : ℝ) ≤ dimH (rangeOn (fun t ↦ X t ω + f t) T) := by
    intro q hq0 hqL
    let β : ℝ := q
    have hβd : β < d := by
      have hlt_d : ENNReal.ofReal β < ENNReal.ofReal (d : ℝ) := by
        simpa using hqL.trans_le inf_le_right
      exact (ENNReal.ofReal_lt_ofReal_iff (hq0.trans_le
        ((ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg d)).mp hlt_d.le))).mp hlt_d
    have hβ_mul : ENNReal.ofReal β <
        ENNReal.ofReal (min α 1) * parabolicHausdorffDim d α (graphOn f T) :=
      hqL.trans_le inf_le_left
    have hdiv_lt : ENNReal.ofReal (β / min α 1) < parabolicHausdorffDim d α (graphOn f T) := by
      by_contra! hge
      have hmul := mul_le_mul_right hge (ENNReal.ofReal (min α 1))
      rw [← ENNReal.ofReal_mul mα_pos.le, mul_div_cancel₀ _ mα_pos.ne'] at hmul
      exact not_lt_of_ge hmul hβ_mul
    obtain ⟨g, hdiv_g, hg_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hdiv_lt
    have hβg : β / min α 1 < (g : ℝ) := by
      have hg_pos : 0 < (g : ℝ) :=
        NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (zero_le.trans_lt hdiv_g))
      exact (ENNReal.ofReal_lt_ofReal_iff hg_pos).mp (by rwa [ENNReal.ofReal_coe_nnreal])
    have hg_dim : ENNReal.ofReal (g : ℝ) < parabolicHausdorffDim d α (graphOn f T) := by
      rwa [ENNReal.ofReal_coe_nnreal]
    obtain ⟨μ, C_F, hprob, hμG, hCF, hFrost⟩ :=
      exists_parabolicFrostmanMeasure_of_dim_lt hX.alpha_pos
        (analyticSet_graphOn_of_measurable hf hT) hg_dim
    have hθ : β / α < (g : ℝ) / max α 1 := by
      have heq : β / α = (β / min α 1) / max α 1 := by
        rcases le_total α 1 with hα1 | hα1
        · simp [min_eq_left hα1, max_eq_right hα1]
        · rw [min_eq_right hα1, max_eq_left hα1, div_one]
      rw [heq]
      exact div_lt_div_of_pos_right hβg (lt_max_of_lt_right zero_lt_one)
    have hE := @diffKernelEnergy_lt_top_of_parabolicFrostman _ _ d P X α C β
      ((g : ℝ) / max α 1) C_F hX hq0 hβd hθ f T htime hspace μ hprob hμG hCF hFrost
    exact (@lemma_converted_kernel_range _ _ d P X α C β hX f hf T hT hT0 μ hprob hμG hE).2
  have hae_all : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 < (q : ℝ) → ENNReal.ofReal (q : ℝ) < L →
      ENNReal.ofReal (q : ℝ) ≤ dimH (rangeOn (fun t ↦ X t ω + f t) T) :=
    ae_all_iff.mpr fun q ↦ by
      by_cases hq : 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < L
      · exact (hrat q hq.1 hq.2).mono fun _ h _ _ ↦ h
      · exact ae_of_all P fun _ h1 h2 ↦ absurd ⟨h1, h2⟩ hq
  filter_upwards [hae_all] with ω hω
  by_contra! hlt
  obtain ⟨g₁, hdim_g₁, hg₁_L⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  obtain ⟨g₂, hg₁g₂, hg₂_L⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hg₁_L
  obtain ⟨q, hqg₁, hqg₂⟩ := exists_rat_btwn (show (g₁ : ℝ) < (g₂ : ℝ) from by exact_mod_cast hg₁g₂)
  have hq_pos : 0 < (q : ℝ) := g₁.coe_nonneg.trans_lt hqg₁
  have hqL : ENNReal.ofReal (q : ℝ) < L :=
    ((ENNReal.ofReal_lt_ofReal_iff (hq_pos.le.trans_lt hqg₂)).mpr hqg₂).trans
      (ENNReal.ofReal_coe_nnreal.trans_lt hg₂_L)
  have hdim_q : dimH (rangeOn (fun t ↦ X t ω + f t) T) < ENNReal.ofReal (q : ℝ) := by
    have hlt_q : ENNReal.ofReal (g₁ : ℝ) < ENNReal.ofReal (q : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hqg₁
    exact hdim_g₁.trans (ENNReal.ofReal_coe_nnreal ▸ hlt_q)
  exact not_lt_of_ge (hω q hq_pos hqL) hdim_q

/-- Unified extended-real almost-sure lower bound on the Hausdorff dimension of the drifted range
(`0 < α ≤ 2`): for any Borel set `T ⊆ [0, ∞)`, any isotropic `α`-stable Lévy process `X` in `ℝ^d`,
and any Borel measurable `f : ℝ → ℝ^d` with `∀ t ∈ T, dist (f t) x₀ ≤ 1 / 2`, almost surely
`(ENNReal.ofReal (min α 1) * φ_α) ⊓ d ≤ dimH (rangeOn (fun t ↦ X t ω + f t) T)`, where
`φ_α = parabolicHausdorffDim d α (graphOn f T)`. -/
theorem thm_range_lower_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hf_bd : ∀ t ∈ T, dist (f t) x₀ ≤ 1 / 2) :
    ∀ᵐ ω ∂P,
      (ENNReal.ofReal (min α 1) * parabolicHausdorffDim d α (graphOn f T)) ⊓ (d : ℝ≥0∞) ≤
        dimH (rangeOn (fun t ↦ X t ω + f t) T) := by
  let Tm : ℕ → Set ℝ := fun m ↦ T ∩ Ico (m : ℝ) ((m : ℝ) + 1)
  have hT_union : T = ⋃ m : ℕ, Tm m := by
    ext t; simp only [Tm, mem_iUnion, mem_inter_iff, mem_Ico]
    refine ⟨fun ht ↦ ⟨⌊t⌋₊, ht, Nat.floor_le (hT0 ht), Nat.lt_floor_add_one t⟩,
      fun ⟨_, ht, _⟩ ↦ ht⟩
  have hpiece : ∀ m : ℕ, ∀ᵐ ω ∂P,
      (ENNReal.ofReal (min α 1) * parabolicHausdorffDim d α (graphOn f (Tm m))) ⊓ (d : ℝ≥0∞) ≤
        dimH (rangeOn (fun t ↦ X t ω + f t) (Tm m)) := fun m ↦ by
    refine thm_range_lower_bound_unitTime hX hf (hT.inter measurableSet_Ico)
      (inter_subset_left.trans hT0) (fun s hs t ht ↦ ?_) (fun s hs t ht ↦ ?_)
    · exact abs_le.mpr ⟨by linarith [hs.2.2, ht.2.1], by linarith [ht.2.2, hs.2.1]⟩
    · rw [← dist_eq_norm]
      calc dist (f t) (f s) ≤ dist (f t) x₀ + dist x₀ (f s) := dist_triangle _ _ _
        _ = dist (f t) x₀ + dist (f s) x₀ := by rw [dist_comm x₀]
        _ ≤ 1 / 2 + 1 / 2 := add_le_add (hf_bd t ht.1) (hf_bd s hs.1)
        _ = 1 := by norm_num
  filter_upwards [ae_all_iff.mpr hpiece] with ω hω
  have hφ : parabolicHausdorffDim d α (graphOn f T) =
      ⨆ m : ℕ, parabolicHausdorffDim d α (graphOn f (Tm m)) := by
    conv_lhs => rw [hT_union, graphOn_iUnion]
    exact parabolicHausdorffDim_iUnion _
  rw [hφ, ENNReal.mul_iSup]
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  have hr_left : r < ⨆ m : ℕ, ENNReal.ofReal (min α 1) *
      parabolicHausdorffDim d α (graphOn f (Tm m)) := hr.trans_le inf_le_left
  have hr_right : r < (d : ℝ≥0∞) := hr.trans_le inf_le_right
  obtain ⟨m, hm⟩ := lt_iSup_iff.mp hr_left
  exact (le_inf hm.le hr_right.le).trans
    ((hω m).trans (dimH_mono (rangeOn_mono _ inter_subset_left)))

/-- Extended-real almost-sure lower bound on the Hausdorff dimension of the drifted range in the
regime `α ∈ (0, 1]`: under the hypotheses of `thm_range_lower_bound`, almost surely
`(ENNReal.ofReal α * φ_α) ⊓ d ≤ dimH (rangeOn (fun t ↦ X t ω + f t) T)`. -/
theorem thm_range_lower_bound_le_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : α ≤ 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hf_bd : ∀ t ∈ T, dist (f t) x₀ ≤ 1 / 2) :
    ∀ᵐ ω ∂P,
      (ENNReal.ofReal α * parabolicHausdorffDim d α (graphOn f T)) ⊓ (d : ℝ≥0∞) ≤
        dimH (rangeOn (fun t ↦ X t ω + f t) T) := by
  simpa [min_eq_left hα1] using thm_range_lower_bound hX hf hT hT0 hf_bd

/-- Extended-real almost-sure lower bound on the Hausdorff dimension of the drifted range in the
regime `α ∈ [1, 2]`: under the hypotheses of `thm_range_lower_bound`, almost surely
`φ_α ⊓ d ≤ dimH (rangeOn (fun t ↦ X t ω + f t) T)`. -/
theorem thm_range_lower_bound_one_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : 1 ≤ α)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hf_bd : ∀ t ∈ T, dist (f t) x₀ ≤ 1 / 2) :
    ∀ᵐ ω ∂P,
      parabolicHausdorffDim d α (graphOn f T) ⊓ (d : ℝ≥0∞) ≤
        dimH (rangeOn (fun t ↦ X t ω + f t) T) := by
  simpa [min_eq_right hα1] using thm_range_lower_bound hX hf hT hT0 hf_bd

/-- Real-valued almost-sure lower bound on the Hausdorff dimension of the drifted range
(`0 < α ≤ 2`): under the hypotheses of `thm_range_lower_bound`, almost surely
`min (min α 1 * φ_α.toReal) d ≤ (dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal`. -/
theorem thm_range_lower_bound_toReal {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hf_bd : ∀ t ∈ T, dist (f t) x₀ ≤ 1 / 2) :
    ∀ᵐ ω ∂P,
      min (min α 1 * (parabolicHausdorffDim d α (graphOn f T)).toReal) d ≤
        (dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal := by
  have hmα_nn : 0 ≤ min α 1 := (lt_min hX.alpha_pos zero_lt_one).le
  have hφ_ne_top : parabolicHausdorffDim d α (graphOn f T) ≠ ⊤ :=
    parabolicHausdorffDim_ne_top hX.alpha_pos (graphOn f T)
  have hmul_ne_top : ENNReal.ofReal (min α 1) * parabolicHausdorffDim d α (graphOn f T) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_ne_top
  have hd_ne_top : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  filter_upwards [thm_range_lower_bound hX hf hT hT0 hf_bd] with ω hω
  have hdim_ne_top : dimH (rangeOn (fun t ↦ X t ω + f t) T) ≠ ⊤ :=
    (lt_of_le_of_lt (dimH_rangeOn_le_dim d (fun t ↦ X t ω + f t) T) hd_ne_top.lt_top).ne
  have hmono := ENNReal.toReal_mono hdim_ne_top hω
  rwa [ENNReal.toReal_inf hmul_ne_top hd_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hmα_nn, ENNReal.toReal_natCast] at hmono

/-- Real-valued almost-sure lower bound on the Hausdorff dimension of the drifted range in the
regime `α ∈ (0, 1]`: almost surely
`min (α * φ_α.toReal) d ≤ (dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal`. -/
theorem thm_range_lower_bound_toReal_le_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : α ≤ 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hf_bd : ∀ t ∈ T, dist (f t) x₀ ≤ 1 / 2) :
    ∀ᵐ ω ∂P,
      min (α * (parabolicHausdorffDim d α (graphOn f T)).toReal) d ≤
        (dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal := by
  simpa [min_eq_left hα1] using thm_range_lower_bound_toReal hX hf hT hT0 hf_bd

/-- Real-valued almost-sure lower bound on the Hausdorff dimension of the drifted range in the
regime `α ∈ [1, 2]`: almost surely
`min φ_α.toReal d ≤ (dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal`. -/
theorem thm_range_lower_bound_toReal_one_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : 1 ≤ α)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hf_bd : ∀ t ∈ T, dist (f t) x₀ ≤ 1 / 2) :
    ∀ᵐ ω ∂P,
      min (parabolicHausdorffDim d α (graphOn f T)).toReal d ≤
        (dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal := by
  simpa [min_eq_right hα1] using thm_range_lower_bound_toReal hX hf hT hT0 hf_bd

/-- Exact extended-real almost-sure Hausdorff dimension formula for the drifted range under a
unit-diameter spatial bound (`∀ t ∈ T, dist (f t) x₀ ≤ 1 / 2`): almost surely
`dimH (rangeOn (fun t ↦ X t ω + f t) T) = (ENNReal.ofReal (min α 1) * φ_α) ⊓ d`. -/
theorem thm_range_dim_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hf_bd : ∀ t ∈ T, dist (f t) x₀ ≤ 1 / 2) :
    ∀ᵐ ω ∂P, dimH (rangeOn (fun t ↦ X t ω + f t) T) =
      (ENNReal.ofReal (min α 1) * parabolicHausdorffDim d α (graphOn f T)) ⊓ (d : ℝ≥0∞) := by
  filter_upwards [thm_range_upper_bound hX f hT0, thm_range_lower_bound hX hf hT hT0 hf_bd]
    with ω hup hlo
  exact le_antisymm hup hlo

/-- Exact real-valued almost-sure Hausdorff dimension formula for the drifted range under a
unit-diameter spatial bound (`∀ t ∈ T, dist (f t) x₀ ≤ 1 / 2`): almost surely
`(dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal = min (min α 1 * φ_α.toReal) d`. -/
theorem thm_range_dim_toReal_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hf_bd : ∀ t ∈ T, dist (f t) x₀ ≤ 1 / 2) :
    ∀ᵐ ω ∂P, (dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal =
      min (min α 1 * (parabolicHausdorffDim d α (graphOn f T)).toReal) d := by
  filter_upwards [thm_range_upper_bound_toReal hX f hT0,
    thm_range_lower_bound_toReal hX hf hT hT0 hf_bd] with ω hup hlo
  exact le_antisymm hup hlo

/-! ### Intended-Domain Non-Vacuity Witness -/

/-- Non-vacuity check on the canonical multidimensional isotropic `α`-stable Lévy process
`canonicalStableProcess d α` (`α ∈ (0, 2]`) over `T = [0, 1]` with zero drift `f = 0`,
confirming that all hypotheses of `thm_range_upper_bound`, `thm_range_lower_bound`, and
`thm_range_dim_toReal_eq` are jointly satisfied on a genuine probability space. -/
theorem canonicalStableProcess_rangeOn_bounds_witness (d : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) :
    let f0 : ℝ → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
    IsProbabilityMeasure (stablePathMeasure d α 0) ∧
    (∀ᵐ ω ∂(stablePathMeasure d α 0),
      dimH (rangeOn (fun t ↦ canonicalStableProcess d α t ω + f0 t) (Icc 0 1)) =
        (ENNReal.ofReal (min α 1) *
          parabolicHausdorffDim d α (graphOn f0 (Icc 0 1))) ⊓ (d : ℝ≥0∞)) ∧
    (∀ᵐ ω ∂(stablePathMeasure d α 0),
      (dimH (rangeOn (fun t ↦ canonicalStableProcess d α t ω + f0 t) (Icc 0 1))).toReal =
        min (min α 1 * (parabolicHausdorffDim d α (graphOn f0 (Icc 0 1))).toReal) d) := by
  intro f0
  have hX := isIsotropicStableLevyProcess_canonicalStableProcess (d := d) hα0 hα2
  have hT : MeasurableSet (Icc (0 : ℝ) 1) := measurableSet_Icc
  have hT0 : Icc (0 : ℝ) 1 ⊆ Ici 0 := fun _ ht ↦ ht.1
  have hf_bd : ∀ t ∈ Icc (0 : ℝ) 1, dist (f0 t) (0 : EuclideanSpace ℝ (Fin d)) ≤ 1 / 2 := by
    intro _ _
    simp [f0]
  exact ⟨hX.isLevyProcess.isProbabilityMeasure,
    thm_range_dim_eq hX measurable_const hT hT0 hf_bd,
    thm_range_dim_toReal_eq hX measurable_const hT hT0 hf_bd⟩

end Papers.arxiv_2312_13800

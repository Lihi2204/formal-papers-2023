module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Dekking, Karoly Simon, Balazs
   Szekely, Nora Szekeres, "The interior of randomly perturbed self-similar sets on the line",
   arXiv:2305.00246, https://arxiv.org/abs/2305.00246, DOI:
   https://doi.org/10.1016/j.aim.2024.109724. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00246.DifferenceInteriorMain

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Main Theorems and Non-Vacuity Witnesses (`\label{thm:main}` and `\label{y48}`)

Formalizes the two main theorems in Section 2 and Section 4 of Michel Dekking, Károly Simon,
Balázs Székely, and Nóra Szekeres, *The interior of randomly perturbed self-similar sets on the
line* (`arXiv:2305.00246`), together with concrete non-vacuity instantiations in both the
supercritical (`s(F) > 1`) and subcritical (`1 / 2 < s(F) < 1`) regimes:

- `\label{thm:main}`: `Papers.arxiv_2305_00246.main_theorem`: if `F` is a random iterated
  function system with similarity dimension `1 < F.simDim`, then `interior (F.attractor ω)` is
  nonempty for `F.probMeasure`-almost every `ω`.
- `\label{y48}`: `Papers.arxiv_2305_00246.difference_interior`: if `F` is a random iterated
  function system with `1 / 2 < F.simDim`, then for `(F.probMeasure.prod F.probMeasure)`-almost
  every pair `(ω₁, ω₂)` of independent realizations, `interior (F.attractor ω₂ - F.attractor ω₁)`
  is nonempty.
- Concrete witnesses: `uniformTwoThirdsRIFS` (`s(F) > 1`) and `twoFifthsUniformRIFS`
  (`1 / 2 < s(F) < 1`), showing joint satisfaction of all theorem hypotheses on genuine `RandomIFS`
  instances.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2305_00246

private lemma probMeasure_goodSampleSet_ae {L : ℕ} (F : RandomIFS L) :
    ∀ᵐ ω : SampleSpace L ∂F.probMeasure, ω ∈ F.goodSampleSet := by
  rw [ae_iff]
  change F.probMeasure F.goodSampleSetᶜ = 0
  rw [measure_compl (measurableSet_goodSampleSet F) (measure_ne_top _ _),
    measure_univ, F.probMeasure_goodSampleSet_eq_one, tsub_self]

private lemma ae_preimage_of_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : Measurable f) (hmap : μ.map f = ν)
    {P : β → Prop} (hP : ∀ᵐ y ∂ν, P y) : ∀ᵐ x ∂μ, P (f x) := by
  rw [ae_iff] at hP ⊢
  let B := {y | ¬ P y}
  let S := toMeasurable ν B
  have hS_meas : MeasurableSet S := measurableSet_toMeasurable ν B
  have hS_zero : ν S = 0 := by rw [measure_toMeasurable]; exact hP
  refine measure_mono_null (s := f ⁻¹' B) (t := f ⁻¹' S)
    (fun x hx ↦ subset_toMeasurable ν B hx) ?_
  rw [← Measure.map_apply hf hS_meas, hmap, hS_zero]

private lemma ae_fst_probMeasure {L : ℕ} (F : RandomIFS L) {P : SampleSpace L → Prop}
    (hP : ∀ᵐ ω ∂F.probMeasure, P ω) :
    ∀ᵐ p : SampleSpace L × SampleSpace L ∂(F.probMeasure.prod F.probMeasure), P p.1 := by
  rw [ae_iff] at hP ⊢
  let B := {ω | ¬ P ω}
  let S := toMeasurable F.probMeasure B
  have hS_zero : F.probMeasure S = 0 := by rw [measure_toMeasurable]; exact hP
  refine measure_mono_null (t := S ×ˢ (univ : Set (SampleSpace L)))
    (fun p hp ↦ ⟨subset_toMeasurable F.probMeasure B hp, trivial⟩) ?_
  rw [Measure.prod_prod, hS_zero, zero_mul]

private lemma ae_snd_probMeasure {L : ℕ} (F : RandomIFS L) {P : SampleSpace L → Prop}
    (hP : ∀ᵐ ω ∂F.probMeasure, P ω) :
    ∀ᵐ p : SampleSpace L × SampleSpace L ∂(F.probMeasure.prod F.probMeasure), P p.2 := by
  rw [ae_iff] at hP ⊢
  let B := {ω | ¬ P ω}
  let S := toMeasurable F.probMeasure B
  have hS_zero : F.probMeasure S = 0 := by rw [measure_toMeasurable]; exact hP
  refine measure_mono_null (t := (univ : Set (SampleSpace L)) ×ˢ S)
    (fun p hp ↦ ⟨trivial, subset_toMeasurable F.probMeasure B hp⟩) ?_
  rw [Measure.prod_prod, hS_zero, mul_zero]

/-! ### Main Theorem -/

/-- **Main Theorem**: if `F` is a random iterated function system on `ℝ`
with `0 < L` and similarity dimension `1 < F.simDim`, then `interior (F.attractor ω)` is nonempty
for `F.probMeasure`-almost every realization `ω`. -/
theorem main_theorem {L : ℕ} (hL : 0 < L) (F : RandomIFS L) (hdim : 1 < F.simDim) :
    ∀ᵐ ω : SampleSpace L ∂F.probMeasure, (interior (F.attractor ω)).Nonempty := by
  have hε : 0 < (F.simDim - 1) / 2 := by linarith
  obtain ⟨n, hn, U, a, hU, ha0, ha1, hr, hsub, hdimH⟩ := exists_homogeneous_subRIFS hL F hε
  let H := F.subsystem n hn U
  let π := F.subsystemMap n U
  have hH_dim : 1 < H.simDim := by linarith
  have haeH : ∀ᵐ ω : SampleSpace L ∂F.probMeasure, (interior (H.attractor (π ω))).Nonempty :=
    ae_preimage_of_map_eq (F.measurable_subtreeMap _) (F.map_subsystemMap_eq_probMeasure n hn U)
      (homogeneous_ae_nonempty_interior_of_one_lt_simDim hU.card_pos H ha0 ha1 hr hH_dim)
  filter_upwards [haeH, probMeasure_goodSampleSet_ae F] with ω hH_int hgood
  exact hH_int.mono (interior_mono (hsub ω hgood))

/-! ### Difference-Set Interior Theorem -/

/-- **Difference-Set Interior Theorem**: if `F` is a random iterated function
system on `ℝ` with `0 < L` and similarity dimension `1 / 2 < F.simDim`, then for two independent
realizations `(ω₁, ω₂)` distributed according to `F.probMeasure.prod F.probMeasure`, the algebraic
difference `F.attractor ω₂ - F.attractor ω₁` almost surely has nonempty interior. -/
theorem difference_interior {L : ℕ} (hL : 0 < L) (F : RandomIFS L) (hdim : 1 / 2 < F.simDim) :
    ∀ᵐ p : SampleSpace L × SampleSpace L ∂(F.probMeasure.prod F.probMeasure),
      (interior (F.attractor p.2 - F.attractor p.1)).Nonempty := by
  rcases le_or_gt F.simDim 1 with hle1 | hgt1
  · obtain ⟨M, hM, H, π, a, hπ_meas, hπ_map, ha0, ha1, hr, hsub, hH_lo, hH_hi⟩ :=
      exists_strictSubcritical_homogeneous_subRIFS hL F hdim hle1
    have hprod_map :
        (F.probMeasure.prod F.probMeasure).map (Prod.map π π) =
          H.probMeasure.prod H.probMeasure := by
      rw [← Measure.map_prod_map _ _ hπ_meas hπ_meas, hπ_map]
    have haeH := ae_preimage_of_map_eq (hπ_meas.prodMap hπ_meas) hprod_map
      (ae_nonempty_interior_difference_of_subcritical_homogeneous hM H ha0 ha1 hr hH_lo hH_hi)
    have hae_good : ∀ᵐ p : SampleSpace L × SampleSpace L ∂(F.probMeasure.prod F.probMeasure),
        p.1 ∈ F.goodSampleSet ∧ p.2 ∈ F.goodSampleSet :=
      (ae_fst_probMeasure F (probMeasure_goodSampleSet_ae F)).and
        (ae_snd_probMeasure F (probMeasure_goodSampleSet_ae F))
    filter_upwards [haeH, hae_good] with p hH_int ⟨hp1, hp2⟩
    refine hH_int.mono (interior_mono ?_)
    rintro _ ⟨y, hy, x, hx, rfl⟩
    exact ⟨y, hsub p.2 hp2 hy, x, hsub p.1 hp1 hx, rfl⟩
  · have hae2 : ∀ᵐ p : SampleSpace L × SampleSpace L ∂(F.probMeasure.prod F.probMeasure),
        (interior (F.attractor p.2)).Nonempty :=
      ae_snd_probMeasure F (main_theorem hL F hgt1)
    have hae1 : ∀ᵐ p : SampleSpace L × SampleSpace L ∂(F.probMeasure.prod F.probMeasure),
        p.1 ∈ F.goodSampleSet :=
      ae_fst_probMeasure F (probMeasure_goodSampleSet_ae F)
    filter_upwards [hae2, hae1] with p ⟨y, hy⟩ _
    obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
    let x : ℝ := F.codingMap p.1 (fun _ ↦ ⟨0, hL⟩)
    have hx_mem : x ∈ F.attractor p.1 := ⟨fun _ ↦ ⟨0, hL⟩, rfl⟩
    have hsub_ball : Metric.ball (y - x) δ ⊆ F.attractor p.2 - F.attractor p.1 := by
      intro z hz
      have hzx : z + x ∈ Metric.ball y δ := by
        rw [Metric.mem_ball, Real.dist_eq] at hz ⊢
        simpa [sub_sub_eq_add_sub, add_sub_right_comm] using hz
      exact ⟨z + x, interior_subset (hball hzx), x, hx_mem, add_sub_cancel_right z x⟩
    exact ⟨y - x, (Metric.isOpen_ball.subset_interior_iff.2 hsub_ball) (Metric.mem_ball_self hδ0)⟩

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete subcritical `RandomIFS 2` with contraction ratios `2/5` and independent
`Uniform(-1/4, 1/4)` translations, satisfying `1 / 2 < simDim < 1`. -/
noncomputable def twoFifthsUniformRIFS : RandomIFS 2 :=
  { r := fun _ ↦ 2 / 5, t := fun _ ↦ 0, θ := fun _ ↦ 1 / 4, φ := fun _ ↦ uniformQuarterDensity,
    law := Measure.pi (fun _ : Fin 2 ↦
      volume.withDensity (fun x ↦ ENNReal.ofReal (uniformQuarterDensity x))),
    isProb_law := by
      have _ := isOpenIntervalDensity_uniformQuarterDensity.isProbabilityMeasure_withDensity
      infer_instance,
    r_ne_zero := fun _ ↦ by norm_num, abs_r_lt_one := fun _ ↦ by norm_num,
    isDensity := fun _ ↦ isOpenIntervalDensity_uniformQuarterDensity,
    marginal_law := fun i ↦ by
      have _ := isOpenIntervalDensity_uniformQuarterDensity.isProbabilityMeasure_withDensity
      exact (measurePreserving_eval _ i).map_eq }

/-- `twoFifthsUniformRIFS` has similarity dimension strictly greater than `1 / 2`. -/
theorem one_half_lt_simDim_twoFifthsUniformRIFS : 1 / 2 < twoFifthsUniformRIFS.simDim := by
  rw [twoFifthsUniformRIFS.lt_simDim_iff (by norm_num)]
  simp only [twoFifthsUniformRIFS, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
  have h1 : (1 : ℝ) < (2 * (2 / 5 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  by_contra hle; push Not at hle
  have hnn : 0 ≤ 2 * (2 / 5 : ℝ) ^ (1 / 2 : ℝ) := by positivity
  nlinarith

/-- `twoFifthsUniformRIFS` has similarity dimension strictly less than `1`. -/
theorem simDim_twoFifthsUniformRIFS_lt_one : twoFifthsUniformRIFS.simDim < 1 := by
  rw [twoFifthsUniformRIFS.simDim_lt_iff (by norm_num)]
  simp [twoFifthsUniformRIFS]; norm_num

/-- Non-vacuity instantiation of `main_theorem` on `uniformTwoThirdsRIFS`. -/
theorem main_theorem_uniformTwoThirdsRIFS :
    ∀ᵐ ω : SampleSpace 2 ∂uniformTwoThirdsRIFS.probMeasure,
      (interior (uniformTwoThirdsRIFS.attractor ω)).Nonempty :=
  main_theorem (by norm_num) uniformTwoThirdsRIFS one_lt_simDim_uniformTwoThirdsRIFS

/-- Non-vacuity instantiation of `difference_interior` on `twoFifthsUniformRIFS`
in the subcritical regime `1 / 2 < simDim < 1`. -/
theorem difference_interior_twoFifthsUniformRIFS :
    ∀ᵐ p : SampleSpace 2 × SampleSpace 2
        ∂(twoFifthsUniformRIFS.probMeasure.prod twoFifthsUniformRIFS.probMeasure),
      (interior (twoFifthsUniformRIFS.attractor p.2 -
        twoFifthsUniformRIFS.attractor p.1)).Nonempty :=
  difference_interior (by norm_num) twoFifthsUniformRIFS one_half_lt_simDim_twoFifthsUniformRIFS

/-- Non-vacuity instantiation of `difference_interior` on `uniformTwoThirdsRIFS`
in the supercritical regime `1 < simDim`. -/
theorem difference_interior_uniformTwoThirdsRIFS :
    ∀ᵐ p : SampleSpace 2 × SampleSpace 2
        ∂(uniformTwoThirdsRIFS.probMeasure.prod uniformTwoThirdsRIFS.probMeasure),
      (interior (uniformTwoThirdsRIFS.attractor p.2 -
        uniformTwoThirdsRIFS.attractor p.1)).Nonempty :=
  difference_interior (by norm_num) uniformTwoThirdsRIFS
    (by linarith [one_lt_simDim_uniformTwoThirdsRIFS])

end Papers.arxiv_2305_00246

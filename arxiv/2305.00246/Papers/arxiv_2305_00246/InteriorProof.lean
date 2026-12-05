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

public import Papers.arxiv_2305_00246.BranchingProcess

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Nonempty Interior for Supercritical Homogeneous RIFSs

Formalization of Section 7 of Michel Dekking, Károly Simon, Balázs Székely, and Nóra Szekeres,
*The interior of randomly perturbed self-similar sets on the line* (`arXiv:2305.00246`), proving
that every homogeneous RIFS with `1 < simDim` almost surely has an attractor with nonempty
interior.

## Main declarations and source correspondence

- `\label{y68}`: `Papers.arxiv_2305_00246.ell1Min`, `Papers.arxiv_2305_00246.Nfunc`,
  `Papers.arxiv_2305_00246.Nfunc_pos`, `Papers.arxiv_2305_00246.Nfunc_tendsto_atTop`.
- `\label{lem:34}`: `Papers.arxiv_2305_00246.integral_landingBranchCount_preTypeSpace`,
  `Papers.arxiv_2305_00246.lemma_34`.
- `\label{fact:meas}`: `Papers.arxiv_2305_00246.measurableSet_forall_Icc_branchCount_ge`,
  `Papers.arxiv_2305_00246.fact_meas`.
- Grid partition and conditioned events:
  `Papers.arxiv_2305_00246.gridCount`, `Papers.arxiv_2305_00246.gridInterval`,
  `Papers.arxiv_2305_00246.omegaPrefixEvent`, `Papers.arxiv_2305_00246.omegaEvent`,
  `Papers.arxiv_2305_00246.aSeq`.
- `\label{y59}` & `\label{lem:last}`: `Papers.arxiv_2305_00246.cramer_step_cond`,
  `Papers.arxiv_2305_00246.lemma_last`.
- `\label{y79}`: `Papers.arxiv_2305_00246.homogeneous_ae_nonempty_interior_of_one_lt_simDim`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2305_00246

/-! ### Part 1: Parameters `\ell_1`, `N(n)`, integral identity, and Lemma `\label{lem:34}` -/

section Lemma34

/-- Minimum length `\ell_1` of the connected components `[α_i + δ, β_i - δ]` of `typeSpace a t θ δ`.
Defaults to `0` if `preTypeCompCount a t θ = 0`. -/
noncomputable def ell1Min {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (δ : ℝ) : ℝ :=
  if h : 0 < preTypeCompCount a t θ then Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, h⟩⟩)
    fun i ↦ (compRight a t θ i - δ) - (compLeft a t θ i + δ) else 0

lemma ell1Min_le {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (δ : ℝ) (h : 0 < preTypeCompCount a t θ)
    (i : Fin (preTypeCompCount a t θ)) :
    ell1Min a t θ δ ≤ (compRight a t θ i - δ) - (compLeft a t θ i + δ) := by
  rw [ell1Min, dite_eq_left h]; exact Finset.inf'_le _ (Finset.mem_univ i)

lemma ell1Min_pos {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (t : Fin L → ℝ)
    {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < epsGeom a t θ) :
    0 < ell1Min a t θ δ := by
  rw [ell1Min, dite_eq_left (preTypeCompCount_pos hL ha0 ha1 t hθ), Finset.lt_inf'_iff]
  exact fun i _ ↦ by linarith [compLeft_add_eps_lt_compRight_sub_eps hL ha0 ha1 t hθ hδ0 hδ i]

lemma typeSpace_subset_typeSpace_of_le {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) {δ₁ δ₂ : ℝ} (hδ1 : 0 < δ₁)
    (hle : δ₁ ≤ δ₂) : typeSpace a t θ δ₂ ⊆ typeSpace a t θ δ₁ := fun x hx ↦ by
  rw [typeSpace_eq_iUnion_Icc hL ha0 ha1 t hθ (lt_of_lt_of_le hδ1 hle)] at hx
  rw [typeSpace_eq_iUnion_Icc hL ha0 ha1 t hθ hδ1]
  rcases mem_iUnion.1 hx with ⟨i, h1, h2⟩; exact mem_iUnion.2 ⟨i, by linarith, by linarith⟩

lemma volume_real_typeSpace_pos {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < epsGeom a t θ) : 0 < volume.real (typeSpace a t θ δ) := by
  let i₀ : Fin (preTypeCompCount a t θ) := ⟨0, preTypeCompCount_pos hL ha0 ha1 t hθ⟩
  have hsub : Icc (compLeft a t θ i₀ + δ) (compRight a t θ i₀ - δ) ⊆ typeSpace a t θ δ := by
    rw [typeSpace_eq_iUnion_Icc hL ha0 ha1 t hθ hδ0]; exact fun _ hx ↦ mem_iUnion.2 ⟨i₀, hx⟩
  have hlt := compLeft_add_eps_lt_compRight_sub_eps hL ha0 ha1 t hθ hδ0 hδ i₀
  exact lt_of_lt_of_le (by rw [Real.volume_real_Icc_of_le hlt.le]; linarith)
    (measureReal_mono hsub (isCompact_typeSpace hL ha0 ha1 t hθ hδ0).measure_lt_top.ne)

/-- Branching-count threshold `N(n) := \frac{\mathrm{Leb}(W)}{2(\beta - \alpha)} (L a)^n`. -/
noncomputable def Nfunc {L : ℕ} (a α β ε η : ℝ) (H : RandomIFS L) (n : ℕ) : ℝ :=
  (volume.real (typeSpace a H.t H.θ (ε + η)) / (2 * (β - α))) * ((L : ℝ) * a) ^ n

lemma Nfunc_def {L : ℕ} (a α β ε η : ℝ) (H : RandomIFS L) (n : ℕ) : Nfunc a α β ε η H n =
    (volume.real (typeSpace a H.t H.θ (ε + η)) / (2 * (β - α))) * ((L : ℝ) * a) ^ n := rfl

lemma Nfunc_pos {L : ℕ} (hL : 0 < L) (H : RandomIFS L) {a α β ε η : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hαβ : α < β) (hεη0 : 0 < ε + η) (hεη : ε + η < epsGeom a H.t H.θ) (n : ℕ) :
    0 < Nfunc a α β ε η H n := by
  have := volume_real_typeSpace_pos hL ha0 ha1 H.t (fun i ↦ (H.isDensity i).θ_pos) hεη0 hεη
  rw [Nfunc_def]; positivity

lemma Nfunc_tendsto_atTop {L : ℕ} (hL : 0 < L) (H : RandomIFS L) {a α β ε η : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hαβ : α < β) (hεη0 : 0 < ε + η) (hεη : ε + η < epsGeom a H.t H.θ)
    (hLa : 1 < (L : ℝ) * a) : Tendsto (Nfunc a α β ε η H) atTop atTop := by
  have := volume_real_typeSpace_pos hL ha0 ha1 H.t (fun i ↦ (H.isDensity i).θ_pos) hεη0 hεη
  exact (tendsto_pow_atTop_atTop_of_one_lt hLa).const_mul_atTop (by positivity)

/-- Prefix good sample event restricting coordinates on words of length `< n`. -/
def goodPrefixSet {L : ℕ} (H : RandomIFS L) (n : ℕ) : Set (SampleSpace L) :=
  {ω | ∀ p : List (Fin L), p.length < n → ∀ i : Fin L, ω p i ∈ Ioo (H.t i - H.θ i) (H.t i + H.θ i)}

lemma goodSampleSet_subset_goodPrefixSet {L : ℕ} (H : RandomIFS L) (n : ℕ) :
    H.goodSampleSet ⊆ goodPrefixSet H n := fun _ hω p _ i ↦ hω p i

lemma measurableSet_goodPrefixSet {L : ℕ} (H : RandomIFS L) (n : ℕ) :
    MeasurableSet (goodPrefixSet H n) := by
  rw [show goodPrefixSet H n = ⋂ p : List (Fin L), ⋂ _ : p.length < n, ⋂ i : Fin L,
      (fun ω : SampleSpace L ↦ ω p i) ⁻¹' Ioo (H.t i - H.θ i) (H.t i + H.θ i) by
    ext ω; simp [goodPrefixSet]]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun i ↦
    measurableSet_Ioo.preimage ((measurable_pi_apply i).comp (measurable_pi_apply _))

lemma probMeasure_goodPrefixSet_eq_one {L : ℕ} (H : RandomIFS L) (n : ℕ) :
    H.probMeasure (goodPrefixSet H n) = 1 :=
  le_antisymm prob_le_one (H.probMeasure_goodSampleSet_eq_one.symm.trans_le
    (measure_mono (goodSampleSet_subset_goodPrefixSet H n)))

private lemma exists_goodSample_of_mem_goodPrefixSet {L : ℕ} (H : RandomIFS L) {n : ℕ}
    {ω : SampleSpace L} (hω : ω ∈ goodPrefixSet H n) :
    ∃ ω' ∈ H.goodSampleSet, ∀ p : List (Fin L), p.length < n → ω' p = ω p := by
  classical
  refine ⟨fun p i ↦ if p.length < n then ω p i else H.t i, fun p i ↦ ?_,
    fun p hp ↦ by ext i; simp [hp]⟩
  dsimp only; split_ifs with hp; exacts [hω p hp i,
    by have := (H.isDensity i).θ_pos; exact ⟨by linarith, by linarith⟩]

private lemma rWord_homogeneous_ofFn {L : ℕ} {H : RandomIFS L} {a : ℝ} (hr : ∀ i, H.r i = a)
    {n : ℕ} (w : Fin n → Fin L) : H.rWord (List.ofFn w) = a ^ n := by
  rw [rWord_homogeneous hr (List.ofFn w), List.length_ofFn]

private lemma volume_real_iterMap_image {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a)
    (hr : ∀ i, H.r i = a) (ω : SampleSpace L) (n : ℕ) (w : Fin n → Fin L) (W : Set ℝ) :
    volume.real (H.iterMap ω (List.ofFn w) '' W) = a ^ n * volume.real W := by
  have himg : H.iterMap ω (List.ofFn w) '' W =
      (fun z : ℝ ↦ z + H.TWord ω (List.ofFn w)) '' ((a ^ n) • W) := by
    ext x; simp only [mem_image, RandomIFS.iterMap_def, rWord_homogeneous_ofFn hr w, mem_smul_set,
      smul_eq_mul]
    exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨_, ⟨y, hy, rfl⟩, h⟩, fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, h⟩⟩
  rw [himg, image_add_right, Measure.real, measure_preimage_add_right,
    Measure.addHaar_smul_of_nonneg volume (pow_pos ha0 n).le, Module.finrank_self, pow_one,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos ha0 n).le, Measure.real]

private lemma landingBranchCount_cast_eq_sum {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L)
    (n : ℕ) (x : ℝ) (A : Set ℝ) : (landingBranchCount H ω n x A : ℝ) = ∑ w : Fin n → Fin L,
      @ite ℝ (iterInvMap H ω (List.ofFn w) x ∈ A) (Classical.propDecidable _) 1 0 := by
  classical
  rw [landingBranchCount_def, Finset.card_eq_sum_ones, Nat.cast_sum]; simp_rw [Nat.cast_one]
  rw [← Finset.univ_inter (landingBranchSet H ω n x A),
    ← Finset.sum_ite_mem Finset.univ _ fun _ ↦ (1 : ℝ)]
  exact Finset.sum_congr rfl fun w _ ↦ by simp only [mem_landingBranchSet]

private lemma landingBranchCount_eq_sum_indicator {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L)
    (n : ℕ) (W : Set ℝ) : (fun x ↦ (landingBranchCount H ω n x W : ℝ)) = fun x ↦
      ∑ w : Fin n → Fin L, (H.iterMap ω (List.ofFn w) '' W).indicator (fun _ ↦ (1 : ℝ)) x := by
  ext x; rw [landingBranchCount_cast_eq_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hiff : iterInvMap H ω (List.ofFn w) x ∈ W ↔ x ∈ H.iterMap ω (List.ofFn w) '' W :=
    ⟨fun hw ↦ ⟨_, hw, iterMap_iterInvMap H ω (List.ofFn w) x⟩,
     fun ⟨_, hy, hyx⟩ ↦ by rw [← hyx, iterInvMap_iterMap]; exact hy⟩
  by_cases hx : x ∈ H.iterMap ω (List.ofFn w) '' W <;> simp [hx, hiff]

/-- Integral of `landingBranchCount H ω n x W` over `preTypeSpace a H.t H.θ` equals
`((L : ℝ) * a) ^ n * volume.real W`. -/
theorem integral_landingBranchCount_preTypeSpace {L : ℕ} (hL : 0 < L) (H : RandomIFS L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a) {ω : SampleSpace L}
    (hω : ω ∈ H.goodSampleSet) {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (n : ℕ) :
    ∫ x in preTypeSpace a H.t H.θ,
      (landingBranchCount H ω n x (typeSpace a H.t H.θ (ε + η)) : ℝ) =
      ((L : ℝ) * a) ^ n * volume.real (typeSpace a H.t H.θ (ε + η)) := by
  have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos
  let T0 := preTypeSpace a H.t H.θ; let W := typeSpace a H.t H.θ (ε + η)
  have hT0_fin : volume T0 < ⊤ := (measure_mono (preTypeSpace_subset_Ioo_tilde hL ha0 ha1 H.t
    hθ)).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have himg_meas : ∀ w : Fin n → Fin L, MeasurableSet (H.iterMap ω (List.ofFn w) '' W) :=
    fun w ↦ ((isCompact_typeSpace hL ha0 ha1 H.t hθ (add_pos hε0 hη0)).image
      ((continuous_const.mul continuous_id).add continuous_const)).isClosed.measurableSet
  rw [landingBranchCount_eq_sum_indicator, integral_finsetSum _ fun w _ ↦
    (integrableOn_const hT0_fin.ne (C := (1 : ℝ))).mono'
      (measurable_const.indicator (himg_meas w)).aestronglyMeasurable.restrict
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; by_cases hx : x ∈ H.iterMap ω (List.ofFn w) '' W <;> simp [hx])]
  calc ∑ w : Fin n → Fin L,
        ∫ x in T0, (H.iterMap ω (List.ofFn w) '' W).indicator (fun _ ↦ (1 : ℝ)) x
      = ∑ w : Fin n → Fin L, volume.real (H.iterMap ω (List.ofFn w) '' W ∩ T0) :=
        Finset.sum_congr rfl fun w _ ↦ by
          rw [setIntegral_indicator (himg_meas w), setIntegral_const, smul_eq_mul, mul_one,
            inter_comm]
    _ = ∑ _w : Fin n → Fin L, a ^ n * volume.real W := Finset.sum_congr rfl fun w _ ↦ by
        have hsub_w : H.iterMap ω (List.ofFn w) '' W ⊆ T0 := by
          rintro _ ⟨_, hy, rfl⟩
          exact iterMap_mapsTo_preTypeSpace H hL ha0 ha1 hr hω n w
            (typeSpace_subset_preTypeSpace a H.t H.θ (ε + η) hy)
        rw [inter_eq_left.2 hsub_w, volume_real_iterMap_image H ha0 hr ω n w W]
    _ = ((L : ℝ) * a) ^ n * volume.real W := by
        simp [Finset.card_univ, nsmul_eq_mul, mul_pow, mul_assoc]

/-- **Lemma `\label{lem:34}`**: for every `ω ∈ H.goodSampleSet` and `n : ℕ`, there exists a
closed subinterval `[u, v] ⊆ T(0)` of length `a ^ n * (\ell_1 / 2)` on which
`N(n) < landingBranchCount H ω n x W`. -/
theorem lemma_34 {L : ℕ} (hL : 0 < L) (H : RandomIFS L) {a α β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr : ∀ i, H.r i = a) (hS : H.IsSupportingInterval α β) {ω : SampleSpace L}
    (hω : ω ∈ H.goodSampleSet) (n : ℕ) {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η)
    (hεη : ε + η < epsGeom a H.t H.θ) :
    ∃ u v : ℝ, u < v ∧ v - u = a ^ n * (ell1Min a H.t H.θ (ε + η) / 2) ∧
      Icc u v ⊆ preTypeSpace a H.t H.θ ∧ ∀ x ∈ Icc u v, Nfunc a α β ε η H n <
        (landingBranchCount H ω n x (typeSpace a H.t H.θ (ε + η)) : ℝ) := by
  classical
  have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos; have hεη0 := add_pos hε0 hη0
  let T0 := preTypeSpace a H.t H.θ; let W := typeSpace a H.t H.θ (ε + η)
  have hT0_open := isOpen_preTypeSpace hL ha0 ha1 H.t hθ
  have hT0_sub := preTypeSpace_subset_supporting_interval H hL ha0 ha1 hr hS
  have hT0_fin : volume T0 < ⊤ :=
    (measure_mono hT0_sub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hW_sub := typeSpace_subset_preTypeSpace a H.t H.θ (ε + η)
  have himg_comp : ∀ w : Fin n → Fin L, IsCompact (H.iterMap ω (List.ofFn w) '' W) := fun w ↦
    (isCompact_typeSpace hL ha0 ha1 H.t hθ hεη0).image
      ((continuous_const.mul continuous_id).add continuous_const)
  let U : Set ℝ := ⋃ w : Fin n → Fin L, H.iterMap ω (List.ofFn w) '' W
  have hU_closed : IsClosed U := (isCompact_iUnion himg_comp).isClosed
  have hU_sub : U ⊆ T0 := iUnion_subset fun w _ ⟨_, hy, h⟩ ↦
    h ▸ iterMap_mapsTo_preTypeSpace H hL ha0 ha1 hr hω n w (hW_sub hy)
  have hU_fin : volume U < ⊤ := (measure_mono hU_sub).trans_lt hT0_fin
  have hU_vol_lt : volume.real U < β - α := by
    have hdiff_ne : (T0 \ U).Nonempty := by_contra fun hnone ↦ by
      rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hnone
      rcases isClopen_iff.1 ⟨((Subset.antisymm hnone hU_sub).symm ▸ hU_closed : IsClosed T0),
        hT0_open⟩ with he | hu
      · exact (preTypeSpace_nonempty hL ha0 ha1 H.t hθ).ne_empty he
      · exact absurd (hT0_sub (hu ▸ mem_univ (β + 1))).2 (by linarith)
    have hunion : volume U + volume (T0 \ U) = volume T0 := by
      rw [← measure_union disjoint_sdiff_self_right
        (hT0_open.measurableSet.diff hU_closed.measurableSet), union_sdiff_cancel hU_sub]
    have hlt := (ENNReal.toReal_lt_toReal hU_fin.ne hT0_fin.ne).2 (hunion ▸
      ENNReal.lt_add_right hU_fin.ne ((hT0_open.sdiff hU_closed).measure_pos volume hdiff_ne).ne')
    exact lt_of_lt_of_le hlt ((measureReal_mono hT0_sub (by rw [Real.volume_Icc]; simp)).trans_eq
      (Real.volume_real_Icc_of_le hS.1.le))
  have hint_eq : ∫ x in T0, (landingBranchCount H ω n x W : ℝ) =
      2 * (β - α) * Nfunc a α β ε η H n := by
    rw [integral_landingBranchCount_preTypeSpace hL H ha0 ha1 hr hω hε0 hη0 n, Nfunc_def]
    have hβα : β - α ≠ 0 := sub_ne_zero.2 hS.1.ne'; field_simp [hβα]
  have hint_on : ∀ {S : Set ℝ}, volume S < ⊤ →
      IntegrableOn (fun x ↦ (landingBranchCount H ω n x W : ℝ)) S volume := fun hSfin ↦
    (integrableOn_const hSfin.ne (C := (L : ℝ) ^ n)).mono'
      ((by rw [landingBranchCount_eq_sum_indicator]; exact Finset.measurable_sum _ fun w _ ↦
        measurable_const.indicator (himg_comp w).isClosed.measurableSet :
        Measurable (fun x : ℝ ↦ (landingBranchCount H ω n x W : ℝ))).aestronglyMeasurable.restrict)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast landingBranchCount_le_pow H ω n x W)
  have hint_U : ∫ x in U, (landingBranchCount H ω n x W : ℝ) =
      ∫ x in T0, (landingBranchCount H ω n x W : ℝ) := by
    have hint_diff : ∫ x in T0 \ U, (landingBranchCount H ω n x W : ℝ) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        simp [landingBranchCount_def, Finset.eq_empty_iff_forall_notMem.2 fun w hw ↦
          hx.2 (mem_iUnion.2 ⟨w, _, mem_landingBranchSet.1 hw, iterMap_iterInvMap ..⟩)]
    rw [show T0 = U ∪ (T0 \ U) from (union_sdiff_cancel hU_sub).symm,
      setIntegral_union disjoint_sdiff_self_right (hT0_open.measurableSet.diff
        hU_closed.measurableSet) (hint_on hU_fin)
        (hint_on ((measure_mono Set.sdiff_subset).trans_lt hT0_fin)), hint_diff, add_zero]
  have hN_pos := Nfunc_pos hL H ha0 ha1 hS.1 hεη0 hεη n
  obtain ⟨x_max, _, hmax_gt⟩ : ∃ x_max ∈ T0,
      2 * Nfunc a α β ε η H n < (landingBranchCount H ω n x_max W : ℝ) := by
    by_contra hnone; push Not at hnone
    have hle := setIntegral_mono_on (hint_on hU_fin) (integrableOn_const hU_fin.ne)
      hU_closed.measurableSet fun x hx ↦ hnone x (hU_sub hx)
    rw [setIntegral_const, smul_eq_mul, mul_comm, hint_U, hint_eq] at hle; nlinarith
  let Gn := landingBranchSet H ω n x_max W
  let predL : (Fin n → Fin L) → Prop := fun w ↦ ∃ i : Fin (preTypeCompCount a H.t H.θ),
    iterInvMap H ω (List.ofFn w) x_max ∈
      Icc (compLeft a H.t H.θ i + (ε + η)) (compRight a H.t H.θ i - (ε + η)) ∧
    (compLeft a H.t H.θ i + compRight a H.t H.θ i) / 2 ≤ iterInvMap H ω (List.ofFn w) x_max
  let GnLeft := Gn.filter predL; let GnRight := Gn.filter fun w ↦ ¬ predL w
  have hhalf : Nfunc a α β ε η H n < (GnLeft.card : ℝ) ∨
      Nfunc a α β ε η H n < (GnRight.card : ℝ) := by_contra fun hnot ↦ by
    push Not at hnot
    have : (Gn.card : ℝ) = (GnLeft.card : ℝ) + (GnRight.card : ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not predL).symm
    change 2 * Nfunc a α β ε η H n < (Gn.card : ℝ) at hmax_gt; linarith
  let ell1 := ell1Min a H.t H.θ (ε + η); have hell1_pos := ell1Min_pos hL ha0 ha1 H.t hθ hεη0 hεη
  have hcnt_pos := preTypeCompCount_pos hL ha0 ha1 H.t hθ; have han_pos : 0 < a ^ n := pow_pos ha0 n
  have finishSide : ∀ (G : Finset (Fin n → Fin L)) (d₀ d₁ : ℝ), d₀ < d₁ → d₁ - d₀ = ell1 / 2 →
      Nfunc a α β ε η H n < (G.card : ℝ) → (∀ w ∈ G, ∃ i : Fin (preTypeCompCount a H.t H.θ),
        compLeft a H.t H.θ i + (ε + η) - d₀ ≤ iterInvMap H ω (List.ofFn w) x_max ∧
        iterInvMap H ω (List.ofFn w) x_max ≤ compRight a H.t H.θ i - (ε + η) - d₁) →
      ∃ u v : ℝ, u < v ∧ v - u = a ^ n * (ell1 / 2) ∧ Icc u v ⊆ T0 ∧
        ∀ x ∈ Icc u v, Nfunc a α β ε η H n < (landingBranchCount H ω n x W : ℝ) := by
    intro G d₀ d₁ hd_lt hd_len hG hwin
    have hsub : ∀ x ∈ Icc (x_max + a ^ n * d₀) (x_max + a ^ n * d₁),
        G ⊆ landingBranchSet H ω n x W := fun x ⟨hx1, hx2⟩ w hw ↦ by
      obtain ⟨i, hL1, hR1⟩ := hwin w hw
      have hshift : iterInvMap H ω (List.ofFn w) x =
          iterInvMap H ω (List.ofFn w) x_max + (x - x_max) / a ^ n := by
        rw [iterInvMap_homogeneous hr, iterInvMap_homogeneous hr, List.length_ofFn]
        field_simp [han_pos.ne']; ring
      have hlo_div : d₀ ≤ (x - x_max) / a ^ n := (le_div_iff₀ han_pos).2 (by linarith)
      have hhi_div : (x - x_max) / a ^ n ≤ d₁ := (div_le_iff₀ han_pos).2 (by linarith)
      rw [mem_landingBranchSet, hshift, show W = typeSpace a H.t H.θ (ε + η) from rfl,
        typeSpace_eq_iUnion_Icc hL ha0 ha1 H.t hθ hεη0]
      exact mem_iUnion.2 ⟨i, by linarith, by linarith⟩
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.1 (by exact_mod_cast lt_trans hN_pos hG)
    refine ⟨x_max + a ^ n * d₀, x_max + a ^ n * d₁,
      (add_lt_add_iff_left x_max).2 (mul_lt_mul_of_pos_left hd_lt han_pos),
      by linear_combination a ^ n * hd_len, fun x hx ↦ ?_, fun x hx ↦
        lt_of_lt_of_le hG (by exact_mod_cast Finset.card_le_card (hsub x hx))⟩
    rw [← iterMap_iterInvMap H ω (List.ofFn w₀) x]
    exact iterMap_mapsTo_preTypeSpace H hL ha0 ha1 hr hω n w₀
      (hW_sub (mem_landingBranchSet.1 (hsub x hx hw₀)))
  rcases hhalf with hGL | hGR
  · refine finishSide GnLeft (-(ell1 / 2)) 0 (by linarith) (by ring) hGL fun w hw ↦ ?_
    obtain ⟨i, hyi, hmid⟩ := (Finset.mem_filter.1 hw).2
    have := ell1Min_le a H.t H.θ (ε + η) hcnt_pos i
    exact ⟨i, by dsimp [ell1] at *; linarith, by linarith [hyi.2]⟩
  · refine finishSide GnRight 0 (ell1 / 2) (by linarith) (by ring) hGR fun w hw ↦ ?_
    have hw_mem := Finset.mem_filter.1 hw
    have hyW := mem_landingBranchSet.1 hw_mem.1
    rw [show W = typeSpace a H.t H.θ (ε + η) from rfl,
      typeSpace_eq_iUnion_Icc hL ha0 ha1 H.t hθ hεη0] at hyW
    rcases mem_iUnion.1 hyW with ⟨i, hyi⟩
    have := by_contra fun hge : ¬ iterInvMap H ω (List.ofFn w) x_max <
        (compLeft a H.t H.θ i + compRight a H.t H.θ i) / 2 ↦ hw_mem.2 ⟨i, hyi, not_lt.1 hge⟩
    have := ell1Min_le a H.t H.θ (ε + η) hcnt_pos i
    exact ⟨i, by linarith [hyi.1], by dsimp [ell1] at *; linarith⟩

private lemma lemma_34_prefix {L : ℕ} (hL : 0 < L) (H : RandomIFS L) {a α β : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hr : ∀ i, H.r i = a) (hS : H.IsSupportingInterval α β) {n : ℕ}
    {ω : SampleSpace L} (hω : ω ∈ goodPrefixSet H n) {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η)
    (hεη : ε + η < epsGeom a H.t H.θ) :
    ∃ u v : ℝ, u < v ∧ v - u = a ^ n * (ell1Min a H.t H.θ (ε + η) / 2) ∧
      Icc u v ⊆ preTypeSpace a H.t H.θ ∧ ∀ x ∈ Icc u v, Nfunc a α β ε η H n <
        (landingBranchCount H ω n x (typeSpace a H.t H.θ (ε + η)) : ℝ) := by
  obtain ⟨ω', hω'_good, hω'_eq⟩ := exists_goodSample_of_mem_goodPrefixSet H hω
  obtain ⟨u, v, huv, hlen, hsub, hcount⟩ := lemma_34 hL H ha0 ha1 hr hS hω'_good n hε0 hη0 hεη
  refine ⟨u, v, huv, hlen, hsub, fun x hx ↦ ?_⟩
  have heq : landingBranchSet H ω' n x (typeSpace a H.t H.θ (ε + η)) =
      landingBranchSet H ω n x (typeSpace a H.t H.θ (ε + η)) := by
    ext w; simp only [mem_landingBranchSet]
    rw [iterInvMap_eq_of_eqOn_lt_length H (List.ofFn w) x fun p hp ↦ hω'_eq p (by simpa using hp)]
  simpa only [landingBranchCount_def, heq] using hcount x hx

end Lemma34

/-! ### Part 2: Fact `\label{fact:meas}` — Mesh Extension and Interval Measurability -/

section FactMeas

private abbrev BranchEndpointIdx (L : ℕ) (a : ℝ) (t θ : Fin L → ℝ) (m : ℕ) :=
  Unit ⊕ Unit ⊕ ((Fin m → Fin L) × Fin (preTypeCompCount a t θ) × Bool)

private noncomputable def branchEndpointFun {L : ℕ} (H : RandomIFS L) (a δ : ℝ) (m : ℕ)
    (u v : ℝ) : BranchEndpointIdx L a H.t H.θ m → SampleSpace L → ℝ
  | Sum.inl (), _ => u
  | Sum.inr (Sum.inl ()), _ => v
  | Sum.inr (Sum.inr (w, i, false)), ω =>
      a ^ m * (compLeft a H.t H.θ i + δ) + H.TWord ω (List.ofFn w)
  | Sum.inr (Sum.inr (w, i, true)), ω =>
      a ^ m * (compRight a H.t H.θ i - δ) + H.TWord ω (List.ofFn w)

private lemma measurable_branchEndpointFun {L : ℕ} (H : RandomIFS L) (a δ : ℝ) (m : ℕ) (u v : ℝ) :
    ∀ k, Measurable (branchEndpointFun H a δ m u v k)
  | Sum.inl () | Sum.inr (Sum.inl ()) => measurable_const
  | Sum.inr (Sum.inr (w, _, b)) => by
      cases b <;> exact measurable_const.add (H.measurable_TWord (List.ofFn w))

private noncomputable def branchSampleFun {L : ℕ} (H : RandomIFS L) (a δ : ℝ) (m : ℕ) (u v : ℝ) :
    BranchEndpointIdx L a H.t H.θ m ⊕
      (BranchEndpointIdx L a H.t H.θ m × BranchEndpointIdx L a H.t H.θ m) → SampleSpace L → ℝ
  | Sum.inl k, ω => branchEndpointFun H a δ m u v k ω
  | Sum.inr (j, k), ω => (branchEndpointFun H a δ m u v j ω + branchEndpointFun H a δ m u v k ω) / 2

private lemma measurable_branchSampleFun {L : ℕ} (H : RandomIFS L) (a δ : ℝ) (m : ℕ) (u v : ℝ) :
    ∀ p, Measurable (branchSampleFun H a δ m u v p)
  | Sum.inl k => measurable_branchEndpointFun H a δ m u v k
  | Sum.inr (j, k) => ((measurable_branchEndpointFun H a δ m u v j).add
      (measurable_branchEndpointFun H a δ m u v k)).div_const 2

private lemma measurable_landingBranchCount_comp {L : ℕ} (H : RandomIFS L) (m : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) {f : SampleSpace L → ℝ} (hf : Measurable f) :
    Measurable fun ω ↦ (landingBranchCount H ω m (f ω) A : ℝ) := by
  classical
  rw [show (fun ω ↦ (landingBranchCount H ω m (f ω) A : ℝ)) = fun ω ↦ ∑ w : Fin m → Fin L,
      if iterInvMap H ω (List.ofFn w) (f ω) ∈ A then (1 : ℝ) else 0 from
    funext fun ω ↦ landingBranchCount_cast_eq_sum H ω m (f ω) A]
  exact Finset.measurable_sum _ fun w _ ↦ Measurable.ite
    (hA.preimage ((hf.sub (H.measurable_TWord (List.ofFn w))).div_const _))
    measurable_const measurable_const

private lemma forall_Icc_branchCount_iff {L : ℕ} (hL : 0 < L) (H : RandomIFS L) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a) {δ : ℝ} (hδ0 : 0 < δ)
    (m : ℕ) {u v : ℝ} (C : ℝ) (ω : SampleSpace L) :
    (∀ x ∈ Icc u v, C ≤ (landingBranchCount H ω m x (typeSpace a H.t H.θ δ) : ℝ)) ↔
      ∀ p, branchSampleFun H a δ m u v p ω ∈ Icc u v →
        C ≤ (landingBranchCount H ω m (branchSampleFun H a δ m u v p ω)
          (typeSpace a H.t H.θ δ) : ℝ) := by
  classical
  have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos
  have ham_pos : 0 < a ^ m := pow_pos ha0 m
  let e := branchEndpointFun H a δ m u v; let s := branchSampleFun H a δ m u v
  have hmem_iff : ∀ (w : Fin m → Fin L) (x : ℝ),
      iterInvMap H ω (List.ofFn w) x ∈ typeSpace a H.t H.θ δ ↔
        ∃ i : Fin (preTypeCompCount a H.t H.θ), e (Sum.inr (Sum.inr (w, i, false))) ω ≤ x ∧
          x ≤ e (Sum.inr (Sum.inr (w, i, true))) ω := fun w x ↦ by
    rw [typeSpace_eq_iUnion_Icc hL ha0 ha1 H.t hθ hδ0, mem_iUnion]; refine exists_congr fun i ↦ ?_
    rw [iterInvMap_homogeneous hr, List.length_ofFn, mem_Icc, le_div_iff₀ ham_pos,
      div_le_iff₀ ham_pos]
    dsimp only [e, branchEndpointFun]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  refine ⟨fun h p hp ↦ h (s p ω) hp, fun hs_imp x hx ↦ ?_⟩
  let E : Finset ℝ := Finset.univ.image fun k ↦ e k ω
  by_cases hxE : x ∈ E
  · rcases Finset.mem_image.1 hxE with ⟨k, _, rfl⟩; exact hs_imp (Sum.inl k) hx
  · have huE : u ∈ E := Finset.mem_image.2 ⟨Sum.inl (), Finset.mem_univ _, rfl⟩
    have hvE : v ∈ E := Finset.mem_image.2 ⟨Sum.inr (Sum.inl ()), Finset.mem_univ _, rfl⟩
    let Elt := E.filter (· < x); let Egt := E.filter (x < ·)
    have hElt : u ∈ Elt := Finset.mem_filter.2 ⟨huE, lt_of_le_of_ne hx.1 fun h ↦ hxE (h ▸ huE)⟩
    have hEgt : v ∈ Egt := Finset.mem_filter.2 ⟨hvE, lt_of_le_of_ne hx.2 fun h ↦ hxE (h.symm ▸ hvE)⟩
    let a₀ := Elt.max' ⟨u, hElt⟩; let b₀ := Egt.min' ⟨v, hEgt⟩
    have ha₀_mem := Finset.mem_filter.1 (Finset.max'_mem Elt ⟨u, hElt⟩)
    have hb₀_mem := Finset.mem_filter.1 (Finset.min'_mem Egt ⟨v, hEgt⟩)
    have hno_mid : ∀ y ∈ E, ¬ (a₀ < y ∧ y < b₀) := fun y hy ⟨hya, hyb⟩ ↦ by
      rcases lt_trichotomy y x with hyx | rfl | hxy
      · exact not_lt_of_ge (Finset.le_max' Elt y (Finset.mem_filter.2 ⟨hy, hyx⟩)) hya
      · exact hxE hy
      · exact not_lt_of_ge (Finset.min'_le Egt y (Finset.mem_filter.2 ⟨hy, hxy⟩)) hyb
    rcases Finset.mem_image.1 ha₀_mem.1 with ⟨j, _, hj⟩
    rcases Finset.mem_image.1 hb₀_mem.1 with ⟨k, _, hk⟩
    have hz_Ioo : s (Sum.inr (j, k)) ω ∈ Ioo a₀ b₀ := by
      have hs_eq : s (Sum.inr (j, k)) ω = (a₀ + b₀) / 2 := by
        change (e j ω + e k ω) / 2 = _; rw [hj, hk]
      have := ha₀_mem.2; have := hb₀_mem.2; rw [hs_eq]; exact ⟨by linarith, by linarith⟩
    have hz_Icc : s (Sum.inr (j, k)) ω ∈ Icc u v :=
      ⟨(Finset.le_max' Elt u hElt).trans hz_Ioo.1.le, hz_Ioo.2.le.trans (Finset.min'_le Egt v hEgt)⟩
    have hsub : landingBranchSet H ω m (s (Sum.inr (j, k)) ω) (typeSpace a H.t H.θ δ) ⊆
        landingBranchSet H ω m x (typeSpace a H.t H.θ δ) := fun w hw ↦ by
      rw [mem_landingBranchSet, hmem_iff] at hw ⊢; rcases hw with ⟨i, hL1, hR1⟩
      have hLa₀ : e (Sum.inr (Sum.inr (w, i, false))) ω ≤ a₀ := by_contra fun hlt ↦ hno_mid _
        (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) ⟨not_le.1 hlt, lt_of_le_of_lt hL1 hz_Ioo.2⟩
      have hb₀R : b₀ ≤ e (Sum.inr (Sum.inr (w, i, true))) ω := by_contra fun hlt ↦ hno_mid _
        (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) ⟨lt_of_lt_of_le hz_Ioo.1 hR1, not_le.1 hlt⟩
      exact ⟨i, by linarith [ha₀_mem.2], by linarith [hb₀_mem.2]⟩
    exact (hs_imp (Sum.inr (j, k)) hz_Icc).trans (by exact_mod_cast Finset.card_le_card hsub)

/-- **Fact `\label{fact:meas}` (measurability)**: for `0 < δ`, the event that
`C ≤ (landingBranchCount H ω m x (typeSpace a H.t H.θ δ) : ℝ)` holds for all `x ∈ Icc u v` is
measurable. -/
theorem measurableSet_forall_Icc_branchCount_ge {L : ℕ} (hL : 0 < L) (H : RandomIFS L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a) {δ : ℝ} (hδ0 : 0 < δ)
    (m : ℕ) (u v C : ℝ) :
    MeasurableSet {ω : SampleSpace L |
      ∀ x ∈ Icc u v, C ≤ (landingBranchCount H ω m x (typeSpace a H.t H.θ δ) : ℝ)} := by
  have hTδ_meas := measurableSet_typeSpace hL ha0 ha1 H.t (fun i ↦ (H.isDensity i).θ_pos) hδ0
  rw [show {ω : SampleSpace L |
        ∀ x ∈ Icc u v, C ≤ (landingBranchCount H ω m x (typeSpace a H.t H.θ δ) : ℝ)} =
      ⋂ p, ({ω | branchSampleFun H a δ m u v p ω ∈ Icc u v}ᶜ ∪
        {ω | C ≤ (landingBranchCount H ω m (branchSampleFun H a δ m u v p ω)
          (typeSpace a H.t H.θ δ) : ℝ)}) by
    ext ω; simp only [mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq]
    rw [forall_Icc_branchCount_iff hL H ha0 ha1 hr hδ0 m C ω]
    exact forall_congr' fun p ↦ by
      by_cases hs : branchSampleFun H a δ m u v p ω ∈ Icc u v <;> simp [hs]]
  exact MeasurableSet.iInter fun p ↦ ((measurableSet_Icc.preimage
    (measurable_branchSampleFun H a δ m u v p)).compl).union
    (measurableSet_le measurable_const (measurable_landingBranchCount_comp H m hTδ_meas
      (measurable_branchSampleFun H a δ m u v p)))

lemma measurableSet_forall_Icc_branchCount_ge_nat {L : ℕ} (hL : 0 < L) (H : RandomIFS L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a) {δ : ℝ} (hδ0 : 0 < δ)
    (m : ℕ) (u v : ℝ) (K : ℕ) :
    MeasurableSet {ω : SampleSpace L |
      ∀ x ∈ Icc u v, K ≤ landingBranchCount H ω m x (typeSpace a H.t H.θ δ)} := by
  simpa only [← Nat.cast_le (α := ℝ)] using
    measurableSet_forall_Icc_branchCount_ge hL H ha0 ha1 hr hδ0 m u v (K : ℝ)

lemma landingBranchCount_gt_of_dense {L : ℕ} (hL : 0 < L) (H : RandomIFS L) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a) {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η)
    {m : ℕ} {u v : ℝ} {X : Finset ℝ}
    (hdense : ∀ x ∈ Icc u v, ∃ x' ∈ X, |x - x'| ≤ η * a ^ m) {K : ℕ} :
    {ω : SampleSpace L |
      ∀ x' ∈ X, K < landingBranchCount H ω m x' (typeSpace a H.t H.θ (ε + η))} ⊆
      {ω : SampleSpace L |
        ∀ x ∈ Icc u v, K < landingBranchCount H ω m x (typeSpace a H.t H.θ ε)} := by
  intro ω hω x hx; have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos
  obtain ⟨x', hx'X, hdist⟩ := hdense x hx; have ham_pos : 0 < a ^ m := pow_pos ha0 m
  refine lt_of_lt_of_le (hω x' hx'X) (Finset.card_le_card fun w hw ↦ ?_)
  rw [mem_landingBranchSet, typeSpace_eq_iUnion_Icc hL ha0 ha1 H.t hθ (add_pos hε0 hη0)] at hw
  rcases mem_iUnion.1 hw with ⟨i, hi1, hi2⟩
  obtain ⟨_, _⟩ := abs_le.1 (show |iterInvMap H ω (List.ofFn w) x -
      iterInvMap H ω (List.ofFn w) x'| ≤ η by
    rw [abs_iterInvMap_sub_iterInvMap, rWord_homogeneous_ofFn hr w, abs_of_pos ham_pos,
      div_le_iff₀ ham_pos]; exact hdist)
  rw [mem_landingBranchSet, typeSpace_eq_iUnion_Icc hL ha0 ha1 H.t hθ hε0]
  exact mem_iUnion.2 ⟨i, by linarith, by linarith⟩

/-- **Fact `\label{fact:meas}`**: dense-mesh extension from `X` with target `W = T(ε + η)` to
`Icc u v` with target `T(ε)`, together with measurability of `{ω | ∀ x ∈ Icc u v, K ≤ ...}`. -/
theorem fact_meas {L : ℕ} (hL : 0 < L) (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr : ∀ i, H.r i = a) {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (m : ℕ) (u v : ℝ)
    (X : Finset ℝ) (hdense : ∀ x ∈ Icc u v, ∃ x' ∈ X, |x - x'| ≤ η * a ^ m) (K : ℕ) :
    ({ω : SampleSpace L |
        ∀ x' ∈ X, K < landingBranchCount H ω m x' (typeSpace a H.t H.θ (ε + η))} ⊆
      {ω : SampleSpace L |
        ∀ x ∈ Icc u v, K < landingBranchCount H ω m x (typeSpace a H.t H.θ ε)}) ∧
    MeasurableSet {ω : SampleSpace L |
      ∀ x ∈ Icc u v, K ≤ landingBranchCount H ω m x (typeSpace a H.t H.θ ε)} :=
  ⟨landingBranchCount_gt_of_dense hL H ha0 ha1 hr hε0 hη0 hdense,
    measurableSet_forall_Icc_branchCount_ge_nat hL H ha0 ha1 hr hε0 m u v K⟩

end FactMeas

/-! ### Part 3: Grid partition `{J_l}`, conditioned events `{Ω_l}`, and sequence `a_k(n)` -/

section GridAndEvents

/-- Number of equal subintervals into which the `i`-th component of `T(0)` is partitioned. -/
noncomputable def gridCompDiv {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε η : ℝ) (n : ℕ)
    (i : Fin (preTypeCompCount a t θ)) : ℕ :=
  max 7 (Nat.ceil (6 * (compRight a t θ i - compLeft a t θ i) / (ell1Min a t θ (ε + η) * a ^ n)))

/-- List of interior grid subintervals inside the `i`-th connected component of `T(0)`. -/
noncomputable def gridCompList {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε η : ℝ) (n : ℕ)
    (i : Fin (preTypeCompCount a t θ)) : List (ℝ × ℝ) :=
  let K := gridCompDiv a t θ ε η n i; let δ := (compRight a t θ i - compLeft a t θ i) / (K : ℝ)
  List.ofFn fun j : Fin (K - 2) ↦
    (compLeft a t θ i + ((j.1 + 1 : ℕ) : ℝ) * δ, compLeft a t θ i + ((j.1 + 2 : ℕ) : ℝ) * δ)

/-- Flattened list of all closed grid intervals `(u_l, v_l)` inside `preTypeSpace a t θ`. -/
noncomputable def gridIntervalList {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε η : ℝ) (n : ℕ) :
    List (ℝ × ℝ) := (List.finRange (preTypeCompCount a t θ)).flatMap (gridCompList a t θ ε η n)

/-- Number `\widetilde{L}` of closed grid subintervals `J_l` inside `preTypeSpace a t θ`. -/
noncomputable def gridCount {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε η : ℝ) (n : ℕ) : ℕ :=
  (gridIntervalList a t θ ε η n).length

/-- Left endpoint of the `l`-th grid interval `J_l`. -/
noncomputable def gridLeft {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε η : ℝ) (n : ℕ)
    (l : Fin (gridCount a t θ ε η n)) : ℝ := (gridIntervalList a t θ ε η n)[l].1

/-- Right endpoint of the `l`-th grid interval `J_l`. -/
noncomputable def gridRight {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε η : ℝ) (n : ℕ)
    (l : Fin (gridCount a t θ ε η n)) : ℝ := (gridIntervalList a t θ ε η n)[l].2

/-- Closed `l`-th grid subinterval `J_l = [gridLeft, gridRight] ⊆ T(0)`. -/
noncomputable def gridInterval {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε η : ℝ) (n : ℕ)
    (l : Fin (gridCount a t θ ε η n)) : Set ℝ :=
  Icc (gridLeft a t θ ε η n l) (gridRight a t θ ε η n l)

lemma gridCount_pos {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) (ε η : ℝ) (n : ℕ) :
    0 < gridCount a t θ ε η n := by
  let i₀ : Fin (preTypeCompCount a t θ) := ⟨0, preTypeCompCount_pos hL ha0 ha1 t hθ⟩
  have hK : 7 ≤ gridCompDiv a t θ ε η n i₀ := le_max_left _ _
  obtain ⟨p, hp⟩ := List.exists_mem_of_length_pos (l := gridCompList a t θ ε η n i₀)
    (by simp only [gridCompList, List.length_ofFn]; omega)
  exact List.length_pos_of_mem (List.mem_flatMap.2 ⟨i₀, List.mem_finRange i₀, hp⟩)

private lemma gridComp_step_le {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) {ε η : ℝ} (hεη0 : 0 < ε + η)
    (hεη : ε + η < epsGeom a t θ) (n : ℕ) (i : Fin (preTypeCompCount a t θ)) :
    7 ≤ gridCompDiv a t θ ε η n i ∧
      0 < (compRight a t θ i - compLeft a t θ i) / (gridCompDiv a t θ ε η n i : ℝ) ∧
      (compRight a t θ i - compLeft a t θ i) / (gridCompDiv a t θ ε η n i : ℝ) ≤
        a ^ n * ell1Min a t θ (ε + η) / 6 ∧
      compLeft a t θ i + (gridCompDiv a t θ ε η n i : ℝ) *
        ((compRight a t θ i - compLeft a t θ i) / (gridCompDiv a t θ ε η n i : ℝ)) =
        compRight a t θ i := by
  let K := gridCompDiv a t θ ε η n i; have hK7 : 7 ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hmul : 6 * (compRight a t θ i - compLeft a t θ i) ≤
      (K : ℝ) * (ell1Min a t θ (ε + η) * a ^ n) :=
    (div_le_iff₀ (mul_pos (ell1Min_pos hL ha0 ha1 t hθ hεη0 hεη) (pow_pos ha0 n))).1
      ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 7 _))
  refine ⟨hK7, div_pos (sub_pos.2 (compLeft_lt_compRight hL ha0 ha1 t hθ i)) hK_pos,
    (div_le_div_iff₀ hK_pos (by norm_num)).2 (by linarith), ?_⟩
  rw [mul_div_cancel₀ _ hK_pos.ne']; ring

private lemma mem_gridIntervalList_props {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) {ε η : ℝ} (hεη0 : 0 < ε + η)
    (hεη : ε + η < epsGeom a t θ) (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ gridIntervalList a t θ ε η n) :
    p.1 < p.2 ∧ p.2 - p.1 ≤ a ^ n * ell1Min a t θ (ε + η) / 6 ∧
      ∃ i, Icc p.1 p.2 ⊆ Ioo (compLeft a t θ i) (compRight a t θ i) := by
  rcases List.mem_flatMap.1 hp with ⟨i, _, hp_i⟩
  dsimp only [gridCompList] at hp_i; rcases List.mem_ofFn.1 hp_i with ⟨j, rfl⟩
  let K := gridCompDiv a t θ ε η n i; let δ := (compRight a t θ i - compLeft a t θ i) / (K : ℝ)
  obtain ⟨_, hδ_pos, hδ_le, hR_eq⟩ := gridComp_step_le hL ha0 ha1 t hθ hεη0 hεη n i
  have : (compLeft a t θ i + ((j.1 + 2 : ℕ) : ℝ) * δ) -
      (compLeft a t θ i + ((j.1 + 1 : ℕ) : ℝ) * δ) = δ := by push_cast; ring
  have : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j.1 + 1)
  have : ((j.1 + 2 : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (by omega : j.1 + 2 + 1 ≤ K)
  exact ⟨by linarith, by linarith, i, fun x ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

lemma gridLeft_lt_gridRight {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) {ε η : ℝ} (hεη0 : 0 < ε + η)
    (hεη : ε + η < epsGeom a t θ) (n : ℕ) (l : Fin (gridCount a t θ ε η n)) :
    gridLeft a t θ ε η n l < gridRight a t θ ε η n l :=
  (mem_gridIntervalList_props hL ha0 ha1 t hθ hεη0 hεη n (List.getElem_mem l.isLt)).1

lemma gridRight_sub_gridLeft_le {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) {ε η : ℝ} (hεη0 : 0 < ε + η)
    (hεη : ε + η < epsGeom a t θ) (n : ℕ) (l : Fin (gridCount a t θ ε η n)) :
    gridRight a t θ ε η n l - gridLeft a t θ ε η n l ≤ a ^ n * ell1Min a t θ (ε + η) / 6 :=
  (mem_gridIntervalList_props hL ha0 ha1 t hθ hεη0 hεη n (List.getElem_mem l.isLt)).2.1

lemma gridInterval_subset_preTypeSpace {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) {ε η : ℝ} (hεη0 : 0 < ε + η)
    (hεη : ε + η < epsGeom a t θ) (n : ℕ) (l : Fin (gridCount a t θ ε η n)) :
    gridInterval a t θ ε η n l ⊆ preTypeSpace a t θ := by
  obtain ⟨i, hi⟩ :=
    (mem_gridIntervalList_props hL ha0 ha1 t hθ hεη0 hεη n (List.getElem_mem l.isLt)).2.2
  rw [preTypeSpace_eq_iUnion_comp hL ha0 ha1 t hθ]; exact fun x hx ↦ mem_iUnion.2 ⟨i, hi hx⟩

private lemma compRight_le_compLeft_of_lt' {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) {i j : Fin (preTypeCompCount a t θ)}
    (hij : i < j) : compRight a t θ i ≤ compLeft a t θ j := by
  suffices h : ∀ (m : ℕ) (hm : m < preTypeCompCount a t θ) (k : ℕ) (hk : k < m),
      compRight a t θ ⟨k, lt_trans hk hm⟩ ≤ compLeft a t θ ⟨m, hm⟩ from h j.1 j.isLt i.1 hij
  intro m; induction m with
  | zero => intro _ _ hk; omega
  | succ m ih =>
    intro hm k hk; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | rfl
    · have hm' : m < preTypeCompCount a t θ := Nat.lt_of_succ_lt hm
      exact (ih hm' k hlt).trans ((compLeft_lt_compRight hL ha0 ha1 t hθ ⟨m, hm'⟩).le.trans
        (compRight_le_compLeft_succ hL ha0 ha1 t hθ hm))
    · exact compRight_le_compLeft_succ hL ha0 ha1 t hθ hm

lemma exists_gridInterval_subset_Icc {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) {ε η : ℝ} (hεη0 : 0 < ε + η)
    (hεη : ε + η < epsGeom a t θ) (n : ℕ) {u v : ℝ} (huv : u < v)
    (hlen : v - u = a ^ n * (ell1Min a t θ (ε + η) / 2))
    (hsub : Icc u v ⊆ preTypeSpace a t θ) :
    ∃ l : Fin (gridCount a t θ ε η n), gridInterval a t θ ε η n l ⊆ Icc u v := by
  have hu0 := hsub ⟨le_rfl, huv.le⟩; rw [preTypeSpace_eq_iUnion_comp hL ha0 ha1 t hθ] at hu0
  rcases mem_iUnion.1 hu0 with ⟨i, hui1, hui2⟩
  have hR_not_mem : compRight a t θ i ∉ preTypeSpace a t θ := by
    rw [preTypeSpace_eq_iUnion_comp hL ha0 ha1 t hθ, mem_iUnion]; rintro ⟨k, _, _⟩
    rcases lt_trichotomy k i with h | rfl | h
    · linarith [compRight_le_compLeft_of_lt' hL ha0 ha1 t hθ h,
        compLeft_lt_compRight hL ha0 ha1 t hθ i]
    · linarith
    · linarith [compRight_le_compLeft_of_lt' hL ha0 ha1 t hθ h]
  have hv_lt : v < compRight a t θ i :=
    by_contra fun hge ↦ hR_not_mem (hsub ⟨hui2.le, not_lt.1 hge⟩)
  let K := gridCompDiv a t θ ε η n i; let δ := (compRight a t θ i - compLeft a t θ i) / (K : ℝ)
  obtain ⟨_, hδ_pos, hδ_le, hR_eq⟩ := gridComp_step_le hL ha0 ha1 t hθ hεη0 hεη n i
  let m : ℕ := Nat.ceil ((u - compLeft a t θ i) / δ)
  have hm_pos : 1 ≤ m := Nat.ceil_pos.2 (div_pos (sub_pos.2 hui1) hδ_pos)
  have hm_lo : u ≤ compLeft a t θ i + (m : ℝ) * δ := by
    have := (div_le_iff₀ hδ_pos).1 (Nat.le_ceil ((u - compLeft a t θ i) / δ)); linarith
  have hm_hi : compLeft a t θ i + ((m + 1 : ℕ) : ℝ) * δ < v := by
    have hmul := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (div_pos (sub_pos.2 hui1) hδ_pos).le) hδ_pos
    rw [add_mul, div_mul_cancel₀ _ hδ_pos.ne', one_mul] at hmul
    push_cast; dsimp only [m, δ] at hmul ⊢; linarith
  have hm_lt_K : m + 1 < K := by
    exact_mod_cast lt_of_mul_lt_mul_right
      (by linarith : ((m + 1 : ℕ) : ℝ) * δ < (K : ℝ) * δ) hδ_pos.le
  obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (show (compLeft a t θ i + (m : ℝ) * δ,
      compLeft a t θ i + ((m + 1 : ℕ) : ℝ) * δ) ∈ gridIntervalList a t θ ε η n from
    List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_ofFn.2 ⟨⟨m - 1, by omega⟩, by
      have h1 : (m - 1) + 1 = m := by omega
      have h2 : (m - 1) + 2 = m + 1 := by omega
      dsimp only [δ, K]; rw [h1, h2]⟩⟩)
  refine ⟨⟨idx, hidx⟩, fun x ⟨hx1, hx2⟩ ↦ ?_⟩
  dsimp [gridLeft, gridRight] at hx1 hx2; rw [heq] at hx1 hx2; exact ⟨by linarith, by linarith⟩

/-- Predicate on `ω` stating `N(n) < landingBranchCount H ω n x W` for all `x ∈ J_l`. -/
noncomputable def gridPred {L : ℕ} (H : RandomIFS L) (a α β ε η : ℝ) (n : ℕ)
    (l : Fin (gridCount a H.t H.θ ε η n)) (ω : SampleSpace L) : Prop :=
  ∀ x ∈ gridInterval a H.t H.θ ε η n l,
    Nfunc a α β ε η H n < (landingBranchCount H ω n x (typeSpace a H.t H.θ (ε + η)) : ℝ)

private lemma measurableSet_gridPred {L : ℕ} (hL : 0 < L) (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hr : ∀ i, H.r i = a) (α β : ℝ) {ε η : ℝ} (hεη0 : 0 < ε + η) (n : ℕ)
    (l : Fin (gridCount a H.t H.θ ε η n)) : MeasurableSet {ω | gridPred H a α β ε η n l ω} := by
  let K : ℕ := if 0 ≤ Nfunc a α β ε η H n then Nat.floor (Nfunc a α β ε η H n) + 1 else 0
  rw [show {ω | gridPred H a α β ε η n l ω} = {ω | ∀ x ∈ gridInterval a H.t H.θ ε η n l,
      K ≤ landingBranchCount H ω n x (typeSpace a H.t H.θ (ε + η))} by
    ext ω; refine forall₂_congr fun x _ ↦ ?_
    by_cases hN : 0 ≤ Nfunc a α β ε η H n
    · simp only [K, hN, ↓reduceIte]; refine ⟨fun h ↦ by_contra fun hnot ↦ ?_,
        fun h ↦ (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast h)⟩
      linarith [(Nat.cast_le (α := ℝ).2 (by omega : landingBranchCount H ω n x
        (typeSpace a H.t H.θ (ε + η)) ≤ Nat.floor (Nfunc a α β ε η H n))).trans (Nat.floor_le hN)]
    · simp [(lt_of_not_ge hN).trans_le (Nat.cast_nonneg _), K, hN]]
  exact measurableSet_forall_Icc_branchCount_ge_nat hL H ha0 ha1 hr hεη0 n
    (gridLeft a H.t H.θ ε η n l) (gridRight a H.t H.θ ε η n l) K

/-- Prefix-measurable conditioned event `\Omega'_l` on `goodPrefixSet H n` picking the first
grid interval `J_l` satisfying `N(n) < landingBranchCount H ω n x W` (`\eqref{eq:5}`). -/
def omegaPrefixEvent {L : ℕ} (H : RandomIFS L) (a α β ε η : ℝ) (n : ℕ)
    (l : Fin (gridCount a H.t H.θ ε η n)) : Set (SampleSpace L) :=
  {ω ∈ goodPrefixSet H n | gridPred H a α β ε η n l ω ∧ ∀ l' < l, ¬ gridPred H a α β ε η n l' ω}

/-- Good-sample conditioned event `\Omega_l := \Omega'_l ∩ goodSampleSet`. -/
def omegaEvent {L : ℕ} (H : RandomIFS L) (a α β ε η : ℝ) (n : ℕ)
    (l : Fin (gridCount a H.t H.θ ε η n)) : Set (SampleSpace L) :=
  omegaPrefixEvent H a α β ε η n l ∩ H.goodSampleSet

lemma measurableSet_omegaPrefixEvent {L : ℕ} (hL : 0 < L) (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hr : ∀ i, H.r i = a) (α β : ℝ) {ε η : ℝ} (hεη0 : 0 < ε + η) (n : ℕ)
    (l : Fin (gridCount a H.t H.θ ε η n)) :
    MeasurableSet (omegaPrefixEvent H a α β ε η n l) := by
  rw [show omegaPrefixEvent H a α β ε η n l = goodPrefixSet H n ∩ ({ω | gridPred H a α β ε η n l ω}
      ∩ ⋂ l', ⋂ _ : l' < l, {ω | gridPred H a α β ε η n l' ω}ᶜ) by
    ext ω; simp only [omegaPrefixEvent, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]]
  exact (measurableSet_goodPrefixSet H n).inter
    ((measurableSet_gridPred hL H ha0 ha1 hr α β hεη0 n l).inter
      (MeasurableSet.iInter fun l' ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_gridPred hL H ha0 ha1 hr α β hεη0 n l').compl))

lemma omegaPrefixEvent_prefix_invariant {L : ℕ} (H : RandomIFS L) (a α β ε η : ℝ) {n m : ℕ}
    (hnm : n ≤ m) (l : Fin (gridCount a H.t H.θ ε η n)) {ω₁ ω₂ : SampleSpace L}
    (heq : ∀ p : List (Fin L), p.length < m → ω₁ p = ω₂ p) :
    ω₁ ∈ omegaPrefixEvent H a α β ε η n l ↔ ω₂ ∈ omegaPrefixEvent H a α β ε η n l := by
  have hgp : ω₁ ∈ goodPrefixSet H n ↔ ω₂ ∈ goodPrefixSet H n := by
    simp only [goodPrefixSet, mem_ofPred_eq]; constructor <;> intro h p hp i <;>
      [rw [← heq p (lt_of_lt_of_le hp hnm)]; rw [heq p (lt_of_lt_of_le hp hnm)]] <;> exact h p hp i
  have hpred : ∀ l', gridPred H a α β ε η n l' ω₁ ↔ gridPred H a α β ε η n l' ω₂ := fun l' ↦
    forall₂_congr fun x _ ↦ by
      have hset : landingBranchSet H ω₁ n x (typeSpace a H.t H.θ (ε + η)) =
          landingBranchSet H ω₂ n x (typeSpace a H.t H.θ (ε + η)) := by
        ext w; simp only [mem_landingBranchSet]
        rw [iterInvMap_eq_of_eqOn_lt_length H (List.ofFn w) x fun p hp ↦
          heq p (lt_of_lt_of_le (by simpa using hp) hnm)]
      simp [landingBranchCount_def, hset]
  exact and_congr hgp (and_congr (hpred l) (forall₂_congr fun l' _ ↦ not_congr (hpred l')))

lemma pairwise_disjoint_omegaPrefixEvent {L : ℕ} (H : RandomIFS L) (a α β ε η : ℝ) (n : ℕ) :
    Pairwise (fun l₁ l₂ ↦
      Disjoint (omegaPrefixEvent H a α β ε η n l₁) (omegaPrefixEvent H a α β ε η n l₂)) := by
  intro l₁ l₂ hne; rw [Set.disjoint_left]; intro ω h1 h2
  rcases lt_or_gt_of_ne hne with h | h <;> [exact h2.2.2 l₁ h h1.2.1; exact h1.2.2 l₂ h h2.2.1]

lemma iUnion_omegaPrefixEvent_eq {L : ℕ} (hL : 0 < L) (H : RandomIFS L) {a α β : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a) (hS : H.IsSupportingInterval α β)
    {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (hεη : ε + η < epsGeom a H.t H.θ) (n : ℕ) :
    ⋃ l : Fin (gridCount a H.t H.θ ε η n), omegaPrefixEvent H a α β ε η n l =
      goodPrefixSet H n := by
  classical
  have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos
  refine Subset.antisymm (iUnion_subset fun _ _ h ↦ h.1) fun ω hω ↦ ?_
  obtain ⟨u, v, huv, hlen, hsub, hcount⟩ := lemma_34_prefix hL H ha0 ha1 hr hS hω hε0 hη0 hεη
  obtain ⟨l₀, hl₀⟩ :=
    exists_gridInterval_subset_Icc hL ha0 ha1 H.t hθ (add_pos hε0 hη0) hεη n huv hlen hsub
  have hex : ∃ k : ℕ, ∃ hk : k < gridCount a H.t H.θ ε η n,
      gridPred H a α β ε η n ⟨k, hk⟩ ω := ⟨l₀.1, l₀.2, fun x hx ↦ hcount x (hl₀ hx)⟩
  let l := Nat.find hex; have hl_spec := Nat.find_spec hex
  exact mem_iUnion.2 ⟨⟨l, hl_spec.1⟩, hω, hl_spec.2,
    fun l' hl' hpred ↦ Nat.find_min hex hl' ⟨l'.2, hpred⟩⟩

/-- Tail-probability decay sequence `a_k(n) = L^{n + k r} τ^{2^{k-1} N_0}`. -/
noncomputable def aSeq (L n r N0 k : ℕ) : ℝ :=
  (L : ℝ) ^ (n + k * r) * (cramerTau L r) ^ (2 ^ (k - 1) * N0)

private lemma nat_add_one_le_two_pow : ∀ m : ℕ, m + 1 ≤ 2 ^ m
  | 0 => by simp
  | m + 1 => by rw [pow_succ']; have := nat_add_one_le_two_pow m; omega

lemma exists_n2_aSeq_bounds {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (hLa : 1 < (L : ℝ) * a)
    (r : ℕ) (η ell1 : ℝ) {cN ξ : ℝ} (hcN : 0 < cN) (hξ : 0 < ξ) :
    ∃ n2 : ℕ, ∀ n ≥ n2,
      let N0 := Nat.floor (cN * ((L : ℝ) * a) ^ n) + 1
      ell1 / (6 * η) + 1 ≤ ((L : ℝ) * a) ^ n ∧
      (∀ k : ℕ, 0 < aSeq L n r N0 k ∧ aSeq L n r N0 k < 1 / 2) ∧
      Summable (aSeq L n r N0) ∧ ∑' k : ℕ, aSeq L n r N0 k < ξ / 2 := by
  let τ := cramerTau L r
  have hτ0 : 0 < τ := cramerTau_pos L r; have hτ1 : τ < 1 := cramerTau_lt_one hL r
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  obtain ⟨B, hB⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hτ0.le hτ1).eventually
    (gt_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1 / 2) (Nat.cast_pos.2 hL)))).exists
  let B' := max B 1; have hB'_pos : (0 : ℝ) < (B' : ℝ) := by exact_mod_cast (by omega : 0 < B')
  have hLτB : (L : ℝ) * τ ^ B' < 1 / 2 := by
    rw [lt_div_iff₀' (Nat.cast_pos.2 hL)] at hB
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hτ0.le hτ1.le (le_max_left B 1)) (Nat.cast_nonneg L)) hB
  obtain ⟨nA, hnA⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt 1 hLa).eventually
      (gt_mem_nhds (div_pos hcN hB'_pos)))
  obtain ⟨nC, hnC⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt hLa).eventually_ge_atTop (ell1 / (6 * η) + 1))
  obtain ⟨nD, hnD⟩ := Filter.eventually_atTop.1 ((by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith)).const_mul
      ((L : ℝ) ^ r) : Tendsto (fun n : ℕ ↦ (L : ℝ) ^ r * ((L : ℝ) * τ ^ B') ^ n) atTop (𝓝 0))
    |>.eventually (gt_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
      (div_pos hξ (by norm_num : (0 : ℝ) < 8)))))
  refine ⟨max nA (max nC nD), fun n hn ↦ ?_⟩
  let N0 := Nat.floor (cN * ((L : ℝ) * a) ^ n) + 1
  have hBN0 : B' * n ≤ N0 := by
    have hdiv : (n : ℝ) / ((L : ℝ) * a) ^ n < cN / (B' : ℝ) := by
      simpa using hnA n (le_trans (le_max_left _ _) hn)
    rw [div_lt_div_iff₀ (pow_pos (by positivity) n) hB'_pos] at hdiv
    have : cN * ((L : ℝ) * a) ^ n < (N0 : ℝ) := by simpa [N0] using Nat.lt_floor_add_one _
    exact_mod_cast (by linarith : (B' : ℝ) * (n : ℝ) ≤ (N0 : ℝ))
  let q0 : ℝ := (L : ℝ) ^ r * ((L : ℝ) * τ ^ B') ^ n
  have hq0_lt : q0 < min (1 / 2) (ξ / 8) :=
    hnD n ((le_max_right _ _).trans (le_max_right _ _) |>.trans hn)
  have hq0_half : q0 < 1 / 2 := hq0_lt.trans_le (min_le_left _ _)
  have hbase_le : (L : ℝ) ^ (n + r) * τ ^ N0 ≤ q0 := by
    have hτN0 : τ ^ N0 ≤ (τ ^ B') ^ n := by
      rw [← pow_mul]; exact pow_le_pow_of_le_one hτ0.le hτ1.le hBN0
    calc (L : ℝ) ^ (n + r) * τ ^ N0 = (L : ℝ) ^ r * ((L : ℝ) ^ n * τ ^ N0) := by rw [pow_add]; ring
      _ ≤ (L : ℝ) ^ r * ((L : ℝ) ^ n * (τ ^ B') ^ n) := by gcongr
      _ = q0 := by dsimp [q0]; rw [mul_pow]
  have hLr_le : (L : ℝ) ^ r * τ ^ N0 ≤ q0 := (mul_le_mul_of_nonneg_right (by
    rw [pow_add]; exact le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg L) r)
      (one_le_pow₀ hL1)) (pow_nonneg hτ0.le _)).trans hbase_le
  have ha0_le : aSeq L n r N0 0 ≤ q0 := by
    rw [aSeq, zero_mul, add_zero, Nat.zero_sub, pow_zero, one_mul]
    exact (mul_le_mul_of_nonneg_right (pow_right_mono₀ hL1 (Nat.le_add_right n r))
      (pow_nonneg hτ0.le _)).trans hbase_le
  have ha_succ_le : ∀ m : ℕ, aSeq L n r N0 (m + 1) ≤ q0 * (1 / 2 : ℝ) ^ m := fun m ↦ by
    have hτm : τ ^ (2 ^ m * N0) ≤ τ ^ ((m + 1) * N0) :=
      pow_le_pow_of_le_one hτ0.le hτ1.le (Nat.mul_le_mul_right N0 (nat_add_one_le_two_pow m))
    calc aSeq L n r N0 (m + 1) = (L : ℝ) ^ (n + (m + 1) * r) * τ ^ (2 ^ m * N0) := by simp [aSeq, τ]
      _ ≤ (L : ℝ) ^ (n + (m + 1) * r) * τ ^ ((m + 1) * N0) := by gcongr
      _ = ((L : ℝ) ^ (n + r) * τ ^ N0) * ((L : ℝ) ^ r * τ ^ N0) ^ m := by
          rw [Nat.add_mul m 1 r, Nat.add_mul m 1 N0, one_mul, one_mul, ← Nat.add_assoc]
          simp_rw [pow_add, mul_pow, ← pow_mul]; rw [mul_comm r m, mul_comm N0 m]; ring
      _ ≤ q0 * (1 / 2 : ℝ) ^ m := by gcongr; exact hLr_le.trans hq0_half.le
  have hsum : Summable (aSeq L n r N0) := (summable_nat_add_iff 1).1
    (Summable.of_nonneg_of_le (fun m ↦ by dsimp [aSeq]; positivity) ha_succ_le
      (summable_geometric_two.mul_left q0))
  refine ⟨hnC n ((le_max_left _ _).trans (le_max_right _ _) |>.trans hn),
    fun k ↦ ⟨by dsimp [aSeq]; positivity, ?_⟩, hsum, ?_⟩
  · cases k with
    | zero => exact ha0_le.trans_lt hq0_half
    | succ m => exact ((ha_succ_le m).trans (mul_le_of_le_one_right (by dsimp [q0]; positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)))).trans_lt hq0_half
  · rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    have htail : ∑' m : ℕ, aSeq L n r N0 (m + 1) ≤ 2 * q0 :=
      (((summable_nat_add_iff 1).2 hsum).tsum_le_tsum ha_succ_le
        (summable_geometric_two.mul_left q0)).trans_eq
        (by rw [tsum_mul_left, tsum_geometric_two]; ring)
    have hq0_ξ : q0 < ξ / 8 := hq0_lt.trans_le (min_le_right _ _); linarith

end GridAndEvents

/-! ### Part 4: Fact `\label{y59}` (`cramer_step_cond`) and Lemma `\label{lem:last}` -/

section CramerInduction

private noncomputable def survivingBranchSetWithFirst {L : ℕ} (H : RandomIFS L)
    (ω : SampleSpace L) (T : Set ℝ) {r : ℕ} (hr1 : 1 ≤ r) (q : Fin L) (z : ℝ) (W : Set ℝ) :
    Finset (Fin r → Fin L) :=
  (survivingBranchSet H ω T r z W).filter fun j ↦ j ⟨0, hr1⟩ = q

private lemma measurable_iterInvMap_comp {L : ℕ} (H : RandomIFS L) (w : List (Fin L))
    {α : Type*} [MeasurableSpace α] {g : α → SampleSpace L} (hg : Measurable g)
    {f : α → ℝ} (hf : Measurable f) : Measurable fun a ↦ iterInvMap H (g a) w (f a) :=
  (hf.sub ((H.measurable_TWord w).comp hg)).div_const _

private lemma measurable_survivingBranchWithFirst_comp {L : ℕ} (H : RandomIFS L)
    {T : Set ℝ} (hT : MeasurableSet T) {r : ℕ} (hr1 : 1 ≤ r) (q : Fin L)
    {W : Set ℝ} (hW : MeasurableSet W) {α : Type*} [MeasurableSpace α]
    {g : α → SampleSpace L} (hg : Measurable g) {f : α → ℝ} (hf : Measurable f) :
    Measurable fun a ↦ ((survivingBranchSetWithFirst H (g a) T hr1 q (f a) W).card : ℝ) := by
  classical
  have hS : ∀ j : Fin r → Fin L, MeasurableSet
      {a : α | j ∈ survivingBranchSetWithFirst H (g a) T hr1 q (f a) W} := fun j ↦ by
    rw [show {a : α | j ∈ survivingBranchSetWithFirst H (g a) T hr1 q (f a) W} =
        {a | j ⟨0, hr1⟩ = q} ∩ {a | iterInvMap H (g a) (List.ofFn j) (f a) ∈ W} ∩
          ⋂ k : Fin r, ⋂ _ : 1 ≤ k.1,
            {a | iterInvMap H (g a) (wordPrefix j k.1 k.2.le) (f a) ∈ T} by
      ext a; simp only [survivingBranchSetWithFirst, Finset.mem_filter, mem_survivingBranchSet,
        mem_inter_iff, mem_iInter, mem_ofPred_eq]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h3, h2⟩, fun k hk ↦ h1 k.1 hk k.2⟩,
        fun ⟨⟨h3, h2⟩, h1⟩ ↦ ⟨⟨fun k hk1 hk2 ↦ h1 ⟨k, hk2⟩ hk1, h2⟩, h3⟩⟩]
    exact (((measurableSet_singleton q).preimage measurable_const).inter
      (hW.preimage (measurable_iterInvMap_comp H (List.ofFn j) hg hf))).inter
      (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
        hT.preimage (measurable_iterInvMap_comp H (wordPrefix j k.1 k.2.le) hg hf))
  rw [show (fun a ↦ ((survivingBranchSetWithFirst H (g a) T hr1 q (f a) W).card : ℝ)) =
      fun a ↦ ∑ j : Fin r → Fin L,
        if j ∈ survivingBranchSetWithFirst H (g a) T hr1 q (f a) W then (1 : ℝ) else 0 from
    funext fun a ↦ by
      rw [Finset.sum_ite_mem Finset.univ (survivingBranchSetWithFirst H (g a) T hr1 q (f a) W),
        Finset.univ_inter, Finset.card_eq_sum_ones, Nat.cast_sum]; simp only [Nat.cast_one]]
  exact Finset.measurable_sum _ fun j _ ↦ Measurable.ite (hS j) measurable_const measurable_const

private noncomputable def pickFirstLetterAux {L : ℕ} (hL : 0 < L) (mean : Fin L → ℝ → ℝ)
    (l : List (Fin L)) (z : ℝ) : Fin L :=
  l.foldr (fun q acc ↦ if 6 < mean q z then q else acc) ⟨0, hL⟩

private lemma measurable_pickFirstLetterAux {L : ℕ} (hL : 0 < L) {mean : Fin L → ℝ → ℝ}
    (hmean : ∀ q, Measurable (mean q)) :
    ∀ l : List (Fin L), Measurable (pickFirstLetterAux hL mean l)
  | [] => measurable_const
  | q :: xs => Measurable.ite (measurableSet_lt measurable_const (hmean q)) measurable_const
      (measurable_pickFirstLetterAux hL hmean xs)

private lemma pickFirstLetterAux_gt {L : ℕ} (hL : 0 < L) {mean : Fin L → ℝ → ℝ} {z : ℝ} :
    ∀ l : List (Fin L), (∃ q ∈ l, 6 < mean q z) → 6 < mean (pickFirstLetterAux hL mean l z) z
  | [], ⟨_, h, _⟩ => by simp at h
  | q :: xs, ⟨q', hq'm, hq'⟩ => by
    change 6 < mean (if 6 < mean q z then q else pickFirstLetterAux hL mean xs z) z
    by_cases hq : 6 < mean q z; · simp [hq]
    simp only [hq, ↓reduceIte]; exact (List.mem_cons.1 hq'm).elim (fun h ↦ absurd (h ▸ hq') hq)
      fun hm ↦ pickFirstLetterAux_gt hL xs ⟨q', hm, hq'⟩

/-- **Fact `\label{y59}`**: conditional Cramér lower-tail bound for one `r`-generation branching
step on a `< m`-prefix-invariant measurable event `A` on which `∀ x ∈ J, N_prev ≤ count`. -/
theorem cramer_step_cond {L : ℕ} (hL : 0 < L) (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) {r : ℕ} (hr1 : 1 ≤ r)
    (hmean_r : ∀ z ∈ typeSpace a H.t H.θ ε,
      6 * (L : ℝ) < ∫ ω, (survivingBranchCount H ω (typeSpace a H.t H.θ ε) r z
        (typeSpace a H.t H.θ (ε + η)) : ℝ) ∂H.probMeasure)
    {m N_prev : ℕ} (hN : 0 < N_prev) {A : Set (SampleSpace L)} (hA_meas : MeasurableSet A)
    (hA_pref : ∀ ω₁ ω₂ : SampleSpace L, (∀ p : List (Fin L), p.length < m → ω₁ p = ω₂ p) →
      (ω₁ ∈ A ↔ ω₂ ∈ A))
    {x : ℝ} (hA_cnt : ∀ ω ∈ A, N_prev ≤ landingBranchCount H ω m x (typeSpace a H.t H.θ ε)) :
    H.probMeasure.real (A ∩ {ω | landingBranchCount H ω (m + r) x
        (typeSpace a H.t H.θ (ε + η)) ≤ 2 * N_prev}) ≤
      (cramerTau L r) ^ N_prev * H.probMeasure.real A := by
  classical
  let Tε := typeSpace a H.t H.θ ε; let W := typeSpace a H.t H.θ (ε + η)
  have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos
  have hTε_meas := measurableSet_typeSpace hL ha0 ha1 H.t hθ hε0
  have hW_meas := measurableSet_typeSpace hL ha0 ha1 H.t hθ (add_pos hε0 hη0)
  let meanFirst : Fin L → ℝ → ℝ := fun q z ↦
    ∫ ω', ((survivingBranchSetWithFirst H ω' Tε hr1 q z W).card : ℝ) ∂H.probMeasure
  have hmean_meas : ∀ q : Fin L, Measurable (meanFirst q) := fun q ↦
    ((measurable_survivingBranchWithFirst_comp H hTε_meas hr1 q hW_meas
      measurable_fst measurable_snd).stronglyMeasurable.integral_prod_left').measurable
  have hex_q : ∀ z ∈ Tε, ∃ q : Fin L, 6 < meanFirst q z := fun z hz ↦ by
    have hsum_eq : ∑ q : Fin L, meanFirst q z =
        ∫ ω', (survivingBranchCount H ω' Tε r z W : ℝ) ∂H.probMeasure := by
      have hint : ∀ q : Fin L, Integrable (fun ω' ↦
          ((survivingBranchSetWithFirst H ω' Tε hr1 q z W).card : ℝ)) H.probMeasure := fun q ↦
        Integrable.of_bound (measurable_survivingBranchWithFirst_comp H hTε_meas hr1 q hW_meas
          measurable_id measurable_const).aestronglyMeasurable ((L : ℝ) ^ r)
          (ae_of_all _ fun ω' ↦ by
            rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp))
      rw [← integral_finsetSum _ fun q _ ↦ hint q]
      refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
      have hpart : (∑ q : Fin L, (survivingBranchSetWithFirst H ω' Tε hr1 q z W).card) =
          survivingBranchCount H ω' Tε r z W := by
        rw [survivingBranchCount_def, ← Finset.card_biUnion fun q₁ _ q₂ _ hne ↦
          Finset.disjoint_left.2 fun j hj1 hj2 ↦ hne ((Finset.mem_filter.1 hj1).2.symm.trans
            (Finset.mem_filter.1 hj2).2)]
        congr 1; ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
          survivingBranchSetWithFirst, Finset.mem_filter]
        exact ⟨fun ⟨_, hj, _⟩ ↦ hj, fun hj ↦ ⟨j ⟨0, hr1⟩, hj, rfl⟩⟩
      dsimp only; exact_mod_cast hpart
    by_contra hnone; push Not at hnone
    have hle := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦ hnone q
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    linarith [hsum_eq.symm ▸ hmean_r z hz]
  let qSel : ℝ → Fin L := pickFirstLetterAux hL meanFirst (List.finRange L)
  have hqSel_meas := measurable_pickFirstLetterAux hL hmean_meas (List.finRange L)
  have hqSel_gt : ∀ z ∈ Tε, 6 < meanFirst (qSel z) z := fun z hz ↦
    let ⟨q, hq⟩ := hex_q z hz
    pickFirstLetterAux_gt hL (List.finRange L) ⟨q, List.mem_finRange q, hq⟩
  let A₁ : Set (preWords L m → (Fin L → ℝ)) := preExtSample m ⁻¹' A
  let I : (preWords L m → (Fin L → ℝ)) → Finset (Fin m → Fin L) := fun ω₁ ↦
    landingBranchSet H (preExtSample m ω₁) m x Tε
  let xw : (preWords L m → (Fin L → ℝ)) → (Fin m → Fin L) → ℝ := fun ω₁ w ↦
    iterInvMap H (preExtSample m ω₁) (List.ofFn w) x
  let Z : (preWords L m → (Fin L → ℝ)) → (Fin m → Fin L) → (postWords L m → (Fin L → ℝ)) → ℝ :=
    fun ω₁ w ω₂ ↦ ((survivingBranchSetWithFirst H (postShiftSample m ω₂ w) Tε hr1 (qSel (xw ω₁ w))
      (xw ω₁ w) W).card : ℝ)
  have hxw_meas : ∀ w, Measurable (fun ω₁ ↦ xw ω₁ w) := fun w ↦
    (measurable_iterInvMap H (List.ofFn w) x).comp (measurable_preExtSample m)
  have hZ_meas_pair : ∀ w, Measurable fun
      p : (preWords L m → (Fin L → ℝ)) × (postWords L m → (Fin L → ℝ)) ↦ Z p.1 w p.2 := fun w ↦ by
    rw [show (fun p : (preWords L m → (Fin L → ℝ)) × (postWords L m → (Fin L → ℝ)) ↦ Z p.1 w p.2) =
        fun p ↦ ∑ q : Fin L, if qSel (xw p.1 w) = q then ((survivingBranchSetWithFirst H
          (postShiftSample m p.2 w) Tε hr1 q (xw p.1 w) W).card : ℝ) else 0 from
      funext fun ⟨ω₁, ω₂⟩ ↦ by dsimp only [Z]; rw [Finset.sum_eq_single (qSel (xw ω₁ w))
        (fun _ _ hne ↦ by simp [hne.symm]) (by simp)]; simp]
    exact Finset.measurable_sum _ fun q _ ↦ Measurable.ite
      ((measurableSet_singleton q).preimage (hqSel_meas.comp ((hxw_meas w).comp measurable_fst)))
      (measurable_survivingBranchWithFirst_comp H hTε_meas hr1 q hW_meas
        ((measurable_postShiftSample m w).comp measurable_snd) ((hxw_meas w).comp measurable_fst))
      measurable_const
  have hjoint : Measurable fun p : (preWords L m → (Fin L → ℝ)) × (postWords L m → (Fin L → ℝ)) ↦
      ∑ w ∈ I p.1, Z p.1 w p.2 := by
    rw [show (fun p : (preWords L m → (Fin L → ℝ)) × (postWords L m → (Fin L → ℝ)) ↦
          ∑ w ∈ I p.1, Z p.1 w p.2) =
        fun p ↦ ∑ w : Fin m → Fin L, if xw p.1 w ∈ Tε then Z p.1 w p.2 else 0 from
      funext fun ⟨ω₁, ω₂⟩ ↦ by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact mem_landingBranchSet]
    exact Finset.measurable_sum _ fun w _ ↦ Measurable.ite
      (hTε_meas.preimage ((hxw_meas w).comp measurable_fst)) (hZ_meas_pair w) measurable_const
  have hcramer := cramer_tail_bound_prod (μ₁ := preProbMeasure H m) (μ₂ := postProbMeasure H m)
    (r := r) hL hN (hA_meas.preimage (measurable_preExtSample m)) (I := I) (Z := Z)
    (fun ω₁ hω₁ ↦ hA_cnt (preExtSample m ω₁) hω₁)
    (fun ω₁ _ ↦ (iIndepFun_postShiftSample H m).precomp Subtype.coe_injective |>.comp
      (fun (w : I ω₁) ω' ↦ ((survivingBranchSetWithFirst H ω' Tε hr1 (qSel (xw ω₁ w.1))
        (xw ω₁ w.1) W).card : ℝ))
      fun w ↦ measurable_survivingBranchWithFirst_comp H hTε_meas hr1 (qSel (xw ω₁ w.1))
        hW_meas measurable_id measurable_const)
    (fun ω₁ _ w _ ↦ measurable_survivingBranchWithFirst_comp H hTε_meas hr1 (qSel (xw ω₁ w))
      hW_meas (measurable_postShiftSample m w) measurable_const)
    (fun ω₁ _ w _ ↦ ae_of_all _ fun ω₂ ↦ ⟨Nat.cast_nonneg _, by
      dsimp only [Z]; exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp)⟩)
    (fun ω₁ _ w hw ↦ by
      have hmp := measurePreserving_postShiftSample H m w
      have hf_meas : Measurable fun ω' : SampleSpace L ↦ ((survivingBranchSetWithFirst H ω' Tε hr1
          (qSel (xw ω₁ w)) (xw ω₁ w) W).card : ℝ) :=
        measurable_survivingBranchWithFirst_comp H hTε_meas hr1 (qSel (xw ω₁ w)) hW_meas
          measurable_id measurable_const
      have hint_eq : ∫ ω₂, Z ω₁ w ω₂ ∂postProbMeasure H m =
          meanFirst (qSel (xw ω₁ w)) (xw ω₁ w) := by
        dsimp only [meanFirst, Z]; conv_rhs => rw [← hmp.map_eq]
        exact (integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact hf_meas.aestronglyMeasurable)).symm
      rw [hint_eq]; exact hqSel_gt (xw ω₁ w) (mem_landingBranchSet.1 hw)) hjoint
  have hjoin_eq_A : ∀ ω₁ ω₂, joinSample m (ω₁, ω₂) ∈ A ↔ ω₁ ∈ A₁ := fun ω₁ ω₂ ↦
    hA_pref _ _ fun p hp ↦ by simp [joinSample_def, preExtSample_def, hp]
  have hsub : joinSample m ⁻¹' (A ∩ {ω | landingBranchCount H ω (m + r) x W ≤ 2 * N_prev}) ⊆
      {p : (preWords L m → (Fin L → ℝ)) × (postWords L m → (Fin L → ℝ)) |
        p.1 ∈ A₁ ∧ ∑ w ∈ I p.1, Z p.1 w p.2 ≤ 2 * (N_prev : ℝ)} := by
    rintro ⟨ω₁, ω₂⟩ ⟨hA_mem, hcnt_le⟩; refine ⟨(hjoin_eq_A ω₁ ω₂).1 hA_mem, ?_⟩
    have hsum_le1 : ∑ w ∈ I ω₁, Z ω₁ w ω₂ ≤
        ∑ w ∈ landingBranchSet H (joinSample m (ω₁, ω₂)) m x Tε,
          (survivingBranchCount H (shiftSample (joinSample m (ω₁, ω₂)) (List.ofFn w)) Tε r
            (iterInvMap H (joinSample m (ω₁, ω₂)) (List.ofFn w) x) W : ℝ) := by
      rw [landingBranchSet_joinSample_eq H m ω₁ ω₂ x Tε]; refine Finset.sum_le_sum fun w _ ↦ ?_
      rw [shiftSample_joinSample, iterInvMap_eq_of_eqOn_lt_length H (List.ofFn w) x
        (ω₂ := preExtSample m ω₁) fun p hp ↦ by
          simp [joinSample_def, preExtSample_def, show p.length < m by simpa using hp]]
      dsimp only [Z]; exact_mod_cast Finset.card_filter_le _ _
    have hle_add : ∑ w ∈ landingBranchSet H (joinSample m (ω₁, ω₂)) m x Tε,
          (survivingBranchCount H (shiftSample (joinSample m (ω₁, ω₂)) (List.ofFn w)) Tε r
            (iterInvMap H (joinSample m (ω₁, ω₂)) (List.ofFn w) x) W : ℝ) ≤
        (landingBranchCount H (joinSample m (ω₁, ω₂)) (m + r) x W : ℝ) := by
      exact_mod_cast sum_survivingBranchCount_le_landingBranchCount_add H
        (joinSample m (ω₁, ω₂)) Tε m r x W
    exact hsum_le1.trans (hle_add.trans (by exact_mod_cast hcnt_le))
  have hE_meas : MeasurableSet (A ∩ {ω | landingBranchCount H ω (m + r) x W ≤ 2 * N_prev}) := by
    have hm_real : Measurable fun ω ↦ (landingBranchCount H ω (m + r) x W : ℝ) :=
      (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
        (measurable_landingBranchCount H (m + r) x hW_meas)
    rw [show {ω | landingBranchCount H ω (m + r) x W ≤ 2 * N_prev} =
        {ω | (landingBranchCount H ω (m + r) x W : ℝ) ≤ ((2 * N_prev : ℕ) : ℝ)} by
      ext ω; exact (Nat.cast_le (α := ℝ)).symm]
    exact hA_meas.inter (measurableSet_le hm_real measurable_const)
  have hA_real : (preProbMeasure H m).real A₁ = H.probMeasure.real A := by
    rw [← (measurePreserving_joinSample H m).measureReal_preimage hA_meas.nullMeasurableSet,
      show joinSample m ⁻¹' A = A₁ ×ˢ Set.univ from
        Set.ext fun ⟨ω₁, ω₂⟩ ↦ by simpa using hjoin_eq_A ω₁ ω₂]
    simp only [Measure.real, Measure.prod_prod, measure_univ, mul_one]
  rw [← (measurePreserving_joinSample H m).measureReal_preimage hE_meas.nullMeasurableSet,
    ← hA_real]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans hcramer

private noncomputable def denseMesh (u v δ : ℝ) : Finset ℝ :=
  (Finset.range (Nat.floor ((v - u) / δ) + 1)).image fun j : ℕ ↦ u + (j : ℝ) * δ

private lemma denseMesh_props {u v δ : ℝ} (huv : u < v) (hδ : 0 < δ) :
    (∀ x' ∈ denseMesh u v δ, x' ∈ Icc u v) ∧ (∀ x ∈ Icc u v, ∃ x' ∈ denseMesh u v δ, |x - x'| ≤ δ) ∧
      ((denseMesh u v δ).card : ℝ) ≤ (v - u) / δ + 1 := by
  refine ⟨fun x' hx' ↦ ?_, fun x ⟨hx1, _⟩ ↦ ?_, ?_⟩
  · rcases Finset.mem_image.1 hx' with ⟨j, hj, rfl⟩
    have := (le_div_iff₀ hδ).1 ((Nat.cast_le (α := ℝ).2 (Nat.lt_succ_iff.1
      (Finset.mem_range.1 hj))).trans (Nat.floor_le (div_nonneg (sub_nonneg.2 huv.le) hδ.le)))
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hδ.le), by linarith⟩
  · let j : ℕ := Nat.floor ((x - u) / δ)
    refine ⟨u + (j : ℝ) * δ, Finset.mem_image.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_iff.2
      (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le))), rfl⟩, ?_⟩
    have := (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 hx1) hδ.le))
    have := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one ((x - u) / δ))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have hle : ((denseMesh u v δ).card : ℝ) ≤ ((Nat.floor ((v - u) / δ) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range _)
    push_cast at hle; linarith [Nat.floor_le (div_nonneg (sub_nonneg.2 huv.le) hδ.le)]

private lemma one_sub_sum_le_prod_one_sub {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1) :
    ∀ m : ℕ, 1 - ∑ k ∈ Finset.range m, s k ≤ ∏ k ∈ Finset.range m, (1 - s k)
  | 0 => by simp
  | m + 1 => by
    have ih := mul_le_mul_of_nonneg_right (one_sub_sum_le_prod_one_sub hs m)
      (by linarith [(hs m).2] : 0 ≤ 1 - s m)
    have hnn : 0 ≤ ∑ k ∈ Finset.range m, s k := Finset.sum_nonneg fun k _ ↦ (hs k).1
    rw [Finset.prod_range_succ, Finset.sum_range_succ]; nlinarith [mul_nonneg hnn (hs m).1]

private lemma measurableSet_goodSampleSet {L : ℕ} (H : RandomIFS L) :
    MeasurableSet H.goodSampleSet := by
  rw [show H.goodSampleSet = ⋂ w : List (Fin L), ⋂ i : Fin L,
      (fun ω : SampleSpace L ↦ ω w i) ⁻¹' Ioo (H.t i - H.θ i) (H.t i + H.θ i) by
    ext ω; simp [RandomIFS.goodSampleSet_def]]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun i ↦
    measurableSet_Ioo.preimage ((measurable_pi_apply i).comp (measurable_pi_apply _))

private lemma prod_le_prod_of_subset_unit {s t : Finset ℕ} (hst : s ⊆ t) {f : ℕ → ℝ}
    (hf : ∀ k, 0 < f k ∧ f k ≤ 1) : ∏ k ∈ t, f k ≤ ∏ k ∈ s, f k := by
  rw [← Finset.sdiff_union_of_subset hst, Finset.prod_union disjoint_sdiff_self_left]
  have h1 : 0 ≤ ∏ k ∈ t \ s, f k ∧ ∏ k ∈ t \ s, f k ≤ 1 :=
    Finset.prod_induction f (fun x ↦ 0 ≤ x ∧ x ≤ 1)
      (fun _ _ ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦ ⟨mul_nonneg ha0 hb0, by nlinarith⟩)
      ⟨zero_le_one, le_rfl⟩ fun k _ ↦ ⟨(hf k).1.le, (hf k).2⟩
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun k _ ↦ (hf k).1.le) h1.2

private lemma hasProd_one_sub_of_summable {s : ℕ → ℝ} (hs : ∀ k, 0 < s k ∧ s k < 1 / 2)
    (hsum : Summable s) :
    let P : ℕ → ℝ := fun M ↦ ∏ k ∈ Finset.range M, (1 - s k)
    HasProd (fun k ↦ 1 - s k) (⨅ M : ℕ, P M) ∧ 0 < ⨅ M : ℕ, P M ∧
      1 - 2 * ∑' k : ℕ, s k < ⨅ M : ℕ, P M := by
  intro P; have hf : ∀ k, 0 < 1 - s k ∧ 1 - s k ≤ 1 := fun k ↦
    ⟨by linarith [(hs k).2], by linarith [(hs k).1]⟩
  have hP_pos : ∀ M, 0 < P M := fun M ↦ Finset.prod_pos fun k _ ↦ (hf k).1
  have hbdd : BddBelow (range P) := ⟨0, by rintro _ ⟨M, rfl⟩; exact (hP_pos M).le⟩
  have hle_finset : ∀ A : Finset ℕ, (⨅ M : ℕ, P M) ≤ ∏ k ∈ A, (1 - s k) := fun A ↦
    (ciInf_le hbdd (A.sup id + 1)).trans (prod_le_prod_of_subset_unit
      (fun k hk ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))) hf)
  have hhas : HasProd (fun k ↦ 1 - s k) (⨅ M : ℕ, P M) := by
    rw [HasProd, Metric.tendsto_nhds]; intro δ hδ
    obtain ⟨M₀, hM₀⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ M : ℕ, P M) hδ)
    refine Filter.eventually_atTop.2 ⟨Finset.range M₀, fun A hA ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hle_finset A], by linarith [prod_le_prod_of_subset_unit hA hf, hM₀]⟩
  have htail_tend : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, s (k + N)) atTop (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := ∑' k : ℕ, s k)).sub hsum.hasSum.tendsto_sum_nat
    rw [sub_self] at h0
    exact h0.congr fun N ↦ (eq_sub_iff_add_eq'.2 (hsum.sum_add_tsum_nat_add N)).symm
  obtain ⟨N, hN⟩ := ((tendsto_order.1 htail_tend).2 (1 / 2) (by norm_num)).exists
  have hpos_inf : 0 < ⨅ M : ℕ, P M := lt_of_lt_of_le
    (mul_pos (hP_pos N) (by norm_num : (0 : ℝ) < 1 / 2)) (le_ciInf fun M ↦ by
      have hNM := prod_le_prod_of_subset_unit (Finset.range_mono (Nat.le_add_left M N)) hf
      have hsN : ∀ k, 0 ≤ s (k + N) ∧ s (k + N) ≤ 1 := fun k ↦
        ⟨(hs (k + N)).1.le, by linarith [(hs (k + N)).2]⟩
      have hsub := ((summable_nat_add_iff N).2 hsum).sum_le_tsum (Finset.range M)
        fun k _ ↦ (hs (k + N)).1.le
      have h1 : 1 / 2 ≤ ∏ k ∈ Finset.range M, (1 - s (N + k)) := by
        simpa [add_comm] using (by linarith : 1 / 2 ≤ 1 - ∑ k ∈ Finset.range M, s (k + N)).trans
          (one_sub_sum_le_prod_one_sub hsN M)
      exact (mul_le_mul_of_nonneg_left h1 (hP_pos N).le).trans
        (by dsimp only [P] at hNM ⊢; rwa [Finset.prod_range_add] at hNM))
  have h1s : 1 - ∑' k : ℕ, s k ≤ ⨅ M : ℕ, P M := le_ciInf fun M ↦
    (sub_le_sub_left (hsum.sum_le_tsum (Finset.range M) fun k _ ↦ (hs k).1.le) 1).trans
      (one_sub_sum_le_prod_one_sub (fun k ↦ ⟨(hs k).1.le, by linarith [(hs k).2]⟩) M)
  have hs0_le : s 0 ≤ ∑' k : ℕ, s k := by
    simpa using hsum.sum_le_tsum (Finset.range 1) fun k _ ↦ (hs k).1.le
  exact ⟨hhas, hpos_inf, by linarith [(hs 0).1]⟩

/-- **Lemma `\label{lem:last}` (`\eqref{eq:5}`, `\eqref{eq:6}`)**: for `n ≥ n2` and any grid index
`l`, on `omegaEvent ... l` we have `N(n) < landingBranchCount H ω n x W` for all `x ∈ J_l`, the
infinite product `∏' k : ℕ, (1 - aSeq L n r N_0 k)` is `Multipliable` and strictly dominates
`1 - 2 * ∑' k, aSeq L n r N_0 k`, and the intersection of `omegaEvent ... l` with
`⋂ M : ℕ, {∀ x ∈ J_l, 2^M * N_0 ≤ landingBranchCount ...}` has measure at least
`(∏' k, (1 - aSeq L n r N_0 k)) * ℙ(Ω_l)` (with strict inequality `<` whenever `0 < ℙ(Ω_l)`). -/
theorem lemma_last {L : ℕ} (hL : 0 < L) (H : RandomIFS L) {a α β : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hr : ∀ i, H.r i = a) (hdim : 1 < H.simDim)
    (hS : H.IsSupportingInterval α β) {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η)
    (hεη : ε + η < epsMain H a) {r : ℕ} (hr1 : 1 ≤ r)
    (hmean_r : ∀ z ∈ typeSpace a H.t H.θ ε,
      6 * (L : ℝ) < ∫ ω, (survivingBranchCount H ω (typeSpace a H.t H.θ ε) r z
        (typeSpace a H.t H.θ (ε + η)) : ℝ) ∂H.probMeasure)
    {n : ℕ} (hn_len : ell1Min a H.t H.θ (ε + η) / (6 * η) + 1 ≤ ((L : ℝ) * a) ^ n)
    (hn_a : ∀ k : ℕ, 0 < aSeq L n r (Nat.floor (Nfunc a α β ε η H n) + 1) k ∧
      aSeq L n r (Nat.floor (Nfunc a α β ε η H n) + 1) k < 1 / 2)
    (hn_sum : Summable (aSeq L n r (Nat.floor (Nfunc a α β ε η H n) + 1)))
    (l : Fin (gridCount a H.t H.θ ε η n)) :
    let N0 := Nat.floor (Nfunc a α β ε η H n) + 1
    let Tε := typeSpace a H.t H.θ ε
    let J := gridInterval a H.t H.θ ε η n l
    let Ωl := omegaEvent H a α β ε η n l
    let Surv := Ωl ∩ ⋂ M : ℕ,
      {ω | ∀ x ∈ J, 2 ^ M * N0 ≤ landingBranchCount H ω (n + M * r) x Tε}
    (∀ ω ∈ Ωl, ∀ x ∈ J, Nfunc a α β ε η H n <
      (landingBranchCount H ω n x (typeSpace a H.t H.θ (ε + η)) : ℝ)) ∧
    Multipliable (fun k : ℕ ↦ 1 - aSeq L n r N0 k) ∧
    1 - 2 * ∑' k : ℕ, aSeq L n r N0 k < ∏' k : ℕ, (1 - aSeq L n r N0 k) ∧
    (∏' k : ℕ, (1 - aSeq L n r N0 k)) * H.probMeasure.real Ωl ≤ H.probMeasure.real Surv ∧
    (0 < H.probMeasure.real Ωl →
      (∏' k : ℕ, (1 - aSeq L n r N0 k)) * H.probMeasure.real Ωl < H.probMeasure.real Surv) := by
  dsimp only; let N0 := Nat.floor (Nfunc a α β ε η H n) + 1
  let Tε := typeSpace a H.t H.θ ε; let W := typeSpace a H.t H.θ (ε + η)
  let J := gridInterval a H.t H.θ ε η n l; let Ωp := omegaPrefixEvent H a α β ε η n l
  let Ωl := omegaEvent H a α β ε η n l
  have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos
  have hεη_geom := lt_trans hεη (epsMain_lt_epsGeom H hL ha0 ha1); have hεη0 := add_pos hε0 hη0
  have hLa : 1 < (L : ℝ) * a := by
    have hsum := (H.lt_simDim_iff hL).1 hdim; simpa [hr, abs_of_pos ha0] using hsum
  refine ⟨fun ω hω x hx ↦ hω.1.2.1 x hx, ?_⟩
  let E : ℕ → Set (SampleSpace L) := fun M ↦
    {ω | ∀ x ∈ J, 2 ^ M * N0 ≤ landingBranchCount H ω (n + M * r) x Tε}
  have hE_meas : ∀ M, MeasurableSet (E M) := fun M ↦
    measurableSet_forall_Icc_branchCount_ge_nat hL H ha0 ha1 hr hε0 (n + M * r)
      (gridLeft a H.t H.θ ε η n l) (gridRight a H.t H.θ ε η n l) (2 ^ M * N0)
  have hΩp_meas := measurableSet_omegaPrefixEvent hL H ha0 ha1 hr α β hεη0 n l
  have hE0_sub : Ωp ⊆ E 0 := fun ω hω x hx ↦ by
    have hN0_le : N0 ≤ landingBranchCount H ω n x W := by_contra fun hnot ↦ by
      have h1 : landingBranchCount H ω n x W ≤ Nat.floor (Nfunc a α β ε η H n) := by
        dsimp [N0] at hnot; omega
      linarith [hω.2.1 x hx, (Nat.cast_le (α := ℝ).2 h1).trans
        (Nat.floor_le (Nfunc_pos hL H ha0 ha1 hS.1 hεη0 hεη_geom n).le)]
    simpa [E] using hN0_le.trans (landingBranchCount_mono H ω n x
      (typeSpace_subset_typeSpace_of_le hL ha0 ha1 H.t hθ hε0 (by linarith)))
  let Ωpref : ℕ → Set (SampleSpace L) := fun M ↦ Ωp ∩ ⋂ k ∈ Finset.range (M + 1), E k
  have hΩpref_meas : ∀ M, MeasurableSet (Ωpref M) := fun M ↦ hΩp_meas.inter
    (MeasurableSet.biInter (Finset.range (M + 1)).countable_toSet fun k _ ↦ hE_meas k)
  have hΩpref_inv : ∀ M, ∀ ω₁ ω₂ : SampleSpace L,
      (∀ p : List (Fin L), p.length < n + M * r → ω₁ p = ω₂ p) →
      (ω₁ ∈ Ωpref M ↔ ω₂ ∈ Ωpref M) := fun M ω₁ ω₂ heq ↦ by
    have h1 := omegaPrefixEvent_prefix_invariant H a α β ε η (Nat.le_add_right n (M * r)) l heq
    have h2 : (∀ k ∈ Finset.range (M + 1), ω₁ ∈ E k) ↔
        (∀ k ∈ Finset.range (M + 1), ω₂ ∈ E k) := forall₂_congr fun k hk ↦
      forall₂_congr fun x _ ↦ by
        have hk_le : n + k * r ≤ n + M * r := by
          have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk); nlinarith
        have hset : landingBranchSet H ω₁ (n + k * r) x Tε =
            landingBranchSet H ω₂ (n + k * r) x Tε := by
          ext w; simp only [mem_landingBranchSet]
          rw [iterInvMap_eq_of_eqOn_lt_length H (List.ofFn w) x fun p hp ↦
            heq p (lt_of_lt_of_le (by simpa using hp) hk_le)]
        simp [landingBranchCount_def, hset]
    simpa [Ωpref, mem_inter_iff, mem_iInter] using and_congr h1 h2
  have hstep_prob : ∀ M : ℕ, (1 - aSeq L n r N0 (M + 1)) * H.probMeasure.real (Ωpref M) ≤
        H.probMeasure.real (Ωpref (M + 1)) := fun M ↦ by
    let m := n + M * r; let N_prev := 2 ^ M * N0
    have hN_prev_pos : 0 < N_prev := mul_pos (pow_pos zero_lt_two M) (Nat.succ_pos _)
    let u := gridLeft a H.t H.θ ε η n l; let v := gridRight a H.t H.θ ε η n l
    let δ_mesh := η * a ^ (2 * n + (M + 1) * r); let X := denseMesh u v δ_mesh
    have hX_props := denseMesh_props (gridLeft_lt_gridRight hL ha0 ha1 H.t hθ hεη0 hεη_geom n l)
      (mul_pos hη0 (pow_pos ha0 (2 * n + (M + 1) * r)))
    have hdense_mr : ∀ x ∈ J, ∃ x' ∈ X, |x - x'| ≤ η * a ^ (m + r) := fun x hx ↦ by
      obtain ⟨x', hx'X, hdist⟩ := hX_props.2.1 x hx
      have hexp : m + r ≤ 2 * n + (M + 1) * r := by dsimp [m]; rw [Nat.add_mul, one_mul]; omega
      exact ⟨x', hx'X, hdist.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha0.le ha1.le hexp) hη0.le)⟩
    have hX_card : X.card ≤ L ^ (n + (M + 1) * r) := by
      have ha_pos : 0 < a ^ (n + (M + 1) * r) := pow_pos ha0 _; have han_pos := pow_pos ha0 n
      have h1 : (v - u) / δ_mesh ≤
          (ell1Min a H.t H.θ (ε + η) / (6 * η)) / a ^ (n + (M + 1) * r) := by
        rw [show δ_mesh = η * a ^ n * a ^ (n + (M + 1) * r) by
          dsimp [δ_mesh]; rw [mul_assoc, ← pow_add,
            show n + (n + (M + 1) * r) = 2 * n + (M + 1) * r by omega]]
        exact (div_le_div_of_nonneg_right
          (gridRight_sub_gridLeft_le hL ha0 ha1 H.t hθ hεη0 hεη_geom n l) (by positivity)).trans_eq
          (by field_simp [han_pos.ne', hη0.ne', ha_pos.ne'])
      have h2 : (1 : ℝ) ≤ 1 / a ^ (n + (M + 1) * r) :=
        (one_le_div ha_pos).2 (pow_le_one₀ ha0.le ha1.le)
      have h3 : (X.card : ℝ) ≤
          (ell1Min a H.t H.θ (ε + η) / (6 * η) + 1) / a ^ (n + (M + 1) * r) := by
        rw [add_div]; linarith [hX_props.2.2]
      have h4 : ell1Min a H.t H.θ (ε + η) / (6 * η) + 1 ≤ ((L : ℝ) * a) ^ (n + (M + 1) * r) :=
        hn_len.trans (le_trans (le_mul_of_one_le_right (pow_nonneg (by positivity) n)
          (one_le_pow₀ hLa.le)) (pow_add _ n ((M + 1) * r)).symm.le)
      have hX_le_r : (X.card : ℝ) ≤ ((L ^ (n + (M + 1) * r) : ℕ) : ℝ) := by
        rw [Nat.cast_pow]; exact h3.trans ((div_le_div_of_nonneg_right h4 ha_pos.le).trans_eq
          (by rw [mul_pow, mul_div_cancel_right₀ _ ha_pos.ne']))
      exact_mod_cast hX_le_r
    have hΩ_next : Ωpref (M + 1) = Ωpref M ∩ E (M + 1) := by
      ext ω; simp only [Ωpref, mem_inter_iff, mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun ⟨hp, hk⟩ ↦ ⟨⟨hp, fun k hkM ↦ hk k (Nat.le_succ_of_le hkM)⟩, hk (M + 1) le_rfl⟩,
        fun ⟨⟨hp, hk⟩, hM1⟩ ↦ ⟨hp, fun k hkM1 ↦
          (Nat.lt_or_eq_of_le hkM1).elim (fun h ↦ hk k (Nat.lt_succ_iff.1 h)) (fun h ↦ h ▸ hM1)⟩⟩
    have hdiff_sub : Ωpref M \ E (M + 1) ⊆
        ⋃ x' ∈ X, Ωpref M ∩ {ω | landingBranchCount H ω (m + r) x' W ≤ 2 * N_prev} := by
      rintro ω ⟨hωA, hωnotE⟩; by_contra hnone; rw [mem_iUnion₂] at hnone; push Not at hnone
      have hJ_gt := (fact_meas hL H ha0 ha1 hr hε0 hη0 (m + r) u v X hdense_mr (2 * N_prev)).1
        fun x' hx' ↦ lt_of_not_ge fun hle ↦ hnone x' hx' ⟨hωA, hle⟩
      exact hωnotE fun x hx ↦ by
        rw [show n + (M + 1) * r = m + r by dsimp [m]; ring]
        exact (hJ_gt x hx).le.trans_eq' (by dsimp [N_prev]; ring)
    have hstep_x' : ∀ x' ∈ X, H.probMeasure.real (Ωpref M ∩
          {ω | landingBranchCount H ω (m + r) x' W ≤ 2 * N_prev}) ≤
        (cramerTau L r) ^ N_prev * H.probMeasure.real (Ωpref M) := fun x' hx' ↦
      cramer_step_cond hL H ha0 ha1 hε0 hη0 hr1 hmean_r (m := m) (N_prev := N_prev) hN_prev_pos
        (A := Ωpref M) (hΩpref_meas M) (hΩpref_inv M) (x := x') fun ω hω ↦
          (mem_iInter₂.1 hω.2 M (Finset.mem_range.2 (Nat.lt_succ_self M))) x' (hX_props.1 x' hx')
    have hdiff_le : H.probMeasure.real (Ωpref M \ E (M + 1)) ≤
        aSeq L n r N0 (M + 1) * H.probMeasure.real (Ωpref M) := by
      have hsum := (measureReal_mono hdiff_sub (measure_ne_top _ _)).trans
        ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hstep_x'))
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hsum
      have hX_real : (X.card : ℝ) ≤ (L : ℝ) ^ (n + (M + 1) * r) := by exact_mod_cast hX_card
      rw [show aSeq L n r N0 (M + 1) = (L : ℝ) ^ (n + (M + 1) * r) * (cramerTau L r) ^ N_prev by
        simp [aSeq, N_prev]]
      exact hsum.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hX_real (pow_nonneg (cramerTau_pos L r).le _))
        measureReal_nonneg)
    have hΩ_union : H.probMeasure.real (Ωpref (M + 1)) +
        H.probMeasure.real (Ωpref M \ E (M + 1)) = H.probMeasure.real (Ωpref M) := by
      rw [← measureReal_union (by rw [hΩ_next, Set.disjoint_left]; exact fun _ h1 h2 ↦ h2.2 h1.2)
        ((hΩpref_meas M).diff (hE_meas (M + 1))),
        show Ωpref (M + 1) ∪ (Ωpref M \ E (M + 1)) = Ωpref M from by
          rw [hΩ_next]; ext ω; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto]
    linarith
  have hΩpref0 : Ωpref 0 = Ωp := by
    ext ω; simp only [Ωpref, zero_add, Finset.range_one, mem_inter_iff, Finset.mem_singleton,
      iInter_iInter_eq_left]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hE0_sub h⟩⟩
  have hprod_le : ∀ M : ℕ, (∏ k ∈ Finset.range M, (1 - aSeq L n r N0 (k + 1))) *
      H.probMeasure.real Ωp ≤ H.probMeasure.real (Ωpref M) := fun M ↦ by
    induction M with
    | zero => simp [hΩpref0]
    | succ M ih =>
      have h1s : 0 ≤ 1 - aSeq L n r N0 (M + 1) := by linarith [(hn_a (M + 1)).2]
      rw [Finset.prod_range_succ, mul_assoc, mul_comm (1 - aSeq L n r N0 (M + 1))]
      exact ((mul_le_mul_of_nonneg_left ih h1s).trans_eq' (by ring)).trans (hstep_prob M)
  obtain ⟨hhas, hpos_inf, hsum_lt_inf⟩ := hasProd_one_sub_of_summable hn_a hn_sum
  have htprod_eq : ∏' k : ℕ, (1 - aSeq L n r N0 k) =
      ⨅ M : ℕ, ∏ k ∈ Finset.range M, (1 - aSeq L n r N0 k) := hhas.tprod_eq
  let c0 : ℝ := 1 - aSeq L n r N0 0
  have hc0_pos : 0 < c0 := by dsimp [c0]; linarith [(hn_a 0).2]
  have hc0_lt : c0 < 1 := by dsimp [c0]; linarith [(hn_a 0).1]
  have hbdd_P : BddBelow (range fun M : ℕ ↦ ∏ k ∈ Finset.range M, (1 - aSeq L n r N0 k)) :=
    ⟨0, by rintro _ ⟨M, rfl⟩; exact Finset.prod_nonneg fun k _ ↦ by linarith [(hn_a k).2]⟩
  have htprod_div_bd : ∀ M : ℕ, ((∏' k : ℕ, (1 - aSeq L n r N0 k)) / c0) *
      H.probMeasure.real Ωp ≤ H.probMeasure.real (Ωpref M) := fun M ↦ by
    refine (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg).trans (hprod_le M)
    rw [div_le_iff₀ hc0_pos]; dsimp only [c0]
    rw [← Finset.prod_range_succ' (fun k ↦ 1 - aSeq L n r N0 k) M, htprod_eq]
    exact ciInf_le hbdd_P (M + 1)
  have hanti : Antitone Ωpref := fun M₁ M₂ hM ω ⟨h1, h2⟩ ↦ ⟨h1, by
    simp only [mem_iInter, Finset.mem_range] at h2 ⊢
    exact fun k hk ↦ h2 k (lt_of_lt_of_le hk (Nat.add_le_add_right hM 1))⟩
  have hInter_eq : (⋂ M : ℕ, Ωpref M) = Ωp ∩ ⋂ M : ℕ, E M := by
    ext ω; simp only [Ωpref, mem_iInter, mem_inter_iff, Finset.mem_range]
    exact ⟨fun h ↦ ⟨(h 0).1, fun M ↦ (h M).2 M (Nat.lt_succ_self M)⟩,
      fun ⟨h1, h2⟩ M ↦ ⟨h1, fun k _ ↦ h2 k⟩⟩
  have hnn : 0 ≤ ((∏' k : ℕ, (1 - aSeq L n r N0 k)) / c0) * H.probMeasure.real Ωp :=
    mul_nonneg (div_nonneg (htprod_eq ▸ hpos_inf.le) hc0_pos.le) measureReal_nonneg
  have hreal_p : ((∏' k : ℕ, (1 - aSeq L n r N0 k)) / c0) * H.probMeasure.real Ωp ≤
      H.probMeasure.real (Ωp ∩ ⋂ M : ℕ, E M) := by
    rw [← ENNReal.toReal_ofReal hnn]; refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [← hInter_eq, hanti.measure_iInter (fun M ↦ (hΩpref_meas M).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    exact le_iInf fun M ↦ (ENNReal.ofReal_le_ofReal (htprod_div_bd M)).trans_eq
      (by rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)])
  have hgood_real : ∀ S : Set (SampleSpace L),
      H.probMeasure.real (S ∩ H.goodSampleSet) = H.probMeasure.real S := fun S ↦ by
    have hgc : H.probMeasure (H.goodSampleSetᶜ) = 0 := by
      rw [measure_compl (measurableSet_goodSampleSet H) (measure_ne_top _ _),
        measure_univ, H.probMeasure_goodSampleSet_eq_one, tsub_self]
    have hsubS : S ⊆ (S ∩ H.goodSampleSet) ∪ H.goodSampleSetᶜ := fun ω hω ↦
      (Classical.em (ω ∈ H.goodSampleSet)).imp (fun hg ↦ ⟨hω, hg⟩) id
    have heq : H.probMeasure (S ∩ H.goodSampleSet) = H.probMeasure S := le_antisymm
      (measure_mono inter_subset_left) ((measure_mono hsubS).trans
        ((measure_union_le _ _).trans (by simp [hgc])))
    simp only [Measure.real, heq]
  have hmul_c0 : (∏' k : ℕ, (1 - aSeq L n r N0 k)) * H.probMeasure.real Ωl ≤
      c0 * H.probMeasure.real (Ωl ∩ ⋂ M : ℕ, E M) := by
    rw [show Ωl ∩ (⋂ M : ℕ, E M) = (Ωp ∩ ⋂ M : ℕ, E M) ∩ H.goodSampleSet from
      Set.ext fun ω ↦ by simp only [Ωl, omegaEvent, mem_inter_iff]; tauto, hgood_real,
      show H.probMeasure.real Ωl = H.probMeasure.real Ωp from hgood_real Ωp]
    have := mul_le_mul_of_nonneg_left hreal_p hc0_pos.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hc0_pos.ne'] at this
  refine ⟨⟨_, hhas⟩, htprod_eq ▸ hsum_lt_inf,
    hmul_c0.trans (mul_le_of_le_one_left measureReal_nonneg hc0_lt.le), fun hpos ↦ ?_⟩
  have hprod_pos : 0 < (∏' k : ℕ, (1 - aSeq L n r N0 k)) * H.probMeasure.real Ωl :=
    mul_pos (htprod_eq ▸ hpos_inf) hpos
  nlinarith

end CramerInduction

/-! ### Part 5: Theorem `\label{y79}` — Supercritical Homogeneous RIFS Interior -/

section MainTheorem

private lemma Icc_subset_attractor_of_branchCount {L : ℕ} (hL : 0 < L) (H : RandomIFS L)
    {a α β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a)
    (hS : H.IsSupportingInterval α β) {ω : SampleSpace L} (hω : ω ∈ H.goodSampleSet)
    {ε : ℝ} {n r N0 : ℕ} (hr1 : 1 ≤ r) (hN0 : 0 < N0) {u v : ℝ}
    (hcount : ∀ M : ℕ, ∀ x ∈ Icc u v,
      2 ^ M * N0 ≤ landingBranchCount H ω (n + M * r) x (typeSpace a H.t H.θ ε)) :
    Icc u v ⊆ H.attractor ω := by
  intro x hx; rw [H.mem_attractor_iff hS hω x]; intro k; let m := n + k * r
  have hkm : k ≤ m := le_trans (Nat.le_mul_of_pos_right k hr1) (Nat.le_add_left _ n)
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.1 (lt_of_lt_of_le (mul_pos (pow_pos zero_lt_two k) hN0)
    (hcount k x hx))
  have hy₁ : iterInvMap H ω (List.ofFn w₁) x ∈ Icc α β :=
    preTypeSpace_subset_supporting_interval H hL ha0 ha1 hr hS
      (typeSpace_subset_preTypeSpace a H.t H.θ ε (mem_landingBranchSet.1 hw₁))
  let u₀ : Fin k → Fin L := fun j ↦ w₁ ⟨j.1, lt_of_lt_of_le j.2 hkm⟩
  let v₀ : Fin (m - k) → Fin L := fun j ↦ w₁ ⟨k + j.1, by omega⟩
  have hsplit : List.ofFn w₁ = List.ofFn u₀ ++ List.ofFn v₀ :=
    List.ext_getElem (by simp; omega) fun j _ _ ↦ by
      rw [List.getElem_ofFn, List.getElem_append]; split_ifs with hlt
      · rw [List.length_ofFn] at hlt; simp [u₀]
      · rw [List.length_ofFn] at hlt; simp only [List.length_ofFn, List.getElem_ofFn, v₀]
        congr 1; ext; dsimp; omega
  refine ⟨u₀, H.iterMap (shiftSample ω (List.ofFn u₀)) (List.ofFn v₀)
      (iterInvMap H ω (List.ofFn w₁) x),
    hS.iterMap_mapsTo (H.shiftSample_mem_goodSampleSet hω _) _ hy₁, ?_⟩
  rw [← H.iterMap_append, ← hsplit, iterMap_iterInvMap]

/-- **Theorem `\label{y79}`**: every homogeneous RIFS `H` (`0 < L`, common ratio `a ∈ (0, 1)`,
`1 < H.simDim`) almost surely has an attractor `H.attractor ω` with nonempty interior. -/
theorem homogeneous_ae_nonempty_interior_of_one_lt_simDim {L : ℕ} (hL : 0 < L)
    (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a)
    (hdim : 1 < H.simDim) : ∀ᵐ ω ∂H.probMeasure, (interior (H.attractor ω)).Nonempty := by
  rw [ae_iff]; obtain ⟨α, β, hS⟩ := H.exists_isSupportingInterval
  have hLa : 1 < (L : ℝ) * a := by
    simpa [hr, abs_of_pos ha0] using (H.lt_simDim_iff hL).1 hdim
  have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos
  have hm_pos := epsMain_pos H hL ha0 ha1 hLa; let ε : ℝ := epsMain H a / 2
  obtain ⟨η, _, _, _, r, hη0, hη_lt, _, _, _, hr1, _, hmean_r⟩ :=
    exists_r_iterate_indicator_gt H hL ha0 ha1 hr hdim (half_pos hm_pos) (half_lt_self hm_pos)
  have hε0 : 0 < ε := half_pos hm_pos
  have hεη_geom := lt_trans hη_lt (epsMain_lt_epsGeom H hL ha0 ha1)
  have hcN : 0 < volume.real (typeSpace a H.t H.θ (ε + η)) / (2 * (β - α)) := by
    have := volume_real_typeSpace_pos hL ha0 ha1 H.t hθ (add_pos hε0 hη0) hεη_geom
    have := hS.1; positivity
  have hbad_le : ∀ k : ℕ, H.probMeasure {ω | ¬ (interior (H.attractor ω)).Nonempty} ≤
      ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k ↦ by
    obtain ⟨n2, hn2⟩ := exists_n2_aSeq_bounds hL ha0 hLa r η (ell1Min a H.t H.θ (ε + η)) hcN
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
    obtain ⟨hn_len, hn_a, hn_sum, htsum⟩ := hn2 n2 le_rfl
    let N0 := Nat.floor (Nfunc a α β ε η H n2) + 1; let Tε := typeSpace a H.t H.θ ε
    let G_l : Fin (gridCount a H.t H.θ ε η n2) → Set (SampleSpace L) := fun l ↦
      omegaEvent H a α β ε η n2 l ∩ ⋂ M : ℕ, {ω | ∀ x ∈ gridInterval a H.t H.θ ε η n2 l,
        2 ^ M * N0 ≤ landingBranchCount H ω (n2 + M * r) x Tε}
    have hω_meas : ∀ l, MeasurableSet (omegaEvent H a α β ε η n2 l) := fun l ↦
      (measurableSet_omegaPrefixEvent hL H ha0 ha1 hr α β (add_pos hε0 hη0) n2 l).inter
        (measurableSet_goodSampleSet H)
    have hω_disj : Pairwise (Function.onFun Disjoint (omegaEvent H a α β ε η n2)) :=
      fun l₁ l₂ hne ↦ (pairwise_disjoint_omegaPrefixEvent H a α β ε η n2 hne).mono
        inter_subset_left inter_subset_left
    have hGl_meas : ∀ l, MeasurableSet (G_l l) := fun l ↦ (hω_meas l).inter
      (MeasurableSet.iInter fun M ↦ measurableSet_forall_Icc_branchCount_ge_nat hL H ha0 ha1 hr
        hε0 (n2 + M * r) (gridLeft a H.t H.θ ε η n2 l) (gridRight a H.t H.θ ε η n2 l) (2 ^ M * N0))
    have hGl_disj : Pairwise (Function.onFun Disjoint G_l) := fun l₁ l₂ hne ↦
      (hω_disj hne).mono inter_subset_left inter_subset_left
    let G : Set (SampleSpace L) := ⋃ l, G_l l
    have hG_meas : MeasurableSet G := MeasurableSet.iUnion hGl_meas
    have hG_sub : G ⊆ {ω | (interior (H.attractor ω)).Nonempty} := by
      rintro ω ⟨_, ⟨l, rfl⟩, hω⟩
      have hsub_acc := Icc_subset_attractor_of_branchCount hL H ha0 ha1 hr hS hω.1.2 hr1
        (Nat.succ_pos _) fun M x hx ↦ (mem_iInter.1 hω.2 M) x hx
      exact (nonempty_Ioo.2 (gridLeft_lt_gridRight hL ha0 ha1 H.t hθ (add_pos hε0 hη0)
        hεη_geom n2 l)).mono (isOpen_Ioo.subset_interior_iff.2 (Ioo_subset_Icc_self.trans hsub_acc))
    have hω_sum : ∑ l : Fin (gridCount a H.t H.θ ε η n2),
        H.probMeasure.real (omegaEvent H a α β ε η n2 l) = 1 := by
      rw [← measureReal_iUnion_fintype hω_disj hω_meas]
      have hunion : (⋃ l, omegaEvent H a α β ε η n2 l) = H.goodSampleSet := by
        simp only [omegaEvent, ← iUnion_inter, iUnion_omegaPrefixEvent_eq hL H ha0 ha1 hr hS hε0
          hη0 hεη_geom n2]
        exact inter_eq_right.2 (goodSampleSet_subset_goodPrefixSet H n2)
      rw [hunion, Measure.real, H.probMeasure_goodSampleSet_eq_one, ENNReal.toReal_one]
    have hG_ge : 1 - 1 / ((k : ℝ) + 1) ≤ H.probMeasure.real G := by
      have hlast : ∀ l : Fin (gridCount a H.t H.θ ε η n2),
          (1 - 2 * ∑' j : ℕ, aSeq L n2 r N0 j) * H.probMeasure.real (omegaEvent H a α β ε η n2 l) ≤
            H.probMeasure.real (G_l l) := fun l ↦ by
        obtain ⟨_, _, hlt_pr, hpr_le, _⟩ := lemma_last hL H ha0 ha1 hr hdim hS hε0 hη0 hη_lt hr1
          (fun z hz ↦ hmean_r r le_rfl ⟨z, hz⟩) hn_len hn_a hn_sum l
        exact (mul_le_mul_of_nonneg_right hlt_pr.le measureReal_nonneg).trans hpr_le
      calc 1 - 1 / ((k : ℝ) + 1)
          ≤ 1 - 2 * ∑' j : ℕ, aSeq L n2 r N0 j := by dsimp only [N0, Nfunc] at htsum ⊢; linarith
        _ = ∑ l, (1 - 2 * ∑' j : ℕ, aSeq L n2 r N0 j) *
              H.probMeasure.real (omegaEvent H a α β ε η n2 l) := by
            rw [← Finset.mul_sum, hω_sum, mul_one]
        _ ≤ ∑ l, H.probMeasure.real (G_l l) := Finset.sum_le_sum fun l _ ↦ hlast l
        _ = H.probMeasure.real G := (measureReal_iUnion_fintype hGl_disj hGl_meas).symm
    have hcompl_le : H.probMeasure.real Gᶜ ≤ 1 / ((k : ℝ) + 1) := by
      have := measureReal_add_measureReal_compl (μ := H.probMeasure) hG_meas
      have huniv : H.probMeasure.real Set.univ = 1 := by simp
      linarith
    calc H.probMeasure {ω | ¬ (interior (H.attractor ω)).Nonempty}
        ≤ H.probMeasure Gᶜ := measure_mono fun ω hω hG ↦ hω (hG_sub hG)
      _ = ENNReal.ofReal (H.probMeasure.real Gᶜ) := by
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := ENNReal.ofReal_le_ofReal hcompl_le
  have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have h0 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h0
  exact le_bot_iff.1 (ge_of_tendsto hlim (Eventually.of_forall hbad_le))

end MainTheorem

end Papers.arxiv_2305_00246

end

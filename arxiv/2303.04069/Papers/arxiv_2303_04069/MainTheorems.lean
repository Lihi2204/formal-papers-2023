module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Céline Bonnet, Hélène Leman, "Site
   frequency spectrum of a rescued population under rare resistant mutations", arXiv:2303.04069,
   https://arxiv.org/abs/2303.04069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04069.AppendixAtLeastOne
public import Papers.arxiv_2303_04069.ResistantMutations
public import Papers.arxiv_2303_04069.SensitiveMutations

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Main Theorems, Section 5 Corollaries, Lemma A.3 Bridge, and Source Discrepancy Disproofs

This module establishes the headline results of Bonnet & Leman (`arXiv:2303.04069v1`,
`2023-03-07`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean
axioms:

* Theorem 2.1 (`theorem_mainth`, `main.tex:161-166`): fixed-frequency SFS
  asymptotic `𝔼[S_i^N(t_N)] ~_{N → ∞} I(i) (2 b₀ γ ω / (λ₁ + λ₀)) N^{λ₁ t + 1 - α}` for `i ≥ 1`
  and `t > 0`.
* Theorem 2.2 (`theorem_mainth2`,
  `main.tex:179-193`) and Section 5 right-tail corollaries `S_x(t_N) := S_{x, +∞}(t_N)`
  (`cor_Sbx`, `cor_Sux`, `cor_Sx`, `eq_interSb`, `eq_interSu`, `eq_interSux`, `main.tex:870-924`).
* Appendix Lemma A.3 (`\label{lem:TN_annexe}`, `main.tex:1020-1081`) bridged directly to the
  process ancestral-cell measure `sensAncestralCellMeasure` conditioned on
  `1 ≤ ancestralResistantCount`: repaired conditional generation PMF
  (`lemma_TN_annexe_gen_repaired`) and appearance-time density (`lemma_TN_annexe_time_repaired`,
  `lemma_TN_annexe_time_hasPDF`, `lemma_TN_annexe_time_pdf`), together with disproofs of the
  unshifted formulas (`lemma_TN_annexe_gen_disproof`, `lemma_TN_annexe_time_disproof`).
* Source discrepancy disproofs (`theorem_mainth_zero_t_disproof`, `theorem_mainth2_zero_t_disproof`,
  `theorem_mainth_zero_i_disproof`, `theorem_mainth2_K_literal_disproof`) and Section 5 joint
  parameter non-vacuity (`section5_reference_parameters_nonvacuous`) are proved in
  `Papers.arxiv_2303_04069.ErrataAndWitness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_04069

open Real MeasureTheory Filter Set ProbabilityTheory Asymptotics
open scoped ENNReal MeasureTheory Topology Asymptotics

/-! ### 1. Theorem 2.1 (`mainth`): Small-family SFS asymptotic (`i ≥ 1`, `t > 0`) -/

/-- Measurability of the total population SFS `popSFS · i t` on `Fin N → RescueConfig`. -/
@[fun_prop]
theorem measurable_popSFS {N : ℕ} (i : ℕ) (t : ℝ) :
    Measurable fun ωs : Fin N → RescueConfig ↦ popSFS ωs i t := by
  simp_rw [popSFS_apply]
  exact (measurable_popSFSResistant i t).add (measurable_popSFSSensitive i t)

/-- Integrability of `popSFS · i t` under `rescuePopMeasure` for `1 ≤ i`. -/
theorem integrable_popSFS {b₀ d₀ b₁ d₁ ω γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hγ : γ_N ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) (N : ℕ) {i : ℕ} (hi : 1 ≤ i) (t : ℝ) :
    Integrable (fun ωs : Fin N → RescueConfig ↦ (popSFS ωs i t : ℝ))
      (rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N) := by
  have heq : (fun ωs : Fin N → RescueConfig ↦ (popSFS ωs i t : ℝ)) =
      fun ωs ↦ (popSFSResistant ωs i t : ℝ) + (popSFSSensitive ωs i t : ℝ) := by
    ext ωs; simp [popSFS_apply]
  rw [heq]
  exact (integrable_popSFSResistant hb₀ hd₀ hd₁ hb₁ hγ ν hν_int hν_mean N i t).add
    (integrable_popSFSSensitive hb₀ hd₀ b₁ d₁ hγ ν hν_int N hi t)

/-- Exact expectation split `𝔼[S_i^N(t)] = 𝔼[S̄_i^N(t)] + 𝔼[S̲_i^N(t)]` for `1 ≤ i`. -/
theorem integral_popSFS_eq_add {b₀ d₀ b₁ d₁ ω γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hγ : γ_N ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) (N : ℕ) {i : ℕ} (hi : 1 ≤ i) (t : ℝ) :
    ∫ ωs : Fin N → RescueConfig, (popSFS ωs i t : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N =
      (∫ ωs : Fin N → RescueConfig, (popSFSResistant ωs i t : ℝ)
          ∂rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N) +
        ∫ ωs : Fin N → RescueConfig, (popSFSSensitive ωs i t : ℝ)
          ∂rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N := by
  have heq : (fun ωs : Fin N → RescueConfig ↦ (popSFS ωs i t : ℝ)) =
      fun ωs ↦ (popSFSResistant ωs i t : ℝ) + (popSFSSensitive ωs i t : ℝ) := by
    ext ωs; simp [popSFS_apply]
  rw [heq]
  exact integral_add
    (integrable_popSFSResistant hb₀ hd₀ hd₁ hb₁ hγ ν hν_int hν_mean N i t)
    (integrable_popSFSSensitive hb₀ hd₀ b₁ d₁ hγ ν hν_int N hi t)

/-- Theorem 2.1 (`\label{mainth}`, `main.tex:161-166`): for all `i ≥ 1` and `t > 0`,
`𝔼[S_i^N(t_N)] ~_{N → ∞} I(i) (2 b₀ γ ω / (λ₁ + λ₀)) N^{λ₁ t + 1 - α}`. -/
theorem theorem_mainth {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 < ω) (hγ : 0 < γ) (hα : 0 < α)
    {t : ℝ} (ht : 0 < t) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2)
    {i : ℕ} (hi : 1 ≤ i) :
    (fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig, (popSFS ωs i (timeScale t N) : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
      fun N : ℕ ↦ sfsShapeIntegral b₁ d₁ i *
        (2 * b₀ * γ * ω / (lambda1 b₁ d₁ + lambda0 b₀ d₀)) *
        (N : ℝ) ^ (lambda1 b₁ d₁ * t + 1 - α) := by
  have hlam0 := lambda0_pos hd₀; have hlam1 := lambda1_pos hb₁
  have hI := sfsShapeIntegral_pos hd₁ hb₁ hi
  let C := sfsShapeIntegral b₁ d₁ i * (2 * b₀ * γ * ω / (lambda1 b₁ d₁ + lambda0 b₀ d₀))
  have hC : 0 < C := by positivity
  let R_rhs : ℕ → ℝ := fun N ↦ C * (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α)
  have hR : (fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig,
      (popSFSResistant ωs i (timeScale t N) : ℝ)
      ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop] R_rhs :=
    lemma_Sbieq hb₀ hd₀ hd₁ hb₁ hω hγ hα ht ν hν_int hν_mean hi
  have hS := lemma_Sui hb₀ hd₀ hd₁ hb₁ hγ hα ht ν hν_int hν_mean hi
  have hpow_lo : (fun N : ℕ ↦ (N : ℝ) ^ (1 - α)) =o[atTop] R_rhs := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hlim := ((tendsto_rpow_neg_atTop (mul_pos hlam1 ht)).const_mul C⁻¹)
      rw [mul_zero] at hlim
      refine hlim.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hRpow : (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α) =
          (N : ℝ) ^ (1 - α) * (N : ℝ) ^ (lambda1 b₁ d₁ * t) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      dsimp only [R_rhs]
      rw [hRpow, Real.rpow_neg hNpos.le]
      field_simp [hC.ne', (Real.rpow_pos_of_pos hNpos _).ne']
    · filter_upwards [eventually_ge_atTop 1] with N hN h0
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      exact absurd h0 (mul_pos hC (Real.rpow_pos_of_pos hNpos _)).ne'
  have hadd := hR.add_isLittleO (hS.trans_isLittleO hpow_lo)
  refine (hadd.congr_left ?_).congr_right (Eventually.of_forall fun N ↦ by
    dsimp only [R_rhs, C]; ring_nf)
  filter_upwards [eventually_gammaSeq_mem_Ioo hα hγ] with N hγN
  exact (integral_popSFS_eq_add hb₀ hd₀ hd₁ hb₁ ⟨hγN.1.le, hγN.2⟩ ν hν_int hν_mean N hi
    (timeScale t N)).symm

/-! ### 2. Theorem 2.2 (`mainth2`) and Section 5 Right-Tail Corollaries (`S_x`) -/

private lemma ae_exists_upper_popSFSResistant' {b₀ d₀ b₁ d₁ : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {γ_N : ℝ} (hγ : γ_N ∈ Set.Ico (0 : ℝ) 1)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (N : ℕ) (T : ℝ) :
    ∀ᵐ ωs ∂rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N,
      ∃ M : ℕ, ∀ i : ℕ, M < i → popSFSResistant ωs i T = 0 := by
  classical
  have hcell : ∀ᵐ ωc ∂rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν,
      ∃ M : ℕ, ∀ i : ℕ, M < i → sfsResistantCell ωc i T = 0 := by
    let S := sensTreeMeasure b₀ d₀ γ_N ν; let Q := ctBinaryTreeMeasure b₁ d₁ ν
    have hQ_all : ∀ᵐ ω₂ ∂Q, ∀ u : List ℕ, (ctBornSet (ctBinaryShift u ω₂) T).Finite :=
      ae_all_iff.mpr fun u ↦ (measurePreserving_ctBinaryShift b₁ d₁ ν u).quasiMeasurePreserving.ae
        (ae_finite_ctBornSet (lt_of_le_of_lt hd₁ hb₁) hd₁ ν T)
    rw [rescueCellMeasure_def]
    filter_upwards [(⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩ :
        MeasurePreserving Prod.fst (S.prod Q) S).quasiMeasurePreserving.ae
        (ae_finite_ancestralResistantSet hb₀ hd₀ hγ ν),
      (⟨measurable_snd, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩ :
        MeasurePreserving Prod.snd (S.prod Q) Q).quasiMeasurePreserving.ae hQ_all]
      with ωc hfin hborn
    have hborn_u : ∀ u : List ℕ,
        (ctBornSet (ctBinaryShift u ωc.2) (T - sensBirthTime ωc.1 u)).Finite := fun u ↦
      (hborn u).subset fun v hv ↦ mem_ctBornSet_iff.mpr ⟨(mem_ctBornSet_iff.mp hv).1,
        (mem_ctBornSet_iff.mp hv).2.trans (sub_le_self T (sensBirthTime_nonneg ωc.1 u))⟩
    let M := hfin.toFinset.sup fun u ↦ (hborn_u u).toFinset.sup fun v ↦
      ctSubtreePopSize (ctBinaryShift u ωc.2) v (T - sensBirthTime ωc.1 u)
    refine ⟨M, fun i hi ↦ ?_⟩; rw [sfsResistantCell_of_finite hfin]
    refine Finset.sum_eq_zero fun u hu ↦ ?_; rw [ctNeutralSFS_of_finite (hborn_u u) i]
    refine Finset.sum_eq_zero fun v hv ↦ ?_; rw [Finset.mem_filter] at hv
    have hv_le : ctSubtreePopSize (ctBinaryShift u ωc.2) v (T - sensBirthTime ωc.1 u) ≤ M :=
      (Finset.le_sup (f := fun v ↦ ctSubtreePopSize (ctBinaryShift u ωc.2) v
        (T - sensBirthTime ωc.1 u)) hv.1).trans
        (Finset.le_sup (f := fun u ↦ (hborn_u u).toFinset.sup fun v ↦
          ctSubtreePopSize (ctBinaryShift u ωc.2) v (T - sensBirthTime ωc.1 u)) hu)
    omega
  have hmp : ∀ j : Fin N, MeasurePreserving (fun ωs : Fin N → RescueConfig ↦ ωs j)
      (rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N) (rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν) :=
    fun j ↦ by rw [rescuePopMeasure_def]; exact measurePreserving_eval _ j
  filter_upwards [ae_all_iff.mpr fun j : Fin N ↦
    (hmp j).quasiMeasurePreserving.ae hcell] with ωs hj
  choose M hM using hj; refine ⟨Finset.univ.sup M, fun i hi ↦ ?_⟩; rw [popSFSResistant_apply]
  exact Finset.sum_eq_zero fun j _ ↦ hM j i ((Finset.le_sup (Finset.mem_univ j)).trans_lt hi)

private lemma exists_upper_popSFSSensitive' {N : ℕ} (ωs : Fin N → RescueConfig) (T : ℝ) :
    ∃ M : ℕ, ∀ i, M < i → popSFSSensitive ωs i T = 0 := by
  classical
  have hcell (ω : RescueConfig) : ∃ M : ℕ, ∀ i, M < i → sfsSensitiveCell ω i T = 0 := by
    by_cases hfin : (sensBranchSet ω.1).Finite
    · refine ⟨(hfin.toFinset.image (resDescCountOfSens ω · T)).sup id, fun i hi ↦ ?_⟩
      rw [sfsSensitiveCell_of_finite hfin i T]; refine Finset.sum_eq_zero fun w hw ↦ ?_
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hw
      have : resDescCountOfSens ω w T ≤ (hfin.toFinset.image (resDescCountOfSens ω · T)).sup id :=
        Finset.le_sup (f := id)
          (Finset.mem_image_of_mem (resDescCountOfSens ω · T) (hfin.mem_toFinset.mpr hw.1))
      omega
    · exact ⟨0, fun i _ ↦ sfsSensitiveCell_of_infinite hfin i T⟩
  choose M_fn hM_fn using fun j : Fin N ↦ hcell (ωs j)
  refine ⟨Finset.univ.sup M_fn, fun i hi ↦ ?_⟩; rw [popSFSSensitive_apply]
  exact Finset.sum_eq_zero fun j _ ↦
    hM_fn j i (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ j)) hi)

/-- Almost-everywhere additive split
`popSFSInterval = popSFSResistantInterval + popSFSSensitiveInterval` under `rescuePopMeasure`. -/
theorem ae_popSFSInterval_eq_add {b₀ d₀ b₁ d₁ : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {γ_N : ℝ} (hγ : γ_N ∈ Set.Ico (0 : ℝ) 1)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (N : ℕ) (lam1 t : ℝ) (x₁ x₂ : ℝ≥0∞) :
    ∀ᵐ ωs ∂rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N,
      popSFSInterval ωs lam1 t x₁ x₂ =
        popSFSResistantInterval ωs lam1 t x₁ x₂ + popSFSSensitiveInterval ωs lam1 t x₁ x₂ := by
  classical
  filter_upwards [ae_exists_upper_popSFSResistant' hb₀ hd₀ hd₁ hb₁ hγ ν N t] with ωs ⟨M₁, hM₁⟩
  obtain ⟨M₂, hM₂⟩ := exists_upper_popSFSSensitive' ωs t
  let M := max M₁ M₂
  have h1 : ∀ i, i ∉ Finset.range (M + 1) →
      (if inLargeFamilyRange lam1 t x₁ x₂ i then popSFS ωs i t else 0) = 0 := fun i hi ↦ by
    simp only [Finset.mem_range, not_lt] at hi
    rw [popSFS_apply, hM₁ i (lt_of_le_of_lt (le_max_left _ _) hi),
      hM₂ i (lt_of_le_of_lt (le_max_right _ _) hi), add_zero]; split_ifs <;> rfl
  have h2 : ∀ i, i ∉ Finset.range (M + 1) →
      (if inLargeFamilyRange lam1 t x₁ x₂ i then popSFSResistant ωs i t else 0) = 0 :=
    fun i hi ↦ by
    simp only [Finset.mem_range, not_lt] at hi
    rw [hM₁ i (lt_of_le_of_lt (le_max_left _ _) hi)]; split_ifs <;> rfl
  have h3 : ∀ i, i ∉ Finset.range (M + 1) →
      (if inLargeFamilyRange lam1 t x₁ x₂ i then popSFSSensitive ωs i t else 0) = 0 :=
    fun i hi ↦ by
    simp only [Finset.mem_range, not_lt] at hi
    rw [hM₂ i (lt_of_le_of_lt (le_max_right _ _) hi)]; split_ifs <;> rfl
  rw [popSFSInterval_apply, popSFSResistantInterval_apply, popSFSSensitiveInterval_apply,
    tsum_eq_sum h1, tsum_eq_sum h2, tsum_eq_sum h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp [popSFS_apply]

/-- Integrability of `popSFSInterval` under `rescuePopMeasure`. -/
theorem integrable_popSFSInterval {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hγN : gammaSeq γ α N ∈ Set.Ico (0 : ℝ) 1) (x₁ x₂ : ℝ≥0∞) :
    Integrable (fun ωs : Fin N → RescueConfig ↦
        (popSFSInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ))
      (rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) := by
  have hsum := (integrable_popSFSResistantInterval hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean ht hγN x₁
    x₂).add (integrable_popSFSSensitiveInterval hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean ht hγN x₁ x₂)
  refine hsum.congr ((ae_popSFSInterval_eq_add hb₀ hd₀ hd₁ hb₁ hγN ν N (lambda1 b₁ d₁)
    (timeScale t N) x₁ x₂).mono fun ωs h ↦ ?_)
  simp only [Pi.add_apply, h, Nat.cast_add]

/-- Expectation split `𝔼[S_{x₁,x₂}^N(t_N)] = 𝔼[S̄_{x₁,x₂}^N(t_N)] + 𝔼[S̲_{x₁,x₂}^N(t_N)]`. -/
theorem integral_popSFSInterval_eq_add {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hγN : gammaSeq γ α N ∈ Set.Ico (0 : ℝ) 1) (x₁ x₂ : ℝ≥0∞) :
    ∫ ωs : Fin N → RescueConfig,
        (popSFSInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N =
      (∫ ωs : Fin N → RescueConfig,
          (popSFSResistantInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ)
          ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) +
        ∫ ωs : Fin N → RescueConfig,
          (popSFSSensitiveInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ)
          ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N := by
  have hae : (fun ωs : Fin N → RescueConfig ↦
      (popSFSInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ)) =ᵐ[
      rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N]
      fun ωs ↦ (popSFSResistantInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ) +
        (popSFSSensitiveInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ) :=
    (ae_popSFSInterval_eq_add hb₀ hd₀ hd₁ hb₁ hγN ν N (lambda1 b₁ d₁) (timeScale t N) x₁ x₂).mono
      fun _ h ↦ by dsimp only; rw [h, Nat.cast_add]
  rw [integral_congr_ae hae]
  exact integral_add
    (integrable_popSFSResistantInterval hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean ht hγN x₁ x₂)
    (integrable_popSFSSensitiveInterval hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean ht hγN x₁ x₂)

/-- Theorem 2.2 (`\label{mainth2}`, `main.tex:179-193`):
for `0 < t` and `0 < x₁ < x₂` in `(0, ∞]`,
`𝔼[S_{x₁, x₂}^N(t_N)] ~_{N → ∞} b₀ γ ω λ₁ (J(x₁) - J(x₂)) N^{1 - α}` where `J = K + L`. -/
theorem theorem_mainth2 {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 < ω) (hγ : 0 < γ) (hα : 0 < α)
    {t : ℝ} (ht : 0 < t) {x₁ x₂ : ℝ≥0∞} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) :
    (fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig,
        (popSFSInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
      fun N : ℕ ↦ b₀ * γ * ω * lambda1 b₁ d₁ *
        (totalLargeKernelENN b₀ d₀ b₁ d₁ x₁ - totalLargeKernelENN b₀ d₀ b₁ d₁ x₂) *
        (N : ℝ) ^ (1 - α) := by
  have hlam1 := lambda1_pos hb₁
  have hKdiff := resistantLargeKernelENN_sub_pos hd₀ hd₁ hb₁ hx₁ hx₁₂
  have hLdiff := sensitiveLargeKernelENN_sub_pos hb₀ hd₀ hd₁ hb₁ hx₁ hx₁₂
  have h1 := lemma_Sbxeq_interval hb₀ hd₀ hd₁ hb₁ hω hγ hα ht hx₁ hx₁₂ ν hν_int hν_mean
  have h2 := lemma_expSuiNapp hb₀ hd₀ hd₁ hb₁ hω hγ hα ht hx₁ hx₁₂ ν hν_int hν_mean
  have hadd := h1.add_add_of_nonneg (v := fun N : ℕ ↦ b₀ * γ * ω * lambda1 b₁ d₁ *
      (resistantLargeKernelENN b₀ d₀ b₁ d₁ x₁ - resistantLargeKernelENN b₀ d₀ b₁ d₁ x₂) *
      (N : ℝ) ^ (1 - α))
    (w := fun N : ℕ ↦ b₀ * γ * ω * lambda1 b₁ d₁ *
      (sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x₁ - sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x₂) *
      (N : ℝ) ^ (1 - α))
    (fun N ↦ mul_nonneg (mul_nonneg (by positivity) hKdiff.le)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    (fun N ↦ mul_nonneg (mul_nonneg (by positivity) hLdiff.le)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)) h2
  refine (hadd.congr_left ?_).congr_right (Eventually.of_forall fun N ↦ ?_)
  · filter_upwards [eventually_gammaSeq_mem_Ioo hα hγ] with N hγN
    exact (integral_popSFSInterval_eq_add hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean ht.le
      ⟨hγN.1.le, hγN.2⟩ x₁ x₂).symm
  · dsimp only [Pi.add_apply]
    rw [totalLargeKernelENN_eq_add, totalLargeKernelENN_eq_add]; ring

/-- Section 5 right-tail corollary for `S̄_x(t_N) := S̄_{x, +∞}(t_N)` (`main.tex:889, 912`). -/
theorem cor_Sbx {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 < ω) (hγ : 0 < γ) (hα : 0 < α)
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) :
    (fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig,
        (popSFSResistantInterval ωs (lambda1 b₁ d₁) (timeScale t N) (ENNReal.ofReal x) ⊤ : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
      fun N : ℕ ↦ b₀ * γ * ω * lambda1 b₁ d₁ * resistantLargeKernel b₀ d₀ b₁ d₁ x *
        (N : ℝ) ^ (1 - α) := by
  have hx0 : (0 : ℝ≥0∞) < ENNReal.ofReal x := ENNReal.ofReal_pos.mpr hx
  have h := lemma_Sbxeq_interval hb₀ hd₀ hd₁ hb₁ hω hγ hα ht hx0 ENNReal.coe_lt_top ν hν_int
    hν_mean
  rwa [resistantLargeKernelENN_ofReal b₀ d₀ b₁ d₁ hx.le, resistantLargeKernelENN_top, sub_zero] at h

/-- Section 5 right-tail corollary for `S̲_x(t_N) := S̲_{x, +∞}(t_N)` (`main.tex:889, 891`). -/
theorem cor_Sux {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 < ω) (hγ : 0 < γ) (hα : 0 < α)
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) :
    (fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig,
        (popSFSSensitiveInterval ωs (lambda1 b₁ d₁) (timeScale t N) (ENNReal.ofReal x) ⊤ : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
      fun N : ℕ ↦ b₀ * γ * ω * lambda1 b₁ d₁ * sensitiveLargeKernel b₀ d₀ b₁ d₁ x *
        (N : ℝ) ^ (1 - α) := by
  have hx0 : (0 : ℝ≥0∞) < ENNReal.ofReal x := ENNReal.ofReal_pos.mpr hx
  have h := lemma_expSuiNapp hb₀ hd₀ hd₁ hb₁ hω hγ hα ht hx0 ENNReal.coe_lt_top ν hν_int
    hν_mean
  rwa [sensitiveLargeKernelENN_ofReal b₀ d₀ b₁ d₁ hx.le, sensitiveLargeKernelENN_top, sub_zero] at h

/-- Section 5 right-tail corollary for `S_x(t_N) := S_{x, +∞}(t_N)` (`main.tex:889`). -/
theorem cor_Sx {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 < ω) (hγ : 0 < γ) (hα : 0 < α)
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) :
    (fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig,
        (popSFSInterval ωs (lambda1 b₁ d₁) (timeScale t N) (ENNReal.ofReal x) ⊤ : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
      fun N : ℕ ↦ b₀ * γ * ω * lambda1 b₁ d₁ * totalLargeKernel b₀ d₀ b₁ d₁ x *
        (N : ℝ) ^ (1 - α) := by
  have hx0 : (0 : ℝ≥0∞) < ENNReal.ofReal x := ENNReal.ofReal_pos.mpr hx
  have h := theorem_mainth2 hb₀ hd₀ hd₁ hb₁ hω hγ hα ht hx0 ENNReal.coe_lt_top ν hν_int hν_mean
  rwa [totalLargeKernelENN_ofReal b₀ d₀ b₁ d₁ hx.le, totalLargeKernelENN_top, sub_zero] at h

private lemma inner_ancestral_integral_eq {b₀ d₀ b₁ d₁ ω : ℝ} (hd₀ : b₀ < d₀)
    (hb₁ : d₁ < b₁) (u : ℝ) :
    ∫ s in (0 : ℝ)..u, ω * b₁ * Real.exp (lambda1 b₁ d₁ * (u - s)) *
        (lambda0 b₀ d₀ * Real.exp (-lambda0 b₀ d₀ * s)) =
      ω * b₁ * lambda0 b₀ d₀ / (lambda1 b₁ d₁ + lambda0 b₀ d₀) *
        Real.exp (lambda1 b₁ d₁ * u) *
        (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) := by
  have hlam0 := lambda0_pos hd₀; have hlam1 := lambda1_pos hb₁
  let c := lambda1 b₁ d₁ + lambda0 b₀ d₀; have hc : 0 < c := add_pos hlam1 hlam0
  have hint_eq : ∫ s in (0 : ℝ)..u, ω * b₁ * Real.exp (lambda1 b₁ d₁ * (u - s)) *
      (lambda0 b₀ d₀ * Real.exp (-lambda0 b₀ d₀ * s)) =
      (ω * b₁ * lambda0 b₀ d₀ * Real.exp (lambda1 b₁ d₁ * u)) *
        ∫ s in (0 : ℝ)..u, Real.exp (-c * s) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show lambda1 b₁ d₁ * (u - s) = lambda1 b₁ d₁ * u + -(lambda1 b₁ d₁ * s) by ring,
      Real.exp_add, show -c * s = -(lambda1 b₁ d₁ * s) + -(lambda0 b₀ d₀ * s) by
        dsimp [c]; ring,
      Real.exp_add]; ring
  have hexp_int : ∫ s in (0 : ℝ)..u, Real.exp (-c * s) = (1 - Real.exp (-c * u)) / c := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ -Real.exp (-c * s) / c)
      (f' := fun s : ℝ ↦ Real.exp (-c * s)) (fun s _ ↦ by
        simpa [mul_comm, hc.ne'] using (((hasDerivAt_id s).const_mul (-c)).exp.neg.div_const c))
      (Continuous.intervalIntegrable (by fun_prop) 0 u)]
    simp; ring
  rw [hint_eq, hexp_int]; dsimp [c]; ring

/-- Section 5 integral interpretation `\label{eq:interSb}` (`main.tex:871`). -/
theorem eq_interSb {b₀ d₀ b₁ d₁ ω γ α t x : ℝ} (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁)
    (hb₁ : d₁ < b₁) (hx : 0 < x) {N : ℕ} (hN : 1 ≤ N) :
    b₀ * γ * ω * lambda1 b₁ d₁ * resistantLargeKernelDeriv b₀ d₀ b₁ d₁ x *
        (N : ℝ) ^ (1 - lambda1 b₁ d₁ * t - α) =
      (2 * b₀ * γ / lambda0 b₀ d₀ * (N : ℝ) ^ (1 - α)) *
        ∫ u in Set.Ioi (0 : ℝ),
          (∫ s in (0 : ℝ)..u, ω * b₁ * Real.exp (lambda1 b₁ d₁ * (u - s)) *
            (lambda0 b₀ d₀ * Real.exp (-lambda0 b₀ d₀ * s))) *
          ((lambda1 b₁ d₁ / b₁) ^ 2 * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u)) *
            Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁
  have hlam0 := lambda0_pos hd₀; have hlam1 := lambda1_pos hb₁
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let I : ℝ := ∫ u in Set.Ioi (0 : ℝ),
    (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
      Real.exp (2 * lambda1 b₁ d₁ * u) *
      Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))
  have h_in : ∀ u : ℝ,
      (∫ s in (0 : ℝ)..u, ω * b₁ * Real.exp (lambda1 b₁ d₁ * (u - s)) *
          (lambda0 b₀ d₀ * Real.exp (-lambda0 b₀ d₀ * s))) *
        ((lambda1 b₁ d₁ / b₁) ^ 2 * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u)) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))) =
      (ω * lambda0 b₀ d₀ * lambda1 b₁ d₁ ^ 2 /
          (b₁ * (lambda1 b₁ d₁ + lambda0 b₀ d₀) * (N : ℝ) ^ (lambda1 b₁ d₁ * t))) *
        ((1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
          Real.exp (2 * lambda1 b₁ d₁ * u) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))) := fun u ↦ by
    rw [inner_ancestral_integral_eq hd₀ hb₁ u,
      show -lambda1 b₁ d₁ * (timeScale t N - u) =
        -(lambda1 b₁ d₁ * timeScale t N) + lambda1 b₁ d₁ * u by ring,
      Real.exp_add, Real.exp_neg, exp_mul_timeScale (lambda1 b₁ d₁) t hN,
      show Real.exp (2 * lambda1 b₁ d₁ * u) =
        Real.exp (lambda1 b₁ d₁ * u) * Real.exp (lambda1 b₁ d₁ * u) by
        rw [← Real.exp_add]; congr 1; ring]
    field_simp [hb₁pos.ne', (add_pos hlam1 hlam0).ne', (Real.rpow_pos_of_pos hNpos _).ne']
  have hint : Integrable (fun u : ℝ ↦
      (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
        Real.exp (2 * lambda1 b₁ d₁ * u) *
        Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (integrableOn_resistantLargeDerivIntegrand hd₀ hd₁ hb₁ hx).integrable
  have h_eq : (fun u : ℝ ↦
      (∫ s in (0 : ℝ)..u, ω * b₁ * Real.exp (lambda1 b₁ d₁ * (u - s)) *
          (lambda0 b₀ d₀ * Real.exp (-lambda0 b₀ d₀ * s))) *
        ((lambda1 b₁ d₁ / b₁) ^ 2 * Real.exp (-lambda1 b₁ d₁ * (timeScale t N - u)) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)))) =
      fun u ↦ (ω * lambda0 b₀ d₀ * lambda1 b₁ d₁ ^ 2 /
          (b₁ * (lambda1 b₁ d₁ + lambda0 b₀ d₀) * (N : ℝ) ^ (lambda1 b₁ d₁ * t))) •
        ((1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
          Real.exp (2 * lambda1 b₁ d₁ * u) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))) :=
    funext fun u ↦ by simpa only [smul_eq_mul] using h_in u
  rw [h_eq, hint.integral_smul, smul_eq_mul]
  change _ = (2 * b₀ * γ / lambda0 b₀ d₀ * (N : ℝ) ^ (1 - α)) *
    ((ω * lambda0 b₀ d₀ * lambda1 b₁ d₁ ^ 2 /
      (b₁ * (lambda1 b₁ d₁ + lambda0 b₀ d₀) * (N : ℝ) ^ (lambda1 b₁ d₁ * t))) * I)
  rw [resistantLargeKernelDeriv_apply]
  change (b₀ * γ * ω * lambda1 b₁ d₁) *
      (2 * lambda1 b₁ d₁ / (b₁ * (lambda0 b₀ d₀ + lambda1 b₁ d₁)) * I) *
      (N : ℝ) ^ (1 - lambda1 b₁ d₁ * t - α) = _
  rw [show (1 - lambda1 b₁ d₁ * t - α) = (1 - α) - lambda1 b₁ d₁ * t by ring, Real.rpow_sub hNpos]
  have h_alg : (b₀ * γ * ω * lambda1 b₁ d₁) *
      (2 * lambda1 b₁ d₁ / (b₁ * (lambda0 b₀ d₀ + lambda1 b₁ d₁))) *
      ((N : ℝ) ^ (1 - α) / (N : ℝ) ^ (lambda1 b₁ d₁ * t)) =
      (2 * b₀ * γ / lambda0 b₀ d₀ * (N : ℝ) ^ (1 - α)) *
        (ω * lambda0 b₀ d₀ * lambda1 b₁ d₁ ^ 2 /
          (b₁ * (lambda1 b₁ d₁ + lambda0 b₀ d₀) * (N : ℝ) ^ (lambda1 b₁ d₁ * t))) := by
    field_simp [hb₁pos.ne', hlam0.ne', (add_pos hlam0 hlam1).ne',
      (Real.rpow_pos_of_pos hNpos _).ne']; ring
  calc (b₀ * γ * ω * lambda1 b₁ d₁) *
          (2 * lambda1 b₁ d₁ / (b₁ * (lambda0 b₀ d₀ + lambda1 b₁ d₁)) * I) *
          ((N : ℝ) ^ (1 - α) / (N : ℝ) ^ (lambda1 b₁ d₁ * t))
      = ((b₀ * γ * ω * lambda1 b₁ d₁) *
          (2 * lambda1 b₁ d₁ / (b₁ * (lambda0 b₀ d₀ + lambda1 b₁ d₁))) *
          ((N : ℝ) ^ (1 - α) / (N : ℝ) ^ (lambda1 b₁ d₁ * t))) * I := by ring
    _ = _ := by rw [h_alg]; ring

private lemma integrableOn_sensitiveLargeIntegrand_of_lt {b₀ d₀ b₁ d₁ x : ℝ}
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hx : 0 < x) :
    IntegrableOn
      (fun s : ℝ ↦
        (1 + 2 * b₀ * s) *
          Real.exp (-lambda0 b₀ d₀ * s) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)))
      (Set.Ioi 0) := by
  have hlam0 : 0 < lambda0 b₀ d₀ := lambda0_pos hd₀
  have hlam1 : 0 < lambda1 b₁ d₁ := lambda1_pos hb₁
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  let c : ℝ := x * (lambda1 b₁ d₁ / b₁)
  have hc : 0 < c := mul_pos hx (div_pos hlam1 hb₁pos)
  let C : ℝ := 1 + 4 * |b₀| / lambda0 b₀ d₀
  have hC : 0 < C := by positivity
  have hdom : IntegrableOn (fun s : ℝ ↦ C * Real.exp (-(lambda0 b₀ d₀ / 2) * s)) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (half_pos hlam0)).const_mul C
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 ≤ s := hs.le
  have hexp_le1 : Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have harg : 0 ≤ c * Real.exp (lambda1 b₁ d₁ * s) := mul_nonneg hc.le (Real.exp_pos _).le
    have : -x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s) =
        -(c * Real.exp (lambda1 b₁ d₁ * s)) := by dsimp [c]; ring
    linarith
  have hlin : |1 + 2 * b₀ * s| ≤ C * (1 + (lambda0 b₀ d₀ / 2) * s) := by
    have hcalc : C * (1 + (lambda0 b₀ d₀ / 2) * s) - (1 + 2 * |b₀| * s) =
        4 * |b₀| / lambda0 b₀ d₀ + (lambda0 b₀ d₀ / 2) * s := by
      simp only [C]; field_simp [hlam0.ne']; ring
    have hdiff : 0 ≤ 4 * |b₀| / lambda0 b₀ d₀ + (lambda0 b₀ d₀ / 2) * s := by positivity
    calc |1 + 2 * b₀ * s| ≤ |1| + |2 * b₀ * s| := abs_add_le _ _
      _ = 1 + 2 * |b₀| * s := by
        rw [abs_one, abs_mul, abs_mul, abs_two, abs_of_nonneg hs0]
      _ ≤ C * (1 + (lambda0 b₀ d₀ / 2) * s) := by linarith
  have hexp_half : 1 + (lambda0 b₀ d₀ / 2) * s ≤ Real.exp ((lambda0 b₀ d₀ / 2) * s) := by
    linarith [Real.add_one_le_exp ((lambda0 b₀ d₀ / 2) * s)]
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos (-lambda0 b₀ d₀ * s)),
    abs_of_pos (Real.exp_pos (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)))]
  calc |1 + 2 * b₀ * s| * Real.exp (-lambda0 b₀ d₀ * s) *
        Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))
      ≤ |1 + 2 * b₀ * s| * Real.exp (-lambda0 b₀ d₀ * s) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le1 (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    _ = |1 + 2 * b₀ * s| * Real.exp (-lambda0 b₀ d₀ * s) := mul_one _
    _ ≤ (C * Real.exp ((lambda0 b₀ d₀ / 2) * s)) * Real.exp (-lambda0 b₀ d₀ * s) :=
        mul_le_mul_of_nonneg_right (hlin.trans (mul_le_mul_of_nonneg_left hexp_half hC.le))
          (Real.exp_pos _).le
    _ = C * Real.exp (-(lambda0 b₀ d₀ / 2) * s) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Section 5 integral interpretation `\label{eq:interSu}` (`main.tex:899`). -/
theorem eq_interSu {b₀ d₀ b₁ d₁ ω γ α x : ℝ} (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁)
    (hb₁ : d₁ < b₁) (hx : 0 < x) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (1 - α) * b₀ * γ * ω * lambda1 b₁ d₁ * sensitiveLargeKernel b₀ d₀ b₁ d₁ x =
      (2 * b₀ * γ / lambda0 b₀ d₀ * (N : ℝ) ^ (1 - α)) *
        ∫ s in Set.Ioi (0 : ℝ),
          (ω / 2 * (1 + 2 * b₀ * s)) *
          ((lambda1 b₁ d₁ / b₁) * Real.exp (-x * (lambda1 b₁ d₁ / b₁) *
            Real.exp (lambda1 b₁ d₁ * s))) *
          (lambda0 b₀ d₀ * Real.exp (-lambda0 b₀ d₀ * s)) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam0 := lambda0_pos hd₀
  let I : ℝ := ∫ s in Set.Ioi (0 : ℝ),
    (1 + 2 * b₀ * s) * Real.exp (-lambda0 b₀ d₀ * s) *
      Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))
  have h_in : ∀ s : ℝ,
      (ω / 2 * (1 + 2 * b₀ * s)) *
        ((lambda1 b₁ d₁ / b₁) * Real.exp (-x * (lambda1 b₁ d₁ / b₁) *
          Real.exp (lambda1 b₁ d₁ * s))) *
        (lambda0 b₀ d₀ * Real.exp (-lambda0 b₀ d₀ * s)) =
      (ω * lambda1 b₁ d₁ * lambda0 b₀ d₀ / (2 * b₁)) *
        ((1 + 2 * b₀ * s) * Real.exp (-lambda0 b₀ d₀ * s) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))) := fun s ↦ by
    ring
  have hint : Integrable (fun s : ℝ ↦
      (1 + 2 * b₀ * s) * Real.exp (-lambda0 b₀ d₀ * s) *
        Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (integrableOn_sensitiveLargeIntegrand_of_lt hd₀ hd₁ hb₁ hx).integrable
  have h_eq : (fun s : ℝ ↦
      (ω / 2 * (1 + 2 * b₀ * s)) *
        ((lambda1 b₁ d₁ / b₁) * Real.exp (-x * (lambda1 b₁ d₁ / b₁) *
          Real.exp (lambda1 b₁ d₁ * s))) *
        (lambda0 b₀ d₀ * Real.exp (-lambda0 b₀ d₀ * s))) =
      fun s ↦ (ω * lambda1 b₁ d₁ * lambda0 b₀ d₀ / (2 * b₁)) •
        ((1 + 2 * b₀ * s) * Real.exp (-lambda0 b₀ d₀ * s) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))) :=
    funext fun s ↦ by simpa only [smul_eq_mul] using h_in s
  rw [h_eq, hint.integral_smul, smul_eq_mul]
  change _ = (2 * b₀ * γ / lambda0 b₀ d₀ * (N : ℝ) ^ (1 - α)) *
    ((ω * lambda1 b₁ d₁ * lambda0 b₀ d₀ / (2 * b₁)) * I)
  rw [sensitiveLargeKernel_apply]
  change (N : ℝ) ^ (1 - α) * b₀ * γ * ω * lambda1 b₁ d₁ * ((1 / b₁) * I) = _
  have h_alg : (N : ℝ) ^ (1 - α) * b₀ * γ * ω * lambda1 b₁ d₁ * (1 / b₁) =
      (2 * b₀ * γ / lambda0 b₀ d₀ * (N : ℝ) ^ (1 - α)) *
        (ω * lambda1 b₁ d₁ * lambda0 b₀ d₀ / (2 * b₁)) := by
    field_simp [hb₁pos.ne', hlam0.ne']
  calc (N : ℝ) ^ (1 - α) * b₀ * γ * ω * lambda1 b₁ d₁ * ((1 / b₁) * I)
      = ((N : ℝ) ^ (1 - α) * b₀ * γ * ω * lambda1 b₁ d₁ * (1 / b₁)) * I := by ring
    _ = _ := by rw [h_alg]; ring

/-- Section 5 integral interpretation `\label{eq:interSux}` (`main.tex:921`). -/
theorem eq_interSux {b₀ d₀ b₁ d₁ ω γ α x : ℝ} (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁)
    (hb₁ : d₁ < b₁) (hx : 0 < x) {N : ℕ} (hN : 1 ≤ N) :
    b₀ * γ * ω * lambda1 b₁ d₁ * resistantLargeKernel b₀ d₀ b₁ d₁ x * (N : ℝ) ^ (1 - α) =
      (2 * b₀ * γ / lambda0 b₀ d₀ * (N : ℝ) ^ (1 - α)) *
        ∫ u in Set.Ioi (0 : ℝ),
          (∫ s in (0 : ℝ)..u, ω * b₁ * Real.exp (lambda1 b₁ d₁ * (u - s)) *
            (lambda0 b₀ d₀ * Real.exp (-lambda0 b₀ d₀ * s))) *
          ((lambda1 b₁ d₁ / b₁) *
            Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁
  have hlam0 := lambda0_pos hd₀; have hlam1 := lambda1_pos hb₁
  let I : ℝ := ∫ s in Set.Ioi (0 : ℝ),
    (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s)) *
      Real.exp (lambda1 b₁ d₁ * s) *
      Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))
  have h_in : ∀ u : ℝ,
      (∫ s in (0 : ℝ)..u, ω * b₁ * Real.exp (lambda1 b₁ d₁ * (u - s)) *
          (lambda0 b₀ d₀ * Real.exp (-lambda0 b₀ d₀ * s))) *
        ((lambda1 b₁ d₁ / b₁) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))) =
      (ω * lambda0 b₀ d₀ * lambda1 b₁ d₁ / (lambda1 b₁ d₁ + lambda0 b₀ d₀)) *
        ((1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
          Real.exp (lambda1 b₁ d₁ * u) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))) := fun u ↦ by
    rw [inner_ancestral_integral_eq hd₀ hb₁ u]
    field_simp [hb₁pos.ne', (add_pos hlam1 hlam0).ne']
  have hint : Integrable (fun s : ℝ ↦
      (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s)) *
        Real.exp (lambda1 b₁ d₁ * s) *
        Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (integrableOn_resistantLargeIntegrand hd₀ hd₁ hb₁ hx).integrable
  have h_eq : (fun u : ℝ ↦
      (∫ s in (0 : ℝ)..u, ω * b₁ * Real.exp (lambda1 b₁ d₁ * (u - s)) *
          (lambda0 b₀ d₀ * Real.exp (-lambda0 b₀ d₀ * s))) *
        ((lambda1 b₁ d₁ / b₁) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)))) =
      fun u ↦ (ω * lambda0 b₀ d₀ * lambda1 b₁ d₁ / (lambda1 b₁ d₁ + lambda0 b₀ d₀)) •
        ((1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
          Real.exp (lambda1 b₁ d₁ * u) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))) :=
    funext fun u ↦ by simpa only [smul_eq_mul] using h_in u
  rw [h_eq, hint.integral_smul, smul_eq_mul]
  change _ = (2 * b₀ * γ / lambda0 b₀ d₀ * (N : ℝ) ^ (1 - α)) *
    ((ω * lambda0 b₀ d₀ * lambda1 b₁ d₁ / (lambda1 b₁ d₁ + lambda0 b₀ d₀)) * I)
  rw [resistantLargeKernel_apply]
  change b₀ * γ * ω * lambda1 b₁ d₁ * ((2 / (lambda0 b₀ d₀ + lambda1 b₁ d₁)) * I) *
      (N : ℝ) ^ (1 - α) = _
  have h_alg : b₀ * γ * ω * lambda1 b₁ d₁ * (2 / (lambda0 b₀ d₀ + lambda1 b₁ d₁)) *
      (N : ℝ) ^ (1 - α) =
      (2 * b₀ * γ / lambda0 b₀ d₀ * (N : ℝ) ^ (1 - α)) *
        (ω * lambda0 b₀ d₀ * lambda1 b₁ d₁ / (lambda1 b₁ d₁ + lambda0 b₀ d₀)) := by
    field_simp [hlam0.ne', (add_pos hlam0 hlam1).ne']; ring
  calc b₀ * γ * ω * lambda1 b₁ d₁ * ((2 / (lambda0 b₀ d₀ + lambda1 b₁ d₁)) * I) *
          (N : ℝ) ^ (1 - α)
      = (b₀ * γ * ω * lambda1 b₁ d₁ * (2 / (lambda0 b₀ d₀ + lambda1 b₁ d₁)) *
          (N : ℝ) ^ (1 - α)) * I := by ring
    _ = _ := by rw [h_alg]; ring

/-! ### 3. Appendix Lemma A.3 (`lem:TN_annexe`): Bridge on `sensAncestralCellMeasure` -/

/-- Repaired Appendix Lemma A.3(i) (`\label{lem:TN_annexe}`, `main.tex:1027-1029`) directly on
`sensAncestralCellMeasure` conditioned on `{p | 1 ≤ ancestralResistantCount p.1}` for `g ≥ 1`. -/
theorem lemma_TN_annexe_gen_repaired {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Set.Ioo 0 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] {g : ℕ} (hg : 1 ≤ g) :
    ((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | 1 ≤ ancestralResistantCount p.1}]).real
        {p | ancestralGen p = g} =
      repairedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) g := by
  rw [sensTreeMeasure_real_ancestralEvent_one_le_gen hb₀ hd₀ hγ ν hg,
    repairedAtLeastOnePMF_apply]
  push_cast; rfl

/-- Process-level generation disproof for Appendix Lemma A.3(i): on `sensAncestralCellMeasure`,
conditioning on `1 ≤ ancestralResistantCount` disagrees with `unshiftedAtLeastOnePMF` at
`g = 1`. -/
theorem lemma_TN_annexe_gen_disproof {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Set.Ioo 0 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | 1 ≤ ancestralResistantCount p.1}]).real
        {p | ancestralGen p = 1} ≠
      unshiftedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) 1 := by
  rw [lemma_TN_annexe_gen_repaired hb₀ hd₀ hγ ν le_rfl]
  exact (lemma_TN_annexe_literal_ne_repaired_pmf hb₀ hd₀ hγ).2.symm

private def topToSens' (t : List ℕ → Bool × (ℕ → Bool) × ℕ) : SensTreeConfig := fun w ↦ (0, t w)

private lemma measurable_topToSens' : Measurable topToSens' :=
  measurable_pi_iff.mpr fun w ↦ measurable_const.prodMk (measurable_pi_apply w)

private lemma sensAlive_topToSens' (η : SensTreeConfig) (u : List ℕ) :
    sensAlive (topToSens' (fun w ↦ (η w).2)) u = sensAlive η u := by
  induction u generalizing η with
  | nil => simp
  | cons i w ih =>
    have hs : sensShift [i] (topToSens' fun w ↦ (η w).2) =
        topToSens' fun w ↦ ((sensShift [i] η) w).2 := by
      ext u <;> simp [topToSens', sensShift_apply]
    simp only [sensAlive_cons, topToSens', hs, ih]

private lemma ancestralResistant_topToSens' (η : SensTreeConfig) (u : List ℕ) :
    ancestralResistant (topToSens' (fun w ↦ (η w).2)) u = ancestralResistant η u := by
  cases u with
  | nil => simp
  | cons i w => rw [← List.dropLast_append_getLast (List.cons_ne_nil i w),
      ancestralResistant_append_singleton, ancestralResistant_append_singleton,
      sensAlive_topToSens']; rfl

private lemma lintegral_mul_of_indepFun' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ≥0∞} (hX : Measurable X) (hY : Measurable Y)
    (h : IndepFun X Y μ) : (∫⁻ ω, X ω * Y ω ∂μ) = (∫⁻ ω, X ω ∂μ) * ∫⁻ ω, Y ω ∂μ := by
  have h1 (x : ℝ≥0∞) : ∫⁻ y : ℝ≥0∞, x * y ∂(μ.map Y) = x * ∫⁻ y, y ∂(μ.map Y) :=
    lintegral_const_mul x measurable_id
  rw [show (∫⁻ ω, X ω * Y ω ∂μ) = ∫⁻ p : ℝ≥0∞ × ℝ≥0∞, p.1 * p.2 ∂(μ.map fun ω ↦ (X ω, Y ω))
      from (lintegral_map (measurable_fst.mul measurable_snd) (hX.prodMk hY)).symm,
    h.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    lintegral_prod (fun p : ℝ≥0∞ × ℝ≥0∞ ↦ p.1 * p.2)
      (measurable_fst.mul measurable_snd).aemeasurable]
  simp_rw [h1]
  rw [lintegral_mul_const _ (measurable_id' : Measurable fun x : ℝ≥0∞ ↦ x),
    ← lintegral_map (measurable_id' : Measurable fun x : ℝ≥0∞ ↦ x) hX,
    ← lintegral_map (measurable_id' : Measurable fun y : ℝ≥0∞ ↦ y) hY]

private lemma one_le_ancestralCount_ne_zero {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Set.Ioo 0 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    sensAncestralCellMeasure b₀ d₀ γ_N ν {p | 1 ≤ ancestralResistantCount p.1} ≠ 0 := by
  have hsub : {p : SensTreeConfig × List ℕ | p.1 ∈ ancestralEvent 1} ⊆
      {p | 1 ≤ ancestralResistantCount p.1} := fun _ h ↦ by
    rw [mem_ofPred_eq, mem_ancestralEvent_iff.mp h]
  have hpos : 0 < (sensTreeMeasure b₀ d₀ γ_N ν).real (ancestralEvent 1) := by
    have hx := genParam_bounds hb₀ hd₀ hγ
    rw [sensTreeMeasure_real_ancestralEvent_one hb₀ hd₀ ⟨hγ.1.le, hγ.2⟩ ν]
    exact mul_pos (div_pos (sub_pos.mpr hx.2) (mul_pos hx.1 (sub_pos.mpr hγ.2))) hγ.1
  have hne1 : sensAncestralCellMeasure b₀ d₀ γ_N ν {p | p.1 ∈ ancestralEvent 1} ≠ 0 := by
    intro h0
    rw [show {p : SensTreeConfig × List ℕ | p.1 ∈ ancestralEvent 1} = Prod.fst ⁻¹' ancestralEvent 1
        from rfl, ← Measure.map_apply measurable_fst (measurableSet_ancestralEvent 1),
      (measurePreserving_fst_sensAncestralCellMeasure b₀ d₀ γ_N ν).map_eq] at h0
    rw [Measure.real, h0, ENNReal.toReal_zero] at hpos; exact hpos.false
  exact fun h0 ↦ hne1 (measure_mono_null hsub h0)

/-- Joint generation-and-time disintegration on `{p | 1 ≤ ancestralResistantCount p.1}`
under `sensAncestralCellMeasure`. -/
theorem setLIntegral_one_le_gen_time {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Set.Ioo 0 1) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {F : ℕ → ℝ → ℝ≥0∞} (hF : ∀ g : ℕ, Measurable (F g)) :
    ∫⁻ p in {p | 1 ≤ ancestralResistantCount p.1}, F (ancestralGen p) (ancestralTime p)
        ∂sensAncestralCellMeasure b₀ d₀ γ_N ν =
      sensAncestralCellMeasure b₀ d₀ γ_N ν {p | 1 ≤ ancestralResistantCount p.1} *
        ∑' g : ℕ, if 1 ≤ g then
          ENNReal.ofReal (repairedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) g) *
            ∫⁻ s : ℝ, F g s ∂gammaMeasure (g : ℝ) (delta0 b₀ d₀) else 0 := by
  let S := sensTreeMeasure b₀ d₀ γ_N ν; let P := sensAncestralCellMeasure b₀ d₀ γ_N ν
  let δ := delta0 b₀ d₀; let E : Set SensTreeConfig := {η | 1 ≤ ancestralResistantCount η}
  have hE : MeasurableSet E := measurable_ancestralResistantCount measurableSet_Ici
  have hm_top : Measurable (fun η : SensTreeConfig ↦ fun w ↦ (η w).2) :=
    measurable_pi_iff.mpr fun w ↦ measurable_snd.comp (measurable_pi_apply w)
  let E₀ := {t | 1 ≤ ancestralResistantCount (topToSens' t)}
  have hE₀ : MeasurableSet E₀ :=
    (measurable_ancestralResistantCount.comp measurable_topToSens') measurableSet_Ici
  have har_top (η : SensTreeConfig) :
      ancestralResistantCount (topToSens' fun w ↦ (η w).2) = ancestralResistantCount η := by
    simp only [ancestralResistantCount_apply]; congr 1; ext u
    simp [mem_ancestralResistantSet_iff, ancestralResistant_topToSens']
  have hE_eq : (fun η : SensTreeConfig ↦ fun w ↦ (η w).2) ⁻¹' E₀ = E := by
    ext η; simp only [mem_preimage, mem_ofPred_eq, E, E₀, har_top]
  have hker_top (η : SensTreeConfig) :
      ancestralCellKernel (topToSens' fun w ↦ (η w).2) = ancestralCellKernel η := by
    have hb : sensBranchSet (topToSens' fun w ↦ (η w).2) = sensBranchSet η := by
      ext u; simp [mem_sensBranchSet_iff, sensOrAncAlive_iff, sensAlive_topToSens',
        ancestralResistant_topToSens']
    have ha : ancestralResistantSet (topToSens' fun w ↦ (η w).2) = ancestralResistantSet η := by
      ext u; simp [mem_ancestralResistantSet_iff, ancestralResistant_topToSens']
    rw [ancestralCellKernel_apply, ancestralCellKernel_apply]
    by_cases h : (sensBranchSet η).Finite ∧ (ancestralResistantSet η).Nonempty <;>
      simp [h, hb, ha]
  have hstep1 (η : SensTreeConfig) : (∫⁻ u : List ℕ, (E ×ˢ univ).indicator
      (fun p ↦ F (ancestralGen p) (ancestralTime p)) (η, u) ∂ancestralCellKernel η) =
      ∑' u : List ℕ, E.indicator (fun η' ↦ ancestralCellKernel η' {u}) η *
        F u.length (sensBirthTime η u) := by
    rw [lintegral_countable']; exact tsum_congr fun u ↦ by
      by_cases hη : η ∈ E <;> simp [hη, ancestralGen_apply, ancestralTime_apply, mul_comm]
  have hm_u (u : List ℕ) : Measurable fun η : SensTreeConfig ↦
      E.indicator (fun η' ↦ ancestralCellKernel η' {u}) η * F u.length (sensBirthTime η u) :=
    ((Kernel.measurable_coe ancestralCellKernel .of_discrete).indicator hE).mul
      ((hF u.length).comp (measurable_sensBirthTime u))
  have hterm (u : List ℕ) : (∫⁻ η : SensTreeConfig, E.indicator
      (fun η' ↦ ancestralCellKernel η' {u}) η * F u.length (sensBirthTime η u) ∂S) =
      if 1 ≤ u.length then P {p | p.1 ∈ E ∧ p.2 = u} *
        ∫⁻ s : ℝ, F u.length s ∂gammaMeasure (u.length : ℝ) δ else 0 := by
    cases u with
    | nil =>
      simp only [List.length_nil]; refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_finite_sensBranchSet hb₀ hd₀ ⟨hγ.1.le, hγ.2⟩ ν] with η hfin
      by_cases hη : η ∈ E
      · have hne : (ancestralResistantSet η).Nonempty := by
          rw [← Set.ncard_pos (hfin.subset (ancestralResistantSet_subset_sensBranchSet η)),
            ← ancestralResistantCount_apply]; exact hη
        have hm : η ∈ {η' | (sensBranchSet η').Finite ∧ (ancestralResistantSet η').Nonempty} :=
          ⟨hfin, hne⟩
        have hnil : ancestralCellKernel η {[]} = 0 := by
          rw [ancestralCellKernel_apply, add_apply, Set.indicator_of_mem hm,
            Set.indicator_of_notMem (notMem_compl_iff.mpr hm), zero_apply, add_zero, uniformOn,
            ProbabilityTheory.cond_apply .of_discrete,
            Set.inter_singleton_eq_empty.mpr (by simp [mem_ancestralResistantSet_iff]),
            measure_empty, mul_zero]
        change E.indicator (fun η' ↦ ancestralCellKernel η' {[]}) η *
          F ([] : List ℕ).length (sensBirthTime η []) = 0
        rw [Set.indicator_of_mem hη, hnil, zero_mul]
      · simp [hη]
    | cons i w =>
      have hu : 1 ≤ (i :: w).length := by simp
      let gT : (List ℕ → Bool × (ℕ → Bool) × ℕ) → ℝ≥0∞ :=
        E₀.indicator fun t ↦ ancestralCellKernel (topToSens' t) {i :: w}
      have hgT : Measurable gT := ((Kernel.measurable_coe ancestralCellKernel .of_discrete).comp
        measurable_topToSens').indicator hE₀
      have htop (η : SensTreeConfig) :
          E.indicator (fun η' ↦ ancestralCellKernel η' {i :: w}) η = gT fun w ↦ (η w).2 := by
        rw [← hE_eq]; by_cases hη : (fun w ↦ (η w).2) ∈ E₀ <;> simp [gT, hη, hker_top]
      have hm1 : Measurable fun η : SensTreeConfig ↦ gT fun w ↦ (η w).2 := hgT.comp hm_top
      have hm2 : Measurable fun η : SensTreeConfig ↦
          F (i :: w).length (sensBirthTime η (i :: w)) := (hF _).comp (measurable_sensBirthTime _)
      simp only [hu, ↓reduceIte]; simp_rw [htop]
      rw [lintegral_mul_of_indepFun' hm1 hm2
        ((indepFun_sensBirthTime_topProj b₀ d₀ γ_N ν (i :: w)).symm.comp hgT (hF _))]
      simp_rw [← htop]; dsimp only [S, P, δ]
      rw [← lintegral_map (hF _) (measurable_sensBirthTime _),
        sensTreeMeasure_map_sensBirthTime hb₀ hd₀ γ_N ν hu]
      congr 1; rw [show {p : SensTreeConfig × List ℕ | p.1 ∈ E ∧ p.2 = i :: w} =
          E ×ˢ ({i :: w} : Set (List ℕ)) by ext ⟨_, _⟩; simp, sensAncestralCellMeasure_def,
        Measure.compProd_apply_prod hE .of_discrete, lintegral_indicator hE]
  rw [show {p : SensTreeConfig × List ℕ | 1 ≤ ancestralResistantCount p.1} = E ×ˢ univ by
      ext ⟨_, _⟩; simp [E],
    ← lintegral_indicator (hE.prod .univ)]
  conv_lhs => rw [sensAncestralCellMeasure_def, Measure.lintegral_compProd
    ((measurable_countable_comp measurable_ancestralGen measurable_ancestralTime hF).indicator
      (hE.prod .univ))]
  simp_rw [hstep1]; rw [lintegral_tsum fun u ↦ (hm_u u).aemeasurable, tsum_congr hterm,
    ← tsum_fiberwise (fun u : List ℕ ↦ if 1 ≤ u.length then
      P {p | p.1 ∈ E ∧ p.2 = u} * ∫⁻ s, F u.length s ∂gammaMeasure (u.length : ℝ) δ else 0)
      List.length, tsum_congr fun g ↦ ?_, ENNReal.tsum_mul_left]
  by_cases hg : 1 ≤ g
  · simp only [hg, ↓reduceIte]
    let seg (u : ↑(List.length ⁻¹' {g})) := {p : SensTreeConfig × List ℕ | p.1 ∈ E ∧ p.2 = u.1}
    have hP_g : P {p | p.1 ∈ E ∧ ancestralGen p = g} = ∑' u, P (seg u) := by
      rw [show {p : SensTreeConfig × List ℕ | p.1 ∈ E ∧ ancestralGen p = g} = ⋃ u, seg u by
          ext ⟨_, u⟩; simp [seg, ancestralGen_apply],
        measure_iUnion (f := seg) (fun _ _ h ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
          h (Subtype.ext (h1.2.symm.trans h2.2)))
          fun (u : ↑(List.length ⁻¹' {g})) ↦
            (hE.preimage measurable_fst).inter (measurable_snd (.singleton u.1))]
    have hE1_ne : P {p | p.1 ∈ E} ≠ 0 := by
      simpa [P, E] using one_le_ancestralCount_ne_zero hb₀ hd₀ hγ ν
    have hcond : P {p | p.1 ∈ E ∧ ancestralGen p = g} =
        P {p | p.1 ∈ E} * (P[|{p | p.1 ∈ E}]) {p | ancestralGen p = g} := by
      have hint_set : ({p : SensTreeConfig × List ℕ | p.1 ∈ E ∧ ancestralGen p = g}) =
          {p | p.1 ∈ E} ∩ {p | ancestralGen p = g} := rfl
      rw [hint_set, ProbabilityTheory.cond_apply (s := {p : SensTreeConfig × List ℕ | p.1 ∈ E})
        (hE.preimage measurable_fst) (μ := P) {p | ancestralGen p = g}, ← mul_assoc,
        ENNReal.mul_inv_cancel hE1_ne (measure_ne_top _ _), one_mul]
    have hgen : (P[|{p | p.1 ∈ E}]) {p | ancestralGen p = g} =
        ENNReal.ofReal (repairedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) g) := by
      dsimp only [P, E]
      change ((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | 1 ≤ ancestralResistantCount p.1}])
          {p | ancestralGen p = g} = _
      rw [← lemma_TN_annexe_gen_repaired hb₀ hd₀ hγ ν hg, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hE_prod : {p : SensTreeConfig × List ℕ | p.1 ∈ E} = E ×ˢ univ := by
      ext ⟨_, _⟩; simp
    rw [tsum_congr fun u ↦ show (if 1 ≤ u.1.length then P {p | p.1 ∈ E ∧ p.2 = u.1} *
        ∫⁻ s, F u.1.length s ∂gammaMeasure (u.1.length : ℝ) δ else 0) =
        P (seg u) * ∫⁻ s, F g s ∂gammaMeasure (g : ℝ) δ by
        have hu : u.1.length = g := u.2; simp [seg, hu, hg],
      ENNReal.tsum_mul_right, ← hP_g, hcond, hgen, hE_prod, ← mul_assoc]
  · simp only [hg, ↓reduceIte, mul_zero]; exact tsum_eq_zero_iff.mpr fun u ↦ by
      have hu : u.1.length = g := u.2; simp [hu, hg]

/-- Repaired Appendix Lemma A.3(ii) (`\label{lem:TN_annexe}`, `main.tex:1031-1035`) on
`sensAncestralCellMeasure` conditioned on `{p | 1 ≤ ancestralResistantCount p.1}`: the pushforward
law of `ancestralTime` has Lebesgue density `repairedAtLeastOneDensity b₀ d₀ γ_N` on `(0, ∞)`. -/
theorem lemma_TN_annexe_time_repaired {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Set.Ioo 0 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | 1 ≤ ancestralResistantCount p.1}]).map
        ancestralTime =
      volume.withDensity fun t : ℝ ↦
        ENNReal.ofReal (if 0 < t then repairedAtLeastOneDensity b₀ d₀ γ_N t else 0) := by
  let P := sensAncestralCellMeasure b₀ d₀ γ_N ν
  let E : Set (SensTreeConfig × List ℕ) := {p | 1 ≤ ancestralResistantCount p.1}
  have hE : MeasurableSet E := (measurable_ancestralResistantCount.comp measurable_fst)
    measurableSet_Ici
  have hE_ne : P E ≠ 0 := one_le_ancestralCount_ne_zero hb₀ hd₀ hγ ν
  let w (g : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal (repairedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) g)
  let δ := delta0 b₀ d₀
  ext T hT
  have hinter : P (E ∩ ancestralTime ⁻¹' T) =
      ∫⁻ p in E, T.indicator (fun _ ↦ 1) (ancestralTime p) ∂P := by
    rw [Set.inter_comm, ← Measure.restrict_apply (measurable_ancestralTime hT),
      ← lintegral_indicator_one (measurable_ancestralTime hT)]; rfl
  rw [Measure.map_apply measurable_ancestralTime hT, ProbabilityTheory.cond_apply hE, hinter,
    setLIntegral_one_le_gen_time (F := fun _ s ↦ T.indicator (fun _ ↦ 1) s) hb₀ hd₀ hγ ν
      fun _ ↦ measurable_const.indicator hT,
    ← mul_assoc, ENNReal.inv_mul_cancel hE_ne (measure_ne_top _ _), one_mul]
  have hterm (g : ℕ) : (if 1 ≤ g then w g *
      ∫⁻ s : ℝ, T.indicator (fun _ ↦ 1) s ∂gammaMeasure (g : ℝ) δ else 0) =
      ∫⁻ s : ℝ, T.indicator (fun s' ↦ if 1 ≤ g then w g * gammaPDF (g : ℝ) δ s' else 0) s
        ∂volume := by
    split_ifs with hg
    · rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul volume
        (TauCeti.Probability.measurable_gammaPDF _ _) (measurable_const.indicator hT),
        ← lintegral_const_mul _ ((TauCeti.Probability.measurable_gammaPDF _ _).mul
          (measurable_const.indicator hT))]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ T <;> simp [hs]
    · simp
  have hm_g (g : ℕ) : Measurable fun s : ℝ ↦
      T.indicator (fun s' ↦ if 1 ≤ g then w g * gammaPDF (g : ℝ) δ s' else 0) s := by
    by_cases hg : 1 ≤ g
    · simp only [hg, ↓reduceIte]
      exact (measurable_const.mul (TauCeti.Probability.measurable_gammaPDF _ _)).indicator hT
    · simp [hg]
  rw [tsum_congr hterm, ← lintegral_tsum fun g ↦ (hm_g g).aemeasurable]
  have hae : (fun s : ℝ ↦ ∑' g : ℕ,
        T.indicator (fun s' ↦ if 1 ≤ g then w g * gammaPDF (g : ℝ) δ s' else 0) s) =ᵐ[volume]
      T.indicator fun t : ℝ ↦
        ENNReal.ofReal (if 0 < t then repairedAtLeastOneDensity b₀ d₀ γ_N t else 0) := by
    have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h0] with t ht0
    by_cases ht_mem : t ∈ T
    · rw [Set.indicator_of_mem ht_mem]
      simp_rw [Set.indicator_of_mem ht_mem]
      rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_neg.not_gt, ENNReal.ofReal_zero]
        exact tsum_eq_zero_iff.mpr fun g ↦ by
          split_ifs <;> [rw [gammaPDF_of_neg ht_neg, mul_zero]; rfl]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_pos h]
        have hsum := hasSum_repairedAtLeastOneDensity hb₀ hd₀ hγ ht_pos
        have hnn (g : ℕ) : 0 ≤ if 1 ≤ g then
            repairedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) g *
              gammaPDFReal (g : ℝ) δ t else 0 := by
          split_ifs with hg
          · exact mul_nonneg (repairedAtLeastOnePMF_nonneg hb₀ hd₀ hγ hg)
              (gammaPDFReal_nonneg (Nat.cast_pos.mpr hg) (delta0_pos hb₀ hd₀) t)
          · exact le_rfl
        rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable]
        refine tsum_congr fun g ↦ ?_; split_ifs with hg
        · rw [ENNReal.ofReal_mul (repairedAtLeastOnePMF_nonneg hb₀ hd₀ hγ hg), gammaPDF]
        · simp
    · simp [ht_mem]
  rw [lintegral_congr_ae hae, lintegral_indicator hT, withDensity_apply _ hT]

/-- Existence of a Lebesgue PDF for `ancestralTime` given `1 ≤ ancestralResistantCount`. -/
theorem lemma_TN_annexe_time_hasPDF {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Set.Ioo 0 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    HasPDF ancestralTime
      ((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | 1 ≤ ancestralResistantCount p.1}])
      volume := by
  have hmeas : Measurable fun t : ℝ ↦
      ENNReal.ofReal (if 0 < t then repairedAtLeastOneDensity b₀ d₀ γ_N t else 0) :=
    ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Ioi
      (by rw [repairedAtLeastOneDensity_def]; fun_prop) measurable_const)
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity hmeas.aemeasurable
    ⟨measurable_ancestralTime.aemeasurable, lemma_TN_annexe_time_repaired hb₀ hd₀ hγ ν⟩

/-- Almost-everywhere equality of the conditional Lebesgue PDF `pdf ancestralTime` with
`repairedAtLeastOneDensity b₀ d₀ γ_N` on `(0, ∞)`. -/
theorem lemma_TN_annexe_time_pdf {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Set.Ioo 0 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    pdf ancestralTime
        ((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | 1 ≤ ancestralResistantCount p.1}])
        volume =ᵐ[volume]
      fun t : ℝ ↦
        ENNReal.ofReal (if 0 < t then repairedAtLeastOneDensity b₀ d₀ γ_N t else 0) := by
  have hmeas : Measurable fun t : ℝ ↦
      ENNReal.ofReal (if 0 < t then repairedAtLeastOneDensity b₀ d₀ γ_N t else 0) :=
    ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Ioi
      (by rw [repairedAtLeastOneDensity_def]; fun_prop) measurable_const)
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity hmeas.aemeasurable
    ⟨measurable_ancestralTime.aemeasurable, lemma_TN_annexe_time_repaired hb₀ hd₀ hγ ν⟩

private lemma tendsto_Ioo_density_slope {δ : ℝ} (hδ : 0 < δ) {pmf : ℕ → ℝ} {dens : ℝ → ℝ}
    (hpmf_nn : ∀ g, 1 ≤ g → 0 ≤ pmf g) (hpmf_le : ∀ g, 1 ≤ g → pmf g ≤ 1)
    (hsum : ∀ t, 0 < t → HasSum (fun g : ℕ ↦
      if 1 ≤ g then pmf g * gammaPDFReal (g : ℝ) δ t else 0) (dens t)) :
    Tendsto (fun ε : ℝ ↦ (∫⁻ t in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (dens t)).toReal / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (pmf 1 * δ)) := by
  have hterm_tail : ∀ ε ∈ Set.Ioo (0 : ℝ) δ⁻¹, ∀ t ∈ Set.Ioo (0 : ℝ) ε,
      ∑' k : ℕ, pmf (k + 2) * gammaPDFReal ((k + 2 : ℕ) : ℝ) δ t ≤
        δ ^ 2 * ε * Real.exp (δ * ε) := fun ε hε t ht ↦ by
    have hεpos : 0 < ε := hε.1
    have htpos : 0 < t := ht.1
    have hbound (k : ℕ) : pmf (k + 2) * gammaPDFReal ((k + 2 : ℕ) : ℝ) δ t ≤
        δ ^ 2 * ε * ((δ * ε) ^ k / (k.factorial : ℝ)) := by
      have hgm : gammaPDFReal ((k + 2 : ℕ) : ℝ) δ t ≤
          δ ^ 2 * ε * ((δ * ε) ^ k / (k.factorial : ℝ)) := by
        rw [TauCeti.Probability.gammaPDFReal_nat_eq (by omega) ht.1.le,
          show k + 2 - 1 = k + 1 by omega]
        have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega)
        have hexp1 : Real.exp (-(δ * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
        have ht_pow : δ ^ (k + 2) * t ^ (k + 1) ≤ δ ^ 2 * ε * (δ * ε) ^ k := by
          have : t ^ (k + 1) ≤ ε ^ (k + 1) := pow_le_pow_left₀ ht.1.le ht.2.le _
          calc δ ^ (k + 2) * t ^ (k + 1) ≤ δ ^ (k + 2) * ε ^ (k + 1) :=
                mul_le_mul_of_nonneg_left this (pow_nonneg hδ.le _)
            _ = δ ^ 2 * ε * (δ * ε) ^ k := by rw [mul_pow]; ring
        calc δ ^ (k + 2) / ((k + 1).factorial : ℝ) * t ^ (k + 1) * Real.exp (-(δ * t))
            = (δ ^ (k + 2) * t ^ (k + 1)) * Real.exp (-(δ * t)) / ((k + 1).factorial : ℝ) := by
              ring
          _ ≤ (δ ^ 2 * ε * (δ * ε) ^ k) * 1 / (k.factorial : ℝ) :=
              div_le_div₀ (by positivity) (mul_le_mul ht_pow hexp1 (Real.exp_pos _).le
                (by positivity)) (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac
          _ = δ ^ 2 * ε * ((δ * ε) ^ k / (k.factorial : ℝ)) := by ring
      calc pmf (k + 2) * gammaPDFReal ((k + 2 : ℕ) : ℝ) δ t
          ≤ 1 * gammaPDFReal ((k + 2 : ℕ) : ℝ) δ t :=
            mul_le_mul_of_nonneg_right (hpmf_le _ (by omega))
              (gammaPDFReal_nonneg (by positivity) hδ t)
        _ = gammaPDFReal ((k + 2 : ℕ) : ℝ) δ t := one_mul _
        _ ≤ δ ^ 2 * ε * ((δ * ε) ^ k / (k.factorial : ℝ)) := hgm
    have hexp_s := ((Real.summable_pow_div_factorial (δ * ε)).hasSum.mul_left (δ ^ 2 * ε))
    rw [← congrFun NormedSpace.exp_eq_tsum_div (δ * ε), ← Real.exp_eq_exp_ℝ] at hexp_s
    refine (Summable.tsum_le_tsum hbound ?_ hexp_s.summable).trans_eq hexp_s.tsum_eq
    exact Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hpmf_nn _ (by omega))
      (gammaPDFReal_nonneg (by positivity) hδ t)) hbound hexp_s.summable
  have h1_int : ∀ {ε : ℝ}, 0 < ε →
      ∫⁻ t in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (pmf 1 * gammaPDFReal (1 : ℝ) δ t) =
        ENNReal.ofReal (pmf 1 * (1 - Real.exp (-(δ * ε)))) := fun {ε} hε ↦ by
    have h_eq : Set.EqOn (fun t : ℝ ↦ ENNReal.ofReal (pmf 1 * gammaPDFReal (1 : ℝ) δ t))
        (fun t ↦ ENNReal.ofReal (pmf 1 * (δ * Real.exp (-(δ * t))))) (Set.Ioc 0 ε) := by
      intro t ht
      have hg1 : gammaPDFReal (1 : ℝ) δ t = δ * Real.exp (-(δ * t)) := by
        rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) from Nat.cast_one.symm,
          TauCeti.Probability.gammaPDFReal_nat_eq le_rfl ht.1.le]
        simp
      dsimp only; rw [hg1]
    have hcont : Continuous fun t : ℝ ↦ pmf 1 * (δ * Real.exp (-(δ * t))) := by fun_prop
    have hnn : ∀ t : ℝ, 0 ≤ pmf 1 * (δ * Real.exp (-(δ * t))) := fun t ↦
      mul_nonneg (hpmf_nn 1 le_rfl) (mul_nonneg hδ.le (Real.exp_pos _).le)
    rw [setLIntegral_congr Ioo_ae_eq_Ioc, setLIntegral_congr_fun measurableSet_Ioc h_eq,
      ← ofReal_integral_eq_lintegral_ofReal (hcont.continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self) (Eventually.of_forall hnn),
      ← intervalIntegral.integral_of_le hε.le, intervalIntegral.integral_const_mul]
    congr 2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ -Real.exp (-(δ * t))) (f' := fun t : ℝ ↦ δ * Real.exp (-(δ * t)))
      (fun t _ ↦ (((hasDerivAt_id' t).const_mul (-δ)).exp.neg.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [Pi.neg_apply, neg_mul])).congr_deriv (by ring))
      ((by fun_prop : Continuous fun t : ℝ ↦ δ * Real.exp (-(δ * t))).intervalIntegrable 0 ε)
    rw [hftc]; simp; ring
  have h1_ratio : Tendsto (fun ε : ℝ ↦ pmf 1 * (1 - Real.exp (-(δ * ε))) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (pmf 1 * δ)) := by
    have hderiv : HasDerivAt (fun ε : ℝ ↦ 1 - Real.exp (-(δ * ε))) δ 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-δ)).exp.const_sub 1)
    have hslope : Tendsto (fun ε : ℝ ↦ (1 - Real.exp (-(δ * ε))) / ε) (𝓝[>] (0 : ℝ)) (𝓝 δ) := by
      have h := hderiv.tendsto_slope_zero_right
      simpa [smul_eq_mul, inv_mul_eq_div] using h
    exact (hslope.const_mul (pmf 1)).congr fun ε ↦ by ring
  have h_upper : Tendsto (fun ε : ℝ ↦ pmf 1 * (1 - Real.exp (-(δ * ε))) / ε +
      δ ^ 2 * ε * Real.exp (δ * ε)) (𝓝[>] (0 : ℝ)) (𝓝 (pmf 1 * δ)) := by
    have hc0 : ContinuousAt (fun ε : ℝ ↦ δ ^ 2 * ε * Real.exp (δ * ε)) 0 := by fun_prop
    have htail0 : Tendsto (fun ε : ℝ ↦ δ ^ 2 * ε * Real.exp (δ * ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc0.tendsto)
    simpa only [add_zero] using h1_ratio.add htail0
  have hbounds : ∀ ε ∈ Set.Ioo (0 : ℝ) δ⁻¹,
      pmf 1 * (1 - Real.exp (-(δ * ε))) / ε ≤
        (∫⁻ t in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (dens t)).toReal / ε ∧
      (∫⁻ t in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (dens t)).toReal / ε ≤
        pmf 1 * (1 - Real.exp (-(δ * ε))) / ε + δ ^ 2 * ε * Real.exp (δ * ε) := by
    intro ε hε
    have hεpos : 0 < ε := hε.1
    let C := δ ^ 2 * ε * Real.exp (δ * ε)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hI₁ : ∫⁻ t in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (pmf 1 * gammaPDFReal (1 : ℝ) δ t) =
        ENNReal.ofReal (pmf 1 * (1 - Real.exp (-(δ * ε)))) := h1_int hε.1
    have h_pt : ∀ t ∈ Set.Ioo (0 : ℝ) ε,
        pmf 1 * gammaPDFReal (1 : ℝ) δ t ≤ dens t ∧
          dens t ≤ pmf 1 * gammaPDFReal (1 : ℝ) δ t + C := fun t ht ↦ by
      have hf := hsum t ht.1
      have hnn_f (g : ℕ) : 0 ≤ if 1 ≤ g then pmf g * gammaPDFReal (g : ℝ) δ t else 0 := by
        split_ifs with hg
        · exact mul_nonneg (hpmf_nn g hg) (gammaPDFReal_nonneg (Nat.cast_pos.mpr hg) hδ t)
        · exact le_rfl
      have hlb : pmf 1 * gammaPDFReal (1 : ℝ) δ t ≤ dens t := by
        have h1 := le_hasSum hf 1 (fun g _ ↦ hnn_f g)
        simpa using h1
      have hshift := (hasSum_nat_add_iff' 2).mpr hf
      have hsub : ∑ g ∈ Finset.range 2, (if 1 ≤ g then pmf g * gammaPDFReal (g : ℝ) δ t else 0) =
          pmf 1 * gammaPDFReal (1 : ℝ) δ t := by
        simp [Finset.sum_range_succ]
      rw [hsub] at hshift
      have hub_tail : dens t - pmf 1 * gammaPDFReal (1 : ℝ) δ t ≤ C := by
        rw [← hshift.tsum_eq]
        simpa using hterm_tail ε hε t ht
      exact ⟨hlb, by linarith⟩
    have h_enn_lb : ENNReal.ofReal (pmf 1 * (1 - Real.exp (-(δ * ε)))) ≤
        ∫⁻ t in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (dens t) := by
      rw [← hI₁]
      exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        ENNReal.ofReal_le_ofReal (h_pt t ht).1)
    have h_enn_ub : (∫⁻ t in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (dens t)) ≤
        ENNReal.ofReal (pmf 1 * (1 - Real.exp (-(δ * ε))) + C * ε) := by
      have hle_sum : (∫⁻ t in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (dens t)) ≤
          ∫⁻ t in Set.Ioo (0 : ℝ) ε,
            (ENNReal.ofReal (pmf 1 * gammaPDFReal (1 : ℝ) δ t) + ENNReal.ofReal C) := by
        refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
        have h1nn : 0 ≤ pmf 1 * gammaPDFReal (1 : ℝ) δ t :=
          mul_nonneg (hpmf_nn 1 le_rfl) (gammaPDFReal_nonneg zero_lt_one hδ t)
        exact (ENNReal.ofReal_le_ofReal (h_pt t ht).2).trans_eq (ENNReal.ofReal_add h1nn hC)
      refine hle_sum.trans_eq ?_
      rw [lintegral_add_right _ measurable_const, hI₁, setLIntegral_const, Real.volume_Ioo,
        sub_zero, ← ENNReal.ofReal_mul hC, ENNReal.ofReal_add]
      · exact mul_nonneg (hpmf_nn 1 le_rfl)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hε.1])))
      · exact mul_nonneg hC hε.1.le
    have h_lb : pmf 1 * (1 - Real.exp (-(δ * ε))) ≤
        (∫⁻ t in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (dens t)).toReal := by
      have hnn_lhs : 0 ≤ pmf 1 * (1 - Real.exp (-(δ * ε))) :=
        mul_nonneg (hpmf_nn 1 le_rfl)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hε.1])))
      have hne_top : (∫⁻ t in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (dens t)) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_enn_ub
      simpa [ENNReal.toReal_ofReal hnn_lhs] using ENNReal.toReal_mono hne_top h_enn_lb
    have h_ub : (∫⁻ t in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (dens t)).toReal ≤
        pmf 1 * (1 - Real.exp (-(δ * ε))) + C * ε := by
      have hnn_rhs : 0 ≤ pmf 1 * (1 - Real.exp (-(δ * ε))) + C * ε := add_nonneg
        (mul_nonneg (hpmf_nn 1 le_rfl)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hε.1]))))
        (mul_nonneg hC hε.1.le)
      simpa [ENNReal.toReal_ofReal hnn_rhs] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn_ub
    refine ⟨div_le_div_of_nonneg_right h_lb hε.1.le, ?_⟩
    exact (div_le_div_of_nonneg_right h_ub hε.1.le).trans_eq (by
      rw [add_div, mul_div_cancel_right₀ _ hε.1.ne'])
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) δ⁻¹ :=
    Ioo_mem_nhdsGT (inv_pos.mpr hδ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1_ratio h_upper
    (hmem.mono fun ε hε ↦ (hbounds ε hε).1) (hmem.mono fun ε hε ↦ (hbounds ε hε).2)

/-- Process-level time-density disproof for Appendix Lemma A.3(ii): on `sensAncestralCellMeasure`,
the pushforward law of `ancestralTime` conditioned on `1 ≤ ancestralResistantCount` strictly
differs from the `withDensity` measure of `unshiftedAtLeastOneDensity`. -/
theorem lemma_TN_annexe_time_disproof {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Set.Ioo 0 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | 1 ≤ ancestralResistantCount p.1}]).map
        ancestralTime ≠
      volume.withDensity fun t : ℝ ↦
        ENNReal.ofReal (if 0 < t then unshiftedAtLeastOneDensity b₀ d₀ γ_N t else 0) := by
  intro heq
  rw [lemma_TN_annexe_time_repaired hb₀ hd₀ hγ ν] at heq
  have hδ := delta0_pos hb₀ hd₀
  have hrep_le : ∀ g, 1 ≤ g →
      repairedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) g ≤ 1 := by
    intro g hg
    have hs := hasSum_repairedAtLeastOnePMF_one hb₀ hd₀ hγ
    have hnn (k : ℕ) : 0 ≤ if 1 ≤ k then
        repairedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) k else 0 := by
      split_ifs with hk <;> [exact repairedAtLeastOnePMF_nonneg hb₀ hd₀ hγ hk; exact le_rfl]
    simpa [hg] using le_hasSum hs g fun k _ ↦ hnn k
  have hun_le : ∀ g, 1 ≤ g →
      unshiftedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) g ≤ 1 := by
    intro g hg
    have hs := hasSum_unshiftedAtLeastOnePMF_one hb₀ hd₀ hγ
    have hnn (k : ℕ) : 0 ≤ if 1 ≤ k then
        unshiftedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) k else 0 := by
      split_ifs with hk <;> [exact unshiftedAtLeastOnePMF_nonneg hb₀ hd₀ hγ hk; exact le_rfl]
    simpa [hg] using le_hasSum hs g fun k _ ↦ hnn k
  have hlim_rep := tendsto_Ioo_density_slope hδ
    (fun _ hg ↦ repairedAtLeastOnePMF_nonneg hb₀ hd₀ hγ hg) hrep_le
    fun _ ht ↦ hasSum_repairedAtLeastOneDensity hb₀ hd₀ hγ ht
  have hlim_un := tendsto_Ioo_density_slope hδ
    (fun _ hg ↦ unshiftedAtLeastOnePMF_nonneg hb₀ hd₀ hγ hg) hun_le
    fun _ ht ↦ hasSum_unshiftedAtLeastOneDensity hb₀ hd₀ hγ ht
  have hfn_eq : ∀ ε : ℝ,
      (∫⁻ t in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (repairedAtLeastOneDensity b₀ d₀ γ_N t)).toReal /
          ε =
        (∫⁻ t in Set.Ioo (0 : ℝ) ε,
            ENNReal.ofReal (unshiftedAtLeastOneDensity b₀ d₀ γ_N t)).toReal / ε := fun ε ↦ by
    have hmeas := congrArg (fun m : Measure ℝ ↦ m (Set.Ioo (0 : ℝ) ε)) heq
    rw [withDensity_apply _ measurableSet_Ioo, withDensity_apply _ measurableSet_Ioo] at hmeas
    have hL : (∫⁻ t in Set.Ioo (0 : ℝ) ε,
        ENNReal.ofReal (if 0 < t then repairedAtLeastOneDensity b₀ d₀ γ_N t else 0)) =
        ∫⁻ t in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (repairedAtLeastOneDensity b₀ d₀ γ_N t) :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by simp [ht.1]
    have hR : (∫⁻ t in Set.Ioo (0 : ℝ) ε,
        ENNReal.ofReal (if 0 < t then unshiftedAtLeastOneDensity b₀ d₀ γ_N t else 0)) =
        ∫⁻ t in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (unshiftedAtLeastOneDensity b₀ d₀ γ_N t) :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by simp [ht.1]
    rw [hL, hR] at hmeas
    rw [hmeas]
  have heq_lim := tendsto_nhds_unique hlim_rep (hlim_un.congr fun ε ↦ (hfn_eq ε).symm)
  have hpmf1 : repairedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) 1 =
      unshiftedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) 1 :=
    mul_right_cancel₀ hδ.ne' heq_lim
  exact (lemma_TN_annexe_literal_ne_repaired_pmf hb₀ hd₀ hγ).2 hpmf1.symm

end Papers.arxiv_2303_04069

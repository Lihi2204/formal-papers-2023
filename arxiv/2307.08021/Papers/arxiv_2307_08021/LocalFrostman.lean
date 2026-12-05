module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, "Local weighted topological
   pressure", arXiv:2307.08021, https://arxiv.org/abs/2307.08021, DOI:
   https://doi.org/10.1063/5.0195440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.CesaroEntropy
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.CoverFactorInvariance
public import Papers.arxiv_2307_08021.BasicProperties

import PaperLib.Dynamics.BirkhoffSum.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.UrysohnsLemma

/-!
# Open-Cover Entropy Preliminaries and Local Dynamical Frostman Lemma

Formalization of Section 4 preliminaries (Lemmas 4.1–4.7) and the Local Dynamical Frostman Lemma
(Lemma 4.8) via Hahn–Banach and Riesz–Markov–Kakutani under standard Lean axioms, following
Section 4 of Fangzhou Cai, *Local weighted topological pressure*, `arXiv:2307.08021`
(J. Math. Phys. 2024).

## Main declarations

- `Papers.arxiv_2307_08021.romagnoliOpenCoverEntropy_factor_preimage` (Lemma 4.1)
- `Papers.arxiv_2307_08021.openCoverMeasureEntropy_eq_romagnoliOpenCoverEntropy_of_homeomorph`
  (Lemma 4.2)
- `Papers.arxiv_2307_08021.romagnoliOpenCoverEntropy_eq_integral_ergodicComponent` (Lemma 4.3)
- `Papers.arxiv_2307_08021.partitionEntropy_dynamicalRefinement_div_le_cesaro` (Lemma 4.4)
- `Papers.arxiv_2307_08021.abs_partitionEntropy_cesaro_succ_sub_le`,
  `Papers.arxiv_2307_08021.abs_partitionEntropy_cesaro_add_sub_le` (Lemma 4.5)
- `Papers.arxiv_2307_08021.limsup_sum_natCeil_sub_nonneg` (Lemma 4.6)
- `Papers.arxiv_2307_08021.sInf_monotone_finpartition_refining_eq` (Lemma 4.7)
- `Papers.arxiv_2307_08021.local_dynamical_frostman` (Lemma 4.8)

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.08021`):
- Lines 462–464 (Lemma 4.1): `romagnoliOpenCoverEntropy_factor_preimage`.
- Lines 465–467 (Lemma 4.2):
  `openCoverMeasureEntropy_eq_romagnoliOpenCoverEntropy_of_homeomorph`.
- Lines 468–471 (Lemma 4.3):
  `romagnoliOpenCoverEntropy_eq_integral_ergodicComponent`.
- Lines 474–478 (Lemma 4.4):
  `partitionEntropy_dynamicalRefinement_div_le_cesaro`.
- Lines 479–484 (Lemma 4.5):
  `abs_partitionEntropy_cesaro_succ_sub_le`, `abs_partitionEntropy_cesaro_add_sub_le`.
- Lines 485–489 (Lemma 4.6): `limsup_sum_natCeil_sub_nonneg`.
- Lines 490–493 (Lemma 4.7): `sInf_monotone_finpartition_refining_eq`.
- Lines 499–513 (Lemma 4.8): `local_dynamical_frostman`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_08021

open CompactlySupportedContinuousMap Dynamics Filter Finset Function MeasureTheory
  ProbabilityTheory Set TopologicalSpace
open scoped CompactlySupported ENNReal Topology

/-! ### Section 1: Open-Cover and Empirical Entropy Preliminaries (Lemmas 4.1–4.7) -/

/-- **Lemma 4.1** (Romagnoli): factor invariance
$h_\mu(T, \pi^{-1}\mathcal{U}) = h_{\pi\mu}(S, \mathcal{U})$ for a factor map $\pi$ between
topological dynamical systems and a finite open cover $\mathcal{U}$. -/
theorem romagnoliOpenCoverEntropy_factor_preimage {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : X → X} {S : Y → Y} (hS_cont : Continuous S)
    {π : X → Y} (hπ_cont : Continuous π) (hconj : Function.Semiconj π T S)
    {μ : Measure X} [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    {𝒰 : Set (Set Y)} (h𝒰_fin : 𝒰.Finite) (h𝒰_cov : IsOpenCover Set.univ 𝒰) :
    romagnoliOpenCoverEntropy T μ (coverPreimage π 𝒰) =
      romagnoliOpenCoverEntropy S (μ.map π) 𝒰 := by
  have hS_mp : MeasurePreserving S (μ.map π) (μ.map π) :=
    ⟨hS_cont.measurable, by
      rw [Measure.map_map hS_cont.measurable hπ_cont.measurable, ← hconj.comp_eq,
        ← Measure.map_map hπ_cont.measurable hT.measurable, hT.map_eq]⟩
  exact hT.romagnoliOpenCoverEntropy_coverPreimage hS_mp ⟨hπ_cont.measurable, rfl⟩ hconj
    h𝒰_fin (fun U hU ↦ (h𝒰_cov.isOpen hU).measurableSet) h𝒰_cov.isSetCover

/-- **Lemma 4.2**: for an invertible standard Borel topological dynamical system,
$h_\mu^+(T, \mathcal{U}) = h_\mu(T, \mathcal{U})$. -/
theorem openCoverMeasureEntropy_eq_romagnoliOpenCoverEntropy_of_homeomorph {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
    (e : X ≃ₜ X) {μ : Measure X} [IsProbabilityMeasure μ] (he : MeasurePreserving e μ μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_cov : IsOpenCover Set.univ 𝒰) :
    openCoverMeasureEntropy e μ 𝒰 = romagnoliOpenCoverEntropy e μ 𝒰 := by
  have hcoe : (e.toMeasurableEquiv : X → X) = e := rfl
  have h := romagnoliOpenCoverEntropy_eq_openCoverMeasureEntropy_of_measurableEquiv
    e.toMeasurableEquiv he h𝒰_fin (fun U hU ↦ (h𝒰_cov.isOpen hU).measurableSet)
    h𝒰_cov.isSetCover
  rwa [hcoe, eq_comm] at h

/-- **Lemma 4.3**: ergodic decomposition of open-cover measure entropy
$h_\mu(T, \mathcal{U}) = \int h_\theta(T, \mathcal{U})\,dm(\theta)$. -/
theorem romagnoliOpenCoverEntropy_eq_integral_ergodicComponent {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_cov : IsOpenCover Set.univ 𝒰) :
    romagnoliOpenCoverEntropy T μ 𝒰 =
      ∫ ω, romagnoliOpenCoverEntropy T (ergodicComponentKernel μ T ω) 𝒰 ∂μ :=
  hT.romagnoliOpenCoverEntropy_eq_integral_ergodicComponent h𝒰_fin
    (fun _ hU ↦ (h𝒰_cov.isOpen hU).measurableSet) h𝒰_cov.isSetCover

/-- **Lemma 4.4** (Cao–Feng–Huang): empirical Cesàro subadditivity bound for finite partitions. -/
theorem partitionEntropy_dynamicalRefinement_div_le_cesaro {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT_cont : Continuous T) (ν : Measure X) [IsProbabilityMeasure ν]
    {α : Finpartition (Set.univ : Set X)} (hα : ∀ A ∈ α.parts, MeasurableSet A)
    {M n l : ℕ} (hcard : α.parts.card ≤ M) (hl : 1 ≤ l) (hnl : 2 * l ≤ n) :
    (1 / (n : ℝ)) * partitionEntropy ν (α.dynamicalRefinement T n) ≤
      (1 / (l : ℝ)) * partitionEntropy (cesaroMeasure T ν 0 n) (α.dynamicalRefinement T l) +
        (2 * (l : ℝ) / (n : ℝ)) * Real.log (M : ℝ) := by
  have h := MeasureTheory.partitionEntropy_dynamicalRefinement_div_le_cesaro
    hT_cont.measurable ν hα hcard hl hnl
  simpa only [one_div, inv_mul_eq_div] using h

/-- **Lemma 4.5(1)** (Feng–Huang): one-step Cesàro empirical entropy increment bound. -/
theorem abs_partitionEntropy_cesaro_succ_sub_le {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT_cont : Continuous T) (μ : Measure X) [IsProbabilityMeasure μ]
    {α : Finpartition (Set.univ : Set X)} (hα : ∀ A ∈ α.parts, MeasurableSet A)
    {M n : ℕ} (hcard : α.parts.card ≤ M) (hn : 1 ≤ n) :
    |partitionEntropy (cesaroMeasure T μ 0 (n + 1)) α -
        partitionEntropy (cesaroMeasure T μ 0 n) α| ≤
      (1 / ((n + 1 : ℕ) : ℝ)) * Real.log (3 * (M : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ)) :=
  MeasureTheory.abs_partitionEntropy_cesaro_succ_sub_le hT_cont.measurable μ hα hcard hn

/-- **Lemma 4.5(2)** (Feng–Huang): Cesàro empirical entropy mixture bound. -/
theorem abs_partitionEntropy_cesaro_add_sub_le {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT_cont : Continuous T) (μ : Measure X) [IsProbabilityMeasure μ]
    {α : Finpartition (Set.univ : Set X)} (hα : ∀ A ∈ α.parts, MeasurableSet A)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    |partitionEntropy (cesaroMeasure T μ 0 (n + m)) α -
        ((n : ℝ) / ((n + m : ℕ) : ℝ)) * partitionEntropy (cesaroMeasure T μ 0 n) α -
        ((m : ℝ) / ((n + m : ℕ) : ℝ)) * partitionEntropy (cesaroMeasure T μ n m) α| ≤
      Real.log 2 :=
  MeasureTheory.abs_partitionEntropy_cesaro_add_sub_le hT_cont.measurable μ hα hn hm

/-- **Lemma 4.6** (Feng–Huang): ceiling-difference limsup nonnegativity for bounded sequences with
vanishing one-step differences. -/
theorem limsup_sum_natCeil_sub_nonneg {p : ℕ} (u : Fin p → ℕ → ℝ)
    (hbdd : ∀ j, ∃ B, ∀ n, |u j n| ≤ B)
    (hdiff : ∀ j, Tendsto (fun n ↦ |u j (n + 1) - u j n|) atTop (𝓝 0))
    (c r : Fin p → ℝ) (hc : ∀ j, 0 < c j) (hr : ∀ j, 0 < r j) :
    0 ≤ limsup (fun n : ℕ ↦ ∑ j : Fin p, (u j ⌈c j * (n : ℝ)⌉₊ - u j ⌈r j * (n : ℝ)⌉₊))
      atTop :=
  MeasureTheory.limsup_sum_natCeil_sub_nonneg u hbdd hdiff c r hc hr

/-- **Lemma 4.7** (Huang–Maass–Romagnoli–Ye): infimum of a monotone partition functional over
refining measurable partitions reduces to indexed partitions subordinated to the cover. -/
theorem sInf_monotone_finpartition_refining_eq {X : Type*} [MeasurableSpace X]
    {d : ℕ} {U : Fin d → Set X} (hU_meas : ∀ r, MeasurableSet (U r))
    (hU_cov : IsSetCover Set.univ (Set.range U))
    {G : Finpartition (Set.univ : Set X) → ℝ}
    (hG : ∀ ⦃P Q : Finpartition (Set.univ : Set X)⦄,
      (∀ C ∈ P.parts, MeasurableSet C) → P ≤ Q → G Q ≤ G P) :
    sInf {v : ℝ | ∃ (P : Finpartition (Set.univ : Set X)),
      (∀ C ∈ P.parts, MeasurableSet C) ∧ IsCoverRefinement (P.parts : Set (Set X)) (Set.range U) ∧
        v = G P} =
      sInf {v : ℝ | ∃ (A : Fin d → Set X) (hdisj : Pairwise (Disjoint on A))
        (huniv : (⋃ r, A r) = Set.univ), (∀ r, MeasurableSet (A r)) ∧ (∀ r, A r ⊆ U r) ∧
          v = G (indexedFinpartition A hdisj huniv)} :=
  MeasureTheory.sInf_monotone_finpartition_refining_eq hU_meas hU_cov hG

/-! ### Section 2: Finite Open-Cover Joins -/

/-- Preimage of an open cover of `Set.univ` under a continuous surjection is an open cover of
`Set.univ`. -/
lemma coverPreimage_isOpenCover_univ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    {𝒰 : Set (Set Y)} (h𝒰_cov : IsOpenCover Set.univ 𝒰) :
    IsOpenCover Set.univ (coverPreimage π 𝒰) := by
  have himg : π '' Set.univ = Set.univ := by rw [Set.image_univ, hπ_surj.range_eq]
  exact (himg ▸ h𝒰_cov : IsOpenCover (π '' Set.univ) 𝒰).coverPreimage hπ_cont

/-- The weighted dynamical cover join `weightedCoverJoin (T 0) τ a 𝒰 n` is an open cover of
`Set.univ` whenever each `𝒰 i` is an open cover of `Set.univ`. -/
lemma isOpenCover_weightedCoverJoin {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i}
    (hτ : IsFactorTower T τ) (a : Fin (m + 1) → ℝ) {𝒰 : ∀ i, Set (Set (X i))}
    (h𝒰_cov : ∀ i, IsOpenCover Set.univ (𝒰 i)) (n : ℕ) :
    IsOpenCover Set.univ (weightedCoverJoin (T 0) τ a 𝒰 n) := by
  have hstep (i : Fin (m + 1)) : IsOpenCover Set.univ
      (dynSetCover (T 0) (coverPreimage (τ i) (𝒰 i)) (weightedHorizon a i n)) :=
    (coverPreimage_isOpenCover_univ (hτ.continuous_tau i) (hτ.surjective_tau i)
      (h𝒰_cov i)).dynSetCover_univ (hτ.continuous_map 0) Set.univ (weightedHorizon a i n)
  rw [isOpenCover_iff]
  refine ⟨fun E hE ↦ ?_, fun x _ ↦ ?_⟩
  · obtain ⟨U, hU, rfl⟩ := mem_weightedCoverJoin_iff.mp hE
    exact isOpen_iInter_of_finite fun i ↦ (hstep i).isOpen (hU i)
  · choose U hU hxU using fun i ↦ Set.mem_sUnion.mp ((hstep i).isSetCover (Set.mem_univ x))
    exact Set.mem_sUnion.mpr ⟨⋂ i, U i, mem_weightedCoverJoin_iff.mpr ⟨U, hU, rfl⟩,
      Set.mem_iInter.mpr hxU⟩

/-- Finiteness of `weightedCoverJoin` when each `𝒰 i` is finite. -/
lemma finite_weightedCoverJoin {m : ℕ} {X : Fin (m + 1) → Type*}
    (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    {𝒰 : ∀ i, Set (Set (X i))} (h𝒰_fin : ∀ i, (𝒰 i).Finite) (n : ℕ) :
    (weightedCoverJoin T₀ τ a 𝒰 n).Finite := by
  have (i : Fin (m + 1)) :
      Finite (dynSetCover T₀ (coverPreimage (τ i) (𝒰 i)) (weightedHorizon a i n)) :=
    (dynSetCover_finite ((h𝒰_fin i).image _) (weightedHorizon a i n)).to_subtype
  have heq : weightedCoverJoin T₀ τ a 𝒰 n = Set.range (fun U : ∀ i : Fin (m + 1),
      dynSetCover T₀ (coverPreimage (τ i) (𝒰 i)) (weightedHorizon a i n) ↦ ⋂ i, (U i).1) := by
    ext E; simp only [mem_weightedCoverJoin_iff, Set.mem_range]
    exact ⟨fun ⟨U, hU, hE⟩ ↦ ⟨fun i ↦ ⟨U i, hU i⟩, hE.symm⟩,
      fun ⟨U, hE⟩ ↦ ⟨fun i ↦ (U i).1, fun i ↦ (U i).2, hE.symm⟩⟩
  rw [heq]; exact Set.finite_range _

/-- The tail cover join `tailCoverJoin τ 𝒰 i` is an open cover of `Set.univ` whenever each `𝒰 j`
is an open cover of `Set.univ`. -/
lemma isOpenCover_tailCoverJoin {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i}
    (hτ : IsFactorTower T τ) {𝒰 : ∀ i, Set (Set (X i))}
    (h𝒰_cov : ∀ i, IsOpenCover Set.univ (𝒰 i)) (i : Fin (m + 1)) :
    IsOpenCover Set.univ (tailCoverJoin τ 𝒰 i) := by
  have hpre (j : Fin (m + 1)) :=
    coverPreimage_isOpenCover_univ (hτ.continuous_tau j) (hτ.surjective_tau j) (h𝒰_cov j)
  rw [isOpenCover_iff]
  refine ⟨fun E hE ↦ ?_, fun x _ ↦ ?_⟩
  · obtain ⟨U, hU, rfl⟩ := mem_tailCoverJoin_iff.mp hE
    exact isOpen_iInter_of_finite fun j ↦ (hpre j.1).isOpen (hU j)
  · choose U hU hxU using fun j : {j : Fin (m + 1) // i ≤ j} ↦
      Set.mem_sUnion.mp ((hpre j.1).isSetCover (Set.mem_univ x))
    exact Set.mem_sUnion.mpr ⟨⋂ j, U j, mem_tailCoverJoin_iff.mpr ⟨U, hU, rfl⟩,
      Set.mem_iInter.mpr hxU⟩

/-- Finiteness of `tailCoverJoin τ 𝒰 i` when each `𝒰 j` is finite. -/
lemma finite_tailCoverJoin {m : ℕ} {X : Fin (m + 1) → Type*}
    (τ : ∀ i, X 0 → X i) {𝒰 : ∀ i, Set (Set (X i))}
    (h𝒰_fin : ∀ i, (𝒰 i).Finite) (i : Fin (m + 1)) :
    (tailCoverJoin τ 𝒰 i).Finite := by
  have (j : {j : Fin (m + 1) // i ≤ j}) : Finite (coverPreimage (τ j.1) (𝒰 j.1)) :=
    ((h𝒰_fin j.1).image _).to_subtype
  have heq : tailCoverJoin τ 𝒰 i = Set.range (fun U : ∀ j : {j : Fin (m + 1) // i ≤ j},
      coverPreimage (τ j.1) (𝒰 j.1) ↦ ⋂ j, (U j).1) := by
    ext E; simp only [mem_tailCoverJoin_iff, Set.mem_range]
    exact ⟨fun ⟨U, hU, hE⟩ ↦ ⟨fun j ↦ ⟨U j, hU j⟩, hE.symm⟩,
      fun ⟨U, hE⟩ ↦ ⟨fun j ↦ (U j).1, fun j ↦ (U j).2, hE.symm⟩⟩
  rw [heq]; exact Set.finite_range _

/-! ### Section 3: Local Dynamical Frostman Lemma (Lemma 4.8) -/

private lemma avgLocalWeightedPressureFnPremeasure_nonpos_eq_zero {m : ℕ}
    {X : Fin (m + 1) → Type*} [MeasurableSpace (X 0)]
    (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) {g : X 0 → ℝ} (hg : ∀ x, g x ≤ 0) (s : ℝ) (N : ℕ)
    (f : X 0 → ℝ) :
    avgLocalWeightedPressureFnPremeasure T₀ τ a 𝒰 g s N f = 0 := by
  rw [avgLocalWeightedPressureFnPremeasure_def]
  refine nonpos_iff_eq_zero.mp (iInf₂_le_of_le (fun _ ↦ none) ?_ (by simp))
  exact isWeightedLocalCover_iff.mpr
    ⟨fun _ _ _ _ h ↦ (by cases h), fun x ↦ by simp [ENNReal.ofReal_of_nonpos (hg x)]⟩

private lemma avgLocalWeightedPressureFnPremeasure_smul_pos {m : ℕ}
    {X : Fin (m + 1) → Type*} [MeasurableSpace (X 0)]
    (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (g : X 0 → ℝ) {t : ℝ} (ht : 0 < t) (s : ℝ) (N : ℕ)
    (f : X 0 → ℝ) :
    avgLocalWeightedPressureFnPremeasure T₀ τ a 𝒰 (fun x ↦ t * g x) s N f =
      ENNReal.ofReal t * avgLocalWeightedPressureFnPremeasure T₀ τ a 𝒰 g s N f := by
  have hscale (r : ℝ) (hr : 0 < r) (h : X 0 → ℝ) :
      avgLocalWeightedPressureFnPremeasure T₀ τ a 𝒰 (fun x ↦ r * h x) s N f ≤
        ENNReal.ofReal r * avgLocalWeightedPressureFnPremeasure T₀ τ a 𝒰 h s N f := by
    have hne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
    rw [avgLocalWeightedPressureFnPremeasure_def, avgLocalWeightedPressureFnPremeasure_def,
      ENNReal.mul_iInf_of_ne hne0 ENNReal.ofReal_ne_top]
    refine le_iInf fun c ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hne0 ENNReal.ofReal_ne_top]
    refine le_iInf fun hc ↦ ?_
    rw [isWeightedLocalCover_iff] at hc
    let c' : ℕ → Option (ℕ × Set (X 0) × ℝ) := fun j ↦
      Option.map (fun p ↦ (p.1, p.2.1, r * p.2.2)) (c j)
    have hc' : IsWeightedLocalCover T₀ τ a 𝒰 (fun x ↦ r * h x) N c' := by
      rw [isWeightedLocalCover_iff]
      refine ⟨fun j n A w hj ↦ ?_, fun x ↦ ?_⟩
      · cases hcj : c j with
        | none => simp [c', hcj] at hj
        | some p =>
          simp only [c', hcj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
          obtain ⟨rfl, rfl, rfl⟩ := hj
          obtain ⟨hn, hw, hne, hm, hE⟩ := hc.1 j p.1 p.2.1 p.2.2 hcj
          exact ⟨hn, mul_pos hr hw, hne, hm, hE⟩
      · rw [ENNReal.ofReal_mul hr.le]
        refine (mul_le_mul_right (hc.2 x) (ENNReal.ofReal r)).trans_eq ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        cases hcj : c j with
        | none => simp [c', hcj]
        | some p =>
          by_cases hx : x ∈ p.2.1 <;> simp [c', hcj, hx, ENNReal.ofReal_mul hr.le]
    refine (iInf₂_le_of_le c' hc' le_rfl).trans_eq ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    cases hcj : c j with
    | none => simp [c', hcj]
    | some p =>
      simp only [c', hcj, Option.map_some, Option.elim, ENNReal.ofReal_mul hr.le, mul_assoc]
  refine le_antisymm (hscale t ht g) ?_
  have hinv := hscale t⁻¹ (inv_pos.mpr ht) (fun x ↦ t * g x)
  have hfun : (fun x ↦ t⁻¹ * (t * g x)) = g := by ext x; simp [inv_mul_cancel_left₀ ht.ne']
  rw [hfun] at hinv
  calc ENNReal.ofReal t * avgLocalWeightedPressureFnPremeasure T₀ τ a 𝒰 g s N f
      ≤ ENNReal.ofReal t * (ENNReal.ofReal t⁻¹ *
          avgLocalWeightedPressureFnPremeasure T₀ τ a 𝒰 (fun x ↦ t * g x) s N f) :=
        mul_le_mul_right hinv (ENNReal.ofReal t)
    _ = avgLocalWeightedPressureFnPremeasure T₀ τ a 𝒰 (fun x ↦ t * g x) s N f := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne',
          ENNReal.ofReal_one, one_mul]

private lemma tsum_interleave_ennreal (F₁ F₂ : ℕ → ℝ≥0∞) :
    (∑' j : ℕ, if Even j then F₁ (j / 2) else F₂ (j / 2)) = (∑' j : ℕ, F₁ j) + ∑' j : ℕ, F₂ j := by
  let f : ℕ → ℝ≥0∞ := fun j ↦ if Even j then F₁ (j / 2) else F₂ (j / 2)
  have hpart (n : ℕ) :
      ∑ j ∈ Finset.range (2 * n), f j =
        (∑ j ∈ Finset.range n, F₁ j) + ∑ j ∈ Finset.range n, F₂ j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [f, even_two_mul n, Nat.not_even_bit1 n, ↓reduceIte,
        Nat.mul_div_right n two_pos, show (2 * n + 1) / 2 = n by omega]
      ac_rfl
  refine le_antisymm ?_ ?_
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let n := s.sup id + 1
    have hsub : s ⊆ Finset.range (2 * n) := fun j hj ↦
      Finset.mem_range.mpr (by have := Finset.le_sup (f := id) hj; dsimp [id] at this; omega)
    exact (Finset.sum_le_sum_of_subset hsub).trans ((hpart n).le.trans
      (add_le_add (sum_le_tsum _) (sum_le_tsum _)))
  · rw [tsum_eq_iSup_sum (f := F₁), tsum_eq_iSup_sum (f := F₂), ENNReal.iSup_add]
    refine iSup_le fun s₁ ↦ ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun s₂ ↦ ?_
    let n := max (s₁.sup id) (s₂.sup id) + 1
    have hs₁ : s₁ ⊆ Finset.range n := fun j hj ↦
      Finset.mem_range.mpr (by have := Finset.le_sup (f := id) hj; dsimp [id] at this; omega)
    have hs₂ : s₂ ⊆ Finset.range n := fun j hj ↦
      Finset.mem_range.mpr (by have := Finset.le_sup (f := id) hj; dsimp [id] at this; omega)
    exact (add_le_add (Finset.sum_le_sum_of_subset hs₁) (Finset.sum_le_sum_of_subset hs₂)).trans
      ((hpart n).symm.le.trans (sum_le_tsum _))

private lemma avgLocalWeightedPressureFnPremeasure_add_le {m : ℕ}
    {X : Fin (m + 1) → Type*} [MeasurableSpace (X 0)]
    (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (g₁ g₂ : X 0 → ℝ) (s : ℝ) (N : ℕ) (f : X 0 → ℝ) :
    avgLocalWeightedPressureFnPremeasure T₀ τ a 𝒰 (fun x ↦ g₁ x + g₂ x) s N f ≤
      avgLocalWeightedPressureFnPremeasure T₀ τ a 𝒰 g₁ s N f +
        avgLocalWeightedPressureFnPremeasure T₀ τ a 𝒰 g₂ s N f := by
  rw [avgLocalWeightedPressureFnPremeasure_def, avgLocalWeightedPressureFnPremeasure_def,
    avgLocalWeightedPressureFnPremeasure_def, ENNReal.iInf_add]
  refine le_iInf fun c₁ ↦ ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hc₁ ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun c₂ ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun hc₂ ↦ ?_
  rw [isWeightedLocalCover_iff] at hc₁ hc₂
  let c : ℕ → Option (ℕ × Set (X 0) × ℝ) := fun j ↦ if Even j then c₁ (j / 2) else c₂ (j / 2)
  have hc : IsWeightedLocalCover T₀ τ a 𝒰 (fun x ↦ g₁ x + g₂ x) N c := by
    rw [isWeightedLocalCover_iff]
    refine ⟨fun j n A w hj ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [c] at hj; split_ifs at hj with hev
      · exact hc₁.1 (j / 2) n A w hj
      · exact hc₂.1 (j / 2) n A w hj
    · refine ENNReal.ofReal_add_le.trans ((add_le_add (hc₁.2 x) (hc₂.2 x)).trans_eq ?_)
      rw [← tsum_interleave_ennreal]
      refine tsum_congr fun j ↦ by dsimp only [c]; split_ifs <;> rfl
  refine (iInf₂_le_of_le c hc le_rfl).trans_eq ?_
  rw [← tsum_interleave_ennreal]
  refine tsum_congr fun j ↦ by dsimp only [c]; split_ifs <;> rfl

/-- Premeasure upper bound by summing over the finite weighted cover join at scale `n ≥ N`. -/
lemma avgLocalWeightedPressureFnPremeasure_le_weightedCoverJoin {m : ℕ}
    {X : Fin (m + 1) → Type*} [∀ i, TopologicalSpace (X i)]
    [MeasurableSpace (X 0)] [BorelSpace (X 0)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i)
    (hτ : IsFactorTower T τ) (a : Fin (m + 1) → ℝ) (𝒰 : ∀ i, Set (Set (X i)))
    (h𝒰_fin : ∀ i, (𝒰 i).Finite) (h𝒰_cov : ∀ i, IsOpenCover Set.univ (𝒰 i))
    {g : X 0 → ℝ} {B : ℝ} (hB_pos : 0 < B) (hg_le : ∀ x, g x ≤ B)
    (s : ℝ) {N n : ℕ} (hnN : N ≤ n) (f : X 0 → ℝ) :
    avgLocalWeightedPressureFnPremeasure (T 0) τ a 𝒰 g s N f ≤
      ∑ E ∈ (finite_weightedCoverJoin (T 0) τ a h𝒰_fin n).toFinset,
        ENNReal.ofReal B * weightedTermCost (T 0) (a 0) s f n E := by
  classical
  let ℱ := weightedCoverJoin (T 0) τ a 𝒰 n
  have hℱ_fin : ℱ.Finite := finite_weightedCoverJoin (T 0) τ a h𝒰_fin n
  have hℱ_cov : IsOpenCover Set.univ ℱ := isOpenCover_weightedCoverJoin hτ a h𝒰_cov n
  let k := hℱ_fin.toFinset.card
  let e : Fin k ≃ hℱ_fin.toFinset := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let c : ℕ → Option (ℕ × Set (X 0) × ℝ) := fun j ↦
    if hj : j < k then
      if (e ⟨j, hj⟩).1.Nonempty then some (n, (e ⟨j, hj⟩).1, B) else none
    else none
  have hc : IsWeightedLocalCover (T 0) τ a 𝒰 g N c := by
    rw [isWeightedLocalCover_iff]
    refine ⟨fun j n' A w hcj ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [c] at hcj; split_ifs at hcj with hj hne
      simp only [Option.some.injEq, Prod.mk.injEq] at hcj
      obtain ⟨rfl, rfl, rfl⟩ := hcj
      have hE : (e ⟨j, hj⟩).1 ∈ ℱ := hℱ_fin.mem_toFinset.mp (e ⟨j, hj⟩).2
      exact ⟨hnN, hB_pos, hne, (hℱ_cov.isOpen hE).measurableSet, _, hE, Subset.rfl⟩
    · obtain ⟨E, hE, hxE⟩ := Set.mem_sUnion.mp (hℱ_cov.isSetCover (Set.mem_univ x))
      let idx : Fin k := e.symm ⟨E, hℱ_fin.mem_toFinset.mpr hE⟩
      have hidx_val : (e idx).1 = E := by simp [idx]
      have hcj : c idx.1 = some (n, E, B) := by
        dsimp only [c]; split_ifs with hj0 hne0
        · simp [hidx_val]
        · exact absurd (hidx_val ▸ ⟨x, hxE⟩) hne0
        · exact absurd idx.2 hj0
      refine (ENNReal.ofReal_le_ofReal (hg_le x)).trans ?_
      rw [show ENNReal.ofReal B = Option.elim (c idx.1) 0
          (fun p ↦ p.2.1.indicator (fun _ ↦ ENNReal.ofReal p.2.2) x) by simp [hcj, hxE]]
      exact le_tsum (fun j ↦ Option.elim (c j) (0 : ℝ≥0∞)
        (fun p ↦ p.2.1.indicator (fun _ ↦ ENNReal.ofReal p.2.2) x)) idx.1
  rw [avgLocalWeightedPressureFnPremeasure_def]
  refine (iInf₂_le_of_le c hc le_rfl).trans ?_
  rw [tsum_eq_sum (s := Finset.range k)
    (fun j hj ↦ by simp [c, Finset.mem_range.not.mp hj])]
  have hsum_le :
      (∑ j ∈ Finset.range k,
        Option.elim (c j) (0 : ℝ≥0∞)
          (fun p ↦ ENNReal.ofReal p.2.2 * weightedTermCost (T 0) (a 0) s f p.1 p.2.1)) ≤
      ∑ j ∈ Finset.range k,
        if hj : j < k then
          ENNReal.ofReal B * weightedTermCost (T 0) (a 0) s f n (e ⟨j, hj⟩).1
        else 0 := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj' : j < k := Finset.mem_range.mp hj
    simp only [c, hj', ↓reduceDIte]
    split_ifs <;> simp
  refine hsum_le.trans_eq ?_
  refine Finset.sum_bij
    (fun (j : ℕ) (hj : j ∈ Finset.range k) ↦ (e ⟨j, Finset.mem_range.mp hj⟩).1)
    (fun j hj ↦ (e ⟨j, Finset.mem_range.mp hj⟩).2)
    (fun _ _ _ _ heq ↦ by simpa [Fin.ext_iff] using e.injective (Subtype.ext heq))
    (fun E hE ↦ ⟨(e.symm ⟨E, hE⟩).1, Finset.mem_range.mpr (e.symm ⟨E, hE⟩).2, by simp⟩)
    fun j hj ↦ ?_
  simp [Finset.mem_range.mp hj]

private lemma avgLocalWeightedPressureFnPremeasure_lt_top {m : ℕ}
    {X : Fin (m + 1) → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [MeasurableSpace (X 0)] [BorelSpace (X 0)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i)
    (hτ : IsFactorTower T τ) (a : Fin (m + 1) → ℝ) (𝒰 : ∀ i, Set (Set (X i)))
    (h𝒰_fin : ∀ i, (𝒰 i).Finite) (h𝒰_cov : ∀ i, IsOpenCover Set.univ (𝒰 i))
    (g : C(X 0, ℝ)) (s : ℝ) (N : ℕ) (f : X 0 → ℝ) :
    avgLocalWeightedPressureFnPremeasure (T 0) τ a 𝒰 g s N f < ⊤ := by
  by_cases hpos : ∃ x₀ : X 0, 0 < g x₀
  · obtain ⟨x₀, hx₀⟩ := hpos
    have hnorm_pos : 0 < ‖g‖ :=
      hx₀.trans_le ((le_abs_self (g x₀)).trans (g.norm_coe_le_norm x₀))
    refine lt_of_le_of_lt (avgLocalWeightedPressureFnPremeasure_le_weightedCoverJoin T τ hτ a 𝒰
      h𝒰_fin h𝒰_cov hnorm_pos (fun x ↦ (le_abs_self (g x)).trans (g.norm_coe_le_norm x))
      s le_rfl f) ?_
    exact ENNReal.sum_lt_top.mpr fun E _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [weightedTermCost_apply])
  · push Not at hpos
    rw [avgLocalWeightedPressureFnPremeasure_nonpos_eq_zero _ _ _ _ hpos]
    exact ENNReal.zero_lt_top

/-- **Lemma 4.8 (Local Dynamical Frostman Lemma)**: if
$c = W_{N,\{\mathcal{U}_i\}}^{\mathbf{a},s}(X_0, f) > 0$, then there exists a Borel probability
measure $\mu$ on $X_0$ such that for every $n \ge N$ and every atom
$A \in \bigvee_{i=0}^m (\tau_i^{-1}\mathcal{U}_i)_0^{\lceil (a_0+\dots+a_i)n\rceil_+ - 1}$,
$$\mu(A) \le c^{-1} \exp\Bigl(-s n + \frac{1}{a_0} \sup_{x \in A}
  S_{\lceil a_0 n \rceil_+} f(x)\Bigr).$$ -/
theorem local_dynamical_frostman {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [T2Space (X 0)]
    [MeasurableSpace (X 0)] [BorelSpace (X 0)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (hτ : IsFactorTower T τ)
    (a : Fin (m + 1) → ℝ) (𝒰 : ∀ i, Set (Set (X i)))
    (h𝒰_fin : ∀ i, (𝒰 i).Finite) (h𝒰_cov : ∀ i, IsOpenCover Set.univ (𝒰 i))
    (f : C(X 0, ℝ)) (s : ℝ) (N : ℕ)
    (hc_pos : 0 < avgLocalWeightedPressurePremeasure (T 0) τ a 𝒰 Set.univ s N f) :
    ∃ μ : Measure (X 0), IsProbabilityMeasure μ ∧
      ∀ (n : ℕ), N ≤ n → ∀ A ∈ weightedCoverJoin (T 0) τ a 𝒰 n,
        μ A ≤ (avgLocalWeightedPressurePremeasure (T 0) τ a 𝒰 Set.univ s N f)⁻¹ *
          weightedTermCost (T 0) (a 0) s f n A := by
  have hneX : Nonempty (X 0) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have huniv : (Set.univ : Set (X 0)) = ∅ := Set.eq_empty_of_isEmpty Set.univ
    rw [huniv, avgLocalWeightedPressurePremeasure_empty] at hc_pos
    exact lt_irrefl 0 hc_pos
  obtain ⟨x₀⟩ := hneX
  set c : ℝ≥0∞ := avgLocalWeightedPressurePremeasure (T 0) τ a 𝒰 Set.univ s N f
  have hc_lt_top : c < ⊤ := by
    have hone : (Set.univ.indicator fun _ ↦ (1 : ℝ)) = ((1 : C(X 0, ℝ)) : X 0 → ℝ) := by
      ext x; simp
    dsimp only [c]
    rw [avgLocalWeightedPressurePremeasure_def, hone]
    exact avgLocalWeightedPressureFnPremeasure_lt_top T τ hτ a 𝒰 h𝒰_fin h𝒰_cov 1 s N f
  have hcr_pos : 0 < c.toReal := ENNReal.toReal_pos hc_pos.ne' hc_lt_top.ne
  have hcr_ofReal : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hc_lt_top.ne
  let p : C(X 0, ℝ) → ℝ := fun g ↦
    c.toReal⁻¹ * (avgLocalWeightedPressureFnPremeasure (T 0) τ a 𝒰 g s N f).toReal
  have hp_nonneg (g : C(X 0, ℝ)) : 0 ≤ p g :=
    mul_nonneg (inv_nonneg.mpr hcr_pos.le) ENNReal.toReal_nonneg
  have hp_one : p 1 = 1 := by
    have hone : ((1 : C(X 0, ℝ)) : X 0 → ℝ) = Set.univ.indicator fun _ ↦ (1 : ℝ) := by
      ext x; simp
    dsimp only [p]
    rw [hone, ← avgLocalWeightedPressurePremeasure_def, inv_mul_cancel₀ hcr_pos.ne']
  have hp_nonpos {g : C(X 0, ℝ)} (hg : ∀ x, g x ≤ 0) : p g = 0 := by
    dsimp only [p]
    rw [avgLocalWeightedPressureFnPremeasure_nonpos_eq_zero _ _ _ _ hg, ENNReal.toReal_zero,
      mul_zero]
  have hp_smul (t : ℝ) (ht : 0 < t) (g : C(X 0, ℝ)) : p (t • g) = t * p g := by
    dsimp only [p]
    have hfun : ((t • g : C(X 0, ℝ)) : X 0 → ℝ) = fun x ↦ t * g x := rfl
    rw [hfun, avgLocalWeightedPressureFnPremeasure_smul_pos _ _ _ _ _ ht,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le]
    ring
  have hp_add (g₁ g₂ : C(X 0, ℝ)) : p (g₁ + g₂) ≤ p g₁ + p g₂ := by
    dsimp only [p]
    have hfun : ((g₁ + g₂ : C(X 0, ℝ)) : X 0 → ℝ) = fun x ↦ g₁ x + g₂ x := rfl
    have hlt₁ :=
      (avgLocalWeightedPressureFnPremeasure_lt_top T τ hτ a 𝒰 h𝒰_fin h𝒰_cov g₁ s N f).ne
    have hlt₂ :=
      (avgLocalWeightedPressureFnPremeasure_lt_top T τ hτ a 𝒰 h𝒰_fin h𝒰_cov g₂ s N f).ne
    rw [hfun]
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hlt₁, hlt₂⟩)
      (avgLocalWeightedPressureFnPremeasure_add_le (T 0) τ a 𝒰 g₁ g₂ s N f)
    rw [ENNReal.toReal_add hlt₁ hlt₂] at hle
    nlinarith [inv_nonneg.mpr hcr_pos.le]
  let S : Submodule ℝ C(X 0, ℝ) := Submodule.span ℝ {(1 : C(X 0, ℝ))}
  let φ₀ : C(X 0, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ g x₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let f₀ : S →ₗ[ℝ] ℝ := φ₀.domRestrict S
  have hf₀_le : ∀ u : S, f₀ u ≤ p u := by
    rintro ⟨u, hu⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hval : f₀ ⟨t • (1 : C(X 0, ℝ)), hu⟩ = t := by simp [f₀, φ₀]
    rw [hval]
    rcases le_or_gt t 0 with ht | ht
    · exact ht.trans (hp_nonneg _)
    · rw [hp_smul t ht 1, hp_one, mul_one]
  obtain ⟨L, hL_ext, hL_le⟩ := exists_extension_of_le_sublinear ⟨S, f₀⟩ p hp_smul hp_add hf₀_le
  have hL_one : L 1 = 1 := by
    have h1 := hL_ext ⟨1, Submodule.mem_span_singleton_self 1⟩
    simpa [f₀, φ₀] using h1
  have hL_nonneg {g : C(X 0, ℝ)} (hg : ∀ x, 0 ≤ g x) : 0 ≤ L g := by
    have hneg : L (-g) ≤ 0 := (hL_le (-g)).trans_eq (hp_nonpos fun x ↦ neg_nonpos.mpr (hg x))
    rw [map_neg] at hneg
    linarith
  let Λ : C_c(X 0, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun g ↦ L g.toContinuousMap
      map_add' := fun g₁ g₂ ↦ L.map_add g₁.toContinuousMap g₂.toContinuousMap
      map_smul' := fun r g ↦ L.map_smul r g.toContinuousMap
      monotone' := fun g₁ g₂ h ↦ sub_nonneg.mp (by
        rw [← L.map_sub]
        exact hL_nonneg fun x ↦ sub_nonneg.mpr (h x)) }
  let μ : Measure (X 0) := RealRMK.rieszMeasure Λ
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    let o : C_c(X 0, ℝ) := ⟨1, HasCompactSupport.of_compactSpace 1⟩
    have ho_int : ∫ x, o x ∂μ = 1 := by
      rw [RealRMK.integral_rieszMeasure Λ o]
      exact hL_one
    have ho_val : (o : X 0 → ℝ) = fun _ ↦ (1 : ℝ) := rfl
    rw [ho_val, integral_const, smul_eq_mul, mul_one, Measure.real] at ho_int
    calc μ Set.univ = ENNReal.ofReal (μ Set.univ).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)).symm
      _ = 1 := by rw [ho_int, ENNReal.ofReal_one]
  refine ⟨μ, hμ_prob, fun n hn A hA ↦ ?_⟩
  have hA_open : IsOpen A := (isOpenCover_weightedCoverJoin hτ a h𝒰_cov n).isOpen hA
  have hμ_reg : μ.Regular := RealRMK.regular_rieszMeasure Λ
  rw [hμ_reg.innerRegular.measure_eq_iSup hA_open]
  refine iSup₂_le fun K hKA ↦ iSup_le fun hK ↦ ?_
  rcases Set.eq_empty_or_nonempty K with rfl | hKne
  · simp
  · have hAne : A.Nonempty := hKne.mono hKA
    obtain ⟨g, hgK, hgAc, -, hg01⟩ :=
      exists_continuous_one_zero_of_isCompact hK hA_open.isClosed_compl
        (Set.disjoint_compl_right_iff_subset.mpr hKA)
    let gc : C_c(X 0, ℝ) := ⟨g, HasCompactSupport.of_compactSpace g⟩
    have hK_le_int : μ.real K ≤ ∫ x, gc x ∂μ := by
      rw [← integral_indicator_one hK.measurableSet]
      refine integral_mono
        ((continuousOn_const.integrableOn_compact hK).integrable_indicator hK.measurableSet)
        (gc.continuous.integrable_of_hasCompactSupport gc.hasCompactSupport) fun x ↦ ?_
      by_cases hxK : x ∈ K
      · simp only [Set.indicator_of_mem hxK, Pi.one_apply]
        exact (hgK hxK).ge
      · simp only [Set.indicator_of_notMem hxK]
        exact (hg01 x).1
    have hint_eq : ∫ x, gc x ∂μ = L g := RealRMK.integral_rieszMeasure Λ gc
    let c_single : ℕ → Option (ℕ × Set (X 0) × ℝ) := fun j ↦
      if j = 0 then some (n, A, (1 : ℝ)) else none
    have hc_single : IsWeightedLocalCover (T 0) τ a 𝒰 g N c_single := by
      rw [isWeightedLocalCover_iff]
      refine ⟨fun j n' A' w hj ↦ ?_, fun x ↦ ?_⟩
      · dsimp only [c_single] at hj
        split_ifs at hj with hj0
        simp only [Option.some.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl, rfl⟩ := hj
        exact ⟨hn, zero_lt_one, hAne, hA_open.measurableSet, A, hA, Subset.rfl⟩
      · by_cases hxA : x ∈ A
        · calc ENNReal.ofReal (g x)
              ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (hg01 x).2
            _ = Option.elim (c_single 0) 0
                  (fun p ↦ p.2.1.indicator (fun _ ↦ ENNReal.ofReal p.2.2) x) := by
                simp [c_single, hxA]
            _ ≤ ∑' j : ℕ, Option.elim (c_single j) 0
                  (fun p ↦ p.2.1.indicator (fun _ ↦ ENNReal.ofReal p.2.2) x) :=
                le_tsum (fun j ↦ Option.elim (c_single j) (0 : ℝ≥0∞)
                  (fun p ↦ p.2.1.indicator (fun _ ↦ ENNReal.ofReal p.2.2) x)) 0
        · have hxAc : g x = 0 := hgAc hxA
          simp [hxAc]
    have hW_le : avgLocalWeightedPressureFnPremeasure (T 0) τ a 𝒰 g s N f ≤
        weightedTermCost (T 0) (a 0) s f n A := by
      rw [avgLocalWeightedPressureFnPremeasure_def]
      refine (iInf₂_le_of_le c_single hc_single le_rfl).trans_eq ?_
      have hsupp : ∀ j ∉ ({0} : Finset ℕ),
          Option.elim (c_single j) (0 : ℝ≥0∞)
            (fun p ↦ ENNReal.ofReal p.2.2 * weightedTermCost (T 0) (a 0) s f p.1 p.2.1) = 0 := by
        intro j hj
        have hj0 : j ≠ 0 := by simpa using hj
        simp [c_single, hj0]
      rw [tsum_eq_sum hsupp]
      simp [c_single]
    have hterm_lt_top : weightedTermCost (T 0) (a 0) s f n A < ⊤ := by
      simp [weightedTermCost_apply]
    have hp_le : p g ≤ c.toReal⁻¹ * (weightedTermCost (T 0) (a 0) s f n A).toReal :=
      mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hterm_lt_top.ne hW_le)
        (inv_nonneg.mpr hcr_pos.le)
    have hK_real_le : μ.real K ≤ c.toReal⁻¹ * (weightedTermCost (T 0) (a 0) s f n A).toReal :=
      hK_le_int.trans (hint_eq.le.trans ((hL_le g).trans hp_le))
    calc μ K = ENNReal.ofReal (μ.real K) := (ENNReal.ofReal_toReal (measure_ne_top μ K)).symm
      _ ≤ ENNReal.ofReal (c.toReal⁻¹ * (weightedTermCost (T 0) (a 0) s f n A).toReal) :=
          ENNReal.ofReal_le_ofReal hK_real_le
      _ = ENNReal.ofReal c.toReal⁻¹ *
            ENNReal.ofReal (weightedTermCost (T 0) (a 0) s f n A).toReal :=
          ENNReal.ofReal_mul (inv_nonneg.mpr hcr_pos.le)
      _ = c⁻¹ * weightedTermCost (T 0) (a 0) s f n A := by
          rw [ENNReal.ofReal_inv_of_pos hcr_pos, hcr_ofReal,
            ENNReal.ofReal_toReal hterm_lt_top.ne]

end Papers.arxiv_2307_08021

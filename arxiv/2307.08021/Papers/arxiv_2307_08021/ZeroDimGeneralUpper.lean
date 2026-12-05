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

public import Papers.arxiv_2307_08021.PowerRule
public import Papers.arxiv_2307_08021.ZeroDimUpperBound

import PaperLib.Dynamics.BirkhoffSum.Basic
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.CesaroEntropy
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.CoverFactorInvariance
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.RomagnoliNaturalExtension
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# General Zero-Dimensional Upper Variational Inequality

Formalization of the general upper variational inequality for average local weighted topological
pressure on arbitrary (not necessarily invertible) zero-dimensional compact metrizable factor
towers under standard Lean axioms, following Section 4 (Theorem 4.9) of Fangzhou Cai, *Local
weighted topological pressure*, `arXiv:2307.08021` (J. Math. Phys. 2024).

## Main declarations

- `Papers.arxiv_2307_08021.local_weighted_variational_upper_zeroDim`: upper variational
  inequality with coefficient `2` on the oscillation error for arbitrary zero-dimensional compact
  metrizable factor towers, proved via the single-scale Frostman step bound, Proposition 2.6
  (`avgLocalWeightedPressure_iterate`), Cesàro averaging along factorial multiples, and clopen
  static-entropy approximation.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.08021`):
- Lines 515–641 (Theorem 4.9, zero-dimensional general case):
  `local_weighted_variational_upper_zeroDim`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_08021

open Dynamics Filter Finset Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Topology symmDiff

/-! ### Part 1: Non-Invertible Zero-Dimensional `openCoverMeasureEntropy` Bound -/

private lemma zeroDim_exists_invariant_openCoverMeasureEntropy {m : ℕ}
    {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    [MetrizableSpace (X 0)] [MeasurableSpace (X 0)] [BorelSpace (X 0)]
    [TotallyDisconnectedSpace (X 0)] [Nonempty (X 0)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (hτ : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    (𝒰 : ∀ i, Set (Set (X i))) (h𝒰_fin : ∀ i, (𝒰 i).Finite)
    (h𝒰_cov : ∀ i, IsOpenCover Set.univ (𝒰 i)) (f : C(X 0, ℝ))
    {h₀ : ℝ} (hP : avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f = (h₀ : EReal)) :
    ∃ μ : Measure (X 0), IsProbabilityMeasure μ ∧ MeasurePreserving (T 0) μ μ ∧
      h₀ - 2 * coverOscillation (tailCoverJoin τ 𝒰 0) f - ∫ x, f x ∂μ ≤
        ∑ i : Fin (m + 1), a i * openCoverMeasureEntropy (T 0) μ (tailCoverJoin τ 𝒰 i) := by
  classical
  have : PolishSpace (X 0) :=
    let _ : PseudoMetricSpace (X 0) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X 0)
    let _ : MetricSpace (X 0) := MetricSpace.ofT0PseudoMetricSpace (X 0)
    inferInstance
  have hT₀_cont : Continuous (T 0) := hτ.continuous_map 0
  let c_shift : ℝ := max 0 (1 - h₀)
  let f' : C(X 0, ℝ) := ⟨fun x ↦ f x + c_shift, f.continuous.add continuous_const⟩
  let h : ℝ := h₀ + c_shift
  have hh_ge1 : 1 ≤ h := by dsimp only [h, c_shift]; linarith [le_max_right 0 (1 - h₀)]
  have hh_pos : 0 < h := zero_lt_one.trans_le hh_ge1
  have hP_f' : avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f' = (h : EReal) := by
    have hshift := avgLocalWeightedPressure_add_const (T 0) τ ha 𝒰 Set.univ f c_shift
    rwa [hP, ← EReal.coe_add] at hshift
  let 𝒱 : Fin (m + 1) → Set (Set (X 0)) := fun i ↦ tailCoverJoin τ 𝒰 i
  have h𝒱_fin (i : Fin (m + 1)) : (𝒱 i).Finite := finite_tailCoverJoin τ h𝒰_fin i
  have h𝒱_cov (i : Fin (m + 1)) : IsOpenCover Set.univ (𝒱 i) :=
    isOpenCover_tailCoverJoin hτ h𝒰_cov i
  let d : Fin (m + 1) → ℕ := fun i ↦ (h𝒱_fin i).toFinset.card
  let enumV (i : Fin (m + 1)) : Fin (d i) ≃ (h𝒱_fin i).toFinset :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let U_idx (i : Fin (m + 1)) (r : Fin (d i)) : Set (X 0) := (enumV i r).1
  have hU_open (i : Fin (m + 1)) (r : Fin (d i)) : IsOpen (U_idx i r) :=
    (h𝒱_cov i).isOpen ((h𝒱_fin i).mem_toFinset.mp (enumV i r).2)
  have hU_cov (i : Fin (m + 1)) : (⋃ r, U_idx i r) = Set.univ := by
    refine Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦ ?_
    obtain ⟨E, hE, hxE⟩ := Set.mem_sUnion.mp ((h𝒱_cov i).isSetCover (Set.mem_univ x))
    refine Set.mem_iUnion.mpr ⟨(enumV i).symm ⟨E, (h𝒱_fin i).mem_toFinset.mpr hE⟩, ?_⟩
    dsimp only [U_idx]; simp [hxE]
  have hU_range (i : Fin (m + 1)) : Set.range (U_idx i) = 𝒱 i := by
    ext E; simp only [Set.mem_range, U_idx]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (h𝒱_fin i).mem_toFinset.mp (enumV i r).2,
      fun hE ↦ ⟨(enumV i).symm ⟨E, (h𝒱_fin i).mem_toFinset.mpr hE⟩, by simp⟩⟩
  have hβ_ne (i : Fin (m + 1)) : Nonempty (ClopenCoverPart (U_idx i)) :=
    nonempty_clopenCoverPart (hU_open i) (hU_cov i)
  let w_f : ℝ := coverOscillation (𝒱 0) f'
  let A_sum : ℝ := ∑ i : Fin (m + 1), a i
  have ha_nn : ∀ i : Fin (m + 1), 0 ≤ a i := (isValidWeights_iff.mp ha).2
  have hAsum_pos : 0 < A_sum :=
    lt_of_lt_of_le (isValidWeights_iff.mp ha).1
      (Finset.single_le_sum (fun i _ ↦ ha_nn i) (Finset.mem_univ 0))
  let Mset (l : ℕ) : Set (ProbabilityMeasure (X 0)) :=
    {μ | MeasurePreserving (T 0) (μ : Measure (X 0)) (μ : Measure (X 0)) ∧
      ∀ β : ∀ i : Fin (m + 1), ClopenCoverPart (U_idx i),
        (l : ℝ) * (h - 2 * w_f - ∫ x, f' x ∂(μ : Measure (X 0))) - 1 -
            ((m + 1 : ℕ) : ℝ) * A_sum * Real.log 2 ≤
          ∑ i : Fin (m + 1), a i *
            partitionEntropy (μ : Measure (X 0))
              ((β i).toFinpartition.dynamicalRefinement (T 0) l)}
  have hMset_nonempty (l : ℕ) (hl : 1 ≤ l) : (Mset l).Nonempty := by
    have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
    let s : ℝ := max 0 (h - 1 / (2 * (l : ℝ)))
    have hs_ge : h - 1 / (2 * (l : ℝ)) ≤ s := le_max_right 0 _
    have hs_lt : s < h := max_lt hh_pos
      (by linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < 2 * l)])
    have hmeas_top : avgLocalWeightedPressureMeasure (T 0) τ a 𝒰 Set.univ s f' = ⊤ := by
      have hlt_er : (s : EReal) < avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f' := by
        rw [hP_f']; exact EReal.coe_lt_coe_iff.mpr hs_lt
      rw [avgLocalWeightedPressure_eq_sSup] at hlt_er
      obtain ⟨s', hss', hs'_top⟩ : ∃ s' : ℝ, s < s' ∧
          avgLocalWeightedPressureMeasure (T 0) τ a 𝒰 Set.univ s' f' = ⊤ := by
        by_contra hno; push Not at hno
        refine not_le_of_gt hlt_er (sSup_le ?_)
        rintro _ ⟨s', rfl, hs'⟩
        rw [EReal.coe_le_coe_iff]; by_contra hgt; push Not at hgt; exact hno s' hgt hs'
      refine top_le_iff.mp (hs'_top ▸ ?_)
      rw [avgLocalWeightedPressureMeasure_def, avgLocalWeightedPressureMeasure_def]
      refine iSup_mono fun N ↦ ?_
      rw [avgLocalWeightedPressurePremeasure_def, avgLocalWeightedPressurePremeasure_def,
        avgLocalWeightedPressureFnPremeasure_def, avgLocalWeightedPressureFnPremeasure_def]
      refine iInf_mono fun c ↦ iInf_mono' fun hc ↦ ⟨hc, tsum_le_tsum fun j ↦ ?_⟩
      cases cj : c j with
      | none => simp
      | some p =>
        simp only [Option.elim]
        exact mul_le_mul_right (weightedTermCost_anti_exp (T 0) (a 0) hss'.le _ _ _) _
    rw [avgLocalWeightedPressureMeasure_def] at hmeas_top
    obtain ⟨M_idx, hM_gt1⟩ : ∃ M_idx : ℕ,
        1 < avgLocalWeightedPressurePremeasure (T 0) τ a 𝒰 Set.univ s (M_idx + 1) f' := by
      by_contra hno; push Not at hno
      have hle1 : (⨆ M_idx : ℕ,
          avgLocalWeightedPressurePremeasure (T 0) τ a 𝒰 Set.univ s (M_idx + 1) f') ≤ 1 :=
        iSup_le hno
      rw [hmeas_top] at hle1; exact not_le_of_gt ENNReal.one_lt_top hle1
    obtain ⟨ν, _, hν_frost⟩ := local_dynamical_frostman T τ hτ a 𝒰 h𝒰_fin h𝒰_cov f' s
      (M_idx + 1) (zero_lt_one.trans hM_gt1)
    exact zeroDim_frostman_step_bound T τ hτ ha 𝒰 f' U_idx
      (fun i r ↦ ⟨U_idx i r, by
        change U_idx i r ∈ 𝒱 i; rw [← hU_range i]; exact Set.mem_range_self r, Subset.rfl⟩)
      hβ_ne (le_max_left 1 (Finset.univ.sup d))
      (fun i ↦ (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right 1 _))
      hl (Nat.succ_pos M_idx) hs_ge ν hν_frost hM_gt1
  have hMset_closed (l : ℕ) : IsClosed (Mset l) := by
    have heq : Mset l = {μ : ProbabilityMeasure (X 0) |
        MeasurePreserving (T 0) (μ : Measure (X 0)) (μ : Measure (X 0))} ∩
        ⋂ β : ∀ i : Fin (m + 1), ClopenCoverPart (U_idx i),
          {μ : ProbabilityMeasure (X 0) |
            (l : ℝ) * (h - 2 * w_f - ∫ x, f' x ∂(μ : Measure (X 0))) - 1 -
                ((m + 1 : ℕ) : ℝ) * A_sum * Real.log 2 ≤
              ∑ i : Fin (m + 1), a i *
                partitionEntropy (μ : Measure (X 0))
                  ((β i).toFinpartition.dynamicalRefinement (T 0) l)} := by
      ext μ; simp [Mset]
    rw [heq]
    refine (isClosed_measurePreserving hT₀_cont).inter (isClosed_iInter fun β ↦ isClosed_le ?_ ?_)
    · exact (((continuous_const.sub
          (ProbabilityMeasure.continuous_integral_continuousMap f')).const_mul
        (l : ℝ)).sub continuous_const).sub continuous_const
    · suffices ∀ s : Finset (Fin (m + 1)), Continuous fun μ : ProbabilityMeasure (X 0) ↦
          ∑ i ∈ s, a i * partitionEntropy (μ : Measure (X 0))
            ((β i).toFinpartition.dynamicalRefinement (T 0) l) from this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert i s his ih =>
        simp_rw [Finset.sum_insert his]
        exact (continuous_const.mul (continuous_partitionEntropy_of_clopen
          (isClopen_mem_dynamicalRefinement hT₀_cont (β i).clopen_parts l))).add ih
  have hMset_mul {l₁ l₂ : ℕ} (_hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) : Mset (l₁ * l₂) ⊆ Mset l₁ := by
    rintro μ ⟨hmp, hbound⟩
    refine ⟨hmp, fun β ↦ ?_⟩
    have hl₂_pos : (0 : ℝ) < l₂ := Nat.cast_pos.mpr hl₂
    have hsub_i (i : Fin (m + 1)) :
        partitionEntropy (μ : Measure (X 0))
            ((β i).toFinpartition.dynamicalRefinement (T 0) (l₁ * l₂)) ≤
          (l₂ : ℝ) * partitionEntropy (μ : Measure (X 0))
            ((β i).toFinpartition.dynamicalRefinement (T 0) l₁) := by
      have hsub := hmp.subadditive_partitionEntropy (β i).measurableSet_parts
      have hmul_rec (k : ℕ) :
          partitionEntropy (μ : Measure (X 0))
            ((β i).toFinpartition.dynamicalRefinement (T 0) (k * l₁)) ≤
            (k : ℝ) * partitionEntropy (μ : Measure (X 0))
              ((β i).toFinpartition.dynamicalRefinement (T 0) l₁) := by
        induction k with
        | zero => simp [Finpartition.dynamicalRefinement_zero, partitionEntropy_top]
        | succ k ih => rw [Nat.succ_mul]; have := hsub (k * l₁) l₁; push_cast; linarith
      simpa [Nat.mul_comm l₁ l₂] using hmul_rec l₂
    have hC_nn : 0 ≤ 1 + ((m + 1 : ℕ) : ℝ) * A_sum * Real.log 2 := by
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); positivity
    have hl₂_ge1 : (1 : ℝ) ≤ l₂ := by exact_mod_cast hl₂
    have h1 := hbound β; push_cast at h1
    have h2 : ∑ i : Fin (m + 1), a i *
        partitionEntropy (μ : Measure (X 0))
          ((β i).toFinpartition.dynamicalRefinement (T 0) (l₁ * l₂)) ≤
        (l₂ : ℝ) * ∑ i : Fin (m + 1), a i *
          partitionEntropy (μ : Measure (X 0))
            ((β i).toFinpartition.dynamicalRefinement (T 0) l₁) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have := mul_le_mul_of_nonneg_left (hsub_i i) (ha_nn i); linarith
    have hmul_rhs : 1 + ((m + 1 : ℕ) : ℝ) * A_sum * Real.log 2 ≤
        (l₂ : ℝ) * (1 + ((m + 1 : ℕ) : ℝ) * A_sum * Real.log 2) :=
      le_mul_of_one_le_left hC_nn hl₂_ge1
    have hmul_lhs : (l₂ : ℝ) * ((l₁ : ℝ) * (h - 2 * w_f - ∫ x, f' x ∂(μ : Measure (X 0))) - 1 -
        ((m + 1 : ℕ) : ℝ) * A_sum * Real.log 2) ≤
        (l₁ : ℝ) * (l₂ : ℝ) * (h - 2 * w_f - ∫ x, f' x ∂(μ : Measure (X 0))) - 1 -
          ((m + 1 : ℕ) : ℝ) * A_sum * Real.log 2 := by
      have hring : (l₂ : ℝ) * ((l₁ : ℝ) * (h - 2 * w_f - ∫ x, f' x ∂(μ : Measure (X 0))) - 1 -
          ((m + 1 : ℕ) : ℝ) * A_sum * Real.log 2) =
          (l₁ : ℝ) * (l₂ : ℝ) * (h - 2 * w_f - ∫ x, f' x ∂(μ : Measure (X 0))) -
            (l₂ : ℝ) * (1 + ((m + 1 : ℕ) : ℝ) * A_sum * Real.log 2) := by ring
      linarith
    push_cast at hmul_lhs ⊢
    exact (mul_le_mul_iff_of_pos_left hl₂_pos).mp (hmul_lhs.trans (h1.trans h2))
  obtain ⟨μ, hμ_all⟩ : ∃ μ : ProbabilityMeasure (X 0), ∀ l : ℕ, μ ∈ Mset (l + 1) := by
    by_contra hno
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun l : ℕ ↦ (Mset (l + 1))ᶜ)
      (fun l ↦ (hMset_closed (l + 1)).isOpen_compl)
      (fun μ _ ↦ by simp only [Set.mem_iUnion, Set.mem_compl_iff]; push Not at hno; exact hno μ)
    let L : ℕ := ∏ l ∈ S, (l + 1)
    have hL1 : 1 ≤ L := Finset.one_le_prod fun l _ ↦ Nat.succ_pos l
    obtain ⟨μL, hμL⟩ := hMset_nonempty L hL1
    have hnot := hS (Set.mem_univ μL); simp only [Set.mem_iUnion, Set.mem_compl_iff] at hnot
    obtain ⟨l, hlS, hl_not⟩ := hnot
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j : ℕ ↦ j + 1) hlS
    have hk1 : 1 ≤ k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [mul_zero] at hk; exact absurd hk (by omega)
      · exact Nat.pos_of_ne_zero hk0
    exact hl_not (hMset_mul (Nat.succ_pos l) hk1 (hk ▸ hμL))
  let μ₀ : Measure (X 0) := (μ : Measure (X 0))
  have hμ_mp : MeasurePreserving (T 0) μ₀ μ₀ := (hμ_all 0).1
  suffices hshift_bd : h - 2 * w_f - ∫ x, f' x ∂μ₀ ≤
      ∑ i : Fin (m + 1), a i * openCoverMeasureEntropy (T 0) μ₀ (𝒱 i) by
    refine ⟨μ₀, inferInstance, hμ_mp, ?_⟩
    have hf'_coe : (f' : X 0 → ℝ) = fun x ↦ f x + c_shift := rfl
    have hosc : w_f = coverOscillation (𝒱 0) f := by
      dsimp only [w_f]; rw [hf'_coe, coverOscillation_add_const]
    have hint : ∫ x, f' x ∂μ₀ = (∫ x, f x ∂μ₀) + c_shift := by
      rw [hf'_coe, integral_add (f.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace f)) (integrable_const c_shift),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp only [h] at hshift_bd; rw [hosc, hint] at hshift_bd; linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ := ε / (((m + 1 : ℕ) : ℝ) * (A_sum + 1))
  have hδ_pos : 0 < δ := by positivity
  have hex_β (i : Fin (m + 1)) : ∃ β : ClopenCoverPart (U_idx i),
      dynamicalPartitionEntropy (T 0) μ₀ β.toFinpartition ≤
        openCoverMeasureEntropy (T 0) μ₀ (𝒱 i) + δ := by
    rw [← hU_range i, openCoverMeasureEntropy_eq_iInf_clopen hμ_mp (hU_open i) (hU_cov i)]
    obtain ⟨β₀⟩ := hβ_ne i
    have hne : {v : ℝ | ∃ (A : Fin (d i) → Set (X 0)) (hdisj : Pairwise (Disjoint on A))
        (huniv : (⋃ r, A r) = Set.univ), (∀ r, IsClopen (A r)) ∧ (∀ r, A r ⊆ U_idx i r) ∧
          v = dynamicalPartitionEntropy (T 0) μ₀ (indexedFinpartition A hdisj huniv)}.Nonempty :=
      ⟨_, β₀.sets, β₀.disj, β₀.univ, β₀.clopen, β₀.sub, rfl⟩
    obtain ⟨v, ⟨A, hdisj, huniv, hcl, hsub, rfl⟩, hv⟩ :=
      exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hδ_pos)
    refine ⟨⟨A, hdisj, huniv, hcl, hsub⟩, ?_⟩
    rw [ClopenCoverPart.toFinpartition_def]; exact hv.le
  choose β hβ_approx using hex_β
  have h_dyn_ent : h - 2 * w_f - ∫ x, f' x ∂μ₀ ≤
      ∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T 0) μ₀ (β i).toFinpartition := by
    have hlim_l : Tendsto (fun l : ℕ ↦
        (h - 2 * w_f - ∫ x, f' x ∂μ₀) -
          (1 + ((m + 1 : ℕ) : ℝ) * A_sum * Real.log 2) / ((l + 1 : ℕ) : ℝ))
        atTop (𝓝 (h - 2 * w_f - ∫ x, f' x ∂μ₀)) := by
      have ht0 := tendsto_const_nhds (x := h - 2 * w_f - ∫ x, f' x ∂μ₀).sub
        ((tendsto_const_nhds (x := 1 + ((m + 1 : ℕ) : ℝ) * A_sum * Real.log 2)).div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      simpa [sub_zero] using ht0
    have hlim_r : Tendsto (fun l : ℕ ↦ ∑ i : Fin (m + 1), a i *
        (partitionEntropy μ₀ ((β i).toFinpartition.dynamicalRefinement (T 0) (l + 1)) /
          ((l + 1 : ℕ) : ℝ)))
        atTop (𝓝 (∑ i : Fin (m + 1), a i *
          dynamicalPartitionEntropy (T 0) μ₀ (β i).toFinpartition)) := by
      suffices ∀ s : Finset (Fin (m + 1)),
          Tendsto (fun l : ℕ ↦ ∑ i ∈ s, a i *
            (partitionEntropy μ₀ ((β i).toFinpartition.dynamicalRefinement (T 0) (l + 1)) /
              ((l + 1 : ℕ) : ℝ)))
            atTop (𝓝 (∑ i ∈ s, a i *
              dynamicalPartitionEntropy (T 0) μ₀ (β i).toFinpartition)) from this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert i s his ih =>
        simp_rw [Finset.sum_insert his]
        exact (tendsto_const_nhds.mul
          ((hμ_mp.tendsto_partitionEntropy_div (β i).measurableSet_parts).comp
            (tendsto_add_atTop_nat 1))).add ih
    refine le_of_tendsto_of_tendsto hlim_l hlim_r (Filter.Eventually.of_forall fun l ↦ ?_)
    have hl1_pos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos l)
    have h1 := div_le_div_of_nonneg_right ((hμ_all l).2 β) hl1_pos.le
    have hrew_l : (((l + 1 : ℕ) : ℝ) * (h - 2 * w_f - ∫ x, f' x ∂μ₀) - 1 -
        ((m + 1 : ℕ) : ℝ) * A_sum * Real.log 2) / ((l + 1 : ℕ) : ℝ) =
        (h - 2 * w_f - ∫ x, f' x ∂μ₀) -
          (1 + ((m + 1 : ℕ) : ℝ) * A_sum * Real.log 2) / ((l + 1 : ℕ) : ℝ) := by
      field_simp [hl1_pos.ne']; ring
    have hrew_r : (∑ i : Fin (m + 1), a i *
        partitionEntropy μ₀ ((β i).toFinpartition.dynamicalRefinement (T 0) (l + 1))) /
        ((l + 1 : ℕ) : ℝ) =
        ∑ i : Fin (m + 1), a i *
          (partitionEntropy μ₀ ((β i).toFinpartition.dynamicalRefinement (T 0) (l + 1)) /
            ((l + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  refine h_dyn_ent.trans ?_
  calc (∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T 0) μ₀ (β i).toFinpartition)
      ≤ ∑ i : Fin (m + 1), a i * (openCoverMeasureEntropy (T 0) μ₀ (𝒱 i) + δ) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hβ_approx i) (ha_nn i)
    _ = (∑ i : Fin (m + 1), a i * openCoverMeasureEntropy (T 0) μ₀ (𝒱 i)) + A_sum * δ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
    _ ≤ (∑ i : Fin (m + 1), a i * openCoverMeasureEntropy (T 0) μ₀ (𝒱 i)) + ε := by
        refine add_le_add_right ?_ _
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have h1 : A_sum * δ ≤ (((m + 1 : ℕ) : ℝ) * (A_sum + 1)) * δ :=
          mul_le_mul_of_nonneg_right (by nlinarith) hδ_pos.le
        have h2 : (((m + 1 : ℕ) : ℝ) * (A_sum + 1)) * δ = ε := by dsimp only [δ]; field_simp
        exact h1.trans_eq h2

/-! ### Part 2: Upgrading to Romagnoli Entropy via Proposition 2.6 and Factorial Multiples -/

private lemma isFactorTower_iterate {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i}
    (hτ : IsFactorTower T τ) (M : ℕ) :
    IsFactorTower (fun i ↦ (T i)^[M]) τ := by
  have hunf := isFactorTower_iff.mp hτ
  rw [isFactorTower_iff]
  refine ⟨hunf.1, fun i ↦ (hunf.2.1 i).iterate M,
    fun i ↦ ⟨(hunf.2.2.1 i).1, (hunf.2.2.1 i).2.1, (hunf.2.2.1 i).2.2.iterate_right M⟩,
    fun i j hij ↦ ?_⟩
  obtain ⟨π_ij, hcont, hsurj, hconj, hcomp⟩ := hunf.2.2.2 hij
  exact ⟨π_ij, hcont, hsurj, hconj.iterate_right M, hcomp⟩

private lemma isOpenCover_dynSetCover {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : Continuous T) {𝒰 : Set (Set X)} (h𝒰 : IsOpenCover Set.univ 𝒰) (M : ℕ) :
    IsOpenCover Set.univ (dynSetCover T 𝒰 M) := by
  refine ⟨?_, h𝒰.isSetCover.dynSetCover_univ Set.univ M⟩
  cases M with
  | zero =>
    intro E hE; rw [dynSetCover_zero, Set.mem_singleton_iff] at hE; exact hE ▸ isOpen_univ
  | succ r =>
    rintro _ ⟨A, hA, rfl⟩
    exact isOpen_iInter_of_finite fun k ↦ (h𝒰.isOpen (hA k)).preimage (hT.iterate k.1)

private lemma tailCoverJoin_dynSetCover_eq {m : ℕ} {X : Fin (m + 1) → Type*}
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hτ : ∀ i, Function.Semiconj (τ i) (T 0) (T i))
    (𝒰 : ∀ i, Set (Set (X i))) {M : ℕ} (hM : 1 ≤ M) (i : Fin (m + 1)) :
    tailCoverJoin τ (fun j ↦ dynSetCover (T j) (𝒰 j) M) i =
      dynSetCover (T 0) (tailCoverJoin τ 𝒰 i) M := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hM)
  ext E
  rw [mem_tailCoverJoin_iff, mem_dynSetCover_succ_iff]
  constructor
  · rintro ⟨U, hU, rfl⟩
    have hstep (j : {j : Fin (m + 1) // i ≤ j}) :
        ∃ A : Fin (r + 1) → Set (X j.1), (∀ t, A t ∈ 𝒰 j.1) ∧
          U j = ⋂ t : Fin (r + 1), (T 0)^[t.1] ⁻¹' (τ j.1 ⁻¹' A t) := by
      obtain ⟨E_j, hE_j, hUE⟩ := mem_coverPreimage_iff.mp (hU j)
      obtain ⟨A, hA, rfl⟩ := mem_dynSetCover_succ_iff.mp hE_j
      refine ⟨A, hA, ?_⟩
      rw [← hUE, Set.preimage_iInter]
      refine Set.iInter_congr fun t ↦ ?_
      ext x; simp [(hτ j.1).iterate_right t.1 x]
    choose A hA hUA using hstep
    refine ⟨fun t ↦ ⋂ j : {j : Fin (m + 1) // i ≤ j}, τ j.1 ⁻¹' A j t,
      fun t ↦ mem_tailCoverJoin_iff.mpr ⟨fun j ↦ τ j.1 ⁻¹' A j t,
        fun j ↦ mem_coverPreimage_iff.mpr ⟨A j t, hA j t, rfl⟩, rfl⟩, ?_⟩
    calc (⋂ j : {j : Fin (m + 1) // i ≤ j}, U j)
        = ⋂ j : {j : Fin (m + 1) // i ≤ j}, ⋂ t : Fin (r + 1),
            (T 0)^[t.1] ⁻¹' (τ j.1 ⁻¹' A j t) := Set.iInter_congr hUA
      _ = ⋂ t : Fin (r + 1), ⋂ j : {j : Fin (m + 1) // i ≤ j},
            (T 0)^[t.1] ⁻¹' (τ j.1 ⁻¹' A j t) := Set.iInter_comm _
      _ = ⋂ t : Fin (r + 1), (T 0)^[t.1] ⁻¹'
            (⋂ j : {j : Fin (m + 1) // i ≤ j}, τ j.1 ⁻¹' A j t) :=
          Set.iInter_congr fun _ ↦ (Set.preimage_iInter).symm
  · rintro ⟨V, hV, rfl⟩
    choose W hW hVW using fun t ↦ mem_tailCoverJoin_iff.mp (hV t)
    choose A hA hAW using fun t (j : {j : Fin (m + 1) // i ≤ j}) ↦ mem_coverPreimage_iff.mp (hW t j)
    refine ⟨fun j ↦ τ j.1 ⁻¹' (⋂ t : Fin (r + 1), (T j.1)^[t.1] ⁻¹' A t j),
      fun j ↦ mem_coverPreimage_iff.mpr ⟨_, mem_dynSetCover_succ_iff.mpr ⟨fun t ↦ A t j,
        fun t ↦ hA t j, rfl⟩, rfl⟩, ?_⟩
    calc (⋂ t : Fin (r + 1), (T 0)^[t.1] ⁻¹' V t)
        = ⋂ t : Fin (r + 1), ⋂ j : {j : Fin (m + 1) // i ≤ j},
            (T 0)^[t.1] ⁻¹' (τ j.1 ⁻¹' A t j) := by
          refine Set.iInter_congr fun t ↦ ?_
          rw [hVW t, Set.preimage_iInter]
          exact Set.iInter_congr fun j ↦ by rw [← hAW t j]
      _ = ⋂ j : {j : Fin (m + 1) // i ≤ j}, ⋂ t : Fin (r + 1),
            (T 0)^[t.1] ⁻¹' (τ j.1 ⁻¹' A t j) := Set.iInter_comm _
      _ = ⋂ j : {j : Fin (m + 1) // i ≤ j},
            τ j.1 ⁻¹' (⋂ t : Fin (r + 1), (T j.1)^[t.1] ⁻¹' A t j) := by
          refine Set.iInter_congr fun j ↦ ?_
          rw [Set.preimage_iInter]
          exact Set.iInter_congr fun t ↦ by ext x; simp [(hτ j.1).iterate_right t.1 x]

private lemma coverOscillation_dynSetCover_birkhoffSum_le {X₀ : Type*} [TopologicalSpace X₀]
    [CompactSpace X₀] (T₀ : X₀ → X₀) (𝒱 : Set (Set X₀)) (f : C(X₀, ℝ)) {M : ℕ} (hM : 1 ≤ M) :
    coverOscillation (dynSetCover T₀ 𝒱 M) (birkhoffSum T₀ f M) ≤
      (M : ℝ) * coverOscillation 𝒱 f := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hM)
  have hbdd_V : BddAbove {v : ℝ | ∃ U ∈ 𝒱, ∃ x ∈ U, ∃ y ∈ U, v = |f x - f y|} :=
    ⟨2 * ‖f‖, by
      rintro _ ⟨_, _, x, _, y, _, rfl⟩; rw [← Real.norm_eq_abs]
      linarith [norm_sub_le (f x) (f y), f.norm_coe_le_norm x, f.norm_coe_le_norm y]⟩
  rw [coverOscillation_def]
  let S := {v : ℝ | ∃ E ∈ dynSetCover T₀ 𝒱 (r + 1),
    ∃ x ∈ E, ∃ y ∈ E, v = |birkhoffSum T₀ f (r + 1) x - birkhoffSum T₀ f (r + 1) y|}
  rcases S.eq_empty_or_nonempty with hS | hS
  · change sSup S ≤ _; rw [hS, Real.sSup_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (coverOscillation_nonneg _ _)
  · refine csSup_le hS ?_
    rintro _ ⟨E, hE, x, hxE, y, hyE, rfl⟩
    obtain ⟨V, hV, rfl⟩ := mem_dynSetCover_succ_iff.mp hE
    change |(∑ k ∈ Finset.range (r + 1), f (T₀^[k] x)) -
      ∑ k ∈ Finset.range (r + 1), f (T₀^[k] y)| ≤ _
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ coverOscillation 𝒱 f) fun k hk ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hk_lt : k < r + 1 := Finset.mem_range.mp hk
    rw [coverOscillation_def]
    exact le_csSup hbdd_V ⟨V ⟨k, hk_lt⟩, hV ⟨k, hk_lt⟩,
      T₀^[k] x, Set.mem_iInter.mp hxE ⟨k, hk_lt⟩,
      T₀^[k] y, Set.mem_iInter.mp hyE ⟨k, hk_lt⟩, rfl⟩

private lemma measurePreserving_cesaroMeasure_of_iterate {X : Type*} [MeasurableSpace X]
    {T : X → X} (hT : Measurable T) {ν : Measure X} {M : ℕ} (hM : 1 ≤ M)
    (hν : MeasurePreserving (T^[M]) ν ν) :
    MeasurePreserving T (cesaroMeasure T ν 0 M) (cesaroMeasure T ν 0 M) := by
  refine ⟨hT, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hT hA, cesaroMeasure_apply, cesaroMeasure_apply,
    zero_add, Nat.Ico_zero_eq_range]
  congr 1
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hM)
  have hstep (k : ℕ) : (ν.map (T^[k])) (T ⁻¹' A) = (ν.map (T^[k + 1])) A := by
    rw [Measure.map_apply (hT.iterate k) (hT hA), Measure.map_apply (hT.iterate (k + 1)) hA,
      ← Set.preimage_comp, ← Function.iterate_succ']
  simp_rw [hstep]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  congr 1
  rw [Function.iterate_zero, Measure.map_id, Measure.map_apply (hT.iterate (m' + 1)) hA]
  exact hν.measure_preimage hA.nullMeasurableSet

private lemma integral_birkhoffSum_eq_mul_cesaroMeasure {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT_cont : Continuous T)
    (ν : Measure X) [IsProbabilityMeasure ν] {M : ℕ} (hM : 1 ≤ M) (f : C(X, ℝ)) :
    (∫ x, birkhoffSum T f M x ∂ν) = (M : ℝ) * ∫ x, f x ∂(cesaroMeasure T ν 0 M) := by
  have hint_it (k : ℕ) : Integrable (fun x ↦ f (T^[k] x)) ν :=
    (f.continuous.comp (hT_cont.iterate k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbirk_int (k : ℕ) : Integrable (birkhoffSum T f k) ν := by
    induction k with
    | zero => simp [birkhoffSum_zero]
    | succ k ih => rw [birkhoffSum_succ]; exact ih.add (hint_it k)
  have hbirk_sum (k : ℕ) :
      (∫ x, birkhoffSum T f k x ∂ν) = ∑ t ∈ Finset.range k, ∫ x, f (T^[t] x) ∂ν := by
    induction k with
    | zero => simp [birkhoffSum_zero]
    | succ k ih =>
      rw [birkhoffSum_succ]; simp only [Pi.add_apply, Function.comp_apply]
      rw [integral_add (hbirk_int k) (hint_it k), ih, Finset.sum_range_succ]
  rw [cesaroMeasure_def, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_natCast, smul_eq_mul, zero_add, Nat.Ico_zero_eq_range]
  have hsum_meas : ∀ s : Finset ℕ, Integrable f (∑ i ∈ s, ν.map (T^[i])) ∧
      ∫ x, f x ∂(∑ i ∈ s, ν.map (T^[i])) = ∑ i ∈ s, ∫ x, f (T^[i] x) ∂ν := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      have : IsFiniteMeasure (∑ i ∈ s, ν.map (T^[i])) := ⟨by simp⟩
      have hk_int : Integrable f (ν.map (T^[k])) :=
        (integrable_map_measure f.continuous.aestronglyMeasurable
          (hT_cont.iterate k).measurable.aemeasurable).mpr (hint_it k)
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact ⟨integrable_add_measure.mpr ⟨hk_int, ih.1⟩,
        by rw [integral_add_measure hk_int ih.1, ih.2,
          integral_map (hT_cont.iterate k).measurable.aemeasurable
            f.continuous.aestronglyMeasurable]⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [(hsum_meas (Finset.range M)).2, ← mul_assoc, mul_one_div_cancel hM_pos.ne', one_mul,
    hbirk_sum]

private lemma finpartition_preimage_refines_coverPreimage' {Y Z : Type*} {φ : Y → Z}
    {ξ : Finpartition (Set.univ : Set Z)} {𝒱 : Set (Set Z)}
    (href : IsCoverRefinement (ξ.parts : Set (Set Z)) 𝒱) :
    IsCoverRefinement ((ξ.preimage φ).parts : Set (Set Y)) (coverPreimage φ 𝒱) := fun _ hC ↦ by
  obtain ⟨_, A, hA, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hC
  obtain ⟨U, hU, hAU⟩ := href A hA; exact ⟨φ ⁻¹' U, ⟨U, hU, rfl⟩, Set.preimage_mono hAU⟩

private lemma finpartition_inf_refines_dynSetCover_add' {X : Type*} {f : X → X} {𝒰 : Set (Set X)}
    {m n : ℕ} {ξ₁ ξ₂ : Finpartition (Set.univ : Set X)}
    (h₁ : IsCoverRefinement (ξ₁.parts : Set (Set X)) (dynSetCover f 𝒰 m))
    (h₂ : IsCoverRefinement (ξ₂.parts : Set (Set X))
      (coverPreimage (f^[m]) (dynSetCover f 𝒰 n))) :
    IsCoverRefinement ((ξ₁ ⊓ ξ₂).parts : Set (Set X)) (dynSetCover f 𝒰 (m + n)) := by
  cases m with
  | zero =>
    rw [zero_add]; intro C hC
    obtain ⟨B, hB, hCB⟩ := (inf_le_right : ξ₁ ⊓ ξ₂ ≤ ξ₂) hC
    obtain ⟨_, ⟨E, hE, rfl⟩, hBE⟩ := h₂ B hB
    exact ⟨E, hE, hCB.trans (by simpa using hBE)⟩
  | succ m =>
    cases n with
    | zero =>
      rw [add_zero]; intro C hC
      obtain ⟨A, hA, hCA⟩ := (inf_le_left : ξ₁ ⊓ ξ₂ ≤ ξ₁) hC
      obtain ⟨E, hE, hAE⟩ := h₁ A hA; exact ⟨E, hE, hCA.trans hAE⟩
    | succ n =>
      intro C hC
      obtain ⟨A, hA, hCA⟩ := (inf_le_left : ξ₁ ⊓ ξ₂ ≤ ξ₁) hC
      obtain ⟨B, hB, hCB⟩ := (inf_le_right : ξ₁ ⊓ ξ₂ ≤ ξ₂) hC
      obtain ⟨E₁, hE₁, hAE₁⟩ := h₁ A hA
      obtain ⟨_, ⟨E₂, hE₂, rfl⟩, hBE₂⟩ := h₂ B hB
      obtain ⟨U, hU, rfl⟩ := mem_dynSetCover_succ_iff.mp hE₁
      obtain ⟨V, hV, rfl⟩ := mem_dynSetCover_succ_iff.mp hE₂
      let W : Fin (m + 1 + n + 1) → Set X := fun k ↦
        if hk : k.1 < m + 1 then U ⟨k.1, hk⟩ else V ⟨k.1 - (m + 1), by omega⟩
      refine ⟨⋂ k : Fin (m + 1 + n + 1), f^[k.1] ⁻¹' W k,
        mem_dynSetCover_succ_iff.mpr ⟨W, fun k ↦ by dsimp only [W]; split_ifs <;> simp [hU, hV],
          rfl⟩, fun x hxC ↦ Set.mem_iInter.mpr fun k ↦ ?_⟩
      dsimp only [W]; split_ifs with hk
      · exact Set.mem_iInter.mp (hAE₁ (hCA hxC)) ⟨k.1, hk⟩
      · have hxB := Set.mem_iInter.mp (hBE₂ (hCB hxC)) ⟨k.1 - (m + 1), by omega⟩
        simp only [Set.mem_preimage, ← Function.iterate_add_apply] at hxB ⊢
        rwa [Nat.sub_add_cancel (Nat.le_of_not_lt hk)] at hxB

private lemma partitionEntropy_dynamicalRefinement_le_sum_map {X : Type*} [MeasurableSpace X]
    {S : X → X} (hS : Measurable S) {γ : Finpartition (Set.univ : Set X)}
    (hγ : ∀ C ∈ γ.parts, MeasurableSet C) :
    ∀ (r : ℕ) (σ : Measure X) [IsProbabilityMeasure σ],
      partitionEntropy σ (γ.dynamicalRefinement S r) ≤
        ∑ b ∈ Finset.range r, partitionEntropy (σ.map (S^[b])) γ
  | 0, _, _ => by simp [Finpartition.dynamicalRefinement_zero, partitionEntropy_top]
  | r + 1, σ, _ => by
      have hprob : IsProbabilityMeasure (σ.map (S^[r])) :=
        ⟨by rw [Measure.map_apply (hS.iterate r) .univ, Set.preimage_univ, measure_univ]⟩
      have hmp : MeasurePreserving (S^[r]) σ (σ.map (S^[r])) := ⟨hS.iterate r, rfl⟩
      rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one,
        Finset.sum_range_succ]
      have hsub := partitionEntropy_inf_le_add (μ := σ)
        (fun _ ↦ γ.measurableSet_of_mem_dynamicalRefinement hγ hS r)
        (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hγ (hS.iterate r))
      rw [hmp.partitionEntropy_preimage hγ] at hsub
      exact hsub.trans (add_le_add
        (partitionEntropy_dynamicalRefinement_le_sum_map hS hγ r σ) le_rfl)

private lemma partitionEntropy_dynamicalRefinement_le_mul_log_card {X : Type*} [MeasurableSpace X]
    {T : X → X} (hT : Measurable T) {α : Finpartition (Set.univ : Set X)}
    (hα : ∀ C ∈ α.parts, MeasurableSet C) {B : ℕ} (hcard : α.parts.card ≤ B) (r : ℕ)
    (σ : Measure X) [IsProbabilityMeasure σ] :
    partitionEntropy σ (α.dynamicalRefinement T r) ≤ (r : ℝ) * Real.log (B : ℝ) := by
  refine (partitionEntropy_dynamicalRefinement_le_sum_map hT hα r σ).trans ?_
  have huniv : (Set.univ : Set X) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := σ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hpos_card : (0 : ℝ) < α.parts.card := Nat.cast_pos.mpr (α.parts_nonempty huniv).card_pos
  refine (Finset.sum_le_sum (g := fun _ ↦ Real.log (B : ℝ)) fun b _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hprob : IsProbabilityMeasure (σ.map (T^[b])) :=
    ⟨by rw [Measure.map_apply (hT.iterate b) .univ, Set.preimage_univ, measure_univ]⟩
  exact (partitionEntropy_le_log_card (μ := σ.map (T^[b])) hα).trans
    (Real.log_le_log hpos_card (Nat.cast_le.mpr hcard))

private lemma openCoverMeasureEntropy_iterate_div_le_cesaro {X : Type*} [MeasurableSpace X]
    {T : X → X} (hT : Measurable T) (ν : Measure X) [IsProbabilityMeasure ν]
    {𝒱 : Set (Set X)} {β₀ : Finpartition (Set.univ : Set X)}
    (hβ₀_meas : ∀ C ∈ β₀.parts, MeasurableSet C)
    (hβ₀_ref : IsCoverRefinement (β₀.parts : Set (Set X)) 𝒱)
    {B : ℕ} (hB_card : β₀.parts.card ≤ B) {L q : ℕ} (hL : 1 ≤ L) (hq : 1 ≤ q)
    {γ : Finpartition (Set.univ : Set X)} (hγ_meas : ∀ C ∈ γ.parts, MeasurableSet C)
    (hγ_ref : IsCoverRefinement (γ.parts : Set (Set X)) (dynSetCover T 𝒱 L)) :
    openCoverMeasureEntropy (T^[q * L]) ν (dynSetCover T 𝒱 (q * L)) / ((q * L : ℕ) : ℝ) ≤
      partitionEntropy (cesaroMeasure T ν 0 (q * L)) γ / (L : ℝ) +
        ((L : ℝ) * Real.log (B : ℝ)) / ((q * L : ℕ) : ℝ) := by
  let M := q * L
  have hM : 1 ≤ M := Nat.mul_pos hq hL
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hβ₀_dyn_ref (r : ℕ) :
      IsCoverRefinement ((β₀.dynamicalRefinement T r).parts : Set (Set X)) (dynSetCover T 𝒱 r) := by
    simpa [Nat.mul_one, dynSetCover_one, Function.iterate_one] using
      dynamicalRefinement_iterate_refines_dynSetCover_mul (f := T) (𝒰 := 𝒱) (k := 1)
        (by simpa [dynSetCover_one] using hβ₀_ref) r
  have hres_bound (s : ℕ) (hs : s < L) :
      openCoverMeasureEntropy (T^[M]) ν (dynSetCover T 𝒱 M) ≤
        (L : ℝ) * Real.log (B : ℝ) +
          ∑ b ∈ Finset.range (q - 1), partitionEntropy (ν.map (T^[L * b + s])) γ := by
    let P₁ := β₀.dynamicalRefinement T s
    let P₂ := (γ.dynamicalRefinement (T^[L]) (q - 1)).preimage (T^[s])
    let P₃ := (β₀.dynamicalRefinement T (L - s)).preimage (T^[s + (q - 1) * L])
    let ξ := (P₁ ⊓ P₂) ⊓ P₃
    have hP₁_meas : ∀ C ∈ P₁.parts, MeasurableSet C :=
      fun _ ↦ β₀.measurableSet_of_mem_dynamicalRefinement hβ₀_meas hT s
    have hP₂_meas : ∀ C ∈ P₂.parts, MeasurableSet C := fun _ ↦
      Finpartition.measurableSet_of_mem_preimage
        (fun _ ↦ γ.measurableSet_of_mem_dynamicalRefinement hγ_meas (hT.iterate L) (q - 1))
        (hT.iterate s)
    have hP₃_meas : ∀ C ∈ P₃.parts, MeasurableSet C := fun _ ↦
      Finpartition.measurableSet_of_mem_preimage
        (fun _ ↦ β₀.measurableSet_of_mem_dynamicalRefinement hβ₀_meas hT (L - s))
        (hT.iterate (s + (q - 1) * L))
    have hP₁₂_meas : ∀ C ∈ (P₁ ⊓ P₂).parts, MeasurableSet C :=
      fun _ ↦ Finpartition.measurableSet_of_mem_inf hP₁_meas hP₂_meas
    have hξ_meas : ∀ C ∈ ξ.parts, MeasurableSet C :=
      fun _ ↦ Finpartition.measurableSet_of_mem_inf hP₁₂_meas hP₃_meas
    have hlen_eq : (s + (q - 1) * L) + (L - s) = M := by
      have h1 : s + (L - s) = L := Nat.add_sub_of_le hs.le
      have h2 : (q - 1) * L + L = q * L := by
        simpa [Nat.succ_eq_add_one, Nat.sub_add_cancel hq] using (Nat.succ_mul (q - 1) L).symm
      dsimp only [M]; omega
    have hξ_ref : IsCoverRefinement (ξ.parts : Set (Set X)) (dynSetCover T 𝒱 M) := by
      rw [← hlen_eq]
      exact finpartition_inf_refines_dynSetCover_add'
        (finpartition_inf_refines_dynSetCover_add' (hβ₀_dyn_ref s)
          (finpartition_preimage_refines_coverPreimage'
            (dynamicalRefinement_iterate_refines_dynSetCover_mul hγ_ref (q - 1))))
        (finpartition_preimage_refines_coverPreimage' (hβ₀_dyn_ref (L - s)))
    have hoc_le_ξ : openCoverMeasureEntropy (T^[M]) ν (dynSetCover T 𝒱 M) ≤
        partitionEntropy ν ξ := by
      refine (openCoverMeasureEntropy_le_dynamicalPartitionEntropy
        (T^[M]) ν hξ_meas hξ_ref).trans ?_
      rw [dynamicalPartitionEntropy_def]
      refine (csInf_le ⟨0, by
        rintro _ ⟨n, _, rfl⟩; exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg n)⟩
        (Set.mem_image_of_mem _ (Set.mem_Ici.mpr (le_rfl : 1 ≤ 1)))).trans_eq ?_
      simp
    have hprob_s : IsProbabilityMeasure (ν.map (T^[s])) :=
      ⟨by rw [Measure.map_apply (hT.iterate s) .univ, Set.preimage_univ, measure_univ]⟩
    have hmp_s : MeasurePreserving (T^[s]) ν (ν.map (T^[s])) := ⟨hT.iterate s, rfl⟩
    have hprob_tail : IsProbabilityMeasure (ν.map (T^[s + (q - 1) * L])) :=
      ⟨by rw [Measure.map_apply (hT.iterate _) .univ, Set.preimage_univ, measure_univ]⟩
    have hmp_tail : MeasurePreserving (T^[s + (q - 1) * L]) ν (ν.map (T^[s + (q - 1) * L])) :=
      ⟨hT.iterate _, rfl⟩
    have hH₁ : partitionEntropy ν P₁ ≤ (s : ℝ) * Real.log (B : ℝ) :=
      partitionEntropy_dynamicalRefinement_le_mul_log_card hT hβ₀_meas hB_card s ν
    have hH₂ : partitionEntropy ν P₂ ≤
        ∑ b ∈ Finset.range (q - 1), partitionEntropy (ν.map (T^[L * b + s])) γ := by
      dsimp only [P₂]
      rw [hmp_s.partitionEntropy_preimage
        (fun _ ↦ γ.measurableSet_of_mem_dynamicalRefinement hγ_meas (hT.iterate L) (q - 1))]
      refine (partitionEntropy_dynamicalRefinement_le_sum_map (hT.iterate L) hγ_meas (q - 1)
        (ν.map (T^[s]))).trans_eq ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Measure.map_map ((hT.iterate L).iterate b) (hT.iterate s), ← Function.iterate_mul,
        ← Function.iterate_add]
    have hH₃ : partitionEntropy ν P₃ ≤ ((L - s : ℕ) : ℝ) * Real.log (B : ℝ) := by
      dsimp only [P₃]
      rw [hmp_tail.partitionEntropy_preimage
        (fun _ ↦ β₀.measurableSet_of_mem_dynamicalRefinement hβ₀_meas hT (L - s))]
      exact partitionEntropy_dynamicalRefinement_le_mul_log_card hT hβ₀_meas hB_card (L - s)
        (ν.map (T^[s + (q - 1) * L]))
    have hξ_sum : partitionEntropy ν ξ ≤
        partitionEntropy ν P₁ + partitionEntropy ν P₂ + partitionEntropy ν P₃ :=
      (partitionEntropy_inf_le_add hP₁₂_meas hP₃_meas).trans
        (add_le_add (partitionEntropy_inf_le_add hP₁_meas hP₂_meas) le_rfl)
    have hLs : (s : ℝ) + ((L - s : ℕ) : ℝ) = (L : ℝ) := by
      rw [Nat.cast_sub hs.le]; ring
    calc openCoverMeasureEntropy (T^[M]) ν (dynSetCover T 𝒱 M)
        ≤ partitionEntropy ν P₁ + partitionEntropy ν P₂ + partitionEntropy ν P₃ :=
          hoc_le_ξ.trans hξ_sum
      _ ≤ (s : ℝ) * Real.log (B : ℝ) +
            (∑ b ∈ Finset.range (q - 1), partitionEntropy (ν.map (T^[L * b + s])) γ) +
            ((L - s : ℕ) : ℝ) * Real.log (B : ℝ) := add_le_add (add_le_add hH₁ hH₂) hH₃
      _ = (L : ℝ) * Real.log (B : ℝ) +
            ∑ b ∈ Finset.range (q - 1), partitionEntropy (ν.map (T^[L * b + s])) γ := by
          linarith [show (s : ℝ) * Real.log (B : ℝ) + ((L - s : ℕ) : ℝ) * Real.log (B : ℝ) =
            ((s : ℝ) + ((L - s : ℕ) : ℝ)) * Real.log (B : ℝ) by ring,
            congrArg (· * Real.log (B : ℝ)) hLs]
  have hsum_L : (L : ℝ) * openCoverMeasureEntropy (T^[M]) ν (dynSetCover T 𝒱 M) ≤
      (L : ℝ) * ((L : ℝ) * Real.log (B : ℝ)) +
        ∑ t ∈ Finset.range M, partitionEntropy (ν.map (T^[t])) γ := by
    calc (L : ℝ) * openCoverMeasureEntropy (T^[M]) ν (dynSetCover T 𝒱 M)
        = ∑ s ∈ Finset.range L, openCoverMeasureEntropy (T^[M]) ν (dynSetCover T 𝒱 M) := by
          simp [nsmul_eq_mul]
      _ ≤ ∑ s ∈ Finset.range L, ((L : ℝ) * Real.log (B : ℝ) +
            ∑ b ∈ Finset.range (q - 1), partitionEntropy (ν.map (T^[L * b + s])) γ) :=
          Finset.sum_le_sum fun s hs ↦ hres_bound s (Finset.mem_range.mp hs)
      _ = (L : ℝ) * ((L : ℝ) * Real.log (B : ℝ)) +
            ∑ s ∈ Finset.range L, ∑ b ∈ Finset.range (q - 1),
              partitionEntropy (ν.map (T^[L * b + s])) γ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (L : ℝ) * ((L : ℝ) * Real.log (B : ℝ)) +
            ∑ t ∈ Finset.range M, partitionEntropy (ν.map (T^[t])) γ := by
          refine add_le_add le_rfl ?_
          rw [Finset.sum_comm, ← Finset.sum_product']
          let emb : ℕ × ℕ → ℕ := fun p ↦ L * p.1 + p.2
          have hinj : Set.InjOn emb ↑(Finset.range (q - 1) ×ˢ Finset.range L) := by
            rintro ⟨b₁, s₁⟩ h₁ ⟨b₂, s₂⟩ h₂ heq
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
            dsimp only [emb] at heq
            have hs_eq : s₁ = s₂ := by
              have hm := congrArg (· % L) heq
              simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt h₁.2, Nat.mod_eq_of_lt h₂.2] using hm
            subst hs_eq
            exact Prod.ext (Nat.mul_left_cancel hL (Nat.add_right_cancel heq)) rfl
          have hsub : (Finset.range (q - 1) ×ˢ Finset.range L).image emb ⊆ Finset.range M := by
            intro t ht
            obtain ⟨⟨b, s⟩, hbs, rfl⟩ := Finset.mem_image.mp ht
            obtain ⟨hb, hs⟩ := Finset.mem_product.mp hbs
            rw [Finset.mem_range] at hb hs ⊢
            have h1 : L * b + s < L * (q - 1) + L :=
              Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left L (Nat.le_of_lt_succ ?_)) hs
            · have h2 : L * (q - 1) + L = q * L := by
                rw [Nat.mul_comm L (q - 1)]
                simpa [Nat.succ_eq_add_one, Nat.sub_add_cancel hq] using
                  (Nat.succ_mul (q - 1) L).symm
              dsimp only [emb, M]; exact h1.trans_eq h2
            · omega
          rw [← Finset.sum_image (f := fun t ↦ partitionEntropy (ν.map (T^[t])) γ) hinj]
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ ?_
          have hpt : IsProbabilityMeasure (ν.map (T^[t])) :=
            ⟨by rw [Measure.map_apply (hT.iterate t) .univ, Set.preimage_univ, measure_univ]⟩
          exact @partitionEntropy_nonneg X _ (ν.map (T^[t])) hpt γ
  have hces := partitionEntropy_cesaroMeasure_ge hT ν 0 hM γ
  rw [zero_add, Nat.Ico_zero_eq_range] at hces
  have hces_mul : (∑ t ∈ Finset.range M, partitionEntropy (ν.map (T^[t])) γ) ≤
      (M : ℝ) * partitionEntropy (cesaroMeasure T ν 0 M) γ := by
    have hm := mul_le_mul_of_nonneg_left hces hM_pos.le
    linarith [show (M : ℝ) * ((1 / (M : ℝ)) *
      ∑ t ∈ Finset.range M, partitionEntropy (ν.map (T^[t])) γ) =
      ∑ t ∈ Finset.range M, partitionEntropy (ν.map (T^[t])) γ by field_simp [hM_pos.ne']]
  have hcomb : (L : ℝ) * openCoverMeasureEntropy (T^[M]) ν (dynSetCover T 𝒱 M) ≤
      (L : ℝ) * ((L : ℝ) * Real.log (B : ℝ)) +
        (M : ℝ) * partitionEntropy (cesaroMeasure T ν 0 M) γ :=
    hsum_L.trans (add_le_add le_rfl hces_mul)
  have hLM_pos : 0 < (L : ℝ) * (M : ℝ) := mul_pos hL_pos hM_pos
  have hdiv := div_le_div_of_nonneg_right hcomb hLM_pos.le
  dsimp only [M] at hdiv ⊢
  linarith [show ((L : ℝ) * openCoverMeasureEntropy (T^[q * L]) ν (dynSetCover T 𝒱 (q * L))) /
      ((L : ℝ) * ((q * L : ℕ) : ℝ)) =
      openCoverMeasureEntropy (T^[q * L]) ν (dynSetCover T 𝒱 (q * L)) / ((q * L : ℕ) : ℝ) by
        field_simp [hL_pos.ne', hM_pos.ne'],
    show ((L : ℝ) * ((L : ℝ) * Real.log (B : ℝ)) +
        ((q * L : ℕ) : ℝ) * partitionEntropy (cesaroMeasure T ν 0 (q * L)) γ) /
      ((L : ℝ) * ((q * L : ℕ) : ℝ)) =
      partitionEntropy (cesaroMeasure T ν 0 (q * L)) γ / (L : ℝ) +
        ((L : ℝ) * Real.log (B : ℝ)) / ((q * L : ℕ) : ℝ) by
        field_simp [hL_pos.ne', hM_pos.ne']; ring]

private lemma exists_clopen_finpartition_staticEntropy_le {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [T2Space Ω] [TotallyDisconnectedSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop]
    {𝒲 : Set (Set Ω)} (h𝒲_fin : 𝒲.Finite) (h𝒲_cov : IsOpenCover Set.univ 𝒲)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Finpartition (Set.univ : Set Ω), (∀ C ∈ γ.parts, IsClopen C) ∧
      IsCoverRefinement (γ.parts : Set (Set Ω)) 𝒲 ∧
      partitionEntropy μ γ ≤ openCoverStaticEntropy μ 𝒲 + ε := by
  classical
  let d := h𝒲_fin.toFinset.card
  let enumW : Fin d ≃ h𝒲_fin.toFinset := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let W : Fin d → Set Ω := fun r ↦ (enumW r).1
  have hW_open (r : Fin d) : IsOpen (W r) :=
    h𝒲_cov.isOpen (h𝒲_fin.mem_toFinset.mp (enumW r).2)
  have hW_range : Set.range W = 𝒲 := by
    ext E; simp only [Set.mem_range, W]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ h𝒲_fin.mem_toFinset.mp (enumW r).2,
      fun hE ↦ ⟨enumW.symm ⟨E, h𝒲_fin.mem_toFinset.mpr hE⟩, by simp⟩⟩
  have hW_cov : (⋃ r, W r) = Set.univ := by
    refine Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦ ?_
    obtain ⟨E, hE, hxE⟩ := Set.mem_sUnion.mp (h𝒲_cov.isSetCover (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨enumW.symm ⟨E, h𝒲_fin.mem_toFinset.mpr hE⟩, by simp [W, hxE]⟩
  have hd1 : 1 ≤ d := by
    have huniv : (Set.univ : Set Ω).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
      one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, measure_empty]))
    obtain ⟨x₀, -⟩ := huniv
    obtain ⟨r₀, -⟩ := Set.mem_iUnion.mp (hW_cov.symm ▸ Set.mem_univ x₀)
    exact Nat.one_le_of_lt r₀.isLt
  obtain ⟨ξ₀, hξ₀, href₀, _⟩ := exists_finpartition_refining_cover_card h𝒲_fin
    (fun U hU ↦ (h𝒲_cov.isOpen hU).measurableSet) h𝒲_cov.isSetCover
  have hne : {v : ℝ | ∃ ξ : Finpartition (Set.univ : Set Ω), (∀ C ∈ ξ.parts, MeasurableSet C) ∧
      IsCoverRefinement (ξ.parts : Set (Set Ω)) 𝒲 ∧ v = partitionEntropy μ ξ}.Nonempty :=
    ⟨_, ξ₀, hξ₀, href₀, rfl⟩
  have hlt_inf : openCoverStaticEntropy μ 𝒲 < openCoverStaticEntropy μ 𝒲 + ε / 2 :=
    lt_add_of_pos_right _ (half_pos hε)
  rw [openCoverStaticEntropy_def] at hlt_inf
  obtain ⟨_, ⟨ξ, hξ_meas, hξ_ref, rfl⟩, hξ_lt⟩ := exists_lt_of_csInf_lt hne hlt_inf
  rw [← openCoverStaticEntropy_def] at hξ_lt
  rw [← hW_range] at hξ_ref
  obtain ⟨A, hA_disj, hA_cov, hA_meas, hA_sub, hξ_le_A⟩ :=
    exists_indexed_coarsening_finpartition W hξ_meas hξ_ref
  have hA_ent : partitionEntropy μ (indexedFinpartition A hA_disj hA_cov) <
      openCoverStaticEntropy μ 𝒲 + ε / 2 :=
    (partitionEntropy_anti hξ_meas hξ_le_A).trans_lt hξ_lt
  obtain ⟨δ, hδ, hsymm⟩ := exists_delta_condPartitionEntropy_lt_of_symmDiff hd1 (half_pos hε)
  obtain ⟨C, hC_cl, hC_disj, hC_cov, hC_sub, hAC_lt⟩ :=
    exists_clopen_indexed_partition_symmDiff_lt (μ := μ) hW_open hW_cov hA_meas hA_disj hA_cov
      hA_sub hδ
  have hdiff := (hsymm μ hA_meas (fun r ↦ (hC_cl r).isOpen.measurableSet) hA_disj hC_disj
    hA_cov hC_cov hAC_lt).2.1
  let γ := indexedFinpartition C hC_disj hC_cov
  refine ⟨γ, fun E hE ↦ (mem_parts_indexedFinpartition_iff.mp hE).2.choose_spec ▸ hC_cl _,
    hW_range ▸ isCoverRefinement_indexedFinpartition hC_sub hC_disj hC_cov, ?_⟩
  dsimp only [γ]
  linarith [(abs_lt.mp hdiff).1]

private lemma continuous_birkhoffSum {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : Continuous T) (g : C(X, ℝ)) : ∀ k : ℕ, Continuous (birkhoffSum T g k)
  | 0 => by rw [birkhoffSum_zero]; exact (continuous_const : Continuous fun _ : X ↦ (0 : ℝ))
  | k + 1 => by
      rw [birkhoffSum_succ]
      exact (continuous_birkhoffSum hT g k).add (g.continuous.comp (hT.iterate k))

/-- **Upper variational inequality on zero-dimensional factor towers**: let $(X_i, T_i)_{i=0}^m$ be
a factor tower of compact Hausdorff dynamical systems with $(X_0, T_0)$ metrizable and
zero-dimensional (`TotallyDisconnectedSpace (X 0)`), without any invertibility or surjectivity
hypothesis on $T_0$. For any valid weights $\mathbf{a}$, finite open covers $\mathcal{U}_i$, and
$f \in C(X_0, \mathbb{R})$, there exists an ergodic $T_0$-invariant Borel probability measure $\mu$
on $X_0$ such that
$$P_W^{\mathbf{a}}(T_0, \{\mathcal{U}_i\}_{i=0}^m, f) \le
  \sum_{i=0}^m a_i h_\mu\Bigl(T_0, \bigvee_{j=i}^m \tau_j^{-1}\mathcal{U}_j\Bigr) +
  2 w_f\Bigl(\bigvee_{j=0}^m \tau_j^{-1}\mathcal{U}_j\Bigr) + \int f\,d\mu.$$ -/
theorem local_weighted_variational_upper_zeroDim {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    [MetrizableSpace (X 0)] [MeasurableSpace (X 0)] [BorelSpace (X 0)]
    [TotallyDisconnectedSpace (X 0)] [Nonempty (X 0)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (hτ : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    (𝒰 : ∀ i, Set (Set (X i))) (h𝒰_fin : ∀ i, (𝒰 i).Finite)
    (h𝒰_cov : ∀ i, IsOpenCover Set.univ (𝒰 i)) (f : C(X 0, ℝ)) :
    ∃ μ : Measure (X 0), IsProbabilityMeasure μ ∧ MeasurePreserving (T 0) μ μ ∧
      Ergodic (T 0) μ ∧
      avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f ≤
        ((∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) μ (tailCoverJoin τ 𝒰 i) +
          2 * coverOscillation (tailCoverJoin τ 𝒰 0) f + ∫ x, f x ∂μ : ℝ) : EReal) := by
  classical
  have : PolishSpace (X 0) :=
    let _ : PseudoMetricSpace (X 0) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X 0)
    let _ : MetricSpace (X 0) := MetricSpace.ofT0PseudoMetricSpace (X 0)
    inferInstance
  have hT₀_cont : Continuous (T 0) := hτ.continuous_map 0
  have ha_nn : ∀ i : Fin (m + 1), 0 ≤ a i := (isValidWeights_iff.mp ha).2
  let A_sum : ℝ := ∑ i : Fin (m + 1), a i
  have hAsum_pos : 0 < A_sum :=
    lt_of_lt_of_le (isValidWeights_iff.mp ha).1
      (Finset.single_le_sum (fun i _ ↦ ha_nn i) (Finset.mem_univ 0))
  have hne_top : avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f ≠ ⊤ :=
    avgLocalWeightedPressure_ne_top_of_finite T τ hτ ha 𝒰 h𝒰_fin h𝒰_cov f
  induction hP : avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f using EReal.rec with
  | bot =>
    obtain ⟨μ, hμ_prob, hμ_mp, hμ_erg⟩ := exists_ergodic_of_compact_metrizable hT₀_cont
    exact ⟨μ, hμ_prob, hμ_mp, hμ_erg, bot_le⟩
  | top => exact absurd hP hne_top
  | coe h₀ =>
    let 𝒱 : Fin (m + 1) → Set (Set (X 0)) := fun i ↦ tailCoverJoin τ 𝒰 i
    have h𝒱_fin (i : Fin (m + 1)) : (𝒱 i).Finite := finite_tailCoverJoin τ h𝒰_fin i
    have h𝒱_cov (i : Fin (m + 1)) : IsOpenCover Set.univ (𝒱 i) :=
      isOpenCover_tailCoverJoin hτ h𝒰_cov i
    let w_f : ℝ := coverOscillation (𝒱 0) f
    have hex_β₀ (i : Fin (m + 1)) : ∃ β : Finpartition (Set.univ : Set (X 0)),
        (∀ C ∈ β.parts, MeasurableSet C) ∧ IsCoverRefinement (β.parts : Set (Set (X 0))) (𝒱 i) := by
      obtain ⟨x₀⟩ := ‹Nonempty (X 0)›
      obtain ⟨γ, hγ_cl, hγ_ref, -⟩ := exists_clopen_finpartition_staticEntropy_le
        (Measure.dirac x₀) (h𝒱_fin i) (h𝒱_cov i) one_pos
      exact ⟨γ, fun C hC ↦ (hγ_cl C hC).isOpen.measurableSet, hγ_ref⟩
    choose β₀ hβ₀_meas hβ₀_ref using hex_β₀
    let B_max : ℕ := max 1 (Finset.univ.sup fun i : Fin (m + 1) ↦ (β₀ i).parts.card)
    have hB_ge1 : 1 ≤ B_max := le_max_left 1 _
    have hB_card (i : Fin (m + 1)) : (β₀ i).parts.card ≤ B_max :=
      (Finset.le_sup (f := fun j : Fin (m + 1) ↦ (β₀ j).parts.card)
        (Finset.mem_univ i)).trans (le_max_right 1 _)
    let M_seq (k : ℕ) : ℕ := (k + 1) * Nat.factorial (k + 1)
    have hM_seq_ge1 (k : ℕ) : 1 ≤ M_seq k :=
      Nat.mul_pos (Nat.succ_pos k) (Nat.factorial_pos (k + 1))
    have hstep_k (k : ℕ) : ∃ μ_k : ProbabilityMeasure (X 0),
        MeasurePreserving (T 0) (μ_k : Measure (X 0)) (μ_k : Measure (X 0)) ∧
        ∀ (L : ℕ) (_ : 1 ≤ L) (_ : L ≤ k + 1)
          (γ : ∀ i : Fin (m + 1), Finpartition (Set.univ : Set (X 0))),
          (∀ i, ∀ C ∈ (γ i).parts, MeasurableSet C) →
          (∀ i, IsCoverRefinement ((γ i).parts : Set (Set (X 0)))
            (dynSetCover (T 0) (𝒱 i) L)) →
          h₀ - 2 * w_f - ∫ x, f x ∂(μ_k : Measure (X 0)) ≤
            (∑ i : Fin (m + 1),
              a i * (partitionEntropy (μ_k : Measure (X 0)) (γ i) / (L : ℝ))) +
              A_sum * (((L : ℝ) * Real.log (B_max : ℝ)) / (M_seq k : ℝ)) := by
      let M := M_seq k
      have hM : 1 ≤ M := hM_seq_ge1 k
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      let T_M : ∀ i, X i → X i := fun i ↦ (T i)^[M]
      let 𝒰_M : ∀ i, Set (Set (X i)) := fun i ↦ dynSetCover (T i) (𝒰 i) M
      let f_M : C(X 0, ℝ) := ⟨birkhoffSum (T 0) f M, continuous_birkhoffSum hT₀_cont f M⟩
      have hP_iter := avgLocalWeightedPressure_iterate hτ ha 𝒰 Set.univ hM f
      rw [hP] at hP_iter
      have hP_M : avgLocalWeightedPressure (T_M 0) τ a 𝒰_M Set.univ f_M =
          (((M : ℝ) * h₀ : ℝ) : EReal) := by
        have hinv_pos : (0 : ℝ) < 1 / (M : ℝ) := one_div_pos.mpr hM_pos
        change (h₀ : EReal) = (((1 / (M : ℝ) : ℝ) : EReal)) *
          avgLocalWeightedPressure (T_M 0) τ a 𝒰_M Set.univ f_M at hP_iter
        induction hPM_val : avgLocalWeightedPressure (T_M 0) τ a 𝒰_M Set.univ f_M
            using EReal.rec with
        | bot =>
          rw [hPM_val, EReal.coe_mul_bot_of_pos hinv_pos] at hP_iter
          exact absurd hP_iter (EReal.coe_ne_bot h₀)
        | top =>
          rw [hPM_val, EReal.coe_mul_top_of_pos hinv_pos] at hP_iter
          exact absurd hP_iter (EReal.coe_ne_top h₀)
        | coe r =>
          rw [hPM_val, ← EReal.coe_mul, EReal.coe_eq_coe_iff] at hP_iter
          exact EReal.coe_eq_coe_iff.mpr (by field_simp [hM_pos.ne'] at hP_iter; linarith)
      obtain ⟨ν, hν_prob, hν_mp, hν_ineq⟩ := zeroDim_exists_invariant_openCoverMeasureEntropy
        T_M τ (isFactorTower_iterate hτ M) ha 𝒰_M (fun i ↦ dynSetCover_finite (h𝒰_fin i) M)
        (fun i ↦ isOpenCover_dynSetCover (hτ.continuous_map i) (h𝒰_cov i) M) f_M hP_M
      have htail_M (i : Fin (m + 1)) :
          tailCoverJoin τ 𝒰_M i = dynSetCover (T 0) (𝒱 i) M :=
        tailCoverJoin_dynSetCover_eq (fun j ↦ hτ.semiconj_tau j) 𝒰 hM i
      have hosc_M : coverOscillation (tailCoverJoin τ 𝒰_M 0) f_M ≤ (M : ℝ) * w_f := by
        rw [htail_M 0]
        exact coverOscillation_dynSetCover_birkhoffSum_le (T 0) (𝒱 0) f hM
      let μ_bar : ProbabilityMeasure (X 0) :=
        ⟨cesaroMeasure (T 0) ν 0 M, isProbabilityMeasure_cesaroMeasure hT₀_cont.measurable ν 0 hM⟩
      have hμ_bar_mp : MeasurePreserving (T 0) (μ_bar : Measure (X 0)) (μ_bar : Measure (X 0)) :=
        measurePreserving_cesaroMeasure_of_iterate hT₀_cont.measurable hM hν_mp
      have hint_M : ∫ x, f_M x ∂ν = (M : ℝ) * ∫ x, f x ∂(μ_bar : Measure (X 0)) :=
        integral_birkhoffSum_eq_mul_cesaroMeasure hT₀_cont ν hM f
      refine ⟨μ_bar, hμ_bar_mp, fun L hL hLk γ hγ_meas hγ_ref ↦ ?_⟩
      obtain ⟨d_fac, hd_fac⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero (by omega)) hLk
      have hM_mul : M = ((k + 1) * d_fac) * L := by
        dsimp only [M, M_seq]; rw [hd_fac]; ring
      have hq1 : 1 ≤ (k + 1) * d_fac := by
        rcases eq_or_ne d_fac 0 with rfl | hd0
        · rw [mul_zero] at hd_fac; exact absurd hd_fac (Nat.factorial_pos (k + 1)).ne'
        · exact Nat.mul_pos (Nat.succ_pos k) (Nat.pos_of_ne_zero hd0)
      have hdiv_ν := div_le_div_of_nonneg_right hν_ineq hM_pos.le
      have hlhs : (h₀ - 2 * w_f - ∫ x, f x ∂(μ_bar : Measure (X 0))) ≤
          ((M : ℝ) * h₀ - 2 * coverOscillation (tailCoverJoin τ 𝒰_M 0) f_M -
            ∫ x, f_M x ∂ν) / (M : ℝ) := by
        rw [hint_M]
        have hosc_div : coverOscillation (tailCoverJoin τ 𝒰_M 0) f_M / (M : ℝ) ≤ w_f := by
          exact (div_le_iff₀ hM_pos).mpr (by simpa [mul_comm] using hosc_M)
        linarith [show ((M : ℝ) * h₀ - 2 * coverOscillation (tailCoverJoin τ 𝒰_M 0) f_M -
            (M : ℝ) * ∫ x, f x ∂(μ_bar : Measure (X 0))) / (M : ℝ) =
            h₀ - 2 * (coverOscillation (tailCoverJoin τ 𝒰_M 0) f_M / (M : ℝ)) -
              ∫ x, f x ∂(μ_bar : Measure (X 0)) by field_simp [hM_pos.ne']]
      have hrhs_i (i : Fin (m + 1)) :
          openCoverMeasureEntropy (T_M 0) ν (tailCoverJoin τ 𝒰_M i) / (M : ℝ) ≤
            partitionEntropy (μ_bar : Measure (X 0)) (γ i) / (L : ℝ) +
              ((L : ℝ) * Real.log (B_max : ℝ)) / (M : ℝ) := by
        change openCoverMeasureEntropy ((T 0)^[M]) ν (tailCoverJoin τ 𝒰_M i) / (M : ℝ) ≤
          partitionEntropy (cesaroMeasure (T 0) ν 0 M) (γ i) / (L : ℝ) +
            ((L : ℝ) * Real.log (B_max : ℝ)) / (M : ℝ)
        rw [htail_M i, hM_mul]
        exact openCoverMeasureEntropy_iterate_div_le_cesaro hT₀_cont.measurable ν (hβ₀_meas i)
          (hβ₀_ref i) (hB_card i) hL hq1 (hγ_meas i) (hγ_ref i)
      refine hlhs.trans (hdiv_ν.trans ?_)
      rw [Finset.sum_div]
      calc (∑ i : Fin (m + 1),
              (a i * openCoverMeasureEntropy (T_M 0) ν (tailCoverJoin τ 𝒰_M i)) / (M : ℝ))
          = ∑ i : Fin (m + 1),
              a i * (openCoverMeasureEntropy (T_M 0) ν (tailCoverJoin τ 𝒰_M i) / (M : ℝ)) :=
            Finset.sum_congr rfl fun i _ ↦ mul_div_assoc (a i) _ _
        _ ≤ ∑ i : Fin (m + 1), a i *
              (partitionEntropy (μ_bar : Measure (X 0)) (γ i) / (L : ℝ) +
                ((L : ℝ) * Real.log (B_max : ℝ)) / (M : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrhs_i i) (ha_nn i)
        _ = (∑ i : Fin (m + 1),
              a i * (partitionEntropy (μ_bar : Measure (X 0)) (γ i) / (L : ℝ))) +
              A_sum * (((L : ℝ) * Real.log (B_max : ℝ)) / (M : ℝ)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
    choose seq hseq_mp hseq_bd using hstep_k
    obtain ⟨μ_lim, -, φ, hφ, hlim⟩ :=
      isCompact_univ.tendsto_subseq (x := seq) (fun _ ↦ Set.mem_univ _)
    let μ₀ : Measure (X 0) := (μ_lim : Measure (X 0))
    have hμ₀_mp : MeasurePreserving (T 0) μ₀ μ₀ :=
      (isClosed_measurePreserving hT₀_cont).mem_of_tendsto hlim
        (Filter.Eventually.of_forall fun j ↦ hseq_mp (φ j))
    have hμ₀_static (L : ℕ) (hL : 1 ≤ L) :
        h₀ - 2 * w_f - ∫ x, f x ∂μ₀ ≤
          ∑ i : Fin (m + 1),
            a i * (openCoverStaticEntropy μ₀ (dynSetCover (T 0) (𝒱 i) L) / (L : ℝ)) := by
      have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ := ((L : ℝ) * ε) / (A_sum + 1)
      have hδ_pos : 0 < δ := by positivity
      have hex_γ (i : Fin (m + 1)) : ∃ γ : Finpartition (Set.univ : Set (X 0)),
          (∀ C ∈ γ.parts, IsClopen C) ∧
          IsCoverRefinement (γ.parts : Set (Set (X 0))) (dynSetCover (T 0) (𝒱 i) L) ∧
          partitionEntropy μ₀ γ ≤ openCoverStaticEntropy μ₀ (dynSetCover (T 0) (𝒱 i) L) + δ :=
        exists_clopen_finpartition_staticEntropy_le μ₀ (dynSetCover_finite (h𝒱_fin i) L)
          (isOpenCover_dynSetCover hT₀_cont (h𝒱_cov i) L) hδ_pos
      choose γ hγ_cl hγ_ref hγ_approx using hex_γ
      have hM_tend : Tendsto (fun j : ℕ ↦ (M_seq (φ j) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun j ↦ Nat.le_mul_of_pos_right (φ j + 1)
            (Nat.factorial_pos (φ j + 1))) ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop))
      have hlim_lhs : Tendsto (fun j : ℕ ↦
          h₀ - 2 * w_f - ∫ x, f x ∂((seq (φ j) : ProbabilityMeasure (X 0)) : Measure (X 0)))
          atTop (𝓝 (h₀ - 2 * w_f - ∫ x, f x ∂μ₀)) :=
        tendsto_const_nhds.sub
          (((ProbabilityMeasure.continuous_integral_continuousMap f).tendsto μ_lim).comp hlim)
      have hlim_sum : ∀ s : Finset (Fin (m + 1)),
          Tendsto (fun j : ℕ ↦ ∑ i ∈ s,
            a i * (partitionEntropy ((seq (φ j) : ProbabilityMeasure (X 0)) : Measure (X 0))
              (γ i) / (L : ℝ)))
            atTop (𝓝 (∑ i ∈ s, a i * (partitionEntropy μ₀ (γ i) / (L : ℝ)))) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert i s his ih =>
          simp_rw [Finset.sum_insert his]
          exact (tendsto_const_nhds.mul
            ((((continuous_partitionEntropy_of_clopen (hγ_cl i)).tendsto μ_lim).comp hlim).div_const
              (L : ℝ))).add ih
      have hlim_err : Tendsto (fun j : ℕ ↦
          A_sum * (((L : ℝ) * Real.log (B_max : ℝ)) / (M_seq (φ j) : ℝ))) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_const_nhds (x := A_sum)).mul
          ((tendsto_const_nhds (x := (L : ℝ) * Real.log (B_max : ℝ))).div_atTop hM_tend)
      have hcl_bd : h₀ - 2 * w_f - ∫ x, f x ∂μ₀ ≤
          ∑ i : Fin (m + 1), a i * (partitionEntropy μ₀ (γ i) / (L : ℝ)) := by
        have hlim_rhs := (hlim_sum Finset.univ).add hlim_err
        rw [add_zero] at hlim_rhs
        refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
        filter_upwards [eventually_ge_atTop L] with j hj
        exact hseq_bd (φ j) L hL (hj.trans (Nat.le_succ_of_le (hφ.id_le j))) γ
          (fun i C hC ↦ (hγ_cl i C hC).isOpen.measurableSet) hγ_ref
      refine hcl_bd.trans ?_
      calc (∑ i : Fin (m + 1), a i * (partitionEntropy μ₀ (γ i) / (L : ℝ)))
          ≤ ∑ i : Fin (m + 1), a i *
              ((openCoverStaticEntropy μ₀ (dynSetCover (T 0) (𝒱 i) L) + δ) / (L : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (hγ_approx i) hL_pos.le) (ha_nn i)
        _ = (∑ i : Fin (m + 1),
              a i * (openCoverStaticEntropy μ₀ (dynSetCover (T 0) (𝒱 i) L) / (L : ℝ))) +
              A_sum * (δ / (L : ℝ)) := by
            simp_rw [add_div, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
        _ ≤ (∑ i : Fin (m + 1),
              a i * (openCoverStaticEntropy μ₀ (dynSetCover (T 0) (𝒱 i) L) / (L : ℝ))) + ε := by
            refine add_le_add_right ?_ _
            have h1 : A_sum * (δ / (L : ℝ)) ≤ (A_sum + 1) * (δ / (L : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            have h2 : (A_sum + 1) * (δ / (L : ℝ)) = ε := by
              dsimp only [δ]; field_simp [hL_pos.ne']
            exact h1.trans_eq h2
    have hμ₀_rom : h₀ - 2 * w_f - ∫ x, f x ∂μ₀ ≤
        ∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) μ₀ (𝒱 i) := by
      have hlim_rom : ∀ s : Finset (Fin (m + 1)),
          Tendsto (fun l : ℕ ↦ ∑ i ∈ s,
            a i * (openCoverStaticEntropy μ₀ (dynSetCover (T 0) (𝒱 i) (l + 1)) /
              ((l + 1 : ℕ) : ℝ)))
            atTop (𝓝 (∑ i ∈ s, a i * romagnoliOpenCoverEntropy (T 0) μ₀ (𝒱 i))) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert i s his ih =>
          simp_rw [Finset.sum_insert his]
          exact (tendsto_const_nhds.mul
            ((hμ₀_mp.tendsto_openCoverStaticEntropy_div (h𝒱_fin i)
              (fun _ hU ↦ ((h𝒱_cov i).isOpen hU).measurableSet) (h𝒱_cov i).isSetCover).comp
              (tendsto_add_atTop_nat 1))).add ih
      exact le_of_tendsto_of_tendsto tendsto_const_nhds (hlim_rom Finset.univ)
        (Filter.Eventually.of_forall fun l ↦ hμ₀_static (l + 1) (Nat.succ_pos l))
    let κ := ergodicComponentKernel μ₀ (T 0)
    let G (ω : X 0) : ℝ :=
      (∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) (κ ω) (𝒱 i)) + ∫ x, f x ∂(κ ω)
    have hf_int : Integrable (fun x ↦ f x) μ₀ :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    have hcond_ae : μ₀[f | MeasurableSpace.invariants (T 0)] =ᵐ[μ₀] fun ω ↦ ∫ x, f x ∂(κ ω) :=
      condExp_invariants_ae_eq_integral_ergodicComponentKernel (T 0) hf_int
    have hent_int (i : Fin (m + 1)) :
        Integrable (fun ω ↦ a i * romagnoliOpenCoverEntropy (T 0) (κ ω) (𝒱 i)) μ₀ :=
      (integrable_romagnoliOpenCoverEntropy_ergodicComponent hμ₀_mp (h𝒱_fin i)
        (fun _ hU ↦ ((h𝒱_cov i).isOpen hU).measurableSet) (h𝒱_cov i).isSetCover).const_mul (a i)
    have hsum_int : Integrable (fun ω ↦
        ∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) (κ ω) (𝒱 i)) μ₀ := by
      suffices ∀ s : Finset (Fin (m + 1)), Integrable (fun ω ↦
          ∑ i ∈ s, a i * romagnoliOpenCoverEntropy (T 0) (κ ω) (𝒱 i)) μ₀ from this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert i s his ih => simp_rw [Finset.sum_insert his]; exact (hent_int i).add ih
    have hG_int : Integrable G μ₀ := hsum_int.add (integrable_condExp.congr hcond_ae)
    have hsum_int_eq : (∫ ω, (∑ i : Fin (m + 1),
        a i * romagnoliOpenCoverEntropy (T 0) (κ ω) (𝒱 i)) ∂μ₀) =
        ∑ i : Fin (m + 1), ∫ ω, a i * romagnoliOpenCoverEntropy (T 0) (κ ω) (𝒱 i) ∂μ₀ := by
      suffices ∀ s : Finset (Fin (m + 1)),
          (∫ ω, (∑ i ∈ s, a i * romagnoliOpenCoverEntropy (T 0) (κ ω) (𝒱 i)) ∂μ₀) =
            ∑ i ∈ s, ∫ ω, a i * romagnoliOpenCoverEntropy (T 0) (κ ω) (𝒱 i) ∂μ₀
        from this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert i s his ih =>
        have hs_int : Integrable (fun ω ↦
            ∑ j ∈ s, a j * romagnoliOpenCoverEntropy (T 0) (κ ω) (𝒱 j)) μ₀ := by
          clear ih his; induction s using Finset.induction_on with
          | empty => simp
          | @insert j t hjt iht => simp_rw [Finset.sum_insert hjt]; exact (hent_int j).add iht
        simp_rw [Finset.sum_insert his]
        rw [integral_add (hent_int i) hs_int, ih]
    have hG_mean : ∫ ω, G ω ∂μ₀ =
        (∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) μ₀ (𝒱 i)) + ∫ x, f x ∂μ₀ := by
      dsimp only [G]
      rw [integral_add hsum_int (integrable_condExp.congr hcond_ae), hsum_int_eq,
        ← integral_congr_ae hcond_ae, integral_condExp (MeasurableSpace.invariants_le (T 0))]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul,
        ← romagnoliOpenCoverEntropy_eq_integral_ergodicComponent hμ₀_mp (h𝒱_fin i) (h𝒱_cov i)]
    suffices hmain : ∃ θ : Measure (X 0), IsProbabilityMeasure θ ∧ MeasurePreserving (T 0) θ θ ∧
        Ergodic (T 0) θ ∧
        h₀ ≤ ∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) θ (𝒱 i) +
          2 * w_f + ∫ x, f x ∂θ by
      obtain ⟨θ, hθ_prob, hθ_mp, hθ_erg, hθ_ineq⟩ := hmain
      exact ⟨θ, hθ_prob, hθ_mp, hθ_erg, EReal.coe_le_coe_iff.mpr hθ_ineq⟩
    by_contra hno; push Not at hno
    have hae_lt : ∀ᵐ ω ∂μ₀, 0 < (h₀ - 2 * w_f) - G ω :=
      (ae_ergodic_ergodicComponentKernel hμ₀_mp).mono fun ω hω ↦ by
        have hlt := hno (ergodicComponentKernel μ₀ (T 0) ω) inferInstance
          hω.toMeasurePreserving hω
        dsimp only [G]; linarith
    have hpos_int : 0 < ∫ ω, ((h₀ - 2 * w_f) - G ω) ∂μ₀ := by
      refine (integral_pos_iff_support_of_nonneg_ae (hae_lt.mono fun _ h ↦ h.le)
        ((integrable_const _).sub hG_int)).mpr ?_
      have hsupp : Function.support (fun ω ↦ (h₀ - 2 * w_f) - G ω) =ᵐ[μ₀]
          (Set.univ : Set (X 0)) := by
        filter_upwards [hae_lt] with ω hω
        simp [Function.mem_support, hω.ne']
      rw [measure_congr hsupp, measure_univ]
      exact zero_lt_one
    rw [integral_sub (integrable_const _) hG_int, integral_const, probReal_univ,
      smul_eq_mul, one_mul, hG_mean] at hpos_int
    linarith

end Papers.arxiv_2307_08021

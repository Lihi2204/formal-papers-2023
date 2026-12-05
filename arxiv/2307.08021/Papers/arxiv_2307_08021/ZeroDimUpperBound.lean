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

public import Papers.arxiv_2307_08021.ZeroDimStepBound

import PaperLib.Dynamics.BirkhoffSum.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Upper Variational Inequality for Invertible Zero-Dimensional Factor Towers

Formalization of Theorem 4.9 (Case 1) of Fangzhou Cai, *Local weighted topological pressure*,
`arXiv:2307.08021` (J. Math. Phys. 2024): for an invertible zero-dimensional compact metrizable
factor tower $(X_i, T_i)_{i=0}^m$, any valid weight vector $\mathbf{a}$, finite open covers
$\mathcal{U}_i$, and continuous potential $f \in C(X_0, \mathbb{R})$, there exists an ergodic
$T_0$-invariant Borel probability measure $\mu$ on $X_0$ realizing the upper variational bound.

## Main declarations

- `Papers.arxiv_2307_08021.avgLocalWeightedPressure_ne_top_of_finite`,
  `Papers.arxiv_2307_08021.coverOscillation_add_const`
- `Papers.arxiv_2307_08021.local_weighted_variational_upper_zeroDim_invertible`
  (Theorem 4.9, Case 1)

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.08021`):
- Lines 519–620 (Theorem 4.9, Case 1): weak-star compactness over all step
  lengths and ergodic decomposition yielding `local_weighted_variational_upper_zeroDim_invertible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_08021

open Dynamics Filter Finset Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Topology

/-- Average local weighted topological pressure of a continuous potential on a compact factor
tower with finite open covers is never `⊤`. -/
lemma avgLocalWeightedPressure_ne_top_of_finite {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [MeasurableSpace (X 0)] [BorelSpace (X 0)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (hτ : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) (𝒰 : ∀ i, Set (Set (X i)))
    (h𝒰_fin : ∀ i, (𝒰 i).Finite) (h𝒰_cov : ∀ i, IsOpenCover Set.univ (𝒰 i))
    (f : C(X 0, ℝ)) : avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f ≠ ⊤ := by
  classical
  have ha0_pos : 0 < a 0 := (isValidWeights_iff.mp ha).1
  let C_card : ℕ := max 1 (Finset.univ.sup fun i : Fin (m + 1) ↦ (h𝒰_fin i).toFinset.card)
  have hC_pos : 1 ≤ C_card := le_max_left 1 _
  have hcard_join (n : ℕ) :
      (finite_weightedCoverJoin (T 0) τ a h𝒰_fin n).toFinset.card ≤
        C_card ^ (∑ i : Fin (m + 1), weightedHorizon a i n) := by
    let I := ∀ i : Fin (m + 1), Fin (weightedHorizon a i n) → (h𝒰_fin i).toFinset
    have hsub : (finite_weightedCoverJoin (T 0) τ a h𝒰_fin n).toFinset ⊆
        (Finset.univ : Finset I).image (fun g ↦ ⋂ i : Fin (m + 1),
          ⋂ j : Fin (weightedHorizon a i n), (T 0)^[(j : ℕ)] ⁻¹' (τ i ⁻¹' (g i j).1)) := by
      intro E hE
      obtain ⟨U, hU, rfl⟩ := mem_weightedCoverJoin_iff.mp
        ((finite_weightedCoverJoin (T 0) τ a h𝒰_fin n).mem_toFinset.mp hE)
      have hex_i (i : Fin (m + 1)) : ∃ gi : Fin (weightedHorizon a i n) → (h𝒰_fin i).toFinset,
          U i = ⋂ j : Fin (weightedHorizon a i n), (T 0)^[(j : ℕ)] ⁻¹' (τ i ⁻¹' (gi j).1) := by
        cases hk : weightedHorizon a i n with
        | zero =>
          have h0 : U i = Set.univ := by
            have := hU i; rw [hk, dynSetCover_zero] at this; exact Set.mem_singleton_iff.mp this
          exact ⟨fun j ↦ Fin.elim0 j, by rw [h0]; ext x; simp⟩
        | succ r =>
          have hUi := hU i; rw [hk] at hUi
          obtain ⟨B, hB, hUeq⟩ := mem_dynSetCover_succ_iff.mp hUi
          choose A hA_mem hA_eq using fun j : Fin (r + 1) ↦ mem_coverPreimage_iff.mp (hB j)
          refine ⟨fun j ↦ ⟨A j, (h𝒰_fin i).mem_toFinset.mpr (hA_mem j)⟩,
            hUeq.trans (Set.iInter_congr fun j ↦ by rw [← hA_eq j])⟩
      choose g hg using hex_i
      refine Finset.mem_image.mpr ⟨g, Finset.mem_univ _, ?_⟩
      congr 1; funext i; exact (hg i).symm
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
      ((by simp [I] : (Finset.univ : Finset I).card =
        ∏ i : Fin (m + 1), (h𝒰_fin i).toFinset.card ^ weightedHorizon a i n).trans_le
        ((Finset.prod_le_prod fun i _ ↦
          Nat.pow_le_pow_left ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right 1 _))
            _).trans_eq (Finset.prod_pow_eq_pow_sum _ _ _)))
  let A_tot : ℝ := ∑ i : Fin (m + 1), weightPrefixSum a i
  let s₀ : ℝ := (A_tot + ((m + 1 : ℕ) : ℝ)) * Real.log (C_card : ℝ) +
    ((a 0 + 1) / a 0) * ‖f‖ + 1
  have hmeas0 : avgLocalWeightedPressureMeasure (T 0) τ a 𝒰 Set.univ s₀ f = 0 := by
    rw [avgLocalWeightedPressureMeasure_def]
    refine nonpos_iff_eq_zero.mp (iSup_le fun N ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    rw [zero_add]
    have hcost_n (n : ℕ) (hnN : N + 1 ≤ n) :
        avgLocalWeightedPressurePremeasure (T 0) τ a 𝒰 Set.univ s₀ (N + 1) f ≤
          ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
      let ℱ := weightedCoverJoin (T 0) τ a 𝒰 n
      have hℱ_fin : ℱ.Finite := finite_weightedCoverJoin (T 0) τ a h𝒰_fin n
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hterm_bd (E : Set (X 0)) :
          weightedTermCost (T 0) (a 0) s₀ f n E ≤
            ENNReal.ofReal (Real.exp (-s₀ * (n : ℝ) + ((a 0 + 1) / a 0) * ‖f‖ * (n : ℝ))) := by
        rw [weightedTermCost_apply]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hsSup_le : sSup ((birkhoffSum (T 0) f ⌈a 0 * (n : ℝ)⌉₊) '' E) ≤
            (a 0 + 1) * ‖f‖ * (n : ℝ) := by
          rcases E.eq_empty_or_nonempty with rfl | hE_ne
          · rw [Set.image_empty, Real.sSup_empty]
            exact mul_nonneg (mul_nonneg (by linarith) (norm_nonneg f)) hn_pos.le
          · refine csSup_le (hE_ne.image _) ?_; rintro _ ⟨x, _, rfl⟩
            have hceil : (⌈a 0 * (n : ℝ)⌉₊ : ℝ) ≤ (a 0 + 1) * (n : ℝ) := by
              have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
              linarith [(Nat.ceil_lt_add_one (mul_nonneg ha0_pos.le hn_pos.le)).le,
                show (a 0 + 1) * (n : ℝ) = a 0 * (n : ℝ) + (n : ℝ) by ring]
            have hbirk : birkhoffSum (T 0) f ⌈a 0 * (n : ℝ)⌉₊ x ≤
                (⌈a 0 * (n : ℝ)⌉₊ : ℝ) * ‖f‖ := by
              simpa [nsmul_eq_mul] using birkhoffSum_le_nsmul_of_forall_le
                (T := T 0) (φ := f) (B := ‖f‖) (n := ⌈a 0 * (n : ℝ)⌉₊) (x := x)
                fun j _ ↦ (le_abs_self _).trans (f.norm_coe_le_norm _)
            exact hbirk.trans
              ((mul_le_mul_of_nonneg_right hceil (norm_nonneg f)).trans_eq (by ring))
        linarith [mul_le_mul_of_nonneg_left hsSup_le (one_div_nonneg.mpr ha0_pos.le),
          show (1 / a 0) * ((a 0 + 1) * ‖f‖ * (n : ℝ)) =
            ((a 0 + 1) / a 0) * ‖f‖ * (n : ℝ) by ring]
      rw [avgLocalWeightedPressurePremeasure_def]
      refine (avgLocalWeightedPressureFnPremeasure_le_weightedCoverJoin T τ hτ a 𝒰 h𝒰_fin h𝒰_cov
        zero_lt_one (fun _ ↦ by simp) s₀ hnN f).trans ?_
      have hsum_terms : (∑ E ∈ hℱ_fin.toFinset,
          ENNReal.ofReal 1 * weightedTermCost (T 0) (a 0) s₀ f n E) ≤
          ENNReal.ofReal ((hℱ_fin.toFinset.card : ℝ) *
            Real.exp (-s₀ * (n : ℝ) + ((a 0 + 1) / a 0) * ‖f‖ * (n : ℝ))) := by
        calc (∑ E ∈ hℱ_fin.toFinset,
                ENNReal.ofReal 1 * weightedTermCost (T 0) (a 0) s₀ f n E)
            ≤ ∑ _E ∈ hℱ_fin.toFinset,
                ENNReal.ofReal (Real.exp (-s₀ * (n : ℝ) + ((a 0 + 1) / a 0) * ‖f‖ * (n : ℝ))) :=
              Finset.sum_le_sum fun E _ ↦ by
                rw [ENNReal.ofReal_one, one_mul]; exact hterm_bd E
          _ = ENNReal.ofReal ((hℱ_fin.toFinset.card : ℝ) *
                Real.exp (-s₀ * (n : ℝ) + ((a 0 + 1) / a 0) * ‖f‖ * (n : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul,
                ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      refine hsum_terms.trans (ENNReal.ofReal_le_ofReal ?_)
      have hsum_hor : ((∑ i : Fin (m + 1), weightedHorizon a i n : ℕ) : ℝ) ≤
          (A_tot + ((m + 1 : ℕ) : ℝ)) * (n : ℝ) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
        have hsum_step : ∑ i : Fin (m + 1), (weightedHorizon a i n : ℝ) ≤
            ∑ i : Fin (m + 1), (weightPrefixSum a i * (n : ℝ) + 1) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [weightedHorizon_def]
            exact (Nat.ceil_lt_add_one
              (mul_nonneg (ha.weightPrefixSum_pos i).le hn_pos.le)).le
        have hrhs_eq : (∑ i : Fin (m + 1), (weightPrefixSum a i * (n : ℝ) + 1)) =
            A_tot * (n : ℝ) + ((m + 1 : ℕ) : ℝ) := by
          simp [A_tot, Finset.sum_add_distrib, Finset.sum_mul]
        have hmul_le : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (n : ℝ) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) hn1
        rw [Nat.cast_sum]
        linarith [show (A_tot + ((m + 1 : ℕ) : ℝ)) * (n : ℝ) =
          A_tot * (n : ℝ) + ((m + 1 : ℕ) : ℝ) * (n : ℝ) by ring]
      have hk_le : (hℱ_fin.toFinset.card : ℝ) ≤
          Real.exp (((A_tot + ((m + 1 : ℕ) : ℝ)) * Real.log (C_card : ℝ)) * (n : ℝ)) := by
        refine (Nat.cast_le.mpr (hcard_join n)).trans ?_
        rw [Nat.cast_pow, ← Real.rpow_natCast,
          Real.rpow_def_of_pos (Nat.cast_pos.mpr hC_pos), mul_comm]
        exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hsum_hor
          (Real.log_nonneg (by exact_mod_cast hC_pos))).trans_eq (by ring))
      exact (mul_le_mul_of_nonneg_right hk_le (Real.exp_nonneg _)).trans_eq
        (by rw [← Real.exp_add]; congr 1; dsimp only [s₀]; ring)
    have htend0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(n : ℝ)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend0).2 ε
      (ENNReal.coe_pos.mpr hε))
    exact (hcost_n (max (N + 1) n₀) (le_max_left _ _)).trans
      (hn₀ (max (N + 1) n₀) (le_max_right _ _)).le
  intro htop
  have hle : avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f ≤ (s₀ : EReal) := by
    rw [avgLocalWeightedPressure_def]; exact sInf_le ⟨s₀, rfl, hmeas0⟩
  rw [htop] at hle; exact not_le_of_gt (EReal.coe_lt_top s₀) hle

/-- Cover oscillation is invariant under adding a constant to the observable. -/
lemma coverOscillation_add_const {α : Type*} (𝒱 : Set (Set α)) (f : α → ℝ) (c : ℝ) :
    coverOscillation 𝒱 (fun x ↦ f x + c) = coverOscillation 𝒱 f := by
  rw [coverOscillation_def, coverOscillation_def]
  congr 1; ext r; simp only [Set.mem_ofPred, add_sub_add_right_eq_sub]

private lemma zeroDim_exists_invariant_measure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    [MetrizableSpace (X 0)] [MeasurableSpace (X 0)] [BorelSpace (X 0)]
    [TotallyDisconnectedSpace (X 0)] [Nonempty (X 0)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (hτ : IsFactorTower T τ)
    (e₀ : X 0 ≃ₜ X 0) (he₀ : (e₀ : X 0 → X 0) = T 0)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    (𝒰 : ∀ i, Set (Set (X i))) (h𝒰_fin : ∀ i, (𝒰 i).Finite)
    (h𝒰_cov : ∀ i, IsOpenCover Set.univ (𝒰 i)) (f' : C(X 0, ℝ))
    {h : ℝ} (hh_ge1 : 1 ≤ h)
    (hP_f' : avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f' = (h : EReal)) :
    ∃ μ : Measure (X 0), IsProbabilityMeasure μ ∧ MeasurePreserving (T 0) μ μ ∧
      h - 2 * coverOscillation (tailCoverJoin τ 𝒰 0) f' - ∫ x, f' x ∂μ ≤
        ∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) μ (tailCoverJoin τ 𝒰 i) := by
  classical
  have : PolishSpace (X 0) :=
    let _ : PseudoMetricSpace (X 0) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X 0)
    let _ : MetricSpace (X 0) := MetricSpace.ofT0PseudoMetricSpace (X 0)
    inferInstance
  have hT₀_cont : Continuous (T 0) := hτ.continuous_map 0
  have hh_pos : 0 < h := zero_lt_one.trans_le hh_ge1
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
  let M : ℕ := max 1 (Finset.univ.sup d)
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
    obtain ⟨M, hM_gt1⟩ : ∃ M : ℕ,
        1 < avgLocalWeightedPressurePremeasure (T 0) τ a 𝒰 Set.univ s (M + 1) f' := by
      by_contra hno; push Not at hno
      have hle1 : (⨆ M : ℕ, avgLocalWeightedPressurePremeasure (T 0) τ a 𝒰 Set.univ s (M + 1) f') ≤
          1 := iSup_le hno
      rw [hmeas_top] at hle1; exact not_le_of_gt ENNReal.one_lt_top hle1
    let N : ℕ := M + 1
    have hN1 : 1 ≤ N := Nat.succ_pos M
    have hN_gt1 : 1 < avgLocalWeightedPressurePremeasure (T 0) τ a 𝒰 Set.univ s N f' := hM_gt1
    obtain ⟨ν, _, hν_frost⟩ := local_dynamical_frostman T τ hτ a 𝒰 h𝒰_fin h𝒰_cov f' s N
      (zero_lt_one.trans hN_gt1)
    exact zeroDim_frostman_step_bound T τ hτ ha 𝒰 f' U_idx
      (fun i r ↦ ⟨U_idx i r, by
        change U_idx i r ∈ 𝒱 i; rw [← hU_range i]; exact Set.mem_range_self r, Subset.rfl⟩)
      hβ_ne (le_max_left 1 _) (fun i ↦ (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right 1 _))
      hl hN1 hs_ge ν hν_frost hN_gt1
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
  have hMset_mul {l₁ l₂ : ℕ} (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) : Mset (l₁ * l₂) ⊆ Mset l₁ := by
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
  refine ⟨μ₀, inferInstance, hμ_mp, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  let δ := ε / (((m + 1 : ℕ) : ℝ) * (A_sum + 1))
  have hδ_pos : 0 < δ := by positivity
  have hex_β (i : Fin (m + 1)) : ∃ β : ClopenCoverPart (U_idx i),
      dynamicalPartitionEntropy (T 0) μ₀ β.toFinpartition ≤
        romagnoliOpenCoverEntropy (T 0) μ₀ (𝒱 i) + δ := by
    have hopen_eq : openCoverMeasureEntropy (T 0) μ₀ (𝒱 i) =
        romagnoliOpenCoverEntropy (T 0) μ₀ (𝒱 i) := by
      rw [← he₀]; exact openCoverMeasureEntropy_eq_romagnoliOpenCoverEntropy_of_homeomorph e₀
        (by rwa [he₀]) (h𝒱_fin i) (h𝒱_cov i)
    rw [← hopen_eq, ← hU_range i,
      openCoverMeasureEntropy_eq_iInf_clopen hμ_mp (hU_open i) (hU_cov i)]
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
      intro s
      induction s using Finset.induction_on with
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
      ≤ ∑ i : Fin (m + 1), a i * (romagnoliOpenCoverEntropy (T 0) μ₀ (𝒱 i) + δ) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hβ_approx i) (ha_nn i)
    _ = (∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) μ₀ (𝒱 i)) + A_sum * δ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
    _ ≤ (∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) μ₀ (𝒱 i)) + ε := by
        refine add_le_add_right ?_ _
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have h1 : A_sum * δ ≤ (((m + 1 : ℕ) : ℝ) * (A_sum + 1)) * δ :=
          mul_le_mul_of_nonneg_right (by nlinarith) hδ_pos.le
        have h2 : (((m + 1 : ℕ) : ℝ) * (A_sum + 1)) * δ = ε := by dsimp only [δ]; field_simp
        exact h1.trans_eq h2

/-- **Theorem 4.9, Case 1** (Upper variational inequality for invertible zero-dimensional
systems): let $(X_i, T_i)_{i=0}^m$ be a factor tower of compact Hausdorff dynamical systems with
$(X_0, T_0)$ invertible (`e₀ : X 0 ≃ₜ X 0` with `⇑e₀ = T 0`), metrizable, and zero-dimensional
(`TotallyDisconnectedSpace (X 0)`). For any valid weights $\mathbf{a} = (a_0, \dots, a_m)$,
finite open covers $\mathcal{U}_i$ of $X_i$, and $f \in C(X_0, \mathbb{R})$, there exists an
ergodic $T_0$-invariant Borel probability measure $\mu$ on $X_0$ such that
$$P_W^{\mathbf{a}}(T_0, \{\mathcal{U}_i\}_{i=0}^m, f) \le
  \sum_{i=0}^m a_i h_\mu\Bigl(T_0, \bigvee_{j=i}^m \tau_j^{-1}\mathcal{U}_j\Bigr) +
  2 w_f\Bigl(\bigvee_{j=0}^m \tau_j^{-1}\mathcal{U}_j\Bigr) + \int f\,d\mu.$$ -/
theorem local_weighted_variational_upper_zeroDim_invertible {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    [MetrizableSpace (X 0)] [MeasurableSpace (X 0)] [BorelSpace (X 0)]
    [TotallyDisconnectedSpace (X 0)] [Nonempty (X 0)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (hτ : IsFactorTower T τ)
    (e₀ : X 0 ≃ₜ X 0) (he₀ : (e₀ : X 0 → X 0) = T 0)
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
  have hne_top : avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f ≠ ⊤ :=
    avgLocalWeightedPressure_ne_top_of_finite T τ hτ ha 𝒰 h𝒰_fin h𝒰_cov f
  induction hP : avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f using EReal.rec with
  | bot =>
    obtain ⟨μ, hμ_prob, hμ_mp, hμ_erg⟩ := exists_ergodic_of_compact_metrizable hT₀_cont
    exact ⟨μ, hμ_prob, hμ_mp, hμ_erg, bot_le⟩
  | top => exact absurd hP hne_top
  | coe h₀ =>
    let c : ℝ := max 0 (1 - h₀)
    let f' : C(X 0, ℝ) := ⟨fun x ↦ f x + c, f.continuous.add continuous_const⟩
    let h : ℝ := h₀ + c
    have hh_ge1 : 1 ≤ h := by dsimp only [h, c]; linarith [le_max_right 0 (1 - h₀)]
    have hP_f' : avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f' = (h : EReal) := by
      have hshift := avgLocalWeightedPressure_add_const (T 0) τ ha 𝒰 Set.univ f c
      rwa [hP, ← EReal.coe_add] at hshift
    obtain ⟨μ₀, hμ₀_prob, hμ_mp, hμ₀_ineq⟩ := zeroDim_exists_invariant_measure
      T τ hτ e₀ he₀ ha 𝒰 h𝒰_fin h𝒰_cov f' hh_ge1 hP_f'
    let 𝒱 : Fin (m + 1) → Set (Set (X 0)) := fun i ↦ tailCoverJoin τ 𝒰 i
    have h𝒱_fin (i : Fin (m + 1)) : (𝒱 i).Finite := finite_tailCoverJoin τ h𝒰_fin i
    have h𝒱_cov (i : Fin (m + 1)) : IsOpenCover Set.univ (𝒱 i) :=
      isOpenCover_tailCoverJoin hτ h𝒰_cov i
    let w_f : ℝ := coverOscillation (𝒱 0) f'
    let κ := ergodicComponentKernel μ₀ (T 0)
    let G (ω : X 0) : ℝ :=
      (∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) (κ ω) (𝒱 i)) + ∫ x, f' x ∂(κ ω)
    have hf'_int : Integrable (fun x ↦ f' x) μ₀ :=
      f'.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f')
    have hcond_ae : μ₀[f' | MeasurableSpace.invariants (T 0)] =ᵐ[μ₀] fun ω ↦ ∫ x, f' x ∂(κ ω) :=
      condExp_invariants_ae_eq_integral_ergodicComponentKernel (T 0) hf'_int
    have hent_int (i : Fin (m + 1)) :
        Integrable (fun ω ↦ a i * romagnoliOpenCoverEntropy (T 0) (κ ω) (𝒱 i)) μ₀ :=
      (integrable_romagnoliOpenCoverEntropy_ergodicComponent hμ_mp (h𝒱_fin i)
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
        (∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) μ₀ (𝒱 i)) + ∫ x, f' x ∂μ₀ := by
      dsimp only [G]
      rw [integral_add hsum_int (integrable_condExp.congr hcond_ae), hsum_int_eq,
        ← integral_congr_ae hcond_ae, integral_condExp (MeasurableSpace.invariants_le (T 0))]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul,
        ← romagnoliOpenCoverEntropy_eq_integral_ergodicComponent hμ_mp (h𝒱_fin i) (h𝒱_cov i)]
    suffices hmain : ∃ θ : Measure (X 0), IsProbabilityMeasure θ ∧ MeasurePreserving (T 0) θ θ ∧
        Ergodic (T 0) θ ∧
        h ≤ ∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) θ (𝒱 i) +
          2 * w_f + ∫ x, f' x ∂θ by
      obtain ⟨θ, hθ_prob, hθ_mp, hθ_erg, hθ_ineq⟩ := hmain
      refine ⟨θ, hθ_prob, hθ_mp, hθ_erg, EReal.coe_le_coe_iff.mpr ?_⟩
      have hf'_coe : (f' : X 0 → ℝ) = fun x ↦ f x + c := rfl
      have hosc : w_f = coverOscillation (𝒱 0) f := by
        dsimp only [w_f]; rw [hf'_coe, coverOscillation_add_const]
      have hint : ∫ x, f' x ∂θ = (∫ x, f x ∂θ) + c := by
        rw [hf'_coe, integral_add (f.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace f)) (integrable_const c),
          integral_const, probReal_univ, smul_eq_mul, one_mul]
      dsimp only [h] at hθ_ineq; rw [hosc, hint] at hθ_ineq; linarith
    by_contra hno; push Not at hno
    have hae_lt : ∀ᵐ ω ∂μ₀, 0 < (h - 2 * w_f) - G ω :=
      (ae_ergodic_ergodicComponentKernel hμ_mp).mono fun ω hω ↦ by
        have hlt := hno (ergodicComponentKernel μ₀ (T 0) ω) inferInstance
          hω.toMeasurePreserving hω
        dsimp only [G]; linarith
    have hpos_int : 0 < ∫ ω, ((h - 2 * w_f) - G ω) ∂μ₀ := by
      refine (integral_pos_iff_support_of_nonneg_ae (hae_lt.mono fun _ h ↦ h.le)
        ((integrable_const _).sub hG_int)).mpr ?_
      have hsupp : Function.support (fun ω ↦ (h - 2 * w_f) - G ω) =ᵐ[μ₀]
          (Set.univ : Set (X 0)) := by
        filter_upwards [hae_lt] with ω hω
        simp [Function.mem_support, hω.ne']
      rw [measure_congr hsupp, measure_univ]
      exact zero_lt_one
    rw [integral_sub (integrable_const _) hG_int, integral_const, probReal_univ,
      smul_eq_mul, one_mul, hG_mean] at hpos_int
    linarith

end Papers.arxiv_2307_08021

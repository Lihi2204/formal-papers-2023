module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Henry W. J. Reeve,
   Timothy I. Cannings, Richard J. Samworth, "Isotonic subgroup selection", arXiv:2305.04852
   (v1), https://arxiv.org/abs/2305.04852. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2305_04852.MeijerGoemanBottleneck

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.GaussianTail.TaylorBounds

/-!
# Concentration and Uniform LIL `p`-Value Bounds for the Meijer–Goeman Construction

This module formalizes the high-probability events `Ω₁, Ω₂, Ω₃, Ω₄` (Lemmas 27–30) from
Appendix C.2 of Müller, Reeve, Cannings, and Samworth (`arXiv:2305.04852v1`), proved under
standard Lean axioms:

1. Multiplicative Chernoff lower-tail bound ensuring every discrete atom `z_j` occurs in the
   `m`-subsample (`lemma_negativeMG_chernoff`, Lemma 27).
2. Conditional LIL lower bound on the `p`-values at the maximal atoms `z_{(1, q)}` and `z_{(2, q)}`
   (`lemma_negativeMG_grid_pvalues`, Lemma 28).
3. Boundary slice geometry (`mgSliceB`), logarithmic penalty weight (`mgWeightW`), and
   multiplicative Chernoff upper-tail bound on sample counts in `B_j`
   (`lemma_negativeMG_chernoff_superlevelset`, Lemma 29).
4. Uniform conditional LIL lower bound `p_i > α / 2^(q - 1)` across all subsample points in the
   margin strip `superLevelSet τ \ superLevelSet (τ + lam * s^γ)` (`lemma_negativeMG_uniform`,
   Lemma 30).

## Main declarations

* `Papers.«arxiv-2305.04852».lemma_negativeMG_chernoff`,
  `Papers.«arxiv-2305.04852».lemma_negativeMG_grid_pvalues`:
  events `Ω₁` and `Ω₂` (Lemmas 27 and 28).
* `Papers.«arxiv-2305.04852».mgSliceB`, `Papers.«arxiv-2305.04852».mgSliceB_def`,
  `Papers.«arxiv-2305.04852».mem_mgSliceB_iff`, `Papers.«arxiv-2305.04852».mgWeightW`,
  `Papers.«arxiv-2305.04852».mgWeightW_def`, `Papers.«arxiv-2305.04852».mgWeightW_pos`,
  `Papers.«arxiv-2305.04852».lemma_negativeMG_chernoff_superlevelset`,
  `Papers.«arxiv-2305.04852».lemma_negativeMG_uniform`:
  boundary slices `B_j`, weight `w_{n, m, δ}`, and events `Ω₃` and `Ω₄` (Lemmas 29 and 30).
-/

public section

namespace Papers.arxiv_2305_04852

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Section 3: High-Probability Events `Ω₁, Ω₂, Ω₃, Ω₄` (Lemmas 27–30) -/

private lemma mg_measureReal_biUnion_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (E : ι → Set Ω) :
    μ.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, μ.real (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hunion : (⋃ i ∈ insert a t, E i) = E a ∪ ⋃ i ∈ t, E i := by simp
    rw [hunion, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add_right ih _)

private lemma mg_pi_indicator_chernoff {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (s : Finset (Fin N)) {B : Set α} [DecidablePred (· ∈ B)]
    (hB : MeasurableSet B) {δc : ℝ} (hδc : 0 ≤ δc) :
    (Measure.pi fun _ : Fin N ↦ μ).real
        {X : Fin N → α | ((s.filter fun i ↦ X i ∈ B).card : ℝ) ≤ (1 - δc) * (s.card * μ.real B)} ≤
      Real.exp (-(s.card * μ.real B) * δc ^ 2 / 2) ∧
    (Measure.pi fun _ : Fin N ↦ μ).real
        {X : Fin N → α | (1 + δc) * (s.card * μ.real B) ≤ ((s.filter fun i ↦ X i ∈ B).card : ℝ)} ≤
      Real.exp (-(s.card * μ.real B) * δc ^ 2 / (2 + 2 * δc / 3)) := by
  let μN := Measure.pi fun _ : Fin N ↦ μ
  let Z : Fin N → (Fin N → α) → ℝ := fun i X ↦ B.indicator (1 : α → ℝ) (X i)
  have hmeas_g : Measurable (B.indicator (1 : α → ℝ)) := measurable_const.indicator hB
  have hmeas_Z : ∀ i : Fin N, Measurable (Z i) := fun i ↦ hmeas_g.comp (measurable_pi_apply i)
  have hindep : iIndepFun Z μN := iIndepFun_pi fun _ ↦ hmeas_g.aemeasurable
  have h01 : ∀ i ∈ s, ∀ᵐ X ∂μN, Z i X ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦
    Filter.Eventually.of_forall fun X ↦ by by_cases h : X i ∈ B <;> simp [Z, h]
  have hint_eq : ∀ i : Fin N, μN[Z i] = μ.real B := fun i ↦ by
    have hmp := (measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq
    have h1 := integral_map (μ := μN) (φ := Function.eval i)
      (measurable_pi_apply i).aemeasurable hmeas_g.aestronglyMeasurable
    rw [hmp, integral_indicator_one hB] at h1; simpa [Z] using h1.symm
  have hsum_int : ∑ i ∈ s, μN[Z i] = s.card * μ.real B := by simp [hint_eq]
  have hcard_eq : ∀ X : Fin N → α, ((s.filter fun i ↦ X i ∈ B).card : ℝ) = ∑ i ∈ s, Z i X := by
    intro X
    simp only [Z, Set.indicator_apply, Pi.one_apply, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  exact ⟨by simpa only [μN, hsum_int, hcard_eq] using
      hindep.measureReal_sum_le_one_sub_mul_le_exp (fun i _ ↦ (hmeas_Z i).aemeasurable) h01 hδc,
    by simpa only [μN, hsum_int, hcard_eq] using
      hindep.measureReal_sum_ge_one_add_mul_le_exp (fun i _ ↦ (hmeas_Z i).aemeasurable) h01 hδc⟩

private lemma mg_iIndepFun_nat_of_lt_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (K : ℕ) {f : {j : ℕ // j < K} → Ω → ℝ} (hf : iIndepFun f μ) :
    iIndepFun (fun j ω ↦ if hj : j < K then f ⟨j, hj⟩ ω else 0) μ := by
  classical
  let Z : ℕ → Ω → ℝ := fun j ω ↦ if hj : j < K then f ⟨j, hj⟩ ω else 0
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hs
  by_cases hex : ∃ j ∈ S, ¬(j < K) ∧ (0 : ℝ) ∉ sets j
  · obtain ⟨j₀, hj₀S, hj₀K, h0not⟩ := hex
    have hpre0 : Z j₀ ⁻¹' sets j₀ = ∅ := by ext ω; simp [Z, hj₀K, h0not]
    have hinter0 : (⋂ j ∈ S, Z j ⁻¹' sets j) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun ω hω ↦ by have hm := Set.mem_iInter₂.mp hω j₀ hj₀S; rwa [hpre0] at hm
    rw [hinter0, measure_empty, Finset.prod_eq_zero hj₀S (by rw [hpre0, measure_empty])]
  · push Not at hex
    let T : Finset {j : ℕ // j < K} := S.subtype (· < K)
    have hinter_eq : (⋂ j ∈ S, Z j ⁻¹' sets j) = ⋂ q ∈ T, f q ⁻¹' sets q.1 := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_subtype, T]
      exact ⟨fun h q hqS ↦ by simpa [Z, q.2] using h q.1 hqS, fun h j hjS ↦ by
        by_cases hjK : j < K
        · simpa [Z, hjK] using h ⟨j, hjK⟩ hjS
        · simp [Z, hjK, hex j hjS (Nat.le_of_not_lt hjK)]⟩
    rw [hinter_eq, hf.measure_inter_preimage_eq_mul T (sets := fun q ↦ sets q.1)
      (fun q hq ↦ hs q.1 (Finset.mem_subtype.mp hq))]
    have hsub_prod : (∏ q ∈ T, μ (f q ⁻¹' sets q.1)) =
        ∏ j ∈ S.filter (· < K), μ (Z j ⁻¹' sets j) :=
      Finset.prod_bij (fun q _ ↦ q.1)
        (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hq, q.2⟩)
        (fun a _ b _ hab ↦ Subtype.ext hab)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩,
          Finset.mem_subtype.mpr (Finset.mem_filter.mp hj).1, rfl⟩)
        fun q _ ↦ by have hZ : Z q.1 = f q := by ext ω; simp [Z, q.2]
                     rw [hZ]
    have hrest : ∏ j ∈ S.filter (fun j ↦ ¬(j < K)), μ (Z j ⁻¹' sets j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        rw [Finset.mem_filter] at hj
        have huniv : Z j ⁻¹' sets j = Set.univ := by
          ext ω; simp [Z, hj.2, hex j hj.1 (Nat.le_of_not_lt hj.2)]
        rw [huniv, measure_univ]
    have hsplit := Finset.prod_filter_mul_prod_filter_not S (· < K) (fun j ↦ μ (Z j ⁻¹' sets j))
    rw [hsub_prod]; rw [hrest, mul_one] at hsplit; simpa only [Z] using hsplit

private lemma mg_howard_list_bound {d q n : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    {σ τ γ lam M : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hlam : 0 < lam) (hM : 0 < M)
    (X : Fin n → (Fin d → ℝ)) {L : List (Fin n)} (hL : L.Nodup)
    {δ' : ℝ} (hδ' : δ' ∈ Set.Ioo (0 : ℝ) 1) :
    let P := mgLaw d q σ τ γ lam M
    (Measure.pi fun i : Fin n ↦ P.cond (X i)).real
      {y : Fin n → ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ L.length ∧
        issLILBoundary δ' k ≤
          ((L.take k).map (fun i ↦ (y i - P.regFun (X i)) / σ)).sum} ≤ δ' := by
  let P := mgLaw d q σ τ γ lam M
  have hP_mon : P ∈ classMon d σ :=
    (lemma_negativeMG_distribution hd hq τ hσ hγ hlam hM
      (le_rfl : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ d)).1
  obtain ⟨hP_prob, _, hsubG⟩ := mem_classMon_iff.mp hP_mon
  let _ : ∀ i : Fin n, IsProbabilityMeasure (P.cond (X i)) :=
    fun i ↦ hP_prob.isProbabilityMeasure_cond (X i)
  let μY : Measure (Fin n → ℝ) := Measure.pi fun i : Fin n ↦ P.cond (X i)
  let W : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦ (y i - P.regFun (X i)) / σ
  let Z : ℕ → (Fin n → ℝ) → ℝ := fun j y ↦ if hj : j < L.length then W (L[j]'hj) y else 0
  have hW_indep : iIndepFun W μY :=
    iIndepFun_pi fun _ ↦ (((measurable_id.sub measurable_const).div_const σ).aemeasurable)
  have hidx_inj : Function.Injective (fun r : {j : ℕ // j < L.length} ↦ L[r.1]'r.2) :=
    fun a b hab ↦ Subtype.ext (hL.getElem_inj_iff.mp hab)
  have hZ_indep : iIndepFun Z μY :=
    mg_iIndepFun_nat_of_lt_zero L.length (hW_indep.precomp hidx_inj)
  have hZ_subG : ∀ j : ℕ, HasSubgaussianMGF (Z j) 1 μY := fun j ↦ by
    by_cases hj : j < L.length
    · let i₀ : Fin n := L[j]'hj
      have hZ_eq : Z j = (fun u : ℝ ↦ σ⁻¹ * (u - P.regFun (X i₀))) ∘ Function.eval i₀ := by
        ext y; simp [Z, hj, W, i₀, div_eq_inv_mul]
      rw [hZ_eq]
      have h1 : HasSubgaussianMGF (fun u : ℝ ↦ σ⁻¹ * (u - P.regFun (X i₀))) 1 (P.cond (X i₀)) := by
        convert (hsubG (X i₀)).const_mul σ⁻¹ using 2; ext
        change (1 : ℝ) = σ⁻¹ ^ 2 * σ ^ 2
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ.ne')]
      have hmp := (measurePreserving_eval (fun i : Fin n ↦ P.cond (X i)) i₀).map_eq
      exact HasSubgaussianMGF.of_map (measurable_pi_apply i₀).aemeasurable
        (by simpa only [μY, hmp] using h1)
    · have hZ0 : Z j = fun _ ↦ 0 := by ext y; simp [Z, hj]
      rw [hZ0]; refine ⟨fun _ ↦ by simp, fun t ↦ ?_⟩
      simp only [mgf, mul_zero, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one]
      exact Real.one_le_exp (by positivity)
  have hlist_eq : ∀ (y : Fin n → ℝ) {k : ℕ}, k ≤ L.length →
      ((L.take k).map (fun i ↦ W i y)).sum = ∑ j ∈ Finset.range k, Z j y := by
    intro y k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < L.length := Nat.lt_of_succ_le hk
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton, Finset.sum_range_succ,
        ih hk_lt.le]
      simp [Z, hk_lt]
  have hsub_ev : {y : Fin n → ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ L.length ∧
        issLILBoundary δ' k ≤ ((L.take k).map (fun i ↦ (y i - P.regFun (X i)) / σ)).sum} ⊆
      {y : Fin n → ℝ | ∃ k : ℕ, 1 ≤ k ∧ issLILBoundary δ' k ≤ ∑ j ∈ Finset.range k, Z j y} := by
    rintro y ⟨k, hk1, hkL, hge⟩
    exact ⟨k, hk1, by rwa [← hlist_eq y hkL]⟩
  exact (measureReal_mono hsub_ev).trans (howard_uniform_bound_lil hZ_indep hZ_subG hδ')

private lemma mg_log_two_gt_693_div_1000 : (693 / 1000 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt two_pos]
  have h1 : (1 / 2 : ℝ) < Real.expNegTaylorPoly 8 (693 / 1000) := by
    rw [Real.expNegTaylorPoly_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, zero_add]
    norm_num
  have h2 := h1.trans_le (Real.expNegTaylorPoly_even_le_exp_neg 4 (t := 693 / 1000) (by norm_num))
  have hm := mul_lt_mul_of_pos_left h2 (mul_pos two_pos (Real.exp_pos (693 / 1000 : ℝ)))
  have hexp : 2 * Real.exp (693 / 1000 : ℝ) * Real.exp (-(693 / 1000 : ℝ)) = 2 := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linarith

private lemma mg_log_log_two_mul_le_fifth {k : ℕ} (hk : 1 ≤ k) :
    Real.log (Real.log (2 * (k : ℝ))) ≤ (1 / 5 : ℝ) * (k : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hl2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp two_pos]
      have h := Real.sum_le_exp_of_nonneg zero_le_one 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.cast_one, Nat.cast_mul, zero_add, one_pow, div_one] at h
      linarith
    have hneg : Real.log (Real.log 2) ≤ 0 := Real.log_nonpos (Real.log_nonneg (by norm_num)) hl2.le
    rw [Nat.cast_one, mul_one, mul_one]; linarith
  · have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hlog2_pos : 0 < Real.log (2 * (k : ℝ)) := Real.log_pos (by linarith)
    rw [Real.log_le_iff_le_exp hlog2_pos, Real.log_le_iff_le_exp (by positivity)]
    set x : ℝ := (1 / 5 : ℝ) * (k : ℝ)
    have hx : (2 / 5 : ℝ) ≤ x := by dsimp [x]; linarith
    have hp1 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, zero_add, pow_zero, pow_one, div_one] at hp1
    set u : ℝ := Real.exp x
    have hu_ge : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ u := by dsimp [u]; norm_num at hp1; linarith
    have hp2 := Real.sum_le_exp_of_nonneg (Real.exp_nonneg x) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, zero_add, pow_zero, pow_one, div_one] at hp2
    have hexpu_ge : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 ≤ Real.exp u := by
      dsimp [u] at hp2 ⊢; norm_num at hp2; linarith
    have hpoly_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
        1 + a + a ^ 2 / 2 + a ^ 3 / 6 + a ^ 4 / 24 + a ^ 5 / 120 ≤
        1 + b + b ^ 2 / 2 + b ^ 3 / 6 + b ^ 4 / 24 + b ^ 5 / 120 := fun {a b} ha hab ↦ by
      have h2 := pow_le_pow_left₀ ha hab 2; have h3 := pow_le_pow_left₀ ha hab 3
      have h4 := pow_le_pow_left₀ ha hab 4; have h5 := pow_le_pow_left₀ ha hab 5
      linarith
    have h10x : 2 * (k : ℝ) = 10 * x := by dsimp [x]; ring
    by_cases hk5 : k < 5
    · rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl
      · have hle := hpoly_mono (a := 1 + x + x ^ 2 / 2 + x ^ 3 / 6) (b := u) (by positivity) hu_ge
        have hxval : x = 2 / 5 := by dsimp [x]; norm_num
        rw [hxval] at hle; norm_num at hle ⊢; linarith
      · have hle := hpoly_mono (a := 1 + x + x ^ 2 / 2 + x ^ 3 / 6) (b := u) (by positivity) hu_ge
        have hxval : x = 3 / 5 := by dsimp [x]; norm_num
        rw [hxval] at hle; norm_num at hle ⊢; linarith
      · have hle := hpoly_mono (a := 1 + x + x ^ 2 / 2 + x ^ 3 / 6) (b := u) (by positivity) hu_ge
        have hxval : x = 4 / 5 := by dsimp [x]; norm_num
        rw [hxval] at hle; norm_num at hle ⊢; linarith
    · have hx1 : (1 : ℝ) ≤ x := by
        have hk5' : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 5 ≤ k by omega)
        dsimp [x]; linarith
      set t : ℝ := x - 1; have ht : 0 ≤ t := by dsimp [t]; linarith
      have hw : 1 + 3 / 2 * x ≤ u := by nlinarith
      have hle := hpoly_mono (a := 1 + 3 / 2 * x) (b := u) (by positivity) hw
      have hpos4 : 0 ≤ (1 + (1 + 3 / 2 * x) + (1 + 3 / 2 * x) ^ 2 / 2 +
          (1 + 3 / 2 * x) ^ 3 / 6 + (1 + 3 / 2 * x) ^ 4 / 24) - 10 * x := by
        have hrew : (1 + (1 + 3 / 2 * x) + (1 + 3 / 2 * x) ^ 2 / 2 +
            (1 + 3 / 2 * x) ^ 3 / 6 + (1 + 3 / 2 * x) ^ 4 / 24) - 10 * x =
            (329 / 384) + (123 / 32) * t + (477 / 64) * t ^ 2 +
            (63 / 32) * t ^ 3 + (27 / 128) * t ^ 4 := by dsimp [t]; ring
        rw [hrew]; positivity
      have hw5 : 0 ≤ (1 + 3 / 2 * x) ^ 5 / 120 := by positivity
      linarith

/-- Multiplicative Chernoff bound ensuring every grid atom `z_j` appears in the `m`-subsample
(`\label{lemma:negativeMG_chernoff}`, `ISS.tex:2466-2490`). -/
theorem lemma_negativeMG_chernoff {d m n q : ℕ} (hd : 2 ≤ d) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hm1 : 1 ≤ m) (hm : m ≤ n) (hq1 : 1 ≤ q)
    (hq : (q : ℝ) ≤ (m : ℝ) / (32 * logPlus ((m : ℝ) / δ))) :
    (Measure.pi fun _ : Fin n ↦ mgMarginal d q).real
      ({X : Fin n → (Fin d → ℝ) |
        ∀ j : Fin 2 × Fin q, ∃ i : Fin m, X (Fin.castLE hm i) = mgGridAtom d q j}ᶜ) ≤
      δ / 4 := by
  classical
  let s : Finset (Fin n) := Finset.univ.image (Fin.castLE hm)
  have hs_card : s.card = m := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_fin]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hlp_pos : 0 < logPlus ((m : ℝ) / δ) := logPlus_pos _
  have h2d_ge : (4 : ℝ) ≤ (2 : ℝ) ^ d :=
    (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) hd)
  let p_atom : ℝ := ((2 : ℝ) ^ d - 1) / ((2 : ℝ) ^ (d + 1) * (q : ℝ))
  have hp_ge : 3 / (8 * (q : ℝ)) ≤ p_atom := by
    dsimp [p_atom]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d := by ring
    nlinarith
  have hmp_pos : 0 < (m : ℝ) * p_atom := mul_pos hm_pos (lt_of_lt_of_le (by positivity) hp_ge)
  have hcov : ({X : Fin n → (Fin d → ℝ) |
        ∀ j : Fin 2 × Fin q, ∃ i : Fin m, X (Fin.castLE hm i) = mgGridAtom d q j}ᶜ) ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin 2 × Fin q)),
        {X : Fin n → (Fin d → ℝ) |
          ((s.filter fun i ↦ X i ∈ ({mgGridAtom d q j} : Set (Fin d → ℝ))).card : ℝ) ≤
            (1 - (1 / 2 : ℝ)) * ((s.card : ℝ) *
              (mgMarginal d q).real {mgGridAtom d q j})} := by
    intro X hX; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists] at hX
    obtain ⟨j, hj⟩ := hX; refine Set.mem_biUnion (Finset.mem_univ j) ?_
    have hemp : (s.filter fun i ↦ X i ∈ ({mgGridAtom d q j} : Set (Fin d → ℝ))) = ∅ := by
      ext i; simp only [Finset.mem_filter, s, Finset.mem_image, Finset.mem_univ, true_and,
        Set.mem_singleton_iff, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨k, rfl⟩; exact hj k
    simp only [Set.mem_ofPred_eq, hemp, Finset.card_empty, Nat.cast_zero, hs_card,
      mgMarginal_real_singleton_atom hd hq1 j]
    exact mul_nonneg (by norm_num) hmp_pos.le
  have hsingle : ∀ j : Fin 2 × Fin q, (Measure.pi fun _ : Fin n ↦ mgMarginal d q).real
        {X : Fin n → (Fin d → ℝ) |
          ((s.filter fun i ↦ X i ∈ ({mgGridAtom d q j} : Set (Fin d → ℝ))).card : ℝ) ≤
            (1 - (1 / 2 : ℝ)) * ((s.card : ℝ) *
              (mgMarginal d q).real {mgGridAtom d q j})} ≤
        Real.exp (-logPlus ((m : ℝ) / δ)) := fun j ↦ by
    have hch := (mg_pi_indicator_chernoff (mgMarginal d q) s
      (measurableSet_singleton (mgGridAtom d q j)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).1
    have hset_eq : {X : Fin n → (Fin d → ℝ) | ((@Finset.filter (Fin n)
            (fun i ↦ X i ∈ ({mgGridAtom d q j} : Set (Fin d → ℝ))) _ s).card : ℝ) ≤
            (1 - (1 / 2 : ℝ)) * ((s.card : ℝ) * (mgMarginal d q).real {mgGridAtom d q j})} =
        {X : Fin n → (Fin d → ℝ) |
          ((s.filter fun i ↦ X i ∈ ({mgGridAtom d q j} : Set (Fin d → ℝ))).card : ℝ) ≤
            (1 - (1 / 2 : ℝ)) * ((s.card : ℝ) * (mgMarginal d q).real {mgGridAtom d q j})} := by
      ext X; simp only [Set.mem_ofPred_eq]
    rw [← hset_eq]; refine hch.trans ?_
    rw [hs_card, mgMarginal_real_singleton_atom hd hq1 j]; refine Real.exp_le_exp.mpr ?_
    have hq_mul : (q : ℝ) * (32 * logPlus ((m : ℝ) / δ)) ≤ (m : ℝ) :=
      (le_div_iff₀ (by positivity)).mp hq
    have hrate1 : logPlus ((m : ℝ) / δ) ≤ (3 / 64 : ℝ) * (m : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]; nlinarith [one_le_logPlus ((m : ℝ) / δ)]
    have hrate2 : (3 / 64 : ℝ) * (m : ℝ) / (q : ℝ) ≤
        (m : ℝ) * p_atom * (1 / 2 : ℝ) ^ 2 / 2 := by
      calc (3 / 64 : ℝ) * (m : ℝ) / (q : ℝ)
          = (m : ℝ) * (3 / (8 * (q : ℝ))) * (1 / 2 : ℝ) ^ 2 / 2 := by ring
        _ ≤ (m : ℝ) * p_atom * (1 / 2 : ℝ) ^ 2 / 2 := by
            have hm_hp := mul_le_mul_of_nonneg_left hp_ge hm_pos.le; linarith only [hm_hp]
    have hneg_eq : -((m : ℝ) * p_atom) * (1 / 2 : ℝ) ^ 2 / 2 =
        -((m : ℝ) * p_atom * (1 / 2 : ℝ) ^ 2 / 2) := by ring
    rw [hneg_eq]; linarith only [hrate1, hrate2]
  have hunion := (measureReal_mono hcov (measure_ne_top _ _)).trans
    ((mg_measureReal_biUnion_le _ Finset.univ _).trans
      (Finset.sum_le_sum fun j _ ↦ hsingle j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hunion
  refine hunion.trans ?_
  have h2q_le : 2 * (q : ℝ) ≤ (m : ℝ) / 4 := by
    have hq_mul := (le_div_iff₀ (by positivity)).mp hq; nlinarith [one_le_logPlus ((m : ℝ) / δ)]
  have hexp_le : Real.exp (-logPlus ((m : ℝ) / δ)) ≤ δ / (m : ℝ) := by
    rw [Real.exp_neg]
    have hmax_pos : 0 < max ((m : ℝ) / δ) (Real.exp 1) :=
      (Real.exp_pos 1).trans_le (le_max_right _ _)
    have hge : (m : ℝ) / δ ≤ Real.exp (logPlus ((m : ℝ) / δ)) := by
      rw [logPlus_def, Real.exp_log hmax_pos]; exact le_max_left _ _
    have hδ_pos : 0 < δ := hδ.1
    have hinv := inv_anti₀ (by positivity : 0 < (m : ℝ) / δ) hge; rwa [inv_div] at hinv
  have hδ_pos : 0 < δ := hδ.1
  calc 2 * (q : ℝ) * Real.exp (-logPlus ((m : ℝ) / δ))
      ≤ ((m : ℝ) / 4) * (δ / (m : ℝ)) :=
        mul_le_mul h2q_le hexp_le (Real.exp_nonneg _) (by positivity)
    _ = δ / 4 := by field_simp [hm_pos.ne']

/-- Conditional LIL `p`-value bound at the maximal grid atoms `z_{(1, q)}` and `z_{(2, q)}`
(`\label{lemma:negativeMG_grid_pvalues}`, `ISS.tex:2493-2533`). -/
theorem lemma_negativeMG_grid_pvalues {d q n m : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    {α δ σ τ γ lam M : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    (hm : m ≤ n) (hσ : 0 < σ) (hγ : 0 < γ) (hlam : 0 < lam)
    (hM : (1.7 : ℝ) * σ * Real.sqrt (Real.log ((41.6 : ℝ) / δ)) ≤ M)
    {X : Fin n → (Fin d → ℝ)} {i_star : Fin 2 → Fin m}
    (hi_eq : ∀ c : Fin 2,
      X (Fin.castLE hm (i_star c)) = mgGridAtom d q (c, ⟨q - 1, by omega⟩)) :
    ((mgLaw d q σ τ γ lam M).condSampleMeasure X).real
      ({𝒟 : Sample d n |
        ∀ c : Fin 2, α < pHat (𝒟 (Fin.castLE hm (i_star c))).1 σ τ 𝒟}ᶜ) ≤ δ / 4 := by
  let P := mgLaw d q σ τ γ lam M
  have hlog416_pos : 0 < Real.log ((41.6 : ℝ) / δ) :=
    Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hP_prob : IsJointProbLaw P := isJointProbLaw_mgLaw d q σ τ γ lam M
  have hmeas_E : MeasurableSet
      ({𝒟 : Sample d n | ∀ c : Fin 2, α < pHat (𝒟 (Fin.castLE hm (i_star c))).1 σ τ 𝒟}ᶜ) := by
    have heq : {𝒟 : Sample d n | ∀ c : Fin 2, α < pHat (𝒟 (Fin.castLE hm (i_star c))).1 σ τ 𝒟} =
        ⋂ c : Fin 2, {𝒟 : Sample d n | α < pHat (𝒟 (Fin.castLE hm (i_star c))).1 σ τ 𝒟} := by
      ext 𝒟; simp
    rw [heq]; exact (MeasurableSet.iInter fun c : Fin 2 ↦ measurableSet_lt measurable_const
      (measurable_pHat_samplePoint (Fin.castLE hm (i_star c)) σ τ)).compl
  change (P.condSampleMeasure X).real _ ≤ δ / 4
  rw [P.condSampleMeasure_real_apply X hmeas_E]
  let _ : ∀ i : Fin n, IsProbabilityMeasure (P.cond (X i)) :=
    fun i ↦ hP_prob.isProbabilityMeasure_cond (X i)
  let μY := Measure.pi fun i : Fin n ↦ P.cond (X i)
  have hcov : {y : Fin n → ℝ | (fun i ↦ (X i, y i)) ∈
        ({𝒟 : Sample d n | ∀ c : Fin 2, α < pHat (𝒟 (Fin.castLE hm (i_star c))).1 σ τ 𝒟}ᶜ)} ⊆
      ⋃ c ∈ (Finset.univ : Finset (Fin 2)),
        {y : Fin n → ℝ | ∃ k : ℕ, 1 ≤ k ∧
          k ≤ (orderedLowerIndex (X (Fin.castLE hm (i_star c))) X).length ∧
          issLILBoundary (δ / 8) k ≤
            (((orderedLowerIndex (X (Fin.castLE hm (i_star c))) X).take k).map
              (fun i ↦ (y i - P.regFun (X i)) / σ)).sum} := by
    intro y hy; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, not_lt] at hy
    obtain ⟨c, hc_le⟩ := hy; let x_c := X (Fin.castLE hm (i_star c))
    let L := orderedLowerIndex x_c X
    obtain ⟨k, hk_mem, hk_ge⟩ := (pHat_le_iff_exists_issLILBoundary_le hα.1 hα.2).mp hc_le
    rw [sampleCovariates_mk] at hk_mem; obtain ⟨hk1, hk_cnt⟩ := Finset.mem_Icc.mp hk_mem
    have hkL : k ≤ L.length := by simpa only [L, length_orderedLowerIndex] using hk_cnt
    refine Set.mem_biUnion (Finset.mem_univ c) ⟨k, hk1, hkL, ?_⟩
    have hpos_S : 0 < martingaleSum x_c σ τ (fun i ↦ (X i, y i)) k :=
      (issLILBoundary_pos hα.1 hα.2.le hk1).trans_le hk_ge
    rw [martingaleSum_eq_listSum, sampleCovariates_mk] at hpos_S
    have htake_len : (L.take k).length = k := List.length_take_of_le hkL
    have hshift : (((L.take k).map (fun i ↦ (y i - τ) / σ)).sum) + (k : ℝ) * (M / σ) =
        (((L.take k).map (fun i ↦ (y i - P.regFun (X i)) / σ)).sum) := by
      have hmap_eq : (L.take k).map (fun i ↦ (y i - P.regFun (X i)) / σ) =
          (L.take k).map (fun i ↦ (y i - τ) / σ + M / σ) := by
        refine List.map_congr_left fun i hi ↦ ?_
        have hle_xc : X i ≤ x_c := mem_orderedLowerIndex.mp (List.mem_of_mem_take hi)
        have hnot_le : ¬(mgOriginA d ≤ X i) := fun hA ↦ by
          have h1 := (hA ⟨1, by omega⟩).trans (hle_xc ⟨1, by omega⟩)
          have hxc1 : x_c ⟨1, by omega⟩ ≤ -(1 / 2 : ℝ) := by
            simpa [x_c, hi_eq c] using mgGridAtom_coord_one_le_neg_half hd (c, ⟨q - 1, by omega⟩)
          have hA1 : mgOriginA d ⟨1, by omega⟩ = 1 / 2 := by simp [mgOriginA_apply]
          linarith
        rw [mgLaw_regFun, mgRegFun_of_not_le d τ γ lam M hnot_le]; ring
      have hadd_sum : ∀ l : List (Fin n), (l.map (fun i ↦ (y i - τ) / σ + M / σ)).sum =
            (l.map (fun i ↦ (y i - τ) / σ)).sum + (l.length : ℝ) * (M / σ) := by
        intro l; induction l with
        | nil => simp
        | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons,
            Nat.cast_add, Nat.cast_one]; ring
      rw [hmap_eq, hadd_sum, htake_len]
    have hu_le : issLILBoundary (δ / 8) k ≤ (k : ℝ) * (M / σ) := by
      rw [issLILBoundary_def]; have hll := mg_log_log_two_mul_le_fifth hk1
      have h52 : (5.2 : ℝ) / (δ / 8) = (41.6 : ℝ) / δ := by ring
      rw [h52]
      have hlog_ge1 : 1 ≤ Real.log ((41.6 : ℝ) / δ) := by
        have h416 : Real.exp 1 ≤ (41.6 : ℝ) / δ := by
          have hexp1 : Real.exp 1 < 4 := by
            have ht := Real.expNegTaylorPoly_even_le_exp_neg 2 (t := 1) zero_le_one
            rw [Real.expNegTaylorPoly_def] at ht
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
              Nat.cast_one, Nat.cast_mul, zero_add] at ht
            have hlb : (1 / 4 : ℝ) < Real.exp (-1 : ℝ) := by norm_num at ht; linarith
            have hp := mul_lt_mul_of_pos_left hlb (mul_pos (by norm_num : (0 : ℝ) < 4)
              (Real.exp_pos 1))
            have he : 4 * Real.exp 1 * Real.exp (-1 : ℝ) = 4 := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
            linarith
          exact hexp1.le.trans (by rw [le_div_iff₀ hδ.1]; linarith [hδ.2])
        have hδ_pos : 0 < δ := hδ.1
        rwa [← Real.log_exp 1, Real.log_le_log_iff (Real.exp_pos 1) (by positivity)]
      have hrad : (k : ℝ) * (Real.log (Real.log (2 * (k : ℝ))) +
          (0.72 : ℝ) * Real.log ((41.6 : ℝ) / δ)) ≤
          (k : ℝ) ^ 2 * Real.log ((41.6 : ℝ) / δ) := by
        have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_real]
        nlinarith only [hk_real, hk_sq, hll, hlog_ge1]
      calc (1.7 : ℝ) * Real.sqrt ((k : ℝ) * (Real.log (Real.log (2 * (k : ℝ))) +
            (0.72 : ℝ) * Real.log ((41.6 : ℝ) / δ)))
          ≤ (1.7 : ℝ) * Real.sqrt ((k : ℝ) ^ 2 * Real.log ((41.6 : ℝ) / δ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by norm_num)
        _ = (k : ℝ) * ((1.7 : ℝ) * σ * Real.sqrt (Real.log ((41.6 : ℝ) / δ)) / σ) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; field_simp [hσ.ne']
        _ ≤ (k : ℝ) * (M / σ) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hM hσ.le) (by positivity)
    linarith only [hpos_S, hshift, hu_le]
  have hδ8 : δ / 8 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hunion := (measureReal_mono hcov (measure_ne_top _ _)).trans
    ((mg_measureReal_biUnion_le μY Finset.univ _).trans
      (Finset.sum_le_sum fun c _ ↦ mg_howard_list_bound hd hq hσ hγ hlam hM_pos X
        (nodup_orderedLowerIndex (X (Fin.castLE hm (i_star c))) X) hδ8))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hunion
  linarith only [hunion]

/-- Boundary slice `B_j = x_A + [0, 1/2]^{j-1} × [0, s] × [0, 1/2]^{d-j}` (`ISS.tex:2540`). -/
noncomputable def mgSliceB (d : ℕ) (s : ℝ) (j : Fin d) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun l : Fin d ↦
    Set.Icc (mgOriginA d l) (mgOriginA d l + if l = j then s else 1 / 2)

lemma mgSliceB_def (d : ℕ) (s : ℝ) (j : Fin d) :
    mgSliceB d s j = Set.pi Set.univ (fun l : Fin d ↦
      Set.Icc (mgOriginA d l) (mgOriginA d l + if l = j then s else 1 / 2)) := by rfl

@[simp]
lemma mem_mgSliceB_iff {d : ℕ} {s : ℝ} {j : Fin d} {x : Fin d → ℝ} :
    x ∈ mgSliceB d s j ↔
      ∀ l : Fin d, mgOriginA d l ≤ x l ∧ x l ≤ mgOriginA d l + if l = j then s else 1 / 2 := by
  simp only [mgSliceB, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]

lemma measurableSet_mgSliceB (d : ℕ) (s : ℝ) (j : Fin d) : MeasurableSet (mgSliceB d s j) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

lemma mgSliceB_subset_mgBoxA {d : ℕ} {s : ℝ} (hs : s ≤ 1 / 2) (j : Fin d) :
    mgSliceB d s j ⊆ mgBoxA d := fun x hx ↦
  mem_mgBoxA_iff.mpr fun l ↦ by
    have hxl := hx l (Set.mem_univ l)
    simp only [Set.mem_Icc] at hxl; exact ⟨hxl.1, hxl.2.trans (by split_ifs <;> linarith)⟩

lemma mgMarginal_real_mgSliceB {d q : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) (j : Fin d) :
    (mgMarginal d q).real (mgSliceB d s j) = s / (2 : ℝ) ^ (d - 1) := by
  rw [mgMarginal_real_of_subset_mgBoxA hd hq (measurableSet_mgSliceB d s j)
    (mgSliceB_subset_mgBoxA hs1 j), Measure.real, mgSliceB,
    mg_volume_pi_Icc _ _ fun l ↦ by split_ifs <;> linarith]
  have hsub : ∀ l : Fin d,
      mgOriginA d l + (if l = j then s else 1 / 2) - mgOriginA d l =
        if l = j then s else 1 / 2 := fun _ ↦ by ring
  simp_rw [hsub]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun l _ ↦ by split_ifs <;> positivity),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have herase : ∏ l ∈ Finset.univ.erase j, (if l = j then s else (1 / 2 : ℝ)) =
      (1 / 2 : ℝ) ^ (d - 1) := by
    calc ∏ l ∈ Finset.univ.erase j, (if l = j then s else (1 / 2 : ℝ))
        = ∏ _l ∈ Finset.univ.erase j, (1 / 2 : ℝ) :=
          Finset.prod_congr rfl fun l hl ↦ by simp [Finset.ne_of_mem_erase hl]
      _ = (1 / 2 : ℝ) ^ (d - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  simp only [↓reduceIte, herase, one_div_pow, mul_one_div]

/-- Logarithmic penalty weight `w_{n, m, δ} = 173.13 (\log_+ \log n + \log_+(m / δ))`
(`ISS.tex:2540, 2567`). -/
noncomputable def mgWeightW (n m : ℕ) (δ : ℝ) : ℝ :=
  (173.13 : ℝ) * (logPlus (Real.log (n : ℝ)) + logPlus ((m : ℝ) / δ))

lemma mgWeightW_def (n m : ℕ) (δ : ℝ) :
    mgWeightW n m δ = (173.13 : ℝ) * (logPlus (Real.log (n : ℝ)) + logPlus ((m : ℝ) / δ)) := by
  rfl

lemma mgWeightW_pos (n m : ℕ) (δ : ℝ) : 0 < mgWeightW n m δ :=
  mul_pos (by norm_num) (add_pos (logPlus_pos _) (logPlus_pos _))

private lemma mg_ncard_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] : {x : α | P x}.ncard = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext x; simp

/-- Multiplicative Chernoff bound on the superlevel boundary slices `B_j`
(`\label{lemma:negativeMG_chernoff_superlevelset}`, `ISS.tex:2539-2559`). -/
theorem lemma_negativeMG_chernoff_superlevelset {d n m q : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hq : 1 ≤ q) {δ σ γ lam s : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hσ : 0 < σ) (hγ : 0 < γ) (hlam : 0 < lam) (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hs_lo : (8 : ℝ) / (3 * (n : ℝ)) * Real.log (4 * (d : ℝ) / δ) ≤ s / (2 : ℝ) ^ (d - 1))
    (hs_hi : s / (2 : ℝ) ^ (d - 1) ≤
      σ ^ 2 / (2 * (n : ℝ) * lam ^ 2 * s ^ (2 * γ)) *
        ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m δ)) :
    (Measure.pi fun _ : Fin n ↦ mgMarginal d q).real
      ({X : Fin n → (Fin d → ℝ) |
        ∀ j : Fin d,
          (({i : Fin n | X i ∈ mgSliceB d s j}.ncard : ℝ) <
            σ ^ 2 / (lam ^ 2 * s ^ (2 * γ)) *
              ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m δ))}ᶜ) ≤ δ / 4 := by
  classical
  let _ := hσ; let _ := hγ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hδ_pos : 0 < δ := hδ.1
  have hcov : ({X : Fin n → (Fin d → ℝ) |
        ∀ j : Fin d,
          (({i : Fin n | X i ∈ mgSliceB d s j}.ncard : ℝ) <
            σ ^ 2 / (lam ^ 2 * s ^ (2 * γ)) *
              ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m δ))}ᶜ) ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin d)),
        {X : Fin n → (Fin d → ℝ) |
          (1 + (1 : ℝ)) * (((Finset.univ : Finset (Fin n)).card : ℝ) *
              (mgMarginal d q).real (mgSliceB d s j)) ≤
            ((Finset.univ.filter fun i : Fin n ↦ X i ∈ mgSliceB d s j).card : ℝ)} := by
    intro X hX; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hX
    obtain ⟨j, hj⟩ := hX
    rw [mg_ncard_eq_card_filter] at hj; refine Set.mem_biUnion (Finset.mem_univ j) ?_
    simp only [Set.mem_ofPred_eq, Finset.card_univ, Fintype.card_fin,
      mgMarginal_real_mgSliceB hd hq hs.1.le hs.2 j]
    have hmul := mul_le_mul_of_nonneg_left hs_hi (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)
    have hrhs : (2 * (n : ℝ)) * (σ ^ 2 / (2 * (n : ℝ) * lam ^ 2 * s ^ (2 * γ)) *
        ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m δ)) =
        σ ^ 2 / (lam ^ 2 * s ^ (2 * γ)) * ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m δ) := by
      have hs_pow : 0 < s ^ (2 * γ) := Real.rpow_pos_of_pos hs.1 _
      field_simp [hn_pos.ne', hlam.ne', hs_pow.ne']
    have hlhs : (1 + (1 : ℝ)) * ((n : ℝ) * (s / (2 : ℝ) ^ (d - 1))) =
        2 * (n : ℝ) * (s / (2 : ℝ) ^ (d - 1)) := by ring
    linarith only [hj, hmul, hrhs, hlhs]
  have hsingle : ∀ j : Fin d,
      (Measure.pi fun _ : Fin n ↦ mgMarginal d q).real
        {X : Fin n → (Fin d → ℝ) |
          (1 + (1 : ℝ)) * (((Finset.univ : Finset (Fin n)).card : ℝ) *
              (mgMarginal d q).real (mgSliceB d s j)) ≤
            ((Finset.univ.filter fun i : Fin n ↦ X i ∈ mgSliceB d s j).card : ℝ)} ≤
        δ / (4 * (d : ℝ)) := fun j ↦ by
    have hch := (mg_pi_indicator_chernoff (mgMarginal d q) (Finset.univ : Finset (Fin n))
      (measurableSet_mgSliceB d s j) zero_le_one).2
    have hset_eq :
        {X : Fin n → (Fin d → ℝ) |
          (1 + (1 : ℝ)) * (((Finset.univ : Finset (Fin n)).card : ℝ) *
              (mgMarginal d q).real (mgSliceB d s j)) ≤
            ((@Finset.filter (Fin n) (fun i ↦ X i ∈ mgSliceB d s j) _ Finset.univ).card : ℝ)} =
        {X : Fin n → (Fin d → ℝ) |
          (1 + (1 : ℝ)) * (((Finset.univ : Finset (Fin n)).card : ℝ) *
              (mgMarginal d q).real (mgSliceB d s j)) ≤
            ((Finset.univ.filter fun i : Fin n ↦ X i ∈ mgSliceB d s j).card : ℝ)} := by
      ext X; simp only [Set.mem_ofPred_eq]
    rw [← hset_eq]; refine hch.trans ?_
    rw [Finset.card_univ, Fintype.card_fin, mgMarginal_real_mgSliceB hd hq hs.1.le hs.2 j]
    have hrate : Real.log (4 * (d : ℝ) / δ) ≤
        ((n : ℝ) * (s / (2 : ℝ) ^ (d - 1))) * (1 : ℝ) ^ 2 / (2 + 2 * (1 : ℝ) / 3) := by
      have hmul := mul_le_mul_of_nonneg_left hs_lo
        (show (0 : ℝ) ≤ (3 / 8 : ℝ) * (n : ℝ) by positivity)
      have hlhs : ((3 / 8 : ℝ) * (n : ℝ)) *
          ((8 : ℝ) / (3 * (n : ℝ)) * Real.log (4 * (d : ℝ) / δ)) =
          Real.log (4 * (d : ℝ) / δ) := by field_simp [hn_pos.ne']
      have hrhs : ((n : ℝ) * (s / (2 : ℝ) ^ (d - 1))) * (1 : ℝ) ^ 2 / (2 + 2 * (1 : ℝ) / 3) =
          ((3 / 8 : ℝ) * (n : ℝ)) * (s / (2 : ℝ) ^ (d - 1)) := by ring
      rw [hlhs] at hmul; rw [hrhs]; exact hmul
    have hexp_le : Real.exp (-((n : ℝ) * (s / (2 : ℝ) ^ (d - 1))) * (1 : ℝ) ^ 2 /
          (2 + 2 * (1 : ℝ) / 3)) ≤
        Real.exp (-Real.log (4 * (d : ℝ) / δ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hneg_eq : -((n : ℝ) * (s / (2 : ℝ) ^ (d - 1))) * (1 : ℝ) ^ 2 / (2 + 2 * (1 : ℝ) / 3) =
          -(((n : ℝ) * (s / (2 : ℝ) ^ (d - 1))) * (1 : ℝ) ^ 2 / (2 + 2 * (1 : ℝ) / 3)) := by ring
      rw [hneg_eq]; exact neg_le_neg hrate
    refine hexp_le.trans_eq ?_
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hunion := (measureReal_mono hcov (measure_ne_top _ _)).trans
    ((mg_measureReal_biUnion_le _ Finset.univ _).trans
      (Finset.sum_le_sum fun j _ ↦ hsingle j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hunion
  refine hunion.trans_eq ?_
  field_simp [hd_pos.ne']

/-- Uniform conditional LIL `p`-value lower bound on the margin strip
`\superLevelSet{\tau}{\eta_{q, M}} \setminus \superLevelSet{\tau + \lambda s^\gamma}{\eta_{q, M}}`
(`\label{lemma:negativeMG_uniform}`, `ISS.tex:2566-2667`). -/
theorem lemma_negativeMG_uniform {d q n m : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hm : m ≤ n)
    {α δ σ τ γ lam M s : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    (hσ : 0 < σ) (hγ : 0 < γ) (hlam : 0 < lam) (hM : 0 < M) (hs : 0 < s)
    (hq_lo : mgWeightW n m δ / (0.72 : ℝ) ≤ (q : ℝ))
    {X : Fin n → (Fin d → ℝ)}
    (hsupp : ∀ i : Fin n, X i ∈ mgBoxA d ∪ Set.range (mgGridAtom d q))
    (hcount : ∀ i : Fin m,
      X (Fin.castLE hm i) ∈ superLevelSet τ (mgRegFun d τ γ lam M) \
        superLevelSet (τ + lam * s ^ γ) (mgRegFun d τ γ lam M) →
      ({r : Fin n | X r ∈ mgBoxA d ∧ X r ≤ X (Fin.castLE hm i)}.ncard : ℝ) ≤
        σ ^ 2 / (lam ^ 2 * s ^ (2 * γ)) * ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m δ)) :
    ((mgLaw d q σ τ γ lam M).condSampleMeasure X).real
      ({𝒟 : Sample d n |
        ∀ i : Fin m,
          X (Fin.castLE hm i) ∈ superLevelSet τ (mgRegFun d τ γ lam M) \
            superLevelSet (τ + lam * s ^ γ) (mgRegFun d τ γ lam M) →
          α / (2 : ℝ) ^ (q - 1) < pHat (𝒟 (Fin.castLE hm i)).1 σ τ 𝒟}ᶜ) ≤ δ / 4 := by
  classical
  let _ := hn; let _ := hm1
  let P := mgLaw d q σ τ γ lam M
  have hd1 : 1 ≤ d := by omega
  have hP_prob : IsJointProbLaw P := isJointProbLaw_mgLaw d q σ τ γ lam M
  have hδ_pos : 0 < δ := hδ.1
  have hα_pos : 0 < α := hα.1
  let S_strip : Set (Fin d → ℝ) :=
    superLevelSet τ (mgRegFun d τ γ lam M) \ superLevelSet (τ + lam * s ^ γ) (mgRegFun d τ γ lam M)
  let I_K : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ X (Fin.castLE hm i) ∈ S_strip
  let K : ℕ := I_K.card
  have hmeas_E : MeasurableSet
      ({𝒟 : Sample d n | ∀ i : Fin m,
        X (Fin.castLE hm i) ∈ S_strip →
          α / (2 : ℝ) ^ (q - 1) < pHat (𝒟 (Fin.castLE hm i)).1 σ τ 𝒟}ᶜ) := by
    have heq : {𝒟 : Sample d n | ∀ i : Fin m,
        X (Fin.castLE hm i) ∈ S_strip →
          α / (2 : ℝ) ^ (q - 1) < pHat (𝒟 (Fin.castLE hm i)).1 σ τ 𝒟} =
        ⋂ i : Fin m, {𝒟 : Sample d n | X (Fin.castLE hm i) ∈ S_strip →
          α / (2 : ℝ) ^ (q - 1) < pHat (𝒟 (Fin.castLE hm i)).1 σ τ 𝒟} := by
      ext 𝒟; simp
    rw [heq]; refine (MeasurableSet.iInter fun i : Fin m ↦ ?_).compl
    by_cases hi : X (Fin.castLE hm i) ∈ S_strip
    · simp only [hi, forall_true_left]
      exact measurableSet_lt measurable_const (measurable_pHat_samplePoint (Fin.castLE hm i) σ τ)
    · simp [hi]
  change (P.condSampleMeasure X).real
    ({𝒟 : Sample d n | ∀ i : Fin m, X (Fin.castLE hm i) ∈ S_strip →
      α / (2 : ℝ) ^ (q - 1) < pHat (𝒟 (Fin.castLE hm i)).1 σ τ 𝒟}ᶜ) ≤ δ / 4
  rw [P.condSampleMeasure_real_apply X hmeas_E]
  let _ : ∀ i : Fin n, IsProbabilityMeasure (P.cond (X i)) :=
    fun i ↦ hP_prob.isProbabilityMeasure_cond (X i)
  let μY := Measure.pi fun i : Fin n ↦ P.cond (X i)
  rcases Nat.eq_zero_or_pos K with hK0 | hK_pos
  · have hemp_IK : I_K = ∅ := Finset.card_eq_zero.mp hK0
    have hemp : {y : Fin n → ℝ | (fun r ↦ (X r, y r)) ∈
        ({𝒟 : Sample d n | ∀ i : Fin m, X (Fin.castLE hm i) ∈ S_strip →
          α / (2 : ℝ) ^ (q - 1) < pHat (𝒟 (Fin.castLE hm i)).1 σ τ 𝒟}ᶜ)} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, Set.mem_empty_iff_false,
        iff_false, not_exists]
      intro i hiS _
      exact Finset.notMem_empty i (hemp_IK ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiS⟩)
    rw [hemp, measureReal_empty]; positivity
  · have hK_le_m : K ≤ m := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
    have hK_real_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hδ8K : δ / (8 * (K : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
      exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith only [hδ.2, hK1]⟩
    have hα_pow : α / (2 : ℝ) ^ (q - 1) ∈ Set.Ioo (0 : ℝ) 1 := by
      have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (q - 1) := one_le_pow₀ (by norm_num)
      exact ⟨by positivity, (div_le_self hα.1.le hp1).trans_lt hα.2⟩
    let LA : Fin m → List (Fin n) := fun i ↦
      (orderedLowerIndex (X (Fin.castLE hm i)) X).filter (fun r ↦ decide (X r ∈ mgBoxA d))
    let LAc : Fin m → List (Fin n) := fun i ↦
      (orderedLowerIndex (X (Fin.castLE hm i)) X).filter (fun r ↦ !decide (X r ∈ mgBoxA d))
    have hcov : {y : Fin n → ℝ | (fun r ↦ (X r, y r)) ∈
          ({𝒟 : Sample d n | ∀ i : Fin m, X (Fin.castLE hm i) ∈ S_strip →
            α / (2 : ℝ) ^ (q - 1) < pHat (𝒟 (Fin.castLE hm i)).1 σ τ 𝒟}ᶜ)} ⊆
        ⋃ i ∈ I_K,
          ({y : Fin n → ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ (LA i).length ∧
              issLILBoundary (δ / (8 * (K : ℝ))) k ≤
                (((LA i).take k).map (fun r ↦ (y r - P.regFun (X r)) / σ)).sum} ∪
            {y : Fin n → ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ (LAc i).length ∧
              issLILBoundary (δ / (8 * (K : ℝ))) k ≤
                (((LAc i).take k).map (fun r ↦ (y r - P.regFun (X r)) / σ)).sum}) := by
      intro y hy; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, not_lt] at hy
      obtain ⟨i, hiS, hp_le⟩ := hy
      have hi_IK : i ∈ I_K := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiS⟩
      by_contra hnot_mem
      have hnot_i := mt (Set.mem_biUnion hi_IK) hnot_mem
      rw [Set.mem_union, not_or] at hnot_i; obtain ⟨hnoA, hnoAc⟩ := hnot_i
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnoA hnoAc
      obtain ⟨m', hm'_mem, hm'_ge⟩ :=
        (pHat_le_iff_exists_issLILBoundary_le hα_pow.1 hα_pow.2).mp hp_le
      rw [sampleCovariates_mk] at hm'_mem
      obtain ⟨hm'1, hm'_cnt⟩ := Finset.mem_Icc.mp hm'_mem
      let x_i := X (Fin.castLE hm i)
      let L := orderedLowerIndex x_i X
      have hm'_len : m' ≤ L.length := by simpa only [L, length_orderedLowerIndex] using hm'_cnt
      let pA : Fin n → Bool := fun r ↦ decide (X r ∈ mgBoxA d)
      let kA : ℕ := ((L.take m').filter pA).length
      let kAc : ℕ := ((L.take m').filter (fun r ↦ !pA r)).length
      have hfilter_take_A : (L.take m').filter pA = (LA i).take kA := by
        have hf : LA i = (L.take m' ++ L.drop m').filter pA := by
          dsimp [LA, L, x_i, pA]; rw [List.take_append_drop]
        obtain ⟨tl, htl⟩ : ((L.take m').filter pA) <+: (LA i) := by
          rw [hf, List.filter_append]; exact ⟨(L.drop m').filter pA, rfl⟩
        rw [← htl, List.take_left]
      have hfilter_take_Ac : (L.take m').filter (fun r ↦ !pA r) = (LAc i).take kAc := by
        have hf : LAc i = (L.take m' ++ L.drop m').filter (fun r ↦ !pA r) := by
          dsimp [LAc, L, x_i, pA]; rw [List.take_append_drop]
        obtain ⟨tl, htl⟩ : ((L.take m').filter (fun r ↦ !pA r)) <+: (LAc i) := by
          rw [hf, List.filter_append]; exact ⟨(L.drop m').filter (fun r ↦ !pA r), rfl⟩
        rw [← htl, List.take_left]
      have hkA_le : kA ≤ (LA i).length := by
        have h := congrArg List.length hfilter_take_A; rw [List.length_take] at h; omega
      have hkAc_le : kAc ≤ (LAc i).length := by
        have h := congrArg List.length hfilter_take_Ac; rw [List.length_take] at h; omega
      have hk_sum : kA + kAc = m' := by
        have hlen_m' : (L.take m').length = m' := List.length_take_of_le hm'_len
        have hpart : ∀ l : List (Fin n),
            (l.filter pA).length + (l.filter (fun r ↦ !pA r)).length = l.length := by
          intro l; induction l with
          | nil => simp
          | cons a tl ih => by_cases hp : pA a <;> simp [hp] <;> omega
        simpa [kA, kAc, hlen_m'] using hpart (L.take m')
      have hsum_split : ∀ g : Fin n → ℝ, ((L.take m').map g).sum =
          (((L.take m').filter pA).map g).sum +
            (((L.take m').filter (fun r ↦ !pA r)).map g).sum := by
        intro g; induction (L.take m') with
        | nil => simp
        | cons a tl ih =>
          by_cases hp : pA a <;> simp only [List.map_cons, List.sum_cons, List.filter_cons, hp,
            ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true, ih] <;> ring
      have hreg_le_xi : P.regFun x_i < τ + lam * s ^ γ := by
        have hnot : x_i ∉ superLevelSet (τ + lam * s ^ γ) (mgRegFun d τ γ lam M) := hiS.2
        rw [mem_superLevelSet_iff, not_le] at hnot; simpa [P, mgLaw_regFun] using hnot
      have hmono_reg : Monotone P.regFun := by
        rw [mgLaw_regFun]; exact monotone_mgRegFun hd1 τ hγ.le hlam.le hM.le
      have hterm_le : ∀ r ∈ L.take m', (y r - τ) / σ ≤ (y r - P.regFun (X r)) / σ +
          if pA r then (lam * s ^ γ) / σ else 0 := by
        intro r hr
        have hXr_le : X r ≤ x_i := mem_orderedLowerIndex.mp (List.mem_of_mem_take hr)
        by_cases hp : pA r = true
        · simp only [hp, ↓reduceIte]
          have hreg_r : P.regFun (X r) ≤ τ + lam * s ^ γ := (hmono_reg hXr_le).trans hreg_le_xi.le
          have h1 : (y r - τ) / σ ≤ (y r - (τ + lam * s ^ γ)) / σ + (lam * s ^ γ) / σ := by
            ring_nf; exact le_rfl
          have h2 : (y r - (τ + lam * s ^ γ)) / σ ≤ (y r - P.regFun (X r)) / σ :=
            div_le_div_of_nonneg_right (by linarith only [hreg_r]) hσ.le
          linarith only [h1, h2]
        · simp only [Bool.not_eq_true] at hp
          simp only [hp, Bool.false_eq_true, ↓reduceIte, add_zero]
          have hnotA : X r ∉ mgBoxA d := by simpa [pA] using hp
          obtain ⟨jr, hjr⟩ := exists_mgGridAtom_of_notMem_mgBoxA hsupp hnotA
          have hnot_le : ¬(mgOriginA d ≤ X r) := fun hleA ↦ by
            have h1 := hleA ⟨1, by omega⟩
            have hj1 : X r ⟨1, by omega⟩ ≤ -(1 / 2 : ℝ) := by
              simpa [hjr] using mgGridAtom_coord_one_le_neg_half hd jr
            have hA1 : mgOriginA d ⟨1, by omega⟩ = 1 / 2 := by simp [mgOriginA_apply]
            linarith only [h1, hj1, hA1]
          have hreg_eq : P.regFun (X r) = τ - M := by
            rw [mgLaw_regFun, mgRegFun_of_not_le d τ γ lam M hnot_le]
          rw [hreg_eq]; exact div_le_div_of_nonneg_right (by linarith only [hM]) hσ.le
      have hmart_le : martingaleSum x_i σ τ (fun r ↦ (X r, y r)) m' ≤
          (((LA i).take kA).map (fun r ↦ (y r - P.regFun (X r)) / σ)).sum +
            (((LAc i).take kAc).map (fun r ↦ (y r - P.regFun (X r)) / σ)).sum +
            (kA : ℝ) * ((lam * s ^ γ) / σ) := by
        rw [martingaleSum_eq_listSum, sampleCovariates_mk]
        change ((L.take m').map (fun r ↦ (y r - τ) / σ)).sum ≤ _
        have hlist_mono : ∀ (l : List (Fin n)) (f g : Fin n → ℝ),
            (∀ r ∈ l, f r ≤ g r) → (l.map f).sum ≤ (l.map g).sum := by
          intro l f g hfg; induction l with
          | nil => simp
          | cons a tl ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_le_add (hfg a (by simp)) (ih fun r hr ↦ hfg r (by simp [hr]))
        have hle1 := hlist_mono (L.take m') _ _ hterm_le
        have hA_map : (((L.take m').filter pA).map (fun r ↦ (y r - P.regFun (X r)) / σ +
              if pA r then (lam * s ^ γ) / σ else 0)).sum =
            (((LA i).take kA).map (fun r ↦ (y r - P.regFun (X r)) / σ)).sum +
              (kA : ℝ) * ((lam * s ^ γ) / σ) := by
          have hcongr : ((L.take m').filter pA).map (fun r ↦ (y r - P.regFun (X r)) / σ +
                if pA r then (lam * s ^ γ) / σ else 0) =
              ((L.take m').filter pA).map (fun r ↦ (y r - P.regFun (X r)) / σ +
                (lam * s ^ γ) / σ) :=
            List.map_congr_left fun r hr ↦ by simp [(List.mem_filter.mp hr).2]
          have hadd_sum : ∀ (l : List (Fin n)) (f : Fin n → ℝ) (c : ℝ),
              (l.map (fun r ↦ f r + c)).sum = (l.map f).sum + (l.length : ℝ) * c := by
            intro l f c; induction l with
            | nil => simp
            | cons a tl ih =>
              simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add,
                Nat.cast_one]; ring
          rw [hcongr, hadd_sum, hfilter_take_A, List.length_take_of_le hkA_le]
        have hAc_map : (((L.take m').filter (fun r ↦ !pA r)).map (fun r ↦
              (y r - P.regFun (X r)) / σ + if pA r then (lam * s ^ γ) / σ else 0)).sum =
            (((LAc i).take kAc).map (fun r ↦ (y r - P.regFun (X r)) / σ)).sum := by
          have hcongr : ((L.take m').filter (fun r ↦ !pA r)).map (fun r ↦
                (y r - P.regFun (X r)) / σ + if pA r then (lam * s ^ γ) / σ else 0) =
              ((L.take m').filter (fun r ↦ !pA r)).map (fun r ↦ (y r - P.regFun (X r)) / σ) :=
            List.map_congr_left fun r hr ↦ by
              have hp := (List.mem_filter.mp hr).2
              simp only [Bool.not_eq_true'] at hp; simp [hp]
          rw [hcongr, hfilter_take_Ac]
        calc ((L.take m').map (fun r ↦ (y r - τ) / σ)).sum
            ≤ ((L.take m').map (fun r ↦ (y r - P.regFun (X r)) / σ +
                if pA r then (lam * s ^ γ) / σ else 0)).sum := hle1
          _ = (((LA i).take kA).map (fun r ↦ (y r - P.regFun (X r)) / σ)).sum +
                (((LAc i).take kAc).map (fun r ↦ (y r - P.regFun (X r)) / σ)).sum +
                (kA : ℝ) * ((lam * s ^ γ) / σ) := by
              rw [hsum_split _, hA_map, hAc_map]; ring
      have hstrict_sum :
          (((LA i).take kA).map (fun r ↦ (y r - P.regFun (X r)) / σ)).sum +
            (((LAc i).take kAc).map (fun r ↦ (y r - P.regFun (X r)) / σ)).sum <
          issLILBoundary (δ / (8 * (K : ℝ))) kA + issLILBoundary (δ / (8 * (K : ℝ))) kAc := by
        have hA_le : (((LA i).take kA).map (fun r ↦ (y r - P.regFun (X r)) / σ)).sum ≤
            issLILBoundary (δ / (8 * (K : ℝ))) kA := by
          rcases Nat.eq_zero_or_pos kA with hk0 | hk_pos
          · simp [hk0]
          · exact (hnoA kA hk_pos hkA_le).le
        have hAc_le : (((LAc i).take kAc).map (fun r ↦ (y r - P.regFun (X r)) / σ)).sum ≤
            issLILBoundary (δ / (8 * (K : ℝ))) kAc := by
          rcases Nat.eq_zero_or_pos kAc with hk0 | hk_pos
          · simp [hk0]
          · exact (hnoAc kAc hk_pos hkAc_le).le
        rcases Nat.eq_zero_or_pos kA with hk0 | hk_pos
        · exact add_lt_add_of_le_of_lt hA_le (hnoAc kAc (by omega) hkAc_le)
        · exact add_lt_add_of_lt_of_le (hnoA kA hk_pos hkA_le) hAc_le
      let δK := δ / (8 * (K : ℝ))
      have hmon_u : ∀ j ≤ m', issLILBoundary δK j ≤
          (1.7 : ℝ) * Real.sqrt ((j : ℝ) *
            (Real.log (Real.log (2 * (m' : ℝ))) + (0.72 : ℝ) * Real.log ((5.2 : ℝ) / δK))) := by
        intro j hj; rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · simp
        · rw [issLILBoundary_def]
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_pos
          have hjm : (j : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hj
          exact Real.log_le_log (Real.log_pos (by linarith only [hj1]))
            (Real.log_le_log (by positivity) (by linarith only [hjm]))
      have hu_add_le : issLILBoundary δK kA + issLILBoundary δK kAc ≤
          Real.sqrt 2 * issLILBoundary δK m' := by
        set C_m : ℝ := Real.log (Real.log (2 * (m' : ℝ))) +
          (0.72 : ℝ) * Real.log ((5.2 : ℝ) / δK)
        have hu_m'_pos := issLILBoundary_pos hδ8K.1 hδ8K.2.le hm'1
        have hCm_pos : 0 < C_m := by
          by_contra hnp; push Not at hnp
          rw [issLILBoundary_def, Real.sqrt_eq_zero_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp), mul_zero] at hu_m'_pos
          exact lt_irrefl 0 hu_m'_pos
        have hsqrt_sum : Real.sqrt ((kA : ℝ) * C_m) + Real.sqrt ((kAc : ℝ) * C_m) ≤
            Real.sqrt 2 * Real.sqrt ((m' : ℝ) * C_m) := by
          have hm'_cast : (kA : ℝ) + (kAc : ℝ) = (m' : ℝ) := by exact_mod_cast hk_sum
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; refine Real.le_sqrt_of_sq_le ?_
          have hsq : (Real.sqrt ((kA : ℝ) * C_m) + Real.sqrt ((kAc : ℝ) * C_m)) ^ 2 ≤
              2 * ((kA : ℝ) * C_m + (kAc : ℝ) * C_m) := by
            have hdiff : 0 ≤ (Real.sqrt ((kA : ℝ) * C_m) - Real.sqrt ((kAc : ℝ) * C_m)) ^ 2 :=
              sq_nonneg _
            have h1 := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg kA) hCm_pos.le)
            have h2 := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg kAc) hCm_pos.le)
            have hsum_sq : (Real.sqrt ((kA : ℝ) * C_m) + Real.sqrt ((kAc : ℝ) * C_m)) ^ 2 +
                  (Real.sqrt ((kA : ℝ) * C_m) - Real.sqrt ((kAc : ℝ) * C_m)) ^ 2 =
                2 * ((Real.sqrt ((kA : ℝ) * C_m)) ^ 2 + (Real.sqrt ((kAc : ℝ) * C_m)) ^ 2) := by
              ring
            linarith only [hdiff, h1, h2, hsum_sq]
          calc (Real.sqrt ((kA : ℝ) * C_m) + Real.sqrt ((kAc : ℝ) * C_m)) ^ 2
              ≤ 2 * ((kA : ℝ) * C_m + (kAc : ℝ) * C_m) := hsq
            _ = 2 * ((m' : ℝ) * C_m) := by rw [← hm'_cast]; ring
        have hu_kA := hmon_u kA (by omega); have hu_kAc := hmon_u kAc (by omega)
        calc issLILBoundary δK kA + issLILBoundary δK kAc
            ≤ (1.7 : ℝ) * (Real.sqrt ((kA : ℝ) * C_m) + Real.sqrt ((kAc : ℝ) * C_m)) := by
              linarith only [hu_kA, hu_kAc]
          _ ≤ (1.7 : ℝ) * (Real.sqrt 2 * Real.sqrt ((m' : ℝ) * C_m)) :=
              mul_le_mul_of_nonneg_left hsqrt_sum (by norm_num)
          _ = Real.sqrt 2 * issLILBoundary δK m' := by rw [issLILBoundary_def]; ring
      have hkA_le_m' : (kA : ℝ) ≤ (m' : ℝ) := by exact_mod_cast (by omega : kA ≤ m')
      have hkA_le_cnt : (kA : ℝ) ≤
          σ ^ 2 / (lam ^ 2 * s ^ (2 * γ)) * ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m δ) := by
        have hc := hcount i hiS; rw [mg_ncard_eq_card_filter] at hc; refine le_trans ?_ hc
        have hnodup : ((L.take m').filter pA).Nodup :=
          ((nodup_orderedLowerIndex x_i X).sublist (List.take_sublist m' L)).filter pA
        dsimp only [kA]; rw [← List.toFinset_card_of_nodup hnodup]
        exact_mod_cast Finset.card_le_card fun r hr ↦ by
          rw [List.mem_toFinset, List.mem_filter] at hr
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, by simpa [pA] using hr.2,
            mem_orderedLowerIndex.mp (List.mem_of_mem_take hr.1)⟩
      have hdiff_u : (kA : ℝ) * ((lam * s ^ γ) / σ) ≤
          issLILBoundary (α / (2 : ℝ) ^ (q - 1)) m' - Real.sqrt 2 * issLILBoundary δK m' := by
        have hm'_le_n : m' ≤ n := by
          refine hm'_len.trans ?_
          rw [← List.toFinset_card_of_nodup (nodup_orderedLowerIndex x_i X)]
          exact (Finset.card_le_univ _).trans_eq (Finset.card_fin n)
        have hm'_real_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'1
        have hll_le : Real.log (Real.log (2 * (m' : ℝ))) ≤ 2 * logPlus (Real.log (n : ℝ)) := by
          have hm'n : (m' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm'_le_n
          rcases le_or_gt n 1 with hn1 | hn2
          · have hm'1_eq : m' = 1 := by omega
            subst hm'1_eq; rw [Nat.cast_one, mul_one]
            have hl2_lt1 : Real.log 2 < 1 := by
              rw [Real.log_lt_iff_lt_exp two_pos]
              have h := Real.sum_le_exp_of_nonneg zero_le_one 3
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
                Nat.cast_one, Nat.cast_mul, zero_add, one_pow, div_one] at h
              linarith only [h]
            have hneg : Real.log (Real.log 2) ≤ 0 :=
              Real.log_nonpos (Real.log_nonneg (by norm_num)) hl2_lt1.le
            have hlp1 := one_le_logPlus (Real.log (n : ℝ)); linarith only [hneg, hlp1]
          · have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            have hm'1_real : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'1
            have hlog2m : Real.log (2 * (m' : ℝ)) ≤ 2 * Real.log (n : ℝ) :=
              (Real.log_le_log (by positivity) (by linarith only [hm'n])).trans
                (log_mul_le_of_two_le hn2_real le_rfl)
            have h1 : Real.log (Real.log (2 * (m' : ℝ))) ≤ Real.log (2 * Real.log (n : ℝ)) :=
              Real.log_le_log (Real.log_pos (by linarith only [hm'1_real])) hlog2m
            have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith only [hn2_real])
            rw [Real.log_mul two_pos.ne' hlogn_pos.ne'] at h1
            have hl2_lt1 : Real.log 2 ≤ 1 := by
              rw [Real.log_le_iff_le_exp two_pos]
              have h := Real.sum_le_exp_of_nonneg zero_le_one 2
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
                Nat.cast_one, zero_add, one_pow, div_one] at h
              linarith only [h]
            have hlp_le := le_logPlus_of_pos hlogn_pos
            have hlp_1 := one_le_logPlus (Real.log (n : ℝ))
            linarith only [h1, hl2_lt1, hlp_le, hlp_1]
        have hlog_δK : Real.log ((5.2 : ℝ) * 8 * (K : ℝ) / δ) ≤
            (41.6 : ℝ) * logPlus ((m : ℝ) / δ) := by
          have hKm : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast hK_le_m
          have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          have h52K_pos : 0 < (5.2 : ℝ) * 8 * (K : ℝ) / δ :=
            div_pos (mul_pos (by norm_num) hK_real_pos) hδ_pos
          have hmδ_pos : 0 < (m : ℝ) / δ := div_pos hm_real_pos hδ_pos
          have hprod : (5.2 : ℝ) * 8 * (K : ℝ) / δ ≤ ((m : ℝ) / δ) * (41.6 : ℝ) := by
            calc (5.2 : ℝ) * 8 * (K : ℝ) / δ = (41.6 : ℝ) * ((K : ℝ) / δ) := by ring
              _ ≤ (41.6 : ℝ) * ((m : ℝ) / δ) :=
                  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hKm hδ_pos.le) (by norm_num)
              _ = ((m : ℝ) / δ) * (41.6 : ℝ) := by ring
          calc Real.log ((5.2 : ℝ) * 8 * (K : ℝ) / δ)
              ≤ Real.log (((m : ℝ) / δ) * (41.6 : ℝ)) := Real.log_le_log h52K_pos hprod
            _ ≤ logPlus (((m : ℝ) / δ) * (41.6 : ℝ)) :=
                le_logPlus_of_pos (mul_pos hmδ_pos (by norm_num))
            _ ≤ (41.6 : ℝ) * logPlus ((m : ℝ) / δ) := logPlus_mul_le hmδ_pos (by norm_num)
        have hlog_αq : (q : ℝ) * Real.log 2 ≤
            Real.log ((5.2 : ℝ) / α * (2 : ℝ) ^ (q - 1)) := by
          have h26 : (2 : ℝ) ≤ (5.2 : ℝ) / α := by rw [le_div_iff₀ hα.1]; linarith only [hα.2]
          have hpow_le : (2 : ℝ) ^ q ≤ (5.2 : ℝ) / α * (2 : ℝ) ^ (q - 1) := by
            have hq_eq : q = (q - 1) + 1 := by omega
            nth_rw 1 [hq_eq, pow_succ']; exact mul_le_mul_of_nonneg_right h26 (by positivity)
          calc (q : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ q) := (Real.log_pow 2 q).symm
            _ ≤ Real.log ((5.2 : ℝ) / α * (2 : ℝ) ^ (q - 1)) :=
                Real.log_le_log (by positivity) hpow_le
        set a : ℝ := (1.7 : ℝ) ^ 2 * ((0.72 : ℝ) *
          Real.log ((5.2 : ℝ) / α * (2 : ℝ) ^ (q - 1)) + Real.log (Real.log (2 * (m' : ℝ))))
        set b : ℝ := (1.7 : ℝ) ^ 2 * ((0.72 : ℝ) *
          Real.log ((5.2 : ℝ) / δK) + Real.log (Real.log (2 * (m' : ℝ))))
        have h52_δK : (5.2 : ℝ) / δK = (5.2 : ℝ) * 8 * (K : ℝ) / δ := by
          dsimp [δK]; field_simp [hK_real_pos.ne', hδ.1.ne']
        have ha_sub_4b : 2 * ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m δ) ≤ a - 4 * b := by
          have hab_expand : a - 4 * b =
              (2.0808 : ℝ) * Real.log ((5.2 : ℝ) / α * (2 : ℝ) ^ (q - 1)) -
                (8.3232 : ℝ) * Real.log ((5.2 : ℝ) * 8 * (K : ℝ) / δ) -
                (8.67 : ℝ) * Real.log (Real.log (2 * (m' : ℝ))) := by
            dsimp only [a, b]; rw [h52_δK]; ring
          have hql2 : (1.44 : ℝ) * (q : ℝ) ≤ (2.0808 : ℝ) * ((q : ℝ) * Real.log 2) := by
            have hl2 := mg_log_two_gt_693_div_1000
            have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
            nlinarith only [hl2, hq_nn]
          have hlp_n := one_le_logPlus (Real.log (n : ℝ))
          have hlp_m := one_le_logPlus ((m : ℝ) / δ); have hw_def := mgWeightW_def n m δ
          linarith only [hab_expand, hql2, hlog_αq, hlog_δK, hll_le, hlp_n, hlp_m, hw_def]
        have hb_pos : 0 < b := by
          have hu_pos := issLILBoundary_pos hδ8K.1 hδ8K.2.le hm'1
          rw [issLILBoundary_def] at hu_pos
          have hsq_pos : 0 < (m' : ℝ) * (Real.log (Real.log (2 * (m' : ℝ))) +
              (0.72 : ℝ) * Real.log ((5.2 : ℝ) / δK)) :=
            Real.sqrt_pos.mp ((mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 1.7)).mp hu_pos)
          have hinner : 0 < Real.log (Real.log (2 * (m' : ℝ))) +
              (0.72 : ℝ) * Real.log ((5.2 : ℝ) / δK) :=
            (mul_pos_iff_of_pos_left hm'_real_pos).mp hsq_pos
          have hb_eq : b = (2.89 : ℝ) * (Real.log (Real.log (2 * (m' : ℝ))) +
              (0.72 : ℝ) * Real.log ((5.2 : ℝ) / δK)) := by dsimp only [b]; ring
          linarith only [hb_eq, hinner]
        have h072q_nn : 0 ≤ (0.72 : ℝ) * (q : ℝ) - mgWeightW n m δ := by
          have hmul := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.72)).mp hq_lo; linarith only [hmul]
        have ha_ge_4b : 4 * b ≤ a := by linarith only [ha_sub_4b, h072q_nn]
        have ha_nn : 0 ≤ a := by linarith only [ha_ge_4b, hb_pos]
        have hsqrt_sq : (a - 4 * b) / 2 ≤ (Real.sqrt a - Real.sqrt (2 * b)) ^ 2 := by
          have hsa := Real.sq_sqrt ha_nn; have hsb := Real.sq_sqrt (show 0 ≤ 2 * b by positivity)
          have hd2 : 0 ≤ (Real.sqrt a - 2 * Real.sqrt (2 * b)) ^ 2 := sq_nonneg _
          have hexp1 : (Real.sqrt a - 2 * Real.sqrt (2 * b)) ^ 2 = (Real.sqrt a) ^ 2 -
              4 * (Real.sqrt a * Real.sqrt (2 * b)) + 4 * (Real.sqrt (2 * b)) ^ 2 := by ring
          have hexp2 : (Real.sqrt a - Real.sqrt (2 * b)) ^ 2 = (Real.sqrt a) ^ 2 -
              2 * (Real.sqrt a * Real.sqrt (2 * b)) + (Real.sqrt (2 * b)) ^ 2 := by ring
          linarith only [hsa, hsb, hd2, hexp1, hexp2]
        have hdiff_nn : 0 ≤ Real.sqrt (m' : ℝ) * (Real.sqrt a - Real.sqrt (2 * b)) :=
          mul_nonneg (Real.sqrt_nonneg _)
            (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith only [ha_ge_4b, hb_pos])))
        have hsq_lhs : ((kA : ℝ) * ((lam * s ^ γ) / σ)) ^ 2 ≤
            (Real.sqrt (m' : ℝ) * (Real.sqrt a - Real.sqrt (2 * b))) ^ 2 := by
          have hs_pow : s ^ (2 * γ) = (s ^ γ) ^ 2 := by
            rw [mul_comm, Real.rpow_mul hs.le]; norm_cast
          have hprod : ((lam * s ^ γ) / σ) ^ 2 * (kA : ℝ) ^ 2 ≤
              (kA : ℝ) * ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m δ) := by
            have hs_pos : 0 < s ^ γ := Real.rpow_pos_of_pos hs γ
            have hcancel : ((lam * s ^ γ) / σ) ^ 2 * (kA : ℝ) *
                (σ ^ 2 / (lam ^ 2 * s ^ (2 * γ)) * ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m δ)) =
                (kA : ℝ) * ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m δ) := by
              rw [hs_pow]; field_simp [hσ.ne', hlam.ne', hs_pos.ne']
            calc ((lam * s ^ γ) / σ) ^ 2 * (kA : ℝ) ^ 2
                = (((lam * s ^ γ) / σ) ^ 2 * (kA : ℝ)) * (kA : ℝ) := by ring
              _ ≤ (((lam * s ^ γ) / σ) ^ 2 * (kA : ℝ)) * (σ ^ 2 / (lam ^ 2 * s ^ (2 * γ)) *
                      ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m δ)) :=
                  mul_le_mul_of_nonneg_left hkA_le_cnt (by positivity)
              _ = (kA : ℝ) * ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m δ) := hcancel
          calc ((kA : ℝ) * ((lam * s ^ γ) / σ)) ^ 2
              = ((lam * s ^ γ) / σ) ^ 2 * (kA : ℝ) ^ 2 := by ring
            _ ≤ (kA : ℝ) * ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m δ) := hprod
            _ ≤ (m' : ℝ) * ((a - 4 * b) / 2) :=
                (mul_le_mul_of_nonneg_right hkA_le_m' h072q_nn).trans
                  (mul_le_mul_of_nonneg_left (by linarith only [ha_sub_4b]) hm'_real_pos.le)
            _ ≤ (m' : ℝ) * (Real.sqrt a - Real.sqrt (2 * b)) ^ 2 :=
                mul_le_mul_of_nonneg_left hsqrt_sq hm'_real_pos.le
            _ = (Real.sqrt (m' : ℝ) * (Real.sqrt a - Real.sqrt (2 * b))) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hm'_real_pos.le]
        have hua_eq : issLILBoundary (α / (2 : ℝ) ^ (q - 1)) m' =
            Real.sqrt (m' : ℝ) * Real.sqrt a := by
          rw [issLILBoundary_def]; dsimp only [a]
          have hdiv_eq : (5.2 : ℝ) / (α / (2 : ℝ) ^ (q - 1)) =
              (5.2 : ℝ) / α * (2 : ℝ) ^ (q - 1) := by
            rw [div_div_eq_mul_div, ← div_mul_eq_mul_div]
          rw [hdiv_eq, Real.sqrt_mul (sq_nonneg 1.7), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7),
            Real.sqrt_mul hm'_real_pos.le, add_comm (Real.log _)]; ring
        have hub_eq : Real.sqrt 2 * issLILBoundary δK m' =
            Real.sqrt (m' : ℝ) * Real.sqrt (2 * b) := by
          rw [issLILBoundary_def]; dsimp only [b]
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (sq_nonneg 1.7),
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7), Real.sqrt_mul hm'_real_pos.le,
            add_comm (Real.log _)]; ring
        rw [hua_eq, hub_eq, ← mul_sub]; exact le_of_sq_le_sq hsq_lhs hdiff_nn
      change issLILBoundary (α / (2 : ℝ) ^ (q - 1)) m' ≤
        martingaleSum x_i σ τ (fun r ↦ (X r, y r)) m' at hm'_ge
      change (((LA i).take kA).map (fun r ↦ (y r - P.regFun (X r)) / σ)).sum +
          (((LAc i).take kAc).map (fun r ↦ (y r - P.regFun (X r)) / σ)).sum <
        issLILBoundary δK kA + issLILBoundary δK kAc at hstrict_sum
      linarith only [hm'_ge, hmart_le, hstrict_sum, hu_add_le, hdiff_u]
    have hsingle : ∀ i ∈ I_K, μY.real
          ({y : Fin n → ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ (LA i).length ∧
              issLILBoundary (δ / (8 * (K : ℝ))) k ≤
                (((LA i).take k).map (fun r ↦ (y r - P.regFun (X r)) / σ)).sum} ∪
            {y : Fin n → ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ (LAc i).length ∧
              issLILBoundary (δ / (8 * (K : ℝ))) k ≤
                (((LAc i).take k).map (fun r ↦ (y r - P.regFun (X r)) / σ)).sum}) ≤
          δ / (4 * (K : ℝ)) := fun i _ ↦ by
      have h1 := mg_howard_list_bound (τ := τ) hd hq hσ hγ hlam hM X
        ((nodup_orderedLowerIndex (X (Fin.castLE hm i)) X).filter
          (fun r ↦ decide (X r ∈ mgBoxA d))) hδ8K
      have h2 := mg_howard_list_bound (τ := τ) hd hq hσ hγ hlam hM X
        ((nodup_orderedLowerIndex (X (Fin.castLE hm i)) X).filter
          (fun r ↦ !decide (X r ∈ mgBoxA d))) hδ8K
      exact (measureReal_union_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hunion := (measureReal_mono hcov (measure_ne_top _ _)).trans
      ((mg_measureReal_biUnion_le μY I_K _).trans (Finset.sum_le_sum hsingle))
    simp only [Finset.sum_const, nsmul_eq_mul] at hunion
    have hK_eq : (I_K.card : ℝ) = (K : ℝ) := rfl
    rw [hK_eq] at hunion; refine hunion.trans_eq ?_; field_simp [hK_real_pos.ne']

end Papers.arxiv_2305_04852

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Horiguchi, Li Ma, Botond T. Szabó,
   "Sampling depth trade-off in function estimation under a two-level design", arXiv:2310.02968
   (v3), https://arxiv.org/abs/2310.02968. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02968.AdaptiveOvershoot
public import Papers.arxiv_2310_02968.AdaptiveMoments
public import Papers.arxiv_2310_02968.AdaptiveCounterexamples

/-!
# Adaptive Minimax Upper Bounds for Subject-Specific and Population Estimators

Adaptive minimax risk upper bounds for the subject-specific Lepskii double-thresholding estimator
`adaptEstF` (Theorem 8, `\label{thm:adaptivef}`, `bodytext.tex:288-295`, `proofs_v5.tex:885-1041`)
and the population Lepskii thresholding estimator `adaptEstG` (Theorem 4, `\label{thm:adaptiveg}`,
`bodytext.tex:183-190`, `proofs_v5.tex:1046-1088`) in `arXiv:2310.02968v3` under standard Lean
axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02968

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Elementary integral-splitting, square-root, and rate helpers -/

private lemma norm_sub_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a - c‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b - c‖ ^ 2 := by
  have h := norm_add_le (a - b) (b - c)
  rw [show (a - b) + (b - c) = a - c by abel] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a - b‖ - ‖b - c‖)]

private lemma integrable_and_integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s' hi₀ ih =>
      obtain ⟨hsum_int, hsum_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have h0 : Integrable (f i₀) P := hf i₀ (Finset.mem_insert_self i₀ s')
      have hstep : (fun ω ↦ ∑ i ∈ insert i₀ s', f i ω) = fun ω ↦ f i₀ ω + ∑ i ∈ s', f i ω := by
        funext ω; exact Finset.sum_insert hi₀
      rw [hstep, Finset.sum_insert hi₀]
      exact ⟨h0.add hsum_int, by rw [integral_add h0 hsum_int, hsum_eq]⟩

private lemma setIntegral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Set Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω in S, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω in S, f i ω ∂P :=
  (integrable_and_integral_finset_sum' (P := P.restrict S) s
    fun i hi ↦ (hf i hi).integrableOn).2

private lemma setIntegral_le_union_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f P) {S A B : Set Ω}
    (hS : MeasurableSet S) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsub : S ⊆ A ∪ B) :
    ∫ ω in S, f ω ∂P ≤ (∫ ω in A, f ω ∂P) + ∫ ω in B, f ω ∂P := by
  have hpt : ∀ ω, S.indicator f ω ≤ (A.indicator f + B.indicator f) ω := fun ω ↦ by
    dsimp only [Pi.add_apply]
    by_cases hmem : ω ∈ S
    · rw [Set.indicator_of_mem hmem]
      rcases hsub hmem with ha | hb
      · rw [Set.indicator_of_mem ha]
        exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ hf0 _) ω)
      · rw [Set.indicator_of_mem hb]
        exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ ↦ hf0 _) ω)
    · rw [Set.indicator_of_notMem hmem]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ hf0 _) ω)
        (Set.indicator_nonneg (fun _ _ ↦ hf0 _) ω)
  have hmono := integral_mono (hf.indicator hS) ((hf.indicator hA).add (hf.indicator hB)) hpt
  have hadd : ∫ ω, (A.indicator f + B.indicator f) ω ∂P =
      (∫ ω, A.indicator f ω ∂P) + ∫ ω, B.indicator f ω ∂P :=
    integral_add (hf.indicator hA) (hf.indicator hB)
  rw [integral_indicator hS, hadd, integral_indicator hA, integral_indicator hB] at hmono
  exact hmono

private lemma integral_le_setIntegral_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f P) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hcov : ∀ ω, ω ∈ A ∨ ω ∈ B) :
    ∫ ω, f ω ∂P ≤ (∫ ω in A, f ω ∂P) + ∫ ω in B, f ω ∂P := by
  rw [← setIntegral_univ]
  exact setIntegral_le_union_two hf0 hf MeasurableSet.univ hA hB fun ω _ ↦ hcov ω

private lemma integral_le_setIntegral_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f P) {A B C : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hcov : ∀ ω, ω ∈ A ∨ ω ∈ B ∨ ω ∈ C) :
    ∫ ω, f ω ∂P ≤ (∫ ω in A, f ω ∂P) + (∫ ω in B, f ω ∂P) + ∫ ω in C, f ω ∂P := by
  have h1 := integral_le_setIntegral_two hf0 hf hA (hB.union hC) fun ω ↦ by
    rcases hcov ω with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have h2 := setIntegral_le_union_two hf0 hf (hB.union hC) hB hC Set.Subset.rfl
  linarith

private lemma overshoot_setIntegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ κ' : Ω → ℕ} (hκ'_m : Measurable κ') (hκ_ae : κ =ᵐ[P] κ')
    {ks N : ℕ} (hκ_le : ∀ ω, κ ω ≤ N) {err : Ω → ℝ}
    (herr2_int : Integrable (fun ω ↦ err ω ^ 2) P)
    {I : Finset ℕ} {g : ℕ → ℕ → Ω → ℝ} {C₄ B : ℝ} (hC₄_nn : 0 ≤ C₄) (hB_nn : 0 ≤ B)
    (hg0 : ∀ k j ω, 0 ≤ g k j ω)
    (hg2 : ∀ k ∈ Finset.Ico (ks + 1) (N + 1), ∀ j ∈ I, Integrable (fun ω ↦ g k j ω ^ 2) P)
    (hg4 : ∀ k ∈ Finset.Ico (ks + 1) (N + 1), ∀ j ∈ I, Integrable (fun ω ↦ g k j ω ^ 4) P)
    (hg_c4 : ∀ k ∈ Finset.Ico (ks + 1) (N + 1), ∀ j ∈ I, ∫ ω, g k j ω ^ 4 ∂P ≤ C₄)
    (hpt_le : ∀ k ∈ Finset.Ico (ks + 1) (N + 1), ∀ ω, κ ω = k →
      err ω ^ 2 ≤ ∑ j ∈ I, g k j ω ^ 2)
    (hov : ∀ k : ℕ, ks < k → (P.real {ω | κ ω = k}) ^ (1 / 2 : ℝ) ≤ B) :
    ∫ ω in {ω | min ks N < κ' ω}, err ω ^ 2 ∂P ≤
      (N : ℝ) * (I.card : ℝ) * √(C₄ + 1) * B := by
  have hset_ae : ({ω | min ks N < κ' ω} : Set Ω) =ᵐ[P] {ω | ks + 1 ≤ κ ω ∧ κ ω < N + 1} := by
    filter_upwards [hκ_ae] with ω hω
    have hle := hκ_le ω
    rw [← hω]
    rcases le_or_gt ks N with hksN | hksN
    · rw [min_eq_left hksN]
      exact ⟨fun h ↦ ⟨by omega, by omega⟩, fun ⟨h1, _⟩ ↦ by omega⟩
    · rw [min_eq_right hksN.le]
      exact ⟨fun h ↦ by omega, fun ⟨h1, _⟩ ↦ by omega⟩
  rw [setIntegral_congr_set hset_ae,
    setIntegral_partition_Ico_ae (hκ'_m.aemeasurable.congr hκ_ae.symm) herr2_int]
  have hterm : ∀ k ∈ Finset.Ico (ks + 1) (N + 1),
      ∫ ω in {ω | κ ω = k}, err ω ^ 2 ∂P ≤ (I.card : ℝ) * (√(C₄ + 1) * B) := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk_lo, _⟩
    let E : Set Ω := {ω | κ' ω = k}
    have hE_m : MeasurableSet E := hκ'_m (measurableSet_singleton k)
    have hE_ae : ({ω | κ ω = k} : Set Ω) =ᵐ[P] E := by
      filter_upwards [hκ_ae] with ω hω
      change κ ω = k ↔ κ' ω = k
      rw [hω]
    rw [setIntegral_congr_set hE_ae]
    have hpt : ∀ᵐ ω ∂P, E.indicator (fun ω ↦ err ω ^ 2) ω ≤
        E.indicator (fun ω ↦ ∑ j ∈ I, g k j ω ^ 2) ω := by
      filter_upwards [hκ_ae] with ω hω
      by_cases hmem : ω ∈ E
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        exact hpt_le k hk ω (hω.trans hmem)
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
    have hsum_int : Integrable (fun ω ↦ ∑ j ∈ I, g k j ω ^ 2) P :=
      (integrable_and_integral_finset_sum' I (hg2 k hk)).1
    have hmono := integral_mono_ae (herr2_int.indicator hE_m) (hsum_int.indicator hE_m) hpt
    rw [integral_indicator hE_m, integral_indicator hE_m,
      setIntegral_finset_sum' I (hg2 k hk)] at hmono
    have hP_eq : P.real E = P.real {ω | κ ω = k} := measureReal_congr hE_ae.symm
    refine hmono.trans ?_
    calc (∑ j ∈ I, ∫ ω in E, g k j ω ^ 2 ∂P)
        ≤ ∑ _j ∈ I, (√(C₄ + 1) * B) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hcs := setIntegral_sq_le_of_integral_pow_four_le (hg0 k j)
            (hg2 k hk j hj) (hg4 k hk j hj) hC₄_nn (hg_c4 k hk j hj) hE_m
          rw [hP_eq] at hcs
          exact hcs.trans (mul_le_mul_of_nonneg_left (hov k (by omega)) (Real.sqrt_nonneg _))
      _ = (I.card : ℝ) * (√(C₄ + 1) * B) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((N + 1 - (ks + 1) : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
  calc (∑ k ∈ Finset.Ico (ks + 1) (N + 1), ∫ ω in {ω | κ ω = k}, err ω ^ 2 ∂P)
      ≤ ∑ _k ∈ Finset.Ico (ks + 1) (N + 1), ((I.card : ℝ) * (√(C₄ + 1) * B)) :=
        Finset.sum_le_sum hterm
    _ = ((N + 1 - (ks + 1) : ℕ) : ℝ) * ((I.card : ℝ) * (√(C₄ + 1) * B)) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (N : ℝ) * ((I.card : ℝ) * (√(C₄ + 1) * B)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (N : ℝ) * (I.card : ℝ) * √(C₄ + 1) * B := by ring

private lemma nat_sqrt_mul_nat_sqrt_mul_le (n m : ℕ) :
    Nat.sqrt n * Nat.sqrt (n * m) ≤ n * m := by
  by_contra h
  push Not at h
  have hsq : (n * m) * (n * m) < (Nat.sqrt n * Nat.sqrt (n * m)) *
      (Nat.sqrt n * Nat.sqrt (n * m)) := Nat.mul_lt_mul'' h h
  have hprod : (Nat.sqrt n * Nat.sqrt (n * m)) * (Nat.sqrt n * Nat.sqrt (n * m)) ≤
      n * (n * m) := by
    calc (Nat.sqrt n * Nat.sqrt (n * m)) * (Nat.sqrt n * Nat.sqrt (n * m))
        = (Nat.sqrt n * Nat.sqrt n) * (Nat.sqrt (n * m) * Nat.sqrt (n * m)) := by ring
      _ ≤ n * (n * m) := Nat.mul_le_mul (Nat.sqrt_le n) (Nat.sqrt_le (n * m))
  have hnm : n * (n * m) ≤ (n * m) * (n * m) := by
    calc n * (n * m) = n * n * m := by ring
      _ ≤ n * n * (m * m) := Nat.mul_le_mul_left (n * n) (Nat.le_mul_self m)
      _ = (n * m) * (n * m) := by ring
  omega

private lemma rpow_one_div_div_self {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    x ^ (1 / (1 + 2 * a)) / x = x ^ (-(2 * a) / (1 + 2 * a)) := by
  have h12 : 1 + 2 * a ≠ 0 := by linarith
  rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx]
  congr 1; field_simp [h12]; ring

private lemma nat_sqrt_succ_rpow_neg_two_le {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 1 / 2 ≤ a) :
    ((Nat.sqrt N : ℝ) + 1) ^ (-2 * a) ≤ (N : ℝ) ^ (-(2 * a) / (1 + 2 * a)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hsqrt : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (Nat.sqrt N : ℝ) + 1 := by
    rw [← Real.sqrt_eq_rpow]; exact (real_sqrt_lt_nat_sqrt_succ N).le
  have hrp1 : ((Nat.sqrt N : ℝ) + 1) ^ (-2 * a) ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (-2 * a) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hsqrt (by linarith)
  have hrp_eq : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (-2 * a) = (N : ℝ) ^ (-a) := by
    rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
  have hexp : -a ≤ -(2 * a) / (1 + 2 * a) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * a)]; nlinarith
  exact (hrp1.trans_eq hrp_eq).trans (Real.rpow_le_rpow_of_exponent_le hN1 hexp)

private lemma rpow_min_le_rateF {n m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {α αtilde : ℝ}
    (hαtilde : 0 < αtilde) :
    ((n * m : ℕ) : ℝ) ^ (-(2 * min α αtilde) / (1 + 2 * min α αtilde)) ≤
      (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
        ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases le_total α αtilde with hle | hge
  · rw [min_eq_left hle]; exact le_add_of_nonneg_left (by positivity)
  · rw [min_eq_right hge]
    have hn_le_N : (n : ℝ) ≤ ((n * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right n (by omega)
    have hp : ((n * m : ℕ) : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤
        (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) :=
      Real.rpow_le_rpow_of_nonpos hn_pos hn_le_N
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    exact hp.trans (le_add_of_nonneg_right (by positivity))

private lemma sum_Ico_le_tsum_nat_add' {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ k, 0 ≤ f k)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (∑ k ∈ Finset.Ico k₁ k₂, f k) ≤ ∑' k : ℕ, f (k + k₁) := by
  have h1 : (∑ k ∈ Finset.range k₂, f k) ≤ ∑' k : ℕ, f k :=
    hf.sum_le_tsum (Finset.range k₂) (fun k _ ↦ hf0 k)
  rw [← Finset.sum_range_add_sum_Ico f hk, ← hf.sum_add_tsum_nat_add k₁] at h1
  linarith

private lemma inv_n_mul_m_sub_one_le {m n : ℕ} (hm : 2 ≤ m) :
    ((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹ ≤ 2 * ((n : ℝ) * (m : ℝ))⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hm1_inv : ((m - 1 : ℕ) : ℝ)⁻¹ ≤ 2 * (m : ℝ)⁻¹ := by
    rw [inv_eq_one_div, show 2 * (m : ℝ)⁻¹ = 2 / (m : ℝ) by ring, div_le_div_iff₀ hm1_pos hm_pos]
    linarith
  calc ((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹
      = (n : ℝ)⁻¹ * ((m - 1 : ℕ) : ℝ)⁻¹ := mul_inv _ _
    _ ≤ (n : ℝ)⁻¹ * (2 * (m : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hm1_inv (by positivity)
    _ = 2 * ((n : ℝ) * (m : ℝ))⁻¹ := by rw [mul_inv]; ring

private lemma tsum_tlam_le_const {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : TwoLevelFreqSetup m Ω P) :
    (∑' k : ℕ, (M.tlam k : ℝ)) ≤ max 1 M.d₂ * (1 + (2 * M.αtilde)⁻¹) := by
  simpa only [add_zero, Nat.cast_zero, zero_add, Real.one_rpow, mul_one] using tsum_tlam_drop_le M 0

/-! ### 2. Uniform fourth-moment bounds on the search grids -/

private lemma doubleThreshEstF_fourth_moment_unif {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (M : TwoLevelFreqSetup m Ω P) {α R : ℝ} (hα : 0 < α)
    (hm : 2 ≤ m) (hn : 1 ≤ n) {gStar : L2Unit} (hgStar : gStar ∈ M.ψ.sobolevEllipsoid α R)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ Nat.sqrt n) (hk₂ : k₂ ≤ Nat.sqrt (n * m)) :
    ∫ ω, ‖doubleThreshEstF M.ψ k₁ (max k₁ k₂) (M.obsMatrix n gStar ω) -
        M.subjOneFunc gStar ω‖ ^ 4 ∂P ≤
      784 * (3 + 3 * max 1 M.d₂ * (1 + (2 * M.αtilde)⁻¹) + R ^ 2) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_ge1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
    have : 1 ≤ m - 1 := by omega
    exact_mod_cast this
  let k₂' : ℕ := max k₁ k₂
  have hk₁_le_n : (k₁ : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast hk₁.trans (Nat.sqrt_le_self n)
  have hk₂'_le_nm : k₂' ≤ n * m :=
    (max_le (hk₁.trans (Nat.sqrt_le_sqrt (Nat.le_mul_of_pos_right n (by omega)))) hk₂).trans
      (Nat.sqrt_le_self (n * m))
  have hico_le : (∑ k ∈ Finset.Ico k₁ k₂',
      ((M.tlam k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) + (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹))) ≤
      2 * (∑' k : ℕ, (M.tlam k : ℝ)) + 2 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have ht1 := M.summable_tlam.sum_le_tsum (Finset.Ico k₁ k₂') fun _ _ ↦ (M.tlam _).coe_nonneg
    have hcoeff : 1 + ((m - 1 : ℕ) : ℝ)⁻¹ ≤ 2 := by linarith [inv_le_one_of_one_le₀ hm1_ge1]
    have hpart1 : (∑ k ∈ Finset.Ico k₁ k₂', (M.tlam k : ℝ)) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) ≤
        2 * (∑' k : ℕ, (M.tlam k : ℝ)) :=
      (mul_le_mul ht1 hcoeff (by positivity) (tsum_nonneg fun _ ↦ (M.tlam _).coe_nonneg)).trans_eq
        (mul_comm _ _)
    have hsub_le : ((k₂' - k₁ : ℕ) : ℝ) ≤ (n : ℝ) * (m : ℝ) := by
      exact_mod_cast (Nat.sub_le k₂' k₁).trans hk₂'_le_nm
    have hpart2 : ((k₂' - k₁ : ℕ) : ℝ) * (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹) ≤ 2 :=
      (mul_le_mul hsub_le (inv_n_mul_m_sub_one_le hm) (by positivity) (by positivity)).trans_eq
        (by field_simp [hn_pos.ne', hm_pos.ne'])
    linarith
  have htail_le : (∑' k : ℕ, (⟪M.ψ (k + k₂'), gStar⟫_ℝ ^ 2 + (M.tlam (k + k₂') : ℝ))) ≤
      R ^ 2 + ∑' k : ℕ, (M.tlam k : ℝ) := by
    obtain ⟨hs1, hsob⟩ := M.ψ.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid hα.le hgStar k₂'
    rw [hs1.tsum_add ((summable_nat_add_iff k₂').mpr M.summable_tlam)]
    have hk2_ge1 : (1 : ℝ) ≤ (k₂' + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k₂']
    have hp1 : ((k₂' + 1 : ℝ) ^ (-2 * α)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk2_ge1 (by linarith)
    have hg_le : (∑' k : ℕ, ⟪M.ψ (k + k₂'), gStar⟫_ℝ ^ 2) ≤ R ^ 2 :=
      hsob.trans (by nlinarith [sq_nonneg R])
    have ht_le : (∑' k : ℕ, (M.tlam (k + k₂') : ℝ)) ≤ ∑' k : ℕ, (M.tlam k : ℝ) := by
      have hsp := M.summable_tlam.sum_add_tsum_nat_add k₂'
      have hnn : 0 ≤ ∑ j ∈ Finset.range k₂', (M.tlam j : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ (M.tlam _).coe_nonneg
      linarith
    linarith
  have htlam_c := tsum_tlam_le_const M
  have h4 := (doubleThreshEstF_fourth_moment_le M hm hn (le_max_left k₁ k₂) gStar).2
  have hinner_nn : 0 ≤ (k₁ : ℝ) / (n : ℝ) +
      (∑ k ∈ Finset.Ico k₁ k₂',
        ((M.tlam k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) + (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹))) +
      ∑' k : ℕ, (⟪M.ψ (k + k₂'), gStar⟫_ℝ ^ 2 + (M.tlam (k + k₂') : ℝ)) :=
    add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
      (tsum_nonneg fun _ ↦ by positivity)
  exact h4.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hinner_nn (by linarith) 2) (by norm_num))

private lemma threshEstG_fourth_moment_unif {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (M : TwoLevelFreqSetup m Ω P) {α R : ℝ} (hα : 0 < α)
    (hm : 1 ≤ m) (hn : 1 ≤ n) {gStar : L2Unit} (hgStar : gStar ∈ M.ψ.sobolevEllipsoid α R)
    {K : ℕ} (hK : K ≤ Nat.sqrt (n * m)) :
    ∫ ω, ‖threshEstG M.ψ K (M.obsMatrix n gStar ω) - gStar‖ ^ 4 ∂P ≤
      625 * (max 1 M.d₂ * (1 + (2 * M.αtilde)⁻¹) + 1 + R ^ 2) ^ 2 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hvar_le : (∑ k ∈ Finset.range K, ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ)) ≤
      max 1 M.d₂ * (1 + (2 * M.αtilde)⁻¹) + 1 := by
    have hsplit : (∑ k ∈ Finset.range K, ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ)) =
        (∑ k ∈ Finset.range K, (M.tlam k : ℝ)) / (m : ℝ) + (K : ℝ) / ((n : ℝ) * (m : ℝ)) := by
      simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, div_eq_mul_inv, mul_inv]; ring
    rw [hsplit]
    have h1 : (∑ k ∈ Finset.range K, (M.tlam k : ℝ)) / (m : ℝ) ≤ ∑' k : ℕ, (M.tlam k : ℝ) :=
      (div_le_self (Finset.sum_nonneg fun _ _ ↦ (M.tlam _).coe_nonneg) hm1).trans
        (M.summable_tlam.sum_le_tsum _ fun _ _ ↦ (M.tlam _).coe_nonneg)
    have h2 : (K : ℝ) / ((n : ℝ) * (m : ℝ)) ≤ 1 := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      rw [div_le_one (by positivity)]; exact_mod_cast hK.trans (Nat.sqrt_le_self (n * m))
    linarith [tsum_tlam_le_const M]
  have hbias_le : (∑' k : ℕ, ⟪M.ψ (k + K), gStar⟫_ℝ ^ 2) ≤ R ^ 2 := by
    have hsob := (M.ψ.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid hα.le hgStar K).2
    have hK_ge1 : (1 : ℝ) ≤ (K + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) K]
    have hp1 : ((K + 1 : ℝ) ^ (-2 * α)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hK_ge1 (by linarith)
    exact hsob.trans (by nlinarith [sq_nonneg R])
  have h4 := (threshEstG_fourth_moment_le M hm hn K gStar).2
  have hinner_nn : 0 ≤ (∑ k ∈ Finset.range K, ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ)) +
      ∑' k : ℕ, ⟪M.ψ (k + K), gStar⟫_ℝ ^ 2 :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)
  exact h4.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hinner_nn (by linarith) 2) (by norm_num))

/-! ### 3. Subject-specific adaptive minimax upper bound (Theorem 8) -/

private lemma thm_adaptivef_oracle_risk_le {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (M : TwoLevelFreqSetup m Ω P) {α αtilde R d₂ C₂_hi C_risk : ℝ}
    (hα : 1 / 2 ≤ α) (hαtilde : 1 / 2 ≤ αtilde) (hC₂_hi : 0 < C₂_hi)
    (hαt : M.αtilde = αtilde) (hd₂_eq : M.d₂ = d₂) (hm : 2 ≤ m) (hn : 1 ≤ n)
    {gStar : L2Unit} (hgStar : gStar ∈ M.ψ.sobolevEllipsoid α R)
    (hk₁s_rate : oracleBiasF M gStar (oracleThreshF2 M n gStar) +
      oracleVarF M n (oracleThreshF1 M n gStar) (oracleThreshF2 M n gStar) ≤
      C_risk * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
        ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))))
    (hk₂s_up : (oracleThreshF2 M n gStar : ℝ) ≤
      C₂_hi * (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * min α αtilde)))) :
    let k₁e := min (oracleThreshF1 M n gStar) (Nat.sqrt n)
    let k₂e := min (oracleThreshF2 M n gStar) (Nat.sqrt (n * m))
    let C_B := R ^ 2 + max 1 d₂ * (1 + (2 * αtilde)⁻¹)
    let R_rate := (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
      ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))
    (k₁e : ℝ) / (n : ℝ) ≤ C_risk * R_rate ∧
    (k₂e : ℝ) / ((n : ℝ) * (m : ℝ)) ≤ C₂_hi * R_rate ∧
    oracleBiasF M gStar k₂e + oracleVarF M n k₁e k₂e ≤
      (3 * C_risk + 3 * C₂_hi + 3 * C_B) * R_rate := by
  dsimp only
  have hα_pos : 0 < α := by linarith
  have hαtilde_pos : 0 < αtilde := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm1 : 1 ≤ m := by omega
  have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  have hN_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by positivity
  let N₁ : ℕ := Nat.sqrt n
  let N₂ : ℕ := Nat.sqrt (n * m)
  let k₁s : ℕ := oracleThreshF1 M n gStar
  let k₂s : ℕ := oracleThreshF2 M n gStar
  let k₁e : ℕ := min k₁s N₁
  let k₂e : ℕ := min k₂s N₂
  let C_B : ℝ := R ^ 2 + max 1 d₂ * (1 + (2 * αtilde)⁻¹)
  let R_rate : ℝ := (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
    ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))
  obtain ⟨_, hk₁s_le_k₂s, _, _⟩ := oracleThreshF1_spec M hm hn gStar
  obtain ⟨_, hk₂s_bias, _⟩ := oracleThreshF2_spec M hm1 hn gStar
  have hk₁e_le_k₂e : k₁e ≤ k₂e :=
    min_le_min hk₁s_le_k₂s (Nat.sqrt_le_sqrt (Nat.le_mul_of_pos_right n (by omega)))
  have hk₁s_div_rate : (k₁s : ℝ) / (n : ℝ) ≤ C_risk * R_rate := by
    have h2 : (k₁s : ℝ) / (n : ℝ) ≤ oracleBiasF M gStar k₂s + oracleVarF M n k₁s k₂s := by
      rw [oracleVarF_def]
      have hb := oracleBiasF_nonneg M gStar k₂s
      have hv : 0 ≤ ∑ k ∈ Finset.Ico k₁s k₂s,
          ((M.tlam k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) + (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹)) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    exact h2.trans hk₁s_rate
  have hk₁e_div_rate : (k₁e : ℝ) / (n : ℝ) ≤ C_risk * R_rate :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left k₁s N₁)) hn_pos.le).trans
      hk₁s_div_rate
  have hk₂s_div_rate : (k₂s : ℝ) / ((n : ℝ) * (m : ℝ)) ≤ C₂_hi * R_rate := by
    calc (k₂s : ℝ) / ((n : ℝ) * (m : ℝ))
        ≤ (C₂_hi * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * min α αtilde))) / ((n : ℝ) * (m : ℝ)) :=
          div_le_div_of_nonneg_right hk₂s_up (by positivity)
      _ = C₂_hi * (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * min α αtilde)) / ((n * m : ℕ) : ℝ)) := by
          rw [hN_cast]; ring
      _ = C₂_hi * ((n * m : ℕ) : ℝ) ^ (-(2 * min α αtilde) / (1 + 2 * min α αtilde)) := by
          rw [rpow_one_div_div_self hN_pos (lt_min hα_pos hαtilde_pos)]
      _ ≤ C₂_hi * R_rate :=
          mul_le_mul_of_nonneg_left (rpow_min_le_rateF hm1 hn hαtilde_pos) hC₂_hi.le
  have hk₂e_div_rate : (k₂e : ℝ) / ((n : ℝ) * (m : ℝ)) ≤ C₂_hi * R_rate :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left k₂s N₂)) (by positivity)).trans
      hk₂s_div_rate
  have hbias_bound : oracleBiasF M gStar k₂e ≤ (C₂_hi + C_B) * R_rate := by
    have hCB_nn : 0 ≤ C_B := by positivity
    have hR_nn : 0 ≤ R_rate := by positivity
    rcases le_or_gt k₂s N₂ with hle | hgt
    · rw [show k₂e = k₂s from min_eq_left hle]
      exact hk₂s_bias.trans (hk₂s_div_rate.trans (by nlinarith))
    · rw [show k₂e = N₂ from min_eq_right hgt.le]
      have hb := oracleBiasF_le_of_mem_sobolev M hα_pos hgStar N₂
      rw [hαt, hd₂_eq] at hb
      have hpow := (nat_sqrt_succ_rpow_neg_two_le (Nat.mul_le_mul hn hm1) (le_min hα hαtilde)).trans
        (rpow_min_le_rateF hm1 hn hαtilde_pos)
      exact hb.trans ((mul_le_mul_of_nonneg_left hpow hCB_nn).trans (by nlinarith))
  have hvar_bound : oracleVarF M n k₁e k₂e ≤ (3 * C_risk + 2 * C₂_hi + 2 * C_B) * R_rate := by
    rw [oracleVarF_def, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul]
    have hm1_ge1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
      have : 1 ≤ m - 1 := by omega
      exact_mod_cast this
    have hcoeff : 1 + ((m - 1 : ℕ) : ℝ)⁻¹ ≤ 2 := by linarith [inv_le_one_of_one_le₀ hm1_ge1]
    have hpart2 : ((k₂e - k₁e : ℕ) : ℝ) * (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹) ≤
        2 * C₂_hi * R_rate := by
      calc ((k₂e - k₁e : ℕ) : ℝ) * (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹)
          ≤ (k₂e : ℝ) * (2 * ((n : ℝ) * (m : ℝ))⁻¹) :=
            mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) (inv_n_mul_m_sub_one_le hm)
              (by positivity) (Nat.cast_nonneg _)
        _ = 2 * ((k₂e : ℝ) / ((n : ℝ) * (m : ℝ))) := by rw [div_eq_mul_inv]; ring
        _ ≤ 2 * (C₂_hi * R_rate) := mul_le_mul_of_nonneg_left hk₂e_div_rate (by norm_num)
        _ = 2 * C₂_hi * R_rate := by ring
    have htlam_tail : (∑' k : ℕ, (M.tlam (k + k₁e) : ℝ)) ≤ (C_risk + C_B) * R_rate := by
      have hCB_nn : 0 ≤ C_B := by positivity
      have hR_nn : 0 ≤ R_rate := by positivity
      rcases le_or_gt k₁s N₁ with hle | hgt
      · rw [show k₁e = k₁s from min_eq_left hle]
        exact (oracleThreshF1_tail_tlam_le M hm hn gStar).trans
          (hk₁s_div_rate.trans (by nlinarith))
      · rw [show k₁e = N₁ from min_eq_right hgt.le]
        have hd := tsum_tlam_drop_le M N₁
        rw [hαt, hd₂_eq] at hd
        have hpow := (nat_sqrt_succ_rpow_neg_two_le hn hαtilde).trans
          (le_add_of_nonneg_right (by positivity) :
            (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤ R_rate)
        have hC_risk_nn : 0 ≤ C_risk * R_rate :=
          (by positivity : (0 : ℝ) ≤ (k₁s : ℝ) / (n : ℝ)).trans hk₁s_div_rate
        exact hd.trans ((mul_le_mul (le_add_of_nonneg_left (sq_nonneg R)) hpow (by positivity)
          hCB_nn).trans (by linarith))
    have hpart1 : (∑ k ∈ Finset.Ico k₁e k₂e, (M.tlam k : ℝ)) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) ≤
        2 * (C_risk + C_B) * R_rate := by
      have hsum_le := sum_Ico_le_tsum_nat_add' M.summable_tlam
        (fun k ↦ (M.tlam k).coe_nonneg) hk₁e_le_k₂e
      calc (∑ k ∈ Finset.Ico k₁e k₂e, (M.tlam k : ℝ)) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹)
          ≤ (∑' k : ℕ, (M.tlam (k + k₁e) : ℝ)) * 2 :=
            mul_le_mul hsum_le hcoeff (by positivity) (tsum_nonneg fun _ ↦ (M.tlam _).coe_nonneg)
        _ ≤ ((C_risk + C_B) * R_rate) * 2 := mul_le_mul_of_nonneg_right htlam_tail (by norm_num)
        _ = 2 * (C_risk + C_B) * R_rate := by ring
    linarith
  exact ⟨hk₁e_div_rate, hk₂e_div_rate, by linarith⟩

private lemma thm_adaptivef_main_event {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : TwoLevelFreqSetup m Ω P) {α αtilde R d₂ τ₁ τ₂ C₂_hi C_risk : ℝ}
    (hα : 1 / 2 ≤ α) (hαtilde : 1 / 2 ≤ αtilde) (hτ₁ : 4 < τ₁) (hτ₂ : 6 < τ₂)
    (hC₂_hi : 0 < C₂_hi) (hαt : M.αtilde = αtilde) (hd₂_eq : M.d₂ = d₂) (hm : 2 ≤ m) (hn : 1 ≤ n)
    {gStar : L2Unit} (hgStar : gStar ∈ M.ψ.sobolevEllipsoid α R)
    (hk₁s_rate : oracleBiasF M gStar (oracleThreshF2 M n gStar) +
      oracleVarF M n (oracleThreshF1 M n gStar) (oracleThreshF2 M n gStar) ≤
      C_risk * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
        ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))))
    (hk₂s_up : (oracleThreshF2 M n gStar : ℝ) ≤
      C₂_hi * (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * min α αtilde))))
    {κ₁' κ₂' : Ω → ℕ} (hκ₁'_m : Measurable κ₁') (hκ₂'_m : Measurable κ₂')
    (hκ₁_ae : (fun ω ↦ adaptThreshF1 M.ψ n τ₁ (M.obsMatrix n gStar ω)) =ᵐ[P] κ₁')
    (hκ₂_ae : (fun ω ↦ adaptThreshF2 M.ψ n τ₂ (M.obsMatrix n gStar ω)) =ᵐ[P] κ₂') :
    ∫ ω in {ω | κ₁' ω ≤ min (oracleThreshF1 M n gStar) (Nat.sqrt n)} ∩
        {ω | κ₂' ω ≤ min (oracleThreshF2 M n gStar) (Nat.sqrt (n * m))},
        ‖adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2 ∂P ≤
      (4 * τ₁ * C_risk + 4 * τ₂ * C₂_hi + 6 * C_risk + 6 * C₂_hi +
        6 * (R ^ 2 + max 1 d₂ * (1 + (2 * αtilde)⁻¹))) *
        ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
          ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  have hprob := M.isProbabilityMeasure
  let N₁ : ℕ := Nat.sqrt n
  let N₂ : ℕ := Nat.sqrt (n * m)
  let k₁e : ℕ := min (oracleThreshF1 M n gStar) N₁
  let k₂e : ℕ := min (oracleThreshF2 M n gStar) N₂
  let R_rate : ℝ := (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
    ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))
  obtain ⟨_, hk₁s_le_k₂s, _, _⟩ := oracleThreshF1_spec M hm hn gStar
  have hk₁e_le_N₁ : k₁e ≤ N₁ := min_le_right _ _
  have hk₂e_le_N₂ : k₂e ≤ N₂ := min_le_right _ _
  have hk₁e_le_k₂e : k₁e ≤ k₂e :=
    min_le_min hk₁s_le_k₂s (Nat.sqrt_le_sqrt (Nat.le_mul_of_pos_right n (by omega)))
  obtain ⟨hk₁e_div_rate, hk₂e_div_rate, horacle_le⟩ :=
    thm_adaptivef_oracle_risk_le M hα hαtilde hC₂_hi hαt hd₂_eq hm hn hgStar hk₁s_rate hk₂s_up
  let S : Set Ω := {ω | κ₁' ω ≤ k₁e} ∩ {ω | κ₂' ω ≤ k₂e}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le hκ₁'_m measurable_const).inter (measurableSet_le hκ₂'_m measurable_const)
  let c_det : ℝ := 4 * (τ₁ * (k₁e : ℝ) / (n : ℝ) + τ₂ * (k₂e : ℝ) / ((n : ℝ) * (m : ℝ)))
  let g_dom : Ω → ℝ := fun ω ↦ c_det +
    2 * ‖doubleThreshEstF M.ψ k₁e k₂e (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2
  have hpt_ae : ∀ᵐ ω ∂P,
      S.indicator
        (fun ω ↦ ‖adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2) ω ≤
      g_dom ω := by
    filter_upwards [hκ₁_ae, hκ₂_ae] with ω h1_eq h2_eq
    have hτ₁_pos : 0 < τ₁ := by linarith
    have hτ₂_pos : 0 < τ₂ := by linarith
    by_cases hmem : ω ∈ S
    · rw [Set.indicator_of_mem hmem]
      let Y := M.obsMatrix n gStar ω
      let κ₁ := adaptThreshF1 M.ψ n τ₁ Y
      let κ₂ := adaptThreshF2 M.ψ n τ₂ Y
      have hκ₁_le : κ₁ ≤ k₁e := by dsimp only [κ₁, Y]; rw [h1_eq]; exact hmem.1
      have hκ₂_le : κ₂ ≤ k₂e := by dsimp only [κ₂, Y]; rw [h2_eq]; exact hmem.2
      obtain ⟨hκ₁_ge1, _, hκ₁_cmp, _⟩ := adaptThreshF1_spec hn M.ψ τ₁ Y
      obtain ⟨hκ₂_ge1, _, hκ₂_cmp, _⟩ := adaptThreshF2_spec (by omega : 1 ≤ m) hn M.ψ τ₂ Y
      have htri := norm_sub_sq_le_two (doubleThreshEstF M.ψ κ₁ (max κ₁ κ₂) Y)
        (doubleThreshEstF M.ψ k₁e k₂e Y) (M.subjOneFunc gStar ω)
      have hmid := norm_doubleThreshEstF_sub_mid_le M.ψ hκ₁_ge1 hκ₁_le hκ₂_ge1 hκ₂_le
        hk₁e_le_k₂e Y
      have hterm1 : ‖doubleThreshEstF M.ψ κ₁ k₂e Y - doubleThreshEstF M.ψ k₁e k₂e Y‖ ^ 2 ≤
          τ₁ * (k₁e : ℝ) / (n : ℝ) := by
        rcases eq_or_lt_of_le hκ₁_le with heq | hlt
        · rw [heq, sub_self, norm_zero, zero_pow two_ne_zero]; positivity
        · rw [norm_doubleThreshEstF_left_sub_sq M.ψ hκ₁_le hk₁e_le_k₂e Y,
            ← norm_doubleThreshEstF_left_sub_sq M.ψ hκ₁_le hk₁e_le_N₁ Y]
          exact hκ₁_cmp k₁e hlt hk₁e_le_N₁
      have hterm2 : ‖doubleThreshEstF M.ψ 1 κ₂ Y - doubleThreshEstF M.ψ 1 k₂e Y‖ ^ 2 ≤
          τ₂ * (k₂e : ℝ) / ((n : ℝ) * (m : ℝ)) := by
        rcases eq_or_lt_of_le hκ₂_le with heq | hlt
        · rw [heq, sub_self, norm_zero, zero_pow two_ne_zero]; positivity
        · exact hκ₂_cmp k₂e hlt hk₂e_le_N₂
      rw [adaptEstF_def]; dsimp only [g_dom, c_det]; linarith
    · rw [Set.indicator_of_notMem hmem]; dsimp only [g_dom, c_det]; positivity
  obtain ⟨hmse_int, hmse_eq⟩ := doubleThreshEstF_mse M hm hn hk₁e_le_k₂e gStar
  have hint_rhs : Integrable g_dom P := (integrable_const c_det).add (hmse_int.const_mul 2)
  have hint_bound : ∫ ω in S,
      ‖adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2 ∂P ≤
      c_det + 2 * (oracleBiasF M gStar k₂e + oracleVarF M n k₁e k₂e) := by
    have hmono := integral_mono_ae
      ((integrable_adaptEstF_sub M hm hn τ₁ τ₂ gStar).1.indicator hS_meas) hint_rhs hpt_ae
    rw [integral_indicator hS_meas,
      integral_add (integrable_const c_det) (hmse_int.const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul, hmse_eq] at hmono
    rw [oracleBiasF_def, oracleVarF_def]; linarith
  have hc_det_le : c_det ≤ (4 * τ₁ * C_risk + 4 * τ₂ * C₂_hi) * R_rate := by
    have hτ₁_pos : 0 < τ₁ := by linarith
    have hτ₂_pos : 0 < τ₂ := by linarith
    dsimp only [c_det]; rw [mul_div_assoc τ₁, mul_div_assoc τ₂]
    nlinarith [hk₁e_div_rate, hk₂e_div_rate]
  linarith

/-- Adaptive minimax MSE upper bound for the subject-specific double-thresholding Lepskii
estimator `adaptEstF` over the Sobolev ellipsoid when $\alpha \ge 1/2$, $\tilde\alpha \ge 1/2$,
$\tau_1 > 4$, $\tau_2 > 6$, and $m \le c_m \exp(c n^{1/(1 + 2A)})$ for $A > \max(\alpha,
\tilde\alpha)$. -/
theorem thm_adaptivef {α αtilde R d₁ d₂ τ₁ τ₂ c c_m A : ℝ}
    (hα : 1 / 2 ≤ α) (hαtilde : 1 / 2 ≤ αtilde) (hR : 0 ≤ R) (hd₁ : 0 < d₁)
    (hτ₁ : 4 < τ₁) (hτ₂ : 6 < τ₂) (hc : 0 < c) (hc_m : 0 < c_m)
    (hA : max α αtilde < A) :
    ∃ D > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 2 ≤ m → 1 ≤ n →
      (m : ℝ) ≤ c_m * Real.exp (c * (n : ℝ) ^ (1 / (1 + 2 * A))) →
      ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2 ∂P ≤
          D * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
            ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  have hα_pos : 0 < α := by linarith
  have hαtilde_pos : 0 < αtilde := by linarith
  have hτ₁_pos : 0 < τ₁ := by linarith
  have hτ₂_pos : 0 < τ₂ := by linarith
  obtain ⟨C₁_lo, hC₁_lo, _, _, C_risk, hC_risk, hk₁_bnds⟩ :=
    oracleThreshF1_bounds (d₁ := d₁) (d₂ := d₂) hα_pos hR hαtilde_pos hd₁
  obtain ⟨C₂_lo, hC₂_lo, C₂_hi, hC₂_hi, hk₂_bnds⟩ :=
    oracleThreshF2_bounds (d₁ := d₁) (d₂ := d₂) hα_pos hR hαtilde_pos hd₁
  obtain ⟨c_ov, hc_ov, hov⟩ :=
    lemma_S2_thresholdf_overshoot (d₁ := d₁) (d₂ := d₂) hα_pos hR hαtilde_pos hd₁ hτ₁ hτ₂
  let c₀ : ℝ := min (c_ov * C₁_lo) (c_ov * C₂_lo)
  have hc₀ : 0 < c₀ := by positivity
  obtain ⟨C_sub, hC_sub, hsubexp⟩ := subexp_nm_rate_le hα_pos hαtilde_pos hc hc_m hA hc₀
  let C_B : ℝ := R ^ 2 + max 1 d₂ * (1 + (2 * αtilde)⁻¹)
  let C₄ : ℝ := 784 * (3 + 3 * max 1 d₂ * (1 + (2 * αtilde)⁻¹) + R ^ 2) ^ 2
  let C_main : ℝ := 4 * τ₁ * C_risk + 4 * τ₂ * C₂_hi + 6 * C_risk + 6 * C₂_hi + 6 * C_B
  let C_ov : ℝ := 2 * √(C₄ + 1) * c_ov⁻¹ * C_sub
  let D : ℝ := C_main + C_ov
  refine ⟨D, by positivity, fun {m n Ω _ P} M hαt hd₁_eq hd₂_eq hm hn hm_bound gStar hgStar ↦ ?_⟩
  have hprob := M.isProbabilityMeasure
  let N₁ : ℕ := Nat.sqrt n
  let N₂ : ℕ := Nat.sqrt (n * m)
  let κ₁ : Ω → ℕ := fun ω ↦ adaptThreshF1 M.ψ n τ₁ (M.obsMatrix n gStar ω)
  let κ₂ : Ω → ℕ := fun ω ↦ adaptThreshF2 M.ψ n τ₂ (M.obsMatrix n gStar ω)
  have hκ₁_aem : AEMeasurable κ₁ P :=
    (measurable_adaptThreshF1 M.ψ n τ₁).comp_aemeasurable (M.aemeasurable_obsMatrix n gStar)
  have hκ₂_aem : AEMeasurable κ₂ P :=
    (measurable_adaptThreshF2 M.ψ n τ₂).comp_aemeasurable (M.aemeasurable_obsMatrix n gStar)
  let κ₁' : Ω → ℕ := hκ₁_aem.mk κ₁
  let κ₂' : Ω → ℕ := hκ₂_aem.mk κ₂
  have hκ₁'_m : Measurable κ₁' := hκ₁_aem.measurable_mk
  have hκ₂'_m : Measurable κ₂' := hκ₂_aem.measurable_mk
  let k₁e : ℕ := min (oracleThreshF1 M n gStar) N₁
  let k₂e : ℕ := min (oracleThreshF2 M n gStar) N₂
  have herr2_int := (integrable_adaptEstF_sub M hm hn τ₁ τ₂ gStar).1
  have hsplit := integral_le_setIntegral_three (fun _ ↦ sq_nonneg _) herr2_int
    ((measurableSet_le hκ₁'_m measurable_const).inter (measurableSet_le hκ₂'_m measurable_const))
    (measurableSet_lt measurable_const hκ₁'_m) (measurableSet_lt measurable_const hκ₂'_m)
    (fun ω ↦ by
      rcases le_or_gt (κ₁' ω) k₁e with h1 | h1
      · rcases le_or_gt (κ₂' ω) k₂e with h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h1))
  obtain ⟨hk₁s_lo, _, hk₁s_rate⟩ := hk₁_bnds M hαt hd₁_eq hd₂_eq hm hn gStar hgStar
  obtain ⟨hk₂s_lo, hk₂s_up⟩ := hk₂_bnds M hαt hd₁_eq hd₂_eq (by omega) hn gStar hgStar
  obtain ⟨hov₁, hov₂⟩ := hov M hαt hd₁_eq hd₂_eq hm hn gStar hgStar
  have hmain := thm_adaptivef_main_event M hα hαtilde hτ₁ hτ₂ hC₂_hi hαt hd₂_eq hm hn
    hgStar hk₁s_rate hk₂s_up hκ₁'_m hκ₂'_m hκ₁_aem.ae_eq_mk hκ₂_aem.ae_eq_mk
  let B_exp : ℝ := c_ov⁻¹ * Real.exp (-c₀ * (n : ℝ) ^ (1 / (1 + 2 * αtilde)))
  have hlo₁ : c₀ * (n : ℝ) ^ (1 / (1 + 2 * αtilde)) ≤ c_ov * (oracleThreshF1 M n gStar : ℝ) := by
    calc c₀ * (n : ℝ) ^ (1 / (1 + 2 * αtilde))
        ≤ (c_ov * C₁_lo) * (n : ℝ) ^ (1 / (1 + 2 * αtilde)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = c_ov * (C₁_lo * (n : ℝ) ^ (1 / (1 + 2 * αtilde))) := by ring
      _ ≤ c_ov * (oracleThreshF1 M n gStar : ℝ) := mul_le_mul_of_nonneg_left hk₁s_lo hc_ov.le
  have hlo₂ : c₀ * (n : ℝ) ^ (1 / (1 + 2 * αtilde)) ≤ c_ov * (oracleThreshF2 M n gStar : ℝ) := by
    have hn_le_N : (n : ℝ) ≤ ((n * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right n (by omega)
    have hrp := Real.rpow_le_rpow (by positivity) hn_le_N
      (by positivity : 0 ≤ 1 / (1 + 2 * αtilde))
    calc c₀ * (n : ℝ) ^ (1 / (1 + 2 * αtilde))
        ≤ (c_ov * C₂_lo) * (n : ℝ) ^ (1 / (1 + 2 * αtilde)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ (c_ov * C₂_lo) * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * αtilde)) :=
          mul_le_mul_of_nonneg_left hrp (by positivity)
      _ = c_ov * (C₂_lo * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * αtilde))) := by ring
      _ ≤ c_ov * (oracleThreshF2 M n gStar : ℝ) := mul_le_mul_of_nonneg_left hk₂s_lo hc_ov.le
  let f : ℕ → ℕ → Ω → ℝ := fun k₁ k₂ ω ↦
    ‖doubleThreshEstF M.ψ k₁ (max k₁ k₂) (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖
  have hov1_raw := overshoot_setIntegral_le hκ₁'_m hκ₁_aem.ae_eq_mk
    (fun ω ↦ (adaptThreshF1_spec hn M.ψ τ₁ (M.obsMatrix n gStar ω)).2.1) herr2_int
    (I := Finset.Ico 1 (N₂ + 1)) (g := f) (C₄ := C₄) (B := B_exp) (by positivity) (by positivity)
    (fun _ _ _ ↦ norm_nonneg _)
    (fun k₁ _ k₂ _ ↦ (doubleThreshEstF_mse M hm hn (le_max_left k₁ k₂) gStar).1)
    (fun k₁ _ k₂ _ ↦ (doubleThreshEstF_fourth_moment_le M hm hn (le_max_left k₁ k₂) gStar).1)
    (fun k₁ hk₁ k₂ hk₂ ↦ by
      have h := doubleThreshEstF_fourth_moment_unif M hα_pos hm hn hgStar
        (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk₁).2)
        (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk₂).2)
      rwa [hαt, hd₂_eq] at h)
    (fun k₁ _ ω hω ↦ by
      have h2 := adaptThreshF2_spec (by omega : 1 ≤ m) hn M.ψ τ₂ (M.obsMatrix n gStar ω)
      rw [adaptEstF_def]
      change ‖doubleThreshEstF M.ψ (κ₁ ω) (max (κ₁ ω) (κ₂ ω)) _ - _‖ ^ 2 ≤ _
      rw [hω]
      exact Finset.single_le_sum (f := fun k₂ ↦ f k₁ k₂ ω ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_Ico.mpr ⟨h2.1, Nat.lt_succ_of_le h2.2.1⟩))
    (fun k₁ hk₁ ↦ (hov₁ k₁ hk₁).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)))
  have hov2_raw := overshoot_setIntegral_le hκ₂'_m hκ₂_aem.ae_eq_mk
    (fun ω ↦ (adaptThreshF2_spec (by omega : 1 ≤ m) hn M.ψ τ₂ (M.obsMatrix n gStar ω)).2.1)
    herr2_int (I := Finset.Ico 1 (N₁ + 1)) (g := fun k₂ k₁ ω ↦ f k₁ k₂ ω) (C₄ := C₄) (B := B_exp)
    (by positivity) (by positivity) (fun _ _ _ ↦ norm_nonneg _)
    (fun k₂ _ k₁ _ ↦ (doubleThreshEstF_mse M hm hn (le_max_left k₁ k₂) gStar).1)
    (fun k₂ _ k₁ _ ↦ (doubleThreshEstF_fourth_moment_le M hm hn (le_max_left k₁ k₂) gStar).1)
    (fun k₂ hk₂ k₁ hk₁ ↦ by
      have h := doubleThreshEstF_fourth_moment_unif M hα_pos hm hn hgStar
        (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk₁).2)
        (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk₂).2)
      rwa [hαt, hd₂_eq] at h)
    (fun k₂ _ ω hω ↦ by
      have h1 := adaptThreshF1_spec hn M.ψ τ₁ (M.obsMatrix n gStar ω)
      rw [adaptEstF_def]
      change ‖doubleThreshEstF M.ψ (κ₁ ω) (max (κ₁ ω) (κ₂ ω)) _ - _‖ ^ 2 ≤ _
      rw [hω]
      exact Finset.single_le_sum (f := fun k₁ ↦ f k₁ k₂ ω ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_Ico.mpr ⟨h1.1, Nat.lt_succ_of_le h1.2.1⟩))
    (fun k₂ hk₂ ↦ (hov₂ k₂ hk₂).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)))
  rw [Nat.card_Ico, show N₂ + 1 - 1 = N₂ by omega] at hov1_raw
  rw [Nat.card_Ico, show N₁ + 1 - 1 = N₁ by omega] at hov2_raw
  have hprod_le : (N₁ : ℝ) * (N₂ : ℝ) ≤ ((n * m : ℕ) : ℝ) := by
    exact_mod_cast nat_sqrt_mul_nat_sqrt_mul_le n m
  have hov_rate : 2 * ((N₁ : ℝ) * (N₂ : ℝ) * √(C₄ + 1) * B_exp) ≤
      C_ov * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
        ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
    have hle : ((n * m : ℕ) : ℝ) * Real.exp (-c₀ * (n : ℝ) ^ (1 / (1 + 2 * αtilde))) ≤
        C_sub * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
          ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) :=
      (hsubexp (by omega : 1 ≤ m) hn hm_bound).1.trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC_sub.le)
    calc 2 * ((N₁ : ℝ) * (N₂ : ℝ) * √(C₄ + 1) * B_exp)
        = (2 * √(C₄ + 1) * B_exp) * ((N₁ : ℝ) * (N₂ : ℝ)) := by ring
      _ ≤ (2 * √(C₄ + 1) * B_exp) * ((n * m : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (2 * √(C₄ + 1) * c_ov⁻¹) *
            (((n * m : ℕ) : ℝ) * Real.exp (-c₀ * (n : ℝ) ^ (1 / (1 + 2 * αtilde)))) := by
          dsimp only [B_exp]; ring
      _ ≤ (2 * √(C₄ + 1) * c_ov⁻¹) *
            (C_sub * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
              ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = C_ov * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
            ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by dsimp only [C_ov]; ring
  have hcomm : (N₂ : ℝ) * (N₁ : ℝ) * √(C₄ + 1) * B_exp =
      (N₁ : ℝ) * (N₂ : ℝ) * √(C₄ + 1) * B_exp := by ring
  dsimp only [D, C_main, C_B]
  linarith

/-- Supremum-form adaptive minimax MSE upper bound for `adaptEstF` over the Sobolev ellipsoid. -/
theorem iSup_thm_adaptivef {α αtilde R d₁ d₂ τ₁ τ₂ c c_m A : ℝ}
    (hα : 1 / 2 ≤ α) (hαtilde : 1 / 2 ≤ αtilde) (hR : 0 ≤ R) (hd₁ : 0 < d₁)
    (hτ₁ : 4 < τ₁) (hτ₂ : 6 < τ₂) (hc : 0 < c) (hc_m : 0 < c_m)
    (hA : max α αtilde < A) :
    ∃ D > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 2 ≤ m → 1 ≤ n →
      (m : ℝ) ≤ c_m * Real.exp (c * (n : ℝ) ^ (1 / (1 + 2 * A))) →
      (⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2 ∂P) ≤
        D * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
          ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  obtain ⟨D, hD, hbound⟩ := thm_adaptivef (d₂ := d₂) hα hαtilde hR hd₁ hτ₁ hτ₂ hc hc_m hA
  exact ⟨D, hD, fun M hαt hd₁_eq hd₂_eq hm hn hm_bound ↦
    iSup_sobolevEllipsoid_le_of_forall (by positivity)
      (hbound M hαt hd₁_eq hd₂_eq hm hn hm_bound)⟩

/-! ### 4. Population adaptive minimax upper bound (Theorem 4) -/

private lemma thm_adaptiveg_main_event {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : TwoLevelFreqSetup m Ω P) {α αtilde R d₂ τ C_hi : ℝ}
    (hα : 1 / 2 ≤ α) (hαtilde : 0 < αtilde) (hτ : 6 < τ) (hC_hi : 0 < C_hi)
    (hαt : M.αtilde = αtilde) (hd₂_eq : M.d₂ = d₂) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {gStar : L2Unit} (hgStar : gStar ∈ M.ψ.sobolevEllipsoid α R)
    (hKs_bias : oracleBiasG M gStar (oracleThreshG M n gStar) ≤
      (oracleThreshG M n gStar : ℝ) / ((n : ℝ) * (m : ℝ)))
    (hKs_up : (oracleThreshG M n gStar : ℝ) ≤
      C_hi * (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) + (n : ℝ) ^ (1 / (1 + 2 * αtilde))))
    {κ' : Ω → ℕ} (hκ'_m : Measurable κ')
    (hκ_ae : (fun ω ↦ adaptThreshG M.ψ n τ (M.obsMatrix n gStar ω)) =ᵐ[P] κ') :
    ∫ ω in {ω | κ' ω ≤ min (oracleThreshG M n gStar) (Nat.sqrt (n * m))},
        ‖adaptEstG M.ψ n τ (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P ≤
      (2 * τ * C_hi + 2 * (max 1 d₂ * (1 + (2 * αtilde)⁻¹)) + 4 * C_hi + 2 * R ^ 2) *
        ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  have hprob := M.isProbabilityMeasure
  have hα_pos : 0 < α := by linarith
  have hτ_pos : 0 < τ := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  have hN_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by positivity
  let N₂ : ℕ := Nat.sqrt (n * m)
  let Ks : ℕ := oracleThreshG M n gStar
  let Ke : ℕ := min Ks N₂
  let C_tlam : ℝ := max 1 d₂ * (1 + (2 * αtilde)⁻¹)
  let R_rate : ℝ := (m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))
  have hKe_le_N₂ : Ke ≤ N₂ := min_le_right Ks N₂
  have hKs_div_rate : (Ks : ℝ) / ((n : ℝ) * (m : ℝ)) ≤ C_hi * R_rate := by
    have hterm1 : ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) / ((n : ℝ) * (m : ℝ)) =
        ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
      rw [← hN_cast, rpow_one_div_div_self hN_pos hα_pos]
    have hterm2 : (n : ℝ) ^ (1 / (1 + 2 * αtilde)) / ((n : ℝ) * (m : ℝ)) ≤ (m : ℝ)⁻¹ := by
      have hn_le1 : (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn1
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      calc (n : ℝ) ^ (1 / (1 + 2 * αtilde)) / ((n : ℝ) * (m : ℝ))
          = (m : ℝ)⁻¹ * ((n : ℝ) ^ (1 / (1 + 2 * αtilde)) / (n : ℝ)) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
        _ = (m : ℝ)⁻¹ * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
              rw [rpow_one_div_div_self hn_pos hαtilde]
        _ ≤ (m : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hn_le1 (by positivity)
        _ = (m : ℝ)⁻¹ := mul_one _
    calc (Ks : ℝ) / ((n : ℝ) * (m : ℝ))
        ≤ (C_hi * (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) +
            (n : ℝ) ^ (1 / (1 + 2 * αtilde)))) / ((n : ℝ) * (m : ℝ)) :=
          div_le_div_of_nonneg_right hKs_up (by positivity)
      _ = C_hi * (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) / ((n : ℝ) * (m : ℝ)) +
            (n : ℝ) ^ (1 / (1 + 2 * αtilde)) / ((n : ℝ) * (m : ℝ))) := by ring
      _ ≤ C_hi * R_rate := by
          rw [hterm1]
          exact mul_le_mul_of_nonneg_left (by dsimp only [R_rate]; linarith) hC_hi.le
  have hKe_div_rate : (Ke : ℝ) / ((n : ℝ) * (m : ℝ)) ≤ C_hi * R_rate :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left Ks N₂)) (by positivity)).trans
      hKs_div_rate
  have hS_meas : MeasurableSet {ω | κ' ω ≤ Ke} := measurableSet_le hκ'_m measurable_const
  let c_det : ℝ := 2 * (τ * (Ke : ℝ) / ((n : ℝ) * (m : ℝ)))
  let g_dom : Ω → ℝ := fun ω ↦ c_det +
    2 * ‖threshEstG M.ψ Ke (M.obsMatrix n gStar ω) - gStar‖ ^ 2
  have hpt_ae : ∀ᵐ ω ∂P,
      {ω | κ' ω ≤ Ke}.indicator
        (fun ω ↦ ‖adaptEstG M.ψ n τ (M.obsMatrix n gStar ω) - gStar‖ ^ 2) ω ≤ g_dom ω := by
    filter_upwards [hκ_ae] with ω hω
    by_cases hmem : κ' ω ≤ Ke
    · rw [Set.indicator_of_mem hmem]
      let Y := M.obsMatrix n gStar ω
      let κ := adaptThreshG M.ψ n τ Y
      have hκ_le : κ ≤ Ke := by dsimp only [κ, Y]; rw [hω]; exact hmem
      obtain ⟨_, _, hκ_cmp, _⟩ := adaptThreshG_spec hm hn M.ψ τ Y
      have htri := norm_sub_sq_le_two (threshEstG M.ψ κ Y) (threshEstG M.ψ Ke Y) gStar
      rw [norm_sub_rev (threshEstG M.ψ κ Y) (threshEstG M.ψ Ke Y)] at htri
      have hdiff : ‖threshEstG M.ψ Ke Y - threshEstG M.ψ κ Y‖ ^ 2 ≤
          τ * (Ke : ℝ) / ((n : ℝ) * (m : ℝ)) := by
        rcases eq_or_lt_of_le hκ_le with heq | hlt
        · rw [heq, sub_self, norm_zero, zero_pow two_ne_zero]; positivity
        · exact hκ_cmp Ke hlt hKe_le_N₂
      rw [adaptEstG_def]; dsimp only [g_dom, c_det]; linarith
    · rw [Set.indicator_of_notMem hmem]; dsimp only [g_dom, c_det]; positivity
  obtain ⟨hmse_int, hmse_eq⟩ := threshEstG_mse M hm hn Ke gStar
  have hint_rhs : Integrable g_dom P := (integrable_const c_det).add (hmse_int.const_mul 2)
  have hint_bound : ∫ ω in {ω | κ' ω ≤ Ke},
      ‖adaptEstG M.ψ n τ (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P ≤
      c_det + 2 * ((∑ k ∈ Finset.range Ke, ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ)) +
        oracleBiasG M gStar Ke) := by
    have hmono := integral_mono_ae
      ((integrable_adaptEstG_sub M hm hn τ gStar).1.indicator hS_meas) hint_rhs hpt_ae
    rw [integral_indicator hS_meas,
      integral_add (integrable_const c_det) (hmse_int.const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul, hmse_eq] at hmono
    rw [oracleBiasG_def]; exact hmono
  have hvar_bound : (∑ k ∈ Finset.range Ke, ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ)) ≤
      (C_tlam + C_hi) * R_rate := by
    have hsplit : (∑ k ∈ Finset.range Ke, ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ)) =
        (∑ k ∈ Finset.range Ke, (M.tlam k : ℝ)) * (m : ℝ)⁻¹ +
          (Ke : ℝ) / ((n : ℝ) * (m : ℝ)) := by
      simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, div_eq_mul_inv, mul_inv]; ring
    rw [hsplit]
    have htlam_m : (∑ k ∈ Finset.range Ke, (M.tlam k : ℝ)) * (m : ℝ)⁻¹ ≤ C_tlam * R_rate := by
      have h1 : (∑ k ∈ Finset.range Ke, (M.tlam k : ℝ)) ≤ C_tlam := by
        have h2 := (M.summable_tlam.sum_le_tsum (Finset.range Ke)
          fun _ _ ↦ (M.tlam _).coe_nonneg).trans (tsum_tlam_le_const M)
        rwa [hαt, hd₂_eq] at h2
      exact mul_le_mul h1 (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
    linarith
  have hbias_bound : oracleBiasG M gStar Ke ≤ (C_hi + R ^ 2) * R_rate := by
    have hR_nn : 0 ≤ R_rate := by positivity
    rcases le_or_gt Ks N₂ with hle | hgt
    · rw [show Ke = Ks from min_eq_left hle]
      exact hKs_bias.trans (hKs_div_rate.trans (by nlinarith [sq_nonneg R]))
    · rw [show Ke = N₂ from min_eq_right hgt.le, oracleBiasG_def]
      have hsob := (M.ψ.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid hα_pos.le hgStar N₂).2
      have hpow := (nat_sqrt_succ_rpow_neg_two_le (Nat.mul_le_mul hn hm) hα).trans
        (le_add_of_nonneg_left (by positivity) :
          ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤ R_rate)
      exact hsob.trans ((mul_le_mul_of_nonneg_right hpow (sq_nonneg R)).trans (by nlinarith))
  have hc_det_le : c_det ≤ (2 * τ * C_hi) * R_rate := by
    dsimp only [c_det]; rw [mul_div_assoc τ]; nlinarith [hKe_div_rate]
  linarith

/-- Adaptive minimax MSE upper bound for the population thresholding Lepskii estimator `adaptEstG`
over the Sobolev ellipsoid when $\alpha \ge 1/2$, $\tilde\alpha > 0$, $\tau > 6$, and
$m \le c_m \exp(c n^{1/(1 + 2A)})$ for $A > \max(\alpha, \tilde\alpha)$. -/
theorem thm_adaptiveg {α αtilde R d₁ d₂ τ c c_m A : ℝ}
    (hα : 1 / 2 ≤ α) (hαtilde : 0 < αtilde) (hR : 0 ≤ R) (hd₁ : 0 < d₁)
    (hτ : 6 < τ) (hc : 0 < c) (hc_m : 0 < c_m) (hA : max α αtilde < A) :
    ∃ D > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      (m : ℝ) ≤ c_m * Real.exp (c * (n : ℝ) ^ (1 / (1 + 2 * A))) →
      ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖adaptEstG M.ψ n τ (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P ≤
          D * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  have hα_pos : 0 < α := by linarith
  have hτ_pos : 0 < τ := by linarith
  obtain ⟨C_lo, hC_lo, C_hi, hC_hi, hKG_spec⟩ :=
    oracleThreshG_spec (d₁ := d₁) (d₂ := d₂) hα_pos hR hαtilde hd₁
  obtain ⟨c_ov, hc_ov, hov⟩ :=
    lemma_S2_thresholdg_overshoot (d₁ := d₁) (d₂ := d₂) hα_pos hR hαtilde hd₁ hτ
  let c₀ : ℝ := c_ov * C_lo
  have hc₀ : 0 < c₀ := by positivity
  obtain ⟨C_sub, hC_sub, hsubexp⟩ := subexp_nm_rate_le hα_pos hαtilde hc hc_m hA hc₀
  let C_tlam : ℝ := max 1 d₂ * (1 + (2 * αtilde)⁻¹)
  let C₄ : ℝ := 625 * (C_tlam + 1 + R ^ 2) ^ 2
  let C_main : ℝ := 2 * τ * C_hi + 2 * C_tlam + 4 * C_hi + 2 * R ^ 2
  let C_ov : ℝ := √(C₄ + 1) * c_ov⁻¹ * C_sub
  let D : ℝ := C_main + C_ov
  refine ⟨D, by positivity, fun {m n Ω _ P} M hαt hd₁_eq hd₂_eq hm hn hm_bound gStar hgStar ↦ ?_⟩
  have hprob := M.isProbabilityMeasure
  let N₂ : ℕ := Nat.sqrt (n * m)
  let κ : Ω → ℕ := fun ω ↦ adaptThreshG M.ψ n τ (M.obsMatrix n gStar ω)
  have hκ_aem : AEMeasurable κ P :=
    (measurable_adaptThreshG M.ψ n τ).comp_aemeasurable (M.aemeasurable_obsMatrix n gStar)
  let κ' : Ω → ℕ := hκ_aem.mk κ
  have hκ'_m : Measurable κ' := hκ_aem.measurable_mk
  let Ke : ℕ := min (oracleThreshG M n gStar) N₂
  have herr2_int := (integrable_adaptEstG_sub M hm hn τ gStar).1
  have hsplit := integral_le_setIntegral_two (fun _ ↦ sq_nonneg _) herr2_int
    (measurableSet_le hκ'_m measurable_const) (measurableSet_lt measurable_const hκ'_m)
    (fun ω ↦ le_or_gt (κ' ω) Ke)
  obtain ⟨_, hKs_bias, _, hKs_lo, hKs_up⟩ := hKG_spec M hαt hd₁_eq hd₂_eq hm hn gStar hgStar
  have hmain := thm_adaptiveg_main_event M hα hαtilde hτ hC_hi hαt hd₂_eq hm hn hgStar
    hKs_bias hKs_up hκ'_m hκ_aem.ae_eq_mk
  let B_exp : ℝ := c_ov⁻¹ * Real.exp (-c₀ * (n : ℝ) ^ (1 / (1 + 2 * αtilde)))
  have hlo : c₀ * (n : ℝ) ^ (1 / (1 + 2 * αtilde)) ≤ c_ov * (oracleThreshG M n gStar : ℝ) := by
    dsimp only [c₀]
    calc (c_ov * C_lo) * (n : ℝ) ^ (1 / (1 + 2 * αtilde))
        = c_ov * (C_lo * (n : ℝ) ^ (1 / (1 + 2 * αtilde))) := by ring
      _ ≤ c_ov * (oracleThreshG M n gStar : ℝ) := mul_le_mul_of_nonneg_left hKs_lo hc_ov.le
  have hov_raw := overshoot_setIntegral_le hκ'_m hκ_aem.ae_eq_mk
    (fun ω ↦ (adaptThreshG_spec hm hn M.ψ τ (M.obsMatrix n gStar ω)).2.1) herr2_int
    (I := {0}) (g := fun k _ ω ↦ ‖threshEstG M.ψ k (M.obsMatrix n gStar ω) - gStar‖)
    (C₄ := C₄) (B := B_exp) (by positivity) (by positivity) (fun _ _ _ ↦ norm_nonneg _)
    (fun k _ _ _ ↦ (threshEstG_mse M hm hn k gStar).1)
    (fun k _ _ _ ↦ (threshEstG_fourth_moment_le M hm hn k gStar).1)
    (fun k hk _ _ ↦ by
      have h := threshEstG_fourth_moment_unif M hα_pos hm hn hgStar
        (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)
      rwa [hαt, hd₂_eq] at h)
    (fun k _ ω hω ↦ by
      rw [Finset.sum_singleton, adaptEstG_def]
      change ‖threshEstG M.ψ (κ ω) _ - gStar‖ ^ 2 ≤ _
      rw [hω])
    (fun k hk ↦ (hov M hαt hd₁_eq hd₂_eq hm hn gStar hgStar k hk).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)))
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hov_raw
  have hN₂_le : (N₂ : ℝ) ≤ ((n * m : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sqrt_le_self (n * m))
  have hov_rate : (N₂ : ℝ) * √(C₄ + 1) * B_exp ≤
      C_ov * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
    have hle : ((n * m : ℕ) : ℝ) * Real.exp (-c₀ * (n : ℝ) ^ (1 / (1 + 2 * αtilde))) ≤
        C_sub * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) :=
      (hsubexp hm hn hm_bound).2.trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC_sub.le)
    calc (N₂ : ℝ) * √(C₄ + 1) * B_exp
        = (N₂ : ℝ) * (√(C₄ + 1) * B_exp) := by ring
      _ ≤ ((n * m : ℕ) : ℝ) * (√(C₄ + 1) * B_exp) :=
          mul_le_mul_of_nonneg_right hN₂_le (by positivity)
      _ = (√(C₄ + 1) * c_ov⁻¹) *
            (((n * m : ℕ) : ℝ) * Real.exp (-c₀ * (n : ℝ) ^ (1 / (1 + 2 * αtilde)))) := by
          dsimp only [B_exp]; ring
      _ ≤ (√(C₄ + 1) * c_ov⁻¹) *
            (C_sub * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = C_ov * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
          dsimp only [C_ov]; ring
  dsimp only [D, C_main, C_tlam]
  linarith

/-- Supremum-form adaptive minimax MSE upper bound for `adaptEstG` over the Sobolev ellipsoid. -/
theorem iSup_thm_adaptiveg {α αtilde R d₁ d₂ τ c c_m A : ℝ}
    (hα : 1 / 2 ≤ α) (hαtilde : 0 < αtilde) (hR : 0 ≤ R) (hd₁ : 0 < d₁)
    (hτ : 6 < τ) (hc : 0 < c) (hc_m : 0 < c_m) (hA : max α αtilde < A) :
    ∃ D > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      (m : ℝ) ≤ c_m * Real.exp (c * (n : ℝ) ^ (1 / (1 + 2 * A))) →
      (⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖adaptEstG M.ψ n τ (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P) ≤
        D * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  obtain ⟨D, hD, hbound⟩ := thm_adaptiveg (d₂ := d₂) hα hαtilde hR hd₁ hτ hc hc_m hA
  exact ⟨D, hD, fun M hαt hd₁_eq hd₂_eq hm hn hm_bound ↦
    iSup_sobolevEllipsoid_le_of_forall (by positivity)
      (hbound M hαt hd₁_eq hd₂_eq hm hn hm_bound)⟩

end Papers.arxiv_2310_02968

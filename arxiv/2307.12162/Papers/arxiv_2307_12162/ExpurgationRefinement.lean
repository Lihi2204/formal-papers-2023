module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Cocco, Albert Guillén i Fàbregas,
   Josep Font-Segura, "A Refinement of Expurgation", arXiv:2307.12162,
   https://arxiv.org/abs/2307.12162, DOI: https://doi.org/10.1109/TIT.2024.3388563. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.ChannelCoding.Expurgation
public import Papers.arxiv_2307_12162.Basic

/-!
# Repaired Lemma 1, Expurgation Refinement (Theorem 1), and DMC Product Invariance

Sections 2–4 core results for Giuseppe Cocco, Albert Guill\'en i F\`abregas, and Josep Font-Segura,
*A Refinement of Expurgation* (`TIT_Expu_ArXiv.tex`): the sharp
repaired tail bound replacing Lemma 1 (`\label{th:lb_exp}`), the main expurgation refinement
concentration theorem (`\label{theo:1}`) in general, optimal-order, arbitrary-ML-decoder, and
constructive vanishing-slack forms, and blocklength product-channel invariance of all expurgation
functionals under $n$-shot discrete memoryless channels `dmcBlockChannel W₀ n` and product input
distributions.

## Main declarations

* **Repaired Lemma 1 (`\label{th:lb_exp}`)**:
  - `Papers.arxiv_2307_12162.lt_errExponent_sub_iff_expurgatedExponent_lt_add`
  - `Papers.arxiv_2307_12162.repaired_lemma1`
  - `Papers.arxiv_2307_12162.repaired_lemma1_of_optimalOrder`
  - `Papers.arxiv_2307_12162.repaired_lemma1_motherCode`
* **Theorem 1 — Expurgation refinement (`\label{theo:1}`)**:
  - `Papers.arxiv_2307_12162.expurgationRefinement_tendsto_one`
  - `Papers.arxiv_2307_12162.expurgationRefinement_tendsto_one_optimalOrder`
  - `Papers.arxiv_2307_12162.expurgationRefinement_decoder_tendsto_one`
  - `Papers.arxiv_2307_12162.expurgationRefinement_with_vanishing_slack`
* **DMC product-channel invariance**:
  - `Papers.arxiv_2307_12162.bhattacharyyaMoment_dmcBlockChannel_pi`,
    `Papers.arxiv_2307_12162.bhattacharyyaPosMass_dmcBlockChannel_pi`,
    `Papers.arxiv_2307_12162.expurgationAuxExponent_dmcBlockChannel_pi`,
    `Papers.arxiv_2307_12162.expurgationObj_dmcBlockChannel_pi`,
    `Papers.arxiv_2307_12162.isOptimalExpurgationOrder_dmcBlockChannel_pi`,
    `Papers.arxiv_2307_12162.expurgatedExponent_dmcBlockChannel_pi`

## Source correspondence

From `TIT_Expu_ArXiv.tex`:
* `\label{th:lb_exp}` (`lines 125–137`): `repaired_lemma1`, `repaired_lemma1_of_optimalOrder`,
  `repaired_lemma1_motherCode`, `lt_errExponent_sub_iff_expurgatedExponent_lt_add`.
* `\label{theo:1}` (`lines 88–106, 142–176`): `expurgationRefinement_tendsto_one`,
  `expurgationRefinement_tendsto_one_optimalOrder`, `expurgationRefinement_decoder_tendsto_one`,
  `expurgationRefinement_with_vanishing_slack`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory InformationTheory ProbabilityTheory Finset

namespace Papers.arxiv_2307_12162

/-! ### Repaired Lemma 1 -/

section RepairedLemma1

/-- At an optimal expurgation order `ρ_hat`, exceeding `expurgationObj n W Q R ρ_hat - δ` in
`errExponent n p` is equivalent to `expurgatedExponent n W Q R < errExponent n p + δ`. -/
theorem lt_errExponent_sub_iff_expurgatedExponent_lt_add {α β : Type*} [Fintype α] [Fintype β]
    {n : ℕ} {W : α → PMF β} {Q : PMF α} {R ρ_hat : ℝ}
    (hρ : IsOptimalExpurgationOrder n W Q R ρ_hat) (δ p : ℝ) :
    ((expurgationObj n W Q R ρ_hat - δ : ℝ) : WithTop ℝ) < errExponent n p ↔
      expurgatedExponent n W Q R < errExponent n p + (δ : WithTop ℝ) := by
  rw [hρ.expurgatedExponent_eq]
  cases errExponent n p with
  | top =>
      rw [WithTop.top_add]
      exact ⟨fun _ ↦ WithTop.coe_lt_top _, fun _ ↦ WithTop.coe_lt_top _⟩
  | coe r =>
      rw [← WithTop.coe_add, WithTop.coe_lt_coe, WithTop.coe_lt_coe, sub_lt_iff_lt_add]

/-- Sharp tail lower bound for the per-message ML error exponent of any pairwise-independent
random codebook ensemble of size `M'` at blocklength `0 < n`, order `1 ≤ ρ`, and parameter
`0 < γ`. -/
theorem repaired_lemma1 {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n : ℕ} (hn : 0 < n) {M' : ℕ}
    {X : Fin M' → Ω → α} {Q : PMF α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsPairwiseIndepCodebook X Q μ) (W : α → PMF β) (m : Fin M')
    {ρ γ : ℝ} (hρ : 1 ≤ ρ) (hγ : 0 < γ) (R : ℝ) :
    1 - ((M' - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ((n : ℝ) * R) * γ) ≤
      μ.real {ω | ((expurgationObj n W Q R ρ - (ρ / (n : ℝ)) * Real.logb 2 γ : ℝ) :
        WithTop ℝ) < errExponent n (mlErrProb W (fun i ↦ X i ω) m)} :=
  measureReal_lt_errExponent_ge hn hX W m hρ hγ R

/-- Optimal-order specialization of `repaired_lemma1` assuming
`IsOptimalExpurgationOrder n W Q R ρ_hat`, concluding both the real-threshold form and the
extended `expurgatedExponent` form. -/
theorem repaired_lemma1_of_optimalOrder {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α]
    [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α] {n : ℕ} (hn : 0 < n) {M' : ℕ}
    {X : Fin M' → Ω → α} {Q : PMF α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsPairwiseIndepCodebook X Q μ) (W : α → PMF β) (m : Fin M')
    {ρ_hat γ R : ℝ} (hρ : IsOptimalExpurgationOrder n W Q R ρ_hat) (hγ : 0 < γ) :
    1 - ((M' - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ((n : ℝ) * R) * γ) ≤
      μ.real {ω | ((expurgationObj n W Q R ρ_hat -
        (ρ_hat / (n : ℝ)) * Real.logb 2 γ : ℝ) : WithTop ℝ) <
        errExponent n (mlErrProb W (fun i ↦ X i ω) m)} ∧
    1 - ((M' - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ((n : ℝ) * R) * γ) ≤
      μ.real {ω | expurgatedExponent n W Q R <
        errExponent n (mlErrProb W (fun i ↦ X i ω) m) +
          (((ρ_hat / (n : ℝ)) * Real.logb 2 γ : ℝ) : WithTop ℝ)} := by
  refine ⟨repaired_lemma1 hn hX W m hρ.one_le hγ R, ?_⟩
  have hset :
      {ω | ((expurgationObj n W Q R ρ_hat -
          (ρ_hat / (n : ℝ)) * Real.logb 2 γ : ℝ) : WithTop ℝ) <
          errExponent n (mlErrProb W (fun i ↦ X i ω) m)} =
        {ω | expurgatedExponent n W Q R <
          errExponent n (mlErrProb W (fun i ↦ X i ω) m) +
            (((ρ_hat / (n : ℝ)) * Real.logb 2 γ : ℝ) : WithTop ℝ)} := by
    ext ω
    exact lt_errExponent_sub_iff_expurgatedExponent_lt_add hρ
      ((ρ_hat / (n : ℝ)) * Real.logb 2 γ) (mlErrProb W (fun i ↦ X i ω) m)
  rw [← hset]
  exact repaired_lemma1 hn hX W m hρ.one_le hγ R

/-- Mother-code specialization of `repaired_lemma1` for size `motherMsgCount R ε n` (`0 ≤ R`,
`0 < ε`), yielding the explicit uniform lower bound `1 - 2 * (1 + ε) / γ`. -/
theorem repaired_lemma1_motherCode {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α]
    [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α] {n : ℕ} (hn : 0 < n)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    {X : Fin (motherMsgCount R ε n) → Ω → α} {Q : PMF α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : IsPairwiseIndepCodebook X Q μ) (W : α → PMF β)
    (m : Fin (motherMsgCount R ε n)) {ρ γ : ℝ} (hρ : 1 ≤ ρ) (hγ : 0 < γ) :
    1 - 2 * (1 + ε) / γ ≤
      μ.real {ω | ((expurgationObj n W Q R ρ - (ρ / (n : ℝ)) * Real.logb 2 γ : ℝ) :
        WithTop ℝ) < errExponent n (mlErrProb W (fun i ↦ X i ω) m)} := by
  have h1 := repaired_lemma1 hn hX W m hρ hγ R
  have hM'_lt : ((motherMsgCount R ε n - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ((n : ℝ) * R) * γ) <
      2 * (1 + ε) / γ := by
    rw [← div_div]
    exact div_lt_div_of_pos_right (motherMsgCount_sub_one_div_rpow_lt hR hε n) hγ
  linarith

end RepairedLemma1

/-! ### Theorem 1 — Expurgation refinement -/

section ExpurgationRefinementTheorem

/-- **Expurgation refinement concentration**: for any sequence of pairwise-independent mother-code
ensembles of size `motherMsgCount R ε n` (`0 ≤ R`, `0 < ε`), any `ε₁ < ε`, any orders `1 ≤ ρ n`
(`n ≥ 1`), and any positive sequence `γ n → +∞`, the probability that at least
`msgCount R n * (1 + ε₁)` codewords achieve ML error exponent strictly above
`expurgationObj n (W n) (Q n) R (ρ n) - (ρ n / n) * log₂(γ n)` converges to `1` as `n → ∞`. -/
theorem expurgationRefinement_tendsto_one {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (α n)] [∀ n, Fintype (β n)]
    [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSingletonClass (α n)]
    {R ε ε₁ : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hε₁ : ε₁ < ε)
    {X : ∀ n, Fin (motherMsgCount R ε n) → Ω n → α n}
    {Q : ∀ n, PMF (α n)} {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    (hX : ∀ n, IsPairwiseIndepCodebook (X n) (Q n) (μ n))
    (W : ∀ n, α n → PMF (β n))
    {ρ γ : ℕ → ℝ} (hρ : ∀ n ≥ 1, 1 ≤ ρ n) (hγ_pos : ∀ n, 0 < γ n)
    (hγ_tendsto : Tendsto γ atTop atTop) :
    Tendsto (fun n ↦ (μ n).real {ω | (msgCount R n : ℝ) * (1 + ε₁) ≤
      (goodCodewordCount (W n) n
        (expurgationObj n (W n) (Q n) R (ρ n) - (ρ n / (n : ℝ)) * Real.logb 2 (γ n))
        (fun m ↦ X n m ω) : ℝ)}) atTop (𝓝 1) := by
  let C : ℝ := (2 + ε) * (2 * (1 + ε)) / (ε - ε₁)
  have hlower : ∀ n ≥ 1, 1 - C / γ n ≤
      (μ n).real {ω | (msgCount R n : ℝ) * (1 + ε₁) ≤
        (goodCodewordCount (W n) n
          (expurgationObj n (W n) (Q n) R (ρ n) - (ρ n / (n : ℝ)) * Real.logb 2 (γ n))
          (fun m ↦ X n m ω) : ℝ)} := by
    intro n hn
    let thresh : ℝ :=
      expurgationObj n (W n) (Q n) R (ρ n) - (ρ n / (n : ℝ)) * Real.logb 2 (γ n)
    let M : ℕ := msgCount R n
    let M' : ℕ := motherMsgCount R ε n
    let c : Ω n → Fin M' → α n := fun ω m ↦ X n m ω
    have hgood_meas : ∀ m : Fin M',
        MeasurableSet {ω | (thresh : WithTop ℝ) < errExponent n (mlErrProb (W n) (c ω) m)} :=
      fun m ↦ by
        let S₀ : Set (Fin M' → α n) :=
          {d : Fin M' → α n | (thresh : WithTop ℝ) < errExponent n (mlErrProb (W n) d m)}
        exact (Set.to_countable S₀).measurableSet.preimage (Measurable.of_eval (hX n).measurable)
    have h_ind_eq : ∀ (m : Fin M') (ω : Ω n),
        goodCodewordIndicator (W n) n thresh (c ω) m =
          {ω' | (thresh : WithTop ℝ) < errExponent n (mlErrProb (W n) (c ω') m)}.indicator
            (fun _ ↦ (1 : ℝ)) ω := fun m ω ↦ by
      classical
      by_cases hω : (thresh : WithTop ℝ) < errExponent n (mlErrProb (W n) (c ω) m)
      · rw [Set.indicator_of_mem hω, goodCodewordIndicator_eq_one_iff]; exact hω
      · rw [Set.indicator_of_notMem hω, goodCodewordIndicator_eq_zero_iff]; exact not_lt.mp hω
    have hint_ind : ∀ m : Fin M',
        Integrable (fun ω ↦ goodCodewordIndicator (W n) n thresh (c ω) m) (μ n) := fun m ↦ by
      simp_rw [h_ind_eq m]
      exact (integrable_const (1 : ℝ)).indicator (hgood_meas m)
    have hexp_good :
        (M' : ℝ) * (1 - 2 * (1 + ε) / γ n) ≤
          ∫ ω, (goodCodewordCount (W n) n thresh (c ω) : ℝ) ∂(μ n) := by
      calc
        (M' : ℝ) * (1 - 2 * (1 + ε) / γ n)
          = ∑ _m : Fin M', (1 - 2 * (1 + ε) / γ n) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ m : Fin M',
              (μ n).real {ω | (thresh : WithTop ℝ) < errExponent n (mlErrProb (W n) (c ω) m)} :=
              Finset.sum_le_sum fun m _ ↦
                repaired_lemma1_motherCode hn hR hε (hX n) (W n) m (hρ n hn) (hγ_pos n)
        _ = ∑ m : Fin M', ∫ ω, goodCodewordIndicator (W n) n thresh (c ω) m ∂(μ n) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              simp_rw [h_ind_eq m]
              rw [integral_indicator_const _ (hgood_meas m), smul_eq_mul, mul_one]
        _ = ∫ ω, ∑ m : Fin M', goodCodewordIndicator (W n) n thresh (c ω) m ∂(μ n) :=
              (integral_finsetSum _ fun m _ ↦ hint_ind m).symm
        _ = ∫ ω, (goodCodewordCount (W n) n thresh (c ω) : ℝ) ∂(μ n) :=
              integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
                (cast_goodCodewordCount_eq_sum (W n) n thresh (c ω)).symm)
    have hgood_fn_meas : Measurable fun ω ↦ (goodCodewordCount (W n) n thresh (c ω) : ℝ) :=
      (measurable_of_countable (fun d : Fin M' → α n ↦
        (goodCodewordCount (W n) n thresh d : ℝ))).comp (Measurable.of_eval (hX n).measurable)
    have hbad_fn_meas : Measurable fun ω ↦ (badCodewordCount (W n) n thresh (c ω) : ℝ) :=
      (measurable_of_countable (fun d : Fin M' → α n ↦
        (badCodewordCount (W n) n thresh d : ℝ))).comp (Measurable.of_eval (hX n).measurable)
    have hint_good : Integrable (fun ω ↦ (goodCodewordCount (W n) n thresh (c ω) : ℝ)) (μ n) :=
      Integrable.of_mem_Icc 0 (M' : ℝ) hgood_fn_meas.aemeasurable
        (Filter.Eventually.of_forall fun ω ↦ ⟨Nat.cast_nonneg _,
          by exact_mod_cast goodCodewordCount_le (W n) n thresh (c ω)⟩)
    have hint_bad : Integrable (fun ω ↦ (badCodewordCount (W n) n thresh (c ω) : ℝ)) (μ n) :=
      Integrable.of_mem_Icc 0 (M' : ℝ) hbad_fn_meas.aemeasurable
        (Filter.Eventually.of_forall fun ω ↦ ⟨Nat.cast_nonneg _,
          by exact_mod_cast badCodewordCount_le (W n) n thresh (c ω)⟩)
    have hsum_gb : ∀ ω, (goodCodewordCount (W n) n thresh (c ω) : ℝ) +
        (badCodewordCount (W n) n thresh (c ω) : ℝ) = (M' : ℝ) := fun ω ↦ by
      exact_mod_cast goodCodewordCount_add_badCodewordCount (W n) n thresh (c ω)
    have hexp_bad_le :
        ∫ ω, (badCodewordCount (W n) n thresh (c ω) : ℝ) ∂(μ n) ≤
          (M' : ℝ) * (2 * (1 + ε) / γ n) := by
      have hsum_int :
          (∫ ω, (goodCodewordCount (W n) n thresh (c ω) : ℝ) ∂(μ n)) +
            (∫ ω, (badCodewordCount (W n) n thresh (c ω) : ℝ) ∂(μ n)) = (M' : ℝ) := by
        rw [← integral_add hint_good hint_bad]; simp_rw [hsum_gb]; simp
      linarith
    have hM'_le : (M' : ℝ) ≤ (M : ℝ) * (2 + ε) := by
      have hlt : ((M' - 1 : ℕ) : ℝ) < (M : ℝ) * (1 + ε) :=
        @motherMsgCount_sub_one_lt R ε (by linarith) n
      rw [Nat.cast_sub (motherMsgCount_pos R (by linarith) n), Nat.cast_one] at hlt
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast msgCount_pos R n
      linarith
    have hbad_upper :
        ∫ ω, (badCodewordCount (W n) n thresh (c ω) : ℝ) ∂(μ n) ≤
          (M : ℝ) * (2 + ε) * (2 * (1 + ε) / γ n) :=
      hexp_bad_le.trans (mul_le_mul_of_nonneg_right hM'_le
        (div_nonneg (by positivity) (hγ_pos n).le))
    let E : Set (Ω n) := {ω | (M : ℝ) * (1 + ε₁) ≤ (goodCodewordCount (W n) n thresh (c ω) : ℝ)}
    have hE_meas : MeasurableSet E := hgood_fn_meas measurableSet_Ici
    let t : ℝ := (M : ℝ) * (ε - ε₁)
    have ht_pos : 0 < t := mul_pos (Nat.cast_pos.mpr (msgCount_pos R n)) (sub_pos.mpr hε₁)
    have hEc_sub : Eᶜ ⊆ {ω | t ≤ (badCodewordCount (W n) n thresh (c ω) : ℝ)} := by
      intro ω hω
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      have hM'_ge : (M : ℝ) * (1 + ε) ≤ (M' : ℝ) := mul_one_add_le_motherMsgCount R ε n
      have hgb := hsum_gb ω
      change t ≤ (badCodewordCount (W n) n thresh (c ω) : ℝ)
      dsimp [t]; linarith
    have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ n)
      (Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg _) hint_bad t
    have hEc_le_C : (μ n).real Eᶜ ≤ C / γ n := by
      have h1 : t * (μ n).real {ω | t ≤ (badCodewordCount (W n) n thresh (c ω) : ℝ)} ≤
          (M : ℝ) * (2 + ε) * (2 * (1 + ε) / γ n) := hmarkov.trans hbad_upper
      have h2 : (μ n).real {ω | t ≤ (badCodewordCount (W n) n thresh (c ω) : ℝ)} ≤
          ((M : ℝ) * (2 + ε) * (2 * (1 + ε) / γ n)) / t := (le_div_iff₀' ht_pos).mpr h1
      have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr (msgCount_pos R n)).ne'
      have hdiv_eq : ((M : ℝ) * (2 + ε) * (2 * (1 + ε) / γ n)) / t = C / γ n := by
        dsimp [C, t]; field_simp [hM_ne]
      exact (measureReal_mono hEc_sub).trans (h2.trans_eq hdiv_eq)
    have hcompl : (μ n).real Eᶜ = 1 - (μ n).real E := by
      rw [measureReal_compl hE_meas, probReal_univ]
    linarith
  have hlim_low : Tendsto (fun n ↦ 1 - C / γ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hγ_tendsto)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds
    ((eventually_ge_atTop 1).mono fun n hn ↦ hlower n hn)
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- Optimal-order specialization of `expurgationRefinement_tendsto_one` assuming
`IsOptimalExpurgationOrder n (W n) (Q n) R (ρ_hat n)` for `n ≥ 1`, recording both the
attainment identity `(expurgationObj n (W n) (Q n) R (ρ_hat n) : WithTop ℝ) =
expurgatedExponent n (W n) (Q n) R` and the asymptotic good-codeword concentration limit `1`. -/
theorem expurgationRefinement_tendsto_one_optimalOrder {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (α n)] [∀ n, Fintype (β n)]
    [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSingletonClass (α n)]
    {R ε ε₁ : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hε₁ : ε₁ < ε)
    {X : ∀ n, Fin (motherMsgCount R ε n) → Ω n → α n}
    {Q : ∀ n, PMF (α n)} {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    (hX : ∀ n, IsPairwiseIndepCodebook (X n) (Q n) (μ n))
    (W : ∀ n, α n → PMF (β n))
    {ρ_hat γ : ℕ → ℝ} (hρ : ∀ n ≥ 1, IsOptimalExpurgationOrder n (W n) (Q n) R (ρ_hat n))
    (hγ_pos : ∀ n, 0 < γ n) (hγ_tendsto : Tendsto γ atTop atTop) :
    (∀ n ≥ 1, (expurgationObj n (W n) (Q n) R (ρ_hat n) : WithTop ℝ) =
      expurgatedExponent n (W n) (Q n) R) ∧
    Tendsto (fun n ↦ (μ n).real {ω | (msgCount R n : ℝ) * (1 + ε₁) ≤
      (goodCodewordCount (W n) n
        (expurgationObj n (W n) (Q n) R (ρ_hat n) -
          (ρ_hat n / (n : ℝ)) * Real.logb 2 (γ n))
        (fun m ↦ X n m ω) : ℝ)}) atTop (𝓝 1) :=
  ⟨fun n hn ↦ (hρ n hn).expurgatedExponent_eq.symm,
    expurgationRefinement_tendsto_one hR hε hε₁ hX W (fun n hn ↦ (hρ n hn).one_le)
      hγ_pos hγ_tendsto⟩

/-- Maximum-likelihood decoder version of `expurgationRefinement_tendsto_one`: for any family of
decoders `g n ω` satisfying `IsMLDecoder (W n) (fun m ↦ X n m ω) (g n ω)`, the probability that
at least `msgCount R n * (1 + ε₁)` codewords achieve `decoderGoodCodewordCount` error exponent
exceeding `expurgationObj n (W n) (Q n) R (ρ n) - (ρ n / n) * log₂(γ n)` tends to `1`. -/
theorem expurgationRefinement_decoder_tendsto_one {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (α n)] [∀ n, Fintype (β n)]
    [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSingletonClass (α n)]
    {R ε ε₁ : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hε₁ : ε₁ < ε)
    {X : ∀ n, Fin (motherMsgCount R ε n) → Ω n → α n}
    {Q : ∀ n, PMF (α n)} {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    (hX : ∀ n, IsPairwiseIndepCodebook (X n) (Q n) (μ n))
    (W : ∀ n, α n → PMF (β n))
    (g : ∀ n, Ω n → β n → Fin (motherMsgCount R ε n))
    (hg : ∀ n ω, IsMLDecoder (W n) (fun m ↦ X n m ω) (g n ω))
    {ρ γ : ℕ → ℝ} (hρ : ∀ n ≥ 1, 1 ≤ ρ n) (hγ_pos : ∀ n, 0 < γ n)
    (hγ_tendsto : Tendsto γ atTop atTop) :
    Tendsto (fun n ↦ (μ n).real {ω | (msgCount R n : ℝ) * (1 + ε₁) ≤
      (decoderGoodCodewordCount (W n) n
        (expurgationObj n (W n) (Q n) R (ρ n) - (ρ n / (n : ℝ)) * Real.logb 2 (γ n))
        (fun m ↦ X n m ω) (g n ω) : ℝ)}) atTop (𝓝 1) := by
  have hml := expurgationRefinement_tendsto_one hR hε hε₁ hX W hρ hγ_pos hγ_tendsto
  have hle : ∀ n : ℕ,
      (μ n).real {ω | (msgCount R n : ℝ) * (1 + ε₁) ≤
        (goodCodewordCount (W n) n
          (expurgationObj n (W n) (Q n) R (ρ n) - (ρ n / (n : ℝ)) * Real.logb 2 (γ n))
          (fun m ↦ X n m ω) : ℝ)} ≤
      (μ n).real {ω | (msgCount R n : ℝ) * (1 + ε₁) ≤
        (decoderGoodCodewordCount (W n) n
          (expurgationObj n (W n) (Q n) R (ρ n) - (ρ n / (n : ℝ)) * Real.logb 2 (γ n))
          (fun m ↦ X n m ω) (g n ω) : ℝ)} := fun n ↦ by
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.trans (by exact_mod_cast goodCodewordCount_le_decoderGoodCodewordCount (hg n ω) n _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hml tendsto_const_nhds hle
    fun _ ↦ measureReal_le_one

private lemma tendsto_sqrt_atTop_local : Tendsto Real.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max b 0 ^ 2, fun x hx ↦ ?_⟩
  exact (Real.sqrt_sq (le_max_right b 0) ▸ Real.sqrt_le_sqrt hx).trans' (le_max_left b 0)

private lemma tendsto_two_rpow_atTop_local : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ x) atTop atTop := by
  have heq : (fun x : ℝ ↦ (2 : ℝ) ^ x) = fun x ↦ Real.exp (Real.log 2 * x) := by
    ext x; rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
  rw [heq]
  exact Real.tendsto_exp_atTop.comp
    (Tendsto.const_mul_atTop (Real.log_pos one_lt_two) tendsto_id)

/-- Constructive vanishing-slack version of expurgation refinement: whenever `ρ_hat n / n → 0`
for optimal expurgation orders `ρ_hat n` (`n ≥ 1`), setting `γ n := 2 ^ √(n / ρ_hat n)` and
`δ n := (ρ_hat n / n) * log₂(γ n)` satisfies `0 < γ n`, `γ n → ∞`, `log₂(γ n) / n → 0`,
`0 < δ n` for `n ≥ 1`, `δ n → 0`, and the asymptotic good-codeword concentration limit `1`. -/
theorem expurgationRefinement_with_vanishing_slack {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (α n)] [∀ n, Fintype (β n)]
    [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSingletonClass (α n)]
    {R ε ε₁ : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hε₁ : ε₁ < ε)
    {X : ∀ n, Fin (motherMsgCount R ε n) → Ω n → α n}
    {Q : ∀ n, PMF (α n)} {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    (hX : ∀ n, IsPairwiseIndepCodebook (X n) (Q n) (μ n))
    (W : ∀ n, α n → PMF (β n))
    {ρ_hat : ℕ → ℝ} (hρ : ∀ n ≥ 1, IsOptimalExpurgationOrder n (W n) (Q n) R (ρ_hat n))
    (hρ_tendsto : Tendsto (fun n ↦ ρ_hat n / (n : ℝ)) atTop (𝓝 0)) :
    let γ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ Real.sqrt ((n : ℝ) / ρ_hat n)
    let δ : ℕ → ℝ := fun n ↦ (ρ_hat n / (n : ℝ)) * Real.logb 2 (γ n)
    (∀ n, 0 < γ n) ∧
    Tendsto γ atTop atTop ∧
    Tendsto (fun n ↦ Real.logb 2 (γ n) / (n : ℝ)) atTop (𝓝 0) ∧
    (∀ n ≥ 1, 0 < δ n) ∧
    Tendsto δ atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (μ n).real {ω | (msgCount R n : ℝ) * (1 + ε₁) ≤
      (goodCodewordCount (W n) n
        (expurgationObj n (W n) (Q n) R (ρ_hat n) - δ n)
        (fun m ↦ X n m ω) : ℝ)}) atTop (𝓝 1) := by
  intro γ δ
  have hγ_pos : ∀ n, 0 < γ n := fun n ↦ Real.rpow_pos_of_pos zero_lt_two _
  have hu_pos : ∀ n ≥ 1, 0 < ρ_hat n / (n : ℝ) := fun n hn ↦
    div_pos (zero_lt_one.trans_le (hρ n hn).one_le) (Nat.cast_pos.mpr hn)
  have hu_gt : Tendsto (fun n ↦ ρ_hat n / (n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hρ_tendsto
      ((eventually_ge_atTop 1).mono fun n hn ↦ hu_pos n hn)
  have hinv_top : Tendsto (fun n : ℕ ↦ (n : ℝ) / ρ_hat n) atTop atTop :=
    ((tendsto_inv_nhdsGT_zero).comp hu_gt).congr fun n ↦ by simp [inv_div]
  have hγ_tendsto : Tendsto γ atTop atTop :=
    tendsto_two_rpow_atTop_local.comp (tendsto_sqrt_atTop_local.comp hinv_top)
  have hlog_eq : ∀ n, Real.logb 2 (γ n) = Real.sqrt ((n : ℝ) / ρ_hat n) := fun n ↦ by
    dsimp [γ]; exact Real.logb_rpow zero_lt_two one_lt_two.ne'
  have hlog_div_tendsto : Tendsto (fun n ↦ Real.logb 2 (γ n) / (n : ℝ)) atTop (𝓝 0) := by
    have hinv_sqrt : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop_local.comp tendsto_natCast_atTop_atTop)
    have hbound : ∀ n ≥ 1, 0 ≤ Real.logb 2 (γ n) / (n : ℝ) ∧
        Real.logb 2 (γ n) / (n : ℝ) ≤ (Real.sqrt (n : ℝ))⁻¹ := fun n hn ↦ by
      rw [hlog_eq n]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsqrt_le : Real.sqrt ((n : ℝ) / ρ_hat n) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt (div_le_self hn_pos.le (hρ n hn).one_le)
      refine ⟨div_nonneg (Real.sqrt_nonneg _) hn_pos.le, ?_⟩
      calc
        Real.sqrt ((n : ℝ) / ρ_hat n) / (n : ℝ)
          ≤ Real.sqrt (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hsqrt_le hn_pos.le
        _ = (Real.sqrt (n : ℝ))⁻¹ := by
            nth_rw 2 [← Real.mul_self_sqrt hn_pos.le]
            exact div_mul_cancel_left₀ (Real.sqrt_pos.mpr hn_pos).ne' _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_sqrt
      ((eventually_ge_atTop 1).mono fun n hn ↦ (hbound n hn).1)
      ((eventually_ge_atTop 1).mono fun n hn ↦ (hbound n hn).2)
  have hδ_eq : ∀ n ≥ 1, δ n = Real.sqrt (ρ_hat n / (n : ℝ)) := fun n hn ↦ by
    dsimp [δ]
    rw [hlog_eq n]
    have hu := hu_pos n hn
    have h1 : Real.sqrt ((n : ℝ) / ρ_hat n) = (Real.sqrt (ρ_hat n / (n : ℝ)))⁻¹ := by
      rw [← Real.sqrt_inv, inv_div]
    rw [h1]
    nth_rw 1 [← Real.mul_self_sqrt hu.le]
    rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hu).ne', mul_one]
  have hδ_pos : ∀ n ≥ 1, 0 < δ n := fun n hn ↦ by
    rw [hδ_eq n hn]; exact Real.sqrt_pos.mpr (hu_pos n hn)
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    have hsqrt_lim : Tendsto (fun n ↦ Real.sqrt (ρ_hat n / (n : ℝ))) atTop (𝓝 0) := by
      rw [← Real.sqrt_zero]; exact (Real.continuous_sqrt.tendsto 0).comp hρ_tendsto
    exact hsqrt_lim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ (hδ_eq n hn).symm)
  exact ⟨hγ_pos, hγ_tendsto, hlog_div_tendsto, hδ_pos, hδ_tendsto,
    expurgationRefinement_tendsto_one hR hε hε₁ hX W (fun n hn ↦ (hρ n hn).one_le)
      hγ_pos hγ_tendsto⟩

end ExpurgationRefinementTheorem

/-! ### DMC product-channel invariance -/

section ProductChannelInvariance

private lemma finset_prod_rpow_local {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private def piProdEquiv {α₀ : Type*} (n : ℕ) : (Fin n → α₀ × α₀) ≃ (Fin n → α₀) × (Fin n → α₀) where
  toFun q := (fun i ↦ (q i).1, fun i ↦ (q i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sum_prod_pi_eq_pow {α₀ : Type*} [Fintype α₀] (n : ℕ) (f : α₀ × α₀ → ℝ) :
    ∑ x : Fin n → α₀, ∑ x' : Fin n → α₀, ∏ i : Fin n, f (x i, x' i) =
      (∑ x : α₀, ∑ x' : α₀, f (x, x')) ^ n := by
  let F : (Fin n → α₀) × (Fin n → α₀) → ℝ := fun p ↦ ∏ i : Fin n, f (p.1 i, p.2 i)
  calc
    ∑ x : Fin n → α₀, ∑ x' : Fin n → α₀, ∏ i : Fin n, f (x i, x' i)
      = ∑ p : (Fin n → α₀) × (Fin n → α₀), F p := (Fintype.sum_prod_type F).symm
    _ = ∑ q : Fin n → α₀ × α₀, ∏ i : Fin n, f (q i) :=
          (Fintype.sum_equiv (piProdEquiv n) (fun q ↦ ∏ i : Fin n, f (q i)) F fun _ ↦ rfl).symm
    _ = ∏ _i : Fin n, ∑ p : α₀ × α₀, f p := (Fintype.prod_sum fun _ p ↦ f p).symm
    _ = ∏ _i : Fin n, ∑ x : α₀, ∑ x' : α₀, f (x, x') := by simp_rw [Fintype.sum_prod_type]
    _ = (∑ x : α₀, ∑ x' : α₀, f (x, x')) ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Product invariance of `bhattacharyyaMoment` on the $n$-shot discrete memoryless channel
`dmcBlockChannel W₀ n` under the product input distribution `PMF.pi fun _ ↦ Q₀`. -/
theorem bhattacharyyaMoment_dmcBlockChannel_pi {α₀ β₀ : Type*} [Fintype α₀] [Fintype β₀]
    (W₀ : α₀ → PMF β₀) (Q₀ : PMF α₀) (n : ℕ) (s : ℝ) :
    bhattacharyyaMoment (dmcBlockChannel W₀ n) (PMF.pi fun _ : Fin n ↦ Q₀) s =
      bhattacharyyaMoment W₀ Q₀ s ^ n := by
  rw [bhattacharyyaMoment_def, bhattacharyyaMoment_def]
  have hterm : ∀ x x' : Fin n → α₀,
      ((PMF.pi fun _ : Fin n ↦ Q₀) x).toReal * ((PMF.pi fun _ : Fin n ↦ Q₀) x').toReal *
          bhattacharyyaCoeff (dmcBlockChannel W₀ n) x x' ^ s =
        ∏ i : Fin n,
          ((Q₀ (x i)).toReal * (Q₀ (x' i)).toReal * bhattacharyyaCoeff W₀ (x i) (x' i) ^ s) := by
    intro x x'
    rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      bhattacharyyaCoeff_dmcBlockChannel,
      finset_prod_rpow_local _ _ (fun i _ ↦ bhattacharyyaCoeff_nonneg W₀ (x i) (x' i))]
    simp only [← Finset.prod_mul_distrib]
  simp_rw [hterm]
  exact sum_prod_pi_eq_pow n
    (fun p : α₀ × α₀ ↦ (Q₀ p.1).toReal * (Q₀ p.2).toReal * bhattacharyyaCoeff W₀ p.1 p.2 ^ s)

/-- Product invariance of `bhattacharyyaPosMass` on the $n$-shot discrete memoryless channel
`dmcBlockChannel W₀ n` under `PMF.pi fun _ ↦ Q₀`. -/
theorem bhattacharyyaPosMass_dmcBlockChannel_pi {α₀ β₀ : Type*} [Fintype α₀] [Fintype β₀]
    (W₀ : α₀ → PMF β₀) (Q₀ : PMF α₀) (n : ℕ) :
    bhattacharyyaPosMass (dmcBlockChannel W₀ n) (PMF.pi fun _ : Fin n ↦ Q₀) =
      bhattacharyyaPosMass W₀ Q₀ ^ n := by
  have hlim1 := tendsto_bhattacharyyaMoment_nhdsGT_zero
    (dmcBlockChannel W₀ n) (PMF.pi fun _ : Fin n ↦ Q₀)
  have hlim2 : Tendsto
      (bhattacharyyaMoment (dmcBlockChannel W₀ n) (PMF.pi fun _ : Fin n ↦ Q₀))
      (𝓝[>] 0) (𝓝 (bhattacharyyaPosMass W₀ Q₀ ^ n)) :=
    ((tendsto_bhattacharyyaMoment_nhdsGT_zero W₀ Q₀).pow n).congr
      fun s ↦ (bhattacharyyaMoment_dmcBlockChannel_pi W₀ Q₀ n s).symm
  exact tendsto_nhds_unique hlim1 hlim2

/-- Product invariance of `expurgationAuxExponent` on `dmcBlockChannel W₀ n` under
`PMF.pi fun _ ↦ Q₀` for `1 ≤ n`. -/
theorem expurgationAuxExponent_dmcBlockChannel_pi {α₀ β₀ : Type*} [Fintype α₀] [Fintype β₀]
    {n : ℕ} (hn : 1 ≤ n) (ρ : ℝ) (Q₀ : PMF α₀) (W₀ : α₀ → PMF β₀) :
    expurgationAuxExponent n ρ (PMF.pi fun _ : Fin n ↦ Q₀) (dmcBlockChannel W₀ n) =
      expurgationAuxExponent 1 ρ Q₀ W₀ := by
  rw [expurgationAuxExponent_def, expurgationAuxExponent_def,
    bhattacharyyaMoment_dmcBlockChannel_pi, Real.logb_pow, Nat.cast_one, div_one]
  field_simp [(Nat.cast_pos.mpr hn).ne']

/-- Product invariance of `expurgationObj` on `dmcBlockChannel W₀ n` under `PMF.pi fun _ ↦ Q₀`
for `1 ≤ n`. -/
theorem expurgationObj_dmcBlockChannel_pi {α₀ β₀ : Type*} [Fintype α₀] [Fintype β₀]
    {n : ℕ} (hn : 1 ≤ n) (W₀ : α₀ → PMF β₀) (Q₀ : PMF α₀) (R ρ : ℝ) :
    expurgationObj n (dmcBlockChannel W₀ n) (PMF.pi fun _ : Fin n ↦ Q₀) R ρ =
      expurgationObj 1 W₀ Q₀ R ρ := by
  rw [expurgationObj_def, expurgationObj_def, expurgationAuxExponent_dmcBlockChannel_pi hn]

/-- Product invariance of `IsOptimalExpurgationOrder` on `dmcBlockChannel W₀ n` under
`PMF.pi fun _ ↦ Q₀` for `1 ≤ n`. -/
theorem isOptimalExpurgationOrder_dmcBlockChannel_pi {α₀ β₀ : Type*} [Fintype α₀] [Fintype β₀]
    {n : ℕ} (hn : 1 ≤ n) (W₀ : α₀ → PMF β₀) (Q₀ : PMF α₀) (R ρ : ℝ) :
    IsOptimalExpurgationOrder n (dmcBlockChannel W₀ n) (PMF.pi fun _ : Fin n ↦ Q₀) R ρ ↔
      IsOptimalExpurgationOrder 1 W₀ Q₀ R ρ := by
  simp_rw [isOptimalExpurgationOrder_iff, IsMaxOn, IsMaxFilter,
    expurgationObj_dmcBlockChannel_pi hn]

/-- Product invariance of `expurgatedExponent` on `dmcBlockChannel W₀ n` under `PMF.pi fun _ ↦ Q₀`
for `1 ≤ n`. -/
theorem expurgatedExponent_dmcBlockChannel_pi {α₀ β₀ : Type*} [Fintype α₀] [Fintype β₀]
    {n : ℕ} (hn : 1 ≤ n) (W₀ : α₀ → PMF β₀) (Q₀ : PMF α₀) (R : ℝ) :
    expurgatedExponent n (dmcBlockChannel W₀ n) (PMF.pi fun _ : Fin n ↦ Q₀) R =
      expurgatedExponent 1 W₀ Q₀ R := by
  have hobj : expurgationObj n (dmcBlockChannel W₀ n) (PMF.pi fun _ : Fin n ↦ Q₀) R =
      expurgationObj 1 W₀ Q₀ R := funext fun ρ ↦ expurgationObj_dmcBlockChannel_pi hn W₀ Q₀ R ρ
  rw [expurgatedExponent_def, expurgatedExponent_def, hobj]

end ProductChannelInvariance

end Papers.arxiv_2307_12162

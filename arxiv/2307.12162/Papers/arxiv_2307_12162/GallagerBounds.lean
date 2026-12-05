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
# Gallager Preliminaries, Eq. (3) Disproof, and Mother-Code Expurgation Bounds

Section 1 preliminaries for Giuseppe Cocco, Albert Guill\'en i F\`abregas, and Josep Font-Segura,
*A Refinement of Expurgation* (`TIT_Expu_ArXiv.tex`): Markov tail
bounds (`\label{eq:Gallag}`, `\label{eqn:lemma1}`), Gallager's good-codeword indicator $\varphi_m$
(`\label{eq:condit_Gall}`), noiseless collision error evaluation, the sharp repaired form and
compiling counterexample for Eq. (3) (`\label{eq:gall_sum}`), and specializations of Gallager's
$2M_n - 1 \to M_n$ and Scarlett–Peng–Merhav–Martinez–Guill\'en i F\`abregas's
$(1 + \epsilon)M_n \to M_n$ expurgation existence theorems to integer code sizes `msgCount` and
`motherMsgCount`.

## Main declarations

* **Markov tail bounds**:
  - `Papers.arxiv_2307_12162.markov_mlErrProb_ge_le`
  - `Papers.arxiv_2307_12162.pairwise_markov_mlErrProb_ge_le`
  - `Papers.arxiv_2307_12162.gallager_markov_half_of_pairwise`
* **Gallager indicator and noiseless collision law**:
  - `Papers.arxiv_2307_12162.gallagerIndicator`,
    `Papers.arxiv_2307_12162.gallagerIndicator_def`,
    `Papers.arxiv_2307_12162.gallagerIndicator_eq_one_iff`,
    `Papers.arxiv_2307_12162.gallagerIndicator_eq_zero_iff`
  - `Papers.arxiv_2307_12162.mlErrProb_pure_eq`
* **Eq. (3) repaired bound and disproof**:
  - `Papers.arxiv_2307_12162.repaired_gallager_sum_expectation`
  - `Papers.arxiv_2307_12162.disproof_eq_gall_sum`
* **Code-size expurgation existence**:
  - `Papers.arxiv_2307_12162.exists_gallager_expurgation_msgCount`
  - `Papers.arxiv_2307_12162.exists_refined_expurgation_motherCode`

## Source correspondence

From `TIT_Expu_ArXiv.tex`:
* `\label{eq:Gallag}` (`lines 50–53`) and `\label{eqn:lemma1}` (`lines 134–136`):
  `markov_mlErrProb_ge_le`, `pairwise_markov_mlErrProb_ge_le`, `gallager_markov_half_of_pairwise`.
* `\label{eq:condit_Gall}` (`lines 55–60`): `gallagerIndicator`, `gallagerIndicator_def`,
  `gallagerIndicator_eq_one_iff`, `gallagerIndicator_eq_zero_iff`.
* `\label{eq:gall_sum}` (`lines 62–65`): `repaired_gallager_sum_expectation`,
  `disproof_eq_gall_sum`.
* Gallager expurgation and Scarlett–Peng–Merhav–Martinez–Guill\'en i F\`abregas refinement
  (`lines 49, 66–82`): `exists_gallager_expurgation_msgCount`,
  `exists_refined_expurgation_motherCode`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory InformationTheory ProbabilityTheory Finset

namespace Papers.arxiv_2307_12162

/-! ### Markov tail bounds and Gallager's indicator -/

section GallagerPreliminaries

private lemma measurable_mlErrProb_local {Ω α β : Type*} [MeasurableSpace Ω] [Finite α]
    [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α] {M : ℕ}
    {X : Fin M → Ω → α} (hX : ∀ i, Measurable (X i)) (W : α → PMF β) (m : Fin M) :
    Measurable fun ω ↦ mlErrProb W (fun i ↦ X i ω) m :=
  (measurable_of_countable (fun c : Fin M → α ↦ mlErrProb W c m)).comp (Measurable.of_eval hX)

private lemma integrable_mlErrProb_rpow_local {Ω α β : Type*} [MeasurableSpace Ω] [Finite α]
    [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α] {M : ℕ}
    {X : Fin M → Ω → α} (hX : ∀ i, Measurable (X i)) {μ : Measure Ω} [IsFiniteMeasure μ]
    (W : α → PMF β) (m : Fin M) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ mlErrProb W (fun i ↦ X i ω) m ^ s) μ :=
  Integrable.of_mem_Icc 0 1 ((measurable_mlErrProb_local hX W m).pow_const s).aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ ⟨Real.rpow_nonneg (mlErrProb_nonneg _ _ _) s,
      Real.rpow_le_one (mlErrProb_nonneg _ _ _) (mlErrProb_le_one _ _ _) hs⟩)

/-- General Markov tail inequality for the `s`-th moment of the per-message ML error probability
under a finite-alphabet measurable random codebook ensemble, guarded by strict moment positivity. -/
theorem markov_mlErrProb_ge_le {Ω α β : Type*} [MeasurableSpace Ω] [Finite α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α] {M : ℕ}
    {X : Fin M → Ω → α} (hX : ∀ i, Measurable (X i)) {μ : Measure Ω} [IsFiniteMeasure μ]
    (W : α → PMF β) (m : Fin M) {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    (hpos : 0 < ∫ ω, mlErrProb W (fun i ↦ X i ω) m ^ s ∂μ) :
    μ.real {ω | γ ^ (1 / s) * (∫ ω', mlErrProb W (fun i ↦ X i ω') m ^ s ∂μ) ^ (1 / s) ≤
      mlErrProb W (fun i ↦ X i ω) m} ≤ 1 / γ := by
  let e : ℝ := ∫ ω', mlErrProb W (fun i ↦ X i ω') m ^ s ∂μ
  let τ : ℝ := γ ^ (1 / s) * e ^ (1 / s)
  have hτ_pos : 0 < τ := mul_pos (Real.rpow_pos_of_pos hγ _) (Real.rpow_pos_of_pos hpos _)
  have hτ_pow : τ ^ s = γ * e := by
    calc
      τ ^ s = (γ ^ (1 / s)) ^ s * (e ^ (1 / s)) ^ s :=
          Real.mul_rpow (Real.rpow_nonneg hγ.le _) (Real.rpow_nonneg hpos.le _)
      _ = γ * e := by
          rw [← Real.rpow_mul hγ.le, ← Real.rpow_mul hpos.le, one_div_mul_cancel hs.ne',
            Real.rpow_one, Real.rpow_one]
  have hset : {ω | τ ≤ mlErrProb W (fun i ↦ X i ω) m} =
      {ω | τ ^ s ≤ mlErrProb W (fun i ↦ X i ω) m ^ s} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      Real.rpow_le_rpow_iff hτ_pos.le (mlErrProb_nonneg _ _ _) hs]
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (mlErrProb_nonneg _ _ _) s)
    (integrable_mlErrProb_rpow_local hX W m hs.le) (τ ^ s)
  rw [← hset, hτ_pow] at hmarkov
  calc
    μ.real {ω | τ ≤ mlErrProb W (fun i ↦ X i ω) m} ≤ e / (γ * e) :=
      (le_div_iff₀' (mul_pos hγ hpos)).mpr hmarkov
    _ = (1 * e) / (γ * e) := by rw [one_mul]
    _ = 1 / γ := mul_div_mul_right 1 γ hpos.ne'

/-- Pairwise-independent specialization of `markov_mlErrProb_ge_le` for any `0 < γ`, `0 < s`,
and codebook size `2 ≤ M'`, where strict `s`-moment positivity holds automatically via pairwise
codeword collisions. -/
theorem pairwise_markov_mlErrProb_ge_le {Ω α β : Type*} [MeasurableSpace Ω] [Finite α]
    [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α] {M' : ℕ} (hM' : 2 ≤ M')
    {X : Fin M' → Ω → α} {Q : PMF α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsPairwiseIndepCodebook X Q μ) (W : α → PMF β) (m : Fin M')
    {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ) :
    μ.real {ω | γ ^ (1 / s) * (∫ ω', mlErrProb W (fun i ↦ X i ω') m ^ s ∂μ) ^ (1 / s) ≤
      mlErrProb W (fun i ↦ X i ω) m} ≤ 1 / γ :=
  markov_mlErrProb_ge_le hX.measurable W m hs hγ (integral_mlErrProb_rpow_pos hM' hX W m s)

/-- Specialization of `pairwise_markov_mlErrProb_ge_le` at threshold factor `γ = 2`. -/
theorem gallager_markov_half_of_pairwise {Ω α β : Type*} [MeasurableSpace Ω] [Finite α]
    [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α] {M' : ℕ} (hM' : 2 ≤ M')
    {X : Fin M' → Ω → α} {Q : PMF α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsPairwiseIndepCodebook X Q μ) (W : α → PMF β) (m : Fin M')
    {s : ℝ} (hs : 0 < s) :
    μ.real {ω | (2 : ℝ) ^ (1 / s) * (∫ ω', mlErrProb W (fun i ↦ X i ω') m ^ s ∂μ) ^ (1 / s) ≤
      mlErrProb W (fun i ↦ X i ω) m} ≤ 1 / 2 :=
  pairwise_markov_mlErrProb_ge_le hM' hX W m hs (by norm_num)

/-- Gallager's good-codeword indicator `φ_m` returning `1` when codeword `m` of codebook `c` has
ML error probability strictly below `2 ^ (1 / s) * (∫ ω', mlErrProb W (X · ω') m ^ s ∂μ) ^ (1 / s)`
and `0` otherwise. -/
noncomputable def gallagerIndicator {Ω α β : Type*} [MeasurableSpace Ω] [Fintype β] {M : ℕ}
    (X : Fin M → Ω → α) (μ : Measure Ω) (W : α → PMF β) (s : ℝ)
    (c : Fin M → α) (m : Fin M) : ℝ :=
  @ite ℝ (mlErrProb W c m <
      (2 : ℝ) ^ (1 / s) * (∫ ω', mlErrProb W (fun i ↦ X i ω') m ^ s ∂μ) ^ (1 / s))
    (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `gallagerIndicator`. -/
theorem gallagerIndicator_def {Ω α β : Type*} [MeasurableSpace Ω] [Fintype β] {M : ℕ}
    (X : Fin M → Ω → α) (μ : Measure Ω) (W : α → PMF β) (s : ℝ)
    (c : Fin M → α) (m : Fin M) :
    gallagerIndicator X μ W s c m =
      @ite ℝ (mlErrProb W c m <
          (2 : ℝ) ^ (1 / s) * (∫ ω', mlErrProb W (fun i ↦ X i ω') m ^ s ∂μ) ^ (1 / s))
        (Classical.propDecidable _) 1 0 :=
  rfl

/-- Characterization of when `gallagerIndicator` equals `1`. -/
@[simp, grind =]
theorem gallagerIndicator_eq_one_iff {Ω α β : Type*} [MeasurableSpace Ω] [Fintype β] {M : ℕ}
    (X : Fin M → Ω → α) (μ : Measure Ω) (W : α → PMF β) (s : ℝ)
    (c : Fin M → α) (m : Fin M) :
    gallagerIndicator X μ W s c m = 1 ↔
      mlErrProb W c m <
        (2 : ℝ) ^ (1 / s) * (∫ ω', mlErrProb W (fun i ↦ X i ω') m ^ s ∂μ) ^ (1 / s) := by
  classical
  rw [gallagerIndicator_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- Characterization of when `gallagerIndicator` equals `0`. -/
@[simp, grind =]
theorem gallagerIndicator_eq_zero_iff {Ω α β : Type*} [MeasurableSpace Ω] [Fintype β] {M : ℕ}
    (X : Fin M → Ω → α) (μ : Measure Ω) (W : α → PMF β) (s : ℝ)
    (c : Fin M → α) (m : Fin M) :
    gallagerIndicator X μ W s c m = 0 ↔
      (2 : ℝ) ^ (1 / s) * (∫ ω', mlErrProb W (fun i ↦ X i ω') m ^ s ∂μ) ^ (1 / s) ≤
        mlErrProb W c m := by
  classical
  rw [gallagerIndicator_def]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_le.mpr h)
  · exact iff_of_true rfl (not_lt.mp h)

/-- Closed-form evaluation of `mlErrProb` for the discrete noiseless channel
`fun x : α ↦ PMF.pure x`: `mlErrProb` is `1` if another message shares the same codeword, and `0`
otherwise. -/
theorem mlErrProb_pure_eq {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (c : Fin M → α) (m : Fin M) :
    mlErrProb (fun x : α ↦ PMF.pure x) c m = if ∃ k : Fin M, k ≠ m ∧ c k = c m then 1 else 0 := by
  classical
  rw [mlErrProb_def, Finset.sum_eq_single (c m)]
  · have hiff : (∃ k : Fin M, k ≠ m ∧ PMF.pure (c m) (c m) ≤ PMF.pure (c k) (c m)) ↔
        (∃ k : Fin M, k ≠ m ∧ c k = c m) := by
      refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
      by_cases hck : c k = c m
      · simp [PMF.pure_apply, hck]
      · simp [PMF.pure_apply, hck, Ne.symm hck]
    rw [PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one]
    by_cases hex : ∃ k : Fin M, k ≠ m ∧ c k = c m
    · have hex' : ∃ k : Fin M, k ≠ m ∧ (1 : ℝ≥0∞) ≤ PMF.pure (c k) (c m) := by
        obtain ⟨k, hk, h⟩ := hiff.mpr hex
        exact ⟨k, hk, by simpa [PMF.pure_apply] using h⟩
      rw [ite_eq_left hex', ite_eq_left hex]
    · have hex' : ¬ ∃ k : Fin M, k ≠ m ∧ (1 : ℝ≥0∞) ≤ PMF.pure (c k) (c m) := by
        intro ⟨k, hk, hle⟩
        exact hex (hiff.mp ⟨k, hk, by simpa [PMF.pure_apply] using hle⟩)
      rw [ite_eq_right hex', ite_eq_right hex]
  · intro y _ hy
    rw [PMF.pure_apply, ite_eq_right hy, ENNReal.toReal_zero, ite_self]
  · intro hy
    exact (hy (Finset.mem_univ (c m))).elim

/-- Sharp repaired form of Gallager's indicator-sum expectation bound for a pairwise-independent
codebook ensemble of size `2 * M - 1` (`2 ≤ M`) and `0 < s`: the expected number of good
codewords is at least `(M : ℝ) - 1 / 2` (which strictly exceeds `(M : ℝ) - 1`). -/
theorem repaired_gallager_sum_expectation {Ω α β : Type*} [MeasurableSpace Ω] [Finite α]
    [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α]
    {M : ℕ} (hM : 2 ≤ M) {X : Fin (2 * M - 1) → Ω → α} {Q : PMF α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : IsPairwiseIndepCodebook X Q μ) (W : α → PMF β)
    {s : ℝ} (hs : 0 < s) :
    (M : ℝ) - 1 / 2 ≤
      ∫ ω, ∑ m : Fin (2 * M - 1), gallagerIndicator X μ W s (fun i ↦ X i ω) m ∂μ := by
  have hM' : 2 ≤ 2 * M - 1 := by omega
  let τ : Fin (2 * M - 1) → ℝ := fun m ↦
    (2 : ℝ) ^ (1 / s) * (∫ ω', mlErrProb W (fun i ↦ X i ω') m ^ s ∂μ) ^ (1 / s)
  let G : Fin (2 * M - 1) → Set Ω := fun m ↦ {ω | mlErrProb W (fun i ↦ X i ω) m < τ m}
  have hG_meas : ∀ m : Fin (2 * M - 1), MeasurableSet (G m) := fun m ↦
    (measurable_mlErrProb_local hX.measurable W m) measurableSet_Iio
  have hind_eq : ∀ m ω, gallagerIndicator X μ W s (fun i ↦ X i ω) m =
      (G m).indicator (fun _ ↦ (1 : ℝ)) ω := fun m ω ↦ by
    classical
    by_cases hω : ω ∈ G m
    · rw [Set.indicator_of_mem hω, gallagerIndicator_eq_one_iff]; exact hω
    · rw [Set.indicator_of_notMem hω, gallagerIndicator_eq_zero_iff]; exact not_lt.mp hω
  have hint_ind : ∀ m : Fin (2 * M - 1),
      Integrable (fun ω ↦ gallagerIndicator X μ W s (fun i ↦ X i ω) m) μ := fun m ↦ by
    simp_rw [hind_eq m]
    exact (integrable_const (1 : ℝ) : Integrable (fun _ ↦ (1 : ℝ)) μ).indicator (hG_meas m)
  have hterm_ge : ∀ m : Fin (2 * M - 1),
      (1 / 2 : ℝ) ≤ ∫ ω, gallagerIndicator X μ W s (fun i ↦ X i ω) m ∂μ := fun m ↦ by
    have hcomp : (G m)ᶜ = {ω | τ m ≤ mlErrProb W (fun i ↦ X i ω) m} := by ext ω; simp [G, not_lt]
    have hcompl_eq : μ.real (G m)ᶜ = 1 - μ.real (G m) := by
      rw [measureReal_compl (hG_meas m), probReal_univ]
    have hbad_le : μ.real (G m)ᶜ ≤ 1 / 2 :=
      hcomp ▸ gallager_markov_half_of_pairwise hM' hX W m hs
    have hgood_ge : (1 / 2 : ℝ) ≤ μ.real (G m) := by linarith
    simp_rw [hind_eq m]
    rwa [integral_indicator_const _ (hG_meas m), smul_eq_mul, mul_one]
  calc
    (M : ℝ) - 1 / 2 = ((2 * M - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
    _ = ∑ _m : Fin (2 * M - 1), (1 / 2 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ m : Fin (2 * M - 1), ∫ ω, gallagerIndicator X μ W s (fun i ↦ X i ω) m ∂μ :=
        Finset.sum_le_sum fun m _ ↦ hterm_ge m
    _ = ∫ ω, ∑ m : Fin (2 * M - 1), gallagerIndicator X μ W s (fun i ↦ X i ω) m ∂μ :=
        (integral_finsetSum _ fun m _ ↦ hint_ind m).symm

/-! ### Disproof of Eq. (3) -/

private noncomputable def gallCounterWeight (c : Fin 3 → Fin 4) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (∀ i j : Fin 3, c i = c j) (Classical.propDecidable _) 0
    (@ite ℝ≥0∞ (∃ i j : Fin 3, i ≠ j ∧ c i = c j) (Classical.propDecidable _)
      (48 : ℝ≥0∞)⁻¹ (96 : ℝ≥0∞)⁻¹)

private lemma gallCounterWeight_perm (σ : Equiv.Perm (Fin 3)) (c : Fin 3 → Fin 4) :
    gallCounterWeight (c ∘ σ) = gallCounterWeight c := by
  have hall : (∀ i j : Fin 3, (c ∘ σ) i = (c ∘ σ) j) ↔ (∀ i j : Fin 3, c i = c j) :=
    ⟨fun h i j ↦ by simpa using h (σ.symm i) (σ.symm j), fun h i j ↦ h (σ i) (σ j)⟩
  have hex : (∃ i j : Fin 3, i ≠ j ∧ (c ∘ σ) i = (c ∘ σ) j) ↔
      (∃ i j : Fin 3, i ≠ j ∧ c i = c j) :=
    ⟨fun ⟨i, j, hij, heq⟩ ↦ ⟨σ i, σ j, σ.injective.ne hij, heq⟩,
      fun ⟨i, j, hij, heq⟩ ↦ ⟨σ.symm i, σ.symm j, σ.symm.injective.ne hij, by simpa using heq⟩⟩
  by_cases h1 : ∀ i j : Fin 3, c i = c j
  · rw [gallCounterWeight, gallCounterWeight, ite_eq_left (hall.mpr h1), ite_eq_left h1]
  · by_cases h2 : ∃ i j : Fin 3, i ≠ j ∧ c i = c j
    · rw [gallCounterWeight, gallCounterWeight, ite_eq_right (mt hall.mp h1), ite_eq_right h1,
        ite_eq_left (hex.mpr h2), ite_eq_left h2]
    · rw [gallCounterWeight, gallCounterWeight, ite_eq_right (mt hall.mp h1), ite_eq_right h1,
        ite_eq_right (mt hex.mp h2), ite_eq_right h2]

private def fin3ToTriple : (Fin 3 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 where
  toFun c := (c 0, c 1, c 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv c := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, d⟩; rfl

private lemma sum_fin3_eq {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Fin 4) → M) :
    ∑ c : Fin 3 → Fin 4, f c = ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, f ![a, b, d] := by
  calc
    ∑ c : Fin 3 → Fin 4, f c
      = ∑ p : Fin 4 × Fin 4 × Fin 4, f ![p.1, p.2.1, p.2.2] :=
          Fintype.sum_equiv fin3ToTriple _ _ fun c ↦ congrArg f (fin3ToTriple.left_inv c).symm
    _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, f ![a, b, d] := by
          simp_rw [Fintype.sum_prod_type]

private lemma gallCounterWeight_triple (a b d : Fin 4) :
    gallCounterWeight ![a, b, d] =
      if a = b ∧ b = d then 0
      else if a = b ∨ a = d ∨ b = d then (48 : ℝ≥0∞)⁻¹ else (96 : ℝ≥0∞)⁻¹ := by
  have hall : (∀ i j : Fin 3, ![a, b, d] i = ![a, b, d] j) ↔ (a = b ∧ b = d) := by
    refine ⟨fun h ↦ ⟨h 0 1, h 1 2⟩, ?_⟩
    rintro ⟨rfl, rfl⟩ i j; fin_cases i <;> fin_cases j <;> rfl
  have hex : (∃ i j : Fin 3, i ≠ j ∧ ![a, b, d] i = ![a, b, d] j) ↔
      (a = b ∨ a = d ∨ b = d) := by
    refine ⟨fun ⟨i, j, hij, heq⟩ ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hij heq ⊢ <;> tauto
    · rintro (h | h | h)
      · exact ⟨0, 1, by decide, h⟩
      · exact ⟨0, 2, by decide, h⟩
      · exact ⟨1, 2, by decide, h⟩
  by_cases h1 : a = b ∧ b = d
  · rw [gallCounterWeight, ite_eq_left (hall.mpr h1), ite_eq_left h1]
  · by_cases h2 : a = b ∨ a = d ∨ b = d
    · rw [gallCounterWeight, ite_eq_right (mt hall.mp h1), ite_eq_right h1,
        ite_eq_left (hex.mpr h2), ite_eq_left h2]
    · rw [gallCounterWeight, ite_eq_right (mt hall.mp h1), ite_eq_right h1,
        ite_eq_right (mt hex.mp h2), ite_eq_right h2]

private lemma sum_gallCounterWeight_row (a b : Fin 4) :
    ∑ d : Fin 4, gallCounterWeight ![a, b, d] = (16 : ℝ≥0∞)⁻¹ := by
  have h16 : (3 : ℝ≥0∞) * (48 : ℝ≥0∞)⁻¹ = (16 : ℝ≥0∞)⁻¹ := by
    rw [show (48 : ℝ≥0∞) = 3 * 16 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h2_96 : (2 : ℝ≥0∞) * (96 : ℝ≥0∞)⁻¹ = (48 : ℝ≥0∞)⁻¹ := by
    rw [show (96 : ℝ≥0∞) = 2 * 48 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  by_cases hab : a = b
  · subst hab
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have ha : gallCounterWeight ![a, a, a] = 0 := by simp [gallCounterWeight_triple]
    have hrest : ∑ d ∈ Finset.univ.erase a, gallCounterWeight ![a, a, d] =
        ∑ _d ∈ Finset.univ.erase a, (48 : ℝ≥0∞)⁻¹ :=
      Finset.sum_congr rfl fun d hd ↦ by
        simp [gallCounterWeight_triple, Ne.symm (Finset.ne_of_mem_erase hd)]
    rw [ha, zero_add, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show (4 - 1 : ℕ) = 3 by decide,
      Nat.cast_ofNat, h16]
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hb_mem : b ∈ Finset.univ.erase a :=
      Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase a) _ hb_mem]
    have ha : gallCounterWeight ![a, b, a] = (48 : ℝ≥0∞)⁻¹ := by
      simp [gallCounterWeight_triple, hab, Ne.symm hab]
    have hb : gallCounterWeight ![a, b, b] = (48 : ℝ≥0∞)⁻¹ := by
      simp [gallCounterWeight_triple, hab]
    have hrest : ∑ d ∈ (Finset.univ.erase a).erase b, gallCounterWeight ![a, b, d] =
        ∑ _d ∈ (Finset.univ.erase a).erase b, (96 : ℝ≥0∞)⁻¹ :=
      Finset.sum_congr rfl fun d hd ↦ by
        have hdb : d ≠ b := Finset.ne_of_mem_erase hd
        have hda : d ≠ a := Finset.ne_of_mem_erase (Finset.erase_subset b _ hd)
        simp [gallCounterWeight_triple, hab, Ne.symm hda, Ne.symm hdb]
    rw [ha, hb, hrest, Finset.sum_const, Finset.card_erase_of_mem hb_mem,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, show (4 - 1 - 1 : ℕ) = 2 by decide, Nat.cast_ofNat, h2_96, ← add_assoc, ← h16]
    ring

private lemma sum_gallCounterWeight : ∑ c : Fin 3 → Fin 4, gallCounterWeight c = 1 := by
  rw [sum_fin3_eq]
  simp_rw [sum_gallCounterWeight_row, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  calc
    (4 : ℝ≥0∞) * (4 * (16 : ℝ≥0∞)⁻¹) = (4 * 4) * (16 : ℝ≥0∞)⁻¹ := (mul_assoc _ _ _).symm
    _ = 16 * (16 : ℝ≥0∞)⁻¹ := by norm_num
    _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private lemma indepFun_of_finite_singleton {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure Ω} {f g : Ω → α}
    (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ a b : α, μ (f ⁻¹' {a} ∩ g ⁻¹' {b}) = μ (f ⁻¹' {a}) * μ (g ⁻¹' {b})) :
    IndepFun f g μ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  let S : Finset α := Finset.univ.filter (· ∈ s)
  let T : Finset α := Finset.univ.filter (· ∈ t)
  have hs_eq : f ⁻¹' s = ⋃ a ∈ S, f ⁻¹' {a} := by ext ω; simp [S]
  have ht_eq : g ⁻¹' t = ⋃ b ∈ T, g ⁻¹' {b} := by ext ω; simp [T]
  have hst_eq : f ⁻¹' s ∩ g ⁻¹' t = ⋃ p ∈ S ×ˢ T, (f ⁻¹' {p.1} ∩ g ⁻¹' {p.2}) := by
    ext ω; simp [S, T]
  have hdisj_f : Set.PairwiseDisjoint (↑S : Set α) (fun a ↦ f ⁻¹' {a}) := fun a _ a' _ haa' ↦ by
    rw [Function.onFun, Set.disjoint_left]; exact fun _ h1 h2 ↦ haa' (h1.symm.trans h2)
  have hdisj_g : Set.PairwiseDisjoint (↑T : Set α) (fun b ↦ g ⁻¹' {b}) := fun b _ b' _ hbb' ↦ by
    rw [Function.onFun, Set.disjoint_left]; exact fun _ h1 h2 ↦ hbb' (h1.symm.trans h2)
  have hdisj_fg : Set.PairwiseDisjoint (↑(S ×ˢ T) : Set (α × α))
      (fun p ↦ f ⁻¹' {p.1} ∩ g ⁻¹' {p.2}) := fun p _ q _ hpq ↦ by
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
    exact hpq (Prod.ext (hp1.symm.trans hq1) (hp2.symm.trans hq2))
  rw [hst_eq, measure_biUnion_finset hdisj_fg
    (fun p _ ↦ (hf (measurableSet_singleton p.1)).inter (hg (measurableSet_singleton p.2))),
    hs_eq, ht_eq, measure_biUnion_finset hdisj_f (fun a _ ↦ hf (measurableSet_singleton a)),
    measure_biUnion_finset hdisj_g (fun b _ ↦ hg (measurableSet_singleton b)),
    Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hfg a b

private lemma exists_perm_fin3_pair {m k : Fin 3} (hmk : m ≠ k) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = m ∧ σ 1 = k := by
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 m
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 (σ₁.symm k)
  refine ⟨σ₂.trans σ₁, ?_, ?_⟩
  · have hk0 : σ₁.symm k ≠ 0 := fun heq ↦ by
      apply hmk
      have heq' : k = σ₁ 0 := (σ₁.symm_apply_eq).mp heq
      simpa [σ₁] using heq'.symm
    simp only [Equiv.trans_apply, σ₂, Equiv.swap_apply_of_ne_of_ne
      (by decide : (0 : Fin 3) ≠ 1) (Ne.symm hk0)]
    simp [σ₁]
  · simp [σ₁, σ₂]

private noncomputable def gallCounterPMF : PMF (Fin 3 → Fin 4) :=
  PMF.ofFintype gallCounterWeight sum_gallCounterWeight

private noncomputable def gallCounterMeasure : Measure (Fin 3 → Fin 4) :=
  gallCounterPMF.toMeasure

private instance instIsProbabilityMeasureGallCounterMeasure :
    IsProbabilityMeasure gallCounterMeasure := by
  rw [gallCounterMeasure]
  infer_instance

private lemma gallCounterMeasure_perm (σ : Equiv.Perm (Fin 3)) :
    gallCounterMeasure.map (fun c : Fin 3 → Fin 4 ↦ c ∘ σ) = gallCounterMeasure := by
  rw [Measure.ext_iff_singleton]
  intro c
  have hpre : (fun f : Fin 3 → Fin 4 ↦ f ∘ σ) ⁻¹' {c} = {c ∘ σ.symm} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro rfl; funext i; exact (congrArg f (σ.apply_symm_apply i)).symm
    · rintro rfl; funext i; exact congrArg c (σ.symm_apply_apply i)
  rw [gallCounterMeasure, Measure.map_apply Measurable.of_discrete (measurableSet_singleton c),
    hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact gallCounterWeight_perm σ.symm c

private lemma gallCounterMeasure_inter_01 (a b : Fin 4) :
    gallCounterMeasure ((fun c : Fin 3 → Fin 4 ↦ c 0) ⁻¹' {a} ∩
      (fun c : Fin 3 → Fin 4 ↦ c 1) ⁻¹' {b}) = (16 : ℝ≥0∞)⁻¹ := by
  have hset_meas : MeasurableSet ((fun c : Fin 3 → Fin 4 ↦ c 0) ⁻¹' {a} ∩
      (fun c : Fin 3 → Fin 4 ↦ c 1) ⁻¹' {b}) :=
    ((measurable_pi_apply 0) (measurableSet_singleton a)).inter
      ((measurable_pi_apply 1) (measurableSet_singleton b))
  rw [gallCounterMeasure, PMF.toMeasure_apply gallCounterPMF hset_meas, tsum_fintype, sum_fin3_eq]
  have hsum_x : ∀ x : Fin 4, x ≠ a →
      (∑ y : Fin 4, ∑ d : Fin 4,
        ((fun c : Fin 3 → Fin 4 ↦ c 0) ⁻¹' {a} ∩
          (fun c : Fin 3 → Fin 4 ↦ c 1) ⁻¹' {b}).indicator gallCounterPMF ![x, y, d]) = 0 :=
    fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun d _ ↦
      Set.indicator_of_notMem (fun h ↦ hx (by simpa using h.1)) _
  have hsum_y : ∀ y : Fin 4, y ≠ b →
      (∑ d : Fin 4,
        ((fun c : Fin 3 → Fin 4 ↦ c 0) ⁻¹' {a} ∩
          (fun c : Fin 3 → Fin 4 ↦ c 1) ⁻¹' {b}).indicator gallCounterPMF ![a, y, d]) = 0 :=
    fun y hy ↦ Finset.sum_eq_zero fun d _ ↦
      Set.indicator_of_notMem (fun h ↦ hy (by simpa using h.2)) _
  rw [Finset.sum_eq_single a (fun x _ hx ↦ hsum_x x hx)
      (fun ha ↦ (ha (Finset.mem_univ a)).elim),
    Finset.sum_eq_single b (fun y _ hy ↦ hsum_y y hy)
      (fun hb ↦ (hb (Finset.mem_univ b)).elim)]
  have hsum_d : ∀ d : Fin 4,
      ((fun c : Fin 3 → Fin 4 ↦ c 0) ⁻¹' {a} ∩
        (fun c : Fin 3 → Fin 4 ↦ c 1) ⁻¹' {b}).indicator gallCounterPMF ![a, b, d] =
        gallCounterWeight ![a, b, d] :=
    fun d ↦ by rw [Set.indicator_of_mem (by simp)]; rfl
  simp_rw [hsum_d, sum_gallCounterWeight_row]

private lemma gallCounter_four_mul_inv16 : (4 : ℝ≥0∞) * (16 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
  rw [show (16 : ℝ≥0∞) = 4 * 4 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma gallCounterMeasure_inter_eq {m k : Fin 3} (hmk : m ≠ k) (a b : Fin 4) :
    gallCounterMeasure ((fun c : Fin 3 → Fin 4 ↦ c m) ⁻¹' {a} ∩
      (fun c : Fin 3 → Fin 4 ↦ c k) ⁻¹' {b}) = (16 : ℝ≥0∞)⁻¹ := by
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_fin3_pair hmk
  have hpre : (fun c : Fin 3 → Fin 4 ↦ c ∘ σ) ⁻¹'
      ((fun c : Fin 3 → Fin 4 ↦ c 0) ⁻¹' {a} ∩ (fun c : Fin 3 → Fin 4 ↦ c 1) ⁻¹' {b}) =
      (fun c : Fin 3 → Fin 4 ↦ c m) ⁻¹' {a} ∩ (fun c : Fin 3 → Fin 4 ↦ c k) ⁻¹' {b} := by
    ext c; simp [hσ0, hσ1]
  have hmeas01 : MeasurableSet ((fun c : Fin 3 → Fin 4 ↦ c 0) ⁻¹' {a} ∩
      (fun c : Fin 3 → Fin 4 ↦ c 1) ⁻¹' {b}) :=
    ((measurable_pi_apply 0) (measurableSet_singleton a)).inter
      ((measurable_pi_apply 1) (measurableSet_singleton b))
  calc
    gallCounterMeasure ((fun c : Fin 3 → Fin 4 ↦ c m) ⁻¹' {a} ∩
        (fun c : Fin 3 → Fin 4 ↦ c k) ⁻¹' {b})
      = (gallCounterMeasure.map (fun c : Fin 3 → Fin 4 ↦ c ∘ σ))
          ((fun c : Fin 3 → Fin 4 ↦ c 0) ⁻¹' {a} ∩ (fun c : Fin 3 → Fin 4 ↦ c 1) ⁻¹' {b}) := by
          rw [Measure.map_apply Measurable.of_discrete hmeas01, hpre]
    _ = gallCounterMeasure ((fun c : Fin 3 → Fin 4 ↦ c 0) ⁻¹' {a} ∩
          (fun c : Fin 3 → Fin 4 ↦ c 1) ⁻¹' {b}) := by rw [gallCounterMeasure_perm σ]
    _ = (16 : ℝ≥0∞)⁻¹ := gallCounterMeasure_inter_01 a b

private lemma gallCounterMeasure_single_eq (m : Fin 3) (a : Fin 4) :
    gallCounterMeasure ((fun c : Fin 3 → Fin 4 ↦ c m) ⁻¹' {a}) = (4 : ℝ≥0∞)⁻¹ := by
  have h0 : ∀ x : Fin 4, gallCounterMeasure ((fun c : Fin 3 → Fin 4 ↦ c 0) ⁻¹' {x}) =
      (4 : ℝ≥0∞)⁻¹ := fun x ↦ by
    have hpart : (fun c : Fin 3 → Fin 4 ↦ c 0) ⁻¹' {x} =
        ⋃ b ∈ (Finset.univ : Finset (Fin 4)),
          ((fun c : Fin 3 → Fin 4 ↦ c 0) ⁻¹' {x} ∩
            (fun c : Fin 3 → Fin 4 ↦ c 1) ⁻¹' {b}) := by ext c; simp
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4))
        (fun b ↦ (fun c : Fin 3 → Fin 4 ↦ c 0) ⁻¹' {x} ∩
          (fun c : Fin 3 → Fin 4 ↦ c 1) ⁻¹' {b}) := fun b _ b' _ hbb' ↦ by
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨_, h1⟩ ⟨_, h2⟩
      exact hbb' (h1.symm.trans h2)
    rw [hpart, measure_biUnion_finset hdisj fun b _ ↦
      ((measurable_pi_apply 0) (measurableSet_singleton x)).inter
        ((measurable_pi_apply 1) (measurableSet_singleton b))]
    simp_rw [gallCounterMeasure_inter_01, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, gallCounter_four_mul_inv16]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 m
  have hpre : (fun c : Fin 3 → Fin 4 ↦ c ∘ σ) ⁻¹' ((fun c : Fin 3 → Fin 4 ↦ c 0) ⁻¹' {a}) =
      (fun c : Fin 3 → Fin 4 ↦ c m) ⁻¹' {a} := by ext c; simp [σ]
  calc
    gallCounterMeasure ((fun c : Fin 3 → Fin 4 ↦ c m) ⁻¹' {a})
      = (gallCounterMeasure.map (fun c : Fin 3 → Fin 4 ↦ c ∘ σ))
          ((fun c : Fin 3 → Fin 4 ↦ c 0) ⁻¹' {a}) := by
          rw [Measure.map_apply Measurable.of_discrete
            ((measurable_pi_apply 0) (measurableSet_singleton a)), hpre]
    _ = gallCounterMeasure ((fun c : Fin 3 → Fin 4 ↦ c 0) ⁻¹' {a}) := by
          rw [gallCounterMeasure_perm σ]
    _ = (4 : ℝ≥0∞)⁻¹ := h0 a

private lemma isPairwiseIndepCodebook_gallCounterMeasure :
    IsPairwiseIndepCodebook (fun (m : Fin 3) (c : Fin 3 → Fin 4) ↦ c m)
      (PMF.uniformFintype (Fin 4)) gallCounterMeasure := by
  have hmeas : ∀ m : Fin 3, Measurable (fun c : Fin 3 → Fin 4 ↦ c m) :=
    fun m ↦ measurable_pi_apply m
  refine ⟨hmeas, fun m ↦ ?_, fun m k hmk ↦ ?_⟩
  · rw [Measure.ext_iff_singleton]
    intro a
    rw [Measure.map_apply (hmeas m) (measurableSet_singleton a), gallCounterMeasure_single_eq m a,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
      PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
  · refine indepFun_of_finite_singleton (hmeas m) (hmeas k) fun a b ↦ ?_
    rw [gallCounterMeasure_inter_eq hmk a b, gallCounterMeasure_single_eq m a,
      gallCounterMeasure_single_eq k b, show (16 : ℝ≥0∞) = 4 * 4 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]

private lemma integral_mlErrProb_gallCounterMeasure (m : Fin 3) :
    ∫ c, mlErrProb (fun x : Fin 4 ↦ PMF.pure x) c m ^ (1 : ℝ) ∂gallCounterMeasure = 1 / 2 := by
  let S : Set (Fin 3 → Fin 4) := {c | ∃ k : Fin 3, k ≠ m ∧ c k = c m}
  have hS_meas : MeasurableSet S := (Set.to_countable S).measurableSet
  have hind_eq : (fun c : Fin 3 → Fin 4 ↦ mlErrProb (fun x : Fin 4 ↦ PMF.pure x) c m ^ (1 : ℝ)) =
      S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext c
    rw [Real.rpow_one, mlErrProb_pure_eq]
    by_cases hc : c ∈ S
    · have hc' : ∃ k : Fin 3, k ≠ m ∧ c k = c m := hc
      rw [Set.indicator_of_mem hc, ite_eq_left hc']
    · have hc' : ¬ ∃ k : Fin 3, k ≠ m ∧ c k = c m := hc
      rw [Set.indicator_of_notMem hc, ite_eq_right hc']
  have hother : ∃ k₁ k₂ : Fin 3, k₁ ≠ k₂ ∧ k₁ ≠ m ∧ k₂ ≠ m ∧
      ∀ k : Fin 3, k ≠ m → k = k₁ ∨ k = k₂ := by
    fin_cases m
    · exact ⟨1, 2, by decide, by decide, by decide, fun k hk ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨0, 2, by decide, by decide, by decide, fun k hk ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨0, 1, by decide, by decide, by decide, fun k hk ↦ by fin_cases k <;> simp_all⟩
  rcases hother with ⟨k₁, k₂, _, hk1m, hk2m, hcov⟩
  let A₁ : Set (Fin 3 → Fin 4) := {c | c m = c k₁}
  let A₂ : Set (Fin 3 → Fin 4) := {c | c m = c k₂}
  have hS_eq : S = A₁ ∪ A₂ := by
    ext c
    simp only [S, A₁, A₂, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun ⟨k, hkm, hck⟩ ↦ ?_, ?_⟩
    · rcases hcov k hkm with rfl | rfl <;> [exact Or.inl hck.symm; exact Or.inr hck.symm]
    · rintro (h | h) <;> [exact ⟨k₁, hk1m, h.symm⟩; exact ⟨k₂, hk2m, h.symm⟩]
  have hpair_eq_meas : ∀ {j : Fin 3}, m ≠ j →
      gallCounterMeasure {c : Fin 3 → Fin 4 | c m = c j} = (4 : ℝ≥0∞)⁻¹ := by
    intro j hmj
    have hpart : {c : Fin 3 → Fin 4 | c m = c j} =
        ⋃ a ∈ (Finset.univ : Finset (Fin 4)),
          ((fun c ↦ c m) ⁻¹' {a} ∩ (fun c ↦ c j) ⁻¹' {a}) := by
      ext c
      constructor
      · intro h; exact Set.mem_iUnion₂.mpr ⟨c m, Finset.mem_univ _, rfl, h.symm⟩
      · intro h; obtain ⟨a, _, ha1, ha2⟩ := Set.mem_iUnion₂.mp h; exact ha1.trans ha2.symm
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4))
        (fun a ↦ (fun c : Fin 3 → Fin 4 ↦ c m) ⁻¹' {a} ∩
          (fun c : Fin 3 → Fin 4 ↦ c j) ⁻¹' {a}) := fun a _ a' _ haa' ↦ by
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨h1, _⟩ ⟨h2, _⟩
      exact haa' (h1.symm.trans h2)
    rw [hpart, measure_biUnion_finset hdisj fun a _ ↦
      ((measurable_pi_apply m) (measurableSet_singleton a)).inter
        ((measurable_pi_apply j) (measurableSet_singleton a))]
    simp_rw [gallCounterMeasure_inter_eq hmj, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, gallCounter_four_mul_inv16]
  have hinter_zero : gallCounterMeasure (A₁ ∩ A₂) = 0 := by
    rw [gallCounterMeasure, PMF.toMeasure_apply gallCounterPMF
      (Set.to_countable _).measurableSet, tsum_fintype]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hc : c ∈ A₁ ∩ A₂
    · rw [Set.indicator_of_mem hc]
      have hall : ∀ i j : Fin 3, c i = c j := by
        have h_eq : ∀ i : Fin 3, c i = c m := fun i ↦ by
          by_cases him : i = m
          · rw [him]
          · rcases hcov i him with rfl | rfl <;> [exact hc.1.symm; exact hc.2.symm]
        exact fun i j ↦ (h_eq i).trans (h_eq j).symm
      exact ite_eq_left hall
    · rw [Set.indicator_of_notMem hc]
  have hμS : gallCounterMeasure S = (2 : ℝ≥0∞)⁻¹ := by
    have hadd := measure_union_add_inter A₁ (Set.to_countable A₂).measurableSet
      (μ := gallCounterMeasure)
    rw [← hS_eq, hinter_zero, add_zero, hpair_eq_meas hk1m.symm, hpair_eq_meas hk2m.symm] at hadd
    rw [hadd, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [hind_eq, integral_indicator_const _ hS_meas, smul_eq_mul, mul_one, measureReal_def, hμS,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

/-- Counterexample refuting the naive `≥ M` lower bound on the expected Gallager-good codeword
count: at `M = 2`, `M' = 3`, `α = β = Fin 4`, noiseless channel `PMF.pure`, uniform marginal `Q`,
and `s = 1`, there exists a pairwise-independent ensemble `μ` on `Fin 3 → Fin 4` whose
per-message first moments equal `1 / 2 > 0` yet whose expected number of Gallager-good codewords
is `3 / 2 < 2 = M`. -/
theorem disproof_eq_gall_sum :
    ∃ μ : Measure (Fin 3 → Fin 4), IsProbabilityMeasure μ ∧
      let X : Fin 3 → (Fin 3 → Fin 4) → Fin 4 := fun m c ↦ c m
      let Q : PMF (Fin 4) := PMF.uniformFintype (Fin 4)
      let W : Fin 4 → PMF (Fin 4) := fun x ↦ PMF.pure x
      IsPairwiseIndepCodebook X Q μ ∧
        (∀ m : Fin 3, ∫ c, mlErrProb W (fun i ↦ X i c) m ^ (1 : ℝ) ∂μ = 1 / 2) ∧
        (∫ c, ∑ m : Fin 3, gallagerIndicator X μ W 1 (fun i ↦ X i c) m ∂μ = 3 / 2) ∧
        (∫ c, ∑ m : Fin 3, gallagerIndicator X μ W 1 (fun i ↦ X i c) m ∂μ < (2 : ℝ)) := by
  let μ : Measure (Fin 3 → Fin 4) := gallCounterMeasure
  let X : Fin 3 → (Fin 3 → Fin 4) → Fin 4 := fun m c ↦ c m
  let Q : PMF (Fin 4) := PMF.uniformFintype (Fin 4)
  let W : Fin 4 → PMF (Fin 4) := fun x ↦ PMF.pure x
  have hmom : ∀ m : Fin 3, ∫ c, mlErrProb W (fun i ↦ X i c) m ^ (1 : ℝ) ∂μ = 1 / 2 :=
    integral_mlErrProb_gallCounterMeasure
  have hind_eq : ∀ (m : Fin 3) (c : Fin 3 → Fin 4),
      gallagerIndicator X μ W 1 (fun i ↦ X i c) m = 1 - mlErrProb W (fun i ↦ X i c) m := by
    intro m c
    have hthresh : (2 : ℝ) ^ (1 / (1 : ℝ)) *
        (∫ c', mlErrProb W (fun i ↦ X i c') m ^ (1 : ℝ) ∂μ) ^ (1 / (1 : ℝ)) = 1 := by
      rw [hmom m]; norm_num
    rw [gallagerIndicator_def, hthresh, show (fun i ↦ X i c) = c from rfl, mlErrProb_pure_eq]
    by_cases h : ∃ k : Fin 3, k ≠ m ∧ c k = c m
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr le_rfl)]; norm_num
    · rw [ite_eq_right h, ite_eq_left zero_lt_one]; norm_num
  have hind_int : ∀ m : Fin 3, ∫ c, gallagerIndicator X μ W 1 (fun i ↦ X i c) m ∂μ = 1 / 2 := by
    intro m
    simp_rw [hind_eq m]
    have hint2 : Integrable (fun c : Fin 3 → Fin 4 ↦ mlErrProb W (fun i ↦ X i c) m) μ :=
      Integrable.of_mem_Icc 0 1 (measurable_of_countable _).aemeasurable
        (Filter.Eventually.of_forall fun c ↦ ⟨mlErrProb_nonneg _ _ _, mlErrProb_le_one _ _ _⟩)
    rw [integral_sub (integrable_const 1) hint2, integral_const, smul_eq_mul, probReal_univ,
      one_mul]
    have hm1 := hmom m
    simp_rw [Real.rpow_one] at hm1
    rw [hm1]; norm_num
  have hsum_int : ∫ c, ∑ m : Fin 3, gallagerIndicator X μ W 1 (fun i ↦ X i c) m ∂μ = 3 / 2 := by
    have hint_m : ∀ m : Fin 3,
        Integrable (fun c : Fin 3 → Fin 4 ↦ gallagerIndicator X μ W 1 (fun i ↦ X i c) m) μ :=
      fun m ↦ Integrable.of_mem_Icc 0 1 (measurable_of_countable _).aemeasurable
        (Filter.Eventually.of_forall fun c ↦ by
          rw [hind_eq m]
          exact ⟨by linarith [mlErrProb_le_one W (fun i ↦ X i c) m],
            by linarith [mlErrProb_nonneg W (fun i ↦ X i c) m]⟩)
    rw [integral_finsetSum _ fun m _ ↦ hint_m m]
    simp_rw [hind_int]; norm_num
  exact ⟨μ, instIsProbabilityMeasureGallCounterMeasure,
    isPairwiseIndepCodebook_gallCounterMeasure, hmom, hsum_int, by linarith⟩

/-! ### Code-size specializations of Gallager and refined expurgation -/

/-- Gallager's `2M - 1 → M` expurgation existence theorem specialized to message count
`msgCount R n` (`0 < R`, `0 < n`), yielding an `msgCount R n`-codeword subcode whose every
codeword satisfies both the deterministic error probability bound and error-exponent lower bound
`expurgationObj n W Q R ρ - 2 * ρ / n`. -/
theorem exists_gallager_expurgation_msgCount {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α]
    [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α]
    {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n)
    {X : Fin (2 * msgCount R n - 1) → Ω → α} {Q : PMF α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : IsPairwiseIndepCodebook X Q μ) (W : α → PMF β)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ (ω : Ω) (I : Finset (Fin (2 * msgCount R n - 1))), I.card = msgCount R n ∧
      ∀ (σ : Fin (msgCount R n) ↪ Fin (2 * msgCount R n - 1)), (∀ m', σ m' ∈ I) →
        ∀ m' : Fin (msgCount R n),
          mlErrProb W ((fun i ↦ X i ω) ∘ σ) m' <
            (2 : ℝ) ^ ρ *
              ((2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * R) * bhattacharyyaMoment W Q (1 / ρ)) ^ ρ ∧
          ((expurgationObj n W Q R ρ - 2 * ρ / (n : ℝ) : ℝ) : WithTop ℝ) <
            errExponent n (mlErrProb W ((fun i ↦ X i ω) ∘ σ) m') := by
  have hs₀ : 0 < 1 / ρ := one_div_pos.mpr (zero_lt_one.trans_le hρ)
  have hs₁ : 1 / ρ ≤ 1 := div_le_one_of_le₀ hρ (zero_le_one.trans hρ)
  obtain ⟨ω, I, hI, hsub⟩ :=
    exists_gallager_expurgation_of_pairwise (two_le_msgCount hR hn) hX W hs₀ hs₁
  refine ⟨ω, I, hI, fun σ hσ m' ↦ ?_⟩
  have hlt := hsub σ hσ m'
  rw [one_div_one_div] at hlt
  have hM_sub : ((2 * msgCount R n - 2 : ℕ) : ℝ) < 2 * (2 : ℝ) ^ ((n : ℝ) * R) := by
    have h1 : 1 ≤ msgCount R n := msgCount_pos R n
    rw [show 2 * msgCount R n - 2 = 2 * (msgCount R n - 1) by omega, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_lt_mul_of_pos_left (msgCount_sub_one_lt R n) zero_lt_two
  have hμ_pos : 0 < bhattacharyyaMoment W Q (1 / ρ) := bhattacharyyaMoment_pos W Q (1 / ρ)
  have hrpow_lt :
      (((2 * msgCount R n - 2 : ℕ) : ℝ) * bhattacharyyaMoment W Q (1 / ρ)) ^ ρ <
        ((2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * R) * bhattacharyyaMoment W Q (1 / ρ)) ^ ρ :=
    Real.rpow_lt_rpow (mul_nonneg (Nat.cast_nonneg _) hμ_pos.le)
      (mul_lt_mul_of_pos_right hM_sub hμ_pos) (zero_lt_one.trans_le hρ)
  have herr_lt : mlErrProb W ((fun i ↦ X i ω) ∘ σ) m' <
      (2 : ℝ) ^ ρ *
        ((2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * R) * bhattacharyyaMoment W Q (1 / ρ)) ^ ρ :=
    hlt.trans (mul_lt_mul_of_pos_left hrpow_lt (Real.rpow_pos_of_pos zero_lt_two ρ))
  refine ⟨herr_lt, ?_⟩
  rw [lt_errExponent_iff hn (mlErrProb_nonneg _ _ _)]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hexp_eq :
      (2 : ℝ) ^ (-(n : ℝ) * (expurgationObj n W Q R ρ - 2 * ρ / (n : ℝ))) =
        (2 : ℝ) ^ ρ *
          ((2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * R) * bhattacharyyaMoment W Q (1 / ρ)) ^ ρ := by
    have hpow_arg :
        -(n : ℝ) * (expurgationObj n W Q R ρ - 2 * ρ / (n : ℝ)) =
          (Real.logb 2 (bhattacharyyaMoment W Q (1 / ρ)) + (n : ℝ) * R + 2) * ρ := by
      rw [expurgationObj_def, expurgationAuxExponent_def]
      field_simp [hn_ne]
      ring
    rw [hpow_arg, Real.rpow_mul zero_le_two, Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two,
      Real.rpow_logb zero_lt_two (by norm_num) hμ_pos,
      show (2 : ℝ) ^ (2 : ℝ) = 2 * 2 by norm_num,
      ← Real.mul_rpow zero_le_two (by positivity)]
    ring_nf
  exact hexp_eq ▸ herr_lt

/-- Refined `(1 + ε) M_n → M_n` expurgation existence theorem specialized to mother-code size
`motherMsgCount R ε n` (`0 ≤ R`, `0 < ε`, `0 < n`), yielding an `msgCount R n`-codeword subcode
with per-message error exponent exceeding
`expurgationObj n W Q R ρ - (ρ / n) * log₂(2(1 + ε)² / ε)`. -/
theorem exists_refined_expurgation_motherCode {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α]
    [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α]
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) {n : ℕ} (hn : 0 < n)
    {X : Fin (motherMsgCount R ε n) → Ω → α} {Q : PMF α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : IsPairwiseIndepCodebook X Q μ) (W : α → PMF β)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ (ω : Ω) (I : Finset (Fin (motherMsgCount R ε n))), I.card = msgCount R n ∧
      ∀ (σ : Fin (msgCount R n) ↪ Fin (motherMsgCount R ε n)), (∀ m', σ m' ∈ I) →
        ∀ m' : Fin (msgCount R n),
          mlErrProb W ((fun i ↦ X i ω) ∘ σ) m' <
            (1 + 1 / ε) ^ ρ *
              ((2 : ℝ) * (1 + ε) * (2 : ℝ) ^ ((n : ℝ) * R) *
                bhattacharyyaMoment W Q (1 / ρ)) ^ ρ ∧
          ((expurgationObj n W Q R ρ -
              (ρ / (n : ℝ)) * Real.logb 2 (2 * (1 + ε) ^ 2 / ε) : ℝ) : WithTop ℝ) <
            errExponent n (mlErrProb W ((fun i ↦ X i ω) ∘ σ) m') := by
  have hs₀ : 0 < 1 / ρ := one_div_pos.mpr (zero_lt_one.trans_le hρ)
  have hs₁ : 1 / ρ ≤ 1 := div_le_one_of_le₀ hρ (zero_le_one.trans hρ)
  obtain ⟨ω, I, hI, hsub⟩ := exists_refined_expurgation_of_pairwise
    (msgCount_pos R n) hε (mul_one_add_le_motherMsgCount R ε n) hX W hs₀ hs₁
  refine ⟨ω, I, hI, fun σ hσ m' ↦ ?_⟩
  have hlt := hsub σ hσ m'
  rw [one_div_one_div] at hlt
  have hM'_sub : ((motherMsgCount R ε n - 1 : ℕ) : ℝ) <
      2 * (1 + ε) * (2 : ℝ) ^ ((n : ℝ) * R) :=
    (div_lt_iff₀ (Real.rpow_pos_of_pos zero_lt_two _)).mp
      (motherMsgCount_sub_one_div_rpow_lt hR hε n)
  have hμ_pos : 0 < bhattacharyyaMoment W Q (1 / ρ) := bhattacharyyaMoment_pos W Q (1 / ρ)
  have hrpow_lt :
      (((motherMsgCount R ε n - 1 : ℕ) : ℝ) * bhattacharyyaMoment W Q (1 / ρ)) ^ ρ <
        (2 * (1 + ε) * (2 : ℝ) ^ ((n : ℝ) * R) * bhattacharyyaMoment W Q (1 / ρ)) ^ ρ :=
    Real.rpow_lt_rpow (mul_nonneg (Nat.cast_nonneg _) hμ_pos.le)
      (mul_lt_mul_of_pos_right hM'_sub hμ_pos) (zero_lt_one.trans_le hρ)
  have herr_lt : mlErrProb W ((fun i ↦ X i ω) ∘ σ) m' <
      (1 + 1 / ε) ^ ρ *
        (2 * (1 + ε) * (2 : ℝ) ^ ((n : ℝ) * R) * bhattacharyyaMoment W Q (1 / ρ)) ^ ρ :=
    hlt.trans (mul_lt_mul_of_pos_left hrpow_lt (Real.rpow_pos_of_pos (by positivity) ρ))
  refine ⟨herr_lt, ?_⟩
  rw [lt_errExponent_iff hn (mlErrProb_nonneg _ _ _)]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hconst_pos : 0 < 2 * (1 + ε) ^ 2 / ε := by positivity
  have hexp_eq :
      (2 : ℝ) ^ (-(n : ℝ) *
          (expurgationObj n W Q R ρ - (ρ / (n : ℝ)) * Real.logb 2 (2 * (1 + ε) ^ 2 / ε))) =
        (1 + 1 / ε) ^ ρ *
          (2 * (1 + ε) * (2 : ℝ) ^ ((n : ℝ) * R) * bhattacharyyaMoment W Q (1 / ρ)) ^ ρ := by
    have hpow_arg :
        -(n : ℝ) *
            (expurgationObj n W Q R ρ - (ρ / (n : ℝ)) * Real.logb 2 (2 * (1 + ε) ^ 2 / ε)) =
          (Real.logb 2 (bhattacharyyaMoment W Q (1 / ρ)) + (n : ℝ) * R +
            Real.logb 2 (2 * (1 + ε) ^ 2 / ε)) * ρ := by
      rw [expurgationObj_def, expurgationAuxExponent_def]
      field_simp [hn_ne]
      ring
    have hconst_eq : 2 * (1 + ε) ^ 2 / ε = (1 + 1 / ε) * (2 * (1 + ε)) := by
      field_simp [hε.ne']; ring
    rw [hpow_arg, Real.rpow_mul zero_le_two, Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two,
      Real.rpow_logb zero_lt_two (by norm_num) hμ_pos,
      Real.rpow_logb zero_lt_two (by norm_num) hconst_pos, hconst_eq,
      ← Real.mul_rpow (by positivity) (by positivity)]
    ring_nf
  exact hexp_eq ▸ herr_lt

end GallagerPreliminaries

end Papers.arxiv_2307_12162

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Salehi, "On Chaitin's Heuristic
   Principle and Halting Probability", arXiv:2310.14807, https://arxiv.org/abs/2310.14807.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14807.OmegaDefs
public import Papers.arxiv_2310_14807.OmegaMeasure
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Part II Halting Probability: Motivation, Length-Uniformity, and Integer Codes

Formalization of the halting-probability analysis in Part II of Saeed Salehi (joint work with
Manizheh Jalilvand and Behzad Nikzad), *On Chaitin's Heuristic Principle and Halting Probability*
(`arXiv:2310.14807v8`), under standard Lean axioms.

## Main declarations
- Motivation example strings and probability bounds (`str10`, `str11`,
  `omegaVal_triple_str0_str10_str11`, `mot_fin_E_eq_half`, `mot_fin_E_lt_omegaVal`,
  `mot_inf_E_le_half`, `mot_inf_E_lt_omegaVal`, `omegaVal_triple_str1_str00_str01`,
  `mot_fin_E_compl_eq_half`).
- Fixed-length uniform halting probability and `N(ℓ)` decomposition (`card_binStringOfLen`,
  `uniformOfLenMeasure`, `uniformOfLenMeasure_halting`, `omegaVal_eq_tsum_countHaltingOfLen`).
- Universal refutations, unqualified counterexamples, and sharp length-uniform inequalities on
  `Σ` and `Σ_{≤ n}` (`not_forall_*`, `exists_probMeasure*_halting_*`, `lengthUniform*_halting_*`,
  instantiated on `partrecHalting`).
- Bijective integer codes and suggested halting probability measures (`intCode_bijective`,
  `intCodeEquiv`, `intCode_str*`, `geomPosMeasure`, `tsum_two_mul_three_inv_pow`,
  `isProbabilityMeasure_threePowPosMeasure`, `tsum_three_inv_pow_le_one_of_isPrefixFree`,
  `seqPosMeasure`, `seqBinMeasure`).

## Source correspondence
- `sec:mp` (`Motivation`), `ex:omega-s`, `lem:agree`, `def:Nl`, `thm:dis`, `thm:disagree-n`,
  `def:int`, `ex:int`, and `subs:sug` of `arxiv-CHP+Omega-zml.tex`
  (`arXiv:2310.14807v8`). See `Papers/arxiv_2310_14807/README.md` (`## Formalization Notes`) for
  `thm:dis` and `thm:disagree-n`.
-/

public section

namespace Papers.arxiv_2310_14807

open MeasureTheory Set

/-! ### Arithmetic and Discrete-Measure Helpers -/

private lemma ennreal_two_pow_mul_inv_pow (ℓ : ℕ) :
    (2 : ENNReal) ^ ℓ * (2 : ENNReal)⁻¹ ^ ℓ = 1 := by
  rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_pow]

private lemma ennreal_le_half_of_two_mul_le_one {x : ENNReal} (h : 2 * x ≤ 1) : x ≤ 2⁻¹ := by
  rw [← one_mul x, ← ENNReal.inv_mul_cancel (a := (2 : ENNReal)) (by norm_num)
    ENNReal.ofNat_ne_top, mul_assoc]
  exact (mul_le_mul_right h _).trans_eq (mul_one _)

private lemma ennreal_eq_half_of_two_mul_eq_one {x : ENNReal} (h : 2 * x = 1) : x = 2⁻¹ := by
  rw [← one_mul x, ← ENNReal.inv_mul_cancel (a := (2 : ENNReal)) (by norm_num)
    ENNReal.ofNat_ne_top, mul_assoc, h, mul_one]

private lemma ennreal_half_lt_one : (2 : ENNReal)⁻¹ < 1 := by rw [ENNReal.inv_lt_one]; norm_num

private lemma ennreal_inv_two_sq : (2 : ENNReal)⁻¹ ^ 2 = (4 : ENNReal)⁻¹ := by
  rw [pow_two, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]; norm_num

private lemma ennreal_one_sub_inv_three : (1 : ENNReal) - (3 : ENNReal)⁻¹ = 2 / 3 := by
  refine ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr (by norm_num)) ?_
  rw [← one_div, ← ENNReal.add_div, show (2 : ENNReal) + 1 = 3 by norm_num,
    ENNReal.div_self (by norm_num) ENNReal.ofNat_ne_top]

private lemma sum_smul_dirac_apply {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (w : α → ENNReal) (S : Set α) :
    (Measure.sum fun a : α ↦ (w a) • Measure.dirac a) S = ∑' a : S, w a.1 := by
  rw [Measure.sum_apply _ MeasurableSet.of_discrete]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rw [tsum_subtype S w]
  congr 1 with a; by_cases h : a ∈ S <;> simp [h]

private lemma tsum_const_subtype_finite {α : Type*} (S : Set α) [Finite S] (c : ENNReal) :
    (∑' _ : S, c) = (Nat.card S : ENNReal) * c := by
  classical
  have : Fintype S := Fintype.ofFinite S
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

private lemma measure_eq_tsum_singleton {α : Type*} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) (S : Set α) : μ S = ∑' x : S, μ {x.1} := by
  conv_lhs => rw [show S = ⋃ x : S, ({x.1} : Set α) by ext a; simp]
  exact measure_iUnion (fun _ _ h ↦ Set.disjoint_singleton.mpr fun heq ↦ h (Subtype.ext heq))
    fun _ ↦ MeasurableSet.of_discrete

private lemma measure_eq_tsum_len_strata (μ : Measure BinString) (H : Set BinString) :
    μ H = ∑' ℓ : ℕ, μ {p : BinString | p ∈ H ∧ p.val.length = ℓ} := by
  conv_lhs => rw [show H = ⋃ ℓ : ℕ, {p : BinString | p ∈ H ∧ p.val.length = ℓ} by ext p; simp]
  refine measure_iUnion (fun i j hij ↦ ?_) fun _ ↦ MeasurableSet.of_discrete
  change Disjoint _ _; rw [Set.disjoint_left]
  rintro p ⟨_, hi⟩ ⟨_, hj⟩; exact hij (hi.symm.trans hj)

private lemma exists_probMeasure_eq_val {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {S : Set α} {w : ENNReal} (hw : w ≤ 1)
    (hne : w ≠ 0 → S.Nonempty) (hcompl : ∃ q : α, q ∉ S) :
    ∃ μ : Measure α, IsProbabilityMeasure μ ∧ μ S = w := by
  rcases hcompl with ⟨q, hq⟩
  by_cases h0 : w = 0
  · exact ⟨Measure.dirac q, inferInstance, by
      rw [h0, Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hq]⟩
  · rcases hne h0 with ⟨p₀, hp₀⟩
    refine ⟨w • Measure.dirac p₀ + (1 - w) • Measure.dirac q, ⟨?_⟩, ?_⟩
    · simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_univ, Pi.one_apply,
        mul_one]; exact add_tsub_cancel_of_le hw
    · simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_mem hp₀,
        Set.indicator_of_notMem hq, Pi.one_apply, mul_one, mul_zero, add_zero]

/-! ### Fixed-Length Uniform Measure and Length Decomposition -/

private def binStringOfLenEquiv (ℓ : ℕ) (hℓ : 0 < ℓ) : BinStringOfLen ℓ ≃ (Fin ℓ → Bool) where
  toFun σ i := σ.1.val[i.1]'(by omega)
  invFun f := ⟨⟨List.ofFn f, fun h ↦ by have := congrArg List.length h; simp at this; omega⟩,
    List.length_ofFn⟩
  left_inv σ := Subtype.ext <| BinString.ext <| List.ext_getElem (by simp [σ.2]) fun _ _ _ ↦ by
    simp [List.getElem_ofFn]
  right_inv f := funext fun i ↦ by simp [List.getElem_ofFn]

private lemma finite_binStringOfLen (ℓ : ℕ) : Finite (BinStringOfLen ℓ) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have : IsEmpty (BinStringOfLen 0) :=
      ⟨fun σ ↦ by have := List.length_pos_of_ne_nil σ.1.ne_nil; omega⟩; infer_instance
  · exact Finite.of_equiv (Fin ℓ → Bool) (binStringOfLenEquiv ℓ hℓ).symm

private lemma finite_len_filter (H : Set BinString) (ℓ : ℕ) :
    Finite {p : BinString | p ∈ H ∧ p.val.length = ℓ} := by
  have := finite_binStringOfLen ℓ
  exact Finite.of_injective (fun p ↦ (⟨p.1, p.2.2⟩ : BinStringOfLen ℓ))
    fun _ _ hab ↦ Subtype.ext (congrArg (fun x : BinStringOfLen ℓ ↦ x.1) hab)

private lemma countHaltingOfLen_eq_card_ofLen (H : Set BinString) (ℓ : ℕ) :
    countHaltingOfLen H ℓ =
      Nat.card ({σ : BinStringOfLen ℓ | σ.1 ∈ H} : Set (BinStringOfLen ℓ)) :=
  countHaltingOfLen_def H ℓ ▸ Nat.card_congr
    { toFun := fun p ↦ ⟨⟨p.1, p.2.2⟩, p.2.1⟩, invFun := fun σ ↦ ⟨σ.1.1, σ.2, σ.1.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- There are exactly `2 ^ ℓ` nonempty binary strings of positive length `ℓ`. -/
theorem card_binStringOfLen (ℓ : ℕ) (hℓ : 0 < ℓ) : Nat.card (BinStringOfLen ℓ) = 2 ^ ℓ := by
  rw [Nat.card_congr (binStringOfLenEquiv ℓ hℓ), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- No nonempty binary string has length `0`, so `N(0) = 0`. -/
theorem countHaltingOfLen_zero (H : Set BinString) : countHaltingOfLen H 0 = 0 := by
  rw [countHaltingOfLen_def, show ({p : BinString | p ∈ H ∧ p.val.length = 0} : Set BinString) =
    ∅ by ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
         intro _ h0; have := List.length_pos_of_ne_nil p.ne_nil; omega]; simp

/-- The uniform probability measure on binary strings of fixed length `ℓ`, assigning weight
`2⁻ˡ` to each string of length `ℓ`. -/
noncomputable def uniformOfLenMeasure (ℓ : ℕ) : Measure (BinStringOfLen ℓ) :=
  Measure.sum fun σ : BinStringOfLen ℓ ↦ ((2 : ENNReal)⁻¹ ^ ℓ) • Measure.dirac σ

lemma uniformOfLenMeasure_def (ℓ : ℕ) :
    uniformOfLenMeasure ℓ =
      Measure.sum fun σ : BinStringOfLen ℓ ↦ ((2 : ENNReal)⁻¹ ^ ℓ) • Measure.dirac σ := by rfl

/-- Evaluation formula for `uniformOfLenMeasure` on any subset of fixed-length strings. -/
@[simp]
lemma uniformOfLenMeasure_apply (ℓ : ℕ) (S : Set (BinStringOfLen ℓ)) :
    uniformOfLenMeasure ℓ S = (Nat.card S : ENNReal) * (2 : ENNReal)⁻¹ ^ ℓ := by
  have := finite_binStringOfLen ℓ
  rw [uniformOfLenMeasure_def, sum_smul_dirac_apply, tsum_const_subtype_finite]

/-- For every positive length `ℓ`, `uniformOfLenMeasure ℓ` is a probability measure. -/
theorem isProbabilityMeasure_uniformOfLenMeasure {ℓ : ℕ} (hℓ : 0 < ℓ) :
    IsProbabilityMeasure (uniformOfLenMeasure ℓ) :=
  ⟨by rw [uniformOfLenMeasure_apply, Nat.card_coe_set_eq, Set.ncard_univ,
        card_binStringOfLen ℓ hℓ, Nat.cast_pow, Nat.cast_ofNat, ennreal_two_pow_mul_inv_pow]⟩

/-- The uniform probability of halting programs of fixed length `ℓ` equals `N(ℓ) · 2⁻ˡ`. -/
theorem uniformOfLenMeasure_halting (H : Set BinString) (ℓ : ℕ) :
    uniformOfLenMeasure ℓ {σ : BinStringOfLen ℓ | σ.1 ∈ H} =
      (countHaltingOfLen H ℓ : ENNReal) * (2 : ENNReal)⁻¹ ^ ℓ := by
  rw [uniformOfLenMeasure_apply, countHaltingOfLen_eq_card_ofLen]

/-- The Omega weight restricted to strings of exact length `ℓ` equals `N(ℓ) · 2⁻ˡ`. -/
theorem omegaVal_len_eq (H : Set BinString) (ℓ : ℕ) :
    omegaVal {p : BinString | p ∈ H ∧ p.val.length = ℓ} =
      (countHaltingOfLen H ℓ : ENNReal) * (2 : ENNReal)⁻¹ ^ ℓ := by
  have := finite_len_filter H ℓ
  rw [omegaVal_def, show (∑' p : {p : BinString | p ∈ H ∧ p.val.length = ℓ},
      (2 : ENNReal)⁻¹ ^ p.1.val.length) =
      ∑' _ : {p : BinString | p ∈ H ∧ p.val.length = ℓ}, (2 : ENNReal)⁻¹ ^ ℓ by
    congr 1 with p; rw [p.2.2], tsum_const_subtype_finite, countHaltingOfLen_def]

/-- Fixed-length agreement: the uniform halting probability on strings of fixed length `ℓ` equals
the restricted Omega sum over halting programs of length `ℓ`. -/
theorem uniformOfLenMeasure_halting_eq_omegaVal (H : Set BinString) (ℓ : ℕ) :
    uniformOfLenMeasure ℓ {σ : BinStringOfLen ℓ | σ.1 ∈ H} =
      omegaVal {p : BinString | p ∈ H ∧ p.val.length = ℓ} :=
  (uniformOfLenMeasure_halting H ℓ).trans (omegaVal_len_eq H ℓ).symm

/-- Length-stratified decomposition of `Ω_H`: `Ω_H = ∑' ℓ, N(ℓ) · 2⁻ˡ`. -/
theorem omegaVal_eq_tsum_countHaltingOfLen (H : Set BinString) :
    omegaVal H = ∑' ℓ : ℕ, (countHaltingOfLen H ℓ : ENNReal) * (2 : ENNReal)⁻¹ ^ ℓ := by
  rw [← omegaMeasure_apply, measure_eq_tsum_len_strata omegaMeasure H]
  congr 1 with ℓ; rw [omegaMeasure_apply, omegaVal_len_eq]

/-! ### Length-Uniform Mass and Pushforward Helpers -/

private def repFalse (ℓ : ℕ) (hℓ : 0 < ℓ) : BinString :=
  ⟨List.replicate ℓ false, by simp [hℓ.ne']⟩

private lemma repFalse_length (ℓ : ℕ) (hℓ : 0 < ℓ) : (repFalse ℓ hℓ).val.length = ℓ := by
  simp [repFalse]

private noncomputable def lenMass (μ : Measure BinString) (ℓ : ℕ) : ENNReal :=
  if hℓ : 0 < ℓ then μ {repFalse ℓ hℓ} else 0

private lemma lenMass_zero (μ : Measure BinString) : lenMass μ 0 = 0 := by simp [lenMass]

private lemma measure_singleton_eq_lenMass {μ : Measure BinString} (hμ : IsLengthUniform μ)
    (σ : BinString) : μ {σ} = lenMass μ σ.val.length := by
  have hpos := List.length_pos_of_ne_nil σ.ne_nil
  simp only [lenMass, hpos, ↓reduceDIte]
  exact isLengthUniform_iff.mp hμ σ (repFalse σ.val.length hpos) (repFalse_length _ hpos).symm

private lemma lengthUniform_measure_eq_tsum {μ : Measure BinString} (hμ : IsLengthUniform μ)
    (H : Set BinString) : μ H = ∑' ℓ : ℕ, (countHaltingOfLen H ℓ : ENNReal) * lenMass μ ℓ := by
  rw [measure_eq_tsum_len_strata μ H]; congr 1 with ℓ
  have := finite_len_filter H ℓ
  rw [measure_eq_tsum_singleton,
    show (∑' p : {p : BinString | p ∈ H ∧ p.val.length = ℓ}, μ {p.1}) =
      ∑' _ : {p : BinString | p ∈ H ∧ p.val.length = ℓ}, lenMass μ ℓ by
      congr 1 with p; rw [measure_singleton_eq_lenMass hμ p.1, p.2.2],
    tsum_const_subtype_finite, countHaltingOfLen_def]

private lemma countHaltingOfLen_univ (ℓ : ℕ) (hℓ : 0 < ℓ) :
    countHaltingOfLen Set.univ ℓ = 2 ^ ℓ := by
  rw [countHaltingOfLen_eq_card_ofLen,
    show ({σ : BinStringOfLen ℓ | σ.1 ∈ (Set.univ : Set BinString)} : Set (BinStringOfLen ℓ)) =
      Set.univ by ext σ; simp, Nat.card_coe_set_eq, Set.ncard_univ, card_binStringOfLen ℓ hℓ]

private lemma lengthUniform_tsum_two_pow_mul_lenMass {μ : Measure BinString}
    [IsProbabilityMeasure μ] (hμ : IsLengthUniform μ) :
    (∑' ℓ : ℕ, (2 : ENNReal) ^ ℓ * lenMass μ ℓ) = 1 := by
  rw [← measure_univ (μ := μ), lengthUniform_measure_eq_tsum hμ Set.univ]
  congr 1 with ℓ
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [lenMass_zero, countHaltingOfLen_zero]
  · rw [countHaltingOfLen_univ ℓ hℓ, Nat.cast_pow, Nat.cast_ofNat]

private lemma map_subtype_val_isProbabilityMeasure {p : BinString → Prop}
    (μ : Measure {σ : BinString // p σ}) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map Subtype.val) :=
  ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
        preimage_univ, measure_univ]⟩

private lemma map_subtype_val_singleton {p : BinString → Prop} [DecidablePred p]
    (μ : Measure {σ : BinString // p σ}) (σ : BinString) :
    μ.map Subtype.val {σ} = if h : p σ then μ {⟨σ, h⟩} else 0 := by
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  split_ifs with h
  · rw [show (Subtype.val ⁻¹' ({σ} : Set BinString) : Set {τ : BinString // p τ}) =
      {⟨σ, h⟩} by ext τ; simp [Subtype.ext_iff]]
  · rw [show (Subtype.val ⁻¹' ({σ} : Set BinString) : Set {τ : BinString // p τ}) = ∅ by
      ext τ; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro rfl; exact h τ.2, measure_empty]

private lemma map_subtype_val_isLengthUniform {n : ℕ} {μ : Measure (BinStringLe n)}
    (hμ : IsLengthUniformLe n μ) : IsLengthUniform (μ.map Subtype.val) := by
  rw [isLengthUniform_iff]; intro σ σ' hlen
  rw [map_subtype_val_singleton, map_subtype_val_singleton]
  split_ifs with h₁ h₂ h₂
  · exact isLengthUniformLe_iff.mp hμ ⟨σ, h₁⟩ ⟨σ', h₂⟩ hlen
  · exact absurd (hlen ▸ h₁) h₂
  · exact absurd (hlen.symm ▸ h₂) h₁
  · rfl

private lemma map_subtype_val_apply_halting {n : ℕ} (μ : Measure (BinStringLe n))
    (H : Set BinString) :
    μ.map Subtype.val {p : BinString | p ∈ H ∧ p.val.length ≤ n} =
      μ {σ : BinStringLe n | σ.1 ∈ H} := by
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  congr 1; ext σ; simp [σ.2]

private lemma lengthUniform_two_len_le_one {μ : Measure BinString} [IsProbabilityMeasure μ]
    (hμ : IsLengthUniform μ) : 2 * lenMass μ 1 + 4 * lenMass μ 2 ≤ 1 := by
  have hfin : ∑ ℓ ∈ ({1, 2} : Finset ℕ), (2 : ENNReal) ^ ℓ * lenMass μ ℓ ≤
      ∑' ℓ : ℕ, (2 : ENNReal) ^ ℓ * lenMass μ ℓ := sum_le_tsum _
  rw [lengthUniform_tsum_two_pow_mul_lenMass hμ] at hfin
  simpa [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), pow_one,
    show (2 : ENNReal) ^ 2 = 4 by norm_num] using hfin

/-! ### Motivation: Fair Coin Tosses and Event `E` (`sec:mp`) -/

/-- The two-bit string `10`. -/
def str10 : BinString := ⟨[true, false], List.cons_ne_nil _ _⟩

lemma str10_def : str10 = ⟨[true, false], List.cons_ne_nil _ _⟩ := by rfl

@[simp]
lemma str10_val : str10.val = [true, false] := by rfl

/-- The two-bit string `11`. -/
def str11 : BinString := ⟨[true, true], List.cons_ne_nil _ _⟩

lemma str11_def : str11 = ⟨[true, true], List.cons_ne_nil _ _⟩ := by rfl

@[simp]
lemma str11_val : str11.val = [true, true] := by rfl

/-- Omega weight of the motivation event `E = {0, 10, 11}` (`{H, TH, TT}` in `sec:mp`) is
`1`. -/
theorem omegaVal_triple_str0_str10_str11 :
    omegaVal ({str0, str10, str11} : Set BinString) = 1 := by
  have hne1 : str0 ∉ ({str10, str11} : Set BinString) := by
    rintro (h | h)
    · have := congrArg BinString.val h; simp at this
    · have := congrArg BinString.val (mem_singleton_iff.mp h); simp at this
  have hne2 : str10 ∉ ({str11} : Set BinString) := fun h ↦ by
    have := congrArg BinString.val (mem_singleton_iff.mp h); simp at this
  rw [omegaVal_insert_of_notMem hne1, omegaVal_insert_of_notMem hne2, omegaVal_singleton]
  simp only [str0_val, str10_val, str11_val, List.length_cons, List.length_nil, Nat.reduceAdd,
    pow_one]
  rw [ennreal_inv_two_sq, ← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul, ← two_mul,
    ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]

private lemma lengthUniform_triple_E_mass {μ : Measure BinString} (hμ : IsLengthUniform μ) :
    μ ({str0, str10, str11} : Set BinString) = lenMass μ 1 + 2 * lenMass μ 2 := by
  have hne1 : str0 ∉ ({str10, str11} : Set BinString) := by
    rintro (h | h)
    · have := congrArg BinString.val h; simp at this
    · have := congrArg BinString.val (mem_singleton_iff.mp h); simp at this
  have hne2 : str10 ≠ str11 := fun h ↦ by have := congrArg BinString.val h; simp at this
  rw [← Set.singleton_union, measure_union (Set.disjoint_singleton_left.mpr hne1)
    MeasurableSet.of_discrete, ← Set.singleton_union,
    measure_union (Set.disjoint_singleton.mpr hne2) MeasurableSet.of_discrete,
    measure_singleton_eq_lenMass hμ str0, measure_singleton_eq_lenMass hμ str10,
    measure_singleton_eq_lenMass hμ str11]
  simp [two_mul]

/-- For any length-uniform probability measure on `Σ_{≤ 2}`, the motivation event
`E = {0, 10, 11}` (`{H, TH, TT}` in `sec:mp`) has probability `1/2`. -/
theorem mot_fin_E_eq_half {μ : Measure (BinStringLe 2)} [IsProbabilityMeasure μ]
    (hμ : IsLengthUniformLe 2 μ) :
    μ {σ : BinStringLe 2 | σ.1 ∈ ({str0, str10, str11} : Set BinString)} = 2⁻¹ := by
  have := map_subtype_val_isProbabilityMeasure μ
  have hmap := map_subtype_val_isLengthUniform hμ
  set ν := μ.map Subtype.val
  have hsum2 : 2 * lenMass ν 1 + 4 * lenMass ν 2 = 1 := by
    rw [← lengthUniform_tsum_two_pow_mul_lenMass hmap, tsum_eq_sum (s := ({1, 2} : Finset ℕ))]
    · simp [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), pow_one,
        show (2 : ENNReal) ^ 2 = 4 by norm_num]
    · intro ℓ hℓ; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hℓ
      rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
      · simp [lenMass_zero]
      · simp only [lenMass, hpos, ↓reduceDIte, ν, map_subtype_val_singleton, repFalse_length,
          show ¬ ℓ ≤ 2 by omega, mul_zero]
  rw [← map_subtype_val_apply_halting μ {str0, str10, str11},
    show {p : BinString | p ∈ ({str0, str10, str11} : Set BinString) ∧ p.val.length ≤ 2} =
      {str0, str10, str11} by
      ext p; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, and_iff_left_iff_imp]
      rintro (rfl | rfl | rfl) <;> simp]
  refine ennreal_eq_half_of_two_mul_eq_one ?_
  change 2 * ν ({str0, str10, str11} : Set BinString) = 1
  rw [lengthUniform_triple_E_mass hmap, mul_add, ← mul_assoc,
    show (2 : ENNReal) * 2 = 4 by norm_num, hsum2]

/-- For any length-uniform probability measure on `Σ_{≤ 2}`, the motivation event
`E = {0, 10, 11}` (`{H, TH, TT}` in `sec:mp`) has probability strictly less than
`Ω_E = 1`. -/
theorem mot_fin_E_lt_omegaVal {μ : Measure (BinStringLe 2)} [IsProbabilityMeasure μ]
    (hμ : IsLengthUniformLe 2 μ) :
    μ {σ : BinStringLe 2 | σ.1 ∈ ({str0, str10, str11} : Set BinString)} <
      omegaVal ({str0, str10, str11} : Set BinString) := by
  rw [mot_fin_E_eq_half hμ, omegaVal_triple_str0_str10_str11]; exact ennreal_half_lt_one

/-- For any length-uniform probability measure on `Σ`, the motivation event
`Ẽ = {0, 10, 11}` (`sec:mp`) has probability at most `1/2`. -/
theorem mot_inf_E_le_half {μ : Measure BinString} [IsProbabilityMeasure μ]
    (hμ : IsLengthUniform μ) : μ ({str0, str10, str11} : Set BinString) ≤ 2⁻¹ := by
  refine ennreal_le_half_of_two_mul_le_one ?_
  rw [lengthUniform_triple_E_mass hμ, mul_add, ← mul_assoc,
    show (2 : ENNReal) * 2 = 4 by norm_num]
  exact lengthUniform_two_len_le_one hμ

/-- For any length-uniform probability measure on `Σ`, the motivation event
`Ẽ = {0, 10, 11}` (`sec:mp`) has probability strictly less than `Ω_{Ẽ} = 1`. -/
theorem mot_inf_E_lt_omegaVal {μ : Measure BinString} [IsProbabilityMeasure μ]
    (hμ : IsLengthUniform μ) :
    μ ({str0, str10, str11} : Set BinString) <
      omegaVal ({str0, str10, str11} : Set BinString) :=
  omegaVal_triple_str0_str10_str11.symm ▸
    lt_of_le_of_lt (mot_inf_E_le_half hμ) ennreal_half_lt_one

/-- Omega weight of the complementary event `Eᶜ = {1, 00, 01}` (`{T, HT, HH}` from `sec:mp`,
`L837`) is `1`. -/
theorem omegaVal_triple_str1_str00_str01 :
    omegaVal ({str1, str00, str01} : Set BinString) = 1 := by
  have hne : str01 ∉ ({str1, str00} : Set BinString) := by
    rintro (h | h) <;> have := congrArg BinString.val (by simpa using h) <;> simp at this
  have hEq : ({str1, str00, str01} : Set BinString) = insert str01 {str1, str00} := by
    ext σ; simp [or_comm, or_left_comm]
  rw [hEq, omegaVal_insert_of_notMem hne, omegaVal_pair_str1_str00]
  simp only [str01_val, List.length_cons, List.length_nil, Nat.reduceAdd]
  rw [ennreal_inv_two_sq, ← one_div, ← ENNReal.add_div, show (1 : ENNReal) + 3 = 4 by norm_num,
    ENNReal.div_self (by norm_num) ENNReal.ofNat_ne_top]

private lemma lengthUniform_triple_mass {μ : Measure BinString} (hμ : IsLengthUniform μ) :
    μ ({str1, str00, str01} : Set BinString) = lenMass μ 1 + 2 * lenMass μ 2 := by
  have hne1 : str1 ∉ ({str00, str01} : Set BinString) := by
    rintro (h | h) <;> have := congrArg BinString.val (by simpa using h) <;> simp at this
  have hne2 : str00 ≠ str01 := fun h ↦ by have := congrArg BinString.val h; simp at this
  rw [← Set.singleton_union, measure_union (Set.disjoint_singleton_left.mpr hne1)
    MeasurableSet.of_discrete, ← Set.singleton_union,
    measure_union (Set.disjoint_singleton.mpr hne2) MeasurableSet.of_discrete,
    measure_singleton_eq_lenMass hμ str1, measure_singleton_eq_lenMass hμ str00,
    measure_singleton_eq_lenMass hμ str01]; simp [two_mul]

/-- For any length-uniform probability measure on `Σ_{≤ 2}`, the complementary event
`Eᶜ = {1, 00, 01}` (`{T, HT, HH}` from `sec:mp`, `L837`) has probability `1/2`. -/
theorem mot_fin_E_compl_eq_half {μ : Measure (BinStringLe 2)} [IsProbabilityMeasure μ]
    (hμ : IsLengthUniformLe 2 μ) :
    μ {σ : BinStringLe 2 | σ.1 ∈ ({str1, str00, str01} : Set BinString)} = 2⁻¹ := by
  have := map_subtype_val_isProbabilityMeasure μ
  have hmap := map_subtype_val_isLengthUniform hμ
  set ν := μ.map Subtype.val
  have hsum2 : 2 * lenMass ν 1 + 4 * lenMass ν 2 = 1 := by
    rw [← lengthUniform_tsum_two_pow_mul_lenMass hmap, tsum_eq_sum (s := ({1, 2} : Finset ℕ))]
    · simp [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), pow_one,
        show (2 : ENNReal) ^ 2 = 4 by norm_num]
    · intro ℓ hℓ; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hℓ
      rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
      · simp [lenMass_zero]
      · simp only [lenMass, hpos, ↓reduceDIte, ν, map_subtype_val_singleton, repFalse_length,
          show ¬ ℓ ≤ 2 by omega, mul_zero]
  rw [← map_subtype_val_apply_halting μ {str1, str00, str01},
    show {p : BinString | p ∈ ({str1, str00, str01} : Set BinString) ∧ p.val.length ≤ 2} =
      {str1, str00, str01} by
      ext p; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, and_iff_left_iff_imp]
      rintro (rfl | rfl | rfl) <;> simp]
  refine ennreal_eq_half_of_two_mul_eq_one ?_
  change 2 * ν ({str1, str00, str01} : Set BinString) = 1
  rw [lengthUniform_triple_mass hmap, mul_add, ← mul_assoc,
    show (2 : ENNReal) * 2 = 4 by norm_num, hsum2]

/-! ### Unqualified Counterexamples and Sharp Length-Uniform Inequality -/

/-- Counterexample showing that dropping length-uniformity allows a probability measure on `Σ`
assigning probability strictly greater than `Ω_H` to a nonempty set `H` with `Ω_H < 1`. -/
theorem exists_probMeasure_halting_gt_omegaVal {H : Set BinString}
    (hne : H.Nonempty) (hlt : omegaVal H < 1) :
    ∃ μ : Measure BinString, IsProbabilityMeasure μ ∧ omegaVal H < μ H := by
  rcases hne with ⟨p₀, hp₀⟩
  refine ⟨Measure.dirac p₀, inferInstance, ?_⟩
  rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_mem hp₀]; exact hlt

/-- Universal refutation of `thm:dis` without length-uniformity: it is false that every
probability measure on `Σ` assigns probability strictly less than `Ω_H` to a nonempty set `H`
with `Ω_H < 1`. -/
theorem not_forall_probMeasure_halting_lt_omegaVal {H : Set BinString}
    (hne : H.Nonempty) (hlt : omegaVal H < 1) :
    ¬ (∀ μ : Measure BinString, IsProbabilityMeasure μ → μ H < omegaVal H) := by
  intro h
  rcases exists_probMeasure_halting_gt_omegaVal hne hlt with ⟨μ, hμ, hgt⟩
  exact lt_asymm hgt (h μ hμ)

/-- Counterexample showing that dropping length-uniformity allows a probability measure on `Σ`
assigning probability exactly equal to `Ω_H` whenever `Ω_H < 1` and `H ≠ Σ`. -/
theorem exists_probMeasure_halting_eq_omegaVal {H : Set BinString}
    (hlt : omegaVal H < 1) (hcompl : ∃ q : BinString, q ∉ H) :
    ∃ μ : Measure BinString, IsProbabilityMeasure μ ∧ μ H = omegaVal H :=
  exists_probMeasure_eq_val hlt.le
    (fun h0 ↦ Set.nonempty_iff_ne_empty.mpr fun he ↦ h0 (he ▸ omegaVal_empty)) hcompl

/-- Even with length-uniformity, a single-length set such as `{1}` admits a length-uniform
probability measure attaining equality `μ({1}) = Ω_{1}`. -/
theorem exists_lengthUniform_singleLength_eq_omegaVal :
    ∃ μ : Measure BinString, IsProbabilityMeasure μ ∧ IsLengthUniform μ ∧
      μ {str1} = omegaVal {str1} := by
  have := isProbabilityMeasure_uniformOfLenMeasure (ℓ := 1) (by norm_num)
  let μ : Measure BinString := (uniformOfLenMeasure 1).map Subtype.val
  have hmass : ∀ σ : BinString,
      μ {σ} = if σ.val.length = 1 then (2 : ENNReal)⁻¹ else 0 := fun σ ↦ by
    simp only [μ, map_subtype_val_singleton]
    split_ifs <;> simp
  refine ⟨μ, map_subtype_val_isProbabilityMeasure _, ?_, ?_⟩
  · rw [isLengthUniform_iff]; intro σ σ' hlen; rw [hmass, hmass, hlen]
  · rw [hmass str1, omegaVal_singleton]; simp

/-- The concrete halting set `partrecHalting` is nonempty (contains the code for constant `0`). -/
theorem partrecHalting_nonempty : partrecHalting.Nonempty := by
  rw [partrecHalting_def]
  exact ⟨partrecProgCode Nat.Partrec.Code.zero, Nat.Partrec.Code.zero, rfl, trivial⟩

/-- There exists a binary string outside `partrecHalting` (specifically `0`). -/
theorem exists_notMem_partrecHalting : ∃ q : BinString, q ∉ partrecHalting := by
  refine ⟨str0, ?_⟩
  rw [partrecHalting_def]; rintro ⟨c, hc, _⟩
  have hval := congrArg BinString.val hc; rw [partrecProgCode_def, str0_val] at hval; cases hval

/-- Non-vacuous counterexample on `partrecHalting`: some probability measure on `Σ` gives
`Ω_H < μ(H)`. -/
theorem exists_probMeasure_partrecHalting_gt_omegaVal :
    ∃ μ : Measure BinString, IsProbabilityMeasure μ ∧
      omegaVal partrecHalting < μ partrecHalting :=
  exists_probMeasure_halting_gt_omegaVal partrecHalting_nonempty omegaVal_partrecHalting_lt_one

/-- Universal refutation of `thm:dis` on `partrecHalting`: without length-uniformity, not every
probability measure on `Σ` assigns strictly less than `Ω_H`. -/
theorem not_forall_probMeasure_partrecHalting_lt_omegaVal :
    ¬ (∀ μ : Measure BinString, IsProbabilityMeasure μ →
      μ partrecHalting < omegaVal partrecHalting) :=
  not_forall_probMeasure_halting_lt_omegaVal partrecHalting_nonempty
    omegaVal_partrecHalting_lt_one

/-- Non-vacuous counterexample on `partrecHalting`: some probability measure on `Σ` gives
`μ(H) = Ω_H`. -/
theorem exists_probMeasure_partrecHalting_eq_omegaVal :
    ∃ μ : Measure BinString, IsProbabilityMeasure μ ∧
      μ partrecHalting = omegaVal partrecHalting :=
  exists_probMeasure_halting_eq_omegaVal omegaVal_partrecHalting_lt_one
    exists_notMem_partrecHalting

/-- Under any length-uniform probability measure on `Σ`, `μ(H) ≤ Ω_H`. -/
theorem lengthUniform_halting_le_omegaVal {H : Set BinString} {μ : Measure BinString}
    [IsProbabilityMeasure μ] (hμ : IsLengthUniform μ) : μ H ≤ omegaVal H := by
  have hsum := lengthUniform_tsum_two_pow_mul_lenMass hμ
  rw [lengthUniform_measure_eq_tsum hμ H, omegaVal_eq_tsum_countHaltingOfLen H]
  refine tsum_le_tsum fun ℓ ↦ mul_le_mul_right ?_ _
  have hterm : (2 : ENNReal) ^ ℓ * lenMass μ ℓ ≤ 1 :=
    (le_tsum (f := fun k : ℕ ↦ (2 : ENNReal) ^ k * lenMass μ k) ℓ).trans_eq hsum
  rw [← one_mul (lenMass μ ℓ), ← ennreal_two_pow_mul_inv_pow ℓ,
    mul_comm ((2 : ENNReal) ^ ℓ), mul_assoc]
  exact (mul_le_mul_right hterm _).trans_eq (mul_one _)

private lemma exists_max_of_tsum_eq_one {w : ℕ → ENNReal} (hw : (∑' ℓ : ℕ, w ℓ) = 1) :
    ∃ m : ℕ, ∀ ℓ : ℕ, w ℓ ≤ w m := by
  have hpos_ex : ∃ ℓ₀ : ℕ, 0 < w ℓ₀ := by
    by_contra hall; push Not at hall
    simp [fun ℓ ↦ le_antisymm (hall ℓ) bot_le] at hw
  rcases hpos_ex with ⟨ℓ₀, hℓ₀⟩
  have hlt1 : 1 - w ℓ₀ < ⨆ s : Finset ℕ, ∑ ℓ ∈ s, w ℓ := by
    rw [← tsum_eq_iSup_sum, hw]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hℓ₀.ne'
  rcases lt_iSup_iff.mp hlt1 with ⟨s, hs⟩
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image (insert ℓ₀ s) w
    ⟨ℓ₀, Finset.mem_insert_self ℓ₀ s⟩
  refine ⟨m, fun ℓ ↦ ?_⟩
  by_cases hmem : ℓ ∈ insert ℓ₀ s
  · exact hm_max ℓ hmem
  · have hnot_s : ℓ ∉ s := fun h ↦ hmem (Finset.mem_insert_of_mem h)
    have hadd_le : (∑ k ∈ s, w k) + w ℓ ≤ 1 := by
      have h1 := sum_le_tsum (f := w) (insert ℓ s)
      rw [Finset.sum_insert hnot_s, add_comm, hw] at h1; exact h1
    have hle_ℓ₀ : w ℓ ≤ w ℓ₀ := by
      by_contra hgt; push Not at hgt
      have hs_top := ne_top_of_le_ne_top ENNReal.one_ne_top ((sum_le_tsum s).trans_eq hw)
      have hℓ₀_top := ne_top_of_le_ne_top ENNReal.one_ne_top ((le_tsum w ℓ₀).trans_eq hw)
      exact not_lt_of_ge hadd_le <| lt_of_le_of_lt le_tsub_add <|
        lt_trans (ENNReal.add_lt_add_right hℓ₀_top hs) (ENNReal.add_lt_add_left hs_top hgt)
    exact hle_ℓ₀.trans (hm_max ℓ₀ (Finset.mem_insert_self ℓ₀ s))

/-- Sharp length-uniform inequality: if `Ω_H < ∞` and `H` contains halting programs of at least
two distinct lengths, then `μ(H) < Ω_H` under every length-uniform probability measure `μ` on
`Σ`. -/
theorem lengthUniform_halting_lt_omegaVal {H : Set BinString} {μ : Measure BinString}
    [IsProbabilityMeasure μ] (hμ : IsLengthUniform μ) (hfin : omegaVal H ≠ ⊤)
    (htwo : ∃ ℓ₁ ℓ₂ : ℕ, ℓ₁ ≠ ℓ₂ ∧ 0 < countHaltingOfLen H ℓ₁ ∧ 0 < countHaltingOfLen H ℓ₂) :
    μ H < omegaVal H := by
  let w : ℕ → ENNReal := fun ℓ ↦ (2 : ENNReal) ^ ℓ * lenMass μ ℓ
  have hw_sum : (∑' ℓ : ℕ, w ℓ) = 1 := lengthUniform_tsum_two_pow_mul_lenMass hμ
  obtain ⟨m, hm⟩ := exists_max_of_tsum_eq_one hw_sum
  let term : ℕ → ENNReal := fun k ↦ (countHaltingOfLen H k : ENNReal) * (2 : ENNReal)⁻¹ ^ k
  rcases eq_or_lt_of_le ((le_tsum w m).trans_eq hw_sum) with hwm_eq | hwm_lt
  · have hzero : ∀ ℓ : ℕ, ℓ ≠ m → lenMass μ ℓ = 0 := fun ℓ hne ↦ by
      have hpair : 1 + w ℓ ≤ 1 := by
        simpa [Finset.sum_pair hne.symm, hw_sum, hwm_eq] using
          sum_le_tsum (f := w) ({m, ℓ} : Finset ℕ)
      have hwℓ : w ℓ = 0 := by
        by_contra h0; exact not_lt_of_ge hpair (ENNReal.lt_add_right ENNReal.one_ne_top h0)
      exact (mul_eq_zero.mp hwℓ).resolve_left (by positivity)
    have hμH : μ H = term m := by
      rw [lengthUniform_measure_eq_tsum hμ H, tsum_eq_single m fun ℓ hne ↦ by
        rw [hzero ℓ hne, mul_zero]]
      have hmass_m : lenMass μ m = (2 : ENNReal)⁻¹ ^ m := by
        rw [← one_mul (lenMass μ m), ← ennreal_two_pow_mul_inv_pow m,
          mul_comm ((2 : ENNReal) ^ m), mul_assoc]; simp [w, hwm_eq]
      rw [hmass_m]
    rcases htwo with ⟨ℓ₁, ℓ₂, hne12, hpos1, hpos2⟩
    obtain ⟨ℓ, hℓm, hposℓ⟩ : ∃ ℓ : ℕ, ℓ ≠ m ∧ 0 < countHaltingOfLen H ℓ :=
      if h1 : ℓ₁ = m then ⟨ℓ₂, h1 ▸ hne12.symm, hpos2⟩ else ⟨ℓ₁, h1, hpos1⟩
    have hterm_pos : (0 : ENNReal) < term ℓ :=
      ENNReal.mul_pos (Nat.cast_pos.mpr hposℓ).ne'
        (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _).ne'
    have hpair_le : term m + term ℓ ≤ omegaVal H := by
      rw [omegaVal_eq_tsum_countHaltingOfLen]
      simpa [Finset.sum_pair hℓm.symm] using sum_le_tsum (f := term) ({m, ℓ} : Finset ℕ)
    have hterm_m_top : term m ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (by rw [omegaVal_eq_tsum_countHaltingOfLen]; exact le_tsum term m)
    exact hμH.symm ▸ lt_of_lt_of_le (ENNReal.lt_add_right hterm_m_top hterm_pos.ne') hpair_le
  · have hμ_le : μ H ≤ w m * omegaVal H := by
      rw [lengthUniform_measure_eq_tsum hμ H, omegaVal_eq_tsum_countHaltingOfLen H,
        ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun ℓ ↦ ?_
      have hmass_le : lenMass μ ℓ ≤ w m * (2 : ENNReal)⁻¹ ^ ℓ := by
        rw [← mul_one (lenMass μ ℓ), ← ennreal_two_pow_mul_inv_pow ℓ, ← mul_assoc,
          mul_comm (lenMass μ ℓ)]
        exact mul_le_mul_left (hm ℓ) _
      calc
        (countHaltingOfLen H ℓ : ENNReal) * lenMass μ ℓ
            ≤ (countHaltingOfLen H ℓ : ENNReal) * (w m * (2 : ENNReal)⁻¹ ^ ℓ) := by gcongr
        _ = w m * term ℓ := by dsimp [term]; ring
    rcases htwo with ⟨ℓ₁, _, _, hpos1, _⟩
    have hpos_omega : 0 < omegaVal H := by
      rw [omegaVal_eq_tsum_countHaltingOfLen]
      exact lt_of_lt_of_le (ENNReal.mul_pos (Nat.cast_pos.mpr hpos1).ne'
        (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _).ne') (le_tsum term ℓ₁)
    calc
      μ H ≤ w m * omegaVal H := hμ_le
      _ < 1 * omegaVal H := by
          simpa [mul_comm] using ENNReal.mul_lt_mul_right hpos_omega.ne' hfin hwm_lt
      _ = omegaVal H := one_mul _

private def iterSuccCode : ℕ → Nat.Partrec.Code
  | 0 => Nat.Partrec.Code.zero
  | k + 1 => Nat.Partrec.Code.comp Nat.Partrec.Code.succ (iterSuccCode k)

private lemma iterSuccCode_eval_zero (k : ℕ) : (iterSuccCode k).eval 0 = Part.some k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((iterSuccCode k).eval 0).bind (fun n : ℕ ↦ Part.some (n + 1)) = Part.some (k + 1)
    rw [ih, Part.bind_some]

private lemma iterSuccCode_injective : Function.Injective iterSuccCode := by
  intro j k h
  have hev := congrArg (fun c : Nat.Partrec.Code ↦ c.eval 0) h
  rw [iterSuccCode_eval_zero, iterSuccCode_eval_zero] at hev
  exact Part.some_inj.mp hev

/-- The concrete halting set `partrecHalting` contains halting programs of at least two distinct
lengths. -/
theorem exists_two_lengths_partrecHalting :
    ∃ ℓ₁ ℓ₂ : ℕ, ℓ₁ ≠ ℓ₂ ∧ 0 < countHaltingOfLen partrecHalting ℓ₁ ∧
      0 < countHaltingOfLen partrecHalting ℓ₂ := by
  let f : ℕ → BinString := fun k ↦ partrecProgCode (iterSuccCode k)
  have hf_inj : Function.Injective f := partrecProgCode_injective.comp iterSuccCode_injective
  have hf_mem : ∀ k : ℕ, f k ∈ partrecHalting := fun k ↦ by
    rw [partrecHalting_def]
    exact ⟨iterSuccCode k, rfl, by rw [iterSuccCode_eval_zero]; exact Part.some_dom k⟩
  let ℓ₁ := (f 0).val.length
  have hex : ∃ k : ℕ, (f k).val.length ≠ ℓ₁ := by
    by_contra hall; push Not at hall
    have := finite_binStringOfLen ℓ₁
    have : Finite ℕ := Finite.of_injective (fun k ↦ (⟨f k, hall k⟩ : BinStringOfLen ℓ₁))
      fun _ _ h ↦ hf_inj (congrArg (fun x : BinStringOfLen ℓ₁ ↦ x.1) h)
    exact not_finite ℕ
  rcases hex with ⟨k, hk⟩
  refine ⟨ℓ₁, (f k).val.length, hk.symm, ?_, ?_⟩
  · rw [countHaltingOfLen_def]; have := finite_len_filter partrecHalting ℓ₁
    exact Nat.card_pos_iff.mpr ⟨⟨⟨f 0, hf_mem 0, rfl⟩⟩, inferInstance⟩
  · rw [countHaltingOfLen_def]; have := finite_len_filter partrecHalting (f k).val.length
    exact Nat.card_pos_iff.mpr ⟨⟨⟨f k, hf_mem k, rfl⟩⟩, inferInstance⟩

/-- Concrete instantiation of the sharp inequality: under every length-uniform probability measure
on `Σ`, the halting probability of `partrecHalting` is strictly less than `Ω_H`. -/
theorem lengthUniform_partrecHalting_lt_omegaVal {μ : Measure BinString} [IsProbabilityMeasure μ]
    (hμ : IsLengthUniform μ) : μ partrecHalting < omegaVal partrecHalting :=
  lengthUniform_halting_lt_omegaVal hμ
    (omegaVal_ne_top_of_isPrefixFree partrecHalting_isPrefixFree)
    exists_two_lengths_partrecHalting

/-! ### Bounded-Length Counterexamples and Sharp Inequality -/

/-- Counterexample on bounded-length strings `Σ_{≤ n}`: without length-uniformity, some
probability measure assigns probability strictly greater than the truncated Omega sum. -/
theorem exists_probMeasureLe_halting_gt_omegaVal {n : ℕ} {H : Set BinString}
    (hne : ∃ p ∈ H, p.val.length ≤ n)
    (hlt : omegaVal {p : BinString | p ∈ H ∧ p.val.length ≤ n} < 1) :
    ∃ μ : Measure (BinStringLe n), IsProbabilityMeasure μ ∧
      omegaVal {p : BinString | p ∈ H ∧ p.val.length ≤ n} <
        μ {σ : BinStringLe n | σ.1 ∈ H} := by
  rcases hne with ⟨p₀, hp₀, hlen⟩
  refine ⟨Measure.dirac ⟨p₀, hlen⟩, inferInstance, ?_⟩
  rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_of_mem (show (⟨p₀, hlen⟩ : BinStringLe n) ∈
      {σ : BinStringLe n | σ.1 ∈ H} from hp₀)]
  exact hlt

/-- Universal refutation of `thm:disagree-n` without length-uniformity: it is false that every
probability measure on `Σ_{≤ n}` assigns strictly less than the truncated Omega sum. -/
theorem not_forall_probMeasureLe_halting_lt_omegaVal {n : ℕ} {H : Set BinString}
    (hne : ∃ p ∈ H, p.val.length ≤ n)
    (hlt : omegaVal {p | p ∈ H ∧ p.val.length ≤ n} < 1) :
    ¬ (∀ μ : Measure (BinStringLe n), IsProbabilityMeasure μ →
      μ {σ : BinStringLe n | σ.1 ∈ H} < omegaVal {p | p ∈ H ∧ p.val.length ≤ n}) := by
  intro h
  rcases exists_probMeasureLe_halting_gt_omegaVal hne hlt with ⟨μ, hμ, hgt⟩
  exact lt_asymm hgt (h μ hμ)

/-- Counterexample on bounded-length strings `Σ_{≤ n}`: without length-uniformity, some
probability measure assigns probability exactly equal to the truncated Omega sum. -/
theorem exists_probMeasureLe_halting_eq_omegaVal {n : ℕ} {H : Set BinString}
    (hlt : omegaVal {p : BinString | p ∈ H ∧ p.val.length ≤ n} < 1)
    (hcompl : ∃ q : BinStringLe n, q.1 ∉ H) :
    ∃ μ : Measure (BinStringLe n), IsProbabilityMeasure μ ∧
      μ {σ : BinStringLe n | σ.1 ∈ H} =
        omegaVal {p : BinString | p ∈ H ∧ p.val.length ≤ n} := by
  refine exists_probMeasure_eq_val hlt.le (fun h0 ↦ ?_) hcompl
  by_contra hne
  have hempty : {p : BinString | p ∈ H ∧ p.val.length ≤ n} = ∅ := by
    ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨hp, hlen⟩; exact hne ⟨⟨p, hlen⟩, hp⟩
  exact h0 (hempty ▸ omegaVal_empty)

/-- Concrete bounded-length counterexample on `partrecHalting`: for all sufficiently large `n`,
some probability measure on `Σ_{≤ n}` exceeds the truncated Omega sum. -/
theorem exists_probMeasureLe_partrecHalting_gt_omegaVal :
    ∃ N : ℕ, ∀ n ≥ N, ∃ μ : Measure (BinStringLe n), IsProbabilityMeasure μ ∧
      omegaVal {p : BinString | p ∈ partrecHalting ∧ p.val.length ≤ n} <
        μ {σ : BinStringLe n | σ.1 ∈ partrecHalting} := by
  let p₀ := partrecProgCode Nat.Partrec.Code.zero
  refine ⟨p₀.val.length, fun n hn ↦ exists_probMeasureLe_halting_gt_omegaVal
    ⟨p₀, by rw [partrecHalting_def]; exact ⟨Nat.Partrec.Code.zero, rfl, trivial⟩, hn⟩
    (lt_of_le_of_lt (omegaVal_mono fun _ h ↦ h.1) omegaVal_partrecHalting_lt_one)⟩

/-- Universal refutation of `thm:disagree-n` on `partrecHalting`: without length-uniformity,
no threshold `N` makes every probability measure on `Σ_{≤ n}` (`n ≥ N`) assign strictly less
than the truncated Omega sum. -/
theorem not_forall_threshold_probMeasureLe_partrecHalting_lt_omegaVal :
    ¬ (∃ N : ℕ, ∀ n ≥ N, ∀ μ : Measure (BinStringLe n), IsProbabilityMeasure μ →
      μ {σ : BinStringLe n | σ.1 ∈ partrecHalting} <
        omegaVal {p | p ∈ partrecHalting ∧ p.val.length ≤ n}) := by
  rintro ⟨N, hN⟩
  rcases exists_probMeasureLe_partrecHalting_gt_omegaVal with ⟨M, hM⟩
  rcases hM (max N M) (le_max_right N M) with ⟨μ, hμ, hgt⟩
  exact lt_asymm hgt (hN (max N M) (le_max_left N M) μ hμ)

/-- Concrete bounded-length counterexample on `partrecHalting`: for all `n ≥ 1`, some probability
measure on `Σ_{≤ n}` equals the truncated Omega sum. -/
theorem exists_probMeasureLe_partrecHalting_eq_omegaVal (n : ℕ) (hn : 1 ≤ n) :
    ∃ μ : Measure (BinStringLe n), IsProbabilityMeasure μ ∧
      μ {σ : BinStringLe n | σ.1 ∈ partrecHalting} =
        omegaVal {p : BinString | p ∈ partrecHalting ∧ p.val.length ≤ n} := by
  refine exists_probMeasureLe_halting_eq_omegaVal
    (lt_of_le_of_lt (omegaVal_mono fun _ h ↦ h.1) omegaVal_partrecHalting_lt_one)
    ⟨⟨str0, by simp [hn]⟩, ?_⟩
  rw [partrecHalting_def]; rintro ⟨c, hc, _⟩
  have hval := congrArg BinString.val hc; rw [partrecProgCode_def, str0_val] at hval; cases hval

/-- Under any length-uniform probability measure on `Σ_{≤ n}`, the halting probability is at most
the truncated Omega sum. -/
theorem lengthUniformLe_halting_le_omegaVal {n : ℕ} {H : Set BinString}
    {μ : Measure (BinStringLe n)} [IsProbabilityMeasure μ] (hμ : IsLengthUniformLe n μ) :
    μ {σ : BinStringLe n | σ.1 ∈ H} ≤
      omegaVal {p : BinString | p ∈ H ∧ p.val.length ≤ n} := by
  have := map_subtype_val_isProbabilityMeasure μ
  rw [← map_subtype_val_apply_halting μ H]
  exact lengthUniform_halting_le_omegaVal (map_subtype_val_isLengthUniform hμ)

private lemma omegaVal_le_ne_top (H : Set BinString) (n : ℕ) :
    omegaVal {p : BinString | p ∈ H ∧ p.val.length ≤ n} ≠ ⊤ := by
  rw [omegaVal_eq_tsum_countHaltingOfLen, tsum_eq_sum (s := Finset.range (n + 1))]
  · exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num)))
  · intro ℓ hℓ
    have hgt : n < ℓ := by simp only [Finset.mem_range, not_lt] at hℓ; omega
    rw [countHaltingOfLen_def, show {p : BinString |
      p ∈ {p : BinString | p ∈ H ∧ p.val.length ≤ n} ∧ p.val.length = ℓ} = ∅ by
        ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; omega]; simp

/-- Sharp bounded-length inequality: if `H` has halting programs of at least two distinct lengths
at most `n`, then under any length-uniform probability measure on `Σ_{≤ n}`, the halting
probability is strictly less than the truncated Omega sum. -/
theorem lengthUniformLe_halting_lt_omegaVal {n : ℕ} {H : Set BinString}
    {μ : Measure (BinStringLe n)} [IsProbabilityMeasure μ] (hμ : IsLengthUniformLe n μ)
    (htwo : ∃ i j : ℕ, i ≠ j ∧ i ≤ n ∧ j ≤ n ∧
      0 < countHaltingOfLen H i ∧ 0 < countHaltingOfLen H j) :
    μ {σ : BinStringLe n | σ.1 ∈ H} <
      omegaVal {p : BinString | p ∈ H ∧ p.val.length ≤ n} := by
  have := map_subtype_val_isProbabilityMeasure μ
  rw [← map_subtype_val_apply_halting μ H]
  refine lengthUniform_halting_lt_omegaVal (map_subtype_val_isLengthUniform hμ)
    (omegaVal_le_ne_top H n) ?_
  rcases htwo with ⟨i, j, hij, hi, hj, hci, hcj⟩
  have hcount : ∀ k ≤ n,
      countHaltingOfLen {p : BinString | p ∈ H ∧ p.val.length ≤ n} k = countHaltingOfLen H k := by
    intro k hk; rw [countHaltingOfLen_def, countHaltingOfLen_def,
      show {p : BinString | p ∈ {p : BinString | p ∈ H ∧ p.val.length ≤ n} ∧ p.val.length = k} =
        {p : BinString | p ∈ H ∧ p.val.length = k} by
        ext p; simp only [mem_ofPred_eq]
        exact ⟨fun ⟨⟨hp, _⟩, hl⟩ ↦ ⟨hp, hl⟩, fun ⟨hp, hl⟩ ↦ ⟨⟨hp, hl ▸ hk⟩, hl⟩⟩]
  exact ⟨i, j, hij, hcount i hi ▸ hci, hcount j hj ▸ hcj⟩

/-- Concrete bounded-length instantiation on `partrecHalting`: for all sufficiently large `n`,
every length-uniform probability measure on `Σ_{≤ n}` assigns strictly less than the truncated
Omega sum. -/
theorem exists_threshold_lengthUniformLe_partrecHalting_lt_omegaVal :
    ∃ N : ℕ, ∀ n ≥ N, ∀ μ : Measure (BinStringLe n), [IsProbabilityMeasure μ] →
      IsLengthUniformLe n μ →
        μ {σ : BinStringLe n | σ.1 ∈ partrecHalting} <
          omegaVal {p : BinString | p ∈ partrecHalting ∧ p.val.length ≤ n} := by
  rcases exists_two_lengths_partrecHalting with ⟨ℓ₁, ℓ₂, hne, h1, h2⟩
  refine ⟨max ℓ₁ ℓ₂, fun n hn μ _ hμ ↦ lengthUniformLe_halting_lt_omegaVal hμ
    ⟨ℓ₁, ℓ₂, hne, le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hn, h1, h2⟩⟩

/-- Canonical non-degenerate length-uniform measure on `Σ_{≤ n}` assigning mass `n⁻¹ · 2^{-|σ|}`
to every binary string `σ` of length `≤ n` (`n ≥ 1`). -/
noncomputable def uniformLeMeasure (n : ℕ) : Measure (BinStringLe n) :=
  Measure.sum fun σ : BinStringLe n ↦
    ((n : ENNReal)⁻¹ * (2 : ENNReal)⁻¹ ^ σ.1.val.length) • Measure.dirac σ

lemma uniformLeMeasure_def (n : ℕ) :
    uniformLeMeasure n =
      Measure.sum fun σ : BinStringLe n ↦
        ((n : ENNReal)⁻¹ * (2 : ENNReal)⁻¹ ^ σ.1.val.length) • Measure.dirac σ := by rfl

private lemma uniformLeMeasure_singleton (n : ℕ) (σ : BinStringLe n) :
    uniformLeMeasure n {σ} = (n : ENNReal)⁻¹ * (2 : ENNReal)⁻¹ ^ σ.1.val.length := by
  rw [uniformLeMeasure_def, sum_smul_dirac_apply, tsum_singleton (f := fun τ : BinStringLe n ↦
    (n : ENNReal)⁻¹ * (2 : ENNReal)⁻¹ ^ τ.1.val.length)]

/-- `uniformLeMeasure n` is length-uniform on `Σ_{≤ n}`. -/
theorem isLengthUniformLe_uniformLeMeasure (n : ℕ) :
    IsLengthUniformLe n (uniformLeMeasure n) := by
  rw [isLengthUniformLe_iff]
  intro σ σ' hlen
  rw [uniformLeMeasure_singleton, uniformLeMeasure_singleton, hlen]

/-- For `1 ≤ n`, `uniformLeMeasure n` is a probability measure on `Σ_{≤ n}`. -/
theorem isProbabilityMeasure_uniformLeMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (uniformLeMeasure n) := by
  refine ⟨?_⟩
  let μ : Measure BinString := (uniformLeMeasure n).map Subtype.val
  have hμ_sing : ∀ σ : BinString,
      μ {σ} = if σ.val.length ≤ n then (n : ENNReal)⁻¹ * (2 : ENNReal)⁻¹ ^ σ.val.length else 0 :=
    fun σ ↦ by
      simp only [μ, map_subtype_val_singleton]
      split_ifs with h
      · exact uniformLeMeasure_singleton n ⟨σ, h⟩
      · rfl
  have hμ_lu : IsLengthUniform μ := by
    rw [isLengthUniform_iff]; intro σ σ' hlen; rw [hμ_sing, hμ_sing, hlen]
  have hμ_mass : ∀ ℓ : ℕ,
      lenMass μ ℓ = if 0 < ℓ ∧ ℓ ≤ n then (n : ENNReal)⁻¹ * (2 : ENNReal)⁻¹ ^ ℓ else 0 :=
    fun ℓ ↦ by
      rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
      · simp [lenMass_zero]
      · simp only [lenMass, hpos, ↓reduceDIte, hμ_sing, repFalse_length, true_and]
  rw [← show μ Set.univ = uniformLeMeasure n Set.univ from
      Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    lengthUniform_measure_eq_tsum hμ_lu Set.univ,
    tsum_eq_sum (s := Finset.Icc 1 n)]
  · have hsum : ∑ ℓ ∈ Finset.Icc 1 n,
        (countHaltingOfLen Set.univ ℓ : ENNReal) * lenMass μ ℓ =
        ∑ _ℓ ∈ Finset.Icc 1 n, (n : ENNReal)⁻¹ := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.mem_Icc] at hℓ
      have hpos : 0 < ℓ := hℓ.1
      rw [countHaltingOfLen_univ ℓ hpos, Nat.cast_pow, Nat.cast_ofNat, hμ_mass ℓ]
      simp only [hpos, hℓ.2, and_self, ↓reduceIte]
      rw [← mul_assoc, mul_comm ((2 : ENNReal) ^ ℓ), mul_assoc,
        ennreal_two_pow_mul_inv_pow, mul_one]
    rw [hsum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n)]
  · intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
    · simp [countHaltingOfLen_zero]
    · have hgt : ¬ (0 < ℓ ∧ ℓ ≤ n) := by omega
      simp [hμ_mass ℓ, hgt]

/-- Non-vacuity witness for `IsLengthUniformLe n`: for every `n ≥ 1`, `Σ_{≤ n}` admits a
length-uniform probability measure. -/
theorem exists_probMeasureLe_isLengthUniformLe {n : ℕ} (hn : 1 ≤ n) :
    ∃ μ : Measure (BinStringLe n), IsProbabilityMeasure μ ∧ IsLengthUniformLe n μ :=
  ⟨uniformLeMeasure n, isProbabilityMeasure_uniformLeMeasure hn,
    isLengthUniformLe_uniformLeMeasure n⟩

/-! ### Bijective Integer Codes and Suggested Halting Probability Measures -/

/-- Scoped discrete measurable space on `ℕ+`. -/
scoped instance instMeasurableSpacePNat : MeasurableSpace ℕ+ := ⊤

/-- Every subset of `ℕ+` is measurable under the scoped discrete measurable space. -/
scoped instance instDiscreteMeasurableSpacePNat : DiscreteMeasurableSpace ℕ+ := ⟨fun _ ↦ trivial⟩

/-- The integer coding `σ ↦ ((1σ))₂ - 1` is a bijection from `Σ` onto `ℕ+`. -/
theorem intCode_bijective : Function.Bijective intCode := by
  constructor
  · intro σ τ h
    have hpos : ∀ u : BinString, 1 ≤ binaryWordToNat (true :: u.val) := fun u ↦ by
      rw [binaryWordToNat_cons]; simp only [↓reduceIte, one_mul]
      have := Nat.one_le_two_pow (n := u.val.length); omega
    have hval : binaryWordToNat (true :: σ.val) = binaryWordToNat (true :: τ.val) := by
      have h1 := congrArg (fun k : ℕ+ ↦ (k : ℕ)) h; rw [intCode_def, intCode_def] at h1
      have := hpos σ; have := hpos τ; omega
    rcases existsUnique_binaryWordToNat_pos ⟨binaryWordToNat (true :: σ.val), hpos σ⟩
      with ⟨w, _, huniq⟩
    exact BinString.ext ((huniq σ.val rfl).trans (huniq τ.val hval.symm).symm)
  · intro k
    rcases existsUnique_binaryWordToNat_pos (k + 1) with ⟨w, hw, _⟩
    have hne : w ≠ [] := by rintro rfl; simp [binaryWordToNat_cons, binaryWordToNat_nil] at hw
    refine ⟨⟨w, hne⟩, PNat.eq ?_⟩
    rw [intCode_def, hw]; simp

/-- Bijective equivalence between nonempty binary strings `Σ` and positive integers `ℕ+`. -/
noncomputable def intCodeEquiv : BinString ≃ ℕ+ := Equiv.ofBijective intCode intCode_bijective

lemma intCodeEquiv_def : intCodeEquiv = Equiv.ofBijective intCode intCode_bijective := by rfl

@[simp]
lemma intCodeEquiv_apply (σ : BinString) : intCodeEquiv σ = intCode σ := by
  rw [intCodeEquiv_def]; rfl

/-- Integer code of `0` is `1`. -/
theorem intCode_str0 : (intCode str0 : ℕ) = 1 := by
  rw [intCode_def, str0_val]; simp [binaryWordToNat_cons, binaryWordToNat_nil]

/-- Integer code of `1` is `2`. -/
theorem intCode_str1 : (intCode str1 : ℕ) = 2 := by
  rw [intCode_def, str1_val]; simp [binaryWordToNat_cons, binaryWordToNat_nil]

/-- Integer code of `00` is `3`. -/
theorem intCode_str00 : (intCode str00 : ℕ) = 3 := by
  rw [intCode_def, str00_val]; simp [binaryWordToNat_cons, binaryWordToNat_nil]

/-- Integer code of `01` is `4`. -/
theorem intCode_str01 : (intCode str01 : ℕ) = 4 := by
  rw [intCode_def, str01_val]; simp [binaryWordToNat_cons, binaryWordToNat_nil]

/-- Integer code of `10` is `5`. -/
theorem intCode_str10 : (intCode str10 : ℕ) = 5 := by
  rw [intCode_def, str10_val]; simp [binaryWordToNat_cons, binaryWordToNat_nil]

/-- Integer code of `11` is `6`. -/
theorem intCode_str11 : (intCode str11 : ℕ) = 6 := by
  rw [intCode_def, str11_val]; simp [binaryWordToNat_cons, binaryWordToNat_nil]

/-- Integer code of `01001` is `40`. -/
theorem intCode_str01001 : (intCode str01001 : ℕ) = 40 := by
  rw [intCode_def, str01001_val]; simp [binaryWordToNat_cons, binaryWordToNat_nil]

/-- Integer code of `1010` is `25`. -/
theorem intCode_str1010 :
    (intCode ⟨[true, false, true, false], List.cons_ne_nil _ _⟩ : ℕ) = 25 := by
  rw [intCode_def]; simp [binaryWordToNat_cons, binaryWordToNat_nil]

/-- The geometric probability measure on `ℕ+` assigning mass `2⁻ⁿ` to each `n ∈ ℕ+`. -/
noncomputable def geomPosMeasure : Measure ℕ+ :=
  Measure.sum fun n : ℕ+ ↦ ((2 : ENNReal)⁻¹ ^ (n : ℕ)) • Measure.dirac n

lemma geomPosMeasure_def :
    geomPosMeasure = Measure.sum fun n : ℕ+ ↦ ((2 : ENNReal)⁻¹ ^ (n : ℕ)) • Measure.dirac n := by
  rfl

/-- Evaluation formula for `geomPosMeasure` on any subset `S ⊆ ℕ+`. -/
@[simp]
lemma geomPosMeasure_apply (S : Set ℕ+) :
    geomPosMeasure S = ∑' n : S, (2 : ENNReal)⁻¹ ^ (n.1 : ℕ) := by
  rw [geomPosMeasure_def, sum_smul_dirac_apply]

private def natEquivPNat : ℕ ≃ ℕ+ where
  toFun k := ⟨k + 1, Nat.succ_pos k⟩
  invFun n := (n : ℕ) - 1
  left_inv k := by simp
  right_inv n := Subtype.ext (Nat.sub_add_cancel n.2)

/-- `geomPosMeasure` is a probability measure on `ℕ+`. -/
theorem isProbabilityMeasure_geomPosMeasure : IsProbabilityMeasure geomPosMeasure := by
  refine ⟨?_⟩
  rw [geomPosMeasure_apply, tsum_univ (fun n : ℕ+ ↦ (2 : ENNReal)⁻¹ ^ (n : ℕ)),
    ← natEquivPNat.tsum_eq]
  have hpow : (fun k : ℕ ↦ (2 : ENNReal)⁻¹ ^ (natEquivPNat k : ℕ)) =
      fun k : ℕ ↦ (2 : ENNReal)⁻¹ * (2 : ENNReal)⁻¹ ^ k := funext fun k ↦ by
    change (2 : ENNReal)⁻¹ ^ (k + 1) = (2 : ENNReal)⁻¹ * (2 : ENNReal)⁻¹ ^ k; rw [pow_succ']
  rw [hpow, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
    ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top]

/-- Under `geomPosMeasure`, the probability of the even positive integers is `1/3`. -/
theorem geomPosMeasure_even : geomPosMeasure {n : ℕ+ | Even (n : ℕ)} = 3⁻¹ := by
  rw [geomPosMeasure_apply]
  let e : ℕ ≃ ({n : ℕ+ | Even (n : ℕ)} : Set ℕ+) :=
    { toFun := fun k ↦ ⟨⟨2 * (k + 1), by omega⟩, ⟨k + 1, by
        change 2 * (k + 1) = (k + 1) + (k + 1); ring⟩⟩
      invFun := fun n ↦ (n.1 : ℕ) / 2 - 1
      left_inv := fun k ↦ by change 2 * (k + 1) / 2 - 1 = k; omega
      right_inv := fun n ↦ by
        apply Subtype.ext; apply PNat.eq
        rcases n.2 with ⟨m, hm⟩; have hpos : 0 < (n.1 : ℕ) := n.1.2
        change 2 * ((n.1 : ℕ) / 2 - 1 + 1) = (n.1 : ℕ); omega }
  rw [← e.tsum_eq]
  have hpow : (fun k : ℕ ↦ (2 : ENNReal)⁻¹ ^ ((e k).1 : ℕ)) =
      fun k : ℕ ↦ (4 : ENNReal)⁻¹ * (4 : ENNReal)⁻¹ ^ k := funext fun k ↦ by
    change (2 : ENNReal)⁻¹ ^ (2 * (k + 1)) = (4 : ENNReal)⁻¹ * (4 : ENNReal)⁻¹ ^ k
    rw [pow_mul, ennreal_inv_two_sq, pow_succ']
  have hsub : (1 : ENNReal) - (4 : ENNReal)⁻¹ = 3 / 4 := by
    refine ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr (by norm_num)) ?_
    rw [← one_div, ← ENNReal.add_div, show (3 : ENNReal) + 1 = 4 by norm_num,
      ENNReal.div_self (by norm_num) ENNReal.ofNat_ne_top]
  rw [hpow, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hsub,
    ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl (by norm_num)),
    div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top,
    one_mul]

/-- Under `geomPosMeasure`, the probability of the odd positive integers is `2/3`. -/
theorem geomPosMeasure_odd : geomPosMeasure {n : ℕ+ | Odd (n : ℕ)} = 2 / 3 := by
  have := isProbabilityMeasure_geomPosMeasure
  rw [show ({n : ℕ+ | Odd (n : ℕ)} : Set ℕ+) = ({n : ℕ+ | Even (n : ℕ)} : Set ℕ+)ᶜ by
    ext n; simp [Nat.not_even_iff_odd], prob_compl_eq_one_sub MeasurableSet.of_discrete,
    geomPosMeasure_even, ennreal_one_sub_inv_three]

/-- Under `geomPosMeasure`, odd positive integers have twice the probability of even ones. -/
theorem geomPosMeasure_odd_eq_two_mul_even :
    geomPosMeasure {n : ℕ+ | Odd (n : ℕ)} = 2 * geomPosMeasure {n : ℕ+ | Even (n : ℕ)} := by
  rw [geomPosMeasure_odd, geomPosMeasure_even, div_eq_mul_inv]

/-- Base-3 geometric normalization: `∑_{n > 0} 2 · 3⁻ⁿ = 1`. -/
theorem tsum_two_mul_three_inv_pow : (∑' n : ℕ+, 2 * (3 : ENNReal)⁻¹ ^ (n : ℕ)) = 1 := by
  rw [← natEquivPNat.tsum_eq,
    show (fun k : ℕ ↦ 2 * (3 : ENNReal)⁻¹ ^ (natEquivPNat k : ℕ)) =
      fun k : ℕ ↦ (2 * (3 : ENNReal)⁻¹) * (3 : ENNReal)⁻¹ ^ k from funext fun k ↦ by
        change 2 * (3 : ENNReal)⁻¹ ^ (k + 1) = (2 * (3 : ENNReal)⁻¹) * (3 : ENNReal)⁻¹ ^ k
        rw [pow_succ', mul_assoc],
    ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ennreal_one_sub_inv_three,
    ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl (by norm_num)), ← div_eq_mul_inv,
    ENNReal.div_mul_div_cancel (by norm_num) ENNReal.ofNat_ne_top,
    ENNReal.div_self (by norm_num) ENNReal.ofNat_ne_top]

/-- Base-3 Kraft inequality: for every prefix-free set `S ⊆ Σ`, `∑_{σ ∈ S} 3^{-|σ|} ≤ 1`. -/
theorem tsum_three_inv_pow_le_one_of_isPrefixFree {S : Set BinString}
    (hS : BinString.IsPrefixFree S) : (∑' σ : S, (3 : ENNReal)⁻¹ ^ σ.1.val.length) ≤ 1 :=
  calc
    (∑' σ : S, (3 : ENNReal)⁻¹ ^ σ.1.val.length)
        ≤ ∑' σ : S, (2 : ENNReal)⁻¹ ^ σ.1.val.length :=
          tsum_le_tsum fun _ ↦ pow_le_pow_left₀ bot_le (ENNReal.inv_le_inv.mpr (by norm_num)) _
    _ = omegaVal S := (omegaVal_def S).symm
    _ ≤ 1 := kraft_inequality hS

/-- Measure on `ℕ+` induced by a weight sequence `α : ℕ+ → ℝ≥0∞`. -/
noncomputable def seqPosMeasure (α : ℕ+ → ENNReal) : Measure ℕ+ :=
  Measure.sum fun n : ℕ+ ↦ (α n) • Measure.dirac n

lemma seqPosMeasure_def (α : ℕ+ → ENNReal) :
    seqPosMeasure α = Measure.sum fun n : ℕ+ ↦ (α n) • Measure.dirac n := by rfl

/-- Evaluation formula for `seqPosMeasure α` on any subset `S ⊆ ℕ+`. -/
@[simp]
lemma seqPosMeasure_apply (α : ℕ+ → ENNReal) (S : Set ℕ+) :
    seqPosMeasure α S = ∑' n : S, α n.1 := by rw [seqPosMeasure_def, sum_smul_dirac_apply]

/-- If `∑' n : ℕ+, α n = 1`, then `seqPosMeasure α` is a probability measure on `ℕ+`. -/
theorem isProbabilityMeasure_seqPosMeasure {α : ℕ+ → ENNReal} (hα : (∑' n : ℕ+, α n) = 1) :
    IsProbabilityMeasure (seqPosMeasure α) := ⟨by rw [seqPosMeasure_apply, tsum_univ α, hα]⟩

/-- Base-3 probability measure on `ℕ+` assigning mass `2 · 3⁻ⁿ` to each `n ∈ ℕ+`. -/
theorem isProbabilityMeasure_threePowPosMeasure :
    IsProbabilityMeasure (seqPosMeasure fun n : ℕ+ ↦ 2 * (3 : ENNReal)⁻¹ ^ (n : ℕ)) :=
  isProbabilityMeasure_seqPosMeasure tsum_two_mul_three_inv_pow

/-- Length-weighted measure on `Σ` assigning mass `2^{-|σ|} · α_{|σ|}` to each string `σ`. -/
noncomputable def seqBinMeasure (α : ℕ+ → ENNReal) : Measure BinString :=
  Measure.sum fun σ : BinString ↦
    ((2 : ENNReal)⁻¹ ^ σ.val.length * α ⟨σ.val.length, List.length_pos_of_ne_nil σ.ne_nil⟩) •
      Measure.dirac σ

lemma seqBinMeasure_def (α : ℕ+ → ENNReal) :
    seqBinMeasure α =
      Measure.sum fun σ : BinString ↦
        ((2 : ENNReal)⁻¹ ^ σ.val.length * α ⟨σ.val.length, List.length_pos_of_ne_nil σ.ne_nil⟩) •
          Measure.dirac σ := by rfl

/-- Evaluation formula for `seqBinMeasure α` on any subset `S ⊆ Σ`. -/
@[simp]
lemma seqBinMeasure_apply (α : ℕ+ → ENNReal) (S : Set BinString) :
    seqBinMeasure α S =
      ∑' σ : S, (2 : ENNReal)⁻¹ ^ σ.1.val.length *
        α ⟨σ.1.val.length, List.length_pos_of_ne_nil σ.1.ne_nil⟩ := by
  rw [seqBinMeasure_def, sum_smul_dirac_apply]

private lemma seqBinMeasure_singleton (α : ℕ+ → ENNReal) (σ : BinString) :
    seqBinMeasure α {σ} =
      (2 : ENNReal)⁻¹ ^ σ.val.length * α ⟨σ.val.length, List.length_pos_of_ne_nil σ.ne_nil⟩ := by
  rw [seqBinMeasure_apply, tsum_singleton (f := fun τ : BinString ↦
    (2 : ENNReal)⁻¹ ^ τ.val.length * α ⟨τ.val.length, List.length_pos_of_ne_nil τ.ne_nil⟩)]

/-- Every length-weighted measure `seqBinMeasure α` is length-uniform on `Σ`. -/
theorem isLengthUniform_seqBinMeasure (α : ℕ+ → ENNReal) :
    IsLengthUniform (seqBinMeasure α) := by
  rw [isLengthUniform_iff]; intro σ σ' hlen
  rw [seqBinMeasure_singleton, seqBinMeasure_singleton]; simp only [hlen]

/-- If `∑' n : ℕ+, α n = 1`, then `seqBinMeasure α` is a probability measure on `Σ`. -/
theorem isProbabilityMeasure_seqBinMeasure {α : ℕ+ → ENNReal} (hα : (∑' n : ℕ+, α n) = 1) :
    IsProbabilityMeasure (seqBinMeasure α) := by
  refine ⟨?_⟩
  rw [lengthUniform_measure_eq_tsum (isLengthUniform_seqBinMeasure α) Set.univ]
  have hterm : ∀ ℓ : ℕ,
      (countHaltingOfLen Set.univ ℓ : ENNReal) * lenMass (seqBinMeasure α) ℓ =
        if hℓ : 0 < ℓ then α ⟨ℓ, hℓ⟩ else 0 := fun ℓ ↦ by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp [countHaltingOfLen_zero, lenMass_zero]
    · simp only [hℓ, ↓reduceDIte, countHaltingOfLen_univ ℓ hℓ, lenMass, seqBinMeasure_singleton,
        repFalse_length, Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_assoc, ennreal_two_pow_mul_inv_pow, one_mul]
  simp_rw [hterm]
  have hsum := Function.Injective.tsum_eq
    (f := fun ℓ : ℕ ↦ if hℓ : 0 < ℓ then α ⟨ℓ, hℓ⟩ else 0) PNat.coe_injective fun ℓ hℓ ↦ by
      rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
      · simp at hℓ
      · exact ⟨⟨ℓ, hpos⟩, rfl⟩
  have heq : (fun n : ℕ+ ↦ if hℓ : 0 < (n : ℕ) then α ⟨(n : ℕ), hℓ⟩ else 0) = α :=
    funext fun n ↦ by
      split_ifs with hℓ
      · exact congrArg α (PNat.eq rfl)
      · exact absurd n.2 hℓ
  rw [← hsum, heq, hα]

end Papers.arxiv_2310_14807

end

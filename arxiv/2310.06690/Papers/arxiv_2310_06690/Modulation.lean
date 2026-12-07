module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Bo, Yiheng Duan, Shuo Shao, Meixia
   Tao, "Joint Coding-Modulation for Digital Semantic Communications via Variational
   Autoencoder", arXiv:2310.06690 (v2), https://arxiv.org/abs/2310.06690. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Defs
public import TauCeti.Probability.Distributions.Categorical.Basic
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Constellation Transition Probability, BPSK, and Rectangular M-QAM Modulation

This module formalizes the probabilistic encoder-modulator transition probability model of
`arXiv:2310.06690v2` under standard Lean axioms. Each coordinate of an `n`-symbol complex codeword
`Z = (Z₁, ..., Zₙ) ∈ ℂⁿ` is generated conditionally independently by pushing a categorical simplex
law (`TauCeti.Probability.categoricalMeasure`) forward along a constellation map `c : ι → ℂ`,
packaged both as product measures and as Markov kernels.

## Main declarations

* `Papers.arxiv_2310_06690.symbolModulatorMeasure`, `encoderModulatorMeasure`,
  `encoderModulatorKernel`: single-symbol and `n`-symbol constellation laws and Markov kernel.
* `Papers.arxiv_2310_06690.iIndepFun_eval_encoderModulatorMeasure`,
  `map_eval_encoderModulatorMeasure_real_singleton`, `encoderModulatorMeasure_real_singleton`:
  coordinate mutual independence, per-symbol marginal mass, and indicator-power joint PMF.
* `Papers.arxiv_2310_06690.bpskConstellation`, `bernoulliSimplex`, `bpskEncoderMeasure`,
  `bpskEncoderMeasure_real_singleton`: BPSK constellation and linear-exponent transition PMF.
* `Papers.arxiv_2310_06690.QamAxis`, `qamAmplitude`, `qamSymbol`, `sqrt_qamOrder`,
  `qamDenominator_pos`, `two_mul_pow_sub_one_sq`, `qamJointSimplex`, `qamEncoderMeasure`:
  rectangular `(2 * K)²`-QAM constellation and product I/Q encoder law.
* `Papers.arxiv_2310_06690.qamEncoderMeasure_real_singleton_factored`,
  `qamEncoderMeasure_real_singleton_jointIndicator`, `qamLiteralEq10Formula`,
  `qamLiteralEq10Formula_eq_pow`, `qamLiteralEq10Formula_counterexample_fourQAM`: sharp repaired
  `M`-QAM PMF formulas, exact `(2 * K)`-th power identity for the printed formula, and `4`-QAM
  counterexample.

## Source correspondence

* Section III-B, Eqs. (6)–(7):
  `map_eval_encoderModulatorMeasure_real_singleton`, `encoderModulatorMeasure_real_singleton`,
  `encoderModulatorMeasure_real_singleton_natPow`,
  `encoderModulatorMeasure_real_singleton_of_not_forall_mem_range`.
* Section III-B, Proposition 1, Eq. (8), Appendix B
  Eq. (26): `bpskEncoderMeasure_real_singleton`.
* Section III-B, Proposition 2, Eq. (10), Appendix C
  Eqs. (27)–(28): `indepFun_re_im_qamEncoderMeasure`,
  `map_eval_qamEncoderMeasure_real_singleton`, `qamSymbol_indicator_eq_mul`,
  `qamEncoderMeasure_real_singleton_factored`, `qamEncoderMeasure_real_singleton_jointIndicator`.

## Formalization Notes

In `arXiv:2310.06690v2`, Eq. (10) writes a double product over
`r, s ∈ {-√M / 2, ..., √M / 2 - 1}` while keeping only the single-axis indicator in each factor's
exponent, which evaluates to `(p_en(z | x, θ)) ^ (√M)` (`qamLiteralEq10Formula_eq_pow`, witnessed
by `1 / 16 ≠ 1 / 4` on uniform `4`-QAM in `qamLiteralEq10Formula_counterexample_fourQAM`). Both
equivalent sharp forms from Appendix C Eqs. (27)–(28) are proved in
`qamEncoderMeasure_real_singleton_factored` and `qamEncoderMeasure_real_singleton_jointIndicator`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_06690

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

/-! ### General `M`-Order Conditional-Independence Encoder-Modulator Law -/

/-- Single-symbol modulator law on `ℂ` pushing `categoricalMeasure p` forward along `c : ι → ℂ`. -/
def symbolModulatorMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (c : ι → ℂ) (p : StdSimplex ℝ≥0 ι) : Measure ℂ :=
  (categoricalMeasure p).map c

theorem symbolModulatorMeasure_def {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (c : ι → ℂ) (p : StdSimplex ℝ≥0 ι) :
    symbolModulatorMeasure c p = (categoricalMeasure p).map c := rfl

/-- Multi-symbol encoder-modulator product law on `Fin n → ℂ` with per-coordinate weights `q i`. -/
def encoderModulatorMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι] {n : ℕ}
    (c : ι → ℂ) (q : Fin n → StdSimplex ℝ≥0 ι) : Measure (Fin n → ℂ) :=
  Measure.pi fun i ↦ symbolModulatorMeasure c (q i)

theorem encoderModulatorMeasure_def {ι : Type*} [Fintype ι] [MeasurableSpace ι] {n : ℕ}
    (c : ι → ℂ) (q : Fin n → StdSimplex ℝ≥0 ι) :
    encoderModulatorMeasure c q = Measure.pi fun i ↦ symbolModulatorMeasure c (q i) := rfl

/-- For discrete category indices, `symbolModulatorMeasure c p` is a probability measure. -/
instance isProbabilityMeasure_symbolModulatorMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (c : ι → ℂ) (p : StdSimplex ℝ≥0 ι) :
    IsProbabilityMeasure (symbolModulatorMeasure c p) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite c).aemeasurable).mpr inferInstance

/-- Weighted Dirac mixture representation of `symbolModulatorMeasure c p`. -/
theorem symbolModulatorMeasure_eq_sum_dirac {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (c : ι → ℂ) (p : StdSimplex ℝ≥0 ι) :
    symbolModulatorMeasure c p = ∑ m : ι, (p.weights m : ℝ≥0∞) • Measure.dirac (c m) := by
  have hc : Measurable c := measurable_of_finite c
  rw [symbolModulatorMeasure_def, categoricalMeasure_def,
    Measure.map_finset_sum' (by simpa using hc.aemeasurable)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Measure.map_smul _ hc.aemeasurable, Measure.map_dirac' hc]

/-- Under an injective constellation map `c`, `{c m}` has measure `p.weights m`. -/
theorem symbolModulatorMeasure_singleton_of_injective {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {c : ι → ℂ} (hc : Function.Injective c)
    (p : StdSimplex ℝ≥0 ι) (m : ι) :
    symbolModulatorMeasure c p {c m} = p.weights m := by
  rw [symbolModulatorMeasure_def,
    Measure.map_apply (measurable_of_finite c) (measurableSet_singleton (c m))]
  have hpre : c ⁻¹' {c m} = {m} := by ext k; simp [hc.eq_iff]
  rw [hpre, categoricalMeasure_singleton]

/-- Under an injective constellation map `c`, `{c m}` has real mass `p.weights m`. -/
theorem symbolModulatorMeasure_real_singleton_of_injective {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {c : ι → ℂ} (hc : Function.Injective c)
    (p : StdSimplex ℝ≥0 ι) (m : ι) :
    (symbolModulatorMeasure c p).real {c m} = p.weights m := by
  rw [measureReal_def, symbolModulatorMeasure_singleton_of_injective hc, ENNReal.coe_toReal]

/-- Points outside `Set.range c` carry zero mass under `symbolModulatorMeasure c p`. -/
theorem symbolModulatorMeasure_singleton_of_notMem_range {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (c : ι → ℂ) (p : StdSimplex ℝ≥0 ι)
    {w : ℂ} (hw : w ∉ Set.range c) :
    symbolModulatorMeasure c p {w} = 0 := by
  rw [symbolModulatorMeasure_def,
    Measure.map_apply (measurable_of_finite c) (measurableSet_singleton w)]
  have hpre : c ⁻¹' {w} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ hw ⟨k, hk⟩
  simp [hpre]

/-- For discrete category indices, `encoderModulatorMeasure c q` is a probability measure. -/
instance isProbabilityMeasure_encoderModulatorMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} (c : ι → ℂ) (q : Fin n → StdSimplex ℝ≥0 ι) :
    IsProbabilityMeasure (encoderModulatorMeasure c q) := by
  rw [encoderModulatorMeasure_def]; infer_instance

/-- Finite Dirac mixture expansion of `encoderModulatorMeasure c q` over `m : Fin n → ι`. -/
theorem encoderModulatorMeasure_eq_sum_dirac {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} (c : ι → ℂ) (q : Fin n → StdSimplex ℝ≥0 ι) :
    encoderModulatorMeasure c q =
      ∑ m : Fin n → ι,
        (∏ i : Fin n, ((q i).weights (m i) : ℝ≥0∞)) • Measure.dirac (fun i ↦ c (m i)) := by
  rw [encoderModulatorMeasure_def]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [_root_.sum_apply]
  simp_rw [symbolModulatorMeasure_eq_sum_dirac, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (hs _), Measure.dirac_apply' _ (MeasurableSet.univ_pi hs),
    Fintype.prod_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  by_cases hm : ∀ i : Fin n, c (m i) ∈ s i
  · have hmem : (fun i ↦ c (m i)) ∈ Set.univ.pi s := fun i _ ↦ hm i
    rw [Set.indicator_of_mem hmem, Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hm i) _).symm
  · have hnotmem : (fun i ↦ c (m i)) ∉ Set.univ.pi s := fun h ↦ hm fun i ↦ h i trivial
    rw [Set.indicator_of_notMem hnotmem]
    push Not at hm
    obtain ⟨i₀, hi₀⟩ := hm
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm

/-- Measurability of `encoderModulatorMeasure c` in the per-coordinate simplex parameter `q`. -/
theorem measurable_encoderModulatorMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} (c : ι → ℂ) :
    Measurable fun q : Fin n → StdSimplex ℝ≥0 ι ↦ encoderModulatorMeasure c q := by
  have heq : (fun q : Fin n → StdSimplex ℝ≥0 ι ↦ encoderModulatorMeasure c q) =
      fun q ↦ Measure.sum fun m : Fin n → ι ↦
        (∏ i : Fin n, ((q i).weights (m i) : ℝ≥0∞)) • Measure.dirac (fun i ↦ c (m i)) := by
    ext1 q; rw [encoderModulatorMeasure_eq_sum_dirac, Measure.sum_fintype]
  rw [heq]
  refine TauCeti.MeasureTheory.measurable_sum_smul_dirac fun m ↦
    Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  exact measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply (m i)).comp
    (StdSimplex.measurable_toFun_comp_weights.comp (measurable_pi_apply i)))

/-- Parameterized Markov kernel `Kernel X (Fin n → ℂ)` induced by `qParam : X → Fin n → ...`. -/
def encoderModulatorKernel {X ι : Type*} [MeasurableSpace X] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} (c : ι → ℂ)
    (qParam : X → Fin n → StdSimplex ℝ≥0 ι) (hq : Measurable qParam) :
    Kernel X (Fin n → ℂ) where
  toFun x := encoderModulatorMeasure c (qParam x)
  measurable' := (measurable_encoderModulatorMeasure c).comp hq

theorem encoderModulatorKernel_def {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ} (c : ι → ℂ)
    (qParam : X → Fin n → StdSimplex ℝ≥0 ι) (hq : Measurable qParam) :
    encoderModulatorKernel c qParam hq =
      ⟨fun x ↦ encoderModulatorMeasure c (qParam x),
        (measurable_encoderModulatorMeasure c).comp hq⟩ := rfl

@[simp, grind =]
theorem encoderModulatorKernel_apply {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ} (c : ι → ℂ)
    (qParam : X → Fin n → StdSimplex ℝ≥0 ι) (hq : Measurable qParam) (x : X) :
    encoderModulatorKernel c qParam hq x = encoderModulatorMeasure c (qParam x) := rfl

/-- The parameterized encoder-modulator kernel is a Markov kernel. -/
instance isMarkovKernel_encoderModulatorKernel {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ} (c : ι → ℂ)
    (qParam : X → Fin n → StdSimplex ℝ≥0 ι) (hq : Measurable qParam) :
    IsMarkovKernel (encoderModulatorKernel c qParam hq) :=
  ⟨fun x ↦ by rw [encoderModulatorKernel_apply]; infer_instance⟩

/-- Mutual independence of the symbol coordinates `z ↦ z i` under `encoderModulatorMeasure c q`. -/
theorem iIndepFun_eval_encoderModulatorMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} (c : ι → ℂ) (q : Fin n → StdSimplex ℝ≥0 ι) :
    iIndepFun (fun i (z : Fin n → ℂ) ↦ z i) (encoderModulatorMeasure c q) := by
  rw [encoderModulatorMeasure_def]
  exact iIndepFun_pi (μ := fun i ↦ symbolModulatorMeasure c (q i))
    (X := fun _ (w : ℂ) ↦ w) fun _ ↦ aemeasurable_id

/-- Coordinate marginal of `encoderModulatorMeasure c q` at index `i`. -/
@[simp]
theorem map_eval_encoderModulatorMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} (c : ι → ℂ) (q : Fin n → StdSimplex ℝ≥0 ι) (i : Fin n) :
    (encoderModulatorMeasure c q).map (fun z ↦ z i) = symbolModulatorMeasure c (q i) := by
  rw [encoderModulatorMeasure_def]
  exact (measurePreserving_eval (fun j ↦ symbolModulatorMeasure c (q j)) i).map_eq

/-- Under an injective constellation map `c`, the `i`-th marginal mass of `c m` is
`(q i).weights m`. -/
theorem map_eval_encoderModulatorMeasure_real_singleton {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ} {c : ι → ℂ}
    (hc : Function.Injective c) (q : Fin n → StdSimplex ℝ≥0 ι) (i : Fin n) (m : ι) :
    ((encoderModulatorMeasure c q).map (fun z ↦ z i)).real {c m} = (q i).weights m := by
  rw [map_eval_encoderModulatorMeasure, symbolModulatorMeasure_real_singleton_of_injective hc]

/-- Product factorization of the singleton probability `(encoderModulatorMeasure c q).real {z}`. -/
theorem encoderModulatorMeasure_real_singleton_factor {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} (c : ι → ℂ)
    (q : Fin n → StdSimplex ℝ≥0 ι) (z : Fin n → ℂ) :
    (encoderModulatorMeasure c q).real {z} =
      ∏ i : Fin n, (symbolModulatorMeasure c (q i)).real {z i} := by
  simp only [measureReal_def, encoderModulatorMeasure_def, Measure.pi_singleton]
  exact ENNReal.toReal_prod Finset.univ fun i ↦ symbolModulatorMeasure c (q i) {z i}

/-- Joint probability mass function of `encoderModulatorMeasure c q` in real indicator-power form
for codewords `z` with coordinates in `Set.range c`. -/
theorem encoderModulatorMeasure_real_singleton {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} {c : ι → ℂ} (hc : Function.Injective c)
    (q : Fin n → StdSimplex ℝ≥0 ι) {z : Fin n → ℂ} (hz : ∀ i, z i ∈ Set.range c) :
    (encoderModulatorMeasure c q).real {z} =
      ∏ i : Fin n, ∏ m : ι, ((q i).weights m : ℝ) ^ (if z i = c m then (1 : ℝ) else 0) := by
  rw [encoderModulatorMeasure_real_singleton_factor]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  obtain ⟨m₀, hm₀⟩ := hz i
  rw [← hm₀, symbolModulatorMeasure_real_singleton_of_injective hc]
  symm
  rw [Finset.prod_eq_single m₀]
  · simp
  · intro m _ hm
    have hne : c m₀ ≠ c m := fun h ↦ hm (hc h).symm
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ m₀))

/-- Natural-number exponent counterpart of `encoderModulatorMeasure_real_singleton`. -/
theorem encoderModulatorMeasure_real_singleton_natPow {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} {c : ι → ℂ} (hc : Function.Injective c)
    (q : Fin n → StdSimplex ℝ≥0 ι) {z : Fin n → ℂ} (hz : ∀ i, z i ∈ Set.range c) :
    (encoderModulatorMeasure c q).real {z} =
      ∏ i : Fin n, ∏ m : ι, ((q i).weights m : ℝ) ^ (if z i = c m then 1 else 0) := by
  rw [encoderModulatorMeasure_real_singleton_factor]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  obtain ⟨m₀, hm₀⟩ := hz i
  rw [← hm₀, symbolModulatorMeasure_real_singleton_of_injective hc]
  symm
  rw [Finset.prod_eq_single m₀]
  · simp
  · intro m _ hm
    have hne : c m₀ ≠ c m := fun h ↦ hm (hc h).symm
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ m₀))

/-- Sequences with at least one coordinate outside `Set.range c` have zero probability mass. -/
theorem encoderModulatorMeasure_real_singleton_of_not_forall_mem_range {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ} (c : ι → ℂ)
    (q : Fin n → StdSimplex ℝ≥0 ι) {z : Fin n → ℂ} (hz : ¬ ∀ i, z i ∈ Set.range c) :
    (encoderModulatorMeasure c q).real {z} = 0 := by
  push Not at hz
  obtain ⟨i₀, hi₀⟩ := hz
  rw [encoderModulatorMeasure_real_singleton_factor]
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  rw [measureReal_def, symbolModulatorMeasure_singleton_of_notMem_range c (q i₀) hi₀,
    ENNReal.toReal_zero]

/-! ### BPSK Modulation and Transition Probability -/

/-- Binary phase-shift keying (BPSK) constellation `{1, -1}` in `ℂ` indexed by `Fin 2`. -/
def bpskConstellation : Fin 2 → ℂ := ![1, -1]

theorem bpskConstellation_def : bpskConstellation = ![1, -1] := rfl
@[simp, grind =] theorem bpskConstellation_zero : bpskConstellation 0 = 1 := rfl
@[simp, grind =] theorem bpskConstellation_one : bpskConstellation 1 = -1 := rfl

/-- Injectivity of the BPSK constellation map `![1, -1] : Fin 2 → ℂ`. -/
theorem bpskConstellation_injective : Function.Injective bpskConstellation := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [bpskConstellation] <;> norm_num at hij

/-- Every BPSK constellation point has unit norm. -/
@[simp, grind =]
theorem norm_bpskConstellation (m : Fin 2) : ‖bpskConstellation m‖ = 1 := by
  fin_cases m <;> simp

/-- Characterization of `Set.range bpskConstellation` as `{1, -1}`. -/
theorem mem_range_bpskConstellation_iff (w : ℂ) :
    w ∈ Set.range bpskConstellation ↔ w = 1 ∨ w = -1 := by
  simp [Fin.exists_fin_two, eq_comm]

/-- Standard `1`-simplex distribution `(p, 1 - p)` on `Fin 2` for `p ∈ [0, 1]`. -/
def bernoulliSimplex (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![Real.toNNReal p, Real.toNNReal (1 - p)]
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ext
    push_cast
    rw [Real.coe_toNNReal p hp0, Real.coe_toNNReal (1 - p) (sub_nonneg.mpr hp1)]
    ring

theorem bernoulliSimplex_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliSimplex p hp0 hp1).weights =
      Finsupp.equivFunOnFinite.symm ![Real.toNNReal p, Real.toNNReal (1 - p)] := rfl

@[simp, grind =]
theorem weights_bernoulliSimplex_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliSimplex p hp0 hp1).weights 0 = Real.toNNReal p := rfl

@[simp, grind =]
theorem weights_bernoulliSimplex_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliSimplex p hp0 hp1).weights 1 = Real.toNNReal (1 - p) := rfl

theorem coe_weights_bernoulliSimplex_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((bernoulliSimplex p hp0 hp1).weights 0 : ℝ) = p := Real.coe_toNNReal p hp0

theorem coe_weights_bernoulliSimplex_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((bernoulliSimplex p hp0 hp1).weights 1 : ℝ) = 1 - p :=
  Real.coe_toNNReal (1 - p) (sub_nonneg.mpr hp1)

/-- `n`-symbol BPSK encoder-modulator law on `Fin n → ℂ` for `+1` probabilities `q i ∈ [0, 1]`. -/
def bpskEncoderMeasure {n : ℕ} (q : Fin n → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    Measure (Fin n → ℂ) :=
  encoderModulatorMeasure bpskConstellation fun i ↦ bernoulliSimplex (q i) (hq0 i) (hq1 i)

theorem bpskEncoderMeasure_def {n : ℕ} (q : Fin n → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    bpskEncoderMeasure q hq0 hq1 =
      encoderModulatorMeasure bpskConstellation fun i ↦ bernoulliSimplex (q i) (hq0 i) (hq1 i) :=
  rfl

/-- `bpskEncoderMeasure q hq0 hq1` is a probability measure. -/
instance isProbabilityMeasure_bpskEncoderMeasure {n : ℕ} (q : Fin n → ℝ) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∀ i, q i ≤ 1) : IsProbabilityMeasure (bpskEncoderMeasure q hq0 hq1) := by
  rw [bpskEncoderMeasure_def]; infer_instance

/-- Closed-form BPSK transition probability mass function for `z : Fin n → ℝ` in `{1, -1}ⁿ`. -/
theorem bpskEncoderMeasure_real_singleton {n : ℕ} (q : Fin n → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1) :
    (bpskEncoderMeasure q hq0 hq1).real {fun i ↦ (z i : ℂ)} =
      ∏ i : Fin n, (q i) ^ ((1 + z i) / 2) * (1 - q i) ^ ((1 - z i) / 2) := by
  classical
  have hmem : ∀ i, (z i : ℂ) ∈ Set.range bpskConstellation := fun i ↦ by
    rw [mem_range_bpskConstellation_iff]; rcases hz i with h | h <;> simp [h]
  rw [bpskEncoderMeasure_def,
    encoderModulatorMeasure_real_singleton bpskConstellation_injective _ hmem]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.prod_univ_two, bpskConstellation_zero, bpskConstellation_one,
    coe_weights_bernoulliSimplex_zero, coe_weights_bernoulliSimplex_one]
  rcases hz i with h | h <;> rw [h] <;> norm_num

/-! ### Rectangular `M`-QAM Modulation, Repaired PMF Forms, and Source Discrepancy -/

/-- Integer index set `{-K, ..., K - 1}` for one axis of a rectangular `(2 * K)²`-QAM grid. -/
def QamAxis (K : ℕ) : Type := {r : ℤ // -(K : ℤ) ≤ r ∧ r < (K : ℤ)}

/-- Decidable equality on `QamAxis K`. -/
instance instDecidableEqQamAxis (K : ℕ) : DecidableEq (QamAxis K) :=
  inferInstanceAs (DecidableEq {r : ℤ // -(K : ℤ) ≤ r ∧ r < (K : ℤ)})

/-- Canonical bijection between `QamAxis K` and `Finset.Ico (-K) K`. -/
def qamAxisEquivIco (K : ℕ) : QamAxis K ≃ ↥(Finset.Ico (-(K : ℤ)) (K : ℤ)) where
  toFun r := ⟨r.1, Finset.mem_Ico.mpr r.2⟩
  invFun r := ⟨r.1, Finset.mem_Ico.mp r.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite enumeration of `QamAxis K`. -/
instance instFintypeQamAxis (K : ℕ) : Fintype (QamAxis K) :=
  Fintype.ofEquiv ↥(Finset.Ico (-(K : ℤ)) (K : ℤ)) (qamAxisEquivIco K).symm

/-- Discrete measurable space on `QamAxis K`. -/
instance instMeasurableSpaceQamAxis (K : ℕ) : MeasurableSpace (QamAxis K) := ⊤

/-- Discrete measurable singletons on `QamAxis K`. -/
instance instDiscreteMeasurableSpaceQamAxis (K : ℕ) : DiscreteMeasurableSpace (QamAxis K) :=
  ⟨fun _ ↦ trivial⟩

/-- `QamAxis K` has cardinality `2 * K`. -/
@[simp]
theorem card_qamAxis (K : ℕ) : Fintype.card (QamAxis K) = 2 * K := by
  rw [Fintype.card_congr (qamAxisEquivIco K), Fintype.card_coe, Int.card_Ico]; omega

/-- `QamAxis K` is nonempty whenever `1 ≤ K`. -/
theorem nonempty_qamAxis {K : ℕ} (hK : 1 ≤ K) : Nonempty (QamAxis K) := ⟨⟨0, by omega, by omega⟩⟩

/-- Normalized single-axis `M`-QAM amplitude `(2r + 1) / (√M - 1)`. -/
def qamAmplitude (M : ℕ) (r : ℤ) : ℝ := (2 * (r : ℝ) + 1) / (Real.sqrt (M : ℝ) - 1)

theorem qamAmplitude_def (M : ℕ) (r : ℤ) :
    qamAmplitude M r = (2 * (r : ℝ) + 1) / (Real.sqrt (M : ℝ) - 1) := rfl

/-- Complex rectangular `M`-QAM symbol `qamAmplitude M r + i * qamAmplitude M s`. -/
def qamSymbol (M : ℕ) (r s : ℤ) : ℂ :=
  (qamAmplitude M r : ℂ) + Complex.I * (qamAmplitude M s : ℂ)

theorem qamSymbol_def (M : ℕ) (r s : ℤ) :
    qamSymbol M r s = (qamAmplitude M r : ℂ) + Complex.I * (qamAmplitude M s : ℂ) := rfl

@[simp, grind =] theorem qamSymbol_re (M : ℕ) (r s : ℤ) : (qamSymbol M r s).re = qamAmplitude M r :=
  by simp [qamSymbol]

@[simp, grind =] theorem qamSymbol_im (M : ℕ) (r s : ℤ) : (qamSymbol M r s).im = qamAmplitude M s :=
  by simp [qamSymbol]

/-- Even-power QAM orders `M = 2 ^ (2 * a)` (`1 ≤ a`) equal `(2 * K) ^ 2` with `K = 2 ^ (a - 1)`. -/
theorem two_mul_pow_sub_one_sq {a : ℕ} (ha : 1 ≤ a) : (2 * 2 ^ (a - 1)) ^ 2 = 2 ^ (2 * a) := by
  have hpow : 2 * 2 ^ (a - 1) = 2 ^ a := by rw [← pow_succ', Nat.sub_add_cancel ha]
  rw [hpow, ← pow_mul, mul_comm]

/-- Square root identity `√((2 * K)²) = 2 * K`. -/
theorem sqrt_qamOrder (K : ℕ) : Real.sqrt (((2 * K) ^ 2 : ℕ) : ℝ) = 2 * (K : ℝ) := by
  push_cast; exact Real.sqrt_sq (by positivity)

/-- Strict positivity of the QAM normalization denominator `√((2 * K)²) - 1` for `1 ≤ K`. -/
theorem qamDenominator_pos {K : ℕ} (hK : 1 ≤ K) :
    0 < Real.sqrt (((2 * K) ^ 2 : ℕ) : ℝ) - 1 := by
  rw [sqrt_qamOrder]; have : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK; linarith

/-- Injectivity of the single-axis amplitude map `qamAmplitude ((2 * K) ^ 2)` for `1 ≤ K`. -/
theorem qamAmplitude_injective {K : ℕ} (hK : 1 ≤ K) :
    Function.Injective (qamAmplitude ((2 * K) ^ 2)) := by
  intro r₁ r₂ h
  have hne : Real.sqrt (((2 * K) ^ 2 : ℕ) : ℝ) - 1 ≠ 0 := (qamDenominator_pos hK).ne'
  rw [qamAmplitude_def, qamAmplitude_def, div_eq_div_iff hne hne] at h
  have hmul : 2 * (r₁ : ℝ) + 1 = 2 * (r₂ : ℝ) + 1 := mul_right_cancel₀ hne h
  have hcast : (r₁ : ℝ) = (r₂ : ℝ) := by linarith
  exact Int.cast_injective hcast

/-- Injectivity of the rectangular QAM symbol map on `ℤ × ℤ` for `1 ≤ K`. -/
theorem qamSymbol_injective {K : ℕ} (hK : 1 ≤ K) :
    Function.Injective (fun p : ℤ × ℤ ↦ qamSymbol ((2 * K) ^ 2) p.1 p.2) := by
  rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
  exact Prod.ext (qamAmplitude_injective hK (by simpa using congr_arg Complex.re h))
    (qamAmplitude_injective hK (by simpa using congr_arg Complex.im h))

/-- Injectivity of the rectangular QAM symbol map on `QamAxis K × QamAxis K` for `1 ≤ K`. -/
theorem qamSymbol_prod_injective {K : ℕ} (hK : 1 ≤ K) :
    Function.Injective (fun p : QamAxis K × QamAxis K ↦ qamSymbol ((2 * K) ^ 2) p.1.1 p.2.1) := by
  rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
  have hinj : (r₁.1, s₁.1) = (r₂.1, s₂.1) := qamSymbol_injective hK h
  exact Prod.ext (Subtype.ext (Prod.mk.inj hinj).1) (Subtype.ext (Prod.mk.inj hinj).2)

/-- Product simplex distribution on `QamAxis K × QamAxis K` from I-axis and Q-axis simplices. -/
def qamJointSimplex {K : ℕ} (pI pQ : StdSimplex ℝ≥0 (QamAxis K)) :
    StdSimplex ℝ≥0 (QamAxis K × QamAxis K) where
  weights := Finsupp.equivFunOnFinite.symm fun p ↦ pI.weights p.1 * pQ.weights p.2
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, pQ.total_of_fintype, mul_one, pI.total_of_fintype]

theorem qamJointSimplex_def {K : ℕ} (pI pQ : StdSimplex ℝ≥0 (QamAxis K)) :
    (qamJointSimplex pI pQ).weights =
      Finsupp.equivFunOnFinite.symm fun p ↦ pI.weights p.1 * pQ.weights p.2 := rfl

@[simp, grind =]
theorem weights_qamJointSimplex {K : ℕ} (pI pQ : StdSimplex ℝ≥0 (QamAxis K))
    (p : QamAxis K × QamAxis K) :
    (qamJointSimplex pI pQ).weights p = pI.weights p.1 * pQ.weights p.2 := rfl

/-- The categorical law of `qamJointSimplex pI pQ` equals the product of the axis laws. -/
theorem categoricalMeasure_qamJointSimplex {K : ℕ} (pI pQ : StdSimplex ℝ≥0 (QamAxis K)) :
    categoricalMeasure (qamJointSimplex pI pQ) =
      (categoricalMeasure pI).prod (categoricalMeasure pQ) := by
  refine Measure.ext_of_singleton fun ⟨r, s⟩ ↦ ?_
  rw [categoricalMeasure_singleton, weights_qamJointSimplex, ENNReal.coe_mul,
    ← Set.singleton_prod_singleton, Measure.prod_prod, categoricalMeasure_singleton,
    categoricalMeasure_singleton]

/-- Rectangular `(2 * K)²`-QAM `n`-symbol encoder-modulator law with product I/Q weights. -/
def qamEncoderMeasure {n K : ℕ} (qI qQ : Fin n → StdSimplex ℝ≥0 (QamAxis K)) :
    Measure (Fin n → ℂ) :=
  encoderModulatorMeasure (fun p : QamAxis K × QamAxis K ↦ qamSymbol ((2 * K) ^ 2) p.1.1 p.2.1)
    fun i ↦ qamJointSimplex (qI i) (qQ i)

theorem qamEncoderMeasure_def {n K : ℕ} (qI qQ : Fin n → StdSimplex ℝ≥0 (QamAxis K)) :
    qamEncoderMeasure qI qQ =
      encoderModulatorMeasure (fun p : QamAxis K × QamAxis K ↦ qamSymbol ((2 * K) ^ 2) p.1.1 p.2.1)
        fun i ↦ qamJointSimplex (qI i) (qQ i) := rfl

/-- `qamEncoderMeasure qI qQ` is a probability measure. -/
instance isProbabilityMeasure_qamEncoderMeasure {n K : ℕ}
    (qI qQ : Fin n → StdSimplex ℝ≥0 (QamAxis K)) :
    IsProbabilityMeasure (qamEncoderMeasure qI qQ) := by
  rw [qamEncoderMeasure_def]; infer_instance

private lemma map_re_im_qamEncoderMeasure {n K : ℕ}
    (qI qQ : Fin n → StdSimplex ℝ≥0 (QamAxis K)) (i : Fin n) :
    (qamEncoderMeasure qI qQ).map (fun z ↦ (z i).re) =
        (categoricalMeasure (qI i)).map (fun r : QamAxis K ↦ qamAmplitude ((2 * K) ^ 2) r.1) ∧
      (qamEncoderMeasure qI qQ).map (fun z ↦ (z i).im) =
        (categoricalMeasure (qQ i)).map (fun s : QamAxis K ↦ qamAmplitude ((2 * K) ^ 2) s.1) := by
  let c : QamAxis K × QamAxis K → ℂ := fun p ↦ qamSymbol ((2 * K) ^ 2) p.1.1 p.2.1
  let amp : QamAxis K → ℝ := fun r ↦ qamAmplitude ((2 * K) ^ 2) r.1
  refine ⟨?_, ?_⟩
  · change ((qamEncoderMeasure qI qQ).map (Complex.re ∘ fun z ↦ z i)) = _
    rw [← Measure.map_map Complex.measurable_re (measurable_pi_apply i), qamEncoderMeasure_def,
      map_eval_encoderModulatorMeasure, symbolModulatorMeasure_def,
      Measure.map_map Complex.measurable_re (measurable_of_finite c),
      categoricalMeasure_qamJointSimplex]
    have hcomp : Complex.re ∘ c = amp ∘ Prod.fst := by ext ⟨r, s⟩; simp [c, amp]
    rw [hcomp, ← Measure.map_map (measurable_of_finite amp) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  · change ((qamEncoderMeasure qI qQ).map (Complex.im ∘ fun z ↦ z i)) = _
    rw [← Measure.map_map Complex.measurable_im (measurable_pi_apply i), qamEncoderMeasure_def,
      map_eval_encoderModulatorMeasure, symbolModulatorMeasure_def,
      Measure.map_map Complex.measurable_im (measurable_of_finite c),
      categoricalMeasure_qamJointSimplex]
    have hcomp : Complex.im ∘ c = amp ∘ Prod.snd := by ext ⟨r, s⟩; simp [c, amp]
    rw [hcomp, ← Measure.map_map (measurable_of_finite amp) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]

/-- Conditional independence of the in-phase `(z i).re` and quadrature `(z i).im` components of each
transmitted symbol under `qamEncoderMeasure qI qQ`. -/
theorem indepFun_re_im_qamEncoderMeasure {n K : ℕ}
    (qI qQ : Fin n → StdSimplex ℝ≥0 (QamAxis K)) (i : Fin n) :
    IndepFun (fun z ↦ (z i).re) (fun z ↦ (z i).im) (qamEncoderMeasure qI qQ) := by
  let c : QamAxis K × QamAxis K → ℂ := fun p ↦ qamSymbol ((2 * K) ^ 2) p.1.1 p.2.1
  let amp : QamAxis K → ℝ := fun r ↦ qamAmplitude ((2 * K) ^ 2) r.1
  have hre : Measurable fun z : Fin n → ℂ ↦ (z i).re :=
    Complex.measurable_re.comp (measurable_pi_apply i)
  have him : Measurable fun z : Fin n → ℂ ↦ (z i).im :=
    Complex.measurable_im.comp (measurable_pi_apply i)
  rw [indepFun_iff_map_prod_eq_prod_map_map hre.aemeasurable him.aemeasurable,
    (map_re_im_qamEncoderMeasure qI qQ i).1, (map_re_im_qamEncoderMeasure qI qQ i).2]
  have hw : Measurable fun w : ℂ ↦ (w.re, w.im) :=
    Complex.measurable_re.prodMk Complex.measurable_im
  change ((qamEncoderMeasure qI qQ).map ((fun w : ℂ ↦ (w.re, w.im)) ∘ fun z ↦ z i)) = _
  rw [← Measure.map_map hw (measurable_pi_apply i), qamEncoderMeasure_def,
    map_eval_encoderModulatorMeasure, symbolModulatorMeasure_def,
    Measure.map_map hw (measurable_of_finite c), categoricalMeasure_qamJointSimplex]
  have hcomp : (fun w : ℂ ↦ (w.re, w.im)) ∘ c = Prod.map amp amp := by
    ext ⟨r, s⟩ <;> simp [c, amp]
  rw [hcomp, Measure.map_prod_map _ _ (measurable_of_finite amp) (measurable_of_finite amp)]

/-- Single-symbol QAM probability factorization into the product of I-axis and Q-axis marginal
probabilities `qI i r * qQ i s`. -/
theorem map_eval_qamEncoderMeasure_real_singleton {n K : ℕ} (hK : 1 ≤ K)
    (qI qQ : Fin n → StdSimplex ℝ≥0 (QamAxis K)) (i : Fin n) (r s : QamAxis K) :
    ((qamEncoderMeasure qI qQ).map (fun z ↦ z i)).real {qamSymbol ((2 * K) ^ 2) r.1 s.1} =
      ((qamEncoderMeasure qI qQ).map (fun z ↦ (z i).re)).real {qamAmplitude ((2 * K) ^ 2) r.1} *
        ((qamEncoderMeasure qI qQ).map (fun z ↦ (z i).im)).real {qamAmplitude ((2 * K) ^ 2) s.1} ∧
      ((qamEncoderMeasure qI qQ).map (fun z ↦ z i)).real {qamSymbol ((2 * K) ^ 2) r.1 s.1} =
        ((qI i).weights r : ℝ) * ((qQ i).weights s : ℝ) := by
  let amp : QamAxis K → ℝ := fun t ↦ qamAmplitude ((2 * K) ^ 2) t.1
  have hamp_inj : Function.Injective amp := fun t₁ t₂ ht ↦
    Subtype.ext (qamAmplitude_injective hK ht)
  have hsym : ((qamEncoderMeasure qI qQ).map (fun z ↦ z i)).real
      {qamSymbol ((2 * K) ^ 2) r.1 s.1} = ((qI i).weights r : ℝ) * ((qQ i).weights s : ℝ) := by
    rw [qamEncoderMeasure_def,
      map_eval_encoderModulatorMeasure_real_singleton (qamSymbol_prod_injective hK) _ i (r, s),
      weights_qamJointSimplex, NNReal.coe_mul]
  have hax : ∀ (p : StdSimplex ℝ≥0 (QamAxis K)) (t : QamAxis K),
      ((categoricalMeasure p).map amp).real {amp t} = p.weights t := fun p t ↦ by
    rw [measureReal_def, Measure.map_apply (measurable_of_finite amp) (measurableSet_singleton _)]
    have hpre : amp ⁻¹' {amp t} = {t} := by ext u; simp [hamp_inj.eq_iff]
    rw [hpre, categoricalMeasure_singleton, ENNReal.coe_toReal]
  rw [(map_re_im_qamEncoderMeasure qI qQ i).1, (map_re_im_qamEncoderMeasure qI qQ i).2]
  exact ⟨by rw [hsym, hax (qI i) r, hax (qQ i) s], hsym⟩

/-- Indicator factorization of `w = qamSymbol M r s` into I-axis and Q-axis real indicators. -/
theorem qamSymbol_indicator_eq_mul (w : ℂ) (M : ℕ) (r s : ℤ) :
    (if w = qamSymbol M r s then (1 : ℝ) else 0) =
      (if w.re = qamAmplitude M r then (1 : ℝ) else 0) *
        (if w.im = qamAmplitude M s then (1 : ℝ) else 0) := by
  have heq : w = qamSymbol M r s ↔ w.re = qamAmplitude M r ∧ w.im = qamAmplitude M s := by
    rw [Complex.ext_iff, qamSymbol_re, qamSymbol_im]
  by_cases hre : w.re = qamAmplitude M r <;> by_cases him : w.im = qamAmplitude M s <;>
    simp [heq, hre, him]

/-- Coupled joint-indicator double-product form of the rectangular `(2 * K)²`-QAM transition PMF. -/
theorem qamEncoderMeasure_real_singleton_jointIndicator {n K : ℕ} (hK : 1 ≤ K)
    (qI qQ : Fin n → StdSimplex ℝ≥0 (QamAxis K)) (z : Fin n → ℂ)
    (hz : ∀ i, ∃ r s : QamAxis K, z i = qamSymbol ((2 * K) ^ 2) r.1 s.1) :
    (qamEncoderMeasure qI qQ).real {z} =
      ∏ i : Fin n, ∏ r : QamAxis K, ∏ s : QamAxis K,
        ((qI i).weights r : ℝ) ^
          ((if (z i).re = qamAmplitude ((2 * K) ^ 2) r.1 then (1 : ℝ) else 0) *
            (if (z i).im = qamAmplitude ((2 * K) ^ 2) s.1 then (1 : ℝ) else 0)) *
        ((qQ i).weights s : ℝ) ^
          ((if (z i).re = qamAmplitude ((2 * K) ^ 2) r.1 then (1 : ℝ) else 0) *
            (if (z i).im = qamAmplitude ((2 * K) ^ 2) s.1 then (1 : ℝ) else 0)) := by
  have hrange : ∀ i, z i ∈ Set.range
      (fun p : QamAxis K × QamAxis K ↦ qamSymbol ((2 * K) ^ 2) p.1.1 p.2.1) :=
    fun i ↦ let ⟨r, s, hrs⟩ := hz i; ⟨(r, s), hrs.symm⟩
  rw [qamEncoderMeasure_def,
    encoderModulatorMeasure_real_singleton (qamSymbol_prod_injective hK) _ hrange]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun s _ ↦ ?_
  rw [weights_qamJointSimplex, NNReal.coe_mul, qamSymbol_indicator_eq_mul,
    Real.mul_rpow (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]

/-- Factored single-axis product form of the rectangular `(2 * K)²`-QAM transition PMF. -/
theorem qamEncoderMeasure_real_singleton_factored {n K : ℕ} (hK : 1 ≤ K)
    (qI qQ : Fin n → StdSimplex ℝ≥0 (QamAxis K)) (z : Fin n → ℂ)
    (hz : ∀ i, ∃ r s : QamAxis K, z i = qamSymbol ((2 * K) ^ 2) r.1 s.1) :
    (qamEncoderMeasure qI qQ).real {z} =
      ∏ i : Fin n,
        (∏ r : QamAxis K,
          ((qI i).weights r : ℝ) ^
            (if (z i).re = qamAmplitude ((2 * K) ^ 2) r.1 then (1 : ℝ) else 0)) *
        (∏ s : QamAxis K,
          ((qQ i).weights s : ℝ) ^
            (if (z i).im = qamAmplitude ((2 * K) ^ 2) s.1 then (1 : ℝ) else 0)) := by
  let amp : QamAxis K → ℝ := fun t ↦ qamAmplitude ((2 * K) ^ 2) t.1
  have hamp_inj : Function.Injective amp := fun t₁ t₂ ht ↦
    Subtype.ext (qamAmplitude_injective hK ht)
  have haxis : ∀ (p : StdSimplex ℝ≥0 (QamAxis K)) (t₀ : QamAxis K),
      (∏ t : QamAxis K, (p.weights t : ℝ) ^ (if amp t₀ = amp t then (1 : ℝ) else 0)) =
        p.weights t₀ := fun p t₀ ↦ by
    rw [Finset.prod_eq_single t₀]
    · simp
    · intro t _ ht
      have hne : amp t₀ ≠ amp t := fun h ↦ ht (hamp_inj h).symm
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ t₀))
  rw [qamEncoderMeasure_def, encoderModulatorMeasure_real_singleton_factor]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  obtain ⟨r₀, s₀, hrs⟩ := hz i
  rw [hrs, symbolModulatorMeasure_real_singleton_of_injective (qamSymbol_prod_injective hK)
    (qamJointSimplex (qI i) (qQ i)) (r₀, s₀), weights_qamJointSimplex, NNReal.coe_mul,
    qamSymbol_re, qamSymbol_im]
  exact congrArg₂ (· * ·) (haxis (qI i) r₀).symm (haxis (qQ i) s₀).symm

/-- `Finset.Ico (-K) K` index rewrite of `qamEncoderMeasure_real_singleton_factored`. -/
theorem qamEncoderMeasure_real_singleton_factored_Ico {n K : ℕ} (hK : 1 ≤ K)
    (qI qQ : Fin n → StdSimplex ℝ≥0 (QamAxis K)) (z : Fin n → ℂ)
    (hz : ∀ i, ∃ r s : QamAxis K, z i = qamSymbol ((2 * K) ^ 2) r.1 s.1) :
    (qamEncoderMeasure qI qQ).real {z} =
      ∏ i : Fin n,
        (∏ r ∈ (Finset.Ico (-(K : ℤ)) (K : ℤ)).attach,
          ((qI i).weights ((qamAxisEquivIco K).symm r) : ℝ) ^
            (if (z i).re = qamAmplitude ((2 * K) ^ 2) r.1 then (1 : ℝ) else 0)) *
        (∏ s ∈ (Finset.Ico (-(K : ℤ)) (K : ℤ)).attach,
          ((qQ i).weights ((qamAxisEquivIco K).symm s) : ℝ) ^
            (if (z i).im = qamAmplitude ((2 * K) ^ 2) s.1 then (1 : ℝ) else 0)) := by
  rw [qamEncoderMeasure_real_singleton_factored hK qI qQ z hz]
  refine Finset.prod_congr rfl fun i _ ↦ congrArg₂ (· * ·) ?_ ?_
  · rw [← Finset.univ_eq_attach]
    exact Fintype.prod_equiv (qamAxisEquivIco K) _ _ fun _ ↦ rfl
  · rw [← Finset.univ_eq_attach]
    exact Fintype.prod_equiv (qamAxisEquivIco K) _ _ fun _ ↦ rfl

/-- Specialization of both repaired QAM PMF formulas to `M = 2 ^ (2 * a)` (`1 ≤ a`). -/
theorem qamEncoderMeasure_real_singleton_evenPow {n a : ℕ} (ha : 1 ≤ a)
    (qI qQ : Fin n → StdSimplex ℝ≥0 (QamAxis (2 ^ (a - 1)))) (z : Fin n → ℂ)
    (hz : ∀ i, ∃ r s : QamAxis (2 ^ (a - 1)), z i = qamSymbol (2 ^ (2 * a)) r.1 s.1) :
    (qamEncoderMeasure qI qQ).real {z} =
        (∏ i : Fin n,
          (∏ r : QamAxis (2 ^ (a - 1)),
            ((qI i).weights r : ℝ) ^
              (if (z i).re = qamAmplitude (2 ^ (2 * a)) r.1 then (1 : ℝ) else 0)) *
          (∏ s : QamAxis (2 ^ (a - 1)),
            ((qQ i).weights s : ℝ) ^
              (if (z i).im = qamAmplitude (2 ^ (2 * a)) s.1 then (1 : ℝ) else 0))) ∧
      (qamEncoderMeasure qI qQ).real {z} =
        ∏ i : Fin n, ∏ r : QamAxis (2 ^ (a - 1)), ∏ s : QamAxis (2 ^ (a - 1)),
          ((qI i).weights r : ℝ) ^
            ((if (z i).re = qamAmplitude (2 ^ (2 * a)) r.1 then (1 : ℝ) else 0) *
              (if (z i).im = qamAmplitude (2 ^ (2 * a)) s.1 then (1 : ℝ) else 0)) *
          ((qQ i).weights s : ℝ) ^
            ((if (z i).re = qamAmplitude (2 ^ (2 * a)) r.1 then (1 : ℝ) else 0) *
              (if (z i).im = qamAmplitude (2 ^ (2 * a)) s.1 then (1 : ℝ) else 0)) := by
  have hK : 1 ≤ 2 ^ (a - 1) := Nat.one_le_two_pow
  have hM : (2 * 2 ^ (a - 1)) ^ 2 = 2 ^ (2 * a) := two_mul_pow_sub_one_sq ha
  have hz' : ∀ i, ∃ r s : QamAxis (2 ^ (a - 1)),
      z i = qamSymbol ((2 * 2 ^ (a - 1)) ^ 2) r.1 s.1 := by simpa only [hM] using hz
  exact ⟨by simpa only [hM] using qamEncoderMeasure_real_singleton_factored hK qI qQ z hz',
    by simpa only [hM] using qamEncoderMeasure_real_singleton_jointIndicator hK qI qQ z hz'⟩

/-- Uncoupled double-product expression printed in the rectangular `M`-QAM transition display. -/
def qamLiteralEq10Formula {n K : ℕ}
    (qI qQ : Fin n → StdSimplex ℝ≥0 (QamAxis K)) (z : Fin n → ℂ) : ℝ :=
  ∏ i : Fin n, ∏ r : QamAxis K, ∏ s : QamAxis K,
    ((qI i).weights r : ℝ) ^
      (if (z i).re = qamAmplitude ((2 * K) ^ 2) r.1 then (1 : ℝ) else 0) *
    ((qQ i).weights s : ℝ) ^
      (if (z i).im = qamAmplitude ((2 * K) ^ 2) s.1 then (1 : ℝ) else 0)

theorem qamLiteralEq10Formula_def {n K : ℕ}
    (qI qQ : Fin n → StdSimplex ℝ≥0 (QamAxis K)) (z : Fin n → ℂ) :
    qamLiteralEq10Formula qI qQ z =
      ∏ i : Fin n, ∏ r : QamAxis K, ∏ s : QamAxis K,
        ((qI i).weights r : ℝ) ^
          (if (z i).re = qamAmplitude ((2 * K) ^ 2) r.1 then (1 : ℝ) else 0) *
        ((qQ i).weights s : ℝ) ^
          (if (z i).im = qamAmplitude ((2 * K) ^ 2) s.1 then (1 : ℝ) else 0) := rfl

private lemma prod_prod_mul_eq_pow {α M : Type*} [Fintype α] [CommMonoid M] (f g : α → M) :
    (∏ r : α, ∏ s : α, f r * g s) = ((∏ r : α, f r) * (∏ s : α, g s)) ^ Fintype.card α := by
  calc
    (∏ r : α, ∏ s : α, f r * g s)
      = ∏ r : α, (f r ^ Fintype.card α * ∏ s : α, g s) :=
          Finset.prod_congr rfl fun r _ ↦ by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    _ = (∏ r : α, f r ^ Fintype.card α) * ∏ _r : α, ∏ s : α, g s := Finset.prod_mul_distrib
    _ = (∏ r : α, f r) ^ Fintype.card α * (∏ s : α, g s) ^ Fintype.card α := by
          rw [Finset.prod_pow, Finset.prod_const, Finset.card_univ]
    _ = ((∏ r : α, f r) * (∏ s : α, g s)) ^ Fintype.card α := (mul_pow _ _ _).symm

/-- On every rectangular `(2 * K)²`-QAM codeword `z`, `qamLiteralEq10Formula qI qQ z` equals the
`(2 * K)`-th power of `(qamEncoderMeasure qI qQ).real {z}`. -/
theorem qamLiteralEq10Formula_eq_pow {n K : ℕ} (hK : 1 ≤ K)
    (qI qQ : Fin n → StdSimplex ℝ≥0 (QamAxis K)) (z : Fin n → ℂ)
    (hz : ∀ i, ∃ r s : QamAxis K, z i = qamSymbol ((2 * K) ^ 2) r.1 s.1) :
    qamLiteralEq10Formula qI qQ z = ((qamEncoderMeasure qI qQ).real {z}) ^ (2 * K) := by
  rw [qamLiteralEq10Formula_def, qamEncoderMeasure_real_singleton_factored hK qI qQ z hz,
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [prod_prod_mul_eq_pow, card_qamAxis]

/-- Uniform `(1 / 2, 1 / 2)` simplex distribution on the two-point `4`-QAM axis `QamAxis 1`. -/
def fourQamUniformAxisSimplex : StdSimplex ℝ≥0 (QamAxis 1) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 2 : ℝ≥0)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change ∑ _ : QamAxis 1, (1 / 2 : ℝ≥0) = 1
    rw [Finset.sum_const, Finset.card_univ, card_qamAxis]
    ext; push_cast; norm_num

@[simp, grind =]
theorem weights_fourQamUniformAxisSimplex (r : QamAxis 1) :
    fourQamUniformAxisSimplex.weights r = 1 / 2 := rfl

/-- Concrete `4`-QAM (`n = 1`, `K = 1`, `M = 4`) discrepancy witness at `z = fun _ ↦ 1 + i` under
uniform I/Q weights `(1 / 2, 1 / 2)`: true PMF `1 / 4` vs. printed double product `1 / 16`. -/
theorem qamLiteralEq10Formula_counterexample_fourQAM :
    (qamEncoderMeasure (fun _ : Fin 1 ↦ fourQamUniformAxisSimplex)
        (fun _ : Fin 1 ↦ fourQamUniformAxisSimplex)).real {fun _ ↦ 1 + Complex.I} = 1 / 4 ∧
      qamLiteralEq10Formula (fun _ : Fin 1 ↦ fourQamUniformAxisSimplex)
        (fun _ : Fin 1 ↦ fourQamUniformAxisSimplex) (fun _ ↦ 1 + Complex.I) = 1 / 16 ∧
      qamLiteralEq10Formula (fun _ : Fin 1 ↦ fourQamUniformAxisSimplex)
        (fun _ : Fin 1 ↦ fourQamUniformAxisSimplex) (fun _ ↦ 1 + Complex.I) ≠
        (qamEncoderMeasure (fun _ : Fin 1 ↦ fourQamUniformAxisSimplex)
          (fun _ : Fin 1 ↦ fourQamUniformAxisSimplex)).real {fun _ ↦ 1 + Complex.I} := by
  let r₀ : QamAxis 1 := ⟨0, by omega, by omega⟩
  have hsym : qamSymbol ((2 * 1) ^ 2) r₀.1 r₀.1 = 1 + Complex.I := by
    rw [qamSymbol_def, qamAmplitude_def, sqrt_qamOrder]; simp [r₀]; norm_num
  have hz : ∀ i : Fin 1, ∃ r s : QamAxis 1,
      (fun _ : Fin 1 ↦ (1 : ℂ) + Complex.I) i = qamSymbol ((2 * 1) ^ 2) r.1 s.1 :=
    fun _ ↦ ⟨r₀, r₀, hsym.symm⟩
  have hpmf : (qamEncoderMeasure (fun _ : Fin 1 ↦ fourQamUniformAxisSimplex)
      (fun _ : Fin 1 ↦ fourQamUniformAxisSimplex)).real {fun _ ↦ 1 + Complex.I} = 1 / 4 := by
    rw [qamEncoderMeasure_def, encoderModulatorMeasure_real_singleton_factor, Fin.prod_univ_one,
      ← hsym, symbolModulatorMeasure_real_singleton_of_injective (qamSymbol_prod_injective le_rfl)
      _ (r₀, r₀), weights_qamJointSimplex, weights_fourQamUniformAxisSimplex]
    push_cast; norm_num
  have hlit : qamLiteralEq10Formula (fun _ : Fin 1 ↦ fourQamUniformAxisSimplex)
      (fun _ : Fin 1 ↦ fourQamUniformAxisSimplex) (fun _ ↦ 1 + Complex.I) = 1 / 16 := by
    rw [qamLiteralEq10Formula_eq_pow le_rfl _ _ _ hz, hpmf]; norm_num
  exact ⟨hpmf, hlit, by rw [hlit, hpmf]; norm_num⟩

end Papers.arxiv_2310_06690

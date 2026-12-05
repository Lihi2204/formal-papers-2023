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
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Probability.Independence.Tuplewise

import Mathlib.Data.Nat.Bitwise

/-!
# Foundations, Block Channels, and Codebook Ensembles for Expurgation Refinement

Foundational definitions, integer size bounds, codeword-exponent indicators, $n$-shot discrete
memoryless channels, and concrete pairwise-independent and i.i.d. codebook ensembles for
Giuseppe Cocco, Albert Guill\'en i F\`abregas, and Josep Font-Segura, *A Refinement of Expurgation*
(`TIT_Expu_ArXiv.tex`).

## Main declarations

* **PMF uniform-measure and product-measure bridges**:
  - `Papers.arxiv_2307_12162.pmfUniformFintype_pi`,
    `Papers.arxiv_2307_12162.pmfToMeasure_pi`,
    `Papers.arxiv_2307_12162.pmfUniformFintype_prod`,
    `Papers.arxiv_2307_12162.pmfMap_uniformFintype_addMonoidHom`,
    `Papers.arxiv_2307_12162.pmfMap_uniformFintype_of_surjective_addMonoidHom`.
* **Message and mother-code sizes**:
  - `Papers.arxiv_2307_12162.msgCount`,
    `Papers.arxiv_2307_12162.msgCount_pos`,
    `Papers.arxiv_2307_12162.rpow_le_msgCount`,
    `Papers.arxiv_2307_12162.msgCount_sub_one_lt`,
    `Papers.arxiv_2307_12162.msgCount_lt_two_mul_rpow`,
    `Papers.arxiv_2307_12162.msgCount_le_two_mul_rpow`,
    `Papers.arxiv_2307_12162.two_le_msgCount`,
    `Papers.arxiv_2307_12162.msgCount_eq_two_at_one_one_tenth`.
  - `Papers.arxiv_2307_12162.motherMsgCount`,
    `Papers.arxiv_2307_12162.motherMsgCount_pos`,
    `Papers.arxiv_2307_12162.mul_one_add_le_motherMsgCount`,
    `Papers.arxiv_2307_12162.motherMsgCount_sub_one_lt`,
    `Papers.arxiv_2307_12162.msgCount_le_motherMsgCount`,
    `Papers.arxiv_2307_12162.two_le_motherMsgCount`,
    `Papers.arxiv_2307_12162.three_le_motherMsgCount`,
    `Papers.arxiv_2307_12162.three_le_motherMsgCount_of_two_le`,
    `Papers.arxiv_2307_12162.three_le_motherMsgCount_of_pos`,
    `Papers.arxiv_2307_12162.motherMsgCount_sub_one_div_rpow_lt`.
* **Good- and bad-codeword indicators and counts**:
  - `Papers.arxiv_2307_12162.goodCodewordIndicator`,
    `Papers.arxiv_2307_12162.goodCodewordCount`,
    `Papers.arxiv_2307_12162.badCodewordCount`,
    `Papers.arxiv_2307_12162.badCodewordCount_le`,
    `Papers.arxiv_2307_12162.decoderGoodCodewordCount`,
    `Papers.arxiv_2307_12162.goodCodewordCount_le_decoderGoodCodewordCount`.
* **$n$-shot discrete memoryless channel**:
  - `Papers.arxiv_2307_12162.dmcBlockChannel`,
    `Papers.arxiv_2307_12162.dmcBlockChannel_eq_pi`,
    `Papers.arxiv_2307_12162.bhattacharyyaCoeff_dmcBlockChannel`,
    `Papers.arxiv_2307_12162.pmfUniform_pi_zmod2`.
* **Strictly pairwise-independent non-i.i.d. and i.i.d. uniform codebook ensembles**:
  - `Papers.arxiv_2307_12162.subsetXorBit`,
    `Papers.arxiv_2307_12162.subsetXorCodebook`,
    `Papers.arxiv_2307_12162.subsetXorMeasure`,
    `Papers.arxiv_2307_12162.subsetXorMeasure_map_codebook`,
    `Papers.arxiv_2307_12162.subsetXorCodebook_pairwise_indepFun`,
    `Papers.arxiv_2307_12162.isTuplewiseIndepFun_two_subsetXorCodebook`,
    `Papers.arxiv_2307_12162.not_iIndepFun_subsetXorCodebook`.
  - `Papers.arxiv_2307_12162.iidUniformCodebookMeasure`,
    `Papers.arxiv_2307_12162.iidUniformCodebook_eval_map`,
    `Papers.arxiv_2307_12162.iidUniformCodebook_iIndepFun`,
    `Papers.arxiv_2307_12162.iidUniformCodebook_pairwise_indepFun`.

## Source correspondence

From `TIT_Expu_ArXiv.tex`:
* Section 1 (`lines 40–84`):
  - Message size $M_n = \lceil 2^{nR} \rceil$ (`line 40`) and mother-code size
    $M_n' = \lceil M_n(1+\epsilon) \rceil$ (`line 82`): `msgCount`, `motherMsgCount`, and their
    positivity and ceiling bounds.
  - $n$-shot discrete memoryless channel $W^n(\boldsymbol{y} \mid \boldsymbol{x})$ (`line 40`) and
    product Bhattacharyya coefficient $Z_n(\boldsymbol{x}, \boldsymbol{x}') =
    \prod_{i=1}^n Z(x_i, x_i')$ (`line 74`): `dmcBlockChannel`,
    `bhattacharyyaCoeff_dmcBlockChannel`, `pmfUniform_pi_zmod2`.
  - Pairwise-independent and i.i.d. code ensembles (`line 43`): `subsetXorBit`,
    `subsetXorCodebook`, `subsetXorMeasure`, `subsetXorCodebook_pairwise_indepFun`,
    `not_iIndepFun_subsetXorCodebook`, `iidUniformCodebookMeasure`, `iidUniformCodebook_eval_map`,
    `iidUniformCodebook_iIndepFun`.
* Section 2 (`\label{sec:main}`, `lines 88–99`) and Section 3 (`\label{sec:proof}`, `line 154`):
  - Indicator $\phi_m$ (`\label{eq:condit}`, `lines 89–94`), good-codeword count $\Phi$
    (`\label{eq:numcodws}`, `lines 95–98`), bad-codeword count $\Psi = M_n' - \Phi$ (`line 154`),
    and ML comparison: `goodCodewordIndicator`, `goodCodewordCount`, `badCodewordCount`,
    `decoderGoodCodewordCount`, `goodCodewordCount_le_decoderGoodCodewordCount`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_12162

open MeasureTheory InformationTheory ProbabilityTheory

/-- The uniform `PMF` on a finite product `ι → α` coincides with the product `PMF.pi` of copies
of `PMF.uniformFintype α`. -/
theorem pmfUniformFintype_pi {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] :
    PMF.uniformFintype (ι → α) = PMF.pi fun _ : ι ↦ PMF.uniformFintype α := by
  ext f
  rw [PMF.uniformFintype_apply, PMF.pi_apply]
  simp_rw [PMF.uniformFintype_apply]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]

/-- On finite factor types, the measure associated to `PMF.pi p` equals the product measure
`Measure.pi fun i ↦ (p i).toMeasure`. -/
theorem pmfToMeasure_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] (p : ∀ i, PMF (α i)) :
    (PMF.pi p).toMeasure = Measure.pi fun i ↦ (p i).toMeasure := by
  classical
  let _ (i : ι) : Fintype (α i) := Fintype.ofFinite (α i)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [PMF.toMeasure_apply _ (MeasurableSet.univ_pi hs), tsum_fintype]
  have hind : ∀ f : ∀ i, α i,
      (Set.univ.pi s).indicator (PMF.pi p) f = ∏ i : ι, (s i).indicator (p i) (f i) := fun f ↦ by
    by_cases hf : f ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hf, PMF.pi_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact (Set.indicator_of_mem (hf i (Set.mem_univ i)) (p i)).symm
    · rw [Set.indicator_of_notMem hf]
      simp only [Set.mem_univ_pi, not_forall] at hf
      obtain ⟨i₀, hi₀⟩ := hf
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ (p i₀))).symm
  simp_rw [hind, ← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.toMeasure_apply (p i) (hs i), tsum_fintype]

/-- The product measure of two finite uniform `PMF` measures is the uniform `PMF` measure on the
Cartesian product. -/
theorem pmfUniformFintype_prod (α β : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α]
    [Fintype β] [Nonempty β] [MeasurableSpace β] :
    (PMF.uniformFintype α).toMeasure.prod (PMF.uniformFintype β).toMeasure =
      (PMF.uniformFintype (α × β)).toMeasure := by
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [PMF.toMeasure_apply _ (hs.prod ht), tsum_fintype, Fintype.sum_prod_type]
  have hind : ∀ (a : α) (b : β),
      (s ×ˢ t).indicator (PMF.uniformFintype (α × β)) (a, b) =
        s.indicator (PMF.uniformFintype α) a * t.indicator (PMF.uniformFintype β) b := by
    intro a b
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ t
    · simp only [Set.indicator_of_mem (Set.mk_mem_prod ha hb), Set.indicator_of_mem ha,
        Set.indicator_of_mem hb, PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul,
        ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _))]
    · simp [Set.mem_prod, ha, hb]
    · simp [Set.mem_prod, ha, hb]
    · simp [Set.mem_prod, ha, hb]
  simp_rw [hind, ← Finset.mul_sum, ← Finset.sum_mul, PMF.toMeasure_apply _ hs,
    PMF.toMeasure_apply _ ht, tsum_fintype]

/-- Pushing `PMF.uniformFintype A` forward along a surjective `AddMonoidHom` between finite
additive commutative groups yields `PMF.uniformFintype B`. -/
theorem pmfMap_uniformFintype_addMonoidHom {A B : Type*} [Fintype A] [AddCommGroup A]
    [Fintype B] [AddCommGroup B] (φ : A →+ B) (hφ : Function.Surjective φ) :
    (PMF.uniformFintype A).map φ = PMF.uniformFintype B := by
  classical
  ext b
  have hfib_eq : ∀ y : B,
      (Finset.univ.filter fun a : A ↦ φ a = y).card =
        (Finset.univ.filter fun a : A ↦ φ a = 0).card := fun y ↦ by
    obtain ⟨a₀, ha₀⟩ := hφ y
    refine Finset.card_bij (fun a _ ↦ a - a₀) (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ ?_)
      (fun a ha ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [map_sub, ha, ha₀, sub_self]
    · exact sub_left_inj.mp h
    · refine ⟨a + a₀, ?_, add_sub_cancel_right a a₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [map_add, ha, zero_add, ha₀]
  let c : ℕ := (Finset.univ.filter fun a : A ↦ φ a = 0).card
  have hc_pos : 0 < c := Finset.card_pos.mpr
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, map_zero φ⟩⟩
  have hcard : Fintype.card A = Fintype.card B * c := by
    calc
      Fintype.card A = (Finset.univ : Finset A).card := rfl
      _ = ∑ y : B, (Finset.univ.filter fun a : A ↦ φ a = y).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
      _ = ∑ _y : B, c := Finset.sum_congr rfl fun y _ ↦ hfib_eq y
      _ = Fintype.card B * c := by simp [c]
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply]
  have hsum : (∑ a : A, if b = φ a then PMF.uniformFintype A a else 0) =
      (c : ℝ≥0∞) * (Fintype.card A : ℝ≥0∞)⁻¹ := by
    have hcongr : (∑ a : A, if b = φ a then PMF.uniformFintype A a else 0) =
        ∑ _a ∈ Finset.univ.filter fun a : A ↦ φ a = b, (Fintype.card A : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : b = φ a <;> simp [ha, eq_comm, PMF.uniformFintype_apply]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hfib_eq b]
  rw [hsum, hcard, Nat.cast_mul,
    ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)),
    mul_left_comm,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hc_pos.ne') (ENNReal.natCast_ne_top _), mul_one]

/-- Pushing `(PMF.uniformFintype A).toMeasure` forward along a surjective `AddMonoidHom` between
finite additive commutative groups yields `(PMF.uniformFintype B).toMeasure`. -/
theorem pmfMap_uniformFintype_of_surjective_addMonoidHom {A B : Type*}
    [Fintype A] [AddCommGroup A] [Fintype B] [AddCommGroup B]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
    (φ : A →+ B) (hφ : Function.Surjective φ) :
    (PMF.uniformFintype A).toMeasure.map φ = (PMF.uniformFintype B).toMeasure := by
  rw [PMF.toMeasure_map (⇑φ) (PMF.uniformFintype A) Measurable.of_discrete,
    pmfMap_uniformFintype_addMonoidHom φ hφ]

/-! ### Message and mother-code sizes -/

section Sizes

/-- The message count $M_n = \lceil 2^{n R} \rceil$ at rate $R$ and blocklength $n$. -/
noncomputable def msgCount (R : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))

/-- Definitional unfolding of `msgCount`. -/
theorem msgCount_def (R : ℝ) (n : ℕ) :
    msgCount R n = Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) :=
  rfl

/-- For every rate $R \in \mathbb{R}$ and blocklength $n \in \mathbb{N}$, `msgCount R n` is
strictly positive. -/
theorem msgCount_pos (R : ℝ) (n : ℕ) : 0 < msgCount R n := by
  rw [msgCount_def, Nat.ceil_pos]
  exact Real.rpow_pos_of_pos zero_lt_two _

/-- The real power $2^{nR}$ does not exceed `(msgCount R n : ℝ)`. -/
theorem rpow_le_msgCount (R : ℝ) (n : ℕ) :
    (2 : ℝ) ^ ((n : ℝ) * R) ≤ (msgCount R n : ℝ) :=
  Nat.le_ceil _

/-- Strict ceiling upper bound `(msgCount R n - 1 : ℕ) < 2^{nR}`. -/
theorem msgCount_sub_one_lt (R : ℝ) (n : ℕ) :
    ((msgCount R n - 1 : ℕ) : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) := by
  have hpos : 1 ≤ msgCount R n := msgCount_pos R n
  rw [Nat.cast_sub hpos, Nat.cast_one, sub_lt_iff_lt_add, msgCount_def]
  exact Nat.ceil_lt_add_one (Real.rpow_nonneg zero_le_two _)

/-- For nonnegative rate $0 \le R$, `(msgCount R n : ℝ) < 2 * 2^{nR}`. -/
theorem msgCount_lt_two_mul_rpow {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    (msgCount R n : ℝ) < 2 * (2 : ℝ) ^ ((n : ℝ) * R) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
    Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg n) hR)
  have hlt : (msgCount R n : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) + 1 := by
    rw [msgCount_def]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg zero_le_two _)
  linarith

/-- For nonnegative rate $0 \le R$, `(msgCount R n : ℝ) ≤ 2 * 2^{nR}`. -/
theorem msgCount_le_two_mul_rpow {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    (msgCount R n : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R) :=
  (msgCount_lt_two_mul_rpow hR n).le

/-- When $0 < R$ and $0 < n$, at least two messages exist: `2 ≤ msgCount R n`. -/
theorem two_le_msgCount {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) :
    2 ≤ msgCount R n := by
  rw [msgCount_def]
  change 1 < Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
  rw [Nat.lt_ceil, Nat.cast_one]
  exact Real.one_lt_rpow one_lt_two (mul_pos (Nat.cast_pos.mpr hn) hR)

/-- Concrete baseline evaluation: at rate $R = 1/10$ and blocklength $n = 1$, `msgCount (1 / 10) 1`
equals $2$. -/
theorem msgCount_eq_two_at_one_one_tenth : msgCount (1 / 10) 1 = 2 := by
  rw [msgCount_def, Nat.ceil_eq_iff (by norm_num)]
  norm_num
  refine ⟨Real.one_lt_rpow one_lt_two (by norm_num), ?_⟩
  simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 10 : ℝ) ≤ 1)

/-- The mother-code size $M_n' = \lceil M_n (1 + \varepsilon) \rceil$ at rate $R$, excess
parameter $\varepsilon$, and blocklength $n$. -/
noncomputable def motherMsgCount (R ε : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil ((msgCount R n : ℝ) * (1 + ε))

/-- Definitional unfolding of `motherMsgCount`. -/
theorem motherMsgCount_def (R ε : ℝ) (n : ℕ) :
    motherMsgCount R ε n = Nat.ceil ((msgCount R n : ℝ) * (1 + ε)) :=
  rfl

/-- For `-1 < ε`, the mother-code size `motherMsgCount R ε n` is strictly positive. -/
theorem motherMsgCount_pos (R : ℝ) {ε : ℝ} (hε : -1 < ε) (n : ℕ) :
    0 < motherMsgCount R ε n := by
  rw [motherMsgCount_def, Nat.ceil_pos]
  exact mul_pos (Nat.cast_pos.mpr (msgCount_pos R n)) (by linarith)

/-- Lower bound `(msgCount R n : ℝ) * (1 + ε) ≤ (motherMsgCount R ε n : ℝ)`. -/
theorem mul_one_add_le_motherMsgCount (R ε : ℝ) (n : ℕ) :
    (msgCount R n : ℝ) * (1 + ε) ≤ (motherMsgCount R ε n : ℝ) :=
  Nat.le_ceil _

/-- Strict ceiling upper bound `((motherMsgCount R ε n - 1 : ℕ) : ℝ) < msgCount R n * (1 + ε)`
whenever `-1 < ε`. -/
theorem motherMsgCount_sub_one_lt (R : ℝ) {ε : ℝ} (hε : -1 < ε) (n : ℕ) :
    ((motherMsgCount R ε n - 1 : ℕ) : ℝ) < (msgCount R n : ℝ) * (1 + ε) := by
  have hpos : 1 ≤ motherMsgCount R ε n := motherMsgCount_pos R hε n
  have hnn : 0 ≤ (msgCount R n : ℝ) * (1 + ε) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  rw [Nat.cast_sub hpos, Nat.cast_one, sub_lt_iff_lt_add, motherMsgCount_def]
  exact Nat.ceil_lt_add_one hnn

/-- For nonnegative `0 ≤ ε`, `msgCount R n ≤ motherMsgCount R ε n`. -/
theorem msgCount_le_motherMsgCount (R : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    msgCount R n ≤ motherMsgCount R ε n := by
  rw [motherMsgCount_def]
  exact_mod_cast (show (msgCount R n : ℝ) ≤ (Nat.ceil ((msgCount R n : ℝ) * (1 + ε)) : ℝ) from
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) (Nat.le_ceil _))

/-- For `0 < ε`, the mother code has at least two codewords: `2 ≤ motherMsgCount R ε n`. -/
theorem two_le_motherMsgCount (R : ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    2 ≤ motherMsgCount R ε n := by
  rw [motherMsgCount_def]
  change 1 < Nat.ceil ((msgCount R n : ℝ) * (1 + ε))
  rw [Nat.lt_ceil, Nat.cast_one]
  have hM : (1 : ℝ) ≤ (msgCount R n : ℝ) := by exact_mod_cast msgCount_pos R n
  nlinarith

/-- For `1 < ε`, the mother code has at least three codewords: `3 ≤ motherMsgCount R ε n`. -/
theorem three_le_motherMsgCount (R : ℝ) {ε : ℝ} (hε : 1 < ε) (n : ℕ) :
    3 ≤ motherMsgCount R ε n := by
  rw [motherMsgCount_def]
  change 2 < Nat.ceil ((msgCount R n : ℝ) * (1 + ε))
  rw [Nat.lt_ceil, show ((2 : ℕ) : ℝ) = 2 by norm_num]
  have hM : (1 : ℝ) ≤ (msgCount R n : ℝ) := by exact_mod_cast msgCount_pos R n
  nlinarith

/-- If `2 ≤ msgCount R n` and `0 < ε`, then `3 ≤ motherMsgCount R ε n`. -/
theorem three_le_motherMsgCount_of_two_le {R : ℝ} {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hM : 2 ≤ msgCount R n) : 3 ≤ motherMsgCount R ε n := by
  rw [motherMsgCount_def]
  change 2 < Nat.ceil ((msgCount R n : ℝ) * (1 + ε))
  rw [Nat.lt_ceil, show ((2 : ℕ) : ℝ) = 2 by norm_num]
  have hM' : (2 : ℝ) ≤ (msgCount R n : ℝ) := by exact_mod_cast hM
  nlinarith

/-- If `0 < R`, `0 < ε`, and `0 < n`, then `3 ≤ motherMsgCount R ε n`. -/
theorem three_le_motherMsgCount_of_pos {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) {n : ℕ}
    (hn : 0 < n) : 3 ≤ motherMsgCount R ε n :=
  three_le_motherMsgCount_of_two_le hε (two_le_msgCount hR hn)

/-- Normalized mother-code size upper bound: for `0 ≤ R` and `0 < ε`,
`((motherMsgCount R ε n - 1 : ℕ) : ℝ) / 2^{nR} < 2 * (1 + ε)`. -/
theorem motherMsgCount_sub_one_div_rpow_lt {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (n : ℕ) :
    ((motherMsgCount R ε n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ ((n : ℝ) * R) < 2 * (1 + ε) := by
  have hrpow : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) := Real.rpow_pos_of_pos zero_lt_two _
  rw [div_lt_iff₀ hrpow]
  have h1 : ((motherMsgCount R ε n - 1 : ℕ) : ℝ) < (msgCount R n : ℝ) * (1 + ε) :=
    motherMsgCount_sub_one_lt R (by linarith) n
  have h2 : (msgCount R n : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R) := msgCount_le_two_mul_rpow hR n
  have h3 : (msgCount R n : ℝ) * (1 + ε) ≤ 2 * (1 + ε) * (2 : ℝ) ^ ((n : ℝ) * R) := by
    nlinarith
  exact lt_of_lt_of_le h1 h3

end Sizes

/-! ### Good- and bad-codeword indicators and counts -/

section CodewordCounts

variable {α β : Type*} [Fintype β]

/-- Good-codeword indicator $\phi_m(\mathcal{C})$ returning $1$ if codeword $m$'s ML error
exponent strictly exceeds `thresh`, and $0$ otherwise. -/
noncomputable def goodCodewordIndicator (W : α → PMF β) (n : ℕ) (thresh : ℝ) {M : ℕ}
    (c : Fin M → α) (m : Fin M) : ℝ :=
  @ite ℝ ((thresh : WithTop ℝ) < errExponent n (mlErrProb W c m)) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `goodCodewordIndicator`. -/
theorem goodCodewordIndicator_def (W : α → PMF β) (n : ℕ) (thresh : ℝ) {M : ℕ}
    (c : Fin M → α) (m : Fin M) :
    goodCodewordIndicator W n thresh c m =
      @ite ℝ ((thresh : WithTop ℝ) < errExponent n (mlErrProb W c m))
        (Classical.propDecidable _) 1 0 :=
  rfl

/-- Characterization of when `goodCodewordIndicator` equals `1`. -/
@[simp, grind =]
theorem goodCodewordIndicator_eq_one_iff (W : α → PMF β) (n : ℕ) (thresh : ℝ) {M : ℕ}
    (c : Fin M → α) (m : Fin M) :
    goodCodewordIndicator W n thresh c m = 1 ↔
      (thresh : WithTop ℝ) < errExponent n (mlErrProb W c m) := by
  classical
  rw [goodCodewordIndicator_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- Characterization of when `goodCodewordIndicator` equals `0`. -/
@[simp, grind =]
theorem goodCodewordIndicator_eq_zero_iff (W : α → PMF β) (n : ℕ) (thresh : ℝ) {M : ℕ}
    (c : Fin M → α) (m : Fin M) :
    goodCodewordIndicator W n thresh c m = 0 ↔
      errExponent n (mlErrProb W c m) ≤ (thresh : WithTop ℝ) := by
  classical
  rw [goodCodewordIndicator_def]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_le.mpr h)
  · exact iff_of_true rfl (not_lt.mp h)

/-- Every `goodCodewordIndicator` value is nonnegative. -/
theorem goodCodewordIndicator_nonneg (W : α → PMF β) (n : ℕ) (thresh : ℝ) {M : ℕ}
    (c : Fin M → α) (m : Fin M) :
    0 ≤ goodCodewordIndicator W n thresh c m := by
  classical
  rw [goodCodewordIndicator_def]
  split_ifs <;> norm_num

/-- Every `goodCodewordIndicator` value is at most `1`. -/
theorem goodCodewordIndicator_le_one (W : α → PMF β) (n : ℕ) (thresh : ℝ) {M : ℕ}
    (c : Fin M → α) (m : Fin M) :
    goodCodewordIndicator W n thresh c m ≤ 1 := by
  classical
  rw [goodCodewordIndicator_def]
  split_ifs <;> norm_num

/-- The number $\Phi(\mathcal{C})$ of codewords in codebook `c : Fin M → α` whose ML error
exponent strictly exceeds `thresh`. -/
noncomputable def goodCodewordCount (W : α → PMF β) (n : ℕ) (thresh : ℝ) {M : ℕ}
    (c : Fin M → α) : ℕ :=
  (@Finset.filter (Fin M) (fun m ↦ (thresh : WithTop ℝ) < errExponent n (mlErrProb W c m))
    (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding of `goodCodewordCount`. -/
theorem goodCodewordCount_def (W : α → PMF β) (n : ℕ) (thresh : ℝ) {M : ℕ} (c : Fin M → α) :
    goodCodewordCount W n thresh c =
      (@Finset.filter (Fin M) (fun m ↦ (thresh : WithTop ℝ) < errExponent n (mlErrProb W c m))
        (Classical.decPred _) Finset.univ).card :=
  rfl

/-- The number of good codewords does not exceed the total codebook size `M`. -/
theorem goodCodewordCount_le (W : α → PMF β) (n : ℕ) (thresh : ℝ) {M : ℕ} (c : Fin M → α) :
    goodCodewordCount W n thresh c ≤ M := by
  rw [goodCodewordCount_def]
  exact (Finset.card_le_univ _).trans_eq (Finset.card_fin M)

/-- Real cast of `goodCodewordCount` equals the sum of `goodCodewordIndicator`. -/
theorem cast_goodCodewordCount_eq_sum (W : α → PMF β) (n : ℕ) (thresh : ℝ) {M : ℕ}
    (c : Fin M → α) :
    (goodCodewordCount W n thresh c : ℝ) = ∑ m : Fin M, goodCodewordIndicator W n thresh c m := by
  classical
  rw [goodCodewordCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [goodCodewordIndicator_def]
  split_ifs <;> simp

/-- The number $\Psi(\mathcal{C}) = M - \Phi(\mathcal{C})$ of bad codewords in codebook `c`
whose ML error exponent is at most `thresh`. -/
noncomputable def badCodewordCount (W : α → PMF β) (n : ℕ) (thresh : ℝ) {M : ℕ}
    (c : Fin M → α) : ℕ :=
  M - goodCodewordCount W n thresh c

/-- Definitional unfolding of `badCodewordCount`. -/
theorem badCodewordCount_def (W : α → PMF β) (n : ℕ) (thresh : ℝ) {M : ℕ} (c : Fin M → α) :
    badCodewordCount W n thresh c = M - goodCodewordCount W n thresh c :=
  rfl

/-- Good and bad codeword counts partition the codebook size `M`. -/
theorem goodCodewordCount_add_badCodewordCount (W : α → PMF β) (n : ℕ) (thresh : ℝ) {M : ℕ}
    (c : Fin M → α) :
    goodCodewordCount W n thresh c + badCodewordCount W n thresh c = M :=
  Nat.add_sub_of_le (goodCodewordCount_le W n thresh c)

/-- The number of bad codewords does not exceed the total codebook size `M`. -/
theorem badCodewordCount_le (W : α → PMF β) (n : ℕ) (thresh : ℝ) {M : ℕ} (c : Fin M → α) :
    badCodewordCount W n thresh c ≤ M :=
  Nat.sub_le M _

/-- The bad-codeword count equals the cardinality of the filtered finset of codewords whose ML
error exponent is at most `thresh`. -/
theorem badCodewordCount_eq_card_filter (W : α → PMF β) (n : ℕ) (thresh : ℝ) {M : ℕ}
    (c : Fin M → α) :
    badCodewordCount W n thresh c =
      (@Finset.filter (Fin M) (fun m ↦ errExponent n (mlErrProb W c m) ≤ (thresh : WithTop ℝ))
        (Classical.decPred _) Finset.univ).card := by
  classical
  rw [badCodewordCount_def, goodCodewordCount_def]
  have hpart := @Finset.card_filter_add_card_filter_not _ (Finset.univ : Finset (Fin M))
    (fun m ↦ (thresh : WithTop ℝ) < errExponent n (mlErrProb W c m))
    (Classical.decPred _) (Classical.decPred _)
  rw [Finset.card_fin] at hpart
  have hcongr :
      (@Finset.filter (Fin M) (fun m ↦ ¬ ((thresh : WithTop ℝ) < errExponent n (mlErrProb W c m)))
        (Classical.decPred _) Finset.univ).card =
      (@Finset.filter (Fin M) (fun m ↦ errExponent n (mlErrProb W c m) ≤ (thresh : WithTop ℝ))
        (Classical.decPred _) Finset.univ).card := by
    congr 1
    ext m
    simp [not_lt]
  rw [hcongr] at hpart
  omega

/-- The number of good codewords under an arbitrary decoder `g : β → Fin M`. -/
noncomputable def decoderGoodCodewordCount (W : α → PMF β) (n : ℕ) (thresh : ℝ) {M : ℕ}
    (c : Fin M → α) (g : β → Fin M) : ℕ :=
  (@Finset.filter (Fin M) (fun m ↦ (thresh : WithTop ℝ) < errExponent n (decoderErrProb W c g m))
    (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding of `decoderGoodCodewordCount`. -/
theorem decoderGoodCodewordCount_def (W : α → PMF β) (n : ℕ) (thresh : ℝ) {M : ℕ}
    (c : Fin M → α) (g : β → Fin M) :
    decoderGoodCodewordCount W n thresh c g =
      (@Finset.filter (Fin M)
        (fun m ↦ (thresh : WithTop ℝ) < errExponent n (decoderErrProb W c g m))
        (Classical.decPred _) Finset.univ).card :=
  rfl

/-- The number of good codewords under any decoder `g` does not exceed `M`. -/
theorem decoderGoodCodewordCount_le (W : α → PMF β) (n : ℕ) (thresh : ℝ) {M : ℕ}
    (c : Fin M → α) (g : β → Fin M) :
    decoderGoodCodewordCount W n thresh c g ≤ M := by
  rw [decoderGoodCodewordCount_def]
  exact (Finset.card_le_univ _).trans_eq (Finset.card_fin M)

/-- For any maximum-likelihood decoder `g`, the pessimistic `goodCodewordCount` is at most
`decoderGoodCodewordCount W n thresh c g`. -/
theorem goodCodewordCount_le_decoderGoodCodewordCount {W : α → PMF β} {M : ℕ} {c : Fin M → α}
    {g : β → Fin M} (hg : IsMLDecoder W c g) (n : ℕ) (thresh : ℝ) :
    goodCodewordCount W n thresh c ≤ decoderGoodCodewordCount W n thresh c g := by
  classical
  rw [goodCodewordCount_def, decoderGoodCodewordCount_def]
  refine Finset.card_le_card fun m hm ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
  exact lt_of_lt_of_le hm (errExponent_antitone n (hg.decoderErrProb_le_mlErrProb m))

end CodewordCounts

/-! ### $n$-shot discrete memoryless channel -/

section DMC

/-- The $n$-shot discrete memoryless channel $W^{\otimes n}$ sending `x : Fin n → α` to the
product probability mass function `PMF.pi fun i ↦ W (x i)`. -/
noncomputable def dmcBlockChannel {α β : Type*} (W : α → PMF β) (n : ℕ) :
    (Fin n → α) → PMF (Fin n → β) :=
  fun x ↦ PMF.pi fun i ↦ W (x i)

/-- Definitional unfolding of `dmcBlockChannel`. -/
theorem dmcBlockChannel_def {α β : Type*} (W : α → PMF β) (n : ℕ) :
    dmcBlockChannel W n = fun x ↦ PMF.pi fun i ↦ W (x i) :=
  rfl

/-- Evaluating `dmcBlockChannel W n x` as a `PMF` product. -/
theorem dmcBlockChannel_eq_pi {α β : Type*} (W : α → PMF β) (n : ℕ) (x : Fin n → α) :
    dmcBlockChannel W n x = PMF.pi fun i ↦ W (x i) :=
  rfl

/-- Pointwise transition probability of the $n$-shot discrete memoryless channel. -/
@[simp, grind =]
theorem dmcBlockChannel_apply {α β : Type*} (W : α → PMF β) (n : ℕ)
    (x : Fin n → α) (y : Fin n → β) :
    dmcBlockChannel W n x y = ∏ i : Fin n, W (x i) (y i) := by
  rw [dmcBlockChannel_eq_pi, PMF.pi_apply]

private lemma sqrt_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.sqrt_mul (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Product factorization of the Bhattacharyya coefficient of the $n$-shot DMC:
$Z_n(\boldsymbol{x}, \boldsymbol{x}') = \prod_{i=1}^n Z(x_i, x_i')$. -/
theorem bhattacharyyaCoeff_dmcBlockChannel {α β : Type*} [Fintype β] (W : α → PMF β) (n : ℕ)
    (x x' : Fin n → α) :
    bhattacharyyaCoeff (dmcBlockChannel W n) x x' =
      ∏ i : Fin n, bhattacharyyaCoeff W (x i) (x' i) := by
  rw [bhattacharyyaCoeff_def]
  have hterm : ∀ y : Fin n → β,
      Real.sqrt ((dmcBlockChannel W n x y).toReal * (dmcBlockChannel W n x' y).toReal) =
        ∏ i : Fin n, Real.sqrt ((W (x i) (y i)).toReal * (W (x' i) (y i)).toReal) := fun y ↦ by
    rw [dmcBlockChannel_apply, dmcBlockChannel_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      ← Finset.prod_mul_distrib]
    exact sqrt_prod_nonneg Finset.univ _ fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun (i : Fin n) (yi : β) ↦
    Real.sqrt ((W (x i) yi).toReal * (W (x' i) yi).toReal)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [bhattacharyyaCoeff_def]

/-- On `Fin n → ZMod 2`, the uniform distribution `PMF.uniformFintype` coincides with the $n$-fold
product of `PMF.uniformFintype (ZMod 2)`. -/
theorem pmfUniform_pi_zmod2 (n : ℕ) :
    PMF.uniformFintype (Fin n → ZMod 2) = PMF.pi fun _ : Fin n ↦ PMF.uniformFintype (ZMod 2) :=
  pmfUniformFintype_pi

end DMC

/-! ### Concrete strictly pairwise-independent and i.i.d. codebook ensembles -/

section CodebookEnsembles

/-- Inner product over $\mathbb{F}_2$ with the binary expansion of `m + 1`:
$\langle \mathrm{bits}(m + 1), v \rangle \in \mathbb{Z}/2\mathbb{Z}$. -/
def subsetXorBit (k m : ℕ) (v : Fin k → ZMod 2) : ZMod 2 :=
  ∑ j : Fin k, if Nat.testBit (m + 1) j.1 then v j else 0

/-- Definitional unfolding of `subsetXorBit`. -/
theorem subsetXorBit_def (k m : ℕ) (v : Fin k → ZMod 2) :
    subsetXorBit k m v = ∑ j : Fin k, if Nat.testBit (m + 1) j.1 then v j else 0 :=
  rfl

private theorem subsetXorBit_add (k m : ℕ) (u v : Fin k → ZMod 2) :
    subsetXorBit k m (u + v) = subsetXorBit k m u + subsetXorBit k m v := by
  simp only [subsetXorBit_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

private theorem subsetXorBit_zero (k m : ℕ) : subsetXorBit k m 0 = 0 := by
  simp [subsetXorBit_def]

private theorem subsetXorBit_pi_single (k m : ℕ) (j₀ : Fin k) (z : ZMod 2) :
    subsetXorBit k m (Pi.single j₀ z) = if Nat.testBit (m + 1) j₀.1 then z else 0 := by
  rw [subsetXorBit_def, Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hj
    exact (hj (Finset.mem_univ j₀)).elim

private theorem exists_testBit_true_of_lt_two_pow {k x : ℕ} (hx0 : x ≠ 0) (hx : x < 2 ^ k) :
    ∃ j : Fin k, Nat.testBit x j.1 = true := by
  by_contra! h
  have hall : ∀ i : ℕ, Nat.testBit x i = false := fun i ↦ by
    by_cases hi : i < k
    · exact Bool.eq_false_iff.mpr (h ⟨i, hi⟩)
    · exact Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (le_of_not_gt hi)))
  exact hx0 (Nat.zero_of_testBit_eq_false hall)

private theorem exists_testBit_ne_of_ne_of_lt_two_pow {k a b : ℕ} (hab : a ≠ b)
    (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    ∃ j : Fin k, Nat.testBit a j.1 ≠ Nat.testBit b j.1 := by
  by_contra! h
  have hall : ∀ i : ℕ, Nat.testBit a i = Nat.testBit b i := fun i ↦ by
    by_cases hi : i < k
    · exact h ⟨i, hi⟩
    · have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (le_of_not_gt hi)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha hpow),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb hpow)]
  exact hab (Nat.eq_of_testBit_eq hall)

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem subsetXorBit_surjective {k m : ℕ} (hm : m + 1 < 2 ^ k) :
    Function.Surjective (subsetXorBit k m) := by
  obtain ⟨j₀, hj₀⟩ := exists_testBit_true_of_lt_two_pow (Nat.succ_ne_zero m) hm
  intro z
  refine ⟨Pi.single j₀ z, ?_⟩
  rw [subsetXorBit_pi_single, hj₀, ite_eq_left rfl]

private theorem subsetXorBit_pair_surjective {k m₁ m₂ : ℕ} (hne : m₁ ≠ m₂)
    (hm₁ : m₁ + 1 < 2 ^ k) (hm₂ : m₂ + 1 < 2 ^ k) :
    Function.Surjective (fun v : Fin k → ZMod 2 ↦ (subsetXorBit k m₁ v, subsetXorBit k m₂ v)) := by
  have h12 : m₁ + 1 ≠ m₂ + 1 := by omega
  obtain ⟨j₀, hj₀⟩ := exists_testBit_ne_of_ne_of_lt_two_pow h12 hm₁ hm₂
  have hex_e : ∃ e₁₀ e₀₁ : Fin k → ZMod 2,
      (subsetXorBit k m₁ e₁₀, subsetXorBit k m₂ e₁₀) = (1, 0) ∧
      (subsetXorBit k m₁ e₀₁, subsetXorBit k m₂ e₀₁) = (0, 1) := by
    cases h1 : Nat.testBit (m₁ + 1) j₀.1 <;> cases h2 : Nat.testBit (m₂ + 1) j₀.1
    · exact (hj₀ (h1.trans h2.symm)).elim
    · obtain ⟨j₁, hj₁⟩ := exists_testBit_true_of_lt_two_pow (Nat.succ_ne_zero m₁) hm₁
      by_cases h21 : Nat.testBit (m₂ + 1) j₁.1
      · refine ⟨Pi.single j₁ 1 + Pi.single j₀ 1, Pi.single j₀ 1, ?_, ?_⟩
        · ext <;> simp [subsetXorBit_add, subsetXorBit_pi_single, h1, h2, hj₁, h21, zmod2_add_self]
        · ext <;> simp [subsetXorBit_pi_single, h1, h2]
      · refine ⟨Pi.single j₁ 1, Pi.single j₀ 1, ?_, ?_⟩
        · ext <;> simp [subsetXorBit_pi_single, hj₁, h21]
        · ext <;> simp [subsetXorBit_pi_single, h1, h2]
    · obtain ⟨j₁, hj₁⟩ := exists_testBit_true_of_lt_two_pow (Nat.succ_ne_zero m₂) hm₂
      by_cases h11 : Nat.testBit (m₁ + 1) j₁.1
      · refine ⟨Pi.single j₀ 1, Pi.single j₁ 1 + Pi.single j₀ 1, ?_, ?_⟩
        · ext <;> simp [subsetXorBit_pi_single, h1, h2]
        · ext <;> simp [subsetXorBit_add, subsetXorBit_pi_single, h1, h2, hj₁, h11, zmod2_add_self]
      · refine ⟨Pi.single j₀ 1, Pi.single j₁ 1, ?_, ?_⟩
        · ext <;> simp [subsetXorBit_pi_single, h1, h2]
        · ext <;> simp [subsetXorBit_pi_single, hj₁, h11]
    · exact (hj₀ (h1.trans h2.symm)).elim
  obtain ⟨e₁₀, e₀₁, he₁₀, he₀₁⟩ := hex_e
  intro ⟨z₁, z₂⟩
  have h10_1 : subsetXorBit k m₁ e₁₀ = 1 := congrArg Prod.fst he₁₀
  have h10_2 : subsetXorBit k m₂ e₁₀ = 0 := congrArg Prod.snd he₁₀
  have h01_1 : subsetXorBit k m₁ e₀₁ = 0 := congrArg Prod.fst he₀₁
  have h01_2 : subsetXorBit k m₂ e₀₁ = 1 := congrArg Prod.snd he₀₁
  fin_cases z₁ <;> fin_cases z₂
  · exact ⟨0, by simp [subsetXorBit_zero]; rfl⟩
  · exact ⟨e₀₁, by simp [h01_1, h01_2]; rfl⟩
  · exact ⟨e₁₀, by simp [h10_1, h10_2]; rfl⟩
  · exact ⟨e₁₀ + e₀₁, by simp [subsetXorBit_add, h10_1, h10_2, h01_1, h01_2]; rfl⟩

/-- The binary subset-XOR random codebook family of `M` codewords of length `n` driven by
`k`-bit seeds `ω : Fin n → Fin k → ZMod 2`. -/
def subsetXorCodebook (k M n : ℕ) (m : Fin M) (ω : Fin n → Fin k → ZMod 2)
    (i : Fin n) : ZMod 2 :=
  subsetXorBit k m.1 (ω i)

/-- Definitional unfolding of `subsetXorCodebook`. -/
theorem subsetXorCodebook_def (k M n : ℕ) (m : Fin M) :
    subsetXorCodebook k M n m = fun ω i ↦ subsetXorBit k m.1 (ω i) :=
  rfl

/-- Pointwise coordinate evaluation of `subsetXorCodebook`. -/
@[simp, grind =]
theorem subsetXorCodebook_apply (k M n : ℕ) (m : Fin M) (ω : Fin n → Fin k → ZMod 2)
    (i : Fin n) :
    subsetXorCodebook k M n m ω i = subsetXorBit k m.1 (ω i) :=
  rfl

/-- The uniform probability measure on the seed space `Fin n → Fin k → ZMod 2` for
`subsetXorCodebook`. -/
noncomputable def subsetXorMeasure (k n : ℕ) : Measure (Fin n → Fin k → ZMod 2) :=
  (PMF.uniformFintype (Fin n → Fin k → ZMod 2)).toMeasure

/-- Definitional unfolding of `subsetXorMeasure`. -/
theorem subsetXorMeasure_def (k n : ℕ) :
    subsetXorMeasure k n = (PMF.uniformFintype (Fin n → Fin k → ZMod 2)).toMeasure :=
  rfl

/-- `subsetXorMeasure k n` is a probability measure. -/
instance instIsProbabilityMeasureSubsetXorMeasure (k n : ℕ) :
    IsProbabilityMeasure (subsetXorMeasure k n) := by
  rw [subsetXorMeasure_def]
  infer_instance

/-- Every codeword map `subsetXorCodebook k M n m` is measurable. -/
theorem subsetXorCodebook_measurable (k M n : ℕ) (m : Fin M) :
    Measurable (subsetXorCodebook k M n m) :=
  Measurable.of_discrete

private def subsetXorHom (k M n : ℕ) (m : Fin M) :
    (Fin n → Fin k → ZMod 2) →+ (Fin n → ZMod 2) where
  toFun := subsetXorCodebook k M n m
  map_zero' := by ext i; simp [subsetXorBit_zero]
  map_add' ω₁ ω₂ := by ext i; simp [subsetXorBit_add]

private def subsetXorPairHom (k M n : ℕ) (m₁ m₂ : Fin M) :
    (Fin n → Fin k → ZMod 2) →+ (Fin n → ZMod 2) × (Fin n → ZMod 2) where
  toFun ω := (subsetXorCodebook k M n m₁ ω, subsetXorCodebook k M n m₂ ω)
  map_zero' := by ext i <;> simp [subsetXorBit_zero]
  map_add' ω₁ ω₂ := by ext i <;> simp [subsetXorBit_add]

/-- When `M < 2 ^ k`, each codeword `subsetXorCodebook k M n m` is uniformly distributed on
`Fin n → ZMod 2` under `subsetXorMeasure k n`. -/
theorem subsetXorMeasure_map_codebook {k M n : ℕ} (hM : M < 2 ^ k) (m : Fin M) :
    (subsetXorMeasure k n).map (subsetXorCodebook k M n m) =
      (PMF.uniformFintype (Fin n → ZMod 2)).toMeasure := by
  have hm : m.1 + 1 < 2 ^ k := lt_of_le_of_lt m.2 hM
  have hsurj : Function.Surjective (subsetXorHom k M n m) := fun y ↦ by
    have hcoord : ∀ i : Fin n, ∃ v : Fin k → ZMod 2, subsetXorBit k m.1 v = y i :=
      fun i ↦ subsetXorBit_surjective hm (y i)
    choose ω hω using hcoord
    exact ⟨ω, funext hω⟩
  simpa [subsetXorMeasure_def, subsetXorHom] using
    pmfMap_uniformFintype_of_surjective_addMonoidHom (subsetXorHom k M n m) hsurj

/-- When `M < 2 ^ k`, the codewords of `subsetXorCodebook k M n` are pairwise independent under
`subsetXorMeasure k n`. -/
theorem subsetXorCodebook_pairwise_indepFun {k M n : ℕ} (hM : M < 2 ^ k) :
    Pairwise fun m₁ m₂ : Fin M ↦ IndepFun
      (subsetXorCodebook k M n m₁) (subsetXorCodebook k M n m₂) (subsetXorMeasure k n) := by
  intro m₁ m₂ hne
  have hm₁ : m₁.1 + 1 < 2 ^ k := lt_of_le_of_lt m₁.2 hM
  have hm₂ : m₂.1 + 1 < 2 ^ k := lt_of_le_of_lt m₂.2 hM
  have hne' : m₁.1 ≠ m₂.1 := Fin.val_ne_of_ne hne
  have hsurj : Function.Surjective (subsetXorPairHom k M n m₁ m₂) := fun ⟨y₁, y₂⟩ ↦ by
    have hcoord : ∀ i : Fin n, ∃ v : Fin k → ZMod 2,
        (subsetXorBit k m₁.1 v, subsetXorBit k m₂.1 v) = (y₁ i, y₂ i) :=
      fun i ↦ subsetXorBit_pair_surjective hne' hm₁ hm₂ (y₁ i, y₂ i)
    choose ω hω using hcoord
    exact ⟨ω, Prod.ext (funext fun i ↦ congrArg Prod.fst (hω i))
      (funext fun i ↦ congrArg Prod.snd (hω i))⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map
    (subsetXorCodebook_measurable k M n m₁).aemeasurable
    (subsetXorCodebook_measurable k M n m₂).aemeasurable]
  rw [subsetXorMeasure_map_codebook hM m₁, subsetXorMeasure_map_codebook hM m₂,
    pmfUniformFintype_prod]
  simpa [subsetXorMeasure_def, subsetXorPairHom] using
    pmfMap_uniformFintype_of_surjective_addMonoidHom (subsetXorPairHom k M n m₁ m₂) hsurj

/-- When `M < 2 ^ k`, `subsetXorCodebook k M n` is $2$-tuplewise independent under
`subsetXorMeasure k n`. -/
theorem isTuplewiseIndepFun_two_subsetXorCodebook {k M n : ℕ} (hM : M < 2 ^ k) :
    IsTuplewiseIndepFun 2 (subsetXorCodebook k M n) (subsetXorMeasure k n) :=
  isTuplewiseIndepFun_two_iff.mpr (subsetXorCodebook_pairwise_indepFun hM)

/-- When `3 ≤ M`, `1 ≤ n`, and `M < 2 ^ k`, `subsetXorCodebook k M n` is not mutually independent
under `subsetXorMeasure k n` because the first three codewords satisfy $X_0 + X_1 = X_2$. -/
theorem not_iIndepFun_subsetXorCodebook {k M n : ℕ} (h3 : 3 ≤ M) (hn : 1 ≤ n) (hM : M < 2 ^ k) :
    ¬ iIndepFun (subsetXorCodebook k M n) (subsetXorMeasure k n) := by
  intro hind
  let m₀ : Fin M := ⟨0, by omega⟩
  let m₁ : Fin M := ⟨1, by omega⟩
  let m₂ : Fin M := ⟨2, by omega⟩
  have hsum : ∀ ω : Fin n → Fin k → ZMod 2,
      subsetXorCodebook k M n m₀ ω + subsetXorCodebook k M n m₁ ω =
        subsetXorCodebook k M n m₂ ω := fun ω ↦ by
    ext i
    simp only [Pi.add_apply, subsetXorCodebook_apply, subsetXorBit_def, m₀, m₁, m₂]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbit : ∀ idx : ℕ,
        (if Nat.testBit 1 idx then ω i j else 0) +
          (if Nat.testBit 2 idx then ω i j else 0) =
        if Nat.testBit 3 idx then ω i j else 0 := fun idx ↦ by
      rcases idx with _ | _ | idx' <;> simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 4 ≤ 2 ^ (idx' + 2) := by
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (idx' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hdiv : ∀ a < 4, a / 2 ^ (idx' + 2) = 0 := fun a ha ↦ Nat.div_eq_of_lt (by omega)
      simp [hdiv 1 (by omega), hdiv 2 (by omega), hdiv 3 (by omega)]
    exact hbit j.1
  let target : Fin M → Fin n → ZMod 2 := fun m _ ↦ if m = m₂ then 1 else 0
  let S : Finset (Fin M) := {m₀, m₁, m₂}
  have hm02 : m₀ ≠ m₂ := by simp [m₀, m₂, Fin.ext_iff]
  have hm12 : m₁ ≠ m₂ := by simp [m₁, m₂, Fin.ext_iff]
  have heq := hind.measure_inter_preimage_eq_mul S (sets := fun m ↦ {target m})
    fun _ _ ↦ measurableSet_singleton _
  have hempty : (⋂ m ∈ S, subsetXorCodebook k M n m ⁻¹' {target m}) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false]
    intro hω
    have h0 := hω m₀ (by simp [S])
    have h1 := hω m₁ (by simp [S])
    have h2 := hω m₂ (by simp [S])
    have hsum_ω := hsum ω
    rw [h0, h1, h2] at hsum_ω
    have hcoord := congrFun hsum_ω ⟨0, hn⟩
    simp [target, hm02, hm12] at hcoord
  have hsingle : ∀ m : Fin M,
      subsetXorMeasure k n (subsetXorCodebook k M n m ⁻¹' {target m}) =
        (Fintype.card (Fin n → ZMod 2) : ℝ≥0∞)⁻¹ := fun m ↦ by
    rw [← Measure.map_apply (subsetXorCodebook_measurable k M n m) (measurableSet_singleton _),
      subsetXorMeasure_map_codebook hM m,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply]
  rw [hempty, measure_empty] at heq
  have hprod_ne : ∏ m ∈ S, subsetXorMeasure k n (subsetXorCodebook k M n m ⁻¹' {target m}) ≠ 0 := by
    rw [Finset.prod_congr rfl fun m _ ↦ hsingle m]
    exact Finset.prod_ne_zero_iff.mpr fun m _ ↦
      ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  exact hprod_ne heq.symm

/-- The i.i.d. uniform codebook ensemble measure on `Fin M → α` for a finite nonempty alphabet
`α`. -/
noncomputable def iidUniformCodebookMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] (M : ℕ) : Measure (Fin M → α) :=
  (PMF.pi fun _ : Fin M ↦ PMF.uniformFintype α).toMeasure

/-- Definitional unfolding of `iidUniformCodebookMeasure`. -/
theorem iidUniformCodebookMeasure_def (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] (M : ℕ) :
    iidUniformCodebookMeasure α M =
      (PMF.pi fun _ : Fin M ↦ PMF.uniformFintype α).toMeasure :=
  rfl

/-- `iidUniformCodebookMeasure α M` is a probability measure. -/
instance instIsProbabilityMeasureIidUniformCodebookMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] (M : ℕ) : IsProbabilityMeasure (iidUniformCodebookMeasure α M) := by
  rw [iidUniformCodebookMeasure_def]
  infer_instance

/-- Each codeword coordinate under `iidUniformCodebookMeasure α M` pushes forward to the uniform
measure `(PMF.uniformFintype α).toMeasure`. -/
theorem iidUniformCodebook_eval_map (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α]
    (M : ℕ) (m : Fin M) :
    (iidUniformCodebookMeasure α M).map (fun c : Fin M → α ↦ c m) =
      (PMF.uniformFintype α).toMeasure := by
  rw [iidUniformCodebookMeasure_def, pmfToMeasure_pi]
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin M ↦ (PMF.uniformFintype α).toMeasure)
    m).map_eq

/-- All `M` codewords of `iidUniformCodebookMeasure α M` are mutually independent. -/
theorem iidUniformCodebook_iIndepFun (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α]
    (M : ℕ) :
    iIndepFun (fun (m : Fin M) (c : Fin M → α) ↦ c m) (iidUniformCodebookMeasure α M) := by
  rw [iidUniformCodebookMeasure_def, pmfToMeasure_pi]
  exact iIndepFun_pi (μ := fun _ : Fin M ↦ (PMF.uniformFintype α).toMeasure)
    fun _ ↦ aemeasurable_id

/-- All `M` codewords of `iidUniformCodebookMeasure α M` are pairwise independent. -/
theorem iidUniformCodebook_pairwise_indepFun (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] (M : ℕ) :
    Pairwise fun m₁ m₂ : Fin M ↦
      IndepFun (fun c : Fin M → α ↦ c m₁) (fun c : Fin M → α ↦ c m₂)
        (iidUniformCodebookMeasure α M) :=
  fun _ _ hne ↦ (iidUniformCodebook_iIndepFun α M).indepFun hne

end CodebookEnsembles

end Papers.arxiv_2307_12162

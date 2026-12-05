module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Battarbee, Delaram Kahrobaei,
   Ludovic Perret, Siamak F. Shahandashti, "SPDH-Sign: towards Efficient, Post-quantum
   Group-based Signatures", arXiv:2304.12900, https://arxiv.org/abs/2304.12900. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2304_12900.QuantumPrimitives
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact-Uniformity Kuperberg Quantum Sieve — Core Stage (Section 4.1)

This module constructs the operational quantum-classical phase-qubit primitives and the
single-stage exact-uniformity rejection sieve used in Kuperberg's subexponential quantum algorithm
for the Abelian Hidden Shift Problem on `ZMod (d * m)` (`d ∈ {1, 2}`), grounded directly in the
Hilbert-space unitaries of `QuantumPrimitives`.

Every quantum operation (`prepareQubitPMF`, `cnotStepPMF`, `measureXPMF`, `measureYPMF`,
`quantumPairStep`, `quantumStage`) depends **only** on the oracle pair `(f₀, f₁)` and live qubit
vectors—never on the hidden shift `s`. Under `HidesShift f₀ f₁ s`, the invariant `IsPhaseQubit`
is preserved across all operations and decouples quantum global phases from classical labels.

## Main definitions

* `Papers.arxiv_2304_12900.coinPMF`: clamped Bernoulli PMF on `Bool`.
* `Papers.arxiv_2304_12900.QubitItem`, `Papers.arxiv_2304_12900.IsPhaseQubit`: classical
  frequency label paired with a single-qubit state, and phase-qubit validity.
* `Papers.arxiv_2304_12900.prepareQubitPMF`, `Papers.arxiv_2304_12900.cnotStepPMF`,
  `Papers.arxiv_2304_12900.measureXPMF`, `Papers.arxiv_2304_12900.measureYPMF`: Born-rule
  operational semantics for oracle preparation, CNOT combination, and `X`/`Y`-basis measurements.
* `Papers.arxiv_2304_12900.bucketPairs`, `Papers.arxiv_2304_12900.takeFirstM'`: deterministic
  same-bucket pairing and prefix extraction.
* `Papers.arxiv_2304_12900.encodeLabel`, `Papers.arxiv_2304_12900.decodeLabel`: canonical
  `(ZMod d × Fin W) ↔ ZMod (d * m)` label encoding.
* `Papers.arxiv_2304_12900.quantumStage`, `Papers.arxiv_2304_12900.classicalStage`: one-stage
  quantum rejection sieve and its classical label shadow.

## Main results

* `Papers.arxiv_2304_12900.prepareQubitPMF_support_isPhaseQubit`,
  `Papers.arxiv_2304_12900.prepareQubitPMF_map_fst`: exact uniform preparation and phase-qubit
  validity.
* `Papers.arxiv_2304_12900.cnotStepPMF_support_isPhaseQubit`,
  `Papers.arxiv_2304_12900.cnotStepPMF_map_fst`: exact `1 / 2` CNOT combination law.
* `Papers.arxiv_2304_12900.measureXPMF_of_isPhaseQubit`,
  `Papers.arxiv_2304_12900.measureYPMF_of_isPhaseQubit`,
  `Papers.arxiv_2304_12900.measureXPMF_half_of_isPhaseQubit`: exact `X`/`Y` Born measurement laws.
* `Papers.arxiv_2304_12900.classicalPairStep_uniform`,
  `Papers.arxiv_2304_12900.quantumStage_commutes`: exact rejection-sampling cancellation and
  quantum-classical commutation.
-/

public section

namespace Papers.arxiv_2304_12900

open Finset Cslib.Quantum Cslib.Probability
open scoped NNReal ENNReal

/-! ### Clamped Bernoulli Coin PMF -/

/-- Bernoulli distribution on `Bool` returning `true` with probability `min 1 (max 0 p)` and
`false` with probability `1 - min 1 (max 0 p)`. -/
noncomputable def coinPMF (p : ℝ) : PMF Bool :=
  let q : ℝ := min 1 (max 0 p)
  PMF.ofFintype (fun b => if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
    rw [Fintype.sum_bool]
    have h0 : 0 ≤ q := le_min zero_le_one (le_max_left 0 p)
    have h1 : 0 ≤ 1 - q := sub_nonneg.mpr (min_le_left 1 (max 0 p))
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add h0 h1, add_sub_cancel,
      ENNReal.ofReal_one])

theorem coinPMF_true {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    coinPMF p true = ENNReal.ofReal p := by
  simp [coinPMF, max_eq_right h0, min_eq_right h1]

theorem coinPMF_false {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    coinPMF p false = ENNReal.ofReal (1 - p) := by
  simp [coinPMF, max_eq_right h0, min_eq_right h1]

theorem coinPMF_half : coinPMF (1 / 2) = PMF.uniformOfFintype Bool := by
  refine PMF.ext fun b => ?_
  rw [PMF.uniformOfFintype_apply, Fintype.card_bool]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  cases b
  · rw [coinPMF_false (by norm_num) (by norm_num)]
    have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [this, hhalf]; simp
  · rw [coinPMF_true (by norm_num) (by norm_num), hhalf]; simp

/-! ### Phase-Qubit Register and Born-Rule Operational Primitives -/

/-- A single-qubit Hilbert-space state vector. -/
abbrev QubitState : Type := EuclideanSpace ℂ Bool

/-- A labeled quantum register item: classical frequency `k : ZMod n` paired with a qubit state. -/
abbrev QubitItem (n : ℕ) : Type := ZMod n × QubitState

/-- Validity invariant: `ψ` equals `phaseQubit n s k` up to a unit-modulus global phase `u`. -/
def IsPhaseQubit (n : ℕ) (s k : ZMod n) (ψ : QubitState) : Prop :=
  ∃ u : ℂ, ‖u‖ = 1 ∧ ψ = u • phaseQubit n s k

theorem IsPhaseQubit.norm_eq_one {n : ℕ} {s k : ZMod n} {ψ : QubitState}
    (h : IsPhaseQubit n s k ψ) : ‖ψ‖ = 1 := by
  rcases h with ⟨u, hu, rfl⟩
  rw [norm_smul, hu, norm_phaseQubit, mul_one]

/-- Computational-basis Born-rule measurement PMF of a single qubit. -/
noncomputable def measureBoolPMF (ψ : QubitState) : PMF Bool :=
  coinPMF (‖ψ.ofLp true‖ ^ 2)

theorem measureBoolPMF_true_of_norm_one {ψ : QubitState} (hψ : ‖ψ‖ = 1) :
    measureBoolPMF ψ true = ENNReal.ofReal (‖ψ.ofLp true‖ ^ 2) := by
  have hsum : ‖ψ.ofLp true‖ ^ 2 + ‖ψ.ofLp false‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq ψ
    rw [hψ, one_pow, Fintype.sum_bool] at h
    exact h.symm
  have hle : ‖ψ.ofLp true‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖ψ.ofLp false‖]
  exact coinPMF_true (sq_nonneg _) hle

theorem measureBoolPMF_false_of_norm_one {ψ : QubitState} (hψ : ‖ψ‖ = 1) :
    measureBoolPMF ψ false = ENNReal.ofReal (‖ψ.ofLp false‖ ^ 2) := by
  have hsum : ‖ψ.ofLp true‖ ^ 2 + ‖ψ.ofLp false‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq ψ
    rw [hψ, one_pow, Fintype.sum_bool] at h
    exact h.symm
  have hle : ‖ψ.ofLp true‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖ψ.ofLp false‖]
  have hsub : 1 - ‖ψ.ofLp true‖ ^ 2 = ‖ψ.ofLp false‖ ^ 2 := by linarith
  rw [measureBoolPMF, coinPMF_false (sq_nonneg _) hle, hsub]

/-- Born-rule measurement of a qubit in the `X` (Hadamard) basis. -/
noncomputable def measureXPMF (ψ : QubitState) : PMF Bool :=
  measureBoolPMF (hadamardUnitary ψ)

/-- Born-rule measurement of a qubit in the `Y` basis. -/
noncomputable def measureYPMF (ψ : QubitState) : PMF Bool :=
  measureBoolPMF (yBasisUnitary ψ)

/-- Reference `X`-basis outcome distribution for `phaseQubit n s k`. -/
noncomputable def xMeasLaw (n : ℕ) (s k : ZMod n) : PMF Bool :=
  measureXPMF (phaseQubit n s k)

/-- Reference `Y`-basis outcome distribution for `phaseQubit n s k`. -/
noncomputable def yMeasLaw (n : ℕ) (s k : ZMod n) : PMF Bool :=
  measureYPMF (phaseQubit n s k)

theorem measureXPMF_of_isPhaseQubit {n : ℕ} {s k : ZMod n} {ψ : QubitState}
    (h : IsPhaseQubit n s k ψ) : measureXPMF ψ = xMeasLaw n s k := by
  rcases h with ⟨u, hu, rfl⟩
  have h1 : ‖hadamardUnitary (u • phaseQubit n s k)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_smul, hu, norm_phaseQubit, mul_one]
  have h2 : ‖hadamardUnitary (phaseQubit n s k)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_phaseQubit]
  refine PMF.ext fun b => ?_
  have hfalse : measureXPMF (u • phaseQubit n s k) false = xMeasLaw n s k false := by
    rw [measureXPMF, xMeasLaw, measureXPMF, measureBoolPMF_false_of_norm_one h1,
      measureBoolPMF_false_of_norm_one h2, hadamard_phaseQubit_prob_false s k hu]
    have h0 := hadamard_phaseQubit_prob_false s k (u := 1) norm_one
    rw [one_smul] at h0
    rw [h0]
  cases b
  · exact hfalse
  · have ha := PMF.apply_true_add_apply_false (measureXPMF (u • phaseQubit n s k))
    have hb := PMF.apply_true_add_apply_false (xMeasLaw n s k)
    have hne : xMeasLaw n s k false ≠ ⊤ := PMF.apply_ne_top _ _
    rw [hfalse] at ha
    exact (ENNReal.add_left_inj hne).mp (ha.trans hb.symm)

theorem measureYPMF_of_isPhaseQubit {n : ℕ} {s k : ZMod n} {ψ : QubitState}
    (h : IsPhaseQubit n s k ψ) : measureYPMF ψ = yMeasLaw n s k := by
  rcases h with ⟨u, hu, rfl⟩
  have h1 : ‖yBasisUnitary (u • phaseQubit n s k)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_smul, hu, norm_phaseQubit, mul_one]
  have h2 : ‖yBasisUnitary (phaseQubit n s k)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_phaseQubit]
  refine PMF.ext fun b => ?_
  have hfalse : measureYPMF (u • phaseQubit n s k) false = yMeasLaw n s k false := by
    rw [measureYPMF, yMeasLaw, measureYPMF, measureBoolPMF_false_of_norm_one h1,
      measureBoolPMF_false_of_norm_one h2, yBasis_phaseQubit_prob_false s k hu]
    have h0 := yBasis_phaseQubit_prob_false s k (u := 1) norm_one
    rw [one_smul] at h0
    rw [h0]
  cases b
  · exact hfalse
  · have ha := PMF.apply_true_add_apply_false (measureYPMF (u • phaseQubit n s k))
    have hb := PMF.apply_true_add_apply_false (yMeasLaw n s k)
    have hne : yMeasLaw n s k false ≠ ⊤ := PMF.apply_ne_top _ _
    rw [hfalse] at ha
    exact (ENNReal.add_left_inj hne).mp (ha.trans hb.symm)

theorem xMeasLaw_false_toReal {n : ℕ} (s k : ZMod n) :
    (xMeasLaw n s k false).toReal =
      (1 + Real.cos (2 * Real.pi * ((k * s).val : ℝ) / n)) / 2 := by
  have hnorm : ‖hadamardUnitary (phaseQubit n s k)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_phaseQubit]
  rw [xMeasLaw, measureXPMF, measureBoolPMF_false_of_norm_one hnorm,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  have h0 := hadamard_phaseQubit_prob_false s k (u := 1) norm_one
  simpa only [one_smul] using h0

theorem yMeasLaw_false_toReal {n : ℕ} (s k : ZMod n) :
    (yMeasLaw n s k false).toReal =
      (1 + Real.sin (2 * Real.pi * ((k * s).val : ℝ) / n)) / 2 := by
  have hnorm : ‖yBasisUnitary (phaseQubit n s k)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_phaseQubit]
  rw [yMeasLaw, measureYPMF, measureBoolPMF_false_of_norm_one hnorm,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  have h0 := yBasis_phaseQubit_prob_false s k (u := 1) norm_one
  simpa only [one_smul] using h0

theorem measureXPMF_half_of_isPhaseQubit {m : ℕ} (hm : 0 < m) (s : ZMod (2 * m))
    {ψ : QubitState} (h : IsPhaseQubit (2 * m) s (m : ZMod (2 * m)) ψ) :
    measureXPMF ψ = PMF.pure (decide (s.val % 2 = 1)) := by
  rcases h with ⟨u, hu, rfl⟩
  have hnorm : ‖hadamardUnitary (u • phaseQubit (2 * m) s (m : ZMod (2 * m)))‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_smul, hu, norm_phaseQubit, mul_one]
  have hex := hadamard_phaseQubit_half_exact hm s hu
  have hprob : measureXPMF (u • phaseQubit (2 * m) s (m : ZMod (2 * m)))
      (decide (s.val % 2 = 1)) = 1 := by
    cases hb : decide (s.val % 2 = 1) with
    | false =>
      rw [hb] at hex
      rw [measureXPMF, measureBoolPMF_false_of_norm_one hnorm, hex, ENNReal.ofReal_one]
    | true =>
      rw [hb] at hex
      rw [measureXPMF, measureBoolPMF_true_of_norm_one hnorm, hex, ENNReal.ofReal_one]
  refine PMF.ext fun b => ?_
  rw [PMF.pure_apply]
  by_cases hbe : b = decide (s.val % 2 = 1)
  · simp [hbe, hprob]
  · simp only [hbe, ↓reduceIte]
    have hadd := PMF.apply_true_add_apply_false
      (measureXPMF (u • phaseQubit (2 * m) s (m : ZMod (2 * m))))
    cases hb : decide (s.val % 2 = 1) <;> cases b <;> simp_all

/-- Post-measurement normalized qubit state after measuring `(k, opt)` in `preparedState f₀ f₁`.
Depends only on `(f₀, f₁)`. -/
noncomputable def postMeasQubit {n : ℕ} [NeZero n] {S : Type*} [Fintype S] [DecidableEq S]
    (f₀ f₁ : ZMod n → S) (k : ZMod n) (opt : Option S) : QubitState :=
  let p : ℝ := ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k, opt)‖ ^ 2
  (((Real.sqrt p)⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 fun b => (preparedState f₀ f₁).ofLp (b, k, opt)

/-- Exact Born-rule preparation of one labeled phase qubit from 1 coherent query to `(f₀, f₁)`. -/
noncomputable def prepareQubitPMF {n : ℕ} [NeZero n] {S : Type*} [Fintype S] [DecidableEq S]
    (f₀ f₁ : ZMod n → S) : PMF (QubitItem n) :=
  (PMF.ofFintype
    (fun p : ZMod n × Option S =>
      ENNReal.ofReal (∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, p.1, p.2)‖ ^ 2))
    (by
      have hnonneg : ∀ p : ZMod n × Option S,
          0 ≤ ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, p.1, p.2)‖ ^ 2 :=
        fun _ => sum_nonneg fun _ _ => sq_nonneg _
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => hnonneg p)]
      have hsum : (∑ p : ZMod n × Option S,
          ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, p.1, p.2)‖ ^ 2) = 1 := by
        have h := EuclideanSpace.norm_sq_eq (preparedState f₀ f₁)
        rw [norm_preparedState, one_pow, Fintype.sum_prod_type] at h
        rw [sum_comm]
        exact h.symm
      rw [hsum, ENNReal.ofReal_one])).map
    (fun p => (p.1, postMeasQubit f₀ f₁ p.1 p.2))

theorem prepareQubitPMF_support_isPhaseQubit {n : ℕ} [NeZero n] {S : Type*} [Fintype S]
    [DecidableEq S] {f₀ f₁ : ZMod n → S} {s : ZMod n} (H : HidesShift f₀ f₁ s)
    {x : QubitItem n} (hx : x ∈ (prepareQubitPMF f₀ f₁).support) :
    IsPhaseQubit n s x.1 x.2 := by
  classical
  rw [prepareQubitPMF, PMF.mem_support_map_iff] at hx
  rcases hx with ⟨⟨k, opt⟩, hsupp, rfl⟩
  rw [PMF.mem_support_iff, PMF.ofFintype_apply] at hsupp
  have hpos : 0 < ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k, opt)‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k, opt)‖ ^ 2 = 0 :=
      le_antisymm hle (sum_nonneg fun _ _ => sq_nonneg _)
    exact hsupp (by rw [h0, ENNReal.ofReal_zero])
  have hfiber_mem : ∀ (k' a₀ : ZMod n),
      ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k', some (f₀ a₀))‖ ^ 2 = ((n : ℝ) ^ 2)⁻¹ := by
    intro k' a₀
    have h1 : ∀ b : Bool,
        ‖(preparedState f₀ f₁).ofLp (b, k', some (f₀ a₀))‖ ^ 2 =
          ((n : ℝ) ^ 2)⁻¹ * ‖(phaseQubit n s k').ofLp b‖ ^ 2 := fun b => by
      rw [preparedState_apply_of_mem H k' a₀ b, norm_mul, norm_mul, norm_omega, mul_one,
        norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    simp_rw [h1, ← mul_sum]
    have hnorm : ∑ b : Bool, ‖(phaseQubit n s k').ofLp b‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_phaseQubit, one_pow]
    rw [hnorm, mul_one]
  cases opt with
  | none =>
    exfalso
    -- Total mass of `some` outcomes is already `1`, forcing every `none` fiber to vanish.
    have hsome_one : (∑ k' : ZMod n, ∑ y : S, ∑ b : Bool,
        ‖(preparedState f₀ f₁).ofLp (b, k', some y)‖ ^ 2) = 1 := by
      have hper_k : ∀ k' : ZMod n,
          (∑ y : S, ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k', some y)‖ ^ 2) = (n : ℝ)⁻¹ := by
        intro k'
        have him : (∑ y : S, ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k', some y)‖ ^ 2) =
            ∑ y ∈ univ.image f₀, ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k', some y)‖ ^ 2 := by
          symm
          refine sum_subset (subset_univ _) fun y _ hy => ?_
          have hnot : ¬ ∃ a₀ : ZMod n, f₀ a₀ = y := by
            rintro ⟨a₀, rfl⟩
            exact hy (mem_image.mpr ⟨a₀, mem_univ a₀, rfl⟩)
          simp [preparedState_apply_of_not_mem H _ k' hnot]
        rw [him, sum_image (fun a _ b _ hab => H.injective_fst hab)]
        simp_rw [hfiber_mem k', sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
        field_simp [hn]
      simp_rw [hper_k, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))
    have htot : (∑ k' : ZMod n, ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k', none)‖ ^ 2) +
        (∑ k' : ZMod n, ∑ y : S, ∑ b : Bool,
          ‖(preparedState f₀ f₁).ofLp (b, k', some y)‖ ^ 2) = 1 := by
      have h := EuclideanSpace.norm_sq_eq (preparedState f₀ f₁)
      rw [norm_preparedState, one_pow, Fintype.sum_prod_type] at h
      simp_rw [Fintype.sum_prod_type, Fintype.sum_option] at h
      rw [← sum_add_distrib]
      calc ∑ k' : ZMod n, ((∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k', none)‖ ^ 2) +
              ∑ y : S, ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k', some y)‖ ^ 2)
          = ∑ b : Bool, ∑ k' : ZMod n,
              (‖(preparedState f₀ f₁).ofLp (b, k', none)‖ ^ 2 +
                ∑ y : S, ‖(preparedState f₀ f₁).ofLp (b, k', some y)‖ ^ 2) := by
            simp_rw [sum_comm (s := (univ : Finset S)), ← sum_add_distrib]
            exact sum_comm
        _ = 1 := h.symm
    have hnone_zero : (∑ k' : ZMod n, ∑ b : Bool,
        ‖(preparedState f₀ f₁).ofLp (b, k', none)‖ ^ 2) = 0 := by linarith
    have hk_le : (∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k, none)‖ ^ 2) ≤
        ∑ k' : ZMod n, ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k', none)‖ ^ 2 :=
      single_le_sum (f := fun k' : ZMod n =>
          ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k', none)‖ ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ k)
    linarith
  | some y =>
    have hy : ∃ a₀ : ZMod n, f₀ a₀ = y := by
      by_contra hnot
      have h0 : ∀ b : Bool, (preparedState f₀ f₁).ofLp (b, k, some y) = 0 :=
        fun b => preparedState_apply_of_not_mem H b k hnot
      simp [h0] at hpos
    rcases hy with ⟨a₀, rfl⟩
    refine ⟨omega n (k * a₀), norm_omega n (k * a₀), ?_⟩
    have hp := hfiber_mem k a₀
    have hsqrt : (Real.sqrt (((n : ℝ) ^ 2)⁻¹))⁻¹ = (n : ℝ) := by
      rw [Real.sqrt_inv, Real.sqrt_sq (Nat.cast_nonneg n), inv_inv]
    ext b
    simp only [postMeasQubit, hp, hsqrt, PiLp.smul_apply, smul_eq_mul,
      preparedState_apply_of_mem H k a₀ b]
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    push_cast
    field_simp [hn]

theorem prepareQubitPMF_map_fst {n : ℕ} [NeZero n] {S : Type*} [Fintype S] [DecidableEq S]
    {f₀ f₁ : ZMod n → S} {s : ZMod n} (H : HidesShift f₀ f₁ s) :
    (prepareQubitPMF f₀ f₁).map Prod.fst = PMF.uniformOfFintype (ZMod n) := by
  classical
  refine PMF.ext fun k => ?_
  rw [prepareQubitPMF, PMF.map_comp, PMF.map_apply, PMF.uniformOfFintype_apply, ZMod.card]
  rw [tsum_fintype, Fintype.sum_prod_type]
  simp only [Function.comp_apply, PMF.ofFintype_apply]
  have hinner : ∀ a : ZMod n,
      (∑ opt : Option S, if k = a then
        ENNReal.ofReal (∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, a, opt)‖ ^ 2) else 0) =
      if k = a then
        ENNReal.ofReal (∑ opt : Option S, ∑ b : Bool,
          ‖(preparedState f₀ f₁).ofLp (b, a, opt)‖ ^ 2) else 0 := by
    intro a
    split_ifs
    · rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
    · simp
  simp_rw [hinner]
  rw [sum_eq_single k]
  · simp only [↓reduceIte]
    have hfreq := preparedState_freqProb H k
    have hsum : (∑ opt : Option S, ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k, opt)‖ ^ 2) =
        measureProb (preparedState f₀ f₁)
          (univ.filter fun p : Bool × ZMod n × Option S => p.2.1 = k) := by
      rw [measureProb, sum_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      calc ∑ opt : Option S, ∑ b : Bool, ‖(preparedState f₀ f₁).ofLp (b, k, opt)‖ ^ 2
          = ∑ b : Bool, ∑ opt : Option S, ‖(preparedState f₀ f₁).ofLp (b, k, opt)‖ ^ 2 :=
              sum_comm
        _ = ∑ b : Bool, ∑ a : ZMod n, ∑ opt : Option S,
              if a = k then ‖(preparedState f₀ f₁).ofLp (b, a, opt)‖ ^ 2 else 0 := by
              refine sum_congr rfl fun b _ => ?_
              rw [sum_eq_single k]
              · simp
              · intro a _ hak; simp [hak]
              · intro hk; exact absurd (mem_univ k) hk
    rw [hsum, hfreq, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos n)),
      ENNReal.ofReal_natCast]
  · intro a _ hak; simp [hak.symm]
  · intro hk; exact absurd (mem_univ k) hk

/-- Post-measurement normalized control qubit after CNOT and outcome `true` on target qubit. -/
noncomputable def cnotPostTrue (ψ₁ ψ₂ : QubitState) : QubitState :=
  let Φ := cnotUnitary (qubitTensor ψ₁ ψ₂)
  let p : ℝ := measureProb Φ (univ.filter fun q : Bool × Bool => q.2 = true)
  (((Real.sqrt p)⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 fun b => Φ.ofLp (b, true)

/-- Exact Born-rule CNOT combination of two labeled qubits: measures the second qubit, returning
`some (k₁ - k₂, ψ')` on outcome `true` and `none` on outcome `false`. Depends only on `(x₁, x₂)`.
-/
noncomputable def cnotStepPMF {n : ℕ} (x₁ x₂ : QubitItem n) : PMF (Option (QubitItem n)) :=
  let Φ := cnotUnitary (qubitTensor x₁.2 x₂.2)
  let p : ℝ := measureProb Φ (univ.filter fun q : Bool × Bool => q.2 = true)
  (coinPMF p).map fun b => if b then some (x₁.1 - x₂.1, cnotPostTrue x₁.2 x₂.2) else none

theorem cnotStepPMF_support_isPhaseQubit {n : ℕ} [NeZero n] {s : ZMod n}
    {x₁ x₂ : QubitItem n} (h₁ : IsPhaseQubit n s x₁.1 x₁.2) (h₂ : IsPhaseQubit n s x₂.1 x₂.2)
    {y : QubitItem n} (hy : some y ∈ (cnotStepPMF x₁ x₂).support) :
    y.1 = x₁.1 - x₂.1 ∧ IsPhaseQubit n s (x₁.1 - x₂.1) y.2 := by
  rcases h₁ with ⟨u₁, hu₁, hx₁⟩
  rcases h₂ with ⟨u₂, hu₂, hx₂⟩
  rw [cnotStepPMF, PMF.mem_support_map_iff] at hy
  rcases hy with ⟨b, _, hb⟩
  cases b
  · simp at hb
  · simp only [↓reduceIte, Option.some.injEq] at hb
    subst hb
    refine ⟨rfl, ⟨u₁ * u₂ * omega n (x₂.1 * s), ?_, ?_⟩⟩
    · rw [norm_mul, norm_mul, hu₁, hu₂, norm_omega, mul_one, mul_one]
    · ext c
      simp only [cnotPostTrue, hx₁, hx₂, cnot_phaseQubit_prob_true s x₁.1 x₂.1 hu₁ hu₂,
        PiLp.smul_apply, smul_eq_mul, cnot_phaseQubit_post_true]
      have hsqrt : (Real.sqrt (1 / 2 : ℝ))⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
        rw [one_div, Real.sqrt_inv, inv_inv, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos)]
      have hsqrtC : (((Real.sqrt (1 / 2 : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast hsqrt
      calc (((Real.sqrt (1 / 2 : ℝ))⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (u₁ * u₂ * omega n (x₂.1 * s) * (phaseQubit n s (x₁.1 - x₂.1)).ofLp c))
          = ((((Real.sqrt (1 / 2 : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
              (u₁ * u₂ * omega n (x₂.1 * s) * (phaseQubit n s (x₁.1 - x₂.1)).ofLp c) := by ring
        _ = u₁ * u₂ * omega n (x₂.1 * s) * (phaseQubit n s (x₁.1 - x₂.1)).ofLp c := by
              rw [hsqrtC, one_mul]

theorem cnotStepPMF_map_fst {n : ℕ} [NeZero n] {s : ZMod n}
    {x₁ x₂ : QubitItem n} (h₁ : IsPhaseQubit n s x₁.1 x₁.2) (h₂ : IsPhaseQubit n s x₂.1 x₂.2) :
    (cnotStepPMF x₁ x₂).map (Option.map Prod.fst) =
      (PMF.uniformOfFintype Bool).map (fun b => if b then some (x₁.1 - x₂.1) else none) := by
  rcases h₁ with ⟨u₁, hu₁, hx₁⟩
  rcases h₂ with ⟨u₂, hu₂, hx₂⟩
  have hprob : measureProb (cnotUnitary (qubitTensor x₁.2 x₂.2))
      (univ.filter fun q : Bool × Bool => q.2 = true) = 1 / 2 := by
    rw [hx₁, hx₂]
    exact cnot_phaseQubit_prob_true s x₁.1 x₂.1 hu₁ hu₂
  rw [cnotStepPMF, PMF.map_comp, hprob, coinPMF_half]
  congr 1
  ext b
  cases b <;> rfl

/-! ### Deterministic Bucket Pairing and Prefix Extraction -/

/-- Pair consecutive elements of a list: `[a, b, c, d, e] ↦ [(a, b), (c, d)]`. -/
def pairList {α : Type*} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: pairList rest
  | _ => []

private theorem pairList_length_mul_two_add_one {α : Type*} :
    ∀ l : List α, l.length ≤ 2 * (pairList l).length + 1
  | [] => by simp [pairList]
  | [_] => by simp [pairList]
  | _ :: _ :: rest => by
    have ih := pairList_length_mul_two_add_one rest
    simp only [pairList, List.length_cons] at ih ⊢
    omega

private theorem pairList_flatMap_sublist {α : Type*} :
    ∀ l : List α, ((pairList l).flatMap fun p => [p.1, p.2]).Sublist l
  | [] => List.Sublist.slnil
  | [a] => List.nil_sublist [a]
  | a :: b :: rest => by
    simp only [pairList, List.flatMap_cons, List.cons_append, List.nil_append]
    exact List.Sublist.cons_cons a (List.Sublist.cons_cons b (pairList_flatMap_sublist rest))

private theorem pairList_mem {α : Type*} :
    ∀ {l : List α} {p : α × α}, p ∈ pairList l → p.1 ∈ l ∧ p.2 ∈ l
  | [], _, h => by simp [pairList] at h
  | [_], _, h => by simp [pairList] at h
  | a :: b :: rest, p, h => by
    simp only [pairList, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem a List.mem_cons_self⟩
    · have ⟨h1, h2⟩ := pairList_mem hrest
      exact ⟨List.mem_cons_of_mem a (List.mem_cons_of_mem b h1),
        List.mem_cons_of_mem a (List.mem_cons_of_mem b h2)⟩

/-- All indices in `Fin M` falling in bucket `b : Fin B`. -/
def bucketList {M B : ℕ} (bk : Fin M → Option (Fin B)) (b : Fin B) : List (Fin M) :=
  (List.finRange M).filter fun i => decide (bk i = some b)

/-- Concatenation of consecutive pairs within every bucket `b : Fin B`. -/
def allBucketPairs {M B : ℕ} (bk : Fin M → Option (Fin B)) : List (Fin M × Fin M) :=
  (List.finRange B).flatMap fun b => pairList (bucketList bk b)

/-- Deterministic selection of `P` disjoint same-bucket pairs from bucket assignments `bk`,
returning `none` when fewer than `P` pairs exist. -/
def bucketPairs {M B P : ℕ} (bk : Fin M → Option (Fin B)) : Option (Fin P → Fin M × Fin M) :=
  if h : P ≤ (allBucketPairs bk).length then
    some fun t => (allBucketPairs bk)[t.val]'(lt_of_lt_of_le t.isLt h)
  else none

private theorem allBucketPairs_flatMap_nodup {M B : ℕ} (bk : Fin M → Option (Fin B)) :
    ((allBucketPairs bk).flatMap fun p => [p.1, p.2]).Nodup := by
  dsimp only [allBucketPairs]
  rw [List.flatMap_assoc, List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro b _
    have hsub := pairList_flatMap_sublist (bucketList bk b)
    exact hsub.nodup ((List.nodup_finRange M).filter _)
  · refine (List.nodup_finRange B).imp_of_mem fun {b₁ b₂} _ _ hne x hx₁ hx₂ => ?_
    have h1 : x ∈ bucketList bk b₁ := (pairList_flatMap_sublist _).mem hx₁
    have h2 : x ∈ bucketList bk b₂ := (pairList_flatMap_sublist _).mem hx₂
    simp only [bucketList, List.mem_filter, decide_eq_true_eq] at h1 h2
    exact hne (Option.some.inj (h1.2.symm.trans h2.2))

private theorem flatMap_pair_length {α : Type*} (l : List (α × α)) :
    (l.flatMap fun p => [p.1, p.2]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]; omega

theorem bucketPairs_spec {M B P : ℕ} {bk : Fin M → Option (Fin B)}
    {ps : Fin P → Fin M × Fin M} (hps : bucketPairs bk = some ps) :
    (∀ t, ∃ b : Fin B, bk (ps t).1 = some b ∧ bk (ps t).2 = some b) ∧
    Function.Injective (fun u : Fin P × Bool => if u.2 then (ps u.1).2 else (ps u.1).1) := by
  rw [bucketPairs] at hps
  split_ifs at hps with hlen
  · injection hps with hps'
    subst hps'
    constructor
    · intro t
      have hmem : (allBucketPairs bk)[t.val]'(lt_of_lt_of_le t.isLt hlen) ∈ allBucketPairs bk :=
        List.getElem_mem _
      dsimp only [allBucketPairs] at hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨b, _, hpb⟩
      have ⟨h1, h2⟩ := pairList_mem hpb
      simp only [bucketList, List.mem_filter, decide_eq_true_eq] at h1 h2
      exact ⟨b, h1.2, h2.2⟩
    · have hnodup := allBucketPairs_flatMap_nodup bk
      have haux : ∀ (l : List (Fin M × Fin M)) (k : ℕ) (hk : k < l.length) (c : Bool),
          (l.flatMap fun p => [p.1, p.2])[2 * k + if c then 1 else 0]'(by
            rw [flatMap_pair_length]; cases c <;> simp <;> omega) =
            if c then l[k].2 else l[k].1 := by
        intro l
        induction l with
        | nil => intro k hk; simp at hk
        | cons p rest ih =>
          intro k hk c
          cases k with
          | zero => cases c <;> rfl
          | succ k' =>
            have hk' : k' < rest.length := by simp at hk; omega
            have hidx : 2 * (k' + 1) + (if c then 1 else 0) =
                (2 * k' + if c then 1 else 0) + 2 := by omega
            have hstep :
                ((p :: rest).flatMap fun q => [q.1, q.2])[2 * (k' + 1) + if c then 1 else 0]'(by
                  rw [flatMap_pair_length]; cases c <;> simp at hk ⊢ <;> omega) =
                (rest.flatMap fun q => [q.1, q.2])[2 * k' + if c then 1 else 0]'(by
                  rw [flatMap_pair_length]; cases c <;> simp <;> omega) := by
              simp only [List.flatMap_cons, List.cons_append, List.nil_append, hidx,
                List.getElem_cons_succ]
            rw [hstep, ih k' hk' c]
            rfl
      intro ⟨t₁, b₁⟩ ⟨t₂, b₂⟩ heq
      have hfl := List.nodup_iff_injective_getElem.mp hnodup
      have hi1 : 2 * t₁.val + (if b₁ then 1 else 0) <
          ((allBucketPairs bk).flatMap fun p => [p.1, p.2]).length := by
        rw [flatMap_pair_length]; cases b₁ <;> simp <;> omega
      have hi2 : 2 * t₂.val + (if b₂ then 1 else 0) <
          ((allBucketPairs bk).flatMap fun p => [p.1, p.2]).length := by
        rw [flatMap_pair_length]; cases b₂ <;> simp <;> omega
      have hidx_eq : 2 * t₁.val + (if b₁ then 1 else 0) = 2 * t₂.val + (if b₂ then 1 else 0) :=
        congrArg Fin.val (@hfl ⟨_, hi1⟩ ⟨_, hi2⟩ (by
          change ((allBucketPairs bk).flatMap fun p => [p.1, p.2])[
              2 * t₁.val + if b₁ then 1 else 0] =
            ((allBucketPairs bk).flatMap fun p => [p.1, p.2])[
              2 * t₂.val + if b₂ then 1 else 0]
          rw [haux _ t₁.val (lt_of_lt_of_le t₁.isLt hlen) b₁,
            haux _ t₂.val (lt_of_lt_of_le t₂.isLt hlen) b₂]
          exact heq))
      cases b₁ <;> cases b₂
      · exact Prod.ext (Fin.ext (by simp at hidx_eq; omega)) rfl
      · exfalso; simp at hidx_eq; omega
      · exfalso; simp at hidx_eq; omega
      · exact Prod.ext (Fin.ext (by simp at hidx_eq; omega)) rfl

theorem bucketPairs_isSome_of_card {M B P : ℕ} (bk : Fin M → Option (Fin B))
    (hcard : 2 * P + B ≤ (univ.filter fun i : Fin M => (bk i).isSome).card) :
    (bucketPairs (P := P) bk).isSome := by
  have hsum_len : (univ.filter fun i : Fin M => (bk i).isSome).card =
      ∑ b : Fin B, (bucketList bk b).length := by
    have hbl : ∀ b : Fin B, (bucketList bk b).length =
        (univ.filter fun i : Fin M => bk i = some b).card := by
      intro b
      rw [bucketList, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
      congr 1
      ext i
      simp
    simp_rw [hbl]
    rw [← card_biUnion]
    · congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, Option.isSome_iff_exists]
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [mem_filter] at hi₁ hi₂
      exact hne (Option.some.inj (hi₁.2.symm.trans hi₂.2))
  have hpair_len : (allBucketPairs bk).length =
      ∑ b : Fin B, (pairList (bucketList bk b)).length := by
    dsimp only [allBucketPairs]
    rw [List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange B)]
    have hto : (List.finRange B).toFinset = univ := by ext b; simp
    rw [hto]
  have hbound : ∑ b : Fin B, (bucketList bk b).length ≤
      2 * (allBucketPairs bk).length + B := by
    calc ∑ b : Fin B, (bucketList bk b).length
        ≤ ∑ b : Fin B, (2 * (pairList (bucketList bk b)).length + 1) :=
            sum_le_sum fun b _ => pairList_length_mul_two_add_one _
      _ = 2 * (∑ b : Fin B, (pairList (bucketList bk b)).length) + ∑ _b : Fin B, 1 := by
            rw [sum_add_distrib, ← mul_sum]
      _ = 2 * (allBucketPairs bk).length + B := by
            rw [hpair_len, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hP : P ≤ (allBucketPairs bk).length := by omega
  simp [bucketPairs, hP]

/-- Deterministically extract the first `M'` `some`-entries of `arr : Fin P → Option α`. -/
def takeFirstM' {α : Type*} {P : ℕ} (M' : ℕ) (arr : Fin P → Option α) :
    Option (Fin M' → α) :=
  let idxs : List (Fin P) := (List.finRange P).filter fun t => (arr t).isSome
  if h : M' ≤ idxs.length then
    some fun j =>
      let t := idxs[j.val]'(lt_of_lt_of_le j.isLt h)
      have hmem : t ∈ idxs := List.getElem_mem (lt_of_lt_of_le j.isLt h)
      have ht : (arr t).isSome := (List.mem_filter.mp hmem).2
      (arr t).get ht
  else none

theorem takeFirstM'_map {α β : Type*} {P : ℕ} (M' : ℕ) (f : α → β)
    (arr : Fin P → Option α) :
    Option.map (fun g j => f (g j)) (takeFirstM' M' arr) =
      takeFirstM' M' (fun t => (arr t).map f) := by
  simp only [takeFirstM', Option.isSome_map]
  split_ifs with h
  · simp only [Option.map_some, Option.some.injEq]
    funext j
    simp [Option.get_map]
  · rfl

/-! ### Label Encoding and Single-Stage Exact-Uniformity Rejection Sieve -/

/-- Exact classical rejection probability `(W' - W'') / (W' - d)` for `d < W'' ≤ W'`. -/
noncomputable def rejectProb (W' W'' d : ℕ) : ℝ :=
  if W'' ≤ W' ∧ d < W'' then ((W' - W'' : ℕ) : ℝ) / ((W' - d : ℕ) : ℝ) else 0

theorem rejectProb_nonneg (W' W'' d : ℕ) : 0 ≤ rejectProb W' W'' d := by
  dsimp only [rejectProb]; split_ifs <;> positivity

theorem rejectProb_le_one (W' W'' d : ℕ) : rejectProb W' W'' d ≤ 1 := by
  dsimp only [rejectProb]
  split_ifs with h
  · have hpos : (0 : ℝ) < ((W' - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_one hpos]
    exact_mod_cast Nat.sub_le_sub_left (le_of_lt h.2) W'
  · norm_num

/-- Encode `(q, r) ∈ ZMod d × Fin W` (`W ≤ m`) into `ZMod (d * m)` as `q.val * m + r.val`. -/
def encodeLabel (d m W : ℕ) (x : ZMod d × Fin W) : ZMod (d * m) :=
  ((x.1.val * m + x.2.val : ℕ) : ZMod (d * m))

/-- Explicit evaluation formula for `encodeLabel d m W x`. -/
theorem encodeLabel_apply (d m W : ℕ) (x : ZMod d × Fin W) :
    encodeLabel d m W x = ((x.1.val * m + x.2.val : ℕ) : ZMod (d * m)) := by
  rfl

/-- Decode `k : ZMod (d * m)` into `ZMod d × Fin W` when `k.val % m < W`. -/
def decodeLabel (d m W : ℕ) [NeZero W] (k : ZMod (d * m)) : ZMod d × Fin W :=
  ((k.val / m : ℕ), if h : k.val % m < W then ⟨k.val % m, h⟩ else ⟨0, NeZero.pos W⟩)

theorem encodeLabel_val {d m W : ℕ} [NeZero d] (hW : W ≤ m) (x : ZMod d × Fin W) :
    (encodeLabel d m W x).val = x.1.val * m + x.2.val := by
  have hlt : x.1.val * m + x.2.val < d * m := by
    have hq : x.1.val + 1 ≤ d := ZMod.val_lt x.1
    have hr : x.2.val < m := lt_of_lt_of_le x.2.isLt hW
    nlinarith
  have : NeZero (d * m) := ⟨by have := NeZero.pos d; omega⟩
  rw [encodeLabel, ZMod.val_natCast_of_lt hlt]

theorem decodeLabel_encodeLabel {d m W : ℕ} [NeZero d] [NeZero W] (hW : W ≤ m)
    (x : ZMod d × Fin W) : decodeLabel d m W (encodeLabel d m W x) = x := by
  have hm : 0 < m := lt_of_lt_of_le (NeZero.pos W) hW
  have hval := encodeLabel_val hW x
  have hdiv : (x.1.val * m + x.2.val) / m = x.1.val := by
    rw [mul_comm x.1.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt (lt_of_lt_of_le x.2.isLt hW),
      add_zero]
  have hmod : (x.1.val * m + x.2.val) % m = x.2.val := by
    rw [mul_comm x.1.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le x.2.isLt hW)]
  ext
  · simp [decodeLabel, hval, hdiv]
  · simp [decodeLabel, hval, hmod, x.2.isLt]

theorem encodeLabel_sub {d m W₁ W₂ : ℕ} [NeZero d]
    (x₁ x₂ : ZMod d × Fin W₁) (hle : x₂.2.val ≤ x₁.2.val) (hlt : x₁.2.val - x₂.2.val < W₂) :
    encodeLabel d m W₁ x₁ - encodeLabel d m W₁ x₂ =
      encodeLabel d m W₂ (x₁.1 - x₂.1, ⟨x₁.2.val - x₂.2.val, hlt⟩) := by
  simp only [encodeLabel]
  have hsub_r : (x₁.2.val : ZMod (d * m)) - (x₂.2.val : ZMod (d * m)) =
      ((x₁.2.val - x₂.2.val : ℕ) : ZMod (d * m)) := by
    rw [Nat.cast_sub hle]
  have hsub_q : ((x₁.1.val : ZMod (d * m)) - (x₂.1.val : ZMod (d * m))) * (m : ZMod (d * m)) =
      (((x₁.1 - x₂.1).val : ℕ) : ZMod (d * m)) * (m : ZMod (d * m)) := by
    have hcongr : ((x₁.1 - x₂.1).val : ℤ) ≡ (x₁.1.val : ℤ) - (x₂.1.val : ℤ) [ZMOD d] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      simp
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcongr.symm
    have hZ : (((x₁.1 - x₂.1).val : ℤ) * m) =
        (((x₁.1.val : ℤ) - (x₂.1.val : ℤ)) * m) + (d * m : ℤ) * k := by
      have : ((x₁.1 - x₂.1).val : ℤ) = (x₁.1.val : ℤ) - (x₂.1.val : ℤ) + d * k := by linarith
      rw [this]; ring
    have hC : ((((x₁.1 - x₂.1).val : ℤ) * m : ℤ) : ZMod (d * m)) =
        ((((x₁.1.val : ℤ) - (x₂.1.val : ℤ)) * m : ℤ) : ZMod (d * m)) := by
      rw [hZ]
      push_cast
      have hdm : ((d : ZMod (d * m)) * (m : ZMod (d * m))) = 0 := by
        rw [← Nat.cast_mul, ZMod.natCast_self]
      rw [hdm, zero_mul, add_zero]
    push_cast at hC
    exact hC.symm
  push_cast
  calc (x₁.1.val : ZMod (d * m)) * m + x₁.2.val - ((x₂.1.val : ZMod (d * m)) * m + x₂.2.val)
      = ((x₁.1.val : ZMod (d * m)) - x₂.1.val) * m + ((x₁.2.val : ZMod (d * m)) - x₂.2.val) := by
          ring
    _ = ((x₁.1 - x₂.1).val : ZMod (d * m)) * m + ((x₁.2.val - x₂.2.val : ℕ) : ZMod (d * m)) := by
          rw [hsub_q, hsub_r]

theorem encodeLabel_bijective (d m : ℕ) [NeZero d] [NeZero m] :
    Function.Bijective (encodeLabel d m m) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨decodeLabel d m m, ?_, ?_⟩
  · intro x; exact decodeLabel_encodeLabel le_rfl x
  · intro k
    have hm : 0 < m := NeZero.pos m
    have hd : 0 < d := NeZero.pos d
    have : NeZero (d * m) := ⟨by positivity⟩
    have hmod : k.val % m < m := Nat.mod_lt _ hm
    have hlt_k : k.val < d * m := ZMod.val_lt k
    have hdiv : k.val / m < d := (Nat.div_lt_iff_lt_mul hm).mpr hlt_k
    simp only [decodeLabel, hmod, ↓reduceDIte, encodeLabel, ZMod.val_natCast_of_lt hdiv]
    have heq : k.val / m * m + k.val % m = k.val := by
      rw [mul_comm]; exact Nat.div_add_mod k.val m
    rw [heq, ZMod.natCast_zmod_val]

/-- One quantum CNOT-plus-rejection pair step on `QubitItem (d * m)`. -/
noncomputable def quantumPairStep (d m W' W'' : ℕ) (x₁ x₂ : QubitItem (d * m)) :
    PMF (Option (QubitItem (d * m))) :=
  (cnotStepPMF x₁ x₂).bind fun opt =>
    match opt with
    | none => PMF.pure none
    | some y =>
      let r₁ := (x₁.1.val % m) % W'
      let r₂ := (x₂.1.val % m) % W'
      if r₂ ≤ r₁ ∧ r₁ - r₂ < W'' then
        (coinPMF (rejectProb W' W'' (r₁ - r₂))).map fun keep => if keep then some y else none
      else PMF.pure none

/-- Classical label shadow of `quantumPairStep` on `(ZMod d × Fin W')`. -/
noncomputable def classicalPairStep (d W' W'' : ℕ)
    (a₁ a₂ : ZMod d × Fin W') : PMF (Option (ZMod d × Fin W'')) :=
  (PMF.uniformOfFintype Bool).bind fun c =>
    if c then
      if h : a₂.2.val ≤ a₁.2.val ∧ a₁.2.val - a₂.2.val < W'' then
        (coinPMF (rejectProb W' W'' (a₁.2.val - a₂.2.val))).map
          fun keep => if keep then some (a₁.1 - a₂.1, ⟨a₁.2.val - a₂.2.val, h.2⟩) else none
      else PMF.pure none
    else PMF.pure none

/-- Exact per-pair survival probability `W'' * (W' - W'') / (2 * W'^2)` when `W'' = W' / 2`. -/
noncomputable def pairSurviveProb (W' : ℕ) : ℝ :=
  ((W' / 2 : ℕ) : ℝ) * ((W' - W' / 2 : ℕ) : ℝ) / (2 * (W' : ℝ) ^ 2)

theorem pairSurviveProb_ge {W' : ℕ} (hW' : 4 ≤ W') : (3 / 25 : ℝ) ≤ pairSurviveProb W' := by
  set k := W' / 2
  have hk : 2 ≤ k := by omega
  have hdiv : W' / 2 = k := rfl
  have hcase : W' = 2 * k ∨ W' = 2 * k + 1 := by omega
  rw [pairSurviveProb]
  have hpos : (0 : ℝ) < 2 * (W' : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ (by norm_num) hpos]
  rcases hcase with hW | hW
  · have hsub : W' - W' / 2 = k := by omega
    rw [hsub, hdiv, hW]
    push_cast
    nlinarith
  · have hsub : W' - W' / 2 = k + 1 := by omega
    rw [hsub, hdiv, hW]
    push_cast
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith

theorem classicalPairStep_uniform {d W' : ℕ} [NeZero d] [NeZero W'] (hW' : 4 ≤ W')
    (x : ZMod d × Fin (W' / 2)) :
    ((PMF.uniformOfFintype ((ZMod d × Fin W') × (ZMod d × Fin W'))).bind
      fun p => classicalPairStep d W' (W' / 2) p.1 p.2) (some x) =
    ENNReal.ofReal (pairSurviveProb W') *
      (Fintype.card (ZMod d × Fin (W' / 2)) : ℝ≥0∞)⁻¹ := by
  classical
  have : NeZero (W' / 2) := ⟨by omega⟩
  let W'' := W' / 2
  have hW''le : W'' ≤ W' := Nat.div_le_self W' 2
  rw [PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  rw [← mul_sum]
  have hpair_apply : ∀ (p : (ZMod d × Fin W') × (ZMod d × Fin W')),
      classicalPairStep d W' W'' p.1 p.2 (some x) =
      if p.1.1 - p.2.1 = x.1 ∧ p.2.2.val ≤ p.1.2.val ∧ p.1.2.val - p.2.2.val = x.2.val then
        (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (((W' - W'' : ℕ) : ℝ) / ((W' - x.2.val : ℕ) : ℝ))
      else 0 := by
    intro ⟨⟨q₁, r₁⟩, ⟨q₂, r₂⟩⟩
    rw [classicalPairStep, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      Bool.false_eq_true, ↓reduceIte, PMF.pure_apply, reduceCtorEq, mul_zero, add_zero]
    split_ifs with h1 h2 h3
    · rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      have heq : (q₁ - q₂, (⟨r₁.val - r₂.val, h1.2⟩ : Fin W'')) = x := by
        ext <;> simp [h2.1, h2.2.2]
      simp only [heq, ↓reduceIte, reduceCtorEq, add_zero]
      rw [coinPMF_true (rejectProb_nonneg _ _ _) (rejectProb_le_one _ _ _), h2.2.2, rejectProb]
      have hxlt : x.2.val < W'' := x.2.isLt
      simp only [hW''le, hxlt, and_self, ↓reduceIte]
    · rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      have hne : x ≠ (q₁ - q₂, (⟨r₁.val - r₂.val, h1.2⟩ : Fin W'')) := by
        intro heq
        apply h2
        refine ⟨(congrArg Prod.fst heq).symm, h1.1,
          (congrArg (fun z : ZMod d × Fin W'' => z.2.val) heq).symm⟩
      simp [hne]
    · exfalso; exact h1 ⟨h3.2.1, by rw [h3.2.2]; exact x.2.isLt⟩
    · rw [PMF.pure_apply]; simp
  have hsum_eq :
      ∑ p : (ZMod d × Fin W') × (ZMod d × Fin W'),
        classicalPairStep d W' (W' / 2) p.1 p.2 (some x) =
      ∑ p : (ZMod d × Fin W') × (ZMod d × Fin W'),
        if p.1.1 - p.2.1 = x.1 ∧ p.2.2.val ≤ p.1.2.val ∧ p.1.2.val - p.2.2.val = x.2.val then
          (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (((W' - W'' : ℕ) : ℝ) / ((W' - x.2.val : ℕ) : ℝ))
        else 0 :=
    Finset.sum_congr rfl fun p _ => hpair_apply p
  rw [hsum_eq, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have hcard :
      (univ.filter fun p : (ZMod d × Fin W') × (ZMod d × Fin W') =>
        p.1.1 - p.2.1 = x.1 ∧ p.2.2.val ≤ p.1.2.val ∧ p.1.2.val - p.2.2.val = x.2.val).card =
      d * (W' - x.2.val) := by
    let e : ZMod d × Fin (W' - x.2.val) ≃
        {p : (ZMod d × Fin W') × (ZMod d × Fin W') //
          p.1.1 - p.2.1 = x.1 ∧ p.2.2.val ≤ p.1.2.val ∧ p.1.2.val - p.2.2.val = x.2.val} :=
      { toFun := fun (q₂, r₂) =>
          ⟨((q₂ + x.1, ⟨r₂.val + x.2.val, by omega⟩), (q₂, ⟨r₂.val, by omega⟩)),
            by refine ⟨by ring, by dsimp only; omega, by dsimp only; omega⟩⟩
        invFun := fun ⟨⟨⟨_, _⟩, ⟨q₂, r₂⟩⟩, hp⟩ => (q₂, ⟨r₂.val, by dsimp only at hp; omega⟩)
        left_inv := fun (q₂, r₂) => by ext <;> rfl
        right_inv := fun ⟨⟨⟨q₁, r₁⟩, ⟨q₂, r₂⟩⟩, hp⟩ => by
          ext
          · dsimp only; rw [← hp.1]; ring
          · dsimp only at hp ⊢; omega
          · rfl
          · rfl }
    calc (univ.filter fun p : (ZMod d × Fin W') × (ZMod d × Fin W') =>
            p.1.1 - p.2.1 = x.1 ∧ p.2.2.val ≤ p.1.2.val ∧ p.1.2.val - p.2.2.val = x.2.val).card
        = Fintype.card {p : (ZMod d × Fin W') × (ZMod d × Fin W') //
            p.1.1 - p.2.1 = x.1 ∧ p.2.2.val ≤ p.1.2.val ∧ p.1.2.val - p.2.2.val = x.2.val} :=
          (Fintype.card_subtype _).symm
      _ = Fintype.card (ZMod d × Fin (W' - x.2.val)) := (Fintype.card_congr e).symm
      _ = d * (W' - x.2.val) := by rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  rw [hcard]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hW'R : (W' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hW''R : (W'' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsubR : ((W' - x.2.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL :
      (((d * W') * (d * W') : ℕ) : ℝ≥0∞)⁻¹ *
        ((d * (W' - x.2.val) : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (((W' - W'' : ℕ) : ℝ) / ((W' - x.2.val : ℕ) : ℝ))) =
      ENNReal.ofReal ((((d * (W' - x.2.val) : ℕ) : ℝ) / (((d * W') * (d * W') : ℕ) : ℝ)) *
        ((1 / 2 : ℝ) * (((W' - W'' : ℕ) : ℝ) / ((W' - x.2.val : ℕ) : ℝ)))) := by
    have h1 : ENNReal.ofReal (((d * (W' - x.2.val) : ℕ) : ℝ) / (((d * W') * (d * W') : ℕ) : ℝ)) =
        (((d * W') * (d * W') : ℕ) : ℝ≥0∞)⁻¹ * ((d * (W' - x.2.val) : ℕ) : ℝ≥0∞) := by
      have hpos : (0 : ℝ) < (((d * W') * (d * W') : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (NeZero.pos d) (by omega))
          (Nat.mul_pos (NeZero.pos d) (by omega)))
      rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
        div_eq_mul_inv, mul_comm]
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), h1, hhalf]
  rw [← mul_assoc, hL]
  have hR : ENNReal.ofReal (pairSurviveProb W') * ((d * W'' : ℕ) : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (pairSurviveProb W' / ((d * W'' : ℕ) : ℝ)) := by
    have hpos : (0 : ℝ) < ((d * W'' : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos d) (by omega))
    rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, div_eq_mul_inv]
  change _ = ENNReal.ofReal (pairSurviveProb W') * ((d * W'' : ℕ) : ℝ≥0∞)⁻¹
  rw [hR]
  congr 1
  rw [pairSurviveProb]
  push_cast
  field_simp [hd, hW'R, hW''R, hsubR]
  dsimp only [W'']; ring

/-- Bucket assignment helper: maps `r < B * W'` to `some ⟨r / W', _⟩` and `r ≥ B * W'` to `none`.
-/
def bucketOfNat (B W' r : ℕ) : Option (Fin B) :=
  if h : r < B * W' then
    some ⟨r / W', (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at h; omega)).mpr h⟩
  else none

/-- One full quantum sieve stage from `M` items of width `W` to `M'` items of width `W'' = (W/B)/2`.
-/
noncomputable def quantumStage (d m W B M P M' : ℕ)
    (arr : Fin M → QubitItem (d * m)) : PMF (Option (Fin M' → QubitItem (d * m))) :=
  let W' := W / B
  let W'' := W' / 2
  let bk : Fin M → Option (Fin B) := fun i => bucketOfNat B W' ((arr i).1.val % m)
  match bucketPairs (P := P) bk with
  | none => PMF.pure none
  | some ps =>
    (PMF.piFin fun t : Fin P => quantumPairStep d m W' W'' (arr (ps t).1) (arr (ps t).2)).map
      (takeFirstM' M')

/-- Classical label shadow of `quantumStage` on `Fin M → ZMod d × Fin W`. -/
noncomputable def classicalStage (d W B M P M' : ℕ)
    (v : Fin M → ZMod d × Fin W) : PMF (Option (Fin M' → ZMod d × Fin ((W / B) / 2))) :=
  let W' := W / B
  let W'' := W' / 2
  let bk : Fin M → Option (Fin B) := fun i => bucketOfNat B W' (v i).2.val
  match bucketPairs (P := P) bk with
  | none => PMF.pure none
  | some ps =>
    if hW' : 0 < W' then
      (PMF.piFin fun t : Fin P =>
        classicalPairStep d W' W''
          ((v (ps t).1).1, ⟨(v (ps t).1).2.val % W', Nat.mod_lt _ hW'⟩)
          ((v (ps t).2).1, ⟨(v (ps t).2).2.val % W', Nat.mod_lt _ hW'⟩)).map
        (takeFirstM' M')
    else PMF.pure none

theorem quantumStage_commutes {d m W B M P M' : ℕ} [NeZero d] [NeZero (d * m)]
    [NeZero ((W / B) / 2)] (hWm : W ≤ m) (hWB : 4 * B ≤ W) (hB : 0 < B)
    {s : ZMod (d * m)} {v : Fin M → ZMod d × Fin W} {arr : Fin M → QubitItem (d * m)}
    (harr : ∀ i, (arr i).1 = encodeLabel d m W (v i) ∧ IsPhaseQubit (d * m) s (arr i).1 (arr i).2) :
    (∀ out, some out ∈ (quantumStage d m W B M P M' arr).support →
      ∃ w : Fin M' → ZMod d × Fin ((W / B) / 2), ∀ j,
        (out j).1 = encodeLabel d m ((W / B) / 2) (w j) ∧
        IsPhaseQubit (d * m) s (out j).1 (out j).2) ∧
    (quantumStage d m W B M P M' arr).map
      (Option.map fun out j => decodeLabel d m ((W / B) / 2) (out j).1) =
    classicalStage d W B M P M' v := by
  have hW'ge : 4 ≤ W / B := (Nat.le_div_iff_mul_le hB).mpr hWB
  have hW'pos : 0 < W / B := by omega
  have hW''le : (W / B) / 2 ≤ m :=
    le_trans (Nat.div_le_self _ 2) (le_trans (Nat.div_le_self W B) hWm)
  have hmod_eq : ∀ i : Fin M, (arr i).1.val % m = (v i).2.val := fun i => by
    rw [(harr i).1, encodeLabel_val hWm, mul_comm _ m, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (v i).2.isLt hWm)]
  have hbk_eq : (fun i : Fin M => bucketOfNat B (W / B) ((arr i).1.val % m)) =
      (fun i : Fin M => bucketOfNat B (W / B) (v i).2.val) := by
    funext i; simp only [hmod_eq i]
  dsimp only [quantumStage, classicalStage]
  rw [hbk_eq]
  cases hbp : bucketPairs (P := P) (fun i => bucketOfNat B (W / B) (v i).2.val) with
  | none => simp
  | some ps =>
    have hps_same := (bucketPairs_spec hbp).1
    have hpair_comm : ∀ t : Fin P,
        (∀ y, some y ∈ (quantumPairStep d m (W / B) ((W / B) / 2)
            (arr (ps t).1) (arr (ps t).2)).support →
          ∃ z : ZMod d × Fin ((W / B) / 2),
            y.1 = encodeLabel d m ((W / B) / 2) z ∧ IsPhaseQubit (d * m) s y.1 y.2) ∧
        (quantumPairStep d m (W / B) ((W / B) / 2) (arr (ps t).1) (arr (ps t).2)).map
          (Option.map fun y => decodeLabel d m ((W / B) / 2) y.1) =
        classicalPairStep d (W / B) ((W / B) / 2)
          ((v (ps t).1).1, ⟨(v (ps t).1).2.val % (W / B), Nat.mod_lt _ hW'pos⟩)
          ((v (ps t).2).1, ⟨(v (ps t).2).2.val % (W / B), Nat.mod_lt _ hW'pos⟩) := by
      intro t
      obtain ⟨bt, hb1, hb2⟩ := hps_same t
      have hdiv1 : (v (ps t).1).2.val / (W / B) = bt.val := by
        dsimp only [bucketOfNat] at hb1
        split_ifs at hb1 with h1
        exact congrArg Fin.val (Option.some.inj hb1)
      have hdiv2 : (v (ps t).2).2.val / (W / B) = bt.val := by
        dsimp only [bucketOfNat] at hb2
        split_ifs at hb2 with h2
        exact congrArg Fin.val (Option.some.inj hb2)
      have hdiff_eq : (v (ps t).2).2.val % (W / B) ≤ (v (ps t).1).2.val % (W / B) →
          (v (ps t).2).2.val ≤ (v (ps t).1).2.val ∧
          (v (ps t).1).2.val - (v (ps t).2).2.val =
            (v (ps t).1).2.val % (W / B) - (v (ps t).2).2.val % (W / B) := by
        intro hle
        have hd1 := Nat.div_add_mod (v (ps t).1).2.val (W / B)
        have hd2 := Nat.div_add_mod (v (ps t).2).2.val (W / B)
        rw [hdiv1] at hd1; rw [hdiv2] at hd2
        omega
      constructor
      · intro y hy
        rw [quantumPairStep, PMF.mem_support_bind_iff] at hy
        rcases hy with ⟨opt, hopt, hy'⟩
        cases opt with
        | none => simp at hy'
        | some y₀ =>
          have hspec := cnotStepPMF_support_isPhaseQubit (harr (ps t).1).2 (harr (ps t).2).2 hopt
          simp only [hmod_eq] at hy'
          split_ifs at hy' with hr
          · rw [PMF.mem_support_map_iff] at hy'
            rcases hy' with ⟨keep, _, hkeep⟩
            cases keep
            · simp at hkeep
            · simp only [↓reduceIte, Option.some.injEq] at hkeep
              subst hkeep
              have ⟨hle, hsub⟩ := hdiff_eq hr.1
              refine ⟨((v (ps t).1).1 - (v (ps t).2).1, ⟨_, hr.2⟩), ?_, ?_⟩
              · rw [hspec.1, (harr (ps t).1).1, (harr (ps t).2).1,
                  encodeLabel_sub (v (ps t).1) (v (ps t).2) hle (by rw [hsub]; exact hr.2)]
                congr 2; ext; exact hsub
              · rw [← hspec.1] at hspec; exact hspec.2
          · simp at hy'
      · rw [quantumPairStep, PMF.map_bind]
        simp only [hmod_eq]
        have hcnot := cnotStepPMF_map_fst (harr (ps t).1).2 (harr (ps t).2).2
        have hbind_eq :
            (cnotStepPMF (arr (ps t).1) (arr (ps t).2)).bind (fun opt =>
              (match opt with
              | none => PMF.pure none
              | some y =>
                if (v (ps t).2).2.val % (W / B) ≤ (v (ps t).1).2.val % (W / B) ∧
                    (v (ps t).1).2.val % (W / B) - (v (ps t).2).2.val % (W / B) < (W / B) / 2 then
                  (coinPMF (rejectProb (W / B) ((W / B) / 2)
                    ((v (ps t).1).2.val % (W / B) - (v (ps t).2).2.val % (W / B)))).map
                    fun (keep : Bool) => if keep then some y else none
                else PMF.pure none).map (Option.map fun (y : QubitItem (d * m)) =>
                  decodeLabel d m ((W / B) / 2) y.1)) =
            ((cnotStepPMF (arr (ps t).1) (arr (ps t).2)).map (Option.map Prod.fst)).bind (fun o =>
              match o with
              | none => PMF.pure none
              | some k =>
                if (v (ps t).2).2.val % (W / B) ≤ (v (ps t).1).2.val % (W / B) ∧
                    (v (ps t).1).2.val % (W / B) - (v (ps t).2).2.val % (W / B) < (W / B) / 2 then
                  (coinPMF (rejectProb (W / B) ((W / B) / 2)
                    ((v (ps t).1).2.val % (W / B) - (v (ps t).2).2.val % (W / B)))).map
                    fun (keep : Bool) =>
                      if keep then some (decodeLabel d m ((W / B) / 2) k) else none
                else PMF.pure none) := by
          rw [PMF.bind_map]
          congr 1; funext opt
          cases opt with
          | none => simp
          | some y =>
            split_ifs
            · rw [PMF.map_comp]; congr 1; funext keep; cases keep <;> rfl
            · simp
        rw [hbind_eq, hcnot, PMF.bind_map, classicalPairStep]
        congr 1; funext c
        cases c with
        | false => rfl
        | true =>
          simp only [↓reduceIte, Function.comp_apply]
          split_ifs with hr
          · have ⟨hle, hsub⟩ := hdiff_eq hr.1
            have hdec : decodeLabel d m ((W / B) / 2) ((arr (ps t).1).1 - (arr (ps t).2).1) =
                ((v (ps t).1).1 - (v (ps t).2).1,
                  ⟨(v (ps t).1).2.val % (W / B) - (v (ps t).2).2.val % (W / B), hr.2⟩) := by
              rw [(harr (ps t).1).1, (harr (ps t).2).1,
                encodeLabel_sub (v (ps t).1) (v (ps t).2) hle (by rw [hsub]; exact hr.2),
                decodeLabel_encodeLabel hW''le]
              congr 1; ext; exact hsub
            rw [hdec]
          · rfl
    constructor
    · intro out hout
      rw [PMF.mem_support_map_iff] at hout
      rcases hout with ⟨ys, hys, hout_eq⟩
      rw [PMF.mem_support_piFin_iff] at hys
      rw [takeFirstM'] at hout_eq
      split_ifs at hout_eq with hlen
      injection hout_eq with hout'
      subst hout'
      have hch : ∀ j : Fin M', ∃ z : ZMod d × Fin ((W / B) / 2),
          let idxs := (List.finRange P).filter fun t => (ys t).isSome
          let idx := idxs[j.val]'(lt_of_lt_of_le j.isLt hlen)
          let hmem : idx ∈ idxs := List.getElem_mem (lt_of_lt_of_le j.isLt hlen)
          let it := (ys idx).get (List.mem_filter.mp hmem).2
          it.1 = encodeLabel d m ((W / B) / 2) z ∧ IsPhaseQubit (d * m) s it.1 it.2 := by
        intro j
        set idxs := (List.finRange P).filter fun t => (ys t).isSome
        set idx := idxs[j.val]'(lt_of_lt_of_le j.isLt hlen)
        have hmem_idx : idx ∈ idxs := List.getElem_mem (lt_of_lt_of_le j.isLt hlen)
        have hsome : ys idx = some ((ys idx).get (List.mem_filter.mp hmem_idx).2) :=
          (Option.some_get _).symm
        have hmem := hys idx
        rw [hsome] at hmem
        exact (hpair_comm idx).1 _ hmem
      exact ⟨fun j => (hch j).choose, fun j => (hch j).choose_spec⟩
    · simp only [hW'pos, ↓reduceDIte]
      rw [PMF.map_comp]
      have hcomm : (Option.map fun (out : Fin M' → QubitItem (d * m)) (j : Fin M') =>
            decodeLabel d m ((W / B) / 2) (out j).1) ∘ takeFirstM' M' =
          takeFirstM' M' ∘ (fun (ys : Fin P → Option (QubitItem (d * m))) (t : Fin P) =>
            (ys t).map fun y => decodeLabel d m ((W / B) / 2) y.1) := by
        funext ys; exact takeFirstM'_map M' (fun y => decodeLabel d m ((W / B) / 2) y.1) ys
      rw [hcomm, ← PMF.map_comp, ← PMF.piFin_map]
      congr 1
      refine congrArg PMF.piFin (funext fun t => (hpair_comm t).2)

/-- Extracting the first `M'` surviving items returns `some` when at least `M'` survive. -/
theorem takeFirstM'_eq_some {α : Type*} {P : ℕ} (M' : ℕ) (arr : Fin P → Option α)
    (h : M' ≤ ((List.finRange P).filter fun t => (arr t).isSome).length) :
    takeFirstM' M' arr = some fun (j : Fin M') =>
      let idxs : List (Fin P) := (List.finRange P).filter fun t => (arr t).isSome
      have hj : j.val < idxs.length := lt_of_lt_of_le j.isLt h
      (arr (idxs[j.val]'hj)).get (List.mem_filter.mp (List.getElem_mem hj)).2 := by
  simp [takeFirstM', h]

/-- Extracting the first `M'` surviving items returns `none` when fewer than `M'` survive. -/
theorem takeFirstM'_eq_none_iff {α : Type*} {P : ℕ} (M' : ℕ) (arr : Fin P → Option α) :
    takeFirstM' M' arr = none ↔
      ((List.finRange P).filter fun t => (arr t).isSome).length < M' := by
  simp only [takeFirstM']
  split_ifs with h
  · simp [not_lt.mpr h]
  · simp [not_le.mp h]

/-- Characterization of when `bucketOfNat` assigns a specific bucket `some b`. -/
theorem bucketOfNat_eq_some_iff {B W' r : ℕ} (b : Fin B) :
    bucketOfNat B W' r = some b ↔ r < B * W' ∧ r / W' = b.val := by
  simp only [bucketOfNat]
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff, h, true_and]
  · simp [h]

/-- Characterization of when `bucketOfNat` succeeds (does not trim `r`). -/
theorem bucketOfNat_isSome_iff (B W' r : ℕ) :
    (bucketOfNat B W' r).isSome ↔ r < B * W' := by
  simp only [bucketOfNat]
  split_ifs with h <;> simp [h]

/-- `classicalStage` returns `PMF.pure none` when `bucketPairs` fails. -/
theorem classicalStage_of_bucketPairs_none {d W B M P M' : ℕ}
    {v : Fin M → ZMod d × Fin W}
    (hbp : bucketPairs (P := P) (fun i => bucketOfNat B (W / B) (v i).2.val) = none) :
    classicalStage d W B M P M' v = PMF.pure none := by
  simp only [classicalStage, hbp]

/-- Evaluation of `classicalStage` when `bucketPairs` returns `some ps` and `0 < W / B`. -/
theorem classicalStage_of_bucketPairs_some {d W B M P M' : ℕ}
    {v : Fin M → ZMod d × Fin W} {ps : Fin P → Fin M × Fin M} (hW' : 0 < W / B)
    (hbp : bucketPairs (P := P) (fun i => bucketOfNat B (W / B) (v i).2.val) = some ps) :
    classicalStage d W B M P M' v =
      (PMF.piFin fun t : Fin P =>
        classicalPairStep d (W / B) ((W / B) / 2)
          ((v (ps t).1).1, ⟨(v (ps t).1).2.val % (W / B), Nat.mod_lt _ hW'⟩)
          ((v (ps t).2).1, ⟨(v (ps t).2).2.val % (W / B), Nat.mod_lt _ hW'⟩)).map
        (takeFirstM' M') := by
  simp only [classicalStage, hbp, hW', ↓reduceDIte]

end Papers.arxiv_2304_12900

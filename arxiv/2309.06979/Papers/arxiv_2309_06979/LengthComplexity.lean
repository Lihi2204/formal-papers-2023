module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eran Malach, "Auto-Regressive Next-Token
   Predictors are Universal Learners", arXiv:2309.06979, https://arxiv.org/abs/2309.06979.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2309_06979.Circuits
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# Length Complexity of Parities (Section 3.3, Theorems 3.11 and 3.12)

This module formalizes Section 3.3 of *Auto-Regressive Next-Token Predictors are Universal
Learners* (`arXiv:2309.06979`):

* From Theorem 3.8, every class of linear threshold circuits of size at most `T` is computed
  (and hence `ε`-approximated) by `LinearARClass ψ n` in `T` steps (`main.tex:850`).
* **Kautz (1961) parity circuit** (`kautzParityCircuit`): every parity `χ_A` on `n` bits is
  computed by a linear threshold circuit of size `Nat.log 2 n + 1 = O(log n)` by extracting
  binary digits of `∑_{i ∈ A} x_i` from MSB to LSB.
* **Theorem 3.11 (`thm:parity_lc`, `main.tex:863-866`)**: `LinearARClass ψ n` computes
  `ParityClass n` with length complexity `T ≤ Nat.log 2 n + 1 = O(log n)`.
* **Theorem 3.12 (`thm:parity_lc2`, `main.tex:876-879`)**: for `n ≥ 1` and `k ≥ 2`,
  `BoundedParityARClass n k` computes `ParityClass n` with exact length complexity
  `T = max 1 ((n + k - 3) / (k - 1))`, satisfying `n / k ≤ T ≤ 2n / k` (`Θ(n / k)`) for all
  `2 ≤ k ≤ n`. Moreover, under the uniform distribution on `{0, 1}^n`, no `h ∈ H^(k)` even
  `ε`-approximates `χ_{[n]}` for `ε < 1/2` when `1 + (k - 1) * T < n` (`main.tex:1086`).
* **Boundary case `k = 1`**: for `n ≥ 2`, `BoundedParityARClass n 1` cannot compute `ParityClass n`
  in any finite number of steps (`not_computesInSteps_boundedParityAR_one`), making explicit the
  `k ≥ 2` condition implicit in `main.tex:873, 1084`.

## Main definitions

* `Papers.arxiv_2309_06979.WeightedThresholdCircuitClass`: functions computed by linear
  threshold circuits of size `≤ T`.
* `Papers.arxiv_2309_06979.kautzParityProgram`,
  `Papers.arxiv_2309_06979.kautzParityCircuit`: explicit `(Nat.log 2 n + 1)`-gate weighted
  threshold circuit computing `Cslib.parityOn A`.

## Main results

* `Papers.arxiv_2309_06979.theorem_parity_lc`: Theorem 3.11 (`O(log n)` length complexity).
* `Papers.arxiv_2309_06979.theorem_parity_lc2_exact`,
  `Papers.arxiv_2309_06979.theorem_parity_lc2`,
  `Papers.arxiv_2309_06979.theorem_parity_lc2_real`: Theorem 3.12 (`Θ(n / k)` length complexity).
* `Papers.arxiv_2309_06979.theorem_parity_approx_lc2_exact`: uniform `ε`-approximation length
  complexity for `ε < 1/2`.
* `Papers.arxiv_2309_06979.not_computesInSteps_boundedParityAR_one`: impossibility for `k = 1`,
  `n ≥ 2`.
-/

open MeasureTheory
open scoped ENNReal NNReal
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MachineLearning.PACLearning
open Cslib.Probability

public section

namespace Papers.arxiv_2309_06979

/-! ### Length Complexity of Linear Threshold Circuit Classes (`main.tex:850`) -/

section ThresholdClassLC

/-- The class of Boolean functions `BitString n → Bool` computable by a real-weight linear
threshold circuit of size at most `T`. -/
def WeightedThresholdCircuitClass (n T : ℕ) : ConceptClass (Fin n → Bool) Bool :=
  {f | ∃ c : Circuit WeightedThreshold.signature n 1,
    c.size ≤ T ∧ c.Computes WeightedThreshold.interpretation (single f)}

/-- Membership characterization for `WeightedThresholdCircuitClass`. -/
theorem mem_weightedThresholdCircuitClass {n T : ℕ} {f : (Fin n → Bool) → Bool} :
    f ∈ WeightedThresholdCircuitClass n T ↔
      ∃ c : Circuit WeightedThreshold.signature n 1,
        c.size ≤ T ∧ c.Computes WeightedThreshold.interpretation (single f) := by
  rfl

/-- From Theorem 3.8, `LinearARClass ψ n` computes `WeightedThresholdCircuitClass n T` in `T`
steps (`main.tex:850`). -/
theorem computesInSteps_weightedThresholdCircuitClass {d n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    {ψ : Bool → Fin d → ℝ} (hψ : LinearIndependent ℝ ψ) :
    ComputesInSteps (LinearARClass ψ n) (WeightedThresholdCircuitClass n T) T := by
  refine computesInSteps_iff.mpr ⟨hT, fun f hf ↦ ?_⟩
  obtain ⟨c, hsize, hcomp⟩ := mem_weightedThresholdCircuitClass.mp hf
  exact theorem_boolean_circuit hn hT hψ c hsize hcomp

/-- Consequently, `LinearARClass ψ n` `ε`-approximates `WeightedThresholdCircuitClass n T` in `T`
steps for every input distribution `μX` and every `ε : ℝ≥0∞` (`main.tex:850`). -/
theorem approxInSteps_weightedThresholdCircuitClass {d n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    {ψ : Bool → Fin d → ℝ} (hψ : LinearIndependent ℝ ψ)
    (μX : Measure (Fin n → Bool)) (ε : ℝ≥0∞) :
    ApproxInSteps μX ε (LinearARClass ψ n) (WeightedThresholdCircuitClass n T) T := by
  refine approxInSteps_iff.mpr ⟨hT, fun f hf ↦ ?_⟩
  obtain ⟨h, hh, hcomp⟩ :=
    (computesInSteps_iff.mp (computesInSteps_weightedThresholdCircuitClass hn hT hψ)).2 f hf
  refine ⟨h, hh, ?_⟩
  rw [arEpsApproximates_iff]
  have hempty : {x : Fin n → Bool | arOutput h T x ≠ f x} = ∅ := by
    ext x
    simp [arComputes_iff.mp hcomp x]
  rw [hempty, measure_empty]
  exact bot_le

end ThresholdClassLC

/-! ### Kautz (1961) Linear Threshold Circuit for Parity & Theorem 3.11 (`thm:parity_lc`) -/

section KautzParity

private theorem mod_two_pow_succ_eq (s p : ℕ) :
    s % 2 ^ (p + 1) = s % 2 ^ p + 2 ^ p * (s.testBit p).toNat := by
  have hbit : (s.testBit p).toNat = (s / 2 ^ p) % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (s / 2 ^ p) with h | h <;> simp [h]
  rw [hbit, pow_succ, Nat.mod_mul, add_comm]

private theorem remainder_decomp (s K : ℕ) (hs : s < 2 ^ K) :
    ∀ r ≤ K,
      s % 2 ^ (K - r) + ∑ q : Fin r, 2 ^ (K - 1 - q.val) * (s.testBit (K - 1 - q.val)).toNat =
        s := by
  intro r
  induction r with
  | zero =>
    intro _
    simp [Nat.mod_eq_of_lt hs]
  | succ r ih =>
    intro hr
    have hrK : r ≤ K := Nat.le_of_succ_le hr
    have hprev := ih hrK
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hKr : K - r = (K - (r + 1)) + 1 := by omega
    have hK1 : K - 1 - r = K - (r + 1) := by omega
    have hsplit : s % 2 ^ (K - r) =
        s % 2 ^ (K - (r + 1)) + 2 ^ (K - 1 - r) * (s.testBit (K - 1 - r)).toNat := by
      rw [hKr, hK1]
      exact mod_two_pow_succ_eq s (K - (r + 1))
    linarith

private theorem testBit_eq_decide_le_mod (s p : ℕ) :
    s.testBit p = decide (2 ^ p ≤ s % 2 ^ (p + 1)) := by
  have hmod := mod_two_pow_succ_eq s p
  have hlt : s % 2 ^ p < 2 ^ p := Nat.mod_lt s (by positivity)
  cases hb : s.testBit p
  · rw [hb] at hmod
    simp only [Bool.toNat_false, mul_zero, add_zero] at hmod
    rw [hmod]
    simp [not_le.mpr hlt]
  · rw [hb] at hmod
    simp only [Bool.toNat_true, mul_one] at hmod
    rw [hmod]
    simp

/-- One threshold gate in the Kautz (1961) parity circuit: gate `r` extracts bit `K - 1 - r` of
`∑_{i ∈ A} (x i).toNat` by subtracting the higher-order bits computed by gates `0, ..., r - 1`. -/
private def kautzParityLine (n : ℕ) (A : Finset (Fin n)) (K r : ℕ) :
    Line WeightedThreshold.signature n r where
  op :=
    { arity := n + r
      weight := fun a ↦
        if h : a.val < n then
          if (⟨a.val, h⟩ : Fin n) ∈ A then (1 : ℝ) else 0
        else
          -((2 : ℝ) ^ (K - 1 - (a.val - n)))
      threshold := (2 : ℝ) ^ (K - 1 - r) }
  wires := fun a ↦
    if h : a.val < n then
      .input ⟨a.val, h⟩
    else
      .gate ⟨a.val - n, by
        have ha : a.val < n + r := a.isLt
        omega⟩

private def kautzParityPrefix (n : ℕ) (A : Finset (Fin n)) (K : ℕ) :
    ∀ m : ℕ, Program WeightedThreshold.signature n m
  | 0 => .empty
  | m + 1 => (kautzParityPrefix n A K m).gate (kautzParityLine n A K m)

/-- The `(Nat.log 2 n + 1)`-gate Kautz (1961) linear threshold program computing the binary
expansion of `∑_{i ∈ A} (x i).toNat` from MSB (`r = 0`) down to LSB (`r = Nat.log 2 n`). -/
def kautzParityProgram (n : ℕ) (A : Finset (Fin n)) :
    Program WeightedThreshold.signature n (Nat.log 2 n + 1) :=
  kautzParityPrefix n A (Nat.log 2 n + 1) (Nat.log 2 n + 1)

/-- The `(Nat.log 2 n + 1)`-gate Kautz (1961) linear threshold circuit computing
`Cslib.parityOn A`. -/
def kautzParityCircuit (n : ℕ) (A : Finset (Fin n)) :
    Circuit WeightedThreshold.signature n 1 where
  size := Nat.log 2 n + 1
  program := kautzParityProgram n A
  outputs _ := .gate ⟨Nat.log 2 n, Nat.lt_succ_self _⟩

/-- The size of `kautzParityCircuit n A` is `Nat.log 2 n + 1`. -/
theorem kautzParityCircuit_size (n : ℕ) (A : Finset (Fin n)) :
    (kautzParityCircuit n A).size = Nat.log 2 n + 1 := by
  rfl

private theorem kautzParityPrefix_eval (n : ℕ) (A : Finset (Fin n)) (K : ℕ) (x : BitString n)
    (hK : n < 2 ^ K) :
    ∀ (m : ℕ) (_hm : m ≤ K) (r : Fin m),
      (kautzParityPrefix n A K m).eval WeightedThreshold.interpretation x r =
        (∑ i ∈ A, (x i).toNat).testBit (K - 1 - r.val) := by
  let s : ℕ := ∑ i ∈ A, (x i).toNat
  have hs_le_card : s ≤ A.card := by
    calc s = ∑ i ∈ A, (x i).toNat := rfl
      _ ≤ ∑ _i ∈ A, 1 := Finset.sum_le_sum fun i _ ↦ by cases x i <;> simp
      _ = A.card := by simp
  have hs_lt : s < 2 ^ K := by
    have hcard : A.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ A
    omega
  intro m
  induction m with
  | zero => intro _ r; exact Fin.elim0 r
  | succ m ih =>
    intro hm r
    have hprev : ∀ q : Fin m,
        (kautzParityPrefix n A K m).eval WeightedThreshold.interpretation x q =
          s.testBit (K - 1 - q.val) :=
      ih (Nat.le_of_succ_le hm)
    refine Fin.lastCases ?_ (fun q ↦ ?_) r
    · rw [kautzParityPrefix, Program.eval_gate_last]
      unfold Line.eval WeightedThreshold.interpretation kautzParityLine
      dsimp only [Fin.val_last]
      let g : Fin (n + m) → ℝ := fun a ↦
        (if h : a.val < n then
          if (⟨a.val, h⟩ : Fin n) ∈ A then (1 : ℝ) else 0
        else
          -((2 : ℝ) ^ (K - 1 - (a.val - n)))) *
          ((Wire.elim x ((kautzParityPrefix n A K m).eval WeightedThreshold.interpretation x)
            (if h : a.val < n then .input ⟨a.val, h⟩ else .gate ⟨a.val - n, by omega⟩)).toNat : ℝ)
      change decide ((2 : ℝ) ^ (K - 1 - m) ≤ ∑ a : Fin (n + m), g a) =
        s.testBit (K - 1 - m)
      have hsplit_sum : ∑ a : Fin (n + m), g a =
          (∑ i : Fin n, g (Fin.castAdd m i)) + ∑ q : Fin m, g (Fin.natAdd n q) :=
        Fin.sum_univ_add g
      have hfirst : ∑ i : Fin n, g (Fin.castAdd m i) = (s : ℝ) := by
        have hterm : ∀ i : Fin n,
            g (Fin.castAdd m i) = if i ∈ A then ((x i).toNat : ℝ) else 0 := by
          intro i
          simp only [g, Fin.val_castAdd, i.isLt, dite_true, Fin.eta, Wire.elim]
          split_ifs <;> simp
        simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        simp [s]
      have hsecond : ∑ q : Fin m, g (Fin.natAdd n q) =
          -((∑ q : Fin m, 2 ^ (K - 1 - q.val) * (s.testBit (K - 1 - q.val)).toNat : ℕ) : ℝ) := by
        rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hnot : ¬ (Fin.natAdd n q).val < n := by simp
        have hsub : (Fin.natAdd n q).val - n = q.val := by simp
        simp only [g, hnot, dite_false, Wire.elim]
        have hq_eval : (kautzParityPrefix n A K m).eval WeightedThreshold.interpretation x
              ⟨(Fin.natAdd n q).val - n, by omega⟩ =
            s.testBit (K - 1 - q.val) := by
          have hfin : (⟨(Fin.natAdd n q).val - n, by omega⟩ : Fin m) = q := Fin.ext hsub
          rw [hfin]
          exact hprev q
        rw [hq_eval, hsub]
        push_cast
        ring
      rw [hsplit_sum, hfirst, hsecond]
      have hdecomp := remainder_decomp s K hs_lt m (Nat.le_of_succ_le hm)
      have hdecompR : ((s % 2 ^ (K - m) : ℕ) : ℝ) +
          ((∑ q : Fin m, 2 ^ (K - 1 - q.val) * (s.testBit (K - 1 - q.val)).toNat : ℕ) : ℝ) =
          (s : ℝ) := by
        exact_mod_cast hdecomp
      have hdiff : (s : ℝ) +
          -((∑ q : Fin m, 2 ^ (K - 1 - q.val) * (s.testBit (K - 1 - q.val)).toNat : ℕ) : ℝ) =
          ((s % 2 ^ (K - m) : ℕ) : ℝ) := by
        linarith
      rw [hdiff]
      have hKm : K - m = (K - 1 - m) + 1 := by omega
      rw [hKm, testBit_eq_decide_le_mod]
      have hiff : (2 : ℝ) ^ (K - 1 - m) ≤ ((s % 2 ^ (K - 1 - m + 1) : ℕ) : ℝ) ↔
          2 ^ (K - 1 - m) ≤ s % 2 ^ (K - 1 - m + 1) := by
        exact_mod_cast Iff.rfl
      exact decide_eq_decide.mpr hiff
    · rw [kautzParityPrefix, Program.eval_gate_castSucc]
      simpa only [Fin.val_castSucc] using hprev q

private theorem sum_toNat_eq_card_filter (n : ℕ) (A : Finset (Fin n)) (x : BitString n) :
    ∑ i ∈ A, (x i).toNat = (A.filter fun i ↦ x i = true).card := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> rfl

/-- `kautzParityCircuit n A` computes `Cslib.parityOn A`. -/
theorem kautzParityCircuit_computes (n : ℕ) (A : Finset (Fin n)) :
    (kautzParityCircuit n A).Computes WeightedThreshold.interpretation
      (single (Cslib.parityOn A)) := by
  intro x
  funext j
  fin_cases j
  rw [single, Circuit.eval_of_output_eq_gate (gate := ⟨Nat.log 2 n, Nat.lt_succ_self _⟩) rfl]
  change (kautzParityProgram n A).eval WeightedThreshold.interpretation x
      ⟨Nat.log 2 n, Nat.lt_succ_self _⟩ = Cslib.parityOn A x
  have hK : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  rw [kautzParityProgram, kautzParityPrefix_eval n A (Nat.log 2 n + 1) x hK _ le_rfl]
  simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero, sum_toNat_eq_card_filter]
  rfl

/-- `LinearARClass ψ n` computes `ParityClass n` in `Nat.log 2 n + 1` steps for any linearly
independent embedding `ψ : Bool → ℝ^d` and `n ≥ 1`. -/
theorem computesInSteps_linearAR_parityClass {d n : ℕ} (hn : 1 ≤ n)
    {ψ : Bool → Fin d → ℝ} (hψ : LinearIndependent ℝ ψ) :
    ComputesInSteps (LinearARClass ψ n) (ParityClass n) (Nat.log 2 n + 1) := by
  refine computesInSteps_iff.mpr ⟨Nat.succ_pos _, fun f hf ↦ ?_⟩
  obtain ⟨A, rfl⟩ := mem_parityClass.mp hf
  exact theorem_boolean_circuit hn (Nat.succ_pos _) hψ (kautzParityCircuit n A) le_rfl
    (kautzParityCircuit_computes n A)

/-- **Theorem 3.11 (`thm:parity_lc`, `main.tex:863-866`)**: for any `n ≥ 1` and linearly
independent token embedding `ψ : Bool → ℝ^d`, the linear AR hypothesis class `LinearARClass ψ n`
computes `ParityClass n` with length complexity `T ≤ Nat.log 2 n + 1 = O(log n)`. -/
theorem theorem_parity_lc {d n : ℕ} (hn : 1 ≤ n)
    {ψ : Bool → Fin d → ℝ} (hψ : LinearIndependent ℝ ψ) :
    ∃ T ≤ Nat.log 2 n + 1, HasLengthComplexity (LinearARClass ψ n) (ParityClass n) T :=
  exists_hasLengthComplexity_of_computesInSteps (computesInSteps_linearAR_parityClass hn hψ)

/-- Specialization of **Theorem 3.11 (`thm:parity_lc`)** to the canonical one-hot embedding
`oneHotEmbedding : Bool → ℝ²`. -/
theorem theorem_parity_lc_oneHot {n : ℕ} (hn : 1 ≤ n) :
    ∃ T ≤ Nat.log 2 n + 1,
      HasLengthComplexity (LinearARClass oneHotEmbedding n) (ParityClass n) T :=
  theorem_parity_lc hn oneHotEmbedding_linearIndependent

/-- Real-valued `O(log n)` upper bound in **Theorem 3.11 (`thm:parity_lc`)**: for `n ≥ 1`,
`LinearARClass ψ n` computes `ParityClass n` with length complexity
`T ≤ Real.log n / Real.log 2 + 1`. -/
theorem theorem_parity_lc_log_bound {d n : ℕ} (hn : 1 ≤ n)
    {ψ : Bool → Fin d → ℝ} (hψ : LinearIndependent ℝ ψ) :
    ∃ T : ℕ, HasLengthComplexity (LinearARClass ψ n) (ParityClass n) T ∧
      (T : ℝ) ≤ Real.log n / Real.log 2 + 1 := by
  obtain ⟨T, hTle, hlc⟩ := theorem_parity_lc hn hψ
  refine ⟨T, hlc, ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hn)
  have hlog_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h
  have hdiv : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hlog_le
  have hTR : (T : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hTle
  linarith

end KautzParity

/-! ### Bounded-Degree Parity AR Classes & Theorem 3.12 (`thm:parity_lc2`) -/

section BoundedParityLC

private theorem parityOn_append_split {n t : ℕ} (S : Finset (Fin (n + t)))
    (x : Fin n → Bool) (z : Fin t → Bool) :
    Cslib.parityOn S (Fin.append x z) =
      (Cslib.parityOn (Finset.univ.filter fun i : Fin n ↦ Fin.castAdd t i ∈ S) x ^^
       Cslib.parityOn (Finset.univ.filter fun j : Fin t ↦ Fin.natAdd n j ∈ S) z) := by
  rw [Cslib.parityOn_eq_sum, Cslib.parityOn_eq_sum, Cslib.parityOn_eq_sum, ← Bool.add_eq_xor]
  have hsum : ∑ u ∈ S, Fin.append x z u =
      ∑ u : Fin (n + t), if u ∈ S then Fin.append x z u else (0 : Bool) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum, Fin.sum_univ_add]
  congr 1
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.append_left]
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.append_right]

private theorem card_split_fin_add {n t : ℕ} (S : Finset (Fin (n + t))) :
    (Finset.univ.filter fun i : Fin n ↦ Fin.castAdd t i ∈ S).card +
      (Finset.univ.filter fun j : Fin t ↦ Fin.natAdd n j ∈ S).card = S.card := by
  have hcard : ∀ (s : Finset (Fin (n + t))),
      ∑ u : Fin (n + t), (if u ∈ s then (1 : ℕ) else 0) = s.card := by
    intro s
    simp
  rw [← hcard S, Fin.sum_univ_add]
  simp

/-- Exact support `A_t ⊆ Fin n` of the `t`-th rollout parity, defined recursively from the
per-step input subsets `I_s ⊆ Fin n` and prior-token subsets `J_s ⊆ Fin s`. -/
private def paritySupport {n : ℕ} (I : ℕ → Finset (Fin n)) (J : ∀ t, Finset (Fin t)) :
    ℕ → Finset (Fin n)
  | t => Finset.univ.filter fun i : Fin n ↦
      ((decide (i ∈ I t) : Bool) +
        ∑ j ∈ J t, decide (i ∈ paritySupport I J j.val)) = true

/-- Transitive set of step indices `R(t) ⊆ {0, ..., t}` on which step `t` depends. -/
private def depSet (J : ∀ t, Finset (Fin t)) : ℕ → Finset ℕ
  | t => insert t ((J t).biUnion fun j ↦ depSet J j.val)

private theorem mem_depSet_self (J : ∀ t, Finset (Fin t)) (t : ℕ) : t ∈ depSet J t := by
  rw [depSet]
  exact Finset.mem_insert_self t _

private theorem le_of_mem_depSet (J : ∀ t, Finset (Fin t)) :
    ∀ t s, s ∈ depSet J t → s ≤ t := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro s hs
    rw [depSet, Finset.mem_insert, Finset.mem_biUnion] at hs
    rcases hs with rfl | ⟨j, _, hsj⟩
    · exact le_rfl
    · exact le_trans (ih j.val j.isLt s hsj) (Nat.le_of_lt j.isLt)

private theorem card_depSet_le (J : ∀ t, Finset (Fin t)) (t : ℕ) :
    (depSet J t).card ≤ t + 1 := by
  have hsub : depSet J t ⊆ Finset.range (t + 1) := fun s hs ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_mem_depSet J t s hs))
  simpa [Finset.card_range] using Finset.card_le_card hsub

private theorem paritySupport_subset_biUnion (n : ℕ) (I : ℕ → Finset (Fin n))
    (J : ∀ t, Finset (Fin t)) :
    ∀ t, paritySupport I J t ⊆ (depSet J t).biUnion I := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro i hi
    rw [paritySupport, Finset.mem_filter] at hi
    by_cases hI : i ∈ I t
    · exact Finset.mem_biUnion.mpr ⟨t, mem_depSet_self J t, hI⟩
    · have hsum_ne : (∑ j ∈ J t, decide (i ∈ paritySupport I J j.val)) ≠ false := by
        intro hzero
        have hfalse : decide (i ∈ I t) = false := decide_eq_false hI
        have : ((decide (i ∈ I t) : Bool) +
            ∑ j ∈ J t, decide (i ∈ paritySupport I J j.val)) = false := by
          rw [hfalse, hzero]; rfl
        rw [hi.2] at this
        exact Bool.noConfusion this
      have hex : ∃ j ∈ J t, decide (i ∈ paritySupport I J j.val) = true := by
        by_contra hnone
        push Not at hnone
        have hzero : (∑ j ∈ J t, decide (i ∈ paritySupport I J j.val)) = false := by
          have : ∀ j ∈ J t, decide (i ∈ paritySupport I J j.val) = 0 := fun j hj ↦ by
            cases hb : decide (i ∈ paritySupport I J j.val)
            · rfl
            · exact absurd hb (hnone j hj)
          exact Finset.sum_eq_zero this
        exact hsum_ne hzero
      obtain ⟨j, hj, hij⟩ := hex
      have hij' : i ∈ paritySupport I J j.val := of_decide_eq_true hij
      have hsub := ih j.val j.isLt hij'
      obtain ⟨s, hs, his⟩ := Finset.mem_biUnion.mp hsub
      refine Finset.mem_biUnion.mpr ⟨s, ?_, his⟩
      rw [depSet, Finset.mem_insert, Finset.mem_biUnion]
      exact Or.inr ⟨j, hj, hs⟩

private theorem depSet_erase_subset_biUnion (J : ∀ t, Finset (Fin t)) :
    ∀ t, (depSet J t).erase t ⊆ (depSet J t).biUnion fun s ↦ (J s).image Fin.val := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro u hu
    rw [Finset.mem_erase] at hu
    obtain ⟨hne, hmem⟩ := hu
    rw [depSet, Finset.mem_insert, Finset.mem_biUnion] at hmem
    rcases hmem with rfl | ⟨j, hj, huj⟩
    · exact absurd rfl hne
    · by_cases huj_eq : u = j.val
      · refine Finset.mem_biUnion.mpr ⟨t, mem_depSet_self J t, ?_⟩
        exact Finset.mem_image.mpr ⟨j, hj, huj_eq.symm⟩
      · have hu_er : u ∈ (depSet J j.val).erase j.val := Finset.mem_erase.mpr ⟨huj_eq, huj⟩
        obtain ⟨s, hs, hus⟩ := Finset.mem_biUnion.mp (ih j.val j.isLt hu_er)
        refine Finset.mem_biUnion.mpr ⟨s, ?_, hus⟩
        rw [depSet, Finset.mem_insert, Finset.mem_biUnion]
        exact Or.inr ⟨j, hj, hs⟩

private theorem card_paritySupport_le {n k : ℕ} (I : ℕ → Finset (Fin n))
    (J : ∀ t, Finset (Fin t)) (hk : ∀ s, (I s).card + (J s).card ≤ k) (t : ℕ) :
    (paritySupport I J t).card + ((depSet J t).card - 1) ≤ (depSet J t).card * k := by
  have hA : (paritySupport I J t).card ≤ ∑ s ∈ depSet J t, (I s).card :=
    le_trans (Finset.card_le_card (paritySupport_subset_biUnion n I J t)) Finset.card_biUnion_le
  have hR : (depSet J t).card - 1 ≤ ∑ s ∈ depSet J t, (J s).card := by
    have her : ((depSet J t).erase t).card = (depSet J t).card - 1 :=
      Finset.card_erase_of_mem (mem_depSet_self J t)
    calc (depSet J t).card - 1
        = ((depSet J t).erase t).card := her.symm
      _ ≤ ((depSet J t).biUnion fun s ↦ (J s).image Fin.val).card :=
          Finset.card_le_card (depSet_erase_subset_biUnion J t)
      _ ≤ ∑ s ∈ depSet J t, ((J s).image Fin.val).card := Finset.card_biUnion_le
      _ = ∑ s ∈ depSet J t, (J s).card :=
          Finset.sum_congr rfl fun s _ ↦ Finset.card_image_of_injective _ Fin.val_injective
  calc (paritySupport I J t).card + ((depSet J t).card - 1)
      ≤ (∑ s ∈ depSet J t, (I s).card) + ∑ s ∈ depSet J t, (J s).card := add_le_add hA hR
    _ = ∑ s ∈ depSet J t, ((I s).card + (J s).card) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ _s ∈ depSet J t, k := Finset.sum_le_sum fun s _ ↦ hk s
    _ = (depSet J t).card * k := by simp

private theorem parityOn_paritySupport_eq {n : ℕ} (I : ℕ → Finset (Fin n))
    (J : ∀ t, Finset (Fin t)) (t : ℕ) (x : Fin n → Bool) :
    Cslib.parityOn (paritySupport I J t) x =
      (Cslib.parityOn (I t) x ^^
        Cslib.parityOn (J t) (fun j ↦ Cslib.parityOn (paritySupport I J j.val) x)) := by
  have hrewrite : ∀ s : Finset (Fin n),
      Cslib.parityOn s x = ∑ i : Fin n, decide (i ∈ s) * x i := by
    intro s
    rw [Cslib.parityOn_eq_sum]
    have : ∑ i : Fin n, decide (i ∈ s) * x i = ∑ i : Fin n, if i ∈ s then x i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ s
      · simp only [hi, decide_true, ite_true]
        cases x i <;> rfl
      · simp only [hi, decide_false, ite_false]
        rfl
    rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hrewrite (paritySupport I J t), hrewrite (I t), ← Bool.add_eq_xor]
  have hdec : ∀ i : Fin n,
      decide (i ∈ paritySupport I J t) =
        (decide (i ∈ I t) : Bool) + ∑ j ∈ J t, decide (i ∈ paritySupport I J j.val) := by
    intro i
    rw [Bool.eq_iff_iff, decide_eq_true_eq, paritySupport, Finset.mem_filter]
    simp
  simp_rw [hdec, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm, Cslib.parityOn_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hrewrite (paritySupport I J j.val)]

/-- Structural characterization of `BoundedParityARClass n k`: for every `h ∈ H^(k)` and every
step `t`, the `(t + 1)`-th rollout token equals `Cslib.parityOn A_t` for some `A_t ⊆ Fin n` with
`A_t.card ≤ 1 + (k - 1) * (t + 1)` (when `1 ≤ k`) and `A_t.card = 0` (when `k = 0`). -/
theorem boundedParityAR_eval_eq_parityOn {n k : ℕ} {h : ARFunction Bool n}
    (hh : h ∈ BoundedParityARClass n k) :
    ∀ t : ℕ, ∃ A : Finset (Fin n),
      (∀ x : Fin n → Bool, arOutput h (t + 1) x = Cslib.parityOn A x) ∧
      (1 ≤ k → A.card ≤ 1 + (k - 1) * (t + 1)) ∧
      (k = 0 → A.card = 0) := by
  have hmem : ∀ s : ℕ, ∃ S : Finset (Fin (n + s)), S.card ≤ k ∧
      ∀ p : (Fin n → Bool) × (Fin s → Bool),
        arRestrict h s p = Cslib.parityOn S (Fin.append p.1 p.2) :=
    fun s ↦ (mem_boundedParityClass.mp (mem_boundedParityARClass.mp hh s))
  choose S hScard hSeq using hmem
  let I : ℕ → Finset (Fin n) := fun s ↦
    Finset.univ.filter fun i : Fin n ↦ Fin.castAdd s i ∈ S s
  let J : ∀ s, Finset (Fin s) := fun s ↦
    Finset.univ.filter fun j : Fin s ↦ Fin.natAdd n j ∈ S s
  have hIJcard : ∀ s, (I s).card + (J s).card ≤ k := fun s ↦ by
    simpa [I, J, card_split_fin_add (S s)] using hScard s
  have hroll : ∀ (x : Fin n → Bool) (m : ℕ) (r : ℕ) (hr : r < m),
      (arRollout h x m)[r]'(by rw [length_arRollout]; exact hr) =
        Cslib.parityOn (paritySupport I J r) x := by
    intro x m
    induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr
      by_cases hrm : r < m
      · rw [getElem_arRollout_succ_lt h x m r hrm]
        exact ih r hrm
      · have hreq : r = m := by omega
        subst hreq
        rw [getElem_arRollout_succ_self h x r]
        have hstep := hSeq r (x, fun j : Fin r ↦
          (arRollout h x r)[j.val]'(by rw [length_arRollout]; exact j.isLt))
        have hrestr : arRestrict h r (x, fun j : Fin r ↦
            (arRollout h x r)[j.val]'(by rw [length_arRollout]; exact j.isLt)) =
            h (x, arRollout h x r) := by
          rw [arRestrict_apply]
          congr 1
          exact Prod.ext rfl (List.ext_getElem (by rw [List.length_ofFn, length_arRollout])
            (fun i hi _ ↦ by simp))
        rw [← hrestr, hstep, parityOn_append_split, parityOn_paritySupport_eq I J r x]
        congr 1
        refine Cslib.parityOn_congr fun j _ ↦ ?_
        exact ih j.val j.isLt
  intro t
  refine ⟨paritySupport I J t, ?_, ?_, ?_⟩
  · intro x
    rw [arOutput_eq, Nat.add_sub_cancel, ← getElem_arRollout_succ_self h x t]
    exact hroll x (t + 1) t (Nat.lt_succ_self t)
  · intro hk1
    have hbound := card_paritySupport_le I J hIJcard t
    have hpos : 1 ≤ (depSet J t).card := Finset.card_pos.mpr ⟨t, mem_depSet_self J t⟩
    have hdep_le : (depSet J t).card ≤ t + 1 := card_depSet_le J t
    have hstep1 : (paritySupport I J t).card ≤ 1 + (k - 1) * (depSet J t).card := by
      have : (depSet J t).card * k = (depSet J t).card + (k - 1) * (depSet J t).card := by
        cases k with
        | zero => omega
        | succ k' => simp [Nat.mul_succ, Nat.mul_comm, Nat.add_comm]
      omega
    exact le_trans hstep1 (Nat.add_le_add_left (Nat.mul_le_mul_left (k - 1) hdep_le) 1)
  · intro hk0
    have hbound := card_paritySupport_le I J hIJcard t
    rw [hk0, mul_zero] at hbound
    omega

private theorem parityOn_injective {n : ℕ} {A B : Finset (Fin n)}
    (h : ∀ x : Fin n → Bool, Cslib.parityOn A x = Cslib.parityOn B x) : A = B := by
  ext i
  have hi := h (Function.update (fun _ ↦ false) i true)
  have heval : ∀ S : Finset (Fin n),
      Cslib.parityOn S (Function.update (fun _ ↦ false) i true) = decide (i ∈ S) := by
    intro S
    have h0 : Cslib.parityOn S (fun _ ↦ false) = false :=
      map_zero (Cslib.parityOnAddMonoidHom S)
    by_cases hS : i ∈ S
    · have hupd := Cslib.parityOn_update_not hS (fun _ ↦ false)
      simpa [h0, hS] using hupd
    · have hupd := Cslib.parityOn_update_of_notMem hS (fun _ ↦ false) true
      simpa [h0, hS] using hupd
  rw [heval A, heval B] at hi
  exact decide_eq_decide.mp hi

/-- Lower bound for `BoundedParityARClass n k`: if `H^(k)` computes `P_n` in `T` steps, then
`n ≤ 1 + (k - 1) * T` (for `1 ≤ k`) and `n = 0` (for `k = 0`). -/
theorem lower_bound_of_computesInSteps_boundedParityAR {n k T : ℕ}
    (hcomp : ComputesInSteps (BoundedParityARClass n k) (ParityClass n) T) :
    (1 ≤ k → n ≤ 1 + (k - 1) * T) ∧ (k = 0 → n = 0) := by
  obtain ⟨hT, hall⟩ := computesInSteps_iff.mp hcomp
  have hmem_full : Cslib.parity n ∈ ParityClass n := mem_parityClass.mpr ⟨Finset.univ, rfl⟩
  obtain ⟨h, hh, hhcomp⟩ := hall (Cslib.parity n) hmem_full
  obtain ⟨A, hAeq, hA1, hA0⟩ := boundedParityAR_eval_eq_parityOn hh (T - 1)
  have hTsucc : T - 1 + 1 = T := Nat.sub_add_cancel hT
  have hAuniv : A = Finset.univ := by
    apply parityOn_injective
    intro x
    rw [← hAeq x, hTsucc, arComputes_iff.mp hhcomp x]
    rfl
  have hcard : A.card = n := by rw [hAuniv, Finset.card_univ, Fintype.card_fin]
  refine ⟨fun hk1 ↦ ?_, fun hk0 ↦ ?_⟩
  · simpa [hcard, hTsucc] using hA1 hk1
  · simpa [hcard] using hA0 hk0

/-- **Boundary-case refutation for `k = 1` (`main.tex:873`)**: for `n ≥ 2`,
`BoundedParityARClass n 1` cannot compute `ParityClass n` in any finite number of steps `T`
(making explicit the `k ≥ 2` assumption implicit in `main.tex:873, 1084`). -/
theorem not_computesInSteps_boundedParityAR_one {n T : ℕ} (hn : 2 ≤ n) :
    ¬ ComputesInSteps (BoundedParityARClass n 1) (ParityClass n) T := by
  intro hcomp
  have hle := (lower_bound_of_computesInSteps_boundedParityAR hcomp).1 le_rfl
  omega

private theorem arAssembleInf_eval_arRollout_lc {D : Type*} {n : ℕ}
    (f : ∀ t : ℕ, (Fin n → D) × (Fin t → D) → D) (x : Fin n → D) (t : ℕ) :
    arAssembleInf f (x, arRollout (arAssembleInf f) x t) =
      f t (x, fun j : Fin t ↦
        (arRollout (arAssembleInf f) x t)[j.val]'(by rw [length_arRollout]; exact j.isLt)) := by
  have hrestr : arRestrict (arAssembleInf f) t
      (x, fun j : Fin t ↦
        (arRollout (arAssembleInf f) x t)[j.val]'(by rw [length_arRollout]; exact j.isLt)) =
      arAssembleInf f (x, arRollout (arAssembleInf f) x t) := by
    rw [arRestrict_apply]
    congr 1
    exact Prod.ext rfl (List.ext_getElem (by rw [List.length_ofFn, length_arRollout])
      (fun i hi _ ↦ by simp))
  rw [← hrestr, arRestrict_arAssembleInf]

/-- The caterpillar upper bound for **Theorem 3.12 (`thm:parity_lc2`)**: for every `n ≥ 1` and
`k ≥ 2`, `BoundedParityARClass n k` computes `ParityClass n` in
`T = max 1 ((n + k - 3) / (k - 1))` steps. -/
theorem computesInSteps_boundedParityAR_caterpillar {n k : ℕ} (_hn : 1 ≤ n) (hk : 2 ≤ k) :
    ComputesInSteps (BoundedParityARClass n k) (ParityClass n)
      (max 1 ((n + k - 3) / (k - 1))) := by
  let T : ℕ := max 1 ((n + k - 3) / (k - 1))
  have hT1 : 1 ≤ T := le_max_left 1 _
  have hcover : n ≤ k + (T - 1) * (k - 1) := by
    by_cases hn1 : n = 1
    · omega
    · have hdiv : (n + k - 3) / (k - 1) ≤ T := le_max_right 1 _
      have hq : n - 1 ≤ ((n + k - 3) / (k - 1)) * (k - 1) := by
        have hrem : (n + k - 3) % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
        have hdm := Nat.div_add_mod (n + k - 3) (k - 1)
        have hmul : (k - 1) * ((n + k - 3) / (k - 1)) =
            ((n + k - 3) / (k - 1)) * (k - 1) := Nat.mul_comm _ _
        omega
      have hmul_le : ((n + k - 3) / (k - 1)) * (k - 1) ≤ T * (k - 1) :=
        Nat.mul_le_mul_right (k - 1) hdiv
      have hTk : k + (T - 1) * (k - 1) = 1 + T * (k - 1) := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0) with ⟨T', hT'⟩
        rw [hT', Nat.succ_sub_one, Nat.succ_mul]
        omega
      omega
  refine computesInSteps_iff.mpr ⟨hT1, fun f hf ↦ ?_⟩
  obtain ⟨A, rfl⟩ := mem_parityClass.mp hf
  let chunk : ℕ → Finset (Fin n) := fun t ↦
    match t with
    | 0 => A.filter fun i : Fin n ↦ i.val < k
    | t' + 1 => A.filter fun i : Fin n ↦
        k + t' * (k - 1) ≤ i.val ∧ i.val < k + (t' + 1) * (k - 1)
  let stepFn : ∀ t : ℕ, (Fin n → Bool) × (Fin t → Bool) → Bool := fun t p ↦
    match t, p with
    | 0, (x, _) => Cslib.parityOn (chunk 0) x
    | t' + 1, (x, z) => Cslib.parityOn (chunk (t' + 1)) x ^^ z (Fin.last t')
  let h : ARFunction Bool n := arAssembleInf stepFn
  refine ⟨h, ?_, ?_⟩
  · refine mem_boundedParityARClass.mpr fun t ↦ ?_
    rw [arRestrict_arAssembleInf]
    cases t with
    | zero =>
      let S : Finset (Fin (n + 0)) := (chunk 0).map ⟨Fin.castAdd 0, Fin.castAdd_injective n 0⟩
      refine mem_boundedParityClass.mpr ⟨S, ?_, fun p ↦ ?_⟩
      · rw [Finset.card_map]
        have hsub : (chunk 0).image Fin.val ⊆ Finset.range k := fun m hm ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        calc (chunk 0).card = ((chunk 0).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range k).card := Finset.card_le_card hsub
          _ = k := Finset.card_range k
      · change Cslib.parityOn (chunk 0) p.1 = Cslib.parityOn S (Fin.append p.1 p.2)
        rw [Cslib.parityOn_eq_sum, Cslib.parityOn_eq_sum, Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (Fin.append_left p.1 p.2 i).symm
    | succ t' =>
      let S_in : Finset (Fin (n + (t' + 1))) :=
        (chunk (t' + 1)).map ⟨Fin.castAdd (t' + 1), Fin.castAdd_injective n (t' + 1)⟩
      let uLast : Fin (n + (t' + 1)) := Fin.natAdd n (Fin.last t')
      let S : Finset (Fin (n + (t' + 1))) := insert uLast S_in
      have huLast_notMem : uLast ∉ S_in := by
        intro hmem
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
        have hval := congrArg Fin.val hi
        simp only [Function.Embedding.coeFn_mk, Fin.val_castAdd, uLast, Fin.val_natAdd] at hval
        omega
      refine mem_boundedParityClass.mpr ⟨S, ?_, fun p ↦ ?_⟩
      · have hchunk_le : (chunk (t' + 1)).card ≤ k - 1 := by
          let lo := k + t' * (k - 1)
          have hinj : Set.InjOn (fun i : Fin n ↦ i.val - lo) (chunk (t' + 1)) := by
            intro i hi j hj heq
            have hi' := (Finset.mem_filter.mp hi).2
            have hj' := (Finset.mem_filter.mp hj).2
            dsimp only [lo] at heq
            exact Fin.ext (by omega)
          have hsub : (chunk (t' + 1)).image (fun i : Fin n ↦ i.val - lo) ⊆ Finset.range (k - 1) :=
            fun m hm ↦ by
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
              have hi' := (Finset.mem_filter.mp hi).2
              refine Finset.mem_range.mpr ?_
              have : k + (t' + 1) * (k - 1) = lo + (k - 1) := by
                simp only [lo, Nat.succ_mul]
                omega
              omega
          calc (chunk (t' + 1)).card
              = ((chunk (t' + 1)).image (fun i : Fin n ↦ i.val - lo)).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range (k - 1)).card := Finset.card_le_card hsub
            _ = k - 1 := Finset.card_range (k - 1)
        have hScard : S.card = (chunk (t' + 1)).card + 1 := by
          rw [Finset.card_insert_of_notMem huLast_notMem, Finset.card_map]
        omega
      · change (Cslib.parityOn (chunk (t' + 1)) p.1 ^^ p.2 (Fin.last t')) =
          Cslib.parityOn S (Fin.append p.1 p.2)
        rw [Cslib.parityOn_insert huLast_notMem, Bool.xor_comm]
        congr 1
        · exact (Fin.append_right p.1 p.2 (Fin.last t')).symm
        · rw [Cslib.parityOn_eq_sum, Cslib.parityOn_eq_sum, Finset.sum_map]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (Fin.append_left p.1 p.2 i).symm
  · have hroll : ∀ (x : Fin n → Bool) (m : ℕ) (r : ℕ) (hr : r < m),
        (arRollout h x m)[r]'(by rw [length_arRollout]; exact hr) =
          Cslib.parityOn (A.filter fun i : Fin n ↦ i.val < k + r * (k - 1)) x := by
      intro x m
      induction m with
      | zero => intro r hr; omega
      | succ m ih =>
        intro r hr
        by_cases hrm : r < m
        · rw [getElem_arRollout_succ_lt h x m r hrm]
          exact ih r hrm
        · have hreq : r = m := by omega
          subst hreq
          rw [getElem_arRollout_succ_self h x r]
          dsimp only [h]
          rw [arAssembleInf_eval_arRollout_lc]
          cases r with
          | zero =>
            simp [stepFn, chunk]
          | succ r' =>
            simp only [stepFn, Fin.val_last]
            rw [ih r' (Nat.lt_succ_self r')]
            have hdisj : Disjoint (chunk (r' + 1))
                (A.filter fun i : Fin n ↦ i.val < k + r' * (k - 1)) := by
              rw [Finset.disjoint_left]
              intro i hi1 hi2
              have h1 := (Finset.mem_filter.mp hi1).2
              have h2 := (Finset.mem_filter.mp hi2).2
              omega
            rw [← Cslib.parityOn_union hdisj]
            congr 1
            ext i
            simp only [chunk, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hA, _, hlt⟩ | ⟨hA, hlt⟩)
              · exact ⟨hA, hlt⟩
              · exact ⟨hA, lt_of_lt_of_le hlt (by
                  have : r' * (k - 1) ≤ (r' + 1) * (k - 1) :=
                    Nat.mul_le_mul_right (k - 1) (Nat.le_succ r')
                  omega)⟩
            · rintro ⟨hA, hlt⟩
              by_cases hlo : k + r' * (k - 1) ≤ i.val
              · exact Or.inl ⟨hA, hlo, hlt⟩
              · exact Or.inr ⟨hA, by omega⟩
    rw [arComputes_iff]
    intro x
    rw [arOutput_eq, ← getElem_arRollout_succ_self h x (T - 1)]
    have hprev := hroll x T (T - 1) (by omega)
    have hTsub : T - 1 + 1 = T := Nat.sub_add_cancel hT1
    have hstep : (arRollout h x (T - 1 + 1))[T - 1]'(by rw [length_arRollout]; omega) =
        Cslib.parityOn (A.filter fun i : Fin n ↦ i.val < k + (T - 1) * (k - 1)) x := by
      simpa only [hTsub] using hprev
    rw [hstep]
    congr 1
    ext i
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _
    exact lt_of_lt_of_le i.isLt hcover

/-- **Exact form of Theorem 3.12 (`thm:parity_lc2`, `main.tex:876-879`)**: for every `n ≥ 1` and
`k ≥ 2`, `BoundedParityARClass n k` computes `ParityClass n` with exact length complexity
`max 1 ((n + k - 3) / (k - 1))`. -/
theorem theorem_parity_lc2_exact {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    HasLengthComplexity (BoundedParityARClass n k) (ParityClass n)
      (max 1 ((n + k - 3) / (k - 1))) := by
  refine hasLengthComplexity_iff.mpr
    ⟨computesInSteps_boundedParityAR_caterpillar hn hk, fun T' hT' ↦ ?_⟩
  have hT'1 : 1 ≤ T' := (computesInSteps_iff.mp hT').1
  have hlow : n ≤ 1 + (k - 1) * T' :=
    (lower_bound_of_computesInSteps_boundedParityAR hT').1 (by omega)
  apply max_le hT'1
  have hlt : n + k - 3 < (T' + 1) * (k - 1) := by
    rw [Nat.succ_mul, Nat.mul_comm T' (k - 1)]
    omega
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr hlt)

/-- **Theorem 3.12 (`thm:parity_lc2`, `main.tex:876-879`, integer `Θ(n / k)` form)**: for all
`2 ≤ k ≤ n`, the exact length complexity `T` of computing `ParityClass n` with
`BoundedParityARClass n k` satisfies `n ≤ T * k ≤ 2 * n`. -/
theorem theorem_parity_lc2 {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ T : ℕ, HasLengthComplexity (BoundedParityARClass n k) (ParityClass n) T ∧
      n ≤ T * k ∧ T * k ≤ 2 * n := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨max 1 ((n + k - 3) / (k - 1)), theorem_parity_lc2_exact hn1 hk, ?_, ?_⟩
  · have hlow := (lower_bound_of_computesInSteps_boundedParityAR
      (computesInSteps_boundedParityAR_caterpillar hn1 hk)).1 (by omega)
    set T := max 1 ((n + k - 3) / (k - 1))
    have hT1 : 1 ≤ T := le_max_left 1 _
    have hTk : 1 + (k - 1) * T ≤ T * k := by
      have : T * k = T + (k - 1) * T := by
        cases k with
        | zero => omega
        | succ k' => simp [Nat.mul_succ, Nat.mul_comm, Nat.add_comm]
      omega
    exact le_trans hlow hTk
  · set q := (n + k - 3) / (k - 1)
    have hq1 : 1 ≤ q := by
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      omega
    have hmax : max 1 q = q := max_eq_right hq1
    rw [hmax]
    have hqmul : (k - 1) * q ≤ n + k - 3 := Nat.mul_div_le (n + k - 3) (k - 1)
    have hk1_pos : 0 < k - 1 := by omega
    refine Nat.le_of_mul_le_mul_left ?_ hk1_pos
    have h1 : (k - 1) * (q * k) ≤ k * (n + k - 3) := by
      calc (k - 1) * (q * k) = k * ((k - 1) * q) := by ring
        _ ≤ k * (n + k - 3) := Nat.mul_le_mul_left k hqmul
    have h2 : k * (n + k - 3) ≤ (k - 1) * (2 * n) := by
      have hkn' : (k - 2) * k ≤ (k - 2) * n := Nat.mul_le_mul_left (k - 2) hkn
      zify [hk, show 3 ≤ n + k by omega, show 1 ≤ k by omega, show 2 ≤ k by omega] at hkn' ⊢
      nlinarith
    exact le_trans h1 h2

/-- **Theorem 3.12 (`thm:parity_lc2`, real `Θ(n / k)` form)**: for all `2 ≤ k ≤ n`,
`BoundedParityARClass n k` computes `ParityClass n` with length complexity `T` satisfying
`n / k ≤ T ≤ 2 * n / k`. -/
theorem theorem_parity_lc2_real {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ T : ℕ, HasLengthComplexity (BoundedParityARClass n k) (ParityClass n) T ∧
      (n : ℝ) / (k : ℝ) ≤ (T : ℝ) ∧ (T : ℝ) ≤ 2 * (n : ℝ) / (k : ℝ) := by
  obtain ⟨T, hlc, hlow, hhigh⟩ := theorem_parity_lc2 hk hkn
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine ⟨T, hlc, ?_, ?_⟩
  · rw [div_le_iff₀ hkpos]
    exact_mod_cast hlow
  · rw [le_div_iff₀ hkpos]
    exact_mod_cast hhigh

/-! ### Uniform-Distribution Approximation Lower Bound (`main.tex:1086`) -/

/-- Under the uniform distribution on `BitString n`, any `Cslib.parityOn A` with `A.card < n`
disagrees with `Cslib.parity n` with probability exactly `1 / 2`. -/
theorem measure_uniform_parityOn_ne_parity_eq_half {n : ℕ} {A : Finset (Fin n)}
    (hA : A.card < n) :
    (PMF.uniformOfFintype (Fin n → Bool)).toMeasure
      {x : Fin n → Bool | Cslib.parityOn A x ≠ Cslib.parity n x} = (2 : ℝ≥0∞)⁻¹ := by
  have hn1 : 1 ≤ n := by omega
  have hne_symm : (symmDiff A Finset.univ).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.bot_eq_empty, symmDiff_eq_bot] at hempty
    have : A.card = n := by rw [hempty, Finset.card_univ, Fintype.card_fin]
    omega
  have hmeas : MeasurableSet {x : Fin n → Bool | Cslib.parityOn A x ≠ Cslib.parity n x} :=
    MeasurableSet.of_discrete
  rw [PMF.toMeasure_uniformOfFintype hmeas]
  have hfilt : (Finset.univ.filter (· ∈ {x : Fin n → Bool |
        Cslib.parityOn A x ≠ Cslib.parity n x})) =
      (Finset.univ.filter fun x : Fin n → Bool ↦
        Cslib.parityOn (symmDiff A Finset.univ) x = true) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (Cslib.parityOn A x ≠ Cslib.parity n x) ↔
      Cslib.parityOn (symmDiff A Finset.univ) x = true
    rw [Cslib.parity, Cslib.parityOn_symmDiff]
    cases Cslib.parityOn A x <;> cases Cslib.parityOn Finset.univ x <;> simp
  rw [hfilt, Cslib.card_filter_parityOn_eq hne_symm true, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]
  have hpow : (2 : ℝ≥0∞) ^ n = (2 : ℝ≥0∞) ^ (n - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, hpow, ENNReal.mul_inv (Or.inl (by simp))
    (Or.inl (by simp)), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- **Approximation lower bound (`main.tex:1086`)**: if `1 ≤ k`, `1 ≤ T`, and
`1 + (k - 1) * T < n` (or `k = 0` and `1 ≤ n`), then no `h ∈ BoundedParityARClass n k` even
`ε`-approximates `Cslib.parity n` for `ε < 1/2` under the uniform distribution on `BitString n`. -/
theorem not_approxInSteps_boundedParityAR_uniform {n k T : ℕ} {ε : ℝ≥0∞}
    (hε : ε < (2 : ℝ≥0∞)⁻¹)
    (hshort : (1 ≤ k ∧ 1 + (k - 1) * T < n) ∨ (k = 0 ∧ 1 ≤ n)) :
    ¬ ApproxInSteps (PMF.uniformOfFintype (Fin n → Bool)).toMeasure ε
      (BoundedParityARClass n k) (ParityClass n) T := by
  intro happrox_in
  obtain ⟨hT1, hall⟩ := approxInSteps_iff.mp happrox_in
  have hmem_full : Cslib.parity n ∈ ParityClass n := mem_parityClass.mpr ⟨Finset.univ, rfl⟩
  obtain ⟨h, hh, happrox⟩ := hall (Cslib.parity n) hmem_full
  obtain ⟨A, hAeq, hA1, hA0⟩ := boundedParityAR_eval_eq_parityOn hh (T - 1)
  have hTsucc : T - 1 + 1 = T := Nat.sub_add_cancel hT1
  have hAlt : A.card < n := by
    rcases hshort with ⟨hk1, hlt⟩ | ⟨hk0, hn1⟩
    · exact lt_of_le_of_lt (by simpa [hTsucc] using hA1 hk1) hlt
    · rw [hA0 hk0]; exact hn1
  have hset : {x : Fin n → Bool | arOutput h T x ≠ Cslib.parity n x} =
      {x : Fin n → Bool | Cslib.parityOn A x ≠ Cslib.parity n x} := by
    ext x
    change (arOutput h T x ≠ Cslib.parity n x) ↔ (Cslib.parityOn A x ≠ Cslib.parity n x)
    rw [← hTsucc, hAeq x]
  rw [arEpsApproximates_iff, hset, measure_uniform_parityOn_ne_parity_eq_half hAlt] at happrox
  exact not_lt_of_ge happrox hε

/-- **Exact uniform `ε`-approximation length complexity (`main.tex:876-879, 1086`)**: for `n ≥ 1`,
`k ≥ 2`, and every `ε < 1/2`, the uniform-distribution `ε`-approximation length complexity of
`ParityClass n` using `BoundedParityARClass n k` is the exact same
`max 1 ((n + k - 3) / (k - 1))`. -/
theorem theorem_parity_approx_lc2_exact {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {ε : ℝ≥0∞} (hε : ε < (2 : ℝ≥0∞)⁻¹) :
    HasApproxLengthComplexity (PMF.uniformOfFintype (Fin n → Bool)).toMeasure ε
      (BoundedParityARClass n k) (ParityClass n) (max 1 ((n + k - 3) / (k - 1))) := by
  refine hasApproxLengthComplexity_iff.mpr ⟨?_, fun T' hT' ↦ ?_⟩
  · refine approxInSteps_iff.mpr ⟨le_max_left 1 _, fun f hf ↦ ?_⟩
    obtain ⟨h, hh, hcomp⟩ :=
      (computesInSteps_iff.mp (computesInSteps_boundedParityAR_caterpillar hn hk)).2 f hf
    refine ⟨h, hh, ?_⟩
    rw [arEpsApproximates_iff]
    have hempty :
        {x : Fin n → Bool | arOutput h (max 1 ((n + k - 3) / (k - 1))) x ≠ f x} = ∅ := by
      ext x
      simp [arComputes_iff.mp hcomp x]
    rw [hempty, measure_empty]
    exact bot_le
  · have hT'1 : 1 ≤ T' := (approxInSteps_iff.mp hT').1
    have hge : n ≤ 1 + (k - 1) * T' := by
      by_contra hlt
      push Not at hlt
      exact not_approxInSteps_boundedParityAR_uniform hε (Or.inl ⟨by omega, hlt⟩) hT'
    apply max_le hT'1
    have hlt : n + k - 3 < (T' + 1) * (k - 1) := by
      rw [Nat.succ_mul, Nat.mul_comm T' (k - 1)]
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr hlt)

end BoundedParityLC

end Papers.arxiv_2309_06979

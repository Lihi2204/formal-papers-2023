module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Drissi, "A New cryptanalysis model
   based on random and quantum walks", arXiv:2309.11997, https://arxiv.org/abs/2309.11997.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_11997/README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2309_11997.FiniteSetWalk
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grover's Algorithm and Walk-Based Cryptanalysis Model (Sections II.4 and III)

Formalization of Section II.4 (Grover's search algorithm, directly recalling and extending
`CslibFrontier.Computability.QueryComplexity.Quantum.Grover`) and Section III (cryptographic
systems `(P, C, K, E, D)`, attack scenarios, random-walk search monotonicity, and `1 / p`
repetition amplification) of Ahmed Drissi,
*A New cryptanalysis model based on random and quantum walks* (`arXiv:2309.11997`), together with
concrete intended-domain non-vacuity witnesses.

## Main definitions

- `Papers.arxiv_2309_11997.Cryptosystem`: symmetric cryptographic system `(P, C, K, E, D)` with
  correctness `d_k(e_k(x)) = x`, bridged to `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.
- `Papers.arxiv_2309_11997.ciphertextOnlyKeys`, `knownPlaintextKeys`, `chosenPlaintextKeys`,
  and `chosenCiphertextKeys`: candidate key spaces for the four classical attack scenarios.
- `Papers.arxiv_2309_11997.cryptanalysisWalkHitProb`: `t`-step secret-recovery probability of the
  Section II.2 absorbing walk on a search subset `A ⊆ S`.
- `Papers.arxiv_2309_11997.iteratedAttackSuccessProb`: success probability `1 - (1 - p)^R` over
  `R` independent iterations of a randomized attack.

## Main results

- `Papers.arxiv_2309_11997.grover_initial_prob`, `grover_k_queries_prob`,
  `grover_step_one_increases_prob`, and `grover_sqrt_query_success`: Section II.4 properties of
  Grover's algorithm via `Cslib.Quantum`.
- `Papers.arxiv_2309_11997.knownPlaintextKeys_subset_ciphertextOnlyKeys` and
  `chosenPlaintextKeys_cons_subset_knownPlaintextKeys`: monotonic shrinking of candidate key sets
  across attack models.
- `Papers.arxiv_2309_11997.cryptanalysisWalkHitProb_strictAnti_subset` and
  `cryptanalysisWalkExpectedTime_strictMono_subset`: shrinking the search subset `A` strictly
  increases `t`-step success probability (`t ≥ 1`) and strictly decreases expected hitting time.
- `Papers.arxiv_2309_11997.iteratedAttackSuccessProb_at_inv_ge` and
  `localizedAttack_prob_gt_half`: iterating at least `1 / p` times achieves success probability at
  least `1 - e⁻¹ > 1 / 2`, and conditioning on secret localization `p(x ∈ A) > 1 / 2` lowers the
  overall success probability by at most a factor of `1 / 2`.
- Non-vacuity witnesses on `ZMod 26`, `Fin 5`, `Fin 4`, and `N = 16`.
-/

public section

noncomputable section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2309_11997

/-! ### Section II.4: Grover's Algorithm (bridged to `Cslib.Quantum`) -/

/-- **Grover initial superposition probability** (`paper.md`, line 257):
Before any oracle query (`k = 0`), measuring the uniform superposition `Cslib.Quantum.uniform N`
yields the unique marked item `x₀` with probability `1 / N`. -/
theorem grover_initial_prob {N : ℕ} (hN : 2 ≤ N) (x₀ : Fin N) :
    Cslib.Quantum.regProb
      (Cslib.Quantum.run (Cslib.Quantum.grover N) (Cslib.Quantum.uniform N)
        (Cslib.Quantum.marked x₀) 0) x₀ = (N : ℝ)⁻¹ := by
  rw [Cslib.Quantum.regProb_run_grover hN x₀ 0]
  have hN0 : (0 : ℝ) < N := by positivity
  have h1le : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N))
  have hsin : Real.sin (Cslib.Quantum.groverAngle N) = (Real.sqrt N)⁻¹ := by
    rw [Cslib.Quantum.groverAngle, Real.sin_arcsin]
    · linarith [inv_nonneg.mpr (Real.sqrt_nonneg N)]
    · exact (inv_le_one₀ (Real.sqrt_pos.mpr hN0)).mpr h1le
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, hsin, inv_pow,
    Real.sq_sqrt hN0.le]

/-- **Grover `k`-query success probability** (`paper.md`, lines 261–262):
Direct 1:1 recall of `Cslib.Quantum.regProb_run_grover`. -/
theorem grover_k_queries_prob {N : ℕ} (hN : 2 ≤ N) (x₀ : Fin N) (k : ℕ) :
    Cslib.Quantum.regProb
      (Cslib.Quantum.run (Cslib.Quantum.grover N) (Cslib.Quantum.uniform N)
        (Cslib.Quantum.marked x₀) k) x₀ =
      Real.sin ((2 * k + 1) * Cslib.Quantum.groverAngle N) ^ 2 :=
  Cslib.Quantum.regProb_run_grover hN x₀ k

/-- **Amplitude amplification** (`paper.md`, line 262):
For `N ≥ 4`, applying one Grover iteration strictly increases the probability of measuring the
marked state `x₀` compared to measuring the initial uniform superposition. -/
theorem grover_step_one_increases_prob {N : ℕ} (hN : 4 ≤ N) (x₀ : Fin N) :
    Cslib.Quantum.regProb
      (Cslib.Quantum.run (Cslib.Quantum.grover N) (Cslib.Quantum.uniform N)
        (Cslib.Quantum.marked x₀) 0) x₀ <
    Cslib.Quantum.regProb
      (Cslib.Quantum.run (Cslib.Quantum.grover N) (Cslib.Quantum.uniform N)
        (Cslib.Quantum.marked x₀) 1) x₀ := by
  have hN2 : 2 ≤ N := by omega
  rw [grover_initial_prob hN2 x₀, Cslib.Quantum.regProb_run_grover hN2 x₀ 1]
  have hN0 : (0 : ℝ) < N := by positivity
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  set θ := Cslib.Quantum.groverAngle N
  have hsin : Real.sin θ = (Real.sqrt N)⁻¹ := by
    rw [show θ = Cslib.Quantum.groverAngle N from rfl, Cslib.Quantum.groverAngle, Real.sin_arcsin]
    · linarith [inv_nonneg.mpr (Real.sqrt_nonneg N)]
    · exact (inv_le_one₀ (Real.sqrt_pos.mpr hN0)).mpr
        (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N)))
  have h3 : (2 * ((1 : ℕ) : ℝ) + 1) * θ = 3 * θ := by norm_num
  rw [h3, Real.sin_three_mul, hsin]
  have hsq : ((Real.sqrt N)⁻¹) ^ 2 = (N : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hN0.le]
  have hcube : (3 * (Real.sqrt N)⁻¹ - 4 * ((Real.sqrt N)⁻¹) ^ 3) ^ 2 =
      ((3 - 4 * (N : ℝ)⁻¹) ^ 2) * (N : ℝ)⁻¹ := by
    calc
      (3 * (Real.sqrt N)⁻¹ - 4 * ((Real.sqrt N)⁻¹) ^ 3) ^ 2
          = ((Real.sqrt N)⁻¹ * (3 - 4 * ((Real.sqrt N)⁻¹) ^ 2)) ^ 2 := by ring
      _ = ((Real.sqrt N)⁻¹) ^ 2 * (3 - 4 * ((Real.sqrt N)⁻¹) ^ 2) ^ 2 := by ring
      _ = (3 - 4 * (N : ℝ)⁻¹) ^ 2 * (N : ℝ)⁻¹ := by rw [hsq]; ring
  rw [hcube]
  have hinv_le : (N : ℝ)⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hN4
  have hfac : (1 : ℝ) < (3 - 4 * (N : ℝ)⁻¹) ^ 2 := by nlinarith
  have hinv_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hN0
  nlinarith

/-- **`O(√N)` Grover quantum query complexity** (`paper.md`, line 265):
Direct 1:1 recall of `Cslib.Quantum.grover_success`: with `T = ⌊π / (4θ)⌋ ≤ π √N / 4` quantum
queries, Grover's algorithm recovers `x₀` with probability at least `1 - 1 / N`. -/
theorem grover_sqrt_query_success {N : ℕ} (hN : 2 ≤ N) (x₀ : Fin N) :
    1 - (N : ℝ)⁻¹ ≤
      Cslib.Quantum.regProb
        (Cslib.Quantum.run (Cslib.Quantum.grover N) (Cslib.Quantum.uniform N)
          (Cslib.Quantum.marked x₀) ⌊Real.pi / (4 * Cslib.Quantum.groverAngle N)⌋₊) x₀ ∧
    (⌊Real.pi / (4 * Cslib.Quantum.groverAngle N)⌋₊ : ℝ) ≤ Real.pi * Real.sqrt N / 4 :=
  Cslib.Quantum.grover_success hN x₀

/-! ### Section III: Cryptographic Systems and Attack Scenarios -/

/-- A symmetric cryptographic system `(P, C, K, E, D)` (`paper.md`, lines 276–281) consisting of
plaintext space `P`, ciphertext space `C`, key space `K`, encryption family `e_k : P → C`, and
decryption family `d_k : C → P` satisfying `d_k(e_k(x)) = x`. -/
@[ext]
structure Cryptosystem (P C K : Type*) where
  /-- Encryption map `e_k : P → C`. -/
  encrypt : K → P → C
  /-- Decryption map `d_k : C → P`. -/
  decrypt : K → C → P
  /-- Decryption inverts encryption on every key and plaintext. -/
  decrypt_encrypt : ∀ k x, decrypt k (encrypt k x) = x

/-- Every `Cryptosystem` paired with a key distribution `gen : PMF K` induces a
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`. -/
def Cryptosystem.toEncScheme.{u} {P C K : Type u} (sys : Cryptosystem P C K) (gen : PMF K) :
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme P K C :=
  Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.ofPure gen sys.encrypt sys.decrypt
    sys.decrypt_encrypt

/-- Candidate key set under a **ciphertext-only attack** (`paper.md`, lines 284–287):
keys `k` for which there exists a plaintext `x` encrypting to the observed ciphertext `y`. -/
def ciphertextOnlyKeys {P C K : Type*} (sys : Cryptosystem P C K) (y : C) : Set K :=
  {k | ∃ x : P, sys.encrypt k x = y}

/-- Candidate key set under a **known-plaintext attack** (`paper.md`, lines 289–292):
keys `k` satisfying `e_k(x) = y` for the observed pair `(x, y)`. -/
def knownPlaintextKeys {P C K : Type*} (sys : Cryptosystem P C K) (x : P) (y : C) : Set K :=
  {k | sys.encrypt k x = y}

/-- Candidate key set under a **chosen-plaintext attack** (`paper.md`, lines 294–297):
keys `k` consistent with every queried pair `(x, y)` in `pairs`. -/
def chosenPlaintextKeys {P C K : Type*} (sys : Cryptosystem P C K) (pairs : List (P × C)) :
    Set K :=
  {k | ∀ p ∈ pairs, sys.encrypt k p.1 = p.2}

/-- Candidate key set under a **chosen-ciphertext attack** (`paper.md`, lines 299–302):
keys `k` consistent with every decrypted pair `(y, x)` in `pairs`. -/
def chosenCiphertextKeys {P C K : Type*} (sys : Cryptosystem P C K) (pairs : List (C × P)) :
    Set K :=
  {k | ∀ p ∈ pairs, sys.decrypt k p.1 = p.2}

/-- Under Kerckhoffs' principle, the true secret key `k` always lies in the known-plaintext
candidate set for `(x, e_k(x))`. -/
theorem mem_knownPlaintextKeys_self {P C K : Type*} (sys : Cryptosystem P C K) (k : K) (x : P) :
    k ∈ knownPlaintextKeys sys x (sys.encrypt k x) := by rfl

/-- Known-plaintext information restricts the search space relative to ciphertext-only attacks. -/
theorem knownPlaintextKeys_subset_ciphertextOnlyKeys {P C K : Type*} (sys : Cryptosystem P C K)
    (x : P) (y : C) :
    knownPlaintextKeys sys x y ⊆ ciphertextOnlyKeys sys y :=
  fun _ hk ↦ ⟨x, hk⟩

/-- Additional chosen-plaintext queries shrink the candidate key space monotonically. -/
theorem chosenPlaintextKeys_cons_subset_knownPlaintextKeys {P C K : Type*}
    (sys : Cryptosystem P C K) (x : P) (y : C) (rest : List (P × C)) :
    chosenPlaintextKeys sys ((x, y) :: rest) ⊆ knownPlaintextKeys sys x y :=
  fun _ hk ↦ hk (x, y) (List.mem_cons_self)

/-- Any key consistent with encryption pairs `e_k(x) = y` is also consistent with the swapped
decryption pairs `d_k(y) = x`. -/
theorem chosenPlaintextKeys_subset_chosenCiphertextKeys {P C K : Type*}
    (sys : Cryptosystem P C K) (pairs : List (P × C)) :
    chosenPlaintextKeys sys pairs ⊆ chosenCiphertextKeys sys (pairs.map Prod.swap) := by
  intro k hk p hp
  rcases List.mem_map.mp hp with ⟨⟨x, y⟩, hq, rfl⟩
  have henc : sys.encrypt k x = y := hk (x, y) hq
  simp only [Prod.swap, ← henc, sys.decrypt_encrypt]

/-! ### Section III: Random-Walk Cryptanalysis Principles -/

/-- `t`-step success probability of the Section II.2 absorbing random walk on a finite search
subset `A ⊆ S` targeting secret `x ∈ A` from initialization point `x₀ ∈ A`. -/
def cryptanalysisWalkHitProb {S : Type*} [DecidableEq S] (A : Finset S) {x : S} (hx : x ∈ A)
    (x₀ : A) (t : ℕ) : ℝ :=
  (setWalkMatrix ({⟨x, hx⟩} : Finset A) ^ t) x₀ ⟨x, hx⟩

/-- Exact closed-form `t`-step success probability starting from `x₀ ≠ x`:
`p_{x₀, x}^{(t)} = 1 - ((|A| - 2) / (|A| - 1))^t`. -/
theorem cryptanalysisWalkHitProb_eq {S : Type*} [DecidableEq S] (A : Finset S)
    (hA : 2 ≤ A.card) {x : S} (hx : x ∈ A) {x₀ : A} (hne : x₀.1 ≠ x) (t : ℕ) :
    cryptanalysisWalkHitProb A hx x₀ t =
      1 - (((A.card : ℝ) - 2) / ((A.card : ℝ) - 1)) ^ t := by
  have hcard : Fintype.card A = A.card := Fintype.card_coe A
  have hne' : x₀ ≠ ⟨x, hx⟩ := fun h ↦ hne (congrArg Subtype.val h)
  have h := (setWalkMatrix_pow_singleton_marked (N := A) ⟨x, hx⟩ (hcard ▸ hA) t).2.1 x₀ hne'
  simpa only [cryptanalysisWalkHitProb, hcard] using h

/-- Expected number of walk steps to reveal the secret `x ∈ A` from `x₀ ≠ x` is `|A| - 1`. -/
theorem cryptanalysisWalkExpectedTime_eq {S : Type*} [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (A : Finset S) (hA : 2 ≤ A.card)
    {x : S} (hx : x ∈ A) {x₀ : A} (hne : x₀.1 ≠ x) :
    expectedAbsorptionTime ({⟨x, hx⟩} : Finset A) (by simpa using hA) x₀ = (A.card : ℝ) - 1 := by
  have hne' : x₀ ∉ ({⟨x, hx⟩} : Finset A) := by
    simp only [Finset.mem_singleton]
    exact fun h ↦ hne (congrArg Subtype.val h)
  have h := expectedAbsorptionTime_eq (N := A) ({⟨x, hx⟩} : Finset A)
    (by simpa using hA) ⟨⟨x, hx⟩, Finset.mem_singleton_self _⟩ hne'
  simpa [Fintype.card_coe] using h

/-- **General Principle 1 (shrinking search space increases success probability)** (`paper.md`,
line 311):
If `A₁` and `A₂` are finite search subsets containing `x` and `x₀ ≠ x` with `2 ≤ |A₁| < |A₂|`,
then for every `t ≥ 1`, the `t`-step success probability on the smaller set `A₁` is strictly
larger than on `A₂`. -/
theorem cryptanalysisWalkHitProb_strictAnti_subset {S : Type*} [DecidableEq S]
    (A₁ A₂ : Finset S) (hA₁ : 2 ≤ A₁.card) (hlt : A₁.card < A₂.card)
    {x x₀ : S} (hx₁ : x ∈ A₁) (hx₂ : x ∈ A₂) (hx₀₁ : x₀ ∈ A₁) (hx₀₂ : x₀ ∈ A₂)
    (hne : x₀ ≠ x) {t : ℕ} (ht : 1 ≤ t) :
    cryptanalysisWalkHitProb A₂ hx₂ ⟨x₀, hx₀₂⟩ t <
      cryptanalysisWalkHitProb A₁ hx₁ ⟨x₀, hx₀₁⟩ t := by
  have hA₂ : 2 ≤ A₂.card := by omega
  rw [cryptanalysisWalkHitProb_eq A₁ hA₁ hx₁ (x₀ := ⟨x₀, hx₀₁⟩) hne t,
    cryptanalysisWalkHitProb_eq A₂ hA₂ hx₂ (x₀ := ⟨x₀, hx₀₂⟩) hne t]
  have h1 : (2 : ℝ) ≤ A₁.card := by exact_mod_cast hA₁
  have hlt' : (A₁.card : ℝ) < A₂.card := by exact_mod_cast hlt
  have hq1_nn : (0 : ℝ) ≤ ((A₁.card : ℝ) - 2) / ((A₁.card : ℝ) - 1) :=
    div_nonneg (by linarith) (by linarith)
  have hq_lt : ((A₁.card : ℝ) - 2) / ((A₁.card : ℝ) - 1) <
      ((A₂.card : ℝ) - 2) / ((A₂.card : ℝ) - 1) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hpow : (((A₁.card : ℝ) - 2) / ((A₁.card : ℝ) - 1)) ^ t <
      (((A₂.card : ℝ) - 2) / ((A₂.card : ℝ) - 1)) ^ t :=
    pow_lt_pow_left₀ hq_lt hq1_nn (by omega)
  linarith

/-- **General Principle 1 (expected hitting time monotonicity)** (`paper.md`, line 311):
Shrinking the search space strictly decreases the expected number of walk steps to find `x`. -/
theorem cryptanalysisWalkExpectedTime_strictMono_subset {S : Type*} [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (A₁ A₂ : Finset S) (hA₁ : 2 ≤ A₁.card) (hlt : A₁.card < A₂.card)
    {x x₀ : S} (hx₁ : x ∈ A₁) (hx₂ : x ∈ A₂) (hx₀₁ : x₀ ∈ A₁) (hx₀₂ : x₀ ∈ A₂)
    (hne : x₀ ≠ x) :
    expectedAbsorptionTime ({⟨x, hx₁⟩} : Finset A₁) (by simpa using hA₁) ⟨x₀, hx₀₁⟩ <
      expectedAbsorptionTime ({⟨x, hx₂⟩} : Finset A₂) (by simpa using (by omega : 2 ≤ A₂.card))
        ⟨x₀, hx₀₂⟩ := by
  have hA₂ : 2 ≤ A₂.card := by omega
  rw [cryptanalysisWalkExpectedTime_eq A₁ hA₁ hx₁ (x₀ := ⟨x₀, hx₀₁⟩) hne,
    cryptanalysisWalkExpectedTime_eq A₂ hA₂ hx₂ (x₀ := ⟨x₀, hx₀₂⟩) hne]
  have hlt' : (A₁.card : ℝ) < A₂.card := by exact_mod_cast hlt
  linarith

/-- Success probability `1 - (1 - p)^R` of at least one recovery across `R` independent trials
of a randomized attack with single-run success probability `p`. -/
def iteratedAttackSuccessProb (p : ℝ) (R : ℕ) : ℝ :=
  1 - (1 - p) ^ R

/-- Exponential lower bound `1 - exp(-p R) ≤ 1 - (1 - p)^R` for `p ≤ 1`. -/
theorem iteratedAttackSuccessProb_ge_one_sub_exp {p : ℝ} (hp1 : p ≤ 1) (R : ℕ) :
    1 - Real.exp (-(p * R)) ≤ iteratedAttackSuccessProb p R := by
  unfold iteratedAttackSuccessProb
  have hle : 1 - p ≤ Real.exp (-p) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-p)
  have hpow : (1 - p) ^ R ≤ (Real.exp (-p)) ^ R :=
    pow_le_pow_left₀ (sub_nonneg.mpr hp1) hle R
  rw [← Real.exp_nat_mul] at hpow
  have hexp : (R : ℝ) * -p = -(p * R) := by ring
  rw [hexp] at hpow
  linarith

/-- **General Principle 3 (`1 / p` repetition threshold)** (`paper.md`, line 316):
Iterating a random-walk attack with single-run success probability `p ∈ (0, 1]` at least `1 / p`
times guarantees overall success probability at least `1 - e⁻¹ > 1 / 2`. -/
theorem iteratedAttackSuccessProb_at_inv_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {R : ℕ} (hR : p⁻¹ ≤ R) :
    1 / 2 < 1 - Real.exp (-1) ∧ 1 - Real.exp (-1) ≤ iteratedAttackSuccessProb p R := by
  have h1 : 1 - Real.exp (-1) ≤ iteratedAttackSuccessProb p R := by
    have hpR : (1 : ℝ) ≤ p * R := by
      calc
        (1 : ℝ) = p * p⁻¹ := (mul_inv_cancel₀ hp0.ne').symm
        _ ≤ p * R := mul_le_mul_of_nonneg_left hR hp0.le
    have hexp : Real.exp (-(p * R)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith [iteratedAttackSuccessProb_ge_one_sub_exp hp1 R]
  have h2 : (1 / 2 : ℝ) < 1 - Real.exp (-1) := by
    have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hinv : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) he2
    linarith
  exact ⟨h2, h1⟩

/-- Repeated independent trials drive the success probability to `1` whenever `p ∈ (0, 1]`. -/
theorem iteratedAttackSuccessProb_tendsto_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Tendsto (iteratedAttackSuccessProb p) atTop (𝓝 1) := by
  unfold iteratedAttackSuccessProb
  simpa using tendsto_const_nhds.sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp1) (by linarith))

/-- **General Principle 2 (localization conditioning)** (`paper.md`, line 313):
If the secret `x` lies in the finite search subset `A` (`2 ≤ |A|`) with localization probability
`pLoc > 1 / 2`, then running the Section II.2 random walk for `t ≥ 1` steps from `x₀ ≠ x` yields
unconditional recovery probability `pLoc * cryptanalysisWalkHitProb A hx x₀ t` strictly greater
than half the conditional recovery probability. -/
theorem localizedAttack_prob_gt_half {S : Type*} [DecidableEq S] (A : Finset S) (hA : 2 ≤ A.card)
    {x : S} (hx : x ∈ A) {x₀ : A} (hne : x₀.1 ≠ x) {t : ℕ} (ht : 1 ≤ t)
    {pLoc : ℝ} (hLoc : 1 / 2 < pLoc) :
    cryptanalysisWalkHitProb A hx x₀ t / 2 < pLoc * cryptanalysisWalkHitProb A hx x₀ t := by
  have hhit : 0 < cryptanalysisWalkHitProb A hx x₀ t := by
    rw [cryptanalysisWalkHitProb_eq A hA hx hne t]
    have h1 : (2 : ℝ) ≤ A.card := by exact_mod_cast hA
    have hq_nn : (0 : ℝ) ≤ ((A.card : ℝ) - 2) / ((A.card : ℝ) - 1) :=
      div_nonneg (by linarith) (by linarith)
    have hq_lt : ((A.card : ℝ) - 2) / ((A.card : ℝ) - 1) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have hpow : (((A.card : ℝ) - 2) / ((A.card : ℝ) - 1)) ^ t < 1 :=
      pow_lt_one₀ hq_nn hq_lt (by omega)
    linarith
  nlinarith

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Caesar shift cipher on `ZMod m` (`e_k(x) = x + k`, `d_k(y) = y - k`), a concrete non-degenerate
instance of `Cryptosystem`. -/
def caesarCryptosystem (m : ℕ) : Cryptosystem (ZMod m) (ZMod m) (ZMod m) where
  encrypt k x := x + k
  decrypt k y := y - k
  decrypt_encrypt k x := by ring

/-- Concrete non-vacuity witness on the 26-letter Caesar cipher: `Cryptosystem` is inhabited,
a single known plaintext-ciphertext pair uniquely pins down the key `k`, and `toEncScheme` produces
a valid `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`. -/
theorem caesar26_nonvacuity_witness (k x : ZMod 26) :
    knownPlaintextKeys (caesarCryptosystem 26) x ((caesarCryptosystem 26).encrypt k x) = {k} ∧
    Nonempty (Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme (ZMod 26) (ZMod 26) (ZMod 26)) := by
  refine ⟨?_, ⟨(caesarCryptosystem 26).toEncScheme (PMF.pure 0)⟩⟩
  ext k'
  simp only [knownPlaintextKeys, caesarCryptosystem, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h; linear_combination h
  · rintro rfl; rfl

/-- Concrete non-vacuity witness for Section II.2 on `N = Fin 5` with `M = {0, 1}`
(`n = 5, m = 2, n - m = 3 ≥ 2`): all hypotheses of Lemmas 5 & 7 and Theorems 1 & 2 hold jointly,
with `Q` invertible, `I - Q` invertible, `f_{2, 0} = 1 / 2`, and `E[N_2] = 2`. -/
theorem finiteSetWalk_nonvacuity_witness :
    let M : Finset (Fin 5) := {0, 1}
    have hN : 2 ≤ Fintype.card (Fin 5) := by decide
    IsUnit (transientMatrix M) ∧
    IsUnit ((1 : Matrix {x : Fin 5 // x ∉ M} {x : Fin 5 // x ∉ M} ℝ) - transientMatrix M) ∧
    absorptionProb M hN 2 0 = 1 / 2 ∧
    expectedAbsorptionTime M hN 2 = 2 := by
  intro M hN
  have hM : M.Nonempty := ⟨0, by decide⟩
  have h2 : (2 : Fin 5) ∉ M := by decide
  have h0 : (0 : Fin 5) ∈ M := by decide
  have hcardM : M.card = 2 := by decide
  have hcardT : Fintype.card {x : Fin 5 // x ∉ M} = 3 := by decide
  refine ⟨(lemma5_transientMatrix_isUnit_iff M hN).mpr (by omega),
    fundamentalMatrix_isUnit M hN hM, ?_, ?_⟩
  · rw [absorptionProb_eq_inv_card M hN h2 h0, hcardM]
    norm_num
  · rw [expectedAbsorptionTime_eq M hN hM h2, Fintype.card_fin, hcardM]
    norm_num

/-- Concrete non-vacuity witness for Theorem 3 and Grover's algorithm on `N = 16`. -/
theorem grover16_nonvacuity_witness :
    Cslib.Quantum.regProb
      (Cslib.Quantum.run (Cslib.Quantum.grover 16) (Cslib.Quantum.uniform 16)
        (Cslib.Quantum.marked (0 : Fin 16)) 0) 0 = 1 / 16 ∧
    Cslib.Quantum.regProb
      (Cslib.Quantum.run (Cslib.Quantum.grover 16) (Cslib.Quantum.uniform 16)
        (Cslib.Quantum.marked (0 : Fin 16)) 0) 0 <
    Cslib.Quantum.regProb
      (Cslib.Quantum.run (Cslib.Quantum.grover 16) (Cslib.Quantum.uniform 16)
        (Cslib.Quantum.marked (0 : Fin 16)) 1) 0 := by
  refine ⟨by simpa using grover_initial_prob (N := 16) (by decide) 0,
    grover_step_one_increases_prob (N := 16) (by decide) 0⟩

end Papers.arxiv_2309_11997

end

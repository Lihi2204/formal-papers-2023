module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningyi Xie, Xinwei Lee, Dongsheng Cai,
   Yoshiyuki Saito, Nobuyoshi Asai, Hoong Chuin Lau, "A Feasibility-Preserved Quantum
   Approximate Solver for the Capacitated Vehicle Routing Problem", arXiv:2308.08785,
   https://arxiv.org/abs/2308.08785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08785.Mixers
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Resource Evaluation, Pauli-$Z$ Term Count, and Non-Degenerate Witnesses

Formalization of Section 3.6 and the theoretical problem-instance claims of Section 4 of Xie,
Lee, Cai, Saito, Asai, and Lau (`arXiv:2308.08785`, `main.tex:190, 285, 527, 588, 618, 691-692,
697, 746, 761, 768-778, 842, 868-869`), including:

1. **Exact qubit resource count and Hilbert-space dimension** (`main.tex:770-775`): summing the
   six registers `x` ($N^2$), `y` ($N - 1$), `a` ($N - 1$), `d` ($K = \lceil \log_2(Q + \max(q)
   + 1) \rceil$), `c` ($N$), and `r` ($(N - 3) N$) gives `2 * N ^ 2 + K - 2` for $N \ge 3$ and
   `Fintype.card (UEState N K) = 2 ^ totalQubits inst`.
2. **Sign discrepancy in `main.tex:773`** (`literalQubitFormula_discrepancy`): the printed
   formula $2N^2 - K - 2$ differs from the actual 6-register sum $2N^2 + K - 2$ by $2K \ge 2$
   on every instance with $N \ge 3$ (concrete witness: $N = 3, Q = 1$, where $14 \neq 18$).
3. **Exact 3-body Pauli-$Z$ decomposition of $H_{\mathcal{C}}$ (`main.tex:508, 527, 778`)**:
   proving that the Walsh–Hadamard / Pauli-$Z$ coefficient of every 3-body string
   $Z_{a_m} Z_{x_{m, i}} Z_{x_{m+1, j}}$ ($i \neq j$) in `reformulatedCost` equals
   $w_{i, j} / 8$, giving $N(N - 1)^2 = \Theta(N^3)$ distinct nonzero 3-body terms whenever
   inter-customer weights are nonzero (exceeding any quadratic bound $C \cdot N^2$, refuting
   the $\mathcal{O}(N^2)$ claim at `main.tex:527` while preserving the combined $\mathcal{O}(p N^2
   (N + K^2))$ bound at `main.tex:190`).
4. **Circuit gate-count bounds** (`main.tex:190, 588, 618, 691-692, 746, 761, 777-778`):
   exact counts for modular-adder binary decompositions, `[> Q]` MCX gates, Trotterized
   Partialized-Mixer 4-qubit terms, and overall $p$-layer circuit complexity
   $\mathcal{O}(p N^2 (N + K^2))$.
5. **Non-degenerate joint witnesses**:
   - A 3-customer non-degenerate `CVRPInstance 3` simultaneously instantiating decoding
     feasibility/surjectivity, Algorithm 2 lockstep, $U_E$ & $U_P(\gamma)$ correctness, and
     end-to-end Grover / Partialized / Trotterized AOA feasibility preservation.
   - A 4-customer metric `CVRPInstance 4` matching $P1$'s demand/capacity profile
     ($Q = 3, q = [1, 2, 2, 1]$, `main.tex:697, 842, 868-869`) proving that
     $\lceil (\sum q_i) / Q \rceil = 2$, yet a 3-route feasible CVRP solution (realized in our
     encoding space $F$) strictly beats every 2-route feasible solution ($25 < 32$).

## Main definitions

- `xQubits`, `yQubits`, `aQubits`, `dQubits`, `cQubits`, `rQubits`, `totalQubits`: exact qubit
  counts of the six registers of `UEState`.
- `literalQubitFormula`: literal printed formula $2N^2 - K - 2$ (`main.tex:773`).
- `threeBodyTerms`, `pauliSign`, `costThreeBodyFourierCoeff`: 3-body interaction index set and
  exact Walsh–Hadamard / Pauli-$Z$ coefficient $\hat{\mathcal{C}}(a_m, x_{m, i}, x_{m+1, j})$.
- `ueGateCostModel`, `trotterMixerGateCostModel`, `totalCircuitGateCostModel`: explicit gate
  complexity models for $U_E$, mixers, and depth-$p$ CVRP AOA circuits.
- `witnessInstance3`, `p1StyleInstance4`: concrete non-degenerate 3-customer and 4-customer
  metric CVRP instances.

## Main results

- `totalQubits_eq_ge_three`: `totalQubits inst = 2 * N ^ 2 + demandQubits inst - 2` for $N \ge 3$.
- `card_ueState_eq_two_pow_totalQubits`: `Fintype.card (UEState N K) = 2 ^ totalQubits inst`.
- `literalQubitFormula_discrepancy`: proves `literalQubitFormula N inst ≠ totalQubits inst`
  (off by `2 * K ≥ 2`) for all $N \ge 3$, plus concrete $N = 3$ witness (`14 ≠ 18`).
- `card_threeBodyTerms`: `(threeBodyTerms N).card = (N - 1) * (N * (N - 1))`.
- `costThreeBodyFourierCoeff_eq`: exact Pauli-$Z$ coefficient equals $w_{i, j} / 8$.
- `threeBodyTerms_exceed_quadratic`: refutes any $\mathcal{O}(N^2)$ bound on nonzero 3-body
  Pauli-$Z$ terms in $H_{\mathcal{C}}$ (`main.tex:527`).
- `totalCircuitGateCostModel_bound`: $O(p N^2 (N + K^2))$ bound (`main.tex:190`).
- `joint_witness_nondegenerate_3`: simultaneous non-degenerate witness of all main CVRP AOA
  theorems.
- `p1Style_three_routes_beat_two_routes`: concrete 4-customer metric witness where
  $\lceil (\sum q_i) / Q \rceil = 2$ yet a 3-route encoded solution strictly beats every
  2-route feasible solution (`main.tex:285, 842, 868-869`).
-/

public section

namespace Papers.arxiv_2308_08785

open Cslib.Quantum

/-! ### Exact Qubit Register Counts and Sign Discrepancy (`main.tex:770-775`) -/

/-- Number of qubits in register $x$ ($N^2$ qubits, `main.tex:408, 770`). -/
def xQubits (N : ℕ) : ℕ := N ^ 2

/-- Number of qubits in register $y$ ($N - 1$ qubits, `main.tex:420, 770`). -/
def yQubits (N : ℕ) : ℕ := N - 1

/-- Number of qubits in register $a$ ($N - 1$ qubits, `main.tex:534, 770`). -/
def aQubits (N : ℕ) : ℕ := N - 1

/-- Number of qubits in demand register $d$ ($K = \lceil \log_2(Q + \max(q) + 1) \rceil$,
`main.tex:535, 559, 770`). -/
def dQubits {N : ℕ} (inst : CVRPInstance N) : ℕ := demandQubits inst

/-- Number of qubits in customer-tracker register $c$ ($N$ qubits, `main.tex:536, 770`). -/
def cQubits (N : ℕ) : ℕ := N

/-- Number of recovery ancilla qubits in register $r$ ($(N - 3) N$ qubits, `main.tex:690, 770`). -/
def rQubits (N : ℕ) : ℕ := (N - 3) * N

/-- Exact total qubit count across all six registers `(x, y, a, d, c, r)` of `UEState`. -/
def totalQubits {N : ℕ} (inst : CVRPInstance N) : ℕ :=
  xQubits N + yQubits N + aQubits N + dQubits inst + cQubits N + rQubits N

/-- Literal qubit-count expression printed at `main.tex:773`:
$2N^2 - \lceil \log_2(Q + \max(q) + 1) \rceil - 2$ (which has a minus sign before $K$). -/
def literalQubitFormula (N : ℕ) (inst : CVRPInstance N) : ℤ :=
  2 * (N : ℤ) ^ 2 - (demandQubits inst : ℤ) - 2

/-- Repaired closed-form qubit count for $N \ge 3$: $2N^2 + K - 2$ (replacing the minus sign
printed in `main.tex:773` with a plus sign). -/
theorem totalQubits_eq_ge_three {N : ℕ} (hN : 3 ≤ N) (inst : CVRPInstance N) :
    totalQubits inst = 2 * N ^ 2 + demandQubits inst - 2 := by
  unfold totalQubits xQubits yQubits aQubits dQubits cQubits rQubits
  have hr : (N - 3) * N + 3 * N = N ^ 2 := by
    rw [← add_mul, Nat.sub_add_cancel hN, sq]
  have h1 : 2 ≤ N ^ 2 := by nlinarith
  omega

/-- Exact Hilbert-space dimension identity linking the 6-register type `UEState` directly to
`totalQubits inst`: `|UEState N (demandQubits inst)| = 2 ^ totalQubits inst`. -/
theorem card_ueState_eq_two_pow_totalQubits {N : ℕ} (inst : CVRPInstance N) :
    Fintype.card (UEState N (demandQubits inst)) = 2 ^ totalQubits inst := by
  rw [Fintype.card_congr (ueStateEquiv N (demandQubits inst))]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  unfold totalQubits xQubits yQubits aQubits dQubits cQubits rQubits
  simp only [pow_add, pow_mul, sq]
  ring

/-- Universal and concrete disproof of the literal printed qubit formula at `main.tex:773`:
1. For EVERY $N \ge 3$ and EVERY `CVRPInstance N`, the actual 6-register sum `totalQubits inst`
   exceeds `literalQubitFormula N inst` by exactly `2 * demandQubits inst` (hence by at least `2`
   whenever `1 ≤ inst.capacity + maxDemand inst`).
2. Concretely, on a 3-customer unit-demand instance with $Q = 1$, $K = 2$, the actual circuit
   requires $18$ qubits while `literalQubitFormula` gives $14 \neq 18$. -/
theorem literalQubitFormula_discrepancy :
    (∀ {N : ℕ} (_ : 3 ≤ N) (inst : CVRPInstance N),
      (totalQubits inst : ℤ) - literalQubitFormula N inst = 2 * (demandQubits inst : ℤ) ∧
      (1 ≤ inst.capacity + maxDemand inst →
        2 ≤ (totalQubits inst : ℤ) - literalQubitFormula N inst)) ∧
    ∃ inst : CVRPInstance 3,
      demandQubits inst = 2 ∧ totalQubits inst = 18 ∧ literalQubitFormula 3 inst = 14 := by
  constructor
  · intro N hN inst
    have htot := totalQubits_eq_ge_three hN inst
    have hge2 : 2 ≤ 2 * N ^ 2 + demandQubits inst := by nlinarith
    have hdiff : (totalQubits inst : ℤ) - literalQubitFormula N inst =
        2 * (demandQubits inst : ℤ) := by
      rw [htot]
      unfold literalQubitFormula
      rw [Nat.cast_sub hge2]
      push_cast
      ring
    refine ⟨hdiff, fun hpos ↦ ?_⟩
    have hK : 0 < demandQubits inst := demandQubits_pos inst hpos
    omega
  · let inst : CVRPInstance 3 :=
      { weight := fun _ _ ↦ 1
        demand := fun _ ↦ 1
        capacity := 1
        demand_le_capacity := fun _ ↦ le_rfl }
    have hmax : maxDemand inst = 1 :=
      le_antisymm (maxDemand_le_capacity inst) (le_maxDemand inst 0)
    have hK : demandQubits inst = 2 := by
      have hle2 : demandQubits inst ≤ 2 := by
        rw [demandQubits_le_iff, hmax]
        change 1 + 1 < 2 ^ 2
        omega
      have hnotle1 : ¬(demandQubits inst ≤ 1) := by
        rw [demandQubits_le_iff, hmax]
        change ¬(1 + 1 < 2 ^ 1)
        omega
      omega
    refine ⟨inst, hK, ?_, ?_⟩
    · rw [totalQubits_eq_ge_three le_rfl inst, hK]
      rfl
    · unfold literalQubitFormula
      rw [hK]
      norm_num

/-! ### Exact 3-Body Pauli-$Z$ Decomposition of $H_{\mathcal{C}}$ (`main.tex:508, 527, 778`) -/

/-- Set of 3-body interaction triples `(m, i, j)` with `i ≠ j` appearing in `eqn:cx2`
(`main.tex:508`). -/
def threeBodyTerms (N : ℕ) : Finset (Fin (N - 1) × Fin N × Fin N) :=
  Finset.univ.filter fun t ↦ t.2.1 ≠ t.2.2

/-- Exact cardinality of `threeBodyTerms N`: $(N - 1) \cdot N (N - 1) = N(N - 1)^2$. -/
theorem card_threeBodyTerms (N : ℕ) :
    (threeBodyTerms N).card = (N - 1) * (N * (N - 1)) := by
  unfold threeBodyTerms
  have hprod : (Finset.univ.filter fun t : Fin (N - 1) × Fin N × Fin N ↦ t.2.1 ≠ t.2.2) =
      (Finset.univ : Finset (Fin (N - 1))) ×ˢ
        ((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦ p.1 ≠ p.2) := by
    ext ⟨m, i, j⟩
    simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hsdiff : ((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦ p.1 ≠ p.2) =
      (Finset.univ : Finset (Fin N × Fin N)) \
        ((Finset.univ : Finset (Fin N)).image fun i ↦ (i, i)) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [hsdiff, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h),
    Finset.card_univ, Fintype.card_fin]
  cases N with
  | zero => simp
  | succ k => simp [Nat.mul_succ]

/-- Eigenvalue $(-1)^b \in \{+1, -1\}$ of Pauli-$Z$ on bit `b : Bool`. -/
def pauliSign (b : Bool) : ℝ :=
  if b then -1 else 1

private lemma sum_bool_pauliSign : ∑ b : Bool, pauliSign b = 0 := by
  simp [pauliSign]

/-- Toggle three coordinates `(m, i)` and `(m + 1, j)` in `x` and `m` in `a` to `(b₂, b₃, b₁)`. -/
private def setThreeBits {N : ℕ} (m : Fin (N - 1)) (i j : Fin N)
    (x : PermBits N) (a : DecisionBits N) (b₁ b₂ b₃ : Bool) : PermBits N × DecisionBits N :=
  (fun t k ↦
      if t = ⟨m.val, by omega⟩ ∧ k = i then b₂
      else if t = ⟨m.val + 1, by omega⟩ ∧ k = j then b₃
      else x t k,
   Function.update a m b₁)

/-- Exact 3rd-order discrete Walsh–Hadamard derivative of `reformulatedCost` with respect to
`(a_m, x_{m, i}, x_{m+1, j})` (`i ≠ j`): equals `w_{i, j}` identically at EVERY `(x, a)`. -/
private lemma reformulatedCost_threeBody_deriv {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    (m : Fin (N - 1)) {i j : Fin N} (hij : i ≠ j) (x : PermBits N) (a : DecisionBits N) :
    ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
      pauliSign b₁ * pauliSign b₂ * pauliSign b₃ *
        reformulatedCost hN inst
          (setThreeBits m i j x a b₁ b₂ b₃).1 (setThreeBits m i j x a b₁ b₂ b₃).2 =
      inst.weight (customerVertex i) (customerVertex j) := by
  have hindep_b1 : ∀ f : Bool → Bool → ℝ,
      ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
        pauliSign b₁ * pauliSign b₂ * pauliSign b₃ * f b₂ b₃ = 0 := by
    intro f
    have hfac : ∀ b₁ : Bool,
        (∑ b₂ : Bool, ∑ b₃ : Bool, pauliSign b₁ * pauliSign b₂ * pauliSign b₃ * f b₂ b₃) =
        pauliSign b₁ * ∑ b₂ : Bool, ∑ b₃ : Bool, pauliSign b₂ * pauliSign b₃ * f b₂ b₃ := by
      intro b₁
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₃ _ ↦ by ring
    simp_rw [hfac, ← Finset.sum_mul, sum_bool_pauliSign, zero_mul]
  have hindep_b2 : ∀ f : Bool → Bool → ℝ,
      ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
        pauliSign b₁ * pauliSign b₂ * pauliSign b₃ * f b₁ b₃ = 0 := by
    intro f
    refine Finset.sum_eq_zero fun b₁ _ ↦ ?_
    have hfac : ∀ b₂ : Bool,
        (∑ b₃ : Bool, pauliSign b₁ * pauliSign b₂ * pauliSign b₃ * f b₁ b₃) =
        pauliSign b₂ * ∑ b₃ : Bool, pauliSign b₁ * pauliSign b₃ * f b₁ b₃ := by
      intro b₂
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₃ _ ↦ by ring
    simp_rw [hfac, ← Finset.sum_mul, sum_bool_pauliSign, zero_mul]
  have hindep_b3 : ∀ f : Bool → Bool → ℝ,
      ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
        pauliSign b₁ * pauliSign b₂ * pauliSign b₃ * f b₁ b₂ = 0 := by
    intro f
    refine Finset.sum_eq_zero fun b₁ _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ ?_
    have hfac : ∀ b₃ : Bool,
        pauliSign b₁ * pauliSign b₂ * pauliSign b₃ * f b₁ b₂ =
        pauliSign b₃ * (pauliSign b₁ * pauliSign b₂ * f b₁ b₂) := fun b₃ ↦ by ring
    simp_rw [hfac, ← Finset.sum_mul, sum_bool_pauliSign, zero_mul]
  let x' (b₂ b₃ : Bool) : PermBits N :=
    fun t k ↦
      if t = ⟨m.val, by omega⟩ ∧ k = i then b₂
      else if t = ⟨m.val + 1, by omega⟩ ∧ k = j then b₃
      else x t k
  have hset : ∀ b₁ b₂ b₃, setThreeBits m i j x a b₁ b₂ b₃ = (x' b₂ b₃, Function.update a m b₁) :=
    fun _ _ _ ↦ rfl
  simp_rw [hset, reformulatedCost_split, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
      pauliSign b₁ * pauliSign b₂ * pauliSign b₃ *
        ∑ k : Fin N, inst.weight depot (customerVertex k) * bitReal (x' b₂ b₃ ⟨0, hN⟩ k)) = 0 :=
    hindep_b1 _
  have h2 : (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
      pauliSign b₁ * pauliSign b₂ * pauliSign b₃ *
        ∑ k : Fin N, inst.weight (customerVertex k) depot *
          bitReal (x' b₂ b₃ ⟨N - 1, by omega⟩ k)) = 0 :=
    hindep_b1 _
  rw [h1, h2, zero_add, zero_add]
  have hswap : ∀ {ι : Type} [Fintype ι] (f : Bool → Bool → Bool → ι → ℝ),
      (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ t : ι, f b₁ b₂ b₃ t) =
      ∑ t : ι, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, f b₁ b₂ b₃ t := by
    intro ι _ f
    calc
      (∑ b₁, ∑ b₂, ∑ b₃, ∑ t, f b₁ b₂ b₃ t)
          = ∑ b₁, ∑ b₂, ∑ t, ∑ b₃, f b₁ b₂ b₃ t :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ b₁, ∑ t, ∑ b₂, ∑ b₃, f b₁ b₂ b₃ t :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ t, ∑ b₁, ∑ b₂, ∑ b₃, f b₁ b₂ b₃ t := Finset.sum_comm
  -- Second summands (depot returns) vanish at every m'
  have hret1 : (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
      pauliSign b₁ * pauliSign b₂ * pauliSign b₃ *
        ∑ m' : Fin (N - 1),
          bitReal (Function.update a m b₁ m') *
            ∑ k : Fin N, inst.weight (customerVertex k) depot *
              bitReal (x' b₂ b₃ ⟨m'.val, by omega⟩ k)) = 0 := by
    have hpush : ∀ b₁ b₂ b₃,
        pauliSign b₁ * pauliSign b₂ * pauliSign b₃ *
          (∑ m' : Fin (N - 1),
            bitReal (Function.update a m b₁ m') *
              ∑ k : Fin N, inst.weight (customerVertex k) depot *
                bitReal (x' b₂ b₃ ⟨m'.val, by omega⟩ k)) =
        ∑ m' : Fin (N - 1),
          pauliSign b₁ * pauliSign b₂ * pauliSign b₃ *
            (bitReal (Function.update a m b₁ m') *
              ∑ k : Fin N, inst.weight (customerVertex k) depot *
                bitReal (x' b₂ b₃ ⟨m'.val, by omega⟩ k)) := fun _ _ _ ↦ Finset.mul_sum ..
    simp_rw [hpush]
    rw [hswap (fun b₁ b₂ b₃ (m' : Fin (N - 1)) ↦
      pauliSign b₁ * pauliSign b₂ * pauliSign b₃ *
        (bitReal (Function.update a m b₁ m') *
          ∑ k : Fin N, inst.weight (customerVertex k) depot *
            bitReal (x' b₂ b₃ ⟨m'.val, by omega⟩ k)))]
    refine Finset.sum_eq_zero fun m' _ ↦ ?_
    by_cases hm' : m' = m
    · subst m'
      have hx1 : ∀ b₂ b₃ (k : Fin N), x' b₂ b₃ ⟨m.val, by omega⟩ k =
          if k = i then b₂ else x ⟨m.val, by omega⟩ k := fun _ _ k ↦ by simp [x']
      simp_rw [Function.update_self, hx1]
      exact hindep_b3 _
    · simp_rw [Function.update_of_ne hm']
      exact hindep_b1 _
  have hret2 : (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
      pauliSign b₁ * pauliSign b₂ * pauliSign b₃ *
        ∑ m' : Fin (N - 1),
          bitReal (Function.update a m b₁ m') *
            ∑ k : Fin N, inst.weight depot (customerVertex k) *
              bitReal (x' b₂ b₃ ⟨m'.val + 1, by omega⟩ k)) = 0 := by
    have hpush : ∀ b₁ b₂ b₃,
        pauliSign b₁ * pauliSign b₂ * pauliSign b₃ *
          (∑ m' : Fin (N - 1),
            bitReal (Function.update a m b₁ m') *
              ∑ k : Fin N, inst.weight depot (customerVertex k) *
                bitReal (x' b₂ b₃ ⟨m'.val + 1, by omega⟩ k)) =
        ∑ m' : Fin (N - 1),
          pauliSign b₁ * pauliSign b₂ * pauliSign b₃ *
            (bitReal (Function.update a m b₁ m') *
              ∑ k : Fin N, inst.weight depot (customerVertex k) *
                bitReal (x' b₂ b₃ ⟨m'.val + 1, by omega⟩ k)) := fun _ _ _ ↦ Finset.mul_sum ..
    simp_rw [hpush]
    rw [hswap (fun b₁ b₂ b₃ (m' : Fin (N - 1)) ↦
      pauliSign b₁ * pauliSign b₂ * pauliSign b₃ *
        (bitReal (Function.update a m b₁ m') *
          ∑ k : Fin N, inst.weight depot (customerVertex k) *
            bitReal (x' b₂ b₃ ⟨m'.val + 1, by omega⟩ k)))]
    refine Finset.sum_eq_zero fun m' _ ↦ ?_
    by_cases hm' : m' = m
    · subst m'
      have hx2 : ∀ b₂ b₃ (k : Fin N), x' b₂ b₃ ⟨m.val + 1, by omega⟩ k =
          if k = j then b₃ else x ⟨m.val + 1, by omega⟩ k := fun _ _ k ↦ by simp [x']
      simp_rw [Function.update_self, hx2]
      exact hindep_b2 _
    · simp_rw [Function.update_of_ne hm']
      exact hindep_b1 _
  rw [hret1, hret2, add_zero, add_zero]
  -- First summand (3-body sum over m', k ≠ l): only (m', k, l) = (m, i, j) survives!
  let g₂ (b₁ b₂ b₃ : Bool) (m' : Fin (N - 1)) : ℝ :=
    pauliSign b₁ * pauliSign b₂ * pauliSign b₃ *
      ((1 - bitReal (Function.update a m b₁ m')) *
        ∑ k : Fin N, ∑ l : Fin N,
          if k ≠ l then
            inst.weight (customerVertex k) (customerVertex l) *
              bitReal (x' b₂ b₃ ⟨m'.val, by omega⟩ k) *
              bitReal (x' b₂ b₃ ⟨m'.val + 1, by omega⟩ l)
          else 0)
  have hpush2 : ∀ b₁ b₂ b₃,
      pauliSign b₁ * pauliSign b₂ * pauliSign b₃ *
        (∑ m' : Fin (N - 1),
          (1 - bitReal (Function.update a m b₁ m')) *
            ∑ k : Fin N, ∑ l : Fin N,
              if k ≠ l then
                inst.weight (customerVertex k) (customerVertex l) *
                  bitReal (x' b₂ b₃ ⟨m'.val, by omega⟩ k) *
                  bitReal (x' b₂ b₃ ⟨m'.val + 1, by omega⟩ l)
              else 0) =
      ∑ m' : Fin (N - 1), g₂ b₁ b₂ b₃ m' := fun _ _ _ ↦ Finset.mul_sum ..
  simp_rw [hpush2]
  rw [hswap g₂]
  have hm_single : ∀ m' : Fin (N - 1), m' ≠ m →
      (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, g₂ b₁ b₂ b₃ m') = 0 := by
    intro m' hm'
    dsimp only [g₂]
    simp_rw [Function.update_of_ne hm']
    exact hindep_b1 _
  rw [Finset.sum_eq_single m (fun m' _ hm' ↦ hm_single m' hm')
    (fun h ↦ (h (Finset.mem_univ m)).elim)]
  dsimp only [g₂]
  simp_rw [Function.update_self]
  let g₃ (b₁ b₂ b₃ : Bool) (k l : Fin N) : ℝ :=
    pauliSign b₁ * pauliSign b₂ * pauliSign b₃ *
      ((1 - bitReal b₁) *
        if k ≠ l then
          inst.weight (customerVertex k) (customerVertex l) *
            bitReal (if k = i then b₂ else x ⟨m.val, by omega⟩ k) *
            bitReal (if l = j then b₃ else x ⟨m.val + 1, by omega⟩ l)
        else 0)
  have hinner : ∀ b₁ b₂ b₃ : Bool,
      pauliSign b₁ * pauliSign b₂ * pauliSign b₃ *
        ((1 - bitReal b₁) *
          ∑ k : Fin N, ∑ l : Fin N,
            if k ≠ l then
              inst.weight (customerVertex k) (customerVertex l) *
                bitReal (x' b₂ b₃ ⟨m.val, by omega⟩ k) *
                bitReal (x' b₂ b₃ ⟨m.val + 1, by omega⟩ l)
            else 0) =
      ∑ k : Fin N, ∑ l : Fin N, g₃ b₁ b₂ b₃ k l := by
    intro b₁ b₂ b₃
    have hx1 : ∀ k : Fin N, x' b₂ b₃ ⟨m.val, by omega⟩ k =
        if k = i then b₂ else x ⟨m.val, by omega⟩ k := fun k ↦ by simp [x']
    have hx2 : ∀ l : Fin N, x' b₂ b₃ ⟨m.val + 1, by omega⟩ l =
        if l = j then b₃ else x ⟨m.val + 1, by omega⟩ l := fun l ↦ by simp [x']
    simp_rw [hx1, hx2, Finset.mul_sum]
    rfl
  simp_rw [hinner]
  rw [hswap (fun b₁ b₂ b₃ k ↦ ∑ l : Fin N, g₃ b₁ b₂ b₃ k l)]
  have hswap_inner : ∀ k : Fin N,
      (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ l : Fin N, g₃ b₁ b₂ b₃ k l) =
      ∑ l : Fin N, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, g₃ b₁ b₂ b₃ k l := fun k ↦
    hswap (fun b₁ b₂ b₃ l ↦ g₃ b₁ b₂ b₃ k l)
  simp_rw [hswap_inner]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · dsimp only [g₃]
      simp [hij, pauliSign]
    · intro l _ hl
      dsimp only [g₃]
      simp only [hl, ↓reduceIte]
      exact hindep_b3 _
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    dsimp only [g₃]
    simp only [hk, ↓reduceIte]
    exact hindep_b2 _
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Exact global Walsh–Hadamard / Pauli-$Z$ Fourier coefficient of the 3-body string
$Z_{a_m} Z_{x_{m, i}} Z_{x_{m+1, j}}$ in the diagonal cost Hamiltonian $H_{\mathcal{C}}$
(`eqn:cx2`, `main.tex:508, 518`). -/
noncomputable def costThreeBodyFourierCoeff {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    (m : Fin (N - 1)) (i j : Fin N) : ℝ :=
  ((2 : ℝ) ^ (N ^ 2 + (N - 1)))⁻¹ *
    ∑ x : PermBits N, ∑ a : DecisionBits N,
      reformulatedCost hN inst x a *
        pauliSign (a m) * pauliSign (x ⟨m.val, by omega⟩ i) *
        pauliSign (x ⟨m.val + 1, by omega⟩ j)

/-- Exact evaluation of the 3-body Pauli-$Z$ coefficient (`main.tex:508, 518, 527`):
for every $m \in \{0, \dots, N-2\}$ and every $i \neq j$, the coefficient of
$Z_{a_m} Z_{x_{m, i}} Z_{x_{m+1, j}}$ in $H_{\mathcal{C}}$ is identically $w_{i, j} / 8$. -/
theorem costThreeBodyFourierCoeff_eq {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    (m : Fin (N - 1)) {i j : Fin N} (hij : i ≠ j) :
    costThreeBodyFourierCoeff hN inst m i j =
      inst.weight (customerVertex i) (customerVertex j) / 8 := by
  have hm_ne : (⟨m.val, by omega⟩ : Fin N) ≠ ⟨m.val + 1, by omega⟩ := by
    intro h; have hval : m.val = m.val + 1 := congrArg Fin.val h; omega
  let flip (b₁ b₂ b₃ : Bool) (p : PermBits N × DecisionBits N) : PermBits N × DecisionBits N :=
    (fun t k ↦
        if t = ⟨m.val, by omega⟩ ∧ k = i then p.1 t k ^^ b₂
        else if t = ⟨m.val + 1, by omega⟩ ∧ k = j then p.1 t k ^^ b₃
        else p.1 t k,
     Function.update p.2 m (p.2 m ^^ b₁))
  have hflip_inv : ∀ b₁ b₂ b₃, Function.Involutive (flip b₁ b₂ b₃) := by
    intro b₁ b₂ b₃ ⟨x, a⟩
    ext t k
    · dsimp only [flip]
      by_cases h1 : t = ⟨m.val, by omega⟩ ∧ k = i
      · simp [h1]
      · by_cases h2 : t = ⟨m.val + 1, by omega⟩ ∧ k = j
        · simp [h2]
        · simp [h1, h2]
    · dsimp only [flip]
      by_cases hk : t = m
      · subst hk; simp
      · simp [Function.update_of_ne hk]
  let f (p : PermBits N × DecisionBits N) : ℝ :=
    reformulatedCost hN inst p.1 p.2 *
      pauliSign (p.2 m) * pauliSign (p.1 ⟨m.val, by omega⟩ i) *
      pauliSign (p.1 ⟨m.val + 1, by omega⟩ j)
  have hsum_inv : ∀ b₁ b₂ b₃ : Bool,
      ∑ p : PermBits N × DecisionBits N, f (flip b₁ b₂ b₃ p) =
      ∑ p : PermBits N × DecisionBits N, f p := by
    intro b₁ b₂ b₃
    exact Fintype.sum_equiv
      ⟨flip b₁ b₂ b₃, flip b₁ b₂ b₃, hflip_inv b₁ b₂ b₃, hflip_inv b₁ b₂ b₃⟩ _ _ (fun _ ↦ rfl)
  have h8 : 8 * ∑ p : PermBits N × DecisionBits N, f p =
      ∑ p : PermBits N × DecisionBits N,
        ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, f (flip b₁ b₂ b₃ p) := by
    have hconst : ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
        ∑ p : PermBits N × DecisionBits N, f (flip b₁ b₂ b₃ p) =
        8 * ∑ p : PermBits N × DecisionBits N, f p := by
      simp_rw [hsum_inv]
      simp [Finset.sum_const]
      ring
    rw [← hconst]
    calc
      (∑ b₁, ∑ b₂, ∑ b₃, ∑ p, f (flip b₁ b₂ b₃ p))
          = ∑ b₁, ∑ b₂, ∑ p, ∑ b₃, f (flip b₁ b₂ b₃ p) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ b₁, ∑ p, ∑ b₂, ∑ b₃, f (flip b₁ b₂ b₃ p) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p, ∑ b₁, ∑ b₂, ∑ b₃, f (flip b₁ b₂ b₃ p) := Finset.sum_comm
  have hpoint : ∀ p : PermBits N × DecisionBits N,
      (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, f (flip b₁ b₂ b₃ p)) =
      inst.weight (customerVertex i) (customerVertex j) := by
    intro ⟨x, a⟩
    let eqv : Bool × Bool × Bool ≃ Bool × Bool × Bool :=
      { toFun := fun t ↦ (a m ^^ t.1, x ⟨m.val, by omega⟩ i ^^ t.2.1,
          x ⟨m.val + 1, by omega⟩ j ^^ t.2.2)
        invFun := fun t ↦ (a m ^^ t.1, x ⟨m.val, by omega⟩ i ^^ t.2.1,
          x ⟨m.val + 1, by omega⟩ j ^^ t.2.2)
        left_inv := fun ⟨_, _, _⟩ ↦ by simp
        right_inv := fun ⟨_, _, _⟩ ↦ by simp }
    have hreidx : (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, f (flip b₁ b₂ b₃ (x, a))) =
        ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
          pauliSign b₁ * pauliSign b₂ * pauliSign b₃ *
            reformulatedCost hN inst
              (setThreeBits m i j x a b₁ b₂ b₃).1 (setThreeBits m i j x a b₁ b₂ b₃).2 := by
      have h1 : (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, f (flip b₁ b₂ b₃ (x, a))) =
          ∑ t : Bool × Bool × Bool, f (flip t.1 t.2.1 t.2.2 (x, a)) := by
        simp [Fintype.sum_prod_type]
      have h2 : (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
            pauliSign b₁ * pauliSign b₂ * pauliSign b₃ *
              reformulatedCost hN inst
                (setThreeBits m i j x a b₁ b₂ b₃).1 (setThreeBits m i j x a b₁ b₂ b₃).2) =
          ∑ t : Bool × Bool × Bool,
            pauliSign t.1 * pauliSign t.2.1 * pauliSign t.2.2 *
              reformulatedCost hN inst
                (setThreeBits m i j x a t.1 t.2.1 t.2.2).1
                (setThreeBits m i j x a t.1 t.2.1 t.2.2).2 := by
        simp [Fintype.sum_prod_type]
      rw [h1, h2]
      refine Fintype.sum_equiv eqv _ _ fun ⟨b₁, b₂, b₃⟩ ↦ ?_
      have hflip_eq : flip b₁ b₂ b₃ (x, a) =
          setThreeBits m i j x a (a m ^^ b₁) (x ⟨m.val, by omega⟩ i ^^ b₂)
            (x ⟨m.val + 1, by omega⟩ j ^^ b₃) := by
        ext t k
        · dsimp only [flip, setThreeBits]
          by_cases h1' : t = ⟨m.val, by omega⟩ ∧ k = i
          · rcases h1' with ⟨rfl, rfl⟩; simp
          · by_cases h2' : t = ⟨m.val + 1, by omega⟩ ∧ k = j
            · rcases h2' with ⟨rfl, rfl⟩; simp [hm_ne.symm]
            · simp [h1', h2']
        · rfl
      dsimp only [f, eqv, Equiv.coe_fn_mk]
      rw [hflip_eq]
      have hs1 : (setThreeBits m i j x a (a m ^^ b₁) (x ⟨m.val, by omega⟩ i ^^ b₂)
          (x ⟨m.val + 1, by omega⟩ j ^^ b₃)).2 m = (a m ^^ b₁) := by
        simp only [setThreeBits, Function.update_self]
      have hs2 : (setThreeBits m i j x a (a m ^^ b₁) (x ⟨m.val, by omega⟩ i ^^ b₂)
          (x ⟨m.val + 1, by omega⟩ j ^^ b₃)).1 ⟨m.val, by omega⟩ i =
          (x ⟨m.val, by omega⟩ i ^^ b₂) := by
        simp only [setThreeBits, and_self, ↓reduceIte]
      have hs3 : (setThreeBits m i j x a (a m ^^ b₁) (x ⟨m.val, by omega⟩ i ^^ b₂)
          (x ⟨m.val + 1, by omega⟩ j ^^ b₃)).1 ⟨m.val + 1, by omega⟩ j =
          (x ⟨m.val + 1, by omega⟩ j ^^ b₃) := by
        simp only [setThreeBits, hm_ne.symm, false_and, ↓reduceIte, and_self]
      rw [hs1, hs2, hs3]
      ring
    rw [hreidx]
    exact reformulatedCost_threeBody_deriv hN inst m hij x a
  simp_rw [hpoint] at h8
  have hcard : (Fintype.card (PermBits N × DecisionBits N) : ℝ) = (2 : ℝ) ^ (N ^ 2 + (N - 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [pow_add, ← pow_mul, sq]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at h8
  unfold costThreeBodyFourierCoeff
  have hsum_eq : (∑ x : PermBits N, ∑ a : DecisionBits N,
        reformulatedCost hN inst x a *
          pauliSign (a m) * pauliSign (x ⟨m.val, by omega⟩ i) *
          pauliSign (x ⟨m.val + 1, by omega⟩ j)) =
      ∑ p : PermBits N × DecisionBits N, f p := by
    rw [Fintype.sum_prod_type]
  rw [hsum_eq]
  have hpow_ne : ((2 : ℝ) ^ (N ^ 2 + (N - 1))) ≠ 0 := by positivity
  have hsol : ∑ p : PermBits N × DecisionBits N, f p =
      (2 : ℝ) ^ (N ^ 2 + (N - 1)) * inst.weight (customerVertex i) (customerVertex j) / 8 := by
    linarith
  rw [hsol]
  field_simp [hpow_ne]

/-- Refutation of the $\mathcal{O}(N^2)$ claim for $e^{-i\gamma H_{\mathcal{C}}}$ at
`main.tex:527`: on any `CVRPInstance N` with strictly positive inter-customer weights, ALL
$N(N - 1)^2$ distinct 3-body Pauli-$Z$ strings $Z_{a_m} Z_{x_{m, i}} Z_{x_{m+1, j}}$ ($i \neq j$)
have strictly positive Fourier coefficient $w_{i, j} / 8$, and for every constant $C : \mathbb{N}$
there exists $N$ (`N = C + 3`) where this cubic count strictly exceeds $C \cdot N^2$. -/
theorem threeBodyTerms_exceed_quadratic :
    (∀ {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N),
      (∀ i j : Fin N, i ≠ j → 0 < inst.weight (customerVertex i) (customerVertex j)) →
      ∀ t ∈ threeBodyTerms N,
        0 < costThreeBodyFourierCoeff hN inst t.1 t.2.1 t.2.2) ∧
    ∀ C : ℕ, ∃ N : ℕ, C * N ^ 2 < (threeBodyTerms N).card := by
  constructor
  · intro N hN inst hpos t ht
    have hij : t.2.1 ≠ t.2.2 := (Finset.mem_filter.mp ht).2
    rw [costThreeBodyFourierCoeff_eq hN inst t.1 hij]
    linarith [hpos t.2.1 t.2.2 hij]
  · intro C
    refine ⟨C + 3, ?_⟩
    rw [card_threeBodyTerms]
    have hsub : C + 3 - 1 = C + 2 := by omega
    rw [hsub]
    nlinarith

/-! ### Circuit Gate-Count Upper Bounds (`main.tex:190, 588, 618, 691-692, 746, 761, 777-778`) -/

/-- The binary decomposition of $[+q]_K$ uses at most $K$ power-of-two adders $[+2^k]_K$
(`main.tex:576, 588`). -/
theorem modAdd_binary_factor_count_le (K q : ℕ) :
    ((Finset.range K).filter fun k ↦ q.testBit k).card ≤ K := by
  calc
    ((Finset.range K).filter fun k ↦ q.testBit k).card
        ≤ (Finset.range K).card := Finset.card_filter_le _ _
    _ = K := Finset.card_range K

/-- Elementary-gate count model for $U_E$ (`main.tex:588, 618, 691-692`):
at each of the $N$ time steps, logging demand ($N K^2$), threshold comparison ($K^2$),
demand recovery ($N K^2$), and customer recovery/logging ($2 N$). -/
def ueGateCostModel (N K : ℕ) : ℕ :=
  N * (2 * N * K ^ 2 + K ^ 2 + 2 * N)

/-- Elementary-gate count model for one phase-separation layer $U_P(\gamma) = U_E^\dagger
e^{-i\gamma H_{\mathcal{C}}} U_E$ accounting for both $U_E / U_E^\dagger$ and the cubic
$N(N-1)^2$ 3-body Pauli-$Z$ rotations in $e^{-i\gamma H_{\mathcal{C}}}$. -/
def phaseSepGateCostModel (N K : ℕ) : ℕ :=
  2 * ueGateCostModel N K + 4 * (threeBodyTerms N).card + 4 * N ^ 2

/-- Elementary-gate count model for the depth-$p$ CVRP AOA circuit (`main.tex:190`):
$p$ layers of phase separation plus an $\mathcal{O}(N^3)$ mixer (either Grover or Partialized). -/
def totalCircuitGateCostModel (p N K : ℕ) : ℕ :=
  p * (phaseSepGateCostModel N K + N ^ 3)

/-- Combined $p$-layer gate-complexity upper bound (`main.tex:190`):
despite the cubic 3-body term count in $H_{\mathcal{C}}$, the total $p$-layer circuit size
remains $\mathcal{O}(p N^2 (N + K^2))$ (explicitly $\le 15 p N^2 (N + K^2)$ for $N, K \ge 1$). -/
theorem totalCircuitGateCostModel_bound {p N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) :
    totalCircuitGateCostModel p N K ≤ 15 * p * N ^ 2 * (N + K ^ 2) := by
  unfold totalCircuitGateCostModel phaseSepGateCostModel ueGateCostModel
  rw [card_threeBodyTerms]
  have h1 : N - 1 ≤ N := Nat.sub_le N 1
  have h3body : (N - 1) * (N * (N - 1)) ≤ N ^ 3 := by
    calc
      (N - 1) * (N * (N - 1)) ≤ N * (N * N) := by
        exact Nat.mul_le_mul h1 (Nat.mul_le_mul_left N h1)
      _ = N ^ 3 := by ring
  have hN2 : N ^ 2 ≤ N ^ 3 := by
    calc
      N ^ 2 = 1 * N ^ 2 := by ring
      _ ≤ N * N ^ 2 := Nat.mul_le_mul_right _ hN
      _ = N ^ 3 := by ring
  have hNK2 : N * K ^ 2 ≤ N ^ 2 * K ^ 2 := by
    calc
      N * K ^ 2 = 1 * (N * K ^ 2) := by ring
      _ ≤ N * (N * K ^ 2) := Nat.mul_le_mul_right _ hN
      _ = N ^ 2 * K ^ 2 := by ring
  have hlayer : 2 * (N * (2 * N * K ^ 2 + K ^ 2 + 2 * N)) +
      4 * ((N - 1) * (N * (N - 1))) + 4 * N ^ 2 + N ^ 3 ≤
      15 * N ^ 2 * (N + K ^ 2) := by
    have hK2 : 1 ≤ K ^ 2 := by nlinarith
    have hN2K2 : N ^ 2 ≤ N ^ 2 * K ^ 2 := Nat.le_mul_of_pos_right _ hK2
    nlinarith
  calc
    p * (2 * (N * (2 * N * K ^ 2 + K ^ 2 + 2 * N)) +
        4 * ((N - 1) * (N * (N - 1))) + 4 * N ^ 2 + N ^ 3)
        ≤ p * (15 * N ^ 2 * (N + K ^ 2)) := Nat.mul_le_mul_left p hlayer
    _ = 15 * p * N ^ 2 * (N + K ^ 2) := by ring

/-! ### Non-Degenerate Joint Witnesses & 4-Customer Vehicle-Count Theorem -/

/-- Non-degenerate 3-customer metric `CVRPInstance 3` with distinct demands `![1, 2, 1]`,
capacity `Q = 3`, and strictly positive symmetric pairwise distances. -/
def witnessInstance3 : CVRPInstance 3 where
  weight u v := if u = v then 0 else if u = depot ∨ v = depot then 3 else 2
  demand := ![1, 2, 1]
  capacity := 3
  demand_le_capacity i := by fin_cases i <;> decide

/-- Joint non-degenerate witness simultaneously exercising all core definitions and theorems of
the formalization (`Defs`, `Decoding`, `ConditionCircuit`, `AOA`, `Mixers`, `Resources`) on a
non-trivial 3-customer CVRP instance with depth-$1$ Grover, Partialized, and Trotterized
Partialized Mixers. -/
theorem joint_witness_nondegenerate_3 :
    let hN : 0 < 3 := by decide
    let x : PermBits 3 := matrixOfPerm (1 : Equiv.Perm (Fin 3))
    let y : DecisionBits 3 := fun _ ↦ false
    IsPermMatrix x ∧
    IsFeasibleSolution witnessInstance3 (decodeRoutes hN witnessInstance3 x y) ∧
    conditionEncode witnessInstance3 x y = decodeReturns hN witnessInstance3 x y ∧
    reformulatedCost hN witnessInstance3 x (conditionEncode witnessInstance3 x y) =
      encodingCost hN witnessInstance3 (x, y) ∧
    (uePerm witnessInstance3 (ueZeroAncilla x y)).a = conditionEncode witnessInstance3 x y ∧
    feasibilityRatio (feasibleSet 3)
      (aoaState 1 (phaseSepDiag (encodingCost hN witnessInstance3))
        (groverMixer (feasibleSet 3)) (uniformFeasibleState (feasibleSet 3))
        (fun _ ↦ 1) (fun _ ↦ 1)) = 1 ∧
    feasibilityRatio (feasibleSet 3)
      (aoaState 1 (phaseSepDiag (encodingCost hN witnessInstance3))
        (partializedMixer 3) (uniformFeasibleState (feasibleSet 3))
        (fun _ ↦ 1) (fun _ ↦ 1)) = 1 ∧
    feasibilityRatio (feasibleSet 3)
      (aoaState 1 (phaseSepDiag (encodingCost hN witnessInstance3))
        (trotterPartializedMixer 3) (uniformFeasibleState (feasibleSet 3))
        (fun _ ↦ 1) (fun _ ↦ 1)) = 1 := by
  intro hN x y
  have hx : IsPermMatrix x := matrixOfPerm_isPermMatrix (1 : Equiv.Perm (Fin 3))
  refine ⟨hx,
    decodeRoutes_feasible hN witnessInstance3 (y := y) hx,
    conditionEncode_eq_decodeReturns hN witnessInstance3 hx y,
    reformulatedCost_eq_encodingCost hN witnessInstance3 hx y,
    (uePerm_correct hN witnessInstance3 hx y).2.2,
    (cvrpUE_groverAOA_end_to_end hN witnessInstance3 1 (fun _ ↦ 1) (fun _ ↦ 1)).2.1,
    (cvrpUE_partializedAOA_feasibilityRatio_eq_one hN witnessInstance3 1 (fun _ ↦ 1)
      (fun _ ↦ 1)).2,
    (cvrpUE_trotterPartializedAOA_feasibilityRatio_eq_one hN witnessInstance3 1 (fun _ ↦ 1)
      (fun _ ↦ 1)).2⟩

/-- 4-customer symmetric metric `CVRPInstance 4` matching $P1$'s exact capacity ($Q = 3$) and
demand profile ($q = [1, 2, 2, 1]$, `main.tex:697, 842, 868-869`): customers `0, 3` sit South
of the depot at distance `4` (and distance `1` apart), while customers `1, 2` sit North at
distance `4` (and distance `8` from `{0, 3}`), satisfying the triangle inequality everywhere. -/
def p1StyleInstance4 : CVRPInstance 4 where
  weight u v :=
    if u = v then 0
    else if u = depot ∨ v = depot then 4
    else if (u = customerVertex (0 : Fin 4) ∧ v = customerVertex (3 : Fin 4)) ∨
        (u = customerVertex (3 : Fin 4) ∧ v = customerVertex (0 : Fin 4)) then 1
    else if (u = customerVertex (1 : Fin 4) ∧ v = customerVertex (2 : Fin 4)) ∨
        (u = customerVertex (2 : Fin 4) ∧ v = customerVertex (1 : Fin 4)) then 1
    else 8
  demand := ![1, 2, 2, 1]
  capacity := 3
  demand_le_capacity i := by fin_cases i <;> decide

private lemma routeDemand_eq_map_sum {N : ℕ} (inst : CVRPInstance N) (r : List (Fin N)) :
    routeDemand inst r = (r.map inst.demand).sum := by
  induction r with
  | nil => simp
  | cons c cs ih => simp [ih]

private lemma routeDemand_eq_sum_toFinset {N : ℕ} (inst : CVRPInstance N) {r : List (Fin N)}
    (hr : r.Nodup) :
    routeDemand inst r = ∑ x ∈ r.toFinset, inst.demand x := by
  rw [routeDemand_eq_map_sum, List.sum_toFinset _ hr]

private lemma p1Style_demand_subset_le {r : List (Fin 4)} (hr_nodup : r.Nodup)
    (hr_cap : routeDemand p1StyleInstance4 r ≤ 3) {S : Finset (Fin 4)}
    (hS : S ⊆ r.toFinset) :
    ∑ x ∈ S, p1StyleInstance4.demand x ≤ 3 := by
  calc
    ∑ x ∈ S, p1StyleInstance4.demand x
        ≤ ∑ x ∈ r.toFinset, p1StyleInstance4.demand x := Finset.sum_le_sum_of_subset hS
    _ = routeDemand p1StyleInstance4 r :=
        (routeDemand_eq_sum_toFinset p1StyleInstance4 hr_nodup).symm
    _ ≤ 3 := hr_cap

private lemma p1Style_not_both12 {r : List (Fin 4)} (hr_nodup : r.Nodup)
    (hr_cap : routeDemand p1StyleInstance4 r ≤ 3) :
    ¬((1 : Fin 4) ∈ r ∧ (2 : Fin 4) ∈ r) := by
  rintro ⟨h1, h2⟩
  have hsub : ({1, 2} : Finset (Fin 4)) ⊆ r.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [List.mem_toFinset]
    rcases hx with rfl | rfl <;> assumption
  have hle := p1Style_demand_subset_le hr_nodup hr_cap hsub
  have hsum : ∑ x ∈ ({1, 2} : Finset (Fin 4)), p1StyleInstance4.demand x = 4 := by decide
  omega

private lemma p1Style_not_all03_with_heavy {r : List (Fin 4)} (hr_nodup : r.Nodup)
    (hr_cap : routeDemand p1StyleInstance4 r ≤ 3)
    (h12 : (1 : Fin 4) ∈ r ∨ (2 : Fin 4) ∈ r) :
    ¬((0 : Fin 4) ∈ r ∧ (3 : Fin 4) ∈ r) := by
  rintro ⟨h0, h3⟩
  rcases h12 with h1 | h2
  · have hsub : ({1, 0, 3} : Finset (Fin 4)) ⊆ r.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [List.mem_toFinset]
      rcases hx with rfl | rfl | rfl <;> assumption
    have hle := p1Style_demand_subset_le hr_nodup hr_cap hsub
    have hsum : ∑ x ∈ ({1, 0, 3} : Finset (Fin 4)), p1StyleInstance4.demand x = 4 := by decide
    omega
  · have hsub : ({2, 0, 3} : Finset (Fin 4)) ⊆ r.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [List.mem_toFinset]
      rcases hx with rfl | rfl | rfl <;> assumption
    have hle := p1Style_demand_subset_le hr_nodup hr_cap hsub
    have hsum : ∑ x ∈ ({2, 0, 3} : Finset (Fin 4)), p1StyleInstance4.demand x = 4 := by decide
    omega

private lemma p1Style_heavy_pair_cost {r : List (Fin 4)} (hr_nodup : r.Nodup)
    (hr_cap : routeDemand p1StyleInstance4 r ≤ 3) {h l : Fin 4}
    (hh : h = 1 ∨ h = 2) (hl : l = 0 ∨ l = 3) (hhr : h ∈ r) (hlr : l ∈ r) :
    16 ≤ edgeListCost p1StyleInstance4 (routeEdges r) := by
  have hnot12 := p1Style_not_both12 hr_nodup hr_cap
  have hnot03 := p1Style_not_all03_with_heavy hr_nodup hr_cap
    (hh.elim (fun e ↦ Or.inl (e ▸ hhr)) (fun e ↦ Or.inr (e ▸ hhr)))
  have hEq : r.toFinset = {h, l} := by
    ext x
    rw [List.mem_toFinset]
    rcases hh with rfl | rfl <;> rcases hl with rfl | rfl <;>
      (fin_cases x <;> simp_all)
  have hcard : r.length = 2 := by
    have h := congrArg Finset.card hEq
    rw [List.toFinset_card_of_nodup hr_nodup] at h
    rcases hh with rfl | rfl <;> rcases hl with rfl | rfl <;>
      exact h.trans (by decide)
  rcases List.length_eq_two.mp hcard with ⟨a, b, rfl⟩
  have hab : a ≠ b := by
    rw [List.nodup_cons] at hr_nodup
    intro heq; exact hr_nodup.1 (by simp [heq])
  have hcost_pair : ∀ x y : Fin 4, x ≠ y →
      (x = 1 ∨ x = 2 ∨ y = 1 ∨ y = 2) → (x = 0 ∨ x = 3 ∨ y = 0 ∨ y = 3) →
      edgeListCost p1StyleInstance4 (routeEdges [x, y]) = 16 := by
    intro x y hxy hxh hxl
    rw [routeEdges_cons, routeTailEdges_cons, routeTailEdges_nil,
      edgeListCost_cons, edgeListCost_cons, edgeListCost_cons, edgeListCost_nil]
    fin_cases x <;> fin_cases y <;>
      simp [p1StyleInstance4] at hxy hxh hxl ⊢ <;> norm_num
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hhr hlr
  have hEqCost : edgeListCost p1StyleInstance4 (routeEdges [a, b]) = 16 :=
    hcost_pair a b hab (by rcases hh with rfl | rfl <;> rcases hhr with rfl | rfl <;> tauto)
      (by rcases hl with rfl | rfl <;> rcases hlr with rfl | rfl <;> tauto)
  linarith

/-- Theoretical formalization of the $P1$ fixed-vehicle-count obstruction (`main.tex:285, 697,
842, 868-869`): on the 4-customer symmetric metric instance `p1StyleInstance4` with $Q = 3$ and
demands $q = [1, 2, 2, 1]$,
1. The lower-bound vehicle count is $\lceil (\sum_{i=1}^4 q_i) / Q \rceil = 2$.
2. There exists a 3-route feasible CVRP solution `[[0, 3], [1], [2]]` of total cost `25`,
   which IS realized by a feasible encoding `(x, y) ∈ feasibleSet 4` under Algorithm 1.
3. EVERY 2-route feasible CVRP solution has total cost $\ge 32 > 25$; thus any QUBO search
   space restricted to $K = \lceil (\sum q_i) / Q \rceil = 2$ vehicles omits the optimum. -/
theorem p1Style_three_routes_beat_two_routes :
    ((∑ i : Fin 4, p1StyleInstance4.demand i) + p1StyleInstance4.capacity - 1) /
        p1StyleInstance4.capacity = 2 ∧
    (∃ z ∈ feasibleSet 4,
      (decodeRoutes (by decide : 0 < 4) p1StyleInstance4 z.1 z.2).length = 3 ∧
      encodingCost (by decide : 0 < 4) p1StyleInstance4 z = 25) ∧
    ∀ routes : List (List (Fin 4)),
      IsFeasibleSolution p1StyleInstance4 routes →
      routes.length ≤ 2 →
      32 ≤ solutionCost p1StyleInstance4 routes := by
  refine ⟨by decide, ?_, ?_⟩
  · let r3 : List (List (Fin 4)) := [[(0 : Fin 4), (3 : Fin 4)], [(1 : Fin 4)], [(2 : Fin 4)]]
    have hr3_feas : IsFeasibleSolution p1StyleInstance4 r3 := by
      refine ⟨?_, ?_, ?_⟩
      · intro r hr
        simp only [r3, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> decide
      · refine (List.perm_ext_iff_of_nodup (by decide) (List.nodup_finRange 4)).mpr fun i ↦ ?_
        fin_cases i <;> decide
      · intro r hr
        simp only [r3, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp [p1StyleInstance4]
    obtain ⟨z, hz, hdec, hcost⟩ :=
      decodeRoutes_surjective (by decide : 0 < 4) p1StyleInstance4 hr3_feas
    refine ⟨z, hz, ?_, ?_⟩
    · rw [hdec]; rfl
    · rw [hcost, solutionCost_eq_edgeListCost]
      dsimp only [r3]
      rw [solutionEdges_cons, solutionEdges_cons, solutionEdges_cons, solutionEdges_nil,
        List.append_nil, edgeListCost_append, edgeListCost_append]
      rw [routeEdges_cons, routeTailEdges_cons, routeTailEdges_nil,
        routeEdges_cons, routeTailEdges_nil,
        routeEdges_cons, routeTailEdges_nil]
      simp [edgeListCost_cons, edgeListCost_nil, p1StyleInstance4]
      norm_num
  · intro routes hfeas hlen
    obtain ⟨_, hperm, hcap⟩ := hfeas
    have hnodup_flat : routes.flatten.Nodup :=
      (List.Perm.nodup_iff hperm).mpr (List.nodup_finRange 4)
    have hall_mem : ∀ i : Fin 4, i ∈ routes.flatten := fun i ↦
      hperm.mem_iff.mpr (List.mem_finRange i)
    -- Cannot have 0 or 1 routes because total demand is 6 > 3 = capacity
    have htotal_demand : (routes.map (routeDemand p1StyleInstance4)).sum = 6 := by
      have hflat_dem : ∀ l : List (List (Fin 4)),
          (l.flatten.map p1StyleInstance4.demand).sum =
            (l.map (routeDemand p1StyleInstance4)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons r rs ih =>
          simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons, routeDemand_eq_map_sum, ih]
      rw [← hflat_dem routes]
      have hset : routes.flatten.toFinset = Finset.univ := by
        ext i; simp [List.mem_toFinset, hall_mem i]
      rw [← List.sum_toFinset _ hnodup_flat, hset]
      decide
    have hlen2 : routes.length = 2 := by
      have hbound : ∀ l : List (List (Fin 4)),
          (∀ r ∈ l, routeDemand p1StyleInstance4 r ≤ 3) →
          (l.map (routeDemand p1StyleInstance4)).sum ≤ 3 * l.length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons r rs ih =>
          intro hle
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hle r List.mem_cons_self
          have h2 := ih fun r' hr' ↦ hle r' (List.mem_cons_of_mem r hr')
          omega
      have := hbound routes hcap
      omega
    rcases List.length_eq_two.mp hlen2 with ⟨r₁, r₂, rfl⟩
    have hr1_cap : routeDemand p1StyleInstance4 r₁ ≤ 3 := hcap r₁ List.mem_cons_self
    have hr2_cap : routeDemand p1StyleInstance4 r₂ ≤ 3 :=
      hcap r₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hr1_nd : r₁.Nodup := by
      have := hnodup_flat
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.nodup_append] at this
      exact this.1
    have hr2_nd : r₂.Nodup := by
      have := hnodup_flat
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.nodup_append] at this
      exact this.2.1
    have hmem_split : ∀ i : Fin 4, i ∈ r₁ ∨ i ∈ r₂ := fun i ↦ by simpa using hall_mem i
    rw [solutionCost_eq_edgeListCost, solutionEdges_cons, solutionEdges_cons, solutionEdges_nil,
      List.append_nil, edgeListCost_append]
    rcases hmem_split 1 with h1r1 | h1r2
    · have h2r2 : (2 : Fin 4) ∈ r₂ :=
        (hmem_split 2).resolve_left fun h2r1 ↦ p1Style_not_both12 hr1_nd hr1_cap ⟨h1r1, h2r1⟩
      have h03_r1 : (0 : Fin 4) ∈ r₁ ∨ (3 : Fin 4) ∈ r₁ := by
        by_contra h
        push Not at h
        have h0r2 : (0 : Fin 4) ∈ r₂ := (hmem_split 0).resolve_left h.1
        have h3r2 : (3 : Fin 4) ∈ r₂ := (hmem_split 3).resolve_left h.2
        exact p1Style_not_all03_with_heavy hr2_nd hr2_cap (Or.inr h2r2) ⟨h0r2, h3r2⟩
      have h03_r2 : (0 : Fin 4) ∈ r₂ ∨ (3 : Fin 4) ∈ r₂ := by
        by_contra h
        push Not at h
        have h0r1 : (0 : Fin 4) ∈ r₁ := (hmem_split 0).resolve_right h.1
        have h3r1 : (3 : Fin 4) ∈ r₁ := (hmem_split 3).resolve_right h.2
        exact p1Style_not_all03_with_heavy hr1_nd hr1_cap (Or.inl h1r1) ⟨h0r1, h3r1⟩
      have hc1 : 16 ≤ edgeListCost p1StyleInstance4 (routeEdges r₁) := by
        rcases h03_r1 with h0 | h3
        · exact p1Style_heavy_pair_cost hr1_nd hr1_cap (Or.inl rfl) (Or.inl rfl) h1r1 h0
        · exact p1Style_heavy_pair_cost hr1_nd hr1_cap (Or.inl rfl) (Or.inr rfl) h1r1 h3
      have hc2 : 16 ≤ edgeListCost p1StyleInstance4 (routeEdges r₂) := by
        rcases h03_r2 with h0 | h3
        · exact p1Style_heavy_pair_cost hr2_nd hr2_cap (Or.inr rfl) (Or.inl rfl) h2r2 h0
        · exact p1Style_heavy_pair_cost hr2_nd hr2_cap (Or.inr rfl) (Or.inr rfl) h2r2 h3
      linarith
    · have h2r1 : (2 : Fin 4) ∈ r₁ :=
        (hmem_split 2).resolve_right fun h2r2 ↦ p1Style_not_both12 hr2_nd hr2_cap ⟨h1r2, h2r2⟩
      have h03_r1 : (0 : Fin 4) ∈ r₁ ∨ (3 : Fin 4) ∈ r₁ := by
        by_contra h
        push Not at h
        have h0r2 : (0 : Fin 4) ∈ r₂ := (hmem_split 0).resolve_left h.1
        have h3r2 : (3 : Fin 4) ∈ r₂ := (hmem_split 3).resolve_left h.2
        exact p1Style_not_all03_with_heavy hr2_nd hr2_cap (Or.inl h1r2) ⟨h0r2, h3r2⟩
      have h03_r2 : (0 : Fin 4) ∈ r₂ ∨ (3 : Fin 4) ∈ r₂ := by
        by_contra h
        push Not at h
        have h0r1 : (0 : Fin 4) ∈ r₁ := (hmem_split 0).resolve_right h.1
        have h3r1 : (3 : Fin 4) ∈ r₁ := (hmem_split 3).resolve_right h.2
        exact p1Style_not_all03_with_heavy hr1_nd hr1_cap (Or.inr h2r1) ⟨h0r1, h3r1⟩
      have hc1 : 16 ≤ edgeListCost p1StyleInstance4 (routeEdges r₁) := by
        rcases h03_r1 with h0 | h3
        · exact p1Style_heavy_pair_cost hr1_nd hr1_cap (Or.inr rfl) (Or.inl rfl) h2r1 h0
        · exact p1Style_heavy_pair_cost hr1_nd hr1_cap (Or.inr rfl) (Or.inr rfl) h2r1 h3
      have hc2 : 16 ≤ edgeListCost p1StyleInstance4 (routeEdges r₂) := by
        rcases h03_r2 with h0 | h3
        · exact p1Style_heavy_pair_cost hr2_nd hr2_cap (Or.inl rfl) (Or.inl rfl) h1r2 h0
        · exact p1Style_heavy_pair_cost hr2_nd hr2_cap (Or.inl rfl) (Or.inr rfl) h1r2 h3
      linarith

end Papers.arxiv_2308_08785

end

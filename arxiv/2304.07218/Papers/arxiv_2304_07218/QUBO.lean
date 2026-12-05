module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supreeth Mysore Venkatesh, Antonio
   Macaluso, Matthias Klusch, "QuACS: Variational Quantum Algorithm for Coalition Structure
   Generation in Induced Subgraph Games", arXiv:2304.07218, https://arxiv.org/abs/2304.07218.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Papers.arxiv_2304_07218.Defs
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# QUBO, Ising Hamiltonian, and $p$-Layered QAOA Circuit for Min-Cut

This module formalizes the QUBO-to-Ising reduction for weighted minimum cut and the $p$-layered
QAOA quantum circuit used at each split step of QuACS (`main.tex:213, 226–228, 287, 297–302`)
of Venkatesh, Macaluso, and Klusch (`arXiv:2304.07218`), built directly on
`CslibFrontier.Computability.Circuit.Quantum.Basic` (`Cslib.Quantum.Circuit`,
`Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.cnot`) and
`CslibFrontier.Foundations.Quantum.PauliTwirl` (`Cslib.Quantum.pauliZPow`).

## Main definitions

* `Papers.arxiv_2304_07218.quboEval` and `Papers.arxiv_2304_07218.minCutQubo`: QUBO binary
  quadratic objective `xᵀ Q x` and the weighted-Laplacian min-cut QUBO matrix of an `n`-agent ISG.
* `Papers.arxiv_2304_07218.isingConst`, `isingField`, `isingCoupling`, `isingEnergy`, and
  `isingHamiltonian`: exact Ising Hamiltonian `H_C = c₀ I + ∑ hᵢ Zᵢ + ∑_{i<j} Jᵢⱼ Zᵢ Zⱼ` for any
  QUBO matrix `Q`.
* `Papers.arxiv_2304_07218.rzGate`, `rxGate`, `zzBlock`, `hadamardLayer`, `costLayer`,
  `mixerLayer`, and `qaoaCircuit`: genuine unitary `Cslib.Quantum.Circuit n` construction of the
  $p$-layered QAOA circuit using only single-qubit (`H`, `R_Z`, `R_X`) and two-qubit (`CNOT`)
  gates (`main.tex:297–301`).

## Main results

* `Papers.arxiv_2304_07218.quboEval_minCutQubo`: `quboEval (minCutQubo G) x = cutWeight G.weight
  (decodeSplit x)`.
* `Papers.arxiv_2304_07218.isingEnergy_eq_quboEval`: exact QUBO–Ising energy identity
  `isingEnergy Q x = quboEval Q x` for all `Q` and `x`.
* `Papers.arxiv_2304_07218.isingHamiltonian_eq_pauliZ_sum`: exact Pauli-Z operator expansion of
  `isingHamiltonian Q` in terms of `Cslib.Quantum.pauliZPow`.
* `Papers.arxiv_2304_07218.eval_zzBlock_ket`: the 3-gate block `[CNOT, R_Z, CNOT]` applies the
  exact two-qubit Ising interaction phase `exp (-i (θ/2) zᵢ zⱼ)`.
* `Papers.arxiv_2304_07218.eval_hadamardLayer_zero`: the initial `n` Hadamard gates prepare the
  equal superposition over all `2^n` computational basis states.
* `Papers.arxiv_2304_07218.eval_costLayer_ket`: `costLayer Q γ` implements `exp (-i γ (H_C - c₀))`
  exactly on every computational basis state.
* `Papers.arxiv_2304_07218.qaoaCircuit_arity_le_two`, `qaoaCircuit_length`,
  `qaoaCircuit_length_le`, `qaoaCircuit_length_complete`, and `qaoaCircuit_length_le_three_mul`:
  exact and worst-case single/two-qubit gate counts for the $p$-layered QAOA circuit.
-/

public section

namespace Papers.arxiv_2304_07218

open Cslib.Quantum Cslib.WeightedCut

/-! ### Binary–Spin Conversion, QUBO, and Min-Cut Formulation -/

/-- Binary encoding `0, 1 : ℝ` of a Boolean variable `b : Bool`. -/
def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Ising spin encoding `+1, -1 : ℝ` of a Boolean variable `b : Bool` (`z = 1 - 2x`). -/
def spin (b : Bool) : ℝ :=
  if b then -1 else 1

@[simp]
theorem boolToReal_false : boolToReal false = 0 := by rfl

@[simp]
theorem boolToReal_true : boolToReal true = 1 := by rfl

@[simp]
theorem spin_false : spin false = 1 := by rfl

@[simp]
theorem spin_true : spin true = -1 := by rfl

theorem boolToReal_eq_half_one_sub_spin (b : Bool) :
    boolToReal b = (1 - spin b) / 2 := by
  cases b <;> norm_num

theorem spin_xor (a b : Bool) :
    spin (a ^^ b) = spin a * spin b := by
  cases a <;> cases b <;> norm_num

theorem spin_mul_self (b : Bool) : spin b * spin b = 1 := by
  cases b <;> norm_num

theorem boolToReal_mul_self (b : Bool) : boolToReal b * boolToReal b = boolToReal b := by
  cases b <;> norm_num

/-- Decode a binary string `x : Fin n → Bool` returned by QAOA into the subset
`C = {i | x i = true}` of a bipartition `(C, univ \ C)` (`main.tex:228`). -/
def decodeSplit {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true

@[simp]
theorem mem_decodeSplit {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    i ∈ decodeSplit x ↔ x i = true := by
  simp [decodeSplit]

/-- Evaluation of a QUBO matrix `Q : Matrix (Fin n) (Fin n) ℝ` at a binary string
`x : Fin n → Bool`: `xᵀ Q x = ∑ i, ∑ j, Q i j * x_i * x_j`. -/
def quboEval {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, Q i j * boolToReal (x i) * boolToReal (x j)

/-- The **min-cut QUBO matrix** (weighted graph Laplacian `L_w`) of an `n`-agent ISG `G`:
diagonal entries `Q_{ii} = ∑_{k ≠ i} w_{ik}` and off-diagonal entries `Q_{ij} = -w_{ij}`. -/
def minCutQubo {n : ℕ} (G : InducedSubgraphGame (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then ∑ k ∈ Finset.univ.erase i, G.weight i k else -G.weight i j

theorem minCutQubo_diag {n : ℕ} (G : InducedSubgraphGame (Fin n)) (i : Fin n) :
    minCutQubo G i i = ∑ k ∈ Finset.univ.erase i, G.weight i k := by
  simp [minCutQubo]

theorem minCutQubo_offDiag {n : ℕ} (G : InducedSubgraphGame (Fin n)) {i j : Fin n}
    (hij : i ≠ j) :
    minCutQubo G i j = -G.weight i j := by
  simp [minCutQubo, hij]

theorem minCutQubo_symm {n : ℕ} (G : InducedSubgraphGame (Fin n)) (i j : Fin n) :
    minCutQubo G i j = minCutQubo G j i := by
  by_cases h : i = j
  · subst h; rfl
  · simp [minCutQubo, h, Ne.symm h, G.weight_symm]

/-- **QUBO–min-cut identity** (`main.tex:213, 287`): evaluating the min-cut QUBO matrix at a
binary string `x` equals the exact weighted cut of the decoded bipartition `decodeSplit x`. -/
theorem quboEval_minCutQubo {n : ℕ} (G : InducedSubgraphGame (Fin n)) (x : Fin n → Bool) :
    quboEval (minCutQubo G) x = cutWeight G.weight (decodeSplit x) := by
  have h1 :
      quboEval (minCutQubo G) x =
        ∑ i : Fin n, ∑ j : Fin n,
          G.weight i j * boolToReal (x i) * (1 - boolToReal (x j)) := by
    unfold quboEval
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlhs := (Finset.add_sum_erase Finset.univ
      (fun j => minCutQubo G i j * boolToReal (x i) * boolToReal (x j))
      (Finset.mem_univ i)).symm
    have hrhs := (Finset.add_sum_erase Finset.univ
      (fun j => G.weight i j * boolToReal (x i) * (1 - boolToReal (x j)))
      (Finset.mem_univ i)).symm
    rw [hlhs, hrhs]
    have hdiag_rhs : G.weight i i * boolToReal (x i) * (1 - boolToReal (x i)) = 0 := by
      cases x i <;> norm_num
    rw [hdiag_rhs, zero_add, minCutQubo_diag]
    have hdiag_lhs :
        (∑ k ∈ Finset.univ.erase i, G.weight i k) * boolToReal (x i) * boolToReal (x i) =
          ∑ k ∈ Finset.univ.erase i, G.weight i k * boolToReal (x i) := by
      rw [mul_assoc, boolToReal_mul_self, Finset.sum_mul]
    rw [hdiag_lhs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [minCutQubo_offDiag G (Finset.ne_of_mem_erase hj).symm]
    ring
  rw [h1]
  unfold cutWeight
  calc
    ∑ i : Fin n, ∑ j : Fin n, G.weight i j * boolToReal (x i) * (1 - boolToReal (x j))
        = ∑ i : Fin n,
            if x i = true then ∑ j : Fin n, if x j ≠ true then G.weight i j else 0 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          cases hxi : x i
          · simp
          · simp only [boolToReal_true, mul_one, ↓reduceIte]
            refine Finset.sum_congr rfl fun j _ => ?_
            cases x j <;> simp
    _ = ∑ i ∈ decodeSplit x, ∑ j ∈ Finset.univ \ decodeSplit x, G.weight i j := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j
          simp [decodeSplit]

/-- Decoding a binary string `x` yields a bipartition whose coalition-value sum equals
`v(univ) - quboEval (minCutQubo G) x`. -/
theorem val_decodeSplit_eq_sub_quboEval {n : ℕ} (G : InducedSubgraphGame (Fin n))
    (x : Fin n → Bool) :
    G.coalitionValue (decodeSplit x) + G.coalitionValue (Finset.univ \ decodeSplit x) =
      G.coalitionValue Finset.univ - quboEval (minCutQubo G) x := by
  rw [quboEval_minCutQubo, ← G.splitCutWeight_univ,
    G.val_split_eq_sub_splitCutWeight (Finset.subset_univ _)]

/-! ### Exact QUBO-to-Ising Hamiltonian Reduction -/

/-- Ordered list of all unordered distinct pairs `(i, j)` with `i < j` in `Fin n`. -/
def upperPairsList (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i < j)).map fun j => (i, j)

/-- Finset of all strict upper-triangular index pairs `(i, j)` with `i < j` in `Fin n`. -/
def upperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2

theorem mem_upperPairsList {n : ℕ} {p : Fin n × Fin n} :
    p ∈ upperPairsList n ↔ p.1 < p.2 := by
  simp only [upperPairsList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, hab, rfl⟩; exact hab
  · intro h; exact ⟨p.1, p.2, h, rfl⟩

theorem upperPairsList_nodup (n : ℕ) : (upperPairsList n).Nodup := by
  unfold upperPairsList
  refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
  · exact ((List.nodup_finRange n).filter _).map fun a b h => (Prod.mk.inj h).2
  · refine (List.nodup_finRange n).pairwise_of_forall_ne fun i _ j _ hij => ?_
    intro p hp₁ hp₂
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      at hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := hp₁
    obtain ⟨_, _, heq⟩ := hp₂
    exact hij (Prod.mk.inj heq).1.symm

theorem upperPairsList_toFinset (n : ℕ) : (upperPairsList n).toFinset = upperPairs n := by
  ext p
  simp [upperPairs, mem_upperPairsList]

theorem upperPairs_card (n : ℕ) : (upperPairs n).card = n.choose 2 := by
  have hbij :
      (upperPairs n).card =
        (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro p hp
      simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, Finset.card_pair hp.ne⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
      have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact absurd (h1a.trans h2a.symm) hp₁.ne
      · exact Prod.ext h1a h2b
      · exfalso
        have hlt1 : p₂.2 < p₂.1 := h1b ▸ h2a ▸ hp₁
        exact lt_asymm hp₂ hlt1
      · exact absurd (h1b.trans h2b.symm) hp₁.ne
    · intro s hs
      obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.1 hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem upperPairsList_length (n : ℕ) : (upperPairsList n).length = n.choose 2 := by
  rw [← List.toFinset_card_of_nodup (upperPairsList_nodup n), upperPairsList_toFinset,
    upperPairs_card]

/-- Constant energy offset `c₀(Q)` in the Ising reformulation of a QUBO matrix `Q`. -/
noncomputable def isingConst {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, Q i j) + (1 / 4 : ℝ) * ∑ i : Fin n, Q i i

/-- Local magnetic field `hᵢ(Q)` multiplying `Zᵢ` in the Ising reformulation of `Q`. -/
noncomputable def isingField {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  -(1 / 4 : ℝ) * ∑ j : Fin n, (Q i j + Q j i)

/-- Two-body coupling `Jᵢⱼ(Q)` multiplying `Zᵢ Zⱼ` (`i < j`) in the Ising reformulation of `Q`. -/
noncomputable def isingCoupling {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  (1 / 4 : ℝ) * (Q i j + Q j i)

/-- Classical Ising energy `E_Ising(Q, x) = c₀ + ∑ hᵢ zᵢ + ∑_{i < j} Jᵢⱼ zᵢ zⱼ` at bitstring
`x : Fin n → Bool` (`zᵢ = spin (x i)`). -/
noncomputable def isingEnergy {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) : ℝ :=
  isingConst Q + (∑ i : Fin n, isingField Q i * spin (x i)) +
    ∑ p ∈ upperPairs n, isingCoupling Q p.1 p.2 * (spin (x p.1) * spin (x p.2))

/-- For the min-cut QUBO `minCutQubo G`, all linear Ising fields vanish (`hᵢ = 0`). -/
theorem isingField_minCutQubo {n : ℕ} (G : InducedSubgraphGame (Fin n)) (i : Fin n) :
    isingField (minCutQubo G) i = 0 := by
  unfold isingField
  have hsum : ∑ j : Fin n, (minCutQubo G i j + minCutQubo G j i) = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), minCutQubo_diag]
    have hoff :
        ∑ j ∈ Finset.univ.erase i, (minCutQubo G i j + minCutQubo G j i) =
          -(2 : ℝ) * ∑ j ∈ Finset.univ.erase i, G.weight i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [minCutQubo_offDiag G hij, minCutQubo_offDiag G hij.symm, G.weight_symm j i]
      ring
    rw [hoff]
    ring
  rw [hsum, mul_zero]

/-- For the min-cut QUBO `minCutQubo G`, the off-diagonal Ising coupling is `-w_{ij} / 2`. -/
theorem isingCoupling_minCutQubo {n : ℕ} (G : InducedSubgraphGame (Fin n)) {i j : Fin n}
    (hij : i ≠ j) :
    isingCoupling (minCutQubo G) i j = -(G.weight i j / 2) := by
  unfold isingCoupling
  rw [minCutQubo_offDiag G hij, minCutQubo_offDiag G hij.symm, G.weight_symm j i]
  ring

/-- **Exact QUBO–Ising identity** (`main.tex:213, 226`): for every QUBO matrix `Q` and every binary
string `x`, `isingEnergy Q x = quboEval Q x`. -/
theorem isingEnergy_eq_quboEval {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    isingEnergy Q x = quboEval Q x := by
  have hpair_sum :
      ∑ p ∈ upperPairs n, isingCoupling Q p.1 p.2 * (spin (x p.1) * spin (x p.2)) =
        (1 / 4 : ℝ) *
          ((∑ i : Fin n, ∑ j : Fin n, Q i j * (spin (x i) * spin (x j))) -
            ∑ i : Fin n, Q i i) := by
    have hfull :
        ∑ i : Fin n, ∑ j : Fin n, Q i j * (spin (x i) * spin (x j)) =
          (∑ i : Fin n, Q i i) +
            ∑ p ∈ upperPairs n, (Q p.1 p.2 + Q p.2 p.1) * (spin (x p.1) * spin (x p.2)) := by
      have hprod :
          ∑ i : Fin n, ∑ j : Fin n, Q i j * (spin (x i) * spin (x j)) =
            ∑ p : Fin n × Fin n, Q p.1 p.2 * (spin (x p.1) * spin (x p.2)) :=
        (Fintype.sum_prod_type
          (fun p : Fin n × Fin n => Q p.1 p.2 * (spin (x p.1) * spin (x p.2)))).symm
      rw [hprod]
      let diag : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 = p.2
      let lower : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.2 < p.1
      have hdisj_du : Disjoint diag (upperPairs n) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [diag, upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact ne_of_lt h2 h1
      have hdisj_dul : Disjoint (diag ∪ upperPairs n) lower := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [diag, upperPairs, lower, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at h1 h2
        rcases h1 with heq | hlt
        · exact ne_of_lt h2 heq.symm
        · exact lt_asymm hlt h2
      have huniv : diag ∪ upperPairs n ∪ lower = Finset.univ := by
        ext p
        simp only [diag, upperPairs, lower, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
        · exact Or.inl (Or.inr hlt)
        · exact Or.inl (Or.inl heq)
        · exact Or.inr hgt
      rw [← huniv, Finset.sum_union hdisj_dul, Finset.sum_union hdisj_du]
      have hdiag :
          ∑ p ∈ diag, Q p.1 p.2 * (spin (x p.1) * spin (x p.2)) = ∑ i : Fin n, Q i i := by
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
        · intro i _
          exact ⟨(i, i), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro p hp
          simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [← hp, spin_mul_self, mul_one]
      have hlower :
          ∑ p ∈ lower, Q p.1 p.2 * (spin (x p.1) * spin (x p.2)) =
            ∑ p ∈ upperPairs n, Q p.2 p.1 * (spin (x p.1) * spin (x p.2)) := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [lower, upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
        · intro p₁ _ p₂ _ h
          exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · intro p hp
          simp only [lower, upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨(p.2, p.1), hp, rfl⟩
        · intro p _
          ring
      rw [hdiag, hlower, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [hfull]
    have :
        ∑ p ∈ upperPairs n, isingCoupling Q p.1 p.2 * (spin (x p.1) * spin (x p.2)) =
          (1 / 4 : ℝ) *
            ∑ p ∈ upperPairs n, (Q p.1 p.2 + Q p.2 p.1) * (spin (x p.1) * spin (x p.2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold isingCoupling
      ring
    rw [this]
    ring
  have hlin :
      ∑ i : Fin n, isingField Q i * spin (x i) =
        -(1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, Q i j * spin (x i)) -
          (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, Q i j * spin (x j)) := by
    have hcomm :
        ∑ i : Fin n, ∑ j : Fin n, Q j i * spin (x i) =
          ∑ i : Fin n, ∑ j : Fin n, Q i j * spin (x j) := Finset.sum_comm
    have hrow :
        ∀ i : Fin n,
          isingField Q i * spin (x i) =
            -(1 / 4 : ℝ) *
              ((∑ j : Fin n, Q i j * spin (x i)) + ∑ j : Fin n, Q j i * spin (x i)) := by
      intro i
      unfold isingField
      rw [mul_assoc, Finset.sum_mul, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hrow]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hcomm]
    ring
  have hqubo :
      quboEval Q x =
        (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, Q i j) -
          (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, Q i j * spin (x i)) -
          (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, Q i j * spin (x j)) +
          (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, Q i j * (spin (x i) * spin (x j))) := by
    unfold quboEval
    have hterm :
        ∀ i j : Fin n,
          Q i j * boolToReal (x i) * boolToReal (x j) =
            (1 / 4 : ℝ) * Q i j - (1 / 4 : ℝ) * (Q i j * spin (x i)) -
              (1 / 4 : ℝ) * (Q i j * spin (x j)) +
              (1 / 4 : ℝ) * (Q i j * (spin (x i) * spin (x j))) := by
      intro i j
      rw [boolToReal_eq_half_one_sub_spin, boolToReal_eq_half_one_sub_spin]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold isingEnergy isingConst
  rw [hpair_sum, hlin, hqubo]
  ring

/-- The **Ising cost Hamiltonian** `H_C` on `n` qubits as a diagonal operator in the computational
basis (`main.tex:226, 297`). -/
noncomputable def isingHamiltonian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x => (isingEnergy Q x : ℂ)

theorem isingHamiltonian_isHermitian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (isingHamiltonian Q).IsHermitian := by
  ext y x
  simp only [isingHamiltonian, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem dotProduct_single_bool {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    ((Pi.single i true : Fin n → Bool) ⬝ᵥ x) = x i := by
  unfold dotProduct
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
    cases x i <;> rfl
  · intro j _ hji
    simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem signVal_dotProduct_single_complex {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (Cslib.BitString.signVal ((Pi.single i true : Fin n → Bool) ⬝ᵥ x) : ℂ) = (spin (x i) : ℂ) := by
  rw [dotProduct_single_bool]
  cases x i <;> simp [Cslib.BitString.signVal, spin]

private theorem signVal_dotProduct_pair_complex {n : ℕ} (i j : Fin n) (x : Fin n → Bool) :
    (Cslib.BitString.signVal ((Pi.single i true + Pi.single j true : Fin n → Bool) ⬝ᵥ x) : ℂ) =
      (spin (x i) : ℂ) * (spin (x j) : ℂ) := by
  have hdot :
      ((Pi.single i true + Pi.single j true : Fin n → Bool) ⬝ᵥ x) = (x i ^^ x j) := by
    have hadd :
        ((Pi.single i true + Pi.single j true : Fin n → Bool) ⬝ᵥ x) =
          ((Pi.single i true : Fin n → Bool) ⬝ᵥ x) +
            ((Pi.single j true : Fin n → Bool) ⬝ᵥ x) := by
      simp [dotProduct, add_mul, Finset.sum_add_distrib]
    rw [hadd, dotProduct_single_bool, dotProduct_single_bool]
    rfl
  rw [hdot]
  cases x i <;> cases x j <;> simp [Cslib.BitString.signVal, spin]

/-- Exact Pauli-$Z$ decomposition of `isingHamiltonian Q` in terms of `Cslib.Quantum.pauliZPow`:
`H_C = c₀ I + ∑ᵢ hᵢ Zᵢ + ∑_{i < j} Jᵢⱼ Zᵢ Zⱼ`. -/
theorem isingHamiltonian_eq_pauliZ_sum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    isingHamiltonian Q =
      (isingConst Q : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
        (∑ i : Fin n, (isingField Q i : ℂ) • pauliZPow (Pi.single i true)) +
        ∑ p ∈ upperPairs n,
          (isingCoupling Q p.1 p.2 : ℂ) •
            pauliZPow (Pi.single p.1 true + Pi.single p.2 true) := by
  ext y x
  simp only [isingHamiltonian, Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.sum_apply, smul_eq_mul, pauliZPow_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, mul_one, isingEnergy, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [signVal_dotProduct_single_complex]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [signVal_dotProduct_pair_complex]
  · simp [hyx]

/-! ### Single- and Two-Qubit Rotation Gates and Genuine QAOA Circuit -/

/-- Embedding of a single wire `i : Fin n` as `Fin 1 ↪ Fin n`. -/
def singleWire {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

@[simp]
theorem singleWire_apply {n : ℕ} (i : Fin n) (a : Fin 1) : singleWire i a = i := by
  rfl

/-- Embedding of two distinct wires `i ≠ j` as `Fin 2 ↪ Fin n`. -/
def pairWires {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Fin 2 ↪ Fin n :=
  ⟨fun k => if k = 0 then i else j, by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h hij
    · exact absurd h.symm hij
    · rfl⟩

@[simp]
theorem pairWires_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) : pairWires i j hij 0 = i := by
  rfl

@[simp]
theorem pairWires_one {n : ℕ} (i j : Fin n) (hij : i ≠ j) : pairWires i j hij 1 = j := by
  rfl

/-- Single-qubit Pauli-$Z$ rotation gate `R_Z(θ) = exp (-i (θ/2) Z)` in `Cslib.Quantum.Gate 1`
(`main.tex:297`). -/
noncomputable def rzGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.diagonal fun x : Fin 1 → Bool =>
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ) * (spin (x 0) : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        have hsum :
            -Complex.I * ((θ / 2 : ℝ) : ℂ) * (spin (y 0) : ℂ) +
              starRingEnd ℂ (-Complex.I * ((θ / 2 : ℝ) : ℂ) * (spin (y 0) : ℂ)) = 0 := by
          simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
          ring
        rw [hsum, Complex.exp_zero]
      · intro b _ hby
        simp [Ne.symm hby]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · simp only [hyx, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hby : y = b
      · subst hby; simp [Ne.symm hyx]
      · simp [hby]⟩

theorem rzGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rzGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then
        Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ) * (spin (x 0) : ℂ))
      else 0 := by
  change Matrix.diagonal (fun z : Fin 1 → Bool =>
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ) * (spin (z 0) : ℂ))) y x = _
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- Single-qubit Pauli-$X$ rotation gate `R_X(θ) = cos(θ/2) I - i sin(θ/2) X` in
`Cslib.Quantum.Gate 1` (`main.tex:299`). -/
noncomputable def rxGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x : Fin 1 → Bool =>
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum :
        ∑ b : Fin 1 → Bool,
          (if y 0 = b 0 then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ)) *
            star
              (if x 0 = b 0 then (Real.cos (θ / 2) : ℂ)
                else -Complex.I * (Real.sin (θ / 2) : ℂ)) =
          ∑ b : Bool,
            (if y 0 = b then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ)) *
              star
                (if x 0 = b then (Real.cos (θ / 2) : ℂ)
                  else -Complex.I * (Real.sin (θ / 2) : ℂ)) :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    rw [hsum, Fintype.sum_bool]
    have hcs :
        ((Real.cos (θ / 2) : ℂ) ^ 2) + ((Real.sin (θ / 2) : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    have hxy : y = x ↔ y 0 = x 0 := by
      constructor
      · intro h; rw [h]
      · intro h; funext i; fin_cases i; exact h
    simp only [hxy]
    cases hy : y 0 <;> cases hx : x 0 <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Complex.star_def, map_mul,
        map_neg, Complex.conj_I, Complex.conj_ofReal]
    · linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
    · ring
    · ring
    · linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq⟩

theorem rxGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rxGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rfl

/-- Placed Hadamard gate `H` on qubit `i`. -/
noncomputable def placedHadamard {n : ℕ} (i : Fin n) : PlacedGate n :=
  ⟨1, Gate.hadamard, singleWire i⟩

/-- Placed Pauli-$Z$ rotation gate `R_Z(θ)` on qubit `i`. -/
noncomputable def placedRZ {n : ℕ} (i : Fin n) (θ : ℝ) : PlacedGate n :=
  ⟨1, rzGate θ, singleWire i⟩

/-- Placed Pauli-$X$ rotation gate `R_X(θ)` on qubit `i`. -/
noncomputable def placedRX {n : ℕ} (i : Fin n) (θ : ℝ) : PlacedGate n :=
  ⟨1, rxGate θ, singleWire i⟩

/-- Placed `CNOT` gate with control qubit `i` and target qubit `j` (`i ≠ j`). -/
noncomputable def placedCNOT {n : ℕ} (i j : Fin n) (hij : i ≠ j) : PlacedGate n :=
  ⟨2, Gate.cnot, pairWires i j hij⟩

/-- Three-gate two-qubit Ising interaction block `[CNOT(i, j), R_Z(j; θ), CNOT(i, j)]`
implementing `exp (-i (θ/2) Zᵢ Zⱼ)` (`main.tex:297`). -/
noncomputable def zzBlock {n : ℕ} (i j : Fin n) (hij : i ≠ j) (θ : ℝ) : Circuit n :=
  [placedCNOT i j hij, placedRZ j θ, placedCNOT i j hij]

@[simp]
theorem zzBlock_length {n : ℕ} (i j : Fin n) (hij : i ≠ j) (θ : ℝ) :
    (zzBlock i j hij θ).length = 3 := by
  rfl

theorem eval_placedRZ_ket {n : ℕ} (i : Fin n) (θ : ℝ) (x : Fin n → Bool) :
    (placedRZ i θ).eval (ket x) =
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ) * (spin (x i) : ℂ)) • ket x := by
  ext y
  unfold placedRZ
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [rzGate_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, Function.comp_apply,
    singleWire_apply]
  by_cases hyx : y = x
  · subst hyx
    simp
  · simp only [hyx, ↓reduceIte, mul_zero]
    split_ifs with h1 h2
    · exfalso
      apply hyx
      funext k
      by_cases hk : k = i
      · subst hk
        exact congrFun h2 0
      · exact h1 k fun ⟨a, ha⟩ => hk ha.symm
    · rfl
    · rfl

theorem eval_placedCNOT_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (x : Fin n → Bool) :
    (placedCNOT i j hij).eval (ket x) = ket (Function.update x j (x j ^^ x i)) := by
  ext y
  unfold placedCNOT
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply, Gate.cnot_apply]
  have hcond :
      ((∀ k : Fin n, (¬∃ a : Fin 2, pairWires i j hij a = k) → y k = x k) ∧
        y ∘ pairWires i j hij =
          Function.update (x ∘ pairWires i j hij) 1
            ((x ∘ pairWires i j hij) 1 ^^ (x ∘ pairWires i j hij) 0)) ↔
        y = Function.update x j (x j ^^ x i) := by
    constructor
    · rintro ⟨hout, hin⟩
      funext k
      by_cases hkj : k = j
      · subst hkj
        have h1 := congrFun hin 1
        simpa [Function.update] using h1
      · by_cases hki : k = i
        · subst hki
          have h0 := congrFun hin 0
          simpa [Function.update, hij] using h0
        · rw [Function.update_of_ne hkj]
          apply hout k
          rintro ⟨a, ha⟩
          fin_cases a
          · exact hki (by simpa using ha.symm)
          · exact hkj (by simpa using ha.symm)
    · rintro rfl
      refine ⟨fun k hk => ?_, ?_⟩
      · have hkj : k ≠ j := fun h => hk ⟨1, by simp [h]⟩
        exact Function.update_of_ne hkj _ _
      · funext a
        fin_cases a
        · simp [Function.update, hij]
        · simp [Function.update]
  rw [← ite_and]
  simp only [hcond]

/-- **Exact two-qubit Ising interaction gate identity** (`main.tex:297`): the 3-gate circuit
`[CNOT(i, j), R_Z(j; θ), CNOT(i, j)]` acts diagonally on computational basis states with exact
phase `exp (-i (θ/2) zᵢ zⱼ)`. -/
theorem eval_zzBlock_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (θ : ℝ) (x : Fin n → Bool) :
    Circuit.eval (zzBlock i j hij θ) (ket x) =
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ) * ((spin (x i) * spin (x j) : ℝ) : ℂ)) •
        ket x := by
  simp only [zzBlock, Circuit.eval_cons, Circuit.eval_nil]
  rw [eval_placedCNOT_ket, eval_placedRZ_ket, map_smul, eval_placedCNOT_ket]
  have hback :
      Function.update (Function.update x j (x j ^^ x i)) j
        (Function.update x j (x j ^^ x i) j ^^ Function.update x j (x j ^^ x i) i) = x := by
    rw [Function.update_self, Function.update_of_ne hij, Function.update_idem]
    have hxor : (x j ^^ x i ^^ x i) = x j := by cases x i <;> cases x j <;> rfl
    rw [hxor, Function.update_eq_self]
  rw [hback, Function.update_self, spin_xor]
  congr 2
  push_cast
  ring

/-- Initial Hadamard layer `H^{⊗ n}` consisting of `n` single-qubit Hadamard gates
(`main.tex:297`). -/
noncomputable def hadamardLayer (n : ℕ) : Circuit n :=
  (List.finRange n).map placedHadamard

@[simp]
theorem hadamardLayer_length (n : ℕ) : (hadamardLayer n).length = n := by
  simp [hadamardLayer]

private theorem eval_placedHadamard_apply {n : ℕ} (i : Fin n) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((placedHadamard i).eval ψ).ofLp y =
      ((Real.sqrt 2)⁻¹ : ℂ) *
        (ψ.ofLp (Function.update y i false) +
          (if y i then -1 else 1) * ψ.ofLp (Function.update y i true)) := by
  simp only [placedHadamard, PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    PlacedGate.matrix_apply, Gate.hadamard_apply, Function.comp_apply, singleWire_apply]
  have hsum :
      ∑ x : Fin n → Bool,
          (if ∀ j : Fin n, (¬∃ a : Fin 1, i = j) → y j = x j then
            (if y i && x i then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ)
          else 0) * ψ.ofLp x =
        ∑ x ∈ ({Function.update y i false, Function.update y i true} : Finset (Fin n → Bool)),
          (if y i && x i then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) * ψ.ofLp x := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hout : ∀ j : Fin n, (¬∃ a : Fin 1, i = j) → y j = x j := by
        intro j hj
        have hji : j ≠ i := fun h => hj ⟨0, h.symm⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [Function.update_of_ne hji]
      rw [ite_eq_left_iff.2 fun h => absurd hout h]
    · intro x _ hx
      have hnot : ¬∀ j : Fin n, (¬∃ a : Fin 1, i = j) → y j = x j := by
        intro hout
        apply hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        cases hxi : x i
        · left
          funext j
          by_cases hji : j = i
          · subst hji; simp [hxi]
          · rw [Function.update_of_ne hji]
            exact (hout j fun ⟨_, h⟩ => hji h.symm).symm
        · right
          funext j
          by_cases hji : j = i
          · subst hji; simp [hxi]
          · rw [Function.update_of_ne hji]
            exact (hout j fun ⟨_, h⟩ => hji h.symm).symm
      simp only [hnot, ↓reduceIte, zero_mul]
  rw [hsum]
  have hne : Function.update y i false ≠ Function.update y i true := by
    intro h
    have := congrFun h i
    simp at this
  rw [Finset.sum_pair hne]
  simp only [Function.update_self, Bool.and_false, Bool.and_true]
  cases y i <;> simp <;> ring

private theorem eval_hadamard_prefix {n : ℕ} (k : ℕ) (hk : k ≤ n) (y : Fin n → Bool) :
    (Circuit.eval (((List.finRange n).take k).map placedHadamard) (ket fun _ => false)).ofLp y =
      if ∀ j : Fin n, k ≤ j.1 → y j = false then
        (((Real.sqrt 2)⁻¹ : ℂ) ^ k)
      else 0 := by
  induction k generalizing y with
  | zero =>
    simp only [List.take_zero, List.map_nil, Circuit.eval_nil, ket_apply, pow_zero]
    have hiff : (y = fun _ => false) ↔ ∀ j : Fin n, 0 ≤ j.1 → y j = false := by
      constructor
      · intro h j _; rw [h]
      · intro h; funext j; exact h j (Nat.zero_le _)
    simp only [hiff]
  | succ m ih =>
    have hmn : m < n := hk
    let im : Fin n := ⟨m, hmn⟩
    have htake : (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [im] := by
      rw [List.take_succ_eq_append_getElem (by simp [hmn])]
      simp [im]
    rw [htake, List.map_append, List.map_singleton, Circuit.eval_append, Circuit.eval_cons,
      Circuit.eval_nil, eval_placedHadamard_apply]
    rw [ih (Nat.le_of_lt hmn), ih (Nat.le_of_lt hmn)]
    have htrue : ¬∀ j : Fin n, m ≤ j.1 → Function.update y im true j = false := by
      intro h
      have := h im (le_refl m)
      simp [im] at this
    simp only [htrue, ↓reduceIte, mul_zero, add_zero]
    have hfalse_iff :
        (∀ j : Fin n, m ≤ j.1 → Function.update y im false j = false) ↔
          (∀ j : Fin n, m + 1 ≤ j.1 → y j = false) := by
      constructor
      · intro h j hj
        have hne : j ≠ im := fun heq => by
          have : j.1 = m := congrArg Fin.val heq
          omega
        have := h j (by omega)
        rwa [Function.update_of_ne hne] at this
      · intro h j hj
        by_cases hji : j = im
        · subst hji; simp
        · rw [Function.update_of_ne hji]
          have hlt : m + 1 ≤ j.1 := by
            have hne' : j.1 ≠ m := fun heq => hji (Fin.ext heq)
            omega
          exact h j hlt
    simp only [hfalse_iff]
    split_ifs
    · rw [pow_succ']
    · simp

/-- **Equal superposition preparation** (`main.tex:297`): applying the `n`-gate Hadamard layer to
`|0^n⟩` produces the uniform superposition over all `2^n` computational basis states, with every
amplitude equal to `(√2)⁻ⁿ`. -/
theorem eval_hadamardLayer_zero (n : ℕ) (y : Fin n → Bool) :
    (Circuit.eval (hadamardLayer n) (ket fun _ => false)).ofLp y =
      ((Real.sqrt 2)⁻¹ : ℂ) ^ n := by
  have h := eval_hadamard_prefix n (le_refl n) y
  have htake : (List.finRange n).take n = List.finRange n := by
    rw [List.take_of_length_le (by simp)]
  rw [htake] at h
  change (Circuit.eval ((List.finRange n).map placedHadamard) (ket fun _ => false)).ofLp y = _
  rw [h]
  simp

/-- Boolean test for nonzero off-diagonal Ising coupling `Jᵢⱼ(Q) ≠ 0`. -/
private noncomputable def isNonzeroCoupling {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n × Fin n) : Bool := by
  classical
  exact decide (isingCoupling Q p.1 p.2 ≠ 0)

private theorem isNonzeroCoupling_eq_true {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n × Fin n) :
    isNonzeroCoupling Q p = true ↔ isingCoupling Q p.1 p.2 ≠ 0 := by
  classical
  simp [isNonzeroCoupling]

/-- Distinct strict upper-triangular pairs with nonzero Ising coupling `Jᵢⱼ(Q) ≠ 0`
(`main.tex:297`: one 3-gate block is emitted for each nonzero off-diagonal QUBO interaction). -/
noncomputable def nonzeroCouplingPairs {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    List (Fin n × Fin n) :=
  (upperPairsList n).filter (isNonzeroCoupling Q)

theorem nonzeroCouplingPairs_length_le {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (nonzeroCouplingPairs Q).length ≤ n.choose 2 := by
  unfold nonzeroCouplingPairs
  exact (List.length_filter_le _ _).trans_eq (upperPairsList_length n)

theorem nonzeroCouplingPairs_length_complete {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hfull : ∀ i j : Fin n, i < j → isingCoupling Q i j ≠ 0) :
    (nonzeroCouplingPairs Q).length = n.choose 2 := by
  unfold nonzeroCouplingPairs
  have hfilt : (upperPairsList n).filter (isNonzeroCoupling Q) = upperPairsList n := by
    rw [List.filter_eq_self]
    intro p hp
    exact (isNonzeroCoupling_eq_true Q p).2 (hfull p.1 p.2 (mem_upperPairsList.1 hp))
  rw [hfilt, upperPairsList_length]

/-- Cost unitary layer `U_C(γ)` of a QAOA circuit (`main.tex:297`): one 3-gate `zzBlock`
(`2 CNOT + 1 R_Z`) per nonzero off-diagonal Ising coupling, plus one single-qubit `R_Z` gate per
qubit. -/
noncomputable def costLayer {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) : Circuit n :=
  let zzGates : Circuit n :=
    (nonzeroCouplingPairs Q).flatMap fun p =>
      if h : p.1 ≠ p.2 then zzBlock p.1 p.2 h (2 * γ * isingCoupling Q p.1 p.2) else []
  let rzGates : Circuit n :=
    (List.finRange n).map fun i => placedRZ i (2 * γ * isingField Q i)
  zzGates ++ rzGates

theorem costLayer_length {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    (costLayer Q γ).length = 3 * (nonzeroCouplingPairs Q).length + n := by
  unfold costLayer
  rw [List.length_append, List.length_flatMap, List.length_map, List.length_finRange]
  have hmap :
      ((nonzeroCouplingPairs Q).map fun p =>
          (if h : p.1 ≠ p.2 then zzBlock p.1 p.2 h (2 * γ * isingCoupling Q p.1 p.2)
            else []).length) =
        List.replicate (nonzeroCouplingPairs Q).length 3 := by
    refine List.eq_replicate_iff.2 ⟨by simp, fun k hk => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
    have hlt : p.1 < p.2 := mem_upperPairsList.1 (List.mem_of_mem_filter hp)
    simp [ne_of_lt hlt]
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

private theorem eval_zzBlock_list_ket {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (l : List (Fin n × Fin n)) (hl : ∀ p ∈ l, p.1 ≠ p.2) (x : Fin n → Bool) :
    Circuit.eval
        (l.flatMap fun p =>
          if h : p.1 ≠ p.2 then zzBlock p.1 p.2 h (2 * γ * isingCoupling Q p.1 p.2) else [])
        (ket x) =
      Complex.exp
        (-Complex.I * (γ : ℂ) *
          ((l.map fun p => isingCoupling Q p.1 p.2 * (spin (x p.1) * spin (x p.2))).sum : ℝ)) •
        ket x := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    have hne : p.1 ≠ p.2 := hl p List.mem_cons_self
    have hps : ∀ q ∈ ps, q.1 ≠ q.2 := fun q hq => hl q (List.mem_cons_of_mem p hq)
    rw [List.flatMap_cons, dite_eq_left_of_eq_true (eq_true hne), Circuit.eval_append,
      eval_zzBlock_ket, map_smul, ih hps, smul_smul, ← Complex.exp_add]
    congr 2
    simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, Complex.ofReal_mul]
    push_cast
    ring

private theorem eval_rz_list_ket {n : ℕ} (f : Fin n → ℝ) (γ : ℝ) (l : List (Fin n))
    (x : Fin n → Bool) :
    Circuit.eval (l.map fun i => placedRZ i (2 * γ * f i)) (ket x) =
      Complex.exp
        (-Complex.I * (γ : ℂ) * ((l.map fun i => f i * spin (x i)).sum : ℝ)) • ket x := by
  induction l with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons, Circuit.eval_cons, eval_placedRZ_ket, map_smul, ih, smul_smul,
      ← Complex.exp_add]
    congr 2
    simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, Complex.ofReal_mul]
    push_cast
    ring

/-- **Exact cost-layer unitary simulation** (`main.tex:297`): `costLayer Q γ` implements the
diagonal Ising evolution `exp (-i γ (H_C - c₀ I))` on every computational basis state `|x⟩`. -/
theorem eval_costLayer_ket {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (x : Fin n → Bool) :
    Circuit.eval (costLayer Q γ) (ket x) =
      Complex.exp (-Complex.I * (γ : ℂ) * ((isingEnergy Q x - isingConst Q : ℝ) : ℂ)) •
        ket x := by
  unfold costLayer
  rw [Circuit.eval_append]
  have hne_nz : ∀ p ∈ nonzeroCouplingPairs Q, p.1 ≠ p.2 := fun p hp =>
    ne_of_lt (mem_upperPairsList.1 (List.mem_of_mem_filter hp))
  rw [eval_zzBlock_list_ket Q γ (nonzeroCouplingPairs Q) hne_nz x, map_smul,
    eval_rz_list_ket (isingField Q) γ (List.finRange n) x, smul_smul, ← Complex.exp_add]
  have hsum_field :
      ((List.finRange n).map fun i => isingField Q i * spin (x i)).sum =
        ∑ i : Fin n, isingField Q i * spin (x i) := by
    rw [← Fin.sum_univ_def]
  have hsum_zz :
      ((nonzeroCouplingPairs Q).map fun p =>
          isingCoupling Q p.1 p.2 * (spin (x p.1) * spin (x p.2))).sum =
        ∑ p ∈ upperPairs n, isingCoupling Q p.1 p.2 * (spin (x p.1) * spin (x p.2)) := by
    have hnodup : (nonzeroCouplingPairs Q).Nodup :=
      (upperPairsList_nodup n).filter _
    rw [← List.sum_toFinset _ hnodup]
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      rw [List.mem_toFinset] at hp
      rw [← upperPairsList_toFinset, List.mem_toFinset]
      exact List.mem_of_mem_filter hp
    · intro p hp hnot
      rw [List.mem_toFinset] at hnot
      have hmem : p ∈ upperPairsList n := by
        rw [← List.mem_toFinset, upperPairsList_toFinset]; exact hp
      have hzero : isingCoupling Q p.1 p.2 = 0 := by
        by_contra hne
        apply hnot
        exact List.mem_filter.2 ⟨hmem, (isNonzeroCoupling_eq_true Q p).2 hne⟩
      rw [hzero, zero_mul]
  rw [hsum_field, hsum_zz]
  congr 2
  unfold isingEnergy
  push_cast
  ring

/-- Mixing unitary layer `U_B(β)` of a QAOA circuit (`main.tex:299`): `n` single-qubit Pauli-$X$
rotation gates `R_X(2 β)`. -/
noncomputable def mixerLayer (n : ℕ) (β : ℝ) : Circuit n :=
  (List.finRange n).map fun i => placedRX i (2 * β)

@[simp]
theorem mixerLayer_length (n : ℕ) (β : ℝ) : (mixerLayer n β).length = n := by
  simp [mixerLayer]

/-- One QAOA layer combining the cost unitary `U_C(γ)` and mixing unitary `U_B(β)`. -/
noncomputable def qaoaLayer {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (γ β : ℝ) : Circuit n :=
  costLayer Q γ ++ mixerLayer n β

theorem qaoaLayer_length {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (γ β : ℝ) :
    (qaoaLayer Q γ β).length = 3 * (nonzeroCouplingPairs Q).length + 2 * n := by
  unfold qaoaLayer
  rw [List.length_append, costLayer_length, mixerLayer_length]
  omega

/-- Full **$p$-layered QAOA circuit** on `n` qubits for a QUBO matrix `Q` and variational angles
`γ, β : Fin p → ℝ` (`main.tex:297–301`): initial `n`-qubit Hadamard layer followed by `p`
alternating cost and mixer layers. -/
noncomputable def qaoaCircuit {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p : ℕ)
    (γ β : Fin p → ℝ) : Circuit n :=
  hadamardLayer n ++ (List.finRange p).flatMap fun l => qaoaLayer Q (γ l) (β l)

/-- Every gate in `qaoaCircuit` is either a single-qubit or a two-qubit gate (`main.tex:292`). -/
theorem qaoaCircuit_arity_le_two {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p : ℕ)
    (γ β : Fin p → ℝ) :
    ∀ g ∈ qaoaCircuit Q p γ β, g.arity = 1 ∨ g.arity = 2 := by
  intro g hg
  unfold qaoaCircuit at hg
  rcases List.mem_append.1 hg with hH | hL
  · simp only [hadamardLayer, List.mem_map] at hH
    obtain ⟨_, _, rfl⟩ := hH
    exact Or.inl rfl
  · simp only [List.mem_flatMap, List.mem_finRange, true_and] at hL
    obtain ⟨l, hl⟩ := hL
    unfold qaoaLayer at hl
    rcases List.mem_append.1 hl with hC | hM
    · unfold costLayer at hC
      rcases List.mem_append.1 hC with hZZ | hRZ
      · simp only [List.mem_flatMap] at hZZ
        obtain ⟨q, _, hq⟩ := hZZ
        split_ifs at hq with hne
        · simp only [zzBlock, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · simp at hq
      · simp only [List.mem_map] at hRZ
        obtain ⟨_, _, rfl⟩ := hRZ
        exact Or.inl rfl
    · simp only [mixerLayer, List.mem_map] at hM
      obtain ⟨_, _, rfl⟩ := hM
      exact Or.inl rfl

/-- Exact single- and two-qubit gate count of `qaoaCircuit` (`main.tex:297–301`). -/
theorem qaoaCircuit_length {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p : ℕ)
    (γ β : Fin p → ℝ) :
    (qaoaCircuit Q p γ β).length =
      n + p * (3 * (nonzeroCouplingPairs Q).length + 2 * n) := by
  unfold qaoaCircuit
  simp only [List.length_append, hadamardLayer_length, List.length_flatMap, qaoaLayer_length,
    List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange]

/-- Worst-case gate count formula for a $p$-layered QAOA circuit on `n` qubits (complete graph
with all `n(n-1)/2` off-diagonal QUBO interactions nonzero). -/
def qaoaMaxGateCount (n p : ℕ) : ℕ :=
  n + p * (3 * n.choose 2 + 2 * n)

theorem qaoaMaxGateCount_eq (n p : ℕ) :
    qaoaMaxGateCount n p = n + p * (3 * n.choose 2 + 2 * n) := by
  rfl

/-- Universal upper bound on the gate count of any `n`-qubit $p$-layered QAOA circuit. -/
theorem qaoaCircuit_length_le {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (p : ℕ)
    (γ β : Fin p → ℝ) :
    (qaoaCircuit Q p γ β).length ≤ qaoaMaxGateCount n p := by
  rw [qaoaCircuit_length, qaoaMaxGateCount]
  gcongr
  exact nonzeroCouplingPairs_length_le Q

/-- Exact equality for a complete-graph QUBO where every off-diagonal coupling is nonzero
(`main.tex:297–298`). -/
theorem qaoaCircuit_length_complete {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hfull : ∀ i j : Fin n, i < j → isingCoupling Q i j ≠ 0) (p : ℕ)
    (γ β : Fin p → ℝ) :
    (qaoaCircuit Q p γ β).length = qaoaMaxGateCount n p := by
  rw [qaoaCircuit_length, qaoaMaxGateCount, nonzeroCouplingPairs_length_complete hfull]

/-- Concrete quadratic-in-`n`, linear-in-`p` upper bound `qaoaMaxGateCount n p ≤ 3 * n^2 * p`
for all `p ≥ 1` (supporting Lemma 2, `main.tex:292`). -/
theorem qaoaMaxGateCount_le_three_mul {n p : ℕ} (hp : 1 ≤ p) :
    qaoaMaxGateCount n p ≤ 3 * n ^ 2 * p := by
  unfold qaoaMaxGateCount
  have h2choose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  cases n with
  | zero => simp
  | succ m =>
    have h2c : 2 * (m + 1).choose 2 = (m + 1) * m := by simpa using h2choose
    have hmul : (m + 1) ≤ (m + 1) * p := Nat.le_mul_of_pos_right _ hp
    have h2 : 2 * (m + 1 + p * (3 * (m + 1).choose 2 + 2 * (m + 1))) ≤
        2 * (3 * (m + 1) ^ 2 * p) := by
      have hinner : 2 * (3 * (m + 1).choose 2 + 2 * (m + 1)) =
          3 * ((m + 1) * m) + 4 * (m + 1) := by omega
      have hbound : 3 * ((m + 1) * m) + 4 * (m + 1) ≤ 4 * (m + 1) ^ 2 := by nlinarith
      nlinarith
    omega

theorem qaoaCircuit_length_le_three_mul {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) {p : ℕ}
    (hp : 1 ≤ p) (γ β : Fin p → ℝ) :
    (qaoaCircuit Q p γ β).length ≤ 3 * n ^ 2 * p :=
  (qaoaCircuit_length_le Q p γ β).trans (qaoaMaxGateCount_le_three_mul hp)

/-- **Formalization note on Lemma 2's intermediate formula (`main.tex:301`)**: counting all `3`
gates per off-diagonal QUBO pair (`2 CNOT + 1 R_Z`) plus `n` local `R_Z` and `n` local `R_X`
gates gives `qaoaMaxGateCount n p = n + p * (n^2 + n) + p * n.choose 2`, which strictly exceeds
the simplified expression `n + p * (n^2 + n)` printed on `main.tex:301` whenever `n ≥ 2` and
`p ≥ 1`, while remaining `Θ(n^2 p)`. -/
theorem qaoaMaxGateCount_eq_paperFormula_add (n p : ℕ) :
    qaoaMaxGateCount n p = n + p * (n ^ 2 + n) + p * n.choose 2 := by
  unfold qaoaMaxGateCount
  have h2choose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hinner : 3 * n.choose 2 + 2 * n = (n ^ 2 + n) + n.choose 2 := by
    have : 2 * n.choose 2 + n = n ^ 2 := by
      cases n with
      | zero => simp
      | succ m =>
        have h2c : 2 * (m + 1).choose 2 = (m + 1) * m := by simpa using h2choose
        nlinarith
    omega
  rw [hinner, Nat.mul_add, Nat.add_assoc]

theorem paperFormula_lt_qaoaMaxGateCount {n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p) :
    n + p * (n ^ 2 + n) < qaoaMaxGateCount n p := by
  rw [qaoaMaxGateCount_eq_paperFormula_add]
  have hpos : 0 < n.choose 2 := Nat.choose_pos hn
  have hmul : 0 < p * n.choose 2 := Nat.mul_pos hp hpos
  omega

end Papers.arxiv_2304_07218

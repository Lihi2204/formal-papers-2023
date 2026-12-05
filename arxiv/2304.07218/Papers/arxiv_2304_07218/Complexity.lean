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

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2304_07218.Algorithm
public import Papers.arxiv_2304_07218.QUBO
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Performance Analysis: Lemma 1, Lemma 2, Classical & Quantum Runtime Bounds

This module formalizes Section 4.1 (`sec:performance`, `main.tex:279–317`) of Venkatesh, Macaluso,
and Klusch (`arXiv:2304.07218`), using `Cslib.CostIsBigO`
(`CslibFrontier.Foundations.Analysis.Asymptotics.CostBound`) and Mathlib's `Asymptotics.IsBigO`.

## Main definitions

* `Papers.arxiv_2304_07218.quacsPeakQubits`: maximum qubit count over all QAOA circuits
  invoked during a QuACS split tree.
* `Papers.arxiv_2304_07218.quacsPeakGates` and `quacsTotalGates`: peak (per-circuit) and
  cumulative (summed across all calls) single- and two-qubit gate counts for $p$-layered QAOA.
* `Papers.arxiv_2304_07218.quacsClassicalCost` and `quacsQuantumRuntime`: exact classical
  exhaustive-search cost `∑ 2^|S|` (Eq. `(3)`) and quantum QAOA runtime `∑ |S| * p`.
* `Papers.arxiv_2304_07218.factorialISG`: explicit `n`-agent complete ISG with strictly negative
  weights `w_{ij} = -(max i j)!` realizing the worst-case `(n - 1)`-step peeling sequence
  `n → n - 1 → … → 2`.

## Main results

* `Papers.arxiv_2304_07218.lemma_qubit_complexity`: **Lemma 1** (`lemma:qubit complexity`,
  `main.tex:282–289`), proving QuACS requires at most `n` qubits (`O(n)`), with every step after
  the initial split using strictly fewer than `n` qubits.
* `Papers.arxiv_2304_07218.lemma_gate_complexity`: **Lemma 2** (`lemma:gate complexity`,
  `main.tex:291–302`), proving every $p$-layered QAOA circuit executed by QuACS uses at most
  `qaoaMaxGateCount n p ≤ 3 * n^2 * p` single- and two-qubit gates (`O(n^2 p)` jointly in
  `(n, p)`).
* `Papers.arxiv_2304_07218.classical_runtime_eq3_isBigO` and
  `classical_runtime_isBigO_two_pow`: **Eq. (3)** (`eqn:complexity classical`, `main.tex:308–313`),
  proving `∑ 2^|S| ≤ 2^(n + 1) - 4`, which is both `O(2^n)` and `O(n 2^n)`.
* `Papers.arxiv_2304_07218.quantum_runtime_isBigO` and `quantum_runtime_p_one_isBigO`:
  worst-case quantum runtime `O(n^2 p)`, specializing to `O(n^2)` for `p = 1` (`main.tex:315–316`).
* `Papers.arxiv_2304_07218.quacsTotalGates_isBigO_cube` and
  `not_isBigO_quacsTotalGates_sq`: formalization note establishing that if gate counts are summed
  *cumulatively* across all sequential QAOA calls rather than measured per circuit, the worst-case
  count is `Θ(n^3 p)` (witnessed by `factorialISG n`) and not `O(n^2 p)`.
-/

public section

namespace Papers.arxiv_2304_07218

open Asymptotics Cslib Filter

/-! ### Exact Combinatorial Tree-Extremality Bounds -/

private theorem two_pow_split_ineq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 ^ (a + b) + (2 ^ (a + 1) - 4) + (2 ^ (b + 1) - 4) ≤ 2 ^ (a + b + 1) - 4 := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
  have hpow : 2 ^ a' + 2 ^ b' ≤ 2 ^ (a' + b') + 1 := by
    have h1 : 1 ≤ 2 ^ a' := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ b' := Nat.one_le_two_pow
    have hprod : (2 ^ a' - 1) * (2 ^ b' - 1) ≥ 0 := Nat.zero_le _
    rw [pow_add]
    nlinarith
  have h4a : 4 ≤ 2 ^ (1 + a' + 1) := by
    have : 2 ^ (1 + a' + 1) = 4 * 2 ^ a' := by ring
    have : 1 ≤ 2 ^ a' := Nat.one_le_two_pow
    omega
  have h4b : 4 ≤ 2 ^ (1 + b' + 1) := by
    have : 2 ^ (1 + b' + 1) = 4 * 2 ^ b' := by ring
    have : 1 ≤ 2 ^ b' := Nat.one_le_two_pow
    omega
  have h4ab : 4 ≤ 2 ^ (1 + a' + (1 + b') + 1) := by
    have : 2 ^ (1 + a' + (1 + b') + 1) = 8 * 2 ^ (a' + b') := by ring
    have : 1 ≤ 2 ^ (a' + b') := Nat.one_le_two_pow
    omega
  have ha_eq : 2 ^ (1 + a' + 1) = 4 * 2 ^ a' := by ring
  have hb_eq : 2 ^ (1 + b' + 1) = 4 * 2 ^ b' := by ring
  have hab_eq : 2 ^ (1 + a' + (1 + b')) = 4 * 2 ^ (a' + b') := by ring
  have hab1_eq : 2 ^ (1 + a' + (1 + b') + 1) = 8 * 2 ^ (a' + b') := by ring
  omega

private theorem tri_split_ineq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a + b) + (a * (a + 1) / 2 - 1) + (b * (b + 1) / 2 - 1) ≤
      (a + b) * (a + b + 1) / 2 - 1 := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
  have heva : 2 ∣ (1 + a') * (1 + a' + 1) := Nat.even_mul_succ_self (1 + a') |>.two_dvd
  have hevb : 2 ∣ (1 + b') * (1 + b' + 1) := Nat.even_mul_succ_self (1 + b') |>.two_dvd
  have hevab : 2 ∣ (1 + a' + (1 + b')) * (1 + a' + (1 + b') + 1) :=
    Nat.even_mul_succ_self (1 + a' + (1 + b')) |>.two_dvd
  have ha2 : 2 * ((1 + a') * (1 + a' + 1) / 2) = (1 + a') * (1 + a' + 1) := Nat.mul_div_cancel' heva
  have hb2 : 2 * ((1 + b') * (1 + b' + 1) / 2) = (1 + b') * (1 + b' + 1) := Nat.mul_div_cancel' hevb
  have hab2 : 2 * ((1 + a' + (1 + b')) * (1 + a' + (1 + b') + 1) / 2) =
      (1 + a' + (1 + b')) * (1 + a' + (1 + b') + 1) := Nat.mul_div_cancel' hevab
  have h1 : 1 ≤ (1 + a') * (1 + a' + 1) / 2 := by nlinarith
  have h2 : 1 ≤ (1 + b') * (1 + b' + 1) / 2 := by nlinarith
  have h3 : 1 ≤ (1 + a' + (1 + b')) * (1 + a' + (1 + b') + 1) / 2 := by nlinarith
  have hmul :
      2 * ((1 + a' + (1 + b')) + (1 + a') * (1 + a' + 1) / 2 + (1 + b') * (1 + b' + 1) / 2) ≤
        2 * ((1 + a' + (1 + b')) * (1 + a' + (1 + b') + 1) / 2) + 2 := by
    nlinarith
  omega

private theorem choose_three_split_ineq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a + b).choose 2 + (a + 1).choose 3 + (b + 1).choose 3 ≤ (a + b + 1).choose 3 := by
  have hstep : (a + b + 1).choose 3 = (a + b).choose 2 + (a + b).choose 3 :=
    Nat.choose_succ_succ (a + b) 2
  have hvand : (a + b).choose 3 =
      a.choose 3 + a.choose 2 * b + a * b.choose 2 + b.choose 3 := by
    have h := Nat.add_choose_eq a b 3
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.choose i * b.choose j) 3] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    norm_num at h
    linarith
  have hpa : (a + 1).choose 3 = a.choose 3 + a.choose 2 := by
    rw [Nat.choose_succ_succ, add_comm]
  have hpb : (b + 1).choose 3 = b.choose 3 + b.choose 2 := by
    rw [Nat.choose_succ_succ, add_comm]
  have h1 : a.choose 2 ≤ a.choose 2 * b := Nat.le_mul_of_pos_right _ hb
  have h2 : b.choose 2 ≤ a * b.choose 2 := Nat.le_mul_of_pos_left _ ha
  omega

namespace SplitTree

variable {A : Type*}

private theorem isValid_split_cards [DecidableEq A] {S : Finset A} {l r : SplitTree A}
    (ht : (split S l r).IsValid) :
    l.IsValid ∧ r.IsValid ∧ 1 ≤ l.root.card ∧ 1 ≤ r.root.card ∧
      S.card = l.root.card + r.root.card := by
  rcases isValid_split_iff.1 ht with ⟨hl, hr, hdisj, hunion⟩
  refine ⟨hl, hr, Finset.card_pos.2 hl.root_nonempty, Finset.card_pos.2 hr.root_nonempty, ?_⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-- **Exact call-count bound (`main.tex:306, 316`)**: any valid split tree on `n` agents invokes
the min-cut / QAOA subroutine on at most `n - 1` coalitions of size `≥ 2`. -/
theorem IsValid.queriedCoalitions_length_le [DecidableEq A] {t : SplitTree A} (ht : t.IsValid) :
    t.queriedCoalitions.length ≤ t.root.card - 1 := by
  induction t with
  | leaf S =>
    have hpos : 1 ≤ S.card := Finset.card_pos.2 (isValid_leaf_iff.1 ht)
    simp only [queriedCoalitions_leaf, root_leaf]
    split_ifs with h
    · simp; omega
    · simp
  | split S l r ihl ihr =>
    obtain ⟨hl, hr, hlpos, hrpos, hcard⟩ := isValid_split_cards ht
    have h1 := ihl hl
    have h2 := ihr hr
    simp only [queriedCoalitions_split, List.length_cons, List.length_append, root_split]
    omega

/-- **Exact sum-of-sizes bound**: across all min-cut / QAOA queries in any valid split tree on `n`
agents, `∑ |Q| ≤ n (n + 1) / 2 - 1`. -/
theorem IsValid.sum_queried_card_le [DecidableEq A] {t : SplitTree A} (ht : t.IsValid) :
    (t.queriedCoalitions.map Finset.card).sum ≤ t.root.card * (t.root.card + 1) / 2 - 1 := by
  induction t with
  | leaf S =>
    have hpos : 1 ≤ S.card := Finset.card_pos.2 (isValid_leaf_iff.1 ht)
    simp only [queriedCoalitions_leaf, root_leaf]
    split_ifs with h
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hev : 2 ∣ S.card * (S.card + 1) := Nat.even_mul_succ_self S.card |>.two_dvd
      have h2 : 2 * (S.card * (S.card + 1) / 2) = S.card * (S.card + 1) :=
        Nat.mul_div_cancel' hev
      have hge : S.card + 1 ≤ S.card * (S.card + 1) / 2 := by nlinarith
      omega
    · simp
  | split S l r ihl ihr =>
    obtain ⟨hl, hr, hlpos, hrpos, hcard⟩ := isValid_split_cards ht
    simp only [queriedCoalitions_split, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, root_split]
    have hstep := tri_split_ineq hlpos hrpos
    have h1 := ihl hl
    have h2 := ihr hr
    rw [hcard]
    omega

/-- **Exact classical-cost bound (Eq. (3), `main.tex:311`)**: across all min-cut queries in any
valid split tree on `n` agents, `∑ 2^|Q| ≤ 2^(n + 1) - 4`. -/
theorem IsValid.sum_queried_two_pow_le [DecidableEq A] {t : SplitTree A} (ht : t.IsValid) :
    (t.queriedCoalitions.map fun S => 2 ^ S.card).sum ≤ 2 ^ (t.root.card + 1) - 4 := by
  induction t with
  | leaf S =>
    simp only [queriedCoalitions_leaf, root_leaf]
    split_ifs with h
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h4 : 4 ≤ 2 ^ S.card := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ S.card := Nat.pow_le_pow_right (by norm_num) h
      have hpow : 2 ^ (S.card + 1) = 2 * 2 ^ S.card := by ring
      omega
    · simp
  | split S l r ihl ihr =>
    obtain ⟨hl, hr, hlpos, hrpos, hcard⟩ := isValid_split_cards ht
    simp only [queriedCoalitions_split, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, root_split]
    have hstep := two_pow_split_ineq hlpos hrpos
    have h1 := ihl hl
    have h2 := ihr hr
    rw [hcard]
    omega

/-- **Exact sum-of-pairs bound**: across all min-cut queries in any valid split tree on `n` agents,
`∑ C(|Q|, 2) ≤ C(n + 1, 3)`. -/
theorem IsValid.sum_queried_choose_two_le [DecidableEq A] {t : SplitTree A} (ht : t.IsValid) :
    (t.queriedCoalitions.map fun S => S.card.choose 2).sum ≤ (t.root.card + 1).choose 3 := by
  induction t with
  | leaf S =>
    simp only [queriedCoalitions_leaf, root_leaf]
    split_ifs with h
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [Nat.choose_succ_succ]
      omega
    · simp
  | split S l r ihl ihr =>
    obtain ⟨hl, hr, hlpos, hrpos, hcard⟩ := isValid_split_cards ht
    simp only [queriedCoalitions_split, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, root_split]
    have hstep := choose_three_split_ineq hlpos hrpos
    have h1 := ihl hl
    have h2 := ihr hr
    rw [hcard]
    omega

end SplitTree

/-! ### Lemma 1: Qubit Complexity (`lemma:qubit complexity`, `main.tex:282–289`) -/

/-- Peak number of qubits required across all QAOA invocations in a QuACS split tree. -/
def quacsPeakQubits {A : Type*} (t : SplitTree A) : ℕ :=
  (t.queriedCoalitions.map Finset.card).foldr max 0

@[simp]
theorem quacsPeakQubits_leaf {A : Type*} (S : Finset A) :
    quacsPeakQubits (.leaf S) = if 2 ≤ S.card then S.card else 0 := by
  simp only [quacsPeakQubits, SplitTree.queriedCoalitions_leaf]
  split_ifs <;> simp

private theorem list_foldr_max_le {l : List ℕ} {m : ℕ} (h : ∀ x ∈ l, x ≤ m) :
    l.foldr max 0 ≤ m := by
  induction l with
  | nil => exact Nat.zero_le m
  | cons a as ih =>
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem le_list_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

/-- Every QAOA invocation in a QuACS execution on a nonempty root coalition `S₀` operates on at
most `|S₀|` qubits (`main.tex:287–288`). -/
theorem quacs_step_qubits_le {A : Type*} [DecidableEq A]
    (G : InducedSubgraphGame A) (oracle : SplitOracle A)
    {S₀ Q : Finset A} (hS₀ : S₀.Nonempty)
    (hQ : Q ∈ (quacsTree G oracle S₀).queriedCoalitions) :
    Q.card ≤ S₀.card := by
  have hsub := (quacsTree_isValid G oracle hS₀).mem_queried_subset_root hQ
  rw [quacsTree_root] at hsub
  exact Finset.card_le_card hsub

/-- Every subsequent QAOA call after the initial split operates on coalitions of size **strictly
smaller** than the parent coalition size `|S|` (`main.tex:288`). -/
theorem quacs_subsequent_qubits_lt {A : Type*} [DecidableEq A]
    {S : Finset A} {l r : SplitTree A} (ht : (SplitTree.split S l r).IsValid)
    {Q : Finset A} (hQ : Q ∈ l.queriedCoalitions ++ r.queriedCoalitions) :
    Q.card < S.card := by
  rcases (SplitTree.isValid_split_iff.1 ht) with ⟨hl, hr, hdisj, hunion⟩
  have hcard : S.card = l.root.card + r.root.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hlpos : 1 ≤ l.root.card := Finset.card_pos.2 hl.root_nonempty
  have hrpos : 1 ≤ r.root.card := Finset.card_pos.2 hr.root_nonempty
  rcases List.mem_append.1 hQ with hQl | hQr
  · have hle : Q.card ≤ l.root.card := Finset.card_le_card (hl.mem_queried_subset_root hQl)
    omega
  · have hle : Q.card ≤ r.root.card := Finset.card_le_card (hr.mem_queried_subset_root hQr)
    omega

/-- Exact upper bound: peak qubit requirement of QuACS on an `n`-agent ISG is at most `n`. -/
theorem quacsPeakQubits_le {A : Type*} [Fintype A] [DecidableEq A]
    (G : InducedSubgraphGame A) (oracle : SplitOracle A) :
    quacsPeakQubits (quacsTree G oracle Finset.univ) ≤ Fintype.card A := by
  refine list_foldr_max_le fun k hk => ?_
  obtain ⟨Q, _, rfl⟩ := List.mem_map.1 hk
  exact Finset.card_le_univ Q

/-- For `n ≥ 2` agents, the initial grand-coalition split attains the peak of exactly `n` qubits
(`main.tex:287`). -/
theorem quacsPeakQubits_eq_of_two_le {A : Type*} [Fintype A] [DecidableEq A]
    (G : InducedSubgraphGame A) (oracle : SplitOracle A) (hcard : 2 ≤ Fintype.card A) :
    quacsPeakQubits (quacsTree G oracle Finset.univ) = Fintype.card A := by
  refine le_antisymm (quacsPeakQubits_le G oracle) ?_
  have h2 : 2 ≤ (Finset.univ : Finset A).card := by simpa using hcard
  have hmem : Finset.univ ∈ (quacsTree G oracle Finset.univ).queriedCoalitions :=
    quacsTree_root_mem_queried G oracle h2
  have hmap : Fintype.card A ∈
      (quacsTree G oracle Finset.univ).queriedCoalitions.map Finset.card :=
    List.mem_map.2 ⟨Finset.univ, hmem, Finset.card_univ⟩
  exact le_list_foldr_max hmap

/-- **Lemma 1 (`lemma:qubit complexity`, `main.tex:282–289`)**: QuACS using a $p$-layered QAOA
circuit requires `O(n)` qubits (at most `n`) to solve any `n`-agent ISG problem. -/
theorem lemma_qubit_complexity :
    CostIsBigO Filter.atTop (fun n : ℕ => (n : ℝ))
      (fun inst : Σ n : ℕ, InducedSubgraphGame (Fin n) × SplitOracle (Fin n) => inst.1)
      (fun inst => quacsPeakQubits (quacsTree inst.2.1 inst.2.2 Finset.univ)) := by
  refine CostIsBigO.of_le_add_mul 0 1 fun ⟨n, G, oracle⟩ => ?_
  simpa using quacsPeakQubits_le G oracle

/-! ### Lemma 2: Gate Complexity (`lemma:gate complexity`, `main.tex:291–302`) -/

/-- Peak (per-circuit) single- and two-qubit gate count across all $p$-layered QAOA circuits
executed during a QuACS split tree. -/
def quacsPeakGates {A : Type*} (t : SplitTree A) (p : ℕ) : ℕ :=
  (t.queriedCoalitions.map fun S => qaoaMaxGateCount S.card p).foldr max 0

@[simp]
theorem quacsPeakGates_leaf {A : Type*} (S : Finset A) (p : ℕ) :
    quacsPeakGates (.leaf S) p = if 2 ≤ S.card then qaoaMaxGateCount S.card p else 0 := by
  simp only [quacsPeakGates, SplitTree.queriedCoalitions_leaf]
  split_ifs <;> simp

theorem qaoaMaxGateCount_mono {n₁ n₂ p₁ p₂ : ℕ} (hn : n₁ ≤ n₂) (hp : p₁ ≤ p₂) :
    qaoaMaxGateCount n₁ p₁ ≤ qaoaMaxGateCount n₂ p₂ := by
  rw [qaoaMaxGateCount_eq, qaoaMaxGateCount_eq]
  have hc : n₁.choose 2 ≤ n₂.choose 2 := Nat.choose_le_choose 2 hn
  gcongr

/-- For every queried subcoalition `S` in a QuACS run on `n` agents and any reindexing
`e : Fin S.card ≃ S`, the actual $p$-layered QAOA circuit `qaoaCircuit` on `S` uses purely 1- and
2-qubit gates and has gate count at most `qaoaMaxGateCount n p ≤ 3 * n^2 * p` (for `p ≥ 1`). -/
theorem quacs_step_qaoaCircuit_length_le {A : Type*} [Fintype A]
    (G : InducedSubgraphGame A) (S : Finset A) (e : Fin S.card ≃ S)
    {p : ℕ} (hp : 1 ≤ p) (γ β : Fin p → ℝ) :
    let G_S : InducedSubgraphGame (Fin S.card) :=
      ⟨fun i j => G.weight (e i).1 (e j).1, fun _ _ => G.weight_symm _ _⟩
    let C := qaoaCircuit (minCutQubo G_S) p γ β
    (∀ g ∈ C, g.arity = 1 ∨ g.arity = 2) ∧
      C.length ≤ qaoaMaxGateCount (Fintype.card A) p ∧
      C.length ≤ 3 * (Fintype.card A) ^ 2 * p := by
  intro G_S C
  refine ⟨qaoaCircuit_arity_le_two (minCutQubo G_S) p γ β, ?_, ?_⟩
  · exact (qaoaCircuit_length_le (minCutQubo G_S) p γ β).trans
      (qaoaMaxGateCount_mono (Finset.card_le_univ S) (le_refl p))
  · exact ((qaoaCircuit_length_le (minCutQubo G_S) p γ β).trans
      (qaoaMaxGateCount_mono (Finset.card_le_univ S) (le_refl p))).trans
      (qaoaMaxGateCount_le_three_mul hp)

/-- Peak per-circuit gate count of QuACS on `n` agents with a $p$-layered QAOA circuit is at most
`qaoaMaxGateCount n p`. -/
theorem quacsPeakGates_le {A : Type*} [Fintype A] [DecidableEq A]
    (G : InducedSubgraphGame A) (oracle : SplitOracle A) (p : ℕ) :
    quacsPeakGates (quacsTree G oracle Finset.univ) p ≤ qaoaMaxGateCount (Fintype.card A) p := by
  refine list_foldr_max_le fun g hg => ?_
  obtain ⟨Q, _, rfl⟩ := List.mem_map.1 hg
  exact qaoaMaxGateCount_mono (Finset.card_le_univ Q) (le_refl p)

/-- **Lemma 2 (`lemma:gate complexity`, `main.tex:291–302`) — multivariate form**: the per-circuit
single- and two-qubit gate requirement of QuACS using a $p$-layered QAOA circuit is `O(n^2 p)`
jointly as `(n, p) → ∞`. -/
theorem lemma_gate_complexity :
    CostIsBigO (Filter.atTop : Filter (ℕ × ℕ))
      (fun np : ℕ × ℕ => (np.1 : ℝ) ^ 2 * (np.2 : ℝ))
      (fun inst : Σ n : ℕ, ℕ × InducedSubgraphGame (Fin n) × SplitOracle (Fin n) =>
        (inst.1, inst.2.1))
      (fun inst => quacsPeakGates (quacsTree inst.2.2.1 inst.2.2.2 Finset.univ) inst.2.1) := by
  refine CostIsBigO.of_le_nat (F := fun np : ℕ × ℕ => qaoaMaxGateCount np.1 np.2)
    (fun a b hab => qaoaMaxGateCount_mono hab.1 hab.2) ?_
    (fun ⟨n, p, G, oracle⟩ => by simpa using quacsPeakGates_le G oracle p)
  refine IsBigO.of_bound 3 ?_
  filter_upwards [Filter.eventually_ge_atTop ((1, 1) : ℕ × ℕ)] with np hnp
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hle : qaoaMaxGateCount np.1 np.2 ≤ 3 * np.1 ^ 2 * np.2 :=
    qaoaMaxGateCount_le_three_mul hnp.2
  have hcast : (qaoaMaxGateCount np.1 np.2 : ℝ) ≤ (3 * np.1 ^ 2 * np.2 : ℕ) :=
    Nat.cast_le.2 hle
  push_cast at hcast
  linarith

/-- **Lemma 2 (`lemma:gate complexity`) — fixed-depth univariate form**: for every `p ≥ 1`, the
peak single- and two-qubit gate count of QuACS is `O(n^2 p)` as `n → ∞`. -/
theorem lemma_gate_complexity_fixed_p {p : ℕ} (hp : 1 ≤ p) :
    CostIsBigO Filter.atTop (fun n : ℕ => (n : ℝ) ^ 2 * (p : ℝ))
      (fun inst : Σ n : ℕ, InducedSubgraphGame (Fin n) × SplitOracle (Fin n) => inst.1)
      (fun inst => quacsPeakGates (quacsTree inst.2.1 inst.2.2 Finset.univ) p) := by
  refine CostIsBigO.of_le_nat (F := fun n => qaoaMaxGateCount n p)
    (fun _ _ h => qaoaMaxGateCount_mono h (le_refl p)) ?_
    (fun ⟨n, G, oracle⟩ => by simpa using quacsPeakGates_le G oracle p)
  refine IsBigO.of_bound 3 ?_
  filter_upwards with n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hcast : (qaoaMaxGateCount n p : ℝ) ≤ (3 * n ^ 2 * p : ℕ) :=
    Nat.cast_le.2 (qaoaMaxGateCount_le_three_mul hp)
  push_cast at hcast
  linarith

/-! ### Classical Runtime (Eq. (3), `main.tex:308–313`) and Quantum Runtime (`main.tex:315–316`) -/

/-- Classical exhaustive-bipartition cost `∑_{S queried} 2^|S|` of QuACS (`main.tex:305, 311`). -/
def quacsClassicalCost {A : Type*} (t : SplitTree A) : ℕ :=
  (t.queriedCoalitions.map fun S => 2 ^ S.card).sum

@[simp]
theorem quacsClassicalCost_leaf {A : Type*} (S : Finset A) :
    quacsClassicalCost (.leaf S) = if 2 ≤ S.card then 2 ^ S.card else 0 := by
  simp only [quacsClassicalCost, SplitTree.queriedCoalitions_leaf]
  split_ifs <;> simp

/-- Exact closed form for the geometric sum `∑_{k = 2}^n 2^k = 2^(n + 1) - 4` (`n ≥ 1`). -/
theorem sum_Icc_two_pow (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, 2 ^ k = 2 ^ (n + 1) - 4 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h2 : 2 ≤ m + 1 := by omega
    rw [Finset.sum_Icc_succ_top h2, ih]
    have h4 : 4 ≤ 2 ^ (m + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) h2
    have hpow : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
    omega

theorem quacsClassicalCost_le {A : Type*} [Fintype A] [DecidableEq A]
    (G : InducedSubgraphGame A) (oracle : SplitOracle A) :
    quacsClassicalCost (quacsTree G oracle Finset.univ) ≤ 2 ^ (Fintype.card A + 1) - 4 := by
  by_cases hne : (Finset.univ : Finset A).Nonempty
  · have h := (quacsTree_isValid G oracle hne).sum_queried_two_pow_le
    simpa [quacsClassicalCost] using h
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hcard : Fintype.card A = 0 := by
      rw [← Finset.card_univ, hne]; simp
    have hleaf : quacsTree G oracle Finset.univ = .leaf Finset.univ :=
      quacsTree_of_card_lt_two G oracle (by rw [Finset.card_univ, hcard]; omega)
    simp [quacsClassicalCost, hleaf, hcard]

/-- Tight classical runtime bound: `quacsClassicalCost` is `O(2^n)` across all split trees. -/
theorem classical_runtime_isBigO_two_pow :
    CostIsBigO Filter.atTop (fun n : ℕ => (2 : ℝ) ^ n)
      (fun inst : Σ n : ℕ, InducedSubgraphGame (Fin n) × SplitOracle (Fin n) => inst.1)
      (fun inst => quacsClassicalCost (quacsTree inst.2.1 inst.2.2 Finset.univ)) := by
  refine CostIsBigO.of_le_nat (F := fun n => 2 ^ (n + 1) - 4)
    (fun a b hab => Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 4) ?_
    (fun ⟨n, G, oracle⟩ => by simpa using quacsClassicalCost_le G oracle)
  refine IsBigO.of_bound 2 ?_
  filter_upwards with n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hle : 2 ^ (n + 1) - 4 ≤ 2 * 2 ^ n := by
    have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega
  have hcast : ((2 ^ (n + 1) - 4 : ℕ) : ℝ) ≤ (2 * 2 ^ n : ℕ) := Nat.cast_le.2 hle
  push_cast at hcast
  exact hcast

/-- **Equation (3) (`eqn:complexity classical`, `main.tex:308–313`)**: the classical runtime of
QuACS satisfies `∑_{S queried} 2^|S| = O(n 2^n)`. -/
theorem classical_runtime_eq3_isBigO :
    CostIsBigO Filter.atTop (fun n : ℕ => (n : ℝ) * (2 : ℝ) ^ n)
      (fun inst : Σ n : ℕ, InducedSubgraphGame (Fin n) × SplitOracle (Fin n) => inst.1)
      (fun inst => quacsClassicalCost (quacsTree inst.2.1 inst.2.2 Finset.univ)) := by
  refine classical_runtime_isBigO_two_pow.trans_isBigO ?_
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) n]

/-- Total quantum QAOA runtime `∑_{S queried} |S| * p` assuming each $p$-layered QAOA call on `k`
qubits takes runtime `O(k p)` (`main.tex:315–316`, citing Crooks 2018). -/
def quacsQuantumRuntime {A : Type*} (t : SplitTree A) (p : ℕ) : ℕ :=
  (t.queriedCoalitions.map fun S => S.card * p).sum

@[simp]
theorem quacsQuantumRuntime_leaf {A : Type*} (S : Finset A) (p : ℕ) :
    quacsQuantumRuntime (.leaf S) p = if 2 ≤ S.card then S.card * p else 0 := by
  simp only [quacsQuantumRuntime, SplitTree.queriedCoalitions_leaf]
  split_ifs <;> simp

theorem quacsQuantumRuntime_le {A : Type*} [Fintype A] [DecidableEq A]
    (G : InducedSubgraphGame A) (oracle : SplitOracle A) (p : ℕ) :
    quacsQuantumRuntime (quacsTree G oracle Finset.univ) p ≤
      (Fintype.card A * (Fintype.card A + 1) / 2 - 1) * p := by
  have hfac :
      quacsQuantumRuntime (quacsTree G oracle Finset.univ) p =
        ((quacsTree G oracle Finset.univ).queriedCoalitions.map Finset.card).sum * p := by
    unfold quacsQuantumRuntime
    induction (quacsTree G oracle Finset.univ).queriedCoalitions with
    | nil => simp
    | cons S rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul]
  rw [hfac]
  by_cases hne : (Finset.univ : Finset A).Nonempty
  · have h := (quacsTree_isValid G oracle hne).sum_queried_card_le
    simpa using Nat.mul_le_mul_right p h
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hcard : Fintype.card A = 0 := by rw [← Finset.card_univ, hne]; simp
    have hleaf : quacsTree G oracle Finset.univ = .leaf Finset.univ :=
      quacsTree_of_card_lt_two G oracle (by rw [Finset.card_univ, hcard]; omega)
    simp [hleaf, hcard]

/-- **Quantum runtime complexity (`main.tex:315–316`) — general depth `p`**: total runtime across
all QAOA calls is `O(n^2 p)` jointly in `(n, p)`. -/
theorem quantum_runtime_isBigO :
    CostIsBigO (Filter.atTop : Filter (ℕ × ℕ))
      (fun np : ℕ × ℕ => (np.1 : ℝ) ^ 2 * (np.2 : ℝ))
      (fun inst : Σ n : ℕ, ℕ × InducedSubgraphGame (Fin n) × SplitOracle (Fin n) =>
        (inst.1, inst.2.1))
      (fun inst => quacsQuantumRuntime (quacsTree inst.2.2.1 inst.2.2.2 Finset.univ) inst.2.1) := by
  refine CostIsBigO.of_le_nat (F := fun np : ℕ × ℕ => (np.1 * (np.1 + 1) / 2 - 1) * np.2)
    (fun a b hab => by
      have h1 : a.1 * (a.1 + 1) / 2 ≤ b.1 * (b.1 + 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul hab.1 (Nat.add_le_add_right hab.1 1))
      exact Nat.mul_le_mul (Nat.sub_le_sub_right h1 1) hab.2)
    ?_ (fun ⟨n, p, G, oracle⟩ => by simpa using quacsQuantumRuntime_le G oracle p)
  refine IsBigO.of_bound 1 ?_
  filter_upwards with np
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]
  have htri : np.1 * (np.1 + 1) / 2 - 1 ≤ np.1 ^ 2 := by
    have hev : 2 ∣ np.1 * (np.1 + 1) := Nat.even_mul_succ_self np.1 |>.two_dvd
    have h2 : 2 * (np.1 * (np.1 + 1) / 2) = np.1 * (np.1 + 1) := Nat.mul_div_cancel' hev
    have hle : np.1 * (np.1 + 1) / 2 ≤ np.1 ^ 2 := by nlinarith
    exact (Nat.sub_le _ 1).trans hle
  have hcast : (((np.1 * (np.1 + 1) / 2 - 1) * np.2 : ℕ) : ℝ) ≤ (np.1 ^ 2 * np.2 : ℕ) :=
    Nat.cast_le.2 (Nat.mul_le_mul_right np.2 htri)
  simpa only [Nat.cast_mul, Nat.cast_pow] using hcast

/-- **Quantum runtime complexity for `p = 1` (`main.tex:141, 316`)**: with single-layer QAOA
(`p = 1`), the worst-case runtime of QuACS is `O(n^2)`. -/
theorem quantum_runtime_p_one_isBigO :
    CostIsBigO Filter.atTop (fun n : ℕ => (n : ℝ) ^ 2)
      (fun inst : Σ n : ℕ, InducedSubgraphGame (Fin n) × SplitOracle (Fin n) => inst.1)
      (fun inst => quacsQuantumRuntime (quacsTree inst.2.1 inst.2.2 Finset.univ) 1) := by
  refine CostIsBigO.of_le_nat (F := fun n => n * (n + 1) / 2 - 1)
    (fun a b hab => Nat.sub_le_sub_right
      (Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.add_le_add_right hab 1))) 1)
    ?_ (fun ⟨n, G, oracle⟩ => by simpa using quacsQuantumRuntime_le G oracle 1)
  refine IsBigO.of_bound 1 ?_
  filter_upwards with n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]
  have htri : n * (n + 1) / 2 - 1 ≤ n ^ 2 := by
    have hev : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
    have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' hev
    have hle : n * (n + 1) / 2 ≤ n ^ 2 := by nlinarith
    exact (Nat.sub_le _ 1).trans hle
  have hcast : ((n * (n + 1) / 2 - 1 : ℕ) : ℝ) ≤ (n ^ 2 : ℕ) := Nat.cast_le.2 htri
  push_cast at hcast
  exact hcast

/-! ### Cumulative Gate Count & Worst-Case Factorial-Weight ISG Family -/

/-- **Cumulative** single- and two-qubit gate count summed across *all* QAOA invocations in a
QuACS split tree (contrasted with per-circuit `quacsPeakGates`). -/
def quacsTotalGates {A : Type*} (t : SplitTree A) (p : ℕ) : ℕ :=
  (t.queriedCoalitions.map fun S => qaoaMaxGateCount S.card p).sum

@[simp]
theorem quacsTotalGates_leaf {A : Type*} (S : Finset A) (p : ℕ) :
    quacsTotalGates (.leaf S) p = if 2 ≤ S.card then qaoaMaxGateCount S.card p else 0 := by
  simp only [quacsTotalGates, SplitTree.queriedCoalitions_leaf]
  split_ifs <;> simp

private theorem quacsTotalGates_decomp {A : Type*} (t : SplitTree A) (p : ℕ) :
    quacsTotalGates t p =
      (t.queriedCoalitions.map Finset.card).sum +
        p * (3 * (t.queriedCoalitions.map fun S => S.card.choose 2).sum +
          2 * (t.queriedCoalitions.map Finset.card).sum) := by
  unfold quacsTotalGates
  induction t.queriedCoalitions with
  | nil => simp
  | cons S rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, qaoaMaxGateCount_eq]
    ring

theorem quacsTotalGates_le {A : Type*} [Fintype A] [DecidableEq A]
    (G : InducedSubgraphGame A) (oracle : SplitOracle A) (p : ℕ) :
    quacsTotalGates (quacsTree G oracle Finset.univ) p ≤
      (Fintype.card A * (Fintype.card A + 1) / 2 - 1) +
        p * (3 * (Fintype.card A + 1).choose 3 +
          2 * (Fintype.card A * (Fintype.card A + 1) / 2 - 1)) := by
  rw [quacsTotalGates_decomp]
  by_cases hne : (Finset.univ : Finset A).Nonempty
  · have hvalid := quacsTree_isValid G oracle hne
    have h1 := hvalid.sum_queried_card_le
    have h2 := hvalid.sum_queried_choose_two_le
    simp only [quacsTree_root, Finset.card_univ] at h1 h2
    gcongr
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hcard : Fintype.card A = 0 := by rw [← Finset.card_univ, hne]; simp
    have hleaf : quacsTree G oracle Finset.univ = .leaf Finset.univ :=
      quacsTree_of_card_lt_two G oracle (by rw [Finset.card_univ, hcard]; omega)
    simp [hleaf, hcard]

/-- Universal cubic upper bound on cumulative gates across all sequential QAOA calls:
`quacsTotalGates` is `O(n^3 p)` jointly in `(n, p)`. -/
theorem quacsTotalGates_isBigO_cube :
    CostIsBigO (Filter.atTop : Filter (ℕ × ℕ))
      (fun np : ℕ × ℕ => (np.1 : ℝ) ^ 3 * (np.2 : ℝ))
      (fun inst : Σ n : ℕ, ℕ × InducedSubgraphGame (Fin n) × SplitOracle (Fin n) =>
        (inst.1, inst.2.1))
      (fun inst => quacsTotalGates (quacsTree inst.2.2.1 inst.2.2.2 Finset.univ) inst.2.1) := by
  let F : ℕ × ℕ → ℕ := fun np =>
    (np.1 * (np.1 + 1) / 2 - 1) +
      np.2 * (3 * (np.1 + 1).choose 3 + 2 * (np.1 * (np.1 + 1) / 2 - 1))
  refine CostIsBigO.of_le_nat (F := F) (fun a b hab => ?_) ?_
    (fun ⟨n, p, G, oracle⟩ => by simpa [F] using quacsTotalGates_le G oracle p)
  · dsimp only [F]
    have htri : a.1 * (a.1 + 1) / 2 ≤ b.1 * (b.1 + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hab.1 (Nat.add_le_add_right hab.1 1))
    have hch : (a.1 + 1).choose 3 ≤ (b.1 + 1).choose 3 :=
      Nat.choose_le_choose 3 (Nat.add_le_add_right hab.1 1)
    have hsub : a.1 * (a.1 + 1) / 2 - 1 ≤ b.1 * (b.1 + 1) / 2 - 1 := Nat.sub_le_sub_right htri 1
    have h2 : a.2 ≤ b.2 := hab.2
    gcongr
  · refine IsBigO.of_bound 6 ?_
    filter_upwards [Filter.eventually_ge_atTop ((1, 1) : ℕ × ℕ)] with np hnp
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hn1 : 1 ≤ np.1 := hnp.1
    have htri : np.1 * (np.1 + 1) / 2 - 1 ≤ np.1 ^ 3 := by
      have hev : 2 ∣ np.1 * (np.1 + 1) := Nat.even_mul_succ_self np.1 |>.two_dvd
      have h2 : 2 * (np.1 * (np.1 + 1) / 2) = np.1 * (np.1 + 1) := Nat.mul_div_cancel' hev
      have hsq : np.1 ^ 2 ≤ np.1 ^ 3 := by
        have : np.1 ^ 3 = np.1 * np.1 ^ 2 := by ring
        nlinarith [Nat.zero_le (np.1 ^ 2)]
      have hle : np.1 * (np.1 + 1) / 2 ≤ np.1 ^ 3 := by nlinarith
      exact (Nat.sub_le _ 1).trans hle
    have hch : 3 * (np.1 + 1).choose 3 ≤ np.1 ^ 3 := by
      have h6 : (np.1 + 1).choose 3 * 6 = (np.1 + 1) * np.1 * (np.1 - 1) := by
        have h := Nat.descFactorial_eq_factorial_mul_choose (np.1 + 1) 3
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
          Nat.factorial_zero, mul_one, Nat.add_sub_cancel, Nat.sub_zero] at h
        have hsub2 : np.1 + 1 - 2 = np.1 - 1 := by omega
        rw [hsub2] at h
        have hmul6 : (2 + 1) * ((1 + 1) * (0 + 1)) = 6 := by norm_num
        rw [hmul6] at h
        linarith
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn1
      have hmul : (np.1 + 1) * np.1 * (np.1 - 1) ≤ 2 * np.1 ^ 3 := by
        rw [hm, show 1 + m - 1 = m by omega]
        have hdiff :
            (1 + m + 1) * (1 + m) * m + (m ^ 3 + 3 * m ^ 2 + 4 * m + 2) = 2 * (1 + m) ^ 3 := by
          ring
        omega
      omega
    have hF : F np ≤ 6 * np.1 ^ 3 * np.2 := by
      dsimp only [F]
      have hp1 : 1 ≤ np.2 := hnp.2
      have htri_p : np.1 * (np.1 + 1) / 2 - 1 ≤ np.1 ^ 3 * np.2 :=
        htri.trans (Nat.le_mul_of_pos_right _ hp1)
      nlinarith
    have hcast : (F np : ℝ) ≤ (6 * np.1 ^ 3 * np.2 : ℕ) := Nat.cast_le.2 hF
    push_cast at hcast
    linarith

/-! ### Explicit Worst-Case Factorial-Weight ISG Family (`factorialISG`) -/

/-- Telescoping factorial identity `∑_{j = 0}^{m - 1} j * j! = m! - 1` (valid for all `m ≥ 1`). -/
private theorem sum_range_mul_factorial (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range m, j * Nat.factorial j = Nat.factorial m - 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    have hpos : 1 ≤ Nat.factorial k := Nat.factorial_pos k
    have hmul : (k + 1) * Nat.factorial k = Nat.factorial k + k * Nat.factorial k := by ring
    omega

/-- Explicit `n`-agent complete ISG with strictly negative edge weights `w_{ij} = -(max i j)!`
(`i ≠ j`) and zero self-loops. At every step `k = n, n - 1, …, 2`, the unique minimum cut of the
prefix `{0, …, k - 1}` peels off the highest-indexed agent `{k - 1}`, forcing QuACS to explore
the exact worst-case chain of sizes `n, n - 1, …, 2`. -/
def factorialISG (n : ℕ) : InducedSubgraphGame (Fin n) where
  weight i j := if i = j then 0 else -((Nat.factorial (max i.1 j.1) : ℕ) : ℝ)
  weight_symm i j := by
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, max_comm]

theorem factorialISG_noSelfLoops (n : ℕ) : (factorialISG n).NoSelfLoops := by
  rw [InducedSubgraphGame.noSelfLoops_iff]
  intro i
  simp [factorialISG]

theorem factorialISG_weight_neg (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (factorialISG n).weight i j < 0 := by
  simp only [factorialISG, hij, ↓reduceIte, neg_lt_zero]
  exact Nat.cast_pos.2 (Nat.factorial_pos _)

/-- Prefix coalition `{i : Fin n | i.1 < k}` of size `k` inside `Fin n`. -/
def prefixCoalition (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.1 < k

theorem prefixCoalition_card {n k : ℕ} (hk : k ≤ n) :
    (prefixCoalition n k).card = k := by
  have hbij : (prefixCoalition n k).card = (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun (i : Fin n) hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _
      exact ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

theorem prefixCoalition_self (n : ℕ) : prefixCoalition n n = Finset.univ := by
  ext i
  simp [prefixCoalition]

private theorem prefixCoalition_sdiff_last {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    prefixCoalition n k \ ({⟨k - 1, by omega⟩} : Finset (Fin n)) = prefixCoalition n (k - 1) := by
  ext i
  simp only [prefixCoalition, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, Fin.ext_iff]
  omega

/-- Exact cut weight of peeling off the last agent `{k - 1}` from `prefixCoalition n k`. -/
theorem factorialISG_cut_last {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (factorialISG n).splitCutWeight (prefixCoalition n k) {⟨k - 1, by omega⟩} =
      -(((k - 1) * Nat.factorial (k - 1) : ℕ) : ℝ) := by
  rw [InducedSubgraphGame.splitCutWeight_eq, prefixCoalition_sdiff_last (by omega) hkn,
    Finset.sum_singleton]
  have hterm :
      ∀ j ∈ prefixCoalition n (k - 1),
        (factorialISG n).weight ⟨k - 1, by omega⟩ j = -((Nat.factorial (k - 1) : ℕ) : ℝ) := by
    intro j hj
    have hjlt : j.1 < k - 1 := (Finset.mem_filter.1 hj).2
    have hne : (⟨k - 1, by omega⟩ : Fin n) ≠ j := fun h => by
      have : k - 1 = j.1 := congrArg Fin.val h
      omega
    have hmax : max (k - 1) j.1 = k - 1 := max_eq_left (Nat.le_of_lt hjlt)
    simp [factorialISG, hne, hmax]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, prefixCoalition_card (by omega), nsmul_eq_mul]
  push_cast
  ring

/-- **Unique minimum cut theorem for `factorialISG`**: on every prefix `prefixCoalition n k`
(`2 ≤ k ≤ n`), every proper bipartition `C` other than `{k - 1}` and its complement has cut weight
at least `1` strictly larger than `-((k - 1) * (k - 1)!)`. -/
theorem factorialISG_cut_gt_last {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {C : Finset (Fin n)} (hC : InducedSubgraphGame.IsProperSplit (prefixCoalition n k) C)
    (hne₁ : C ≠ {⟨k - 1, by omega⟩})
    (hne₂ : C ≠ prefixCoalition n (k - 1)) :
    (factorialISG n).splitCutWeight (prefixCoalition n k) {⟨k - 1, by omega⟩} + 1 ≤
      (factorialISG n).splitCutWeight (prefixCoalition n k) C := by
  let top : Fin n := ⟨k - 1, by omega⟩
  have htop_mem : top ∈ prefixCoalition n k := by
    simp only [prefixCoalition, Finset.mem_filter, Finset.mem_univ, true_and, top]
    omega
  -- By cut symmetry, WLOG `top ∈ C`.
  suffices hmain :
      ∀ B : Finset (Fin n),
        InducedSubgraphGame.IsProperSplit (prefixCoalition n k) B →
        top ∈ B → B ≠ {top} →
        (factorialISG n).splitCutWeight (prefixCoalition n k) {top} + 1 ≤
          (factorialISG n).splitCutWeight (prefixCoalition n k) B by
    by_cases htop : top ∈ C
    · exact hmain C hC htop hne₁
    · rw [← (factorialISG n).splitCutWeight_symm hC.subset]
      refine hmain (prefixCoalition n k \ C) (InducedSubgraphGame.isProperSplit_sdiff hC)
        (Finset.mem_sdiff.2 ⟨htop_mem, htop⟩) ?_
      intro heq
      apply hne₂
      have := congrArg (fun X => prefixCoalition n k \ X) heq
      rw [Finset.sdiff_sdiff_eq_self hC.subset, prefixCoalition_sdiff_last (by omega) hkn] at this
      exact this
  intro B hB htopB hBne
  set D := prefixCoalition n k \ B
  have hB_sub : B ⊆ prefixCoalition n k := hB.subset
  have hD_sub : D ⊆ prefixCoalition n (k - 1) := by
    intro j hj
    rw [Finset.mem_sdiff] at hj
    have hjlt : j.1 < k := (Finset.mem_filter.1 hj.1).2
    have hjne : j ≠ top := fun h => hj.2 (h ▸ htopB)
    have hvalne : j.1 ≠ k - 1 := fun h => hjne (Fin.ext h)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
  have hB_card_ge2 : 2 ≤ B.card := by
    by_contra hlt
    have hBpos : 1 ≤ B.card := Finset.card_pos.2 hB.nonempty
    have hcard1 : B.card = 1 := by omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hcard1
    have ha : top = a := Finset.mem_singleton.1 htopB
    exact hBne (by rw [ha])
  have hD_card_le : D.card ≤ k - 2 := by
    have hsum : B.card + D.card = k := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset hB_sub, prefixCoalition_card hkn]
    omega
  conv_rhs => rw [InducedSubgraphGame.splitCutWeight_eq, ← Finset.add_sum_erase B _ htopB]
  -- Contribution of `top` to the cut: `-(D.card * (k - 1)!) ≥ -((k - 2) * (k - 1)!)`.
  have htop_sum :
      ∑ j ∈ D, (factorialISG n).weight top j =
        -((D.card : ℝ) * ((Nat.factorial (k - 1) : ℕ) : ℝ)) := by
    have hterm : ∀ j ∈ D, (factorialISG n).weight top j = -((Nat.factorial (k - 1) : ℕ) : ℝ) := by
      intro j hj
      have hjlt : j.1 < k - 1 := (Finset.mem_filter.1 (hD_sub hj)).2
      have hne : top ≠ j := fun h => by
        have : k - 1 = j.1 := congrArg Fin.val h
        omega
      simp [factorialISG, hne, top, max_eq_left (Nat.le_of_lt hjlt)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  have htop_ge :
      -(((k - 2) * Nat.factorial (k - 1) : ℕ) : ℝ) ≤ ∑ j ∈ D, (factorialISG n).weight top j := by
    rw [htop_sum]
    have hle : (D.card : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := Nat.cast_le.2 hD_card_le
    have hfac : (0 : ℝ) ≤ ((Nat.factorial (k - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast
    nlinarith
  -- Contribution of remaining edges `(B \ {top}) × D` is bounded below by `-∑_{j < k - 1} j * j!`.
  have hrest_ge :
      -(((Nat.factorial (k - 1) - 1 : ℕ) : ℝ)) ≤
        ∑ i ∈ B.erase top, ∑ j ∈ D, (factorialISG n).weight i j := by
    have hB'_sub : B.erase top ⊆ prefixCoalition n (k - 1) := by
      intro i hi
      rw [Finset.mem_erase] at hi
      have hilt : i.1 < k := (Finset.mem_filter.1 (hB_sub hi.2)).2
      have hvalne : i.1 ≠ k - 1 := fun h => hi.1 (Fin.ext h)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    have hdisj_BD : Disjoint (B.erase top) D :=
      disjoint_sdiff_self_right.mono_left (Finset.erase_subset top B)
    have hbound_pairs :
        -(∑ i ∈ B.erase top, ∑ j ∈ D, (factorialISG n).weight i j) ≤
          ∑ j ∈ Finset.range (k - 1), ((j * Nat.factorial j : ℕ) : ℝ) := by
      have hneg_sum :
          -(∑ i ∈ B.erase top, ∑ j ∈ D, (factorialISG n).weight i j) =
            ∑ p ∈ (B.erase top) ×ˢ D, ((Nat.factorial (max p.1.1 p.2.1) : ℕ) : ℝ) := by
        rw [← Finset.sum_product', ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_product] at hp
        have hne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.1 hdisj_BD hp.1 (h ▸ hp.2)
        simp [factorialISG, hne]
      rw [hneg_sum]
      -- Every `(i, j) ∈ (B \ {top}) × D` maps injectively to an ordered pair in `k - 1`.
      let orderedPairs : Finset (Fin n × Fin n) :=
        ((prefixCoalition n (k - 1)) ×ˢ (prefixCoalition n (k - 1))).filter fun p => p.1.1 < p.2.1
      have himg :
          ∑ p ∈ (B.erase top) ×ˢ D, ((Nat.factorial (max p.1.1 p.2.1) : ℕ) : ℝ) ≤
            ∑ p ∈ orderedPairs, ((Nat.factorial p.2.1 : ℕ) : ℝ) := by
        let orient : Fin n × Fin n → Fin n × Fin n :=
          fun p => if p.1.1 < p.2.1 then p else (p.2, p.1)
        have hinj :
            Set.InjOn orient
              (((B.erase top) ×ˢ D : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
          dsimp only [orient] at heq
          split_ifs at heq with h1 h2 h2
          · exact heq
          · exfalso
            have hp1_eq : p₁.1 = p₂.2 := congrArg Prod.fst heq
            exact Finset.disjoint_left.1 hdisj_BD hp₁.1 (hp1_eq ▸ hp₂.2)
          · exfalso
            have hp1_eq : p₁.2 = p₂.1 := congrArg Prod.fst heq
            exact Finset.disjoint_left.1 hdisj_BD hp₂.1 (hp1_eq ▸ hp₁.2)
          · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
        have hsub : ((B.erase top) ×ˢ D).image orient ⊆ orderedPairs := by
          intro q hq
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
          rw [Finset.mem_product] at hp
          have hne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.1 hdisj_BD hp.1 (h ▸ hp.2)
          have hne_val : p.1.1 ≠ p.2.1 := fun h => hne (Fin.ext h)
          dsimp only [orient]
          split_ifs with hlt
          · exact Finset.mem_filter.2
              ⟨Finset.mem_product.2 ⟨hB'_sub hp.1, hD_sub hp.2⟩, hlt⟩
          · exact Finset.mem_filter.2
              ⟨Finset.mem_product.2 ⟨hD_sub hp.2, hB'_sub hp.1⟩,
                by dsimp only; omega⟩
        calc
          ∑ p ∈ (B.erase top) ×ˢ D, ((Nat.factorial (max p.1.1 p.2.1) : ℕ) : ℝ)
              = ∑ p ∈ (B.erase top) ×ˢ D, ((Nat.factorial (orient p).2.1 : ℕ) : ℝ) := by
                refine Finset.sum_congr rfl fun p hp => ?_
                rw [Finset.mem_product] at hp
                have hne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.1 hdisj_BD hp.1 (h ▸ hp.2)
                dsimp only [orient]
                split_ifs with hlt
                · rw [max_eq_right (Nat.le_of_lt hlt)]
                · rw [max_eq_left (by omega)]
          _ = ∑ q ∈ ((B.erase top) ×ˢ D).image orient, ((Nat.factorial q.2.1 : ℕ) : ℝ) :=
                (Finset.sum_image (f := fun q : Fin n × Fin n => ((Nat.factorial q.2.1 : ℕ) : ℝ))
                  (g := orient) fun a ha b hb => hinj ha hb).symm
          _ ≤ ∑ q ∈ orderedPairs, ((Nat.factorial q.2.1 : ℕ) : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      have hord_eval :
          ∑ q ∈ orderedPairs, ((Nat.factorial q.2.1 : ℕ) : ℝ) =
            ∑ j ∈ Finset.range (k - 1), ((j * Nat.factorial j : ℕ) : ℝ) := by
        have hgroup :
            ∑ q ∈ orderedPairs, ((Nat.factorial q.2.1 : ℕ) : ℝ) =
              ∑ b ∈ prefixCoalition n (k - 1),
                ∑ a ∈ prefixCoalition n b.1, ((Nat.factorial b.1 : ℕ) : ℝ) := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun q _ => ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_
          · intro q hq
            simp only [orderedPairs, Finset.mem_filter, Finset.mem_product] at hq
            exact Finset.mem_sigma.2
              ⟨hq.1.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq.2⟩⟩
          · intro q₁ _ q₂ _ h
            have h2 : q₁.2 = q₂.2 := congrArg Sigma.fst h
            have h1 : q₁.1 = q₂.1 := by simpa [h2] using congrArg Sigma.snd h
            exact Prod.ext h1 h2
          · intro s hs
            rw [Finset.mem_sigma] at hs
            have h1 : s.2.1 < s.1.1 := (Finset.mem_filter.1 hs.2).2
            have h2 : s.1.1 < k - 1 := (Finset.mem_filter.1 hs.1).2
            refine ⟨(s.2, s.1), ?_, rfl⟩
            exact Finset.mem_filter.2 ⟨Finset.mem_product.2
              ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_trans h1 h2⟩, hs.1⟩, h1⟩
          · intro _ _; rfl
        rw [hgroup]
        refine Finset.sum_bij (fun (b : Fin n) _ => b.1) ?_ ?_ ?_ ?_
        · intro b hb
          exact Finset.mem_range.2 (Finset.mem_filter.1 hb).2
        · intro b₁ _ b₂ _ h
          exact Fin.ext h
        · intro j hj
          have hjlt : j < k - 1 := Finset.mem_range.1 hj
          exact ⟨⟨j, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjlt⟩, rfl⟩
        · intro b hb
          have hblt : b.1 ≤ n := Nat.le_of_lt b.2
          rw [Finset.sum_const, prefixCoalition_card hblt, nsmul_eq_mul]
          push_cast
          rfl
      exact himg.trans_eq hord_eval
    have htel :
        ∑ j ∈ Finset.range (k - 1), ((j * Nat.factorial j : ℕ) : ℝ) =
          ((Nat.factorial (k - 1) - 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, sum_range_mul_factorial (k - 1) (by omega)]
    linarith
  rw [factorialISG_cut_last hk hkn]
  have hfac_pos : 1 ≤ Nat.factorial (k - 1) := Nat.factorial_pos (k - 1)
  have hnat_eq :
      (k - 1) * Nat.factorial (k - 1) =
        (k - 2) * Nat.factorial (k - 1) + (Nat.factorial (k - 1) - 1) + 1 := by
    have hmul : (k - 1) * Nat.factorial (k - 1) =
        (k - 2) * Nat.factorial (k - 1) + Nat.factorial (k - 1) := by
      have hk2 : k - 1 = (k - 2) + 1 := by omega
      calc (k - 1) * Nat.factorial (k - 1) = ((k - 2) + 1) * Nat.factorial (k - 1) := by
            rw [← hk2]
        _ = (k - 2) * Nat.factorial (k - 1) + Nat.factorial (k - 1) := by ring
    omega
  have hreal_eq :
      (((k - 1) * Nat.factorial (k - 1) : ℕ) : ℝ) =
        (((k - 2) * Nat.factorial (k - 1) : ℕ) : ℝ) +
          ((Nat.factorial (k - 1) - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast hnat_eq
  linarith

/-- On `factorialISG n`, ANY exact min-cut oracle forces QuACS to explore the exact descending
prefix sequence of sizes `n, n - 1, …, 2`. -/
theorem factorialISG_queried_cards {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {oracle : SplitOracle (Fin n)} (horacle : IsExactMinCutOracle (factorialISG n) oracle) :
    ((quacsTree (factorialISG n) oracle (prefixCoalition n k)).queriedCoalitions.map Finset.card) =
      (List.range (k - 1)).reverse.map (· + 2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hcard : (prefixCoalition n 1).card = 1 := prefixCoalition_card hkn
    rw [quacsTree_of_card_lt_two (factorialISG n) oracle (by omega)]
    simp [hcard]
  | succ m hm ih =>
    have hcard : (prefixCoalition n (m + 1)).card = m + 1 := prefixCoalition_card hkn
    have hcard2 : 2 ≤ (prefixCoalition n (m + 1)).card := by omega
    have hmin : (factorialISG n).IsMinCut (prefixCoalition n (m + 1))
        (oracle (prefixCoalition n (m + 1))) := horacle.isMinCut hcard2
    let top : Fin n := ⟨m, by omega⟩
    have htop_eq : ({⟨m + 1 - 1, by omega⟩} : Finset (Fin n)) = {top} := by
      congr 1
    have htop_prop : InducedSubgraphGame.IsProperSplit (prefixCoalition n (m + 1)) {top} := by
      rw [InducedSubgraphGame.isProperSplit_iff]
      refine ⟨Finset.singleton_nonempty top, Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩⟩
      · refine Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        dsimp only [top]
        omega
      · intro heq
        have h1 : ({top} : Finset (Fin n)).card = m + 1 := by rw [heq, hcard]
        simp at h1
        omega
    have hcut_le : (factorialISG n).splitCutWeight (prefixCoalition n (m + 1))
        (oracle (prefixCoalition n (m + 1))) ≤
        (factorialISG n).splitCutWeight (prefixCoalition n (m + 1)) {top} :=
      hmin.le htop_prop
    have horacle_eq :
        oracle (prefixCoalition n (m + 1)) = {top} ∨
          oracle (prefixCoalition n (m + 1)) = prefixCoalition n m := by
      by_contra hneither
      push Not at hneither
      have hgt := factorialISG_cut_gt_last (n := n) (k := m + 1) (by omega) hkn
        hmin.isProperSplit (htop_eq.symm ▸ hneither.1) (by simpa using hneither.2)
      rw [htop_eq] at hgt
      linarith
    have hval :
        (factorialISG n).coalitionValue (prefixCoalition n (m + 1)) ≤
          (factorialISG n).coalitionValue (oracle (prefixCoalition n (m + 1))) +
            (factorialISG n).coalitionValue
              (prefixCoalition n (m + 1) \ oracle (prefixCoalition n (m + 1))) := by
      rw [(factorialISG n).val_le_val_split_iff_splitCutWeight_nonpos hmin.isProperSplit.subset]
      have hneg := factorialISG_cut_last (n := n) (k := m + 1) (by omega) hkn
      rw [htop_eq] at hneg
      have hnonpos : (factorialISG n).splitCutWeight (prefixCoalition n (m + 1)) {top} ≤ 0 := by
        rw [hneg]
        linarith [Nat.cast_nonneg (α := ℝ) ((m + 1 - 1) * Nat.factorial (m + 1 - 1))]
      linarith
    rw [quacsTree_split_eq (factorialISG n) oracle hmin.isProperSplit hval,
      SplitTree.queriedCoalitions_split, List.map_cons, List.map_append, hcard]
    have hsub : prefixCoalition n (m + 1) \ {top} = prefixCoalition n m := by
      have h := prefixCoalition_sdiff_last (n := n) (k := m + 1) (by omega) hkn
      simpa [htop_eq] using h
    have hsub_rev : prefixCoalition n (m + 1) \ prefixCoalition n m = {top} := by
      rw [← hsub, Finset.sdiff_sdiff_eq_self htop_prop.subset]
    have hleaf_top : quacsTree (factorialISG n) oracle {top} = .leaf {top} :=
      quacsTree_of_card_lt_two (factorialISG n) oracle (by simp)
    have hq_top : (quacsTree (factorialISG n) oracle {top}).queriedCoalitions = [] := by
      simp [hleaf_top]
    have hrec := ih (Nat.le_of_succ_le hkn)
    have hrhs :
        (List.range (m + 1 - 1)).reverse.map (· + 2) =
          (m + 1) :: (List.range (m - 1)).reverse.map (· + 2) := by
      have hm1 : m = (m - 1) + 1 := by omega
      rw [Nat.add_sub_cancel]
      conv_lhs => rw [hm1]
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons]
      congr 1
      omega
    rw [hrhs]
    rcases horacle_eq with h1 | h2
    · rw [h1, hsub, hq_top, List.map_nil, List.nil_append, hrec]
    · rw [h2, hsub_rev, hq_top, List.map_nil, List.append_nil, hrec]

/-- Exact cumulative gate count lower bound on `factorialISG n`:
`quacsTotalGates ≥ 3 * C(n + 1, 3) * p` for every exact min-cut oracle. -/
theorem factorialISG_totalGates_ge {n p : ℕ} (hn : 1 ≤ n)
    {oracle : SplitOracle (Fin n)} (horacle : IsExactMinCutOracle (factorialISG n) oracle) :
    3 * (n + 1).choose 3 * p ≤
      quacsTotalGates (quacsTree (factorialISG n) oracle Finset.univ) p := by
  rw [quacsTotalGates_decomp]
  have hcards := factorialISG_queried_cards (n := n) (k := n) hn (le_refl n) horacle
  rw [prefixCoalition_self] at hcards
  have hchoose_sum :
      ((quacsTree (factorialISG n) oracle Finset.univ).queriedCoalitions.map
          fun S => S.card.choose 2).sum = (n + 1).choose 3 := by
    have hmap :
        ((quacsTree (factorialISG n) oracle Finset.univ).queriedCoalitions.map
            fun S => S.card.choose 2) =
          ((quacsTree (factorialISG n) oracle Finset.univ).queriedCoalitions.map
              Finset.card).map (fun k => k.choose 2) := by
      rw [List.map_map]; rfl
    rw [hmap, hcards, List.map_map, List.map_reverse, List.sum_reverse]
    clear hmap hcards horacle oracle
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm1 : m = (m - 1) + 1 := by omega
      rw [Nat.add_sub_cancel]
      conv_lhs => rw [hm1]
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      simp only [Function.comp_apply]
      rw [ih, show m - 1 + 2 = m + 1 by omega, Nat.choose_succ_succ (m + 1) 2, add_comm]
  rw [hchoose_sum]
  have hmul : 3 * (n + 1).choose 3 * p = p * (3 * (n + 1).choose 3) := by ring
  rw [hmul, Nat.mul_add]
  omega

/-- **Formalization note on cumulative vs. per-circuit gate complexity (`main.tex:292`)**:
for any fixed `p ≥ 1`, the cumulative gate count summed over *all* sequential QAOA calls in QuACS
is **not** `O(n^2 p)` — even when QuACS uses an exact min-cut oracle, `factorialISG n` forces
`Ω(n^3 p)` total gates. Thus Lemma 2 (`O(n^2 p)`) holds specifically as a **per-circuit (peak)**
gate complexity bound (`lemma_gate_complexity`), matching the single-circuit proof on
`main.tex:296–302`. -/
theorem not_isBigO_quacsTotalGates_sq {p : ℕ} (hp : 1 ≤ p) :
    ¬ CostIsBigO Filter.atTop (fun n : ℕ => (n : ℝ) ^ 2 * (p : ℝ))
        (fun inst : Σ n : ℕ, InducedSubgraphGame (Fin n) × SplitOracle (Fin n) => inst.1)
        (fun inst => quacsTotalGates (quacsTree inst.2.1 inst.2.2 Finset.univ) p) := by
  rintro ⟨f, _, hf0, hO, hbound⟩
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  let n : ℕ := max (max N₀ 4) (Nat.ceil (2 * max C 0) + 2)
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnC : 2 * max C 0 + 1 < (n : ℝ) := by
    have hceil : Nat.ceil (2 * max C 0) + 2 ≤ n := le_max_right _ _
    have h1 : 2 * max C 0 ≤ (Nat.ceil (2 * max C 0) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (2 * max C 0) + 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hceil
    push_cast at h2
    linarith
  obtain ⟨oracle, horacle⟩ := exists_isExactMinCutOracle (factorialISG n)
  have hge := factorialISG_totalGates_ge (n := n) (p := p) (by omega) horacle
  have hle := hbound ⟨n, factorialISG n, oracle⟩
  dsimp only at hle
  have hCbound := hN₀ n hnN₀
  rw [Real.norm_of_nonneg (hf0 n), Real.norm_of_nonneg (by positivity)] at hCbound
  have hf_le : f n ≤ max C 0 * ((n : ℝ) ^ 2 * (p : ℝ)) := by
    have h2 : C * ((n : ℝ) ^ 2 * (p : ℝ)) ≤ max C 0 * ((n : ℝ) ^ 2 * (p : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    linarith
  have hch_lower : (n - 1) * n ^ 2 ≤ 6 * (n + 1).choose 3 := by
    have h6 : (n + 1).choose 3 * 6 = (n + 1) * n * (n - 1) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose (n + 1) 3
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
        Nat.factorial_zero, mul_one, Nat.add_sub_cancel, Nat.sub_zero] at h
      have hsub2 : n + 1 - 2 = n - 1 := by omega
      rw [hsub2] at h
      have hmul6 : (2 + 1) * ((1 + 1) * (0 + 1)) = 6 := by norm_num
      rw [hmul6] at h
      linarith
    have : n ≤ n + 1 := Nat.le_succ n
    nlinarith
  have htot_lower :
      ((n - 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * (p : ℝ) ≤
        2 * (quacsTotalGates (quacsTree (factorialISG n) oracle Finset.univ) p : ℝ) := by
    have hnat : (n - 1) * n ^ 2 * p ≤
        2 * quacsTotalGates (quacsTree (factorialISG n) oracle Finset.univ) p := by
      calc (n - 1) * n ^ 2 * p ≤ 6 * (n + 1).choose 3 * p := Nat.mul_le_mul_right p hch_lower
        _ = 2 * (3 * (n + 1).choose 3 * p) := by ring
        _ ≤ 2 * quacsTotalGates (quacsTree (factorialISG n) oracle Finset.univ) p :=
            Nat.mul_le_mul_left 2 hge
    have hcast : (((n - 1) * n ^ 2 * p : ℕ) : ℝ) ≤
        (2 * quacsTotalGates (quacsTree (factorialISG n) oracle Finset.univ) p : ℕ) :=
      Nat.cast_le.2 hnat
    push_cast at hcast
    exact hcast
  have hnp_pos : (0 : ℝ) < (n : ℝ) ^ 2 * (p : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (by omega)
    positivity
  have hsub_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
  rw [hsub_cast] at htot_lower
  have hcomb : ((n : ℝ) - 1) * ((n : ℝ) ^ 2 * (p : ℝ)) ≤
      (2 * max C 0) * ((n : ℝ) ^ 2 * (p : ℝ)) := by
    linarith
  have hcontra : (n : ℝ) - 1 ≤ 2 * max C 0 := le_of_mul_le_mul_right hcomb hnp_pos
  linarith

end Papers.arxiv_2304_07218

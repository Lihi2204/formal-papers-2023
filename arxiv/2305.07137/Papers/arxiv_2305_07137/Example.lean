module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
   "Linear Eulerian Extensions of Inhomogenous Random Graphs", arXiv:2305.07137,
   https://arxiv.org/abs/2305.07137 (2023-05-11). Original paper copyright (c) 2023
   Ghurumuruhan Ganesan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EulerianExtension
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.InhomogeneousConcentration
public import Papers.arxiv_2305_07137.Defs

/-!
# Explicit Inhomogeneous Random Graph Example (`arxiv-2305.07137`)

Formalization of the explicit inhomogeneous random graph family from Section 2 of Ghurumuruhan
Ganesan, *Linear Eulerian Extensions of Inhomogenous Random Graphs* (`arXiv:2305.07137v1`,
`main.tex`, lines 342–357), illustrating Condition `(2.2)` and the
disconnection event `E_{disc}`, formalized in Lean with standard axioms.

1. **Block size and edge-probability matrix**:
   `Papers.arxiv_2305_07137.exampleBlockSize` (`⌊n / log n⌋₊`) and
   `Papers.arxiv_2305_07137.exampleEdgeProb`, assigning edge probability `1` to the leading
   `⌊n / log n⌋₊`-clique and the spanning path `0 - 1 - ... - (n - 2)`, probability `0` to the
   second block of size `⌊n / log n⌋₊`, probability `a` to all edges incident to the last vertex
   `n - 1`, and probability `b` to all remaining off-diagonal pairs.
2. **Last-vertex average probability and disconnection probability**:
   exact Equation `(2.4)` (`Papers.arxiv_2305_07137.sum_exampleEdgeProb_last` and
   `Papers.arxiv_2305_07137.inhomogeneousAvgProb_exampleEdgeProb_last`), the deterministic
   spanning path on `{0, ..., n - 2}`
   (`Papers.arxiv_2305_07137.connected_of_inhomogeneousWeight_exampleEdgeProb_pos`), the
   exact disconnection probability `(1 - a) ^ (n - 1) ≤ exp(-a * (n - 1))`
   (`Papers.arxiv_2305_07137.inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_eq`,
   `Papers.arxiv_2305_07137.inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_le`,
   and
  `Papers.arxiv_2305_07137.inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_le_exp`),
   and the clause-inconsistency witness
   `Papers.arxiv_2305_07137.not_exists_edgeProb_cycle_and_last`.
3. **Asymptotic limits of `alphaUp`, `alphaLow`, and `alphaEdge`**:
   Equation `(2.5)` (`Papers.arxiv_2305_07137.exampleEdgeProb_lower_sum_bound`) and convergence
   `alphaUp → a`, `alphaLow → b`, `alphaEdge → b` as `n → ∞` when `0 < b < a < 1`
   (`Papers.arxiv_2305_07137.exampleEdgeProb_eventually_alphaUp_eq`,
   `Papers.arxiv_2305_07137.tendsto_alphaLow_exampleEdgeProb`,
   `Papers.arxiv_2305_07137.tendsto_alphaEdge_exampleEdgeProb`).
4. **Verification of Condition `(2.2)` and Eulerian extension corollary**:
   `Papers.arxiv_2305_07137.exampleEdgeProb_eventually_satisfies_alpha_cond` with exponents
   `β = 1 / 4` and `γ = 1 / 8` whenever `0 < b < 1 / 2` and `b < a < 1 - √(b / 2)`, concrete
   finite-order witnesses `Papers.arxiv_2305_07137.exists_exampleEdgeProb_satisfies_alpha_cond`
   and `Papers.arxiv_2305_07137.exists_exampleEdgeProb_satisfies_case_high_alphaUp`, and
   Eulerian extendability bound
   `Papers.arxiv_2305_07137.eulerianExtension_of_exampleEdgeProb_pos`.

## Main declarations

- `Papers.arxiv_2305_07137.exampleBlockSize`,
  `Papers.arxiv_2305_07137.exampleBlockSize_def`,
  `Papers.arxiv_2305_07137.exampleEdgeProb`,
  `Papers.arxiv_2305_07137.exampleEdgeProb_def`,
  `Papers.arxiv_2305_07137.exampleEdgeProb_mk`,
  `Papers.arxiv_2305_07137.exampleEdgeProb_diag`,
  `Papers.arxiv_2305_07137.exampleEdgeProb_last_left`,
  `Papers.arxiv_2305_07137.exampleEdgeProb_last_right`.
- `Papers.arxiv_2305_07137.sum_exampleEdgeProb_last`,
  `Papers.arxiv_2305_07137.inhomogeneousAvgProb_exampleEdgeProb_last`,
  `Papers.arxiv_2305_07137.connected_of_inhomogeneousWeight_exampleEdgeProb_pos`,
  `Papers.arxiv_2305_07137.inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_eq`,
  `Papers.arxiv_2305_07137.inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_le`,
  `Papers.arxiv_2305_07137.inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_le_exp`,
  `Papers.arxiv_2305_07137.inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_pos`,
  `Papers.arxiv_2305_07137.not_exists_edgeProb_cycle_and_last`.
- `Papers.arxiv_2305_07137.exampleEdgeProb_lower_sum_bound`,
  `Papers.arxiv_2305_07137.inhomogeneousAvgProb_exampleEdgeProb_le`,
  `Papers.arxiv_2305_07137.alphaEdge_exampleEdgeProb_le`,
  `Papers.arxiv_2305_07137.exampleEdgeProb_eventually_alphaUp_eq`,
  `Papers.arxiv_2305_07137.tendsto_alphaLow_exampleEdgeProb`,
  `Papers.arxiv_2305_07137.tendsto_alphaEdge_exampleEdgeProb`.
- `Papers.arxiv_2305_07137.exampleEdgeProb_eventually_satisfies_alpha_cond`,
  `Papers.arxiv_2305_07137.exists_exampleEdgeProb_satisfies_alpha_cond`,
  `Papers.arxiv_2305_07137.exists_exampleEdgeProb_satisfies_case_high_alphaUp`,
  `Papers.arxiv_2305_07137.eulerianExtension_of_exampleEdgeProb_pos`.

## Source correspondence

`main.tex`, `\label{sec_lin_eul}` (lines 342–357):
- Edge-probability definition (line 342): `Papers.arxiv_2305_07137.exampleBlockSize`,
  `Papers.arxiv_2305_07137.exampleEdgeProb`,
  `Papers.arxiv_2305_07137.not_exists_edgeProb_cycle_and_last`.
- `\label{max_deg_verf}` (lines 343–346): `Papers.arxiv_2305_07137.sum_exampleEdgeProb_last`,
  `Papers.arxiv_2305_07137.inhomogeneousAvgProb_exampleEdgeProb_last`,
  `Papers.arxiv_2305_07137.exampleEdgeProb_eventually_alphaUp_eq`.
- `\label{max_deg_verf2}` (lines 347–350):
  `Papers.arxiv_2305_07137.exampleEdgeProb_lower_sum_bound`,
  `Papers.arxiv_2305_07137.tendsto_alphaLow_exampleEdgeProb`.
- Edge-density estimates (lines 352–355):
  `Papers.arxiv_2305_07137.alphaEdge_exampleEdgeProb_le`,
  `Papers.arxiv_2305_07137.tendsto_alphaEdge_exampleEdgeProb`.
- Connectivity and `E_{disc}` analysis (line 355):
  `Papers.arxiv_2305_07137.connected_of_inhomogeneousWeight_exampleEdgeProb_pos`,
  `Papers.arxiv_2305_07137.inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_eq`,
  `Papers.arxiv_2305_07137.inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_le`,
  `Papers.arxiv_2305_07137.inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_le_exp`,
  `Papers.arxiv_2305_07137.inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_pos`.
- Parameter regime `0 < b < 1 / 2`, `b < a < 1 - √(b / 2)` (line 357):
  `Papers.arxiv_2305_07137.exampleEdgeProb_eventually_satisfies_alpha_cond`,
  `Papers.arxiv_2305_07137.exists_exampleEdgeProb_satisfies_alpha_cond`,
  `Papers.arxiv_2305_07137.exists_exampleEdgeProb_satisfies_case_high_alphaUp`,
  `Papers.arxiv_2305_07137.eulerianExtension_of_exampleEdgeProb_pos`.

## Formalization Notes

- Connectivity note on line 355: the prose states that the cycle `(1, 2, ..., n, 1)` is a subgraph
  of `G` almost surely and hence `G` is connected with probability `1`. Because edges incident to
  the last vertex `n` are assigned probability `a < 1`, the two cycle edges incident to `n` cannot
  simultaneously have probability `1` and `a < 1`
  (`Papers.arxiv_2305_07137.not_exists_edgeProb_cycle_and_last`); only the spanning path
  `(1, 2, ..., n - 1)` on the first `n - 1` vertices has probability `1`, so `G` is disconnected if
  and only if vertex `n` is isolated, giving `P(E_{disc}) = (1 - a) ^ (n - 1) ≤ exp(-a * (n - 1))`
  (`Papers.arxiv_2305_07137.inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_eq`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_07137

open SimpleGraph MeasureTheory ProbabilityTheory Real Set unitInterval
open scoped Finset ProbabilityTheory

/-! ### 1. Block size and explicit inhomogeneous edge-probability matrix -/

section Definition

/-- The block size `⌊n / log n⌋₊` governing the probability-`1` clique and probability-`0`
block in the explicit inhomogeneous random graph family on `n` vertices. -/
@[expose] noncomputable def exampleBlockSize (n : ℕ) : ℕ :=
  ⌊(n : ℝ) / Real.log n⌋₊

/-- Definitional unfolding of `exampleBlockSize`. -/
theorem exampleBlockSize_def (n : ℕ) :
    exampleBlockSize n = ⌊(n : ℝ) / Real.log n⌋₊ :=
  rfl

/-- Explicit inhomogeneous edge-probability assignment on `Sym2 (Fin n)` parameterized by
`a b : unitInterval`:
- diagonal pairs have probability `0`;
- edges incident to the last vertex `n - 1` have probability `a`;
- edges inside the leading `exampleBlockSize n`-clique or along the spanning path
  `0 - 1 - ... - (n - 2)` have probability `1`;
- edges inside the second block `[exampleBlockSize n, 2 * exampleBlockSize n)` have
  probability `0`;
- all remaining off-diagonal pairs have probability `b`. -/
@[expose] noncomputable def exampleEdgeProb (n : ℕ) (a b : unitInterval) :
    Sym2 (Fin n) → unitInterval :=
  Sym2.lift ⟨fun u v : Fin n ↦
    if u = v then 0
    else if u.1 = n - 1 ∨ v.1 = n - 1 then a
    else if (u.1 < exampleBlockSize n ∧ v.1 < exampleBlockSize n) ∨
        u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 then 1
    else if exampleBlockSize n ≤ u.1 ∧ u.1 < 2 * exampleBlockSize n ∧
        exampleBlockSize n ≤ v.1 ∧ v.1 < 2 * exampleBlockSize n then 0
    else b, by
      intro u v
      simp only [eq_comm, or_comm, and_comm, and_left_comm, and_assoc]⟩

/-- Definitional unfolding of `exampleEdgeProb`. -/
theorem exampleEdgeProb_def (n : ℕ) (a b : unitInterval) :
    exampleEdgeProb n a b =
      Sym2.lift ⟨fun u v : Fin n ↦
        if u = v then 0
        else if u.1 = n - 1 ∨ v.1 = n - 1 then a
        else if (u.1 < exampleBlockSize n ∧ v.1 < exampleBlockSize n) ∨
            u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 then 1
        else if exampleBlockSize n ≤ u.1 ∧ u.1 < 2 * exampleBlockSize n ∧
            exampleBlockSize n ≤ v.1 ∧ v.1 < 2 * exampleBlockSize n then 0
        else b, by
          intro u v
          simp only [eq_comm, or_comm, and_comm, and_left_comm, and_assoc]⟩ :=
  rfl

/-- Evaluation of `exampleEdgeProb n a b` on an ordered pair `s(u, v)`. -/
theorem exampleEdgeProb_mk (n : ℕ) (a b : unitInterval) (u v : Fin n) :
    exampleEdgeProb n a b s(u, v) =
      if u = v then 0
      else if u.1 = n - 1 ∨ v.1 = n - 1 then a
      else if (u.1 < exampleBlockSize n ∧ v.1 < exampleBlockSize n) ∨
          u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 then 1
      else if exampleBlockSize n ≤ u.1 ∧ u.1 < 2 * exampleBlockSize n ∧
          exampleBlockSize n ≤ v.1 ∧ v.1 < 2 * exampleBlockSize n then 0
      else b :=
  rfl

/-- Diagonal pairs have probability `0` under `exampleEdgeProb`. -/
@[simp, grind =]
theorem exampleEdgeProb_diag (n : ℕ) (a b : unitInterval) (u : Fin n) :
    exampleEdgeProb n a b s(u, u) = 0 := by
  simp [exampleEdgeProb_mk]

/-- Every edge from the last vertex `⟨n - 1, _⟩` to a distinct vertex `v` has probability `a`. -/
@[simp]
theorem exampleEdgeProb_last_left (n : ℕ) (a b : unitInterval) {v : Fin n}
    (hv : v.1 ≠ n - 1) :
    exampleEdgeProb n a b s(⟨n - 1, by have := v.2; omega⟩, v) = a := by
  have hne : (⟨n - 1, by have := v.2; omega⟩ : Fin n) ≠ v :=
    fun h ↦ hv (congrArg Fin.val h).symm
  simp [exampleEdgeProb_mk, hne]

/-- Every edge from a vertex `u` with `u.1 ≠ n - 1` to the last vertex `⟨n - 1, _⟩` has
probability `a`. -/
@[simp]
theorem exampleEdgeProb_last_right (n : ℕ) (a b : unitInterval) {u : Fin n}
    (hu : u.1 ≠ n - 1) :
    exampleEdgeProb n a b s(u, ⟨n - 1, by have := u.2; omega⟩) = a := by
  rw [Sym2.eq_swap, exampleEdgeProb_last_left n a b hu]

/-- Distinct vertices strictly before `n - 1` lying in `[0, exampleBlockSize n)` receive edge
probability `1`. -/
theorem exampleEdgeProb_eq_one_of_lt_blockSize {n : ℕ} (a b : unitInterval) {u v : Fin n}
    (huv : u ≠ v) (hu_last : u.1 ≠ n - 1) (hv_last : v.1 ≠ n - 1)
    (hu : u.1 < exampleBlockSize n) (hv : v.1 < exampleBlockSize n) :
    exampleEdgeProb n a b s(u, v) = 1 := by
  simp [exampleEdgeProb_mk, huv, hu_last, hv_last, hu, hv]

/-- Consecutive vertices `i` and `i + 1` with `i + 1 < n - 1` receive edge probability `1`,
forming a deterministic spanning path on `{0, ..., n - 2}`. -/
theorem exampleEdgeProb_eq_one_of_succ {n : ℕ} (a b : unitInterval) {i : ℕ}
    (hi : i + 1 < n - 1) :
    exampleEdgeProb n a b s(⟨i, by omega⟩, ⟨i + 1, by omega⟩) = 1 := by
  have huv : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, by omega⟩ := by
    intro h
    have hval := congrArg Fin.val h
    dsimp only at hval
    omega
  simp [exampleEdgeProb_mk, huv, show i ≠ n - 1 by omega, show i + 1 ≠ n - 1 by omega]

/-- Non-consecutive distinct vertices strictly before `n - 1` lying in
`[exampleBlockSize n, 2 * exampleBlockSize n)` receive edge probability `0`. -/
theorem exampleEdgeProb_eq_zero_of_mem_secondBlock {n : ℕ} (a b : unitInterval) {u v : Fin n}
    (huv : u ≠ v) (hu_last : u.1 ≠ n - 1) (hv_last : v.1 ≠ n - 1)
    (hnext : u.1 + 1 ≠ v.1) (hprev : v.1 + 1 ≠ u.1)
    (hu₁ : exampleBlockSize n ≤ u.1) (hu₂ : u.1 < 2 * exampleBlockSize n)
    (hv₁ : exampleBlockSize n ≤ v.1) (hv₂ : v.1 < 2 * exampleBlockSize n) :
    exampleEdgeProb n a b s(u, v) = 0 := by
  have hnot1 : ¬ ((u.1 < exampleBlockSize n ∧ v.1 < exampleBlockSize n) ∨
      u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) := by
    rintro (⟨hlt, _⟩ | h1 | h2) <;> omega
  simp [exampleEdgeProb_mk, huv, hu_last, hv_last, hnot1, hu₁, hu₂, hv₁, hv₂]

/-- Whenever `(b : ℝ) ≤ (a : ℝ)`, any off-diagonal pair `s(u, v)` outside the second zero-block
has edge probability at least `(b : ℝ)`. -/
theorem exampleEdgeProb_ge_of_not_secondBlock {n : ℕ} {a b : unitInterval}
    (hba : (b : ℝ) ≤ (a : ℝ)) {u v : Fin n} (huv : u ≠ v)
    (hnot0 : ¬ (exampleBlockSize n ≤ u.1 ∧ u.1 < 2 * exampleBlockSize n ∧
      exampleBlockSize n ≤ v.1 ∧ v.1 < 2 * exampleBlockSize n)) :
    (b : ℝ) ≤ (exampleEdgeProb n a b s(u, v) : ℝ) := by
  rw [exampleEdgeProb_mk, ite_eq_right_iff.mpr fun h ↦ (huv h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hnot0 h).elim]
  split_ifs
  · exact hba
  · simp [b.2.2]
  · exact le_rfl

/-- Any off-diagonal pair `s(u, v)` not incident to `n - 1` and outside the probability-`1` set
has edge probability at most `(b : ℝ)`. -/
theorem exampleEdgeProb_le_of_not_one_ne_last {n : ℕ} {a b : unitInterval} {u v : Fin n}
    (huv : u ≠ v) (hu_last : u.1 ≠ n - 1) (hv_last : v.1 ≠ n - 1)
    (hnot1 : ¬ ((u.1 < exampleBlockSize n ∧ v.1 < exampleBlockSize n) ∨
      u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) :
    (exampleEdgeProb n a b s(u, v) : ℝ) ≤ (b : ℝ) := by
  have h2 : ¬ (u.1 = n - 1 ∨ v.1 = n - 1) := by tauto
  rw [exampleEdgeProb_mk, ite_eq_right_iff.mpr fun h ↦ (huv h).elim,
    ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, ite_eq_right_iff.mpr fun h ↦ (hnot1 h).elim]
  split_ifs
  · simp [b.2.1]
  · exact le_rfl

end Definition

/-! ### 2. Last-vertex average degree and exact disconnection probability -/

section LastVertexAndConnectivity

/-- The sum of edge probabilities incident to the last vertex `⟨n - 1, _⟩` equals
`(a : ℝ) * ((n : ℝ) - 1)` for `2 ≤ n`. -/
theorem sum_exampleEdgeProb_last {n : ℕ} (hn : 2 ≤ n) (a b : unitInterval) :
    (∑ v ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n),
        (exampleEdgeProb n a b s(⟨n - 1, by omega⟩, v) : ℝ)) =
      (a : ℝ) * ((n : ℝ) - 1) := by
  let v_last : Fin n := ⟨n - 1, by omega⟩
  have hterm : ∀ v ∈ Finset.univ.erase v_last,
      (exampleEdgeProb n a b s(v_last, v) : ℝ) = (a : ℝ) := by
    intro v hv
    have hne : v ≠ v_last := (Finset.mem_erase.mp hv).1
    have hv_last : v.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
    exact congrArg Subtype.val (exampleEdgeProb_last_left n a b hv_last)
  have hcard : ((Finset.univ.erase v_last).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v_last), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]

/-- The average edge probability incident to the last vertex `⟨n - 1, _⟩` equals `(a : ℝ)` for
`2 ≤ n`. -/
theorem inhomogeneousAvgProb_exampleEdgeProb_last {n : ℕ} (hn : 2 ≤ n) (a b : unitInterval) :
    inhomogeneousAvgProb (exampleEdgeProb n a b) ⟨n - 1, by omega⟩ = (a : ℝ) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [inhomogeneousAvgProb_def, sum_exampleEdgeProb_last hn a b, mul_left_comm,
    inv_mul_cancel₀ hne, mul_one]

/-- Any graph `G : SimpleGraph (Fin n)` (`2 ≤ n`) with strictly positive weight under
`exampleEdgeProb n a b` contains the spanning path `0 - 1 - ... - (n - 2)` and is therefore
connected whenever the last vertex `⟨n - 1, _⟩` is not isolated in `G`. -/
theorem connected_of_inhomogeneousWeight_exampleEdgeProb_pos {n : ℕ} (hn : 2 ≤ n)
    {a b : unitInterval} {G : SimpleGraph (Fin n)}
    (hpos : 0 < inhomogeneousWeight (exampleEdgeProb n a b) G)
    (hnot_iso : ¬ G.IsIsolated ⟨n - 1, by omega⟩) :
    G.Connected := by
  have hpos_iff := (inhomogeneousWeight_pos_iff.mp hpos).2
  have hadj_succ : ∀ (i : ℕ) (hi : i + 1 < n - 1),
      G.Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
    intro i hi
    by_contra hnot_adj
    have hnd : ¬ (s((⟨i, by omega⟩ : Fin n), ⟨i + 1, by omega⟩)).IsDiag := by
      rw [Sym2.mk_isDiag_iff]
      intro h
      have hval := congrArg Fin.val h
      dsimp only at hval
      omega
    have hlt1 := hpos_iff _ hnd (by simpa [mem_edgeSet] using hnot_adj)
    have heq1 : (exampleEdgeProb n a b s(⟨i, by omega⟩, ⟨i + 1, by omega⟩) : ℝ) = 1 :=
      congrArg Subtype.val (exampleEdgeProb_eq_one_of_succ a b hi)
    linarith
  have hreach0 : ∀ (k : ℕ) (hk : k < n - 1),
      G.Reachable ⟨0, by omega⟩ ⟨k, by omega⟩ := by
    intro k hk
    induction k with
    | zero => exact Reachable.rfl
    | succ m ih =>
      exact (ih (by omega)).trans (hadj_succ m hk).reachable
  let v_last : Fin n := ⟨n - 1, by omega⟩
  have hex_nbr : ∃ y : Fin n, G.Adj v_last y := by
    by_contra hnone
    push Not at hnone
    exact hnot_iso hnone
  obtain ⟨y, hy⟩ := hex_nbr
  have hy_ne : y ≠ v_last := (G.ne_of_adj hy).symm
  have hy_lt : y.1 < n - 1 := by
    have hy2 := y.2
    have hy_ne' : y.1 ≠ n - 1 := fun h ↦ hy_ne (Fin.ext h)
    omega
  have hreach_last : G.Reachable ⟨0, by omega⟩ v_last :=
    (hreach0 y.1 hy_lt).trans hy.symm.reachable
  have hreach_all : ∀ x : Fin n, G.Reachable ⟨0, by omega⟩ x := by
    intro x
    by_cases hx : x.1 < n - 1
    · exact hreach0 x.1 hx
    · have hx2 := x.2
      have hx_eq : x = v_last := Fin.ext (by dsimp only [v_last]; omega)
      rw [hx_eq]
      exact hreach_last
  exact
    { preconnected := fun u w ↦ (hreach_all u).symm.trans (hreach_all w)
      nonempty := ⟨⟨0, by omega⟩⟩ }

/-- Under `inhomogeneousRandomMeasure (Fin n) (exampleEdgeProb n a b)` with `2 ≤ n`, the
disconnection probability equals `(1 - (a : ℝ)) ^ (n - 1)`. -/
theorem inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_eq {n : ℕ} (hn : 2 ≤ n)
    (a b : unitInterval) :
    (inhomogeneousRandomMeasure (Fin n) (exampleEdgeProb n a b)).real
        {G : SimpleGraph (Fin n) | ¬ G.Connected} =
      (1 - (a : ℝ)) ^ (n - 1) := by
  let v_last : Fin n := ⟨n - 1, by omega⟩
  have hprod : (∏ v ∈ Finset.univ.erase v_last, (1 - (exampleEdgeProb n a b s(v_last, v) : ℝ))) =
      (1 - (a : ℝ)) ^ (n - 1) := by
    have hterm : ∀ v ∈ Finset.univ.erase v_last,
        1 - (exampleEdgeProb n a b s(v_last, v) : ℝ) = 1 - (a : ℝ) := by
      intro v hv
      have hne : v ≠ v_last := (Finset.mem_erase.mp hv).1
      have hv_last : v.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
      rw [congrArg Subtype.val (exampleEdgeProb_last_left n a b hv_last)]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ v_last), Finset.card_univ, Fintype.card_fin]
  apply le_antisymm
  · have hsum_le :
        inhomogeneousRandomMeasure (Fin n) (exampleEdgeProb n a b)
            {G : SimpleGraph (Fin n) | ¬ G.Connected} ≤
          inhomogeneousRandomMeasure (Fin n) (exampleEdgeProb n a b)
            {G : SimpleGraph (Fin n) | G.IsIsolated v_last} := by
      rw [inhomogeneousRandomMeasure_apply, inhomogeneousRandomMeasure_apply]
      refine Finset.sum_le_sum fun G _ ↦ ?_
      by_cases hnot_conn : ¬ G.Connected
      · by_cases hpos : 0 < inhomogeneousWeight (exampleEdgeProb n a b) G
        · have hiso : G.IsIsolated v_last := by
            by_contra hnot_iso
            exact hnot_conn (connected_of_inhomogeneousWeight_exampleEdgeProb_pos hn hpos hnot_iso)
          simp [hnot_conn, hiso]
        · have h0 : inhomogeneousWeight (exampleEdgeProb n a b) G = 0 :=
            le_antisymm (not_lt.mp hpos) (inhomogeneousWeight_nonneg _ _)
          have hzero : ENNReal.ofReal (inhomogeneousWeight (exampleEdgeProb n a b) G) = 0 := by
            simp [h0]
          by_cases hiso : G.IsIsolated v_last <;> simp [hnot_conn, hiso, hzero]
      · simp [hnot_conn]
    calc
      (inhomogeneousRandomMeasure (Fin n) (exampleEdgeProb n a b)).real
          {G : SimpleGraph (Fin n) | ¬ G.Connected}
        ≤ (inhomogeneousRandomMeasure (Fin n) (exampleEdgeProb n a b)).real
            {G : SimpleGraph (Fin n) | G.IsIsolated v_last} := by
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top _ _) hsum_le
      _ = ∏ v ∈ Finset.univ.erase v_last, (1 - (exampleEdgeProb n a b s(v_last, v) : ℝ)) :=
          inhomogeneousRandomMeasure_real_isIsolated (exampleEdgeProb n a b) v_last
      _ = (1 - (a : ℝ)) ^ (n - 1) := hprod
  · rw [← hprod]
    exact prod_one_sub_le_inhomogeneousRandomMeasure_real_not_connected
      (by rw [Fintype.card_fin]; exact hn) (exampleEdgeProb n a b) v_last

/-- Upper bound `(1 - (a : ℝ)) ^ (n - 1)` on the disconnection probability under
`exampleEdgeProb n a b` for `2 ≤ n`. -/
theorem inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_le {n : ℕ} (hn : 2 ≤ n)
    (a b : unitInterval) :
    (inhomogeneousRandomMeasure (Fin n) (exampleEdgeProb n a b)).real
        {G : SimpleGraph (Fin n) | ¬ G.Connected} ≤
      (1 - (a : ℝ)) ^ (n - 1) :=
  (inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_eq hn a b).le

/-- Exponential upper bound `Real.exp (-(a : ℝ) * ((n : ℝ) - 1))` on the disconnection
probability under `exampleEdgeProb n a b` for `2 ≤ n`. -/
theorem inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_le_exp {n : ℕ} (hn : 2 ≤ n)
    (a b : unitInterval) :
    (inhomogeneousRandomMeasure (Fin n) (exampleEdgeProb n a b)).real
        {G : SimpleGraph (Fin n) | ¬ G.Connected} ≤
      Real.exp (-(a : ℝ) * ((n : ℝ) - 1)) := by
  have h1 : 1 - (a : ℝ) ≤ Real.exp (-(a : ℝ)) := by
    have h := Real.add_one_le_exp (-(a : ℝ))
    linarith
  have hnn : 0 ≤ 1 - (a : ℝ) := sub_nonneg.mpr a.2.2
  have hcast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  calc
    (inhomogeneousRandomMeasure (Fin n) (exampleEdgeProb n a b)).real
        {G : SimpleGraph (Fin n) | ¬ G.Connected}
      ≤ (1 - (a : ℝ)) ^ (n - 1) :=
        inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_le hn a b
    _ ≤ (Real.exp (-(a : ℝ))) ^ (n - 1) := pow_le_pow_left₀ hnn h1 _
    _ = Real.exp (((n - 1 : ℕ) : ℝ) * (-(a : ℝ))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp (-(a : ℝ) * ((n : ℝ) - 1)) := by rw [hcast, mul_comm]

/-- Whenever `(a : ℝ) < 1` and `2 ≤ n`, the disconnection probability under `exampleEdgeProb n a b`
is strictly positive (`0 < (1 - (a : ℝ)) ^ (n - 1)`). -/
theorem inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_pos {n : ℕ} (hn : 2 ≤ n)
    {a : unitInterval} (ha1 : (a : ℝ) < 1) (b : unitInterval) :
    0 < (inhomogeneousRandomMeasure (Fin n) (exampleEdgeProb n a b)).real
        {G : SimpleGraph (Fin n) | ¬ G.Connected} := by
  rw [inhomogeneousRandomMeasure_real_not_connected_exampleEdgeProb_eq hn a b]
  exact pow_pos (sub_pos.mpr ha1) _

/-- For `3 ≤ n` and `(a : ℝ) < 1`, no symmetric edge-probability assignment
`p : Sym2 (Fin n) → unitInterval` can simultaneously assign probability `1` to the closing cycle
edge `s(0, n - 1)` and probability `a` to every edge incident to the last vertex `n - 1`. -/
theorem not_exists_edgeProb_cycle_and_last {n : ℕ} (hn : 3 ≤ n) {a : unitInterval}
    (ha1 : (a : ℝ) < 1) :
    ¬ ∃ p : Sym2 (Fin n) → unitInterval,
      p s(⟨0, by omega⟩, ⟨n - 1, by omega⟩) = 1 ∧
      ∀ v : Fin n, v.1 ≠ n - 1 → p s(⟨n - 1, by omega⟩, v) = a := by
  rintro ⟨p, hcyc, hlast⟩
  have h0 : (⟨0, by omega⟩ : Fin n).1 ≠ n - 1 := by
    dsimp only
    omega
  have h1 := hlast ⟨0, by omega⟩ h0
  rw [Sym2.eq_swap] at h1
  have hEq : (a : ℝ) = 1 := by
    have : a = 1 := h1.symm.trans hcyc
    simpa using congrArg (fun x : unitInterval ↦ (x : ℝ)) this
  linarith

end LastVertexAndConnectivity

/-! ### 3. Lower degree sum bound and asymptotic limits of `alphaUp`, `alphaLow`, `alphaEdge` -/

section AsymptoticDensities

/-- Lower bound on the incident edge-probability sum for every vertex `u : Fin n` when
`2 * exampleBlockSize n + 2 ≤ n` and `(b : ℝ) ≤ (a : ℝ)`. -/
theorem exampleEdgeProb_lower_sum_bound {n : ℕ} (hn : 2 * exampleBlockSize n + 2 ≤ n)
    {a b : unitInterval} (hba : (b : ℝ) ≤ (a : ℝ)) {u : Fin n} :
    (b : ℝ) * ((n : ℝ) - 1 - (exampleBlockSize n : ℝ)) ≤
      ∑ v ∈ Finset.univ.erase u, (exampleEdgeProb n a b s(u, v) : ℝ) := by
  let Z : Finset (Fin n) := (Finset.univ.erase u).filter
    (fun v : Fin n ↦ exampleBlockSize n ≤ v.1 ∧ v.1 < 2 * exampleBlockSize n)
  let R : Finset (Fin n) := (Finset.univ.erase u) \ Z
  have hZ_sub : Z ⊆ Finset.univ.erase u := Finset.filter_subset _ _
  have hZ_card : Z.card ≤ exampleBlockSize n := by
    calc
      Z.card ≤ (Finset.range (exampleBlockSize n)).card :=
        Finset.card_le_card_of_injOn (fun v : Fin n ↦ v.1 - exampleBlockSize n)
          (fun v hv ↦ by
            have h := (Finset.mem_filter.mp hv).2
            dsimp only
            exact Finset.mem_range.mpr (by omega))
          (fun v₁ hv₁ v₂ hv₂ h ↦ by
            have h1 := (Finset.mem_filter.mp hv₁).2
            have h2 := (Finset.mem_filter.mp hv₂).2
            dsimp only at h
            exact Fin.ext (by omega))
      _ = exampleBlockSize n := Finset.card_range _
  have herase_card : (Finset.univ.erase u).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  have hR_card : R.card = (n - 1) - Z.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hZ_sub, herase_card]
  have hR_ge : (n : ℝ) - 1 - (exampleBlockSize n : ℝ) ≤ (R.card : ℝ) := by
    have hle : Z.card ≤ n - 1 := by omega
    rw [hR_card, Nat.cast_sub hle, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hZc : (Z.card : ℝ) ≤ (exampleBlockSize n : ℝ) := by exact_mod_cast hZ_card
    linarith
  have hR_term : ∀ v ∈ R, (b : ℝ) ≤ (exampleEdgeProb n a b s(u, v) : ℝ) := by
    intro v hv
    obtain ⟨hv_erase, hv_notZ⟩ := Finset.mem_sdiff.mp hv
    have huv : u ≠ v := (Finset.mem_erase.mp hv_erase).1.symm
    have hnot_block : ¬ (exampleBlockSize n ≤ v.1 ∧ v.1 < 2 * exampleBlockSize n) :=
      fun h ↦ hv_notZ (Finset.mem_filter.mpr ⟨hv_erase, h⟩)
    exact exampleEdgeProb_ge_of_not_secondBlock hba huv (fun h ↦ hnot_block ⟨h.2.2.1, h.2.2.2⟩)
  calc
    (b : ℝ) * ((n : ℝ) - 1 - (exampleBlockSize n : ℝ))
      ≤ (b : ℝ) * (R.card : ℝ) := mul_le_mul_of_nonneg_left hR_ge b.2.1
    _ = ∑ _v ∈ R, (b : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ R, (exampleEdgeProb n a b s(u, v) : ℝ) := Finset.sum_le_sum hR_term
    _ ≤ ∑ v ∈ Finset.univ.erase u, (exampleEdgeProb n a b s(u, v) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun v _ _ ↦
          (exampleEdgeProb n a b s(u, v)).2.1

/-- For `2 ≤ n` and any vertex `u` with `u.1 ≠ n - 1`,
`inhomogeneousAvgProb (exampleEdgeProb n a b) u` is bounded above by
`((exampleBlockSize n : ℝ) + 3) / ((n : ℝ) - 1) + (b : ℝ)`. -/
theorem inhomogeneousAvgProb_exampleEdgeProb_le {n : ℕ} (hn : 2 ≤ n) (a b : unitInterval)
    {u : Fin n} (hu : u.1 ≠ n - 1) :
    inhomogeneousAvgProb (exampleEdgeProb n a b) u ≤
      ((exampleBlockSize n : ℝ) + 3) / ((n : ℝ) - 1) + (b : ℝ) := by
  let v_last : Fin n := ⟨n - 1, by omega⟩
  let S_lt : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ v.1 < exampleBlockSize n)
  let S_next : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ u.1 + 1 = v.1)
  let S_prev : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ v.1 + 1 = u.1)
  let S : Finset (Fin n) := insert v_last (S_lt ∪ S_next ∪ S_prev)
  have hS_lt_card : S_lt.card ≤ exampleBlockSize n := by
    calc
      S_lt.card ≤ (Finset.range (exampleBlockSize n)).card :=
        Finset.card_le_card_of_injOn (fun v : Fin n ↦ v.1)
          (fun v hv ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
          (fun v₁ _ v₂ _ h ↦ Fin.ext h)
      _ = exampleBlockSize n := Finset.card_range _
  have hS_next_card : S_next.card ≤ 1 := Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ by
    have h1 := (Finset.mem_filter.mp hv₁).2
    have h2 := (Finset.mem_filter.mp hv₂).2
    exact Fin.ext (by omega)
  have hS_prev_card : S_prev.card ≤ 1 := Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ by
    have h1 := (Finset.mem_filter.mp hv₁).2
    have h2 := (Finset.mem_filter.mp hv₂).2
    exact Fin.ext (by omega)
  have hS_card : S.card ≤ exampleBlockSize n + 3 := by
    have h1 : S.card ≤ (S_lt ∪ S_next ∪ S_prev).card + 1 := Finset.card_insert_le _ _
    have h2 : (S_lt ∪ S_next ∪ S_prev).card ≤ (S_lt ∪ S_next).card + S_prev.card :=
      Finset.card_union_le _ _
    have h3 : (S_lt ∪ S_next).card ≤ S_lt.card + S_next.card := Finset.card_union_le _ _
    omega
  let A : Finset (Fin n) := (Finset.univ.erase u) ∩ S
  let B : Finset (Fin n) := (Finset.univ.erase u) \ S
  have hsplit : ∑ v ∈ Finset.univ.erase u, (exampleEdgeProb n a b s(u, v) : ℝ) =
      (∑ v ∈ B, (exampleEdgeProb n a b s(u, v) : ℝ)) +
        (∑ v ∈ A, (exampleEdgeProb n a b s(u, v) : ℝ)) := by
    have hBA : (Finset.univ.erase u) \ A = B := by
      ext v; simp only [A, B, Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [← hBA]
    exact (Finset.sum_sdiff Finset.inter_subset_left).symm
  have hA_sum : (∑ v ∈ A, (exampleEdgeProb n a b s(u, v) : ℝ)) ≤ (exampleBlockSize n : ℝ) + 3 := by
    have hA_card : (A.card : ℝ) ≤ (exampleBlockSize n : ℝ) + 3 := by
      have hle : A.card ≤ exampleBlockSize n + 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans hS_card
      exact_mod_cast hle
    calc
      (∑ v ∈ A, (exampleEdgeProb n a b s(u, v) : ℝ))
        ≤ ∑ _v ∈ A, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ (exampleEdgeProb n a b s(u, v)).2.2
      _ = (A.card : ℝ) := by simp
      _ ≤ (exampleBlockSize n : ℝ) + 3 := hA_card
  have hB_term : ∀ v ∈ B, (exampleEdgeProb n a b s(u, v) : ℝ) ≤ (b : ℝ) := by
    intro v hv
    obtain ⟨hv_erase, hv_notS⟩ := Finset.mem_sdiff.mp hv
    have huv : u ≠ v := (Finset.mem_erase.mp hv_erase).1.symm
    have hv_not_last : v.1 ≠ n - 1 := fun h ↦
      hv_notS (Finset.mem_insert_self v_last _ |> fun hm ↦ by convert hm; exact Fin.ext h)
    have hnot1 : ¬ ((u.1 < exampleBlockSize n ∧ v.1 < exampleBlockSize n) ∨
        u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) := by
      rintro (⟨_, hv_lt⟩ | hnext | hprev)
      · exact hv_notS (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_lt⟩))))
      · exact hv_notS (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnext⟩))))
      · exact hv_notS (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hprev⟩)))
    exact exampleEdgeProb_le_of_not_one_ne_last (a := a) (b := b) huv hu hv_not_last hnot1
  have hB_sum : (∑ v ∈ B, (exampleEdgeProb n a b s(u, v) : ℝ)) ≤ ((n : ℝ) - 1) * (b : ℝ) := by
    have hB_card : (B.card : ℝ) ≤ (n : ℝ) - 1 := by
      have hle : B.card ≤ n - 1 := by
        calc
          B.card ≤ (Finset.univ.erase u).card := Finset.card_le_card Finset.sdiff_subset
          _ = n - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ n)]
      exact_mod_cast hle
    calc
      (∑ v ∈ B, (exampleEdgeProb n a b s(u, v) : ℝ))
        ≤ ∑ _v ∈ B, (b : ℝ) := Finset.sum_le_sum hB_term
      _ = (B.card : ℝ) * (b : ℝ) := by simp
      _ ≤ ((n : ℝ) - 1) * (b : ℝ) := mul_le_mul_of_nonneg_right hB_card b.2.1
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) - 1 := by linarith
  rw [inhomogeneousAvgProb_def, hsplit]
  calc
    ((n : ℝ) - 1)⁻¹ * ((∑ v ∈ B, (exampleEdgeProb n a b s(u, v) : ℝ)) +
        (∑ v ∈ A, (exampleEdgeProb n a b s(u, v) : ℝ)))
      ≤ ((n : ℝ) - 1)⁻¹ * (((n : ℝ) - 1) * (b : ℝ) + ((exampleBlockSize n : ℝ) + 3)) :=
        mul_le_mul_of_nonneg_left (add_le_add hB_sum hA_sum) (inv_nonneg.mpr hpos.le)
    _ = ((exampleBlockSize n : ℝ) + 3) / ((n : ℝ) - 1) +
          (((n : ℝ) - 1)⁻¹ * ((n : ℝ) - 1)) * (b : ℝ) := by
        rw [div_eq_inv_mul]
        ring
    _ = ((exampleBlockSize n : ℝ) + 3) / ((n : ℝ) - 1) + (b : ℝ) := by
        rw [inv_mul_cancel₀ hpos.ne', one_mul]

/-- Upper bound on the average edge density `alphaEdge (exampleEdgeProb n a b)` for `2 ≤ n`. -/
theorem alphaEdge_exampleEdgeProb_le {n : ℕ} (hn : 2 ≤ n) (a b : unitInterval) :
    alphaEdge (exampleEdgeProb n a b) ≤
      ((exampleBlockSize n : ℝ) ^ 2 + 3 * (n : ℝ)) / (n.choose 2 : ℝ) + (b : ℝ) := by
  let H : Finset (Sym2 (Fin n)) := (nonDiagSym2Finset (Fin n)).filter
    (fun e ↦ (b : ℝ) < (exampleEdgeProb n a b e : ℝ))
  let P₁ : Finset (Fin n × Fin n) := Finset.univ.filter
    (fun p : Fin n × Fin n ↦ p.1.1 < exampleBlockSize n ∧ p.2.1 < exampleBlockSize n)
  let P₂ : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 = n - 1)
  let P₃ : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2.1 = n - 1)
  let P₄ : Finset (Fin n × Fin n) := Finset.univ.filter
    (fun p : Fin n × Fin n ↦ p.1.1 + 1 = p.2.1)
  let P : Finset (Fin n × Fin n) := P₁ ∪ P₂ ∪ P₃ ∪ P₄
  have hP₁_card : P₁.card ≤ (exampleBlockSize n) ^ 2 := by
    calc
      P₁.card ≤ (Finset.range (exampleBlockSize n) ×ˢ Finset.range (exampleBlockSize n)).card :=
        Finset.card_le_card_of_injOn (fun p : Fin n × Fin n ↦ (p.1.1, p.2.1))
          (fun p hp ↦ by
            have h := (Finset.mem_filter.mp hp).2
            exact Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr h.1, Finset.mem_range.mpr h.2⟩)
          (fun p₁ _ p₂ _ h ↦ Prod.ext (Fin.ext (congrArg Prod.fst h))
            (Fin.ext (congrArg Prod.snd h)))
      _ = (exampleBlockSize n) ^ 2 := by simp [sq]
  have hP₂_card : P₂.card ≤ n := by
    calc
      P₂.card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card_of_injOn Prod.snd
          (fun _ _ ↦ Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h ↦ by
            have h1 := (Finset.mem_filter.mp hp₁).2
            have h2 := (Finset.mem_filter.mp hp₂).2
            exact Prod.ext (Fin.ext (by omega)) h)
      _ = n := by simp
  have hP₃_card : P₃.card ≤ n := by
    calc
      P₃.card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card_of_injOn Prod.fst
          (fun _ _ ↦ Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h ↦ by
            have h1 := (Finset.mem_filter.mp hp₁).2
            have h2 := (Finset.mem_filter.mp hp₂).2
            exact Prod.ext h (Fin.ext (by omega)))
      _ = n := by simp
  have hP₄_card : P₄.card ≤ n := by
    calc
      P₄.card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card_of_injOn Prod.fst
          (fun _ _ ↦ Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h ↦ by
            have h1 := (Finset.mem_filter.mp hp₁).2
            have h2 := (Finset.mem_filter.mp hp₂).2
            have hfst : p₁.1.1 = p₂.1.1 := congrArg Fin.val h
            exact Prod.ext h (Fin.ext (by omega)))
      _ = n := by simp
  have hP_card : P.card ≤ (exampleBlockSize n) ^ 2 + 3 * n := by
    have h1 : P.card ≤ (P₁ ∪ P₂ ∪ P₃).card + P₄.card := Finset.card_union_le _ _
    have h2 : (P₁ ∪ P₂ ∪ P₃).card ≤ (P₁ ∪ P₂).card + P₃.card := Finset.card_union_le _ _
    have h3 : (P₁ ∪ P₂).card ≤ P₁.card + P₂.card := Finset.card_union_le _ _
    omega
  have hH_sub : H ⊆ P.image (fun p : Fin n × Fin n ↦ s(p.1, p.2)) := by
    intro e he
    obtain ⟨hnd, hgt⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (mem_nonDiagSym2Finset_iff.mp hnd)
    rw [Finset.mem_image]
    by_cases hu_last : u.1 = n - 1
    · exact ⟨(u, v), Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_last⟩))), rfl⟩
    · by_cases hv_last : v.1 = n - 1
      · exact ⟨(u, v), Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_last⟩)), rfl⟩
      · by_cases hblk : u.1 < exampleBlockSize n ∧ v.1 < exampleBlockSize n
        · exact ⟨(u, v), Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblk⟩))), rfl⟩
        · by_cases hnext : u.1 + 1 = v.1
          · exact ⟨(u, v), Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnext⟩), rfl⟩
          · by_cases hprev : v.1 + 1 = u.1
            · exact ⟨(v, u), Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev⟩), Sym2.eq_swap⟩
            · have hle := exampleEdgeProb_le_of_not_one_ne_last (a := a) (b := b)
                huv hu_last hv_last (by tauto)
              linarith
  have hH_card : (H.card : ℝ) ≤ (exampleBlockSize n : ℝ) ^ 2 + 3 * (n : ℝ) := by
    have hle : H.card ≤ (exampleBlockSize n) ^ 2 + 3 * n :=
      (Finset.card_le_card hH_sub).trans ((Finset.card_image_le).trans hP_card)
    exact_mod_cast hle
  let D : Finset (Sym2 (Fin n)) := nonDiagSym2Finset (Fin n)
  have hsplit : ∑ e ∈ D, (exampleEdgeProb n a b e : ℝ) =
      (∑ e ∈ D \ H, (exampleEdgeProb n a b e : ℝ)) +
        (∑ e ∈ D ∩ H, (exampleEdgeProb n a b e : ℝ)) := by
    have hDH : D \ (D ∩ H) = D \ H := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [← hDH]
    exact (Finset.sum_sdiff Finset.inter_subset_left).symm
  have hDH_sum : (∑ e ∈ D ∩ H, (exampleEdgeProb n a b e : ℝ)) ≤
      (exampleBlockSize n : ℝ) ^ 2 + 3 * (n : ℝ) := by
    have hDH_card : ((D ∩ H).card : ℝ) ≤ (exampleBlockSize n : ℝ) ^ 2 + 3 * (n : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans hH_card
    calc
      (∑ e ∈ D ∩ H, (exampleEdgeProb n a b e : ℝ))
        ≤ ∑ _e ∈ D ∩ H, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ (exampleEdgeProb n a b e).2.2
      _ = ((D ∩ H).card : ℝ) := by simp
      _ ≤ (exampleBlockSize n : ℝ) ^ 2 + 3 * (n : ℝ) := hDH_card
  have hD_diff_sum : (∑ e ∈ D \ H, (exampleEdgeProb n a b e : ℝ)) ≤
      (n.choose 2 : ℝ) * (b : ℝ) := by
    have hcard : ((D \ H).card : ℝ) ≤ (n.choose 2 : ℝ) := by
      have hle : (D \ H).card ≤ n.choose 2 := by
        calc
          (D \ H).card ≤ D.card := Finset.card_le_card Finset.sdiff_subset
          _ = n.choose 2 := by rw [card_nonDiagSym2Finset, Fintype.card_fin]
      exact_mod_cast hle
    calc
      (∑ e ∈ D \ H, (exampleEdgeProb n a b e : ℝ))
        ≤ ∑ _e ∈ D \ H, (b : ℝ) := Finset.sum_le_sum fun e he ↦ by
            obtain ⟨heD, heH⟩ := Finset.mem_sdiff.mp he
            by_contra hgt
            push Not at hgt
            exact heH (Finset.mem_filter.mpr ⟨heD, hgt⟩)
      _ = ((D \ H).card : ℝ) * (b : ℝ) := by simp
      _ ≤ (n.choose 2 : ℝ) * (b : ℝ) := mul_le_mul_of_nonneg_right hcard b.2.1
  have hpos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  rw [alphaEdge_def, hsplit]
  calc
    (n.choose 2 : ℝ)⁻¹ * ((∑ e ∈ D \ H, (exampleEdgeProb n a b e : ℝ)) +
        (∑ e ∈ D ∩ H, (exampleEdgeProb n a b e : ℝ)))
      ≤ (n.choose 2 : ℝ)⁻¹ *
          ((n.choose 2 : ℝ) * (b : ℝ) + ((exampleBlockSize n : ℝ) ^ 2 + 3 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hD_diff_sum hDH_sum) (inv_nonneg.mpr hpos.le)
    _ = ((exampleBlockSize n : ℝ) ^ 2 + 3 * (n : ℝ)) / (n.choose 2 : ℝ) +
          ((n.choose 2 : ℝ)⁻¹ * (n.choose 2 : ℝ)) * (b : ℝ) := by
        rw [div_eq_inv_mul]
        ring
    _ = ((exampleBlockSize n : ℝ) ^ 2 + 3 * (n : ℝ)) / (n.choose 2 : ℝ) + (b : ℝ) := by
        rw [inv_mul_cancel₀ hpos.ne', one_mul]

private lemma tendsto_exampleBlockSize_div_nat :
    Filter.Tendsto (fun n : ℕ ↦ (exampleBlockSize n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  have h_inv_log : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_inv_log
    (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hfl : (exampleBlockSize n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) :=
    Nat.floor_le (div_nonneg hn_pos.le hlog_pos.le)
  calc
    (exampleBlockSize n : ℝ) / (n : ℝ)
      ≤ ((n : ℝ) / Real.log (n : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hfl hn_pos.le
    _ = (Real.log (n : ℝ))⁻¹ := by
        field_simp [hn_pos.ne', hlog_pos.ne']

private lemma tendsto_nat_inv :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_exampleBlockSize_add_const_div_sub_one (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ ((exampleBlockSize n : ℝ) + c) / ((n : ℝ) - 1))
      Filter.atTop (nhds 0) := by
  have hnum : Filter.Tendsto (fun n : ℕ ↦ (exampleBlockSize n : ℝ) / (n : ℝ) + c * ((n : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using tendsto_exampleBlockSize_div_nat.add (tendsto_nat_inv.const_mul c)
  have hden : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ))⁻¹) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub tendsto_nat_inv
  have hdiv := hnum.div hden one_ne_zero
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have heq1 : (exampleBlockSize n : ℝ) / (n : ℝ) + c * ((n : ℝ))⁻¹ =
      ((exampleBlockSize n : ℝ) + c) / (n : ℝ) := by
    ring
  have heq2 : (1 : ℝ) - ((n : ℝ))⁻¹ = ((n : ℝ) - 1) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  dsimp only [Pi.div_apply]
  rw [heq1, heq2, div_div_div_cancel_right₀ hn_pos.ne']

private lemma eventually_two_mul_exampleBlockSize_add_two_le :
    ∀ᶠ n : ℕ in Filter.atTop, 2 * exampleBlockSize n + 2 ≤ n := by
  have hlt : ∀ᶠ n : ℕ in Filter.atTop, (exampleBlockSize n : ℝ) / (n : ℝ) < 1 / 4 :=
    tendsto_exampleBlockSize_div_nat.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hlt, Filter.eventually_ge_atTop 8] with n hn_lt hn8
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmul : (exampleBlockSize n : ℝ) < (1 / 4 : ℝ) * (n : ℝ) :=
    (div_lt_iff₀ hn_pos).mp hn_lt
  have hnat : 4 * exampleBlockSize n < n := by
    have h4 : ((4 * exampleBlockSize n : ℕ) : ℝ) < (n : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h4
  omega

private lemma tendsto_exampleEdgeProb_dense_error :
    Filter.Tendsto
      (fun n : ℕ ↦ ((exampleBlockSize n : ℝ) ^ 2 + 3 * (n : ℝ)) / (n.choose 2 : ℝ))
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ 4 * (((exampleBlockSize n : ℝ) / (n : ℝ)) ^ 2 + 3 * ((n : ℝ))⁻¹))
      Filter.atTop (nhds 0) := by
    have hsq := tendsto_exampleBlockSize_div_nat.pow 2
    have hinv := tendsto_nat_inv.const_mul 3
    simpa using (hsq.add hinv).const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2choose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right,
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))]
  have h2choose_real : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hcast : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h2choose
    simpa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] using hcast
  have hch_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    nlinarith
  have hsq_pos : 0 < (n : ℝ) ^ 2 / 4 := by positivity
  calc
    ((exampleBlockSize n : ℝ) ^ 2 + 3 * (n : ℝ)) / (n.choose 2 : ℝ)
      ≤ ((exampleBlockSize n : ℝ) ^ 2 + 3 * (n : ℝ)) / ((n : ℝ) ^ 2 / 4) :=
        div_le_div_of_nonneg_left (by positivity) hsq_pos hch_ge
    _ = 4 * (((exampleBlockSize n : ℝ) / (n : ℝ)) ^ 2 + 3 * ((n : ℝ))⁻¹) := by
        field_simp [hn_pos.ne']

/-- Whenever `(b : ℝ) < (a : ℝ)`, for all sufficiently large `n` the maximum vertex-average
edge probability `alphaUp (exampleEdgeProb n a b)` equals `(a : ℝ)`. -/
theorem exampleEdgeProb_eventually_alphaUp_eq {a b : unitInterval} (hba : (b : ℝ) < (a : ℝ)) :
    ∀ᶠ n in Filter.atTop, alphaUp (exampleEdgeProb n a b) = (a : ℝ) := by
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ ((exampleBlockSize n : ℝ) + 3) / ((n : ℝ) - 1) + (b : ℝ))
      Filter.atTop (nhds (b : ℝ)) := by
    simpa using (tendsto_exampleBlockSize_add_const_div_sub_one 3).add tendsto_const_nhds
  have hlt : ∀ᶠ n : ℕ in Filter.atTop,
      ((exampleBlockSize n : ℝ) + 3) / ((n : ℝ) - 1) + (b : ℝ) < (a : ℝ) :=
    hlim.eventually (gt_mem_nhds hba)
  filter_upwards [hlt, Filter.eventually_ge_atTop 2] with n hn_lt hn2
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · rw [alphaUp_le_iff]
    intro u
    by_cases hu : u.1 = n - 1
    · have hu_eq : u = ⟨n - 1, by omega⟩ := Fin.ext hu
      rw [hu_eq, inhomogeneousAvgProb_exampleEdgeProb_last hn2 a b]
    · exact (inhomogeneousAvgProb_exampleEdgeProb_le hn2 a b hu).trans hn_lt.le
  · calc
      (a : ℝ) = inhomogeneousAvgProb (exampleEdgeProb n a b) ⟨n - 1, by omega⟩ :=
        (inhomogeneousAvgProb_exampleEdgeProb_last hn2 a b).symm
      _ ≤ alphaUp (exampleEdgeProb n a b) := le_alphaUp _ _

/-- Whenever `(b : ℝ) ≤ (a : ℝ)`, the minimum vertex-average edge probability
`alphaLow (exampleEdgeProb n a b)` converges to `(b : ℝ)` as `n → ∞`. -/
theorem tendsto_alphaLow_exampleEdgeProb {a b : unitInterval} (hba : (b : ℝ) ≤ (a : ℝ)) :
    Filter.Tendsto (fun n ↦ alphaLow (exampleEdgeProb n a b))
      Filter.atTop (nhds (b : ℝ)) := by
  have hlow_lim : Filter.Tendsto
      (fun n : ℕ ↦ (b : ℝ) * (1 - ((exampleBlockSize n : ℝ) + 0) / ((n : ℝ) - 1)))
      Filter.atTop (nhds (b : ℝ)) := by
    have h1 : Filter.Tendsto
        (fun n : ℕ ↦ (1 : ℝ) - ((exampleBlockSize n : ℝ) + 0) / ((n : ℝ) - 1))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_exampleBlockSize_add_const_div_sub_one 0)
    simpa using h1.const_mul (b : ℝ)
  have hup_lim : Filter.Tendsto
      (fun n : ℕ ↦ ((exampleBlockSize n : ℝ) + 3) / ((n : ℝ) - 1) + (b : ℝ))
      Filter.atTop (nhds (b : ℝ)) := by
    simpa using (tendsto_exampleBlockSize_add_const_div_sub_one 3).add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [eventually_two_mul_exampleBlockSize_add_two_le] with n hn
    have : NeZero n := ⟨by omega⟩
    have hn2 : 2 ≤ n := by omega
    have hn_pos : 0 < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    rw [le_alphaLow_iff]
    intro u
    have hsum := exampleEdgeProb_lower_sum_bound hn hba (u := u)
    have halg : (b : ℝ) * (1 - ((exampleBlockSize n : ℝ) + 0) / ((n : ℝ) - 1)) =
        ((n : ℝ) - 1)⁻¹ * ((b : ℝ) * ((n : ℝ) - 1 - (exampleBlockSize n : ℝ))) := by
      field_simp [hn_pos.ne']
      ring
    rw [inhomogeneousAvgProb_def, halg]
    exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
    have hu0 : (⟨0, by omega⟩ : Fin n).1 ≠ n - 1 := by
      dsimp only
      omega
    exact (alphaLow_le _ ⟨0, by omega⟩).trans
      (inhomogeneousAvgProb_exampleEdgeProb_le hn2 a b hu0)

/-- Whenever `(b : ℝ) ≤ (a : ℝ)`, the average edge density `alphaEdge (exampleEdgeProb n a b)`
converges to `(b : ℝ)` as `n → ∞`. -/
theorem tendsto_alphaEdge_exampleEdgeProb {a b : unitInterval} (hba : (b : ℝ) ≤ (a : ℝ)) :
    Filter.Tendsto (fun n ↦ alphaEdge (exampleEdgeProb n a b))
      Filter.atTop (nhds (b : ℝ)) := by
  have hup_lim : Filter.Tendsto
      (fun n : ℕ ↦ ((exampleBlockSize n : ℝ) ^ 2 + 3 * (n : ℝ)) / (n.choose 2 : ℝ) + (b : ℝ))
      Filter.atTop (nhds (b : ℝ)) := by
    simpa using tendsto_exampleEdgeProb_dense_error.add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_alphaLow_exampleEdgeProb hba) hup_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
    exact alphaLow_le_alphaEdge hn2 _
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
    exact alphaEdge_exampleEdgeProb_le hn2 a b

end AsymptoticDensities

/-! ### 4. Verification of Condition `(2.2)` and Eulerian extension corollary -/

section ConditionVerification

/-- Whenever `0 < (b : ℝ)`, `(b : ℝ) < 1 / 2`, `(b : ℝ) < (a : ℝ)`, and
`(a : ℝ) < 1 - √((b : ℝ) / 2)`, the explicit inhomogeneous edge-probability family
`exampleEdgeProb n a b` satisfies Condition `(2.2)` for all sufficiently large `n` with exponents
`β = 1 / 4` and `γ = 1 / 8`. -/
theorem exampleEdgeProb_eventually_satisfies_alpha_cond {a b : unitInterval}
    (hb0 : 0 < (b : ℝ)) (hb_half : (b : ℝ) < 1 / 2) (hba : (b : ℝ) < (a : ℝ))
    (ha_lt : (a : ℝ) < 1 - Real.sqrt ((b : ℝ) / 2)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ alphaLow (exampleEdgeProb n a b) ∧
        alphaUp (exampleEdgeProb n a b) ≤
          max (1 / 2) (1 - Real.sqrt (alphaEdge (exampleEdgeProb n a b) / 2)) -
            (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
  have hrpow4 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hlow_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (-(1 / 4 : ℝ)) < alphaLow (exampleEdgeProb n a b) :=
    hrpow4.eventually_lt (tendsto_alphaLow_exampleEdgeProb hba.le) hb0
  have hrpow8 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 8 : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
  have hedge_lim := tendsto_alphaEdge_exampleEdgeProb hba.le
  have hedge_half_ev : ∀ᶠ n : ℕ in Filter.atTop, alphaEdge (exampleEdgeProb n a b) < 1 / 2 :=
    hedge_lim.eventually (gt_mem_nhds hb_half)
  have hsqrt_lim : Filter.Tendsto
      (fun n : ℕ ↦
        1 - Real.sqrt (alphaEdge (exampleEdgeProb n a b) / 2) - (n : ℝ) ^ (-(1 / 8 : ℝ)))
      Filter.atTop (nhds (1 - Real.sqrt ((b : ℝ) / 2))) := by
    have hhalf : Filter.Tendsto (fun n : ℕ ↦ alphaEdge (exampleEdgeProb n a b) / 2)
        Filter.atTop (nhds ((b : ℝ) / 2)) := hedge_lim.div_const 2
    have hsq : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (alphaEdge (exampleEdgeProb n a b) / 2))
        Filter.atTop (nhds (Real.sqrt ((b : ℝ) / 2))) := hhalf.sqrt
    simpa using (tendsto_const_nhds.sub hsq).sub hrpow8
  have hup_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (a : ℝ) <
        1 - Real.sqrt (alphaEdge (exampleEdgeProb n a b) / 2) - (n : ℝ) ^ (-(1 / 8 : ℝ)) :=
    hsqrt_lim.eventually (lt_mem_nhds ha_lt)
  filter_upwards [hlow_ev, exampleEdgeProb_eventually_alphaUp_eq hba, hedge_half_ev, hup_ev] with
    n hlow hup_eq hedge_half hup_lt
  refine ⟨hlow.le, ?_⟩
  rw [hup_eq]
  have hsq_lt : Real.sqrt (alphaEdge (exampleEdgeProb n a b) / 2) ≤ 1 / 2 := by
    have hsq_eq : (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) / 2) := by
      rw [show (1 / 2 : ℝ) / 2 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq_eq]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [max_eq_right (by linarith)]
  linarith

/-- Non-vacuity witness: taking `a = 1 / 4` and `b = 1 / 8`, there exists a finite vertex order
`65 ≤ n` on which `exampleEdgeProb n a b` satisfies Condition `(2.2)` with `β = 1 / 4` and
`γ = 1 / 8`. -/
theorem exists_exampleEdgeProb_satisfies_alpha_cond :
    ∃ (n : ℕ) (a b : unitInterval),
      65 ≤ n ∧
      0 < (b : ℝ) ∧ (b : ℝ) < 1 / 2 ∧ (b : ℝ) < (a : ℝ) ∧
      (a : ℝ) < 1 - Real.sqrt ((b : ℝ) / 2) ∧
      (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ alphaLow (exampleEdgeProb n a b) ∧
      alphaUp (exampleEdgeProb n a b) ≤
        max (1 / 2) (1 - Real.sqrt (alphaEdge (exampleEdgeProb n a b) / 2)) -
          (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
  let a : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let b : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  have hb0 : 0 < (b : ℝ) := by norm_num [b]
  have hb_half : (b : ℝ) < 1 / 2 := by norm_num [b]
  have hba : (b : ℝ) < (a : ℝ) := by norm_num [a, b]
  have ha_lt : (a : ℝ) < 1 - Real.sqrt ((b : ℝ) / 2) := by
    have hsqrt : Real.sqrt ((b : ℝ) / 2) = 1 / 4 := by
      have : (b : ℝ) / 2 = (1 / 4 : ℝ) ^ 2 := by norm_num [b]
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num [a]
  obtain ⟨n, hn65, hcond⟩ :=
    ((Filter.eventually_ge_atTop 65).and
      (exampleEdgeProb_eventually_satisfies_alpha_cond hb0 hb_half hba ha_lt)).exists
  exact ⟨n, a, b, hn65, hb0, hb_half, hba, ha_lt, hcond.1, hcond.2⟩

/-- Non-vacuity witness in the dense high-`alphaUp` regime: for every `N : ℕ`, taking `a = 5 / 8`
and `b = 1 / 8`, there exists a finite vertex order `max N 65 ≤ n` on which `exampleEdgeProb n a b`
satisfies `1 / 2 - (Real.log n) ^ 3 / n < alphaUp` together with the `alphaLow` and `alphaUp`
density bounds for exponents `1 / 4` and `1 / 8`. -/
theorem exists_exampleEdgeProb_satisfies_case_high_alphaUp (N : ℕ) :
    ∃ (n : ℕ) (a b : unitInterval),
      max N 65 ≤ n ∧
      0 < (b : ℝ) ∧ (b : ℝ) < 1 / 2 ∧ (b : ℝ) < (a : ℝ) ∧
      (a : ℝ) < 1 - Real.sqrt ((b : ℝ) / 2) ∧
      1 / 2 - (Real.log (n : ℝ)) ^ 3 / (n : ℝ) < alphaUp (exampleEdgeProb n a b) ∧
      (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ alphaLow (exampleEdgeProb n a b) ∧
      alphaUp (exampleEdgeProb n a b) ≤
        max (1 / 2) (1 - Real.sqrt (alphaEdge (exampleEdgeProb n a b) / 2)) -
          (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
  let a : unitInterval := ⟨5 / 8, by norm_num, by norm_num⟩
  let b : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  have hb0 : 0 < (b : ℝ) := by norm_num [b]
  have hb_half : (b : ℝ) < 1 / 2 := by norm_num [b]
  have hba : (b : ℝ) < (a : ℝ) := by norm_num [a, b]
  have ha_lt : (a : ℝ) < 1 - Real.sqrt ((b : ℝ) / 2) := by
    have hsqrt : Real.sqrt ((b : ℝ) / 2) = 1 / 4 := by
      have : (b : ℝ) / 2 = (1 / 4 : ℝ) ^ 2 := by norm_num [b]
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num [a]
  obtain ⟨n, ⟨hn_ge, hup_eq⟩, hcond⟩ :=
    (((Filter.eventually_ge_atTop (max N 65)).and
      (exampleEdgeProb_eventually_alphaUp_eq hba)).and
      (exampleEdgeProb_eventually_satisfies_alpha_cond hb0 hb_half hba ha_lt)).exists
  have hhigh : 1 / 2 - (Real.log (n : ℝ)) ^ 3 / (n : ℝ) < alphaUp (exampleEdgeProb n a b) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := le_trans (by omega : 1 ≤ 65) (le_trans (le_max_right N 65) hn_ge)
      exact_mod_cast this
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hdiv_nn : 0 ≤ (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := by positivity
    rw [hup_eq]
    have ha_gt : (1 / 2 : ℝ) < (a : ℝ) := by norm_num [a]
    linarith
  exact ⟨n, a, b, hn_ge, hb0, hb_half, hba, ha_lt, hhigh, hcond.1, hcond.2⟩

/-- Any graph `G : SimpleGraph (Fin n)` (`2 ≤ n`) of positive weight under `exampleEdgeProb n a b`
in which the last vertex `⟨n - 1, _⟩` is non-isolated and every pair of distinct vertices has a
common non-neighbour is Eulerian-extendable with
`G.eulerianExtensionNumber ≤ 2 * G.halfOddDegreeCount`. -/
theorem eulerianExtension_of_exampleEdgeProb_pos {n : ℕ} (hn : 2 ≤ n)
    {a b : unitInterval} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hpos : 0 < inhomogeneousWeight (exampleEdgeProb n a b) G)
    (hnot_iso : ¬ G.IsIsolated ⟨n - 1, by omega⟩)
    (hcn : ∀ u v : Fin n, u ≠ v → 0 < G.commonNonAdjCount u v) :
    G.EulerianExtendable ∧ G.eulerianExtensionNumber ≤ 2 * G.halfOddDegreeCount :=
  exists_isEulerianExtension_of_forall_pair_commonNonAdj
    (connected_of_inhomogeneousWeight_exampleEdgeProb_pos hn hpos hnot_iso) hcn

end ConditionVerification

end Papers.arxiv_2305_07137

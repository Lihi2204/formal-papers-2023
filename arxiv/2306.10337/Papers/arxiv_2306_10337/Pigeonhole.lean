module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randal E. Bryant, "Notes on "Bounds on
   BDD-Based Bucket Elimination''", arXiv:2306.10337, https://arxiv.org/abs/2306.10337. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Pigeonhole
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2306_10337.BucketElimination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direct Pigeonhole Formula (`PHPₙ`) and Orthogonal Variable Orderings

This module formalizes Section 3 of Randal E. Bryant,
*Notes on "Bounds on BDD-Based Bucket Elimination"* (`arXiv:2306.10337`, `main.tex:300-385`):
the standard direct CNF encoding of the pigeonhole problem `PHPₙ` on variables `p_{i,j}`
(`1 ≤ i ≤ n` holes, `1 ≤ j ≤ n + 1` pigeons), its exact quadratic/cubic clause and literal
counts, its unsatisfiability via upstream `Cslib.Logic.PL.CNF.pigeonhole`, the two orthogonal
variable orderings (*pigeon-major* = row-major and *hole-major* = column-major), and the
`n = 2` running example (including a witness for the displayed `Hole₂` repetition in
`main.tex:352-354`).

## Main definitions

* `Papers.arxiv_2306_10337.PHPVar`: variable type `Fin n × Fin (n + 1)` (`(hole, pigeon)`).
* `Papers.arxiv_2306_10337.phpPigeonClause`, `Papers.arxiv_2306_10337.phpHoleClause`,
  `Papers.arxiv_2306_10337.phpHoleCNF`, `Papers.arxiv_2306_10337.phpCNF`:
  direct CNF encoding of `PHPₙ` (`main.tex:321-344`).
* `Papers.arxiv_2306_10337.pigeonMajorOrder`, `Papers.arxiv_2306_10337.holeMajorOrder`:
  row-major and column-major variable orderings (`main.tex:358-384`).
* `Papers.arxiv_2306_10337.phpCNF2Typo`: literal displayed `n = 2` formula from
  `main.tex:327-356`.

## Main results

* `Papers.arxiv_2306_10337.phpCNF_eq_relabel_pigeonhole`: exact identification of `phpCNF n`
  with `(Cslib.Logic.PL.CNF.pigeonhole (n + 1) n).relabel Prod.swap`.
* `Papers.arxiv_2306_10337.not_satisfiable_phpCNF`: `PHPₙ` is unsatisfiable for all `n`.
* `Papers.arxiv_2306_10337.runBucketElim_phpCNF_unsat`: BDD-based bucket elimination under
  any pair of orderings certifies `PHPₙ` unsatisfiable.
* `Papers.arxiv_2306_10337.length_phpHoleCNF`, `Papers.arxiv_2306_10337.length_phpCNF`,
  `Papers.arxiv_2306_10337.length_vars_phpCNF`: exact clause count `Θ(n²)` per hole and
  `Θ(n³)` total CNF size (`main.tex:344, 490-491`).
* `Papers.arxiv_2306_10337.pigeonMajorOrder_two_seq`,
  `Papers.arxiv_2306_10337.holeMajorOrder_two_seq`: exact `n = 2` variable sequences
  (`main.tex:366, 377`).
* `Papers.arxiv_2306_10337.satisfiable_phpCNF2Typo`: satisfiability witness for the literal
  displayed `n = 2` formula with repeated `Hole₂` clauses (`main.tex:352-354`).
-/

public section

namespace Papers.arxiv_2306_10337

open Cslib.Logic.PL

/-- Encoding variables `p_{i,j}` for `PHPₙ` (`main.tex:317`): first coordinate `i : Fin n` is
the hole, second coordinate `j : Fin (n + 1)` is the pigeon. -/
abbrev PHPVar (n : ℕ) : Type := Fin n × Fin (n + 1)

/-- The clause `Pigeon_j = ⋁_{i=1}^n p_{i,j}` asserting pigeon `j` occupies some hole
(`main.tex:324`). -/
def phpPigeonClause (n : ℕ) (j : Fin (n + 1)) : Clause (PHPVar n) :=
  (List.finRange n).map fun i => ((i, j), true)

/-- The binary clause `¬p_{i,j} ∨ ¬p_{i,k}` asserting pigeons `j` and `k` do not both occupy
hole `i` (`main.tex:342`). -/
def phpHoleClause (n : ℕ) (i : Fin n) (j k : Fin (n + 1)) : Clause (PHPVar n) :=
  [((i, j), false), ((i, k), false)]

/-- The CNF `Hole_i = ⋀_{j < k} (¬p_{i,j} ∨ ¬p_{i,k})` for a single hole `i`
(`main.tex:342`). -/
def phpHoleCNF (n : ℕ) (i : Fin n) : CNF (PHPVar n) :=
  (List.finRange (n + 1)).flatMap fun j =>
    ((List.finRange (n + 1)).filter (j < ·)).map fun k => phpHoleClause n i j k

/-- The direct CNF encoding of `PHPₙ` (`main.tex:315-344`). -/
def phpCNF (n : ℕ) : CNF (PHPVar n) :=
  (List.finRange (n + 1)).map (phpPigeonClause n) ++
    (List.finRange n).flatMap (phpHoleCNF n)

/-- Semantic evaluation of a pigeon clause: holds iff pigeon `j` occupies some hole `i`. -/
theorem eval_phpPigeonClause (n : ℕ) (j : Fin (n + 1)) (σ : PHPVar n → Bool) :
    (phpPigeonClause n j).eval σ = true ↔ ∃ i : Fin n, σ (i, j) = true := by
  simp [phpPigeonClause, Clause.eval_eq_true_iff]

/-- Semantic evaluation of a hole clause: holds iff `j` and `k` do not both occupy hole `i`. -/
theorem eval_phpHoleClause (n : ℕ) (i : Fin n) (j k : Fin (n + 1))
    (σ : PHPVar n → Bool) :
    (phpHoleClause n i j k).eval σ = true ↔ σ (i, j) = false ∨ σ (i, k) = false := by
  simp [phpHoleClause]

/-- Explicit list structure of `phpHoleCNF n i` for bucket-initialization reasoning. -/
theorem phpHoleCNF_eq (n : ℕ) (i : Fin n) :
    phpHoleCNF n i = (List.finRange (n + 1)).flatMap fun j =>
      ((List.finRange (n + 1)).filter (j < ·)).map fun k => phpHoleClause n i j k := by
  rw [phpHoleCNF]

/-- Explicit list structure of `phpCNF n` for bucket-initialization reasoning. -/
theorem phpCNF_eq (n : ℕ) :
    phpCNF n = (List.finRange (n + 1)).map (phpPigeonClause n) ++
      (List.finRange n).flatMap (phpHoleCNF n) := by
  rw [phpCNF]

/-- Exact identification of `phpCNF n` with the upstream `Cslib.Logic.PL.CNF.pigeonhole`
formula relabeled by `Prod.swap`. -/
theorem phpCNF_eq_relabel_pigeonhole (n : ℕ) :
    phpCNF n = (CNF.pigeonhole (n + 1) n).relabel Prod.swap := by
  unfold phpCNF phpHoleCNF phpPigeonClause phpHoleClause
  unfold CNF.pigeonhole CNF.relabel Clause.relabel CNF.pigeonClause CNF.holeClause
  simp [Function.comp_def, List.map_flatMap, List.map_map]

/-- Evaluation semantics of `phpCNF n` directly matching upstream `CNF.pigeonhole (n + 1) n`. -/
theorem eval_phpCNF_eq_pigeonhole (n : ℕ) (σ : PHPVar n → Bool) :
    (phpCNF n).eval σ = (CNF.pigeonhole (n + 1) n).eval (σ ∘ Prod.swap) := by
  rw [phpCNF_eq_relabel_pigeonhole, CNF.eval_relabel]

/-- Direct evaluation characterization of `phpCNF n` (`main.tex:304-306`). -/
theorem eval_phpCNF_eq_true_iff (n : ℕ) (σ : PHPVar n → Bool) :
    (phpCNF n).eval σ = true ↔
      (∀ j : Fin (n + 1), ∃ i : Fin n, σ (i, j) = true) ∧
        ∀ (i : Fin n) (j k : Fin (n + 1)), σ (i, j) = true → σ (i, k) = true → j = k := by
  rw [eval_phpCNF_eq_pigeonhole, CNF.eval_pigeonhole_eq_true_iff]
  constructor
  · rintro ⟨hp, hh⟩
    exact ⟨hp, fun i j k hj hk => hh j k i hj hk⟩
  · rintro ⟨hp, hh⟩
    exact ⟨hp, fun j k i hj hk => hh i j k hj hk⟩

/-- **Unsatisfiability of `PHPₙ` (`main.tex:304-306`)**: for every `n : ℕ`, the direct CNF
encoding of `PHPₙ` is unsatisfiable. -/
theorem not_satisfiable_phpCNF (n : ℕ) : ¬ (phpCNF n).Satisfiable := by
  rw [phpCNF_eq_relabel_pigeonhole, CNF.satisfiable_relabel Prod.swap_injective]
  exact CNF.not_satisfiable_pigeonhole (Nat.lt_succ_self n)

/-- **BDD-based bucket elimination certifies `PHPₙ` unsatisfiable**: for any BDD variable
ordering and any bucket ordering, `runBucketElim` on `phpCNF n` derives `L₀`. -/
theorem runBucketElim_phpCNF_unsat (n : ℕ)
    (bddOrder bucketOrder : PHPVar n ≃ Fin (n * (n + 1))) :
    (runBucketElim bddOrder bucketOrder (phpCNF n)).isSat = false := by
  apply Bool.eq_false_iff.mpr
  intro hsat
  exact not_satisfiable_phpCNF n
    ((runBucketElim_isSat_iff bddOrder bucketOrder (phpCNF n)).mp hsat)

/-! ### Exact clause count and CNF size (`main.tex:344, 490-491`) -/

private theorem length_filter_gt_finRange (m : ℕ) (j : Fin m) :
    ((List.finRange m).filter (j < ·)).length = m - 1 - j.val := by
  have h1 : ((List.finRange m).filter (j < ·)).length =
      (Finset.univ.filter fun k : Fin m => j < k).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    congr 1
    ext k
    simp
  rw [h1]
  have hset : (Finset.univ.filter fun k : Fin m => j < k) =
      Finset.Ioi j := by
    ext k; simp
  rw [hset, Fin.card_Ioi]

private theorem sum_sub_range : ∀ m : ℕ, (∑ j : Fin m, (m - 1 - j.val)) = m.choose 2
  | 0 => rfl
  | m + 1 => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_cancel]
    have hrest : (∑ x : Fin m, (m - (x.val + 1))) = ∑ x : Fin m, (m - 1 - x.val) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      omega
    rw [hrest, sum_sub_range m, Nat.choose_succ_succ, Nat.choose_one_right]

/-- Each hole `i` requires exact `C(n + 1, 2) = n(n + 1)/2` (`Θ(n²)`) clauses (`main.tex:344`). -/
theorem length_phpHoleCNF (n : ℕ) (i : Fin n) :
    (phpHoleCNF n i).length = (n + 1).choose 2 := by
  unfold phpHoleCNF
  rw [List.length_flatMap]
  have hmap : ((List.finRange (n + 1)).map fun j =>
      (((List.finRange (n + 1)).filter (j < ·)).map fun k => phpHoleClause n i j k).length) =
      (List.finRange (n + 1)).map fun j => n - j.val := by
    apply List.map_congr_left
    intro j _
    rw [List.length_map, length_filter_gt_finRange]
    omega
  rw [hmap]
  have hsum : ((List.finRange (n + 1)).map fun j : Fin (n + 1) => n - j.val).sum =
      ∑ j : Fin (n + 1), (n + 1 - 1 - j.val) := by
    rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    omega
  rw [hsum, sum_sub_range (n + 1)]

/-- `2 * (phpHoleCNF n i).length = n * (n + 1)` (`Θ(n²)` per hole, `main.tex:344`). -/
theorem two_mul_length_phpHoleCNF (n : ℕ) (i : Fin n) :
    2 * (phpHoleCNF n i).length = n * (n + 1) := by
  rw [length_phpHoleCNF, Nat.choose_two_right]
  have heven : 2 ∣ (n + 1) * n := Nat.even_mul_pred_self (n + 1) |>.two_dvd
  have h := Nat.mul_div_cancel' heven
  have : n + 1 - 1 = n := by omega
  rw [this]
  linarith

/-- Exact total clause count of `PHPₙ`: `(n + 1) + n * C(n + 1, 2)` (`main.tex:344, 491`). -/
theorem length_phpCNF (n : ℕ) :
    (phpCNF n).length = (n + 1) + n * (n + 1).choose 2 := by
  unfold phpCNF
  rw [List.length_append, List.length_map, List.length_finRange, List.length_flatMap]
  have hmap : ((List.finRange n).map fun i => (phpHoleCNF n i).length) =
      List.replicate n ((n + 1).choose 2) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp [length_phpHoleCNF]
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Exact closed form `2 * (phpCNF n).length = (n + 1) * (n² + 2)` (`Θ(n³)` clauses,
`main.tex:344, 491`). -/
theorem two_mul_length_phpCNF (n : ℕ) :
    2 * (phpCNF n).length = (n + 1) * (n ^ 2 + 2) := by
  rw [length_phpCNF]
  have h2 : 2 * (n + 1).choose 2 = n * (n + 1) := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ (n + 1) * n := (Nat.even_mul_pred_self (n + 1)).two_dvd
    have h := Nat.mul_div_cancel' heven
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub]
    linarith
  have hmul : 2 * (n * (n + 1).choose 2) = n * (n * (n + 1)) := by
    calc 2 * (n * (n + 1).choose 2) = n * (2 * (n + 1).choose 2) := by ring
      _ = n * (n * (n + 1)) := by rw [h2]
  linarith [hmul, show 2 * (n + 1) + n * (n * (n + 1)) = (n + 1) * (n ^ 2 + 2) by ring]

/-- Exact total literal count (CNF size) of `PHPₙ`: `n * (n + 1)²` (`Θ(n³)`, `main.tex:344`). -/
theorem length_vars_phpCNF (n : ℕ) :
    (phpCNF n).vars.length = n * (n + 1) ^ 2 := by
  rw [CNF.length_vars]
  unfold phpCNF
  rw [List.map_append, List.sum_append, List.map_map]
  have hpig : ((List.finRange (n + 1)).map (List.length ∘ phpPigeonClause n)).sum =
      (n + 1) * n := by
    have h : (List.finRange (n + 1)).map (List.length ∘ phpPigeonClause n) =
        List.replicate (n + 1) n := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp [phpPigeonClause]
    rw [h, List.sum_replicate, smul_eq_mul]
  have hhole : (((List.finRange n).flatMap (phpHoleCNF n)).map List.length).sum =
      n * (n * (n + 1)) := by
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten]
    have hinner : ∀ i : Fin n, ((phpHoleCNF n i).map List.length).sum = n * (n + 1) := by
      intro i
      have hall2 : ∀ c ∈ phpHoleCNF n i, c.length = 2 := by
        intro c hc
        unfold phpHoleCNF at hc
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hc
        rcases hc with ⟨j, _, k, _, rfl⟩
        rfl
      have hrep : (phpHoleCNF n i).map List.length =
          List.replicate (phpHoleCNF n i).length 2 := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.getElem_map, List.getElem_replicate]
          exact hall2 _ (List.getElem_mem _)
      rw [hrep, List.sum_replicate, smul_eq_mul, mul_comm, two_mul_length_phpHoleCNF]
    have houter : (((List.finRange n).map fun i => (phpHoleCNF n i).map List.length).map
        List.sum) = List.replicate n (n * (n + 1)) := by
      rw [List.map_map]
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply,
          List.getElem_replicate]
        exact hinner ⟨idx, by simpa using h1⟩
    rw [houter, List.sum_replicate, smul_eq_mul]
  rw [hpig, hhole]
  ring

/-- Cubic operation-count bound for running BDD-based bucket elimination on `PHPₙ` under any
variable and bucket orderings. -/
theorem runBucketElim_phpCNF_ops_le (n : ℕ)
    (bddOrder bucketOrder : PHPVar n ≃ Fin (n * (n + 1))) :
    2 * (runBucketElim bddOrder bucketOrder (phpCNF n)).ops ≤
      (n + 1) * (n ^ 2 + 2 * n + 2) := by
  have h1 := runBucketElim_ops_le bddOrder bucketOrder (phpCNF n)
  have h2 := two_mul_length_phpCNF n
  have h3 : 2 * ((phpCNF n).length + n * (n + 1)) = (n + 1) * (n ^ 2 + 2 * n + 2) := by
    linarith [h2, show (n + 1) * (n ^ 2 + 2) + 2 * (n * (n + 1)) =
      (n + 1) * (n ^ 2 + 2 * n + 2) by ring]
  omega

/-! ### Orthogonal variable orderings: pigeon-major and hole-major (`main.tex:358-384`) -/

/-- **Pigeon-major (row-major) variable ordering (`main.tex:359-367, 381-383`)**:
lists `p_{1,1}, p_{1,2}, ..., p_{1,n+1}, p_{2,1}, ..., p_{n,n+1}`, mapping `(i, j)` to
`i * (n + 1) + j`. -/
def pigeonMajorOrder (n : ℕ) : PHPVar n ≃ Fin (n * (n + 1)) :=
  finProdFinEquiv

/-- **Hole-major (column-major) variable ordering (`main.tex:369-378, 381-383`)**:
lists `p_{1,1}, p_{2,1}, ..., p_{n,1}, p_{1,2}, ..., p_{n,n+1}`, mapping `(i, j)` to
`j * n + i`. -/
def holeMajorOrder (n : ℕ) : PHPVar n ≃ Fin (n * (n + 1)) :=
  (Equiv.prodComm (Fin n) (Fin (n + 1))).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm (n + 1) n)))

@[simp] theorem pigeonMajorOrder_apply_val (n : ℕ) (p : PHPVar n) :
    (pigeonMajorOrder n p : ℕ) = p.1.val * (n + 1) + p.2.val := by
  simp only [pigeonMajorOrder, finProdFinEquiv, Equiv.coe_fn_mk]
  ring

@[simp] theorem holeMajorOrder_apply_val (n : ℕ) (p : PHPVar n) :
    (holeMajorOrder n p : ℕ) = p.2.val * n + p.1.val := by
  rcases p with ⟨i, j⟩
  simp only [holeMajorOrder, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    finCongr_apply, Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]
  ring

/-- Lexicographic characterization of the pigeon-major (row-major) ordering. -/
theorem pigeonMajorOrder_lt_iff (n : ℕ) (p q : PHPVar n) :
    pigeonMajorOrder n p < pigeonMajorOrder n q ↔
      p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  rw [Fin.lt_def, pigeonMajorOrder_apply_val, pigeonMajorOrder_apply_val]
  have hp2 : p.2.val < n + 1 := p.2.isLt
  have hq2 : q.2.val < n + 1 := q.2.isLt
  constructor
  · intro hlt
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact Or.inl h
    · rw [h] at hlt
      exact Or.inr ⟨h, by rw [Fin.lt_def]; omega⟩
    · have hge : q.1.val + 1 ≤ p.1.val := h
      have : (q.1.val + 1) * (n + 1) ≤ p.1.val * (n + 1) := Nat.mul_le_mul_right _ hge
      nlinarith
  · rintro (h | ⟨heq, hlt⟩)
    · have hle : p.1.val + 1 ≤ q.1.val := h
      have : (p.1.val + 1) * (n + 1) ≤ q.1.val * (n + 1) := Nat.mul_le_mul_right _ hle
      nlinarith
    · rw [heq]
      have : p.2.val < q.2.val := hlt
      omega

/-- Lexicographic characterization of the hole-major (column-major) ordering. -/
theorem holeMajorOrder_lt_iff (n : ℕ) (p q : PHPVar n) :
    holeMajorOrder n p < holeMajorOrder n q ↔
      p.2 < q.2 ∨ (p.2 = q.2 ∧ p.1 < q.1) := by
  rw [Fin.lt_def, holeMajorOrder_apply_val, holeMajorOrder_apply_val]
  have hp1 : p.1.val < n := p.1.isLt
  have hq1 : q.1.val < n := q.1.isLt
  constructor
  · intro hlt
    rcases lt_trichotomy p.2 q.2 with h | h | h
    · exact Or.inl h
    · rw [h] at hlt
      exact Or.inr ⟨h, by rw [Fin.lt_def]; omega⟩
    · have hge : q.2.val + 1 ≤ p.2.val := h
      have : (q.2.val + 1) * n ≤ p.2.val * n := Nat.mul_le_mul_right _ hge
      nlinarith
  · rintro (h | ⟨heq, hlt⟩)
    · have hle : p.2.val + 1 ≤ q.2.val := h
      have : (p.2.val + 1) * n ≤ q.2.val * n := Nat.mul_le_mul_right _ hle
      nlinarith
    · rw [heq]
      have : p.1.val < q.1.val := hlt
      omega

/-- **Orthogonality (row-major vs column-major transpose, `main.tex:380-384`)**:
`holeMajorOrder n` is the transpose of row-major indexing on the `n × (n + 1)` variable
matrix. -/
theorem holeMajorOrder_eq_transpose (n : ℕ) (p : PHPVar n) :
    (holeMajorOrder n p : ℕ) = (finProdFinEquiv (p.2, p.1) : ℕ) := by
  simp [holeMajorOrder]

/-- Verification of the displayed `n = 2` pigeon-major sequence
`p_{1,1}, p_{1,2}, p_{1,3}, p_{2,1}, p_{2,2}, p_{2,3}` (`main.tex:366`). -/
theorem pigeonMajorOrder_two_seq :
    (List.finRange 6).map (pigeonMajorOrder 2).symm =
      [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)] := by
  decide

/-- Verification of the displayed `n = 2` hole-major sequence
`p_{1,1}, p_{2,1}, p_{1,2}, p_{2,2}, p_{1,3}, p_{2,3}` (`main.tex:377`). -/
theorem holeMajorOrder_two_seq :
    (List.finRange 6).map (holeMajorOrder 2).symm =
      [(0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (1, 2)] := by
  decide

/-! ### Running example `n = 2` and displayed `Hole₂` repetition note (`main.tex:326-356`) -/

/-- Exact clause count of the `n = 2` running example: 3 pigeon clauses and 6 hole clauses. -/
theorem phpCNF_two_length : (phpCNF 2).length = 9 := by
  rw [length_phpCNF]
  decide

/-- The literal displayed `n = 2` CNF formula at `main.tex:329-331, 348-354`, where `Hole₂`
typographically repeats `(¬p_{2,1} ∨ ¬p_{2,2})` three times rather than covering pairs
`(1, 2), (1, 3), (2, 3)`. -/
def phpCNF2Typo : CNF (PHPVar 2) :=
  [ phpPigeonClause 2 0, phpPigeonClause 2 1, phpPigeonClause 2 2,
    phpHoleClause 2 0 0 1, phpHoleClause 2 0 0 2, phpHoleClause 2 0 1 2,
    phpHoleClause 2 1 0 1, phpHoleClause 2 1 0 1, phpHoleClause 2 1 0 1 ]

/-- **Formalization note witness (`main.tex:352-354`)**: the literal displayed `n = 2` formula
with repeated `Hole₂` clauses is satisfiable (placing pigeon 1 in hole 1, and both pigeons 2
and 3 in hole 2), whereas the general formula `phpCNF 2` (`main.tex:342`) is unsatisfiable. -/
theorem satisfiable_phpCNF2Typo : phpCNF2Typo.Satisfiable := by
  refine ⟨fun p =>
    (p.1 == (0 : Fin 2) && p.2 == (0 : Fin 3)) ||
    (p.1 == (1 : Fin 2) && (p.2 == (1 : Fin 3) || p.2 == (2 : Fin 3))), ?_⟩
  decide

end Papers.arxiv_2306_10337

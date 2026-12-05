module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Rebola-Pardo, "Even shorter proofs
   without new variables", arXiv:2307.12098, https://arxiv.org/abs/2307.12098. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12098.WSR
public import CslibFrontier.Logics.Propositional.Pigeonhole
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Prod

/-!
# A Shorter `O(n²)` WSR Refutation of the Pigeonhole Problem

This module formalizes Section 5.1 (`ssc:php`) and Figure 3 (`fig:php`) of Adrián Rebola-Pardo,
*Even shorter proofs without new variables* (`arXiv:2307.12098`, `main.tex:878-966`),
connecting `Πₙ` to upstream `Cslib.Logic.PL.CNF.pigeonhole`.

## Main definitions

* `Papers.arxiv_2307_12098.phpH`, `phpP`, `phpL`, `phpR`: the clauses `H_{in}`, `P_{ijk}`,
  `L_{ijn}`, `R_{in}` over variables `p_{ij}` indexed by `ℕ × ℕ` (`main.tex:893-898`).
* `Papers.arxiv_2307_12098.phpFormula`: the pigeonhole formula `Πₙ` (`main.tex:903-905`).
* `Papers.arxiv_2307_12098.phpSwap`: the pigeon-swap atomic substitution `σ_{in}`
  (`main.tex:923`).
* `Papers.arxiv_2307_12098.phpStage` and `phpRefutation`: the `O(n²)` WSR refutation `πₙ`
  of `Πₙ` (Figure 3, `main.tex:950-966`, with `R_{(n-1)n}` in the final deletion of stage `n`).

## Main results

* `Papers.arxiv_2307_12098.phpFormula_satisfiable_iff_cslib`: exact satisfiability bridge
  to `Cslib.Logic.PL.CNF.pigeonhole n (n - 1)`.
* `Papers.arxiv_2307_12098.not_isSR_phpR`: `R_{in}` is never an SR clause upon `σ_{in}`
  (`main.tex:941`).
* `Papers.arxiv_2307_12098.isWSR_phpR`: `R_{in}` is a WSR clause over
  `Πₙ ∪ {R_{1n}, …, R_{(i-1)n}}` upon `σ_{in}` modulo `∅` (`main.tex:942-946`).
* `Papers.arxiv_2307_12098.isRUP_phpH_pred`: `H_{i(n-1)}` is RUP from `H_{in}` and `R_{in}`
  (`main.tex:930`).
* `Papers.arxiv_2307_12098.phpRefutation_valid`, `phpRefutation_isRefutation`,
  `phpRefutation_length`, `not_satisfiable_phpFormula`: for every `n ≥ 1`, `πₙ` is a valid WSR
  refutation of `Πₙ` deriving `Π₁ = {∅}` in exactly `n * (n - 1)` instructions (`O(n²)`).
* `Papers.arxiv_2307_12098.php_literal_line963_not_subset`: witness for the `R_{1n}` vs.
  `R_{(n-1)n}` typo at `main.tex:963` for `n = 3`.
-/

public section

namespace Papers.arxiv_2307_12098

open Cslib.Logic.PL

/-! ### Pigeonhole Clauses and Formula `Πₙ` (`main.tex:892-905`) -/

/-- Pigeon clause `H_{in} = [p_{ij} | 1 ≤ j < n]` (`main.tex:894`). -/
@[expose] def phpH (i n : ℕ) : Clause (ℕ × ℕ) where
  lits := (Finset.Ico 1 n).image fun j => ((i, j), true)
  notTaut := by
    intro l hl hneg
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨j₂, _, h2⟩ := Finset.mem_image.mp hneg
    simp [Std.Sat.Literal.negate] at h2

/-- Hole clause `P_{ijk} = [p̄_{ik} p̄_{jk}]` (`main.tex:895`). -/
@[expose] def phpP (i j k : ℕ) : Clause (ℕ × ℕ) where
  lits := {((i, k), false), ((j, k), false)}
  notTaut := by
    intro l hl hneg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl hneg
    rcases hl with rfl | rfl <;>
      rcases hneg with h | h <;>
      simp [Std.Sat.Literal.negate] at h

/-- Auxiliary PR lemma clause `L_{ijn} = [p̄_{i(n-1)} p̄_{nj}]` (`main.tex:896`). -/
@[expose] def phpL (i j n : ℕ) : Clause (ℕ × ℕ) where
  lits := {((i, n - 1), false), ((n, j), false)}
  notTaut := by
    intro l hl hneg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl hneg
    rcases hl with rfl | rfl <;>
      rcases hneg with h | h <;>
      simp [Std.Sat.Literal.negate] at h

/-- Unit clause `R_{in} = [p̄_{i(n-1)}]` forbidding pigeon `i` from hole `n - 1`
(`main.tex:897`). -/
@[expose] def phpR (i n : ℕ) : Clause (ℕ × ℕ) :=
  Clause.singleton ((i, n - 1), false)

theorem mem_phpH_iff {i n : ℕ} {l : Literal (ℕ × ℕ)} :
    l ∈ phpH i n ↔ ∃ j, 1 ≤ j ∧ j < n ∧ l = ((i, j), true) := by
  change l ∈ (Finset.Ico 1 n).image (fun j => ((i, j), true)) ↔ _
  simp only [Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; exact ⟨j, h1, h2, rfl⟩
  · rintro ⟨j, h1, h2, rfl⟩; exact ⟨j, ⟨h1, h2⟩, rfl⟩

theorem mem_phpP_iff {i j k : ℕ} {l : Literal (ℕ × ℕ)} :
    l ∈ phpP i j k ↔ l = ((i, k), false) ∨ l = ((j, k), false) := by
  change l ∈ ({((i, k), false), ((j, k), false)} : Finset (Literal (ℕ × ℕ))) ↔ _
  simp

theorem phpP_comm (i j k : ℕ) : phpP i j k = phpP j i k := by
  ext l
  change l ∈ phpP i j k ↔ l ∈ phpP j i k
  rw [mem_phpP_iff, mem_phpP_iff, or_comm]

theorem phpH_one (i : ℕ) : phpH i 1 = ∅ := by
  ext l
  change l ∈ phpH i 1 ↔ l ∈ (∅ : Clause (ℕ × ℕ))
  rw [mem_phpH_iff]
  simp

/-- The pigeon clauses `{H_{in} | 1 ≤ i ≤ n}`. -/
@[expose] def phpHClauses (n : ℕ) : CNFFormula (ℕ × ℕ) :=
  (Finset.Icc 1 n).image fun i => phpH i n

/-- The hole clauses `{P_{ijk} | 1 ≤ i < j ≤ n, 1 ≤ k < n}`. -/
@[expose] def phpPClauses (n : ℕ) : CNFFormula (ℕ × ℕ) :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n) ×ˢ Finset.Ico 1 n).biUnion fun t =>
    if t.1.1 < t.1.2 then {phpP t.1.1 t.1.2 t.2} else ∅

/-- The pigeonhole CNF formula `Πₙ` for `n` pigeons and `n - 1` holes (`main.tex:903-905`). -/
@[expose] def phpFormula (n : ℕ) : CNFFormula (ℕ × ℕ) :=
  phpHClauses n ∪ phpPClauses n

theorem mem_phpHClauses_iff {n : ℕ} {D : Clause (ℕ × ℕ)} :
    D ∈ phpHClauses n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ D = phpH i n := by
  simp only [phpHClauses, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; exact ⟨i, h1, h2, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩; exact ⟨i, ⟨h1, h2⟩, rfl⟩

theorem mem_phpPClauses_iff {n : ℕ} {D : Clause (ℕ × ℕ)} :
    D ∈ phpPClauses n ↔
      ∃ i j k, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ 1 ≤ k ∧ k < n ∧ D = phpP i j k := by
  simp only [phpPClauses, Finset.mem_biUnion, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨⟨i, j⟩, k⟩, ⟨⟨⟨hi1, _⟩, ⟨_, hjn⟩⟩, ⟨hk1, hkn⟩⟩, hD⟩
    by_cases hij : i < j
    · rw [ite_eq_left hij, Finset.mem_singleton] at hD
      exact ⟨i, j, k, hi1, hij, hjn, hk1, hkn, hD⟩
    · rw [ite_eq_right hij] at hD
      exact (Finset.notMem_empty D hD).elim
  · rintro ⟨i, j, k, hi1, hij, hjn, hk1, hkn, rfl⟩
    exact ⟨((i, j), k), ⟨⟨⟨hi1, hij.le.trans hjn⟩, ⟨hi1.trans hij.le, hjn⟩⟩, ⟨hk1, hkn⟩⟩,
      by rw [ite_eq_left hij]; exact Finset.mem_singleton_self _⟩

theorem mem_phpFormula_iff {n : ℕ} {D : Clause (ℕ × ℕ)} :
    D ∈ phpFormula n ↔
      (∃ i, 1 ≤ i ∧ i ≤ n ∧ D = phpH i n) ∨
      (∃ i j k, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ 1 ≤ k ∧ k < n ∧ D = phpP i j k) := by
  simp only [phpFormula, Finset.mem_union, mem_phpHClauses_iff, mem_phpPClauses_iff]

/-- `Π₁ = {∅}` contains the empty clause (`main.tex:948`). -/
theorem phpFormula_one : phpFormula 1 = {∅} := by
  ext D
  rw [mem_phpFormula_iff, Finset.mem_singleton]
  constructor
  · rintro (⟨i, hi1, hi2, rfl⟩ | ⟨i, j, k, _, _, _, hk1, hk2, _⟩)
    · have : i = 1 := by omega
      subst this
      exact phpH_one 1
    · omega
  · rintro rfl
    exact Or.inl ⟨1, le_rfl, le_rfl, (phpH_one 1).symm⟩

theorem empty_mem_phpFormula_one : (∅ : Clause (ℕ × ℕ)) ∈ phpFormula 1 := by
  rw [phpFormula_one]
  exact Finset.mem_singleton_self ∅

/-- Exact satisfiability bridge between `phpFormula n` (`Πₙ`) and upstream
`Cslib.Logic.PL.CNF.pigeonhole n (n - 1)`. -/
theorem phpFormula_satisfiable_iff_cslib {n : ℕ} (hn : 1 ≤ n) :
    (phpFormula n).Satisfiable ↔ (CNF.pigeonhole n (n - 1)).Satisfiable := by
  constructor
  · rintro ⟨I, hI⟩
    refine ⟨fun p => I (p.1.1 + 1, p.2.1 + 1), (CNF.eval_pigeonhole_eq_true_iff _).mpr ⟨?_, ?_⟩⟩
    · intro i
      have hH : (phpH (i.1 + 1) n).Sat I :=
        hI _ (mem_phpFormula_iff.mpr (Or.inl ⟨i.1 + 1, by omega, by omega, rfl⟩))
      obtain ⟨l, hl, hlI⟩ := hH
      obtain ⟨j, hj1, hjn, rfl⟩ := mem_phpH_iff.mp hl
      refine ⟨⟨j - 1, by omega⟩, ?_⟩
      have hj : j - 1 + 1 = j := by omega
      rw [hj]
      simpa [Literal.eval] using hlI
    · intro i i' j hi hi'
      by_contra hne
      have hlt_or : i.1 < i'.1 ∨ i'.1 < i.1 := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
      rcases hlt_or with hlt | hlt
      · have hP : (phpP (i.1 + 1) (i'.1 + 1) (j.1 + 1)).Sat I :=
          hI _ (mem_phpFormula_iff.mpr (Or.inr
            ⟨i.1 + 1, i'.1 + 1, j.1 + 1, by omega, by omega, by omega, by omega, by omega, rfl⟩))
        obtain ⟨l, hl, hlI⟩ := hP
        rcases mem_phpP_iff.mp hl with rfl | rfl <;> simp [Literal.eval, hi, hi'] at hlI
      · have hP : (phpP (i'.1 + 1) (i.1 + 1) (j.1 + 1)).Sat I :=
          hI _ (mem_phpFormula_iff.mpr (Or.inr
            ⟨i'.1 + 1, i.1 + 1, j.1 + 1, by omega, by omega, by omega, by omega, by omega, rfl⟩))
        obtain ⟨l, hl, hlI⟩ := hP
        rcases mem_phpP_iff.mp hl with rfl | rfl <;> simp [Literal.eval, hi, hi'] at hlI
  · rintro ⟨σ, hσ⟩
    obtain ⟨hp, hh⟩ := (CNF.eval_pigeonhole_eq_true_iff σ).mp hσ
    let I : ℕ × ℕ → Bool := fun v =>
      if h : 1 ≤ v.1 ∧ v.1 ≤ n ∧ 1 ≤ v.2 ∧ v.2 < n then
        σ (⟨v.1 - 1, by omega⟩, ⟨v.2 - 1, by omega⟩)
      else false
    refine ⟨I, fun D hD => ?_⟩
    rcases mem_phpFormula_iff.mp hD with
      ⟨i, hi1, hin, rfl⟩ | ⟨i, j, k, hi1, hij, hjn, hk1, hkn, rfl⟩
    · obtain ⟨j, hj⟩ := hp ⟨i - 1, by omega⟩
      refine ⟨((i, j.1 + 1), true), mem_phpH_iff.mpr ⟨j.1 + 1, by omega, by omega, rfl⟩, ?_⟩
      have hcond : 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j.1 + 1 ∧ j.1 + 1 < n := by omega
      simp only [Literal.eval_eq_true_iff, I, dite_eq_left hcond]
      simpa [Nat.add_sub_cancel] using hj
    · by_cases h1 : I (i, k) = false
      · exact ⟨((i, k), false), mem_phpP_iff.mpr (Or.inl rfl), by simp [Literal.eval, h1]⟩
      · have hiT : I (i, k) = true := by cases h : I (i, k) <;> simp_all
        have hcond1 : 1 ≤ i ∧ i ≤ n ∧ 1 ≤ k ∧ k < n := by omega
        have hcond2 : 1 ≤ j ∧ j ≤ n ∧ 1 ≤ k ∧ k < n := by omega
        have hσ1 : σ (⟨i - 1, by omega⟩, ⟨k - 1, by omega⟩) = true := by
          simpa [I, hcond1] using hiT
        have hσ2 : σ (⟨j - 1, by omega⟩, ⟨k - 1, by omega⟩) = false := by
          by_contra h2
          have h2T : σ (⟨j - 1, by omega⟩, ⟨k - 1, by omega⟩) = true := by
            cases h : σ (⟨j - 1, by omega⟩, ⟨k - 1, by omega⟩) <;> simp_all
          have heq := hh ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ ⟨k - 1, by omega⟩ hσ1 h2T
          have : i - 1 = j - 1 := congrArg Fin.val heq
          omega
        refine ⟨((j, k), false), mem_phpP_iff.mpr (Or.inr rfl), ?_⟩
        simp [Literal.eval, I, hcond2, hσ2]

/-! ### The Pigeon-Swap Substitution `σ_{in}` (`main.tex:923`) -/

/-- Index swap exchanging pigeon `i` and pigeon `n`. -/
@[expose] def swapIdx (i n x : ℕ) : ℕ :=
  if x = i then n else if x = n then i else x

@[simp] theorem swapIdx_self_left (i n : ℕ) : swapIdx i n i = n := by
  simp [swapIdx]

@[simp] theorem swapIdx_self_right (i n : ℕ) : swapIdx i n n = i := by
  by_cases h : n = i
  · subst h; simp [swapIdx]
  · simp [swapIdx, h]

theorem swapIdx_of_ne {i n x : ℕ} (h1 : x ≠ i) (h2 : x ≠ n) : swapIdx i n x = x := by
  simp [swapIdx, h1, h2]

@[simp] theorem swapIdx_involutive (i n x : ℕ) : swapIdx i n (swapIdx i n x) = x := by
  by_cases h1 : x = i
  · subst h1; simp
  · by_cases h2 : x = n
    · subst h2; simp
    · simp [swapIdx, h1, h2]

theorem swapIdx_injective (i n : ℕ) : Function.Injective (swapIdx i n) :=
  Function.Involutive.injective (swapIdx_involutive i n)

theorem swapIdx_mem_Icc {i n x : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    1 ≤ swapIdx i n x ∧ swapIdx i n x ≤ n := by
  by_cases h1 : x = i
  · subst h1; simp [hi1.trans hin]
  · by_cases h2 : x = n
    · subst h2; simp [hi1, hin]
    · rw [swapIdx_of_ne h1 h2]; exact ⟨hx1, hxn⟩

/-- Variable permutation underlying `σ_{in}`: swaps `(i, j)` with `(n, j)` for `1 ≤ j < n`
(`main.tex:923`). -/
@[expose] def phpSwapVar (i n : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  if 1 ≤ v.2 ∧ v.2 < n then (swapIdx i n v.1, v.2) else v

theorem phpSwapVar_involutive (i n : ℕ) (v : ℕ × ℕ) :
    phpSwapVar i n (phpSwapVar i n v) = v := by
  unfold phpSwapVar
  by_cases h : 1 ≤ v.2 ∧ v.2 < n
  · simp [h]
  · simp [h]

theorem phpSwapVar_injective (i n : ℕ) : Function.Injective (phpSwapVar i n) :=
  Function.Involutive.injective (phpSwapVar_involutive i n)

/-- The atomic substitution `σ_{in} = {p_{ij} ↦ p_{nj}, p_{nj} ↦ p_{ij} | 1 ≤ j < n}`
(`main.tex:923`). -/
@[expose] def phpSwap (i n : ℕ) : AtomicSubst (ℕ × ℕ) :=
  AtomicSubst.ofFinmap (fun v => .lit (phpSwapVar i n v, true)) <| by
    refine (({i, n} : Finset ℕ) ×ˢ Finset.Ico 1 n).finite_toSet.subset ?_
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Ico]
    by_cases h : 1 ≤ v.2 ∧ v.2 < n
    · refine ⟨?_, h⟩
      by_contra hnot
      push Not at hnot
      exact hv (by simp [phpSwapVar, h, swapIdx_of_ne hnot.1 hnot.2])
    · exact (hv (by simp [phpSwapVar, h])).elim

@[simp] theorem phpSwap_lit (i n : ℕ) (v : ℕ × ℕ) (b : Bool) :
    phpSwap i n (.lit (v, b)) = .lit (phpSwapVar i n v, b) := by
  cases b <;> rfl

/-- `σ_{in}` is a literal bijection, hence never trivializes any non-tautological clause. -/
theorem not_trivializes_phpSwap (i n : ℕ) (D : Clause (ℕ × ℕ)) :
    ¬ (phpSwap i n).Trivializes D := by
  rintro (⟨⟨v, b⟩, _, htop⟩ | ⟨⟨v₁, b₁⟩, h1, ⟨v₂, b₂⟩, h2, hcomp⟩)
  · simp at htop
  · simp only [phpSwap_lit, Atom.comp_lit, Std.Sat.Literal.negate, Atom.lit.injEq,
      Prod.mk.injEq] at hcomp
    have hv : v₁ = v₂ := phpSwapVar_injective i n hcomp.1
    subst hv
    have hb : b₁ = !b₂ := hcomp.2
    subst hb
    exact D.notTaut (v₁, b₂) h2 h1

/-- Membership in `D|_{σ_{in}}`. -/
theorem mem_reduct_phpSwap_iff (i n : ℕ) (D : Clause (ℕ × ℕ)) (m : Literal (ℕ × ℕ)) :
    m ∈ D.reduct (phpSwap i n) (not_trivializes_phpSwap i n D) ↔
      (phpSwapVar i n m.1, m.2) ∈ D := by
  rw [Clause.mem_reduct_iff]
  constructor
  · rintro ⟨⟨v, b⟩, hD, hσ⟩
    simp only [phpSwap_lit, Atom.lit.injEq] at hσ
    rcases m with ⟨u, c⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hσ
    simpa [phpSwapVar_involutive] using hD
  · intro hD
    exact ⟨(phpSwapVar i n m.1, m.2), hD, by simp [phpSwapVar_involutive]⟩

/-- Reduct of `H_{kn}` under `σ_{in}` is `H_{swapIdx i n k, n}`. -/
theorem reduct_phpH_phpSwap {i k n : ℕ} :
    (phpH k n).reduct (phpSwap i n) (not_trivializes_phpSwap i n (phpH k n)) =
      phpH (swapIdx i n k) n := by
  ext ⟨⟨u, j⟩, b⟩
  change ((u, j), b) ∈ (phpH k n).reduct _ _ ↔ ((u, j), b) ∈ phpH (swapIdx i n k) n
  rw [mem_reduct_phpSwap_iff, mem_phpH_iff, mem_phpH_iff]
  constructor
  · rintro ⟨j', hj1, hjn, heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hpair, rfl⟩ := heq
    have hcond : 1 ≤ j ∧ j < n := by
      by_cases hj : 1 ≤ j ∧ j < n
      · exact hj
      · rw [phpSwapVar, ite_eq_right hj] at hpair
        obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
        exact ⟨hj1, hjn⟩
    rw [phpSwapVar, ite_eq_left hcond] at hpair
    obtain ⟨hu, rfl⟩ := Prod.mk.inj hpair
    have hu' : u = swapIdx i n k := by
      have := congrArg (swapIdx i n) hu
      simpa using this
    exact ⟨j, hcond.1, hcond.2, by simp [hu']⟩
  · rintro ⟨j', hj1, hjn, heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
    exact ⟨j, hj1, hjn, by simp [phpSwapVar, hj1, hjn]⟩

/-- Reduct of `P_{abc}` under `σ_{in}` (with `1 ≤ c < n`) is
`P_{swapIdx i n a, swapIdx i n b, c}`. -/
theorem reduct_phpP_phpSwap {i a b c n : ℕ} (hc1 : 1 ≤ c) (hcn : c < n) :
    (phpP a b c).reduct (phpSwap i n) (not_trivializes_phpSwap i n (phpP a b c)) =
      phpP (swapIdx i n a) (swapIdx i n b) c := by
  ext ⟨⟨u, j⟩, pol⟩
  change ((u, j), pol) ∈ (phpP a b c).reduct _ _ ↔
    ((u, j), pol) ∈ phpP (swapIdx i n a) (swapIdx i n b) c
  rw [mem_reduct_phpSwap_iff, mem_phpP_iff, mem_phpP_iff]
  constructor
  · rintro (heq | heq)
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨hpair, rfl⟩ := heq
      have hj : 1 ≤ j ∧ j < n := by
        by_cases h : 1 ≤ j ∧ j < n
        · exact h
        · rw [phpSwapVar, ite_eq_right h] at hpair
          obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
          exact ⟨hc1, hcn⟩
      rw [phpSwapVar, ite_eq_left hj] at hpair
      obtain ⟨hu, rfl⟩ := Prod.mk.inj hpair
      have hu' : u = swapIdx i n a := by
        have := congrArg (swapIdx i n) hu; simpa using this
      exact Or.inl (by simp [hu'])
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨hpair, rfl⟩ := heq
      have hj : 1 ≤ j ∧ j < n := by
        by_cases h : 1 ≤ j ∧ j < n
        · exact h
        · rw [phpSwapVar, ite_eq_right h] at hpair
          obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
          exact ⟨hc1, hcn⟩
      rw [phpSwapVar, ite_eq_left hj] at hpair
      obtain ⟨hu, rfl⟩ := Prod.mk.inj hpair
      have hu' : u = swapIdx i n b := by
        have := congrArg (swapIdx i n) hu; simpa using this
      exact Or.inr (by simp [hu'])
  · rintro (heq | heq)
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact Or.inl (by simp [phpSwapVar, hc1, hcn])
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact Or.inr (by simp [phpSwapVar, hc1, hcn])

/-- Reduct of `R_{jn}` under `σ_{in}` (with `n ≥ 2`) is `R_{swapIdx i n j, n}`. -/
theorem reduct_phpR_phpSwap {i j n : ℕ} (hn : 2 ≤ n) :
    (phpR j n).reduct (phpSwap i n) (not_trivializes_phpSwap i n (phpR j n)) =
      phpR (swapIdx i n j) n := by
  ext ⟨⟨u, h⟩, pol⟩
  change ((u, h), pol) ∈ (phpR j n).reduct _ _ ↔ ((u, h), pol) ∈ phpR (swapIdx i n j) n
  rw [mem_reduct_phpSwap_iff]
  simp only [phpR, Clause.mem_singleton, Prod.mk.injEq]
  have hcond : 1 ≤ n - 1 ∧ n - 1 < n := by omega
  constructor
  · rintro ⟨hpair, rfl⟩
    have hh : 1 ≤ h ∧ h < n := by
      by_cases h' : 1 ≤ h ∧ h < n
      · exact h'
      · rw [phpSwapVar, ite_eq_right h'] at hpair
        obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
        exact hcond
    rw [phpSwapVar, ite_eq_left hh] at hpair
    obtain ⟨hu, rfl⟩ := Prod.mk.inj hpair
    have hu' : u = swapIdx i n j := by
      have := congrArg (swapIdx i n) hu; simpa using this
    exact ⟨⟨hu', rfl⟩, rfl⟩
  · rintro ⟨⟨rfl, rfl⟩, rfl⟩
    simp [phpSwapVar, hcond]

/-! ### Key Step Lemmas (`main.tex:930-946`) -/

/-- **Non-SR property of `R_{in}` (`main.tex:941`)**:
For any formula `F`, `R_{in}` is never an SR clause over `F` upon `σ_{in}`, because `σ_{in}`
does not trivialize `R_{in}`. -/
theorem not_isSR_phpR (F : CNFFormula (ℕ × ℕ)) (i n : ℕ) :
    ¬ IsSR F (phpR i n) (phpSwap i n) :=
  fun h => not_trivializes_phpSwap i n (phpR i n) h.1

/-- **WSR validity of `R_{in}` (`main.tex:931-946`)**:
For `2 ≤ n` and `1 ≤ i < n`, `R_{in}` is a WSR clause over
`F = Πₙ ∪ {R_{1n}, …, R_{(i-1)n}}` upon `σ_{in}` modulo `∅`. -/
theorem isWSR_phpR {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i < n) :
    IsWSR (phpFormula n ∪ (Finset.Ico 1 i).image (fun j => phpR j n))
      (phpR i n) (phpSwap i n) ∅ := by
  set F := phpFormula n ∪ (Finset.Ico 1 i).image (fun j => phpR j n)
  refine ⟨Finset.empty_subset F, fun D hD hnt hcomp => ?_⟩
  rcases Finset.mem_insert.mp hD with rfl | hDF
  · -- Case `D = C = R_{in}`: `C ∨ C|_{σ_{in}} = P_{i, n, n-1} ∈ Πₙ ⊆ F` (`main.tex:944-946`)
    have hPmem : phpP i n (n - 1) ∈ F :=
      Finset.mem_union_left _ (mem_phpFormula_iff.mpr (Or.inr
        ⟨i, n, n - 1, hi1, hin, le_rfl, by omega, by omega, rfl⟩))
    have hred : (phpR i n).reduct (phpSwap i n) hnt = phpR n n := by
      have h := reduct_phpR_phpSwap (i := i) (j := i) (n := n) hn
      simpa using h
    refine .subsumed hPmem fun m hm => ?_
    change m ∈ (phpR i n).union _ hcomp
    rw [Clause.mem_union, hred]
    rcases mem_phpP_iff.mp hm with rfl | rfl
    · exact Or.inl (Clause.mem_singleton.mpr rfl)
    · exact Or.inr (Clause.mem_singleton.mpr rfl)
  · have hDinF : D ∈ F := (Finset.mem_sdiff.mp hDF).1
    -- Every `D ∈ F` satisfies `D|_{σ_{in}} ∈ F`, hence `C ∨ D|_{σ_{in}}` is subsumed by it.
    have hredMem : D.reduct (phpSwap i n) hnt ∈ F := by
      rcases Finset.mem_union.mp hDinF with hPi | hRs
      · refine Finset.mem_union_left _ ?_
        rcases mem_phpFormula_iff.mp hPi with
          ⟨k, hk1, hkn, rfl⟩ | ⟨a, b, c, ha1, hab, hbn, hc1, hcn, rfl⟩
        · rw [reduct_phpH_phpSwap]
          have hidx := swapIdx_mem_Icc hi1 hin.le hk1 hkn
          exact mem_phpFormula_iff.mpr (Or.inl ⟨swapIdx i n k, hidx.1, hidx.2, rfl⟩)
        · rw [reduct_phpP_phpSwap hc1 hcn]
          have ha' := swapIdx_mem_Icc hi1 hin.le ha1 (hab.le.trans hbn)
          have hb' := swapIdx_mem_Icc hi1 hin.le (ha1.trans hab.le) hbn
          have hne : swapIdx i n a ≠ swapIdx i n b :=
            fun h => hab.ne (swapIdx_injective i n h)
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · exact mem_phpFormula_iff.mpr
              (Or.inr ⟨swapIdx i n a, swapIdx i n b, c, ha'.1, hlt, hb'.2, hc1, hcn, rfl⟩)
          · rw [phpP_comm]
            exact mem_phpFormula_iff.mpr
              (Or.inr ⟨swapIdx i n b, swapIdx i n a, c, hb'.1, hlt, ha'.2, hc1, hcn, rfl⟩)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hRs
        rw [Finset.mem_Ico] at hj
        rw [reduct_phpR_phpSwap hn, swapIdx_of_ne (by omega) (by omega)]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr hj, rfl⟩)
    exact .subsumed hredMem (Clause.subset_union_right _ _ hcomp)

/-- **RUP validity of `H_{i(n-1)}` (`main.tex:930`)**:
If `H_{in} ∈ F` and `R_{in} ∈ F` (with `2 ≤ n`), then `H_{i(n-1)}` is a RUP clause over `F`. -/
theorem isRUP_phpH_pred {F : CNFFormula (ℕ × ℕ)} {i n : ℕ} (hn : 2 ≤ n)
    (hH : phpH i n ∈ F) (hR : phpR i n ∈ F) :
    IsRUP F (phpH i (n - 1)) := by
  let l : Literal (ℕ × ℕ) := ((i, n - 1), true)
  have hnlR : Std.Sat.Literal.negate l ∈ phpR i n := Clause.mem_singleton.mpr rfl
  have hlnotH : l ∉ phpH i (n - 1) := by
    rw [mem_phpH_iff]; rintro ⟨j, _, hjlt, heq⟩; simp [l] at heq; omega
  have hnlnotH : Std.Sat.Literal.negate l ∉ phpH i (n - 1) := by
    rw [mem_phpH_iff]; rintro ⟨j, _, _, heq⟩; simp [l, Std.Sat.Literal.negate] at heq
  have hrest : (phpR i n).erase (Std.Sat.Literal.negate l) ⊆ phpH i (n - 1) := by
    intro m hm
    obtain ⟨hne, hmem⟩ := Clause.mem_erase.mp hm
    exact absurd (Clause.mem_singleton.mp hmem) hne
  refine .unitProp l hR hnlR hlnotH hnlnotH hrest (.subsumed hH fun m hm => ?_)
  obtain ⟨j, hj1, hjn, rfl⟩ := mem_phpH_iff.mp hm
  change ((i, j), true) ∈ (phpH i (n - 1)).insert l hnlnotH
  rw [Clause.mem_insert, mem_phpH_iff]
  by_cases hjeq : j = n - 1
  · exact Or.inl (by simp [l, hjeq])
  · exact Or.inr ⟨j, hj1, by omega, rfl⟩

/-- Auxiliary result (`main.tex:917-918`): `R_{in}` is RUP over
`Πₙ ∪ {L_{ijn} | 1 ≤ j < n - 1}` (the final RUP step of Heule–Kiesl–Biere's DPR proof). -/
theorem isRUP_phpR_of_phpL {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i < n) :
    IsRUP (phpFormula n ∪ (Finset.Ico 1 (n - 1)).image (fun j => phpL i j n)) (phpR i n) := by
  set F := phpFormula n ∪ (Finset.Ico 1 (n - 1)).image (fun j => phpL i j n)
  -- Build by induction on `k` (from `n - 1` down to `1`) adding `((n, j), true)` for `j < n`.
  have haux : ∀ (k : ℕ), k ≤ n - 1 →
      ∀ (C : Clause (ℕ × ℕ)),
        ((i, n - 1), false) ∈ C →
        (∀ j, 1 ≤ j → j < k → ((n, j), true) ∈ C) →
        (∀ j, k ≤ j → j < n → ((n, j), false) ∉ C) →
        IsRUP F C := by
    intro k hk
    -- Reverse induction on `n - k`
    induction hd : (n - k) generalizing k with
    | zero => omega
    | succ d ih =>
      intro C hiC hlt hge
      by_cases hkn : k = n - 1
      · -- Add `((n, n - 1), true)` using `P_{i, n, n-1}`, then subsumed by `H_{nn}`!
        let l : Literal (ℕ × ℕ) := ((n, n - 1), true)
        by_cases hlC : l ∈ C
        · have hHnn : phpH n n ∈ F :=
            Finset.mem_union_left _ (mem_phpFormula_iff.mpr (Or.inl ⟨n, by omega, le_rfl, rfl⟩))
          refine .subsumed hHnn fun m hm => ?_
          obtain ⟨j, hj1, hjn, rfl⟩ := mem_phpH_iff.mp hm
          by_cases hj : j = n - 1
          · exact hj ▸ hlC
          · exact hlt j hj1 (by omega)
        · have hnlC : Std.Sat.Literal.negate l ∉ C := hge (n - 1) (by omega) (by omega)
          have hPmem : phpP i n (n - 1) ∈ F :=
            Finset.mem_union_left _ (mem_phpFormula_iff.mpr (Or.inr
              ⟨i, n, n - 1, hi1, hin, le_rfl, by omega, by omega, rfl⟩))
          refine .unitProp l hPmem (mem_phpP_iff.mpr (Or.inr rfl)) hlC hnlC ?_ ?_
          · intro m hm
            obtain ⟨hne, hmem⟩ := Clause.mem_erase.mp hm
            rcases mem_phpP_iff.mp hmem with rfl | rfl
            · exact hiC
            · exact (hne rfl).elim
          · have hHnn : phpH n n ∈ F :=
              Finset.mem_union_left _ (mem_phpFormula_iff.mpr (Or.inl ⟨n, by omega, le_rfl, rfl⟩))
            refine .subsumed hHnn fun m hm => ?_
            obtain ⟨j, hj1, hjn, rfl⟩ := mem_phpH_iff.mp hm
            change ((n, j), true) ∈ C.insert l hnlC
            rw [Clause.mem_insert]
            by_cases hj : j = n - 1
            · exact Or.inl (by simp [l, hj])
            · exact Or.inr (hlt j hj1 (by omega))
      · -- Case `k < n - 1`: jump `k = 0` to `1`, or propagate `((n, k), true)` via `L_{i,k,n}`.
        by_cases hk0 : k = 0
        · subst hk0
          exact ih 1 (by omega) (by omega) C hiC (fun _ h1 h2 => by omega)
            (fun j hj1 hj2 => hge j (by omega) hj2)
        · let l : Literal (ℕ × ℕ) := ((n, k), true)
          have hLmem : phpL i k n ∈ F :=
            Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩)
          by_cases hlC : l ∈ C
          · refine ih (k + 1) (by omega) (by omega) C hiC (fun j hj1 hjk => ?_)
              (fun j hj1 hj2 => hge j (by omega) hj2)
            by_cases hjeq : j = k
            · exact hjeq ▸ hlC
            · exact hlt j hj1 (by omega)
          · have hnlC : Std.Sat.Literal.negate l ∉ C := hge k le_rfl (by omega)
            refine .unitProp l hLmem
              (Clause.mem_iff.mpr (by simp [phpL, l, Std.Sat.Literal.negate])) hlC hnlC ?_ ?_
            · intro m hm
              obtain ⟨hne, hmem⟩ := Clause.mem_erase.mp hm
              change m ∈ ({((i, n - 1), false), ((n, k), false)} : Finset _) at hmem
              rcases Finset.mem_insert.mp hmem with rfl | hmem'
              · exact hiC
              · exact absurd (Finset.mem_singleton.mp hmem') hne
            · refine ih (k + 1) (by omega) (by omega) (C.insert l hnlC)
                (Finset.mem_insert_of_mem hiC) (fun j hj1 hjk => ?_) (fun j hj1 hj2 hmem => ?_)
              · rw [Clause.mem_insert]
                by_cases hjeq : j = k
                · exact Or.inl (by simp [l, hjeq])
                · exact Or.inr (hlt j hj1 (by omega))
              · rw [Clause.mem_insert] at hmem
                rcases hmem with heq | hmemC
                · simp [l] at heq
                · exact hge j (by omega) hj2 hmemC
  refine haux 1 (by omega) (phpR i n) (Clause.mem_singleton.mpr rfl)
    (fun _ h1 h2 => by omega) (fun j hj1 hjn hmem => ?_)
  have := Clause.mem_singleton.mp hmem
  simp only [Prod.mk.injEq] at this
  omega

/-! ### The `O(n²)` WSR Refutation `πₙ` (Figure 3, `main.tex:950-966`) -/

/-- Phase 1 of stage `n` (`n ≥ 2`): introduce `R_{1n}, …, R_{(n-1)n}` via `σ_{1n}, …, σ_{(n-1)n}`
modulo `∅` (`main.tex:956-959`). -/
@[expose] def phpRSteps (n : ℕ) : List (WSRStep (ℕ × ℕ)) :=
  (List.range (n - 1)).map fun k =>
    ⟨phpR (k + 1) n, phpSwap (k + 1) n, ∅⟩

/-- Phase 2 of stage `n` (`n ≥ 2`): introduce `H_{1(n-1)}, …, H_{(n-1)(n-1)}` upon `id`,
deleting `{R_{in}}` for `i < n - 1` and `{R_{(n-1)n}} ∪ (Πₙ \ Π_{n-1})` at the final step
(`main.tex:960-963`, with the `R_{(n-1)n}` correction at line 963). -/
@[expose] def phpHSteps (n : ℕ) : List (WSRStep (ℕ × ℕ)) :=
  (List.range (n - 1)).map fun k =>
    if k + 1 < n - 1 then
      ⟨phpH (k + 1) (n - 1), AtomicSubst.id, {phpR (k + 1) n}⟩
    else
      ⟨phpH (k + 1) (n - 1), AtomicSubst.id,
        insert (phpR (k + 1) n) (phpFormula n \ phpFormula (n - 1))⟩

/-- One reduction stage `Πₙ ↦ Π_{n-1}` of length `2(n - 1)`. -/
@[expose] def phpStage (n : ℕ) : List (WSRStep (ℕ × ℕ)) :=
  phpRSteps n ++ phpHSteps n

/-- The complete `O(n²)` WSR refutation `πₙ` of `Πₙ` (Figure 3, `main.tex:950-966`):
`π₁ = []` and `π_{n} = phpStage n ++ π_{n-1}` for `n ≥ 2`. -/
@[expose] def phpRefutation : ℕ → List (WSRStep (ℕ × ℕ))
  | 0 => []
  | 1 => []
  | m + 2 => phpStage (m + 2) ++ phpRefutation (m + 1)

@[simp] theorem phpRSteps_length (n : ℕ) : (phpRSteps n).length = n - 1 := by
  simp [phpRSteps]

@[simp] theorem phpHSteps_length (n : ℕ) : (phpHSteps n).length = n - 1 := by
  simp [phpHSteps]

@[simp] theorem phpStage_length (n : ℕ) : (phpStage n).length = 2 * (n - 1) := by
  simp [phpStage]
  omega

/-- **Quadratic length of `πₙ` (`main.tex:948, 951`)**:
For every `n ≥ 1`, `πₙ` has exact length `n * (n - 1) = O(n²)`. -/
theorem phpRefutation_length (n : ℕ) : (phpRefutation n).length = n * (n - 1) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | m + 2 =>
    simp only [phpRefutation, List.length_append, phpStage_length, phpRefutation_length (m + 1),
      Nat.add_sub_cancel]
    calc 2 * (m + 1) + (m + 1) * m = (m + 1) * 2 + (m + 1) * m := by rw [Nat.mul_comm 2]
      _ = (m + 1) * (m + 2) := by rw [← Nat.mul_add, Nat.add_comm 2 m]
      _ = (m + 2) * (m + 1) := Nat.mul_comm _ _

/-- Correctness of Phase 1: `phpRSteps n` is a valid WSR proof from `Πₙ` to
`Πₙ ∪ {R_{1n}, …, R_{(n-1)n}}`. -/
private theorem phpRSteps_valid {n : ℕ} (hn : 2 ≤ n) :
    WSRProof (phpFormula n) (phpRSteps n)
      (phpFormula n ∪ (Finset.Ico 1 n).image (fun j => phpR j n)) := by
  suffices ∀ (k : ℕ), k ≤ n - 1 →
      WSRProof (phpFormula n)
        ((List.range k).map fun j => ⟨phpR (j + 1) n, phpSwap (j + 1) n, ∅⟩)
        (phpFormula n ∪ (Finset.Ico 1 (k + 1)).image (fun j => phpR j n)) by
    have h := this (n - 1) le_rfl
    have heq : n - 1 + 1 = n := by omega
    rwa [heq] at h
  intro k
  induction k with
  | zero =>
    intro _
    simpa using WSRProof.nil (phpFormula n)
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.map_append, List.map_singleton]
    have hvalid : (WSRStep.mk (phpR (k + 1) n) (phpSwap (k + 1) n) ∅).Valid
        (phpFormula n ∪ (Finset.Ico 1 (k + 1)).image (fun j => phpR j n)) :=
      isWSR_phpR hn (by omega) (by omega)
    have happly : (WSRStep.mk (phpR (k + 1) n) (phpSwap (k + 1) n) ∅).apply
        (phpFormula n ∪ (Finset.Ico 1 (k + 1)).image (fun j => phpR j n)) =
        phpFormula n ∪ (Finset.Ico 1 (k + 2)).image (fun j => phpR j n) := by
      simp only [WSRStep.apply_mk, Finset.sdiff_empty]
      ext D
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro (rfl | hPi | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
        · exact Or.inr ⟨k + 1, ⟨by omega, by omega⟩, rfl⟩
        · exact Or.inl hPi
        · exact Or.inr ⟨j, ⟨hj1, by omega⟩, rfl⟩
      · rintro (hPi | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
        · exact Or.inr (Or.inl hPi)
        · by_cases hjeq : j = k + 1
          · exact Or.inl (by rw [hjeq])
          · exact Or.inr (Or.inr ⟨j, ⟨hj1, by omega⟩, rfl⟩)
    exact (ih (by omega)).append (.cons hvalid (happly ▸ .nil _))

/-- Helper: no `phpH` clause equals any `phpR` clause (positive vs. negative polarity). -/
private theorem phpH_ne_phpR (i a b c : ℕ) : phpH i a ≠ phpR b c := by
  intro h
  have hmem : ((b, c - 1), false) ∈ phpH i a := by
    rw [h]; exact Clause.mem_singleton.mpr rfl
  obtain ⟨_, _, _, heq⟩ := mem_phpH_iff.mp hmem
  simp at heq

/-- Helper: `phpR j n` is distinct from `phpR k n` when `j ≠ k`. -/
private theorem phpR_injective {j k n : ℕ} (h : phpR j n = phpR k n) : j = k := by
  have hmem : ((j, n - 1), false) ∈ phpR k n := h ▸ Clause.mem_singleton.mpr rfl
  have heq := Clause.mem_singleton.mp hmem
  simp only [Prod.mk.injEq] at heq
  exact heq.1.1

/-- Helper: `phpFormula n ∩ phpFormula (n - 1) = phpPClauses (n - 1)` when `n ≥ 2`. -/
private theorem mem_phpFormula_inter_pred {n : ℕ} (hn : 2 ≤ n) {D : Clause (ℕ × ℕ)} :
    D ∈ phpFormula n ∧ D ∈ phpFormula (n - 1) ↔ D ∈ phpPClauses (n - 1) := by
  constructor
  · rintro ⟨hDn, hDm⟩
    rcases mem_phpFormula_iff.mp hDm with ⟨i, hi1, him, rfl⟩ | hP
    · exfalso
      rcases mem_phpFormula_iff.mp hDn with ⟨j, hj1, hjn, heq⟩ | ⟨a, b, c, _, _, _, _, _, heq⟩
      · -- `phpH i (n - 1) = phpH j n` is impossible since `((j, n - 1), true) ∈ phpH j n`
        have hmem : ((j, n - 1), true) ∈ phpH i (n - 1) :=
          heq ▸ mem_phpH_iff.mpr ⟨n - 1, by omega, by omega, rfl⟩
        obtain ⟨k, _, hklt, hpair⟩ := mem_phpH_iff.mp hmem
        simp only [Prod.mk.injEq] at hpair
        omega
      · have hmem : ((a, c), false) ∈ phpH i (n - 1) :=
          heq ▸ mem_phpP_iff.mpr (Or.inl rfl)
        obtain ⟨_, _, _, hpair⟩ := mem_phpH_iff.mp hmem
        simp at hpair
    · exact mem_phpPClauses_iff.mpr hP
  · intro hP
    obtain ⟨i, j, k, hi1, hij, hjm, hk1, hkm, rfl⟩ := mem_phpPClauses_iff.mp hP
    exact ⟨mem_phpFormula_iff.mpr (Or.inr ⟨i, j, k, hi1, hij, by omega, hk1, by omega, rfl⟩),
      mem_phpFormula_iff.mpr (Or.inr ⟨i, j, k, hi1, hij, hjm, hk1, hkm, rfl⟩)⟩

/-- Correctness of Phase 2: `phpHSteps n` is a valid WSR proof from
`Πₙ ∪ {R_{1n}, …, R_{(n-1)n}}` to `Π_{n-1}`. -/
private theorem phpHSteps_valid {n : ℕ} (hn : 2 ≤ n) :
    WSRProof (phpFormula n ∪ (Finset.Ico 1 n).image (fun j => phpR j n))
      (phpHSteps n) (phpFormula (n - 1)) := by
  -- First prove the prefix `k ≤ n - 2` transforms `Πₙ ∪ R[1..n)` into
  -- `Πₙ ∪ R[k+1..n) ∪ H_{·,n-1}[1..k+1)`.
  have hprefix : ∀ (k : ℕ), k ≤ n - 2 →
      WSRProof (phpFormula n ∪ (Finset.Ico 1 n).image (fun j => phpR j n))
        ((List.range k).map fun j =>
          if j + 1 < n - 1 then ⟨phpH (j + 1) (n - 1), AtomicSubst.id, {phpR (j + 1) n}⟩
          else ⟨phpH (j + 1) (n - 1), AtomicSubst.id,
            insert (phpR (j + 1) n) (phpFormula n \ phpFormula (n - 1))⟩)
        (phpFormula n ∪ (Finset.Ico (k + 1) n).image (fun j => phpR j n) ∪
          (Finset.Ico 1 (k + 1)).image (fun j => phpH j (n - 1))) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using WSRProof.nil _
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hlt : k + 1 < n - 1 := by omega
      rw [ite_eq_left hlt]
      set Fk := phpFormula n ∪ (Finset.Ico (k + 1) n).image (fun j => phpR j n) ∪
        (Finset.Ico 1 (k + 1)).image (fun j => phpH j (n - 1))
      have hHmem : phpH (k + 1) n ∈ Fk :=
        Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_phpFormula_iff.mpr (Or.inl ⟨k + 1, by omega, by omega, rfl⟩)))
      have hRmem : phpR (k + 1) n ∈ Fk :=
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨k + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩))
      have hvalid : (WSRStep.mk (phpH (k + 1) (n - 1)) AtomicSubst.id {phpR (k + 1) n}).Valid Fk :=
        isWSR_id_of_isRUP (isRUP_phpH_pred hn hHmem hRmem) (Finset.singleton_subset_iff.mpr hRmem)
      have hRnotPi : phpR (k + 1) n ∉ phpFormula n := by
        intro hmem
        rcases mem_phpFormula_iff.mp hmem with ⟨i, _, _, heq⟩ | ⟨a, b, c, _, hab, _, _, _, heq⟩
        · exact phpH_ne_phpR i n (k + 1) n heq.symm
        · have ha : ((a, c), false) ∈ phpR (k + 1) n := heq ▸ mem_phpP_iff.mpr (Or.inl rfl)
          have hb : ((b, c), false) ∈ phpR (k + 1) n := heq ▸ mem_phpP_iff.mpr (Or.inr rfl)
          have ha' := Clause.mem_singleton.mp ha
          have hb' := Clause.mem_singleton.mp hb
          simp only [Prod.mk.injEq] at ha' hb'
          omega
      have happly : (WSRStep.mk (phpH (k + 1) (n - 1)) AtomicSubst.id {phpR (k + 1) n}).apply Fk =
          phpFormula n ∪ (Finset.Ico (k + 2) n).image (fun j => phpR j n) ∪
            (Finset.Ico 1 (k + 2)).image (fun j => phpH j (n - 1)) := by
        simp only [WSRStep.apply_mk, Fk]
        ext D
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union,
          Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro (rfl | ⟨(hPi | ⟨j, ⟨hj1, hj2⟩, rfl⟩) | ⟨j, ⟨hj1, hj2⟩, rfl⟩, hne⟩)
          · exact Or.inr ⟨k + 1, ⟨by omega, by omega⟩, rfl⟩
          · exact Or.inl (Or.inl hPi)
          · have hjne : j ≠ k + 1 := fun h => hne (by rw [h])
            exact Or.inl (Or.inr ⟨j, ⟨by omega, hj2⟩, rfl⟩)
          · exact Or.inr ⟨j, ⟨hj1, by omega⟩, rfl⟩
        · rintro ((hPi | ⟨j, ⟨hj1, hj2⟩, rfl⟩) | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
          · exact Or.inr ⟨Or.inl (Or.inl hPi), fun h => hRnotPi (h ▸ hPi)⟩
          · refine Or.inr ⟨Or.inl (Or.inr ⟨j, ⟨by omega, hj2⟩, rfl⟩), fun h => ?_⟩
            have := phpR_injective h; omega
          · by_cases hjeq : j = k + 1
            · exact Or.inl (by rw [hjeq])
            · refine Or.inr ⟨Or.inr ⟨j, ⟨hj1, by omega⟩, rfl⟩, fun h => ?_⟩
              exact phpH_ne_phpR j (n - 1) (k + 1) n h
      exact (ih (by omega)).append (.cons hvalid (happly ▸ .nil _))
  -- Now append the final step `k = n - 2` (so `k + 1 = n - 1`)!
  have hrange : List.range (n - 1) = List.range (n - 2) ++ [n - 2] := by
    have hr : n - 1 = (n - 2) + 1 := by omega
    rw [hr, List.range_succ]
  rw [phpHSteps, hrange, List.map_append, List.map_singleton]
  have hnotlt : ¬ ((n - 2) + 1 < n - 1) := by omega
  rw [ite_eq_right hnotlt]
  have hprev := hprefix (n - 2) le_rfl
  set Fpre := phpFormula n ∪ (Finset.Ico ((n - 2) + 1) n).image (fun j => phpR j n) ∪
    (Finset.Ico 1 ((n - 2) + 1)).image (fun j => phpH j (n - 1))
  have hkn : (n - 2) + 1 = n - 1 := by omega
  have hHmem : phpH (n - 1) n ∈ Fpre :=
    Finset.mem_union_left _ (Finset.mem_union_left _
      (mem_phpFormula_iff.mpr (Or.inl ⟨n - 1, by omega, by omega, rfl⟩)))
  have hRmem : phpR (n - 1) n ∈ Fpre :=
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨n - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩))
  have hdelSub : insert (phpR ((n - 2) + 1) n) (phpFormula n \ phpFormula (n - 1)) ⊆ Fpre := by
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hDsdiff
    · simpa [hkn] using hRmem
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mp hDsdiff).1)
  have hvalid : (WSRStep.mk (phpH ((n - 2) + 1) (n - 1)) AtomicSubst.id
      (insert (phpR ((n - 2) + 1) n) (phpFormula n \ phpFormula (n - 1)))).Valid Fpre :=
    isWSR_id_of_isRUP (by simpa [hkn] using isRUP_phpH_pred hn hHmem hRmem) hdelSub
  have happly : (WSRStep.mk (phpH ((n - 2) + 1) (n - 1)) AtomicSubst.id
      (insert (phpR ((n - 2) + 1) n) (phpFormula n \ phpFormula (n - 1)))).apply Fpre =
      phpFormula (n - 1) := by
    simp only [WSRStep.apply_mk, hkn, Fpre]
    ext D
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
      Finset.mem_Ico]
    constructor
    · rintro (rfl | ⟨(hPi | ⟨j, ⟨hj1, hj2⟩, rfl⟩) | ⟨j, ⟨hj1, hj2⟩, rfl⟩, hnotDel⟩)
      · exact mem_phpFormula_iff.mpr (Or.inl ⟨n - 1, by omega, le_rfl, rfl⟩)
      · by_contra hnotM
        exact hnotDel (Or.inr ⟨hPi, hnotM⟩)
      · have : j = n - 1 := by omega
        subst this
        exact (hnotDel (Or.inl rfl)).elim
      · exact mem_phpFormula_iff.mpr (Or.inl ⟨j, hj1, by omega, rfl⟩)
    · intro hDm
      rcases mem_phpFormula_iff.mp hDm with ⟨j, hj1, hjm, rfl⟩ | hP
      · by_cases hjeq : j = n - 1
        · exact Or.inl (by rw [hjeq])
        · refine Or.inr ⟨Or.inr ⟨j, ⟨hj1, by omega⟩, rfl⟩, ?_⟩
          rintro (heq | ⟨_, hnotM⟩)
          · exact phpH_ne_phpR j (n - 1) (n - 1) n heq
          · exact hnotM (mem_phpFormula_iff.mpr (Or.inl ⟨j, hj1, hjm, rfl⟩))
      · have hPmem : D ∈ phpPClauses (n - 1) := mem_phpPClauses_iff.mpr hP
        have ⟨hDn, hDm'⟩ := (mem_phpFormula_inter_pred hn).mpr hPmem
        refine Or.inr ⟨Or.inl (Or.inl hDn), ?_⟩
        rintro (rfl | ⟨_, hnotM⟩)
        · obtain ⟨a, b, c, _, hab, _, _, _, heq⟩ := hP
          have ha := Clause.mem_singleton.mp (heq ▸ mem_phpP_iff.mpr (Or.inl rfl))
          have hb := Clause.mem_singleton.mp (heq ▸ mem_phpP_iff.mpr (Or.inr rfl))
          simp only [Prod.mk.injEq] at ha hb
          omega
        · exact hnotM hDm'
  refine hprev.append (.cons hvalid ?_)
  rw [happly]
  exact .nil _

/-- One stage `phpStage n` is a valid WSR proof from `Πₙ` to `Π_{n-1}` for all `n ≥ 2`. -/
theorem phpStage_valid {n : ℕ} (hn : 2 ≤ n) :
    WSRProof (phpFormula n) (phpStage n) (phpFormula (n - 1)) :=
  (phpRSteps_valid hn).append (phpHSteps_valid hn)

/-- **Figure 3 main theorem (`main.tex:947-966`)**:
For every `n ≥ 1`, `phpRefutation n` is a valid WSR proof deriving `Π₁` from `Πₙ`. -/
theorem phpRefutation_valid {n : ℕ} (hn : 1 ≤ n) :
    WSRProof (phpFormula n) (phpRefutation n) (phpFormula 1) := by
  match n with
  | 0 => omega
  | 1 => exact .nil (phpFormula 1)
  | m + 2 =>
    exact (phpStage_valid (n := m + 2) (by omega)).append
      (phpRefutation_valid (n := m + 1) (by omega))

/-- For every `n ≥ 1`, `phpRefutation n` is a valid WSR refutation of `Πₙ` of length
`n * (n - 1)`. -/
theorem phpRefutation_isRefutation {n : ℕ} (hn : 1 ≤ n) :
    WSRRefutation (phpFormula n) (phpRefutation n) ∧
    (phpRefutation n).length = n * (n - 1) :=
  ⟨⟨phpFormula 1, phpRefutation_valid hn, empty_mem_phpFormula_one⟩, phpRefutation_length n⟩

/-- Corollary: `Πₙ` is unsatisfiable for every `n ≥ 1` (proved directly via the `O(n²)` WSR
refutation `πₙ`). -/
theorem not_satisfiable_phpFormula {n : ℕ} (hn : 1 ≤ n) : ¬ (phpFormula n).Satisfiable :=
  not_satisfiable_of_wsrRefutation (phpRefutation_isRefutation hn).1

/-- Compiling witness for the `main.tex:963` typo (`{R_{1n}}` instead of `{R_{(n-1)n}}`):
for `n = 3`, right before the final `H_{2,2}` step, `R_{1,3}` has already been deleted by the
`H_{1,2}` step, so `{R_{1,3}} ∪ (Π₃ \ Π₂)` is not a subset of the accumulated formula
`Π₃ ∪ {R_{2,3}, H_{1,2}}`. -/
theorem php_literal_line963_not_subset :
    let F_before_last : CNFFormula (ℕ × ℕ) :=
      phpFormula 3 ∪ {phpR 2 3} ∪ {phpH 1 2}
    ¬ (insert (phpR 1 3) (phpFormula 3 \ phpFormula 2) ⊆ F_before_last) := by
  intro F_before_last hsub
  have hmem : phpR 1 3 ∈ F_before_last := hsub (Finset.mem_insert_self _ _)
  simp only [F_before_last, Finset.mem_union, Finset.mem_singleton] at hmem
  rcases hmem with (hPi | hR2) | hH1
  · rcases mem_phpFormula_iff.mp hPi with ⟨i, _, _, heq⟩ | ⟨a, b, c, _, hab, _, _, _, heq⟩
    · exact phpH_ne_phpR i 3 1 3 heq.symm
    · have ha := Clause.mem_singleton.mp (heq ▸ mem_phpP_iff.mpr (Or.inl rfl))
      have hb := Clause.mem_singleton.mp (heq ▸ mem_phpP_iff.mpr (Or.inr rfl))
      simp only [Prod.mk.injEq] at ha hb
      omega
  · have := phpR_injective hR2
    omega
  · exact phpH_ne_phpR 1 2 1 3 hH1.symm

end Papers.arxiv_2307_12098

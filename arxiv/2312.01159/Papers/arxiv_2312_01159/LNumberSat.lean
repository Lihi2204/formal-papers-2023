module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Burcu Canakci, Hannah Christenson, Robert
   Fleischman, William Gasarch, Nicole McNabb, and Daniel Smolyak, "On SAT Solvers and Ramsey-type
   Numbers", arXiv:2312.01159 (ramseysat.tex, 2023-12-02), https://arxiv.org/abs/2312.01159.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
public import Mathlib.Logic.Equiv.Fin.Basic
public import «Papers».arxiv_2312_01159.«LNumberUpper»

import Mathlib.Tactic.FinCases

/-!
# SAT Formulation and Computational Bounds on $R_3(L)$ (Section 3 & Theorem 3.1)

This module formalizes Section 3 of *"On SAT Solvers and Ramsey-type Numbers"* (`arXiv:2312.01159`,
`ramseysat.tex`):

1. **CNF / 3-SAT Encoding of $R_c(L)$**: Using canonical Boolean literals
   (`BooleanFunction.Literal`) and CNF satisfiability (`BooleanFunction.IsCNFSatisfiable`), we
   construct the grid-coloring formula `lNumberCnf n c` over `n * n * c` Boolean variables
   indexed by `gridColorEquiv n c : (Fin n × Fin n) × Fin c ≃ Fin (n * n * c)` (one-hot color
   constraints per lattice point together with three-literal monochromatic-$L$ exclusion clauses).
   We prove that every clause of `lNumberCnf n 3` has cardinality at most `3`
   (`lNumberCnf_three_card_le`), so its Boolean indicator belongs to `BooleanFunction.kCNFClass`
   (`lNumberCnf_three_mem_kCNFClass`), and that `lNumberCnf n c` is satisfiable if and only if
   `[n] × [n]` admits an $L$-free $c$-coloring (`lNumberCnf_satisfiable_iff`).
2. **Computational Lower Bounds on $R_3(L)$**: We formalize a verified $20 \times 20$ $L$-free
   $3$-coloring (`lThreeGrid20`, realizing the Figure 1 bound of `ramseysat.tex`) found by the
   parallelized local search regime, yielding $R_3(L) \ge 21$ (`twentyOne_le_lNumber_three`), as
   well as the restricted $14 \times 14$ ($R_3(L) \ge 15$) and $19 \times 19$ ($R_3(L) \ge 20$)
   lower bounds reported for serial DPLL and serial local search.
3. **Theorem 3.1**: Combining $R_3(L) \ge 21$ with Theorem 2.3 ($R_3(L) \le 2593$) yields
   $21 \le R_3(L) \le 2593$ (`lNumber_three_bounds`).

## Main declarations

- `Papers.«arxiv-2312.01159».gridColorEquiv`, `Papers.«arxiv-2312.01159».gridColorVar`:
  canonical bijection `(Fin n × Fin n) × Fin c ≃ Fin (n * n * c)`.
- `Papers.«arxiv-2312.01159».lNumberCnf`, `Papers.«arxiv-2312.01159».lNumberCnf_three_card_le`,
  `Papers.«arxiv-2312.01159».lNumberCnf_three_mem_kCNFClass`,
  `Papers.«arxiv-2312.01159».lNumberCnf_satisfiable_iff`,
  `Papers.«arxiv-2312.01159».lNumber_le_iff_not_lNumberCnf_satisfiable`: 3-CNF encoding and
  equisatisfiability theorem for $R_c(L)$.
- `Papers.«arxiv-2312.01159».lThreeGrid20`, `Papers.«arxiv-2312.01159».not_hasMonoL_lThreeGrid20`,
  `Papers.«arxiv-2312.01159».twentyOne_le_lNumber_three`,
  `Papers.«arxiv-2312.01159».twenty_le_lNumber_three`,
  `Papers.«arxiv-2312.01159».fifteen_le_lNumber_three`: computational lower bounds on $R_3(L)$.
- `Papers.«arxiv-2312.01159».lNumber_three_bounds`: Theorem 3.1 ($21 \le R_3(L) \le 2593$).

## Source correspondence

Formalizes Section 3 of `ramseysat.tex` (`arXiv:2312.01159`):
- 3-CNF encoding (`ramseysat.tex`, lines 118–120, 175–177): `Papers.«arxiv-2312.01159».lNumberCnf`,
  `Papers.«arxiv-2312.01159».lNumberCnf_three_card_le`,
  `Papers.«arxiv-2312.01159».lNumberCnf_three_mem_kCNFClass`,
  `Papers.«arxiv-2312.01159».lNumberCnf_satisfiable_iff`.
- Serial DPLL lower bound $R_3(L) \ge 15$ (`ramseysat.tex`, line 151):
  `Papers.«arxiv-2312.01159».fifteen_le_lNumber_three`.
- Serial local search lower bound $R_3(L) \ge 20$ (`ramseysat.tex`, line 176):
  `Papers.«arxiv-2312.01159».twenty_le_lNumber_three`.
- Figure 1 & Theorem 3.1 (`ramseysat.tex`, lines 177–185):
  `Papers.«arxiv-2312.01159».lThreeGrid20`, `Papers.«arxiv-2312.01159».twentyOne_le_lNumber_three`,
  `Papers.«arxiv-2312.01159».lNumber_three_bounds`.
-/

@[expose] public section

namespace Papers.arxiv_2312_01159

open BooleanFunction

/-! ### 1. 3-CNF encoding of $R_c(L)$ on canonical Boolean literals -/

/-- Canonical variable bijection `(Fin n × Fin n) × Fin c ≃ Fin (n * n * c)`. -/
def gridColorEquiv (n c : ℕ) : (Fin n × Fin n) × Fin c ≃ Fin (n * n * c) :=
  ((finProdFinEquiv (m := n) (n := n)).prodCongr (Equiv.refl (Fin c))).trans finProdFinEquiv

/-- Propositional variable index for "grid point `(i, j)` receives color `col`". -/
def gridColorVar (n c : ℕ) (i j : Fin n) (col : Fin c) : Fin (n * n * c) :=
  gridColorEquiv n c ((i, j), col)

/-- Definitional equality for `gridColorVar`. -/
theorem gridColorVar_def (n c : ℕ) (i j : Fin n) (col : Fin c) :
    gridColorVar n c i j col = gridColorEquiv n c ((i, j), col) := rfl

private lemma gridColorVar_inj {n c : ℕ} {i₁ j₁ i₂ j₂ : Fin n} {c₁ c₂ : Fin c}
    (h : gridColorVar n c i₁ j₁ c₁ = gridColorVar n c i₂ j₂ c₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ c₁ = c₂ := by
  have heq := (gridColorEquiv n c).injective h
  have hp := Prod.ext_iff.mp heq
  have hij := Prod.ext_iff.mp hp.1
  exact ⟨hij.1, hij.2, hp.2⟩

/-- At-least-one-color clause for grid point `(i, j)`. -/
def lNumberAtLeastOneClause (n c : ℕ) (i j : Fin n) :
    Finset (Literal (n * n * c)) :=
  Finset.univ.image fun col : Fin c ↦ Literal.mk (gridColorVar n c i j col) true

/-- At-most-one-color binary clause forbidding simultaneous colors `col₁` and `col₂` at
`(i, j)`. -/
def lNumberAtMostOneClause (n c : ℕ) (i j : Fin n) (col₁ col₂ : Fin c) :
    Finset (Literal (n * n * c)) :=
  {Literal.mk (gridColorVar n c i j col₁) false,
   Literal.mk (gridColorVar n c i j col₂) false}

/-- Three-literal clause forbidding a monochromatic $L$ `{(i, j), (i, j + t), (i + t, j + t)}` of
color `col`. -/
def lNumberForbidLClause (n c : ℕ) (i j : Fin n) (t : ℕ)
    (hi : i.1 + t < n) (hj : j.1 + t < n) (col : Fin c) : Finset (Literal (n * n * c)) :=
  {Literal.mk (gridColorVar n c i j col) false,
   Literal.mk (gridColorVar n c i ⟨j.1 + t, hj⟩ col) false,
   Literal.mk (gridColorVar n c ⟨i.1 + t, hi⟩ ⟨j.1 + t, hj⟩ col) false}

/-- At-least-one-color clauses for every point of `Fin n × Fin n`. -/
def lNumberAtLeastOneClauses (n c : ℕ) : List (Finset (Literal (n * n * c))) :=
  (List.finRange n).flatMap fun i ↦
    (List.finRange n).map fun j ↦
      lNumberAtLeastOneClause n c i j

/-- At-most-one-color binary clauses for every point of `Fin n × Fin n`. -/
def lNumberAtMostOneClauses (n c : ℕ) : List (Finset (Literal (n * n * c))) :=
  (List.finRange n).flatMap fun i ↦
    (List.finRange n).flatMap fun j ↦
      (List.finRange c).flatMap fun col₁ ↦
        (List.finRange c).filterMap fun col₂ ↦
          if col₁.1 < col₂.1 then
            some (lNumberAtMostOneClause n c i j col₁ col₂)
          else none

/-- Three-literal clauses forbidding monochromatic $L$'s `{(i, j), (i, j + t), (i + t, j + t)}`. -/
def lNumberForbidLClauses (n c : ℕ) : List (Finset (Literal (n * n * c))) :=
  (List.finRange n).flatMap fun i ↦
    (List.finRange n).flatMap fun j ↦
      (List.range n).flatMap fun t ↦
        if 1 ≤ t then
          if hi : i.1 + t < n then
            if hj : j.1 + t < n then
              (List.finRange c).map fun col ↦
                lNumberForbidLClause n c i j t hi hj col
            else []
          else []
        else []

/-- Complete CNF encoding of the $L$-free `c`-coloring problem on `[n] × [n]`. -/
def lNumberCnf (n c : ℕ) : List (Finset (Literal (n * n * c))) :=
  lNumberAtLeastOneClauses n c ++ lNumberAtMostOneClauses n c ++ lNumberForbidLClauses n c

/-- Every clause of `lNumberCnf n 3` has at most `3` literals (`3`-CNF). -/
theorem lNumberCnf_three_card_le (n : ℕ) : ∀ C ∈ lNumberCnf n 3, C.card ≤ 3 := by
  intro C hC
  simp only [lNumberCnf, List.mem_append, lNumberAtLeastOneClauses, lNumberAtMostOneClauses,
    lNumberForbidLClauses, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    List.mem_finRange, List.mem_range] at hC
  rcases hC with (⟨i, _, j, _, rfl⟩ | ⟨i, _, j, _, col₁, _, col₂, _, hC⟩) |
    ⟨i, _, j, _, t, _, hC⟩
  · exact Finset.card_image_le.trans_eq (Fintype.card_fin 3)
  · split_ifs at hC with hlt
    obtain rfl := Option.some.inj hC
    exact Finset.card_le_two.trans (by decide)
  · split_ifs at hC with ht hi hj
    · rw [List.mem_map] at hC
      rcases hC with ⟨col, _, rfl⟩
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    all_goals cases hC

/-- For `c = 3`, the Boolean function encoded by `lNumberCnf n 3` belongs to
`BooleanFunction.kCNFClass (n * n * 3) 3`. -/
theorem lNumberCnf_three_mem_kCNFClass (n : ℕ) :
    (fun x : Fin (n * n * 3) → Bool ↦
        decide (∀ C ∈ lNumberCnf n 3, evalClause C x = true)) ∈
      kCNFClass (n * n * 3) 3 := by
  classical
  rw [kCNFClass_def, mem_cspClass_iff]
  refine ⟨(lNumberCnf n 3).toFinset.image evalClause, ?_, ?_⟩
  · intro f hf
    simp only [Finset.coe_image, List.coe_toFinset, Set.mem_image, Set.mem_ofPred_eq] at hf
    rcases hf with ⟨C, hC, rfl⟩
    exact mem_atMostKClauseSet_iff.mpr ⟨C, lNumberCnf_three_card_le n C hC, rfl⟩
  · ext x
    simp [boolConj_apply]

/-- Equisatisfiability between `lNumberCnf n c` and the existence of a `Fin c`-coloring of
`Fin n × Fin n` with no monochromatic $L$. -/
theorem lNumberCnf_satisfiable_iff (n c : ℕ) :
    IsCNFSatisfiable (lNumberCnf n c) ↔ ∃ col : Fin n × Fin n → Fin c, ¬ HasMonoL n col := by
  classical
  rw [isCNFSatisfiable_iff]
  constructor
  · rintro ⟨a, ha⟩
    have halo : ∀ i j : Fin n, ∃ col : Fin c, a (gridColorVar n c i j col) = true := by
      intro i j
      have hmem : lNumberAtLeastOneClause n c i j ∈ lNumberCnf n c := by
        simp only [lNumberCnf, List.mem_append, lNumberAtLeastOneClauses, List.mem_flatMap,
          List.mem_map, List.mem_finRange]
        exact Or.inl (Or.inl ⟨i, trivial, j, trivial, rfl⟩)
      obtain ⟨l, hl, heval⟩ := evalClause_eq_true_iff.mp (ha _ hmem)
      rcases Finset.mem_image.mp hl with ⟨col, _, rfl⟩
      exact ⟨col, by simpa using heval⟩
    let col : Fin n × Fin n → Fin c := fun p ↦ (halo p.1 p.2).choose
    have hcol_spec : ∀ p : Fin n × Fin n, a (gridColorVar n c p.1 p.2 (col p)) = true :=
      fun p ↦ (halo p.1 p.2).choose_spec
    refine ⟨col, ?_⟩
    rintro ⟨r, i, j, t, ht, hi, hj, h1, h2, h3⟩
    have hi0 : i < n := lt_of_le_of_lt (Nat.le_add_right i t) hi
    have hj0 : j < n := lt_of_le_of_lt (Nat.le_add_right j t) hj
    have hcl_mem : lNumberForbidLClause n c ⟨i, hi0⟩ ⟨j, hj0⟩ t hi hj r ∈ lNumberCnf n c := by
      simp only [lNumberCnf, List.mem_append, lNumberForbidLClauses, List.mem_flatMap,
        List.mem_finRange, List.mem_range]
      refine Or.inr ⟨⟨i, hi0⟩, trivial, ⟨j, hj0⟩, trivial, t, by omega, ?_⟩
      simp only [ht, ↓reduceIte, hi, hj, ↓reduceDIte]
      exact List.mem_map.mpr ⟨r, List.mem_finRange _, rfl⟩
    obtain ⟨l, hl, heval⟩ := evalClause_eq_true_iff.mp (ha _ hcl_mem)
    have ha1 : a (gridColorVar n c ⟨i, hi0⟩ ⟨j, hj0⟩ r) = true :=
      h1 ▸ hcol_spec (⟨i, hi0⟩, ⟨j, hj0⟩)
    have ha2 : a (gridColorVar n c ⟨i, hi0⟩ ⟨j + t, hj⟩ r) = true :=
      h2 ▸ hcol_spec (⟨i, hi0⟩, ⟨j + t, hj⟩)
    have ha3 : a (gridColorVar n c ⟨i + t, hi⟩ ⟨j + t, hj⟩ r) = true :=
      h3 ▸ hcol_spec (⟨i + t, hi⟩, ⟨j + t, hj⟩)
    simp only [lNumberForbidLClause, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> simp [ha1, ha2, ha3] at heval
  · rintro ⟨col, hno⟩
    let a : Fin (n * n * c) → Bool := fun v ↦
      let p := (gridColorEquiv n c).symm v
      decide (col p.1 = p.2)
    have ha_var : ∀ (i j : Fin n) (r : Fin c),
        a (gridColorVar n c i j r) = decide (col (i, j) = r) := by
      intro i j r
      simp [a, gridColorVar]
    refine ⟨a, fun C hC ↦ ?_⟩
    rw [evalClause_eq_true_iff]
    simp only [lNumberCnf, List.mem_append, lNumberAtLeastOneClauses, lNumberAtMostOneClauses,
      lNumberForbidLClauses, List.mem_flatMap, List.mem_map, List.mem_filterMap,
      List.mem_finRange, List.mem_range] at hC
    rcases hC with (⟨i, _, j, _, rfl⟩ | ⟨i, _, j, _, col₁, _, col₂, _, hC⟩) | ⟨i, _, j, _, t, _, hC⟩
    · refine ⟨Literal.mk (gridColorVar n c i j (col (i, j))) true, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨col (i, j), Finset.mem_univ _, rfl⟩
      · simp [ha_var]
    · split_ifs at hC with hlt
      obtain rfl := Option.some.inj hC
      by_cases hc1 : col (i, j) = col₁
      · refine ⟨Literal.mk (gridColorVar n c i j col₂) false, by simp [lNumberAtMostOneClause], ?_⟩
        have hne : col₁ ≠ col₂ := fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h)
        simp [ha_var, hc1, hne]
      · refine ⟨Literal.mk (gridColorVar n c i j col₁) false, by simp [lNumberAtMostOneClause], ?_⟩
        simp [ha_var, hc1]
    · split_ifs at hC with ht hi hj
      · rw [List.mem_map] at hC
        rcases hC with ⟨r, _, rfl⟩
        by_cases hc1 : col (i, j) = r
        · by_cases hc2 : col (i, ⟨j.1 + t, hj⟩) = r
          · by_cases hc3 : col (⟨i.1 + t, hi⟩, ⟨j.1 + t, hj⟩) = r
            · exact absurd ⟨r, i.1, j.1, t, ht, hi, hj, hc1, hc2, hc3⟩ hno
            · refine ⟨Literal.mk (gridColorVar n c ⟨i.1 + t, hi⟩ ⟨j.1 + t, hj⟩ r) false,
                by simp [lNumberForbidLClause], by simp [ha_var, hc3]⟩
          · refine ⟨Literal.mk (gridColorVar n c i ⟨j.1 + t, hj⟩ r) false,
              by simp [lNumberForbidLClause], by simp [ha_var, hc2]⟩
        · refine ⟨Literal.mk (gridColorVar n c i j r) false,
            by simp [lNumberForbidLClause], by simp [ha_var, hc1]⟩
      all_goals cases hC

/-- Unsatisfiability of `lNumberCnf n c` characterizes `lNumber c ≤ n` (`1 ≤ c`). -/
theorem lNumber_le_iff_not_lNumberCnf_satisfiable {c n : ℕ} (hc : 1 ≤ c) :
    lNumber c ≤ n ↔ ¬ IsCNFSatisfiable (lNumberCnf n c) := by
  rw [lNumber_le_iff hc, lNumberCnf_satisfiable_iff, not_exists]
  simp only [not_not, IsLRamsey]

/-! ### 2. Computational lower bounds on $R_3(L)$ and Theorem 3.1 -/

/-- Row-packed `40`-bit words encoding a verified $20 \times 20$ $L$-free $3$-coloring (realizing
Figure 1 / Section 3 of `ramseysat.tex`). -/
def lThreeGrid20Rows : List ℕ := [
  0x5252490924, 0x0292496490, 0x6024924929, 0x8949249252,
  0xa425248991, 0x099a041522, 0x5224992244, 0xa408966580,
  0x0949694228, 0x5290809652, 0xa464290599, 0x299112a844,
  0x121621482a, 0x644a406914, 0x8984941a49, 0x1209662220,
  0x6492560486, 0x8821888489, 0x1962a61242, 0x5261559a21
]

/-- Raw `2`-bit color entry at grid coordinate `(i, j)` of the $20 \times 20$ witness
(stored as twenty `40`-bit row words). -/
def lThreeGrid20Raw (i j : ℕ) : ℕ :=
  ((lThreeGrid20Rows.getD i 0) >>> (2 * j)) &&& 3

private def checkRow20 (i : ℕ) : Bool :=
  (List.range 20).all fun j ↦
    let c0 := lThreeGrid20Raw i j
    (c0 < 3) &&
      (List.range (min (19 - i) (19 - j))).all fun t0 ↦
        let t := t0 + 1
        !((lThreeGrid20Raw i (j + t) == c0) && (lThreeGrid20Raw (i + t) (j + t) == c0))

private theorem checkRow20_fin : ∀ i : Fin 20, checkRow20 i.1 = true := by
  intro i
  fin_cases i <;> decide

private theorem checkRow20_true {i : ℕ} (hi : i < 20) : checkRow20 i = true :=
  checkRow20_fin ⟨i, hi⟩

/-- Every entry extracted from `lThreeGrid20Rows` on `20 × 20` is strictly below `3`. -/
theorem lThreeGrid20Raw_lt_three {i j : ℕ} (hi : i < 20) (hj : j < 20) :
    lThreeGrid20Raw i j < 3 := by
  have hrow := checkRow20_true hi
  simp only [checkRow20, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hrow
  exact (hrow j hj).1

/-- Explicit $3$-coloring of the $20 \times 20$ lattice grid with no monochromatic $L$
(witnessing Figure 1 / Theorem 3.1 of `ramseysat.tex`). -/
def lThreeGrid20 (p : Fin 20 × Fin 20) : Fin 3 :=
  ⟨lThreeGrid20Raw p.1.1 p.2.1, lThreeGrid20Raw_lt_three p.1.2 p.2.2⟩

/-- `lThreeGrid20` contains no monochromatic $L$ in `Fin 20 × Fin 20`. -/
theorem not_hasMonoL_lThreeGrid20 : ¬ HasMonoL 20 lThreeGrid20 := by
  rintro ⟨r, i, j, t, ht, hi, hj, h1, h2, h3⟩
  have hrow := checkRow20_true (by omega : i < 20)
  simp only [checkRow20, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hrow
  have hcell := (hrow j (by omega)).2 (t - 1) (by omega)
  have ht1 : t - 1 + 1 = t := by omega
  have hv1 : lThreeGrid20Raw i j = r.1 := congrArg Fin.val h1
  have hv2 : lThreeGrid20Raw i (j + t) = r.1 := congrArg Fin.val h2
  have hv3 : lThreeGrid20Raw (i + t) (j + t) = r.1 := congrArg Fin.val h3
  rw [ht1, hv1, hv2, hv3] at hcell
  rcases hcell with hne | hne <;> exact hne rfl

/-- Consequently `¬ IsLRamsey 20 3` (`20 < R_3(L)`). -/
theorem not_isLRamsey_20_three : ¬ IsLRamsey 20 3 :=
  fun h ↦ not_hasMonoL_lThreeGrid20 (h lThreeGrid20)

/-- Computational lower bound $R_3(L) \ge 21$ from Figure 1 / Section 3. -/
theorem twentyOne_le_lNumber_three : 21 ≤ lNumber 3 := by
  have h20 : 20 < lNumber 3 := (lt_lNumber_iff (by omega)).mpr not_isLRamsey_20_three
  omega

/-- The $3$-CNF formula `lNumberCnf 20 3` is satisfiable. -/
theorem lNumberCnf_20_three_satisfiable : IsCNFSatisfiable (lNumberCnf 20 3) :=
  (lNumberCnf_satisfiable_iff 20 3).mpr ⟨lThreeGrid20, not_hasMonoL_lThreeGrid20⟩

/-- Restricted $3$-coloring of `Fin 19 × Fin 19` avoiding monochromatic $L$'s (Section 3,
serial local search lower bound $n \ge 20$). -/
def lThreeGrid19 (p : Fin 19 × Fin 19) : Fin 3 :=
  lThreeGrid20 (Fin.castLE (by omega) p.1, Fin.castLE (by omega) p.2)

/-- `lThreeGrid19` avoids all monochromatic $L$'s in `Fin 19 × Fin 19`. -/
theorem not_hasMonoL_lThreeGrid19 : ¬ HasMonoL 19 lThreeGrid19 :=
  fun h ↦ not_hasMonoL_lThreeGrid20 (h.of_castLE (by omega))

/-- Lower bound $R_3(L) \ge 20$ matching the $19 \times 19$ serial local search bound. -/
theorem twenty_le_lNumber_three : 20 ≤ lNumber 3 :=
  le_trans (by omega) twentyOne_le_lNumber_three

/-- Restricted $3$-coloring of `Fin 14 × Fin 14` avoiding monochromatic $L$'s (Section 3,
serial DPLL lower bound $n \ge 15$). -/
def lThreeGrid14 (p : Fin 14 × Fin 14) : Fin 3 :=
  lThreeGrid20 (Fin.castLE (by omega) p.1, Fin.castLE (by omega) p.2)

/-- `lThreeGrid14` avoids all monochromatic $L$'s in `Fin 14 × Fin 14`. -/
theorem not_hasMonoL_lThreeGrid14 : ¬ HasMonoL 14 lThreeGrid14 :=
  fun h ↦ not_hasMonoL_lThreeGrid20 (h.of_castLE (by omega))

/-- Lower bound $R_3(L) \ge 15$ matching the $14 \times 14$ serial DPLL bound. -/
theorem fifteen_le_lNumber_three : 15 ≤ lNumber 3 :=
  le_trans (by omega) twentyOne_le_lNumber_three

/-- **Theorem 3.1**: Combined bounds $21 \le R_3(L) \le 2593$. -/
theorem lNumber_three_bounds : 21 ≤ lNumber 3 ∧ lNumber 3 ≤ 2593 :=
  ⟨twentyOne_le_lNumber_three, lNumber_three_le_2593⟩

/-- Sharpened combined bounds $21 \le R_3(L) \le 2557$. -/
theorem lNumber_three_bounds_sharp : 21 ≤ lNumber 3 ∧ lNumber 3 ≤ 2557 :=
  ⟨twentyOne_le_lNumber_three, lNumber_three_le_2557⟩

end Papers.arxiv_2312_01159

end

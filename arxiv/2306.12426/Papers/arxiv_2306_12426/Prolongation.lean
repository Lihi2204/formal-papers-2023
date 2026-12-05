module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zelent, "On Traczyk's BCK-sequences",
   arXiv:2306.12426, https://arxiv.org/abs/2306.12426, DOI:
   https://doi.org/10.2478/aupcsm-2022-0004. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12426.Defs

import Mathlib.Tactic.FinCases

/-!
# Counterexamples to Traczyk's Prolongation Question (Theorem 1)

This module formalizes Theorem 1 of Denis Zelent, *On Traczyk's BCK-sequences*
(`arXiv:2306.12426`): for every $n \ge 6$, there exist at least two non-isomorphic subtractive
BCK-algebras of order $n$ in which the alternating BCK-sequences (8) and (9) cannot be prolonged.

We verify the maximal elements and exact coupled BCK-sequences for `(4, 5)` in `Table1Carrier`
and `(3, 5)` in `Table2Carrier`, prove step-4 non-prolongability (`not_canProlongStep4_four_five`
and `not_canProlongStep4_three_five`), establish non-isomorphism across all iterated top-element
extensions `WithTop.iterate` via the unique-incomparable-pair invariant `HasAtMostOneIncompPair`,
and deduce Theorem 1 (`exists_two_nonisomorphic_not_canProlong`).

## Formalization note (Proof text at `main.tex:198` and `main.tex:208`)

In the proof of Theorem 1 (`main.tex:198`), for Table 1 with $(x_0, y_0) = (4, 5)$, we have
$x_0 = 4, x_1 = 3, x_2 = 2, x_k = 1$ ($k \ge 3$) and $y_0 = 5, y_k = 2$ ($k \ge 1$). Thus
$x_4 \cdot y_3 = 1 \cdot 2 = 0$ ($x_4 \le y_3$, so chain (8) prolongs), whereas
$y_4 \cdot x_3 = 2 \cdot 1 = 1 \neq 0$ ($y_4 \nleq x_3$, so chain (9) fails to prolong).
Similarly, in Table 2 (`main.tex:208`) with $(x_0, y_0) = (3, 5)$, $x_4 \cdot y_3 = 1 \neq 0$
(chain (8) fails to prolong) while $y_4 \cdot x_3 = 0$ (chain (9) prolongs). In both tables,
joint prolongation fails (`¬ CanProlongStep4`), and Theorem 1 holds unconditionally.
-/

public section

namespace Papers.arxiv_2306_12426

open SubtractiveBCKAlgebra

namespace Table1Carrier

/-- Explicit maximal-element verification for $4 \in \mathrm{Table1Carrier}$. -/
theorem isMax_four : ∀ z : Table1Carrier, (⟨4⟩ : Table1Carrier) ≤ z → z = ⟨4⟩ := by
  rintro ⟨z⟩ hz
  rw [le_iff] at hz
  fin_cases z <;> first | rfl | exact absurd hz (by decide)

/-- Explicit maximal-element verification for $5 \in \mathrm{Table1Carrier}$. -/
theorem isMax_five : ∀ z : Table1Carrier, (⟨5⟩ : Table1Carrier) ≤ z → z = ⟨5⟩ := by
  rintro ⟨z⟩ hz
  rw [le_iff] at hz
  fin_cases z <;> first | rfl | exact absurd hz (by decide)

theorem bckSeqX_four_five_zero : bckSeqX (⟨4⟩ : Table1Carrier) ⟨5⟩ 0 = ⟨4⟩ := rfl
theorem bckSeqX_four_five_one : bckSeqX (⟨4⟩ : Table1Carrier) ⟨5⟩ 1 = ⟨3⟩ := rfl
theorem bckSeqX_four_five_two : bckSeqX (⟨4⟩ : Table1Carrier) ⟨5⟩ 2 = ⟨2⟩ := rfl
theorem bckSeqX_four_five_three : bckSeqX (⟨4⟩ : Table1Carrier) ⟨5⟩ 3 = ⟨1⟩ := rfl
theorem bckSeqX_four_five_four : bckSeqX (⟨4⟩ : Table1Carrier) ⟨5⟩ 4 = ⟨1⟩ := rfl

/-- Stabilization $x_k = 1$ for all $k \ge 3$ for $(4, 5)$ in `Table1Carrier`. -/
theorem bckSeqX_four_five_ge_three {k : ℕ} (hk : 3 ≤ k) :
    bckSeqX (⟨4⟩ : Table1Carrier) ⟨5⟩ k = ⟨1⟩ := by
  have h34 : bckSeqX (⟨4⟩ : Table1Carrier) ⟨5⟩ 3 = bckSeqX (⟨4⟩ : Table1Carrier) ⟨5⟩ 4 := rfl
  exact bckSeq_eq_of_eq_succ h34 hk

theorem bckSeqY_four_five_zero : bckSeqY (⟨4⟩ : Table1Carrier) ⟨5⟩ 0 = ⟨5⟩ := rfl
theorem bckSeqY_four_five_one : bckSeqY (⟨4⟩ : Table1Carrier) ⟨5⟩ 1 = ⟨2⟩ := rfl
theorem bckSeqY_four_five_two : bckSeqY (⟨4⟩ : Table1Carrier) ⟨5⟩ 2 = ⟨2⟩ := rfl
theorem bckSeqY_four_five_three : bckSeqY (⟨4⟩ : Table1Carrier) ⟨5⟩ 3 = ⟨2⟩ := rfl
theorem bckSeqY_four_five_four : bckSeqY (⟨4⟩ : Table1Carrier) ⟨5⟩ 4 = ⟨2⟩ := rfl

/-- Stabilization $y_k = 2$ for all $k \ge 1$ for $(4, 5)$ in `Table1Carrier`. -/
theorem bckSeqY_four_five_ge_one {k : ℕ} (hk : 1 ≤ k) :
    bckSeqY (⟨4⟩ : Table1Carrier) ⟨5⟩ k = ⟨2⟩ := by
  have h12 : bckSeqY (⟨4⟩ : Table1Carrier) ⟨5⟩ 1 = bckSeqY (⟨4⟩ : Table1Carrier) ⟨5⟩ 2 := rfl
  exact bckSeq_eq_of_eq_succ h12 hk

/-- In `Table1Carrier` for $(4, 5)$, $x_4 = 1 \le 2 = y_3$ holds (so the $x$-initiated chain
prolongs at step $4$, while the $y$-initiated chain fails). -/
theorem le_bckSeqX_four_bckSeqY_three :
    bckSeqX (⟨4⟩ : Table1Carrier) ⟨5⟩ 4 ≤ bckSeqY (⟨4⟩ : Table1Carrier) ⟨5⟩ 3 := rfl

/-- In `Table1Carrier` for $(4, 5)$, $y_4 = 2 \nleq 1 = x_3$, so the $y$-initiated alternating chain
fails to prolong at step $4$. -/
theorem not_le_bckSeqY_four_bckSeqX_three :
    ¬ (bckSeqY (⟨4⟩ : Table1Carrier) ⟨5⟩ 4 ≤ bckSeqX (⟨4⟩ : Table1Carrier) ⟨5⟩ 3) := by
  rw [bckSeqY_four_five_four, bckSeqX_four_five_three, le_iff]
  decide

/-- The coupled alternating BCK-sequences initiated by $(4, 5)$ in `Table1Carrier` cannot be
prolonged at step $4$. -/
theorem not_canProlongStep4_four_five :
    ¬ CanProlongStep4 (⟨4⟩ : Table1Carrier) ⟨5⟩ :=
  fun h ↦ not_le_bckSeqY_four_bckSeqX_three h.2

/-- `Table1Carrier` is not $2$-commutative: with $x_0 = 4, x_1 = 3 \le 4$, we have
$x_2 = 2 \ne 1 = x_3$. -/
theorem not_isNCommutative_two : ¬ IsNCommutative Table1Carrier 2 := by
  intro h
  have hle : (⟨3⟩ : Table1Carrier) ≤ ⟨4⟩ := rfl
  have heq := congrArg val (h ⟨4⟩ ⟨3⟩ hle)
  have h2 : (bckSeq (⟨4⟩ : Table1Carrier) ⟨3⟩ 2).val = 2 := rfl
  have h3 : (bckSeq (⟨4⟩ : Table1Carrier) ⟨3⟩ 3).val = 1 := rfl
  rw [h2, h3] at heq
  exact absurd heq (by decide)

end Table1Carrier

namespace Table2Carrier

/-- Explicit maximal-element verification for $3 \in \mathrm{Table2Carrier}$. -/
theorem isMax_three : ∀ z : Table2Carrier, (⟨3⟩ : Table2Carrier) ≤ z → z = ⟨3⟩ := by
  rintro ⟨z⟩ hz
  rw [le_iff] at hz
  fin_cases z <;> first | rfl | exact absurd hz (by decide)

/-- Explicit maximal-element verification for $5 \in \mathrm{Table2Carrier}$. -/
theorem isMax_five : ∀ z : Table2Carrier, (⟨5⟩ : Table2Carrier) ≤ z → z = ⟨5⟩ := by
  rintro ⟨z⟩ hz
  rw [le_iff] at hz
  fin_cases z <;> first | rfl | exact absurd hz (by decide)

theorem bckSeqX_three_five_zero : bckSeqX (⟨3⟩ : Table2Carrier) ⟨5⟩ 0 = ⟨3⟩ := rfl
theorem bckSeqX_three_five_one : bckSeqX (⟨3⟩ : Table2Carrier) ⟨5⟩ 1 = ⟨1⟩ := rfl
theorem bckSeqX_three_five_two : bckSeqX (⟨3⟩ : Table2Carrier) ⟨5⟩ 2 = ⟨1⟩ := rfl
theorem bckSeqX_three_five_three : bckSeqX (⟨3⟩ : Table2Carrier) ⟨5⟩ 3 = ⟨1⟩ := rfl
theorem bckSeqX_three_five_four : bckSeqX (⟨3⟩ : Table2Carrier) ⟨5⟩ 4 = ⟨1⟩ := rfl

/-- Stabilization $x_k = 1$ for all $k \ge 1$ for $(3, 5)$ in `Table2Carrier`. -/
theorem bckSeqX_three_five_ge_one {k : ℕ} (hk : 1 ≤ k) :
    bckSeqX (⟨3⟩ : Table2Carrier) ⟨5⟩ k = ⟨1⟩ := by
  have h12 : bckSeqX (⟨3⟩ : Table2Carrier) ⟨5⟩ 1 = bckSeqX (⟨3⟩ : Table2Carrier) ⟨5⟩ 2 := rfl
  exact bckSeq_eq_of_eq_succ h12 hk

theorem bckSeqY_three_five_zero : bckSeqY (⟨3⟩ : Table2Carrier) ⟨5⟩ 0 = ⟨5⟩ := rfl
theorem bckSeqY_three_five_one : bckSeqY (⟨3⟩ : Table2Carrier) ⟨5⟩ 1 = ⟨2⟩ := rfl
theorem bckSeqY_three_five_two : bckSeqY (⟨3⟩ : Table2Carrier) ⟨5⟩ 2 = ⟨1⟩ := rfl
theorem bckSeqY_three_five_three : bckSeqY (⟨3⟩ : Table2Carrier) ⟨5⟩ 3 = ⟨0⟩ := rfl
theorem bckSeqY_three_five_four : bckSeqY (⟨3⟩ : Table2Carrier) ⟨5⟩ 4 = ⟨0⟩ := rfl

/-- Stabilization $y_k = 0$ for all $k \ge 3$ for $(3, 5)$ in `Table2Carrier`. -/
theorem bckSeqY_three_five_ge_three {k : ℕ} (hk : 3 ≤ k) :
    bckSeqY (⟨3⟩ : Table2Carrier) ⟨5⟩ k = ⟨0⟩ := by
  have h34 : bckSeqY (⟨3⟩ : Table2Carrier) ⟨5⟩ 3 = bckSeqY (⟨3⟩ : Table2Carrier) ⟨5⟩ 4 := rfl
  exact bckSeq_eq_of_eq_succ h34 hk

/-- In `Table2Carrier` for $(3, 5)$, $x_4 = 1 \nleq 0 = y_3$, so the $x$-initiated alternating chain
cannot be prolonged at step $4$. -/
theorem not_le_bckSeqX_four_bckSeqY_three :
    ¬ (bckSeqX (⟨3⟩ : Table2Carrier) ⟨5⟩ 4 ≤ bckSeqY (⟨3⟩ : Table2Carrier) ⟨5⟩ 3) := by
  rw [bckSeqX_three_five_four, bckSeqY_three_five_three, le_iff]
  decide

/-- The coupled alternating BCK-sequences initiated by $(3, 5)$ in `Table2Carrier` cannot be
prolonged at step $4$. -/
theorem not_canProlongStep4_three_five :
    ¬ CanProlongStep4 (⟨3⟩ : Table2Carrier) ⟨5⟩ :=
  fun h ↦ not_le_bckSeqX_four_bckSeqY_three h.1

end Table2Carrier

/-! ### Order-Theoretic Invariant and Non-Isomorphism Across All Extensions -/

/-- `HasAtMostOneIncompPair` is preserved under BCK-algebra isomorphism. -/
theorem HasAtMostOneIncompPair.of_bckEquiv {X Y : Type*}
    [SubtractiveBCKAlgebra X] [SubtractiveBCKAlgebra Y]
    (e : BCKEquiv X Y) (hX : HasAtMostOneIncompPair X) :
    HasAtMostOneIncompPair Y := by
  intro a b c d hab hcd
  have hab' : ¬ ((BCKEquiv.symm e) a ≤ (BCKEquiv.symm e) b) ∧
      ¬ ((BCKEquiv.symm e) b ≤ (BCKEquiv.symm e) a) := by
    constructor
    · intro h
      exact hab.1
        (by simpa [BCKEquiv.coe_toHom, BCKEquiv.apply_symm_apply] using e.toBCKHom.map_le h)
    · intro h
      exact hab.2
        (by simpa [BCKEquiv.coe_toHom, BCKEquiv.apply_symm_apply] using e.toBCKHom.map_le h)
  have hcd' : ¬ ((BCKEquiv.symm e) c ≤ (BCKEquiv.symm e) d) ∧
      ¬ ((BCKEquiv.symm e) d ≤ (BCKEquiv.symm e) c) := by
    constructor
    · intro h
      exact hcd.1
        (by simpa [BCKEquiv.coe_toHom, BCKEquiv.apply_symm_apply] using e.toBCKHom.map_le h)
    · intro h
      exact hcd.2
        (by simpa [BCKEquiv.coe_toHom, BCKEquiv.apply_symm_apply] using e.toBCKHom.map_le h)
  rcases hX _ _ _ _ hab' hcd' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨(BCKEquiv.symm e).toEquiv.injective h1, (BCKEquiv.symm e).toEquiv.injective h2⟩
  · right
    exact ⟨(BCKEquiv.symm e).toEquiv.injective h1, (BCKEquiv.symm e).toEquiv.injective h2⟩

/-- Adjoining a top element preserves `HasAtMostOneIncompPair`, since `WithTop.top` is
comparable with every element. -/
theorem HasAtMostOneIncompPair.withTop {X : Type*} [SubtractiveBCKAlgebra X]
    (hX : HasAtMostOneIncompPair X) :
    HasAtMostOneIncompPair (SubtractiveBCKAlgebra.WithTop X) := by
  rw [hasAtMostOneIncompPair_def] at hX ⊢
  intro a b c d hab hcd
  cases a with
  | top => exact absurd (SubtractiveBCKAlgebra.WithTop.le_top b) hab.2
  | coe a =>
    cases b with
    | top =>
      exact absurd
        (SubtractiveBCKAlgebra.WithTop.le_top (SubtractiveBCKAlgebra.WithTop.coe a)) hab.1
    | coe b =>
      cases c with
      | top => exact absurd (SubtractiveBCKAlgebra.WithTop.le_top d) hcd.2
      | coe c =>
        cases d with
        | top =>
          exact absurd
            (SubtractiveBCKAlgebra.WithTop.le_top (SubtractiveBCKAlgebra.WithTop.coe c)) hcd.1
        | coe d =>
          have hab' : ¬ (a ≤ b) ∧ ¬ (b ≤ a) :=
            ⟨fun h ↦ hab.1 (SubtractiveBCKAlgebra.WithTop.coeHom.map_le h),
             fun h ↦ hab.2 (SubtractiveBCKAlgebra.WithTop.coeHom.map_le h)⟩
          have hcd' : ¬ (c ≤ d) ∧ ¬ (d ≤ c) :=
            ⟨fun h ↦ hcd.1 (SubtractiveBCKAlgebra.WithTop.coeHom.map_le h),
             fun h ↦ hcd.2 (SubtractiveBCKAlgebra.WithTop.coeHom.map_le h)⟩
          rcases hX a b c d hab' hcd' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩

/-- Iterated top-element adjunction preserves `HasAtMostOneIncompPair`. -/
theorem HasAtMostOneIncompPair.iterate {X : Type*} [SubtractiveBCKAlgebra X]
    (hX : HasAtMostOneIncompPair X) (k : ℕ) :
    HasAtMostOneIncompPair (SubtractiveBCKAlgebra.WithTop.iterate X k) := by
  induction k with
  | zero => exact hX
  | succ k ih => exact ih.withTop

/-- Iterated top-element adjunction reflects `¬ HasAtMostOneIncompPair`. -/
theorem not_hasAtMostOneIncompPair_iterate {X : Type*} [SubtractiveBCKAlgebra X]
    (hX : ¬ HasAtMostOneIncompPair X) (k : ℕ) :
    ¬ HasAtMostOneIncompPair (SubtractiveBCKAlgebra.WithTop.iterate X k) := by
  intro h
  rw [hasAtMostOneIncompPair_def] at h
  apply hX
  rw [hasAtMostOneIncompPair_def]
  intro a b c d hab hcd
  let f := SubtractiveBCKAlgebra.WithTop.iterateHom (X := X) k
  have hf : Function.Injective f := SubtractiveBCKAlgebra.WithTop.iterateHom_injective k
  have hab' : ¬ (f a ≤ f b) ∧ ¬ (f b ≤ f a) :=
    ⟨f.not_le_of_injective hf hab.1, f.not_le_of_injective hf hab.2⟩
  have hcd' : ¬ (f c ≤ f d) ∧ ¬ (f d ≤ f c) :=
    ⟨f.not_le_of_injective hf hcd.1, f.not_le_of_injective hf hcd.2⟩
  rcases h (f a) (f b) (f c) (f d) hab' hcd' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

/-- In `Table1Carrier`, the only incomparable pair is `{4, 5}`. -/
theorem Table1Carrier.hasAtMostOneIncompPair : HasAtMostOneIncompPair Table1Carrier := by
  have hchar : ∀ a b : Table1Carrier, ¬ (a ≤ b) ∧ ¬ (b ≤ a) →
      (a = ⟨4⟩ ∧ b = ⟨5⟩) ∨ (a = ⟨5⟩ ∧ b = ⟨4⟩) := by
    rintro ⟨a⟩ ⟨b⟩ ⟨hab, hba⟩
    rw [Table1Carrier.le_iff] at hab hba
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | exact absurd hba (by decide)
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr ⟨rfl, rfl⟩
  rw [hasAtMostOneIncompPair_def]
  intro a b c d hab hcd
  rcases hchar a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hchar c d hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- In `Table2Carrier`, both `{3, 4}` and `{3, 5}` are incomparable pairs, so
`HasAtMostOneIncompPair` fails. -/
theorem Table2Carrier.not_hasAtMostOneIncompPair : ¬ HasAtMostOneIncompPair Table2Carrier := by
  intro h
  rw [hasAtMostOneIncompPair_def] at h
  have h34 : ¬ ((⟨3⟩ : Table2Carrier) ≤ ⟨4⟩) ∧ ¬ ((⟨4⟩ : Table2Carrier) ≤ ⟨3⟩) := by
    constructor <;> rw [Table2Carrier.le_iff] <;> decide
  have h35 : ¬ ((⟨3⟩ : Table2Carrier) ≤ ⟨5⟩) ∧ ¬ ((⟨5⟩ : Table2Carrier) ≤ ⟨3⟩) := by
    constructor <;> rw [Table2Carrier.le_iff] <;> decide
  rcases h ⟨3⟩ ⟨4⟩ ⟨3⟩ ⟨5⟩ h34 h35 with ⟨_, h45⟩ | ⟨h35', _⟩
  · exact absurd (congrArg val h45) (by decide)
  · exact absurd (congrArg val h35') (by decide)

/-- For every $k \in \mathbb{N}$, the $k$-fold top extensions of `Table1Carrier` and
`Table2Carrier` are non-isomorphic (`HasAtMostOneIncompPair` holds for the first and fails for the
second). -/
theorem not_bckEquiv_iterate_table1_table2 (k : ℕ) :
    IsEmpty (BCKEquiv (SubtractiveBCKAlgebra.WithTop.iterate Table1Carrier k)
      (SubtractiveBCKAlgebra.WithTop.iterate Table2Carrier k)) := by
  refine ⟨fun e ↦ ?_⟩
  have h1 : HasAtMostOneIncompPair (SubtractiveBCKAlgebra.WithTop.iterate Table1Carrier k) :=
    Table1Carrier.hasAtMostOneIncompPair.iterate k
  have h2 : ¬ HasAtMostOneIncompPair (SubtractiveBCKAlgebra.WithTop.iterate Table2Carrier k) :=
    not_hasAtMostOneIncompPair_iterate Table2Carrier.not_hasAtMostOneIncompPair k
  exact h2 (h1.of_bckEquiv e)

/-- `Table1Carrier` and `Table2Carrier` themselves are non-isomorphic subtractive BCK-algebras of
order $6$. -/
theorem not_bckEquiv_table1_table2 :
    IsEmpty (BCKEquiv Table1Carrier Table2Carrier) :=
  not_bckEquiv_iterate_table1_table2 0

/-! ### Theorem 1 of `arXiv:2306.12426` -/

/-- For every $n \ge 6$, there exist two non-isomorphic finite subtractive BCK-algebras of order $n$
in each of which the coupled BCK-sequences cannot be prolonged (even at step $4$). -/
theorem exists_two_nonisomorphic_not_canProlong {n : ℕ} (hn : 6 ≤ n) :
    ∃ (G₁ G₂ : Type) (_ : Fintype G₁) (_ : Fintype G₂)
      (_ : SubtractiveBCKAlgebra G₁) (_ : SubtractiveBCKAlgebra G₂),
      Fintype.card G₁ = n ∧ Fintype.card G₂ = n ∧
      IsEmpty (BCKEquiv G₁ G₂) ∧
      (∃ x y : G₁, ¬ CanProlongStep4 x y ∧ ¬ CanProlong x y) ∧
      (∃ x y : G₂, ¬ CanProlongStep4 x y ∧ ¬ CanProlong x y) := by
  let k := n - 6
  refine ⟨SubtractiveBCKAlgebra.WithTop.iterate Table1Carrier k,
    SubtractiveBCKAlgebra.WithTop.iterate Table2Carrier k,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_,
    not_bckEquiv_iterate_table1_table2 k, ?_, ?_⟩
  · rw [SubtractiveBCKAlgebra.WithTop.card_iterate, Table1Carrier.card]; omega
  · rw [SubtractiveBCKAlgebra.WithTop.card_iterate, Table2Carrier.card]; omega
  · let f := SubtractiveBCKAlgebra.WithTop.iterateHom (X := Table1Carrier) k
    have h4 : ¬ CanProlongStep4 (f ⟨4⟩) (f ⟨5⟩) :=
      f.not_canProlongStep4_of_injective (SubtractiveBCKAlgebra.WithTop.iterateHom_injective k)
        Table1Carrier.not_canProlongStep4_four_five
    exact ⟨f ⟨4⟩, f ⟨5⟩, h4, fun h ↦ h4 h.step4⟩
  · let f := SubtractiveBCKAlgebra.WithTop.iterateHom (X := Table2Carrier) k
    have h4 : ¬ CanProlongStep4 (f ⟨3⟩) (f ⟨5⟩) :=
      f.not_canProlongStep4_of_injective (SubtractiveBCKAlgebra.WithTop.iterateHom_injective k)
        Table2Carrier.not_canProlongStep4_three_five
    exact ⟨f ⟨3⟩, f ⟨5⟩, h4, fun h ↦ h4 h.step4⟩

end Papers.arxiv_2306_12426

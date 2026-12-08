module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "Extended Nullstellensatz
   proof systems", arXiv:2301.10617v3, https://arxiv.org/abs/2301.10617, DOI:
   https://doi.org/10.1090/proc/16709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10617.Prerequisites.Logic.ProofComplexity.FregeModP
public import Papers.arxiv_2301_10617.Prerequisites.Logic.ProofComplexity.Nullstellensatz
public import Papers.arxiv_2301_10617.Prerequisites.Logic.ProofComplexity.PigeonholeDesign
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Pigeonhole Principle, Restrictions, Ensemble $\Omega_{n,\epsilon}$, and Conflict Trees

This module formalizes Section 4 of Jan Krajíček, *"Extended Nullstellensatz
proof systems"* (`arXiv:2301.10617v3`):

1. **Polynomial pigeonhole system $\neg\mathcal{PHP}_n$ and Section 4 notes**
   (`negPHPSystem`, `negPHPSystem_isUnsolvable`, `negPHPSystem_hasBooleanAxioms`,
   `negPHPSystem_bounds`, `errata_negPHP_n1_violates_e2`,
   `errata_3_boolean_identity_sign_repair`, `errata_4_php_row_disjunction_typo`).
2. **Razborov–Buss design existence theorem** (`razborov_buss_php_design`).
3. **Partial injective restrictions $\rho$, $(\neg\mathcal{PHP}_n)^\rho \cong
   \neg\mathcal{PHP}_{n_\rho}$, and finite candidate design ensemble $\Omega_{n,\epsilon}$**
   (`restrictedNegPHP_structure`, `mkRestrictedPHPDesign`, `IsOmegaDesign`, `omegaEnsemble`,
   `mem_omegaEnsemble_iff`, `omegaEnsemble_nonempty`).
4. **Refinement of conflict-pair decision trees to unassigned variable pairs**
   (`conflict_tree_to_free_pair`, `conflict_tree_to_free_pair_mem_omegaEnsemble`) and both
   questions of **Open Problem 4.4** (`Problem_25_1_23b_weak`, `Problem_25_1_23b`).

## Main declarations

- `Papers.arxiv_2301_10617.negPHPSystem`,
  `Papers.arxiv_2301_10617.negPHPSystem_isUnsolvable`,
  `Papers.arxiv_2301_10617.negPHPSystem_hasBooleanAxioms`,
  `Papers.arxiv_2301_10617.negPHPSystem_bounds`,
  `Papers.arxiv_2301_10617.errata_negPHP_n1_violates_e2`,
  `Papers.arxiv_2301_10617.errata_3_boolean_identity_sign_repair`,
  `Papers.arxiv_2301_10617.errata_4_php_row_disjunction_typo`.
- `Papers.arxiv_2301_10617.razborov_buss_php_design`,
  `Papers.arxiv_2301_10617.restrictedNegPHP_structure`,
  `Papers.arxiv_2301_10617.mkRestrictedPHPDesign`,
  `Papers.arxiv_2301_10617.mkRestrictedPHPDesign_eval_of_le`.
- `Papers.arxiv_2301_10617.IsOmegaDesign`,
  `Papers.arxiv_2301_10617.isOmegaDesign_iff`,
  `Papers.arxiv_2301_10617.exists_omegaDesign`,
  `Papers.arxiv_2301_10617.omegaEnsemble`,
  `Papers.arxiv_2301_10617.mem_omegaEnsemble_iff`,
  `Papers.arxiv_2301_10617.omegaEnsemble_nonempty`.
- `Papers.arxiv_2301_10617.conflict_tree_to_free_pair`,
  `Papers.arxiv_2301_10617.conflict_tree_to_free_pair_mem_omegaEnsemble`,
  `Papers.arxiv_2301_10617.Problem_25_1_23b_weak`,
  `Papers.arxiv_2301_10617.Problem_25_1_23b`.

## Source correspondence

- `main.tex`, Section 4:
  - Lines 637–648: propositional pigeonhole formula $\mathrm{PHP}_n$ (`phpFormula` and
    `errata_4_php_row_disjunction_typo`).
  - Lines 665–689: polynomial system $\neg\mathcal{PHP}_n$, polynomial growth bounds
    (Eq. (2)), and linear-combination identity for $x_{i, j}^2 - x_{i, j}$
    (`negPHPSystem`, `negPHPSystem_isUnsolvable`, `negPHPSystem_hasBooleanAxioms`,
    `negPHPSystem_bounds`, `errata_negPHP_n1_violates_e2`,
    `errata_3_boolean_identity_sign_repair`).
  - Lemma 4.1 (`main.tex:694–696`): Razborov–Buss degree-$\lfloor n / 2 \rfloor$
    designs (`razborov_buss_php_design`).
  - Definition 4.2 (`main.tex:698–743`): partial injective restrictions $\rho$,
    $(\neg\mathcal{PHP}_n)^\rho$, and $\Omega_{n, \epsilon}$ (`restrictedNegPHP_structure`,
    `mkRestrictedPHPDesign`, `IsOmegaDesign`, `omegaEnsemble`, `mem_omegaEnsemble_iff`,
    `omegaEnsemble_nonempty`).
  - Lemma 4.3 (`main.tex:748–778`): refinement of conflict-pair decision trees to free pairs
    (`conflict_tree_to_free_pair`, `conflict_tree_to_free_pair_mem_omegaEnsemble`).
  - Problem 4.4 (`main.tex:780–787`): weak and strong pseudo-solution questions for
    $\Omega_{n, \epsilon}$ (`Problem_25_1_23b_weak`, `Problem_25_1_23b`).

## Formalization Notes

- **Eq. (2) at $n = 1$** (`arXiv:2301.10617v3`, `main.tex:168–171, 666–680`):
  $\neg\mathcal{PHP}_1$ has $|\mathrm{Var}(\neg\mathcal{PHP}_1)| = 2 > 1^c$ and
  $|\neg\mathcal{PHP}_1| > 1^c$ for every $c \ge 1$ (`errata_negPHP_n1_violates_e2`), so
  `negPHPSystem_bounds` requires $n \ge 2$.
- **Boolean-axiom identity sign** (`arXiv:2301.10617v3`, Section 4, `main.tex:686–689`): the
  displayed expression $x_{i, j}^2 - x_{i, j} = \sum_{k \ne j} Q_{i; j, k} - x_{i, j} Q_i$ omits
  the leading minus sign on $\sum_{k \ne j} Q_{i; j, k}$ and fails over $\mathbb{Z}$ and over
  $\mathbb{F}_p$ for every prime $p \ne 2$ and $n \ge 2$ (`errata_3_boolean_identity_sign_repair`).
- **Row-collision disjunction** (`arXiv:2301.10617v3`, Section 4, `main.tex:641`): the third
  disjunct of $\mathrm{PHP}_n$ is printed as
  $\bigwedge_{i, j_1 \ne j_2} (p_{i, j_1} \wedge p_{i, j_2})$ instead of
  $\bigvee_{i, j_1 \ne j_2} (p_{i, j_1} \wedge p_{i, j_2})$ (`errata_4_php_row_disjunction_typo`).
-/

public section

namespace Papers.arxiv_2301_10617

open ProofComplexity

section NegPHPAndErrata

/-- The polynomial pigeonhole system $\neg\mathcal{PHP}_n$ over $\mathbb{Z}/p\mathbb{Z}$ in
variables $x_{i, j}$ for $i \in \mathrm{Fin}(n + 1)$ and $j \in \mathrm{Fin}\,n$. -/
@[nolint defsWithUnderscore]
noncomputable abbrev negPHPSystem (p n : ℕ) :
    Finset (MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)) :=
  negPHP p n

/-- $\neg\mathcal{PHP}_n$ is unsolvable over $\mathbb{F}_p$ for every prime $p$ and $n \ge 0$. -/
theorem negPHPSystem_isUnsolvable (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsUnsolvable (negPHPSystem p n) :=
  negPHPRing_isUnsolvable (ZMod p) n

/-- $\neg\mathcal{PHP}_n$ contains the Boolean axiom $x_{i, j}^2 - x_{i, j}$ for every
variable $(i, j)$. -/
theorem negPHPSystem_hasBooleanAxioms (p n : ℕ) :
    HasBooleanAxioms (negPHPSystem p n) := by
  intro ⟨i, j⟩
  exact phpBoolPoly_mem_negPHPRing i j

/-- Cardinality, variable-count, and degree bounds for $\neg\mathcal{PHP}_n$: for every $n \ge 2$,
$|\neg\mathcal{PHP}_n| \le n^6$, $|\mathrm{Var}(\neg\mathcal{PHP}_n)| \le n^6$, and every
polynomial in $\neg\mathcal{PHP}_n$ has total degree at most $6$. -/
theorem negPHPSystem_bounds (p n : ℕ) (hn : 2 ≤ n) :
    (negPHPSystem p n).card ≤ n ^ 6 ∧
    Fintype.card (Fin (n + 1) × Fin n) ≤ n ^ 6 ∧
    ∀ f ∈ negPHPSystem p n, f.totalDegree ≤ 6 := by
  have hn2 : 4 ≤ n ^ 2 := by nlinarith
  have hn3 : 8 ≤ n ^ 3 := by nlinarith
  have hn6 : n ^ 6 = n ^ 3 * n ^ 3 := by ring
  refine ⟨?_, ?_, fun f hf ↦ (negPHPRing_totalDegree_le_two hf).trans (by omega)⟩
  · have hcard := negPHPRing_card_le (ZMod p) n
    have hpoly : 2 * n ^ 3 + 4 * n ^ 2 + 3 * n + 1 ≤ 8 * n ^ 3 := by nlinarith
    calc (negPHPSystem p n).card
        ≤ (n + 1) ^ 2 * n + (n + 1) * n ^ 2 + (n + 1) + (n + 1) * n := hcard
      _ = 2 * n ^ 3 + 4 * n ^ 2 + 3 * n + 1 := by ring
      _ ≤ 8 * n ^ 3 := hpoly
      _ ≤ n ^ 3 * n ^ 3 := Nat.mul_le_mul_right _ hn3
      _ = n ^ 6 := hn6.symm
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have hpoly : (n + 1) * n ≤ 8 * n ^ 3 := by nlinarith
    have h8 : 8 * n ^ 3 ≤ n ^ 3 * n ^ 3 := Nat.mul_le_mul_right _ hn3
    linarith

/-- Witness for Eq. (2) applied to $\neg\mathcal{PHP}_n$ at $n = 1$
(`arXiv:2301.10617v3`, `main.tex:168–171, 666–680`): although Eq. (2) asks for polynomial
bounds across $n \ge 1$, for $n = 1$ we have $|\neg\mathcal{PHP}_1| > 1^6$ and
$|\mathrm{Var}(\neg\mathcal{PHP}_1)| = 2 > 1^6$ for every $p : \mathbb{N}$ (when $p = 0$ or
$p \ge 2$, and for $c = 6$ in general). Specifically, over any prime $p$ (and in fact any $p \ne 1$)
$|\neg\mathcal{PHP}_1| \ge 2 > 1^c$ and $|\mathrm{Var}(\neg\mathcal{PHP}_1)| = 2 > 1^c$ for all
$c \in \mathbb{N}$. -/
theorem errata_negPHP_n1_violates_e2 (p c : ℕ) [Fact p.Prime] :
    1 ^ c < (negPHPSystem p 1).card ∧
    1 ^ c < Fintype.card (Fin 2 × Fin 1) := by
  have hmem₁ : phpBoolPoly (R := ZMod p) (0 : Fin 2) (0 : Fin 1) ∈ negPHPSystem p 1 :=
    phpBoolPoly_mem_negPHPRing 0 0
  have hmem₂ : phpPigeonPoly (R := ZMod p) (0 : Fin 2) (n := 1) ∈ negPHPSystem p 1 :=
    phpPigeonPoly_mem_negPHPRing 0
  have hne : phpBoolPoly (R := ZMod p) (0 : Fin 2) (0 : Fin 1) ≠
      phpPigeonPoly (R := ZMod p) (0 : Fin 2) (n := 1) := by
    intro heq
    have hv := congrArg (MvPolynomial.eval fun _ : Fin 2 × Fin 1 ↦ (0 : ZMod p)) heq
    simp [phpBoolPoly_def, phpPigeonPoly_def] at hv
  have hsub : {phpBoolPoly (R := ZMod p) (0 : Fin 2) (0 : Fin 1),
      phpPigeonPoly (R := ZMod p) (0 : Fin 2) (n := 1)} ⊆ negPHPSystem p 1 := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | h2
    · exact hmem₁
    · rw [Finset.mem_singleton.mp h2]; exact hmem₂
  have hcard2 : 2 ≤ (negPHPSystem p 1).card := by
    have hpair := Finset.card_pair hne
    exact hpair ▸ Finset.card_le_card hsub
  simp only [one_pow, Fintype.card_prod, Fintype.card_fin]
  omega

private lemma phpBoolPoly_ne_pos_linear_comb_int {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (n + 1)) (j : Fin n) :
    phpBoolPoly (R := ℤ) i j ≠
      (∑ k ∈ Finset.univ.erase j, phpRowPoly (R := ℤ) i j k) -
        MvPolynomial.X (i, j) * phpPigeonPoly (R := ℤ) i := by
  intro heq
  let k₀ : Fin n := if j.1 = 0 then ⟨1, hn⟩ else ⟨0, by omega⟩
  have hk₀ : k₀ ≠ j := fun h ↦ by
    by_cases hj0 : j.1 = 0
    · have hval : (1 : ℕ) = j.1 := by simpa [k₀, hj0] using congrArg Fin.val h
      omega
    · have hval : (0 : ℕ) = j.1 := by simpa [k₀, hj0] using congrArg Fin.val h
      exact hj0 hval.symm
  let a : Fin (n + 1) × Fin n → ℤ := fun v ↦ if v = (i, j) ∨ v = (i, k₀) then 1 else 0
  have hdiff := congrArg (MvPolynomial.eval a) heq
  rw [phpBoolPoly_def, phpBoolPoly_eq_linear_comb] at hdiff
  simp only [map_sub, map_neg, map_sum, map_mul, eval_phpRowPoly] at hdiff
  have hsum : (∑ x ∈ Finset.univ.erase j, a (i, j) * a (i, x)) = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk₀, Finset.mem_univ k₀⟩)]
    have h1 : a (i, j) * a (i, k₀) = 1 := by simp [a]
    have h2 : ∀ x ∈ (Finset.univ.erase j).erase k₀, a (i, j) * a (i, x) = 0 := fun x hx ↦ by
      simp [a, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1, (Finset.mem_erase.mp hx).1]
    rw [h1, Finset.sum_eq_zero h2, add_zero]
  rw [hsum] at hdiff
  omega

/-- Linear-combination identity for $x_{i, j}^2 - x_{i, j}$ and odd-characteristic sign
discrepancy:
1. Over any commutative ring `R`, the Boolean axiom $x_{i, j}^2 - x_{i, j}$ equals
   $-\sum_{k \ne j} Q_{i; j, k} - x_{i, j} Q_i$.
2. Over $\mathbb{Z}$ for $n \ge 2$, the unnegated sum
   $\sum_{k \ne j} Q_{i; j, k} - x_{i, j} Q_i$ differs from $x_{i, j}^2 - x_{i, j}$.
3. Over $\mathbb{F}_p$ for every prime $p \ne 2$ and $n \ge 2$, the unnegated sum
   $\sum_{k \ne j} Q_{i; j, k} - x_{i, j} Q_i$ differs from $x_{i, j}^2 - x_{i, j}$ in
   `MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)`. -/
theorem errata_3_boolean_identity_sign_repair :
    (∀ (R : Type*) [CommRing R] (n : ℕ) (i : Fin (n + 1)) (j : Fin n),
      phpBoolPoly (R := R) i j =
        -∑ k ∈ Finset.univ.erase j, phpRowPoly (R := R) i j k -
          MvPolynomial.X (i, j) * phpPigeonPoly (R := R) i) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ (i : Fin (n + 1)) (j : Fin n),
      phpBoolPoly (R := ℤ) i j ≠
        (∑ k ∈ Finset.univ.erase j, phpRowPoly (R := ℤ) i j k) -
          MvPolynomial.X (i, j) * phpPigeonPoly (R := ℤ) i) ∧
    (∀ {p n : ℕ}, p.Prime → p ≠ 2 → 2 ≤ n → ∀ (i : Fin (n + 1)) (j : Fin n),
      phpBoolPoly (R := ZMod p) i j ≠
        (∑ k ∈ Finset.univ.erase j, phpRowPoly (R := ZMod p) i j k) -
          MvPolynomial.X (i, j) * phpPigeonPoly (R := ZMod p) i) := by
  refine ⟨fun R inst n i j ↦ @phpBoolPoly_eq_linear_comb R inst n i j,
    fun hn i j ↦ phpBoolPoly_ne_pos_linear_comb_int hn i j, ?_⟩
  intro p n hp hp2 hn i j heq
  let k₀ : Fin n := if j.1 = 0 then ⟨1, hn⟩ else ⟨0, by omega⟩
  have hk₀ : k₀ ≠ j := fun h ↦ by
    by_cases hj0 : j.1 = 0
    · have hval : (1 : ℕ) = j.1 := by simpa [k₀, hj0] using congrArg Fin.val h
      omega
    · have hval : (0 : ℕ) = j.1 := by simpa [k₀, hj0] using congrArg Fin.val h
      exact hj0 hval.symm
  let a : Fin (n + 1) × Fin n → ZMod p := fun v ↦ if v = (i, j) ∨ v = (i, k₀) then 1 else 0
  have hdiff := congrArg (MvPolynomial.eval a) heq
  rw [phpBoolPoly_def, phpBoolPoly_eq_linear_comb] at hdiff
  simp only [map_sub, map_neg, map_sum, map_mul, eval_phpRowPoly] at hdiff
  have hsum : (∑ x ∈ Finset.univ.erase j, a (i, j) * a (i, x)) = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk₀, Finset.mem_univ k₀⟩)]
    have h1 : a (i, j) * a (i, k₀) = 1 := by simp [a]
    have h2 : ∀ x ∈ (Finset.univ.erase j).erase k₀, a (i, j) * a (i, x) = 0 := fun x hx ↦ by
      simp [a, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1, (Finset.mem_erase.mp hx).1]
    rw [h1, Finset.sum_eq_zero h2, add_zero]
  rw [hsum] at hdiff
  have hneg_one : (-1 : ZMod p) = 1 := sub_left_inj.mp hdiff
  have htwo : ((2 : ℕ) : ZMod p) = 0 := by
    calc ((2 : ℕ) : ZMod p) = 1 + 1 := by norm_cast
      _ = 0 := by nth_rw 1 [← hneg_one]; exact neg_add_cancel 1
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp htwo
  exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hdvd).symm

/-- Row-collision disjunction versus conjunction in $\mathrm{PHP}_n$: for every $p \in \mathbb{N}$
and $n = 2$, the Boolean assignment $a(i, j) = (i = 0)$ on $\mathrm{Fin}\,3 \times \mathrm{Fin}\,2$
maps pigeon $0$ to both distinct holes $0 \ne 1$, evaluates the repaired row-collision disjunction
`ModPFormula.bigOr phpRowPairs` to `true`, and evaluates the printed row-collision conjunction
`ModPFormula.bigAnd phpRowPairs` to `false`, whereas `phpFormula p n` (built with
`ModPFormula.bigOr phpRowPairs`) evaluates to `true` under every Boolean assignment. -/
theorem errata_4_php_row_disjunction_typo (p : ℕ) :
    let a : Fin 3 × Fin 2 → Bool := fun v ↦ decide (v.1 = 0)
    (0 : Fin 2) ≠ 1 ∧
    a (0, 0) = true ∧ a (0, 1) = true ∧
    (ModPFormula.bigOr (phpRowPairs (p := p) (n := 2))).eval a = true ∧
    (ModPFormula.bigAnd (phpRowPairs (p := p) (n := 2))).eval a = false ∧
    ∀ (n : ℕ) (b : Fin (n + 1) × Fin n → Bool), (phpFormula p n).eval b = true := by
  dsimp only
  let a : Fin 3 × Fin 2 → Bool := fun v ↦ decide (v.1 = 0)
  refine ⟨by decide, rfl, rfl, ?_, ?_, fun n b ↦ eval_phpFormula p n b⟩
  · rw [ModPFormula.eval_bigOr, List.any_eq_true]
    refine ⟨(ModPFormula.var (0, 0)).and (ModPFormula.var (0, 1)), ?_, rfl⟩
    rw [phpRowPairs_def]
    simp only [List.mem_flatMap]
    exact ⟨0, List.mem_finRange 0, 0, List.mem_finRange 0, 1, List.mem_finRange 1, by simp⟩
  · rw [ModPFormula.eval_bigAnd, Bool.eq_false_iff]
    intro hall
    have hmem : (ModPFormula.var (p := p) ((1 : Fin 3), (0 : Fin 2))).and
        (ModPFormula.var (1, 1)) ∈ phpRowPairs (p := p) (n := 2) := by
      rw [phpRowPairs_def]
      simp only [List.mem_flatMap]
      exact ⟨1, List.mem_finRange 1, 0, List.mem_finRange 0, 1, List.mem_finRange 1, by simp⟩
    exact Bool.false_ne_true (List.all_eq_true.mp hall _ hmem)

end NegPHPAndErrata

section RazborovBussAndEnsemble

/-- Razborov–Buss design existence theorem: for $n \ge 2$ and any $p \in \mathbb{N}$,
$\neg\mathcal{PHP}_n$ admits a degree-$\lfloor n / 2 \rfloor$ design over $\mathbb{Z}/p\mathbb{Z}$.
-/
@[nolint defsWithUnderscore]
noncomputable def razborov_buss_php_design (p : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    Design (ZMod p) (negPHPSystem p n) (n / 2) :=
  let h := exists_negPHP_half_design_linearMap (ZMod p) (le_trans (by decide : 1 ≤ 2) hn)
  { toLinearMap := Classical.choose h
    map_one' := (Classical.choose_spec h).1
    map_mul_mem' := (Classical.choose_spec h).2 }

/-- Structure of $(\neg\mathcal{PHP}_n)^\rho$ over a prime field $\mathbb{F}_p$:
1. $x_{i, j}^\rho = x_{i, j}$ if and only if $(i, j) \in D^\rho \times R^\rho$.
2. Every element of $(\neg\mathcal{PHP}_n)^\rho$ is either $0$ or the embedding of a polynomial
   in $\neg\mathcal{PHP}_{n_\rho}$, and conversely $\neg\mathcal{PHP}_{n_\rho}$ embeds into
   $(\neg\mathcal{PHP}_n)^\rho$. -/
theorem restrictedNegPHP_structure (p n : ℕ) [Fact p.Prime] (ρ : PartialInjection n) :
    (∀ (i : Fin (n + 1)) (j : Fin n),
      ρ.restrictVar (R := ZMod p) (i, j) = MvPolynomial.X (i, j) ↔
        i ∈ ρ.freeDom ∧ j ∈ ρ.freeRng) ∧
    (∀ f ∈ ρ.restrictedNegPHP (R := ZMod p),
      f = 0 ∨ ∃ h ∈ negPHPSystem p ρ.remSize, f = ρ.embedPoly h) ∧
    (∀ h ∈ negPHPSystem p ρ.remSize,
      ρ.embedPoly h ∈ ρ.restrictedNegPHP (R := ZMod p)) :=
  ⟨fun i j ↦ ρ.restrictVar_eq_X_iff (i := i) (j := j),
   fun f hf ↦ ρ.mem_restrictedNegPHP_iff (f := f) hf,
   fun h hh ↦ ρ.embedPoly_mem_restrictedNegPHP (h := h) hh⟩

/-- Construction of a degree-$d$ $\neg\mathcal{PHP}_n$-design $\omega = (\rho, L)$ from a partial
injective restriction $\rho$ and a degree-$d_L$ design $L$ ($d \le d_L$) for
$(\neg\mathcal{PHP}_n)^\rho$, defined on $\deg(g) \le d$ by $\omega(g) := L(g^\rho)$. -/
@[nolint defsWithUnderscore]
noncomputable def mkRestrictedPHPDesign {p n d d_L : ℕ} (hd : d ≤ d_L)
    (ρ : PartialInjection n)
    (L : Design (ZMod p) (ρ.restrictedNegPHP (R := ZMod p)) d_L) :
    Design (ZMod p) (negPHPSystem p n) d where
  toLinearMap :=
    { toFun := fun g ↦
        L.toLinearMap ⟨ρ.restrictPoly g.1,
          (MvPolynomial.mem_restrictTotalDegree _ d_L _).mpr
            (((ρ.totalDegree_restrictPoly_le g.1).trans
              ((MvPolynomial.mem_restrictTotalDegree _ d g.1).mp g.2)).trans hd)⟩
      map_add' := fun g₁ g₂ ↦ by
        have hsub : (⟨ρ.restrictPoly (g₁ + g₂).1,
              (MvPolynomial.mem_restrictTotalDegree _ d_L _).mpr
                (((ρ.totalDegree_restrictPoly_le (g₁ + g₂).1).trans
                  ((MvPolynomial.mem_restrictTotalDegree _ d (g₁ + g₂).1).mp (g₁ + g₂).2)).trans
                  hd)⟩ :
              MvPolynomial.restrictTotalDegree (Fin (n + 1) × Fin n) (ZMod p) d_L) =
            ⟨ρ.restrictPoly g₁.1, (MvPolynomial.mem_restrictTotalDegree _ d_L _).mpr
              (((ρ.totalDegree_restrictPoly_le g₁.1).trans
                ((MvPolynomial.mem_restrictTotalDegree _ d g₁.1).mp g₁.2)).trans hd)⟩ +
            ⟨ρ.restrictPoly g₂.1, (MvPolynomial.mem_restrictTotalDegree _ d_L _).mpr
              (((ρ.totalDegree_restrictPoly_le g₂.1).trans
                ((MvPolynomial.mem_restrictTotalDegree _ d g₂.1).mp g₂.2)).trans hd)⟩ :=
          Subtype.ext (map_add _ g₁.1 g₂.1)
        exact (congrArg L.toLinearMap hsub).trans (map_add L.toLinearMap _ _)
      map_smul' := fun c g ↦ by
        have hsub : (⟨ρ.restrictPoly (c • g).1,
              (MvPolynomial.mem_restrictTotalDegree _ d_L _).mpr
                (((ρ.totalDegree_restrictPoly_le (c • g).1).trans
                  ((MvPolynomial.mem_restrictTotalDegree _ d (c • g).1).mp (c • g).2)).trans
                  hd)⟩ :
              MvPolynomial.restrictTotalDegree (Fin (n + 1) × Fin n) (ZMod p) d_L) =
            c • ⟨ρ.restrictPoly g.1, (MvPolynomial.mem_restrictTotalDegree _ d_L _).mpr
              (((ρ.totalDegree_restrictPoly_le g.1).trans
                ((MvPolynomial.mem_restrictTotalDegree _ d g.1).mp g.2)).trans hd)⟩ :=
          Subtype.ext (map_smul _ c g.1)
        exact (congrArg L.toLinearMap hsub).trans ((map_smul L.toLinearMap c _).trans (by simp)) }
  map_one' := by
    have h1 : (⟨ρ.restrictPoly 1,
          (MvPolynomial.mem_restrictTotalDegree _ d_L _).mpr
            (((ρ.totalDegree_restrictPoly_le 1).trans (by simp)).trans hd)⟩ :
          MvPolynomial.restrictTotalDegree (Fin (n + 1) × Fin n) (ZMod p) d_L) =
        ⟨1, (MvPolynomial.mem_restrictTotalDegree _ d_L _).mpr (by simp)⟩ :=
      Subtype.ext (map_one _)
    exact (congrArg L.toLinearMap h1).trans L.map_one'
  map_mul_mem' := fun f hf g hfg ↦ by
    have hf_res : ρ.restrictPoly (R := ZMod p) f ∈ ρ.restrictedNegPHP (R := ZMod p) :=
      ρ.mem_restrictedNegPHP_image_iff.mpr ⟨f, hf, rfl⟩
    have hdeg_res :
        (ρ.restrictPoly (R := ZMod p) f * ρ.restrictPoly (R := ZMod p) g).totalDegree ≤ d_L := by
      rw [← map_mul]; exact ((ρ.totalDegree_restrictPoly_le (f * g)).trans hfg).trans hd
    have hsub : (⟨ρ.restrictPoly (f * g),
          (MvPolynomial.mem_restrictTotalDegree _ d_L _).mpr
            (((ρ.totalDegree_restrictPoly_le (f * g)).trans hfg).trans hd)⟩ :
          MvPolynomial.restrictTotalDegree (Fin (n + 1) × Fin n) (ZMod p) d_L) =
        ⟨ρ.restrictPoly f * ρ.restrictPoly g,
          (MvPolynomial.mem_restrictTotalDegree _ d_L _).mpr hdeg_res⟩ :=
      Subtype.ext (map_mul _ f g)
    exact (congrArg L.toLinearMap hsub).trans (L.map_mul_mem' _ hf_res _ hdeg_res)

/-- On polynomials of total degree at most $d$, `mkRestrictedPHPDesign hd ρ L` evaluates $g$ as
$L(g^\rho)$. -/
theorem mkRestrictedPHPDesign_eval_of_le {p n d d_L : ℕ} (hd : d ≤ d_L)
    (ρ : PartialInjection n)
    (L : Design (ZMod p) (ρ.restrictedNegPHP (R := ZMod p)) d_L)
    {g : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)} (hg : g.totalDegree ≤ d) :
    (mkRestrictedPHPDesign hd ρ L).eval g = L.eval (ρ.restrictPoly g) := by
  rw [(mkRestrictedPHPDesign hd ρ L).eval_of_le hg,
    L.eval_of_le (((ρ.totalDegree_restrictPoly_le g).trans hg).trans hd)]
  rfl

/-- Predicate characterizing degree-$d$ $\neg\mathcal{PHP}_n$-designs $\omega = (\rho_\omega,
L_\omega)$ belonging to Krajíček's ensemble $\Omega_{n, \epsilon}$ with residual hole count
$n_\rho = m$: $\rho$ is a partial injective restriction with $n_\rho = m$, $L$ is a
degree-$\lfloor n_\rho / 2 \rfloor$ design for $(\neg\mathcal{PHP}_n)^\rho$ ($d \le \lfloor n_\rho /
2 \rfloor$), and $\omega(g) = L(g^\rho)$ for all $\deg(g) \le d$. -/
@[expose, nolint defsWithUnderscore]
def IsOmegaDesign (p n m d : ℕ) (ω : Design (ZMod p) (negPHPSystem p n) d) : Prop :=
  ∃ (ρ : PartialInjection n)
    (L : Design (ZMod p) (ρ.restrictedNegPHP (R := ZMod p)) (ρ.remSize / 2))
    (hd : d ≤ ρ.remSize / 2),
    ρ.remSize = m ∧ ω = mkRestrictedPHPDesign hd ρ L

/-- Unfolding characterization of `IsOmegaDesign`. -/
theorem isOmegaDesign_iff {p n m d : ℕ} {ω : Design (ZMod p) (negPHPSystem p n) d} :
    IsOmegaDesign p n m d ω ↔
      ∃ (ρ : PartialInjection n)
        (L : Design (ZMod p) (ρ.restrictedNegPHP (R := ZMod p)) (ρ.remSize / 2))
        (hd : d ≤ ρ.remSize / 2),
        ρ.remSize = m ∧ ω = mkRestrictedPHPDesign hd ρ L :=
  Iff.rfl

/-- Existence of an ensemble design: whenever $2 \le m \le n$ and $2 d \le m$, there exists a
degree-$d$ $\neg\mathcal{PHP}_n$-design satisfying `IsOmegaDesign p n m d`. -/
theorem exists_omegaDesign {p n m d : ℕ} (hm_lo : 2 ≤ m) (hm_hi : m ≤ n) (hd : 2 * d ≤ m) :
    ∃ ω : Design (ZMod p) (negPHPSystem p n) d, IsOmegaDesign p n m d ω := by
  obtain ⟨ρ, hρ⟩ := exists_partialInjection_remSize hm_hi
  have hrem1 : 1 ≤ ρ.remSize := le_trans (by decide : 1 ≤ 2) (hρ ▸ hm_lo)
  have hd_half : 2 * (ρ.remSize / 2) ≤ ρ.remSize := Nat.mul_div_le ρ.remSize 2
  have hd_le : d ≤ ρ.remSize / 2 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [mul_comm, hρ]; exact hd)
  obtain ⟨L_lin, hL1, hLann⟩ :=
    exists_restrictedNegPHP_design_linearMap (ZMod p) ρ hrem1 (hd_half.trans (Nat.le_succ _))
  let L : Design (ZMod p) (ρ.restrictedNegPHP (R := ZMod p)) (ρ.remSize / 2) :=
    { toLinearMap := L_lin, map_one' := hL1, map_mul_mem' := hLann }
  exact ⟨mkRestrictedPHPDesign hd_le ρ L, ρ, L, hd_le, hρ, rfl⟩

private noncomputable def monomFromTuple {n d : ℕ} (k : Fin d → Option (Fin (n + 1) × Fin n)) :
    (Fin (n + 1) × Fin n) →₀ ℕ :=
  ∑ j : Fin d, match k j with
    | none => 0
    | some v => Finsupp.single v 1

private lemma exists_tuple_of_sum_le {n d : ℕ} :
    ∀ (k : ℕ) (m : (Fin (n + 1) × Fin n) →₀ ℕ),
      (m.sum fun _ e ↦ e) = k → k ≤ d →
      ∃ k_tup : Fin d → Option (Fin (n + 1) × Fin n), monomFromTuple k_tup = m := by
  intro k
  induction k generalizing d with
  | zero =>
    intro m hm _
    have hm0 : m = 0 := by
      ext v; by_contra hne
      have hle := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hne)
      change m v ≤ m.sum fun _ e ↦ e at hle
      have h0 : m v = 0 := by omega
      exact hne h0
    subst hm0
    exact ⟨fun _ ↦ none, by simp [monomFromTuple]⟩
  | succ k ih =>
    intro m hm hkd
    have hsupp : m.support.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : (m.sum fun _ e ↦ e) = 0 := by simp [Finsupp.sum, hemp]
      omega
    obtain ⟨v, hv⟩ := hsupp
    have hv_pos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    set m' : (Fin (n + 1) × Fin n) →₀ ℕ := m - Finsupp.single v 1
    have hm_eq : Finsupp.single v 1 + m' = m := by
      ext u; classical
      rcases eq_or_ne u v with rfl | hne
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same, m']; omega
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne, m']; omega
    have hm'_sum : (m'.sum fun _ e ↦ e) = k := by
      have hs := congrArg (fun x : (Fin (n + 1) × Fin n) →₀ ℕ ↦ x.sum fun _ e ↦ e) hm_eq
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hs
      change (Finsupp.single v 1).sum (fun _ e ↦ e) + (m'.sum fun _ e ↦ e) =
        m.sum fun _ e ↦ e at hs
      rw [Finsupp.sum_single_index rfl] at hs
      omega
    obtain ⟨k', hk'⟩ := ih (d := d') m' hm'_sum (by omega)
    refine ⟨Fin.cons (some v) k', ?_⟩
    dsimp only [monomFromTuple]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    change Finsupp.single v 1 + monomFromTuple k' = m
    rw [hk', hm_eq]

private lemma finite_design_negPHP (p : ℕ) [Fact p.Prime] (n d : ℕ) :
    Finite (Design (ZMod p) (negPHPSystem p n) d) := by
  refine Finite.of_injective
    (fun (ω : Design (ZMod p) (negPHPSystem p n) d)
      (k : Fin d → Option (Fin (n + 1) × Fin n)) ↦
        ω.eval (MvPolynomial.monomial (monomFromTuple k) 1)) ?_
  intro ω₁ ω₂ hfun
  apply Design.ext
  ext ⟨g, hg⟩
  rw [Design.toLinearMap_apply, Design.toLinearMap_apply]
  dsimp only
  have hg_deg : g.totalDegree ≤ d := (MvPolynomial.mem_restrictTotalDegree _ d g).mp hg
  have hterm_deg : ∀ m ∈ g.support, (MvPolynomial.monomial m (g.coeff m)).totalDegree ≤ d :=
    fun m hm ↦ (MvPolynomial.totalDegree_monomial_le m _).trans
      ((MvPolynomial.le_totalDegree hm).trans hg_deg)
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  rw [ω₁.eval_sum g.support _ hterm_deg, ω₂.eval_sum g.support _ hterm_deg]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_sum : (m.sum fun _ e ↦ e) ≤ d := (MvPolynomial.le_totalDegree hm).trans hg_deg
  have hm1_deg : (MvPolynomial.monomial m (1 : ZMod p)).totalDegree ≤ d :=
    (MvPolynomial.totalDegree_monomial_le m 1).trans hm_sum
  obtain ⟨k, hk⟩ := exists_tuple_of_sum_le (m.sum fun _ e ↦ e) m rfl hm_sum
  have hmon_eq : MvPolynomial.monomial m (g.coeff m) =
      g.coeff m • MvPolynomial.monomial m (1 : ZMod p) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hk_eval : ω₁.eval (MvPolynomial.monomial m 1) = ω₂.eval (MvPolynomial.monomial m 1) := by
    simpa [hk] using congrFun hfun k
  rw [hmon_eq, ω₁.eval_smul _ hm1_deg, ω₂.eval_smul _ hm1_deg, hk_eval]

/-- The finite ensemble $\Omega_{n, \epsilon}$ (parameterized by residual hole count $m = n_\rho$
and query degree $d$) consisting of all degree-$d$ $\neg\mathcal{PHP}_n$-designs over $\mathbb{F}_p$
induced by a partial injection $\rho$ with $n_\rho = m$ and a degree-$\lfloor n_\rho / 2 \rfloor$
design $L$ for $(\neg\mathcal{PHP}_n)^\rho$. -/
@[nolint defsWithUnderscore]
noncomputable def omegaEnsemble (p : ℕ) [Fact p.Prime] (n m d : ℕ) :
    Finset (Design (ZMod p) (negPHPSystem p n) d) :=
  let hsub : Finite {ω : Design (ZMod p) (negPHPSystem p n) d // IsOmegaDesign p n m d ω} :=
    @Subtype.finite _ (finite_design_negPHP p n d) _
  (@Set.toFinite _ {ω | IsOmegaDesign p n m d ω} hsub).toFinset

/-- Membership in `omegaEnsemble p n m d` is equivalent to `IsOmegaDesign p n m d`. -/
@[simp]
theorem mem_omegaEnsemble_iff {p : ℕ} [Fact p.Prime] {n m d : ℕ}
    {ω : Design (ZMod p) (negPHPSystem p n) d} :
    ω ∈ omegaEnsemble p n m d ↔ IsOmegaDesign p n m d ω :=
  Set.Finite.mem_toFinset _

/-- Nonemptiness of `omegaEnsemble p n m d`: whenever $2 \le m \le n$ and $2 d \le m$, the finite
design ensemble `omegaEnsemble p n m d` is nonempty. -/
theorem omegaEnsemble_nonempty {p : ℕ} [Fact p.Prime] {n m d : ℕ}
    (hm_lo : 2 ≤ m) (hm_hi : m ≤ n) (hd : 2 * d ≤ m) :
    (omegaEnsemble p n m d).Nonempty := by
  obtain ⟨ω, hω⟩ := exists_omegaDesign hm_lo hm_hi hd
  exact ⟨ω, mem_omegaEnsemble_iff.mpr hω⟩

end RazborovBussAndEnsemble

section ConflictTreeLemma

private lemma card_support_le_pow {p n d : ℕ}
    {g : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)} (hg : g.totalDegree ≤ d) :
    g.support.card ≤ ((n + 1) * n + 1) ^ d := by
  classical
  have hsub : g.support ⊆ Finset.univ.image (monomFromTuple (n := n) (d := d)) := by
    intro m hm
    obtain ⟨k, hk⟩ := exists_tuple_of_sum_le (m.sum fun _ e ↦ e) m rfl
      ((MvPolynomial.le_totalDegree hm).trans hg)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
  calc g.support.card ≤ (Finset.univ.image (monomFromTuple (n := n) (d := d))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin d → Option (Fin (n + 1) × Fin n))).card :=
        Finset.card_image_le
    _ = ((n + 1) * n + 1) ^ d := by
        simp [Fintype.card_option, Fintype.card_prod, Nat.add_comm]

private lemma sum_map_toList' {α β : Type*} [AddCommMonoid β] (s : Finset α)
    (f : α → β) : (s.toList.map f).sum = ∑ x ∈ s, f x :=
  Finset.sum_map_toList s f

private noncomputable def monomToList {n : ℕ} (m : (Fin (n + 1) × Fin n) →₀ ℕ) :
    List (Fin (n + 1) × Fin n) :=
  m.support.toList.flatMap fun v ↦ List.replicate (m v) v

private lemma length_monomToList {n : ℕ} (m : (Fin (n + 1) × Fin n) →₀ ℕ) :
    (monomToList m).length = m.sum fun _ e ↦ e := by
  dsimp only [monomToList]
  rw [List.length_flatMap, Finsupp.sum]
  simp only [List.length_replicate]
  exact sum_map_toList' m.support (fun v ↦ m v)

private lemma list_prod_flatMap {α β : Type*} [Monoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).prod = (l.map fun a ↦ (f a).prod).prod := by
  induction l <;> simp [*]

private lemma prod_X_monomToList {p n : ℕ} (m : (Fin (n + 1) × Fin n) →₀ ℕ) :
    ((monomToList m).map (fun v ↦ (MvPolynomial.X v :
      MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)))).prod = MvPolynomial.monomial m 1 := by
  dsimp only [monomToList]
  rw [List.map_flatMap, list_prod_flatMap]
  have hterm : ∀ v : Fin (n + 1) × Fin n,
      ((List.replicate (m v) v).map (fun u ↦ (MvPolynomial.X u :
        MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)))).prod =
        MvPolynomial.monomial (Finsupp.single v (m v)) 1 := by
    intro v
    rw [List.map_replicate, List.prod_replicate, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow]
    congr 1; ext u; simp [mul_comm]
  simp_rw [hterm]
  have hprod : ∀ l : List (Fin (n + 1) × Fin n),
      (l.map fun v ↦ (MvPolynomial.monomial (Finsupp.single v (m v)) (1 : ZMod p))).prod =
        MvPolynomial.monomial (l.map fun v ↦ Finsupp.single v (m v)).sum 1 := by
    intro l; induction l with
    | nil => simp [MvPolynomial.monomial_zero']
    | cons v vs ih => simp [ih, MvPolynomial.monomial_mul_monomial]
  rw [hprod, sum_map_toList']
  exact congrArg (fun s ↦ MvPolynomial.monomial s (1 : ZMod p)) (Finsupp.sum_single m)

private noncomputable def varWalkTree {p n d : ℕ} (v_def : Fin (n + 1) × Fin n)
    (g' : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)) :
    MvPolynomial (Fin (n + 1) × Fin n) (ZMod p) → List (Fin (n + 1) × Fin n) →
      PolyTree (ZMod p) (Fin (n + 1) × Fin n) d (Fin (n + 1) × Fin n)
  | _, [] => .leaf v_def
  | acc, v :: vs =>
    if hdeg : (MvPolynomial.X v : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)).totalDegree ≤ d ∧
        acc.totalDegree ≤ d ∧ (acc * MvPolynomial.X v).totalDegree ≤ d ∧
        (acc * g').totalDegree ≤ d ∧ (acc * MvPolynomial.X v * g').totalDegree ≤ d then
      .branch ⟨MvPolynomial.X v, (MvPolynomial.mem_restrictTotalDegree _ d _).mpr hdeg.1⟩
        fun a_v ↦ .branch ⟨acc, (MvPolynomial.mem_restrictTotalDegree _ d _).mpr hdeg.2.1⟩
          fun a_acc ↦ .branch ⟨acc * MvPolynomial.X v,
            (MvPolynomial.mem_restrictTotalDegree _ d _).mpr hdeg.2.2.1⟩
            fun a_accv ↦ .branch ⟨acc * g',
              (MvPolynomial.mem_restrictTotalDegree _ d _).mpr hdeg.2.2.2.1⟩
              fun a_accg ↦ .branch ⟨acc * MvPolynomial.X v * g',
                (MvPolynomial.mem_restrictTotalDegree _ d _).mpr hdeg.2.2.2.2⟩
                fun a_accvg ↦
                  if a_v * a_accg ≠ a_accvg ∨ a_v * a_acc ≠ a_accv then
                    .leaf v
                  else
                    varWalkTree v_def g' (acc * MvPolynomial.X v) vs
    else
      .leaf v_def

private lemma heightLE_varWalkTree {p n d : ℕ} (v_def : Fin (n + 1) × Fin n)
    (g' acc : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)) (vs : List (Fin (n + 1) × Fin n)) :
    (varWalkTree (d := d) v_def g' acc vs).HeightLE (5 * vs.length) := by
  induction vs generalizing acc with
  | nil => simp [varWalkTree]
  | cons v vs ih =>
    dsimp only [varWalkTree]
    split_ifs with hdeg
    · simp only [List.length_cons, Nat.mul_succ]
      rw [show 5 * vs.length + 5 = (5 * vs.length + 4) + 1 by omega]
      intro a_v; rw [PolyTree.heightLE_succ_branch]; intro a_acc
      rw [PolyTree.heightLE_succ_branch]; intro a_accv
      rw [PolyTree.heightLE_succ_branch]; intro a_accg
      rw [PolyTree.heightLE_succ_branch]; intro a_accvg
      split_ifs
      · simp
      · exact ih (acc * MvPolynomial.X v)
    · simp

private lemma eval_varWalkTree {p n d : ℕ} [Fact p.Prime] (v_def : Fin (n + 1) × Fin n)
    {F : Finset (MvPolynomial (Fin (n + 1) × Fin n) (ZMod p))}
    (ω : Design (ZMod p) F d) (g' acc : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p))
    (vs : List (Fin (n + 1) × Fin n))
    (hacc : ω.eval (acc * g') = ω.eval acc * ω.eval g')
    (hdeg_all : (acc * (vs.map fun v ↦ (MvPolynomial.X v :
      MvPolynomial (Fin (n + 1) × Fin n) (ZMod p))).prod * g').totalDegree ≤ d ∧
      (acc * (vs.map fun v ↦ (MvPolynomial.X v :
        MvPolynomial (Fin (n + 1) × Fin n) (ZMod p))).prod).totalDegree ≤ d)
    (hne : ω.eval (acc * (vs.map fun v ↦ (MvPolynomial.X v :
        MvPolynomial (Fin (n + 1) × Fin n) (ZMod p))).prod * g') ≠
      ω.eval (acc * (vs.map fun v ↦ (MvPolynomial.X v :
        MvPolynomial (Fin (n + 1) × Fin n) (ZMod p))).prod) * ω.eval g') :
    let v := (varWalkTree (d := d) v_def g' acc vs).eval ω.toLinearMap
    ∃ h : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p),
      (MvPolynomial.X v : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)).totalDegree ≤ d ∧
      h.totalDegree ≤ d ∧ (MvPolynomial.X v * h).totalDegree ≤ d ∧
      ω.eval (MvPolynomial.X v) * ω.eval h ≠ ω.eval (MvPolynomial.X v * h) := by
  induction vs generalizing acc with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one] at hne
    exact False.elim (hne hacc)
  | cons v vs ih =>
    have hprod_ne : acc * (MvPolynomial.X v *
        (vs.map fun u ↦ (MvPolynomial.X u : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p))).prod) *
        g' ≠ 0 := by
      intro h0
      apply hne
      simp only [List.map_cons, List.prod_cons, h0, ω.eval_zero]
      have h0' : acc * (MvPolynomial.X v *
          (vs.map fun u ↦ (MvPolynomial.X u : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p))).prod) =
          0 := by
        by_contra hnz
        have hg0 : g' = 0 := (mul_eq_zero.mp h0).resolve_left hnz
        apply hne
        simp [hg0, ω.eval_zero]
      rw [h0', ω.eval_zero, zero_mul]
    have hdeg_check :
        (MvPolynomial.X v : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)).totalDegree ≤ d ∧
        acc.totalDegree ≤ d ∧ (acc * MvPolynomial.X v).totalDegree ≤ d ∧
        (acc * g').totalDegree ≤ d ∧ (acc * MvPolynomial.X v * g').totalDegree ≤ d := by
      obtain ⟨hd1, hd2⟩ := hdeg_all
      simp only [List.map_cons, List.prod_cons] at hd1 hd2 hprod_ne
      have h1 : acc * (MvPolynomial.X v * (vs.map _).prod) ≠ 0 := left_ne_zero_of_mul hprod_ne
      have hg'_ne : g' ≠ 0 := right_ne_zero_of_mul hprod_ne
      have hacc_ne : acc ≠ 0 := left_ne_zero_of_mul h1
      have h2 : MvPolynomial.X v * (vs.map _).prod ≠ 0 := right_ne_zero_of_mul h1
      have hXv_ne : (MvPolynomial.X v : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)) ≠ 0 :=
        left_ne_zero_of_mul h2
      have hd_prod1 := MvPolynomial.totalDegree_mul_of_isDomain h1 hg'_ne
      have hd_prod2 := MvPolynomial.totalDegree_mul_of_isDomain hacc_ne h2
      have hd_prod3 := MvPolynomial.totalDegree_mul_of_isDomain hXv_ne (right_ne_zero_of_mul h2)
      have hacc_Xv_ne : acc * MvPolynomial.X v ≠ 0 := mul_ne_zero hacc_ne hXv_ne
      have hd_aX := MvPolynomial.totalDegree_mul_of_isDomain hacc_ne hXv_ne
      have hd_ag := MvPolynomial.totalDegree_mul_of_isDomain hacc_ne hg'_ne
      have hd_aXg := MvPolynomial.totalDegree_mul_of_isDomain hacc_Xv_ne hg'_ne
      omega
    dsimp only [varWalkTree]
    rw [dite_eq_left hdeg_check]
    simp only [PolyTree.eval_branch, Design.toLinearMap_apply]
    by_cases hstep : ω.eval (MvPolynomial.X v) * ω.eval (acc * g') ≠
        ω.eval (acc * MvPolynomial.X v * g') ∨
        ω.eval (MvPolynomial.X v) * ω.eval acc ≠ ω.eval (acc * MvPolynomial.X v)
    · rw [ite_eq_left hstep, PolyTree.eval_leaf]
      rcases hstep with h1 | h2
      · refine ⟨acc * g', hdeg_check.1, hdeg_check.2.2.2.1, ?_, ?_⟩
        · simpa [mul_left_comm, mul_assoc] using hdeg_check.2.2.2.2
        · simpa [mul_left_comm, mul_assoc] using h1
      · refine ⟨acc, hdeg_check.1, hdeg_check.2.1, ?_, ?_⟩
        · simpa [mul_comm] using hdeg_check.2.2.1
        · simpa [mul_comm] using h2
    · rw [ite_eq_right hstep]
      push Not at hstep
      have hacc_next : ω.eval (acc * MvPolynomial.X v * g') =
          ω.eval (acc * MvPolynomial.X v) * ω.eval g' := by
        rw [← hstep.1, hacc, ← hstep.2]
        ring
      have hdeg_next :
          (acc * MvPolynomial.X v * (vs.map fun u ↦ (MvPolynomial.X u :
            MvPolynomial (Fin (n + 1) × Fin n) (ZMod p))).prod * g').totalDegree ≤ d ∧
          (acc * MvPolynomial.X v * (vs.map fun u ↦ (MvPolynomial.X u :
            MvPolynomial (Fin (n + 1) × Fin n) (ZMod p))).prod).totalDegree ≤ d := by
        simpa [List.map_cons, List.prod_cons, mul_assoc] using hdeg_all
      have hne_next : ω.eval (acc * MvPolynomial.X v * (vs.map fun u ↦ (MvPolynomial.X u :
            MvPolynomial (Fin (n + 1) × Fin n) (ZMod p))).prod * g') ≠
          ω.eval (acc * MvPolynomial.X v * (vs.map fun u ↦ (MvPolynomial.X u :
            MvPolynomial (Fin (n + 1) × Fin n) (ZMod p))).prod) * ω.eval g' := by
        simpa [List.map_cons, List.prod_cons, mul_assoc] using hne
      exact ih (acc * MvPolynomial.X v) hacc_next hdeg_next hne_next

private lemma stepLeafPair_term_mem {p n d : ℕ} [Fact p.Prime]
    {g g' : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)}
    (hdeg : g.totalDegree ≤ d ∧ g'.totalDegree ≤ d ∧ (g * g').totalDegree ≤ d)
    (m : (Fin (n + 1) × Fin n) →₀ ℕ) (a_g' : ZMod p) :
    g.coeff m • (MvPolynomial.monomial m 1 * g' -
      MvPolynomial.C a_g' * MvPolynomial.monomial m 1) ∈
      MvPolynomial.restrictTotalDegree (Fin (n + 1) × Fin n) (ZMod p) d := by
  refine (MvPolynomial.mem_restrictTotalDegree _ d _).mpr ?_
  by_cases hm : m ∈ g.support
  · have hm_deg : (MvPolynomial.monomial m (1 : ZMod p)).totalDegree ≤ d :=
      (MvPolynomial.totalDegree_monomial_le m (1 : ZMod p)).trans
        ((MvPolynomial.le_totalDegree hm).trans hdeg.1)
    have hmg'_deg :
        (MvPolynomial.monomial m (1 : ZMod p) * g').totalDegree ≤ d := by
      by_cases hg'0 : g' = 0
      · simp [hg'0]
      · have hmul_g := MvPolynomial.totalDegree_mul_of_isDomain
          ((MvPolynomial.monomial_eq_zero (s := m) (b := (1 : ZMod p))).not.mpr
            one_ne_zero) hg'0
        have hgg_ne : g * g' ≠ 0 :=
          mul_ne_zero (MvPolynomial.support_nonempty.mp ⟨m, hm⟩) hg'0
        have hmul_gg := MvPolynomial.totalDegree_mul_of_isDomain
          (MvPolynomial.support_nonempty.mp ⟨m, hm⟩) hg'0
        have hm_le_g : m.sum (fun _ e ↦ e) ≤ g.totalDegree :=
          MvPolynomial.le_totalDegree hm
        have hm1_eq : (MvPolynomial.monomial m (1 : ZMod p)).totalDegree =
            m.sum (fun _ e ↦ e) :=
          MvPolynomial.totalDegree_monomial m one_ne_zero
        omega
    refine (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le hmg'_deg ?_))
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by simpa [MvPolynomial.totalDegree_C] using hm_deg)
  · simp [MvPolynomial.notMem_support_iff.mp hm]

private noncomputable def stepLeafPair {p n d : ℕ} [Fact p.Prime]
    (v_def : Fin (n + 1) × Fin n)
    (pair : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p) ×
      MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)) :
    PolyTree (ZMod p) (Fin (n + 1) × Fin n) d (Fin (n + 1) × Fin n) := by
  classical
  let g := pair.1
  let g' := pair.2
  if hdeg : g.totalDegree ≤ d ∧ g'.totalDegree ≤ d ∧ (g * g').totalDegree ≤ d then
    let m_def : (Fin (n + 1) × Fin n) →₀ ℕ := 0
    let f_q : ((Fin (n + 1) × Fin n) →₀ ℕ) → ZMod p →
        MvPolynomial.restrictTotalDegree (Fin (n + 1) × Fin n) (ZMod p) d :=
      fun m a_g' ↦
        ⟨g.coeff m • (MvPolynomial.monomial m 1 * g' -
            MvPolynomial.C a_g' * MvPolynomial.monomial m 1),
          stepLeafPair_term_mem hdeg m a_g'⟩
    exact .branch ⟨g', (MvPolynomial.mem_restrictTotalDegree _ d _).mpr hdeg.2.1⟩ fun a_g' ↦
      (PolyTree.binarySearchIndex m_def (fun m ↦ f_q m a_g') g.support.toList).bind
        fun m ↦ if hm_len : (monomToList m).length ≤ d then
          varWalkTree v_def g' 1 (monomToList m)
        else .leaf v_def
  else
    exact .leaf v_def

/-- Refinement of conflict-pair decision trees to unassigned variable pairs: let $T$ be a $(d, e)$
polynomial decision tree over $\mathbb{F}_p^{\le d}[\mathrm{Var}(\neg\mathcal{PHP}_n)]$ outputting
candidate pairs $(g, g')$. Then there is a $(d, e')$-tree $T'$ with
$e' \le e + 1 + d \lceil \log_2 ((n + 1) n + 1) \rceil + 5 d$ ($= e + O(d \log n)$) such that for
any $\omega = \mathrm{mkRestrictedPHPDesign}\;hd\;\rho\;L$ ($d \le d_L$), if $T(\omega)$ is a
conflict pair for $\omega$, then $T'(\omega) \in D^\rho \times R^\rho$. -/
theorem conflict_tree_to_free_pair {p n d e : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (T : PolyTree (ZMod p) (Fin (n + 1) × Fin n) d
      (MvPolynomial (Fin (n + 1) × Fin n) (ZMod p) ×
       MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)))
    (hT : T.HeightLE e) :
    ∃ T' : PolyTree (ZMod p) (Fin (n + 1) × Fin n) d (Fin (n + 1) × Fin n),
      T'.HeightLE (e + (1 + (d * Nat.clog 2 ((n + 1) * n + 1) + 5 * d))) ∧
      ∀ {d_L : ℕ} {ω : Design (ZMod p) (negPHPSystem p n) d}
        {ρ : PartialInjection n}
        {L : Design (ZMod p) (ρ.restrictedNegPHP (R := ZMod p)) d_L}
        (hd : d ≤ d_L),
        ω = mkRestrictedPHPDesign hd ρ L →
        ω.IsConflictPair (T.eval ω.toLinearMap).1 (T.eval ω.toLinearMap).2 →
        (T'.eval ω.toLinearMap).1 ∈ ρ.freeDom ∧ (T'.eval ω.toLinearMap).2 ∈ ρ.freeRng := by
  classical
  let v_def : Fin (n + 1) × Fin n := (0, ⟨0, hn⟩)
  let m_def : (Fin (n + 1) × Fin n) →₀ ℕ := 0
  refine ⟨T.bind (stepLeafPair v_def), hT.bind fun pair ↦ ?_, ?_⟩
  · dsimp only [stepLeafPair]
    split_ifs with hdeg
    · rw [Nat.add_comm 1, PolyTree.heightLE_succ_branch]
      intro a_g'
      have hclog : Nat.clog 2 pair.1.support.toList.length ≤
          d * Nat.clog 2 ((n + 1) * n + 1) := by
        rw [Finset.length_toList]
        calc Nat.clog 2 pair.1.support.card
            ≤ Nat.clog 2 (((n + 1) * n + 1) ^ d) :=
              Nat.clog_mono_right 2 (card_support_le_pow (n := n) hdeg.1)
          _ ≤ Nat.clog 2 ((2 ^ Nat.clog 2 ((n + 1) * n + 1)) ^ d) :=
              Nat.clog_mono_right 2 (Nat.pow_le_pow_left
                (Nat.le_pow_clog (by decide) _) d)
          _ = d * Nat.clog 2 ((n + 1) * n + 1) := by
              rw [← pow_mul, Nat.mul_comm _ d, Nat.clog_pow _ _ (by decide)]
      refine (PolyTree.HeightLE.bind (e₂ := 5 * d)
        (PolyTree.heightLE_binarySearchIndex _ _ _) fun m ↦ ?_).mono ?_
      · split_ifs with hm_len
        · exact (heightLE_varWalkTree v_def pair.2 1 (monomToList m)).mono
            (Nat.mul_le_mul_left 5 hm_len)
        · exact PolyTree.heightLE_leaf _ v_def
      · omega
    · exact PolyTree.heightLE_leaf _ v_def
  · intro d_L ω ρ L hd hω_eq hconf
    rw [PolyTree.eval_bind]
    set pair := T.eval ω.toLinearMap
    obtain ⟨hg_deg, hg'_deg, hgg'_deg, hne_conf⟩ := hconf
    have hdeg_ok : pair.1.totalDegree ≤ d ∧ pair.2.totalDegree ≤ d ∧
        (pair.1 * pair.2).totalDegree ≤ d := ⟨hg_deg, hg'_deg, hgg'_deg⟩
    dsimp only [stepLeafPair]
    rw [dite_eq_left hdeg_ok, PolyTree.eval_branch, Design.toLinearMap_apply, PolyTree.eval_bind]
    let f_q : ((Fin (n + 1) × Fin n) →₀ ℕ) →
        MvPolynomial.restrictTotalDegree (Fin (n + 1) × Fin n) (ZMod p) d :=
      fun m ↦ ⟨pair.1.coeff m • (MvPolynomial.monomial m 1 * pair.2 -
          MvPolynomial.C (ω.eval pair.2) * MvPolynomial.monomial m 1),
        stepLeafPair_term_mem hdeg_ok m (ω.eval pair.2)⟩
    have hsum_ne : ω.toLinearMap (pair.1.support.toList.map f_q).sum ≠ 0 := by
      have hval_eq : (pair.1.support.toList.map f_q).sum.1 =
          pair.1 * pair.2 - MvPolynomial.C (ω.eval pair.2) * pair.1 := by
        have hlist_sum : (pair.1.support.toList.map f_q).sum.1 =
            ∑ m ∈ pair.1.support, (f_q m).1 := by
          have h1 : (pair.1.support.toList.map f_q).sum.1 =
              (pair.1.support.toList.map fun m ↦ (f_q m).1).sum := by
            induction pair.1.support.toList with
            | nil => rfl
            | cons x xs ih => simp [ih]
          rw [h1]
          exact sum_map_toList' pair.1.support (fun m ↦ (f_q m).1)
        rw [hlist_sum]
        conv_rhs => rw [pair.1.as_sum]
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [f_q]
        rw [MvPolynomial.smul_eq_C_mul, mul_sub, ← mul_assoc, MvPolynomial.C_mul_monomial,
          mul_one, mul_left_comm (MvPolynomial.C (pair.1.coeff m)), MvPolynomial.C_mul_monomial,
          mul_one]
      have hsub_deg :
          (pair.1 * pair.2 - MvPolynomial.C (ω.eval pair.2) * pair.1).totalDegree ≤ d :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le hgg'_deg
          ((MvPolynomial.totalDegree_mul _ _).trans
            (by simpa [MvPolynomial.totalDegree_C] using hg_deg)))
      have hsub_eq : (pair.1.support.toList.map f_q).sum =
          ⟨pair.1 * pair.2 - MvPolynomial.C (ω.eval pair.2) * pair.1,
            (MvPolynomial.mem_restrictTotalDegree _ d _).mpr hsub_deg⟩ :=
        Subtype.ext hval_eq
      have hsub_eval : ω.eval (pair.1 * pair.2 - MvPolynomial.C (ω.eval pair.2) * pair.1) =
          ω.eval (pair.1 * pair.2) - ω.eval pair.2 * ω.eval pair.1 := by
        have hc_deg : (MvPolynomial.C (ω.eval pair.2) * pair.1).totalDegree ≤ d :=
          (MvPolynomial.totalDegree_mul _ _).trans
            (by simpa [MvPolynomial.totalDegree_C] using hg_deg)
        have hlin : ω.toLinearMap (⟨pair.1 * pair.2 - MvPolynomial.C (ω.eval pair.2) * pair.1,
            (MvPolynomial.mem_restrictTotalDegree _ d _).mpr hsub_deg⟩) =
            ω.toLinearMap
              ⟨pair.1 * pair.2, (MvPolynomial.mem_restrictTotalDegree _ d _).mpr hgg'_deg⟩ -
            ω.toLinearMap ⟨MvPolynomial.C (ω.eval pair.2) * pair.1,
              (MvPolynomial.mem_restrictTotalDegree _ d _).mpr hc_deg⟩ := by
          rw [← map_sub]; rfl
        have h0 := Design.toLinearMap_apply (ω := ω)
          ⟨pair.1 * pair.2 - MvPolynomial.C (ω.eval pair.2) * pair.1,
            (MvPolynomial.mem_restrictTotalDegree _ d _).mpr hsub_deg⟩
        rw [← h0, hlin, Design.toLinearMap_apply, Design.toLinearMap_apply]
        dsimp only
        rw [MvPolynomial.C_mul', ω.eval_smul _ hg_deg]
      rw [hsub_eq, Design.toLinearMap_apply, hsub_eval, sub_ne_zero]
      intro heq; apply hne_conf; rw [mul_comm, heq]
    obtain ⟨hm_mem, hm_ne⟩ := PolyTree.binarySearchIndex_spec
      m_def f_q pair.1.support.toList ω.toLinearMap hsum_ne
    set m₀ := (PolyTree.binarySearchIndex m_def
      f_q pair.1.support.toList).eval ω.toLinearMap
    have hm₀_supp : m₀ ∈ pair.1.support := Finset.mem_toList.mp hm_mem
    have hm₀_len : (monomToList m₀).length ≤ d := by
      rw [length_monomToList]
      exact (MvPolynomial.le_totalDegree hm₀_supp).trans hg_deg
    rw [dite_eq_left hm₀_len]
    have hm₀_u_ne : ω.eval (MvPolynomial.monomial m₀ 1 * pair.2) ≠
        ω.eval (MvPolynomial.monomial m₀ 1) * ω.eval pair.2 := by
      intro heq
      have hm_ne' : ω.toLinearMap (f_q m₀) ≠ 0 := hm_ne
      apply hm_ne'
      rw [Design.toLinearMap_apply]
      dsimp only [f_q]
      have hm_deg : (MvPolynomial.monomial m₀ (1 : ZMod p) * pair.2).totalDegree ≤ d := by
        by_cases hg'0 : pair.2 = 0
        · simp [hg'0]
        · have hmul_g := MvPolynomial.totalDegree_mul_of_isDomain
            ((MvPolynomial.monomial_eq_zero (s := m₀) (b := (1 : ZMod p))).not.mpr one_ne_zero)
            hg'0
          have hmul_gg := MvPolynomial.totalDegree_mul_of_isDomain
            (MvPolynomial.support_nonempty.mp ⟨m₀, hm₀_supp⟩) hg'0
          have hm_le_g : m₀.sum (fun _ e ↦ e) ≤ pair.1.totalDegree :=
            MvPolynomial.le_totalDegree hm₀_supp
          have hm1_eq : (MvPolynomial.monomial m₀ (1 : ZMod p)).totalDegree =
              m₀.sum (fun _ e ↦ e) :=
            MvPolynomial.totalDegree_monomial m₀ one_ne_zero
          omega
      have hc_deg :
          (MvPolynomial.C (ω.eval pair.2) * MvPolynomial.monomial m₀ (1 : ZMod p)).totalDegree ≤
            d := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_monomial_le m₀ 1).trans
          ((MvPolynomial.le_totalDegree hm₀_supp).trans hg_deg)
      have hlin : ω.toLinearMap (⟨MvPolynomial.monomial m₀ (1 : ZMod p) * pair.2 -
          MvPolynomial.C (ω.eval pair.2) * MvPolynomial.monomial m₀ (1 : ZMod p),
          (MvPolynomial.mem_restrictTotalDegree _ d _).mpr
            ((MvPolynomial.totalDegree_sub _ _).trans (max_le hm_deg hc_deg))⟩) =
          ω.toLinearMap ⟨MvPolynomial.monomial m₀ (1 : ZMod p) * pair.2,
            (MvPolynomial.mem_restrictTotalDegree _ d _).mpr hm_deg⟩ -
          ω.toLinearMap ⟨MvPolynomial.C (ω.eval pair.2) * MvPolynomial.monomial m₀ (1 : ZMod p),
            (MvPolynomial.mem_restrictTotalDegree _ d _).mpr hc_deg⟩ := by
        rw [← map_sub]; rfl
      have h0 := Design.toLinearMap_apply (ω := ω)
        ⟨MvPolynomial.monomial m₀ (1 : ZMod p) * pair.2 -
          MvPolynomial.C (ω.eval pair.2) * MvPolynomial.monomial m₀ (1 : ZMod p),
          (MvPolynomial.mem_restrictTotalDegree _ d _).mpr
            ((MvPolynomial.totalDegree_sub _ _).trans (max_le hm_deg hc_deg))⟩
      have hsub_m_deg : (MvPolynomial.monomial m₀ (1 : ZMod p) * pair.2 -
          MvPolynomial.C (ω.eval pair.2) * MvPolynomial.monomial m₀ (1 : ZMod p)).totalDegree ≤ d :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le hm_deg hc_deg)
      have hm1_deg : (MvPolynomial.monomial m₀ (1 : ZMod p)).totalDegree ≤ d :=
        (MvPolynomial.totalDegree_monomial_le m₀ 1).trans
          ((MvPolynomial.le_totalDegree hm₀_supp).trans hg_deg)
      rw [ω.eval_smul _ hsub_m_deg, ← h0, hlin,
        Design.toLinearMap_apply, Design.toLinearMap_apply]
      dsimp only
      rw [MvPolynomial.C_mul', ω.eval_smul _ hm1_deg, heq,
        mul_comm (ω.eval pair.2), sub_self, mul_zero]
    have hprod_eq := prod_X_monomToList (p := p) (n := n) m₀
    have hdeg_walk :
        (1 * ((monomToList m₀).map fun v ↦ (MvPolynomial.X v :
          MvPolynomial (Fin (n + 1) × Fin n) (ZMod p))).prod * pair.2).totalDegree ≤ d ∧
        (1 * ((monomToList m₀).map fun v ↦ (MvPolynomial.X v :
          MvPolynomial (Fin (n + 1) × Fin n) (ZMod p))).prod).totalDegree ≤ d := by
      rw [one_mul, hprod_eq]
      refine ⟨?_, (MvPolynomial.totalDegree_monomial_le m₀ (1 : ZMod p)).trans
        ((MvPolynomial.le_totalDegree hm₀_supp).trans hg_deg)⟩
      by_cases hg'0 : pair.2 = 0
      · simp [hg'0]
      · have hmul_g := MvPolynomial.totalDegree_mul_of_isDomain
          ((MvPolynomial.monomial_eq_zero (s := m₀) (b := (1 : ZMod p))).not.mpr one_ne_zero)
          hg'0
        have hgg_ne : pair.1 * pair.2 ≠ 0 :=
          mul_ne_zero (MvPolynomial.support_nonempty.mp ⟨m₀, hm₀_supp⟩) hg'0
        have hmul_gg := MvPolynomial.totalDegree_mul_of_isDomain
          (MvPolynomial.support_nonempty.mp ⟨m₀, hm₀_supp⟩) hg'0
        have hm_le_g : m₀.sum (fun _ e ↦ e) ≤ pair.1.totalDegree :=
          MvPolynomial.le_totalDegree hm₀_supp
        have hm1_eq : (MvPolynomial.monomial m₀ (1 : ZMod p)).totalDegree =
            m₀.sum (fun _ e ↦ e) :=
          MvPolynomial.totalDegree_monomial m₀ one_ne_zero
        omega
    obtain ⟨h_poly, hXv_deg, hh_deg, hXvh_deg, hXvh_ne⟩ :=
      eval_varWalkTree v_def ω pair.2 1 (monomToList m₀) (by simp [ω.eval_one]) hdeg_walk
        (by simpa [one_mul, hprod_eq] using hm₀_u_ne)
    set v₀ := (varWalkTree v_def pair.2 1 (monomToList m₀)).eval ω.toLinearMap
    rw [← ρ.restrictVar_eq_X_iff (R := ZMod p)]
    by_contra hnotX
    have hcases : ρ.restrictVar (R := ZMod p) v₀ = 0 ∨ ρ.restrictVar (R := ZMod p) v₀ = 1 := by
      rw [PartialInjection.restrictVar_def]
      split_ifs with h1 h2 h3
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exfalso; apply hnotX; rw [PartialInjection.restrictVar_def]
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    rcases hcases with h0 | h1
    · apply hXvh_ne
      rw [hω_eq, mkRestrictedPHPDesign_eval_of_le hd ρ L hXv_deg,
        mkRestrictedPHPDesign_eval_of_le hd ρ L hXvh_deg, map_mul,
        PartialInjection.restrictPoly_X, h0, zero_mul, L.eval_zero]
      exact zero_mul _
    · apply hXvh_ne
      rw [hω_eq, mkRestrictedPHPDesign_eval_of_le hd ρ L hXv_deg,
        mkRestrictedPHPDesign_eval_of_le hd ρ L hXvh_deg,
        mkRestrictedPHPDesign_eval_of_le hd ρ L hh_deg, map_mul,
        PartialInjection.restrictPoly_X, h1, one_mul, L.eval_one, one_mul]

/-- Ensemble specialization of `conflict_tree_to_free_pair` on `omegaEnsemble p n m d`: from any
$(d, e)$-tree $T$ outputting candidate pairs, there is a $(d, e')$-tree $T'$ of height
$e' \le e + 1 + d \lceil \log_2 ((n + 1) n + 1) \rceil + 5 d$ such that for every
$\omega \in \mathrm{omegaEnsemble}\;p\;n\;m\;d$ on which $T(\omega)$ is a conflict pair, $\omega$
admits a witness $(\rho, L, hd)$ with $n_\rho = m$ and $T'(\omega) \in D^\rho \times R^\rho$, and
moreover $T'(\omega) \in D^\rho \times R^\rho$ holds for every $(\rho, L, hd)$ representing
$\omega$. -/
theorem conflict_tree_to_free_pair_mem_omegaEnsemble {p n m d e : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n)
    (T : PolyTree (ZMod p) (Fin (n + 1) × Fin n) d
      (MvPolynomial (Fin (n + 1) × Fin n) (ZMod p) ×
       MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)))
    (hT : T.HeightLE e) :
    ∃ T' : PolyTree (ZMod p) (Fin (n + 1) × Fin n) d (Fin (n + 1) × Fin n),
      T'.HeightLE (e + (1 + (d * Nat.clog 2 ((n + 1) * n + 1) + 5 * d))) ∧
      ∀ ω ∈ omegaEnsemble p n m d,
        ω.IsConflictPair (T.eval ω.toLinearMap).1 (T.eval ω.toLinearMap).2 →
        (∃ (ρ : PartialInjection n)
           (L : Design (ZMod p) (ρ.restrictedNegPHP (R := ZMod p)) (ρ.remSize / 2))
           (hd : d ≤ ρ.remSize / 2),
           ρ.remSize = m ∧ ω = mkRestrictedPHPDesign hd ρ L ∧
           (T'.eval ω.toLinearMap).1 ∈ ρ.freeDom ∧
           (T'.eval ω.toLinearMap).2 ∈ ρ.freeRng) ∧
        (∀ (ρ : PartialInjection n)
           (L : Design (ZMod p) (ρ.restrictedNegPHP (R := ZMod p)) (ρ.remSize / 2))
           (hd : d ≤ ρ.remSize / 2),
           ω = mkRestrictedPHPDesign hd ρ L →
           (T'.eval ω.toLinearMap).1 ∈ ρ.freeDom ∧
           (T'.eval ω.toLinearMap).2 ∈ ρ.freeRng) := by
  obtain ⟨T', hT'_height, hT'_spec⟩ := conflict_tree_to_free_pair hn T hT
  refine ⟨T', hT'_height, fun ω hω hconf ↦ ?_⟩
  obtain ⟨ρ₀, L₀, hd₀, hrem₀, hω_eq₀⟩ := mem_omegaEnsemble_iff.mp hω
  exact ⟨⟨ρ₀, L₀, hd₀, hrem₀, hω_eq₀, hT'_spec hd₀ hω_eq₀ hconf⟩,
    fun ρ L hd hω_eq ↦ hT'_spec hd hω_eq hconf⟩

end ConflictTreeLemma

section OpenProblem

/-- First (polylogarithmic) question of Krajíček's open problem on $\Omega_{n, \epsilon}$
(Problem 4.4, `main.tex:205, 780–787`): does there exist a fixed exponent $\epsilon > 0$ such
that for every $r \ge 1$ and all sufficiently large $n \ge 2$, the finite ensemble
`omegaEnsemble p n ⌊(n : ℝ) ^ ε⌋₊ ⌈(Real.logb 2 (n : ℝ)) ^ r⌉₊` is a
$(\lceil (\log_2 n)^r \rceil, \lceil r \log_2 n \rceil, n^{-r})$-pseudo-solution of
$\neg\mathcal{PHP}_n$ over $\mathbb{F}_p$? -/
@[expose, nolint defsWithUnderscore]
def Problem_25_1_23b_weak (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ r : ℝ, 1 ≤ r → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      IsPseudoSolution (negPHPSystem p n)
        ⌈(Real.logb 2 (n : ℝ)) ^ r⌉₊ ⌈r * Real.logb 2 (n : ℝ)⌉₊ ((n : ℝ) ^ (-r))
        (omegaEnsemble p n ⌊(n : ℝ) ^ ε⌋₊ ⌈(Real.logb 2 (n : ℝ)) ^ r⌉₊)

/-- Unfolding characterization of `Problem_25_1_23b_weak`. -/
theorem problem_25_1_23b_weak_iff (p : ℕ) [Fact p.Prime] :
    Problem_25_1_23b_weak p ↔
      ∃ ε : ℝ, 0 < ε ∧
        ∀ r : ℝ, 1 ≤ r → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
          IsPseudoSolution (negPHPSystem p n)
            ⌈(Real.logb 2 (n : ℝ)) ^ r⌉₊ ⌈r * Real.logb 2 (n : ℝ)⌉₊ ((n : ℝ) ^ (-r))
            (omegaEnsemble p n ⌊(n : ℝ) ^ ε⌋₊ ⌈(Real.logb 2 (n : ℝ)) ^ r⌉₊) :=
  Iff.rfl

/-- Second (exponential-hardness) question of Krajíček's open problem on $\Omega_{n, \epsilon}$
(Problem 4.4, `main.tex:780–787`): do there exist fixed exponents $\epsilon, \delta_1, \delta_2,
\delta_3 > 0$ and a threshold $N_0 \ge 2$ such that for all $n \ge N_0$, the finite ensemble
`omegaEnsemble p n ⌊(n : ℝ) ^ ε⌋₊ ⌊(n : ℝ) ^ δ₁⌋₊` is a
$(\lfloor n^{\delta_1} \rfloor, \lfloor n^{\delta_2} \rfloor, 2^{-n^{\delta_3}})$-pseudo-solution
of $\neg\mathcal{PHP}_n$ over $\mathbb{F}_p$? -/
@[expose, nolint defsWithUnderscore]
def Problem_25_1_23b (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (ε δ₁ δ₂ δ₃ : ℝ) (N₀ : ℕ), 0 < ε ∧ 0 < δ₁ ∧ 0 < δ₂ ∧ 0 < δ₃ ∧ 2 ≤ N₀ ∧
    ∀ n : ℕ, N₀ ≤ n →
      IsPseudoSolution (negPHPSystem p n)
        ⌊(n : ℝ) ^ δ₁⌋₊ ⌊(n : ℝ) ^ δ₂⌋₊ ((2 : ℝ) ^ (-((n : ℝ) ^ δ₃)))
        (omegaEnsemble p n ⌊(n : ℝ) ^ ε⌋₊ ⌊(n : ℝ) ^ δ₁⌋₊)

/-- Unfolding characterization of `Problem_25_1_23b`. -/
theorem problem_25_1_23b_iff (p : ℕ) [Fact p.Prime] :
    Problem_25_1_23b p ↔
      ∃ (ε δ₁ δ₂ δ₃ : ℝ) (N₀ : ℕ), 0 < ε ∧ 0 < δ₁ ∧ 0 < δ₂ ∧ 0 < δ₃ ∧ 2 ≤ N₀ ∧
        ∀ n : ℕ, N₀ ≤ n →
          IsPseudoSolution (negPHPSystem p n)
            ⌊(n : ℝ) ^ δ₁⌋₊ ⌊(n : ℝ) ^ δ₂⌋₊ ((2 : ℝ) ^ (-((n : ℝ) ^ δ₃)))
            (omegaEnsemble p n ⌊(n : ℝ) ^ ε⌋₊ ⌊(n : ℝ) ^ δ₁⌋₊) :=
  Iff.rfl

end OpenProblem

end Papers.arxiv_2301_10617

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Will Boultinghouse, Emily Hammett, Stephen
   Hu, Olena Kozhushkina, Rachel Snyder, Justin Trulen, "The $p$-Adic Valuation Trees for
   Quadratic Polynomials for Odd Primes", arXiv:2309.16637 (v1),
   https://arxiv.org/abs/2309.16637. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Padics.PolynomialValuationTree
public import PaperLib.NumberTheory.Padics.UltrametricRoot
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.RingHoms

import PaperLib.NumberTheory.Padics.ValuationTree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Polynomial

/-!
# Valuation Trees of Integer Quadratic Polynomials and Root Correspondence

This module sets up the foundational definitions and general theorems on $p$-adic valuation trees
for integer quadratic polynomials $Q(n) = a n^2 + b n + c$ over $\mathbb{Z}$, specializing and
extending the general $p$-adic valuation tree framework to finiteness, dot trees, tree depth,
infinite branches, the canonical bijection with roots in $\mathbb{Z}_p$, Byrnes et al.'s
branch-to-root theorem, and the Medina--Moll--Rowland periodicity/unboundedness dichotomy.

## Main declarations

- `quadPoly`, `quadPoly_def`, `quadPoly_eval`, `quadPoly_aeval`, `quadPoly_derivative`,
  `quadPoly_ne_zero`, `quadPoly_translate`, `quadPoly_translate_eq`: quadratic integer polynomials,
  derivatives, nonvanishing for $a \neq 0$, and input translation.
- `IsFiniteTree`, `IsInfiniteTree`, `IsDotTree`, `treeNumLevels`, `InfiniteBranch`: finiteness,
  infinitude, constant-valuation dot trees, finite tree level count, and infinite nonterminal
  paths in the $p$-adic valuation tree over $\mathbb{Z}$.
- `nonterminalIntVertices_eq_empty_iff_forall_isIntTerminalClass`,
  `treeNumLevels_eq_of_le`, `treeNumLevels_eq_of_nonterminal`, `treeNumLevels_eq_zero_of_isDotTree`:
  levelwise characterization of tree termination and depth.
- `infiniteBranchEquivRoot`, `infiniteBranchEquivRoot_apply_coe`,
  `infiniteBranchEquivRoot_symm_apply_coe`, `isInfiniteTree_iff_nonempty_infiniteBranch`,
  `exists_unique_infiniteBranch_iff_exists_unique_root`,
  `exists_two_infiniteBranches_iff_exists_two_roots`: canonical equivalence between infinite
  branches of $x \mapsto Q(x)$ and roots of $Q$ in $\mathbb{Z}_p$, plus cardinality transfer.
- `exists_padicInt_root_of_infiniteBranch`, `byrnes_theorem_2_6`: every infinite branch of an
  integer polynomial yields a root in $\mathbb{Z}_p$ and $\mathbb{Q}_p$.
- `medina_theorem_2_1`: for any nonzero $f \in \mathbb{Z}[X]$ and prime $p$, the sequence
  $n \mapsto v_p(f(n))$ is either periodic or unbounded (mutually exclusively), periodic iff $f$
  has no root in $\mathbb{Z}_p$, and in the periodic case its minimal period is a power of $p$.

## Source correspondence

- `main.tex` (`arXiv:2309.16637v1`):
  - Section 1 (tree finiteness, dot trees, number of levels, infinite branches): `quadPoly`,
    `IsFiniteTree`, `IsInfiniteTree`, `IsDotTree`, `treeNumLevels`, `InfiniteBranch`,
    `infiniteBranchEquivRoot`, `isInfiniteTree_iff_nonempty_infiniteBranch`,
    `exists_unique_infiniteBranch_iff_exists_unique_root`,
    `exists_two_infiniteBranches_iff_exists_two_roots`.
  - `\label{Byrnes:Theorem2.6}`: `exists_padicInt_root_of_infiniteBranch`, `byrnes_theorem_2_6`.
  - `\label{Medine:Theorem2.1}`: `medina_theorem_2_1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_16637

open Filter Topology
open scoped Polynomial

/-! ### Quadratic polynomials over $\mathbb{Z}$ -/

/-- The integer quadratic polynomial $a X^2 + b X + c \in \mathbb{Z}[X]$. -/
noncomputable def quadPoly (a b c : ℤ) : ℤ[X] :=
  Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c

/-- Unfolding identity for `quadPoly`. -/
theorem quadPoly_def (a b c : ℤ) :
    quadPoly a b c =
      Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c := by
  rfl

/-- Evaluation of `quadPoly a b c` at $n \in \mathbb{Z}$. -/
@[simp, grind =] theorem quadPoly_eval (a b c n : ℤ) :
    (quadPoly a b c).eval n = a * n ^ 2 + b * n + c := by
  rw [quadPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- Algebra evaluation of `quadPoly a b c` at an element $x$ of a commutative ring $R$. -/
@[simp, grind =] theorem quadPoly_aeval {R : Type*} [CommRing R] (a b c : ℤ) (x : R) :
    Polynomial.aeval x (quadPoly a b c) = (a : R) * x ^ 2 + (b : R) * x + (c : R) := by
  rw [quadPoly_def]
  simp only [map_add, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  simp only [eq_intCast]

/-- Formal derivative of `quadPoly a b c`. -/
@[simp, grind =] theorem quadPoly_derivative (a b c : ℤ) :
    (quadPoly a b c).derivative = Polynomial.C (2 * a) * Polynomial.X + Polynomial.C b := by
  rw [quadPoly_def]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul_X_pow,
    Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero]
  have hcast : ((2 : ℕ) : ℤ) = 2 := rfl
  rw [Nat.add_one_sub_one, pow_one, hcast, mul_comm a 2]

/-- A quadratic polynomial with nonzero leading coefficient $a \neq 0$ is nonzero. -/
theorem quadPoly_ne_zero {a : ℤ} (ha : a ≠ 0) (b c : ℤ) : quadPoly a b c ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun P : ℤ[X] ↦ P.coeff 2) h0
  rw [quadPoly_def] at hcoeff
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ite_true,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hcoeff
  omega

/-- Evaluation of `quadPoly a b c` under argument translation $n \mapsto n - s$. -/
theorem quadPoly_translate (a b c s n : ℤ) :
    (quadPoly a b c).eval (n - s) =
      (quadPoly a (b - 2 * a * s) (a * s ^ 2 - b * s + c)).eval n := by
  simp only [quadPoly_eval]
  ring

/-- Polynomial identity for `quadPoly a b c` composed with $X - C(s)$. -/
theorem quadPoly_translate_eq (a b c s : ℤ) :
    (quadPoly a b c).comp (Polynomial.X - Polynomial.C s) =
      quadPoly a (b - 2 * a * s) (a * s ^ 2 - b * s + c) := by
  rw [quadPoly_def, quadPoly_def]
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp, sub_sq, Polynomial.C_mul, Polynomial.C_add, Polynomial.C_sub,
    Polynomial.C_pow]
  have h2 : (2 : ℤ[X]) = Polynomial.C 2 := by simp
  rw [h2]
  ring

/-! ### Valuation tree finiteness, dot trees, levels, and infinite branches -/

/-- A $p$-adic valuation tree of $f : \mathbb{Z} \to \mathbb{Z}$ is finite if its total vertex
set is finite. -/
def IsFiniteTree (f : ℤ → ℤ) (p : ℕ) : Prop :=
  (Padic.totalIntTreeVertices f p).Finite

/-- Unfolding identity for `IsFiniteTree`. -/
theorem isFiniteTree_def (f : ℤ → ℤ) (p : ℕ) :
    IsFiniteTree f p = (Padic.totalIntTreeVertices f p).Finite := by rfl

/-- Equivalence characterization for `IsFiniteTree`. -/
@[simp, grind =] theorem isFiniteTree_iff {f : ℤ → ℤ} {p : ℕ} :
    IsFiniteTree f p ↔ (Padic.totalIntTreeVertices f p).Finite := by rfl

/-- A $p$-adic valuation tree of $f : \mathbb{Z} \to \mathbb{Z}$ is infinite if its total vertex
set is infinite. -/
def IsInfiniteTree (f : ℤ → ℤ) (p : ℕ) : Prop :=
  (Padic.totalIntTreeVertices f p).Infinite

/-- Unfolding identity for `IsInfiniteTree`. -/
theorem isInfiniteTree_def (f : ℤ → ℤ) (p : ℕ) :
    IsInfiniteTree f p = (Padic.totalIntTreeVertices f p).Infinite := by rfl

/-- Equivalence characterization for `IsInfiniteTree`. -/
@[simp, grind =] theorem isInfiniteTree_iff {f : ℤ → ℤ} {p : ℕ} :
    IsInfiniteTree f p ↔ (Padic.totalIntTreeVertices f p).Infinite := by rfl

/-- A valuation tree is not finite if and only if it is infinite. -/
theorem not_isFiniteTree_iff_isInfiniteTree (f : ℤ → ℤ) (p : ℕ) :
    ¬ IsFiniteTree f p ↔ IsInfiniteTree f p := by
  rw [isFiniteTree_iff, isInfiniteTree_iff, Set.Infinite]

/-- A valuation tree is not infinite if and only if it is finite. -/
theorem not_isInfiniteTree_iff_isFiniteTree (f : ℤ → ℤ) (p : ℕ) :
    ¬ IsInfiniteTree f p ↔ IsFiniteTree f p := by
  rw [isFiniteTree_iff, isInfiniteTree_iff, Set.not_infinite]

/-- A $p$-adic valuation tree of $f : \mathbb{Z} \to \mathbb{Z}$ is a dot tree of valuation $v$
if $f(n) \neq 0$ and $v_p(f(n)) = v$ for all $n \in \mathbb{Z}$. -/
def IsDotTree (f : ℤ → ℤ) (p : ℕ) (v : ℕ) : Prop :=
  ∀ n : ℤ, f n ≠ 0 ∧ padicValInt p (f n) = v

/-- Unfolding identity for `IsDotTree`. -/
theorem isDotTree_def (f : ℤ → ℤ) (p v : ℕ) :
    IsDotTree f p v = (∀ n : ℤ, f n ≠ 0 ∧ padicValInt p (f n) = v) := by rfl

/-- Equivalence characterization for `IsDotTree`. -/
@[simp, grind =] theorem isDotTree_iff {f : ℤ → ℤ} {p v : ℕ} :
    IsDotTree f p v ↔ ∀ n : ℤ, f n ≠ 0 ∧ padicValInt p (f n) = v := by rfl

/-- Extended-natural valuation characterization of `IsDotTree` for a prime $p$. -/
theorem isDotTree_iff_enatVal {f : ℤ → ℤ} {p v : ℕ} [Fact p.Prime] :
    IsDotTree f p v ↔ ∀ n : ℤ, PadicInt.enatVal (f n : ℤ_[p]) = (v : ℕ∞) := by
  rw [isDotTree_iff]
  refine forall_congr' fun n ↦ ⟨fun ⟨hne, hval⟩ ↦ ?_, fun hen ↦ ?_⟩
  · rw [PadicInt.enatVal_intCast_eq_padicValInt hne, hval]
  · have hne_coe : (f n : ℤ_[p]) ≠ 0 := (PadicInt.enatVal_ne_top_iff _).mp (by simp [hen])
    have hne : f n ≠ 0 := fun h0 ↦ hne_coe (by simp [h0])
    refine ⟨hne, ?_⟩
    rw [PadicInt.enatVal_intCast_eq_padicValInt hne] at hen
    exact_mod_cast hen

/-- Every dot tree has a terminal root congruence class at level $0$. -/
theorem isIntTerminalClass_zero_of_isDotTree {f : ℤ → ℤ} {p v : ℕ} (h : IsDotTree f p v) :
    Padic.IsIntTerminalClass f p 0 0 :=
  Padic.isIntTerminalClass_iff.mpr ⟨v, fun x _ ↦ isDotTree_iff.mp h x⟩

/-- In a dot tree, every level $m \ge 1$ is empty. -/
theorem intTreeVertices_eq_empty_of_isDotTree {f : ℤ → ℤ} {p v : ℕ} (h : IsDotTree f p v) :
    ∀ m ≥ 1, Padic.intTreeVertices f p m = ∅ := by
  have h1 : Padic.intTreeVertices f p 1 = ∅ := by
    rw [Padic.intTreeVertices_succ, Padic.intTreeVertices_zero]
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro b ⟨a, ha, hnt, _⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact hnt (isIntTerminalClass_zero_of_isDotTree h)
  exact fun m hm ↦ Padic.intTreeVertices_eq_empty_of_le hm h1

/-- Every dot tree is finite. -/
theorem isFiniteTree_of_isDotTree {f : ℤ → ℤ} {p v : ℕ} (h : IsDotTree f p v) :
    IsFiniteTree f p :=
  isFiniteTree_iff.mpr
    (Padic.finite_totalIntTreeVertices_iff_exists_eq_empty.mpr
      ⟨1, intTreeVertices_eq_empty_of_isDotTree h 1 le_rfl⟩)

private lemma exists_add_mul_pow_of_lt {p k : ℕ} (hp : 0 < p) (r : ℤ) :
    ∃ j : ℕ, j < p ∧ r % (p : ℤ) ^ (k + 1) = r % (p : ℤ) ^ k + (j : ℤ) * (p : ℤ) ^ k := by
  set m : ℤ := (p : ℤ) ^ k
  set m1 : ℤ := (p : ℤ) ^ (k + 1)
  have hm : 0 < m := pow_pos (by exact_mod_cast hp) k
  have hm1 : 0 < m1 := pow_pos (by exact_mod_cast hp) (k + 1)
  have he : r % m1 % m = r % m := Int.emod_emod_of_dvd r ⟨p, rfl⟩
  have hdiv : m * ((r % m1) / m) + r % m = r % m1 := by
    rw [← he]; exact Int.mul_ediv_add_emod (r % m1) m
  have hj0 : 0 ≤ (r % m1) / m := Int.ediv_nonneg (Int.emod_nonneg r hm1.ne') hm.le
  have hlt : (r % m1) / m < p := by
    by_contra! hge
    have h1 : m1 ≤ m * ((r % m1) / m) :=
      (show m1 = m * p by dsimp [m, m1]; ring) ▸ mul_le_mul_of_nonneg_left hge hm.le
    have h2 : 0 ≤ r % m := Int.emod_nonneg r hm.ne'
    have h3 : r % m1 < m1 := Int.emod_lt_of_pos r hm1
    linarith
  lift (r % m1) / m to ℕ using hj0 with j hj
  exact ⟨j, by exact_mod_cast hlt, by linarith⟩

private lemma intTreeVertices_or_terminal_of_emod {f : ℤ → ℤ} {p : ℕ} (hp : 0 < p) (r : ℤ) :
    ∀ k : ℕ, (∃ i < k, Padic.IsIntTerminalClass f p i (r % (p : ℤ) ^ i)) ∨
      r % (p : ℤ) ^ k ∈ Padic.intTreeVertices f p k
  | 0 => Or.inr (by simp [Padic.intTreeVertices_zero])
  | k + 1 => by
    rcases intTreeVertices_or_terminal_of_emod hp r k with ⟨i, hi, hterm⟩ | hmem
    · exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, hterm⟩
    · by_cases ht : Padic.IsIntTerminalClass f p k (r % (p : ℤ) ^ k)
      · exact Or.inl ⟨k, Nat.lt_succ_self k, ht⟩
      · rcases exists_add_mul_pow_of_lt (k := k) hp r with ⟨j, hj, heq⟩
        exact Or.inr
          (Padic.intTreeVertices_succ f p k ▸ ⟨r % (p : ℤ) ^ k, hmem, ht, j, hj, heq⟩)

/-- For a prime $p$, level $m$ has no nonterminal vertices if and only if every integer
congruence class modulo $p^m$ is terminal. -/
theorem nonterminalIntVertices_eq_empty_iff_forall_isIntTerminalClass {f : ℤ → ℤ} {p m : ℕ}
    [hp : Fact p.Prime] :
    Padic.nonterminalIntVertices f p m = ∅ ↔
      ∀ r : ℤ, Padic.IsIntTerminalClass f p m r := by
  refine ⟨fun hemp r ↦ ?_, fun hall ↦ ?_⟩
  · have hmod_eq : ∀ k : ℕ, r % (p : ℤ) ^ k ≡ r [ZMOD (p : ℤ) ^ k] := fun k ↦ by
      rw [Int.ModEq, Int.emod_emod]
    rcases intTreeVertices_or_terminal_of_emod hp.out.pos r m with ⟨i, hi, hterm⟩ | hmem
    · exact Padic.isIntTerminalClass_of_le hi.le
        (Padic.isIntTerminalClass_of_modEq (hmod_eq i) hterm)
    · have hnot_nt : r % (p : ℤ) ^ m ∉ Padic.nonterminalIntVertices f p m := by
        rw [hemp]; exact Set.notMem_empty _
      rw [Padic.mem_nonterminalIntVertices_iff, not_and, not_not] at hnot_nt
      exact Padic.isIntTerminalClass_of_modEq (hmod_eq m) (hnot_nt hmem)
  · exact Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦
      (Padic.mem_nonterminalIntVertices_iff.mp ha).2 (hall a)

/-- The number of levels of a finite $p$-adic valuation tree of $f : \mathbb{Z} \to \mathbb{Z}$,
defined as the least $m \in \mathbb{N}$ such that every congruence class modulo $p^m$ is
terminal. -/
noncomputable def treeNumLevels (f : ℤ → ℤ) (p : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ r : ℤ, Padic.IsIntTerminalClass f p m r}

/-- Unfolding identity for `treeNumLevels`. -/
theorem treeNumLevels_def (f : ℤ → ℤ) (p : ℕ) :
    treeNumLevels f p = sInf {m : ℕ | ∀ r : ℤ, Padic.IsIntTerminalClass f p m r} := by rfl

/-- Characterization of `treeNumLevels` when $\ell$ is the smallest level at which all congruence
classes are terminal. -/
theorem treeNumLevels_eq_of_le {f : ℤ → ℤ} {p ℓ : ℕ}
    (hℓ : ∀ r : ℤ, Padic.IsIntTerminalClass f p ℓ r)
    (hmin : ∀ m < ℓ, ¬ ∀ r : ℤ, Padic.IsIntTerminalClass f p m r) :
    treeNumLevels f p = ℓ := by
  rw [treeNumLevels_def]
  refine le_antisymm (Nat.sInf_le hℓ) ?_
  by_contra! hlt
  exact hmin _ hlt (Nat.sInf_mem (⟨ℓ, hℓ⟩ :
    {m : ℕ | ∀ r : ℤ, Padic.IsIntTerminalClass f p m r}.Nonempty))

/-- Nonterminal-vertex characterization of `treeNumLevels` for a prime $p$. -/
theorem treeNumLevels_eq_of_nonterminal {f : ℤ → ℤ} {p ℓ : ℕ} [Fact p.Prime]
    (hℓ : Padic.nonterminalIntVertices f p ℓ = ∅)
    (hmin : ∀ m < ℓ, (Padic.nonterminalIntVertices f p m).Nonempty) :
    treeNumLevels f p = ℓ := by
  refine treeNumLevels_eq_of_le
    (nonterminalIntVertices_eq_empty_iff_forall_isIntTerminalClass.mp hℓ)
    fun m hm hall ↦ ?_
  have hemp := nonterminalIntVertices_eq_empty_iff_forall_isIntTerminalClass.mpr hall
  exact (Set.nonempty_iff_ne_empty.mp (hmin m hm)) hemp

/-- Every dot tree has $0$ levels. -/
theorem treeNumLevels_eq_zero_of_isDotTree {f : ℤ → ℤ} {p v : ℕ} (h : IsDotTree f p v) :
    treeNumLevels f p = 0 := by
  refine treeNumLevels_eq_of_le (fun r ↦ ?_) fun m hm ↦ absurd hm (Nat.not_lt_zero m)
  exact Padic.isIntTerminalClass_iff.mpr ⟨v, fun x _ ↦ isDotTree_iff.mp h x⟩

/-- An infinite branch in the $p$-adic valuation tree of $f : \mathbb{Z} \to \mathbb{Z}$ is a
coherent sequence $(b_m)_{m \ge 0}$ of nonterminal level-$m$ vertices satisfying
$b_{m+1} \equiv b_m \pmod{p^m}$. -/
def InfiniteBranch (f : ℤ → ℤ) (p : ℕ) (b : ℕ → ℤ) : Prop :=
  (∀ m : ℕ, b m ∈ Padic.nonterminalIntVertices f p m) ∧
    (∀ m : ℕ, b (m + 1) ≡ b m [ZMOD (p : ℤ) ^ m])

/-- Unfolding identity for `InfiniteBranch`. -/
theorem infiniteBranch_def (f : ℤ → ℤ) (p : ℕ) (b : ℕ → ℤ) :
    InfiniteBranch f p b =
      ((∀ m : ℕ, b m ∈ Padic.nonterminalIntVertices f p m) ∧
        (∀ m : ℕ, b (m + 1) ≡ b m [ZMOD (p : ℤ) ^ m])) := by rfl

/-- Equivalence characterization for `InfiniteBranch`. -/
@[simp, grind =] theorem infiniteBranch_iff {f : ℤ → ℤ} {p : ℕ} {b : ℕ → ℤ} :
    InfiniteBranch f p b ↔
      (∀ m : ℕ, b m ∈ Padic.nonterminalIntVertices f p m) ∧
        (∀ m : ℕ, b (m + 1) ≡ b m [ZMOD (p : ℤ) ^ m]) := by rfl

/-- Every infinite branch starts at $b_0 = 0$. -/
theorem infiniteBranch_zero {f : ℤ → ℤ} {p : ℕ} {b : ℕ → ℤ} (hb : InfiniteBranch f p b) :
    b 0 = 0 := by
  have h0 : b 0 ∈ Padic.intTreeVertices f p 0 :=
    (Padic.mem_nonterminalIntVertices_iff.mp ((infiniteBranch_iff.mp hb).1 0)).1
  simpa [Padic.intTreeVertices_zero] using h0

private lemma eq_of_pow_dvd_sub_of_bounds {p m : ℕ} (hp : 0 < p) {x y : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < (p : ℤ) ^ m) (hy0 : 0 ≤ y) (hy1 : y < (p : ℤ) ^ m)
    (hdvd : (p : ℤ) ^ m ∣ x - y) : x = y := by
  rcases hdvd with ⟨c, hc⟩
  have hpow : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp) m
  have hc0 : c = 0 := by nlinarith
  rw [hc0, mul_zero] at hc; omega

/-- Along an infinite branch, each step adds a base-$p$ digit $j < p$ multiplied by $p^m$. -/
theorem infiniteBranch_step {f : ℤ → ℤ} {p : ℕ} {b : ℕ → ℤ} (hb : InfiniteBranch f p b) :
    ∀ m : ℕ, ∃ j : ℕ, j < p ∧ b (m + 1) = b m + (j : ℤ) * (p : ℤ) ^ m := by
  intro m
  have hb_iff := infiniteBranch_iff.mp hb
  have hm_mem := (Padic.mem_nonterminalIntVertices_iff.mp (hb_iff.1 m)).1
  have hm1_mem := (Padic.mem_nonterminalIntVertices_iff.mp (hb_iff.1 (m + 1))).1
  rw [Padic.intTreeVertices_succ] at hm1_mem
  rcases hm1_mem with ⟨a, ha_mem, _, j, hj, hbeq⟩
  have hp1 : 1 ≤ p := by omega
  have ha_mod_bm : a ≡ b m [ZMOD (p : ℤ) ^ m] :=
    (Int.modEq_iff_dvd.mpr ⟨-(j : ℤ), by rw [hbeq]; ring⟩).symm.trans (hb_iff.2 m)
  have ha_eq : a = b m := eq_of_pow_dvd_sub_of_bounds hp1
    (Padic.nonneg_of_mem_intTreeVertices ha_mem) (Padic.lt_of_mem_intTreeVertices hp1 ha_mem)
    (Padic.nonneg_of_mem_intTreeVertices hm_mem) (Padic.lt_of_mem_intTreeVertices hp1 hm_mem)
    (Int.modEq_iff_dvd.mp ha_mod_bm.symm)
  exact ⟨j, hj, ha_eq ▸ hbeq⟩

private lemma infiniteBranch_modEq_of_le {f : ℤ → ℤ} {p : ℕ} {b : ℕ → ℤ}
    (hb : InfiniteBranch f p b) {m k : ℕ} (hmk : m ≤ k) :
    b k ≡ b m [ZMOD (p : ℤ) ^ m] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  clear hmk
  induction d with
  | zero => exact Int.ModEq.refl _
  | succ d ih =>
    have hstep := (infiniteBranch_iff.mp hb).2 (m + d)
    exact (hstep.of_dvd (pow_dvd_pow (p : ℤ) (Nat.le_add_right m d))).trans ih

private lemma pow_dvd_eval_appr_of_aeval_eq_zero {p : ℕ} [Fact p.Prime] {Q : ℤ[X]} {α : ℤ_[p]}
    (hα : Polynomial.aeval α Q = 0) (N : ℕ) : (p : ℤ) ^ N ∣ Q.eval (α.appr N : ℤ) := by
  have hspec : (p : ℤ_[p]) ^ N ∣ α - (α.appr N : ℤ_[p]) :=
    Ideal.mem_span_singleton.mp (PadicInt.appr_spec N α)
  have hsub := (Q.map (algebraMap ℤ ℤ_[p])).sub_dvd_eval_sub α (α.appr N : ℤ_[p])
  have heval_α : (Q.map (algebraMap ℤ ℤ_[p])).eval α = 0 := by rwa [Polynomial.eval_map_algebraMap]
  have heval_x : (Q.map (algebraMap ℤ ℤ_[p])).eval (α.appr N : ℤ_[p]) =
      ((Q.eval (α.appr N : ℤ) : ℤ) : ℤ_[p]) := by
    rw [Polynomial.eval_map_algebraMap]
    exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (α.appr N : ℤ) Q
  rw [heval_α, heval_x, zero_sub, dvd_neg] at hsub
  have hdvd_padic : (p : ℤ_[p]) ^ N ∣ ((Q.eval (α.appr N : ℤ) : ℤ) : ℤ_[p]) :=
    dvd_trans hspec hsub
  rwa [PadicInt.pow_p_dvd_int_iff] at hdvd_padic

private lemma cauchySeq_of_infiniteBranch {f : ℤ → ℤ} {p : ℕ} [Fact p.Prime]
    {b : ℕ → ℤ} (hb : InfiniteBranch f p b) : CauchySeq (fun m : ℕ ↦ (b m : ℤ_[p])) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨N, fun m hm k hk ↦ ?_⟩
  have hbound : ∀ t ≥ N, ‖(b t : ℤ_[p]) - (b N : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := fun t ht ↦ by
    rw [← Int.cast_sub, PadicInt.norm_int_le_pow_iff_dvd, ← Int.modEq_iff_dvd]
    exact (infiniteBranch_modEq_of_le hb ht).symm
  rw [dist_eq_norm, show (b m : ℤ_[p]) - (b k : ℤ_[p]) =
    ((b m : ℤ_[p]) - (b N : ℤ_[p])) + -((b k : ℤ_[p]) - (b N : ℤ_[p])) by ring]
  exact ((PadicInt.nonarchimedean _ _).trans (max_le (hbound m hm)
    (by rw [norm_neg]; exact hbound k hk))).trans_lt hN

private noncomputable def branchLimit {f : ℤ → ℤ} {p : ℕ} [Fact p.Prime]
    {b : ℕ → ℤ} (hb : InfiniteBranch f p b) : ℤ_[p] :=
  Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_of_infiniteBranch hb))

private lemma tendsto_branchLimit {f : ℤ → ℤ} {p : ℕ} [Fact p.Prime]
    {b : ℕ → ℤ} (hb : InfiniteBranch f p b) :
    Tendsto (fun m : ℕ ↦ (b m : ℤ_[p])) atTop (nhds (branchLimit hb)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_of_infiniteBranch hb))

private lemma appr_branchLimit_eq {f : ℤ → ℤ} {p : ℕ} [hp : Fact p.Prime]
    {b : ℕ → ℤ} (hb : InfiniteBranch f p b) (m : ℕ) :
    ((branchLimit hb).appr m : ℤ) = b m := by
  have hnorm : ‖branchLimit hb - (b m : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    refine le_of_tendsto ((tendsto_branchLimit hb).sub tendsto_const_nhds).norm
      (eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩)
    rw [← Int.cast_sub, PadicInt.norm_int_le_pow_iff_dvd, ← Int.modEq_iff_dvd]
    exact (infiniteBranch_modEq_of_le hb hk).symm
  have hdvd_lim : (p : ℤ_[p]) ^ m ∣ branchLimit hb - (b m : ℤ_[p]) :=
    Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ m).mp hnorm)
  have hdvd_appr : (p : ℤ_[p]) ^ m ∣ branchLimit hb - ((branchLimit hb).appr m : ℤ_[p]) :=
    Ideal.mem_span_singleton.mp (PadicInt.appr_spec m (branchLimit hb))
  have hdvd_diff : (p : ℤ_[p]) ^ m ∣ ((((branchLimit hb).appr m : ℤ) - b m : ℤ) : ℤ_[p]) := by
    rw [Int.cast_sub, Int.cast_natCast,
      show (((branchLimit hb).appr m : ℕ) : ℤ_[p]) - (b m : ℤ_[p]) =
        (branchLimit hb - (b m : ℤ_[p])) - (branchLimit hb - ((branchLimit hb).appr m : ℤ_[p]))
        by ring]
    exact dvd_sub hdvd_lim hdvd_appr
  rw [PadicInt.pow_p_dvd_int_iff] at hdvd_diff
  have hm_mem := (Padic.mem_nonterminalIntVertices_iff.mp ((infiniteBranch_iff.mp hb).1 m)).1
  exact eq_of_pow_dvd_sub_of_bounds hp.out.pos (by positivity)
    (by exact_mod_cast (branchLimit hb).appr_lt m)
    (Padic.nonneg_of_mem_intTreeVertices hm_mem)
    (Padic.lt_of_mem_intTreeVertices hp.out.pos hm_mem) hdvd_diff

private lemma aeval_branchLimit_eq_zero {p : ℕ} [hp : Fact p.Prime] {Q : ℤ[X]}
    {b : ℕ → ℤ} (hb : InfiniteBranch (fun n ↦ Q.eval n) p b) :
    Polynomial.aeval (branchLimit hb) Q = 0 := by
  have hpow_dvd : ∀ m : ℕ, (p : ℤ) ^ m ∣ Q.eval (b m) := fun m ↦ by
    by_contra hndvd
    have hne : Q.eval (b m) ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
    have hlt : padicValInt p (Q.eval (b m)) < m := lt_of_not_ge fun hge ↦
      hndvd ((padicValInt_dvd_iff_of_ne_one hp.out.ne_one m (Q.eval (b m))).mpr (Or.inr hge))
    exact (Padic.mem_nonterminalIntVertices_iff.mp ((infiniteBranch_iff.mp hb).1 m)).2
      (Padic.isIntTerminalClass_of_padicValInt_lt hp.out hne hlt
        fun _ hx ↦ Q.eval_modEq_of_modEq hx)
  have hcont : Continuous (fun α : ℤ_[p] ↦ Polynomial.aeval α Q) := by
    have heq : (fun α : ℤ_[p] ↦ Polynomial.aeval α Q) =
        fun α : ℤ_[p] ↦ (Q.map (algebraMap ℤ ℤ_[p])).eval α :=
      funext fun α ↦ (Polynomial.eval_map_algebraMap Q α).symm
    rw [heq]
    exact (Q.map (algebraMap ℤ ℤ_[p])).continuous
  have hlim_pow : Tendsto (fun m : ℕ ↦ (p : ℝ) ^ (-(m : ℤ))) atTop (nhds 0) := by
    simpa [zpow_neg, zpow_natCast, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto
    ((hcont.continuousAt.tendsto.comp (tendsto_branchLimit hb)).norm) hlim_pow
    (Eventually.of_forall fun m ↦ ?_))
  have heval : Polynomial.aeval (b m : ℤ_[p]) Q = ((Q.eval (b m) : ℤ) : ℤ_[p]) :=
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (b m) Q
  dsimp only [Function.comp_apply]
  rw [heval, PadicInt.norm_int_le_pow_iff_dvd]
  exact hpow_dvd m

private lemma appr_modEq_of_le {p : ℕ} [Fact p.Prime] (α : ℤ_[p]) {ℓ m : ℕ} (hℓm : ℓ ≤ m) :
    (α.appr m : ℤ) ≡ (α.appr ℓ : ℤ) [ZMOD (p : ℤ) ^ ℓ] := by
  have hmono : α.appr ℓ ≤ α.appr m := α.appr_mono hℓm
  rcases α.dvd_appr_sub_appr ℓ m hℓm with ⟨c, hc⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨-(c : ℤ), ?_⟩
  have hadd : α.appr m = α.appr ℓ + p ^ ℓ * c := by omega
  push_cast [hadd]; ring

private lemma infiniteBranch_appr_of_aeval_eq_zero {p : ℕ} [hp : Fact p.Prime] {Q : ℤ[X]}
    {α : ℤ_[p]} (hα : Polynomial.aeval α Q = 0) :
    InfiniteBranch (fun n ↦ Q.eval n) p (fun m ↦ (α.appr m : ℤ)) := by
  let f : ℤ → ℤ := fun n ↦ Q.eval n
  have hnt : ∀ ℓ : ℕ, ¬ Padic.IsIntTerminalClass f p ℓ (α.appr ℓ : ℤ) := fun ℓ ht ↦ by
    rcases Padic.isIntTerminalClass_iff.mp ht with ⟨v, hv⟩
    let m := max ℓ (v + 1)
    rcases hv (α.appr m : ℤ) (appr_modEq_of_le α (le_max_left ℓ (v + 1))) with ⟨hfx_ne, hval⟩
    dsimp only [f] at hfx_ne hval
    have hdvd : (p : ℤ) ^ (v + 1) ∣ Q.eval (α.appr m : ℤ) :=
      dvd_trans (pow_dvd_pow (p : ℤ) (le_max_right ℓ (v + 1)))
        (pow_dvd_eval_appr_of_aeval_eq_zero hα m)
    have hle := ((padicValInt_dvd_iff_of_ne_one hp.out.ne_one (v + 1)
      (Q.eval (α.appr m : ℤ))).mp hdvd).resolve_left hfx_ne
    omega
  have hmem : ∀ ℓ : ℕ, (α.appr ℓ : ℤ) ∈ Padic.intTreeVertices f p ℓ := fun ℓ ↦ by
    induction ℓ with
    | zero => simp [PadicInt.appr]
    | succ ℓ ih =>
      rw [Padic.intTreeVertices_succ]
      have hmono : α.appr ℓ ≤ α.appr (ℓ + 1) := α.appr_mono (Nat.le_succ ℓ)
      rcases α.dvd_appr_sub_appr ℓ (ℓ + 1) (Nat.le_succ ℓ) with ⟨j, hj⟩
      have hadd : α.appr (ℓ + 1) = α.appr ℓ + j * p ^ ℓ := by
        have : α.appr (ℓ + 1) = α.appr ℓ + p ^ ℓ * j := by omega
        simpa [mul_comm] using this
      have hj_lt : j < p := by
        have hlt : α.appr (ℓ + 1) < p ^ (ℓ + 1) := α.appr_lt (ℓ + 1)
        rw [hadd] at hlt
        exact lt_of_not_ge fun hge ↦ Nat.not_lt_of_ge (calc
          p ^ (ℓ + 1) = p * p ^ ℓ := by ring
          _ ≤ j * p ^ ℓ := Nat.mul_le_mul_right _ hge
          _ ≤ α.appr ℓ + j * p ^ ℓ := Nat.le_add_left _ _) hlt
      exact ⟨(α.appr ℓ : ℤ), ih, hnt ℓ, j, hj_lt, by exact_mod_cast hadd⟩
  exact infiniteBranch_iff.mpr
    ⟨fun m ↦ Padic.mem_nonterminalIntVertices_iff.mpr ⟨hmem m, hnt m⟩,
      fun m ↦ appr_modEq_of_le α (Nat.le_succ m)⟩

/-- Canonical equivalence between infinite branches in the $p$-adic valuation tree of
$x \mapsto Q(x)$ and roots of $Q$ in $\mathbb{Z}_p$. -/
noncomputable def infiniteBranchEquivRoot {p : ℕ} [Fact p.Prime] (Q : ℤ[X]) :
    {b : ℕ → ℤ // InfiniteBranch (fun n ↦ Q.eval n) p b} ≃
      {α : ℤ_[p] // Polynomial.aeval α Q = 0} where
  toFun b := ⟨branchLimit b.2, aeval_branchLimit_eq_zero b.2⟩
  invFun α := ⟨fun m ↦ (α.1.appr m : ℤ), infiniteBranch_appr_of_aeval_eq_zero α.2⟩
  left_inv b := Subtype.ext (funext fun m ↦ appr_branchLimit_eq b.2 m)
  right_inv α := by
    refine Subtype.ext ?_
    set β : ℤ_[p] := branchLimit (infiniteBranch_appr_of_aeval_eq_zero α.2)
    by_contra hne
    obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hnat : β.appr m = α.1.appr m := by
      exact_mod_cast appr_branchLimit_eq (infiniteBranch_appr_of_aeval_eq_zero α.2) m
    have hdvd : (p : ℤ_[p]) ^ m ∣ β - α.1 := by
      rw [show β - α.1 = (β - (β.appr m : ℤ_[p])) - (α.1 - (α.1.appr m : ℤ_[p])) by
        rw [hnat]; ring]
      exact dvd_sub (Ideal.mem_span_singleton.mp (PadicInt.appr_spec m β))
        (Ideal.mem_span_singleton.mp (PadicInt.appr_spec m α.1))
    have hle : ‖β - α.1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) :=
      (PadicInt.norm_le_pow_iff_mem_span_pow _ m).mpr (Ideal.mem_span_singleton.mpr hdvd)
    linarith

/-- Coercing the image of an infinite branch under `infiniteBranchEquivRoot` has $m$-th
$p$-adic approximation equal to the $m$-th vertex of the branch. -/
@[simp] theorem infiniteBranchEquivRoot_apply_coe {p : ℕ} [Fact p.Prime] (Q : ℤ[X])
    (b : {b : ℕ → ℤ // InfiniteBranch (fun n ↦ Q.eval n) p b}) (m : ℕ) :
    (PadicInt.appr (infiniteBranchEquivRoot Q b : ℤ_[p]) m : ℤ) = (b : ℕ → ℤ) m :=
  appr_branchLimit_eq b.2 m

/-- The inverse of `infiniteBranchEquivRoot` maps a root $\alpha \in \mathbb{Z}_p$ to its
truncated $p$-adic approximations $m \mapsto (\mathrm{appr}\; \alpha\; m : \mathbb{Z})$. -/
@[simp] theorem infiniteBranchEquivRoot_symm_apply_coe {p : ℕ} [Fact p.Prime] (Q : ℤ[X])
    (α : {α : ℤ_[p] // Polynomial.aeval α Q = 0}) (m : ℕ) :
    ((infiniteBranchEquivRoot Q).symm α : ℕ → ℤ) m = (PadicInt.appr (α : ℤ_[p]) m : ℤ) := by rfl

private lemma exists_ancestor_nonterminal_of_le {f : ℤ → ℤ} {p : ℕ}
    {k K : ℕ} (hkK : k ≤ K) {y : ℤ} (hy : y ∈ Padic.nonterminalIntVertices f p K) :
    ∃ z ∈ Padic.nonterminalIntVertices f p k, y ≡ z [ZMOD (p : ℤ) ^ k] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkK
  clear hkK
  induction d generalizing y with
  | zero => exact ⟨y, hy, Int.ModEq.refl y⟩
  | succ d ih =>
    have hy_tree := (Padic.mem_nonterminalIntVertices_iff.mp hy).1
    rw [← add_assoc, Padic.intTreeVertices_succ] at hy_tree
    rcases hy_tree with ⟨a, ha_mem, ha_nt, j, _, hy_eq⟩
    rcases ih (Padic.mem_nonterminalIntVertices_iff.mpr ⟨ha_mem, ha_nt⟩) with ⟨z, hz_mem, haz⟩
    have hya : y ≡ a [ZMOD (p : ℤ) ^ k] := Int.modEq_iff_dvd.mpr
      ⟨-(j : ℤ) * (p : ℤ) ^ d, by rw [hy_eq, pow_add]; ring⟩
    exact ⟨z, hz_mem, hya.trans haz⟩

/-- A $p$-adic valuation tree is infinite if and only if it contains at least one infinite
branch (Kőnig's lemma for finitely branching valuation trees). -/
theorem isInfiniteTree_iff_nonempty_infiniteBranch {f : ℤ → ℤ} {p : ℕ} :
    IsInfiniteTree f p ↔ Nonempty {b : ℕ → ℤ // InfiniteBranch f p b} := by
  by_cases hp0 : p = 0
  · subst hp0
    have h1 : Padic.intTreeVertices f 0 1 = ∅ := by
      rw [Padic.intTreeVertices_succ]
      exact Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, _, j, hj, _⟩ ↦ by omega
    refine ⟨fun h ↦ absurd h ?_, fun ⟨⟨b, hb⟩⟩ ↦ ?_⟩
    · rw [← not_isFiniteTree_iff_isInfiniteTree, not_not, isFiniteTree_iff]
      exact Padic.finite_totalIntTreeVertices_iff_exists_eq_empty.mpr ⟨1, h1⟩
    · have hb1 := (Padic.mem_nonterminalIntVertices_iff.mp ((infiniteBranch_iff.mp hb).1 1)).1
      rw [h1] at hb1; exact False.elim hb1
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
    refine ⟨fun hinf ↦ ?_, fun ⟨⟨b, hb⟩⟩ ↦ ?_⟩
    · classical
      rw [isInfiniteTree_iff,
        Padic.infinite_totalIntTreeVertices_iff_forall_nonterminal_nonempty hp1] at hinf
      let Deep : ℕ → ℤ → Prop := fun m x ↦ x ∈ Padic.nonterminalIntVertices f p m ∧
        ∀ k ≥ m, ∃ y ∈ Padic.nonterminalIntVertices f p k, y ≡ x [ZMOD (p : ℤ) ^ m]
      have hdeep0 : Deep 0 0 := by
        rcases hinf 0 with ⟨a, ha⟩
        have ha_eq : a = 0 := by
          simpa [Padic.intTreeVertices_zero] using (Padic.mem_nonterminalIntVertices_iff.mp ha).1
        subst ha_eq
        refine ⟨ha, fun k _ ↦ ?_⟩
        rcases hinf k with ⟨y, hy⟩
        exact ⟨y, hy, by simp [Int.ModEq]⟩
      have hstep : ∀ {m : ℕ} {x : ℤ}, Deep m x →
          ∃ z : ℤ, Deep (m + 1) z ∧ z ≡ x [ZMOD (p : ℤ) ^ m] := by
        intro m x hx
        by_contra hno; push Not at hno
        let C : Finset ℤ := (Padic.finite_nonterminalIntVertices f p (m + 1)).toFinset.filter
          (fun z ↦ z ≡ x [ZMOD (p : ℤ) ^ m])
        have hfail : ∀ z ∈ C, ∃ k ≥ m + 1, ∀ y ∈ Padic.nonterminalIntVertices f p k,
            ¬ (y ≡ z [ZMOD (p : ℤ) ^ (m + 1)]) := fun z hz ↦ by
          have hz_mem : z ∈ Padic.nonterminalIntVertices f p (m + 1) := by
            simpa [C] using (Finset.mem_filter.mp hz).1
          have hnd : ¬ Deep (m + 1) z := fun hd ↦ hno z hd (Finset.mem_filter.mp hz).2
          dsimp [Deep] at hnd; push Not at hnd; exact hnd hz_mem
        choose k_fn hk_ge hk_no using hfail
        let K : ℕ := max (m + 1) (C.attach.sup fun z ↦ k_fn z.1 z.2)
        rcases hx.2 K (le_trans (Nat.le_succ m) (le_max_left _ _)) with ⟨y, hy_mem, hyx⟩
        rcases exists_ancestor_nonterminal_of_le (le_max_left _ _) hy_mem with ⟨z, hz_mem, hyz⟩
        have hzC : z ∈ C := Finset.mem_filter.mpr
          ⟨(Padic.finite_nonterminalIntVertices f p (m + 1)).mem_toFinset.mpr hz_mem,
            (hyz.of_dvd (pow_dvd_pow (p : ℤ) (Nat.le_succ m))).symm.trans hyx⟩
        rcases exists_ancestor_nonterminal_of_le (le_trans (Finset.le_sup
            (f := fun w : C ↦ k_fn w.1 w.2) (Finset.mem_attach C ⟨z, hzC⟩)) (le_max_right _ _))
            hy_mem with ⟨y', hy'_mem, hyy'⟩
        exact hk_no z hzC y' hy'_mem
          ((hyy'.symm.of_dvd (pow_dvd_pow (p : ℤ) (hk_ge z hzC))).trans hyz)
      let step : ℕ → ℤ → ℤ := fun m x ↦
        if h : Deep m x then Classical.choose (hstep h) else x
      let b : ℕ → ℤ := fun m ↦ Nat.rec 0 step m
      have hb_deep : ∀ m : ℕ, Deep m (b m) := fun m ↦ by
        induction m with
        | zero => exact hdeep0
        | succ m ih =>
          change Deep (m + 1) (step m (b m))
          dsimp only [step]; rw [dite_eq_left ih]
          exact (Classical.choose_spec (hstep ih)).1
      refine ⟨⟨b, infiniteBranch_iff.mpr ⟨fun m ↦ (hb_deep m).1, fun m ↦ ?_⟩⟩⟩
      change step m (b m) ≡ b m [ZMOD (p : ℤ) ^ m]
      dsimp only [step]; rw [dite_eq_left (hb_deep m)]
      exact (Classical.choose_spec (hstep (hb_deep m))).2
    · rw [isInfiniteTree_iff,
        Padic.infinite_totalIntTreeVertices_iff_forall_nonterminal_nonempty hp1]
      exact fun m ↦ ⟨b m, (infiniteBranch_iff.mp hb).1 m⟩

/-- An integer polynomial $Q$ has a unique infinite branch in its $p$-adic valuation tree if and
only if $Q$ has a unique root in $\mathbb{Z}_p$. -/
theorem exists_unique_infiniteBranch_iff_exists_unique_root {p : ℕ} [Fact p.Prime] (Q : ℤ[X]) :
    (∃! b : ℕ → ℤ, InfiniteBranch (fun n ↦ Q.eval n) p b) ↔
      (∃! α : ℤ_[p], Polynomial.aeval α Q = 0) := by
  let e := infiniteBranchEquivRoot (p := p) Q
  refine ⟨fun ⟨b, hb, hu⟩ ↦ ⟨(e ⟨b, hb⟩).1, (e ⟨b, hb⟩).2, fun α hα ↦ ?_⟩,
    fun ⟨α, hα, hu⟩ ↦ ⟨(e.symm ⟨α, hα⟩).1, (e.symm ⟨α, hα⟩).2, fun b hb ↦ ?_⟩⟩
  · have hsub : e.symm ⟨α, hα⟩ = ⟨b, hb⟩ :=
      Subtype.ext (hu (e.symm ⟨α, hα⟩).1 (e.symm ⟨α, hα⟩).2)
    exact congrArg Subtype.val (e.symm_apply_eq.mp hsub)
  · have hsub : e ⟨b, hb⟩ = ⟨α, hα⟩ :=
      Subtype.ext (hu (e ⟨b, hb⟩).1 (e ⟨b, hb⟩).2)
    exact congrArg Subtype.val (e.eq_symm_apply.mpr hsub)

/-- An integer polynomial $Q$ has exactly two infinite branches in its $p$-adic valuation tree if
and only if $Q$ has exactly two distinct roots in $\mathbb{Z}_p$. -/
theorem exists_two_infiniteBranches_iff_exists_two_roots {p : ℕ} [Fact p.Prime] (Q : ℤ[X]) :
    (∃ b₁ b₂ : ℕ → ℤ, b₁ ≠ b₂ ∧ InfiniteBranch (fun n ↦ Q.eval n) p b₁ ∧
        InfiniteBranch (fun n ↦ Q.eval n) p b₂ ∧
        ∀ b : ℕ → ℤ, InfiniteBranch (fun n ↦ Q.eval n) p b → b = b₁ ∨ b = b₂) ↔
      (∃ α₁ α₂ : ℤ_[p], α₁ ≠ α₂ ∧ Polynomial.aeval α₁ Q = 0 ∧ Polynomial.aeval α₂ Q = 0 ∧
        ∀ α : ℤ_[p], Polynomial.aeval α Q = 0 → α = α₁ ∨ α = α₂) := by
  let e := infiniteBranchEquivRoot (p := p) Q
  refine ⟨fun ⟨b₁, b₂, hne, hb₁, hb₂, hall⟩ ↦
      ⟨(e ⟨b₁, hb₁⟩).1, (e ⟨b₂, hb₂⟩).1, fun h ↦ hne (congrArg Subtype.val (e.injective
        (Subtype.ext h))), (e ⟨b₁, hb₁⟩).2, (e ⟨b₂, hb₂⟩).2, fun α hα ↦ ?_⟩,
    fun ⟨α₁, α₂, hne, hα₁, hα₂, hall⟩ ↦
      ⟨(e.symm ⟨α₁, hα₁⟩).1, (e.symm ⟨α₂, hα₂⟩).1, fun h ↦ hne (congrArg Subtype.val
        (e.symm.injective (Subtype.ext h))), (e.symm ⟨α₁, hα₁⟩).2, (e.symm ⟨α₂, hα₂⟩).2,
        fun b hb ↦ ?_⟩⟩
  · rcases hall (e.symm ⟨α, hα⟩).1 (e.symm ⟨α, hα⟩).2 with h1 | h2
    · left
      have hsub : e.symm ⟨α, hα⟩ = ⟨b₁, hb₁⟩ := Subtype.ext h1
      exact congrArg Subtype.val (e.symm_apply_eq.mp hsub)
    · right
      have hsub : e.symm ⟨α, hα⟩ = ⟨b₂, hb₂⟩ := Subtype.ext h2
      exact congrArg Subtype.val (e.symm_apply_eq.mp hsub)
  · rcases hall (e ⟨b, hb⟩).1 (e ⟨b, hb⟩).2 with h1 | h2
    · left
      have hsub : e ⟨b, hb⟩ = ⟨α₁, hα₁⟩ := Subtype.ext h1
      exact congrArg Subtype.val (e.eq_symm_apply.mpr hsub)
    · right
      have hsub : e ⟨b, hb⟩ = ⟨α₂, hα₂⟩ := Subtype.ext h2
      exact congrArg Subtype.val (e.eq_symm_apply.mpr hsub)

/-! ### Branch-to-root correspondence and periodicity/unboundedness dichotomy -/

/-- Every infinite branch in the $p$-adic valuation tree of $Q \in \mathbb{Z}[X]$ yields a root
$\alpha \in \mathbb{Z}_p$ of $Q$ whose $p$-adic truncations match the branch vertices. -/
theorem exists_padicInt_root_of_infiniteBranch {p : ℕ} [Fact p.Prime] {Q : ℤ[X]}
    {b : ℕ → ℤ} (hb : InfiniteBranch (fun n ↦ Q.eval n) p b) :
    ∃ α : ℤ_[p], Polynomial.aeval α Q = 0 ∧ ∀ m : ℕ, (PadicInt.appr α m : ℤ) = b m :=
  let α := infiniteBranchEquivRoot Q ⟨b, hb⟩
  ⟨α.1, α.2, fun m ↦ infiniteBranchEquivRoot_apply_coe Q ⟨b, hb⟩ m⟩

/-- Byrnes et al.'s branch-to-root theorem: every infinite branch in the $p$-adic valuation tree
of $Q \in \mathbb{Z}[X]$ yields a root $\xi \in \mathbb{Q}_p$ of $Q$. -/
theorem byrnes_theorem_2_6 {p : ℕ} [Fact p.Prime] {Q : ℤ[X]} {b : ℕ → ℤ}
    (hb : InfiniteBranch (fun n ↦ Q.eval n) p b) :
    ∃ ξ : ℚ_[p], Polynomial.aeval ξ Q = 0 := by
  rcases exists_padicInt_root_of_infiniteBranch hb with ⟨α, hα, -⟩
  refine ⟨(α : ℚ_[p]), ?_⟩
  have hcoe : (α : ℚ_[p]) = IsScalarTower.toAlgHom ℤ ℤ_[p] ℚ_[p] α := rfl
  rw [hcoe, Polynomial.aeval_algHom_apply, hα, map_zero]

private lemma periodic_add_mul {g : ℕ → ℕ} {T : ℕ} (hT : ∀ n : ℕ, g (n + T) = g n) :
    ∀ q n : ℕ, g (n + q * T) = g n
  | 0, n => by simp
  | q + 1, n => by rw [add_mul, one_mul, ← add_assoc, hT, periodic_add_mul hT q n]

private lemma not_unbounded_of_periodic {g : ℕ → ℕ} {T : ℕ} (hT1 : 1 ≤ T)
    (hT : ∀ n : ℕ, g (n + T) = g n) : ¬ ∀ B : ℕ, ∃ n : ℕ, B ≤ g n := by
  intro hunb
  rcases hunb ((Finset.range T).sup g + 1) with ⟨n, hn⟩
  have hdiv : n = n % T + (n / T) * T := by
    have := Nat.mod_add_div n T; rw [mul_comm] at this; exact this.symm
  have hval : g n = g (n % T) := by
    conv_lhs => rw [hdiv]
    exact periodic_add_mul hT (n / T) (n % T)
  have hle : g (n % T) ≤ (Finset.range T).sup g :=
    Finset.le_sup (Finset.mem_range.mpr (Nat.mod_lt n hT1))
  omega

/-- Medina--Moll--Rowland dichotomy: for a prime $p$ and nonzero $f \in \mathbb{Z}[X]$, the
sequence $n \mapsto v_p(f(n))$ is either periodic or unbounded (never both), periodic if and only
if $f$ has no root in $\mathbb{Z}_p$, and in the periodic case its minimal period is a power of
$p$. -/
theorem medina_theorem_2_1 {p : ℕ} [hp : Fact p.Prime] {f : ℤ[X]} (hf : f ≠ 0) :
    let valSeq : ℕ → ℕ := fun n ↦ padicValInt p (f.eval (n : ℤ))
    ((∃ T ≥ 1, ∀ n : ℕ, valSeq (n + T) = valSeq n) ∨ (∀ B : ℕ, ∃ n : ℕ, B ≤ valSeq n)) ∧
    ¬ ((∃ T ≥ 1, ∀ n : ℕ, valSeq (n + T) = valSeq n) ∧
      (∀ B : ℕ, ∃ n : ℕ, B ≤ valSeq n)) ∧
    ((∃ T ≥ 1, ∀ n : ℕ, valSeq (n + T) = valSeq n) ↔
      ¬ ∃ α : ℤ_[p], Polynomial.aeval α f = 0) ∧
    (∀ hper : ∃ T ≥ 1, ∀ n : ℕ, valSeq (n + T) = valSeq n,
      ∃ k : ℕ, @Nat.find _ (Classical.decPred _) hper = p ^ k) := by
  classical
  intro valSeq
  have hunb_of_root : (∃ α : ℤ_[p], Polynomial.aeval α f = 0) →
      ∀ B : ℕ, ∃ n : ℕ, B ≤ valSeq n := by
    rintro ⟨α, hα⟩ B
    let x : ℕ → ℕ := fun k ↦ PadicInt.appr α B + k * p ^ B
    have hx_inj : Function.Injective (fun k : ℕ ↦ (x k : ℤ)) := fun k₁ k₂ h12 ↦
      Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos B)
        (Nat.add_left_cancel (Int.ofNat.inj h12))
    let S : Finset ℤ := (Finset.range (f.natDegree + 1)).image (fun k ↦ (x k : ℤ))
    have hcard : S.card = f.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_range]
    have hex_ne : ∃ k ∈ Finset.range (f.natDegree + 1), f.eval (x k : ℤ) ≠ 0 := by
      by_contra hall; push Not at hall
      have hsub : S.val ⊆ f.roots := fun z hz ↦ by
        rcases Finset.mem_image.mp (Finset.mem_val.mp hz) with ⟨k, hk, rfl⟩
        exact (Polynomial.mem_roots hf).mpr (hall k hk)
      have hle := Polynomial.card_le_degree_of_subset_roots hsub; omega
    rcases hex_ne with ⟨k, _, hfx_ne⟩
    have hmod_x : (x k : ℤ) ≡ (PadicInt.appr α B : ℤ) [ZMOD (p : ℤ) ^ B] :=
      Int.modEq_iff_dvd.mpr ⟨-(k : ℤ), by dsimp [x]; ring⟩
    have hdvd_x : (p : ℤ) ^ B ∣ f.eval (x k : ℤ) :=
      (Int.ModEq.dvd_iff (f.eval_modEq_of_modEq hmod_x).symm).mp
        (pow_dvd_eval_appr_of_aeval_eq_zero hα B)
    exact ⟨x k, ((padicValInt_dvd_iff_of_ne_one hp.out.ne_one B
      (f.eval (x k : ℤ))).mp hdvd_x).resolve_left hfx_ne⟩
  have hper_of_no_root : (¬ ∃ α : ℤ_[p], Polynomial.aeval α f = 0) →
      ∃ L : ℕ, (∀ x y : ℤ, x ≡ y [ZMOD (p : ℤ) ^ L] →
        padicValInt p (f.eval x) = padicValInt p (f.eval y)) ∧
        ∀ n : ℕ, valSeq (n + p ^ L) = valSeq n := by
    intro hno
    rw [Polynomial.exists_aeval_padicInt_eq_zero_iff_forall_exists_pow_dvd] at hno
    push Not at hno
    rcases hno with ⟨L, hL⟩
    have hcong : ∀ x y : ℤ, x ≡ y [ZMOD (p : ℤ) ^ L] →
        padicValInt p (f.eval x) = padicValInt p (f.eval y) := fun x y hxy ↦ by
      have hfy_ne : f.eval y ≠ 0 := fun h0 ↦ hL y (h0 ▸ dvd_zero _)
      have hval_lt : padicValInt p (f.eval y) < L := lt_of_not_ge fun hge ↦
        hL y ((padicValInt_dvd_iff_of_ne_one hp.out.ne_one L (f.eval y)).mpr (Or.inr hge))
      rcases Padic.isIntTerminalClass_iff.mp (Padic.isIntTerminalClass_of_padicValInt_lt hp.out
        hfy_ne hval_lt fun _ hz ↦ f.eval_modEq_of_modEq hz) with ⟨v, hv⟩
      exact (hv x hxy).2.trans (hv y (Int.ModEq.refl y)).2.symm
    refine ⟨L, hcong, fun n ↦ hcong ((n + p ^ L : ℕ) : ℤ) (n : ℤ)
      (Int.modEq_iff_dvd.mpr ⟨-1, by push_cast; ring⟩)⟩
  have hiff : (∃ T ≥ 1, ∀ n : ℕ, valSeq (n + T) = valSeq n) ↔
      ¬ ∃ α : ℤ_[p], Polynomial.aeval α f = 0 := by
    refine ⟨fun ⟨T, hT1, hT⟩ hroot ↦ not_unbounded_of_periodic hT1 hT (hunb_of_root hroot),
      fun hno ↦ ?_⟩
    rcases hper_of_no_root hno with ⟨L, _, hper_L⟩
    exact ⟨p ^ L, Nat.one_le_pow L p hp.out.pos, hper_L⟩
  have hdich : (∃ T ≥ 1, ∀ n : ℕ, valSeq (n + T) = valSeq n) ∨
      (∀ B : ℕ, ∃ n : ℕ, B ≤ valSeq n) :=
    if h : ∃ α : ℤ_[p], Polynomial.aeval α f = 0 then Or.inr (hunb_of_root h)
    else Or.inl (hiff.mpr h)
  refine ⟨hdich, fun ⟨⟨T, hT1, hT⟩, hunb⟩ ↦ not_unbounded_of_periodic hT1 hT hunb, hiff,
    fun hper ↦ ?_⟩
  let T₀ : ℕ := @Nat.find _ (Classical.decPred _) hper
  have hT₀_spec : T₀ ≥ 1 ∧ ∀ n : ℕ, valSeq (n + T₀) = valSeq n :=
    @Nat.find_spec _ (Classical.decPred _) hper
  rcases hper_of_no_root (hiff.mp hper) with ⟨L, hcong, _⟩
  let P : ℕ := p ^ L
  let g : ℕ := Nat.gcd T₀ P
  have hP_pos : 1 ≤ P := Nat.one_le_pow L p hp.out.pos
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left P hT₀_spec.1
  have hg_per : ∀ n : ℕ, valSeq (n + g) = valSeq n := fun n ↦ by
    let u : ℤ := Nat.gcdA T₀ P
    let v : ℤ := Nat.gcdB T₀ P
    have hbez : (g : ℤ) = (T₀ : ℤ) * u + (P : ℤ) * v := Nat.gcd_eq_gcd_ab T₀ P
    let m : ℕ := u.natAbs
    have hu'_nonneg : 0 ≤ u + (m : ℤ) * (P : ℤ) := by
      have h1 : (m : ℤ) ≤ (m : ℤ) * (P : ℤ) := by
        simpa using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ P by exact_mod_cast hP_pos)
          (Int.natCast_nonneg m)
      have h2 : -u ≤ (m : ℤ) := neg_le.mp (by dsimp [m]; omega)
      linarith
    let u' : ℕ := (u + (m : ℤ) * (P : ℤ)).toNat
    have hu'_eq : (u' : ℤ) = u + (m : ℤ) * (P : ℤ) := Int.toNat_of_nonneg hu'_nonneg
    have hmod_ng : ((n + g : ℕ) : ℤ) ≡ ((n + u' * T₀ : ℕ) : ℤ) [ZMOD (P : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨(m : ℤ) * (T₀ : ℤ) - v, by
        push_cast; rw [hbez, hu'_eq]; dsimp only [P]; ring⟩
    exact (hcong ((n + g : ℕ) : ℤ) ((n + u' * T₀ : ℕ) : ℤ) hmod_ng).trans
      (periodic_add_mul hT₀_spec.2 u' n)
  have hT₀_le_g : T₀ ≤ g := by
    by_contra! hlt
    exact @Nat.find_min _ (Classical.decPred _) hper g hlt ⟨hg_pos, hg_per⟩
  have hT₀_eq : T₀ = g := le_antisymm hT₀_le_g (Nat.le_of_dvd hT₀_spec.1 (Nat.gcd_dvd_left T₀ P))
  have hT₀_dvd_P : T₀ ∣ P := hT₀_eq ▸ Nat.gcd_dvd_right T₀ P
  rcases (Nat.dvd_prime_pow hp.out).mp hT₀_dvd_P with ⟨k, _, hk⟩
  exact ⟨k, hk⟩

end Papers.arxiv_2309_16637

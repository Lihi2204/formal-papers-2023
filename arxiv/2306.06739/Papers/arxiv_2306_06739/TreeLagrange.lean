module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Aharoni, Nir Drucker, Eyal Kushnir,
   Ramy Masalha, Hayim Shaul, "Generating One-Hot Maps under Encryption", arXiv:2306.06739,
   https://arxiv.org/abs/2306.06739, DOI: https://doi.org/10.1007/978-3-031-34671-2_8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06739.Circuits
public import Papers.arxiv_2306_06739.Defs
public import CslibFrontier.Foundations.Data.Polynomial.RingLagrange
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Numeric-to-One-Hot Conversion via Lagrange Interpolation and Balanced Trees

This module formalizes Section 4.3 (`sec:trees`), Algorithm 1 (`alg:tree1`, "Shallow but big"),
and Algorithm 2 (`alg:tree2`, "Small but less shallow") of Aharoni, Drucker, Kushnir, Masalha,
and Shaul, *Generating One-Hot Maps under Encryption* (`arXiv:2306.06739`):

* **Lagrange interpolation basis (`main.tex:451-456`)**: exact identification of `S[c]` and
  `P_c(x)` with Mathlib's `Lagrange.nodalWeight` and `Lagrange.basis` (and `CslibFrontier`'s
  `Lagrange.ringBasis` over rings with unit differences), proving `P_c(a) = oneHot a c`.
* **Algorithm 1 (`alg:tree1`, `main.tex:463-492`)**: balanced bottom-up product tree `T` plus
  leaf-to-root sibling path products. Proved algebraically equal to `P_c(x)` for all `x : F`,
  realized as an explicit `Cslib.Circuits.Circuit (arithSignature F) 1 (2 ^ d)` with exact
  multiplication count `2 ^ d * d + (2 ^ d - 2)` and **exact multiplicative depth `d`** (for
  `d ≥ 1`). Also formalizes the **root-to-leaf** path order (`main.tex:465`), proving it computes
  the identical polynomial with **exact multiplicative depth `2 * d - 1`**, and proves a
  counterexample to the literal uninverted `S[c]` formula in `main.tex:473,484`.
* **Algorithm 2 (`alg:tree2`, `main.tex:495-527`)**: top-down complementary tree `T₂` over `T`.
  Proved algebraically equal to `P_c(x)` for all `x : F`, realized as an explicit
  `Cslib.Circuits.Circuit (arithSignature F) 1 (2 ^ d)` with exact multiplication count
  `4 * 2 ^ d - 6` (`3 * 2 ^ d - 6` before final scalar multiplications; linear `O(n)`) and
  **exact multiplicative depth `2 * d - 1`** (for `d ≥ 1`), plus a counterexample showing that
  stopping the top-down loop at `log n - 1` (`main.tex:515`) leaves leaf values uncomputed.
* **Exact HE invariance**: decrypting homomorphic evaluations of both `alg1Circuit` and
  `alg2Circuit` recovers `oneHot a` under any `ExactHE`.
-/

public section

namespace Papers.arxiv_2306_06739

open Cslib.Circuits

/-! ### Section 4.3: Lagrange interpolation polynomials and Mathlib/CslibFrontier bridges -/

/-- The Lagrange denominator `S[c] = ∏_{i ∈ [n], i ≠ c} (c - i)` (Section 4.3, `main.tex:451`). -/
def lagrangeDenom {R : Type*} [CommRing R] (n : ℕ) (c : Fin n) : R :=
  ∏ i ∈ Finset.univ.erase c, ((c.val : R) - (i.val : R))

/-- Product expansion of `lagrangeDenom n c`. -/
theorem lagrangeDenom_eq_prod {R : Type*} [CommRing R] (n : ℕ) (c : Fin n) :
    lagrangeDenom (R := R) n c = ∏ i ∈ Finset.univ.erase c, ((c.val : R) - (i.val : R)) := by
  rfl

/-- In any characteristic-zero integral domain, `lagrangeDenom n c ≠ 0`. -/
theorem lagrangeDenom_ne_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (n : ℕ) (c : Fin n) : lagrangeDenom (R := R) n c ≠ 0 := by
  rw [lagrangeDenom, Finset.prod_ne_zero_iff]
  intro i hi
  have hne : i ≠ c := Finset.ne_of_mem_erase hi
  intro hsub
  have heq : (c.val : R) = (i.val : R) := sub_eq_zero.mp hsub
  exact hne (Fin.ext (Nat.cast_injective heq).symm)

/-- The `c`-th Lagrange basis polynomial `P_c(X) = S[c]⁻¹ ∏_{i ≠ c} (X - i)` over a field `F`
(Section 4.3, `main.tex:453`). -/
noncomputable def lagrangePoly {F : Type*} [Field F] (n : ℕ) (c : Fin n) : Polynomial F :=
  Polynomial.C (lagrangeDenom (R := F) n c)⁻¹ *
    ∏ i ∈ Finset.univ.erase c, (Polynomial.X - Polynomial.C (i.val : F))

/-- `lagrangeDenom (R := F) n c` inverted coincides with Mathlib's `Lagrange.nodalWeight`. -/
theorem lagrangeDenom_inv_eq_nodalWeight {F : Type*} [Field F] (n : ℕ) (c : Fin n) :
    (lagrangeDenom (R := F) n c)⁻¹ =
      Lagrange.nodalWeight Finset.univ (fun i : Fin n => (i.val : F)) c := by
  rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal, lagrangeDenom]

/-- `lagrangePoly n c` equals Mathlib's `Lagrange.basis Finset.univ (fun i => (i : F)) c`. -/
theorem lagrangePoly_eq_lagrangeBasis {F : Type*} [Field F] (n : ℕ) (c : Fin n) :
    lagrangePoly (F := F) n c = Lagrange.basis Finset.univ (fun i : Fin n => (i.val : F)) c := by
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ c),
    ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ c), Lagrange.nodal_eq,
    ← lagrangeDenom_inv_eq_nodalWeight, lagrangePoly]

/-- Evaluation formula for `lagrangePoly n c` at any `x : F`. -/
theorem eval_lagrangePoly {F : Type*} [Field F] (n : ℕ) (c : Fin n) (x : F) :
    (lagrangePoly (F := F) n c).eval x =
      (lagrangeDenom (R := F) n c)⁻¹ * ∏ i ∈ Finset.univ.erase c, (x - (i.val : F)) := by
  simp only [lagrangePoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X]

/-- Correctness of Lagrange interpolation for one-hot maps (`main.tex:453-455`): over any
characteristic-zero field `F`, evaluating `P_c` at `a ∈ [n]` produces `oneHot a c`. -/
theorem eval_lagrangePoly_eq_oneHot {F : Type*} [Field F] [CharZero F] {n : ℕ} (a c : Fin n) :
    (lagrangePoly (F := F) n c).eval (a.val : F) = oneHot a c := by
  rw [lagrangePoly_eq_lagrangeBasis, oneHot_apply]
  have hinj : Set.InjOn (fun i : Fin n => (i.val : F))
      ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
    fun i _ j _ h => Fin.ext (Nat.cast_injective h)
  by_cases hca : c = a
  · subst hca
    simp only [↓reduceIte]
    exact Lagrange.eval_basis_self hinj (Finset.mem_univ c)
  · simp only [hca, ↓reduceIte]
    exact Lagrange.eval_basis_of_ne (v := fun i : Fin n => (i.val : F)) hca (Finset.mem_univ a)

/-- Ring-general version reusing `CslibFrontier`'s `Lagrange.ringBasis`: over any commutative
ring `R` in which all distinct node differences `(i : R) - (j : R)` are units (e.g. `ZMod p`
for prime `p ≥ n`), evaluating `Lagrange.ringBasis` at `a ∈ [n]` produces `oneHot a c`. -/
theorem eval_ringBasis_eq_oneHot {R : Type*} [CommRing R] {n : ℕ}
    (hunit : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise fun i j =>
      IsUnit ((i.val : R) - (j.val : R)))
    (a c : Fin n) :
    (Lagrange.ringBasis Finset.univ (fun i : Fin n => (i.val : R)) c).eval (a.val : R) =
      oneHot a c := by
  rw [oneHot_apply]
  by_cases hca : c = a
  · subst hca
    simp only [↓reduceIte]
    exact Lagrange.eval_ringBasis_self hunit (Finset.mem_univ c)
  · simp only [hca, ↓reduceIte]
    exact Lagrange.eval_ringBasis_of_ne (v := fun i : Fin n => (i.val : R)) hca (Finset.mem_univ a)

/-! ### Algebraic specification of Algorithms 1 and 2 -/

/-- Bottom-up product tree `T` built in Lines 2–6 of Algorithms 1 and 2 (`main.tex:475-482`,
`506-513`): leaves hold `x - c` and each internal node holds the product of its two children. -/
def tree1Val {R : Type*} [CommRing R] (d : ℕ) (x : R) : TreeNode d → R :=
  fun v =>
    let rec go : (h : ℕ) → (v : TreeNode d) → d - v.level.val = h → R
      | 0, v, _ => x - (v.pos.val : R)
      | h + 1, v, hh =>
        have hv : v.level.val < d := by omega
        go h (v.leftChild hv) (by rw [TreeNode.level_val_leftChild]; omega) *
          go h (v.rightChild hv) (by rw [TreeNode.level_val_rightChild]; omega)
    go (d - v.level.val) v rfl

/-- Leaf value of `tree1Val d x` is `x - c`. -/
@[simp] theorem tree1Val_leaf {R : Type*} [CommRing R] (d : ℕ) (x : R) (c : Fin (2 ^ d)) :
    tree1Val d x (TreeNode.leaf c) = x - (c.val : R) := by
  have h0 : d - (TreeNode.leaf c).level.val = 0 := by
    rw [TreeNode.level_leaf, Fin.val_last, Nat.sub_self]
  have hgo : ∀ (k : ℕ) (v : TreeNode d) (hk : d - v.level.val = k),
      tree1Val.go d x k v hk = tree1Val d x v := fun k v hk => by subst hk; rfl
  rw [← hgo 0 (TreeNode.leaf c) h0, tree1Val.go, TreeNode.pos_val_leaf]

/-- Internal node recursion of `tree1Val d x`: `val(v) = val(v.l) * val(v.r)`. -/
theorem tree1Val_internal {R : Type*} [CommRing R] (d : ℕ) (x : R)
    (v : TreeNode d) (hv : v.level.val < d) :
    tree1Val d x v = tree1Val d x (v.leftChild hv) * tree1Val d x (v.rightChild hv) := by
  have hsub : ∃ h, d - v.level.val = h + 1 := ⟨d - v.level.val - 1, by omega⟩
  rcases hsub with ⟨h, hh⟩
  have hL : d - (v.leftChild hv).level.val = h := by rw [TreeNode.level_val_leftChild]; omega
  have hR : d - (v.rightChild hv).level.val = h := by rw [TreeNode.level_val_rightChild]; omega
  have hgo : ∀ (k : ℕ) (u : TreeNode d) (hk : d - u.level.val = k),
      tree1Val.go d x k u hk = tree1Val d x u := fun k u hk => by subst hk; rfl
  rw [← hgo (h + 1) v hh, tree1Val.go, hgo h (v.leftChild hv) hL, hgo h (v.rightChild hv) hR]

/-- Every node `v` of tree `T` in Algorithms 1 and 2 evaluates to the product `∏_{j ∈ subtree(v)}
(x - j)` (`main.tex:480,511`, Figure 1). -/
theorem tree1Val_eq_prod {R : Type*} [CommRing R] (d : ℕ) (x : R) (v : TreeNode d) :
    tree1Val d x v = ∏ j ∈ subtreeLeaves v, (x - (j.val : R)) := by
  suffices ∀ (h : ℕ) (v : TreeNode d), d - v.level.val = h →
      tree1Val d x v = ∏ j ∈ subtreeLeaves v, (x - (j.val : R)) from
    this (d - v.level.val) v rfl
  intro h
  induction h with
  | zero =>
    intro v hh
    have hlv : v.level = Fin.last d :=
      Fin.ext (by have := v.level.isLt; simp only [Fin.val_last]; omega)
    have hlv_val : v.level.val = d := by rw [hlv, Fin.val_last]
    have hv_eq : v = TreeNode.leaf ⟨v.pos.val,
        Nat.lt_of_lt_of_eq v.pos.isLt (congrArg (2 ^ ·) hlv_val)⟩ := by
      apply TreeNode.ext_val
      · rw [TreeNode.level_leaf]; exact hlv
      · rw [TreeNode.pos_val_leaf]
    rw [hv_eq, tree1Val_leaf, subtreeLeaves_leaf, Finset.prod_singleton]
  | succ h ih =>
    intro v hh
    have hv : v.level.val < d := by omega
    rw [tree1Val_internal d x v hv,
      ih (v.leftChild hv) (by rw [TreeNode.level_val_leftChild]; omega),
      ih (v.rightChild hv) (by rw [TreeNode.level_val_rightChild]; omega),
      subtreeLeaves_eq_union_children v hv,
      Finset.prod_union (disjoint_subtreeLeaves_children v hv)]

/-- Algebraic output of Algorithm 1 (`alg:tree1`, `main.tex:483-489`): starting from `S[c]⁻¹`,
multiply by the sibling values along `leafPath c` from leaf to root. -/
noncomputable def alg1Eval {F : Type*} [Field F] (d : ℕ) (x : F) (c : Fin (2 ^ d)) : F :=
  Fin.foldl d (fun acc k => acc * tree1Val d x ((leafPath c k).sibling (leafPath_level_pos c k)))
    (lagrangeDenom (R := F) (2 ^ d) c)⁻¹

private theorem fin_foldl_mul {R : Type*} [CommMonoid R] (d : ℕ) (f : Fin d → R) (init : R) :
    Fin.foldl d (fun acc k => acc * f k) init = init * ∏ k : Fin d, f k := by
  induction d generalizing init with
  | zero => simp only [Fin.foldl_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  | succ d ih =>
    rw [Fin.foldl_succ, ih, Fin.prod_univ_succ, mul_assoc]

/-- Algorithm 1 computes the exact Lagrange basis polynomial `P_c(x)` for every `x : F`
(not only integer categories). -/
theorem alg1Eval_eq_eval_lagrangePoly {F : Type*} [Field F] (d : ℕ) (x : F) (c : Fin (2 ^ d)) :
    alg1Eval d x c = (lagrangePoly (F := F) (2 ^ d) c).eval x := by
  rw [alg1Eval, fin_foldl_mul, eval_lagrangePoly]
  congr 1
  calc
    ∏ k : Fin d, tree1Val d x ((leafPath c k).sibling (leafPath_level_pos c k)) =
      ∏ k : Fin d, ∏ j ∈ subtreeLeaves ((leafPath c k).sibling (leafPath_level_pos c k)),
        (x - (j.val : F)) :=
      Finset.prod_congr rfl fun k _ => tree1Val_eq_prod d x _
    _ = ∏ j ∈ Finset.univ.erase c, (x - (j.val : F)) :=
      prod_subtreeLeaves_siblings (fun j : Fin (2 ^ d) => x - (j.val : F)) c

/-- Main correctness theorem for Algorithm 1 (`alg:tree1`, `main.tex:467-492`): for every
characteristic-zero field `F` and category `a ∈ [2 ^ d]`, `alg1Eval d a = oneHot a`. -/
theorem alg1Eval_eq_oneHot {F : Type*} [Field F] [CharZero F] (d : ℕ) (a : Fin (2 ^ d)) :
    alg1Eval d (a.val : F) = oneHot a := by
  funext c
  rw [alg1Eval_eq_eval_lagrangePoly, eval_lagrangePoly_eq_oneHot]

/-- Counterexample to the literal uninverted `Assume: S[c] = ∏_{i ≠ c} (c - i)` combined with
`o[c] = S[c]` in `main.tex:473,484` (and `main.tex:504,522`): at `d = 2` (`n = 4`), `x = 0`,
`c = 0`, multiplying `∏_{i ≠ 0} (0 - i) = -6` by `S[0] = -6` gives `36 ≠ 1`. -/
theorem alg1_literal_uninverted_counterexample :
    lagrangeDenom (R := ℚ) 4 ⟨0, by decide⟩ *
      (∏ i ∈ Finset.univ.erase (⟨0, by decide⟩ : Fin 4), ((0 : ℚ) - (i.val : ℚ))) = 36 ∧
    (36 : ℚ) ≠ oneHot (R := ℚ) (⟨0, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 4) := by
  constructor
  · have hset : (Finset.univ.erase (⟨0, by decide⟩ : Fin 4)) =
        {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
    simp only [lagrangeDenom, hset]
    norm_num
  · simp only [oneHot_self]
    norm_num

/-- Top-down complementary product tree `T₂` of Algorithm 2 (`alg:tree2`, `main.tex:514-520`):
`T₂.root = 1` and for every non-root node `v`, `T₂(v) = T₂(v.parent) * T(v.sibling)`. -/
def tree2Val {R : Type*} [CommRing R] (d : ℕ) (x : R) : TreeNode d → R :=
  fun v =>
    let rec go : (l : ℕ) → (v : TreeNode d) → v.level.val = l → R
      | 0, _, _ => 1
      | l + 1, v, hl =>
        have hv : 0 < v.level.val := by omega
        go l (v.parent hv) (by rw [TreeNode.level_val_parent]; omega) *
          tree1Val d x (v.sibling hv)
    go v.level.val v rfl

/-- At the root, `tree2Val d x (TreeNode.root d) = 1`. -/
@[simp] theorem tree2Val_root {R : Type*} [CommRing R] (d : ℕ) (x : R) :
    tree2Val d x (TreeNode.root d) = 1 := by
  have h0 : (TreeNode.root d).level.val = 0 := by rw [TreeNode.level_root]
  have hgo : ∀ (k : ℕ) (u : TreeNode d) (hk : u.level.val = k),
      tree2Val.go d x k u hk = tree2Val d x u := fun k u hk => by subst hk; rfl
  rw [← hgo 0 (TreeNode.root d) h0, tree2Val.go]

/-- Top-down recurrence for `tree2Val`: `T₂(v) = T₂(v.parent) * T(v.sibling)`. -/
theorem tree2Val_step {R : Type*} [CommRing R] (d : ℕ) (x : R)
    (v : TreeNode d) (hv : 0 < v.level.val) :
    tree2Val d x v = tree2Val d x (v.parent hv) * tree1Val d x (v.sibling hv) := by
  have hsub : ∃ l, v.level.val = l + 1 := ⟨v.level.val - 1, by omega⟩
  rcases hsub with ⟨l, hl⟩
  have hp : (v.parent hv).level.val = l := by rw [TreeNode.level_val_parent]; omega
  have hgo : ∀ (k : ℕ) (u : TreeNode d) (hk : u.level.val = k),
      tree2Val.go d x k u hk = tree2Val d x u := fun k u hk => by subst hk; rfl
  rw [← hgo (l + 1) v hl, tree2Val.go, hgo l (v.parent hv) hp]

/-- Key invariant of Algorithm 2's top-down tree `T₂` (Figure 2, `main.tex:555-565`): every node
`v` holds `∏_{j ∉ subtree(v)} (x - j)`. -/
theorem tree2Val_eq_prod_compl {R : Type*} [CommRing R] (d : ℕ) (x : R) (v : TreeNode d) :
    tree2Val d x v = ∏ j ∈ Finset.univ \ subtreeLeaves v, (x - (j.val : R)) := by
  suffices ∀ (l : ℕ) (v : TreeNode d), v.level.val = l →
      tree2Val d x v = ∏ j ∈ Finset.univ \ subtreeLeaves v, (x - (j.val : R)) from
    this v.level.val v rfl
  intro l
  induction l with
  | zero =>
    intro v hl
    have hv_eq : v = TreeNode.root d := by
      apply TreeNode.ext_val
      · rw [TreeNode.level_root]; exact Fin.ext hl
      · have hpos : v.pos.val < 2 ^ 0 := by rw [← hl]; exact v.pos.isLt
        rw [TreeNode.pos_val_root]
        omega
    rw [hv_eq, tree2Val_root, subtreeLeaves_root, Finset.sdiff_self, Finset.prod_empty]
  | succ l ih =>
    intro v hl
    have hv : 0 < v.level.val := by omega
    rw [tree2Val_step d x v hv, ih (v.parent hv) (by rw [TreeNode.level_val_parent]; omega),
      tree1Val_eq_prod d x (v.sibling hv)]
    have ⟨hdisj_sib, hunion_par⟩ := subtreeLeaves_parent_eq_union_sibling v hv
    have hdisj : Disjoint (Finset.univ \ subtreeLeaves (v.parent hv))
        (subtreeLeaves (v.sibling hv)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_sdiff] at hj1
      exact hj1.2 (hunion_par ▸ Finset.mem_union_right _ hj2)
    have hsdiff :
        (Finset.univ \ subtreeLeaves (v.parent hv)) ∪ subtreeLeaves (v.sibling hv) =
          Finset.univ \ subtreeLeaves v := by
      ext j
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, hunion_par]
      constructor
      · rintro (hnot | hsib)
        · exact fun hmem => hnot (Or.inl hmem)
        · exact fun hmem => Finset.disjoint_left.mp hdisj_sib hmem hsib
      · intro hnotv
        by_cases hsib : j ∈ subtreeLeaves (v.sibling hv)
        · exact Or.inr hsib
        · exact Or.inl (by tauto)
    rw [← Finset.prod_union hdisj, hsdiff]

/-- Algebraic output of Algorithm 2 (`alg:tree2`, `main.tex:521-524`): `T₂.leaf(c) * S[c]⁻¹`. -/
noncomputable def alg2Eval {F : Type*} [Field F] (d : ℕ) (x : F) (c : Fin (2 ^ d)) : F :=
  tree2Val d x (TreeNode.leaf c) * (lagrangeDenom (R := F) (2 ^ d) c)⁻¹

/-- Algorithm 2 computes the exact Lagrange basis polynomial `P_c(x)` for every `x : F`. -/
theorem alg2Eval_eq_eval_lagrangePoly {F : Type*} [Field F] (d : ℕ) (x : F) (c : Fin (2 ^ d)) :
    alg2Eval d x c = (lagrangePoly (F := F) (2 ^ d) c).eval x := by
  rw [alg2Eval, tree2Val_eq_prod_compl, subtreeLeaves_leaf, eval_lagrangePoly, mul_comm]
  congr 1
  have hsdiff : (Finset.univ : Finset (Fin (2 ^ d))) \ {c} = Finset.univ.erase c := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and,
      Finset.mem_erase, and_true]
  rw [hsdiff]

/-- Main correctness theorem for Algorithm 2 (`alg:tree2`, `main.tex:498-527`): for every
characteristic-zero field `F` and category `a ∈ [2 ^ d]`, `alg2Eval d a = oneHot a`. -/
theorem alg2Eval_eq_oneHot {F : Type*} [Field F] [CharZero F] (d : ℕ) (a : Fin (2 ^ d)) :
    alg2Eval d (a.val : F) = oneHot a := by
  funext c
  rw [alg2Eval_eq_eval_lagrangePoly, eval_lagrangePoly_eq_oneHot]

/-- Counterexample to the literal loop bound `For l in 1 to log(n) - 1` in Algorithm 2
(`main.tex:515`): stopping at `l = log n - 1` never updates leaf level `log n` of `T₂` (which
was initialized to `T₂ = T`, so `T₂.leaf(c)` remains `x - c` instead of `∏_{i ≠ c} (x - i)`).
At `d = 2` (`n = 4`), `x = 0`, `c = 0`, `T.leaf(0) * S[0]⁻¹ = 0 * (-1/6) = 0 ≠ 1`. -/
theorem alg2_literal_loop_bound_counterexample :
    tree1Val (R := ℚ) 2 0 (TreeNode.leaf ⟨0, by decide⟩) *
      (lagrangeDenom (R := ℚ) 4 ⟨0, by decide⟩)⁻¹ = 0 ∧
    (0 : ℚ) ≠ oneHot (R := ℚ) (⟨0, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 4) := by
  simp only [tree1Val_leaf, Nat.cast_zero, sub_self, zero_mul, oneHot_self, ne_eq,
    zero_ne_one, not_false_eq_true, and_self]

/-! ### Explicit `Cslib.Circuits.Circuit` constructions, multiplication counts, and exact depths -/

/-- Leaf initialization circuit (`main.tex:475-477,506-508`): takes `x` and produces `n` wires
`x - 0, x - 1, …, x - (n - 1)` with `0` multiplications and depth `0`. -/
private def leafInitCircuit (F : Type*) [Ring F] : (n : ℕ) → Circuit (arithSignature F) 1 n
  | 0 => Circuit.wiring (arithSignature F) Fin.elim0
  | n + 1 => (leafInitCircuit F n).append (shiftConstCircuit (n : F))

private theorem leafInitCircuit_eval {F : Type*} [Ring F] :
    ∀ (n : ℕ) (x : Fin 1 → F) (i : Fin n),
      (leafInitCircuit F n).eval (arithInterpretation F) x i = x 0 - (i.val : F)
  | 0, _, i => Fin.elim0 i
  | n + 1, x, i => by
    simp only [leafInitCircuit, Circuit.eval_append]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h1 : (Fin.last n : Fin (n + 1)) = Fin.natAdd n (0 : Fin 1) := by ext; simp
      rw [h1, Fin.append_right, shiftConstCircuit_eval, Fin.val_natAdd, Fin.val_zero, add_zero]
    · have h2 : j.castSucc = Fin.castAdd 1 j := rfl
      rw [h2, Fin.append_left]
      exact leafInitCircuit_eval n x j

private theorem leafInitCircuit_depth {F : Type*} [Ring F] :
    ∀ (n : ℕ) (d : Fin 1 → ℕ) (i : Fin n),
      (leafInitCircuit F n).eval (depthInterpretation (ArithOp.mulCost (F := F))) d i = d 0
  | 0, _, i => Fin.elim0 i
  | n + 1, d, i => by
    simp only [leafInitCircuit, Circuit.eval_append]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h1 : (Fin.last n : Fin (n + 1)) = Fin.natAdd n (0 : Fin 1) := by ext; simp
      rw [h1, Fin.append_right, shiftConstCircuit_depth]
    · have h2 : j.castSucc = Fin.castAdd 1 j := rfl
      rw [h2, Fin.append_left]
      exact leafInitCircuit_depth n d j

private theorem mulCount_leafInitCircuit (F : Type*) [Ring F] :
    ∀ n : ℕ, mulCount (leafInitCircuit F n) = 0
  | 0 => mulCount_wiring _
  | n + 1 => by
    simp only [leafInitCircuit, mulCount_append, mulCount_leafInitCircuit F n,
      mulCount_shiftConstCircuit, add_zero]

/-- Adjacent-pair multiplication circuit on `2 * m` inputs producing `m` outputs
`x (2i) * x (2i + 1)` with `m` multiplications and exact depth `max (d (2i)) (d (2i + 1)) + 1`. -/
private def pairMulCircuit (F : Type*) (m : ℕ) : Circuit (arithSignature F) (2 * m) m :=
  let rec go : (r : ℕ) → r ≤ m → Circuit (arithSignature F) (2 * m) r
    | 0, _ => Circuit.wiring (arithSignature F) Fin.elim0
    | r + 1, hr =>
      let prev := go r (Nat.le_of_succ_le hr)
      let one := (mulTwoCircuit F).mapInputs fun b : Fin 2 =>
        if b.val = 0 then (⟨2 * r, by omega⟩ : Fin (2 * m)) else ⟨2 * r + 1, by omega⟩
      prev.append one
  go m le_rfl

private theorem pairMulCircuit_eval {F : Type*} [Semiring F] (m : ℕ) (x : Fin (2 * m) → F)
    (i : Fin m) :
    (pairMulCircuit F m).eval (arithInterpretation F) x i =
      x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩ := by
  suffices ∀ (r : ℕ) (hr : r ≤ m) (i : Fin r),
      (pairMulCircuit.go F m r hr).eval (arithInterpretation F) x i =
        x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩ from
    this m le_rfl i
  intro r
  induction r with
  | zero => intro _ i; exact Fin.elim0 i
  | succ r ih =>
    intro hr i
    simp only [pairMulCircuit.go, Circuit.eval_append, Circuit.eval_mapInputs]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h1 : (Fin.last r : Fin (r + 1)) = Fin.natAdd r (0 : Fin 1) := by ext; simp
      rw [h1, Fin.append_right, mulTwoCircuit_eval]
      simp only [Function.comp_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
        Fin.val_natAdd, add_zero]
    · have h2 : j.castSucc = Fin.castAdd 1 j := rfl
      rw [h2, Fin.append_left]
      exact ih (Nat.le_of_succ_le hr) j

private theorem pairMulCircuit_depth {F : Type*} (m : ℕ) (d : Fin (2 * m) → ℕ) (i : Fin m) :
    (pairMulCircuit F m).eval (depthInterpretation (ArithOp.mulCost (F := F))) d i =
      max (d ⟨2 * i.val, by omega⟩) (d ⟨2 * i.val + 1, by omega⟩) + 1 := by
  suffices ∀ (r : ℕ) (hr : r ≤ m) (i : Fin r),
      (pairMulCircuit.go F m r hr).eval (depthInterpretation (ArithOp.mulCost (F := F))) d i =
        max (d ⟨2 * i.val, by omega⟩) (d ⟨2 * i.val + 1, by omega⟩) + 1 from
    this m le_rfl i
  intro r
  induction r with
  | zero => intro _ i; exact Fin.elim0 i
  | succ r ih =>
    intro hr i
    simp only [pairMulCircuit.go, Circuit.eval_append, Circuit.eval_mapInputs]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h1 : (Fin.last r : Fin (r + 1)) = Fin.natAdd r (0 : Fin 1) := by ext; simp
      rw [h1, Fin.append_right, mulTwoCircuit_depth]
      simp only [Function.comp_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
        Fin.val_natAdd, add_zero]
    · have h2 : j.castSucc = Fin.castAdd 1 j := rfl
      rw [h2, Fin.append_left]
      exact ih (Nat.le_of_succ_le hr) j

private theorem mulCount_pairMulCircuit (F : Type*) (m : ℕ) :
    mulCount (pairMulCircuit F m) = m := by
  suffices ∀ (r : ℕ) (hr : r ≤ m), mulCount (pairMulCircuit.go F m r hr) = r from this m le_rfl
  intro r
  induction r with
  | zero => intro _; exact mulCount_wiring _
  | succ r ih =>
    intro hr
    simp only [pairMulCircuit.go, mulCount_append, mulCount_mapInputs, mulCount_mulTwoCircuit,
      ih (Nat.le_of_succ_le hr)]

/-- Number of nodes in levels `d, d - 1, …, d - r` (heights `0` through `r`) of a depth-`d`
balanced binary tree. -/
private abbrev treePrefixSize (d : ℕ) : ℕ → ℕ
  | 0 => 2 ^ d
  | r + 1 => treePrefixSize d r + 2 ^ (d - (r + 1))

private theorem treePrefixSize_ge_pow (d r : ℕ) : 2 ^ (d - r) ≤ treePrefixSize d r := by
  cases r with
  | zero => simp only [treePrefixSize, Nat.sub_zero, le_rfl]
  | succ r => simp only [treePrefixSize]; omega

/-- Index inside `Fin (treePrefixSize d r)` of node at height `h ≤ r` (level `d - h`) and
position `pos < 2 ^ (d - h)`. -/
private def treeWireIdx (d : ℕ) :
    (r h : ℕ) → h ≤ r → Fin (2 ^ (d - h)) → Fin (treePrefixSize d r)
  | 0, 0, _, pos => pos
  | r + 1, h, hh, pos =>
    if hlt : h ≤ r then
      Fin.castAdd (2 ^ (d - (r + 1))) (treeWireIdx d r h hlt pos)
    else
      have heq : h = r + 1 := by omega
      Fin.natAdd (treePrefixSize d r) (Fin.cast (by rw [heq]) pos)

/-- Shared bottom-up tree circuit computing all nodes at heights `0` through `r` (`r < d`) of
tree `T` in Algorithms 1 and 2 (`main.tex:475-482,506-513`). -/
private def tree1PrefixCircuit (F : Type*) [Ring F] (d : ℕ) :
    (r : ℕ) → r < d → Circuit (arithSignature F) 1 (treePrefixSize d r)
  | 0, _ => leafInitCircuit F (2 ^ d)
  | r + 1, hr =>
    let prev := tree1PrefixCircuit F d r (Nat.lt_of_succ_lt hr)
    let m := 2 ^ (d - (r + 1))
    have hpow : 2 * m = 2 ^ (d - r) := by
      have hsub : d - r = (d - (r + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ']
    let nextLayer :=
      (pairMulCircuit F m).mapInputs fun idx : Fin (2 * m) =>
        treeWireIdx d r r le_rfl (Fin.cast hpow idx)
    ((Circuit.id (arithSignature F) (treePrefixSize d r)).append nextLayer).comp prev

private theorem tree1PrefixCircuit_eval {F : Type*} [CommRing F] (d : ℕ) :
    ∀ (r : ℕ) (hr : r < d) (x : Fin 1 → F) (h : ℕ) (hh : h ≤ r) (pos : Fin (2 ^ (d - h))),
      (tree1PrefixCircuit F d r hr).eval (arithInterpretation F) x (treeWireIdx d r h hh pos) =
        tree1Val d (x 0) ⟨⟨d - h, by omega⟩, pos⟩
  | 0, _, x, 0, _, pos => by
    rw [tree1PrefixCircuit, treeWireIdx, leafInitCircuit_eval]
    have hl : (⟨⟨d - 0, by omega⟩, pos⟩ : TreeNode d) = TreeNode.leaf pos := by
      apply TreeNode.ext_val
      · rw [TreeNode.level_leaf]; apply Fin.ext; simp only [Fin.val_last, Nat.sub_zero]
      · rw [TreeNode.pos_val_leaf]
    rw [hl, tree1Val_leaf]
  | r + 1, hr, x, h, hh, pos => by
    rw [tree1PrefixCircuit, treeWireIdx, Circuit.eval_comp, Circuit.eval_append]
    split_ifs with hlt
    · rw [Fin.append_left, Circuit.eval_wiring]
      exact tree1PrefixCircuit_eval d r (Nat.lt_of_succ_lt hr) x h hlt pos
    · have heq : h = r + 1 := by omega
      subst heq
      rw [Fin.append_right, Circuit.eval_mapInputs, pairMulCircuit_eval]
      simp only [Function.comp_apply, Fin.cast_refl, id_eq]
      have hpow : 2 * 2 ^ (d - (r + 1)) = 2 ^ (d - r) := by
        have hsub : d - r = (d - (r + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ']
      have hL := tree1PrefixCircuit_eval d r (Nat.lt_of_succ_lt hr) x r le_rfl
        (Fin.cast hpow ⟨2 * pos.val, by omega⟩)
      have hR := tree1PrefixCircuit_eval d r (Nat.lt_of_succ_lt hr) x r le_rfl
        (Fin.cast hpow ⟨2 * pos.val + 1, by omega⟩)
      rw [hL, hR]
      let v : TreeNode d := ⟨⟨d - (r + 1), by omega⟩, pos⟩
      have hv : v.level.val < d := by simp only [v]; omega
      rw [tree1Val_internal d (x 0) v hv]
      have hvL : (⟨⟨d - r, by omega⟩, Fin.cast hpow ⟨2 * pos.val, by omega⟩⟩ : TreeNode d) =
          v.leftChild hv := by
        apply TreeNode.ext_val
        · apply Fin.ext; rw [TreeNode.level_val_leftChild]; simp only [v]; omega
        · rw [TreeNode.pos_val_leftChild]; rfl
      have hvR : (⟨⟨d - r, by omega⟩, Fin.cast hpow ⟨2 * pos.val + 1, by omega⟩⟩ : TreeNode d) =
          v.rightChild hv := by
        apply TreeNode.ext_val
        · apply Fin.ext; rw [TreeNode.level_val_rightChild]; simp only [v]; omega
        · rw [TreeNode.pos_val_rightChild]; rfl
      rw [hvL, hvR]

private theorem tree1PrefixCircuit_depth {F : Type*} [Ring F] (d : ℕ) :
    ∀ (r : ℕ) (hr : r < d) (h : ℕ) (hh : h ≤ r) (pos : Fin (2 ^ (d - h))),
      (tree1PrefixCircuit F d r hr).eval (depthInterpretation (ArithOp.mulCost (F := F)))
        (fun _ => 0) (treeWireIdx d r h hh pos) = h
  | 0, _, 0, _, pos => by
    rw [tree1PrefixCircuit, treeWireIdx, leafInitCircuit_depth]
  | r + 1, hr, h, hh, pos => by
    rw [tree1PrefixCircuit, treeWireIdx, Circuit.eval_comp, Circuit.eval_append]
    split_ifs with hlt
    · rw [Fin.append_left, Circuit.eval_wiring]
      exact tree1PrefixCircuit_depth (F := F) d r (Nat.lt_of_succ_lt hr) h hlt pos
    · have heq : h = r + 1 := by omega
      subst heq
      rw [Fin.append_right, Circuit.eval_mapInputs, pairMulCircuit_depth]
      simp only [Function.comp_apply, Fin.cast_refl, id_eq]
      have hpow : 2 * 2 ^ (d - (r + 1)) = 2 ^ (d - r) := by
        have hsub : d - r = (d - (r + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ']
      have hL := tree1PrefixCircuit_depth (F := F) d r (Nat.lt_of_succ_lt hr) r le_rfl
        (Fin.cast hpow ⟨2 * pos.val, by omega⟩)
      have hR := tree1PrefixCircuit_depth (F := F) d r (Nat.lt_of_succ_lt hr) r le_rfl
        (Fin.cast hpow ⟨2 * pos.val + 1, by omega⟩)
      rw [hL, hR, max_self]

private theorem mulCount_tree1PrefixCircuit (F : Type*) [Ring F] (d : ℕ) :
    ∀ (r : ℕ) (hr : r < d),
      mulCount (tree1PrefixCircuit F d r hr) + 2 ^ (d - r) = 2 ^ d
  | 0, _ => by
    rw [tree1PrefixCircuit, mulCount_leafInitCircuit, Nat.sub_zero, zero_add]
  | r + 1, hr => by
    have ih := mulCount_tree1PrefixCircuit F d r (Nat.lt_of_succ_lt hr)
    rw [tree1PrefixCircuit, mulCount_comp, mulCount_append, mulCount_wiring,
      mulCount_mapInputs, mulCount_pairMulCircuit, zero_add]
    have hpow : 2 ^ (d - r) = 2 ^ (d - (r + 1)) + 2 ^ (d - (r + 1)) := by
      have hsub : d - r = (d - (r + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ, mul_two]
    omega

/-- Sequential multiplication chain `init * x₀ * x₁ * … * x_{k-1}` starting from scalar constant
`init : F` and multiplying `k` input wires in order `0, 1, …, k - 1`. Uses `k` multiplications
and computes exact depth `foldl (fun acc i => max acc (d i) + 1) 0`. -/
private def scalarMulChainCircuit {F : Type*} (init : F) :
    (k : ℕ) → Circuit (arithSignature F) k 1
  | 0 => constCircuit 0 init
  | k + 1 =>
    let prev := (scalarMulChainCircuit init k).mapInputs Fin.castSucc
    let last := Circuit.wiring (arithSignature F) (fun _ : Fin 1 => Fin.last k)
    (mulTwoCircuit F).comp (prev.append last)

private theorem scalarMulChainCircuit_eval {F : Type*} [Semiring F] (init : F) :
    ∀ (k : ℕ) (x : Fin k → F) (j : Fin 1),
      (scalarMulChainCircuit init k).eval (arithInterpretation F) x j =
        Fin.foldl k (fun acc i => acc * x i) init
  | 0, _, _ => by simp only [scalarMulChainCircuit, constCircuit_eval, Fin.foldl_zero]
  | k + 1, x, _ => by
    simp only [scalarMulChainCircuit, Circuit.eval_comp, mulTwoCircuit_eval, Circuit.eval_append,
      Circuit.eval_mapInputs, Circuit.eval_wiring]
    change Fin.append _ _ (Fin.castAdd 1 0) * Fin.append _ _ (Fin.natAdd 1 0) = _
    rw [Fin.append_left, Fin.append_right, scalarMulChainCircuit_eval init k (x ∘ Fin.castSucc) 0,
      Fin.foldl_succ_last]
    rfl

private theorem scalarMulChainCircuit_depth {F : Type*} (init : F) :
    ∀ (k : ℕ) (d : Fin k → ℕ) (j : Fin 1),
      (scalarMulChainCircuit init k).eval (depthInterpretation (ArithOp.mulCost (F := F))) d j =
        Fin.foldl k (fun acc i => max acc (d i) + 1) 0
  | 0, _, _ => by
    rw [scalarMulChainCircuit, Fin.foldl_zero, constCircuit_depth]
  | k + 1, d, _ => by
    simp only [scalarMulChainCircuit, Circuit.eval_comp, mulTwoCircuit_depth, Circuit.eval_append,
      Circuit.eval_mapInputs, Circuit.eval_wiring]
    change max (Fin.append _ _ (Fin.castAdd 1 0)) (Fin.append _ _ (Fin.natAdd 1 0)) + 1 = _
    rw [Fin.append_left, Fin.append_right,
      scalarMulChainCircuit_depth init k (d ∘ Fin.castSucc) 0, Fin.foldl_succ_last]
    rfl

private theorem mulCount_scalarMulChainCircuit {F : Type*} (init : F) :
    ∀ k : ℕ, mulCount (scalarMulChainCircuit init k) = k
  | 0 => mulCount_constCircuit 0 init
  | k + 1 => by
    simp only [scalarMulChainCircuit, mulCount_comp, mulCount_append, mulCount_mapInputs,
      mulCount_wiring, mulCount_mulTwoCircuit, mulCount_scalarMulChainCircuit init k, add_zero]

private theorem foldl_ascending_depth :
    ∀ (k : ℕ), Fin.foldl k (fun acc (i : Fin k) => max acc i.val + 1) 0 = k
  | 0 => rfl
  | k + 1 => by
    rw [Fin.foldl_succ_last]
    have ih := foldl_ascending_depth k
    simp only [Fin.val_castSucc] at ih ⊢
    rw [ih, Fin.val_last, max_self]

private theorem foldl_descending_depth :
    ∀ (k : ℕ) (d : ℕ), k ≤ d → 0 < k →
      Fin.foldl k (fun acc (i : Fin k) => max acc (d - 1 - i.val) + 1) 0 = d + k - 1
  | 0, _, _, hk_pos => absurd hk_pos (lt_irrefl 0)
  | 1, d, hk, _ => by
    rw [Fin.foldl_succ_last, Fin.foldl_zero]
    simp only [Fin.val_last, Nat.sub_zero, Nat.zero_max]
    omega
  | k + 2, d, hk, _ => by
    rw [Fin.foldl_succ_last]
    have ih := foldl_descending_depth (k + 1) d (by omega) (Nat.succ_pos k)
    simp only [Fin.val_castSucc] at ih ⊢
    rw [ih, Fin.val_last]
    omega

/-- Wire index in `tree1PrefixCircuit F d (d - 1)` of the `k`-th sibling along `leafPath c`
(height `k`, level `d - k`). -/
private def alg1SiblingWire {d : ℕ} (hd : 0 < d) (c : Fin (2 ^ d)) (k : Fin d) :
    Fin (treePrefixSize d (d - 1)) :=
  let v := (leafPath c k).sibling (leafPath_level_pos c k)
  have hv_lvl : v.level.val = d - k.val := by
    rw [TreeNode.level_sibling, leafPath_level_val]
  treeWireIdx d (d - 1) k.val (by omega) (Fin.cast (by rw [hv_lvl]) v.pos)

/-- Parallel leaf-to-root (or root-to-leaf, controlled by `rev`) product stage of Algorithm 1
wired directly to the outputs of `tree1PrefixCircuit F d (d - 1)`. -/
private noncomputable def alg1PathStage (F : Type*) [Field F] (d : ℕ) (hd : 0 < d)
    (rev : Bool) : Circuit (arithSignature F) (treePrefixSize d (d - 1)) (2 ^ d) :=
  let rec go : (r : ℕ) → r ≤ 2 ^ d →
      Circuit (arithSignature F) (treePrefixSize d (d - 1)) r
    | 0, _ => Circuit.wiring (arithSignature F) Fin.elim0
    | r + 1, hr =>
      let c : Fin (2 ^ d) := ⟨r, hr⟩
      let prev := go r (Nat.le_of_succ_le hr)
      let one :=
        (scalarMulChainCircuit (lagrangeDenom (R := F) (2 ^ d) c)⁻¹ d).mapInputs fun k : Fin d =>
          let k' : Fin d := if rev then ⟨d - 1 - k.val, by omega⟩ else k
          alg1SiblingWire hd c k'
      prev.append one
  go (2 ^ d) le_rfl

/-- Explicit `Cslib.Circuits.Circuit` realization of Algorithm 1 (`alg:tree1`, "Shallow but big",
`main.tex:467-492`) in leaf-to-root order for any `d ≥ 1` (`n = 2 ^ d`). -/
noncomputable def alg1Circuit (F : Type*) [Field F] (d : ℕ) (hd : 0 < d) :
    Circuit (arithSignature F) 1 (2 ^ d) :=
  (alg1PathStage F d hd false).comp (tree1PrefixCircuit F d (d - 1) (by omega))

/-- Explicit `Cslib.Circuits.Circuit` realization of Algorithm 1 in **root-to-leaf** order
(`main.tex:465`), computing the same polynomial with multiplicative depth `2 * d - 1`. -/
noncomputable def alg1RootToLeafCircuit (F : Type*) [Field F] (d : ℕ) (hd : 0 < d) :
    Circuit (arithSignature F) 1 (2 ^ d) :=
  (alg1PathStage F d hd true).comp (tree1PrefixCircuit F d (d - 1) (by omega))

private theorem alg1PathStage_eval {F : Type*} [Field F] (d : ℕ) (hd : 0 < d) (rev : Bool)
    (y : Fin (treePrefixSize d (d - 1)) → F) (c : Fin (2 ^ d)) :
    (alg1PathStage F d hd rev).eval (arithInterpretation F) y c =
      Fin.foldl d
        (fun acc k =>
          acc * y (alg1SiblingWire hd c (if rev then ⟨d - 1 - k.val, by omega⟩ else k)))
        (lagrangeDenom (R := F) (2 ^ d) c)⁻¹ := by
  suffices ∀ (r : ℕ) (hr : r ≤ 2 ^ d) (i : Fin r),
      (alg1PathStage.go F d hd rev r hr).eval (arithInterpretation F) y i =
        Fin.foldl d
          (fun acc k =>
            acc * y (alg1SiblingWire hd ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
              (if rev then ⟨d - 1 - k.val, by omega⟩ else k)))
          (lagrangeDenom (R := F) (2 ^ d) ⟨i.val, lt_of_lt_of_le i.isLt hr⟩)⁻¹ from
    this (2 ^ d) le_rfl c
  intro r
  induction r with
  | zero => intro _ i; exact Fin.elim0 i
  | succ r ih =>
    intro hr i
    simp only [alg1PathStage.go, Circuit.eval_append, Circuit.eval_mapInputs]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h1 : (Fin.last r : Fin (r + 1)) = Fin.natAdd r (0 : Fin 1) := by ext; simp
      rw [h1, Fin.append_right, scalarMulChainCircuit_eval]
      simp only [Function.comp_apply, Fin.val_natAdd, Fin.val_zero, add_zero]
    · have h2 : j.castSucc = Fin.castAdd 1 j := rfl
      rw [h2, Fin.append_left]
      exact ih (Nat.le_of_succ_le hr) j

private theorem alg1PathStage_depth {F : Type*} [Field F] (d : ℕ) (hd : 0 < d) (rev : Bool)
    (yd : Fin (treePrefixSize d (d - 1)) → ℕ) (c : Fin (2 ^ d)) :
    (alg1PathStage F d hd rev).eval (depthInterpretation (ArithOp.mulCost (F := F))) yd c =
      Fin.foldl d
        (fun acc k =>
          max acc (yd (alg1SiblingWire hd c (if rev then ⟨d - 1 - k.val, by omega⟩ else k))) + 1)
        0 := by
  suffices ∀ (r : ℕ) (hr : r ≤ 2 ^ d) (i : Fin r),
      (alg1PathStage.go F d hd rev r hr).eval
          (depthInterpretation (ArithOp.mulCost (F := F))) yd i =
        Fin.foldl d
          (fun acc k =>
            max acc (yd (alg1SiblingWire hd ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
              (if rev then ⟨d - 1 - k.val, by omega⟩ else k))) + 1)
          0 from
    this (2 ^ d) le_rfl c
  intro r
  induction r with
  | zero => intro _ i; exact Fin.elim0 i
  | succ r ih =>
    intro hr i
    simp only [alg1PathStage.go, Circuit.eval_append, Circuit.eval_mapInputs]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h1 : (Fin.last r : Fin (r + 1)) = Fin.natAdd r (0 : Fin 1) := by ext; simp
      rw [h1, Fin.append_right, scalarMulChainCircuit_depth]
      simp only [Function.comp_apply, Fin.val_natAdd, Fin.val_zero, add_zero]
    · have h2 : j.castSucc = Fin.castAdd 1 j := rfl
      rw [h2, Fin.append_left]
      exact ih (Nat.le_of_succ_le hr) j

private theorem mulCount_alg1PathStage (F : Type*) [Field F] (d : ℕ) (hd : 0 < d) (rev : Bool) :
    mulCount (alg1PathStage F d hd rev) = 2 ^ d * d := by
  suffices ∀ (r : ℕ) (hr : r ≤ 2 ^ d), mulCount (alg1PathStage.go F d hd rev r hr) = r * d from
    this (2 ^ d) le_rfl
  intro r
  induction r with
  | zero => intro _; simp only [alg1PathStage.go, mulCount_wiring, zero_mul]
  | succ r ih =>
    intro hr
    simp only [alg1PathStage.go, mulCount_append, mulCount_mapInputs,
      mulCount_scalarMulChainCircuit, ih (Nat.le_of_succ_le hr), Nat.add_mul, one_mul]

/-- `alg1Circuit` computes `alg1Eval d (x 0)` (and hence `lagrangePoly`) exactly for all `x`. -/
theorem alg1Circuit_eval {F : Type*} [Field F] (d : ℕ) (hd : 0 < d)
    (x : Fin 1 → F) (c : Fin (2 ^ d)) :
    (alg1Circuit F d hd).eval (arithInterpretation F) x c = alg1Eval d (x 0) c := by
  rw [alg1Circuit, Circuit.eval_comp, alg1PathStage_eval, alg1Eval]
  congr 1
  funext acc k
  congr 1
  have hif : (if false = true then (⟨d - 1 - k.val, by omega⟩ : Fin d) else k) = k := rfl
  rw [hif, alg1SiblingWire, tree1PrefixCircuit_eval]
  congr 1
  apply TreeNode.ext_val
  · apply Fin.ext
    dsimp only
    rw [TreeNode.level_sibling, leafPath_level_val]
  · simp only [Fin.val_cast]

/-- `alg1RootToLeafCircuit` computes the exact same polynomial `alg1Eval d (x 0)` for all `x`. -/
theorem alg1RootToLeafCircuit_eval {F : Type*} [Field F] (d : ℕ) (hd : 0 < d)
    (x : Fin 1 → F) (c : Fin (2 ^ d)) :
    (alg1RootToLeafCircuit F d hd).eval (arithInterpretation F) x c = alg1Eval d (x 0) c := by
  rw [alg1RootToLeafCircuit, Circuit.eval_comp, alg1PathStage_eval, fin_foldl_mul,
    alg1Eval, fin_foldl_mul]
  congr 1
  let e : Fin d ≃ Fin d :=
    { toFun := fun k => ⟨d - 1 - k.val, by omega⟩
      invFun := fun k => ⟨d - 1 - k.val, by omega⟩
      left_inv := fun k => Fin.ext (by dsimp only; omega)
      right_inv := fun k => Fin.ext (by dsimp only; omega) }
  refine Fintype.prod_equiv e _ _ fun k => ?_
  have hif : (if true = true then (⟨d - 1 - k.val, by omega⟩ : Fin d) else k) = e k := rfl
  rw [hif, alg1SiblingWire, tree1PrefixCircuit_eval]
  congr 1
  apply TreeNode.ext_val
  · apply Fin.ext
    dsimp only
    rw [TreeNode.level_sibling, leafPath_level_val]
  · simp only [Fin.val_cast]

/-- Exact multiplication count of `alg1Circuit F d`: `2 ^ d * d + (2 ^ d - 2)` (consisting of
`2 ^ d - 2` multiplications for tree `T` plus `2 ^ d * d` path multiplications, `O(n log n)`,
`main.tex:465`). -/
theorem mulCount_alg1Circuit (F : Type*) [Field F] (d : ℕ) (hd : 0 < d) :
    mulCount (alg1Circuit F d hd) = 2 ^ d * d + (2 ^ d - 2) := by
  rw [alg1Circuit, mulCount_comp, mulCount_alg1PathStage]
  have htree := mulCount_tree1PrefixCircuit F d (d - 1) (by omega)
  have hsub : d - (d - 1) = 1 := by omega
  rw [hsub, pow_one] at htree
  omega

/-- Exact multiplicative depth of Algorithm 1 in **leaf-to-root** order (`alg1Circuit`):
**`mulDepth (alg1Circuit F d hd) = d` (`= log₂ n`)**, matching `main.tex:465`. -/
theorem mulDepth_alg1Circuit (F : Type*) [Field F] (d : ℕ) (hd : 0 < d) :
    mulDepth (alg1Circuit F d hd) = d := by
  rw [mulDepth_eq_sup_eval]
  have hpt : ∀ c : Fin (2 ^ d),
      (alg1Circuit F d hd).eval (depthInterpretation (ArithOp.mulCost (F := F))) (fun _ => 0) c =
        d := by
    intro c
    rw [alg1Circuit, Circuit.eval_comp, alg1PathStage_depth]
    have hcongr :
        Fin.foldl d
          (fun acc k =>
            max acc ((tree1PrefixCircuit F d (d - 1) (by omega)).eval
              (depthInterpretation (ArithOp.mulCost (F := F))) (fun _ => 0)
              (alg1SiblingWire hd c (if false then ⟨d - 1 - k.val, by omega⟩ else k))) + 1) 0 =
        Fin.foldl d (fun acc (k : Fin d) => max acc k.val + 1) 0 := by
      congr 1
      funext acc k
      simp only [Bool.false_eq_true, ↓reduceIte, alg1SiblingWire, tree1PrefixCircuit_depth]
    rw [hcongr, foldl_ascending_depth]
  refine le_antisymm (Finset.sup_le fun c _ => (hpt c).le) ?_
  have h0 := Finset.le_sup
    (f := fun c : Fin (2 ^ d) =>
      (alg1Circuit F d hd).eval (depthInterpretation (ArithOp.mulCost (F := F))) (fun _ => 0) c)
    (Finset.mem_univ (⟨0, Nat.two_pow_pos d⟩ : Fin (2 ^ d)))
  rwa [hpt] at h0

/-- Exact multiplicative depth of Algorithm 1 in **root-to-leaf** order (`alg1RootToLeafCircuit`):
**`mulDepth (alg1RootToLeafCircuit F d hd) = 2 * d - 1`** (`≈ 2 log₂ n`), rigorously proving
the depth separation asserted in `main.tex:465`. -/
theorem mulDepth_alg1RootToLeafCircuit (F : Type*) [Field F] (d : ℕ) (hd : 0 < d) :
    mulDepth (alg1RootToLeafCircuit F d hd) = 2 * d - 1 := by
  rw [mulDepth_eq_sup_eval]
  have hpt : ∀ c : Fin (2 ^ d),
      (alg1RootToLeafCircuit F d hd).eval
          (depthInterpretation (ArithOp.mulCost (F := F))) (fun _ => 0) c = 2 * d - 1 := by
    intro c
    rw [alg1RootToLeafCircuit, Circuit.eval_comp, alg1PathStage_depth]
    have hcongr :
        Fin.foldl d
          (fun acc k =>
            max acc ((tree1PrefixCircuit F d (d - 1) (by omega)).eval
              (depthInterpretation (ArithOp.mulCost (F := F))) (fun _ => 0)
              (alg1SiblingWire hd c (if true then ⟨d - 1 - k.val, by omega⟩ else k))) + 1) 0 =
        Fin.foldl d (fun acc (k : Fin d) => max acc (d - 1 - k.val) + 1) 0 := by
      congr 1
      funext acc k
      simp only [↓reduceIte, alg1SiblingWire, tree1PrefixCircuit_depth]
    rw [hcongr, foldl_descending_depth d d le_rfl hd]
    omega
  refine le_antisymm (Finset.sup_le fun c _ => (hpt c).le) ?_
  have h0 := Finset.le_sup
    (f := fun c : Fin (2 ^ d) =>
      (alg1RootToLeafCircuit F d hd).eval
        (depthInterpretation (ArithOp.mulCost (F := F))) (fun _ => 0) c)
    (Finset.mem_univ (⟨0, Nat.two_pow_pos d⟩ : Fin (2 ^ d)))
  rwa [hpt] at h0

/-- Exact HE correctness of `alg1Circuit`: evaluating homomorphically on `Enc(a)` and decrypting
each output yields `oneHot a`. -/
theorem alg1Circuit_exactHE {F R₂ : Type*} [Field F] [CharZero F] [Semiring R₂]
    (he : ExactHE F R₂) (d : ℕ) (hd : 0 < d) (a : Fin (2 ^ d)) :
    he.dec ∘ (alg1Circuit F d hd).eval (arithInterpretationWith F he.enc)
      (he.enc ∘ fun _ : Fin 1 => (a.val : F)) = oneHot a := by
  rw [he.dec_eval_circuit]
  funext c
  rw [alg1Circuit_eval, alg1Eval_eq_oneHot]

/-! ### Explicit `Cslib.Circuits.Circuit` realization of Algorithm 2 (`alg:tree2`) -/

/-- One top-down expansion step of Algorithm 2 (`main.tex:515-520`): given the `T` wires
(size `treePrefixSize d (d - 1)`) followed by level `l` of `T₂` (`2 ^ l` wires), computes level
`l + 1` of `T₂` (`2 ^ (l + 1)` wires) via `v_{T₂} = parent_{T₂} * sib_T` using `2 ^ (l + 1)`
multiplications. -/
private def alg2LevelStep (F : Type*) (d l : ℕ) (hl : l + 1 ≤ d) :
    Circuit (arithSignature F) (treePrefixSize d (d - 1) + 2 ^ l) (2 ^ (l + 1)) :=
  let rec go : (r : ℕ) → r ≤ 2 ^ (l + 1) →
      Circuit (arithSignature F) (treePrefixSize d (d - 1) + 2 ^ l) r
    | 0, _ => Circuit.wiring (arithSignature F) Fin.elim0
    | r + 1, hr =>
      let prev := go r (Nat.le_of_succ_le hr)
      let pos : Fin (2 ^ (l + 1)) := ⟨r, hr⟩
      let parIdx : Fin (2 ^ l) :=
        ⟨r / 2, by
          have h2 : 2 ^ (l + 1) = 2 ^ l * 2 := Nat.pow_succ 2 l
          have hlt : r < 2 ^ l * 2 := Nat.lt_of_lt_of_eq hr h2
          exact Nat.div_lt_of_lt_mul (by linarith)⟩
      let sibIdx : Fin (2 ^ (d - (d - (l + 1)))) :=
        Fin.cast (by congr 1; omega) (siblingPos pos)
      let sibWire : Fin (treePrefixSize d (d - 1)) :=
        treeWireIdx d (d - 1) (d - (l + 1)) (by omega) sibIdx
      let one := (mulTwoCircuit F).mapInputs fun b : Fin 2 =>
        if b.val = 0 then Fin.natAdd (treePrefixSize d (d - 1)) parIdx
        else Fin.castAdd (2 ^ l) sibWire
      prev.append one
  go (2 ^ (l + 1)) le_rfl

private theorem alg2LevelStep_eval {F : Type*} [Semiring F] (d l : ℕ) (hl : l + 1 ≤ d)
    (tWires : Fin (treePrefixSize d (d - 1)) → F) (t2Prev : Fin (2 ^ l) → F)
    (pos : Fin (2 ^ (l + 1))) :
    (alg2LevelStep F d l hl).eval (arithInterpretation F) (Fin.append tWires t2Prev) pos =
      t2Prev ⟨pos.val / 2, by
          have h2 : 2 ^ (l + 1) = 2 ^ l * 2 := Nat.pow_succ 2 l
          exact Nat.div_lt_of_lt_mul (by linarith [Nat.lt_of_lt_of_eq pos.isLt h2])⟩ *
        tWires (treeWireIdx d (d - 1) (d - (l + 1)) (by omega)
          (Fin.cast (by congr 1; omega) (siblingPos pos))) := by
  suffices ∀ (r : ℕ) (hr : r ≤ 2 ^ (l + 1)) (i : Fin r),
      (alg2LevelStep.go F d l hl r hr).eval (arithInterpretation F) (Fin.append tWires t2Prev) i =
        t2Prev ⟨i.val / 2, by
            have h2 : 2 ^ (l + 1) = 2 ^ l * 2 := Nat.pow_succ 2 l
            exact Nat.div_lt_of_lt_mul
              (by linarith [Nat.lt_of_lt_of_eq (lt_of_lt_of_le i.isLt hr) h2])⟩ *
          tWires (treeWireIdx d (d - 1) (d - (l + 1)) (by omega)
            (Fin.cast (by congr 1; omega) (siblingPos ⟨i.val, lt_of_lt_of_le i.isLt hr⟩))) from
    this (2 ^ (l + 1)) le_rfl pos
  intro r
  induction r with
  | zero => intro _ i; exact Fin.elim0 i
  | succ r ih =>
    intro hr i
    simp only [alg2LevelStep.go, Circuit.eval_append, Circuit.eval_mapInputs]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h1 : (Fin.last r : Fin (r + 1)) = Fin.natAdd r (0 : Fin 1) := by ext; simp
      rw [h1, Fin.append_right, mulTwoCircuit_eval]
      simp only [Function.comp_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
        Fin.append_left, Fin.append_right, Fin.val_natAdd, add_zero]
    · have h2 : j.castSucc = Fin.castAdd 1 j := rfl
      rw [h2, Fin.append_left]
      exact ih (Nat.le_of_succ_le hr) j

private theorem alg2LevelStep_depth {F : Type*} (d l : ℕ) (hl : l + 1 ≤ d)
    (td : Fin (treePrefixSize d (d - 1)) → ℕ) (t2d : Fin (2 ^ l) → ℕ)
    (pos : Fin (2 ^ (l + 1))) :
    (alg2LevelStep F d l hl).eval (depthInterpretation (ArithOp.mulCost (F := F)))
        (Fin.append td t2d) pos =
      max (t2d ⟨pos.val / 2, by
            have h2 : 2 ^ (l + 1) = 2 ^ l * 2 := Nat.pow_succ 2 l
            exact Nat.div_lt_of_lt_mul (by linarith [Nat.lt_of_lt_of_eq pos.isLt h2])⟩)
          (td (treeWireIdx d (d - 1) (d - (l + 1)) (by omega)
            (Fin.cast (by congr 1; omega) (siblingPos pos)))) + 1 := by
  suffices ∀ (r : ℕ) (hr : r ≤ 2 ^ (l + 1)) (i : Fin r),
      (alg2LevelStep.go F d l hl r hr).eval (depthInterpretation (ArithOp.mulCost (F := F)))
          (Fin.append td t2d) i =
        max (t2d ⟨i.val / 2, by
              have h2 : 2 ^ (l + 1) = 2 ^ l * 2 := Nat.pow_succ 2 l
              exact Nat.div_lt_of_lt_mul
                (by linarith [Nat.lt_of_lt_of_eq (lt_of_lt_of_le i.isLt hr) h2])⟩)
            (td (treeWireIdx d (d - 1) (d - (l + 1)) (by omega)
              (Fin.cast (by congr 1; omega)
                (siblingPos ⟨i.val, lt_of_lt_of_le i.isLt hr⟩)))) + 1 from
    this (2 ^ (l + 1)) le_rfl pos
  intro r
  induction r with
  | zero => intro _ i; exact Fin.elim0 i
  | succ r ih =>
    intro hr i
    simp only [alg2LevelStep.go, Circuit.eval_append, Circuit.eval_mapInputs]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h1 : (Fin.last r : Fin (r + 1)) = Fin.natAdd r (0 : Fin 1) := by ext; simp
      rw [h1, Fin.append_right, mulTwoCircuit_depth]
      simp only [Function.comp_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
        Fin.append_left, Fin.append_right, Fin.val_natAdd, add_zero]
    · have h2 : j.castSucc = Fin.castAdd 1 j := rfl
      rw [h2, Fin.append_left]
      exact ih (Nat.le_of_succ_le hr) j

private theorem mulCount_alg2LevelStep (F : Type*) (d l : ℕ) (hl : l + 1 ≤ d) :
    mulCount (alg2LevelStep F d l hl) = 2 ^ (l + 1) := by
  suffices ∀ (r : ℕ) (hr : r ≤ 2 ^ (l + 1)), mulCount (alg2LevelStep.go F d l hl r hr) = r from
    this (2 ^ (l + 1)) le_rfl
  intro r
  induction r with
  | zero => intro _; exact mulCount_wiring _
  | succ r ih =>
    intro hr
    simp only [alg2LevelStep.go, mulCount_append, mulCount_mapInputs, mulCount_mulTwoCircuit,
      ih (Nat.le_of_succ_le hr)]

/-- Recursive top-down circuit computing `T` together with level `l` of `T₂` (`1 ≤ l ≤ d`). -/
private def alg2UpToLevel (F : Type*) [Ring F] (d : ℕ) (hd : 0 < d) :
    (l : ℕ) → 1 ≤ l → l ≤ d →
      Circuit (arithSignature F) 1 (treePrefixSize d (d - 1) + 2 ^ l)
  | 0, hl1, _ => absurd hl1 (by decide)
  | 1, _, _ =>
    let base := tree1PrefixCircuit F d (d - 1) (by omega)
    let lvl1 : Circuit (arithSignature F) (treePrefixSize d (d - 1)) (2 ^ 1) :=
      Circuit.wiring (arithSignature F) fun pos : Fin (2 ^ 1) =>
        treeWireIdx d (d - 1) (d - 1) le_rfl (Fin.cast (by congr 1; omega) (siblingPos pos))
    ((Circuit.id (arithSignature F) (treePrefixSize d (d - 1))).append lvl1).comp base
  | l + 2, _, hl =>
    let prev := alg2UpToLevel F d hd (l + 1) (by omega) (by omega)
    let keepT : Circuit (arithSignature F) (treePrefixSize d (d - 1) + 2 ^ (l + 1))
        (treePrefixSize d (d - 1)) :=
      Circuit.wiring (arithSignature F) (Fin.castAdd (2 ^ (l + 1)))
    (keepT.append (alg2LevelStep F d (l + 1) hl)).comp prev

private theorem alg2UpToLevel_eval {F : Type*} [CommRing F] (d : ℕ) (hd : 0 < d) :
    ∀ (l : ℕ) (hl1 : 1 ≤ l) (hl : l ≤ d) (x : Fin 1 → F),
      (∀ w : Fin (treePrefixSize d (d - 1)),
        (alg2UpToLevel F d hd l hl1 hl).eval (arithInterpretation F) x (Fin.castAdd (2 ^ l) w) =
          (tree1PrefixCircuit F d (d - 1) (by omega)).eval (arithInterpretation F) x w) ∧
      (∀ pos : Fin (2 ^ l),
        (alg2UpToLevel F d hd l hl1 hl).eval (arithInterpretation F) x
            (Fin.natAdd (treePrefixSize d (d - 1)) pos) =
          tree2Val d (x 0) ⟨⟨l, by omega⟩, pos⟩)
  | 0, hl1, _, _ => absurd hl1 (by decide)
  | 1, _, _, x => by
    constructor
    · intro w
      simp only [alg2UpToLevel, Circuit.eval_comp, Circuit.eval_append, Fin.append_left,
        Circuit.eval_wiring, Function.comp_apply, id_eq]
    · intro pos
      simp only [alg2UpToLevel, Circuit.eval_comp, Circuit.eval_append, Fin.append_right,
        Circuit.eval_wiring, Function.comp_apply]
      rw [tree1PrefixCircuit_eval]
      let v : TreeNode d := ⟨⟨1, by omega⟩, pos⟩
      have hv : 0 < v.level.val := by simp only [v]; decide
      rw [tree2Val_step d (x 0) v hv]
      have hpar : v.parent hv = TreeNode.root d := by
        apply TreeNode.ext_val
        · rw [TreeNode.level_root]; apply Fin.ext; rw [TreeNode.level_val_parent]; rfl
        · have hp : pos.val < 2 := pos.isLt
          rw [TreeNode.pos_val_parent, TreeNode.pos_val_root]
          simp only [v]
          omega
      rw [hpar, tree2Val_root, one_mul]
      congr 1
      apply TreeNode.ext_val
      · apply Fin.ext; rw [TreeNode.level_sibling]; simp only [v]; omega
      · simp only [Fin.val_cast, siblingPos_val, TreeNode.pos_val_sibling, v]
  | l + 2, _, hl, x => by
    have ⟨ihT, ihT2⟩ := alg2UpToLevel_eval d hd (l + 1) (by omega) (by omega) x
    constructor
    · intro w
      simp only [alg2UpToLevel, Circuit.eval_comp, Circuit.eval_append, Fin.append_left,
        Circuit.eval_wiring, Function.comp_apply, ihT w]
    · intro pos
      simp only [alg2UpToLevel, Circuit.eval_comp, Circuit.eval_append, Fin.append_right]
      have hsplit :
          (alg2UpToLevel F d hd (l + 1) (by omega) (by omega)).eval (arithInterpretation F) x =
            Fin.append
              ((tree1PrefixCircuit F d (d - 1) (by omega)).eval (arithInterpretation F) x)
              (fun p : Fin (2 ^ (l + 1)) => tree2Val d (x 0) ⟨⟨l + 1, by omega⟩, p⟩) := by
        funext idx
        refine Fin.addCases (fun w => ?_) (fun p => ?_) idx
        · rw [Fin.append_left]; exact ihT w
        · rw [Fin.append_right]; exact ihT2 p
      rw [hsplit, alg2LevelStep_eval, tree1PrefixCircuit_eval]
      let v : TreeNode d := ⟨⟨l + 2, by omega⟩, pos⟩
      have hv : 0 < v.level.val := by simp only [v]; omega
      rw [tree2Val_step d (x 0) v hv]
      congr 1
      · congr 1
        apply TreeNode.ext_val
        · apply Fin.ext; rw [TreeNode.level_val_parent]; simp only [v]; omega
        · rw [TreeNode.pos_val_parent]
      · congr 1
        apply TreeNode.ext_val
        · apply Fin.ext; rw [TreeNode.level_sibling]; simp only [v]; omega
        · simp only [Fin.val_cast, siblingPos_val, TreeNode.pos_val_sibling, v]

private theorem alg2UpToLevel_depth {F : Type*} [Ring F] (d : ℕ) (hd : 0 < d) :
    ∀ (l : ℕ) (hl1 : 1 ≤ l) (hl : l ≤ d),
      (∀ w : Fin (treePrefixSize d (d - 1)),
        (alg2UpToLevel F d hd l hl1 hl).eval
            (depthInterpretation (ArithOp.mulCost (F := F))) (fun _ => 0) (Fin.castAdd (2 ^ l) w) =
          (tree1PrefixCircuit F d (d - 1) (by omega)).eval
            (depthInterpretation (ArithOp.mulCost (F := F))) (fun _ => 0) w) ∧
      (∀ pos : Fin (2 ^ l),
        (alg2UpToLevel F d hd l hl1 hl).eval
            (depthInterpretation (ArithOp.mulCost (F := F))) (fun _ => 0)
            (Fin.natAdd (treePrefixSize d (d - 1)) pos) = d + l - 2)
  | 0, hl1, _ => absurd hl1 (by decide)
  | 1, _, _ => by
    constructor
    · intro w
      simp only [alg2UpToLevel, Circuit.eval_comp, Circuit.eval_append, Fin.append_left,
        Circuit.eval_wiring, Function.comp_apply, id_eq]
    · intro pos
      simp only [alg2UpToLevel, Circuit.eval_comp, Circuit.eval_append, Fin.append_right,
        Circuit.eval_wiring, Function.comp_apply, tree1PrefixCircuit_depth]
      omega
  | l + 2, _, hl => by
    have ⟨ihT, ihT2⟩ := alg2UpToLevel_depth (F := F) d hd (l + 1) (by omega) (by omega)
    constructor
    · intro w
      simp only [alg2UpToLevel, Circuit.eval_comp, Circuit.eval_append, Fin.append_left,
        Circuit.eval_wiring, Function.comp_apply, ihT w]
    · intro pos
      simp only [alg2UpToLevel, Circuit.eval_comp, Circuit.eval_append, Fin.append_right]
      have hsplit :
          (alg2UpToLevel F d hd (l + 1) (by omega) (by omega)).eval
              (depthInterpretation (ArithOp.mulCost (F := F))) (fun _ => 0) =
            Fin.append
              ((tree1PrefixCircuit F d (d - 1) (by omega)).eval
                (depthInterpretation (ArithOp.mulCost (F := F))) (fun _ => 0))
              (fun _ : Fin (2 ^ (l + 1)) => d + (l + 1) - 2) := by
        funext idx
        refine Fin.addCases (fun w => ?_) (fun p => ?_) idx
        · rw [Fin.append_left]; exact ihT w
        · rw [Fin.append_right]; exact ihT2 p
      rw [hsplit, alg2LevelStep_depth, tree1PrefixCircuit_depth]
      omega

private theorem mulCount_alg2UpToLevel (F : Type*) [Ring F] (d : ℕ) (hd : 0 < d) :
    ∀ (l : ℕ) (hl1 : 1 ≤ l) (hl : l ≤ d),
      mulCount (alg2UpToLevel F d hd l hl1 hl) + 6 = 2 ^ d + 2 * 2 ^ l
  | 0, hl1, _ => absurd hl1 (by decide)
  | 1, _, _ => by
    simp only [alg2UpToLevel, mulCount_comp, mulCount_append, mulCount_wiring, add_zero]
    have htree := mulCount_tree1PrefixCircuit F d (d - 1) (by omega)
    have hsub : d - (d - 1) = 1 := by omega
    rw [hsub, pow_one] at htree
    omega
  | l + 2, _, hl => by
    have ih := mulCount_alg2UpToLevel F d hd (l + 1) (by omega) (by omega)
    simp only [alg2UpToLevel, mulCount_comp, mulCount_append, mulCount_wiring, zero_add,
      mulCount_alg2LevelStep]
    have hpow : 2 ^ (l + 2) = 2 * 2 ^ (l + 1) := Nat.pow_succ'
    omega

/-- Parallel scalar-scaling layer multiplying the `2 ^ d` leaves of `T₂` by `S[c]⁻¹`
(`main.tex:521-523`). -/
private noncomputable def alg2ScaleLayer (F : Type*) [Field F] (d : ℕ) :
    Circuit (arithSignature F) (treePrefixSize d (d - 1) + 2 ^ d) (2 ^ d) :=
  let rec go : (r : ℕ) → r ≤ 2 ^ d →
      Circuit (arithSignature F) (treePrefixSize d (d - 1) + 2 ^ d) r
    | 0, _ => Circuit.wiring (arithSignature F) Fin.elim0
    | r + 1, hr =>
      let prev := go r (Nat.le_of_succ_le hr)
      let c : Fin (2 ^ d) := ⟨r, hr⟩
      let one := (scaleConstCircuit (lagrangeDenom (R := F) (2 ^ d) c)⁻¹).mapInputs fun _ =>
        Fin.natAdd (treePrefixSize d (d - 1)) c
      prev.append one
  go (2 ^ d) le_rfl

private theorem alg2ScaleLayer_eval {F : Type*} [Field F] (d : ℕ)
    (y : Fin (treePrefixSize d (d - 1) + 2 ^ d) → F) (c : Fin (2 ^ d)) :
    (alg2ScaleLayer F d).eval (arithInterpretation F) y c =
      (lagrangeDenom (R := F) (2 ^ d) c)⁻¹ * y (Fin.natAdd (treePrefixSize d (d - 1)) c) := by
  suffices ∀ (r : ℕ) (hr : r ≤ 2 ^ d) (i : Fin r),
      (alg2ScaleLayer.go F d r hr).eval (arithInterpretation F) y i =
        (lagrangeDenom (R := F) (2 ^ d) ⟨i.val, lt_of_lt_of_le i.isLt hr⟩)⁻¹ *
          y (Fin.natAdd (treePrefixSize d (d - 1)) ⟨i.val, lt_of_lt_of_le i.isLt hr⟩) from
    this (2 ^ d) le_rfl c
  intro r
  induction r with
  | zero => intro _ i; exact Fin.elim0 i
  | succ r ih =>
    intro hr i
    simp only [alg2ScaleLayer.go, Circuit.eval_append, Circuit.eval_mapInputs]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h1 : (Fin.last r : Fin (r + 1)) = Fin.natAdd r (0 : Fin 1) := by ext; simp
      rw [h1, Fin.append_right, scaleConstCircuit_eval]
      simp only [Function.comp_apply, Fin.val_natAdd, Fin.val_zero, add_zero]
    · have h2 : j.castSucc = Fin.castAdd 1 j := rfl
      rw [h2, Fin.append_left]
      exact ih (Nat.le_of_succ_le hr) j

private theorem alg2ScaleLayer_depth {F : Type*} [Field F] (d : ℕ)
    (yd : Fin (treePrefixSize d (d - 1) + 2 ^ d) → ℕ) (c : Fin (2 ^ d)) :
    (alg2ScaleLayer F d).eval (depthInterpretation (ArithOp.mulCost (F := F))) yd c =
      yd (Fin.natAdd (treePrefixSize d (d - 1)) c) + 1 := by
  suffices ∀ (r : ℕ) (hr : r ≤ 2 ^ d) (i : Fin r),
      (alg2ScaleLayer.go F d r hr).eval (depthInterpretation (ArithOp.mulCost (F := F))) yd i =
        yd (Fin.natAdd (treePrefixSize d (d - 1)) ⟨i.val, lt_of_lt_of_le i.isLt hr⟩) + 1 from
    this (2 ^ d) le_rfl c
  intro r
  induction r with
  | zero => intro _ i; exact Fin.elim0 i
  | succ r ih =>
    intro hr i
    simp only [alg2ScaleLayer.go, Circuit.eval_append, Circuit.eval_mapInputs]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h1 : (Fin.last r : Fin (r + 1)) = Fin.natAdd r (0 : Fin 1) := by ext; simp
      rw [h1, Fin.append_right, scaleConstCircuit_depth]
      simp only [Function.comp_apply, Fin.val_natAdd, Fin.val_zero, add_zero]
    · have h2 : j.castSucc = Fin.castAdd 1 j := rfl
      rw [h2, Fin.append_left]
      exact ih (Nat.le_of_succ_le hr) j

private theorem mulCount_alg2ScaleLayer (F : Type*) [Field F] (d : ℕ) :
    mulCount (alg2ScaleLayer F d) = 2 ^ d := by
  suffices ∀ (r : ℕ) (hr : r ≤ 2 ^ d), mulCount (alg2ScaleLayer.go F d r hr) = r from
    this (2 ^ d) le_rfl
  intro r
  induction r with
  | zero => intro _; exact mulCount_wiring _
  | succ r ih =>
    intro hr
    simp only [alg2ScaleLayer.go, mulCount_append, mulCount_mapInputs, mulCount_scaleConstCircuit,
      ih (Nat.le_of_succ_le hr)]

/-- Explicit `Cslib.Circuits.Circuit` realization of Algorithm 2 (`alg:tree2`, "Small but less
shallow", `main.tex:498-527`) for any `d ≥ 1` (`n = 2 ^ d`). -/
noncomputable def alg2Circuit (F : Type*) [Field F] (d : ℕ) (hd : 0 < d) :
    Circuit (arithSignature F) 1 (2 ^ d) :=
  (alg2ScaleLayer F d).comp (alg2UpToLevel F d hd d hd le_rfl)

/-- `alg2Circuit` evaluates identically to `alg2Eval d (x 0)` (and hence `lagrangePoly`) for all
`x`. -/
theorem alg2Circuit_eval {F : Type*} [Field F] (d : ℕ) (hd : 0 < d)
    (x : Fin 1 → F) (c : Fin (2 ^ d)) :
    (alg2Circuit F d hd).eval (arithInterpretation F) x c = alg2Eval d (x 0) c := by
  rw [alg2Circuit, Circuit.eval_comp, alg2ScaleLayer_eval,
    (alg2UpToLevel_eval d hd d hd le_rfl x).2, alg2Eval, mul_comm]
  congr 2
  apply TreeNode.ext_val
  · rw [TreeNode.level_leaf]; rfl
  · rw [TreeNode.pos_val_leaf]

/-- Exact multiplication count of `alg2Circuit F d`: `4 * 2 ^ d - 6` (consisting of `3 * 2 ^ d - 6`
ciphertext-ciphertext multiplications for `T` and `T₂` plus `2 ^ d` leaf scalar multiplications,
linear `O(n)` vs `O(n log n)` for Algorithm 1, `main.tex:496`). -/
theorem mulCount_alg2Circuit (F : Type*) [Field F] (d : ℕ) (hd : 0 < d) :
    mulCount (alg2Circuit F d hd) = 4 * 2 ^ d - 6 := by
  rw [alg2Circuit, mulCount_comp, mulCount_alg2ScaleLayer]
  have hup := mulCount_alg2UpToLevel F d hd d hd le_rfl
  have hpow : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  omega

/-- Exact multiplicative depth of Algorithm 2 (`alg2Circuit`):
**`mulDepth (alg2Circuit F d hd) = 2 * d - 1`** (`≈ 2 log₂ n`), matching `main.tex:496`. -/
theorem mulDepth_alg2Circuit (F : Type*) [Field F] (d : ℕ) (hd : 0 < d) :
    mulDepth (alg2Circuit F d hd) = 2 * d - 1 := by
  rw [mulDepth_eq_sup_eval]
  have hpt : ∀ c : Fin (2 ^ d),
      (alg2Circuit F d hd).eval (depthInterpretation (ArithOp.mulCost (F := F))) (fun _ => 0) c =
        2 * d - 1 := by
    intro c
    rw [alg2Circuit, Circuit.eval_comp, alg2ScaleLayer_depth,
      (alg2UpToLevel_depth (F := F) d hd d hd le_rfl).2 c]
    omega
  refine le_antisymm (Finset.sup_le fun c _ => (hpt c).le) ?_
  have h0 := Finset.le_sup
    (f := fun c : Fin (2 ^ d) =>
      (alg2Circuit F d hd).eval (depthInterpretation (ArithOp.mulCost (F := F))) (fun _ => 0) c)
    (Finset.mem_univ (⟨0, Nat.two_pow_pos d⟩ : Fin (2 ^ d)))
  rwa [hpt] at h0

/-- Exact HE correctness of `alg2Circuit`: evaluating homomorphically on `Enc(a)` and decrypting
each output yields `oneHot a`. -/
theorem alg2Circuit_exactHE {F R₂ : Type*} [Field F] [CharZero F] [Semiring R₂]
    (he : ExactHE F R₂) (d : ℕ) (hd : 0 < d) (a : Fin (2 ^ d)) :
    he.dec ∘ (alg2Circuit F d hd).eval (arithInterpretationWith F he.enc)
      (he.enc ∘ fun _ : Fin 1 => (a.val : F)) = oneHot a := by
  rw [he.dec_eval_circuit]
  funext c
  rw [alg2Circuit_eval, alg2Eval_eq_oneHot]

end Papers.arxiv_2306_06739

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Higher-order
   generalizations of the $A_6^{(1)}$- and $A_4^{(1)}$-surface type $q$-Painlev\'e equations",
   arXiv:2304.03467 (v1), https://arxiv.org/abs/2304.03467v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Complement
public import Papers.arxiv_2304_03467.AffineWeylLifts

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Coxeter.Geometric.Sign

/-!
# Lattice Coordinates, Automorphisms, and Extended Affine Weyl Group Isomorphisms

Formalization of the lattice-automorphism action on $\mathbb{Z}^{n+1}$ ($n \ge 2$) from
Section 2.1 of Nakazono (`arXiv:2304.03467v1`), proving the fundamental relations, internal
direct- and semidirect-product decompositions, shift expressions, and full group isomorphisms from
$W(A_{n-1}^{(1)})$, $W(A_1^{(1)})$, and $\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$ onto the
lattice transformation subgroups of $\mathrm{Perm}(\mathbb{Z}^{n+1})$ under standard Lean axioms
(`\label{lemma:lattice_Weyl}` (ii)–(iii), `\label{lemma:lattice_Weyl_2}` (i)–(ii)).

## Main declarations

- `LatticeCoord`, `shiftSpatial`, `shiftZero`, `spatialSum`, `coordSum`: $(n + 1)$-dimensional
  lattice coordinates, shifts, and coordinate sums.
- `latticeS`, `latticePi`, `latticeW1`, `latticeS0`, `latticeW0`, `latticeR`, `latticeSAll`,
  `latticeT`, `latticeChainS`, `latticeExtHom`: lattice automorphisms, shift operators, and the
  homomorphism $\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)}) \to^* \mathrm{Perm}(\mathbb{Z}^{n+1})$.
- `erratum_rels_s_pi_n2_printed_false`, `rels_s_pi_n2_commute`: counterexample on $\mathbb{Z}^3$
  to $(\pi^2 s_1)^2 = 1$ in `\eqref{eqn:rels_s_pi_io_n=2}` (`arXiv:2304.03467v1`, $n = 2$) and
  sharp commutativity repair $\pi^2 s_1 = s_1 \pi^2$.
- `lattice_fundamental_A1A1`, `lattice_fundamental_AnA1`: complete fundamental relations.
- `latticeSubgroupA`, `latticeSubgroupA1`, `latticeSubgroupR`, `latticeSubgroupAA1`,
  `latticeSubgroupAR`, `latticeSubgroupA1R`, `latticeSubgroupExt`: lattice subgroups and
  decompositions (`normal_and_isComplement_latticeSubgroupA_A1`, `normal_and_isComplement_with_R`).
- `latticeSubgroupAA1MulEquivProdOfTwo`, `latticeSubgroupA1MulEquiv`, `latticeSubgroupAMulEquiv`,
  `latticeSubgroupExtMulEquiv`: full group isomorphisms onto the lattice transformation groups.
-/

@[expose] public section

namespace Papers.arxiv_2304_03467

open scoped Pointwise

section LatticeCoordinates

/-- $(n + 1)$-dimensional integer lattice coordinates `(l₁, ..., lₙ, l₀)`. -/
abbrev LatticeCoord (n : ℕ) := (Fin n → ℤ) × ℤ

/-- Forward shift $l_{i+1} \mapsto l_{i+1} + 1$ in the $i$-th spatial coordinate (`i : Fin n`). -/
def shiftSpatial {n : ℕ} (i : Fin n) (x : LatticeCoord n) : LatticeCoord n :=
  (fun j ↦ if j = i then x.1 j + 1 else x.1 j, x.2)
theorem shiftSpatial_def {n : ℕ} (i : Fin n) (x : LatticeCoord n) :
    shiftSpatial i x = (fun j ↦ if j = i then x.1 j + 1 else x.1 j, x.2) := rfl
@[simp, grind =] theorem shiftSpatial_fst {n : ℕ} (i : Fin n) (x : LatticeCoord n) (j : Fin n) :
    (shiftSpatial i x).1 j = if j = i then x.1 j + 1 else x.1 j := rfl
@[simp, grind =] theorem shiftSpatial_snd {n : ℕ} (i : Fin n) (x : LatticeCoord n) :
    (shiftSpatial i x).2 = x.2 := rfl
theorem shiftSpatial_comm {n : ℕ} (i j : Fin n) (x : LatticeCoord n) :
    shiftSpatial i (shiftSpatial j x) = shiftSpatial j (shiftSpatial i x) :=
  Prod.ext (funext fun _ ↦ by simp only [shiftSpatial_fst]; split_ifs <;> rfl) rfl

/-- Forward shift $l_0 \mapsto l_0 + 1$ in the zeroth lattice coordinate. -/
def shiftZero {n : ℕ} (x : LatticeCoord n) : LatticeCoord n := (x.1, x.2 + 1)
theorem shiftZero_def {n : ℕ} (x : LatticeCoord n) : shiftZero x = (x.1, x.2 + 1) := rfl
@[simp, grind =] theorem shiftZero_fst {n : ℕ} (x : LatticeCoord n) : (shiftZero x).1 = x.1 := rfl
@[simp, grind =] theorem shiftZero_snd {n : ℕ} (x : LatticeCoord n) :
    (shiftZero x).2 = x.2 + 1 := rfl
theorem shiftSpatial_shiftZero {n : ℕ} (i : Fin n) (x : LatticeCoord n) :
    shiftSpatial i (shiftZero x) = shiftZero (shiftSpatial i x) := rfl

/-- Spatial coordinate sum $\sum_{i=1}^n l_i$. -/
def spatialSum {n : ℕ} (x : LatticeCoord n) : ℤ := ∑ i : Fin n, x.1 i
theorem spatialSum_def {n : ℕ} (x : LatticeCoord n) : spatialSum x = ∑ i : Fin n, x.1 i := rfl
@[simp] theorem spatialSum_shiftSpatial {n : ℕ} (i : Fin n) (x : LatticeCoord n) :
    spatialSum (shiftSpatial i x) = spatialSum x + 1 := by
  simp only [spatialSum_def, shiftSpatial_fst]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ x.1 j) (Finset.mem_univ i),
    ite_eq_left rfl, Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_erase.mp hj).1]; ring
@[simp] theorem spatialSum_shiftZero {n : ℕ} (x : LatticeCoord n) :
    spatialSum (shiftZero x) = spatialSum x := rfl

/-- Total coordinate sum $l_{0\cdots n} = l_0 + \sum_{i=1}^n l_i$. -/
def coordSum {n : ℕ} (x : LatticeCoord n) : ℤ := x.2 + spatialSum x
theorem coordSum_def {n : ℕ} (x : LatticeCoord n) : coordSum x = x.2 + spatialSum x := rfl
@[simp] theorem coordSum_shiftSpatial {n : ℕ} (i : Fin n) (x : LatticeCoord n) :
    coordSum (shiftSpatial i x) = coordSum x + 1 := by
  simp only [coordSum_def, shiftSpatial_snd, spatialSum_shiftSpatial]; ring
@[simp] theorem coordSum_shiftZero {n : ℕ} (x : LatticeCoord n) :
    coordSum (shiftZero x) = coordSum x + 1 := by
  simp only [coordSum_def, shiftZero_snd, spatialSum_shiftZero]; ring

end LatticeCoordinates

section LatticeAutomorphisms

private lemma perm_apply_inv {α : Type*} (g : Equiv.Perm α) (x : α) : g (g⁻¹ x) = x :=
  g.apply_symm_apply x
private lemma sq_eq_one_of_comm {G : Type*} [Group G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (hcomm : a * b = b * a) : (a * b) ^ 2 = 1 := by
  rw [sq, mul_assoc, ← mul_assoc b, ← hcomm, ← mul_assoc, ← mul_assoc, ha, one_mul, hb]
private lemma cube_eq_one_of_braid {G : Type*} [Group G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (hbraid : a * b * a = b * a * b) : (a * b) ^ 3 = 1 := by
  rw [pow_three, show a * b * (a * b * (a * b)) = (a * b * a) * (b * a * b) by
    simp only [mul_assoc], hbraid,
    show b * a * b * (b * a * b) = b * (a * ((b * b) * a)) * b by simp only [mul_assoc],
    hb, one_mul, ha, mul_one, hb]

private def cycEquiv {n : ℕ} (hn : 2 ≤ n) : Fin n ≃ Fin n where
  toFun j := ⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  invFun j := ⟨(j.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  left_inv j := Fin.ext (by
    have hj := j.2; dsimp only
    by_cases h : j.1 + 1 < n
    · rw [Nat.mod_eq_of_lt h, show j.1 + 1 + n - 1 = j.1 + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]
    · rw [show j.1 + 1 = n by omega, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega)
  right_inv j := Fin.ext (by
    have hj := j.2; dsimp only
    by_cases h0 : j.1 = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
        show n - 1 + 1 = n by omega, Nat.mod_self]
    · rw [show j.1 + n - 1 = (j.1 - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : j.1 - 1 < n), show j.1 - 1 + 1 = j.1 by omega,
        Nat.mod_eq_of_lt hj])
private lemma cycEquiv_val {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    (cycEquiv hn j).1 = (j.1 + 1) % n := rfl
private lemma cycEquiv_symm_val {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    ((cycEquiv hn).symm j).1 = (j.1 + n - 1) % n := rfl

/-- Lattice reflection $s_{k+1}$ swapping $l_{k+1} \leftrightarrow l_{k+2}$ (`2 ≤ n`). -/
def latticeS {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) : Equiv.Perm (LatticeCoord n) :=
  Function.Involutive.toPerm
    (fun x ↦ (fun j ↦ x.1 (Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ j), x.2))
    (fun x ↦ Prod.ext (funext fun j ↦ by dsimp only; simp) rfl)
theorem latticeS_def {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) (x : LatticeCoord n) :
    latticeS hn k x = (fun j ↦ x.1 (Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ j), x.2) := rfl
@[simp, grind =] theorem latticeS_apply_fst {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1))
    (x : LatticeCoord n) (j : Fin n) :
    (latticeS hn k x).1 j = x.1 (Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ j) := rfl
@[simp, grind =] theorem latticeS_apply_snd {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1))
    (x : LatticeCoord n) : (latticeS hn k x).2 = x.2 := rfl
@[simp] theorem latticeS_mul_self {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) :
    latticeS hn k * latticeS hn k = 1 := Equiv.ext fun x ↦ (latticeS hn k).left_inv x
@[simp] theorem latticeS_inv {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) :
    (latticeS hn k)⁻¹ = latticeS hn k := rfl
/-- Cyclic shift $\pi : (l_1, \dots, l_n, l_0) \mapsto (l_n + 1, l_1, \dots, l_{n-1}, l_0)$. -/
def latticePi {n : ℕ} (hn : 2 ≤ n) : Equiv.Perm (LatticeCoord n) where
  toFun x := (fun j : Fin n ↦
    if j.1 = 0 then x.1 ⟨n - 1, by omega⟩ + 1 else x.1 ⟨j.1 - 1, by omega⟩, x.2)
  invFun x := (fun j : Fin n ↦
    if hj : j.1 + 1 < n then x.1 ⟨j.1 + 1, hj⟩ else x.1 ⟨0, by omega⟩ - 1, x.2)
  left_inv x := Prod.ext (funext fun j ↦ by
    dsimp only; have := j.2
    by_cases hj : j.1 + 1 < n
    · rw [dite_eq_left hj, ite_eq_right (by omega : j.1 + 1 ≠ 0)]
      exact congrArg x.1 (Fin.ext (by dsimp only; omega))
    · rw [dite_eq_right hj, ite_eq_left rfl,
        show (⟨n - 1, by omega⟩ : Fin n) = j from Fin.ext (by dsimp only; omega)]; ring) rfl
  right_inv x := Prod.ext (funext fun j ↦ by
    dsimp only; have := j.2
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0, dite_eq_right (by omega : ¬ (n - 1 + 1 < n)),
        show (⟨0, by omega⟩ : Fin n) = j from Fin.ext hj0.symm]; ring
    · rw [ite_eq_right hj0, dite_eq_left (by omega : j.1 - 1 + 1 < n),
        show (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j from Fin.ext (by dsimp only; omega)]) rfl
theorem latticePi_def {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    latticePi hn x = (fun j : Fin n ↦
      if j.1 = 0 then x.1 ⟨n - 1, by omega⟩ + 1 else x.1 ⟨j.1 - 1, by omega⟩, x.2) := rfl
@[simp, grind =] theorem latticePi_apply_fst {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) (j : Fin n) :
    (latticePi hn x).1 j =
      if j.1 = 0 then x.1 ⟨n - 1, by omega⟩ + 1 else x.1 ⟨j.1 - 1, by omega⟩ := rfl
@[simp, grind =] theorem latticePi_apply_snd {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    (latticePi hn x).2 = x.2 := rfl
@[grind =] theorem latticePi_symm_apply_fst {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n)
    (j : Fin n) :
    ((latticePi hn)⁻¹ x).1 j =
      if hj : j.1 + 1 < n then x.1 ⟨j.1 + 1, hj⟩ else x.1 ⟨0, by omega⟩ - 1 := rfl
@[grind =] theorem latticePi_symm_apply_snd {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    ((latticePi hn)⁻¹ x).2 = x.2 := rfl
/-- Involution $w_1 : (l_1, \dots, l_n, l_0) \mapsto (-l_n, \dots, -l_1, -l_0 - 1)$. -/
def latticeW1 {n : ℕ} (_hn : 2 ≤ n) : Equiv.Perm (LatticeCoord n) :=
  Function.Involutive.toPerm
    (fun x ↦ (fun j : Fin n ↦ -x.1 ⟨n - 1 - j.1, by omega⟩, -x.2 - 1))
    (fun x ↦ Prod.ext (funext fun j ↦ by
      dsimp only; have := j.2
      rw [show (⟨n - 1 - (n - 1 - j.1), by omega⟩ : Fin n) = j from
        Fin.ext (by dsimp only; omega), neg_neg]) (by dsimp only; ring))
theorem latticeW1_def {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    latticeW1 hn x = (fun j : Fin n ↦ -x.1 ⟨n - 1 - j.1, by omega⟩, -x.2 - 1) := rfl
@[simp, grind =] theorem latticeW1_apply_fst {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) (j : Fin n) :
    (latticeW1 hn x).1 j = -x.1 ⟨n - 1 - j.1, by omega⟩ := rfl
@[simp, grind =] theorem latticeW1_apply_snd {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    (latticeW1 hn x).2 = -x.2 - 1 := rfl
@[simp] theorem latticeW1_mul_self {n : ℕ} (hn : 2 ≤ n) : latticeW1 hn * latticeW1 hn = 1 :=
  Equiv.ext fun x ↦ (latticeW1 hn).left_inv x
@[simp] theorem latticeW1_inv {n : ℕ} (hn : 2 ≤ n) : (latticeW1 hn)⁻¹ = latticeW1 hn := rfl
/-- Derived affine reflection $s_0 = \pi^{-1} s_1 \pi$ on `LatticeCoord n`. -/
def latticeS0 {n : ℕ} (hn : 2 ≤ n) : Equiv.Perm (LatticeCoord n) :=
  (latticePi hn)⁻¹ * latticeS hn ⟨0, by omega⟩ * latticePi hn
theorem latticeS0_def {n : ℕ} (hn : 2 ≤ n) :
    latticeS0 hn = (latticePi hn)⁻¹ * latticeS hn ⟨0, by omega⟩ * latticePi hn := rfl
@[simp, grind =] theorem latticeS0_apply_fst {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) (j : Fin n) :
    (latticeS0 hn x).1 j =
      if j.1 = 0 then x.1 ⟨n - 1, by omega⟩ + 1
      else if j.1 = n - 1 then x.1 ⟨0, by omega⟩ - 1 else x.1 j := by
  have := j.2
  simp only [latticeS0_def, Equiv.Perm.coe_mul, Function.comp_apply, latticePi_symm_apply_fst,
    latticeS_apply_fst, latticePi_apply_fst, Equiv.swap_apply_def]
  by_cases hj0 : j.1 = 0
  · rw [ite_eq_left hj0, dite_eq_left (by omega : j.1 + 1 < n),
      ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
      ite_eq_left (Fin.ext (by dsimp; omega)), ite_eq_left rfl]
  · rw [ite_eq_right hj0]
    by_cases hjl : j.1 = n - 1
    · rw [ite_eq_left hjl, dite_eq_right (by omega : ¬ (j.1 + 1 < n))]
      simp only [↓reduceIte, show (0 : ℕ) + 1 ≠ 0 by omega]
    · rw [ite_eq_right hjl, dite_eq_left (by omega : j.1 + 1 < n),
        ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
        ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), ite_eq_right (by omega : j.1 + 1 ≠ 0)]
      exact congrArg x.1 (Fin.ext (by dsimp only; omega))
@[simp, grind =] theorem latticeS0_apply_snd {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    (latticeS0 hn x).2 = x.2 := rfl
@[simp] theorem latticeS0_mul_self {n : ℕ} (hn : 2 ≤ n) : latticeS0 hn * latticeS0 hn = 1 := by
  simp only [latticeS0_def, mul_assoc]
  rw [← mul_assoc (latticePi hn), mul_inv_cancel, one_mul, ← mul_assoc (latticeS hn _),
    latticeS_mul_self, one_mul, inv_mul_cancel]
@[simp] theorem latticeS0_inv {n : ℕ} (hn : 2 ≤ n) : (latticeS0 hn)⁻¹ = latticeS0 hn :=
  inv_eq_of_mul_eq_one_right (latticeS0_mul_self hn)
/-- Derived affine involution $w_0 = \pi^2 w_1$ on `LatticeCoord n`. -/
def latticeW0 {n : ℕ} (hn : 2 ≤ n) : Equiv.Perm (LatticeCoord n) := latticePi hn ^ 2 * latticeW1 hn
theorem latticeW0_def {n : ℕ} (hn : 2 ≤ n) : latticeW0 hn = latticePi hn ^ 2 * latticeW1 hn := rfl
@[simp, grind =] theorem latticeW0_apply_fst {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) (j : Fin n) :
    (latticeW0 hn x).1 j =
      if h0 : j.1 = 0 then -x.1 ⟨1, by omega⟩ + 1
      else if h1 : j.1 = 1 then -x.1 ⟨0, by omega⟩ + 1
      else -x.1 ⟨n + 1 - j.1, by omega⟩ := by
  have := j.2
  simp only [latticeW0_def, sq, Equiv.Perm.coe_mul, Function.comp_apply,
    latticePi_apply_fst, latticeW1_apply_fst]
  split_ifs <;> first | omega |
    exact congrArg (fun k ↦ -x.1 k + 1) (Fin.ext (by dsimp only; omega)) |
    exact congrArg (fun k ↦ -x.1 k) (Fin.ext (by dsimp only; omega))
@[simp, grind =] theorem latticeW0_apply_snd {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    (latticeW0 hn x).2 = -x.2 - 1 := rfl
/-- Derived diagram-automorphism involution $r = \pi w_1$ on `LatticeCoord n`. -/
def latticeR {n : ℕ} (hn : 2 ≤ n) : Equiv.Perm (LatticeCoord n) := latticePi hn * latticeW1 hn
theorem latticeR_def {n : ℕ} (hn : 2 ≤ n) : latticeR hn = latticePi hn * latticeW1 hn := rfl
@[simp, grind =] theorem latticeR_apply_fst {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) (j : Fin n) :
    (latticeR hn x).1 j =
      if h0 : j.1 = 0 then -x.1 ⟨0, by omega⟩ + 1 else -x.1 ⟨n - j.1, by omega⟩ := by
  have := j.2
  simp only [latticeR_def, Equiv.Perm.coe_mul, Function.comp_apply,
    latticePi_apply_fst, latticeW1_apply_fst]
  split_ifs <;> first | omega |
    exact congrArg (fun k ↦ -x.1 k + 1) (Fin.ext (by dsimp only; omega)) |
    exact congrArg (fun k ↦ -x.1 k) (Fin.ext (by dsimp only; omega))
@[simp, grind =] theorem latticeR_apply_snd {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    (latticeR hn x).2 = -x.2 - 1 := rfl
@[simp] theorem latticeR_mul_self {n : ℕ} (hn : 2 ≤ n) : latticeR hn * latticeR hn = 1 := by
  ext x j
  · have := j.2
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, latticeR_apply_fst, Equiv.Perm.coe_one, id]
    split_ifs <;> first | omega |
      (rw [neg_neg]; exact congrArg x.1 (Fin.ext (by dsimp only; omega))) |
      (rw [show (⟨0, by omega⟩ : Fin n) = j from Fin.ext (by dsimp only; omega)]; ring)
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, latticeR_apply_snd, Equiv.Perm.coe_one, id]
    ring
@[simp] theorem latticeR_inv {n : ℕ} (hn : 2 ≤ n) : (latticeR hn)⁻¹ = latticeR hn :=
  inv_eq_of_mul_eq_one_right (latticeR_mul_self hn)
/-- Combined affine reflections $s_0, \dots, s_{n-1}$ indexed by `Fin n` on `LatticeCoord n`. -/
def latticeSAll {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : Equiv.Perm (LatticeCoord n) :=
  if i.1 = 0 then latticeS0 hn else latticeS hn ⟨i.1 - 1, by omega⟩
theorem latticeSAll_def {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    latticeSAll hn i = if i.1 = 0 then latticeS0 hn else latticeS hn ⟨i.1 - 1, by omega⟩ := rfl
@[simp] theorem latticeSAll_zero {n : ℕ} (hn : 2 ≤ n) :
    latticeSAll hn ⟨0, by omega⟩ = latticeS0 hn := rfl
@[simp] theorem latticeSAll_succ {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) :
    latticeSAll hn ⟨k.1 + 1, by omega⟩ = latticeS hn k := by
  simp only [latticeSAll_def, add_eq_zero, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
@[simp] theorem latticeSAll_mul_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    latticeSAll hn i * latticeSAll hn i = 1 := by
  by_cases hi : i.1 = 0 <;> simp [latticeSAll_def, hi]
@[simp] theorem latticeSAll_inv {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (latticeSAll hn i)⁻¹ = latticeSAll hn i :=
  inv_eq_of_mul_eq_one_right (latticeSAll_mul_self hn i)

private lemma latticeS_braid {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) (hk : k.1 + 1 < n - 1) :
    latticeS hn k * latticeS hn ⟨k.1 + 1, hk⟩ * latticeS hn k =
      latticeS hn ⟨k.1 + 1, hk⟩ * latticeS hn k * latticeS hn ⟨k.1 + 1, hk⟩ := by
  ext x j
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, latticeS_apply_fst,
      Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> dsimp only at * <;> omega
  · rfl
private lemma latticeS_comm_of_dist {n : ℕ} (hn : 2 ≤ n) {k k' : Fin (n - 1)}
    (hne : k ≠ k') (h1 : k'.1 + 1 ≠ k.1) (h2 : k.1 + 1 ≠ k'.1) :
    latticeS hn k * latticeS hn k' = latticeS hn k' * latticeS hn k := by
  have := Fin.val_ne_of_ne hne; ext x j
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, latticeS_apply_fst,
      Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> dsimp only at * <;> omega
  · rfl
/-- The reflections `latticeS hn` satisfy the type $A_{n-1}$ Coxeter relations. -/
theorem latticeS_isLiftable {n : ℕ} (hn : 2 ≤ n) :
    CoxeterMatrix.IsLiftable (CoxeterMatrix.A (n - 1)) (latticeS hn) := by
  intro k k'; simp only [CoxeterMatrix.A, Matrix.of_apply]
  by_cases hkk : k = k'
  · subst hkk; rw [ite_eq_left rfl, pow_one]; exact latticeS_mul_self hn k
  · rw [ite_eq_right hkk]
    by_cases hadj : k'.1 + 1 = k.1 ∨ k.1 + 1 = k'.1
    · rw [ite_eq_left hadj]; rcases hadj with h1 | h2
      · have hbr := latticeS_braid hn k' (by omega)
        rw [show (⟨k'.1 + 1, by omega⟩ : Fin (n - 1)) = k from Fin.ext h1] at hbr
        exact cube_eq_one_of_braid (latticeS_mul_self hn k) (latticeS_mul_self hn k') hbr.symm
      · have hbr := latticeS_braid hn k (by omega)
        rw [show (⟨k.1 + 1, by omega⟩ : Fin (n - 1)) = k' from Fin.ext h2] at hbr
        exact cube_eq_one_of_braid (latticeS_mul_self hn k) (latticeS_mul_self hn k') hbr
    · rw [ite_eq_right hadj]; push Not at hadj
      exact sq_eq_one_of_comm (latticeS_mul_self hn k) (latticeS_mul_self hn k')
        (latticeS_comm_of_dist hn hkk hadj.1 hadj.2)
/-- Diagram symmetry $w_1 s_k = s_{n - k} w_1$ on `LatticeCoord n` ($1 \le k \le n - 1$). -/
theorem latticeW1_mul_latticeS {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) :
    latticeW1 hn * latticeS hn k = latticeS hn ⟨n - 2 - k.1, by omega⟩ * latticeW1 hn := by
  have := k.2; ext x j
  · have := j.2
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, latticeW1_apply_fst, latticeS_apply_fst,
      Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> first | omega |
      exact congrArg (fun m ↦ -x.1 m) (Fin.ext (by dsimp only; omega))
  · rfl

/-- Cyclic shift relation $\pi s_k = s_{k+1} \pi$ on `LatticeCoord n` ($1 \le k \le n - 2$). -/
theorem latticePi_mul_latticeS {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) (hk : k.1 + 1 < n - 1) :
    latticePi hn * latticeS hn k = latticeS hn ⟨k.1 + 1, hk⟩ * latticePi hn := by
  have := k.2; ext x j
  · have := j.2
    have hne {a b : Fin n} (h : a.1 ≠ b.1) : a ≠ b := Fin.ne_of_val_ne h
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, latticePi_apply_fst, latticeS_apply_fst]
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0, Equiv.swap_apply_of_ne_of_ne (hne (by dsimp; omega))
        (hne (by dsimp; omega)), Equiv.swap_apply_of_ne_of_ne (hne (by dsimp; omega))
        (hne (by dsimp; omega)), ite_eq_left hj0]
    · rw [ite_eq_right hj0]
      by_cases hj1 : j.1 = k.1 + 1
      · rw [show (⟨j.1 - 1, by omega⟩ : Fin n) = ⟨k.1, by omega⟩ from Fin.ext (by dsimp; omega),
          Equiv.swap_apply_left, show j = ⟨k.1 + 1, by omega⟩ from Fin.ext hj1,
          Equiv.swap_apply_left, ite_eq_right (by dsimp; omega)]
        exact congrArg x.1 (Fin.ext (by dsimp only; omega))
      · by_cases hj2 : j.1 = k.1 + 2
        · rw [show (⟨j.1 - 1, by omega⟩ : Fin n) = ⟨k.1 + 1, by omega⟩ from
              Fin.ext (by dsimp; omega), Equiv.swap_apply_right,
            show j = ⟨k.1 + 1 + 1, by omega⟩ from Fin.ext (by dsimp; omega),
            Equiv.swap_apply_right, ite_eq_right (by dsimp; omega)]
          exact congrArg x.1 (Fin.ext (by dsimp only; omega))
        · rw [Equiv.swap_apply_of_ne_of_ne (hne (by dsimp; omega)) (hne (by dsimp; omega)),
            Equiv.swap_apply_of_ne_of_ne (hne (by dsimp; omega)) (hne (by dsimp; omega)),
            ite_eq_right hj0]
  · rfl
/-- Wrap-around shift relation $\pi^2 s_{n-1} = s_1 \pi^2$ on `LatticeCoord n` (`2 ≤ n`). -/
theorem latticePi_sq_mul_latticeS_last {n : ℕ} (hn : 2 ≤ n) :
    latticePi hn ^ 2 * latticeS hn ⟨n - 2, by omega⟩ =
      latticeS hn ⟨0, by omega⟩ * latticePi hn ^ 2 := by
  ext x j
  · have := j.2
    have hne {a b : Fin n} (h : a.1 ≠ b.1) : a ≠ b := Fin.ne_of_val_ne h
    simp only [sq, Equiv.Perm.coe_mul, Function.comp_apply, latticePi_apply_fst, latticeS_apply_fst]
    by_cases hj0 : j.1 = 0
    · have h01 : (⟨0 + 1, by omega⟩ : Fin n).1 - 1 = 0 := rfl
      rw [ite_eq_left hj0, ite_eq_right (by omega : n - 1 ≠ 0),
        show (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ from Fin.ext (by dsimp; omega),
        Equiv.swap_apply_left, show j = ⟨0, by omega⟩ from Fin.ext hj0, Equiv.swap_apply_left,
        ite_eq_right (by dsimp; omega), ite_eq_left h01]
      exact congrArg (fun m ↦ x.1 m + 1) (Fin.ext (by dsimp only; omega))
    · rw [ite_eq_right hj0]
      by_cases hj1 : j.1 = 1
      · have hsw : Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 2 + 1, by omega⟩
            ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩ := by
          rw [show (⟨n - 1, by omega⟩ : Fin n) = ⟨n - 2 + 1, by omega⟩ from
            Fin.ext (by dsimp only; omega), Equiv.swap_apply_right]
        have h0 : (⟨0, by omega⟩ : Fin n).1 = 0 := rfl
        rw [ite_eq_left (by omega : j.1 - 1 = 0), hsw,
          show j = ⟨0 + 1, by omega⟩ from Fin.ext hj1, Equiv.swap_apply_right,
          ite_eq_left h0, ite_eq_right (by omega : n - 1 ≠ 0)]
        exact congrArg (fun m ↦ x.1 m + 1) (Fin.ext (by dsimp only; omega))
      · rw [ite_eq_right (by omega : j.1 - 1 ≠ 0),
          Equiv.swap_apply_of_ne_of_ne (hne (by dsimp; omega)) (hne (by dsimp; omega)),
          Equiv.swap_apply_of_ne_of_ne (hne (by dsimp; omega)) (hne (by dsimp; omega)),
          ite_eq_right hj0, ite_eq_right (by omega : j.1 - 1 ≠ 0)]
  · rfl

/-- Canonical homomorphism $\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)}) \to^*
\mathrm{Perm}(\mathbb{Z}^{n+1})$ induced by the reduced lattice generators
$\{s_1, \dots, s_{n-1}, w_1, \pi\}$. -/
def latticeExtHom {n : ℕ} (hn : 2 ≤ n) :
    ExtendedAffineAnSemidirectA1Group n →* Equiv.Perm (LatticeCoord n) :=
  liftFromReducedGens hn (latticeS hn) (latticeW1 hn) (latticePi hn)
    (latticeS_isLiftable hn) (by rw [sq, latticeW1_mul_self])
    (fun k ↦ by
      rw [latticeW1_mul_latticeS hn k, mul_assoc, latticeW1_inv, latticeW1_mul_self, mul_one]
      exact congrArg (latticeS hn) (Fin.ext (by simp only [Fin.val_rev]; omega)))
    ⟨fun k hk ↦ by rw [latticePi_mul_latticeS hn k hk, mul_assoc, mul_inv_cancel, mul_one],
     by rw [latticePi_sq_mul_latticeS_last hn, mul_assoc, mul_inv_cancel, mul_one]⟩
    (by rw [sq, ← latticeR_def, latticeR_mul_self])

@[simp] theorem latticeExtHom_sGen {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    latticeExtHom hn (sGen i) = latticeSAll hn i := by
  by_cases hi : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, latticeSAll_zero, latticeS0_def]
    exact liftFromReducedGens_sGen_zero hn _ _ _ _ _ _ _ _ (by omega)
  · rw [show i = ⟨(i.1 - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega),
      latticeSAll_succ hn ⟨i.1 - 1, by omega⟩]
    exact liftFromReducedGens_sGen_succ hn _ _ _ _ _ _ _ _ ⟨i.1 - 1, by omega⟩ (by omega)
@[simp] theorem latticeExtHom_wGen_zero {n : ℕ} (hn : 2 ≤ n) :
    latticeExtHom hn (wGen 0) = latticeW0 hn := liftFromReducedGens_wGen_zero hn _ _ _ _ _ _ _ _
@[simp] theorem latticeExtHom_wGen_one {n : ℕ} (hn : 2 ≤ n) :
    latticeExtHom hn (wGen 1) = latticeW1 hn := liftFromReducedGens_wGen_one hn _ _ _ _ _ _ _ _
@[simp] theorem latticeExtHom_rGen {n : ℕ} (hn : 2 ≤ n) :
    latticeExtHom hn (rGen n) = latticeR hn := liftFromReducedGens_rGen hn _ _ _ _ _ _ _ _
@[simp] theorem latticeExtHom_piGen {n : ℕ} (hn : 2 ≤ n) :
    latticeExtHom hn (piGen n) = latticePi hn := liftFromReducedGens_piGen hn _ _ _ _ _ _ _ _

@[simp] theorem latticeW0_mul_self {n : ℕ} (hn : 2 ≤ n) : latticeW0 hn * latticeW0 hn = 1 := by
  simpa only [map_mul, map_one, latticeExtHom_wGen_zero] using
    congrArg (latticeExtHom hn) (wGen_mul_self (n := n) 0)
@[simp] theorem latticeW0_inv {n : ℕ} (hn : 2 ≤ n) : (latticeW0 hn)⁻¹ = latticeW0 hn :=
  inv_eq_of_mul_eq_one_right (latticeW0_mul_self hn)

/-- Cyclic shift relation $\pi s_i = s_{i+1} \pi$ for all $i \in \mathbb{Z}/n\mathbb{Z}$. -/
theorem latticePi_mul_latticeSAll {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    latticePi hn * latticeSAll hn i =
      latticeSAll hn ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ * latticePi hn := by
  simpa only [map_mul, latticeExtHom_piGen, latticeExtHom_sGen] using
    congrArg (latticeExtHom hn) (piGen_mul_sGen i)
/-- Diagram symmetry relation $w_1 s_k = s_{n - k} w_1$ for all $k \in \mathbb{Z}/n\mathbb{Z}$. -/
theorem latticeW1_mul_latticeSAll {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    latticeW1 hn * latticeSAll hn k =
      latticeSAll hn ⟨(n - k.1) % n, Nat.mod_lt _ (by omega)⟩ * latticeW1 hn := by
  simpa only [map_mul, latticeExtHom_wGen_one, latticeExtHom_sGen,
    show finNeg k = ⟨(n - k.1) % n, Nat.mod_lt _ (by omega)⟩ from Fin.ext (finNeg_val k)] using
    congrArg (latticeExtHom hn) (wGen_one_mul_sGen k)
/-- Diagram symmetry $w_0 s_k = s_{n - k + 2} w_0$ for all $k \in \mathbb{Z}/n\mathbb{Z}$. -/
theorem latticeW0_mul_latticeSAll {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    latticeW0 hn * latticeSAll hn k =
      latticeSAll hn ⟨(n - k.1 + 2) % n, Nat.mod_lt _ (by omega)⟩ * latticeW0 hn := by
  simpa only [map_mul, latticeExtHom_wGen_zero, latticeExtHom_sGen,
    show finSubFrom 2 k = ⟨(n - k.1 + 2) % n, Nat.mod_lt _ (by omega)⟩ from
      Fin.ext (by rw [finSubFrom_val, add_comm])] using
    congrArg (latticeExtHom hn) (wGen_zero_mul_sGen k)
/-- Diagram automorphism $r s_i = s_{n - i + 1} r$ for all $i \in \mathbb{Z}/n\mathbb{Z}$. -/
theorem latticeR_mul_latticeSAll {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    latticeR hn * latticeSAll hn i =
      latticeSAll hn ⟨(n - i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ * latticeR hn := by
  simpa only [map_mul, latticeExtHom_rGen, latticeExtHom_sGen,
    show finSubFrom 1 i = ⟨(n - i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ from
      Fin.ext (by rw [finSubFrom_val, add_comm])] using
    congrArg (latticeExtHom hn) (rGen_mul_sGen i)
/-- Diagram automorphism relation $r w_0 = w_1 r$ on `LatticeCoord n`. -/
theorem latticeR_mul_latticeW0 {n : ℕ} (hn : 2 ≤ n) :
    latticeR hn * latticeW0 hn = latticeW1 hn * latticeR hn := by
  simpa only [map_mul, latticeExtHom_rGen, latticeExtHom_wGen_zero, latticeExtHom_wGen_one] using
    congrArg (latticeExtHom hn) (rGen_mul_wGen_zero n)
/-- Diagram automorphism relation $r w_1 = w_0 r$ on `LatticeCoord n`. -/
theorem latticeR_mul_latticeW1 {n : ℕ} (hn : 2 ≤ n) :
    latticeR hn * latticeW1 hn = latticeW0 hn * latticeR hn := by
  simpa only [map_mul, latticeExtHom_rGen, latticeExtHom_wGen_zero, latticeExtHom_wGen_one] using
    congrArg (latticeExtHom hn) (rGen_mul_wGen_one n)
/-- `latticeSAll hn` satisfies the affine Coxeter relations of type $A_{n-1}^{(1)}$. -/
theorem latticeSAll_isLiftable {n : ℕ} (hn : 2 ≤ n) :
    CoxeterMatrix.IsLiftable (affineACoxeterMatrix n) (latticeSAll hn) := fun i j ↦ by
  simpa only [map_pow, map_mul, map_one, latticeExtHom_sGen] using
    congrArg (latticeExtHom hn) (sGen_mul_sGen_pow i j)

/-- Pair of $A_1^{(1)}$ lattice reflections `0 ↦ w_0`, `1 ↦ w_1` on `LatticeCoord n`. -/
def latticeW {n : ℕ} (hn : 2 ≤ n) : Fin 2 → Equiv.Perm (LatticeCoord n)
  | 0 => latticeW0 hn
  | 1 => latticeW1 hn
@[simp] theorem latticeW_zero {n : ℕ} (hn : 2 ≤ n) : latticeW hn 0 = latticeW0 hn := rfl
@[simp] theorem latticeW_one {n : ℕ} (hn : 2 ≤ n) : latticeW hn 1 = latticeW1 hn := rfl
@[simp] theorem latticeW_mul_self {n : ℕ} (hn : 2 ≤ n) (j : Fin 2) :
    latticeW hn j * latticeW hn j = 1 := by fin_cases j <;> simp [latticeW]
@[simp] theorem latticeW_inv {n : ℕ} (hn : 2 ≤ n) (j : Fin 2) :
    (latticeW hn j)⁻¹ = latticeW hn j := inv_eq_of_mul_eq_one_right (latticeW_mul_self hn j)
/-- `latticeW hn` satisfies the affine Coxeter relations of type $A_1^{(1)}$. -/
theorem latticeA1_isLiftable {n : ℕ} (hn : 2 ≤ n) :
    CoxeterMatrix.IsLiftable (affineACoxeterMatrix 2) (latticeW hn) := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> simp

@[simp] theorem spatialSum_latticeS {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) (x : LatticeCoord n) :
    spatialSum (latticeS hn k x) = spatialSum x := by
  simp only [spatialSum_def, latticeS_apply_fst]
  exact Equiv.sum_comp (Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) x.1
@[simp] theorem coordSum_latticeS {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) (x : LatticeCoord n) :
    coordSum (latticeS hn k x) = coordSum x := by
  simp only [coordSum_def, latticeS_apply_snd, spatialSum_latticeS]
@[simp] theorem spatialSum_latticePi {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    spatialSum (latticePi hn x) = spatialSum x + 1 := by
  simp only [spatialSum_def, latticePi_apply_fst]
  have hterm (j : Fin n) :
      (if j.1 = 0 then x.1 ⟨n - 1, by omega⟩ + 1 else x.1 ⟨j.1 - 1, by omega⟩) =
        x.1 ((cycEquiv hn).symm j) + if j = ⟨0, by omega⟩ then 1 else 0 := by
    have := j.2
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0, ite_eq_left (Fin.ext hj0)]
      exact congrArg (· + 1) (congrArg x.1 (Fin.ext (by
        rw [cycEquiv_symm_val, hj0, zero_add, Nat.mod_eq_of_lt (by omega)])))
    · rw [ite_eq_right hj0, ite_eq_right fun h ↦ hj0 (congrArg Fin.val h), add_zero]
      exact congrArg x.1 (Fin.ext (by
        rw [cycEquiv_symm_val, show j.1 + n - 1 = (j.1 - 1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]))
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib,
    Equiv.sum_comp (cycEquiv hn).symm x.1]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
@[simp] theorem coordSum_latticePi {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    coordSum (latticePi hn x) = coordSum x + 1 := by
  simp only [coordSum_def, latticePi_apply_snd, spatialSum_latticePi]; ring
theorem spatialSum_latticePi_symm {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    spatialSum ((latticePi hn)⁻¹ x) = spatialSum x - 1 := by
  have h := spatialSum_latticePi hn ((latticePi hn)⁻¹ x); rw [perm_apply_inv] at h; linarith
theorem coordSum_latticePi_symm {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    coordSum ((latticePi hn)⁻¹ x) = coordSum x - 1 := by
  simp only [coordSum_def, latticePi_symm_apply_snd, spatialSum_latticePi_symm]; ring
@[simp] theorem spatialSum_latticeS0 {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    spatialSum (latticeS0 hn x) = spatialSum x := by
  simp only [latticeS0_def, Equiv.Perm.coe_mul, Function.comp_apply,
    spatialSum_latticePi_symm, spatialSum_latticeS, spatialSum_latticePi]; ring
@[simp] theorem coordSum_latticeS0 {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    coordSum (latticeS0 hn x) = coordSum x := by
  simp only [coordSum_def, latticeS0_apply_snd, spatialSum_latticeS0]
@[simp] theorem spatialSum_latticeW1 {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    spatialSum (latticeW1 hn x) = -spatialSum x := by
  simp only [spatialSum_def, latticeW1_apply_fst, Finset.sum_neg_distrib]
  have hrev (j : Fin n) : (⟨n - 1 - j.1, by omega⟩ : Fin n) = Fin.revPerm j :=
    Fin.ext (by simp only [Fin.revPerm_apply, Fin.val_rev]; omega)
  exact congrArg Neg.neg (by simp only [hrev]; exact Equiv.sum_comp Fin.revPerm x.1)
@[simp] theorem coordSum_latticeW1 {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    coordSum (latticeW1 hn x) = -coordSum x - 1 := by
  simp only [coordSum_def, latticeW1_apply_snd, spatialSum_latticeW1]; ring
@[simp] theorem spatialSum_latticeW0 {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    spatialSum (latticeW0 hn x) = -spatialSum x + 2 := by
  simp only [latticeW0_def, sq, Equiv.Perm.coe_mul, Function.comp_apply,
    spatialSum_latticePi, spatialSum_latticeW1]; ring
@[simp] theorem coordSum_latticeW0 {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    coordSum (latticeW0 hn x) = -coordSum x + 1 := by
  simp only [coordSum_def, latticeW0_apply_snd, spatialSum_latticeW0]; ring
@[simp] theorem spatialSum_latticeR {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    spatialSum (latticeR hn x) = -spatialSum x + 1 := by
  simp only [latticeR_def, Equiv.Perm.coe_mul, Function.comp_apply,
    spatialSum_latticePi, spatialSum_latticeW1]
@[simp] theorem coordSum_latticeR {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoord n) :
    coordSum (latticeR hn x) = -coordSum x := by
  simp only [coordSum_def, latticeR_apply_snd, spatialSum_latticeR]; ring

private lemma pow_ne_one_of_coordSum_add {n : ℕ} (g : Equiv.Perm (LatticeCoord n))
    (hg : ∀ x, coordSum (g x) = coordSum x + 1) {m : ℕ} (hm : 0 < m) : g ^ m ≠ 1 := by
  have hstep (k : ℕ) (x : LatticeCoord n) : coordSum ((g ^ k) x) = coordSum x + k := by
    induction k generalizing x with
    | zero => simp
    | succ k ih => rw [pow_succ, Equiv.Perm.coe_mul, Function.comp_apply, ih, hg]; push_cast; ring
  intro h; have hx := congrArg (fun p : Equiv.Perm (LatticeCoord n) ↦ coordSum (p (fun _ ↦ 0, 0))) h
  rw [hstep m, Equiv.Perm.coe_one, id] at hx; omega
/-- The cyclic shift $\pi$ has infinite order on `LatticeCoord n` ($\pi^\infty = 1$). -/
theorem latticePi_pow_ne_one {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : 0 < m) :
    latticePi hn ^ m ≠ 1 := pow_ne_one_of_coordSum_add (latticePi hn) (coordSum_latticePi hn) hm
/-- The product $\pi s_1$ has infinite order on `LatticeCoord n` ($(\pi s_1)^\infty = 1$). -/
theorem latticePi_mul_latticeS_zero_pow_ne_one {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : 0 < m) :
    (latticePi hn * latticeS hn ⟨0, by omega⟩) ^ m ≠ 1 :=
  pow_ne_one_of_coordSum_add _ (fun x ↦ by simp) hm
/-- For $n = 2$, $s_0 s_1$ has infinite order on `LatticeCoord n` ($(s_0 s_1)^\infty = 1$). -/
theorem latticeS0_mul_latticeS1_pow_ne_one {n : ℕ} (hn : 2 ≤ n) (hn2 : n = 2) {m : ℕ} (hm : 0 < m) :
    (latticeS0 hn * latticeS hn ⟨0, by omega⟩) ^ m ≠ 1 := by
  subst hn2
  have hstep (k : ℕ) (x : LatticeCoord 2) :
      (((latticeS0 (le_refl 2) * latticeS (le_refl 2) ⟨0, by omega⟩) ^ k) x).1 ⟨0, by omega⟩ =
        x.1 ⟨0, by omega⟩ + k := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Equiv.Perm.coe_mul, Function.comp_apply, ih, Equiv.Perm.coe_mul,
        Function.comp_apply, latticeS0_apply_fst, ite_eq_left rfl, latticeS_apply_fst,
        Equiv.swap_apply_right]; push_cast; ring
  intro h
  have hx := congrArg
    (fun g : Equiv.Perm (LatticeCoord 2) ↦ (g (fun _ ↦ 0, 0)).1 ⟨0, by omega⟩) h
  rw [hstep m, Equiv.Perm.coe_one, id] at hx; omega
/-- Identity $w_0 w_1 = \pi^2$ on `LatticeCoord n`. -/
theorem latticeW0_mul_latticeW1_eq_latticePi_sq {n : ℕ} (hn : 2 ≤ n) :
    latticeW0 hn * latticeW1 hn = latticePi hn ^ 2 := by
  simp only [latticeW0_def, mul_assoc, latticeW1_mul_self, mul_one]
/-- $w_0 w_1 = \pi^2$ has infinite order on `LatticeCoord n` ($(w_0 w_1)^\infty = 1$). -/
theorem latticeW0_mul_latticeW1_pow_ne_one {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : 0 < m) :
    (latticeW0 hn * latticeW1 hn) ^ m ≠ 1 := by
  rw [latticeW0_mul_latticeW1_eq_latticePi_sq hn, ← pow_mul]
  exact latticePi_pow_ne_one hn (by omega)
/-- **Source erratum witness**: $(\pi^2 s_1)^2 = 1$ in `\eqref{eqn:rels_s_pi_io_n=2}`
(`arXiv:2304.03467v1`, $n = 2$) fails on `LatticeCoord 2` since $(\pi^2 s_1)^2(0,0,0) = (2,2,0)$. -/
theorem erratum_rels_s_pi_n2_printed_false :
    (latticePi (le_refl 2) ^ 2 * latticeS (le_refl 2) ⟨0, by omega⟩) ^ 2 ≠ 1 := by
  intro h
  have hx := congrArg (fun g : Equiv.Perm (LatticeCoord 2) ↦ coordSum (g (fun _ ↦ 0, 0))) h
  simp only [sq, Equiv.Perm.coe_mul, Function.comp_apply, coordSum_latticePi, coordSum_latticeS,
    Equiv.Perm.coe_one, id] at hx; omega
/-- **Sharp repair** for `\eqref{eqn:rels_s_pi_io_n=2}` at $n = 2$: $\pi^2 s_1 = s_1 \pi^2$. -/
theorem rels_s_pi_n2_commute {n : ℕ} (hn : 2 ≤ n) (hn2 : n = 2) :
    latticePi hn ^ 2 * latticeS hn ⟨0, by omega⟩ =
      latticeS hn ⟨0, by omega⟩ * latticePi hn ^ 2 := by
  subst hn2; exact latticePi_sq_mul_latticeS_last (le_refl 2)

/-- Complete fundamental relations `\eqref{eqns:fundamental_A1A1}` and
`\eqref{eqn:fundamental_A1A1_2}` for $n = 2$ on `LatticeCoord n`. -/
theorem lattice_fundamental_A1A1 {n : ℕ} (hn : 2 ≤ n) (hn2 : n = 2) :
    let s₀ := latticeS0 hn; let s₁ := latticeS hn ⟨0, by omega⟩
    let w₀ := latticeW0 hn; let w₁ := latticeW1 hn; let r := latticeR hn
    (s₀ ^ 2 = 1 ∧ s₁ ^ 2 = 1 ∧ (∀ m : ℕ, 0 < m → (s₀ * s₁) ^ m ≠ 1)) ∧
    (w₀ ^ 2 = 1 ∧ w₁ ^ 2 = 1 ∧ (∀ m : ℕ, 0 < m → (w₀ * w₁) ^ m ≠ 1)) ∧
    ((w₀ * s₀) ^ 2 = 1 ∧ (w₀ * s₁) ^ 2 = 1 ∧ (w₁ * s₀) ^ 2 = 1 ∧ (w₁ * s₁) ^ 2 = 1) ∧
    (r ^ 2 = 1 ∧ r * s₀ = s₁ * r ∧ r * s₁ = s₀ * r ∧ r * w₀ = w₁ * r ∧ r * w₁ = w₀ * r) := by
  subst hn2; have hneq : hn = le_refl 2 := Subsingleton.elim _ _; subst hneq; dsimp only
  exact ⟨⟨by rw [sq, latticeS0_mul_self], by rw [sq, latticeS_mul_self],
      fun _ ↦ latticeS0_mul_latticeS1_pow_ne_one (le_refl 2) rfl⟩,
    ⟨by rw [sq, latticeW0_mul_self], by rw [sq, latticeW1_mul_self],
      fun _ ↦ latticeW0_mul_latticeW1_pow_ne_one (le_refl 2)⟩,
    ⟨sq_eq_one_of_comm (latticeW0_mul_self _) (latticeS0_mul_self _)
        (latticeW0_mul_latticeSAll (le_refl 2) 0),
      sq_eq_one_of_comm (latticeW0_mul_self _) (latticeS_mul_self _ _)
        (latticeW0_mul_latticeSAll (le_refl 2) 1),
      sq_eq_one_of_comm (latticeW1_mul_self _) (latticeS0_mul_self _)
        (latticeW1_mul_latticeSAll (le_refl 2) 0),
      sq_eq_one_of_comm (latticeW1_mul_self _) (latticeS_mul_self _ _)
        (latticeW1_mul_latticeSAll (le_refl 2) 1)⟩,
    ⟨by rw [sq, latticeR_mul_self], latticeR_mul_latticeSAll (le_refl 2) 0,
      latticeR_mul_latticeSAll (le_refl 2) 1,
      latticeR_mul_latticeW0 (le_refl 2), latticeR_mul_latticeW1 (le_refl 2)⟩⟩
/-- Complete fundamental relations `\eqref{eqns:fundamental_An-1A1}` and
`\eqref{eqn:fundamental_An-1A1_2}` for `2 ≤ n` on `LatticeCoord n`. -/
theorem lattice_fundamental_AnA1 {n : ℕ} (hn : 2 ≤ n) :
    CoxeterMatrix.IsLiftable (affineACoxeterMatrix n) (latticeSAll hn) ∧
    (latticeW0 hn ^ 2 = 1 ∧ latticeW1 hn ^ 2 = 1 ∧
      ∀ m : ℕ, 0 < m → (latticeW0 hn * latticeW1 hn) ^ m ≠ 1) ∧
    (∀ k : Fin n, latticeW0 hn * latticeSAll hn k =
      latticeSAll hn ⟨(n - k.1 + 2) % n, Nat.mod_lt _ (by omega)⟩ * latticeW0 hn) ∧
    (∀ k : Fin n, latticeW1 hn * latticeSAll hn k =
      latticeSAll hn ⟨(n - k.1) % n, Nat.mod_lt _ (by omega)⟩ * latticeW1 hn) ∧
    (latticeR hn ^ 2 = 1 ∧
      (∀ i : Fin n, latticeR hn * latticeSAll hn i =
        latticeSAll hn ⟨(n - i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ * latticeR hn) ∧
      latticeR hn * latticeW0 hn = latticeW1 hn * latticeR hn ∧
      latticeR hn * latticeW1 hn = latticeW0 hn * latticeR hn) :=
  ⟨latticeSAll_isLiftable hn,
    ⟨by rw [sq, latticeW0_mul_self], by rw [sq, latticeW1_mul_self],
      fun _ ↦ latticeW0_mul_latticeW1_pow_ne_one hn⟩,
    latticeW0_mul_latticeSAll hn, latticeW1_mul_latticeSAll hn,
    ⟨by rw [sq, latticeR_mul_self], latticeR_mul_latticeSAll hn, latticeR_mul_latticeW0 hn,
      latticeR_mul_latticeW1 hn⟩⟩

/-- Forward shift operators $T_0, T_1, \dots, T_n$ on `LatticeCoord n` indexed by `Fin (n + 1)`
(`0` for $T_0$, `k.succ` for $T_{k+1}$). -/
def latticeT {n : ℕ} (i : Fin (n + 1)) : Equiv.Perm (LatticeCoord n) where
  toFun := Fin.cases shiftZero shiftSpatial i
  invFun := Fin.cases (fun x ↦ (x.1, x.2 - 1))
    (fun k x ↦ (fun j ↦ if j = k then x.1 j - 1 else x.1 j, x.2)) i
  left_inv := Fin.cases (fun _ ↦ Prod.ext rfl (by simp [shiftZero])) (fun _ _ ↦ Prod.ext
    (funext fun _ ↦ by simp only [Fin.cases_succ, shiftSpatial_fst]; split_ifs <;> ring) rfl) i
  right_inv := Fin.cases (fun _ ↦ Prod.ext rfl (by simp [shiftZero])) (fun _ _ ↦ Prod.ext
    (funext fun _ ↦ by simp only [Fin.cases_succ, shiftSpatial_fst]; split_ifs <;> ring) rfl) i
@[simp, grind =] theorem latticeT_zero_apply {n : ℕ} (x : LatticeCoord n) :
    latticeT (0 : Fin (n + 1)) x = shiftZero x := rfl
@[simp, grind =] theorem latticeT_succ_apply {n : ℕ} (k : Fin n) (x : LatticeCoord n) :
    latticeT k.succ x = shiftSpatial k x := rfl
theorem latticeT_comm {n : ℕ} (i j : Fin (n + 1)) :
    latticeT i * latticeT j = latticeT j * latticeT i := by
  ext x : 1; simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  refine Fin.cases (Fin.cases rfl (fun _ ↦ by simp [shiftSpatial_shiftZero]) j)
    (fun _ ↦ Fin.cases (by simp [shiftSpatial_shiftZero]) (fun _ ↦ by simp [shiftSpatial_comm]) j) i
/-- Descending reflection product $s_{n-1} s_{n-2} \cdots s_1$ on `LatticeCoord n`. -/
def latticeChainS {n : ℕ} (hn : 2 ≤ n) : Equiv.Perm (LatticeCoord n) :=
  ((List.finRange (n - 1)).reverse.map (latticeS hn)).prod
theorem latticeChainS_def {n : ℕ} (hn : 2 ≤ n) :
    latticeChainS hn = ((List.finRange (n - 1)).reverse.map (latticeS hn)).prod := rfl
private lemma finRange_succ_append (m : ℕ) :
    List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
  refine List.ext_getElem (by simp) fun k hk1 _ ↦ ?_
  by_cases hkm : k < m
  · rw [List.getElem_append_left (by simp only [List.length_map, List.length_finRange]; exact hkm)]
    simp
  · have hke : k = m := by simp at hk1; omega
    subst hke; rw [List.getElem_append_right (by simp)]; simp [Fin.ext_iff]
private lemma partialChainS_apply {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (hm : m ≤ n - 1)
    (x : LatticeCoord n) :
    (((List.finRange m).reverse.map (fun k ↦ latticeS hn ⟨k.1, by omega⟩)).prod x).2 = x.2 ∧
      ∀ j : Fin n,
        (((List.finRange m).reverse.map (fun k ↦ latticeS hn ⟨k.1, by omega⟩)).prod x).1 j =
          if hj : j.1 < m then x.1 ⟨j.1 + 1, by omega⟩
          else if j.1 = m then x.1 ⟨0, by omega⟩ else x.1 j := by
  induction m with
  | zero =>
    simp only [List.finRange_zero, List.reverse_nil, List.map_nil, List.prod_nil,
      Equiv.Perm.coe_one, id, true_and]
    intro j; rw [dite_eq_right (by omega : ¬ j.1 < 0)]
    split_ifs with hj0 <;> first | exact congrArg x.1 (Fin.ext hj0) | rfl
  | succ m ih =>
    obtain ⟨ih_snd, ih_fst⟩ := ih (by omega)
    rw [finRange_succ_append m, List.reverse_append, List.map_append, List.prod_append,
      ← List.map_reverse, List.map_map]
    simp only [Function.comp_def, Fin.val_castSucc, List.reverse_singleton, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, Fin.val_last, Equiv.Perm.coe_mul,
      Function.comp_apply, latticeS_apply_snd]
    refine ⟨ih_snd, fun j ↦ ?_⟩
    have := j.2; rw [latticeS_apply_fst]
    let a : Fin n := ⟨m, by omega⟩; let b : Fin n := ⟨m + 1, by omega⟩
    by_cases hjm : j.1 < m
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp [a]; omega))
        (Fin.ne_of_val_ne (by dsimp [b]; omega)), ih_fst j, dite_eq_left hjm,
        dite_eq_left (by omega : j.1 < m + 1)]
    · by_cases hjeq : j.1 = m
      · rw [show j = a from Fin.ext hjeq, Equiv.swap_apply_left, ih_fst b,
          dite_eq_right (by dsimp [b]; omega), ite_eq_right (by dsimp [b]; omega),
          dite_eq_left (by dsimp [a]; omega)]
      · by_cases hjsucc : j.1 = m + 1
        · rw [show j = b from Fin.ext hjsucc, Equiv.swap_apply_right, ih_fst a,
            dite_eq_right (by dsimp [a]; omega), ite_eq_left rfl,
            dite_eq_right (by dsimp [b]; omega), ite_eq_left rfl]
        · rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp [a]; omega))
            (Fin.ne_of_val_ne (by dsimp [b]; omega)), ih_fst j, dite_eq_right hjm,
            ite_eq_right hjeq, dite_eq_right (by omega : ¬ j.1 < m + 1), ite_eq_right hjsucc]

/-- Shift relation $T_1 = \pi s_{n-1} s_{n-2} \cdots s_1$ on `LatticeCoord n`
(`\eqref{eqn:Ti_Weyl}`). -/
theorem latticeT_one_eq {n : ℕ} (hn : 2 ≤ n) :
    latticeT ⟨1, by omega⟩ = latticePi hn * latticeChainS hn := by
  rw [show (⟨1, by omega⟩ : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).succ from rfl]
  have hch : latticeChainS hn =
      ((List.finRange (n - 1)).reverse.map (fun k ↦ latticeS hn ⟨k.1, by omega⟩)).prod := rfl
  ext x j
  · have := j.2; obtain ⟨_, hfst⟩ := partialChainS_apply hn (n - 1) le_rfl x
    simp only [latticeT_succ_apply, shiftSpatial_fst, Equiv.Perm.coe_mul, Function.comp_apply,
      latticePi_apply_fst, hch, hfst, Fin.ext_iff]
    split_ifs <;> first | omega |
      exact congrArg x.1 (Fin.ext (by dsimp only; omega)) |
      exact congrArg (fun m ↦ x.1 m + 1) (Fin.ext (by dsimp only; omega))
  · rw [latticeT_succ_apply, shiftSpatial_snd, Equiv.Perm.coe_mul, Function.comp_apply,
      latticePi_apply_snd, hch]
    exact (partialChainS_apply hn (n - 1) le_rfl x).1.symm

/-- Shift conjugation relation $T_{i+1} = \pi T_i \pi^{-1}$ on `LatticeCoord n`
($1 \le i \le n - 1$). -/
theorem latticeT_succ_eq {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (hk : k + 2 < n + 1) :
    latticeT ⟨k + 2, hk⟩ =
      latticePi hn * latticeT ⟨k + 1, by omega⟩ * (latticePi hn)⁻¹ := by
  rw [show (⟨k + 2, hk⟩ : Fin (n + 1)) = (⟨k + 1, by omega⟩ : Fin n).succ from rfl,
    show (⟨k + 1, by omega⟩ : Fin (n + 1)) = (⟨k, by omega⟩ : Fin n).succ from rfl]
  ext x j
  · have := j.2
    simp only [latticeT_succ_apply, shiftSpatial_fst, Equiv.Perm.coe_mul, Function.comp_apply,
      latticePi_apply_fst, latticePi_symm_apply_fst, Fin.ext_iff]
    split_ifs <;> first | omega |
      exact congrArg x.1 (Fin.ext (by dsimp only; omega)) |
      exact congrArg (fun m ↦ x.1 m + 1) (Fin.ext (by dsimp only; omega)) |
      (rw [show (⟨0, by omega⟩ : Fin n) = j from Fin.ext (by dsimp only; omega)]; ring)
  · rfl

/-- `latticeExtHom hn` maps the abstract lattice translations `tGen hn i` to `latticeT i.succ`
(`\eqref{eqn:Ti_Weyl}`). -/
theorem latticeExtHom_tGen {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    latticeExtHom hn (tGen hn i) = latticeT i.succ := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    rw [tGen_zero, map_mul, latticeExtHom_piGen, map_list_prod, List.map_map,
      show (⟨0, hk⟩ : Fin n).succ = ⟨1, by omega⟩ from rfl, latticeT_one_eq hn, latticeChainS_def]
    congr 1; apply congrArg List.prod
    refine List.ext_getElem (by simp) fun j hj1 _ ↦ ?_
    simp only [List.length_map, List.length_range] at hj1
    simp only [List.getElem_map, Function.comp_apply, List.getElem_range, List.getElem_reverse,
      List.length_finRange, List.getElem_finRange, latticeExtHom_sGen]
    rw [show (⟨n - 1 - j, by omega⟩ : Fin n) = ⟨(n - 1 - 1 - j) + 1, by omega⟩ from
        Fin.ext (by dsimp; omega), latticeSAll_succ hn ⟨n - 1 - 1 - j, by omega⟩]
    exact congrArg (latticeS hn) (Fin.ext (by simp))
  | succ k ih =>
    rw [tGen_succ hn k hk, map_mul, map_mul, map_inv, latticeExtHom_piGen, ih (by omega),
      show (⟨k + 1, hk⟩ : Fin n).succ = ⟨k + 2, by omega⟩ from rfl,
      show (⟨k, by omega⟩ : Fin n).succ = ⟨k + 1, by omega⟩ from rfl,
      latticeT_succ_eq hn k (by omega)]

end LatticeAutomorphisms

section LatticeSubgroupsAndIsomorphisms

private lemma closure_le_normalizer_of_involution {G : Type*} [Group G] (S T : Set G)
    (hinv : ∀ u ∈ T, u * u = 1) (hconj : ∀ u ∈ T, ∀ s ∈ S, u * s * u ∈ Subgroup.closure S) :
    Subgroup.closure T ≤ Subgroup.normalizer (Subgroup.closure S : Set G) := by
  rw [Subgroup.closure_le]; intro u hu
  have hu_inv : u⁻¹ = u := inv_eq_of_mul_eq_one_right (hinv u hu)
  have hmap : (Subgroup.closure S).map (MulAut.conj u).toMonoidHom ≤ Subgroup.closure S := by
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    intro s hs; simpa [hu_inv] using hconj u hu s hs
  rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]; intro x
  refine ⟨fun hx ↦ hmap ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩
  have hux : u * (u * x * u⁻¹) * u⁻¹ ∈ Subgroup.closure S := hmap ⟨u * x * u⁻¹, hx, rfl⟩
  rwa [show u * (u * x * u⁻¹) * u⁻¹ = x by
    simp only [hu_inv, mul_assoc, hinv u hu, mul_one, ← mul_assoc u u x, one_mul]] at hux

private lemma normalizer_sup {G : Type*} [Group G] {N₁ N₂ K : Subgroup G}
    (h1 : K ≤ Subgroup.normalizer (N₁ : Set G)) (h2 : K ≤ Subgroup.normalizer (N₂ : Set G)) :
    K ≤ Subgroup.normalizer ((N₁ ⊔ N₂ : Subgroup G) : Set G) := by
  intro k hk; rw [Subgroup.mem_normalizer_iff]
  have hmap (M : Subgroup G) (hM : K ≤ Subgroup.normalizer (M : Set G)) :
      M.map (MulAut.conj k).toMonoidHom = M := by
    have hM' := Subgroup.mem_normalizer_iff.mp (hM hk)
    ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine ⟨fun ⟨n, hn, h⟩ ↦ h ▸ (hM' n).mp hn, fun hx ↦ ⟨k⁻¹ * x * k, ?_, by
      simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]⟩⟩
    rw [hM']; simpa [mul_assoc] using hx
  have hsup : (N₁ ⊔ N₂).map (MulAut.conj k).toMonoidHom = N₁ ⊔ N₂ := by
    rw [Subgroup.map_sup, hmap N₁ h1, hmap N₂ h2]
  intro g; refine ⟨fun hg ↦ hsup ▸ ⟨g, hg, rfl⟩, fun hg ↦ ?_⟩
  rw [← hsup, Subgroup.mem_map] at hg
  obtain ⟨x, hx, hxk⟩ := hg; exact (MulAut.conj k).injective hxk ▸ hx

private lemma normal_and_isComplement_of_normalizer_disjoint {G : Type*} [Group G]
    (N K : Subgroup G) (hK : K ≤ Subgroup.normalizer (N : Set G)) (hdisj : Disjoint N K) :
    (N.subgroupOf (N ⊔ K)).Normal ∧
      Subgroup.IsComplement' (N.subgroupOf (N ⊔ K)) (K.subgroupOf (N ⊔ K)) := by
  have hKN : (K : Set G) * (N : Set G) = (N : Set G) * (K : Set G) := by
    ext g; simp only [Set.mem_mul, SetLike.mem_coe]
    exact ⟨fun ⟨k, hk, n, hn, h⟩ ↦ ⟨k * n * k⁻¹,
        (Subgroup.mem_normalizer_iff.mp (hK hk) n).mp hn, k, hk, by simpa [mul_assoc] using h⟩,
      fun ⟨n, hn, k, hk, h⟩ ↦ ⟨k, hk, k⁻¹ * n * k,
        (Subgroup.mem_normalizer_iff.mp (hK hk) _).mpr (by simpa [mul_assoc] using hn),
        by simpa [mul_assoc] using h⟩⟩
  have hmul : (↑(N ⊔ K) : Set G) = (N : Set G) * (K : Set G) := by
    rw [sup_comm, Subgroup.coe_mul_of_left_le_normalizer_right K N hK, hKN]
  refine ⟨⟨fun n hn g ↦ ?_⟩, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_⟩
  · rw [Subgroup.mem_subgroupOf] at hn ⊢; simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    have hg : (g : G) ∈ (↑(N ⊔ K) : Set G) := g.2; rw [hmul] at hg
    obtain ⟨n', hn', k', hk', hgk⟩ := hg
    rw [← hgk, show n' * k' * (n : G) * (n' * k')⁻¹ = n' * (k' * n * k'⁻¹) * n'⁻¹ by
      rw [mul_inv_rev]; simp only [mul_assoc]]
    exact N.mul_mem (N.mul_mem hn' ((Subgroup.mem_normalizer_iff.mp (hK hk') n).mp hn))
      (N.inv_mem hn')
  · rw [Subgroup.disjoint_def]; intro x hxN hxK; rw [Subgroup.mem_subgroupOf] at hxN hxK
    exact Subtype.ext (Subgroup.disjoint_def.mp hdisj hxN hxK)
  · ext ⟨x, hx⟩
    simp only [Set.mem_mul, SetLike.mem_coe, Subgroup.mem_subgroupOf, Set.mem_univ, iff_true]
    have hx' : x ∈ (↑(N ⊔ K) : Set G) := hx; rw [hmul] at hx'
    obtain ⟨n', hn', k', hk', hnk⟩ := hx'
    exact ⟨⟨n', Subgroup.mem_sup_left hn'⟩, hn', ⟨k', Subgroup.mem_sup_right hk'⟩, hk',
      Subtype.ext hnk⟩

private lemma closure_commute {G : Type*} [Group G] {S T : Set G}
    (h : ∀ a ∈ S, ∀ b ∈ T, a * b = b * a) {x y : G}
    (hx : x ∈ Subgroup.closure S) (hy : y ∈ Subgroup.closure T) : x * y = y * x := by
  have hT : Subgroup.closure T ≤ Subgroup.centralizer S := by
    rw [Subgroup.closure_le]; exact fun b hb a ha ↦ h a ha b hb
  have hS : Subgroup.closure S ≤ Subgroup.centralizer {y} := by
    rw [Subgroup.closure_le]; intro a ha z hz; exact Set.mem_singleton_iff.mp hz ▸ (hT hy a ha).symm
  exact (hS hx y rfl).symm
private lemma range_lift_eq_closure {B G : Type*} [Group G] (M : CoxeterMatrix B) (f : B → G)
    (hf : M.IsLiftable f) :
    (M.toCoxeterSystem.lift ⟨f, hf⟩).range = Subgroup.closure (Set.range f) := by
  rw [← Subgroup.map_top, ← M.toCoxeterSystem.subgroupClosure_range_simple, MonoidHom.map_closure,
    ← Set.range_comp]
  congr 2; funext i; exact M.toCoxeterSystem.lift_apply_simple hf i
private lemma linearCombination_geometricReflection {B α : Type*} {M : CoxeterMatrix B}
    (r : B → α → ℝ) (g : Equiv.Perm α) (i : B)
    (hr : ∀ j x, r j (g x) = r j x + 2 * Real.cos (Real.pi / (M i j : ℝ)) * r i x)
    (v : B →₀ ℝ) (x : α) :
    Finsupp.linearCombination ℝ r (M.geometricReflection i v) x =
      Finsupp.linearCombination ℝ r v (g x) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, Pi.add_apply, hu, hw]
  | single j a =>
    rw [show Finsupp.single j a = a • Finsupp.single j (1 : ℝ) by simp]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]; congr 1
    rw [CoxeterMatrix.geometricReflection_apply, CoxeterMatrix.geometricForm_single_single,
      map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul, hr]
    ring
private lemma rootEval_geometricRepresentation {B α : Type*} {M : CoxeterMatrix B}
    (f : B → Equiv.Perm α) (hf : M.IsLiftable f) (hinv : ∀ i, (f i)⁻¹ = f i)
    (E : (B →₀ ℝ) →ₗ[ℝ] (α → ℝ))
    (hE : ∀ i v x, E (M.geometricReflection i v) x = E v (f i x))
    (w : M.Group) (v : B →₀ ℝ) (x : α) :
    E (M.toCoxeterSystem.geometricRepresentation w v) x =
      E v ((M.toCoxeterSystem.lift ⟨f, hf⟩ w)⁻¹ x) := by
  induction w using M.toCoxeterSystem.simple_induction generalizing v x with
  | simple i =>
    rw [CoxeterSystem.geometricRepresentation_simple, CoxeterSystem.lift_apply_simple, hinv]
    exact hE i v x
  | one => simp
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [map_mul, mul_apply_eq_comp, ih₁, ih₂, map_mul, mul_inv_rev,
      Equiv.Perm.coe_mul, Function.comp_apply]

/-- Subgroup $\langle s_0, \dots, s_{n-1} \rangle \le \mathrm{Perm}(\mathbb{Z}^{n+1})$
($A_{n-1}^{(1)}$). -/
def latticeSubgroupA {n : ℕ} (hn : 2 ≤ n) : Subgroup (Equiv.Perm (LatticeCoord n)) :=
  Subgroup.closure (Set.range (latticeSAll hn))
theorem latticeSubgroupA_def {n : ℕ} (hn : 2 ≤ n) :
    latticeSubgroupA hn = Subgroup.closure (Set.range (latticeSAll hn)) := rfl
/-- Subgroup $\langle w_0, w_1 \rangle \le \mathrm{Perm}(\mathbb{Z}^{n+1})$ of type $A_1^{(1)}$. -/
def latticeSubgroupA1 {n : ℕ} (hn : 2 ≤ n) : Subgroup (Equiv.Perm (LatticeCoord n)) :=
  Subgroup.closure {latticeW0 hn, latticeW1 hn}
theorem latticeSubgroupA1_def {n : ℕ} (hn : 2 ≤ n) :
    latticeSubgroupA1 hn = Subgroup.closure {latticeW0 hn, latticeW1 hn} := rfl
/-- Cyclic subgroup $\langle r \rangle \le \mathrm{Perm}(\mathbb{Z}^{n+1})$ generated by $r$. -/
def latticeSubgroupR {n : ℕ} (hn : 2 ≤ n) : Subgroup (Equiv.Perm (LatticeCoord n)) :=
  Subgroup.closure {latticeR hn}
theorem latticeSubgroupR_def {n : ℕ} (hn : 2 ≤ n) :
    latticeSubgroupR hn = Subgroup.closure {latticeR hn} := rfl
/-- Subgroup $\langle s_0, \dots, s_{n-1}, w_0, w_1 \rangle \le \mathrm{Perm}(\mathbb{Z}^{n+1})$. -/
def latticeSubgroupAA1 {n : ℕ} (hn : 2 ≤ n) : Subgroup (Equiv.Perm (LatticeCoord n)) :=
  Subgroup.closure (Set.range (latticeSAll hn) ∪ {latticeW0 hn, latticeW1 hn})
theorem latticeSubgroupAA1_def {n : ℕ} (hn : 2 ≤ n) :
    latticeSubgroupAA1 hn =
      Subgroup.closure (Set.range (latticeSAll hn) ∪ {latticeW0 hn, latticeW1 hn}) := rfl
/-- Subgroup $\langle s_0, \dots, s_{n-1}, r \rangle \le \mathrm{Perm}(\mathbb{Z}^{n+1})$. -/
def latticeSubgroupAR {n : ℕ} (hn : 2 ≤ n) : Subgroup (Equiv.Perm (LatticeCoord n)) :=
  Subgroup.closure (Set.range (latticeSAll hn) ∪ {latticeR hn})
theorem latticeSubgroupAR_def {n : ℕ} (hn : 2 ≤ n) :
    latticeSubgroupAR hn = Subgroup.closure (Set.range (latticeSAll hn) ∪ {latticeR hn}) := rfl
/-- Subgroup $\langle w_0, w_1, r \rangle \le \mathrm{Perm}(\mathbb{Z}^{n+1})$. -/
def latticeSubgroupA1R {n : ℕ} (hn : 2 ≤ n) : Subgroup (Equiv.Perm (LatticeCoord n)) :=
  Subgroup.closure ({latticeW0 hn, latticeW1 hn} ∪ {latticeR hn})
theorem latticeSubgroupA1R_def {n : ℕ} (hn : 2 ≤ n) :
    latticeSubgroupA1R hn = Subgroup.closure ({latticeW0 hn, latticeW1 hn} ∪ {latticeR hn}) := rfl
/-- Extended affine Weyl group $\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)}) =
\langle s_0, \dots, s_{n-1}, w_0, w_1, r \rangle \le \mathrm{Perm}(\mathbb{Z}^{n+1})$. -/
def latticeSubgroupExt {n : ℕ} (hn : 2 ≤ n) : Subgroup (Equiv.Perm (LatticeCoord n)) :=
  Subgroup.closure
    ({latticeS0 hn} ∪ Set.range (latticeS hn) ∪ {latticeW0 hn, latticeW1 hn, latticeR hn})
theorem latticeSubgroupExt_def {n : ℕ} (hn : 2 ≤ n) :
    latticeSubgroupExt hn = Subgroup.closure
      ({latticeS0 hn} ∪ Set.range (latticeS hn) ∪ {latticeW0 hn, latticeW1 hn, latticeR hn}) := rfl
private lemma range_latticeSAll_eq {n : ℕ} (hn : 2 ≤ n) :
    Set.range (latticeSAll hn) = {latticeS0 hn} ∪ Set.range (latticeS hn) := by
  ext g; simp only [Set.mem_range, Set.singleton_union, Set.mem_insert_iff]
  refine ⟨?_, fun h ↦ h.elim (fun h0 ↦ ⟨⟨0, by omega⟩, h0.symm⟩)
    fun ⟨k, hk⟩ ↦ ⟨⟨k.1 + 1, by omega⟩, (latticeSAll_succ hn k).trans hk⟩⟩
  rintro ⟨i, rfl⟩
  by_cases hi : i.1 = 0
  · exact Or.inl (by rw [show i = ⟨0, by omega⟩ from Fin.ext hi, latticeSAll_zero])
  · exact Or.inr ⟨⟨i.1 - 1, by omega⟩, by rw [latticeSAll_def, ite_eq_right hi]⟩
private lemma range_latticeW_eq {n : ℕ} (hn : 2 ≤ n) :
    Set.range (latticeW hn) = {latticeW0 hn, latticeW1 hn} := by
  ext g; simp only [Set.mem_range, Fin.exists_fin_two, latticeW_zero, latticeW_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- The image of `latticeExtHom hn` is `latticeSubgroupExt hn`. -/
theorem latticeExtHom_range {n : ℕ} (hn : 2 ≤ n) :
    (latticeExtHom hn).range = latticeSubgroupExt hn := by
  rw [← Subgroup.map_top (latticeExtHom hn), ← closure_sGen_wGen_rGen n, MonoidHom.map_closure,
    latticeSubgroupExt_def, ← range_latticeSAll_eq hn]
  congr 1; ext g
  simp only [Set.mem_image, Set.mem_union, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff, Fin.exists_fin_two]
  constructor
  · rintro ⟨_, (⟨i, rfl⟩ | rfl | rfl) | rfl, rfl⟩ <;> simp
  · rintro (⟨i, rfl⟩ | rfl | rfl | rfl)
    · exact ⟨sGen i, Or.inl (Or.inl ⟨i, rfl⟩), latticeExtHom_sGen hn i⟩
    · exact ⟨wGen 0, Or.inl (Or.inr (Or.inl rfl)), latticeExtHom_wGen_zero hn⟩
    · exact ⟨wGen 1, Or.inl (Or.inr (Or.inr rfl)), latticeExtHom_wGen_one hn⟩
    · exact ⟨rGen n, Or.inr rfl, latticeExtHom_rGen hn⟩
/-- Reduced and extended closures coincide:
$\langle s_1, \dots, s_{n-1}, w_1, \pi \rangle = \langle s_0, \dots, s_{n-1}, w_0, w_1, r \rangle$.
-/
theorem latticeSubgroupExt_eq_reduced_closure {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.closure (Set.range (latticeS hn) ∪ {latticeW1 hn, latticePi hn}) =
      latticeSubgroupExt hn :=
  (liftFromReducedGens_range hn (latticeS hn) (latticeW1 hn) (latticePi hn) _ _ _ _ _).symm.trans
    (latticeExtHom_range hn)
theorem latticeSubgroupAA1_eq_sup {n : ℕ} (hn : 2 ≤ n) :
    latticeSubgroupAA1 hn = latticeSubgroupA hn ⊔ latticeSubgroupA1 hn := Subgroup.closure_union _ _
theorem latticeSubgroupAR_eq_sup {n : ℕ} (hn : 2 ≤ n) :
    latticeSubgroupAR hn = latticeSubgroupA hn ⊔ latticeSubgroupR hn := Subgroup.closure_union _ _
theorem latticeSubgroupA1R_eq_sup {n : ℕ} (hn : 2 ≤ n) :
    latticeSubgroupA1R hn = latticeSubgroupA1 hn ⊔ latticeSubgroupR hn := Subgroup.closure_union _ _
theorem latticeSubgroupExt_eq_sup {n : ℕ} (hn : 2 ≤ n) :
    latticeSubgroupExt hn = latticeSubgroupAA1 hn ⊔ latticeSubgroupR hn := by
  rw [latticeSubgroupExt_def, latticeSubgroupAA1_def, latticeSubgroupR_def,
    ← range_latticeSAll_eq hn, ← Subgroup.closure_union]
  congr 1; ext g; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Every element of $\langle s_0, \dots, s_{n-1} \rangle$ preserves `coordSum` and `x.2`. -/
theorem coordSum_eq_of_mem_latticeSubgroupA {n : ℕ} (hn : 2 ≤ n)
    {g : Equiv.Perm (LatticeCoord n)} (hg : g ∈ latticeSubgroupA hn) (x : LatticeCoord n) :
    coordSum (g x) = coordSum x ∧ (g x).2 = x.2 := by
  induction hg using Subgroup.closure_induction generalizing x with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    by_cases hi : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, latticeSAll_zero]; simp
    · rw [latticeSAll_def, ite_eq_right hi]; simp
  | one => exact ⟨rfl, rfl⟩
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    rw [Equiv.Perm.coe_mul, Function.comp_apply]
    exact ⟨(ih₁ (g₂ x)).1.trans (ih₂ x).1, (ih₁ (g₂ x)).2.trans (ih₂ x).2⟩
  | inv g₁ _ ih =>
    obtain ⟨h1, h2⟩ := ih (g₁⁻¹ x); rw [perm_apply_inv] at h1 h2; exact ⟨h1.symm, h2.symm⟩

/-- Homomorphism $W(A_1^{(1)}) \to^* \langle w_0, w_1 \rangle$. -/
def latticeSubgroupA1Hom {n : ℕ} (hn : 2 ≤ n) :
    AffineA1WeylGroup →* ↥(latticeSubgroupA1 hn) :=
  (AffineA1WeylGroup.lift (latticeW hn) (latticeA1_isLiftable hn)).codRestrict
    (latticeSubgroupA1 hn) fun w ↦ by
      rw [latticeSubgroupA1_def hn, ← range_latticeW_eq hn,
        ← range_lift_eq_closure (affineACoxeterMatrix 2) (latticeW hn) (latticeA1_isLiftable hn)]
      exact ⟨w, rfl⟩
@[simp] theorem latticeSubgroupA1Hom_w {n : ℕ} (hn : 2 ≤ n) (j : Fin 2) :
    (latticeSubgroupA1Hom hn (AffineA1WeylGroup.w j) : Equiv.Perm (LatticeCoord n)) =
      latticeW hn j := AffineA1WeylGroup.lift_w (latticeW hn) (latticeA1_isLiftable hn) j
theorem latticeSubgroupA1Hom_surjective {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (latticeSubgroupA1Hom hn) := by
  rintro ⟨g, hg⟩
  rw [latticeSubgroupA1_def hn, ← range_latticeW_eq hn,
    ← range_lift_eq_closure (affineACoxeterMatrix 2) (latticeW hn) (latticeA1_isLiftable hn)] at hg
  obtain ⟨w, rfl⟩ := hg; exact ⟨w, rfl⟩
private noncomputable def a1RootFunc {n : ℕ} (j : Fin 2) (x : LatticeCoord n) : ℝ :=
  if j = 0 then 1 - 2 * (coordSum x : ℝ) else 1 + 2 * (coordSum x : ℝ)
private noncomputable def a1RootEval {n : ℕ} : (Fin 2 →₀ ℝ) →ₗ[ℝ] (LatticeCoord n → ℝ) :=
  Finsupp.linearCombination ℝ a1RootFunc
private lemma a1RootEval_apply {n : ℕ} (v : Fin 2 →₀ ℝ) (x : LatticeCoord n) :
    a1RootEval v x = v 0 * (1 - 2 * (coordSum x : ℝ)) + v 1 * (1 + 2 * (coordSum x : ℝ)) := by
  have h := congrFun (Finsupp.sum_fintype v (fun i a ↦ a • @a1RootFunc n i)
    (fun i ↦ zero_smul ℝ (@a1RootFunc n i))) x
  simpa [a1RootEval, Finsupp.linearCombination_apply, Fin.sum_univ_two, a1RootFunc] using h
private lemma a1RootEval_injective {n : ℕ} : Function.Injective (@a1RootEval n) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  have h0 := congrFun hv (fun _ ↦ 0, 0); have h1 := congrFun hv (fun _ ↦ 0, 1)
  rw [a1RootEval_apply, show coordSum (fun _ : Fin n ↦ (0 : ℤ), (0 : ℤ)) = 0 by
    simp [coordSum_def, spatialSum_def]] at h0
  rw [a1RootEval_apply, show coordSum (fun _ : Fin n ↦ (0 : ℤ), (1 : ℤ)) = 1 by
    simp [coordSum_def, spatialSum_def]] at h1
  simp only [Pi.zero_apply, Int.cast_zero, Int.cast_one] at h0 h1
  ext j; fin_cases j <;> simp <;> linarith
private lemma eq_one_of_latticeSubgroupA1Hom_fixes_coordSum {n : ℕ} (hn : 2 ≤ n)
    (b : AffineA1WeylGroup)
    (hfix : ∀ x : LatticeCoord n,
      coordSum ((latticeSubgroupA1Hom hn b : Equiv.Perm (LatticeCoord n))⁻¹ x) = coordSum x) :
    b = 1 := by
  have hrep := rootEval_geometricRepresentation (latticeW hn) (latticeA1_isLiftable hn)
    (latticeW_inv hn) (@a1RootEval n) (fun i v x ↦ linearCombination_geometricReflection
      a1RootFunc (latticeW hn i) i (fun j x ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [a1RootFunc, latticeW, Real.cos_pi, Real.cos_zero] <;> ring) v x) b
  apply (affineACoxeterMatrix 2).toCoxeterSystem.geometricRepresentation_injective
  rw [map_one]
  refine LinearMap.ext fun v ↦ a1RootEval_injective (n := n) (funext fun x ↦ ?_)
  rw [hrep v x, a1RootEval_apply, a1RootEval_apply, one_apply_eq_self]
  exact congrArg (fun c : ℤ ↦ v 0 * (1 - 2 * (c : ℝ)) + v 1 * (1 + 2 * (c : ℝ))) (hfix x)
/-- Faithfulness of `latticeSubgroupA1Hom hn` on `LatticeCoord n`. -/
theorem latticeSubgroupA1Hom_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (latticeSubgroupA1Hom hn) :=
  (injective_iff_map_eq_one _).mpr fun b hb ↦
    eq_one_of_latticeSubgroupA1Hom_fixes_coordSum hn b fun x ↦ by
      rw [hb, Subgroup.coe_one, inv_one, Equiv.Perm.coe_one, id]
/-- Coxeter group isomorphism $W(A_1^{(1)}) \simeq^* \langle w_0, w_1 \rangle$. -/
noncomputable def latticeSubgroupA1MulEquiv {n : ℕ} (hn : 2 ≤ n) :
    AffineA1WeylGroup ≃* ↥(latticeSubgroupA1 hn) :=
  MulEquiv.ofBijective (latticeSubgroupA1Hom hn)
    ⟨latticeSubgroupA1Hom_injective hn, latticeSubgroupA1Hom_surjective hn⟩

/-- $\langle s_0, \dots, s_{n-1} \rangle$ and $\langle w_0, w_1 \rangle$ intersect trivially. -/
theorem disjoint_latticeSubgroupA_latticeSubgroupA1 {n : ℕ} (hn : 2 ≤ n) :
    Disjoint (latticeSubgroupA hn) (latticeSubgroupA1 hn) := by
  rw [Subgroup.disjoint_def]; intro g hgA hgA1
  obtain ⟨b, hb⟩ := latticeSubgroupA1Hom_surjective hn ⟨g, hgA1⟩
  have hval : (latticeSubgroupA1Hom hn b : Equiv.Perm (LatticeCoord n)) = g :=
    congrArg Subtype.val hb
  have hb1 : b = 1 := eq_one_of_latticeSubgroupA1Hom_fixes_coordSum hn b fun x ↦
    hval ▸ (coordSum_eq_of_mem_latticeSubgroupA hn ((latticeSubgroupA hn).inv_mem hgA) x).1
  rw [← hval, hb1, map_one, Subgroup.coe_one]
/-- Parity invariance of `spatialSum` under $\langle s_0, \dots, s_{n-1}, w_0, w_1 \rangle$. -/
theorem even_spatialSum_iff_of_mem_latticeSubgroupAA1 {n : ℕ} (hn : 2 ≤ n)
    {g : Equiv.Perm (LatticeCoord n)} (hg : g ∈ latticeSubgroupAA1 hn) (x : LatticeCoord n) :
    Even (spatialSum (g x)) ↔ Even (spatialSum x) := by
  induction hg using Subgroup.closure_induction generalizing x with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩ | rfl | rfl
    · by_cases hi : i.1 = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, latticeSAll_zero, spatialSum_latticeS0]
      · rw [latticeSAll_def, ite_eq_right hi, spatialSum_latticeS]
    · rw [spatialSum_latticeW0]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨1 - k, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨1 - k, by omega⟩⟩
    · rw [spatialSum_latticeW1, even_neg]
  | one => rfl
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    rw [Equiv.Perm.coe_mul, Function.comp_apply]; exact (ih₁ (g₂ x)).trans (ih₂ x)
  | inv g₁ _ ih =>
    have h := ih (g₁⁻¹ x); rw [perm_apply_inv] at h; exact h.symm
/-- The diagram automorphism $r = \pi w_1 \notin \langle s_0, \dots, s_{n-1}, w_0, w_1 \rangle$. -/
theorem latticeR_notMem_latticeSubgroupAA1 {n : ℕ} (hn : 2 ≤ n) :
    latticeR hn ∉ latticeSubgroupAA1 hn := by
  intro hr
  have h := even_spatialSum_iff_of_mem_latticeSubgroupAA1 hn hr (fun _ ↦ 0, 0)
  rw [spatialSum_latticeR, show spatialSum (fun _ : Fin n ↦ (0 : ℤ), (0 : ℤ)) = 0 by
    simp [spatialSum_def]] at h
  obtain ⟨k, hk⟩ := h.mpr Even.zero; omega
private lemma snd_cases_of_mem_latticeSubgroupExt {n : ℕ} (hn : 2 ≤ n)
    {g : Equiv.Perm (LatticeCoord n)} (hg : g ∈ latticeSubgroupExt hn) :
    (∀ x : LatticeCoord n, (g x).2 = x.2) ∨ (∀ x : LatticeCoord n, (g x).2 = -x.2 - 1) := by
  rw [← latticeSubgroupExt_eq_reduced_closure hn] at hg
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨k, rfl⟩ | rfl | rfl
    · exact Or.inl (latticeS_apply_snd hn k)
    · exact Or.inr (latticeW1_apply_snd hn)
    · exact Or.inl (latticePi_apply_snd hn)
  | one => exact Or.inl fun _ ↦ rfl
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with h₁ | h₁ <;> rcases ih₂ with h₂ | h₂
    · exact Or.inl fun x ↦ by rw [Equiv.Perm.coe_mul, Function.comp_apply, h₁, h₂]
    · exact Or.inr fun x ↦ by rw [Equiv.Perm.coe_mul, Function.comp_apply, h₁, h₂]
    · exact Or.inr fun x ↦ by rw [Equiv.Perm.coe_mul, Function.comp_apply, h₁, h₂]
    · exact Or.inl fun x ↦ by rw [Equiv.Perm.coe_mul, Function.comp_apply, h₁, h₂]; ring
  | inv g₁ _ ih =>
    rcases ih with h₁ | h₁
    · exact Or.inl fun x ↦ by have h := h₁ (g₁⁻¹ x); rw [perm_apply_inv] at h; exact h.symm
    · exact Or.inr fun x ↦ by have h := h₁ (g₁⁻¹ x); rw [perm_apply_inv] at h; linarith
/-- The shift $T_0 \notin \widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$ (`remark:Ti_U`). -/
theorem latticeT_zero_notMem_latticeSubgroupExt {n : ℕ} (hn : 2 ≤ n) :
    latticeT (0 : Fin (n + 1)) ∉ latticeSubgroupExt hn := fun ht ↦ by
  rcases snd_cases_of_mem_latticeSubgroupExt hn ht with h | h <;>
    (have hx := h (fun _ ↦ 0, 0)
     rw [latticeT_zero_apply, shiftZero_snd] at hx; dsimp only at hx; omega)
private lemma mem_latticeSubgroupR_iff {n : ℕ} (hn : 2 ≤ n) (g : Equiv.Perm (LatticeCoord n)) :
    g ∈ latticeSubgroupR hn ↔ g = 1 ∨ g = latticeR hn := by
  rw [latticeSubgroupR_def, Subgroup.mem_closure_singleton]
  refine ⟨?_, fun h ↦ h.elim (fun h1 ↦ ⟨0, by simp [h1]⟩) (fun h1 ↦ ⟨1, by simp [h1]⟩)⟩
  rintro ⟨m, rfl⟩; rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
  · left; rw [zpow_mul, zpow_ofNat, sq, latticeR_mul_self hn, one_zpow]
  · right; rw [zpow_add_one, zpow_mul, zpow_ofNat, sq, latticeR_mul_self hn, one_zpow, one_mul]
/-- Semidirect product decomposition of $\langle s_0, \dots, s_{n-1}, w_0, w_1 \rangle =
\langle s_0, \dots, s_{n-1} \rangle \rtimes \langle w_0, w_1 \rangle$. -/
theorem normal_and_isComplement_latticeSubgroupA_A1 {n : ℕ} (hn : 2 ≤ n) :
    ((latticeSubgroupA hn).subgroupOf (latticeSubgroupAA1 hn)).Normal ∧
      Subgroup.IsComplement' ((latticeSubgroupA hn).subgroupOf (latticeSubgroupAA1 hn))
        ((latticeSubgroupA1 hn).subgroupOf (latticeSubgroupAA1 hn)) := by
  have hK : latticeSubgroupA1 hn ≤ Subgroup.normalizer (latticeSubgroupA hn : Set _) := by
    refine closure_le_normalizer_of_involution _ _ (by rintro u (rfl | rfl) <;> simp) ?_
    rintro u (rfl | rfl) _ ⟨i, rfl⟩
    · rw [latticeW0_mul_latticeSAll hn i, mul_assoc, latticeW0_mul_self, mul_one]
      exact Subgroup.subset_closure ⟨_, rfl⟩
    · rw [latticeW1_mul_latticeSAll hn i, mul_assoc, latticeW1_mul_self, mul_one]
      exact Subgroup.subset_closure ⟨_, rfl⟩
  have h := normal_and_isComplement_of_normalizer_disjoint (latticeSubgroupA hn)
    (latticeSubgroupA1 hn) hK (disjoint_latticeSubgroupA_latticeSubgroupA1 hn)
  rwa [← latticeSubgroupAA1_eq_sup hn] at h
/-- For $n = 2$, $\langle s_0, s_1 \rangle$ and $\langle w_0, w_1 \rangle$ commute elementwise and
form an internal direct product $\langle s_0, s_1 \rangle \times \langle w_0, w_1 \rangle$. -/
theorem commute_of_mem_latticeSubgroupA_A1_of_two {n : ℕ} (hn : 2 ≤ n) (hn2 : n = 2)
    {g₁ g₂ : Equiv.Perm (LatticeCoord n)}
    (hg₁ : g₁ ∈ latticeSubgroupA hn) (hg₂ : g₂ ∈ latticeSubgroupA1 hn) :
    g₁ * g₂ = g₂ * g₁ := by
  subst hn2; have hneq : hn = le_refl 2 := Subsingleton.elim _ _; subst hneq
  rw [latticeSubgroupA_def] at hg₁; rw [latticeSubgroupA1_def] at hg₂
  refine closure_commute (fun a ha b hb ↦ ?_) hg₁ hg₂
  obtain ⟨i, rfl⟩ := ha; fin_cases i <;> rcases hb with rfl | rfl
  · simpa [latticeSAll_zero] using (latticeW0_mul_latticeSAll (le_refl 2) 0).symm
  · simpa [latticeSAll_zero] using (latticeW1_mul_latticeSAll (le_refl 2) 0).symm
  · simpa using (latticeW0_mul_latticeSAll (le_refl 2) 1).symm
  · simpa using (latticeW1_mul_latticeSAll (le_refl 2) 1).symm
/-- Semidirect product decompositions $\langle s_0, \dots, s_{n-1} \rangle \rtimes
\langle r \rangle$, $\langle w_0, w_1 \rangle \rtimes \langle r \rangle$, and
$\langle s_0, \dots, s_{n-1}, w_0, w_1 \rangle \rtimes \langle r \rangle$. -/
theorem normal_and_isComplement_with_R {n : ℕ} (hn : 2 ≤ n) :
    (((latticeSubgroupA hn).subgroupOf (latticeSubgroupAR hn)).Normal ∧
      Subgroup.IsComplement' ((latticeSubgroupA hn).subgroupOf (latticeSubgroupAR hn))
        ((latticeSubgroupR hn).subgroupOf (latticeSubgroupAR hn))) ∧
    (((latticeSubgroupA1 hn).subgroupOf (latticeSubgroupA1R hn)).Normal ∧
      Subgroup.IsComplement' ((latticeSubgroupA1 hn).subgroupOf (latticeSubgroupA1R hn))
        ((latticeSubgroupR hn).subgroupOf (latticeSubgroupA1R hn))) ∧
    (((latticeSubgroupAA1 hn).subgroupOf (latticeSubgroupExt hn)).Normal ∧
      Subgroup.IsComplement' ((latticeSubgroupAA1 hn).subgroupOf (latticeSubgroupExt hn))
        ((latticeSubgroupR hn).subgroupOf (latticeSubgroupExt hn))) := by
  have hAR : latticeSubgroupR hn ≤ Subgroup.normalizer (latticeSubgroupA hn : Set _) :=
    closure_le_normalizer_of_involution _ _ (by rintro _ rfl; exact latticeR_mul_self hn)
      fun _ hr _ ⟨i, hi⟩ ↦ by
        rw [Set.mem_singleton_iff.mp hr, ← hi, latticeR_mul_latticeSAll hn i, mul_assoc,
          latticeR_mul_self, mul_one]; exact Subgroup.subset_closure ⟨_, rfl⟩
  have hA1R : latticeSubgroupR hn ≤ Subgroup.normalizer (latticeSubgroupA1 hn : Set _) :=
    closure_le_normalizer_of_involution _ _ (by rintro _ rfl; exact latticeR_mul_self hn)
      fun _ hr _ hs ↦ by
        rcases Set.mem_singleton_iff.mp hr with rfl; rcases hs with rfl | rfl
        · rw [latticeR_mul_latticeW0 hn, mul_assoc, latticeR_mul_self, mul_one]
          exact Subgroup.subset_closure (Or.inr rfl)
        · rw [latticeR_mul_latticeW1 hn, mul_assoc, latticeR_mul_self, mul_one]
          exact Subgroup.subset_closure (Or.inl rfl)
  have hmk {K L : Subgroup (Equiv.Perm (LatticeCoord n))} (hKL : L = K ⊔ latticeSubgroupR hn)
      (hN : latticeSubgroupR hn ≤ Subgroup.normalizer (K : Set _)) (hnot : latticeR hn ∉ K) :=
    hKL ▸ normal_and_isComplement_of_normalizer_disjoint K (latticeSubgroupR hn) hN
      (Subgroup.disjoint_def.mpr fun {g} hgK hgR ↦
        ((mem_latticeSubgroupR_iff hn g).mp hgR).elim id fun h ↦ absurd (h ▸ hgK) hnot)
  exact ⟨hmk (latticeSubgroupAR_eq_sup hn) hAR fun hr ↦ latticeR_notMem_latticeSubgroupAA1 hn
      (latticeSubgroupAA1_eq_sup hn ▸ Subgroup.mem_sup_left hr),
    hmk (latticeSubgroupA1R_eq_sup hn) hA1R fun hr ↦ latticeR_notMem_latticeSubgroupAA1 hn
      (latticeSubgroupAA1_eq_sup hn ▸ Subgroup.mem_sup_right hr),
    hmk (latticeSubgroupExt_eq_sup hn)
      (latticeSubgroupAA1_eq_sup hn ▸ normalizer_sup hAR hA1R)
      (latticeR_notMem_latticeSubgroupAA1 hn)⟩

/-- Direct-product isomorphism $\langle s_0, s_1 \rangle \times \langle w_0, w_1 \rangle \simeq^*
\langle s_0, s_1, w_0, w_1 \rangle$ for $n = 2$. -/
noncomputable def latticeSubgroupAA1MulEquivProdOfTwo {n : ℕ} (hn : 2 ≤ n) (hn2 : n = 2) :
    ↥(latticeSubgroupA hn) × ↥(latticeSubgroupA1 hn) ≃* ↥(latticeSubgroupAA1 hn) :=
  let φ : ↥(latticeSubgroupA hn) × ↥(latticeSubgroupA1 hn) →* ↥(latticeSubgroupAA1 hn) :=
    { toFun := fun p ↦ ⟨p.1.1 * p.2.1,
        by rw [latticeSubgroupAA1_eq_sup hn]; exact Subgroup.mul_mem_sup p.1.2 p.2.2⟩
      map_one' := Subtype.ext (mul_one 1)
      map_mul' := fun p q ↦ Subtype.ext (by
        simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul]
        rw [mul_assoc p.1.1 p.2.1, ← mul_assoc p.2.1 q.1.1,
          ← commute_of_mem_latticeSubgroupA_A1_of_two hn hn2 q.1.2 p.2.2, mul_assoc, mul_assoc]) }
  MulEquiv.ofBijective φ
    ⟨(injective_iff_map_eq_one φ).mpr fun p hp ↦ by
        have h1 : p.1.1 * p.2.1 = 1 := congrArg Subtype.val hp
        have heq1 : p.1.1 = 1 := Subgroup.disjoint_def.mp
          (disjoint_latticeSubgroupA_latticeSubgroupA1 hn) p.1.2
          (eq_inv_of_mul_eq_one_left h1 ▸ (latticeSubgroupA1 hn).inv_mem p.2.2)
        exact Prod.ext (Subtype.ext heq1) (Subtype.ext (by simpa [heq1] using h1)),
      fun ⟨x, hx⟩ ↦ by
        obtain ⟨⟨a, b⟩, hab, _⟩ :=
          Subgroup.IsComplement.existsUnique (normal_and_isComplement_latticeSubgroupA_A1 hn).2
            ⟨x, hx⟩
        exact ⟨(⟨a.1.1, a.2⟩, ⟨b.1.1, b.2⟩), Subtype.ext (congrArg Subtype.val hab)⟩⟩

/-- Coxeter group homomorphism $W(A_{n-1}^{(1)}) \to^* \langle s_0, \dots, s_{n-1} \rangle$. -/
def latticeSubgroupAHom {n : ℕ} (hn : 2 ≤ n) :
    AffineAWeylGroup n →* ↥(latticeSubgroupA hn) :=
  (AffineAWeylGroup.lift (latticeSAll hn) (latticeSAll_isLiftable hn)).codRestrict
    (latticeSubgroupA hn) fun w ↦ by
      rw [latticeSubgroupA_def hn, ← range_lift_eq_closure (affineACoxeterMatrix n)
        (latticeSAll hn) (latticeSAll_isLiftable hn)]
      exact ⟨w, rfl⟩
@[simp] theorem latticeSubgroupAHom_s {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (latticeSubgroupAHom hn (AffineAWeylGroup.s i) : Equiv.Perm (LatticeCoord n)) =
      latticeSAll hn i := AffineAWeylGroup.lift_s (latticeSAll hn) (latticeSAll_isLiftable hn) i
theorem latticeSubgroupAHom_surjective {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (latticeSubgroupAHom hn) := by
  rintro ⟨g, hg⟩
  rw [latticeSubgroupA_def hn, ← range_lift_eq_closure (affineACoxeterMatrix n)
    (latticeSAll hn) (latticeSAll_isLiftable hn)] at hg
  obtain ⟨w, rfl⟩ := hg; exact ⟨w, rfl⟩

private noncomputable def affineRootFunc {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (x : LatticeCoord n) :
    ℝ :=
  if i.1 = 0 then 1 + (x.1 ⟨n - 1, by omega⟩ : ℝ) - (x.1 ⟨0, by omega⟩ : ℝ)
  else (x.1 ⟨i.1 - 1, by omega⟩ : ℝ) - (x.1 i : ℝ)
private noncomputable def affineRootEval {n : ℕ} (hn : 2 ≤ n) :
    (Fin n →₀ ℝ) →ₗ[ℝ] (LatticeCoord n → ℝ) := Finsupp.linearCombination ℝ (affineRootFunc hn)
private lemma affineRootEval_apply {n : ℕ} (hn : 2 ≤ n) (v : Fin n →₀ ℝ) (x : LatticeCoord n) :
    affineRootEval hn v x = ∑ i : Fin n, v i * affineRootFunc hn i x := by
  have h := congrFun (Finsupp.sum_fintype v (fun i a ↦ a • affineRootFunc hn i)
    (fun i ↦ zero_smul ℝ (affineRootFunc hn i))) x
  simpa [affineRootEval, Finsupp.linearCombination_apply, Finset.sum_apply, smul_eq_mul] using h
private lemma affineRootEval_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (affineRootEval hn) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  ext i; rw [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hi : i.1 = 0
  · have hx := congrFun hv (fun _ ↦ 0, 0)
    rw [affineRootEval_apply, Pi.zero_apply, Finset.sum_eq_single i (fun j _ hji ↦ by
      simp [affineRootFunc, show j.1 ≠ 0 from fun h ↦ hji (Fin.ext (h.trans hi.symm))])
      (by simp)] at hx
    simpa [affineRootFunc, hi] using hx
  · let x : LatticeCoord n := (fun m ↦ if m.1 < i.1 then 1 else 0, 0)
    have hx := congrFun hv x
    rw [affineRootEval_apply, Pi.zero_apply, Finset.sum_eq_single i (fun j _ hji ↦ by
      have := j.2; have := i.2; have := Fin.val_ne_of_ne hji
      suffices h0 : affineRootFunc hn j x = 0 by rw [h0, mul_zero]
      dsimp only [affineRootFunc, x]; split_ifs <;> first | omega | norm_num) (by simp)] at hx
    have hi_val : affineRootFunc hn i x = 1 := by
      dsimp only [affineRootFunc, x]
      rw [ite_eq_right hi, ite_eq_left (by omega : i.1 - 1 < i.1),
        ite_eq_right (by omega : ¬ (i.1 < i.1))]; norm_num
    rwa [hi_val, mul_one] at hx
private lemma affineACoxeterMatrix_cycEquiv {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    affineACoxeterMatrix n (cycEquiv hn i) (cycEquiv hn j) = affineACoxeterMatrix n i j := by
  have hadj (a b : Fin n) :
      ((cycEquiv hn a).1 + 1) % n = (cycEquiv hn b).1 ↔ (a.1 + 1) % n = b.1 := by
    have h := (cycEquiv hn).injective.eq_iff (a := cycEquiv hn a) (b := b)
    simpa only [Fin.ext_iff, cycEquiv_val] using h
  simp only [affineACoxeterMatrix_apply, (cycEquiv hn).injective.eq_iff, cycleAdj_def, hadj]
private lemma affineRootFunc_latticePi {n : ℕ} (hn : 2 ≤ n) (j : Fin n) (x : LatticeCoord n) :
    affineRootFunc hn (cycEquiv hn j) (latticePi hn x) = affineRootFunc hn j x := by
  have := j.2
  by_cases hj0 : j.1 = 0
  · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]
    simp only [affineRootFunc, latticePi_apply_fst, cycEquiv_val, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : 1 < n), show (1 : ℕ) ≠ 0 by omega,
      show (1 : ℕ) - 1 = 0 from rfl, ↓reduceIte]; push_cast; ring
  · simp only [affineRootFunc, latticePi_apply_fst, cycEquiv_val]
    by_cases hj1 : j.1 + 1 < n
    · have hmod : (j.1 + 1) % n = j.1 + 1 := Nat.mod_eq_of_lt hj1
      simp only [hmod, Nat.add_sub_cancel, hj0, show j.1 + 1 ≠ 0 by omega, ↓reduceIte]
    · have hmod : (j.1 + 1) % n = 0 := by rw [show j.1 + 1 = n by omega, Nat.mod_self]
      simp only [hmod, hj0, show n - 1 ≠ 0 by omega, ↓reduceIte]
      rw [show (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨j.1 - 1, by omega⟩ from
          Fin.ext (by dsimp only; omega),
        show (⟨n - 1, by omega⟩ : Fin n) = j from Fin.ext (by dsimp only; omega)]
      push_cast; ring
private lemma two_mul_cos_affineACoxeter {n : ℕ} (i j : Fin n) :
    2 * Real.cos (Real.pi / (affineACoxeterMatrix n i j : ℝ)) =
      if i = j then -2 else if n = 2 then 2 else if cycleAdj i j then 1 else 0 := by
  rw [affineACoxeterMatrix_apply]
  split_ifs <;> norm_num [Real.cos_pi, Real.cos_zero, Real.cos_pi_div_two, Real.cos_pi_div_three]
private lemma affineRootFunc_latticeS0 {n : ℕ} (hn : 2 ≤ n) (j : Fin n) (x : LatticeCoord n) :
    affineRootFunc hn j (latticeS0 hn x) =
      affineRootFunc hn j x +
        2 * Real.cos (Real.pi / (affineACoxeterMatrix n ⟨0, by omega⟩ j : ℝ)) *
          affineRootFunc hn ⟨0, by omega⟩ x := by
  rw [two_mul_cos_affineACoxeter]
  rcases eq_or_lt_of_le hn with rfl | hn3
  · fin_cases j <;> simp [affineRootFunc, latticeS0_apply_fst] <;> ring
  · have := j.2; have hn2 : n ≠ 2 := by omega
    by_cases hj0 : j.1 = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]
      simp [affineRootFunc, latticeS0_apply_fst, show n - 1 ≠ 0 by omega]; ring
    · have hne : (⟨0, by omega⟩ : Fin n) ≠ j := fun h ↦ hj0 (congrArg Fin.val h).symm
      have hadj : cycleAdj (⟨0, by omega⟩ : Fin n) j ↔ j.1 = 1 ∨ j.1 = n - 1 := by
        rw [cycleAdj_def]; dsimp only; rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
        by_cases hj : j.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hj]; omega
        · rw [show j.1 + 1 = n by omega, Nat.mod_self]; omega
      rw [ite_eq_right hne, ite_eq_right hn2]; dsimp only [affineRootFunc]
      rw [ite_eq_right hj0, ite_eq_left rfl, latticeS0_apply_fst, latticeS0_apply_fst]
      by_cases hj1 : j.1 = 1
      · rw [ite_eq_left (hadj.mpr (Or.inl hj1)),
          show (⟨j.1 - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ from Fin.ext (by dsimp only; omega)]
        simp [hj1, show (1 : ℕ) ≠ n - 1 by omega]; ring
      · by_cases hjlast : j.1 = n - 1
        · rw [ite_eq_left (hadj.mpr (Or.inr hjlast)),
            show j = ⟨n - 1, by omega⟩ from Fin.ext hjlast]
          simp only [show n - 1 ≠ 0 by omega, show n - 1 - 1 ≠ 0 by omega,
            show n - 1 - 1 ≠ n - 1 by omega, ↓reduceIte]; push_cast; ring
        · rw [ite_eq_right (mt hadj.mp (by omega))]
          simp [hj0, hjlast, show j.1 - 1 ≠ 0 by omega, show j.1 - 1 ≠ n - 1 by omega]
private lemma affineRootFunc_latticeSAll {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) (x : LatticeCoord n) :
    affineRootFunc hn j (latticeSAll hn i x) =
      affineRootFunc hn j x +
        2 * Real.cos (Real.pi / (affineACoxeterMatrix n i j : ℝ)) * affineRootFunc hn i x := by
  rcases i with ⟨k, hk⟩
  induction k generalizing j x with
  | zero => rw [latticeSAll_zero]; exact affineRootFunc_latticeS0 hn j x
  | succ k ih =>
    let i' : Fin n := ⟨k, by omega⟩; let j' : Fin n := (cycEquiv hn).symm j
    let y : LatticeCoord n := (latticePi hn)⁻¹ x
    have hi : cycEquiv hn i' = ⟨k + 1, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
    have hcomm : latticeSAll hn (cycEquiv hn i') (latticePi hn y) =
        latticePi hn (latticeSAll hn i' y) :=
      (DFunLike.congr_fun (latticePi_mul_latticeSAll hn i') y).symm
    rw [← hi, ← (cycEquiv hn).apply_symm_apply j, ← perm_apply_inv (latticePi hn) x, hcomm,
      affineRootFunc_latticePi, affineRootFunc_latticePi, affineRootFunc_latticePi,
      affineACoxeterMatrix_cycEquiv]
    exact ih j' y (by omega)

/-- Faithfulness of `latticeSubgroupAHom hn` on `LatticeCoord n`. -/
theorem latticeSubgroupAHom_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (latticeSubgroupAHom hn) := by
  rw [injective_iff_map_eq_one]; intro w hw
  have hrep := rootEval_geometricRepresentation (latticeSAll hn) (latticeSAll_isLiftable hn)
    (latticeSAll_inv hn) (affineRootEval hn) (fun i v x ↦ linearCombination_geometricReflection
      (affineRootFunc hn) (latticeSAll hn i) i (affineRootFunc_latticeSAll hn i) v x) w
  apply (affineACoxeterMatrix n).toCoxeterSystem.geometricRepresentation_injective
  rw [map_one]
  refine LinearMap.ext fun v ↦ affineRootEval_injective hn (funext fun x ↦ ?_)
  have hw' : ((affineACoxeterMatrix n).toCoxeterSystem.lift
      ⟨latticeSAll hn, latticeSAll_isLiftable hn⟩ w) = 1 := congrArg Subtype.val hw
  rw [hrep v x, hw', inv_one, Equiv.Perm.coe_one, id, one_apply_eq_self]
/-- Coxeter group isomorphism $W(A_{n-1}^{(1)}) \simeq^* \langle s_0, \dots, s_{n-1} \rangle$. -/
noncomputable def latticeSubgroupAMulEquiv {n : ℕ} (hn : 2 ≤ n) :
    AffineAWeylGroup n ≃* ↥(latticeSubgroupA hn) :=
  MulEquiv.ofBijective (latticeSubgroupAHom hn)
    ⟨latticeSubgroupAHom_injective hn, latticeSubgroupAHom_surjective hn⟩

private lemma latticeExtHom_inl_inl {n : ℕ} (hn : 2 ≤ n) (a : AffineAWeylGroup n) :
    latticeExtHom hn (SemidirectProduct.inl (SemidirectProduct.inl a)) =
      (latticeSubgroupAHom hn a : Equiv.Perm (LatticeCoord n)) :=
  DFunLike.congr_fun (show ((latticeExtHom hn).comp SemidirectProduct.inl).comp
      SemidirectProduct.inl = (latticeSubgroupA hn).subtype.comp (latticeSubgroupAHom hn) by
    apply AffineAWeylGroup.hom_ext; intro i
    change latticeExtHom hn (sGen i) = (latticeSubgroupAHom hn (AffineAWeylGroup.s i)).1
    rw [latticeExtHom_sGen, latticeSubgroupAHom_s]) a
private lemma latticeExtHom_inl_inr {n : ℕ} (hn : 2 ≤ n) (b : AffineA1WeylGroup) :
    latticeExtHom hn (SemidirectProduct.inl (SemidirectProduct.inr b)) =
      (latticeSubgroupA1Hom hn b : Equiv.Perm (LatticeCoord n)) :=
  DFunLike.congr_fun (show ((latticeExtHom hn).comp SemidirectProduct.inl).comp
      SemidirectProduct.inr = (latticeSubgroupA1 hn).subtype.comp (latticeSubgroupA1Hom hn) by
    apply AffineA1WeylGroup.hom_ext; intro j
    change latticeExtHom hn (wGen j) = (latticeSubgroupA1Hom hn (AffineA1WeylGroup.w j)).1
    rw [latticeSubgroupA1Hom_w]
    fin_cases j <;> first | exact latticeExtHom_wGen_zero hn | exact latticeExtHom_wGen_one hn) b
/-- Faithfulness of `latticeExtHom hn` on `LatticeCoord n`. -/
theorem latticeExtHom_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (latticeExtHom hn) := by
  rw [injective_iff_map_eq_one]; rintro ⟨⟨a, b⟩, u⟩ h
  have hdecomp : (⟨⟨a, b⟩, u⟩ : ExtendedAffineAnSemidirectA1Group n) =
      SemidirectProduct.inl (SemidirectProduct.inl a) *
        SemidirectProduct.inl (SemidirectProduct.inr b) * SemidirectProduct.inr u := by
    rw [← SemidirectProduct.inl.map_mul, SemidirectProduct.mk_eq_inl_mul_inr,
      SemidirectProduct.mk_eq_inl_mul_inr]
  rw [hdecomp, map_mul, map_mul, latticeExtHom_inl_inl, latticeExtHom_inl_inr] at h
  have hu_cases : u = 1 ∨ u = Multiplicative.ofAdd 1 :=
    ((by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) u.toAdd).imp
      (fun h0 ↦ Multiplicative.toAdd.injective h0) (fun h1 ↦ Multiplicative.toAdd.injective h1)
  rcases hu_cases with rfl | rfl
  · rw [SemidirectProduct.inr.map_one, map_one, mul_one] at h
    have ha1 : (latticeSubgroupAHom hn a : Equiv.Perm (LatticeCoord n)) = 1 :=
      Subgroup.disjoint_def.mp (disjoint_latticeSubgroupA_latticeSubgroupA1 hn)
        (latticeSubgroupAHom hn a).2
        (eq_inv_of_mul_eq_one_left h ▸ (latticeSubgroupA1 hn).inv_mem (latticeSubgroupA1Hom hn b).2)
    have ha : a = 1 := (map_eq_one_iff _ (latticeSubgroupAHom_injective hn)).mp (Subtype.ext ha1)
    have hb : b = 1 := (map_eq_one_iff _ (latticeSubgroupA1Hom_injective hn)).mp
      (Subtype.ext (by simpa [ha1] using h))
    subst ha hb; rfl
  · rw [← rGen_def, latticeExtHom_rGen] at h
    refine absurd ?_ (latticeR_notMem_latticeSubgroupAA1 hn)
    rw [eq_inv_of_mul_eq_one_right h, latticeSubgroupAA1_eq_sup hn]
    exact (latticeSubgroupA hn ⊔ latticeSubgroupA1 hn).inv_mem
      (Subgroup.mul_mem_sup (latticeSubgroupAHom hn a).2 (latticeSubgroupA1Hom hn b).2)
/-- Extended affine Weyl group isomorphism
$\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)}) \simeq^*
\langle s_0, \dots, s_{n-1}, w_0, w_1, r \rangle$. -/
noncomputable def latticeSubgroupExtMulEquiv {n : ℕ} (hn : 2 ≤ n) :
    ExtendedAffineAnSemidirectA1Group n ≃* ↥(latticeSubgroupExt hn) :=
  (MulEquiv.ofBijective (latticeExtHom hn).rangeRestrict
    ⟨fun _ _ h ↦ latticeExtHom_injective hn (congrArg Subtype.val h),
      fun ⟨_, ⟨x, hx⟩⟩ ↦ ⟨x, Subtype.ext hx⟩⟩).trans
    (MulEquiv.subgroupCongr (latticeExtHom_range hn))

end LatticeSubgroupsAndIsomorphisms

end Papers.arxiv_2304_03467

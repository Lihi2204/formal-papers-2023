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

public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Matrix

/-!
# Extended Affine Weyl Groups of Types $(A_1 \times A_1)^{(1)}$ and $(A_{n-1} \rtimes A_1)^{(1)}$

This module constructs the abstract Coxeter groups and extended affine Weyl groups used as
symmetry groups in Nakazono (`arXiv:2304.03467v1`), and proves their defining presentations,
reduced-generator presentations, internal semidirect-product decompositions, and universal mapping
properties under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2304_03467.cycleAdj`, `Papers.arxiv_2304_03467.affineACoxeterMatrix`,
  `Papers.arxiv_2304_03467.affineACoxeterMatrix_eq_coxeterMatrixOfCartanMatrix`: cyclic
  adjacency on `Fin n`, the type-$A_{n-1}^{(1)}$ Coxeter matrix (`0` off-diagonal at `n = 2`),
  and its identification for `3 ≤ n` with `TauCeti.coxeterMatrixOfGeneralizedCartanMatrix` on
  `(TauCeti.AffineDynkinType.A (n - 1)).cartanMatrix`.
- `Papers.arxiv_2304_03467.AffineAWeylGroup`, `Papers.arxiv_2304_03467.AffineAWeylGroup.s`,
  `Papers.arxiv_2304_03467.AffineA1WeylGroup`, `Papers.arxiv_2304_03467.AffineA1WeylGroup.w`:
  the affine Weyl groups $W(A_{n-1}^{(1)})$ and $W(A_1^{(1)})$, simple reflections, and infinite
  order of $w_0 w_1$.
- `Papers.arxiv_2304_03467.finNeg`, `Papers.arxiv_2304_03467.finSubFrom`,
  `Papers.arxiv_2304_03467.affineAWeylFlipAut`: modular index involutions on `Fin n` and
  involutive diagram automorphisms of $W(A_{n-1}^{(1)})$.
- `Papers.arxiv_2304_03467.AffineA1ProdA1Group`,
  `Papers.arxiv_2304_03467.ExtendedAffineA1ProdA1Group`,
  `Papers.arxiv_2304_03467.affineA1OnAffineAAut`,
  `Papers.arxiv_2304_03467.AffineAnSemidirectA1Group`,
  `Papers.arxiv_2304_03467.extendedAffineAnDiagramAut`,
  `Papers.arxiv_2304_03467.ExtendedAffineAnSemidirectA1Group`: the groups
  $W((A_1 \times A_1)^{(1)})$, $W((A_{n-1} \rtimes A_1)^{(1)})$, and their extensions, with
  canonical isomorphisms at $n = 2$.
- `Papers.arxiv_2304_03467.sGen`, `Papers.arxiv_2304_03467.wGen`,
  `Papers.arxiv_2304_03467.rGen`, `Papers.arxiv_2304_03467.piGen`,
  `Papers.arxiv_2304_03467.tHat0Gen`, `Papers.arxiv_2304_03467.tGen`: canonical generators
  $s_0, \dots, s_{n-1}, w_0, w_1, r, \pi$, shift $\hat{T}_0 = \pi^{-n}$, and translations
  $T_1, \dots, T_n$.
- `Papers.arxiv_2304_03467.erratum_rels_s_pi_io_n2_false`,
  `Papers.arxiv_2304_03467.piGen_sq_mul_wGen_one_mul_sGen_one_sq`,
  `Papers.arxiv_2304_03467.closure_sGen_wGen_rGen`,
  `Papers.arxiv_2304_03467.closure_reduced_gens`: generator relations, generating-set
  identities, and disproof of the printed relation $(\pi^2 s_1)^2 = 1$ at $n = 2$.

## Source correspondence

- `main.tex` (`arXiv:2304.03467v1`, Section 2.1 & Section 3):
  - `\label{eqn:s0w0w1rdef}`: `piGen_def`, `sGen_zero_eq`, `wGen_zero_eq`, `rGen_eq`.
  - `\label{lemma:lattice_Weyl}` and `\label{lemma:lattice_Weyl_2}`: generator relations,
    `closure_sGen_wGen_rGen`, `closure_reduced_gens`, and subgroup complement decompositions.
  - `\label{remark:Ti_U}`: `tGen`, `tGen_zero`, `tGen_succ`,
    `piGen_conj_tGen`.
  - `\hat{T}_0 = \pi^{-n}`: `tHat0Gen`,
    `tHat0Gen_def`.

## Formalization notes

- In `arXiv:2304.03467v1` (`main.tex`, Equation
  `\eqref{eqn:rels_s_pi_io_n=2}` in the proof of Lemma `\ref{lemma:lattice_Weyl}`), the final
  relation among $\{s_1, w_1, \pi\}$ at $n = 2$ is printed as $(\pi^2 s_1)^2 = 1$. Since
  $\pi s_1 \pi^{-1} = s_0$ and $\pi s_0 \pi^{-1} = s_1$ at $n = 2$, $\pi^2$ commutes with $s_1$
  (`commute_piGen_sq_sGen_one`), so $(\pi^2 s_1)^2 = \pi^4 s_1^2 = \pi^4 = (w_0 w_1)^2 \neq 1$
  (contradicting $\pi^\infty = 1$ in the same equation, and likewise for
  `\eqref{eqns:trans_general_U}` where $(\pi^2 s_1)(l_1, l_2, l_0) = (l_2 + 1, l_1 + 1, l_0)$
  has infinite order). The intended involution corresponding to $(w_0 s_1)^2 = 1$ (with
  $w_0 = \pi^2 w_1$) is $(\pi^2 w_1 s_1)^2 = 1$ (`piGen_sq_mul_wGen_one_mul_sGen_one_sq`), while
  `erratum_rels_s_pi_io_n2_false` proves $(\pi^2 s_1)^2 \neq 1$ in
  $\widetilde{W}((A_1 \rtimes A_1)^{(1)})$.
-/

public section

namespace Papers.arxiv_2304_03467

section ModularArithmetic

private lemma mod_eq_ite_of_lt_two_mul {x n : ℕ} (hx : x < 2 * n) :
    x % n = if x < n then x else x - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma mod_add_eq_ite {n i m : ℕ} (hi : i < n) (hn : 0 < n) :
    (i + m) % n = if i + m % n < n then i + m % n else i + m % n - n := by
  have hm : m % n < n := Nat.mod_lt m hn
  rw [Nat.add_mod, Nat.mod_eq_of_lt hi]; exact mod_eq_ite_of_lt_two_mul (by omega)

private lemma mult_zmod2_cases (u : Multiplicative (ZMod 2)) :
    u = 1 ∨ u = Multiplicative.ofAdd 1 := by
  have h : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases h u.toAdd with h0 | h1
  · left; exact Multiplicative.toAdd.injective h0
  · right; exact Multiplicative.toAdd.injective h1

private lemma zmod2_one_mul_one :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by
  rw [← ofAdd_add]
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h, ofAdd_zero]

/-- Cyclic adjacency on `Fin n`: `i` and `j` are adjacent in the `n`-cycle when `j ≡ i + 1 (mod n)`
or `i ≡ j + 1 (mod n)`. -/
def cycleAdj {n : ℕ} (i j : Fin n) : Prop := (i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1

theorem cycleAdj_def {n : ℕ} (i j : Fin n) :
    cycleAdj i j ↔ (i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1 := Iff.rfl
/-- Decidability of cyclic adjacency `cycleAdj` on `Fin n`. -/
scoped instance instDecidableRelCycleAdj {n : ℕ} : DecidableRel (@cycleAdj n) :=
  fun i j ↦ inferInstanceAs (Decidable ((i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1))
theorem cycleAdj_comm {n : ℕ} (i j : Fin n) : cycleAdj i j ↔ cycleAdj j i := or_comm
theorem not_cycleAdj_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ¬ cycleAdj i i := by
  rw [cycleAdj_def, or_self]; have hi : i.1 < n := i.isLt
  rw [mod_eq_ite_of_lt_two_mul (by omega)]; split_ifs <;> omega

/-- Modular negation `i ↦ (-i) mod n` on `Fin n`. -/
@[expose] def finNeg {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(n - i.1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Modular affine reflection `i ↦ (c - i) mod n` on `Fin n`. -/
@[expose] def finSubFrom {n : ℕ} (c : ℕ) (i : Fin n) : Fin n :=
  ⟨(c + (n - i.1)) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

@[simp] theorem finNeg_val {n : ℕ} (i : Fin n) : (finNeg i).1 = (n - i.1) % n := rfl
@[simp] theorem finSubFrom_val {n : ℕ} (c : ℕ) (i : Fin n) :
    (finSubFrom c i).1 = (c + (n - i.1)) % n := rfl
theorem finNeg_eq_finSubFrom {n : ℕ} (i : Fin n) : finNeg i = finSubFrom 0 i := by ext; simp

private lemma finSubFrom_val_eq_ite {n : ℕ} (c : ℕ) (i : Fin n) :
    (finSubFrom c i).1 =
      if c % n + (n - i.1) < n then c % n + (n - i.1) else c % n + (n - i.1) - n := by
  have hc : c % n < n := Nat.mod_lt c (Nat.zero_lt_of_lt i.isLt); have hi : i.1 < n := i.isLt
  rw [finSubFrom_val, Nat.add_mod c (n - i.1) n]
  by_cases heq : n - i.1 = n
  · rw [heq, Nat.mod_self, add_zero, Nat.mod_mod]; split_ifs <;> omega
  · rw [Nat.mod_eq_of_lt (show n - i.1 < n by omega)]
    exact mod_eq_ite_of_lt_two_mul (by omega)

@[simp] theorem finSubFrom_finSubFrom {n : ℕ} (c : ℕ) (i : Fin n) :
    finSubFrom c (finSubFrom c i) = i := by
  have hi : i.1 < n := i.isLt; set r := c % n
  have hr : r < n := Nat.mod_lt c (Nat.zero_lt_of_lt hi)
  ext; rw [finSubFrom_val_eq_ite c (finSubFrom c i), finSubFrom_val_eq_ite c i]
  split_ifs <;> omega

@[simp] theorem finNeg_finNeg {n : ℕ} (i : Fin n) : finNeg (finNeg i) = i := by
  simpa only [finNeg_eq_finSubFrom] using finSubFrom_finSubFrom 0 i
theorem finSubFrom_injective {n : ℕ} (c : ℕ) : Function.Injective (@finSubFrom n c) :=
  Function.LeftInverse.injective (finSubFrom_finSubFrom c)

@[simp] theorem finSubFrom_two_zero : finSubFrom 2 (0 : Fin 2) = 0 := rfl
@[simp] theorem finSubFrom_two_one : finSubFrom 2 (1 : Fin 2) = 1 := rfl
@[simp] theorem finNeg_two_zero : finNeg (0 : Fin 2) = 0 := rfl
@[simp] theorem finNeg_two_one : finNeg (1 : Fin 2) = 1 := rfl
@[simp] theorem finSubFrom_one_two_zero : finSubFrom 1 (0 : Fin 2) = 1 := rfl
@[simp] theorem finSubFrom_one_two_one : finSubFrom 1 (1 : Fin 2) = 0 := rfl

private lemma cycleAdj_finSubFrom_half {n : ℕ} (c : ℕ) (i j : Fin n) :
    ((finSubFrom c i).1 + 1) % n = (finSubFrom c j).1 ↔ (j.1 + 1) % n = i.1 := by
  have hi : i.1 < n := i.isLt; have hj : j.1 < n := j.isLt; set r := c % n
  have hr : r < n := Nat.mod_lt c (Nat.zero_lt_of_lt hi)
  have hlt_l : (finSubFrom c i).1 + 1 < 2 * n := by have := (finSubFrom c i).isLt; omega
  rw [mod_eq_ite_of_lt_two_mul hlt_l, mod_eq_ite_of_lt_two_mul (by omega : j.1 + 1 < 2 * n),
    finSubFrom_val_eq_ite c i, finSubFrom_val_eq_ite c j]; split_ifs <;> omega

theorem cycleAdj_finSubFrom {n : ℕ} (c : ℕ) (i j : Fin n) :
    cycleAdj (finSubFrom c i) (finSubFrom c j) ↔ cycleAdj i j := by
  simp only [cycleAdj_def, cycleAdj_finSubFrom_half c i j, cycleAdj_finSubFrom_half c j i, or_comm]

end ModularArithmetic

section CoxeterMatricesAndGroups

/-- The affine type-$A_{n-1}^{(1)}$ Coxeter matrix on `Fin n` (`0` off-diagonal at `n = 2`,
representing $\infty$; for `n ≠ 2`, `3` on adjacent vertices of the `n`-cycle and `2` otherwise).
-/
def affineACoxeterMatrix (n : ℕ) : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j : Fin n ↦
    if i = j then 1 else if n = 2 then 0 else if cycleAdj i j then 3 else 2
  isSymm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij), cycleAdj_comm j i]
  diagonal i := by simp
  off_diagonal i j hij := by simp only [Matrix.of_apply, ite_eq_right hij]; split_ifs <;> decide

@[simp] theorem affineACoxeterMatrix_apply (n : ℕ) (i j : Fin n) :
    affineACoxeterMatrix n i j =
      if i = j then 1 else if n = 2 then 0 else if cycleAdj i j then 3 else 2 := by rfl
theorem affineACoxeterMatrix_two_apply (i j : Fin 2) :
    affineACoxeterMatrix 2 i j = if i = j then 1 else 0 := by simp
theorem affineACoxeterMatrix_finSubFrom {n : ℕ} (c : ℕ) (i j : Fin n) :
    affineACoxeterMatrix n (finSubFrom c i) (finSubFrom c j) = affineACoxeterMatrix n i j := by
  simp only [affineACoxeterMatrix_apply, (finSubFrom_injective c).eq_iff, cycleAdj_finSubFrom]

lemma affineACartanMatrix_mul_mem {n : ℕ} (hn : 3 ≤ n)
    {i j : Fin (TauCeti.AffineDynkinType.A (n - 1)).nodes} (hij : i ≠ j) :
    (TauCeti.AffineDynkinType.A (n - 1)).cartanMatrix i j *
      (TauCeti.AffineDynkinType.A (n - 1)).cartanMatrix j i ∈ ({0, 1, 2, 3} : Set ℤ) := by
  have hg : (TauCeti.AffineDynkinType.A (n - 1)).IsGraphical :=
    TauCeti.AffineDynkinType.isGraphical_A.mpr (by omega)
  by_cases hadj : (TauCeti.AffineDynkinType.A (n - 1)).graph.Adj i j
  · rw [TauCeti.AffineDynkinType.cartanMatrix_apply_of_adj hg hadj,
      TauCeti.AffineDynkinType.cartanMatrix_apply_of_adj hg hadj.symm]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; norm_num
  · rw [TauCeti.AffineDynkinType.cartanMatrix_apply_of_not_adj hij hadj]; simp

/-- For `3 ≤ n`, `affineACoxeterMatrix n` equals the Coxeter matrix induced from `TauCeti`'s
generalized Cartan matrix `(TauCeti.AffineDynkinType.A (n - 1)).cartanMatrix`. -/
theorem affineACoxeterMatrix_eq_coxeterMatrixOfCartanMatrix {n : ℕ} (hn : 3 ≤ n) :
    affineACoxeterMatrix n =
      (TauCeti.coxeterMatrixOfGeneralizedCartanMatrix
        (TauCeti.AffineDynkinType.A (n - 1)).cartanMatrix).reindex
        (finCongr (by rw [TauCeti.AffineDynkinType.nodes_A]; omega)) := by
  have hg : (TauCeti.AffineDynkinType.A (n - 1)).IsGraphical :=
    TauCeti.AffineDynkinType.isGraphical_A.mpr (by omega)
  have hnodes : (TauCeti.AffineDynkinType.A (n - 1)).nodes = n := by
    rw [TauCeti.AffineDynkinType.nodes_A]; omega
  ext i j
  rw [CoxeterMatrix.reindex_apply,
    TauCeti.coxeterMatrixOfGeneralizedCartanMatrix_apply_eq_coxeterOrder _ _ _
      (TauCeti.AffineDynkinType.cartanMatrix_apply_same _ _)
      (fun hij ↦ (TauCeti.mem_zero_one_two_three_iff.mp
        (affineACartanMatrix_mul_mem hn hij)).2),
    affineACoxeterMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, TauCeti.AffineDynkinType.cartanMatrix_apply_same]
    have h4 : (2 : ℤ) * 2 = 4 := by norm_num
    rw [h4, TauCeti.coxeterOrder_four]
  · have hij' : (finCongr hnodes).symm i ≠ (finCongr hnodes).symm j :=
      (finCongr hnodes).symm.injective.ne hij
    rw [ite_eq_right hij, ite_eq_right (by omega : n ≠ 2)]
    have hadj_iff : (TauCeti.AffineDynkinType.A (n - 1)).graph.Adj
        ((finCongr hnodes).symm i) ((finCongr hnodes).symm j) ↔ cycleAdj i j := by
      rw [TauCeti.AffineDynkinType.graph_A_adj (by omega), cycleAdj_def]
      simp only [finCongr_symm_apply, Fin.val_cast]
      have hi : i.1 < n := i.isLt; have hj : j.1 < n := j.isLt
      rw [mod_eq_ite_of_lt_two_mul (by omega), mod_eq_ite_of_lt_two_mul (by omega)]
      split_ifs <;> omega
    by_cases hadj : cycleAdj i j
    · have hadj1 := hadj_iff.mpr hadj
      rw [ite_eq_left hadj, TauCeti.AffineDynkinType.cartanMatrix_apply_of_adj hg hadj1,
        TauCeti.AffineDynkinType.cartanMatrix_apply_of_adj hg hadj1.symm]
      have h1 : (-1 : ℤ) * -1 = 1 := by norm_num
      rw [h1, TauCeti.coxeterOrder_one]
    · have hadj1 : ¬ (TauCeti.AffineDynkinType.A (n - 1)).graph.Adj
          ((finCongr hnodes).symm i) ((finCongr hnodes).symm j) := fun h ↦ hadj (hadj_iff.mp h)
      rw [ite_eq_right hadj, TauCeti.AffineDynkinType.cartanMatrix_apply_of_not_adj hij' hadj1]
      simp

theorem affineACoxeterMatrix_apply_eq_coxeterOrder {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    affineACoxeterMatrix n i j =
      TauCeti.coxeterOrder
        ((TauCeti.AffineDynkinType.A (n - 1)).cartanMatrix
          (finCongr (by rw [TauCeti.AffineDynkinType.nodes_A]; omega) i)
          (finCongr (by rw [TauCeti.AffineDynkinType.nodes_A]; omega) j) *
        (TauCeti.AffineDynkinType.A (n - 1)).cartanMatrix
          (finCongr (by rw [TauCeti.AffineDynkinType.nodes_A]; omega) j)
          (finCongr (by rw [TauCeti.AffineDynkinType.nodes_A]; omega) i)) := by
  have heq := congrFun (congrFun
    (congrArg (fun M : CoxeterMatrix (Fin n) ↦ (M : Matrix (Fin n) (Fin n) ℕ))
      (affineACoxeterMatrix_eq_coxeterMatrixOfCartanMatrix hn)) i) j
  rw [CoxeterMatrix.reindex_apply,
    TauCeti.coxeterMatrixOfGeneralizedCartanMatrix_apply_eq_coxeterOrder _ _ _
      (TauCeti.AffineDynkinType.cartanMatrix_apply_same _ _)
      (fun hij ↦ (TauCeti.mem_zero_one_two_three_iff.mp
        (affineACartanMatrix_mul_mem hn hij)).2)] at heq
  exact heq

/-- The affine Weyl group $W(A_{n-1}^{(1)})$ of type $A_{n-1}^{(1)}$. -/
abbrev AffineAWeylGroup (n : ℕ) : Type := (affineACoxeterMatrix n).Group

namespace AffineAWeylGroup

/-- Simple reflection $s_i$ (`i : Fin n`) in $W(A_{n-1}^{(1)})$. -/
def s {n : ℕ} (i : Fin n) : AffineAWeylGroup n := (affineACoxeterMatrix n).simple i
theorem s_def {n : ℕ} (i : Fin n) : s i = (affineACoxeterMatrix n).simple i := by rfl
@[simp] theorem s_mul_self {n : ℕ} (i : Fin n) : s i * s i = 1 :=
  (affineACoxeterMatrix n).toCoxeterSystem.simple_mul_simple_self i
@[simp] theorem s_sq {n : ℕ} (i : Fin n) : s i ^ 2 = 1 :=
  (affineACoxeterMatrix n).toCoxeterSystem.simple_sq i
@[simp] theorem inv_s {n : ℕ} (i : Fin n) : (s i)⁻¹ = s i :=
  (affineACoxeterMatrix n).toCoxeterSystem.inv_simple i
theorem s_mul_s_pow {n : ℕ} (i j : Fin n) : (s i * s j) ^ affineACoxeterMatrix n i j = 1 :=
  (affineACoxeterMatrix n).toCoxeterSystem.simple_mul_simple_pow i j

/-- Universal homomorphism out of $W(A_{n-1}^{(1)})$ from a liftable family of generators. -/
@[expose] def lift {n : ℕ} {G : Type*} [Group G] (f : Fin n → G)
    (hf : CoxeterMatrix.IsLiftable (affineACoxeterMatrix n) f) : AffineAWeylGroup n →* G :=
  (affineACoxeterMatrix n).toCoxeterSystem.lift ⟨f, hf⟩
@[simp] theorem lift_s {n : ℕ} {G : Type*} [Group G] (f : Fin n → G)
    (hf : CoxeterMatrix.IsLiftable (affineACoxeterMatrix n) f) (i : Fin n) :
    lift f hf (s i) = f i := (affineACoxeterMatrix n).toCoxeterSystem.lift_apply_simple hf i
@[ext] theorem hom_ext {n : ℕ} {G : Type*} [Group G] {φ ψ : AffineAWeylGroup n →* G}
    (h : ∀ i : Fin n, φ (s i) = ψ (s i)) : φ = ψ :=
  (affineACoxeterMatrix n).toCoxeterSystem.ext_simple h
lemma simple_induction {n : ℕ} {P : AffineAWeylGroup n → Prop}
    (hs : ∀ i : Fin n, P (s i)) (hone : P 1) (hmul : ∀ x y, P x → P y → P (x * y))
    (x : AffineAWeylGroup n) : P x :=
  (affineACoxeterMatrix n).toCoxeterSystem.simple_induction x hs hone hmul
theorem closure_range_s (n : ℕ) : Subgroup.closure (Set.range (@s n)) = ⊤ :=
  (affineACoxeterMatrix n).toCoxeterSystem.subgroupClosure_range_simple

end AffineAWeylGroup

/-- The affine Weyl group $W(A_1^{(1)})$ (infinite dihedral group). -/
abbrev AffineA1WeylGroup : Type := AffineAWeylGroup 2

namespace AffineA1WeylGroup

/-- Simple reflection $w_j$ (`j : Fin 2`) in $W(A_1^{(1)})$. -/
def w (j : Fin 2) : AffineA1WeylGroup := (affineACoxeterMatrix 2).simple j
theorem w_def (j : Fin 2) : w j = (affineACoxeterMatrix 2).simple j := by rfl
theorem w_eq_s (j : Fin 2) : w j = AffineAWeylGroup.s j := by rfl
@[simp] theorem w_mul_self (j : Fin 2) : w j * w j = 1 := AffineAWeylGroup.s_mul_self j
@[simp] theorem w_sq (j : Fin 2) : w j ^ 2 = 1 := AffineAWeylGroup.s_sq j
@[simp] theorem inv_w (j : Fin 2) : (w j)⁻¹ = w j := AffineAWeylGroup.inv_s j

/-- Universal homomorphism out of $W(A_1^{(1)})$ from a liftable pair of involutions. -/
@[expose] def lift {G : Type*} [Group G] (f : Fin 2 → G)
    (hf : CoxeterMatrix.IsLiftable (affineACoxeterMatrix 2) f) : AffineA1WeylGroup →* G :=
  AffineAWeylGroup.lift f hf
@[simp] theorem lift_w {G : Type*} [Group G] (f : Fin 2 → G)
    (hf : CoxeterMatrix.IsLiftable (affineACoxeterMatrix 2) f) (j : Fin 2) :
    lift f hf (w j) = f j := AffineAWeylGroup.lift_s f hf j
@[ext] theorem hom_ext {G : Type*} [Group G] {φ ψ : AffineA1WeylGroup →* G}
    (h : ∀ j : Fin 2, φ (w j) = ψ (w j)) : φ = ψ := AffineAWeylGroup.hom_ext h
lemma simple_induction {P : AffineA1WeylGroup → Prop}
    (hw : ∀ j : Fin 2, P (w j)) (hone : P 1) (hmul : ∀ x y, P x → P y → P (x * y))
    (x : AffineA1WeylGroup) : P x :=
  AffineAWeylGroup.simple_induction hw hone hmul x
theorem closure_range_w : Subgroup.closure (Set.range w) = ⊤ :=
  AffineAWeylGroup.closure_range_s 2

private def dihedralNeg : MulAut (Multiplicative ℤ) where
  toFun x := Multiplicative.ofAdd (-x.toAdd)
  invFun x := Multiplicative.ofAdd (-x.toAdd)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by apply Multiplicative.toAdd.injective; simp; omega

private def dihedralNegAut : Multiplicative (ZMod 2) →* MulAut (Multiplicative ℤ) where
  toFun u := if u.toAdd = 0 then 1 else dihedralNeg
  map_one' := by simp
  map_mul' u v := by
    rcases mult_zmod2_cases u with rfl | rfl <;> rcases mult_zmod2_cases v with rfl | rfl
    · simp
    · simp
    · simp
    · rw [zmod2_one_mul_one]; ext x; simp [dihedralNeg]

private lemma dihedralNegAut_one : dihedralNegAut (Multiplicative.ofAdd 1) = dihedralNeg := by
  simp only [dihedralNegAut, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  split_ifs with h
  · exfalso; revert h; decide
  · rfl

private def dihedralGen : Fin 2 → Multiplicative ℤ ⋊[dihedralNegAut] Multiplicative (ZMod 2)
  | ⟨0, _⟩ => SemidirectProduct.inr (Multiplicative.ofAdd 1)
  | ⟨1, _⟩ => ⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 1⟩

private lemma dihedralGen_liftable :
    CoxeterMatrix.IsLiftable (affineACoxeterMatrix 2) dihedralGen := by
  intro i j; rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩
  · simp only [affineACoxeterMatrix_two_apply, ↓reduceIte, pow_one, dihedralGen]
    rw [SemidirectProduct.mul_def]; ext
    · simp
    · simp only [SemidirectProduct.one_right]; exact zmod2_one_mul_one
  · simp
  · omega
  · simp
  · simp only [affineACoxeterMatrix_two_apply, ↓reduceIte, pow_one, dihedralGen]
    rw [SemidirectProduct.mul_def]; ext
    · simp [dihedralNegAut_one, dihedralNeg]
    · exact zmod2_one_mul_one
  · omega
  · omega
  · omega
  · omega

private def dihedralRep : AffineA1WeylGroup →*
    (Multiplicative ℤ ⋊[dihedralNegAut] Multiplicative (ZMod 2)) :=
  lift dihedralGen dihedralGen_liftable

private lemma dihedralRep_w0_mul_w1_pow (k : ℕ) :
    dihedralRep (w 0 * w 1) ^ k = ⟨Multiplicative.ofAdd (-(k : ℤ)), 1⟩ := by
  have h1 : dihedralRep (w 0 * w 1) = ⟨Multiplicative.ofAdd (-1 : ℤ), 1⟩ := by
    rw [map_mul, dihedralRep, lift_w, lift_w]; dsimp [dihedralGen]
    rw [SemidirectProduct.mul_def]; ext
    · simp [dihedralNegAut_one, dihedralNeg]
    · exact zmod2_one_mul_one
  rw [h1]; induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih, SemidirectProduct.mul_def]; ext
    · simp only [map_one, MulAut.one_apply, ← ofAdd_add, toAdd_ofAdd, Nat.cast_succ]; omega
    · simp

/-- The translation element $w_0 w_1 \in W(A_1^{(1)})$ has infinite order (`(w_0 w_1)^\infty = 1`).
-/
theorem w_zero_mul_w_one_pow_ne_one {k : ℕ} (hk : 0 < k) : (w 0 * w 1) ^ k ≠ 1 := by
  intro h; have hrep := congrArg dihedralRep h
  rw [map_pow, dihedralRep_w0_mul_w1_pow, map_one] at hrep
  have hleft := congrArg (fun x ↦ (SemidirectProduct.left x).toAdd) hrep
  simp only [toAdd_ofAdd, SemidirectProduct.one_left, toAdd_one, neg_eq_zero,
    Nat.cast_eq_zero] at hleft; omega

end AffineA1WeylGroup

end CoxeterMatricesAndGroups

section ExtendedAffineWeylGroups

lemma affineAWeylFlip_liftable (n c : ℕ) :
    CoxeterMatrix.IsLiftable (affineACoxeterMatrix n)
      (fun i ↦ AffineAWeylGroup.s (finSubFrom c i)) := by
  intro i j; rw [← affineACoxeterMatrix_finSubFrom c i j]
  exact AffineAWeylGroup.s_mul_s_pow (finSubFrom c i) (finSubFrom c j)

/-- Endomorphism of $W(A_{n-1}^{(1)})$ induced by the diagram involution `i ↦ finSubFrom c i`. -/
@[expose] def affineAWeylFlipHom (n c : ℕ) : AffineAWeylGroup n →* AffineAWeylGroup n :=
  AffineAWeylGroup.lift (fun i ↦ AffineAWeylGroup.s (finSubFrom c i))
    (affineAWeylFlip_liftable n c)

lemma affineAWeylFlipHom_comp_self (n c : ℕ) :
    (affineAWeylFlipHom n c).comp (affineAWeylFlipHom n c) = MonoidHom.id _ := by
  apply AffineAWeylGroup.hom_ext; intro i
  rw [MonoidHom.comp_apply, affineAWeylFlipHom, AffineAWeylGroup.lift_s, AffineAWeylGroup.lift_s,
    finSubFrom_finSubFrom, MonoidHom.id_apply]

/-- The involutive diagram automorphism of $W(A_{n-1}^{(1)})$ induced by `i ↦ finSubFrom c i`. -/
@[expose] def affineAWeylFlipAut (n c : ℕ) : MulAut (AffineAWeylGroup n) :=
  (affineAWeylFlipHom n c).toMulEquiv (affineAWeylFlipHom n c)
    (affineAWeylFlipHom_comp_self n c) (affineAWeylFlipHom_comp_self n c)

@[simp] theorem affineAWeylFlipAut_s (n c : ℕ) (i : Fin n) :
    affineAWeylFlipAut n c (AffineAWeylGroup.s i) = AffineAWeylGroup.s (finSubFrom c i) :=
  AffineAWeylGroup.lift_s _ (affineAWeylFlip_liftable n c) i
@[simp] theorem affineAWeylFlipAut_mul_self (n c : ℕ) :
    affineAWeylFlipAut n c * affineAWeylFlipAut n c = 1 := by
  ext x; exact DFunLike.congr_fun (affineAWeylFlipHom_comp_self n c) x
@[simp] theorem affineAWeylFlipAut_symm (n c : ℕ) :
    (affineAWeylFlipAut n c).symm = affineAWeylFlipAut n c := rfl

/-- The affine Weyl group $W((A_1 \times A_1)^{(1)}) = W(A_1^{(1)}) \times W(A_1^{(1)})$. -/
abbrev AffineA1ProdA1Group : Type := AffineA1WeylGroup × AffineA1WeylGroup

/-- Simultaneous swap of simple reflections in both $A_1^{(1)}$ factors of
$W((A_1 \times A_1)^{(1)})$. -/
def affineA1ProdA1SwapAut : MulAut AffineA1ProdA1Group where
  toFun p := (affineAWeylFlipAut 2 1 p.1, affineAWeylFlipAut 2 1 p.2)
  invFun p := (affineAWeylFlipAut 2 1 p.1, affineAWeylFlipAut 2 1 p.2)
  left_inv p := by ext <;> exact DFunLike.congr_fun (affineAWeylFlipHom_comp_self 2 1) _
  right_inv p := by ext <;> exact DFunLike.congr_fun (affineAWeylFlipHom_comp_self 2 1) _
  map_mul' p q := by ext <;> exact map_mul (affineAWeylFlipAut 2 1) _ _

/-- The $\mathbb{Z}/2\mathbb{Z}$-action on $W((A_1 \times A_1)^{(1)})$ by simultaneous Dynkin
diagram reflection on both $A_1^{(1)}$ factors. -/
def affineA1ProdA1DiagramAut : Multiplicative (ZMod 2) →* MulAut AffineA1ProdA1Group where
  toFun u := if u.toAdd = 0 then 1 else affineA1ProdA1SwapAut
  map_one' := by simp
  map_mul' u v := by
    rcases mult_zmod2_cases u with rfl | rfl <;> rcases mult_zmod2_cases v with rfl | rfl
    · simp
    · simp
    · simp
    · rw [zmod2_one_mul_one]; ext p
      · exact (DFunLike.congr_fun (affineAWeylFlipHom_comp_self 2 1) p.1).symm
      · exact (DFunLike.congr_fun (affineAWeylFlipHom_comp_self 2 1) p.2).symm

@[simp] theorem affineA1ProdA1DiagramAut_ofAdd_one_apply (p : AffineA1ProdA1Group) :
    affineA1ProdA1DiagramAut (Multiplicative.ofAdd 1) p =
      (affineAWeylFlipAut 2 1 p.1, affineAWeylFlipAut 2 1 p.2) := by
  simp [affineA1ProdA1DiagramAut, affineA1ProdA1SwapAut]

/-- The extended affine Weyl group $\widetilde{W}((A_1 \times A_1)^{(1)}) =
W((A_1 \times A_1)^{(1)}) \rtimes \langle r \rangle$. -/
abbrev ExtendedAffineA1ProdA1Group : Type :=
  AffineA1ProdA1Group ⋊[affineA1ProdA1DiagramAut] Multiplicative (ZMod 2)

namespace ExtendedAffineA1ProdA1Group

/-- Simple reflection $s_i$ (`i : Fin 2`) in $\widetilde{W}((A_1 \times A_1)^{(1)})$. -/
def s (i : Fin 2) : ExtendedAffineA1ProdA1Group := SemidirectProduct.inl (AffineAWeylGroup.s i, 1)
/-- Simple reflection $w_j$ (`j : Fin 2`) in $\widetilde{W}((A_1 \times A_1)^{(1)})$. -/
def w (j : Fin 2) : ExtendedAffineA1ProdA1Group := SemidirectProduct.inl (1, AffineA1WeylGroup.w j)
/-- Diagram involution $r$ in $\widetilde{W}((A_1 \times A_1)^{(1)})$. -/
def r : ExtendedAffineA1ProdA1Group := SemidirectProduct.inr (Multiplicative.ofAdd 1)

@[simp] theorem s_sq (i : Fin 2) : s i ^ 2 = 1 := by
  rw [s, sq, ← SemidirectProduct.inl.map_mul, Prod.mk_mul_mk, AffineAWeylGroup.s_mul_self, mul_one]
  exact map_one _
@[simp] theorem w_sq (j : Fin 2) : w j ^ 2 = 1 := by
  rw [w, sq, ← SemidirectProduct.inl.map_mul, Prod.mk_mul_mk, one_mul, AffineA1WeylGroup.w_mul_self]
  exact map_one _
@[simp] theorem r_sq : r ^ 2 = 1 := by
  rw [r, sq, ← SemidirectProduct.inr.map_mul, zmod2_one_mul_one, map_one]
theorem commute_w_s (j i : Fin 2) : Commute (w j) (s i) := by
  simp [Commute, SemiconjBy, w, s, ← SemidirectProduct.inl.map_mul]
theorem w_mul_s_sq (j i : Fin 2) : (w j * s i) ^ 2 = 1 := by
  rw [(commute_w_s j i).mul_pow, w_sq, s_sq, mul_one]
theorem r_mul_s_zero : r * s 0 = s 1 * r := by
  simp only [r, s]; rw [SemidirectProduct.mul_def, SemidirectProduct.mul_def]; ext <;> simp
theorem r_mul_s_one : r * s 1 = s 0 * r := by
  simp only [r, s]; rw [SemidirectProduct.mul_def, SemidirectProduct.mul_def]; ext <;> simp
theorem r_mul_w_zero : r * w 0 = w 1 * r := by
  simp only [r, w]; rw [SemidirectProduct.mul_def, SemidirectProduct.mul_def]
  ext <;> simp [AffineA1WeylGroup.w_eq_s]
theorem r_mul_w_one : r * w 1 = w 0 * r := by
  simp only [r, w]; rw [SemidirectProduct.mul_def, SemidirectProduct.mul_def]
  ext <;> simp [AffineA1WeylGroup.w_eq_s]

theorem s_zero_mul_s_one_pow_ne_one {k : ℕ} (hk : 0 < k) : (s 0 * s 1) ^ k ≠ 1 := by
  intro h
  have h1 : (SemidirectProduct.inl ((AffineAWeylGroup.s 0 * AffineAWeylGroup.s 1) ^ k,
      (1 : AffineA1WeylGroup)) : ExtendedAffineA1ProdA1Group) = SemidirectProduct.inl 1 := by
    rw [s, s, ← SemidirectProduct.inl.map_mul, Prod.mk_mul_mk, mul_one, ← map_pow,
      Prod.pow_mk, one_pow] at h
    exact h.trans SemidirectProduct.inl.map_one.symm
  exact AffineA1WeylGroup.w_zero_mul_w_one_pow_ne_one hk
    (congrArg Prod.fst (SemidirectProduct.inl_injective h1))

theorem w_zero_mul_w_one_pow_ne_one {k : ℕ} (hk : 0 < k) : (w 0 * w 1) ^ k ≠ 1 := by
  intro h
  have h1 : (SemidirectProduct.inl ((1 : AffineA1WeylGroup),
      (AffineA1WeylGroup.w 0 * AffineA1WeylGroup.w 1) ^ k) : ExtendedAffineA1ProdA1Group) =
      SemidirectProduct.inl 1 := by
    rw [w, w, ← SemidirectProduct.inl.map_mul, Prod.mk_mul_mk, one_mul, ← map_pow,
      Prod.pow_mk, one_pow] at h
    exact h.trans SemidirectProduct.inl.map_one.symm
  exact AffineA1WeylGroup.w_zero_mul_w_one_pow_ne_one hk
    (congrArg Prod.snd (SemidirectProduct.inl_injective h1))

end ExtendedAffineA1ProdA1Group

lemma affineA1OnAffineAAut_liftable (n : ℕ) :
    CoxeterMatrix.IsLiftable (affineACoxeterMatrix 2)
      (fun j : Fin 2 ↦ if j = 0 then affineAWeylFlipAut n 2 else affineAWeylFlipAut n 0) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp

/-- The action of $W(A_1^{(1)})$ on $W(A_{n-1}^{(1)})$ sending $w_0 \mapsto (s_i \mapsto s_{n-i+2})$
and $w_1 \mapsto (s_i \mapsto s_{n-i})$. -/
def affineA1OnAffineAAut (n : ℕ) : AffineA1WeylGroup →* MulAut (AffineAWeylGroup n) :=
  AffineA1WeylGroup.lift
    (fun j : Fin 2 ↦ if j = 0 then affineAWeylFlipAut n 2 else affineAWeylFlipAut n 0)
    (affineA1OnAffineAAut_liftable n)

@[simp] theorem affineA1OnAffineAAut_w_zero (n : ℕ) :
    affineA1OnAffineAAut n (AffineA1WeylGroup.w 0) = affineAWeylFlipAut n 2 :=
  AffineA1WeylGroup.lift_w _ (affineA1OnAffineAAut_liftable n) 0
@[simp] theorem affineA1OnAffineAAut_w_one (n : ℕ) :
    affineA1OnAffineAAut n (AffineA1WeylGroup.w 1) = affineAWeylFlipAut n 0 :=
  AffineA1WeylGroup.lift_w _ (affineA1OnAffineAAut_liftable n) 1
theorem affineA1OnAffineAAut_w_zero_s (n : ℕ) (i : Fin n) :
    affineA1OnAffineAAut n (AffineA1WeylGroup.w 0) (AffineAWeylGroup.s i) =
      AffineAWeylGroup.s (finSubFrom 2 i) := by
  rw [affineA1OnAffineAAut_w_zero, affineAWeylFlipAut_s]
theorem affineA1OnAffineAAut_w_one_s (n : ℕ) (i : Fin n) :
    affineA1OnAffineAAut n (AffineA1WeylGroup.w 1) (AffineAWeylGroup.s i) =
      AffineAWeylGroup.s (finNeg i) := by
  rw [affineA1OnAffineAAut_w_one, affineAWeylFlipAut_s, finNeg_eq_finSubFrom]

/-- The affine Weyl group $W((A_{n-1} \rtimes A_1)^{(1)}) =
W(A_{n-1}^{(1)}) \rtimes W(A_1^{(1)})$. -/
abbrev AffineAnSemidirectA1Group (n : ℕ) : Type :=
  AffineAWeylGroup n ⋊[affineA1OnAffineAAut n] AffineA1WeylGroup

private lemma finSubFrom_one_finSubFrom_two {n : ℕ} (i : Fin n) :
    finSubFrom 1 (finSubFrom 2 i) = finNeg (finSubFrom 1 i) := by
  rcases n with _ | _ | _ | n
  · exact Fin.elim0 i
  · ext; have := i.isLt; simp [finSubFrom, finNeg]
  · fin_cases i <;> decide
  · have hi : i.1 < n + 3 := i.isLt
    have h1 := finSubFrom_val_eq_ite 1 i; have h2 := finSubFrom_val_eq_ite 2 i
    have h12 := finSubFrom_val_eq_ite 1 (finSubFrom 2 i)
    have h01 : (finNeg (finSubFrom 1 i)).1 =
        if 0 % (n + 3) + (n + 3 - (finSubFrom 1 i).1) < n + 3
        then 0 % (n + 3) + (n + 3 - (finSubFrom 1 i).1)
        else 0 % (n + 3) + (n + 3 - (finSubFrom 1 i).1) - (n + 3) := by
      rw [finNeg_eq_finSubFrom]; exact finSubFrom_val_eq_ite 0 (finSubFrom 1 i)
    ext; rw [h12, h01, h2, h1]
    simp only [Nat.zero_mod, zero_add, Nat.mod_eq_of_lt (show 1 < n + 3 by omega),
      Nat.mod_eq_of_lt (show 2 < n + 3 by omega)]
    split_ifs <;> omega

private lemma finSubFrom_one_finNeg {n : ℕ} (i : Fin n) :
    finSubFrom 1 (finNeg i) = finSubFrom 2 (finSubFrom 1 i) := by
  have h := congrArg (finSubFrom 1) (finSubFrom_one_finSubFrom_two (finSubFrom 1 i))
  simpa only [finSubFrom_finSubFrom] using h.symm

lemma affineA1OnAffineAAut_flip_compat (n : ℕ) (g : AffineA1WeylGroup) :
    (affineA1OnAffineAAut n g).trans (affineAWeylFlipAut n 1) =
      (affineAWeylFlipAut n 1).trans (affineA1OnAffineAAut n (affineAWeylFlipAut 2 1 g)) := by
  refine AffineA1WeylGroup.simple_induction
    (P := fun g ↦
      (affineA1OnAffineAAut n g).trans (affineAWeylFlipAut n 1) =
        (affineAWeylFlipAut n 1).trans (affineA1OnAffineAAut n (affineAWeylFlipAut 2 1 g)))
    ?_ ?_ ?_ g
  · intro j
    apply MulEquiv.toMonoidHom_injective
    apply AffineAWeylGroup.hom_ext
    intro i
    fin_cases j
    · change (affineAWeylFlipAut n 1)
          ((affineA1OnAffineAAut n (AffineA1WeylGroup.w 0)) (AffineAWeylGroup.s i)) =
        (affineA1OnAffineAAut n (affineAWeylFlipAut 2 1 (AffineA1WeylGroup.w 0)))
          ((affineAWeylFlipAut n 1) (AffineAWeylGroup.s i))
      rw [affineA1OnAffineAAut_w_zero_s, affineAWeylFlipAut_s, affineAWeylFlipAut_s,
        AffineA1WeylGroup.w_eq_s 0, affineAWeylFlipAut_s, finSubFrom_one_two_zero,
        ← AffineA1WeylGroup.w_eq_s 1, affineA1OnAffineAAut_w_one_s, finSubFrom_one_finSubFrom_two]
    · change (affineAWeylFlipAut n 1)
          ((affineA1OnAffineAAut n (AffineA1WeylGroup.w 1)) (AffineAWeylGroup.s i)) =
        (affineA1OnAffineAAut n (affineAWeylFlipAut 2 1 (AffineA1WeylGroup.w 1)))
          ((affineAWeylFlipAut n 1) (AffineAWeylGroup.s i))
      rw [affineA1OnAffineAAut_w_one_s, affineAWeylFlipAut_s, affineAWeylFlipAut_s,
        AffineA1WeylGroup.w_eq_s 1, affineAWeylFlipAut_s, finSubFrom_one_two_one,
        ← AffineA1WeylGroup.w_eq_s 0, affineA1OnAffineAAut_w_zero_s, finSubFrom_one_finNeg]
  · ext x; simp
  · intro g₁ g₂ ih₁ ih₂
    apply MulEquiv.ext; intro x
    have h1 := DFunLike.congr_fun ih₁ ((affineA1OnAffineAAut n g₂) x)
    have h2 := DFunLike.congr_fun ih₂ x
    simp only [MulEquiv.trans_apply, map_mul, MulAut.mul_apply] at h1 h2 ⊢
    rw [h1, h2]

/-- The diagram-flip automorphism of $W((A_{n-1} \rtimes A_1)^{(1)})$ sending
$s_i \mapsto s_{n-i+1}$ and $w_j \mapsto w_{1-j}$. -/
def extendedAffineAnSwapAut (n : ℕ) : MulAut (AffineAnSemidirectA1Group n) :=
  SemidirectProduct.congr (affineAWeylFlipAut n 1) (affineAWeylFlipAut 2 1)
    (affineA1OnAffineAAut_flip_compat n)

/-- The $\mathbb{Z}/2\mathbb{Z}$-action on $W((A_{n-1} \rtimes A_1)^{(1)})$ sending
$s_i \mapsto s_{n-i+1}$ and $w_j \mapsto w_{1-j}$. -/
def extendedAffineAnDiagramAut (n : ℕ) :
    Multiplicative (ZMod 2) →* MulAut (AffineAnSemidirectA1Group n) where
  toFun u := if u.toAdd = 0 then 1 else extendedAffineAnSwapAut n
  map_one' := by simp
  map_mul' u v := by
    rcases mult_zmod2_cases u with rfl | rfl <;> rcases mult_zmod2_cases v with rfl | rfl
    · simp
    · simp
    · simp
    · rw [zmod2_one_mul_one]; ext x
      · exact (DFunLike.congr_fun (affineAWeylFlipHom_comp_self n 1) x.left).symm
      · exact (DFunLike.congr_fun (affineAWeylFlipHom_comp_self 2 1) x.right).symm

@[simp] theorem extendedAffineAnDiagramAut_ofAdd_one_inl (n : ℕ) (x : AffineAWeylGroup n) :
    extendedAffineAnDiagramAut n (Multiplicative.ofAdd 1) (SemidirectProduct.inl x) =
      SemidirectProduct.inl (affineAWeylFlipAut n 1 x) := by
  ext <;> simp [extendedAffineAnDiagramAut, extendedAffineAnSwapAut, SemidirectProduct.congr]

@[simp] theorem extendedAffineAnDiagramAut_ofAdd_one_inr (n : ℕ) (y : AffineA1WeylGroup) :
    extendedAffineAnDiagramAut n (Multiplicative.ofAdd 1) (SemidirectProduct.inr y) =
      SemidirectProduct.inr (affineAWeylFlipAut 2 1 y) := by
  ext <;> simp [extendedAffineAnDiagramAut, extendedAffineAnSwapAut, SemidirectProduct.congr]

/-- The extended affine Weyl group $\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)}) =
W((A_{n-1} \rtimes A_1)^{(1)}) \rtimes \langle r \rangle$. -/
abbrev ExtendedAffineAnSemidirectA1Group (n : ℕ) : Type :=
  AffineAnSemidirectA1Group n ⋊[extendedAffineAnDiagramAut n] Multiplicative (ZMod 2)

/-- At $n = 2$, the conjugation action of $W(A_1^{(1)})$ on $W(A_1^{(1)})$ is trivial. -/
theorem affineA1OnAffineAAut_two : affineA1OnAffineAAut 2 = 1 := by
  apply AffineA1WeylGroup.hom_ext; intro j
  fin_cases j
  · change affineA1OnAffineAAut 2 (AffineA1WeylGroup.w 0) = 1
    rw [affineA1OnAffineAAut_w_zero]
    apply MulEquiv.toMonoidHom_injective
    apply AffineAWeylGroup.hom_ext; intro i
    fin_cases i <;> simp [affineAWeylFlipAut, affineAWeylFlipHom]
  · change affineA1OnAffineAAut 2 (AffineA1WeylGroup.w 1) = 1
    rw [affineA1OnAffineAAut_w_one]
    apply MulEquiv.toMonoidHom_injective
    apply AffineAWeylGroup.hom_ext; intro i
    fin_cases i <;> simp [affineAWeylFlipAut, affineAWeylFlipHom, ← finNeg_eq_finSubFrom]

lemma affineAnSemidirectA1Group_two_mul (x y : AffineAnSemidirectA1Group 2) :
    ((x * y).left, (x * y).right) =
      ((x.left, x.right) : AffineA1ProdA1Group) * (y.left, y.right) := by
  rw [SemidirectProduct.mul_def]; simp [affineA1OnAffineAAut_two]

/-- At $n = 2$, $W((A_1 \rtimes A_1)^{(1)})$ is canonically isomorphic to the direct product
$W((A_1 \times A_1)^{(1)})$. -/
def affineAnSemidirectA1Group_two_mulEquiv :
    AffineAnSemidirectA1Group 2 ≃* AffineA1ProdA1Group where
  toFun x := (x.left, x.right); invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' := affineAnSemidirectA1Group_two_mul

@[simp] theorem affineAnSemidirectA1Group_two_mulEquiv_inl (x : AffineAWeylGroup 2) :
    affineAnSemidirectA1Group_two_mulEquiv (SemidirectProduct.inl x) = (x, 1) := by rfl
@[simp] theorem affineAnSemidirectA1Group_two_mulEquiv_inr (y : AffineA1WeylGroup) :
    affineAnSemidirectA1Group_two_mulEquiv (SemidirectProduct.inr y) = (1, y) := by rfl

lemma extendedAffineAn_two_compat (u : Multiplicative (ZMod 2)) :
    (extendedAffineAnDiagramAut 2 u).trans affineAnSemidirectA1Group_two_mulEquiv =
      affineAnSemidirectA1Group_two_mulEquiv.trans (affineA1ProdA1DiagramAut u) := by
  rcases mult_zmod2_cases u with rfl | rfl
  · ext x <;> rfl
  · ext x
    · simp [extendedAffineAnDiagramAut, extendedAffineAnSwapAut,
        affineAnSemidirectA1Group_two_mulEquiv, SemidirectProduct.congr]
    · rfl

/-- At $n = 2$, $\widetilde{W}((A_1 \rtimes A_1)^{(1)})$ is canonically isomorphic to
$\widetilde{W}((A_1 \times A_1)^{(1)})$. -/
def extendedAffineAnSemidirectA1Group_two_mulEquiv :
    ExtendedAffineAnSemidirectA1Group 2 ≃* ExtendedAffineA1ProdA1Group :=
  SemidirectProduct.congr affineAnSemidirectA1Group_two_mulEquiv
    (MulEquiv.refl (Multiplicative (ZMod 2))) extendedAffineAn_two_compat

end ExtendedAffineWeylGroups

section GeneratorsAndRelations

/-- Simple reflection $s_i$ (`i : Fin n`) in $\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$. -/
@[expose] def sGen {n : ℕ} (i : Fin n) : ExtendedAffineAnSemidirectA1Group n :=
  SemidirectProduct.inl (SemidirectProduct.inl (AffineAWeylGroup.s i))
/-- Simple reflection $w_j$ (`j : Fin 2`) in $\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$. -/
@[expose] def wGen {n : ℕ} (j : Fin 2) : ExtendedAffineAnSemidirectA1Group n :=
  SemidirectProduct.inl (SemidirectProduct.inr (AffineA1WeylGroup.w j))
/-- Diagram involution $r$ in $\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$. -/
@[expose] def rGen (n : ℕ) : ExtendedAffineAnSemidirectA1Group n :=
  SemidirectProduct.inr (Multiplicative.ofAdd 1)
/-- Cyclic generator $\pi = r w_1$ in $\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$. -/
def piGen (n : ℕ) : ExtendedAffineAnSemidirectA1Group n := rGen n * wGen 1
/-- Discrete time-evolution element $\hat{T}_0 = \pi^{-n}$ in
$\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$. -/
@[expose] def tHat0Gen (n : ℕ) : ExtendedAffineAnSemidirectA1Group n := (piGen n ^ n)⁻¹

/-- Auxiliary recursion defining the lattice translations $T_1, T_2, \dots$ via
$T_1 = \pi s_{n-1} \cdots s_1$ and $T_{m+2} = \pi T_{m+1} \pi^{-1}$. -/
def tGenAux {n : ℕ} (hn : 2 ≤ n) : ℕ → ExtendedAffineAnSemidirectA1Group n
  | 0 => piGen n * ((List.range (n - 1)).map (fun k ↦ sGen ⟨n - 1 - k, by omega⟩)).prod
  | m + 1 => piGen n * tGenAux hn m * (piGen n)⁻¹

/-- The lattice translation $T_{i+1}$ (`i : Fin n`) in $\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$,
defined recursively by $T_1 = \pi s_{n-1} \cdots s_1$ and $T_{k+1} = \pi T_k \pi^{-1}$. -/
def tGen {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ExtendedAffineAnSemidirectA1Group n := tGenAux hn i.1

theorem sGen_def {n : ℕ} (i : Fin n) :
    sGen i = SemidirectProduct.inl (SemidirectProduct.inl (AffineAWeylGroup.s i)) := rfl
theorem wGen_def {n : ℕ} (j : Fin 2) :
    wGen (n := n) j = SemidirectProduct.inl (SemidirectProduct.inr (AffineA1WeylGroup.w j)) := rfl
theorem rGen_def (n : ℕ) : rGen n = SemidirectProduct.inr (Multiplicative.ofAdd 1) := rfl
theorem piGen_def (n : ℕ) : piGen n = rGen n * wGen 1 := by rfl
theorem tHat0Gen_def (n : ℕ) : tHat0Gen n = (piGen n ^ n)⁻¹ := by rfl

@[simp] theorem tGen_zero {n : ℕ} (hn : 2 ≤ n) :
    tGen hn ⟨0, by omega⟩ =
      piGen n * ((List.range (n - 1)).map (fun k ↦ sGen ⟨n - 1 - k, by omega⟩)).prod := by rfl
@[simp] theorem tGen_succ {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (hk : k + 1 < n) :
    tGen hn ⟨k + 1, hk⟩ = piGen n * tGen hn ⟨k, by omega⟩ * (piGen n)⁻¹ := by rfl
theorem tGen_ofNat_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    tGen hn (0 : Fin n) =
      piGen n * ((List.range (n - 1)).map (fun k ↦ sGen ⟨n - 1 - k, by omega⟩)).prod := by
  have h0 : (0 : Fin n) = ⟨0, by omega⟩ := Fin.ext (Fin.val_zero n); rw [h0, tGen_zero]

@[simp] theorem extendedAffineAnSemidirectA1Group_two_mulEquiv_sGen (i : Fin 2) :
    extendedAffineAnSemidirectA1Group_two_mulEquiv (sGen i) = ExtendedAffineA1ProdA1Group.s i := by
  ext <;> simp [extendedAffineAnSemidirectA1Group_two_mulEquiv, SemidirectProduct.congr,
    sGen, ExtendedAffineA1ProdA1Group.s]
@[simp] theorem extendedAffineAnSemidirectA1Group_two_mulEquiv_wGen (j : Fin 2) :
    extendedAffineAnSemidirectA1Group_two_mulEquiv (wGen j) = ExtendedAffineA1ProdA1Group.w j := by
  ext <;> simp [extendedAffineAnSemidirectA1Group_two_mulEquiv, SemidirectProduct.congr,
    wGen, ExtendedAffineA1ProdA1Group.w]
@[simp] theorem extendedAffineAnSemidirectA1Group_two_mulEquiv_rGen :
    extendedAffineAnSemidirectA1Group_two_mulEquiv (rGen 2) = ExtendedAffineA1ProdA1Group.r := by
  ext <;> simp [extendedAffineAnSemidirectA1Group_two_mulEquiv, SemidirectProduct.congr,
    rGen, ExtendedAffineA1ProdA1Group.r]

@[simp] theorem sGen_mul_self {n : ℕ} (i : Fin n) : sGen i * sGen i = 1 := by
  rw [sGen, ← SemidirectProduct.inl.map_mul, ← SemidirectProduct.inl.map_mul,
    AffineAWeylGroup.s_mul_self, map_one, map_one]
@[simp] theorem sGen_sq {n : ℕ} (i : Fin n) : sGen i ^ 2 = 1 := by rw [sq, sGen_mul_self]
@[simp] theorem inv_sGen {n : ℕ} (i : Fin n) : (sGen i)⁻¹ = sGen i :=
  inv_eq_of_mul_eq_one_right (sGen_mul_self i)
theorem sGen_mul_sGen_pow {n : ℕ} (i j : Fin n) :
    (sGen i * sGen j) ^ affineACoxeterMatrix n i j = 1 := by
  rw [sGen, sGen, ← SemidirectProduct.inl.map_mul, ← SemidirectProduct.inl.map_mul, ← map_pow,
    ← map_pow, AffineAWeylGroup.s_mul_s_pow, map_one, map_one]

theorem sGen_mul_sGen_cube_of_adj {n : ℕ} (hn : n ≠ 2) {i j : Fin n} (hij : i ≠ j)
    (hadj : cycleAdj i j) : (sGen i * sGen j) ^ 3 = 1 := by
  have h := sGen_mul_sGen_pow i j
  rwa [affineACoxeterMatrix_apply, ite_eq_right hij, ite_eq_right hn, ite_eq_left hadj] at h

theorem sGen_mul_sGen_sq_of_not_adj {n : ℕ} (hn : n ≠ 2) {i j : Fin n} (hij : i ≠ j)
    (hadj : ¬ cycleAdj i j) : (sGen i * sGen j) ^ 2 = 1 := by
  have h := sGen_mul_sGen_pow i j
  rwa [affineACoxeterMatrix_apply, ite_eq_right hij, ite_eq_right hn, ite_eq_right hadj] at h

theorem commute_sGen_of_not_adj {n : ℕ} (hn : n ≠ 2) {i j : Fin n} (hij : i ≠ j)
    (hadj : ¬ cycleAdj i j) : Commute (sGen i) (sGen j) := by
  have h := sGen_mul_sGen_sq_of_not_adj hn hij hadj; rw [sq] at h
  rw [Commute, SemiconjBy, (inv_eq_of_mul_eq_one_right h).symm, mul_inv_rev, inv_sGen, inv_sGen]

@[simp] theorem wGen_mul_self {n : ℕ} (j : Fin 2) : wGen (n := n) j * wGen j = 1 := by
  rw [wGen, ← SemidirectProduct.inl.map_mul, ← SemidirectProduct.inr.map_mul,
    AffineA1WeylGroup.w_mul_self, map_one, map_one]
@[simp] theorem wGen_sq {n : ℕ} (j : Fin 2) : wGen (n := n) j ^ 2 = 1 := by rw [sq, wGen_mul_self]
@[simp] theorem inv_wGen {n : ℕ} (j : Fin 2) : (wGen (n := n) j)⁻¹ = wGen j :=
  inv_eq_of_mul_eq_one_right (wGen_mul_self j)

theorem wGen_zero_mul_wGen_one_pow_ne_one (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (wGen (n := n) 0 * wGen 1) ^ k ≠ 1 := by
  intro h
  have h1 : (SemidirectProduct.inl (SemidirectProduct.inr
      ((AffineA1WeylGroup.w 0 * AffineA1WeylGroup.w 1) ^ k)) :
      ExtendedAffineAnSemidirectA1Group n) = SemidirectProduct.inl (SemidirectProduct.inr 1) := by
    rw [wGen, wGen, ← SemidirectProduct.inl.map_mul, ← SemidirectProduct.inr.map_mul,
      ← map_pow, ← map_pow] at h
    exact h.trans (by rw [map_one, map_one])
  exact AffineA1WeylGroup.w_zero_mul_w_one_pow_ne_one hk
    (SemidirectProduct.inr_injective (SemidirectProduct.inl_injective h1))

theorem wGen_zero_mul_sGen {n : ℕ} (k : Fin n) :
    wGen 0 * sGen k = sGen (finSubFrom 2 k) * wGen 0 := by
  simp only [wGen, sGen, ← SemidirectProduct.inl.map_mul]
  apply congrArg SemidirectProduct.inl
  ext <;> simp

theorem wGen_zero_conj_sGen {n : ℕ} (k : Fin n) :
    wGen 0 * sGen k * (wGen 0)⁻¹ = sGen (finSubFrom 2 k) := by
  rw [wGen_zero_mul_sGen, mul_inv_cancel_right]
theorem wGen_one_mul_sGen {n : ℕ} (k : Fin n) :
    wGen 1 * sGen k = sGen (finNeg k) * wGen 1 := by
  simp only [wGen, sGen, ← SemidirectProduct.inl.map_mul]
  congr 1; ext <;> simp [finNeg_eq_finSubFrom]
theorem wGen_one_conj_sGen {n : ℕ} (k : Fin n) :
    wGen 1 * sGen k * (wGen 1)⁻¹ = sGen (finNeg k) := by
  rw [wGen_one_mul_sGen, mul_inv_cancel_right]

@[simp] theorem rGen_mul_self (n : ℕ) : rGen n * rGen n = 1 := by
  rw [rGen, ← SemidirectProduct.inr.map_mul, zmod2_one_mul_one, map_one]
@[simp] theorem rGen_sq (n : ℕ) : rGen n ^ 2 = 1 := by rw [sq, rGen_mul_self]
@[simp] theorem inv_rGen (n : ℕ) : (rGen n)⁻¹ = rGen n :=
  inv_eq_of_mul_eq_one_right (rGen_mul_self n)
theorem rGen_mul_sGen {n : ℕ} (i : Fin n) :
    rGen n * sGen i = sGen (finSubFrom 1 i) * rGen n := by
  simp only [rGen, sGen]; rw [SemidirectProduct.mul_def, SemidirectProduct.mul_def]; ext <;> simp
theorem rGen_conj_sGen {n : ℕ} (i : Fin n) :
    rGen n * sGen i * (rGen n)⁻¹ = sGen (finSubFrom 1 i) := by
  rw [rGen_mul_sGen, mul_inv_cancel_right]
theorem rGen_mul_wGen {n : ℕ} (j : Fin 2) :
    rGen n * wGen j = wGen (finSubFrom 1 j) * rGen n := by
  simp only [rGen, wGen]; rw [SemidirectProduct.mul_def, SemidirectProduct.mul_def]
  ext <;> simp [AffineA1WeylGroup.w_eq_s]
theorem rGen_mul_wGen_zero (n : ℕ) : rGen n * wGen 0 = wGen 1 * rGen n := rGen_mul_wGen 0
theorem rGen_mul_wGen_one (n : ℕ) : rGen n * wGen 1 = wGen 0 * rGen n := rGen_mul_wGen 1
theorem rGen_conj_wGen {n : ℕ} (j : Fin 2) :
    rGen n * wGen j * (rGen n)⁻¹ = wGen (finSubFrom 1 j) := by
  rw [rGen_mul_wGen, mul_inv_cancel_right]

/-- Cyclic shift relation $\pi s_k = s_{k+1} \pi$ (with index modulo $n$). -/
theorem piGen_mul_sGen {n : ℕ} (k : Fin n) :
    piGen n * sGen k = sGen ⟨(k.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ * piGen n := by
  have hk : k.1 < n := k.isLt
  have hidx : finSubFrom 1 (finNeg k) =
      ⟨(k.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hk)⟩ := by
    ext; simp only [finSubFrom_val, finNeg_val]
    rw [mod_eq_ite_of_lt_two_mul (show n - k.1 < 2 * n by omega)]
    split_ifs with h
    · rw [show 1 + (n - (n - k.1)) = k.1 + 1 by omega]
    · rw [show 1 + (n - (n - k.1 - n)) = 1 + n by omega, show k.1 = 0 by omega,
        Nat.add_mod_right, zero_add]
  calc
    piGen n * sGen k = rGen n * (wGen 1 * sGen k) := by rw [piGen_def, mul_assoc]
    _ = (rGen n * sGen (finNeg k)) * wGen 1 := by rw [wGen_one_mul_sGen, mul_assoc]
    _ = _ := by rw [rGen_mul_sGen, mul_assoc, hidx, ← piGen_def]

theorem piGen_conj_sGen {n : ℕ} (k : Fin n) :
    piGen n * sGen k * (piGen n)⁻¹ =
      sGen ⟨(k.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ := by
  rw [piGen_mul_sGen, mul_inv_cancel_right]

theorem piGen_pow_conj_sGen {n : ℕ} (m : ℕ) (k : Fin n) :
    piGen n ^ m * sGen k * (piGen n ^ m)⁻¹ =
      sGen ⟨(k.1 + m) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ := by
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  induction m with
  | zero => simp only [pow_zero, one_mul, inv_one, mul_one, add_zero, Nat.mod_eq_of_lt k.isLt]
  | succ m ih =>
    calc
      piGen n ^ (m + 1) * sGen k * (piGen n ^ (m + 1))⁻¹
        = piGen n * (piGen n ^ m * sGen k * (piGen n ^ m)⁻¹) * (piGen n)⁻¹ := by
          rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]
      _ = _ := by
          rw [ih, piGen_conj_sGen]; congr 1; ext
          simp only [Nat.add_mod ((k.1 + m) % n) 1 n, Nat.mod_mod, ← Nat.add_mod, add_assoc]

theorem sGen_zero_eq {n : ℕ} (hn : 2 ≤ n) :
    sGen ⟨0, by omega⟩ = (piGen n)⁻¹ * sGen ⟨1, by omega⟩ * piGen n := by
  have h := piGen_mul_sGen (⟨0, by omega⟩ : Fin n)
  have h1 : (⟨(0 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨1, by omega⟩ := by
    ext; exact Nat.mod_eq_of_lt (by omega)
  rw [h1] at h
  calc
    sGen ⟨0, by omega⟩ = (piGen n)⁻¹ * (piGen n * sGen ⟨0, by omega⟩) := by
      rw [inv_mul_cancel_left]
    _ = _ := by rw [h, mul_assoc]

theorem sGen_ofNat_zero_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    sGen (0 : Fin n) = (piGen n)⁻¹ * sGen ⟨1, by omega⟩ * piGen n := by
  have h0 : (0 : Fin n) = ⟨0, by omega⟩ := Fin.ext (Fin.val_zero n); rw [h0, sGen_zero_eq hn]

theorem piGen_sq_eq (n : ℕ) : piGen n ^ 2 = wGen 0 * wGen 1 := by
  calc
    piGen n ^ 2 = rGen n * (wGen 1 * rGen n) * wGen 1 := by
      rw [sq, piGen_def]; simp only [mul_assoc]
    _ = (rGen n * rGen n) * wGen 0 * wGen 1 := by rw [← rGen_mul_wGen_zero]; simp only [mul_assoc]
    _ = wGen 0 * wGen 1 := by rw [rGen_mul_self, one_mul]

theorem wGen_zero_eq (n : ℕ) : wGen (n := n) 0 = piGen n ^ 2 * wGen 1 := by
  rw [piGen_sq_eq, mul_assoc, wGen_mul_self, mul_one]
theorem rGen_eq (n : ℕ) : rGen n = piGen n * wGen 1 := by
  rw [piGen_def, mul_assoc, wGen_mul_self, mul_one]
theorem piGen_pow_ne_one (n : ℕ) {k : ℕ} (hk : 0 < k) : piGen n ^ k ≠ 1 := by
  intro h; have h2 : (wGen (n := n) 0 * wGen 1) ^ k = 1 := by
    rw [← piGen_sq_eq n, ← pow_mul, mul_comm 2 k, pow_mul, h, one_pow]
  exact wGen_zero_mul_wGen_one_pow_ne_one n hk h2
theorem piGen_mul_wGen_one_sq (n : ℕ) : (piGen n * wGen 1) ^ 2 = 1 := by
  rw [← rGen_eq, rGen_sq]

/-- At $n = 2$, $\pi^2$ commutes with $s_1$ (`\pi^2 s_1 = s_1 \pi^2`). -/
theorem commute_piGen_sq_sGen_one : Commute (piGen 2 ^ 2) (sGen 1) := by
  have hw0 : wGen (n := 2) 0 * sGen 1 = sGen 1 * wGen 0 := by
    simpa using wGen_zero_mul_sGen (n := 2) 1
  have hw1 : wGen (n := 2) 1 * sGen 1 = sGen 1 * wGen 1 := by
    simpa using wGen_one_mul_sGen (n := 2) 1
  unfold Commute SemiconjBy; rw [piGen_sq_eq 2, mul_assoc, hw1, ← mul_assoc, hw0, mul_assoc]

/-- At $n = 2$, $(\pi^2 w_1 s_1)^2 = (w_0 s_1)^2 = 1$ (the corrected involution corresponding to
$(w_0 s_1)^2 = 1$ in terms of $\{s_1, w_1, \pi\}$). -/
theorem piGen_sq_mul_wGen_one_mul_sGen_one_sq : (piGen 2 ^ 2 * wGen 1 * sGen 1) ^ 2 = 1 := by
  have hw0 : wGen (n := 2) 0 * sGen 1 = sGen 1 * wGen 0 := by
    simpa using wGen_zero_mul_sGen (n := 2) 1
  rw [← wGen_zero_eq 2, sq, mul_assoc (wGen 0), ← mul_assoc (sGen 1), ← hw0,
    ← mul_assoc (wGen 0), ← mul_assoc (wGen 0), wGen_mul_self, one_mul, sGen_mul_self]

/-- Counterexample in $\widetilde{W}((A_1 \rtimes A_1)^{(1)})$ to the printed relation
$(\pi^2 s_1)^2 = 1$ in Equation `\eqref{eqn:rels_s_pi_io_n=2}` of `arXiv:2304.03467v1`:
$(\pi^2 s_1)^2 = \pi^4 \neq 1$. -/
theorem erratum_rels_s_pi_io_n2_false : (piGen 2 ^ 2 * sGen 1) ^ 2 ≠ 1 := by
  have hsq : (piGen 2 ^ 2 * sGen 1) ^ 2 = piGen 2 ^ 4 := by
    rw [sq, mul_assoc (piGen 2 ^ 2), ← mul_assoc (sGen 1), ← commute_piGen_sq_sGen_one.eq,
      mul_assoc (piGen 2 ^ 2), sGen_mul_self, mul_one, ← pow_add]
  rw [hsq]; exact piGen_pow_ne_one 2 (by decide)

/-- At $n = 2$, the element $\pi s_1$ has infinite order (`(\pi s_1)^\infty = 1`). -/
theorem piGen_mul_sGen_one_pow_ne_one {k : ℕ} (hk : 0 < k) : (piGen 2 * sGen 1) ^ k ≠ 1 := by
  intro h; have h2 : (piGen 2 * sGen 1) ^ (2 * k) = 1 := by rw [pow_mul', h, one_pow]
  have hstep : (piGen 2 * sGen 1) ^ 2 = (sGen 0 * sGen 1) * (wGen 0 * wGen 1) := by
    have hs1 : (⟨((1 : Fin 2).1 + 1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 0 := rfl
    calc
      (piGen 2 * sGen 1) ^ 2 = (piGen 2 * sGen 1 * (piGen 2)⁻¹) * (piGen 2 ^ 2 * sGen 1) := by
        rw [sq, sq]; simp only [mul_assoc, inv_mul_cancel_left]
      _ = sGen 0 * (piGen 2 ^ 2 * sGen 1) := by rw [piGen_conj_sGen, hs1]
      _ = sGen 0 * (sGen 1 * piGen 2 ^ 2) := by rw [commute_piGen_sq_sGen_one.eq]
      _ = (sGen 0 * sGen 1) * (wGen 0 * wGen 1) := by rw [piGen_sq_eq 2, mul_assoc]
  have hcw : ∀ a b : Fin 2, Commute (sGen (n := 2) a) (wGen b) := by
    intro a b; fin_cases a <;> fin_cases b
    · simpa [Commute, SemiconjBy] using (wGen_zero_mul_sGen (n := 2) 0).symm
    · simpa [Commute, SemiconjBy] using (wGen_one_mul_sGen (n := 2) 0).symm
    · simpa [Commute, SemiconjBy] using (wGen_zero_mul_sGen (n := 2) 1).symm
    · simpa [Commute, SemiconjBy] using (wGen_one_mul_sGen (n := 2) 1).symm
  have hcomm : Commute (sGen (n := 2) 0 * sGen 1) (wGen 0 * wGen 1) :=
    ((hcw 0 0).mul_left (hcw 1 0)).mul_right ((hcw 0 1).mul_left (hcw 1 1))
  have hs_pow : (sGen (n := 2) 0 * sGen 1) ^ k =
      SemidirectProduct.inl (SemidirectProduct.inl
        ((AffineAWeylGroup.s 0 * AffineAWeylGroup.s 1) ^ k)) := by
    rw [sGen, sGen, ← SemidirectProduct.inl.map_mul, ← SemidirectProduct.inl.map_mul,
      ← map_pow, ← map_pow]
  have hw_pow : (wGen (n := 2) 0 * wGen 1) ^ k =
      SemidirectProduct.inl (SemidirectProduct.inr
        ((AffineA1WeylGroup.w 0 * AffineA1WeylGroup.w 1) ^ k)) := by
    rw [wGen, wGen, ← SemidirectProduct.inl.map_mul, ← SemidirectProduct.inr.map_mul,
      ← map_pow, ← map_pow]
  rw [pow_mul, hstep, hcomm.mul_pow, hs_pow, hw_pow, ← SemidirectProduct.inl.map_mul,
    ← SemidirectProduct.mk_eq_inl_mul_inr] at h2
  have h3 := SemidirectProduct.inl_injective (h2.trans (map_one _).symm)
  exact AffineA1WeylGroup.w_zero_mul_w_one_pow_ne_one hk (congrArg SemidirectProduct.right h3)

theorem tGen_two_zero : tGen (n := 2) (by omega) 0 = piGen 2 * sGen 1 := by
  have h0 : (0 : Fin 2) = ⟨0, by omega⟩ := rfl; rw [h0, tGen_zero]; simp
theorem tGen_two_one : tGen (n := 2) (by omega) 1 = piGen 2 * sGen 0 := by
  have h1 : (1 : Fin 2) = ⟨0 + 1, by omega⟩ := rfl
  have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  rw [h1, tGen_succ, h0, tGen_two_zero, mul_assoc (piGen 2), piGen_conj_sGen]; rfl

private lemma piGen_conj_prod {n : ℕ} (hn : 2 ≤ n) (l : List (Fin n)) :
    piGen n * (l.map sGen).prod * (piGen n)⁻¹ =
      (l.map fun i ↦ sGen ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩).prod := by
  induction l with
  | nil => simp
  | cons a l ihl =>
    simp only [List.map_cons, List.prod_cons]
    calc
      piGen n * (sGen a * (l.map sGen).prod) * (piGen n)⁻¹
        = (piGen n * sGen a * (piGen n)⁻¹) * (piGen n * (l.map sGen).prod * (piGen n)⁻¹) := by
          simp only [mul_assoc, inv_mul_cancel_left]
      _ = _ := by rw [piGen_conj_sGen, ihl]

private lemma tGenAux_eq_prod {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    tGenAux hn m =
      piGen n * ((List.range (n - 1)).map
        (fun k ↦ sGen ⟨(n - 1 - k + m) % n, Nat.mod_lt _ (by omega)⟩)).prod := by
  induction m with
  | zero =>
    simp only [tGenAux, add_zero]
    exact congrArg (piGen n * ·) (congrArg List.prod (List.map_congr_left fun k hk ↦ by
      rw [List.mem_range] at hk; exact congrArg sGen (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm)))
  | succ m ih =>
    rw [tGenAux, ih]
    let idxList : List (Fin n) :=
      (List.range (n - 1)).map fun k ↦ ⟨(n - 1 - k + m) % n, Nat.mod_lt _ (by omega)⟩
    have hmap1 : ((List.range (n - 1)).map
        (fun k ↦ sGen ⟨(n - 1 - k + m) % n, Nat.mod_lt _ (by omega)⟩)) = idxList.map sGen := by
      simp [idxList, List.map_map, Function.comp_def]
    calc
      piGen n * (piGen n * ((List.range (n - 1)).map
          (fun k ↦ sGen ⟨(n - 1 - k + m) % n, Nat.mod_lt _ (by omega)⟩)).prod) * (piGen n)⁻¹
        = piGen n * (piGen n * (idxList.map sGen).prod * (piGen n)⁻¹) := by
          rw [hmap1]; simp only [mul_assoc]
      _ = _ := by
          rw [piGen_conj_prod hn idxList]
          refine congrArg (piGen n * ·) (congrArg List.prod ?_)
          simp only [idxList, List.map_map]
          refine List.map_congr_left fun k _ ↦ congrArg sGen (Fin.ext ?_)
          simp only [Nat.add_mod ((n - 1 - k + m) % n) 1 n, Nat.mod_mod, ← Nat.add_mod, add_assoc]

/-- Cyclic conjugation of the lattice translations: $\pi T_i \pi^{-1} = T_{i+1}$ (with index
modulo $n$). -/
theorem piGen_conj_tGen {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    piGen n * tGen hn i * (piGen n)⁻¹ =
      tGen hn ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
  by_cases hi : i.1 + 1 < n
  · have hidx : (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨i.1 + 1, hi⟩ := by
      ext; exact Nat.mod_eq_of_lt hi
    rw [hidx, tGen_succ]
  · have hi_eq : i.1 = n - 1 := by omega
    have hidx : (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := by
      ext; simp only [hi_eq, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
    have hstep : piGen n * tGenAux hn (n - 1) * (piGen n)⁻¹ = tGenAux hn n :=
      congrArg (tGenAux hn) (Nat.sub_add_cancel (by omega : 1 ≤ n))
    rw [hidx, tGen, tGen, hi_eq, hstep, tGenAux_eq_prod hn n, tGenAux_eq_prod hn 0]
    exact congrArg (piGen n * ·) (congrArg List.prod (List.map_congr_left fun k _ ↦
      congrArg sGen (Fin.ext (by simp only [Nat.add_mod_right, add_zero]))))

/-- The elements $\{s_0, \dots, s_{n-1}, w_0, w_1, r\}$ generate all of
$\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$. -/
theorem closure_sGen_wGen_rGen (n : ℕ) :
    Subgroup.closure (Set.range (@sGen n) ∪ Set.range (@wGen n) ∪ {rGen n}) = ⊤ := by
  rw [eq_top_iff]; intro x _
  let H := Subgroup.closure (Set.range (@sGen n) ∪ Set.range (@wGen n) ∪ {rGen n})
  have hs_mem : ∀ a : AffineAWeylGroup n,
      (SemidirectProduct.inl (SemidirectProduct.inl a) : ExtendedAffineAnSemidirectA1Group n) ∈
        H := by
    intro a; have ha : a ∈ Subgroup.closure (Set.range (@AffineAWeylGroup.s n)) := by
      rw [AffineAWeylGroup.closure_range_s]; trivial
    have hmap : Subgroup.map ((SemidirectProduct.inl : AffineAnSemidirectA1Group n →*
        ExtendedAffineAnSemidirectA1Group n).comp SemidirectProduct.inl)
        (Subgroup.closure (Set.range (@AffineAWeylGroup.s n))) ≤ H := by
      rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact Subgroup.subset_closure (Or.inl (Or.inl ⟨i, rfl⟩))
    exact hmap ⟨a, ha, rfl⟩
  have hw_mem : ∀ b : AffineA1WeylGroup,
      (SemidirectProduct.inl (SemidirectProduct.inr b) : ExtendedAffineAnSemidirectA1Group n) ∈
        H := by
    intro b; have hb : b ∈ Subgroup.closure (Set.range AffineA1WeylGroup.w) := by
      rw [AffineA1WeylGroup.closure_range_w]; trivial
    have hmap : Subgroup.map ((SemidirectProduct.inl : AffineAnSemidirectA1Group n →*
        ExtendedAffineAnSemidirectA1Group n).comp SemidirectProduct.inr)
        (Subgroup.closure (Set.range AffineA1WeylGroup.w)) ≤ H := by
      rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact Subgroup.subset_closure (Or.inl (Or.inr ⟨j, rfl⟩))
    exact hmap ⟨b, hb, rfl⟩
  have hr_mem : ∀ u : Multiplicative (ZMod 2),
      (SemidirectProduct.inr u : ExtendedAffineAnSemidirectA1Group n) ∈ H := by
    intro u; rcases mult_zmod2_cases u with rfl | rfl
    · rw [map_one]; exact H.one_mem
    · exact Subgroup.subset_closure (Or.inr (Set.mem_singleton _))
  have hx : x = SemidirectProduct.inl (SemidirectProduct.inl x.left.left) *
      SemidirectProduct.inl (SemidirectProduct.inr x.left.right) *
      SemidirectProduct.inr x.right := by
    rw [← SemidirectProduct.inl.map_mul, SemidirectProduct.inl_left_mul_inr_right,
      SemidirectProduct.inl_left_mul_inr_right]
  rw [hx]; exact H.mul_mem (H.mul_mem (hs_mem _) (hw_mem _)) (hr_mem _)

/-- For `2 ≤ n`, the reduced set $\{s_1, \dots, s_{n-1}, w_1, \pi\}$ generates all of
$\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$. -/
theorem closure_reduced_gens {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.closure
      (Set.range (fun k : Fin (n - 1) ↦ sGen ⟨k.1 + 1, by omega⟩) ∪ {wGen 1, piGen n}) = ⊤ := by
  let H := Subgroup.closure
    (Set.range (fun k : Fin (n - 1) ↦ sGen ⟨k.1 + 1, by omega⟩) ∪ {wGen 1, piGen n})
  rw [eq_top_iff, ← closure_sGen_wGen_rGen n, Subgroup.closure_le]
  have hw1 : wGen (n := n) 1 ∈ H := Subgroup.subset_closure (Or.inr (Or.inl rfl))
  have hpi : piGen n ∈ H := Subgroup.subset_closure (Or.inr (Or.inr rfl))
  rintro x ((⟨i, rfl⟩ | ⟨j, rfl⟩) | rfl)
  · by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0, sGen_zero_eq hn]
      exact H.mul_mem (H.mul_mem (H.inv_mem hpi)
        (Subgroup.subset_closure (Or.inl ⟨⟨0, by omega⟩, rfl⟩))) hpi
    · have hi' : i = ⟨(i.1 - 1) + 1, by omega⟩ := by ext; dsimp; omega
      rw [hi']; exact Subgroup.subset_closure (Or.inl ⟨⟨i.1 - 1, by omega⟩, rfl⟩)
  · fin_cases j
    · change wGen 0 ∈ H; rw [wGen_zero_eq]; exact H.mul_mem (H.pow_mem hpi 2) hw1
    · exact hw1
  · rw [rGen_eq]; exact H.mul_mem hpi hw1

end GeneratorsAndRelations

end Papers.arxiv_2304_03467

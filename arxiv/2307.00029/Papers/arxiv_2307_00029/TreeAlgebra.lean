module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon J. A. Malham, "Coagulation,
   non-associative algebras and binary trees", arXiv:2307.00029 (v2),
   https://arxiv.org/abs/2307.00029. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeNonUnitalNonAssocAlgebra
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Tactic

/-!
# Planar Binary Tree Algebra, Formal Series, and Weight Character

This module formalizes the planar binary tree algebra, formal tree series, and recursive Leibniz
weight character of Section 2 and Section 3 of Simon J. A. Malham, *"Coagulation,
non-associative algebras and binary trees"*, `arXiv:2307.00029v2`, under standard Lean axioms.

Non-empty rooted planar binary trees are represented directly on Mathlib's canonical
`BinaryTree Unit` carrier (`bullet = BinaryTree.nil` of grade `0`, root-grafting `τ₁ △ τ₂` of
grade `|τ₁| + |τ₂| + 1`), linked via magma equivalence to `FreeMagma Unit` and via canonical
non-unital non-associative algebra homomorphisms to `FreeNonUnitalNonAssocAlgebra R Unit`. Formal
tree series `TreeSeries R` carry the bilinear non-associative root-grafting product, the recursive
Leibniz weight character `weightChar`, exponential tree series `expTreeSeries`, and the grade-`n`
weighted tree sums `weightedGradeSum`.

## Main declarations

* `Papers.arxiv_2307_00029.bullet`, `Papers.arxiv_2307_00029.vee`,
  `Papers.arxiv_2307_00029.treeGrade`,
  `Papers.arxiv_2307_00029.treesOfGrade_succ_eq_grafting`,
  `Papers.arxiv_2307_00029.card_treesOfGrade_eq_catalan`: planar binary tree generators,
  internal-vertex grade, exhaustive root-grafting generation, and Catalan enumeration.
* `Papers.arxiv_2307_00029.treeFreeMagmaEquiv`, `Papers.arxiv_2307_00029.evalTree`:
  equivalence with `FreeMagma Unit` and universal evaluation in any magma / non-associative
  algebra.
* `Papers.arxiv_2307_00029.TreeSeries`, `Papers.arxiv_2307_00029.basisTree`,
  `Papers.arxiv_2307_00029.freeAlgebraToTreeSeries`: formal planar binary tree series over `R`
  equipped with the non-associative root-grafting algebra structure and injective embedding of
  `FreeNonUnitalNonAssocAlgebra R Unit`.
* `Papers.arxiv_2307_00029.weightChar`,
  `Papers.arxiv_2307_00029.sum_weightChar_treesOfNumNodesEq`: recursive Leibniz weight character
  `ω(τ)` and its grade-`n` factorial sum identity `∑_{|τ|=n} ω(τ) = n!`.
* `Papers.arxiv_2307_00029.expTreeSeries`, `Papers.arxiv_2307_00029.weightedGradeSum`:
  exponential tree series expansion and weighted grade-`n` sum `𝔤_n`.

## Source correspondence

* Section 2, Grade definition (`coagtrees.tex:315-324`), Procedure `proc:grafting`
  (`coagtrees.tex:328-348`), Catalan remark (`coagtrees.tex:355-363`).
* Section 2, Definition `def:weightchar` (`coagtrees.tex:392-402`), Definition `def:expseries`
  (`coagtrees.tex:414-421`), Equation `eq:bilinear` (`coagtrees.tex:530-534`), and Equation
  `eq:gndef` (`coagtrees.tex:544-546`).
* Section 3, Weight factorial sum identity (`coagtrees.tex:776-784`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_00029

open scoped BinaryTree

/-! ### Planar binary trees, grade, root-grafting, and free magma correspondence -/

/-- The grade-`0` planar binary tree `•` consisting of a single free end and zero internal
vertices. -/
def bullet : BinaryTree Unit := .nil

/-- The grade-`1` planar binary tree `∨ = • △ •` with one internal vertex and two free ends. -/
def vee : BinaryTree Unit := bullet △ bullet

/-- The grade `|τ|` of a rooted planar binary tree `τ`, defined as its number of internal
branching vertices. -/
def treeGrade (τ : BinaryTree Unit) : ℕ := τ.numNodes

theorem bullet_def : bullet = .nil := rfl

theorem vee_def : vee = bullet △ bullet := rfl

theorem treeGrade_def (τ : BinaryTree Unit) : treeGrade τ = τ.numNodes := rfl

@[simp]
theorem numNodes_bullet : bullet.numNodes = 0 := rfl

@[simp]
theorem numNodes_vee : vee.numNodes = 1 := rfl

@[simp]
theorem numLeaves_bullet : bullet.numLeaves = 1 := rfl

@[simp]
theorem numLeaves_vee : vee.numLeaves = 2 := rfl

@[simp]
theorem treeGrade_nil : treeGrade .nil = 0 := rfl

@[simp]
theorem treeGrade_bullet : treeGrade bullet = 0 := rfl

@[simp]
theorem treeGrade_node (τ₁ τ₂ : BinaryTree Unit) :
    treeGrade (.node () τ₁ τ₂) = treeGrade τ₁ + treeGrade τ₂ + 1 := rfl

@[simp]
theorem treeGrade_vee : treeGrade vee = 1 := rfl

/-- Every planar binary tree of grade `n` has `n + 1` free ends (leaves). -/
theorem numLeaves_eq_treeGrade_succ (τ : BinaryTree Unit) :
    τ.numLeaves = treeGrade τ + 1 :=
  τ.numLeaves_eq_numNodes_succ

/-- Root-grafting pairs `(τ₁, τ₂)` with `|τ₁| + |τ₂| = n` exhaustively generates all planar
binary trees of grade `n + 1`. -/
theorem treesOfGrade_succ_eq_grafting (n : ℕ) :
    BinaryTree.treesOfNumNodesEq (n + 1) =
      (Finset.antidiagonal n).biUnion fun ij ↦
        BinaryTree.pairwiseNode (BinaryTree.treesOfNumNodesEq ij.1)
          (BinaryTree.treesOfNumNodesEq ij.2) :=
  BinaryTree.treesOfNumNodesEq_succ n

/-- Summing a function over planar binary trees of grade `n + 1` decomposes uniquely over
order-compatible root-grafted pairs `(τ₁, τ₂)` with `|τ₁| + |τ₂| = n`. -/
theorem sum_treesOfNumNodesEq_succ {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : BinaryTree Unit → M) :
    ∑ τ ∈ BinaryTree.treesOfNumNodesEq (n + 1), f τ =
      ∑ ij ∈ Finset.antidiagonal n,
        ∑ τ₁ ∈ BinaryTree.treesOfNumNodesEq ij.1,
          ∑ τ₂ ∈ BinaryTree.treesOfNumNodesEq ij.2, f (τ₁ △ τ₂) := by
  rw [BinaryTree.treesOfNumNodesEq_succ, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    rw [Finset.sum_map, Finset.sum_product]
    rfl
  · simp_rw [Set.PairwiseDisjoint, Set.Pairwise, Finset.disjoint_left]
    aesop

/-- The number of rooted planar binary trees of grade `n` equals the `n`-th Catalan number,
satisfying `(n + 1) * catalan n = (2 * n).choose n`. -/
theorem card_treesOfGrade_eq_catalan (n : ℕ) :
    (BinaryTree.treesOfNumNodesEq n).card = catalan n ∧
      (n + 1) * catalan n = (2 * n).choose n :=
  ⟨BinaryTree.treesOfNumNodesEq_card_eq_catalan n, succ_mul_catalan_eq_centralBinom n⟩

/-- Canonical bijection from non-empty rooted planar binary trees `BinaryTree Unit` to the free
magma on one generator `FreeMagma Unit`. -/
def treeToFreeMagma : BinaryTree Unit → FreeMagma Unit
  | .nil => .of ()
  | .node () τ₁ τ₂ => treeToFreeMagma τ₁ * treeToFreeMagma τ₂

/-- Inverse bijection from `FreeMagma Unit` to `BinaryTree Unit`. -/
def freeMagmaToTree : FreeMagma Unit → BinaryTree Unit
  | .of () => .nil
  | .mul x y => freeMagmaToTree x △ freeMagmaToTree y

@[simp]
theorem treeToFreeMagma_bullet : treeToFreeMagma bullet = .of () := rfl

@[simp]
theorem treeToFreeMagma_node (τ₁ τ₂ : BinaryTree Unit) :
    treeToFreeMagma (τ₁ △ τ₂) = treeToFreeMagma τ₁ * treeToFreeMagma τ₂ := rfl

@[simp]
theorem freeMagmaToTree_of (u : Unit) : freeMagmaToTree (.of u) = bullet := rfl

@[simp]
theorem freeMagmaToTree_mul (x y : FreeMagma Unit) :
    freeMagmaToTree (x * y) = freeMagmaToTree x △ freeMagmaToTree y := rfl

/-- Equivalence between `BinaryTree Unit` and `FreeMagma Unit` intertwining root-grafting with
magma multiplication. -/
def treeFreeMagmaEquiv : BinaryTree Unit ≃ FreeMagma Unit where
  toFun := treeToFreeMagma
  invFun := freeMagmaToTree
  left_inv τ := by
    induction τ with
    | nil => rfl
    | node u l r ihl ihr =>
      cases u
      simp [treeToFreeMagma, ihl, ihr]
  right_inv x := by
    induction x using FreeMagma.recOnMul with
    | ih1 u => cases u; rfl
    | ih2 x y ihx ihy =>
      rw [freeMagmaToTree_mul, treeToFreeMagma_node, ihx, ihy]

@[simp]
theorem treeFreeMagmaEquiv_apply (τ : BinaryTree Unit) :
    treeFreeMagmaEquiv τ = treeToFreeMagma τ := rfl

@[simp]
theorem treeFreeMagmaEquiv_symm_apply (x : FreeMagma Unit) :
    treeFreeMagmaEquiv.symm x = freeMagmaToTree x := rfl

/-- Evaluation `ξ(τ)` of a planar binary tree `τ` on an element `ξ` of a magma `(A, mul)`. -/
def evalTree {A : Type*} (mul : A → A → A) (ξ : A) : BinaryTree Unit → A
  | .nil => ξ
  | .node () τ₁ τ₂ => mul (evalTree mul ξ τ₁) (evalTree mul ξ τ₂)

@[simp]
theorem evalTree_nil {A : Type*} (mul : A → A → A) (ξ : A) :
    evalTree mul ξ .nil = ξ := rfl

@[simp]
theorem evalTree_bullet {A : Type*} (mul : A → A → A) (ξ : A) :
    evalTree mul ξ bullet = ξ := rfl

@[simp]
theorem evalTree_node {A : Type*} (mul : A → A → A) (ξ : A) (τ₁ τ₂ : BinaryTree Unit) :
    evalTree mul ξ (.node () τ₁ τ₂) = mul (evalTree mul ξ τ₁) (evalTree mul ξ τ₂) := rfl

@[simp]
theorem evalTree_vee {A : Type*} (mul : A → A → A) (ξ : A) :
    evalTree mul ξ vee = mul ξ ξ := rfl

/-- In any non-unital non-associative `R`-algebra `A`, the universal algebra homomorphism out of
`FreeNonUnitalNonAssocAlgebra R Unit` generated by `ξ : A` evaluates the basis element of `τ` to
`evalTree (· * ·) ξ τ`. -/
theorem freeAlgebraLift_eq_evalTree {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (ξ : A) (τ : BinaryTree Unit) :
    FreeNonUnitalNonAssocAlgebra.lift R (fun _ : Unit ↦ ξ)
      (MonoidAlgebra.ofMagma R (FreeMagma Unit) (treeToFreeMagma τ)) =
      evalTree (· * ·) ξ τ := by
  induction τ with
  | nil =>
    exact FreeNonUnitalNonAssocAlgebra.lift_of_apply R (fun _ : Unit ↦ ξ) ()
  | node u l r ihl ihr =>
    cases u
    rw [show BinaryTree.node () l r = l △ r from rfl, treeToFreeMagma_node, map_mul, map_mul,
      ihl, ihr, evalTree_node]

/-! ### Formal planar binary tree series and the root-grafting algebra -/

/-- Formal series over non-empty rooted planar binary trees `BinaryTree Unit` with coefficients in
`R`, endowed with the bilinear root-grafting multiplication. -/
@[ext]
structure TreeSeries (R : Type*) where
  /-- The scalar coefficient attached to a planar binary tree `τ`. -/
  coeff : BinaryTree Unit → R

namespace TreeSeries

section AddModule

variable {R S : Type*}

instance [Zero R] : Zero (TreeSeries R) := ⟨⟨0⟩⟩
instance [Add R] : Add (TreeSeries R) := ⟨fun f g ↦ ⟨f.coeff + g.coeff⟩⟩
instance [Neg R] : Neg (TreeSeries R) := ⟨fun f ↦ ⟨-f.coeff⟩⟩
instance [Sub R] : Sub (TreeSeries R) := ⟨fun f g ↦ ⟨f.coeff - g.coeff⟩⟩
instance [SMul S R] : SMul S (TreeSeries R) := ⟨fun c f ↦ ⟨c • f.coeff⟩⟩

@[simp] theorem coeff_zero [Zero R] (τ : BinaryTree Unit) : (0 : TreeSeries R).coeff τ = 0 := rfl
@[simp] theorem coeff_add [Add R] (f g : TreeSeries R) (τ : BinaryTree Unit) :
    (f + g).coeff τ = f.coeff τ + g.coeff τ := rfl
@[simp] theorem coeff_neg [Neg R] (f : TreeSeries R) (τ : BinaryTree Unit) :
    (-f).coeff τ = -f.coeff τ := rfl
@[simp] theorem coeff_sub [Sub R] (f g : TreeSeries R) (τ : BinaryTree Unit) :
    (f - g).coeff τ = f.coeff τ - g.coeff τ := rfl
@[simp] theorem coeff_smul [SMul S R] (c : S) (f : TreeSeries R) (τ : BinaryTree Unit) :
    (c • f).coeff τ = c • f.coeff τ := rfl

instance [AddCommMonoid R] : AddCommMonoid (TreeSeries R) where
  add_assoc a b c := by ext τ; exact add_assoc _ _ _
  zero_add a := by ext τ; exact zero_add _
  add_zero a := by ext τ; exact add_zero _
  add_comm a b := by ext τ; exact add_comm _ _
  nsmul n a := ⟨n • a.coeff⟩
  nsmul_zero a := by ext τ; simp
  nsmul_succ n a := by ext τ; exact AddMonoid.nsmul_succ n (a.coeff τ)

instance [AddCommGroup R] : AddCommGroup (TreeSeries R) where
  sub_eq_add_neg a b := by ext τ; exact sub_eq_add_neg _ _
  zsmul n a := ⟨n • a.coeff⟩
  zsmul_zero' a := by ext τ; simp
  zsmul_succ' n a := by ext τ; exact SubNegMonoid.zsmul_succ' n (a.coeff τ)
  zsmul_neg' n a := by ext τ; exact SubNegMonoid.zsmul_neg' n (a.coeff τ)
  neg_add_cancel a := by ext τ; exact neg_add_cancel _

@[simp]
theorem coeff_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι) (f : ι → TreeSeries R)
    (τ : BinaryTree Unit) :
    (∑ i ∈ s, f i).coeff τ = ∑ i ∈ s, (f i).coeff τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance [Semiring S] [AddCommMonoid R] [Module S R] : Module S (TreeSeries R) where
  one_smul a := by ext τ; exact one_smul S _
  mul_smul c d a := by ext τ; exact mul_smul c d _
  smul_zero c := by ext τ; exact smul_zero c
  smul_add c a b := by ext τ; exact smul_add c _ _
  add_smul c d a := by ext τ; exact add_smul c d _
  zero_smul a := by ext τ; exact zero_smul S _

/-- Root-grafting multiplication on formal tree series: the grade-`0` coefficient vanishes and the
coefficient at `τ₁ △ τ₂` is `f(τ₁) * g(τ₂)`. -/
def graftMul [Zero R] [Mul R] (f g : TreeSeries R) : TreeSeries R where
  coeff
    | .nil => 0
    | .node () τ₁ τ₂ => f.coeff τ₁ * g.coeff τ₂

instance [Zero R] [Mul R] : Mul (TreeSeries R) := ⟨graftMul⟩

@[simp]
theorem coeff_mul_nil [Zero R] [Mul R] (f g : TreeSeries R) :
    (f * g).coeff .nil = 0 := rfl

@[simp]
theorem coeff_mul_bullet [Zero R] [Mul R] (f g : TreeSeries R) :
    (f * g).coeff bullet = 0 := rfl

@[simp]
theorem coeff_mul_node [Zero R] [Mul R] (f g : TreeSeries R) (τ₁ τ₂ : BinaryTree Unit) :
    (f * g).coeff (.node () τ₁ τ₂) = f.coeff τ₁ * g.coeff τ₂ := rfl

instance [Semiring R] : NonUnitalNonAssocSemiring (TreeSeries R) where
  left_distrib a b c := by
    ext τ; cases τ with
    | nil => simp
    | node u l r => cases u; simp [mul_add]
  right_distrib a b c := by
    ext τ; cases τ with
    | nil => simp
    | node u l r => cases u; simp [add_mul]
  zero_mul a := by
    ext τ; cases τ with
    | nil => simp
    | node u l r => cases u; simp
  mul_zero a := by
    ext τ; cases τ with
    | nil => simp
    | node u l r => cases u; simp

instance [Ring R] : NonUnitalNonAssocRing (TreeSeries R) where
  __ := (inferInstance : AddCommGroup (TreeSeries R))
  __ := (inferInstance : NonUnitalNonAssocSemiring (TreeSeries R))

instance [CommSemiring R] : IsScalarTower R (TreeSeries R) (TreeSeries R) where
  smul_assoc c f g := by
    ext τ; cases τ with
    | nil => simp
    | node u l r => cases u; simp [mul_assoc]

instance [CommSemiring R] : SMulCommClass R (TreeSeries R) (TreeSeries R) where
  smul_comm c f g := by
    ext τ; cases τ with
    | nil => simp
    | node u l r => cases u; simp [mul_left_comm]

/-- Coordinate projection `f ↦ f.coeff τ` as an `R`-linear form on `TreeSeries R`. -/
def coeffLM (R : Type*) [Semiring R] (τ : BinaryTree Unit) : TreeSeries R →ₗ[R] R where
  toFun f := f.coeff τ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coeffLM_apply [Semiring R] (τ : BinaryTree Unit) (f : TreeSeries R) :
    coeffLM R τ f = f.coeff τ := rfl

end AddModule

end TreeSeries

/-- Basis formal tree series corresponding to a single planar binary tree `τ`. -/
def basisTree (R : Type*) [Semiring R] (τ : BinaryTree Unit) : TreeSeries R where
  coeff σ := if σ = τ then 1 else 0

theorem basisTree_def (R : Type*) [Semiring R] (τ : BinaryTree Unit) :
    basisTree R τ = ⟨fun σ ↦ if σ = τ then 1 else 0⟩ := rfl

@[simp]
theorem coeff_basisTree (R : Type*) [Semiring R] (τ σ : BinaryTree Unit) :
    (basisTree R τ).coeff σ = if σ = τ then 1 else 0 := rfl

theorem coeff_basisTree_self (R : Type*) [Semiring R] (τ : BinaryTree Unit) :
    (basisTree R τ).coeff τ = 1 := by simp

/-- Root-grafting two basis trees in `TreeSeries R` yields the basis element of `τ₁ △ τ₂`. -/
@[simp]
theorem basisTree_mul_basisTree (R : Type*) [Semiring R] (τ₁ τ₂ : BinaryTree Unit) :
    basisTree R τ₁ * basisTree R τ₂ = basisTree R (τ₁ △ τ₂) := by
  ext σ
  cases σ with
  | nil => simp
  | node u l r =>
    cases u
    simp only [TreeSeries.coeff_mul_node, coeff_basisTree, BinaryTree.node.injEq, true_and]
    split_ifs <;> simp_all

/-- Left additivity of root-grafting on basis trees. -/
theorem graft_add_left (R : Type*) [Semiring R] (τ₁ τ₂ τ₃ : BinaryTree Unit) :
    (basisTree R τ₁ + basisTree R τ₂) * basisTree R τ₃ =
      basisTree R (τ₁ △ τ₃) + basisTree R (τ₂ △ τ₃) := by
  rw [add_mul, basisTree_mul_basisTree, basisTree_mul_basisTree]

/-- Root-grafting on `TreeSeries ℝ` is genuinely non-associative. -/
theorem basisTree_mul_not_assoc :
    (basisTree ℝ bullet * basisTree ℝ bullet) * basisTree ℝ bullet ≠
      basisTree ℝ bullet * (basisTree ℝ bullet * basisTree ℝ bullet) := by
  intro h
  have h1 := congrArg (fun f ↦ f.coeff (vee △ bullet)) h
  simp [vee, bullet] at h1

/-- Root-grafting on `TreeSeries ℝ` is genuinely non-commutative. -/
theorem basisTree_mul_not_comm :
    basisTree ℝ bullet * basisTree ℝ vee ≠ basisTree ℝ vee * basisTree ℝ bullet := by
  intro h
  have h1 := congrArg (fun f ↦ f.coeff (bullet △ vee)) h
  simp [vee, bullet] at h1

/-- Canonical non-unital non-associative algebra embedding from
`FreeNonUnitalNonAssocAlgebra R Unit` into formal planar binary tree series `TreeSeries R`. -/
noncomputable def freeAlgebraToTreeSeries (R : Type*) [CommSemiring R] :
    FreeNonUnitalNonAssocAlgebra R Unit →ₙₐ[R] TreeSeries R :=
  FreeNonUnitalNonAssocAlgebra.lift R (fun _ : Unit ↦ basisTree R bullet)

theorem freeAlgebraToTreeSeries_ofMagma (R : Type*) [CommSemiring R] (τ : BinaryTree Unit) :
    freeAlgebraToTreeSeries R (MonoidAlgebra.ofMagma R (FreeMagma Unit) (treeToFreeMagma τ)) =
      basisTree R τ := by
  rw [freeAlgebraToTreeSeries, freeAlgebraLift_eq_evalTree]
  induction τ with
  | nil => rfl
  | node u l r ihl ihr =>
    cases u
    rw [evalTree_node, ihl, ihr, basisTree_mul_basisTree]

/-- The canonical homomorphism `freeAlgebraToTreeSeries R` is injective: finite planar binary tree
combinations embed faithfully into `TreeSeries R`. -/
theorem freeAlgebraToTreeSeries_injective (R : Type*) [CommRing R] :
    Function.Injective (freeAlgebraToTreeSeries R) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext m
  have hcoeff : ∀ y : FreeNonUnitalNonAssocAlgebra R Unit,
      (freeAlgebraToTreeSeries R y).coeff (freeMagmaToTree m) = y.coeff m := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b iha ihb => simp [iha, ihb]
    | single m' r =>
      have hsingle : (MonoidAlgebra.single m' r : FreeNonUnitalNonAssocAlgebra R Unit) =
          r • MonoidAlgebra.ofMagma R (FreeMagma Unit) m' := by
        simp [MonoidAlgebra.ofMagma]
      conv_lhs =>
        rw [hsingle, map_smul, show m' = treeToFreeMagma (freeMagmaToTree m') from
          (treeFreeMagmaEquiv.right_inv m').symm, freeAlgebraToTreeSeries_ofMagma]
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp only [TreeSeries.coeff_smul, coeff_basisTree, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hm : m' = m
      · subst hm; simp
      · have hne : freeMagmaToTree m ≠ freeMagmaToTree m' := by
          intro hEq
          exact hm (treeFreeMagmaEquiv.symm.injective hEq.symm)
        simp [hm, hne]
  rw [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, ← hcoeff x, hx,
    TreeSeries.coeff_zero]

/-! ### Weight character and exponential tree series -/

/-- Recursive Leibniz weight character `ω(τ)` of a planar binary tree `τ`, defined by `ω(•) = 1`
and `ω(τ₁ △ τ₂) = (|τ₁| + |τ₂|).choose |τ₁| * ω(τ₁) * ω(τ₂)`. -/
def weightChar : BinaryTree Unit → ℕ
  | .nil => 1
  | .node () τ₁ τ₂ =>
    (τ₁.numNodes + τ₂.numNodes).choose τ₁.numNodes * weightChar τ₁ * weightChar τ₂

theorem weightChar_def (τ : BinaryTree Unit) :
    weightChar τ =
      match τ with
      | .nil => 1
      | .node () τ₁ τ₂ =>
        (τ₁.numNodes + τ₂.numNodes).choose τ₁.numNodes * weightChar τ₁ * weightChar τ₂ := by
  cases τ <;> rfl

@[simp]
theorem weightChar_nil : weightChar .nil = 1 := rfl

@[simp]
theorem weightChar_bullet : weightChar bullet = 1 := rfl

@[simp]
theorem weightChar_node (τ₁ τ₂ : BinaryTree Unit) :
    weightChar (.node () τ₁ τ₂) =
      (τ₁.numNodes + τ₂.numNodes).choose τ₁.numNodes * weightChar τ₁ * weightChar τ₂ := rfl

@[simp]
theorem weightChar_vee : weightChar vee = 1 := by decide

theorem weightChar_grade_two_right : weightChar (bullet △ vee) = 1 := by decide
theorem weightChar_grade_two_left : weightChar (vee △ bullet) = 1 := by decide
theorem weightChar_vee_graft_vee : weightChar (vee △ vee) = 2 := by decide

/-- The weight character `ω(τ)` is strictly positive for every planar binary tree `τ`. -/
theorem weightChar_pos (τ : BinaryTree Unit) : 0 < weightChar τ := by
  induction τ with
  | nil => exact Nat.zero_lt_one
  | node u l r ihl ihr =>
    cases u
    rw [weightChar_node]
    exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (Nat.le_add_right _ _)) ihl) ihr

/-- Linear extension of the weight character `ω` to `ℚ`-linear combinations of planar binary
trees. -/
noncomputable def weightCharRatLinear : FreeNonUnitalNonAssocAlgebra ℚ Unit →ₗ[ℚ] ℚ where
  toFun x := x.coeff.sum fun m r ↦ r * (weightChar (freeMagmaToTree m) : ℚ)
  map_add' x y := by
    rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro _; exact zero_mul _
    · intro _ _ _; exact add_mul _ _ _
  map_smul' c x := by
    rw [MonoidAlgebra.coeff_smul, RingHom.id_apply, smul_eq_mul, Finsupp.sum_smul_index]
    · rw [Finsupp.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [mul_assoc]
    · intro _; exact zero_mul _

/-- Sum of `ω(τ)` over all planar binary trees of grade `n` equals `n!`. -/
theorem sum_weightChar_treesOfNumNodesEq (n : ℕ) :
    ∑ τ ∈ BinaryTree.treesOfNumNodesEq n, weightChar τ = n.factorial := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [BinaryTree.treesOfNumNodesEq_zero]
    | succ m =>
      rw [sum_treesOfNumNodesEq_succ]
      have hterm : ∀ ij ∈ Finset.antidiagonal m,
          ∑ τ₁ ∈ BinaryTree.treesOfNumNodesEq ij.1,
            ∑ τ₂ ∈ BinaryTree.treesOfNumNodesEq ij.2, weightChar (τ₁ △ τ₂) = m.factorial := by
        intro ij hij
        have hmem := Finset.mem_antidiagonal.mp hij
        have hchoose : ∀ x ∈ BinaryTree.treesOfNumNodesEq ij.1,
            ∀ y ∈ BinaryTree.treesOfNumNodesEq ij.2,
            weightChar (x △ y) = m.choose ij.1 * weightChar x * weightChar y := by
          intro x hx y hy
          rw [BinaryTree.mem_treesOfNumNodesEq] at hx hy
          simp [weightChar_node, hx, hy, hmem]
        have hsum :
            ∑ x ∈ BinaryTree.treesOfNumNodesEq ij.1,
              ∑ y ∈ BinaryTree.treesOfNumNodesEq ij.2, weightChar (x △ y) =
              m.choose ij.1 *
                (∑ x ∈ BinaryTree.treesOfNumNodesEq ij.1, weightChar x) *
                (∑ y ∈ BinaryTree.treesOfNumNodesEq ij.2, weightChar y) := by
          trans ∑ x ∈ BinaryTree.treesOfNumNodesEq ij.1,
              ∑ y ∈ BinaryTree.treesOfNumNodesEq ij.2,
                m.choose ij.1 * weightChar x * weightChar y
          · refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
            exact hchoose x hx y hy
          · simp_rw [mul_assoc, ← Finset.mul_sum]
            rw [← Finset.sum_mul]
        rw [hsum, ih ij.1 (by omega), ih ij.2 (by omega)]
        have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le.intro hmem)
        have hsub : m - ij.1 = ij.2 := by omega
        rw [hsub] at hc
        exact hc
      rw [Finset.sum_congr rfl hterm,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun _ _ ↦ m.factorial),
        Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.factorial_succ]

/-- Exponential tree series `∑_τ (ω(τ) / |τ|!) f̂_τ • τ` associated with tree coefficients
`fHat : BinaryTree Unit → ℝ`. -/
noncomputable def expTreeSeries (fHat : BinaryTree Unit → ℝ) : TreeSeries ℝ where
  coeff τ := (weightChar τ : ℝ) / (τ.numNodes.factorial : ℝ) * fHat τ

theorem expTreeSeries_def (fHat : BinaryTree Unit → ℝ) :
    expTreeSeries fHat =
      ⟨fun τ ↦ (weightChar τ : ℝ) / (τ.numNodes.factorial : ℝ) * fHat τ⟩ := rfl

@[simp]
theorem coeff_expTreeSeries (fHat : BinaryTree Unit → ℝ) (τ : BinaryTree Unit) :
    (expTreeSeries fHat).coeff τ =
      (weightChar τ : ℝ) / (τ.numNodes.factorial : ℝ) * fHat τ := rfl

/-- Weighted sum `𝔤_n = ∑_{|τ|=n} ω(τ) • τ` of all planar binary trees of grade `n`. -/
def weightedGradeSum (n : ℕ) : TreeSeries ℝ :=
  ∑ τ ∈ BinaryTree.treesOfNumNodesEq n, (weightChar τ : ℝ) • basisTree ℝ τ

theorem weightedGradeSum_def (n : ℕ) :
    weightedGradeSum n =
      ∑ τ ∈ BinaryTree.treesOfNumNodesEq n, (weightChar τ : ℝ) • basisTree ℝ τ := rfl

@[simp]
theorem coeff_weightedGradeSum (n : ℕ) (τ : BinaryTree Unit) :
    (weightedGradeSum n).coeff τ = if τ.numNodes = n then (weightChar τ : ℝ) else 0 := by
  rw [weightedGradeSum_def, TreeSeries.coeff_sum]
  simp only [TreeSeries.coeff_smul, coeff_basisTree, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · have hmem : τ ∈ BinaryTree.treesOfNumNodesEq n := BinaryTree.mem_treesOfNumNodesEq.mpr h
    rw [Finset.sum_eq_single τ]
    · simp
    · intro σ _ hστ
      exact ite_eq_right_iff.mpr fun hEq ↦ absurd hEq.symm hστ
    · intro hnot; exact absurd hmem hnot
  · refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    rw [BinaryTree.mem_treesOfNumNodesEq] at hσ
    exact ite_eq_right_iff.mpr fun hEq ↦ absurd (hEq ▸ hσ) h

@[simp]
theorem weightedGradeSum_zero : weightedGradeSum 0 = basisTree ℝ bullet := by
  ext τ
  rw [coeff_weightedGradeSum, coeff_basisTree]
  cases τ with
  | nil => simp [bullet]
  | node u l r => simp [bullet]

end Papers.arxiv_2307_00029

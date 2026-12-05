module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. V. Dedania, J. G. Patel, "Uniqueness of
   Norm and Faithfulness of some Product Banach Algebras", arXiv:2301.03948 (v1),
   https://arxiv.org/abs/2301.03948v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03948.Foundations
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.RingTheory.Jacobson.NonUnital
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Null Product Algebras, Infinitude of Norms, Codimension of $\mathcal{A}^2$, and Examples

This module formalizes Section 2.4 (the null product algebra $\mathcal{A} \times_0 \mathbb{C}$,
its Jacobson radical, the infinitude of inequivalent algebra norms and complete algebra norms when
$\mathcal{A} / \mathcal{A}^2$ is infinite-dimensional, and the finite-codimension and
$\mathcal{A}^2 = \mathcal{A}$ consequences under uniqueness of norm) and Section 3 (Examples 3.1,
3.2, and 3.3) of H. V. Dedania and J. G. Patel (`arXiv:2301.03948v1`).

## Main declarations

- `Papers.arxiv_2301_03948.NullProd`: the null product algebra $\mathcal{A} \times_0 \mathbb{C}$
  with multiplication $(a, \alpha)(b, \beta) = (ab, 0)$, its $\ell^1$-type algebra norm
  `NullProd.normOne`, its scalar ideal `NullProd.scalarIdeal`, and the quotient algebra
  isomorphism `NullProd.quotientScalarIdealAlgEquiv`.
- `Papers.arxiv_2301_03948.mem_nonUnitalJacobson_nullProd_iff`,
  `Papers.arxiv_2301_03948.nonUnitalJacobson_nullProd_eq_scalarIdeal_iff`, and
  `Papers.arxiv_2301_03948.strictlyUpperTri2_jacobson_ne_scalarIdeal`: characterization of
  `TauCeti.nonUnitalJacobson ℂ (NullProd A)` and counterexample to
  $\mathrm{rad}(\mathcal{A} \times_0 \mathbb{C}) = \{0\} \times \mathbb{C}$ for general normed
  algebras.
- `Papers.arxiv_2301_03948.algSquare`: the linear span $\mathcal{A}^2$ of products in
  $\mathcal{A}$.
- `Papers.arxiv_2301_03948.infinite_algebraNormClasses_nullProd_of_not_finiteDimensional_quotient`
  and `Papers.arxiv_2301_03948.infinite_completeAlgebraNormClasses_nullProd_of_nonempty`:
  infinitude of algebra norm classes and complete algebra norm classes on
  $\mathcal{A} \times_0 \mathbb{C}$ when $\mathcal{A} / \mathcal{A}^2$ is infinite-dimensional.
- `Papers.arxiv_2301_03948.hasUniqueAlgebraNorm_nullProd_of_unique`,
  `Papers.arxiv_2301_03948.finiteDimensional_quotient_algSquare_of_unique`,
  `Papers.arxiv_2301_03948.algSquare_eq_top_of_unique_of_dense`: uniqueness of norm on
  $\mathcal{A} \times_0 \mathbb{C}$, finite codimension of $\mathcal{A}^2$, and
  $\mathcal{A}^2 = \mathcal{A}$ when $\mathcal{A}^2$ is dense and $\mathcal{A}$ has a unique
  algebra norm and at least one complete algebra norm.
- `Papers.arxiv_2301_03948.topRowRightIdeal`,
  `Papers.arxiv_2301_03948.topRowRightIdeal_eq_span`,
  `Papers.arxiv_2301_03948.not_isFaithfulOver_topRowRightIdeal`,
  `Papers.arxiv_2301_03948.LpSeqAlg`,
  `Papers.arxiv_2301_03948.exists_two_ne_algebraNormClasses_lpSeqAlg`,
  `Papers.arxiv_2301_03948.completeAlgebraNormClasses_lpSeqAlg_eq_singleton`,
  `Papers.arxiv_2301_03948.mem_algSquare_lpSeqAlg_iff`,
  `Papers.arxiv_2301_03948.dense_algSquare_lpSeqAlg`,
  `Papers.arxiv_2301_03948.algSquare_lpSeqAlg_ne_top`, and
  `Papers.arxiv_2301_03948.isFaithfulAlgebra_ideal_of_comm_semisimple`: formalizations of
  Examples 3.1, 3.2, and 3.3.

## Source correspondence

- `Article_JGP_.tex`, Definition 2.16 (,
  lines 171–173): `NullProd`, `NullProd.normOne`, `NullProd.scalarIdeal`,
  `mem_nonUnitalJacobson_nullProd_iff`, `strictlyUpperTri2_jacobson_ne_scalarIdeal`.
- `Article_JGP_.tex`, Theorem 2.17
  (, lines 177–201): `algSquare`,
  `infinite_algebraNormClasses_nullProd_of_not_finiteDimensional_quotient`,
  `infinite_completeAlgebraNormClasses_nullProd_of_nonempty`.
- `Article_JGP_.tex`, Corollary 2.18 (, lines 205–218):
  `hasUniqueAlgebraNorm_nullProd_of_unique`, `finiteDimensional_quotient_algSquare_of_unique`,
  `algSquare_eq_top_of_unique_of_dense`, `algSquare_eq_top_of_unique_of_dense_of_completeSpace`.
- `Article_JGP_.tex`, Examples 3.1, 3.2, 3.3 (lines 222–238):
  `topRowRightIdeal_eq_span`, `not_isFaithfulOver_topRowRightIdeal`,
  `not_hasUniqueAlgebraNorm_lpSeqAlg`, `exists_two_ne_algebraNormClasses_lpSeqAlg`,
  `completeAlgebraNormClasses_lpSeqAlg_eq_singleton`, `mem_algSquare_lpSeqAlg_iff`,
  `dense_algSquare_lpSeqAlg`, `algSquare_lpSeqAlg_ne_top`,
  `isFaithfulAlgebra_ideal_of_comm_semisimple`.

## Formalization notes

- Definition 2.16 (, lines 171–173 of `Article_JGP_.tex` in `arXiv:2301.03948v1`)
  asserts that $\mathrm{rad}(\mathcal{A} \times_0 \mathbb{C}) = \mathbb{C}$ (meaning
  $\{0\} \times \mathbb{C}$) for every normed algebra $\mathcal{A}$. In fact,
  $\mathrm{rad}(\mathcal{A} \times_0 \mathbb{C}) = \mathrm{rad}(\mathcal{A}) \times
  \mathbb{C}$ (`mem_nonUnitalJacobson_nullProd_iff`), which equals $\{0\} \times \mathbb{C}$ iff
  $\mathcal{A}$ is Jacobson-semisimple (`nonUnitalJacobson_nullProd_eq_scalarIdeal_iff`). Taking
  $\mathcal{A}$ to be the 1-dimensional algebra of strictly upper-triangular $2 \times 2$ complex
  matrices yields $\mathrm{rad}(\mathcal{A} \times_0 \mathbb{C}) =
  \mathcal{A} \times_0 \mathbb{C} \neq \{0\} \times \mathbb{C}$
  (`strictlyUpperTri2_jacobson_ne_scalarIdeal`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2301_03948

/-! ### 1. Null product algebra $\mathcal{A} \times_0 \mathbb{C}$ and Jacobson radical -/

/-- The null product algebra $\mathcal{A} \times_0 \mathbb{C}$ with pointwise linear operations
and multiplication `(a, α) * (b, β) = (a * b, 0)`. -/
@[ext]
structure NullProd (A : Type*) where
  /-- First coordinate in `A`. -/
  fst : A
  /-- Second coordinate in `ℂ`. -/
  snd : ℂ

namespace NullProd

section Algebraic

variable {A B : Type*}

instance [Zero A] : Zero (NullProd A) := ⟨⟨0, 0⟩⟩
instance [Add A] : Add (NullProd A) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance [Neg A] : Neg (NullProd A) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance [Sub A] : Sub (NullProd A) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance [SMul ℕ A] : SMul ℕ (NullProd A) := ⟨fun n x => ⟨n • x.fst, n • x.snd⟩⟩
instance [SMul ℤ A] : SMul ℤ (NullProd A) := ⟨fun n x => ⟨n • x.fst, n • x.snd⟩⟩
instance [Mul A] : Mul (NullProd A) := ⟨fun x y => ⟨x.fst * y.fst, 0⟩⟩
instance [SMul ℂ A] : SMul ℂ (NullProd A) := ⟨fun c x => ⟨c • x.fst, c * x.snd⟩⟩

@[simp, grind =] theorem fst_zero [Zero A] : (0 : NullProd A).fst = 0 := rfl
@[simp, grind =] theorem snd_zero [Zero A] : (0 : NullProd A).snd = 0 := rfl
@[simp, grind =] theorem fst_add [Add A] (x y : NullProd A) : (x + y).fst = x.fst + y.fst := rfl
@[simp, grind =] theorem snd_add [Add A] (x y : NullProd A) : (x + y).snd = x.snd + y.snd := rfl
@[simp, grind =] theorem fst_neg [Neg A] (x : NullProd A) : (-x).fst = -x.fst := rfl
@[simp, grind =] theorem snd_neg [Neg A] (x : NullProd A) : (-x).snd = -x.snd := rfl
@[simp, grind =] theorem fst_sub [Sub A] (x y : NullProd A) : (x - y).fst = x.fst - y.fst := rfl
@[simp, grind =] theorem snd_sub [Sub A] (x y : NullProd A) : (x - y).snd = x.snd - y.snd := rfl
@[simp, grind =] theorem fst_smul [SMul ℂ A] (c : ℂ) (x : NullProd A) :
    (c • x).fst = c • x.fst := rfl
@[simp, grind =] theorem snd_smul [SMul ℂ A] (c : ℂ) (x : NullProd A) :
    (c • x).snd = c * x.snd := rfl
@[simp, grind =] theorem fst_mul [Mul A] (x y : NullProd A) : (x * y).fst = x.fst * y.fst := rfl
@[simp, grind =] theorem snd_mul [Mul A] (x y : NullProd A) : (x * y).snd = 0 := rfl

instance instAddCommGroup [AddCommGroup A] : AddCommGroup (NullProd A) where
  add_assoc a b c := NullProd.ext (add_assoc a.fst b.fst c.fst) (add_assoc a.snd b.snd c.snd)
  zero_add a := NullProd.ext (zero_add a.fst) (zero_add a.snd)
  add_zero a := NullProd.ext (add_zero a.fst) (add_zero a.snd)
  nsmul n x := n • x
  nsmul_zero x := NullProd.ext (zero_nsmul x.fst) (zero_nsmul x.snd)
  nsmul_succ n x := NullProd.ext (succ_nsmul x.fst n) (succ_nsmul x.snd n)
  zsmul n x := n • x
  zsmul_zero' x := NullProd.ext (zero_zsmul x.fst) (zero_zsmul x.snd)
  zsmul_succ' n x :=
    NullProd.ext (SubNegMonoid.zsmul_succ' n x.fst) (SubNegMonoid.zsmul_succ' n x.snd)
  zsmul_neg' n x :=
    NullProd.ext (SubNegMonoid.zsmul_neg' n x.fst) (SubNegMonoid.zsmul_neg' n x.snd)
  neg_add_cancel a := NullProd.ext (neg_add_cancel a.fst) (neg_add_cancel a.snd)
  add_comm a b := NullProd.ext (add_comm a.fst b.fst) (add_comm a.snd b.snd)
  sub_eq_add_neg a b := NullProd.ext (sub_eq_add_neg a.fst b.fst) (sub_eq_add_neg a.snd b.snd)

instance instNonUnitalRing [NonUnitalRing A] : NonUnitalRing (NullProd A) where
  left_distrib a b c := NullProd.ext (left_distrib a.fst b.fst c.fst) (by simp)
  right_distrib a b c := NullProd.ext (right_distrib a.fst b.fst c.fst) (by simp)
  zero_mul a := NullProd.ext (zero_mul a.fst) rfl
  mul_zero a := NullProd.ext (mul_zero a.fst) rfl
  mul_assoc a b c := NullProd.ext (mul_assoc a.fst b.fst c.fst) rfl

instance instModule [AddCommGroup A] [Module ℂ A] : Module ℂ (NullProd A) where
  one_smul x := NullProd.ext (one_smul ℂ x.fst) (one_mul x.snd)
  mul_smul c d x := NullProd.ext (mul_smul c d x.fst) (mul_assoc c d x.snd)
  smul_zero c := NullProd.ext (smul_zero c) (mul_zero c)
  smul_add c x y := NullProd.ext (smul_add c x.fst y.fst) (mul_add c x.snd y.snd)
  add_smul c d x := NullProd.ext (add_smul c d x.fst) (add_mul c d x.snd)
  zero_smul x := NullProd.ext (zero_smul ℂ x.fst) (zero_mul x.snd)

instance instIsScalarTower [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] :
    IsScalarTower ℂ (NullProd A) (NullProd A) where
  smul_assoc c x y := NullProd.ext (smul_assoc c x.fst y.fst) (by simp)

instance instSMulCommClass [NonUnitalRing A] [Module ℂ A] [SMulCommClass ℂ A A] :
    SMulCommClass ℂ (NullProd A) (NullProd A) where
  smul_comm c x y := NullProd.ext (smul_comm c x.fst y.fst) (by simp)

/-- Non-unital $\mathbb{C}$-algebra isomorphism `NullProd A ≃ₙₐ[ℂ] NullProd B` induced by
`e : A ≃ₙₐ[ℂ] B`. -/
def congrAlgEquiv [NonUnitalRing A] [Module ℂ A] [NonUnitalRing B] [Module ℂ B]
    (e : A ≃ₙₐ[ℂ] B) : NullProd A ≃ₙₐ[ℂ] NullProd B where
  toFun x := ⟨e x.fst, x.snd⟩
  invFun y := ⟨e.symm y.fst, y.snd⟩
  left_inv x := NullProd.ext (e.symm_apply_apply x.fst) rfl
  right_inv y := NullProd.ext (e.apply_symm_apply y.fst) rfl
  map_mul' _ _ := NullProd.ext (map_mul e _ _) rfl
  map_add' _ _ := NullProd.ext (map_add e _ _) rfl
  map_smul' _ _ := NullProd.ext (map_smul e _ _) rfl

@[simp, grind =]
theorem congrAlgEquiv_apply [NonUnitalRing A] [Module ℂ A] [NonUnitalRing B] [Module ℂ B]
    (e : A ≃ₙₐ[ℂ] B) (x : NullProd A) : congrAlgEquiv e x = ⟨e x.fst, x.snd⟩ := rfl

@[simp, grind =]
theorem congrAlgEquiv_symm_apply [NonUnitalRing A] [Module ℂ A] [NonUnitalRing B] [Module ℂ B]
    (e : A ≃ₙₐ[ℂ] B) (y : NullProd B) : (congrAlgEquiv e).symm y = ⟨e.symm y.fst, y.snd⟩ := rfl

end Algebraic

section Normed

variable (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A]

/-- The $\ell^1$-type complex algebra norm `‖z.fst‖ + ‖z.snd‖` on `NullProd A`. -/
def normOne : NonUnitalAlgebraNorm (NullProd A) where
  toFun z := ‖z.fst‖ + ‖z.snd‖
  map_zero' := by simp
  add_le' x y :=
    (add_le_add (norm_add_le x.fst y.fst) (norm_add_le x.snd y.snd)).trans_eq (by ring)
  neg' x := by simp
  mul_le' x y := by
    simp only [fst_mul, snd_mul, norm_zero, add_zero]
    exact (norm_mul_le x.fst y.fst).trans
      (by nlinarith [norm_nonneg x.fst, norm_nonneg x.snd, norm_nonneg y.fst, norm_nonneg y.snd])
  eq_zero_of_map_eq_zero' x hx :=
    NullProd.ext (norm_eq_zero.mp (by linarith [norm_nonneg x.fst, norm_nonneg x.snd]))
      (norm_eq_zero.mp (by linarith [norm_nonneg x.fst, norm_nonneg x.snd]))
  smul' c x := by simp only [fst_smul, snd_smul, norm_smul, norm_mul, mul_add]

/-- Definitional unfolding of `NullProd.normOne`. -/
theorem normOne_def (z : NullProd A) : normOne A z = ‖z.fst‖ + ‖z.snd‖ := rfl

/-- Pointwise evaluation of `NullProd.normOne`. -/
@[simp, grind =]
theorem normOne_apply (z : NullProd A) : normOne A z = ‖z.fst‖ + ‖z.snd‖ := rfl

/-- When `A` is complete, `NullProd.normOne A` is a complete algebra norm. -/
theorem normOne_isComplete [CompleteSpace A] : (normOne A).IsComplete := by
  rw [NonUnitalAlgebraNorm.isComplete_iff]
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hu1 : CauchySeq fun n => ((normOne A).toCopy.symm (u n)).fst := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hlt := hN m hm n hn
    rw [(normOne A).dist_copy, normOne_apply, fst_sub] at hlt
    rw [dist_eq_norm]
    linarith [norm_nonneg (((normOne A).toCopy.symm (u m) - (normOne A).toCopy.symm (u n)).snd)]
  have hu2 : CauchySeq fun n => ((normOne A).toCopy.symm (u n)).snd := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hlt := hN m hm n hn
    rw [(normOne A).dist_copy, normOne_apply, snd_sub] at hlt
    rw [dist_eq_norm]
    linarith [norm_nonneg (((normOne A).toCopy.symm (u m) - (normOne A).toCopy.symm (u n)).fst)]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hu1
  obtain ⟨α, hα⟩ := cauchySeq_tendsto_of_complete hu2
  refine ⟨(normOne A).toCopy ⟨a, α⟩, ?_⟩
  rw [Metric.tendsto_nhds] at ha hα ⊢
  intro ε hε
  filter_upwards [ha (ε / 2) (half_pos hε), hα (ε / 2) (half_pos hε)] with n hna hnα
  rw [(normOne A).dist_copy, (normOne A).toCopy.symm_apply_apply, normOne_apply, fst_sub, snd_sub]
  rw [dist_eq_norm] at hna hnα
  linarith

end Normed

section ScalarIdeal

/-- The scalar ideal `{0} × ℂ` in `NullProd A`. -/
def scalarIdeal (A : Type*) [AddCommGroup A] [Module ℂ A] : Submodule ℂ (NullProd A) where
  carrier := {z | z.fst = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change (a + b).fst = 0
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    rw [fst_add, ha, hb, add_zero]
  smul_mem' c {x} hx := by
    change (c • x).fst = 0
    change x.fst = 0 at hx
    rw [fst_smul, hx, smul_zero]

/-- Definitional unfolding of `NullProd.scalarIdeal`. -/
theorem scalarIdeal_def (A : Type*) [AddCommGroup A] [Module ℂ A] :
    (scalarIdeal A : Set (NullProd A)) = {z : NullProd A | z.fst = 0} := rfl

/-- Membership in `NullProd.scalarIdeal A`. -/
@[simp, grind =]
theorem mem_scalarIdeal_iff {A : Type*} [AddCommGroup A] [Module ℂ A] {z : NullProd A} :
    z ∈ scalarIdeal A ↔ z.fst = 0 := Iff.rfl

/-- `NullProd.scalarIdeal A` is a two-sided algebra ideal in `NullProd A`. -/
instance instIsAlgebraIdealScalarIdeal {A : Type*} [NonUnitalRing A] [Module ℂ A] :
    IsAlgebraIdeal (scalarIdeal A) where
  mul_mem_left a {_} hx := by
    simp only [mem_scalarIdeal_iff, fst_mul] at hx ⊢
    rw [hx, mul_zero]
  mul_mem_right a {_} hx := by
    simp only [mem_scalarIdeal_iff, fst_mul] at hx ⊢
    rw [hx, zero_mul]

/-- The scalar ideal `{0} × ℂ` is $\mathbb{C}$-linearly isomorphic to `ℂ`. -/
def scalarIdealLinearEquiv (A : Type*) [AddCommGroup A] [Module ℂ A] :
    scalarIdeal A ≃ₗ[ℂ] ℂ where
  toFun z := z.1.snd
  invFun α := ⟨⟨0, α⟩, rfl⟩
  left_inv z := Subtype.ext (NullProd.ext z.2.symm rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensionalScalarIdeal (A : Type*) [AddCommGroup A] [Module ℂ A] :
    FiniteDimensional ℂ (scalarIdeal A) :=
  LinearEquiv.finiteDimensional (scalarIdealLinearEquiv A).symm

/-- `NullProd.scalarIdeal A` has complex dimension `1`. -/
theorem finrank_scalarIdeal (A : Type*) [AddCommGroup A] [Module ℂ A] :
    Module.finrank ℂ (scalarIdeal A) = 1 := by
  rw [(scalarIdealLinearEquiv A).finrank_eq, Module.finrank_self]

/-- First coordinate projection `NullProd A →ₙₐ[ℂ] A`. -/
def fstAlgHom {A : Type*} [NonUnitalRing A] [Module ℂ A] : NullProd A →ₙₐ[ℂ] A where
  toFun z := z.fst; map_smul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; map_mul' _ _ := rfl

/-- Canonical non-unital $\mathbb{C}$-algebra isomorphism
`(NullProd A ⧸ NullProd.scalarIdeal A) ≃ₙₐ[ℂ] A`. -/
def quotientScalarIdealAlgEquiv {A : Type*} [NonUnitalRing A] [Module ℂ A] :
    (NullProd A ⧸ scalarIdeal A) ≃ₙₐ[ℂ] A := by
  have hker : scalarIdeal A = kerSubmodule (fstAlgHom (A := A)) := by ext z; rfl
  let eKer : (NullProd A ⧸ scalarIdeal A) ≃ₙₐ[ℂ] (NullProd A ⧸ kerSubmodule fstAlgHom) :=
    { (Submodule.quotEquivOfEq _ _ hker).toAddEquiv with
      map_mul' := fun x y => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
      map_smul' := (Submodule.quotEquivOfEq _ _ hker).map_smul' }
  exact eKer.trans (quotientKerAlgEquivOfSurjective fstAlgHom fun a => ⟨⟨a, 0⟩, rfl⟩)

@[simp, grind =]
theorem quotientScalarIdealAlgEquiv_apply_mk {A : Type*} [NonUnitalRing A] [Module ℂ A]
    (z : NullProd A) :
    quotientScalarIdealAlgEquiv (Submodule.Quotient.mk z) = z.fst := rfl

end ScalarIdeal

end NullProd

/-! ### 2. Jacobson radical of a non-unital complex algebra & Definition 2.16 counterexample -/

/-- `TauCeti.nonUnitalJacobsonSubmodule ℂ A` is a two-sided algebra ideal of `A`. -/
instance instIsAlgebraIdealNonUnitalJacobsonSubmodule {A : Type*} [NonUnitalRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] :
    IsAlgebraIdeal (TauCeti.nonUnitalJacobsonSubmodule ℂ A) where
  mul_mem_left r {a} ha := by
    rw [TauCeti.mem_nonUnitalJacobsonSubmodule] at ha ⊢
    exact TwoSidedIdeal.mul_mem_left _ _ _ ha
  mul_mem_right r {a} ha := by
    rw [TauCeti.mem_nonUnitalJacobsonSubmodule] at ha ⊢
    exact TwoSidedIdeal.mul_mem_right _ _ _ ha

/-- Characterization of the Jacobson radical of `NullProd A`:
$\mathrm{rad}(\mathcal{A} \times_0 \mathbb{C}) = \mathrm{rad}(\mathcal{A}) \times \mathbb{C}$. -/
@[grind =]
theorem mem_nonUnitalJacobson_nullProd_iff {A : Type*} [NonUnitalRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] {z : NullProd A} :
    z ∈ TauCeti.nonUnitalJacobson ℂ (NullProd A) ↔
      z.fst ∈ TauCeti.nonUnitalJacobson ℂ A := by
  simp only [TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul, isQuasiregular_iff]
  constructor
  · intro hz c b
    obtain ⟨y, hy₁, hy₂⟩ := hz c ⟨b, 0⟩
    refine ⟨y.fst, ?_, ?_⟩
    · simpa using congrArg NullProd.fst hy₁
    · simpa using congrArg NullProd.fst hy₂
  · intro ha c w
    obtain ⟨y, hy₁, hy₂⟩ := ha c w.fst
    refine ⟨⟨y, -(c * z.snd)⟩, ?_, ?_⟩
    · exact NullProd.ext (by simpa using hy₁) (by simp)
    · exact NullProd.ext (by simpa using hy₂) (by simp)

/-- The scalar ideal `{0} × ℂ` is always contained in
`TauCeti.nonUnitalJacobsonSubmodule ℂ (NullProd A)`. -/
theorem scalarIdeal_le_nonUnitalJacobson_nullProd {A : Type*} [NonUnitalRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] :
    NullProd.scalarIdeal A ≤ TauCeti.nonUnitalJacobsonSubmodule ℂ (NullProd A) := by
  intro z hz
  rw [NullProd.mem_scalarIdeal_iff] at hz
  rw [TauCeti.mem_nonUnitalJacobsonSubmodule, mem_nonUnitalJacobson_nullProd_iff, hz]
  exact (TauCeti.nonUnitalJacobson ℂ A).zero_mem

/-- `TauCeti.nonUnitalJacobsonSubmodule ℂ (NullProd A)` equals `NullProd.scalarIdeal A` if and only
if `TauCeti.nonUnitalJacobson ℂ A = ⊥`. -/
theorem nonUnitalJacobson_nullProd_eq_scalarIdeal_iff {A : Type*} [NonUnitalRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] :
    TauCeti.nonUnitalJacobsonSubmodule ℂ (NullProd A) = NullProd.scalarIdeal A ↔
      TauCeti.nonUnitalJacobson ℂ A = ⊥ := by
  constructor
  · intro h
    ext a
    simp only [TwoSidedIdeal.mem_bot]
    refine ⟨fun ha => ?_, fun ha => ha ▸ (TauCeti.nonUnitalJacobson ℂ A).zero_mem⟩
    have hz : (⟨a, 0⟩ : NullProd A) ∈ NullProd.scalarIdeal A := by
      rwa [← h, TauCeti.mem_nonUnitalJacobsonSubmodule, mem_nonUnitalJacobson_nullProd_iff]
    rwa [NullProd.mem_scalarIdeal_iff] at hz
  · intro h
    ext z
    rw [TauCeti.mem_nonUnitalJacobsonSubmodule, mem_nonUnitalJacobson_nullProd_iff, h,
      TwoSidedIdeal.mem_bot, NullProd.mem_scalarIdeal_iff]

/-- The 1-dimensional complex subalgebra of strictly upper-triangular $2 \times 2$ complex
matrices, whose multiplication is identically zero. -/
def StrictlyUpperTri2 : NonUnitalSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, Matrix.add_apply] at hA hB ⊢
    exact ⟨by rw [hA.1, hB.1, add_zero], by rw [hA.2.1, hB.2.1, add_zero],
      by rw [hA.2.2, hB.2.2, add_zero]⟩
  smul_mem' c {A} hA := by
    simp only [Set.mem_ofPred_eq, Matrix.smul_apply, smul_eq_mul] at hA ⊢
    exact ⟨by rw [hA.1, mul_zero], by rw [hA.2.1, mul_zero], by rw [hA.2.2, mul_zero]⟩
  mul_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq] at hA hB ⊢
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2.1, hA.2.2, hB.1, hB.2.1, hB.2.2]

private theorem strictlyUpperTri2_mul_eq_zero (M N : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M ∈ StrictlyUpperTri2) (hN : N ∈ StrictlyUpperTri2) : M * N = 0 := by
  ext i j
  change M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 at hM
  change N 0 0 = 0 ∧ N 1 0 = 0 ∧ N 1 1 = 0 at hN
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hM.2.1, hM.2.2, hN.1, hN.2.1, hN.2.2]

/-- Counterexample showing that $\mathrm{rad}(\mathcal{A} \times_0 \mathbb{C})$ need not equal
$\{0\} \times \mathbb{C}$: for the 1-dimensional zero-multiplication algebra
$\mathcal{A} = \mathrm{StrictlyUpperTri2}$,
$\mathrm{rad}(\mathcal{A} \times_0 \mathbb{C}) = \mathcal{A} \times_0 \mathbb{C} \neq
\{0\} \times \mathbb{C}$. -/
theorem strictlyUpperTri2_jacobson_ne_scalarIdeal :
    TauCeti.nonUnitalJacobson ℂ StrictlyUpperTri2 = ⊤ ∧
      TauCeti.nonUnitalJacobsonSubmodule ℂ (NullProd StrictlyUpperTri2) ≠
        NullProd.scalarIdeal StrictlyUpperTri2 := by
  have hmul : ∀ a b : StrictlyUpperTri2, a * b = 0 := fun a b =>
    Subtype.ext (strictlyUpperTri2_mul_eq_zero a.1 b.1 a.2 b.2)
  have hrad : TauCeti.nonUnitalJacobson ℂ StrictlyUpperTri2 = ⊤ := by
    ext a
    simp only [TwoSidedIdeal.mem_top, iff_true,
      TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul, isQuasiregular_iff]
    intro c x
    exact ⟨-(c • a), by rw [hmul, hmul, add_zero, add_zero, neg_add_cancel],
      by rw [hmul, hmul, add_zero, add_zero, add_neg_cancel]⟩
  refine ⟨hrad, fun heq => ?_⟩
  rw [nonUnitalJacobson_nullProd_eq_scalarIdeal_iff, hrad] at heq
  let e01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have he01 : e01 ∈ StrictlyUpperTri2 := by
    change e01 0 0 = 0 ∧ e01 1 0 = 0 ∧ e01 1 1 = 0
    simp [e01]
  have h0 : (⟨e01, he01⟩ : StrictlyUpperTri2) ∈ (⊥ : TwoSidedIdeal StrictlyUpperTri2) := by
    rw [← heq]
    exact TwoSidedIdeal.mem_top _
  rw [TwoSidedIdeal.mem_bot] at h0
  have h10 : e01 0 1 = (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 :=
    congrFun (congrFun (congrArg Subtype.val h0) 0) 1
  simp [e01] at h10

section StrictlyUpperTri2Normed

/-- Coordinate norm `‖x 0 1‖` on `StrictlyUpperTri2`. -/
local instance : Norm StrictlyUpperTri2 where
  norm x := ‖x.1 0 1‖

/-- Non-unital normed ring structure on `StrictlyUpperTri2` with coordinate norm `‖x 0 1‖`. -/
local instance : NonUnitalNormedRing StrictlyUpperTri2 :=
  { (inferInstance : NonUnitalRing StrictlyUpperTri2), (inferInstance : Norm StrictlyUpperTri2) with
    dist := fun x y => ‖x.1 0 1 - y.1 0 1‖
    dist_self := fun x => by simp
    dist_comm := fun x y => norm_sub_rev _ _
    dist_triangle := fun x y z => norm_sub_le_norm_sub_add_norm_sub _ _ _
    eq_of_dist_eq_zero := fun {x y} h => by
      have h01 : x.1 0 1 = y.1 0 1 := sub_eq_zero.mp (norm_eq_zero.mp h)
      apply Subtype.ext
      ext i j
      have hx := x.2
      have hy := y.2
      change x.1 0 0 = 0 ∧ x.1 1 0 = 0 ∧ x.1 1 1 = 0 at hx
      change y.1 0 0 = 0 ∧ y.1 1 0 = 0 ∧ y.1 1 1 = 0 at hy
      fin_cases i <;> fin_cases j <;> simp [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2, h01]
    dist_eq := fun x y => by
      change ‖x.1 0 1 - y.1 0 1‖ = ‖(-x.1 + y.1) 0 1‖
      rw [Matrix.add_apply, Matrix.neg_apply, neg_add_eq_sub, norm_sub_rev]
    norm_mul_le := fun x y => by
      have hmul : x * y = 0 := Subtype.ext (strictlyUpperTri2_mul_eq_zero x.1 y.1 x.2 y.2)
      rw [hmul]
      change ‖(0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1‖ ≤ ‖x.1 0 1‖ * ‖y.1 0 1‖
      simp [mul_nonneg] }

/-- Complex normed vector space structure on `StrictlyUpperTri2`. -/
local instance : NormedSpace ℂ StrictlyUpperTri2 where
  norm_smul_le c x := by
    change ‖(c • x.1) 0 1‖ ≤ ‖c‖ * ‖x.1 0 1‖
    simp

/-- Universal refutation of the literal Jacobson radical assertion in Definition 2.16
(, `Article_JGP_.tex`, line 172, `arXiv:2301.03948v1`): it is false that for
every complex normed algebra `A`, `TauCeti.nonUnitalJacobsonSubmodule ℂ (NullProd A)` equals
`NullProd.scalarIdeal A`. -/
theorem not_nullProd_jacobson_eq_scalarIdeal :
    ¬ ∀ (A : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A]
        [IsScalarTower ℂ A A] [SMulCommClass ℂ A A],
        TauCeti.nonUnitalJacobsonSubmodule ℂ (NullProd A) = NullProd.scalarIdeal A := by
  intro hall
  exact strictlyUpperTri2_jacobson_ne_scalarIdeal.2 (hall StrictlyUpperTri2)

end StrictlyUpperTri2Normed

/-! ### 3. Algebra square $\mathcal{A}^2$, Theorem 2.17, and Corollary 2.18 -/

/-- The algebra square $\mathcal{A}^2 = \mathrm{span}_{\mathbb{C}} \{ab : a, b \in \mathcal{A}\}$
of a (possibly non-unital) complex algebra `A`. -/
def algSquare (A : Type*) [NonUnitalRing A] [Module ℂ A] : Submodule ℂ A :=
  Submodule.span ℂ {x : A | ∃ a b : A, x = a * b}

/-- Every product `a * b` belongs to `algSquare A`. -/
theorem mul_mem_algSquare {A : Type*} [NonUnitalRing A] [Module ℂ A] (a b : A) :
    a * b ∈ algSquare A :=
  Submodule.subset_span ⟨a, b, rfl⟩

/-- `algSquare A` is a two-sided algebra ideal of `A`. -/
instance instIsAlgebraIdealAlgSquare {A : Type*} [NonUnitalRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] : IsAlgebraIdeal (algSquare A) where
  mul_mem_left r {x} hx := by
    induction hx using Submodule.span_induction with
    | mem _ h => rcases h with ⟨a, b, rfl⟩; rw [← mul_assoc]; exact mul_mem_algSquare (r * a) b
    | zero => rw [mul_zero]; exact (algSquare A).zero_mem
    | add u v _ _ hu hv => rw [mul_add]; exact (algSquare A).add_mem hu hv
    | smul c u _ hu => rw [mul_smul_comm]; exact (algSquare A).smul_mem c hu
  mul_mem_right r {x} hx := by
    induction hx using Submodule.span_induction with
    | mem _ h => rcases h with ⟨a, b, rfl⟩; rw [mul_assoc]; exact mul_mem_algSquare a (b * r)
    | zero => rw [zero_mul]; exact (algSquare A).zero_mem
    | add u v _ _ hu hv => rw [add_mul]; exact (algSquare A).add_mem hu hv
    | smul c u _ hu => rw [smul_mul_assoc]; exact (algSquare A).smul_mem c hu

section Theorem2_16

private def nullProdPerturbedNorm {A : Type*} [NonUnitalRing A] [Module ℂ A]
    (q : NonUnitalAlgebraNorm A) (φ : A →ₗ[ℂ] ℂ)
    (hφ_sq : ∀ x ∈ algSquare A, φ x = 0) : NonUnitalAlgebraNorm (NullProd A) where
  toFun z := q z.fst + ‖φ z.fst - z.snd‖
  map_zero' := by simp
  add_le' x y := by
    simp only [NullProd.fst_add, NullProd.snd_add, map_add]
    have h1 := map_add_le_add q x.fst y.fst
    have h2 : ‖φ x.fst + φ y.fst - (x.snd + y.snd)‖ ≤ ‖φ x.fst - x.snd‖ + ‖φ y.fst - y.snd‖ := by
      have heq : φ x.fst + φ y.fst - (x.snd + y.snd) =
          (φ x.fst - x.snd) + (φ y.fst - y.snd) := by ring
      rw [heq]
      exact norm_add_le _ _
    linarith
  neg' x := by
    simp only [NullProd.fst_neg, NullProd.snd_neg, map_neg]
    have heq : -φ x.fst - -x.snd = -(φ x.fst - x.snd) := by ring
    rw [heq, norm_neg, map_neg_eq_map]
  mul_le' x y := by
    simp only [NullProd.fst_mul, NullProd.snd_mul, hφ_sq _ (mul_mem_algSquare x.fst y.fst),
      sub_zero, norm_zero, add_zero]
    exact (q.map_mul_le_mul x.fst y.fst).trans
      (by nlinarith [q.apply_nonneg x.fst, q.apply_nonneg y.fst,
        norm_nonneg (φ x.fst - x.snd), norm_nonneg (φ y.fst - y.snd)])
  eq_zero_of_map_eq_zero' x hx := by
    have hq0 : q x.fst = 0 := by linarith [q.apply_nonneg x.fst, norm_nonneg (φ x.fst - x.snd)]
    have hφ0 : ‖φ x.fst - x.snd‖ = 0 := by
      linarith [q.apply_nonneg x.fst, norm_nonneg (φ x.fst - x.snd)]
    have hfst : x.fst = 0 := (q.eq_zero_iff).mp hq0
    have hsnd : x.snd = 0 := by
      have hs := sub_eq_zero.mp (norm_eq_zero.mp hφ0)
      rw [hfst, map_zero] at hs
      exact hs.symm
    exact NullProd.ext hfst hsnd
  smul' c x := by
    simp only [NullProd.fst_smul, NullProd.snd_smul, map_smul, smul_eq_mul, q.map_smul_eq_mul]
    have heq : c * φ x.fst - c * x.snd = c * (φ x.fst - x.snd) := by ring
    rw [heq, norm_mul, mul_add]

private theorem nullProdPerturbedNorm_isComplete {A : Type*} [NonUnitalRing A] [Module ℂ A]
    (q : NonUnitalAlgebraNorm A) (hq : q.IsComplete) (φ : A →ₗ[ℂ] ℂ)
    (hφ_sq : ∀ x ∈ algSquare A, φ x = 0) :
    (nullProdPerturbedNorm q φ hφ_sq).IsComplete := by
  let p := nullProdPerturbedNorm q φ hφ_sq
  rw [NonUnitalAlgebraNorm.isComplete_iff] at hq ⊢
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hu1 : CauchySeq fun j => q.toCopy (p.toCopy.symm (u j)).fst := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hlt := hN m hm n hn
    rw [p.dist_copy] at hlt
    rw [q.dist_toCopy]
    change q ((p.toCopy.symm (u m) - p.toCopy.symm (u n)).fst) +
      ‖φ ((p.toCopy.symm (u m) - p.toCopy.symm (u n)).fst) -
        (p.toCopy.symm (u m) - p.toCopy.symm (u n)).snd‖ < ε at hlt
    rw [NullProd.fst_sub] at hlt
    linarith [norm_nonneg (φ ((p.toCopy.symm (u m)).fst - (p.toCopy.symm (u n)).fst) -
      (p.toCopy.symm (u m) - p.toCopy.symm (u n)).snd)]
  have hu2 : CauchySeq fun j =>
      φ (p.toCopy.symm (u j)).fst - (p.toCopy.symm (u j)).snd := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hlt := hN m hm n hn
    rw [p.dist_copy] at hlt
    change q ((p.toCopy.symm (u m) - p.toCopy.symm (u n)).fst) +
      ‖φ ((p.toCopy.symm (u m) - p.toCopy.symm (u n)).fst) -
        (p.toCopy.symm (u m) - p.toCopy.symm (u n)).snd‖ < ε at hlt
    rw [dist_eq_norm]
    have hsub : (φ (p.toCopy.symm (u m)).fst - (p.toCopy.symm (u m)).snd) -
        (φ (p.toCopy.symm (u n)).fst - (p.toCopy.symm (u n)).snd) =
        φ ((p.toCopy.symm (u m) - p.toCopy.symm (u n)).fst) -
          (p.toCopy.symm (u m) - p.toCopy.symm (u n)).snd := by
      simp [map_sub]; ring
    rw [hsub]
    linarith [q.apply_nonneg ((p.toCopy.symm (u m) - p.toCopy.symm (u n)).fst)]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu1
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hu2
  let a : A := q.toCopy.symm y
  let α : ℂ := φ a - w
  refine ⟨p.toCopy ⟨a, α⟩, ?_⟩
  rw [Metric.tendsto_nhds] at hy hw ⊢
  intro ε hε
  filter_upwards [hy (ε / 2) (half_pos hε), hw (ε / 2) (half_pos hε)] with j hjy hjw
  rw [p.dist_copy, p.toCopy.symm_apply_apply]
  change q ((p.toCopy.symm (u j)).fst - a) +
    ‖φ ((p.toCopy.symm (u j)).fst - a) - ((p.toCopy.symm (u j)).snd - α)‖ < ε
  have hjy' : dist (q.toCopy (p.toCopy.symm (u j)).fst) (q.toCopy a) < ε / 2 := by
    simpa [a] using hjy
  rw [q.dist_toCopy] at hjy'
  rw [dist_eq_norm] at hjw
  have heq : φ ((p.toCopy.symm (u j)).fst - a) - ((p.toCopy.symm (u j)).snd - α) =
      (φ (p.toCopy.symm (u j)).fst - (p.toCopy.symm (u j)).snd) - w := by
    simp [α, map_sub]; ring
  rw [heq]
  linarith

private theorem exists_infinite_seq_nullProdNorms {A : Type*} [NonUnitalRing A] [Module ℂ A]
    (q : NonUnitalAlgebraNorm A) (hinf : ¬ FiniteDimensional ℂ (A ⧸ algSquare A)) :
    ∃ p : ℕ → NonUnitalAlgebraNorm (NullProd A),
      (∀ m n : ℕ, m ≠ n → ¬ (p m).Equiv (p n)) ∧
      (q.IsComplete → ∀ n : ℕ, (p n).IsComplete) := by
  classical
  let Q := A ⧸ algSquare A
  let bQ := Module.Basis.ofVectorSpace ℂ Q
  have hInfIdx : Infinite (Module.Basis.ofVectorSpaceIndex ℂ Q) := by
    rw [← not_finite_iff_infinite]
    intro hfin
    have : Finite (Module.Basis.ofVectorSpaceIndex ℂ Q) := hfin
    exact hinf (LinearEquiv.finiteDimensional bQ.repr.symm)
  let ι : ℕ × ℕ ↪ Module.Basis.ofVectorSpaceIndex ℂ Q :=
    Nat.pairEquiv.toEmbedding.trans (Infinite.natEmbedding _)
  have hex : ∀ ij : ℕ × ℕ, ∃ x : A, (algSquare A).mkQ x = bQ (ι ij) := fun ij =>
    Submodule.Quotient.mk_surjective (algSquare A) (bQ (ι ij))
  let e : ℕ × ℕ → A := fun ij => Classical.choose (hex ij)
  have he_spec : ∀ ij : ℕ × ℕ, (algSquare A).mkQ (e ij) = bQ (ι ij) := fun ij =>
    Classical.choose_spec (hex ij)
  have he_ne_zero : ∀ ij : ℕ × ℕ, e ij ≠ 0 := by
    intro ij h0
    have hq0 : (algSquare A).mkQ (e ij) = 0 := by rw [h0, map_zero]
    rw [he_spec] at hq0
    exact bQ.ne_zero (ι ij) hq0
  have hqe_pos : ∀ ij : ℕ × ℕ, 0 < q (e ij) := by
    intro ij
    have hne : q (e ij) ≠ 0 := mt (q.eq_zero_iff).mp (he_ne_zero ij)
    exact lt_of_le_of_ne (q.apply_nonneg (e ij)) hne.symm
  let a : ℕ × ℕ → A := fun ij => ((q (e ij) : ℂ)⁻¹) • e ij
  have hqa : ∀ ij : ℕ × ℕ, q (a ij) = 1 := by
    intro ij
    simp only [a, q.map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hqe_pos ij)]
    exact inv_mul_cancel₀ (hqe_pos ij).ne'
  let coeff : ℕ → Module.Basis.ofVectorSpaceIndex ℂ Q → ℂ := fun n idx =>
    if h : ∃ k : ℕ, ι (n, k) = idx then
      ((Classical.choose h : ℕ) : ℂ) * (q (e (n, Classical.choose h)) : ℂ)
    else 0
  let φ : ℕ → A →ₗ[ℂ] ℂ := fun n => (bQ.constr ℂ (coeff n)).comp (algSquare A).mkQ
  have hφ_sq : ∀ (n : ℕ) (x : A), x ∈ algSquare A → φ n x = 0 := by
    intro n x hx
    have hmk0 : (algSquare A).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero (algSquare A)).mpr hx
    simp only [φ, LinearMap.comp_apply, hmk0, map_zero]
  have hφ_same : ∀ n k : ℕ, φ n (a (n, k)) = (k : ℂ) := by
    intro n k
    simp only [φ, a, LinearMap.comp_apply, map_smul, he_spec, Module.Basis.constr_basis,
      smul_eq_mul]
    have hexk : ∃ j : ℕ, ι (n, j) = ι (n, k) := ⟨k, rfl⟩
    simp only [coeff, hexk, ↓reduceDIte]
    have hjk : Classical.choose hexk = k :=
      (Prod.mk.inj (ι.injective (Classical.choose_spec hexk))).2
    rw [hjk]
    have hq_ne : (q (e (n, k)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hqe_pos (n, k)).ne'
    field_simp [hq_ne]
  have hφ_diff : ∀ {m n : ℕ}, m ≠ n → ∀ k : ℕ, φ n (a (m, k)) = 0 := by
    intro m n hmn k
    simp only [φ, a, LinearMap.comp_apply, map_smul, he_spec, Module.Basis.constr_basis,
      smul_eq_mul]
    have hno : ¬ ∃ j : ℕ, ι (n, j) = ι (m, k) := by
      rintro ⟨j, hj⟩
      exact hmn (Prod.mk.inj (ι.injective hj)).1.symm
    simp only [coeff, hno, ↓reduceDIte, mul_zero]
  refine ⟨fun n => nullProdPerturbedNorm q (φ n) (hφ_sq n), fun m n hmn heq => ?_,
    fun hq n => nullProdPerturbedNorm_isComplete q hq (φ n) (hφ_sq n)⟩
  rcases heq with ⟨C₁, hC₁, _, _, hbnd⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C₁
  have hmk := (hbnd ⟨a (m, k), 0⟩).1
  change q (a (m, k)) + ‖φ m (a (m, k)) - 0‖ ≤ C₁ * (q (a (m, k)) + ‖φ n (a (m, k)) - 0‖) at hmk
  rw [hqa (m, k), hφ_same m k, hφ_diff hmn k] at hmk
  simp only [sub_zero, norm_natCast, norm_zero, add_zero, mul_one] at hmk
  linarith

/-- If $\mathcal{A}$ is a complex normed algebra such that $\mathcal{A} / \mathcal{A}^2$ is not
finite-dimensional, then $N(\mathcal{A} \times_0 \mathbb{C})$ is infinite. -/
theorem infinite_algebraNormClasses_nullProd_of_not_finiteDimensional_quotient
    {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (hinf : ¬ FiniteDimensional ℂ (A ⧸ algSquare A)) :
    (algebraNormClasses (NullProd A)).Infinite := by
  obtain ⟨p, hne, _⟩ := exists_infinite_seq_nullProdNorms (NonUnitalAlgebraNorm.ofNorm A) hinf
  have hinj : Function.Injective fun n : ℕ => (p n).toClass := by
    intro m n hmn
    by_contra hne_mn
    exact hne m n hne_mn (NonUnitalAlgebraNorm.toClass_eq_iff.mp hmn)
  exact (Set.infinite_range_of_injective hinj).mono (Set.subset_univ _)

/-- If $\mathcal{A}$ is a complex algebra with $\mathcal{A} / \mathcal{A}^2$ not
finite-dimensional and $N_c(\mathcal{A})$ non-empty, then $N_c(\mathcal{A} \times_0 \mathbb{C})$ is
infinite. -/
theorem infinite_completeAlgebraNormClasses_nullProd_of_nonempty
    {A : Type*} [NonUnitalRing A] [Module ℂ A]
    (hinf : ¬ FiniteDimensional ℂ (A ⧸ algSquare A))
    (hne_c : (completeAlgebraNormClasses A).Nonempty) :
    (completeAlgebraNormClasses (NullProd A)).Infinite := by
  obtain ⟨_, q, _, hq_comp⟩ := hne_c
  obtain ⟨p, hne, hcomp⟩ := exists_infinite_seq_nullProdNorms q hinf
  have hinj : Function.Injective fun n : ℕ => (p n).toClass := by
    intro m n hmn
    by_contra hne_mn
    exact hne m n hne_mn (NonUnitalAlgebraNorm.toClass_eq_iff.mp hmn)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  exact mem_completeAlgebraNormClasses_iff.mpr (hcomp hq_comp n)

end Theorem2_16

section Corollary2_18

/-- If $\mathcal{A}$ has a unique algebra norm and admits at least one complete algebra norm, then
$\mathcal{A} \times_0 \mathbb{C}$ has a unique algebra norm. -/
theorem hasUniqueAlgebraNorm_nullProd_of_unique
    {A : Type*} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (hA : HasUniqueAlgebraNorm A) (hAc : (completeAlgebraNormClasses A).Nonempty) :
    HasUniqueAlgebraNorm (NullProd A) := by
  obtain ⟨_, q, _, hq_comp⟩ := hAc
  have hcomp_q : CompleteSpace q.Copy := (NonUnitalAlgebraNorm.isComplete_iff q).mp hq_comp
  let p1 := NullProd.normOne q.Copy
  have hcomp_B : CompleteSpace p1.Copy :=
    (NonUnitalAlgebraNorm.isComplete_iff p1).mp (NullProd.normOne_isComplete q.Copy)
  let I₁ : Submodule ℂ p1.Copy := ⊥
  let I₂ : Submodule ℂ p1.Copy :=
    (NullProd.scalarIdeal q.Copy).map (algHomToLinearMap p1.toCopy.toNonUnitalAlgHom)
  have hI₂_ideal : IsAlgebraIdeal I₂ :=
    { mul_mem_left := fun a {x} hx => by
        rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
        refine Submodule.mem_map.mpr ⟨p1.toCopy.symm a * y, IsAlgebraIdeal.mul_mem_left _ hy, ?_⟩
        simp [algHomToLinearMap_apply]
      mul_mem_right := fun a {x} hx => by
        rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
        refine Submodule.mem_map.mpr ⟨y * p1.toCopy.symm a, IsAlgebraIdeal.mul_mem_right _ hy, ?_⟩
        simp [algHomToLinearMap_apply] }
  let fMap : NullProd.scalarIdeal q.Copy →ₗ[ℂ] p1.Copy :=
    (algHomToLinearMap p1.toCopy.toNonUnitalAlgHom).comp (NullProd.scalarIdeal q.Copy).subtype
  let injI₂ : NullProd.scalarIdeal q.Copy →ₗ[ℂ] I₂ :=
    fMap.codRestrict I₂ fun y => Submodule.mem_map.mpr ⟨y.1, y.2, rfl⟩
  have hinjI₂ : Function.Injective injI₂ := fun x y h =>
    Subtype.ext (p1.toCopy.toEquiv.injective (congrArg Subtype.val h))
  have hsurjI₂ : Function.Surjective injI₂ := fun ⟨_, ⟨y, hy, rfl⟩⟩ => ⟨⟨y, hy⟩, rfl⟩
  let eqI₂ : NullProd.scalarIdeal q.Copy ≃ₗ[ℂ] I₂ :=
    LinearEquiv.ofBijective injI₂ ⟨hinjI₂, hsurjI₂⟩
  have hI₂_fin : FiniteDimensional ℂ I₂ := LinearEquiv.finiteDimensional eqI₂
  have hI₁_closed : IsClosed (I₁ : Set p1.Copy) := isClosed_singleton
  have hI₂_closed : IsClosed (I₂ : Set p1.Copy) := Submodule.isClosed_of_finiteDimensional I₂
  let fQuot : p1.Copy →ₙₐ[ℂ] (NullProd q.Copy ⧸ NullProd.scalarIdeal q.Copy) :=
    (quotientMkAlg (NullProd.scalarIdeal q.Copy)).comp p1.toCopy.symm.toNonUnitalAlgHom
  have hfQuot_surj : Function.Surjective fQuot :=
    (quotientMkAlg_surjective (NullProd.scalarIdeal q.Copy)).comp p1.toCopy.symm.surjective
  have hker : I₂ = kerSubmodule fQuot := by
    ext x
    simp only [I₂, Submodule.mem_map, algHomToLinearMap_apply,
      NonUnitalAlgEquiv.toNonUnitalAlgHom_apply, mem_kerSubmodule_iff, fQuot,
      NonUnitalAlgHom.comp_apply, quotientMkAlg_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx, p1.toCopy.symm_apply_apply]; exact hy,
      fun hx => ⟨p1.toCopy.symm x, hx, p1.toCopy.apply_symm_apply x⟩⟩
  let eQuot : (p1.Copy ⧸ I₂) ≃ₙₐ[ℂ] q.Copy := by
    let eKer : (p1.Copy ⧸ I₂) ≃ₙₐ[ℂ] (p1.Copy ⧸ kerSubmodule fQuot) :=
      { (Submodule.quotEquivOfEq _ _ hker).toAddEquiv with
        map_mul' := fun x y => by
          obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
        map_smul' := (Submodule.quotEquivOfEq _ _ hker).map_smul' }
    exact (eKer.trans (quotientKerAlgEquivOfSurjective fQuot hfQuot_surj)).trans
      NullProd.quotientScalarIdealAlgEquiv
  have hqCopy_uniq : HasUniqueAlgebraNorm q.Copy :=
    (exists_algebraNormClasses_eq_singleton_congr q.toCopy).mp hA
  have hQuot2 : ∃ c₁, algebraNormClasses (p1.Copy ⧸ I₂) = {c₁} :=
    (exists_algebraNormClasses_eq_singleton_congr eQuot).mpr hqCopy_uniq
  have hdim : Module.finrank ℂ (I₂ ⧸ I₁.comap I₂.subtype) ≤ 1 := by
    calc
      Module.finrank ℂ (I₂ ⧸ I₁.comap I₂.subtype) ≤ Module.finrank ℂ I₂ :=
        Submodule.finrank_quotient_le _
      _ = Module.finrank ℂ (NullProd.scalarIdeal q.Copy) := eqI₂.symm.finrank_eq
      _ = 1 := NullProd.finrank_scalarIdeal q.Copy
  have hQuot1 : ∃ c, algebraNormClasses (p1.Copy ⧸ I₁) = {c} :=
    unique_algebraNorm_quotient_of_tower_of_dim_le_one (I₁ := I₁) (I₂ := I₂) bot_le hQuot2 hdim
  have hCopyUniq : HasUniqueAlgebraNorm p1.Copy :=
    (exists_algebraNormClasses_eq_singleton_congr (quotientBotAlgEquiv p1.Copy)).mp hQuot1
  have hNullCopy : HasUniqueAlgebraNorm (NullProd q.Copy) :=
    (exists_algebraNormClasses_eq_singleton_congr p1.toCopy).mpr hCopyUniq
  exact (exists_algebraNormClasses_eq_singleton_congr (NullProd.congrAlgEquiv q.toCopy)).mpr
    hNullCopy

/-- If $\mathcal{A}$ has a unique algebra norm and admits at least one complete algebra norm, then
$\mathcal{A} / \mathcal{A}^2$ is finite-dimensional. -/
theorem finiteDimensional_quotient_algSquare_of_unique
    {A : Type*} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (hA : HasUniqueAlgebraNorm A) (hAc : (completeAlgebraNormClasses A).Nonempty) :
    FiniteDimensional ℂ (A ⧸ algSquare A) := by
  by_contra hnot
  have hinf : (algebraNormClasses (NullProd A)).Infinite :=
    (infinite_completeAlgebraNormClasses_nullProd_of_nonempty hnot hAc).mono (Set.subset_univ _)
  obtain ⟨c, hc⟩ := hasUniqueAlgebraNorm_nullProd_of_unique hA hAc
  rw [hc] at hinf
  exact hinf (Set.finite_singleton c)

/-- If $\mathcal{A}$ is a complex normed algebra with a unique algebra norm and at least one
complete algebra norm, and $\mathcal{A}^2$ is dense in $\mathcal{A}$, then
$\mathcal{A}^2 = \mathcal{A}$. -/
theorem algSquare_eq_top_of_unique_of_dense
    {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (hA : HasUniqueAlgebraNorm A) (hAc : (completeAlgebraNormClasses A).Nonempty)
    (hdense : Dense (algSquare A : Set A)) :
    algSquare A = ⊤ := by
  have _ : FiniteDimensional ℂ (A ⧸ algSquare A) :=
    finiteDimensional_quotient_algSquare_of_unique hA hAc
  by_contra hne_top
  let Q := A ⧸ algSquare A
  let bQ := Module.Basis.ofVectorSpace ℂ Q
  have hnonempty : Nonempty (Module.Basis.ofVectorSpaceIndex ℂ Q) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    apply hne_top
    rw [eq_top_iff]
    intro a _
    rw [← Submodule.Quotient.mk_eq_zero (algSquare A)]
    have hrepr := (bQ.sum_repr (Submodule.Quotient.mk a : Q)).symm
    have hempty_sum : (∑ i : Module.Basis.ofVectorSpaceIndex ℂ Q,
        bQ.repr (Submodule.Quotient.mk a : Q) i • bQ i) = 0 :=
      Finset.sum_eq_zero fun i _ => False.elim (hempty.false i)
    exact hrepr.trans hempty_sum
  obtain ⟨i₀⟩ := hnonempty
  let ψ : Q →ₗ[ℂ] ℂ := bQ.coord i₀
  let φ : A →ₗ[ℂ] ℂ := ψ.comp (algSquare A).mkQ
  have hφ_sq : ∀ x ∈ algSquare A, φ x = 0 := by
    intro x hx
    have hmk0 : (algSquare A).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero (algSquare A)).mpr hx
    simp only [φ, LinearMap.comp_apply, hmk0, map_zero]
  obtain ⟨x₀, hx₀⟩ := Submodule.Quotient.mk_surjective (algSquare A) (bQ i₀)
  have hφ_x₀ : φ x₀ = 1 := by
    have hmkx : (algSquare A).mkQ x₀ = bQ i₀ := hx₀
    simp only [φ, ψ, LinearMap.comp_apply, hmkx, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same]
  let p : NonUnitalAlgebraNorm A :=
    { toFun := fun a => ‖a‖ + ‖φ a‖
      map_zero' := by simp
      add_le' := fun a b => by
        simp only [map_add]
        linarith [norm_add_le a b, norm_add_le (φ a) (φ b)]
      neg' := fun a => by simp
      mul_le' := fun a b => by
        rw [hφ_sq (a * b) (mul_mem_algSquare a b), norm_zero, add_zero]
        exact (norm_mul_le a b).trans
          (by nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (φ a), norm_nonneg (φ b)])
      eq_zero_of_map_eq_zero' := fun a ha =>
        norm_eq_zero.mp (by linarith [norm_nonneg a, norm_nonneg (φ a)])
      smul' := fun c a => by
        simp only [map_smul, smul_eq_mul, norm_smul, norm_mul, mul_add] }
  obtain ⟨C₁, hC₁, _, _, hbnd⟩ :=
    (hasUniqueAlgebraNorm_iff_forall_equiv_ofNorm.mp hA) p
  have hφ_cont : Continuous φ := by
    refine AddMonoidHomClass.continuous_of_bound φ.toAddMonoidHom C₁ fun a => ?_
    have ha : ‖a‖ + ‖φ a‖ ≤ C₁ * ‖a‖ := (hbnd a).1
    change ‖φ a‖ ≤ C₁ * ‖a‖
    linarith [norm_nonneg a]
  have hker_closed : IsClosed (LinearMap.ker φ : Set A) :=
    isClosed_singleton.preimage hφ_cont
  have hsub_ker : (algSquare A : Set A) ⊆ (LinearMap.ker φ : Set A) := fun x hx =>
    LinearMap.mem_ker.mpr (hφ_sq x hx)
  have hmem_ker : x₀ ∈ LinearMap.ker φ := by
    have hcl : (x₀ : A) ∈ closure (algSquare A : Set A) := hdense x₀
    exact (hker_closed.closure_subset_iff.mpr hsub_ker) hcl
  rw [LinearMap.mem_ker, hφ_x₀] at hmem_ker
  exact one_ne_zero hmem_ker

/-- Specialization of `algSquare_eq_top_of_unique_of_dense` when `A` is complete under its ambient
norm. -/
theorem algSquare_eq_top_of_unique_of_dense_of_completeSpace
    {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (hA : HasUniqueAlgebraNorm A) (hdense : Dense (algSquare A : Set A)) :
    algSquare A = ⊤ :=
  algSquare_eq_top_of_unique_of_dense hA completeAlgebraNormClasses_nonempty hdense

end Corollary2_18

/-! ### 4. Section 3 Examples -/

/-! #### Example 3.1: Non-faithful right ideal in $M_2(\mathbb{C})$ -/

/-- $M_2(\mathbb{C})$ is a faithful complex algebra. -/
theorem isFaithfulAlgebra_matrixTwo : IsFaithfulAlgebra (Matrix (Fin 2) (Fin 2) ℂ) := by
  intro A hA
  simpa using hA 1

/-- The subspace of $2 \times 2$ complex matrices whose second row vanishes. -/
def topRowRightIdeal : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | ∀ j : Fin 2, M 1 j = 0}
  zero_mem' _ := rfl
  add_mem' {A B} hA hB j := by simp [hA j, hB j]
  smul_mem' c {A} hA j := by simp [hA j]

/-- `topRowRightIdeal` is the $\mathbb{C}$-linear span of the two top-row matrix units
`Matrix.single 0 0 1` and `Matrix.single 0 1 1`. -/
theorem topRowRightIdeal_eq_span :
    topRowRightIdeal =
      Submodule.span ℂ
        ({Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ),
          Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)} : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  apply le_antisymm
  · intro M hM
    have hdecomp : M =
        M 0 0 • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) +
        M 0 1 • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hM 0, hM 1]
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · rw [Submodule.span_le]
    rintro M (rfl | rfl) j <;> simp

/-- `topRowRightIdeal` is closed under right multiplication by $M_2(\mathbb{C})$. -/
theorem topRowRightIdeal_mul_mem_right {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ topRowRightIdeal) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    M * B ∈ topRowRightIdeal := by
  intro j
  simp [Matrix.mul_apply, Fin.sum_univ_two, hM 0, hM 1]

/-- `topRowRightIdeal` is not closed under left multiplication by $M_2(\mathbb{C})$. -/
theorem not_topRowRightIdeal_mul_mem_left :
    ¬ ∀ (B : Matrix (Fin 2) (Fin 2) ℂ) {M : Matrix (Fin 2) (Fin 2) ℂ},
      M ∈ topRowRightIdeal → B * M ∈ topRowRightIdeal := by
  intro hall
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
  have hM : M ∈ topRowRightIdeal := by intro j; simp [M]
  have hBM := hall B hM 0
  simp [B, M, Matrix.mul_apply] at hBM

/-- $M_2(\mathbb{C})$ is not faithful over `topRowRightIdeal`. -/
theorem not_isFaithfulOver_topRowRightIdeal :
    ¬ IsFaithfulOver (Matrix (Fin 2) (Fin 2) ℂ) topRowRightIdeal := by
  intro hfaith
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have hA0 : A = 0 := hfaith A fun M hM => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, hM 0, hM 1]
  have h01 : A 0 1 = (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := congrFun (congrFun hA0 0) 1
  simp [A] at h01

/-- `topRowRightIdeal` is closed under multiplication on both sides within itself, hence forms a
non-unital complex subalgebra of $M_2(\mathbb{C})$. -/
def topRowRightIdealSubalg : NonUnitalSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := topRowRightIdeal
  add_mem' hx hy := topRowRightIdeal.add_mem hx hy
  zero_mem' := topRowRightIdeal.zero_mem
  mul_mem' hA _ := topRowRightIdeal_mul_mem_right hA _
  smul_mem' c {_} hx := topRowRightIdeal.smul_mem c hx

@[simp]
theorem mem_topRowRightIdealSubalg_iff {M : Matrix (Fin 2) (Fin 2) ℂ} :
    M ∈ topRowRightIdealSubalg ↔ M ∈ topRowRightIdeal := Iff.rfl

/-- Viewed as a non-unital complex algebra in its own right, `topRowRightIdealSubalg` is not
faithful (since $E_{12} \cdot M = 0$ for every $M$ in the top-row right ideal). -/
theorem not_isFaithfulAlgebra_topRowRightIdealSubalg :
    ¬ IsFaithfulAlgebra topRowRightIdealSubalg := by
  intro hfaith
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have hA_mem : A ∈ topRowRightIdealSubalg :=
    mem_topRowRightIdealSubalg_iff.mpr fun j => by simp [A]
  have hA0 : (⟨A, hA_mem⟩ : topRowRightIdealSubalg) = 0 := hfaith ⟨A, hA_mem⟩ fun M => by
    have hM : (M : Matrix (Fin 2) (Fin 2) ℂ) ∈ topRowRightIdeal :=
      mem_topRowRightIdealSubalg_iff.mp M.2
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, hM 0, hM 1]
  have h01 : A 0 1 = (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 :=
    congrFun (congrFun (congrArg Subtype.val hA0) 0) 1
  simp [A] at h01

/-! #### Example 3.2: Sequence algebra $\ell^p$ ($1 \le p < \infty$) with pointwise product -/

/-- The sequence space $\ell^p(\mathbb{N}, \mathbb{C})$ endowed with coordinatewise
multiplication. -/
@[ext]
structure LpSeqAlg (p : ℝ≥0∞) where
  /-- Underlying element of `lp (fun _ : ℕ => ℂ) p`. -/
  val : lp (fun _ : ℕ => ℂ) p

namespace LpSeqAlg

section Instances

variable {p : ℝ≥0∞}

theorem val_injective : Function.Injective (LpSeqAlg.val (p := p)) := fun _ _ h => LpSeqAlg.ext h

instance : Zero (LpSeqAlg p) := ⟨⟨0⟩⟩
instance : Add (LpSeqAlg p) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (LpSeqAlg p) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (LpSeqAlg p) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℕ (LpSeqAlg p) := ⟨fun n x => ⟨n • x.val⟩⟩
instance : SMul ℤ (LpSeqAlg p) := ⟨fun n x => ⟨n • x.val⟩⟩
instance : SMul ℂ (LpSeqAlg p) := ⟨fun c x => ⟨c • x.val⟩⟩

@[simp, grind =] theorem val_zero : (0 : LpSeqAlg p).val = 0 := rfl
@[simp, grind =] theorem val_add (x y : LpSeqAlg p) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg (x : LpSeqAlg p) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub (x y : LpSeqAlg p) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_smul (c : ℂ) (x : LpSeqAlg p) : (c • x).val = c • x.val := rfl

/-- Pointwise product of two $\ell^p$ sequences belongs to $\ell^p$ when `1 ≤ p`. -/
theorem mul_memℓp [Fact (1 ≤ p)] (f g : lp (fun _ : ℕ => ℂ) p) :
    Memℓp (fun n : ℕ => (f : ℕ → ℂ) n * (g : ℕ → ℂ) n) p := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  refine Memℓp.mono' (g.property.const_smul ‖f‖) fun n => ?_
  change ‖f n * g n‖ ≤ ‖(‖f‖ : ℂ) * g n‖
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm hp0 f n) (norm_nonneg _)

instance [Fact (1 ≤ p)] : Mul (LpSeqAlg p) :=
  ⟨fun x y => ⟨⟨fun n => x.val n * y.val n, mul_memℓp x.val y.val⟩⟩⟩

@[simp, grind =]
theorem val_mul_apply [Fact (1 ≤ p)] (x y : LpSeqAlg p) (n : ℕ) :
    (x * y).val n = x.val n * y.val n := rfl

instance instNonUnitalCommRing [Fact (1 ≤ p)] : NonUnitalCommRing (LpSeqAlg p) where
  add_assoc a b c := LpSeqAlg.ext (add_assoc a.val b.val c.val)
  zero_add a := LpSeqAlg.ext (zero_add a.val)
  add_zero a := LpSeqAlg.ext (add_zero a.val)
  nsmul n x := n • x
  nsmul_zero x := LpSeqAlg.ext (zero_nsmul x.val)
  nsmul_succ n x := LpSeqAlg.ext (succ_nsmul x.val n)
  zsmul n x := n • x
  zsmul_zero' x := LpSeqAlg.ext (zero_zsmul x.val)
  zsmul_succ' n x := LpSeqAlg.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := LpSeqAlg.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel a := LpSeqAlg.ext (neg_add_cancel a.val)
  add_comm a b := LpSeqAlg.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := LpSeqAlg.ext (sub_eq_add_neg a.val b.val)
  left_distrib _ _ _ := LpSeqAlg.ext (lp.ext (funext fun _ => left_distrib _ _ _))
  right_distrib _ _ _ := LpSeqAlg.ext (lp.ext (funext fun _ => right_distrib _ _ _))
  zero_mul _ := LpSeqAlg.ext (lp.ext (funext fun _ => zero_mul _))
  mul_zero _ := LpSeqAlg.ext (lp.ext (funext fun _ => mul_zero _))
  mul_assoc _ _ _ := LpSeqAlg.ext (lp.ext (funext fun _ => mul_assoc _ _ _))
  mul_comm _ _ := LpSeqAlg.ext (lp.ext (funext fun _ => mul_comm _ _))

instance instNonUnitalNormedCommRing [Fact (1 ≤ p)] : NonUnitalNormedCommRing (LpSeqAlg p) :=
  { instNonUnitalCommRing with
    norm := fun x => ‖x.val‖
    dist := fun x y => ‖x.val - y.val‖
    dist_self := fun x => by simp
    dist_comm := fun x y => norm_sub_rev x.val y.val
    dist_triangle := fun x y z => norm_sub_le_norm_sub_add_norm_sub x.val y.val z.val
    eq_of_dist_eq_zero := fun h => LpSeqAlg.ext (sub_eq_zero.mp (norm_eq_zero.mp h))
    dist_eq := fun x y => by
      change ‖x.val - y.val‖ = ‖(-x + y).val‖
      rw [val_add, val_neg, add_comm (-x.val), ← sub_eq_add_neg, norm_sub_rev]
    norm_mul_le := fun a b => by
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
      change ‖(a * b).val‖ ≤ ‖a.val‖ * ‖b.val‖
      have hle : ‖(a * b).val‖ ≤ ‖‖a.val‖ • b.val‖ := by
        refine lp.norm_mono hp0 fun n => ?_
        change ‖a.val n * b.val n‖ ≤ ‖(‖a.val‖ : ℂ) * b.val n‖
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm hp0 a.val n) (norm_nonneg _)
      exact hle.trans (norm_smul_le ‖a.val‖ b.val) |>.trans_eq (by simp) }

@[simp, grind =]
theorem norm_def [Fact (1 ≤ p)] (x : LpSeqAlg p) : ‖x‖ = ‖x.val‖ := rfl

instance instNormedSpace [Fact (1 ≤ p)] : NormedSpace ℂ (LpSeqAlg p) where
  one_smul x := LpSeqAlg.ext (one_smul ℂ x.val)
  mul_smul c d x := LpSeqAlg.ext (mul_smul c d x.val)
  smul_zero c := LpSeqAlg.ext (smul_zero c)
  smul_add c x y := LpSeqAlg.ext (smul_add c x.val y.val)
  add_smul c d x := LpSeqAlg.ext (add_smul c d x.val)
  zero_smul x := LpSeqAlg.ext (zero_smul ℂ x.val)
  norm_smul_le c x := by
    change ‖(c • x).val‖ ≤ ‖c‖ * ‖x.val‖
    rw [val_smul]
    exact norm_smul_le c x.val

instance instCompleteSpace [Fact (1 ≤ p)] : CompleteSpace (LpSeqAlg p) := by
  let iso : LpSeqAlg p ≃ᵢ lp (fun _ : ℕ => ℂ) p :=
    { toFun := LpSeqAlg.val
      invFun := LpSeqAlg.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        rw [dist_eq_norm, dist_eq_norm]
        rfl }
  exact (IsometryEquiv.completeSpace_iff iso).mpr inferInstance

instance instIsScalarTower [Fact (1 ≤ p)] : IsScalarTower ℂ (LpSeqAlg p) (LpSeqAlg p) where
  smul_assoc c x y := LpSeqAlg.ext (lp.ext (funext fun n => smul_assoc c (x.val n) (y.val n)))

instance instSMulCommClass [Fact (1 ≤ p)] : SMulCommClass ℂ (LpSeqAlg p) (LpSeqAlg p) where
  smul_comm c x y := LpSeqAlg.ext (lp.ext (funext fun n => smul_comm c (x.val n) (y.val n)))

end Instances

end LpSeqAlg

/-- For $1 \le p < \infty$, $\ell^p$ with pointwise multiplication does not have a unique algebra
norm. -/
theorem not_hasUniqueAlgebraNorm_lpSeqAlg {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ¬ HasUniqueAlgebraNorm (LpSeqAlg p) := by
  intro huniq
  let toInfty : LpSeqAlg p →ₙₐ[ℂ] lp (fun _ : ℕ => ℂ) ⊤ :=
    { toFun := fun x => lp.linearMapOfLE ℂ (fun _ : ℕ => ℂ) le_top x.val
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  have hinj : Function.Injective toInfty := by
    intro x y hxy
    refine LpSeqAlg.ext (lp.ext (funext fun n => ?_))
    have hn : (lp.linearMapOfLE ℂ (fun _ : ℕ => ℂ) le_top x.val : lp (fun _ : ℕ => ℂ) ⊤) n =
        (lp.linearMapOfLE ℂ (fun _ : ℕ => ℂ) le_top y.val : lp (fun _ : ℕ => ℂ) ⊤) n :=
      congrArg (fun f : lp (fun _ : ℕ => ℂ) ⊤ => (f : ℕ → ℂ) n) hxy
    simpa using hn
  let qSup : NonUnitalAlgebraNorm (LpSeqAlg p) :=
    (NonUnitalAlgebraNorm.ofNorm (lp (fun _ : ℕ => ℂ) ⊤)).comapOfInjective toInfty hinj
  obtain ⟨_, _, C₂, hC₂, hbnd⟩ :=
    (hasUniqueAlgebraNorm_iff_forall_equiv_ofNorm.mp huniq) qSup
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp
  obtain ⟨N, hN⟩ := exists_nat_gt (C₂ ^ p.toReal)
  let M : ℕ := max N 1
  let sM : LpSeqAlg p := ⟨∑ k ∈ Finset.range M, lp.single p k (1 : ℂ)⟩
  have hnorm_sM : ‖sM‖ ^ p.toReal = (M : ℝ) := by
    change ‖∑ k ∈ Finset.range M, lp.single p k (1 : ℂ)‖ ^ p.toReal = (M : ℝ)
    rw [lp.norm_sum_single hpr]
    simp
  have hqSup_sM : qSup sM ≤ 1 := by
    change ‖toInfty sM‖ ≤ 1
    refine lp.norm_le_of_forall_le zero_le_one fun n => ?_
    change ‖(∑ k ∈ Finset.range M, lp.single p k (1 : ℂ)) n‖ ≤ 1
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_single, Finset.sum_pi_single]
    split_ifs <;> simp
  have hsM_le : ‖sM‖ ≤ C₂ := by
    have h1 : ‖sM‖ ≤ C₂ * qSup sM := by simpa using (hbnd sM).2
    nlinarith
  have hrpow_le : ‖sM‖ ^ p.toReal ≤ C₂ ^ p.toReal :=
    Real.rpow_le_rpow (norm_nonneg _) hsM_le hpr.le
  rw [hnorm_sM] at hrpow_le
  have hNM : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  linarith

/-- For $1 \le p < \infty$, $N(\ell^p)$ contains at least two distinct algebra norm equivalence
classes ($N(\ell^p) > 1$). -/
theorem exists_two_ne_algebraNormClasses_lpSeqAlg {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∃ c₁ ∈ algebraNormClasses (LpSeqAlg p), ∃ c₂ ∈ algebraNormClasses (LpSeqAlg p), c₁ ≠ c₂ := by
  have hnot := not_hasUniqueAlgebraNorm_lpSeqAlg hp
  rw [hasUniqueAlgebraNorm_iff, not_exists] at hnot
  let c₁ := (NonUnitalAlgebraNorm.ofNorm (LpSeqAlg p)).toClass
  have hne : algebraNormClasses (LpSeqAlg p) ≠ {c₁} := hnot c₁
  by_contra hall
  push Not at hall
  apply hne
  ext c
  simp only [Set.mem_singleton_iff]
  exact ⟨fun hc => hall c hc c₁ (mem_algebraNormClasses c₁),
    fun h => h ▸ mem_algebraNormClasses c⟩

/-- For $1 \le p < \infty$, every complete complex algebra norm on $\ell^p$ is equivalent to the
ambient $\ell^p$ norm, so $N_c(\ell^p)$ is a singleton. -/
theorem completeAlgebraNormClasses_lpSeqAlg_eq_singleton {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∃ c, completeAlgebraNormClasses (LpSeqAlg p) = {c} := by
  refine ⟨(NonUnitalAlgebraNorm.ofNorm (LpSeqAlg p)).toClass, Set.ext fun d => ?_⟩
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hd => ?_, fun h => h ▸ mem_completeAlgebraNormClasses_iff.mpr
    (NonUnitalAlgebraNorm.ofNorm_isComplete (LpSeqAlg p))⟩
  rcases hd with ⟨q, rfl, hq_comp⟩
  rw [NonUnitalAlgebraNorm.toClass_eq_iff]
  have _ : CompleteSpace q.Copy := (NonUnitalAlgebraNorm.isComplete_iff q).mp hq_comp
  have hpr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hcoord : ∀ (x : LpSeqAlg p) (n : ℕ), ‖x.val n‖ ≤ q x := by
    intro x n
    by_contra hlt; push Not at hlt
    have hpos : 0 < ‖x.val n‖ := (q.apply_nonneg x).trans_lt hlt
    let z : LpSeqAlg p := (-(x.val n)⁻¹) • x
    have hqz_lt : q z < 1 := by
      rw [show q z = ‖x.val n‖⁻¹ * q x by simp only [z, q.map_smul_eq_mul, norm_neg, norm_inv],
        ← div_eq_inv_mul]; exact (div_lt_one hpos).mpr hlt
    have hz_val : z.val n = -1 := by
      change -(x.val n)⁻¹ * x.val n = -1; rw [neg_mul, inv_mul_cancel₀ (norm_pos_iff.mp hpos)]
    let pows : ℕ → q.Copy := Nat.rec (q.toCopy z) fun _ acc => q.toCopy z * acc
    have hpows_norm : ∀ k : ℕ, ‖pows k‖ ≤ (q z) ^ (k + 1) := Nat.rec (by simp [pows]) fun k ih =>
      (norm_mul_le _ _).trans <| by
        rw [q.norm_toCopy, pow_succ']; exact mul_le_mul_of_nonneg_left ih (q.apply_nonneg z)
    let term : ℕ → q.Copy := fun k => ((-1 : ℂ) ^ (k + 1)) • pows k
    have hsumm : Summable term := Summable.of_norm_bounded (((summable_geometric_of_lt_one
      (q.apply_nonneg z) hqz_lt).mul_left (q z)).congr fun k => (pow_succ' _ k).symm) fun k => by
        simpa [term, norm_smul] using hpows_norm k
    let y : q.Copy := ∑' k : ℕ, term k
    have hy_shift : y = -(q.toCopy z) + -(q.toCopy z * y) := by
      have hmul : ∑' k : ℕ, (q.toCopy z * term k) = q.toCopy z * y := (hsumm.hasSum.map
        (AddMonoidHom.mulLeft (q.toCopy z)) (continuous_const.mul continuous_id)).tsum_eq
      have hcongr : (fun k : ℕ => term (k + 1)) = fun k : ℕ => -(q.toCopy z * term k) := by
        ext k; dsimp only [term, pows]; rw [pow_succ', neg_one_mul, neg_smul, ← mul_smul_comm]
      conv_lhs => rw [show y = ∑' k : ℕ, term k from rfl, hsumm.tsum_eq_zero_add,
        show term 0 = -(q.toCopy z) by simp [term, pows], hcongr, tsum_neg, hmul]
    have hq_zero : q.toCopy z + y + q.toCopy z * y = 0 := by nth_rw 1 [hy_shift]; abel
    have hzero : z.val n + (q.toCopy.symm y).val n + z.val n * (q.toCopy.symm y).val n = 0 := by
      simpa [map_add, map_mul] using congrArg (fun w : q.Copy => (q.toCopy.symm w).val n) hq_zero
    rw [hz_val] at hzero; exact neg_ne_zero.mpr one_ne_zero (by linear_combination hzero)
  let eLin : q.Copy ≃ₗ[ℂ] LpSeqAlg p :=
    { toFun := q.toCopy.symm, invFun := q.toCopy, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_add' := map_add _, map_smul' := map_smul _ }
  have hclosed : ∀ (u : ℕ → q.Copy) (x : q.Copy) (y : LpSeqAlg p),
      Tendsto u atTop (𝓝 x) → Tendsto (eLin.toLinearMap ∘ u) atTop (𝓝 y) → y = eLin x := by
    intro u x y hux huy
    refine LpSeqAlg.ext (lp.ext (funext fun n => ?_))
    have hlim1 : Tendsto (fun k => (eLin (u k)).val n) atTop (𝓝 ((eLin x).val n)) := by
      rw [Metric.tendsto_nhds] at hux ⊢
      refine fun ε hε => (hux ε hε).mono fun k hk => ?_
      rw [dist_eq_norm, ← Pi.sub_apply, ← lp.coeFn_sub, ← LpSeqAlg.val_sub]
      exact (hcoord _ n).trans_lt (q.dist_copy (u k) x ▸ hk)
    have hlim2 : Tendsto (fun k => (eLin (u k)).val n) atTop (𝓝 (y.val n)) := by
      rw [Metric.tendsto_nhds] at huy ⊢
      refine fun ε hε => (huy ε hε).mono fun k hk => ?_
      rw [dist_eq_norm, ← Pi.sub_apply, ← lp.coeFn_sub]
      let f := (eLin (u k)).val - y.val
      exact ((Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hpr).mp <|
        ((f.property.summable hpr).le_tsum n fun _ _ => Real.rpow_nonneg (norm_nonneg _) _).trans_eq
          (lp.norm_rpow_eq_tsum hpr f).symm).trans_lt (by simpa [dist_eq_norm, f] using hk)
    exact (tendsto_nhds_unique hlim1 hlim2).symm
  let eCLM := ContinuousLinearMap.ofSeqClosedGraph hclosed
  let eCLE : q.Copy ≃L[ℂ] LpSeqAlg p := eLin.toContinuousLinearEquivOfContinuous eCLM.continuous
  refine ⟨‖(eCLE.symm : LpSeqAlg p →L[ℂ] q.Copy)‖ + 1, by positivity,
    ‖(eCLE : q.Copy →L[ℂ] LpSeqAlg p)‖ + 1, by positivity, fun x => ⟨?_, ?_⟩⟩
  · have h1 := (eCLE.symm : LpSeqAlg p →L[ℂ] q.Copy).le_opNorm x
    change q x ≤ _ at h1; rw [NonUnitalAlgebraNorm.ofNorm_apply]; nlinarith [norm_nonneg x]
  · have h1 := (eCLE : q.Copy →L[ℂ] LpSeqAlg p).le_opNorm (q.toCopy x)
    rw [q.norm_toCopy] at h1; change ‖x‖ ≤ _ at h1
    rw [NonUnitalAlgebraNorm.ofNorm_apply]; nlinarith [q.apply_nonneg x]

/-- Exact characterization of the algebra square $(\ell^p)^2 = \ell^{p/2}$ for $1 \le p < \infty$:
an element `x : LpSeqAlg p` belongs to `algSquare (LpSeqAlg p)` if and only if its underlying
sequence lies in `Memℓp · (p / 2)`. -/
theorem mem_algSquare_lpSeqAlg_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (x : LpSeqAlg p) :
    x ∈ algSquare (LpSeqAlg p) ↔ Memℓp (x.val : ℕ → ℂ) (p / 2) := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp
  have hr2 : 0 < p.toReal / 2 := half_pos hr
  have hp2_toReal : (p / 2).toReal = p.toReal / 2 := by
    rw [ENNReal.toReal_div]
    norm_num
  constructor
  · intro hx
    rw [memℓp_gen_iff (hp2_toReal.symm ▸ hr2), hp2_toReal]
    induction hx using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, b, rfl⟩
      refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (fun n => ?_)
        ((a.val.property.summable hr).add (b.val.property.summable hr))
      rw [LpSeqAlg.val_mul_apply, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      have h1 : (‖a.val n‖ ^ (p.toReal / 2)) ^ 2 = ‖a.val n‖ ^ p.toReal := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
      have h2 : (‖b.val n‖ ^ (p.toReal / 2)) ^ 2 = ‖b.val n‖ ^ p.toReal := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
      nlinarith [sq_nonneg (‖a.val n‖ ^ (p.toReal / 2) - ‖b.val n‖ ^ (p.toReal / 2))]
    | zero => simp [Real.zero_rpow hr2.ne', summable_zero]
    | add u v _ _ hu hv =>
      refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (fun n => ?_)
        ((hu.add hv).mul_left ((2 : ℝ) ^ (p.toReal / 2)))
      have htri : ‖(u + v).val n‖ ≤ 2 * max ‖u.val n‖ ‖v.val n‖ := by
        rw [LpSeqAlg.val_add, lp.coeFn_add, Pi.add_apply]
        exact (norm_add_le _ _).trans
          (by linarith [le_max_left ‖u.val n‖ ‖v.val n‖, le_max_right ‖u.val n‖ ‖v.val n‖])
      have hpow1 : ‖(u + v).val n‖ ^ (p.toReal / 2) ≤
          (2 : ℝ) ^ (p.toReal / 2) * (max ‖u.val n‖ ‖v.val n‖) ^ (p.toReal / 2) :=
        (Real.rpow_le_rpow (norm_nonneg _) htri hr2.le).trans_eq
          (Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg _)))
      have hmax : (max ‖u.val n‖ ‖v.val n‖) ^ (p.toReal / 2) ≤
          ‖u.val n‖ ^ (p.toReal / 2) + ‖v.val n‖ ^ (p.toReal / 2) := by
        rcases le_total ‖u.val n‖ ‖v.val n‖ with huv | hvu
        · rw [max_eq_right huv]; linarith [Real.rpow_nonneg (norm_nonneg (u.val n)) (p.toReal / 2)]
        · rw [max_eq_left hvu]; linarith [Real.rpow_nonneg (norm_nonneg (v.val n)) (p.toReal / 2)]
      exact hpow1.trans (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg zero_le_two _))
    | smul c u _ hu =>
      refine (hu.mul_left (‖c‖ ^ (p.toReal / 2))).congr fun n => ?_
      rw [LpSeqAlg.val_smul, lp.coeFn_smul, Pi.smul_apply, norm_smul,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  · intro hx
    rw [memℓp_gen_iff (hp2_toReal.symm ▸ hr2), hp2_toReal] at hx
    let bfn : ℕ → ℂ := fun n => ((Real.sqrt ‖x.val n‖ : ℝ) : ℂ)
    let afn : ℕ → ℂ := fun n => if x.val n = 0 then 0 else x.val n / bfn n
    have hbfn_norm : ∀ n : ℕ, ‖bfn n‖ = Real.sqrt ‖x.val n‖ := fun n => by
      simp only [bfn, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (Real.sqrt_nonneg _)
    have hbfn_pow : ∀ n : ℕ, ‖bfn n‖ ^ p.toReal = ‖x.val n‖ ^ (p.toReal / 2) := fun n => by
      rw [hbfn_norm n, Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    have hafn_norm : ∀ n : ℕ, ‖afn n‖ = Real.sqrt ‖x.val n‖ := fun n => by
      dsimp only [afn]
      split_ifs with h0
      · simp [h0]
      · have hpos : 0 < ‖x.val n‖ := norm_pos_iff.mpr h0
        have hsq_pos : 0 < Real.sqrt ‖x.val n‖ := Real.sqrt_pos.mpr hpos
        rw [norm_div, hbfn_norm n, div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hpos.le]
    have hafn_pow : ∀ n : ℕ, ‖afn n‖ ^ p.toReal = ‖x.val n‖ ^ (p.toReal / 2) := fun n => by
      rw [hafn_norm n, Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    have ha_mem : Memℓp afn p := (memℓp_gen_iff hr).mpr (hx.congr fun n => (hafn_pow n).symm)
    have hb_mem : Memℓp bfn p := (memℓp_gen_iff hr).mpr (hx.congr fun n => (hbfn_pow n).symm)
    let a : LpSeqAlg p := ⟨⟨afn, ha_mem⟩⟩
    let b : LpSeqAlg p := ⟨⟨bfn, hb_mem⟩⟩
    have hmul : x = a * b := by
      ext n
      rw [LpSeqAlg.val_mul_apply]
      change x.val n = afn n * bfn n
      dsimp only [afn]
      split_ifs with h0
      · simp [h0]
      · have hpos : 0 < ‖x.val n‖ := norm_pos_iff.mpr h0
        have hb_ne : bfn n ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
        exact (div_mul_cancel₀ _ hb_ne).symm
    rw [hmul]
    exact mul_mem_algSquare a b

/-- For $1 \le p < \infty$, $(\ell^p)^2$ is dense in $\ell^p$. -/
theorem dense_algSquare_lpSeqAlg {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    Dense (algSquare (LpSeqAlg p) : Set (LpSeqAlg p)) := by
  let e : ℕ → LpSeqAlg p := fun k => ⟨lp.single p k (1 : ℂ)⟩
  have he_mem : ∀ (k : ℕ) (c : ℂ), (⟨lp.single p k c⟩ : LpSeqAlg p) ∈ algSquare (LpSeqAlg p) := by
    intro k c
    have heq : (⟨lp.single p k c⟩ : LpSeqAlg p) = (⟨lp.single p k c⟩ : LpSeqAlg p) * e k := by
      ext n
      rw [LpSeqAlg.val_mul_apply]
      by_cases hnk : n = k
      · subst hnk; simp [e]
      · simp [e, hnk]
    rw [heq]
    exact mul_mem_algSquare _ _
  have hval_sum : ∀ (x : LpSeqAlg p) (s : Finset ℕ),
      (∑ k ∈ s, (⟨lp.single p k (x.val k)⟩ : LpSeqAlg p)).val =
        ∑ k ∈ s, lp.single p k (x.val k) := by
    intro x s
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, LpSeqAlg.val_add, ih]
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro x
  have hsum : HasSum (fun k : ℕ => (⟨lp.single p k (x.val k)⟩ : LpSeqAlg p)) x := by
    have hs := lp.hasSum_single hp x.val
    rw [HasSum, Metric.tendsto_nhds] at hs ⊢
    intro ε hε
    filter_upwards [hs ε hε] with s hs_s
    rw [dist_eq_norm, LpSeqAlg.norm_def, LpSeqAlg.val_sub, hval_sum]
    simpa [dist_eq_norm] using hs_s
  refine mem_closure_of_tendsto hsum (Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem _ fun k _ => he_mem k (x.val k)

/-- For $1 \le p < \infty$, $(\ell^p)^2 \subsetneq \ell^p$. -/
theorem algSquare_lpSeqAlg_ne_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    algSquare (LpSeqAlg p) ≠ ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp
  have hr2 : 0 < p.toReal / 2 := half_pos hr
  have hp2_toReal : (p / 2).toReal = p.toReal / 2 := by
    rw [ENNReal.toReal_div]
    norm_num
  let wfn : ℕ → ℂ := fun n => (((n + 1 : ℝ) ^ (-(3 : ℝ) / (2 * p.toReal))) : ℝ)
  have hw_norm : ∀ n : ℕ, ‖wfn n‖ = (n + 1 : ℝ) ^ (-(3 : ℝ) / (2 * p.toReal)) := fun n => by
    simp only [wfn, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hw_mem : Memℓp wfn p := by
    rw [memℓp_gen_iff hr]
    have hcongr : (fun n : ℕ => ‖wfn n‖ ^ p.toReal) =
        fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
      ext n
      rw [hw_norm n, ← Real.rpow_mul (by positivity), Nat.cast_add, Nat.cast_one]
      congr 1; field_simp [hr.ne']
    rw [hcongr]
    refine (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(3 : ℝ) / 2)) 1).mpr ?_
    rw [Real.summable_nat_rpow]; norm_num
  let w : LpSeqAlg p := ⟨⟨wfn, hw_mem⟩⟩
  intro htop
  have hw_sq : Summable fun n : ℕ => ‖w.val n‖ ^ (p.toReal / 2) := by
    have hm := (mem_algSquare_lpSeqAlg_iff hp w).mp (htop ▸ Submodule.mem_top)
    rw [memℓp_gen_iff (hp2_toReal.symm ▸ hr2), hp2_toReal] at hm
    exact hm
  have hcongr2 : (fun n : ℕ => ‖w.val n‖ ^ (p.toReal / 2)) =
      fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) := by
    ext n
    change ‖wfn n‖ ^ (p.toReal / 2) = _
    rw [hw_norm n, ← Real.rpow_mul (by positivity), Nat.cast_add, Nat.cast_one]
    congr 1; field_simp [hr.ne']; norm_num
  rw [hcongr2] at hw_sq
  have hdiv : Summable fun n : ℕ => (n : ℝ) ^ (-(3 : ℝ) / 4) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(3 : ℝ) / 4)) 1).mp hw_sq
  rw [Real.summable_nat_rpow] at hdiv
  norm_num at hdiv

/-! #### Example 3.3: Every ideal of a commutative semisimple algebra is faithful -/

/-- Every two-sided algebra ideal `I` of a commutative Jacobson-semisimple complex algebra `A`
(`TauCeti.nonUnitalJacobson ℂ A = ⊥`) is a faithful algebra. -/
theorem isFaithfulAlgebra_ideal_of_comm_semisimple
    {A : Type*} [NonUnitalCommRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (hsemi : TauCeti.nonUnitalJacobson ℂ A = ⊥) (I : Submodule ℂ A) [IsAlgebraIdeal I] :
    IsFaithfulAlgebra I := by
  intro x hx
  have hxx : (x : A) * (x : A) = 0 := congrArg Subtype.val (hx x)
  have hrad : (x : A) ∈ TauCeti.nonUnitalJacobson ℂ A := by
    rw [TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul]
    intro c z
    rw [isQuasiregular_iff]
    let u : A := c • (x : A) + z * (x : A)
    have huu : u * u = 0 := by
      have h2 : (z * (x : A)) * (x : A) = ((x : A) * (x : A)) * z := by
        rw [mul_assoc, mul_comm z ((x : A) * (x : A))]
      have h3 : (z * (x : A)) * (z * (x : A)) = ((x : A) * (x : A)) * (z * z) := by
        rw [mul_comm z (x : A), mul_assoc, ← mul_assoc z (x : A) z, mul_comm z (x : A),
          mul_assoc (x : A) z z, ← mul_assoc]
      dsimp [u]
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_mul_assoc, mul_smul_comm, mul_comm (x : A) (z * (x : A)), h2, h3]
      simp only [hxx, smul_zero, zero_mul, add_zero]
    refine ⟨-u, ?_, ?_⟩
    · rw [mul_neg, huu, neg_zero, add_zero, neg_add_cancel]
    · rw [neg_mul, huu, neg_zero, add_zero, add_neg_cancel]
  rw [hsemi, TwoSidedIdeal.mem_bot] at hrad
  exact Subtype.ext hrad

end Papers.arxiv_2301_03948

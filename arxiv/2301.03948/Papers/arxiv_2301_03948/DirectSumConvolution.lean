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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct-Sum and Convolution Product Algebras: Faithfulness and Uniqueness of Norm

This module formalizes Section 2.1 (the direct-sum product algebra
$\mathcal{A} \times_d \mathcal{B}$) and Section 2.2 (the convolution product algebra
$\mathcal{A} \times_c \mathcal{I}$) of Dedania and Patel, establishing their Banach algebra
norms, ideal-quotient decompositions, faithfulness characterizations, and uniqueness-of-norm
theorems under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_03948.DirectSumProd`: the direct-sum product algebra
  $\mathcal{A} \times_d \mathcal{B}$ for a non-unital complex algebra `A` and a non-unital
  subalgebra `B`, together with `directSumProdAlgEquivProd : DirectSumProd A B ≃ₙₐ[ℂ] A × B`,
  `DirectSumProd.normOne`, `DirectSumProd.normOne_isComplete`, `DirectSumProd.normMaxAdd`,
  `DirectSumProd.normMaxAdd_equiv_normOne`, `DirectSumProd.vecNormMaxSub`,
  `not_submultiplicative_vecNormMaxSub`, and
  `not_definition_2_2_vecNormMaxSub_submultiplicative`.
- `Papers.arxiv_2301_03948.DirectSumProd.leftIdeal`,
  `Papers.arxiv_2301_03948.DirectSumProd.leftIdealAlgEquiv`,
  `Papers.arxiv_2301_03948.DirectSumProd.quotientLeftIdealAlgEquiv`,
  `Papers.arxiv_2301_03948.isFaithfulAlgebra_directSumProd_iff`, and
  `Papers.arxiv_2301_03948.hasUniqueAlgebraNorm_directSumProd_iff`.
- `Papers.arxiv_2301_03948.ConvolutionProd`: the convolution product algebra
  $\mathcal{A} \times_c \mathcal{I}$ for a non-unital complex algebra `A` and a two-sided algebra
  ideal `I`, together with `ConvolutionProd.normOne`, `ConvolutionProd.normOne_isComplete`,
  `ConvolutionProd.diagIdeal`, `ConvolutionProd.diagIdealAlgEquiv`,
  `ConvolutionProd.quotientDiagIdealAlgEquiv`,
  `Papers.arxiv_2301_03948.isFaithfulAlgebra_convolutionProd_iff`,
  `Papers.arxiv_2301_03948.hasUniqueAlgebraNorm_of_convolutionProd`, and
  `Papers.arxiv_2301_03948.hasUniqueAlgebraNorm_convolutionProd_of_quotient_and_idealSelf`.

## Source correspondence

- `Article_JGP_.tex` (`arXiv:2301.03948v1`), Section 2:
  - Definition 2.2 (, lines 77–80): `DirectSumProd`,
    `directSumProdAlgEquivProd`, `DirectSumProd.normOne`, `DirectSumProd.normMaxAdd`,
    `DirectSumProd.vecNormMaxSub` (refuted submultiplicativity:
    `not_definition_2_2_vecNormMaxSub_submultiplicative`).
  - Remark 2.3(i)–(iv) (lines 82–87): `DirectSumProd.normOne_isComplete`,
    `DirectSumProd.instIsClosedLeftIdeal`, `DirectSumProd.leftIdealAlgEquiv`,
    `DirectSumProd.quotientLeftIdealAlgEquiv`, `DirectSumProd.vecNormMaxSub_le_normOne`,
    `DirectSumProd.normOne_le_three_mul_vecNormMaxSub`.
  - Lemma 2.4 (lines 89–95): `isFaithfulAlgebra_directSumProd_iff`.
  - Theorem 2.5 (, lines 97–104):
    `hasUniqueAlgebraNorm_directSumProd_iff`.
  - Definition 2.6 (, lines 107–109): `ConvolutionProd`.
  - Remark 2.7(i)–(ii) (lines 111–114): `ConvolutionProd.instIsClosedDiagIdeal`,
    `ConvolutionProd.diagIdealAlgEquiv`, `ConvolutionProd.quotientDiagIdealAlgEquiv`.
  - Lemma 2.8 (lines 116–122): `isFaithfulAlgebra_convolutionProd_iff`.
  - Lemma 2.9 (lines 124–130): `hasUniqueAlgebraNorm_of_convolutionProd`.
  - Theorem 2.10 (lines 132–140): `hasUniqueAlgebraNorm_convolutionProd_of_quotient_and_idealSelf`.

## Formalization notes

In Definition 2.2 (, line 79 of `Article_JGP_.tex`, `arXiv:2301.03948v1`),
the functional $|(a, b)| = \max\{\|a - b\|, \|b\|\}$ is stated to be an algebra norm on
$\mathcal{A} \times_d \mathcal{B}$. It is a complex vector-space norm equivalent to
$\|(a, b)\|_1 = \|a\| + \|b\|$ (`DirectSumProd.vecNormMaxSub`), but fails submultiplicativity
(`not_definition_2_2_vecNormMaxSub_submultiplicative` via `not_submultiplicative_vecNormMaxSub` on
$\mathbb{C} \times_d \mathbb{C}$ at $(1, 1)$, where $|(1, 1)| = 1$ while
$|(1, 1) \times_d (1, 1)| = |(3, 1)| = 2 > 1$). Replacing $a - b$ by $a + b$
yields the genuine submultiplicative algebra norm `DirectSumProd.normMaxAdd`, which is equivalent to
`DirectSumProd.normOne` (`DirectSumProd.normMaxAdd_equiv_normOne`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_03948

/-! ### 1. Direct-sum product algebra $\mathcal{A} \times_d \mathcal{B}$ -/

/-- The direct-sum product algebra $\mathcal{A} \times_d \mathcal{B}$ of a non-unital complex
algebra `A` and a non-unital subalgebra `B`, with pointwise linear operations and multiplication
$(a, b) \times_d (c, d) = (ac + ad + bc, bd)$. -/
@[ext]
structure DirectSumProd (A : Type*) [NonUnitalRing A] [Module ℂ A]
    (B : NonUnitalSubalgebra ℂ A) where
  /-- First coordinate in `A`. -/
  fst : A
  /-- Second coordinate in `B`. -/
  snd : B

namespace DirectSumProd

section Algebraic

variable {A : Type*} [NonUnitalRing A] [Module ℂ A] {B : NonUnitalSubalgebra ℂ A}

/-- Non-unital ring structure on `DirectSumProd A B`. -/
instance instNonUnitalRing : NonUnitalRing (DirectSumProd A B) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  mul x y := ⟨x.fst * y.fst + x.fst * (y.snd : A) + (x.snd : A) * y.fst, x.snd * y.snd⟩
  add_assoc _ _ _ := DirectSumProd.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := DirectSumProd.ext (zero_add _) (zero_add _)
  add_zero _ := DirectSumProd.ext (add_zero _) (add_zero _)
  nsmul_zero _ := DirectSumProd.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := DirectSumProd.ext (succ_nsmul _ _) (succ_nsmul _ _)
  sub_eq_add_neg _ _ := DirectSumProd.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul_zero' _ := DirectSumProd.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := DirectSumProd.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := DirectSumProd.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := DirectSumProd.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := DirectSumProd.ext (add_comm _ _) (add_comm _ _)
  left_distrib x y z := DirectSumProd.ext (by
    change x.fst * (y.fst + z.fst) + x.fst * ((y.snd : A) + (z.snd : A)) +
      (x.snd : A) * (y.fst + z.fst) =
      (x.fst * y.fst + x.fst * (y.snd : A) + (x.snd : A) * y.fst) +
        (x.fst * z.fst + x.fst * (z.snd : A) + (x.snd : A) * z.fst)
    noncomm_ring) (left_distrib _ _ _)
  right_distrib x y z := DirectSumProd.ext (by
    change (x.fst + y.fst) * z.fst + (x.fst + y.fst) * (z.snd : A) +
      ((x.snd : A) + (y.snd : A)) * z.fst =
      (x.fst * z.fst + x.fst * (z.snd : A) + (x.snd : A) * z.fst) +
        (y.fst * z.fst + y.fst * (z.snd : A) + (y.snd : A) * z.fst)
    noncomm_ring) (right_distrib _ _ _)
  zero_mul x := DirectSumProd.ext (by change 0 * x.fst + 0 * (x.snd : A) + 0 * x.fst = 0; simp)
    (zero_mul _)
  mul_zero x := DirectSumProd.ext (by change x.fst * 0 + x.fst * 0 + (x.snd : A) * 0 = 0; simp)
    (mul_zero _)
  mul_assoc x y z := DirectSumProd.ext (by
    change (x.fst * y.fst + x.fst * (y.snd : A) + (x.snd : A) * y.fst) * z.fst +
      (x.fst * y.fst + x.fst * (y.snd : A) + (x.snd : A) * y.fst) * (z.snd : A) +
      ((x.snd : A) * (y.snd : A)) * z.fst =
      x.fst * (y.fst * z.fst + y.fst * (z.snd : A) + (y.snd : A) * z.fst) +
        x.fst * ((y.snd : A) * (z.snd : A)) +
        (x.snd : A) * (y.fst * z.fst + y.fst * (z.snd : A) + (y.snd : A) * z.fst)
    noncomm_ring) (mul_assoc _ _ _)

/-- Complex scalar multiplication on `DirectSumProd A B`. -/
instance instSMulComplex : SMul ℂ (DirectSumProd A B) where
  smul c x := ⟨c • x.fst, c • x.snd⟩

/-- Complex vector space structure on `DirectSumProd A B`. -/
instance instModuleComplex : Module ℂ (DirectSumProd A B) where
  one_smul x := DirectSumProd.ext (one_smul ℂ x.fst) (one_smul ℂ x.snd)
  mul_smul c d x := DirectSumProd.ext (mul_smul c d x.fst) (mul_smul c d x.snd)
  smul_zero c := DirectSumProd.ext (smul_zero c) (smul_zero c)
  smul_add c x y := DirectSumProd.ext (smul_add c x.fst y.fst) (smul_add c x.snd y.snd)
  add_smul c d x := DirectSumProd.ext (add_smul c d x.fst) (add_smul c d x.snd)
  zero_smul x := DirectSumProd.ext (zero_smul ℂ x.fst) (zero_smul ℂ x.snd)

/-- Left scalar associativity on `DirectSumProd A B`. -/
instance instIsScalarTower [IsScalarTower ℂ A A] :
    IsScalarTower ℂ (DirectSumProd A B) (DirectSumProd A B) where
  smul_assoc c x y := by
    refine DirectSumProd.ext ?_ (smul_assoc c x.snd y.snd)
    change (c • x.fst) * y.fst + (c • x.fst) * (y.snd : A) + (c • (x.snd : A)) * y.fst =
      c • (x.fst * y.fst + x.fst * (y.snd : A) + (x.snd : A) * y.fst)
    rw [smul_add, smul_add, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]

/-- Right scalar commutativity on `DirectSumProd A B`. -/
instance instSMulCommClass [SMulCommClass ℂ A A] :
    SMulCommClass ℂ (DirectSumProd A B) (DirectSumProd A B) where
  smul_comm c x y := by
    refine DirectSumProd.ext ?_ (smul_comm c x.snd y.snd)
    change c • (x.fst * y.fst + x.fst * (y.snd : A) + (x.snd : A) * y.fst) =
      x.fst * (c • y.fst) + x.fst * (c • (y.snd : A)) + (x.snd : A) * (c • y.fst)
    rw [smul_add, smul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm]

@[simp, grind =] theorem fst_zero : (0 : DirectSumProd A B).fst = 0 := rfl
@[simp, grind =] theorem snd_zero : (0 : DirectSumProd A B).snd = 0 := rfl
@[simp, grind =] theorem fst_add (x y : DirectSumProd A B) : (x + y).fst = x.fst + y.fst := rfl
@[simp, grind =] theorem snd_add (x y : DirectSumProd A B) : (x + y).snd = x.snd + y.snd := rfl
@[simp, grind =] theorem fst_neg (x : DirectSumProd A B) : (-x).fst = -x.fst := rfl
@[simp, grind =] theorem snd_neg (x : DirectSumProd A B) : (-x).snd = -x.snd := rfl
@[simp, grind =] theorem fst_sub (x y : DirectSumProd A B) : (x - y).fst = x.fst - y.fst := rfl
@[simp, grind =] theorem snd_sub (x y : DirectSumProd A B) : (x - y).snd = x.snd - y.snd := rfl
@[simp, grind =] theorem fst_smul (c : ℂ) (x : DirectSumProd A B) : (c • x).fst = c • x.fst := rfl
@[simp, grind =] theorem snd_smul (c : ℂ) (x : DirectSumProd A B) : (c • x).snd = c • x.snd := rfl

@[simp, grind =]
theorem fst_mul (x y : DirectSumProd A B) :
    (x * y).fst = x.fst * y.fst + x.fst * (y.snd : A) + (x.snd : A) * y.fst := rfl

@[simp, grind =]
theorem snd_mul (x y : DirectSumProd A B) : (x * y).snd = x.snd * y.snd := rfl

/-- Specialization of the direct-sum product to unitization coordinates `(a, algebraMap ℂ E α)`
and `(c, algebraMap ℂ E β)` in a unital complex algebra `E` (Definition 2.2, `Article_JGP_.tex`,
line 79): `(a, α • 1) ×_d (c, β • 1) = (ac + β • a + α • c, (α * β) • 1)`. -/
theorem mul_unitization_coords {E : Type*} [Ring E] [Algebra ℂ E]
    (B : NonUnitalSubalgebra ℂ E) (h1 : (1 : E) ∈ B) (a c : E) (α β : ℂ) :
    (⟨a, ⟨algebraMap ℂ E α, by
      rw [Algebra.algebraMap_eq_smul_one]
      exact B.smul_mem α h1⟩⟩ : DirectSumProd E B) *
      ⟨c, ⟨algebraMap ℂ E β, by
        rw [Algebra.algebraMap_eq_smul_one]
        exact B.smul_mem β h1⟩⟩ =
      ⟨a * c + β • a + α • c, ⟨algebraMap ℂ E (α * β), by
        rw [Algebra.algebraMap_eq_smul_one]
        exact B.smul_mem (α * β) h1⟩⟩ := by
  ext
  · simp only [fst_mul, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      smul_mul_assoc, one_mul]
  · simp only [snd_mul, MulMemClass.coe_mul, map_mul]

end Algebraic

end DirectSumProd

section DirectSumIsomorphism

variable (A : Type*) [NonUnitalRing A] [Module ℂ A] (B : NonUnitalSubalgebra ℂ A)

/-- Canonical non-unital $\mathbb{C}$-algebra isomorphism
`DirectSumProd A B ≃ₙₐ[ℂ] A × B` sending `(a, b)` to `(a + b, b)` and `(x, y)` to `(x - y, y)`. -/
def directSumProdAlgEquivProd : DirectSumProd A B ≃ₙₐ[ℂ] A × B where
  toFun x := (x.fst + (x.snd : A), x.snd)
  invFun p := ⟨p.1 - (p.2 : A), p.2⟩
  left_inv x := DirectSumProd.ext (add_sub_cancel_right _ _) rfl
  right_inv p := Prod.ext (sub_add_cancel _ _) rfl
  map_mul' x y := Prod.ext (by
    change (x.fst * y.fst + x.fst * (y.snd : A) + (x.snd : A) * y.fst) +
      ((x.snd : A) * (y.snd : A)) = (x.fst + (x.snd : A)) * (y.fst + (y.snd : A))
    noncomm_ring) rfl
  map_add' x y := Prod.ext (by
    change (x.fst + y.fst) + ((x.snd : A) + (y.snd : A)) =
      (x.fst + (x.snd : A)) + (y.fst + (y.snd : A))
    abel) rfl
  map_smul' c x := Prod.ext (by
    change c • x.fst + c • (x.snd : A) = c • (x.fst + (x.snd : A))
    rw [smul_add]) rfl

@[simp, grind =]
theorem directSumProdAlgEquivProd_apply (x : DirectSumProd A B) :
    directSumProdAlgEquivProd A B x = (x.fst + (x.snd : A), x.snd) := rfl

@[simp, grind =]
theorem directSumProdAlgEquivProd_symm_apply (p : A × B) :
    (directSumProdAlgEquivProd A B).symm p = ⟨p.1 - (p.2 : A), p.2⟩ := rfl

end DirectSumIsomorphism

namespace DirectSumProd

section Normed

variable (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A] (B : NonUnitalSubalgebra ℂ A)

/-- Ambient norm on `DirectSumProd A B` given by `‖x.fst‖ + ‖(x.snd : A)‖`. -/
instance instNorm : Norm (DirectSumProd A B) where
  norm x := ‖x.fst‖ + ‖(x.snd : A)‖

@[simp, grind =]
theorem norm_eq (x : DirectSumProd A B) : ‖x‖ = ‖x.fst‖ + ‖(x.snd : A)‖ := rfl

/-- Non-unital normed ring structure on `DirectSumProd A B` induced by `‖x.fst‖ + ‖(x.snd : A)‖`. -/
instance instNonUnitalNormedRing : NonUnitalNormedRing (DirectSumProd A B) :=
  { instNonUnitalRing, instNorm A B with
    dist := fun x y => ‖-x.fst + y.fst‖ + ‖(-(x.snd : A) + (y.snd : A))‖
    dist_self := fun x => by simp
    dist_comm := fun x y => by
      have h1 : -x.fst + y.fst = -(-y.fst + x.fst) := by abel
      have h2 : -(x.snd : A) + (y.snd : A) = -(-(y.snd : A) + (x.snd : A)) := by abel
      rw [h1, h2, norm_neg, norm_neg]
    dist_triangle := fun x y z => by
      have h1 : -x.fst + z.fst = (-x.fst + y.fst) + (-y.fst + z.fst) := by abel
      have h2 : -(x.snd : A) + (z.snd : A) =
          (-(x.snd : A) + (y.snd : A)) + (-(y.snd : A) + (z.snd : A)) := by abel
      rw [h1, h2]
      linarith [norm_add_le (-x.fst + y.fst) (-y.fst + z.fst),
        norm_add_le (-(x.snd : A) + (y.snd : A)) (-(y.snd : A) + (z.snd : A))]
    eq_of_dist_eq_zero := fun {x y} h => by
      have hf : -x.fst + y.fst = 0 := norm_eq_zero.mp (by
        linarith [norm_nonneg (-x.fst + y.fst), norm_nonneg (-(x.snd : A) + (y.snd : A))])
      have hs : -(x.snd : A) + (y.snd : A) = 0 := norm_eq_zero.mp (by
        linarith [norm_nonneg (-x.fst + y.fst), norm_nonneg (-(x.snd : A) + (y.snd : A))])
      exact DirectSumProd.ext (neg_add_eq_zero.mp hf) (Subtype.ext (neg_add_eq_zero.mp hs))
    dist_eq := fun _ _ => rfl
    norm_mul_le := fun x y => by
      change ‖x.fst * y.fst + x.fst * (y.snd : A) + (x.snd : A) * y.fst‖ +
        ‖(x.snd : A) * (y.snd : A)‖ ≤
        (‖x.fst‖ + ‖(x.snd : A)‖) * (‖y.fst‖ + ‖(y.snd : A)‖)
      have h1 := norm_add_le (x.fst * y.fst + x.fst * (y.snd : A)) ((x.snd : A) * y.fst)
      have h2 := norm_add_le (x.fst * y.fst) (x.fst * (y.snd : A))
      have hm1 := norm_mul_le x.fst y.fst
      have hm2 := norm_mul_le x.fst (y.snd : A)
      have hm3 := norm_mul_le (x.snd : A) y.fst
      have hm4 := norm_mul_le (x.snd : A) (y.snd : A)
      nlinarith }

/-- Complex normed vector space structure on `DirectSumProd A B`. -/
instance instNormedSpace : NormedSpace ℂ (DirectSumProd A B) where
  norm_smul_le c x := by
    change ‖c • x.fst‖ + ‖c • (x.snd : A)‖ ≤ ‖c‖ * (‖x.fst‖ + ‖(x.snd : A)‖)
    rw [norm_smul, norm_smul, ← mul_add]

/-- Completeness of `DirectSumProd A B` when `A` is complete and `B` is closed in `A`. -/
instance instCompleteSpace [CompleteSpace A] [IsClosed (B : Set A)] :
    CompleteSpace (DirectSumProd A B) := by
  have _ : CompleteSpace B := ‹IsClosed (B : Set A)›.completeSpace_coe
  let e : DirectSumProd A B → A × B := fun x => (x.fst, x.snd)
  have hLip : LipschitzWith 1 e := LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, Prod.norm_def, norm_eq]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hAnti : AntilipschitzWith 2 e := AntilipschitzWith.of_le_mul_dist fun x y => by
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm, Prod.norm_def, norm_eq]
    have h1 : ‖(x - y).fst‖ ≤ max ‖(e x - e y).1‖ ‖(e x - e y).2‖ := le_max_left _ _
    have h2 : ‖((x - y).snd : A)‖ ≤ max ‖(e x - e y).1‖ ‖(e x - e y).2‖ := le_max_right _ _
    linarith
  have hsurj : Function.Surjective e := fun p => ⟨⟨p.1, p.2⟩, rfl⟩
  exact ((hAnti.isUniformEmbedding hLip.uniformContinuous).isUniformInducing.completeSpace_congr
    hsurj).mpr inferInstance

/-- The $\ell^1$-type algebra norm `‖x.fst‖ + ‖(x.snd : A)‖` on `DirectSumProd A B`. -/
def normOne : NonUnitalAlgebraNorm (DirectSumProd A B) :=
  NonUnitalAlgebraNorm.ofNorm (DirectSumProd A B)

@[simp, grind =]
theorem normOne_apply (x : DirectSumProd A B) : normOne A B x = ‖x.fst‖ + ‖(x.snd : A)‖ := rfl

/-- When `A` is complete and `B` is closed in `A`, `DirectSumProd.normOne A B` is a complete
algebra norm. -/
theorem normOne_isComplete [CompleteSpace A] [IsClosed (B : Set A)] :
    (normOne A B).IsComplete :=
  NonUnitalAlgebraNorm.ofNorm_isComplete (DirectSumProd A B)

/-- The repaired max algebra norm `max ‖x.fst + (x.snd : A)‖ ‖(x.snd : A)‖` on
`DirectSumProd A B` (pullback of the product norm along `directSumProdAlgEquivProd A B`). -/
def normMaxAdd : NonUnitalAlgebraNorm (DirectSumProd A B) :=
  (NonUnitalAlgebraNorm.ofNorm (A × B)).comapOfInjective
    (directSumProdAlgEquivProd A B).toNonUnitalAlgHom
    (directSumProdAlgEquivProd A B).injective

@[simp, grind =]
theorem normMaxAdd_apply (x : DirectSumProd A B) :
    normMaxAdd A B x = max ‖x.fst + (x.snd : A)‖ ‖(x.snd : A)‖ := rfl

/-- `DirectSumProd.normMaxAdd A B` is equivalent as an algebra norm to
`DirectSumProd.normOne A B`. -/
theorem normMaxAdd_equiv_normOne : (normMaxAdd A B).Equiv (normOne A B) := by
  refine ⟨1, one_pos, 3, by norm_num, fun x => ⟨?_, ?_⟩⟩
  · rw [one_mul, normMaxAdd_apply, normOne_apply]
    exact max_le ((norm_add_le _ _).trans_eq rfl) (le_add_of_nonneg_left (norm_nonneg _))
  · rw [normMaxAdd_apply, normOne_apply]
    have ha : ‖x.fst‖ ≤ ‖x.fst + (x.snd : A)‖ + ‖(x.snd : A)‖ := by
      simpa using norm_sub_le (x.fst + (x.snd : A)) (x.snd : A)
    have h1 : ‖x.fst + (x.snd : A)‖ ≤ max ‖x.fst + (x.snd : A)‖ ‖(x.snd : A)‖ := le_max_left _ _
    have h2 : ‖(x.snd : A)‖ ≤ max ‖x.fst + (x.snd : A)‖ ‖(x.snd : A)‖ := le_max_right _ _
    linarith

/-- The complex vector-space seminorm `max ‖x.fst - (x.snd : A)‖ ‖(x.snd : A)‖` on
`DirectSumProd A B`. -/
def vecNormMaxSub : Seminorm ℂ (DirectSumProd A B) where
  toFun x := max ‖x.fst - (x.snd : A)‖ ‖(x.snd : A)‖
  map_zero' := by simp
  add_le' x y := by
    have heq : (x + y).fst - ((x + y).snd : A) = (x.fst - (x.snd : A)) + (y.fst - (y.snd : A)) := by
      change (x.fst + y.fst) - ((x.snd : A) + (y.snd : A)) = _; abel
    have h1 : ‖(x + y).fst - ((x + y).snd : A)‖ ≤
        max ‖x.fst - (x.snd : A)‖ ‖(x.snd : A)‖ + max ‖y.fst - (y.snd : A)‖ ‖(y.snd : A)‖ := by
      rw [heq]; exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    have h2 : ‖((x + y).snd : A)‖ ≤
        max ‖x.fst - (x.snd : A)‖ ‖(x.snd : A)‖ + max ‖y.fst - (y.snd : A)‖ ‖(y.snd : A)‖ := by
      change ‖(x.snd : A) + (y.snd : A)‖ ≤ _
      exact (norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
    exact max_le h1 h2
  neg' x := by
    have heq : (-x).fst - ((-x).snd : A) = -(x.fst - (x.snd : A)) := by
      change -x.fst - -(x.snd : A) = _; abel
    rw [heq, norm_neg]
    change max ‖x.fst - (x.snd : A)‖ ‖-(x.snd : A)‖ = max ‖x.fst - (x.snd : A)‖ ‖(x.snd : A)‖
    rw [norm_neg]
  smul' c x := by
    have heq : (c • x).fst - ((c • x).snd : A) = c • (x.fst - (x.snd : A)) := by
      change c • x.fst - c • (x.snd : A) = _; rw [smul_sub]
    rw [heq]
    change max ‖c • (x.fst - (x.snd : A))‖ ‖c • (x.snd : A)‖ =
      ‖c‖ * max ‖x.fst - (x.snd : A)‖ ‖(x.snd : A)‖
    rw [norm_smul, norm_smul, mul_max_of_nonneg _ _ (norm_nonneg c)]

@[simp, grind =]
theorem vecNormMaxSub_apply (x : DirectSumProd A B) :
    vecNormMaxSub A B x = max ‖x.fst - (x.snd : A)‖ ‖(x.snd : A)‖ := rfl

/-- Definiteness of `DirectSumProd.vecNormMaxSub`: it vanishes iff `x = 0`. -/
@[grind =]
theorem vecNormMaxSub_eq_zero_iff {x : DirectSumProd A B} :
    vecNormMaxSub A B x = 0 ↔ x = 0 := by
  refine ⟨fun hx => ?_, fun hx => by simp [hx]⟩
  have h1 : ‖x.fst - (x.snd : A)‖ = 0 :=
    le_antisymm ((le_max_left _ _).trans_eq hx) (norm_nonneg _)
  have h2 : ‖(x.snd : A)‖ = 0 :=
    le_antisymm ((le_max_right _ _).trans_eq hx) (norm_nonneg _)
  have hs : (x.snd : A) = 0 := norm_eq_zero.mp h2
  have hf : x.fst = 0 := by simpa [hs] using norm_eq_zero.mp h1
  exact DirectSumProd.ext hf (Subtype.ext hs)

/-- Upper bound `vecNormMaxSub A B x ≤ normOne A B x`. -/
theorem vecNormMaxSub_le_normOne (x : DirectSumProd A B) :
    vecNormMaxSub A B x ≤ normOne A B x := by
  rw [vecNormMaxSub_apply, normOne_apply]
  exact max_le (norm_sub_le _ _) (le_add_of_nonneg_left (norm_nonneg _))

/-- Lower bound `normOne A B x ≤ 3 * vecNormMaxSub A B x`. -/
theorem normOne_le_three_mul_vecNormMaxSub (x : DirectSumProd A B) :
    normOne A B x ≤ 3 * vecNormMaxSub A B x := by
  rw [vecNormMaxSub_apply, normOne_apply]
  have ha : ‖x.fst‖ ≤ ‖x.fst - (x.snd : A)‖ + ‖(x.snd : A)‖ := by
    simpa using norm_add_le (x.fst - (x.snd : A)) (x.snd : A)
  have h1 : ‖x.fst - (x.snd : A)‖ ≤ max ‖x.fst - (x.snd : A)‖ ‖(x.snd : A)‖ := le_max_left _ _
  have h2 : ‖(x.snd : A)‖ ≤ max ‖x.fst - (x.snd : A)‖ ‖(x.snd : A)‖ := le_max_right _ _
  linarith

end Normed

end DirectSumProd

/-- Counterexample showing that `DirectSumProd.vecNormMaxSub` is not submultiplicative on
$\mathbb{C} \times_d \mathbb{C}$: for $x = (1, 1)$, `vecNormMaxSub x = 1` whereas
`vecNormMaxSub (x * x) = 2 > 1`. -/
theorem not_submultiplicative_vecNormMaxSub :
    ¬ ∀ x y : DirectSumProd ℂ (⊤ : NonUnitalSubalgebra ℂ ℂ),
      DirectSumProd.vecNormMaxSub ℂ (⊤ : NonUnitalSubalgebra ℂ ℂ) (x * y) ≤
        DirectSumProd.vecNormMaxSub ℂ (⊤ : NonUnitalSubalgebra ℂ ℂ) x *
          DirectSumProd.vecNormMaxSub ℂ (⊤ : NonUnitalSubalgebra ℂ ℂ) y := by
  intro hsub
  let x : DirectSumProd ℂ (⊤ : NonUnitalSubalgebra ℂ ℂ) := ⟨1, ⟨1, trivial⟩⟩
  have h := hsub x x
  have hx : DirectSumProd.vecNormMaxSub ℂ (⊤ : NonUnitalSubalgebra ℂ ℂ) x = 1 := by
    simp [x]
  have hxx : DirectSumProd.vecNormMaxSub ℂ (⊤ : NonUnitalSubalgebra ℂ ℂ) (x * x) = 2 := by
    rw [DirectSumProd.vecNormMaxSub_apply]
    have h1 : (x * x).fst - (((x * x).snd : (⊤ : NonUnitalSubalgebra ℂ ℂ)) : ℂ) = 2 := by
      simp only [x, DirectSumProd.fst_mul, DirectSumProd.snd_mul, MulMemClass.coe_mul]
      norm_num
    have h2 : (((x * x).snd : (⊤ : NonUnitalSubalgebra ℂ ℂ)) : ℂ) = 1 := by
      simp only [x, DirectSumProd.snd_mul, MulMemClass.coe_mul]
      norm_num
    rw [h1, h2]
    norm_num
  rw [hxx, hx] at h
  linarith

/-- Universal refutation of the submultiplicativity claim in Definition 2.2 for
`DirectSumProd.vecNormMaxSub` over arbitrary complex Banach algebras `A` and closed non-unital
subalgebras `B`, obtained by instantiating at `ℂ` and `⊤`. -/
theorem not_definition_2_2_vecNormMaxSub_submultiplicative :
    ¬ ∀ (A : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
        [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
        (B : NonUnitalSubalgebra ℂ A) [IsClosed (B : Set A)],
        ∀ x y : DirectSumProd A B,
          DirectSumProd.vecNormMaxSub A B (x * y) ≤
            DirectSumProd.vecNormMaxSub A B x * DirectSumProd.vecNormMaxSub A B y := by
  intro h
  have : IsClosed ((⊤ : NonUnitalSubalgebra ℂ ℂ) : Set ℂ) := isClosed_univ
  exact not_submultiplicative_vecNormMaxSub (h ℂ (⊤ : NonUnitalSubalgebra ℂ ℂ))

/-! ### 2. Ideal decomposition and norm uniqueness on $\mathcal{A} \times_d \mathcal{B}$ -/

namespace DirectSumProd

section Ideals

variable (A : Type*) [NonUnitalRing A] [Module ℂ A] (B : NonUnitalSubalgebra ℂ A)

/-- The canonical ideal $\mathcal{A} \times \{0\}$ inside `DirectSumProd A B`. -/
def leftIdeal : Submodule ℂ (DirectSumProd A B) where
  carrier := {x | x.snd = 0}
  add_mem' {x y} hx hy := by
    change (x + y).snd = 0
    rw [snd_add, hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' c {x} hx := by
    change (c • x).snd = (0 : B)
    rw [snd_smul, hx]
    exact smul_zero c

@[simp, grind =]
theorem mem_leftIdeal_iff {x : DirectSumProd A B} : x ∈ leftIdeal A B ↔ x.snd = 0 := Iff.rfl

/-- `DirectSumProd.leftIdeal A B` is a two-sided algebra ideal of `DirectSumProd A B`. -/
instance instIsAlgebraIdealLeftIdeal : IsAlgebraIdeal (leftIdeal A B) where
  mul_mem_left a {_} hx := by
    rw [mem_leftIdeal_iff] at hx ⊢
    rw [snd_mul, hx, mul_zero]
  mul_mem_right a {_} hx := by
    rw [mem_leftIdeal_iff] at hx ⊢
    rw [snd_mul, hx, zero_mul]

/-- Non-unital $\mathbb{C}$-algebra isomorphism `DirectSumProd.leftIdeal A B ≃ₙₐ[ℂ] A`. -/
def leftIdealAlgEquiv : leftIdeal A B ≃ₙₐ[ℂ] A where
  toFun x := x.1.fst
  invFun a := ⟨⟨a, 0⟩, rfl⟩
  left_inv x := Subtype.ext (DirectSumProd.ext rfl x.2.symm)
  right_inv _ := rfl
  map_mul' x y := by
    change (x.1 * y.1).fst = x.1.fst * y.1.fst
    rw [fst_mul, x.2, y.2]
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem leftIdealAlgEquiv_apply (x : leftIdeal A B) : leftIdealAlgEquiv A B x = x.1.fst := rfl

@[simp, grind =]
theorem leftIdealAlgEquiv_symm_apply (a : A) :
    (leftIdealAlgEquiv A B).symm a = ⟨⟨a, 0⟩, rfl⟩ := rfl

/-- Non-unital $\mathbb{C}$-algebra isomorphism
`(DirectSumProd A B ⧸ DirectSumProd.leftIdeal A B) ≃ₙₐ[ℂ] B`. -/
def quotientLeftIdealAlgEquiv : (DirectSumProd A B ⧸ leftIdeal A B) ≃ₙₐ[ℂ] B := by
  let sndHom : DirectSumProd A B →ₙₐ[ℂ] B :=
    { toFun := fun x => x.snd, map_smul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl }
  have hsurj : Function.Surjective sndHom := fun b => ⟨⟨0, b⟩, rfl⟩
  have hker : leftIdeal A B = kerSubmodule sndHom := rfl
  let eKer : (DirectSumProd A B ⧸ leftIdeal A B) ≃ₙₐ[ℂ]
      (DirectSumProd A B ⧸ kerSubmodule sndHom) :=
    { (Submodule.quotEquivOfEq _ _ hker).toAddEquiv with
      map_mul' := fun x y => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
      map_smul' := (Submodule.quotEquivOfEq _ _ hker).map_smul' }
  exact eKer.trans (quotientKerAlgEquivOfSurjective sndHom hsurj)

@[simp, grind =]
theorem quotientLeftIdealAlgEquiv_apply_mk (x : DirectSumProd A B) :
    quotientLeftIdealAlgEquiv A B (Submodule.Quotient.mk x) = x.snd := rfl

@[simp, grind =]
theorem quotientLeftIdealAlgEquiv_symm_apply (b : B) :
    (quotientLeftIdealAlgEquiv A B).symm b = Submodule.Quotient.mk ⟨0, b⟩ :=
  (quotientLeftIdealAlgEquiv A B).injective (by simp)

end Ideals

section IdealsNormed

/-- `DirectSumProd.leftIdeal A B` is closed in `DirectSumProd A B`. -/
instance instIsClosedLeftIdeal {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (B : NonUnitalSubalgebra ℂ A) :
    IsClosed ((leftIdeal A B : Submodule ℂ (DirectSumProd A B)) : Set (DirectSumProd A B)) := by
  let proj : DirectSumProd A B → A := fun x => (x.snd : A)
  have hLip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun x y => by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, norm_eq, fst_sub, snd_sub,
      AddSubgroupClass.coe_sub]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hpre : ((leftIdeal A B : Submodule ℂ (DirectSumProd A B)) : Set (DirectSumProd A B)) =
      proj ⁻¹' {0} := by
    ext x
    simp only [SetLike.mem_coe, mem_leftIdeal_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Subtype.ext_iff, ZeroMemClass.coe_zero, proj]
  rw [hpre]
  exact isClosed_singleton.preimage hLip.continuous

end IdealsNormed

end DirectSumProd

section DirectSumFaithfulnessAndUniqueness

/-- `DirectSumProd A B` is faithful if and only if both `A` and `B` are faithful. -/
theorem isFaithfulAlgebra_directSumProd_iff {A : Type*} [NonUnitalRing A] [Module ℂ A]
    (B : NonUnitalSubalgebra ℂ A) :
    IsFaithfulAlgebra (DirectSumProd A B) ↔ IsFaithfulAlgebra A ∧ IsFaithfulAlgebra B := by
  simp only [isFaithfulAlgebra_iff]
  refine ⟨fun hAB => ⟨fun a ha => ?_, fun b hb => ?_⟩, fun ⟨hA, hB⟩ x hx => ?_⟩
  · have hx0 : (⟨a, 0⟩ : DirectSumProd A B) = 0 := hAB ⟨a, 0⟩ fun y => by
      refine DirectSumProd.ext ?_ (zero_mul y.snd)
      change a * y.fst + a * (y.snd : A) + 0 * y.fst = 0
      rw [ha y.fst, ha (y.snd : A), zero_mul, add_zero, add_zero]
    exact congrArg DirectSumProd.fst hx0
  · have hx0 : (⟨-(b : A), b⟩ : DirectSumProd A B) = 0 := hAB ⟨-(b : A), b⟩ fun y => by
      refine DirectSumProd.ext ?_ (hb y.snd)
      change -(b : A) * y.fst + -(b : A) * (y.snd : A) + (b : A) * y.fst = 0
      have hby : (b : A) * (y.snd : A) = 0 := congrArg Subtype.val (hb y.snd)
      calc
        -(b : A) * y.fst + -(b : A) * (y.snd : A) + (b : A) * y.fst
            = -((b : A) * (y.snd : A)) := by noncomm_ring
        _ = 0 := by rw [hby, neg_zero]
    exact congrArg DirectSumProd.snd hx0
  · have hb : x.snd = 0 := hB x.snd fun d => congrArg DirectSumProd.snd (hx ⟨0, d⟩)
    have ha : x.fst = 0 := hA x.fst fun c => by
      have h1 : (x * ⟨c, 0⟩).fst = 0 := congrArg DirectSumProd.fst (hx ⟨c, 0⟩)
      simpa [DirectSumProd.fst_mul, hb] using h1
    exact DirectSumProd.ext ha hb

/-- Product algebra norm `p x + q y` on `A × B`. -/
private def prodAlgebraNorm {A B : Type*} [NonUnitalRing A] [Module ℂ A]
    [NonUnitalRing B] [Module ℂ B]
    (p : NonUnitalAlgebraNorm A) (q : NonUnitalAlgebraNorm B) :
    NonUnitalAlgebraNorm (A × B) where
  toFun xy := p xy.1 + q xy.2
  map_zero' := by simp
  add_le' x y := (add_le_add (map_add_le_add p x.1 y.1) (map_add_le_add q x.2 y.2)).trans_eq
    (by ring)
  neg' x := by simp
  mul_le' x y := (add_le_add (p.map_mul_le_mul x.1 y.1) (q.map_mul_le_mul x.2 y.2)).trans
    (by nlinarith [p.apply_nonneg x.1, p.apply_nonneg y.1, q.apply_nonneg x.2, q.apply_nonneg y.2])
  eq_zero_of_map_eq_zero' x hx := Prod.ext
    ((p.eq_zero_iff).mp (by linarith [p.apply_nonneg x.1, q.apply_nonneg x.2]))
    ((q.eq_zero_iff).mp (by linarith [p.apply_nonneg x.1, q.apply_nonneg x.2]))
  smul' c x := by simp only [Prod.smul_fst, Prod.smul_snd, p.map_smul_eq_mul,
    q.map_smul_eq_mul, mul_add]

/-- For a complex Banach algebra `A` and a closed non-unital subalgebra `B`, `DirectSumProd A B`
has a unique algebra norm if and only if both `A` and `B` have unique algebra norms. -/
theorem hasUniqueAlgebraNorm_directSumProd_iff {A : Type*} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [CompleteSpace A]
    (B : NonUnitalSubalgebra ℂ A) [IsClosed (B : Set A)] :
    HasUniqueAlgebraNorm (DirectSumProd A B) ↔
      HasUniqueAlgebraNorm A ∧ HasUniqueAlgebraNorm B := by
  simp only [hasUniqueAlgebraNorm_iff]
  constructor
  · intro hAB
    have hProd : ∃ c, algebraNormClasses (A × B) = {c} :=
      (exists_algebraNormClasses_eq_singleton_congr (directSumProdAlgEquivProd A B)).mp hAB
    obtain ⟨_, hall⟩ := exists_algebraNormClasses_eq_singleton_iff.mp hProd
    refine ⟨exists_algebraNormClasses_eq_singleton_iff.mpr
        ⟨⟨NonUnitalAlgebraNorm.ofNorm A⟩, fun p₁ p₂ => ?_⟩,
      exists_algebraNormClasses_eq_singleton_iff.mpr
        ⟨⟨NonUnitalAlgebraNorm.ofNorm B⟩, fun q₁ q₂ => ?_⟩⟩
    · obtain ⟨C₁, hC₁, C₂, hC₂, hbounds⟩ :=
        hall (prodAlgebraNorm p₁ (NonUnitalAlgebraNorm.ofNorm B))
          (prodAlgebraNorm p₂ (NonUnitalAlgebraNorm.ofNorm B))
      refine ⟨C₁, hC₁, C₂, hC₂, fun a => ?_⟩
      have ha := hbounds (a, 0)
      change p₁ a + ‖((0 : B) : A)‖ ≤ C₁ * (p₂ a + ‖((0 : B) : A)‖) ∧
        p₂ a + ‖((0 : B) : A)‖ ≤ C₂ * (p₁ a + ‖((0 : B) : A)‖) at ha
      simpa using ha
    · obtain ⟨C₁, hC₁, C₂, hC₂, hbounds⟩ :=
        hall (prodAlgebraNorm (NonUnitalAlgebraNorm.ofNorm A) q₁)
          (prodAlgebraNorm (NonUnitalAlgebraNorm.ofNorm A) q₂)
      refine ⟨C₁, hC₁, C₂, hC₂, fun b => ?_⟩
      have hb := hbounds (0, b)
      change ‖(0 : A)‖ + q₁ b ≤ C₁ * (‖(0 : A)‖ + q₂ b) ∧
        ‖(0 : A)‖ + q₂ b ≤ C₂ * (‖(0 : A)‖ + q₁ b) at hb
      simpa using hb
  · rintro ⟨hA, hB⟩
    have hQuot : ∃ c₁,
        algebraNormClasses (DirectSumProd A B ⧸ DirectSumProd.leftIdeal A B) = {c₁} :=
      (exists_algebraNormClasses_eq_singleton_congr
        (DirectSumProd.quotientLeftIdealAlgEquiv A B)).mpr hB
    have hIdeal : ∃ c₂, algebraNormClasses (DirectSumProd.leftIdeal A B) = {c₂} :=
      (exists_algebraNormClasses_eq_singleton_congr (DirectSumProd.leftIdealAlgEquiv A B)).mpr hA
    exact unique_algebraNorm_of_ideal_and_quotient (DirectSumProd.leftIdeal A B) hQuot hIdeal

end DirectSumFaithfulnessAndUniqueness

/-! ### 3. Convolution product algebra $\mathcal{A} \times_c \mathcal{I}$ -/

/-- The convolution product algebra $\mathcal{A} \times_c \mathcal{I}$ of a non-unital complex
algebra `A` and a two-sided algebra ideal `I`, with pointwise linear operations and
multiplication $(a, x) \times_c (b, y) = (ab + xy, ay + xb)$. -/
@[ext]
structure ConvolutionProd (A : Type*) [NonUnitalRing A] [Module ℂ A]
    (I : Submodule ℂ A) [IsAlgebraIdeal I] where
  /-- First coordinate in `A`. -/
  fst : A
  /-- Second coordinate in `I`. -/
  snd : I

namespace ConvolutionProd

section Algebraic

variable {A : Type*} [NonUnitalRing A] [Module ℂ A]
  {I : Submodule ℂ A} [IsAlgebraIdeal I]

/-- Non-unital ring structure on `ConvolutionProd A I`. -/
instance instNonUnitalRing : NonUnitalRing (ConvolutionProd A I) where
  zero := ⟨0, 0⟩
  add z w := ⟨z.fst + w.fst, z.snd + w.snd⟩
  neg z := ⟨-z.fst, -z.snd⟩
  sub z w := ⟨z.fst - w.fst, z.snd - w.snd⟩
  nsmul n z := ⟨n • z.fst, n • z.snd⟩
  zsmul n z := ⟨n • z.fst, n • z.snd⟩
  mul z w :=
    ⟨z.fst * w.fst + (z.snd : A) * (w.snd : A),
     ⟨z.fst * (w.snd : A) + (z.snd : A) * w.fst,
      I.add_mem (IsAlgebraIdeal.mul_mem_left z.fst w.snd.2)
        (IsAlgebraIdeal.mul_mem_right w.fst z.snd.2)⟩⟩
  add_assoc _ _ _ := ConvolutionProd.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ConvolutionProd.ext (zero_add _) (zero_add _)
  add_zero _ := ConvolutionProd.ext (add_zero _) (add_zero _)
  nsmul_zero _ := ConvolutionProd.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ConvolutionProd.ext (succ_nsmul _ _) (succ_nsmul _ _)
  sub_eq_add_neg _ _ := ConvolutionProd.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul_zero' _ := ConvolutionProd.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ :=
    ConvolutionProd.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ :=
    ConvolutionProd.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ConvolutionProd.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ConvolutionProd.ext (add_comm _ _) (add_comm _ _)
  left_distrib x y z := ConvolutionProd.ext
    (by
      change x.fst * (y.fst + z.fst) + (x.snd : A) * ((y.snd : A) + (z.snd : A)) =
        (x.fst * y.fst + (x.snd : A) * (y.snd : A)) + (x.fst * z.fst + (x.snd : A) * (z.snd : A))
      noncomm_ring)
    (Subtype.ext (by
      change x.fst * ((y.snd : A) + (z.snd : A)) + (x.snd : A) * (y.fst + z.fst) =
        (x.fst * (y.snd : A) + (x.snd : A) * y.fst) + (x.fst * (z.snd : A) + (x.snd : A) * z.fst)
      noncomm_ring))
  right_distrib x y z := ConvolutionProd.ext
    (by
      change (x.fst + y.fst) * z.fst + ((x.snd : A) + (y.snd : A)) * (z.snd : A) =
        (x.fst * z.fst + (x.snd : A) * (z.snd : A)) + (y.fst * z.fst + (y.snd : A) * (z.snd : A))
      noncomm_ring)
    (Subtype.ext (by
      change (x.fst + y.fst) * (z.snd : A) + ((x.snd : A) + (y.snd : A)) * z.fst =
        (x.fst * (z.snd : A) + (x.snd : A) * z.fst) + (y.fst * (z.snd : A) + (y.snd : A) * z.fst)
      noncomm_ring))
  zero_mul x := ConvolutionProd.ext (by change 0 * x.fst + 0 * (x.snd : A) = 0; simp)
    (Subtype.ext (by change 0 * (x.snd : A) + 0 * x.fst = 0; simp))
  mul_zero x := ConvolutionProd.ext (by change x.fst * 0 + (x.snd : A) * 0 = 0; simp)
    (Subtype.ext (by change x.fst * 0 + (x.snd : A) * 0 = 0; simp))
  mul_assoc x y z := ConvolutionProd.ext
    (by
      change (x.fst * y.fst + (x.snd : A) * (y.snd : A)) * z.fst +
        (x.fst * (y.snd : A) + (x.snd : A) * y.fst) * (z.snd : A) =
        x.fst * (y.fst * z.fst + (y.snd : A) * (z.snd : A)) +
          (x.snd : A) * (y.fst * (z.snd : A) + (y.snd : A) * z.fst)
      noncomm_ring)
    (Subtype.ext (by
      change (x.fst * y.fst + (x.snd : A) * (y.snd : A)) * (z.snd : A) +
        (x.fst * (y.snd : A) + (x.snd : A) * y.fst) * z.fst =
        x.fst * (y.fst * (z.snd : A) + (y.snd : A) * z.fst) +
          (x.snd : A) * (y.fst * z.fst + (y.snd : A) * (z.snd : A))
      noncomm_ring))

/-- Complex scalar multiplication on `ConvolutionProd A I`. -/
instance instSMulComplex : SMul ℂ (ConvolutionProd A I) where
  smul c z := ⟨c • z.fst, c • z.snd⟩

/-- Complex vector space structure on `ConvolutionProd A I`. -/
instance instModuleComplex : Module ℂ (ConvolutionProd A I) where
  one_smul _ := ConvolutionProd.ext (one_smul ℂ _) (one_smul ℂ _)
  mul_smul _ _ _ := ConvolutionProd.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero c := ConvolutionProd.ext (smul_zero c) (smul_zero c)
  smul_add _ _ _ := ConvolutionProd.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ConvolutionProd.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ConvolutionProd.ext (zero_smul ℂ _) (zero_smul ℂ _)

/-- Left scalar associativity on `ConvolutionProd A I`. -/
instance instIsScalarTower [IsScalarTower ℂ A A] :
    IsScalarTower ℂ (ConvolutionProd A I) (ConvolutionProd A I) where
  smul_assoc c z w := ConvolutionProd.ext
    (by
      change (c • z.fst) * w.fst + (c • (z.snd : A)) * (w.snd : A) =
        c • (z.fst * w.fst + (z.snd : A) * (w.snd : A))
      rw [smul_add, smul_mul_assoc, smul_mul_assoc])
    (Subtype.ext (by
      change (c • z.fst) * (w.snd : A) + (c • (z.snd : A)) * w.fst =
        c • (z.fst * (w.snd : A) + (z.snd : A) * w.fst)
      rw [smul_add, smul_mul_assoc, smul_mul_assoc]))

/-- Right scalar commutativity on `ConvolutionProd A I`. -/
instance instSMulCommClass [SMulCommClass ℂ A A] :
    SMulCommClass ℂ (ConvolutionProd A I) (ConvolutionProd A I) where
  smul_comm c z w := ConvolutionProd.ext
    (by
      change c • (z.fst * w.fst + (z.snd : A) * (w.snd : A)) =
        z.fst * (c • w.fst) + (z.snd : A) * (c • (w.snd : A))
      rw [smul_add, mul_smul_comm, mul_smul_comm])
    (Subtype.ext (by
      change c • (z.fst * (w.snd : A) + (z.snd : A) * w.fst) =
        z.fst * (c • (w.snd : A)) + (z.snd : A) * (c • w.fst)
      rw [smul_add, mul_smul_comm, mul_smul_comm]))

@[simp, grind =] theorem fst_zero : (0 : ConvolutionProd A I).fst = 0 := rfl
@[simp, grind =] theorem snd_zero : (0 : ConvolutionProd A I).snd = 0 := rfl
@[simp, grind =] theorem fst_add (z w : ConvolutionProd A I) : (z + w).fst = z.fst + w.fst := rfl
@[simp, grind =] theorem snd_add (z w : ConvolutionProd A I) : (z + w).snd = z.snd + w.snd := rfl
@[simp, grind =] theorem fst_neg (z : ConvolutionProd A I) : (-z).fst = -z.fst := rfl
@[simp, grind =] theorem snd_neg (z : ConvolutionProd A I) : (-z).snd = -z.snd := rfl
@[simp, grind =] theorem fst_sub (z w : ConvolutionProd A I) : (z - w).fst = z.fst - w.fst := rfl
@[simp, grind =] theorem snd_sub (z w : ConvolutionProd A I) : (z - w).snd = z.snd - w.snd := rfl
@[simp, grind =] theorem fst_smul (c : ℂ) (z : ConvolutionProd A I) : (c • z).fst = c • z.fst := rfl
@[simp, grind =] theorem snd_smul (c : ℂ) (z : ConvolutionProd A I) : (c • z).snd = c • z.snd := rfl

@[simp, grind =]
theorem fst_mul (z w : ConvolutionProd A I) :
    (z * w).fst = z.fst * w.fst + (z.snd : A) * (w.snd : A) := rfl

@[simp, norm_cast, grind =]
theorem snd_mul (z w : ConvolutionProd A I) :
    ((z * w).snd : A) = z.fst * (w.snd : A) + (z.snd : A) * w.fst := rfl

end Algebraic

section Normed

variable (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A]
  (I : Submodule ℂ A) [IsAlgebraIdeal I]

/-- Ambient norm on `ConvolutionProd A I` given by `‖z.fst‖ + ‖(z.snd : A)‖`. -/
instance instNorm : Norm (ConvolutionProd A I) where
  norm z := ‖z.fst‖ + ‖(z.snd : A)‖

@[simp, grind =]
theorem norm_eq (z : ConvolutionProd A I) : ‖z‖ = ‖z.fst‖ + ‖(z.snd : A)‖ := rfl

/-- Non-unital normed ring structure on `ConvolutionProd A I` induced by
`‖z.fst‖ + ‖(z.snd : A)‖`. -/
instance instNonUnitalNormedRing : NonUnitalNormedRing (ConvolutionProd A I) :=
  { instNonUnitalRing, instNorm A I with
    dist := fun z w => ‖-z.fst + w.fst‖ + ‖(-(z.snd : A) + (w.snd : A))‖
    dist_self := fun _ => by simp
    dist_comm := fun z w => by
      have h1 : -z.fst + w.fst = -(-w.fst + z.fst) := by abel
      have h2 : -(z.snd : A) + (w.snd : A) = -(-(w.snd : A) + (z.snd : A)) := by abel
      rw [h1, h2, norm_neg, norm_neg]
    dist_triangle := fun x y z => by
      have h1 : -x.fst + z.fst = (-x.fst + y.fst) + (-y.fst + z.fst) := by abel
      have h2 : -(x.snd : A) + (z.snd : A) =
          (-(x.snd : A) + (y.snd : A)) + (-(y.snd : A) + (z.snd : A)) := by abel
      rw [h1, h2]
      linarith [norm_add_le (-x.fst + y.fst) (-y.fst + z.fst),
        norm_add_le (-(x.snd : A) + (y.snd : A)) (-(y.snd : A) + (z.snd : A))]
    eq_of_dist_eq_zero := fun {z w} h => by
      have hf : -z.fst + w.fst = 0 := norm_eq_zero.mp (by
        linarith [norm_nonneg (-z.fst + w.fst), norm_nonneg (-(z.snd : A) + (w.snd : A))])
      have hs : -(z.snd : A) + (w.snd : A) = 0 := norm_eq_zero.mp (by
        linarith [norm_nonneg (-z.fst + w.fst), norm_nonneg (-(z.snd : A) + (w.snd : A))])
      exact ConvolutionProd.ext (neg_add_eq_zero.mp hf) (neg_add_eq_zero.mp (Subtype.ext hs))
    dist_eq := fun _ _ => rfl
    norm_mul_le := fun z w => by
      change ‖z.fst * w.fst + (z.snd : A) * (w.snd : A)‖ +
        ‖z.fst * (w.snd : A) + (z.snd : A) * w.fst‖ ≤
        (‖z.fst‖ + ‖(z.snd : A)‖) * (‖w.fst‖ + ‖(w.snd : A)‖)
      have h1 := norm_add_le (z.fst * w.fst) ((z.snd : A) * (w.snd : A))
      have h2 := norm_add_le (z.fst * (w.snd : A)) ((z.snd : A) * w.fst)
      have hm1 := norm_mul_le z.fst w.fst
      have hm2 := norm_mul_le (z.snd : A) (w.snd : A)
      have hm3 := norm_mul_le z.fst (w.snd : A)
      have hm4 := norm_mul_le (z.snd : A) w.fst
      nlinarith }

/-- Complex normed vector space structure on `ConvolutionProd A I`. -/
instance instNormedSpace : NormedSpace ℂ (ConvolutionProd A I) where
  norm_smul_le c z := by
    change ‖c • z.fst‖ + ‖c • (z.snd : A)‖ ≤ ‖c‖ * (‖z.fst‖ + ‖(z.snd : A)‖)
    rw [norm_smul, norm_smul, ← mul_add]

/-- Completeness of `ConvolutionProd A I` when `A` is complete and `I` is closed in `A`. -/
instance instCompleteSpace [CompleteSpace A] [IsClosed (I : Set A)] :
    CompleteSpace (ConvolutionProd A I) := by
  let e : ConvolutionProd A I → A × I := fun z => (z.fst, z.snd)
  have hLip : LipschitzWith 1 e := LipschitzWith.of_dist_le_mul fun z w => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, Prod.norm_def, norm_eq]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hAnti : AntilipschitzWith 2 e := AntilipschitzWith.of_le_mul_dist fun z w => by
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm, Prod.norm_def, norm_eq]
    have h1 : ‖(z - w).fst‖ ≤ max ‖(e z - e w).1‖ ‖(e z - e w).2‖ := le_max_left _ _
    have h2 : ‖((z - w).snd : A)‖ ≤ max ‖(e z - e w).1‖ ‖(e z - e w).2‖ := le_max_right _ _
    linarith
  have hsurj : Function.Surjective e := fun p => ⟨⟨p.1, p.2⟩, rfl⟩
  exact ((hAnti.isUniformEmbedding hLip.uniformContinuous).isUniformInducing.completeSpace_congr
    hsurj).mpr inferInstance

/-- The $\ell^1$-type algebra norm `‖z.fst‖ + ‖(z.snd : A)‖` on `ConvolutionProd A I`. -/
def normOne : NonUnitalAlgebraNorm (ConvolutionProd A I) :=
  NonUnitalAlgebraNorm.ofNorm (ConvolutionProd A I)

@[simp, grind =]
theorem normOne_apply (z : ConvolutionProd A I) :
    normOne A I z = ‖z.fst‖ + ‖(z.snd : A)‖ := rfl

/-- When `A` is complete and `I` is closed in `A`, `ConvolutionProd.normOne A I` is a complete
algebra norm. -/
theorem normOne_isComplete [CompleteSpace A] [IsClosed (I : Set A)] :
    (normOne A I).IsComplete :=
  NonUnitalAlgebraNorm.ofNorm_isComplete (ConvolutionProd A I)

end Normed

section Ideals

variable (A : Type*) [NonUnitalRing A] [Module ℂ A] (I : Submodule ℂ A) [IsAlgebraIdeal I]

/-- The diagonal ideal $\mathcal{I} \times_c \mathcal{I}$ inside `ConvolutionProd A I`, consisting
of pairs whose first coordinate belongs to `I`. -/
def diagIdeal : Submodule ℂ (ConvolutionProd A I) where
  carrier := {z | z.fst ∈ I}
  add_mem' {_ _} hz hw := I.add_mem hz hw
  zero_mem' := I.zero_mem
  smul_mem' c {_} hz := I.smul_mem c hz

@[simp, grind =]
theorem mem_diagIdeal_iff {z : ConvolutionProd A I} : z ∈ diagIdeal A I ↔ z.fst ∈ I := Iff.rfl

/-- `ConvolutionProd.diagIdeal A I` is a two-sided algebra ideal of `ConvolutionProd A I`. -/
instance instIsAlgebraIdealDiagIdeal : IsAlgebraIdeal (diagIdeal A I) where
  mul_mem_left w {z} hz := by
    rw [mem_diagIdeal_iff] at hz ⊢
    rw [fst_mul]
    exact I.add_mem (IsAlgebraIdeal.mul_mem_left w.fst hz)
      (IsAlgebraIdeal.mul_mem_left (w.snd : A) z.snd.2)
  mul_mem_right w {z} hz := by
    rw [mem_diagIdeal_iff] at hz ⊢
    rw [fst_mul]
    exact I.add_mem (IsAlgebraIdeal.mul_mem_right w.fst hz)
      (IsAlgebraIdeal.mul_mem_right (w.snd : A) z.snd.2)

/-- Non-unital $\mathbb{C}$-algebra isomorphism
`ConvolutionProd.diagIdeal A I ≃ₙₐ[ℂ] ConvolutionProd I (⊤ : Submodule ℂ I)`. -/
def diagIdealAlgEquiv : diagIdeal A I ≃ₙₐ[ℂ] ConvolutionProd I (⊤ : Submodule ℂ I) where
  toFun z := ⟨⟨z.1.fst, z.2⟩, ⟨z.1.snd, Submodule.mem_top⟩⟩
  invFun w := ⟨⟨(w.fst : A), w.snd.1⟩, w.fst.2⟩
  left_inv _ := Subtype.ext (ConvolutionProd.ext rfl rfl)
  right_inv _ := ConvolutionProd.ext rfl (Subtype.ext rfl)
  map_mul' _ _ := ConvolutionProd.ext (Subtype.ext rfl) (Subtype.ext (Subtype.ext rfl))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem diagIdealAlgEquiv_apply (z : diagIdeal A I) :
    diagIdealAlgEquiv A I z = ⟨⟨z.1.fst, z.2⟩, ⟨z.1.snd, Submodule.mem_top⟩⟩ := rfl

@[simp, grind =]
theorem diagIdealAlgEquiv_symm_apply (w : ConvolutionProd I (⊤ : Submodule ℂ I)) :
    (diagIdealAlgEquiv A I).symm w = ⟨⟨(w.fst : A), w.snd.1⟩, w.fst.2⟩ := rfl

/-- Non-unital $\mathbb{C}$-algebra isomorphism
`(ConvolutionProd A I ⧸ ConvolutionProd.diagIdeal A I) ≃ₙₐ[ℂ] (A ⧸ I)`. -/
def quotientDiagIdealAlgEquiv : (ConvolutionProd A I ⧸ diagIdeal A I) ≃ₙₐ[ℂ] (A ⧸ I) := by
  let fstQuotHom : ConvolutionProd A I →ₙₐ[ℂ] (A ⧸ I) :=
    { toFun := fun z => Submodule.Quotient.mk z.fst, map_smul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl,
      map_mul' := fun z w => by
        change (Submodule.Quotient.mk (z.fst * w.fst + (z.snd : A) * (w.snd : A)) : A ⧸ I) =
          (Submodule.Quotient.mk z.fst : A ⧸ I) * (Submodule.Quotient.mk w.fst : A ⧸ I)
        rw [Submodule.Quotient.mk_add, quotient_mk_mul]
        have h0 : (Submodule.Quotient.mk ((z.snd : A) * (w.snd : A)) : A ⧸ I) = 0 :=
          (Submodule.Quotient.mk_eq_zero I).mpr (IsAlgebraIdeal.mul_mem_right _ z.snd.2)
        rw [h0, add_zero] }
  have hsurj : Function.Surjective fstQuotHom := fun q => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I q
    exact ⟨⟨a, 0⟩, rfl⟩
  have hker : diagIdeal A I = kerSubmodule fstQuotHom := by
    ext z
    rw [mem_diagIdeal_iff, mem_kerSubmodule_iff]
    exact (Submodule.Quotient.mk_eq_zero I).symm
  let eKer : (ConvolutionProd A I ⧸ diagIdeal A I) ≃ₙₐ[ℂ]
      (ConvolutionProd A I ⧸ kerSubmodule fstQuotHom) :=
    { (Submodule.quotEquivOfEq _ _ hker).toAddEquiv with
      map_mul' := fun x y => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
      map_smul' := (Submodule.quotEquivOfEq _ _ hker).map_smul' }
  exact eKer.trans (quotientKerAlgEquivOfSurjective fstQuotHom hsurj)

@[simp, grind =]
theorem quotientDiagIdealAlgEquiv_apply_mk (z : ConvolutionProd A I) :
    quotientDiagIdealAlgEquiv A I (Submodule.Quotient.mk z) = Submodule.Quotient.mk z.fst := rfl

@[simp, grind =]
theorem quotientDiagIdealAlgEquiv_symm_apply_mk (a : A) :
    (quotientDiagIdealAlgEquiv A I).symm (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk ⟨a, 0⟩ :=
  (quotientDiagIdealAlgEquiv A I).injective (by simp)

end Ideals

section IdealsNormed

/-- When `I` is closed in `A`, `ConvolutionProd.diagIdeal A I` is closed in
`ConvolutionProd A I`. -/
instance instIsClosedDiagIdeal {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (I : Submodule ℂ A) [IsAlgebraIdeal I] [IsClosed (I : Set A)] :
    IsClosed ((diagIdeal A I : Submodule ℂ (ConvolutionProd A I)) : Set (ConvolutionProd A I)) := by
  let proj : ConvolutionProd A I → A := fun z => z.fst
  have hLip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun z w => by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, norm_eq, fst_sub, snd_sub,
      Submodule.coe_sub]
    exact le_add_of_nonneg_right (norm_nonneg _)
  change IsClosed (proj ⁻¹' (I : Set A))
  exact ‹IsClosed (I : Set A)›.preimage hLip.continuous

end IdealsNormed

end ConvolutionProd

section ConvolutionFaithfulnessAndUniqueness

/-- `ConvolutionProd A I` is faithful if and only if `A` is faithful. -/
theorem isFaithfulAlgebra_convolutionProd_iff {A : Type*} [NonUnitalRing A] [Module ℂ A]
    (I : Submodule ℂ A) [IsAlgebraIdeal I] :
    IsFaithfulAlgebra (ConvolutionProd A I) ↔ IsFaithfulAlgebra A := by
  simp only [isFaithfulAlgebra_iff]
  refine ⟨fun hAI a ha => ?_, fun hA z hz => ?_⟩
  · have hz0 : (⟨a, 0⟩ : ConvolutionProd A I) = 0 := hAI ⟨a, 0⟩ fun w => by
      refine ConvolutionProd.ext ?_ (Subtype.ext ?_)
      · change a * w.fst + 0 * (w.snd : A) = 0
        rw [ha w.fst, zero_mul, add_zero]
      · change a * (w.snd : A) + 0 * w.fst = 0
        rw [ha (w.snd : A), zero_mul, add_zero]
    exact congrArg ConvolutionProd.fst hz0
  · have ha : z.fst = 0 := hA z.fst fun b => by
      have h1 : (z * ⟨b, 0⟩).fst = 0 := congrArg ConvolutionProd.fst (hz ⟨b, 0⟩)
      simpa [ConvolutionProd.fst_mul] using h1
    have hx : (z.snd : A) = 0 := hA (z.snd : A) fun b => by
      have h2 : ((z * ⟨b, 0⟩).snd : A) = 0 :=
        congrArg (fun u : ConvolutionProd A I => (u.snd : A)) (hz ⟨b, 0⟩)
      simpa [ConvolutionProd.snd_mul] using h2
    exact ConvolutionProd.ext ha (Subtype.ext hx)

/-- Canonical embedding `a ↦ (a, 0)` of `A` into `ConvolutionProd A I`. -/
private def convolutionProdInl (A : Type*) [NonUnitalRing A] [Module ℂ A]
    (I : Submodule ℂ A) [IsAlgebraIdeal I] : A →ₙₐ[ℂ] ConvolutionProd A I where
  toFun a := ⟨a, 0⟩
  map_smul' _ _ := ConvolutionProd.ext rfl (Subtype.ext (by simp))
  map_zero' := rfl
  map_add' _ _ := ConvolutionProd.ext rfl (Subtype.ext (by simp))
  map_mul' _ _ := ConvolutionProd.ext (by simp) (Subtype.ext (by simp))

/-- Complex algebra norm `z ↦ p z.fst + p (z.snd : A)` on `ConvolutionProd A I` induced by a
complex algebra norm `p` on `A`. -/
private def convolutionProdNormOfBase {A : Type*} [NonUnitalRing A] [Module ℂ A]
    (I : Submodule ℂ A) [IsAlgebraIdeal I] (p : NonUnitalAlgebraNorm A) :
    NonUnitalAlgebraNorm (ConvolutionProd A I) where
  toFun z := p z.fst + p (z.snd : A)
  map_zero' := by simp
  add_le' z w := (add_le_add (map_add_le_add p z.fst w.fst)
    (map_add_le_add p (z.snd : A) (w.snd : A))).trans_eq (by ring)
  neg' z := by simp
  mul_le' z w := by
    change p (z.fst * w.fst + (z.snd : A) * (w.snd : A)) +
      p (z.fst * (w.snd : A) + (z.snd : A) * w.fst) ≤
      (p z.fst + p (z.snd : A)) * (p w.fst + p (w.snd : A))
    have h1 := (map_add_le_add p (z.fst * w.fst) ((z.snd : A) * (w.snd : A))).trans
      (add_le_add (p.map_mul_le_mul z.fst w.fst) (p.map_mul_le_mul (z.snd : A) (w.snd : A)))
    have h2 := (map_add_le_add p (z.fst * (w.snd : A)) ((z.snd : A) * w.fst)).trans
      (add_le_add (p.map_mul_le_mul z.fst (w.snd : A)) (p.map_mul_le_mul (z.snd : A) w.fst))
    nlinarith [p.apply_nonneg z.fst, p.apply_nonneg (z.snd : A),
      p.apply_nonneg w.fst, p.apply_nonneg (w.snd : A)]
  eq_zero_of_map_eq_zero' z hz := by
    have hf : z.fst = 0 := (p.eq_zero_iff).mp
      (by linarith [p.apply_nonneg z.fst, p.apply_nonneg (z.snd : A)])
    have hs : (z.snd : A) = 0 := (p.eq_zero_iff).mp
      (by linarith [p.apply_nonneg z.fst, p.apply_nonneg (z.snd : A)])
    exact ConvolutionProd.ext hf (Subtype.ext hs)
  smul' c z := by
    simp only [ConvolutionProd.fst_smul, ConvolutionProd.snd_smul, Submodule.coe_smul,
      p.map_smul_eq_mul, mul_add]

/-- If `ConvolutionProd A I` has a unique algebra norm, then `A` has a unique algebra norm. -/
theorem hasUniqueAlgebraNorm_of_convolutionProd {A : Type*} [NonUnitalRing A] [Module ℂ A]
    (I : Submodule ℂ A) [IsAlgebraIdeal I]
    (hAI : HasUniqueAlgebraNorm (ConvolutionProd A I)) :
    HasUniqueAlgebraNorm A := by
  rw [hasUniqueAlgebraNorm_iff, exists_algebraNormClasses_eq_singleton_iff] at hAI ⊢
  obtain ⟨⟨r₀⟩, hall⟩ := hAI
  refine ⟨⟨r₀.comapOfInjective (convolutionProdInl A I)
      (fun _ _ h => congrArg ConvolutionProd.fst h)⟩, fun p₁ p₂ => ?_⟩
  obtain ⟨C₁, hC₁, C₂, hC₂, hbounds⟩ :=
    hall (convolutionProdNormOfBase I p₁) (convolutionProdNormOfBase I p₂)
  refine ⟨C₁, hC₁, C₂, hC₂, fun a => ?_⟩
  have ha := hbounds ⟨a, 0⟩
  change p₁ a + p₁ ((0 : I) : A) ≤ C₁ * (p₂ a + p₂ ((0 : I) : A)) ∧
    p₂ a + p₂ ((0 : I) : A) ≤ C₂ * (p₁ a + p₁ ((0 : I) : A)) at ha
  simpa using ha

/-- For a complex Banach algebra `A` and a closed two-sided algebra ideal `I`, if both `A ⧸ I` and
`ConvolutionProd I (⊤ : Submodule ℂ I)` have unique algebra norms, then `ConvolutionProd A I` has a
unique algebra norm. -/
theorem hasUniqueAlgebraNorm_convolutionProd_of_quotient_and_idealSelf {A : Type*}
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
    (I : Submodule ℂ A) [IsAlgebraIdeal I] [IsClosed (I : Set A)]
    (hQuot : HasUniqueAlgebraNorm (A ⧸ I))
    (hIdealSelf : HasUniqueAlgebraNorm (ConvolutionProd I (⊤ : Submodule ℂ I))) :
    HasUniqueAlgebraNorm (ConvolutionProd A I) := by
  rw [hasUniqueAlgebraNorm_iff] at hQuot hIdealSelf ⊢
  have hQ : ∃ c₁,
      algebraNormClasses (ConvolutionProd A I ⧸ ConvolutionProd.diagIdeal A I) = {c₁} :=
    (exists_algebraNormClasses_eq_singleton_congr
      (ConvolutionProd.quotientDiagIdealAlgEquiv A I)).mpr hQuot
  have hI : ∃ c₂, algebraNormClasses (ConvolutionProd.diagIdeal A I) = {c₂} :=
    (exists_algebraNormClasses_eq_singleton_congr (ConvolutionProd.diagIdealAlgEquiv A I)).mpr
      hIdealSelf
  exact unique_algebraNorm_of_ideal_and_quotient (ConvolutionProd.diagIdeal A I) hQ hI

end ConvolutionFaithfulnessAndUniqueness

end Papers.arxiv_2301_03948

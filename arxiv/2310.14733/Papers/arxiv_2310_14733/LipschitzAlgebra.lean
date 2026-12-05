module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvann Gaudillot--Estrada, Walter D van
   Suijlekom, "Convergence of Spectral Truncations for Compact Metric Groups", arXiv:2310.14733,
   https://arxiv.org/abs/2310.14733, DOI: https://doi.org/10.1093/imrn/rnaf197. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2310_14733.OrderUnit
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Lipschitz Function Order-Unit Algebras and Borel Probability States

This module formalizes under standard Lean axioms the commutative order-unit algebra of
real-valued Lipschitz functions on a compact metric space, its optimal Lipschitz seminorm, and the
identification of its state space with Borel probability measures equipped with the
Kantorovich–Rubinstein (`1`-Wasserstein) metric for `arXiv:2310.14733`.

On any compact topological space `X`, we first endow `C(X, ℝ)` with its canonical `OrderUnitSpace`
structure (`instOrderUnitSpaceContinuousMap`) with order unit `1` and supremum norm. On any compact
metric space `X`, we then construct the bundled algebra `LipschitzAlgebra X` of real-valued
Lipschitz functions on `X`, equip it with its commutative `ℝ`-algebra, pointwise order, supremum
norm, and `OrderUnitSpace` structures, and establish the isometric order-reflecting unital
inclusion `toContinuousMapOrderUnitHom` into `C(X, ℝ)` together with the basepoint distance
elements `distFromPoint x₀`.

Next, we define the optimal Lipschitz constant seminorm `lipSeminorm X` as the infimum of all
nonnegative Lipschitz constants and prove its difference-quotient supremum formula
(`ofReal_lipSeminorm_eq_iSup`), scalar-kernel characterization (`lipSeminorm_eq_zero_iff`),
uniform diameter bound modulo scalars (`norm_sub_scalarOrderUnitHom_apply_le_diam`), and
Arzelà–Ascoli total boundedness on the unit bi-ball (`totallyBounded_lipSeminorm_unitBall`).

Finally, we prove via the Stone–Weierstrass theorem that `LipschitzAlgebra X` is uniformly dense in
`C(X, ℝ)` (`dense_range_toContinuousMap`), deduce the weak-* homeomorphism of state spaces
`stateContinuousMapHomeomorph : State C(X, ℝ) ≃ₜ State (LipschitzAlgebra X)`, combine the compact
Riesz–Markov–Kakutani representation theorem with Prokhorov compactness to obtain the weak-*
homeomorphism
`measureStateHomeomorph : MeasureTheory.ProbabilityMeasure X ≃ₜ State (LipschitzAlgebra X)`, and
establish the Kantorovich–Rubinstein duality identity (`wassersteinEDist_one_eq_iSup_lipSeminorm`)
relating `1`-Wasserstein distance to `lipSeminorm X`.

## Main declarations

* `Papers.arxiv_2310_14733.instOrderUnitSpaceContinuousMap`: canonical `OrderUnitSpace` structure
  on `C(X, ℝ)` for a compact topological space `X`.
* `Papers.arxiv_2310_14733.LipschitzAlgebra`: the commutative `ℝ`-algebra and `OrderUnitSpace` of
  real-valued Lipschitz functions on a compact metric space `X`.
* `Papers.arxiv_2310_14733.toContinuousMapOrderUnitHom`,
  `Papers.arxiv_2310_14733.distFromPoint`: isometric order-reflecting unital embedding
  `LipschitzAlgebra X → C(X, ℝ)` and the `1`-Lipschitz distance function `x ↦ dist x₀ x`.
* `Papers.arxiv_2310_14733.lipSeminorm`: optimal Lipschitz constant seminorm on
  `LipschitzAlgebra X`, with difference-quotient supremum formula (`ofReal_lipSeminorm_eq_iSup`),
  scalar kernel (`lipSeminorm_eq_zero_iff`), diameter bound
  (`norm_sub_scalarOrderUnitHom_apply_le_diam`), and Arzelà–Ascoli total boundedness
  (`totallyBounded_lipSeminorm_unitBall`).
* `Papers.arxiv_2310_14733.lipschitzSubalgebra`,
  `Papers.arxiv_2310_14733.dense_range_toContinuousMap`,
  `Papers.arxiv_2310_14733.stateContinuousMapHomeomorph`: Stone–Weierstrass density of Lipschitz
  functions in `C(X, ℝ)` and the induced weak-* homeomorphism of state spaces.
* `Papers.arxiv_2310_14733.measureState`, `Papers.arxiv_2310_14733.diracState`,
  `Papers.arxiv_2310_14733.measureStateHomeomorph`,
  `Papers.arxiv_2310_14733.wassersteinEDist_one_eq_iSup_lipSeminorm`: integration and Dirac
  states on `LipschitzAlgebra X`, the weak-* homeomorphism with Borel probability measures, and the
  Kantorovich–Rubinstein duality formula.

## Source correspondence

* Section 2.2, Example 5 (lines 150–156): `instOrderUnitSpaceContinuousMap`, `LipschitzAlgebra`,
  `lipSeminorm`, `lipSeminorm_eq_zero_iff`, `norm_sub_scalarOrderUnitHom_apply_le_diam`,
  `totallyBounded_lipSeminorm_unitBall`, `measureStateHomeomorph`,
  `wassersteinEDist_one_eq_iSup_lipSeminorm`.
* Section 3, Lipschitz algebra and difference-quotient formula (lines 212–214, 229–237, 304):
  `toContinuousMapOrderUnitHom`, `ofReal_lipSeminorm_eq_iSup`.
* Section 4, Remark 11 (lines 280–283): `lipschitzSubalgebra`, `dense_range_toContinuousMap`,
  `stateContinuousMapHomeomorph`, `measureStateHomeomorph`.
* Section 4, Proposition 15 Dirac/distance evaluation (lines 344–349):
  `distFromPoint`, `diracState`, `measureState_dirac`, `measureState_distFromPoint`,
  `abs_measureState_distFromPoint_sub_diracState`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2310_14733

/-! ### `OrderUnitSpace` structure on `C(X, ℝ)` for compact topological spaces -/

section ContinuousMapOrderUnit

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise scalar multiplication by nonnegative real numbers is monotone on `C(X, ℝ)`. -/
instance instPosSMulMonoContinuousMap : PosSMulMono ℝ C(X, ℝ) where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg x := by exact mul_le_mul_of_nonneg_left (hfg x) hc

/-- On a nonempty topological space `X`, the continuous function algebra `C(X, ℝ)` is nontrivial. -/
theorem nontrivial_continuousMap [Nonempty X] : Nontrivial C(X, ℝ) :=
  inferInstance

variable [CompactSpace X]

/-- Canonical `OrderUnitSpace` structure on `C(X, ℝ)` for a compact topological space `X`, with
distinguished order unit `1`, pointwise partial order, and supremum norm. -/
instance instOrderUnitSpaceContinuousMap : OrderUnitSpace C(X, ℝ) where
  orderUnit := 1
  orderUnit_nonneg := by intro _; exact zero_le_one
  exists_le_smul f := ⟨‖f‖, by intro x; simpa using f.apply_le_norm x⟩
  archimedean f hf := by
    intro x
    exact le_of_forall_pos_le_add fun r hr ↦ by simpa using hf r hr x
  norm_eq_sInf f := by
    have hne : {t : ℝ | 0 < t ∧ -t • (1 : C(X, ℝ)) ≤ f ∧ f ≤ t • (1 : C(X, ℝ))}.Nonempty := by
      refine ⟨‖f‖ + 1, by positivity, fun x ↦ ?_, fun x ↦ ?_⟩
      · change -(‖f‖ + 1) * 1 ≤ f x
        linarith [f.neg_norm_le_apply x]
      · change f x ≤ (‖f‖ + 1) * 1
        linarith [f.apply_le_norm x]
    refine (IsGLB.csInf_eq ⟨?_, ?_⟩ hne).symm
    · rintro t ⟨ht, hlo, hhi⟩
      refine (f.norm_le ht.le).mpr fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by simpa using hlo x, by simpa using hhi x⟩
    · intro b hb
      refine le_of_forall_pos_le_add fun ε hε ↦ hb ⟨by positivity, fun x ↦ ?_, fun x ↦ ?_⟩
      · change -(‖f‖ + ε) * 1 ≤ f x
        linarith [f.neg_norm_le_apply x]
      · change f x ≤ (‖f‖ + ε) * 1
        linarith [f.apply_le_norm x]

/-- The distinguished order unit of `C(X, ℝ)` is the constant function `1`. -/
@[simp]
theorem orderUnit_continuousMap : (OrderUnitSpace.orderUnit : C(X, ℝ)) = 1 := by
  rfl

/-- Evaluating the canonical scalar embedding `ℝ → C(X, ℝ)` at any point returns the scalar. -/
@[grind =]
theorem scalarOrderUnitHom_continuousMap_apply (r : ℝ) (x : X) :
    scalarOrderUnitHom C(X, ℝ) r x = r := by
  simp [scalarOrderUnitHom_apply]

end ContinuousMapOrderUnit

/-! ### The order-unit algebra `LipschitzAlgebra X` on a compact metric space -/

/-- The commutative `ℝ`-algebra of real-valued Lipschitz functions on a compact metric space `X`,
represented as bundled continuous maps admitting a nonnegative Lipschitz constant. -/
@[ext]
structure LipschitzAlgebra (X : Type*) [MetricSpace X] [CompactSpace X] where
  /-- The underlying continuous real-valued function on `X`. -/
  toContinuousMap : C(X, ℝ)
  /-- Existence of a nonnegative Lipschitz constant for `toContinuousMap`. -/
  exists_lipschitzWith : ∃ K : ℝ≥0, LipschitzWith K toContinuousMap

namespace LipschitzAlgebra

section AlgebraicAndOrderStructure

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- The forgetful map `toContinuousMap : LipschitzAlgebra X → C(X, ℝ)` is injective. -/
theorem toContinuousMap_injective :
    Function.Injective (LipschitzAlgebra.toContinuousMap (X := X)) :=
  fun _ _ h ↦ LipschitzAlgebra.ext h

/-- Function coercion on `LipschitzAlgebra X` via the underlying continuous map. -/
instance instFunLike : FunLike (LipschitzAlgebra X) X ℝ where
  coe f := f.toContinuousMap
  coe_injective _ _ h := toContinuousMap_injective (DFunLike.coe_injective h)

/-- Continuous map class instance on `LipschitzAlgebra X`. -/
instance instContinuousMapClass : ContinuousMapClass (LipschitzAlgebra X) X ℝ where
  map_continuous f := by exact f.toContinuousMap.continuous

/-- Coercing `f.toContinuousMap` to a function agrees with coercing `f`. -/
@[simp]
lemma coe_toContinuousMap (f : LipschitzAlgebra X) : (f.toContinuousMap : X → ℝ) = f := by
  rfl

/-- Pointwise evaluation of `f.toContinuousMap` agrees with `f`. -/
@[simp, grind =]
lemma toContinuousMap_apply (f : LipschitzAlgebra X) (x : X) : f.toContinuousMap x = f x := by
  rfl

/-- Pointwise evaluation of a bundled `LipschitzAlgebra` constructor. -/
@[simp, grind =]
lemma mk_apply (f : C(X, ℝ)) (hf : ∃ K : ℝ≥0, LipschitzWith K f) (x : X) :
    (LipschitzAlgebra.mk f hf) x = f x := by
  rfl

/-- Every function in `LipschitzAlgebra X` is continuous. -/
protected theorem continuous (f : LipschitzAlgebra X) : Continuous f :=
  f.toContinuousMap.continuous

/-- Constant real-valued function as an element of `LipschitzAlgebra X`. -/
@[expose]
def const (c : ℝ) : LipschitzAlgebra X where
  toContinuousMap := ContinuousMap.const X c
  exists_lipschitzWith := by exact ⟨0, LipschitzWith.const c⟩

/-- Definitional unfolding of `LipschitzAlgebra.const`. -/
lemma const_def (c : ℝ) :
    const (X := X) c = ⟨ContinuousMap.const X c, ⟨0, LipschitzWith.const c⟩⟩ := by
  rfl

/-- Evaluating `LipschitzAlgebra.const c` at any point yields `c`. -/
@[simp, grind =]
lemma const_apply (c : ℝ) (x : X) : const c x = c := by
  rfl

/-- Zero element of `LipschitzAlgebra X`. -/
instance instZero : Zero (LipschitzAlgebra X) where
  zero := ⟨0, by exact ⟨0, LipschitzWith.const 0⟩⟩

/-- Multiplicative identity `1` of `LipschitzAlgebra X`. -/
instance instOne : One (LipschitzAlgebra X) where
  one := ⟨1, by exact ⟨0, LipschitzWith.const 1⟩⟩

private lemma exists_lipschitzWith_add (f g : LipschitzAlgebra X) :
    ∃ K : ℝ≥0, LipschitzWith K (f.toContinuousMap + g.toContinuousMap) := by
  obtain ⟨K₁, hK₁⟩ := f.exists_lipschitzWith
  obtain ⟨K₂, hK₂⟩ := g.exists_lipschitzWith
  refine ⟨K₁ + K₂, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change |(f x + g x) - (f y + g y)| ≤ (K₁ + K₂ : ℝ≥0) * dist x y
  have h1 : |f x - f y| ≤ K₁ * dist x y := hK₁.dist_le_mul x y
  have h2 : |g x - g y| ≤ K₂ * dist x y := hK₂.dist_le_mul x y
  have htri : |(f x + g x) - (f y + g y)| ≤ |f x - f y| + |g x - g y| := by
    simpa [add_sub_add_comm] using abs_add_le (f x - f y) (g x - g y)
  push_cast
  linarith

private lemma exists_lipschitzWith_neg (f : LipschitzAlgebra X) :
    ∃ K : ℝ≥0, LipschitzWith K (-f.toContinuousMap) := by
  obtain ⟨K, hK⟩ := f.exists_lipschitzWith
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change |-f x - -f y| ≤ K * dist x y
  have h : |f x - f y| ≤ K * dist x y := hK.dist_le_mul x y
  have hneg : -f x - -f y = -(f x - f y) := by ring
  rw [hneg, abs_neg]
  exact h

private lemma exists_lipschitzWith_sub (f g : LipschitzAlgebra X) :
    ∃ K : ℝ≥0, LipschitzWith K (f.toContinuousMap - g.toContinuousMap) := by
  rw [sub_eq_add_neg]
  exact exists_lipschitzWith_add f ⟨-g.toContinuousMap, exists_lipschitzWith_neg g⟩

private lemma exists_lipschitzWith_mul (f g : LipschitzAlgebra X) :
    ∃ K : ℝ≥0, LipschitzWith K (f.toContinuousMap * g.toContinuousMap) := by
  obtain ⟨K₁, hK₁⟩ := f.exists_lipschitzWith
  obtain ⟨K₂, hK₂⟩ := g.exists_lipschitzWith
  refine ⟨K₁ * ‖g.toContinuousMap‖₊ + ‖f.toContinuousMap‖₊ * K₂,
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change |f x * g x - f y * g y| ≤
    (K₁ * ‖g.toContinuousMap‖₊ + ‖f.toContinuousMap‖₊ * K₂ : ℝ≥0) * dist x y
  have hsplit : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by ring
  have h1 : |f x - f y| ≤ K₁ * dist x y := hK₁.dist_le_mul x y
  have h2 : |g x - g y| ≤ K₂ * dist x y := hK₂.dist_le_mul x y
  have hgx : |g x| ≤ ‖g.toContinuousMap‖ := g.toContinuousMap.norm_coe_le_norm x
  have hfy : |f y| ≤ ‖f.toContinuousMap‖ := f.toContinuousMap.norm_coe_le_norm y
  calc
    |f x * g x - f y * g y|
      = |(f x - f y) * g x + f y * (g x - g y)| := by rw [hsplit]
    _ ≤ |(f x - f y) * g x| + |f y * (g x - g y)| := abs_add_le _ _
    _ = |f x - f y| * |g x| + |f y| * |g x - g y| := by rw [abs_mul, abs_mul]
    _ ≤ (K₁ * dist x y) * ‖g.toContinuousMap‖ + ‖f.toContinuousMap‖ * (K₂ * dist x y) := by
        gcongr
    _ = (K₁ * ‖g.toContinuousMap‖₊ + ‖f.toContinuousMap‖₊ * K₂ : ℝ≥0) * dist x y := by
        push_cast
        ring

private lemma exists_lipschitzWith_smul (r : ℝ) (f : LipschitzAlgebra X) :
    ∃ K : ℝ≥0, LipschitzWith K (r • f.toContinuousMap) := by
  obtain ⟨K, hK⟩ := f.exists_lipschitzWith
  refine ⟨‖r‖₊ * K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change |r * f x - r * f y| ≤ (‖r‖₊ * K : ℝ≥0) * dist x y
  rw [← mul_sub, abs_mul]
  have h : |f x - f y| ≤ K * dist x y := hK.dist_le_mul x y
  calc
    |r| * |f x - f y| ≤ |r| * (K * dist x y) := by gcongr
    _ = (‖r‖₊ * K : ℝ≥0) * dist x y := by
        push_cast
        rw [Real.norm_eq_abs, mul_assoc]

private lemma exists_lipschitzWith_nsmul (n : ℕ) (f : LipschitzAlgebra X) :
    ∃ K : ℝ≥0, LipschitzWith K (n • f.toContinuousMap) := by
  have hEq : (n • f.toContinuousMap : C(X, ℝ)) = (n : ℝ) • f.toContinuousMap := by
    ext x
    simp
  rw [hEq]
  exact exists_lipschitzWith_smul (n : ℝ) f

private lemma exists_lipschitzWith_zsmul (z : ℤ) (f : LipschitzAlgebra X) :
    ∃ K : ℝ≥0, LipschitzWith K (z • f.toContinuousMap) := by
  have hEq : (z • f.toContinuousMap : C(X, ℝ)) = (z : ℝ) • f.toContinuousMap := by
    ext x
    simp
  rw [hEq]
  exact exists_lipschitzWith_smul (z : ℝ) f

private lemma exists_lipschitzWith_pow (f : LipschitzAlgebra X) :
    ∀ n : ℕ, ∃ K : ℝ≥0, LipschitzWith K (f.toContinuousMap ^ n)
  | 0 => ⟨0, LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp⟩
  | n + 1 => by
      rw [pow_succ]
      exact exists_lipschitzWith_mul ⟨f.toContinuousMap ^ n, exists_lipschitzWith_pow f n⟩ f

/-- Pointwise addition on `LipschitzAlgebra X`. -/
instance instAdd : Add (LipschitzAlgebra X) where
  add f g := ⟨f.toContinuousMap + g.toContinuousMap, by exact exists_lipschitzWith_add f g⟩

/-- Pointwise negation on `LipschitzAlgebra X`. -/
instance instNeg : Neg (LipschitzAlgebra X) where
  neg f := ⟨-f.toContinuousMap, by exact exists_lipschitzWith_neg f⟩

/-- Pointwise subtraction on `LipschitzAlgebra X`. -/
instance instSub : Sub (LipschitzAlgebra X) where
  sub f g := ⟨f.toContinuousMap - g.toContinuousMap, by exact exists_lipschitzWith_sub f g⟩

/-- Pointwise multiplication on `LipschitzAlgebra X`. -/
instance instMul : Mul (LipschitzAlgebra X) where
  mul f g := ⟨f.toContinuousMap * g.toContinuousMap, by exact exists_lipschitzWith_mul f g⟩

/-- Natural-number scalar multiplication on `LipschitzAlgebra X`. -/
instance instNSMul : SMul ℕ (LipschitzAlgebra X) where
  smul n f := ⟨n • f.toContinuousMap, by exact exists_lipschitzWith_nsmul n f⟩

/-- Integer scalar multiplication on `LipschitzAlgebra X`. -/
instance instZSMul : SMul ℤ (LipschitzAlgebra X) where
  smul z f := ⟨z • f.toContinuousMap, by exact exists_lipschitzWith_zsmul z f⟩

/-- Real scalar multiplication on `LipschitzAlgebra X`. -/
instance instSMul : SMul ℝ (LipschitzAlgebra X) where
  smul r f := ⟨r • f.toContinuousMap, by exact exists_lipschitzWith_smul r f⟩

/-- Natural-number cast into `LipschitzAlgebra X`. -/
instance instNatCast : NatCast (LipschitzAlgebra X) where
  natCast n := ⟨n, by exact ⟨0, LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp⟩⟩

/-- Integer cast into `LipschitzAlgebra X`. -/
instance instIntCast : IntCast (LipschitzAlgebra X) where
  intCast z := ⟨z, by exact ⟨0, LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp⟩⟩

/-- Natural-number powers on `LipschitzAlgebra X`. -/
instance instPow : Pow (LipschitzAlgebra X) ℕ where
  pow f n := ⟨f.toContinuousMap ^ n, by exact exists_lipschitzWith_pow f n⟩

/-- Underlying continuous map of `0 : LipschitzAlgebra X`. -/
@[simp]
lemma toContinuousMap_zero : (0 : LipschitzAlgebra X).toContinuousMap = 0 := by rfl

/-- Underlying continuous map of `1 : LipschitzAlgebra X`. -/
@[simp]
lemma toContinuousMap_one : (1 : LipschitzAlgebra X).toContinuousMap = 1 := by rfl

/-- Underlying continuous map of a sum in `LipschitzAlgebra X`. -/
@[simp]
lemma toContinuousMap_add (f g : LipschitzAlgebra X) :
    (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := by rfl

/-- Underlying continuous map of a negation in `LipschitzAlgebra X`. -/
@[simp]
lemma toContinuousMap_neg (f : LipschitzAlgebra X) :
    (-f).toContinuousMap = -f.toContinuousMap := by rfl

/-- Underlying continuous map of a difference in `LipschitzAlgebra X`. -/
@[simp]
lemma toContinuousMap_sub (f g : LipschitzAlgebra X) :
    (f - g).toContinuousMap = f.toContinuousMap - g.toContinuousMap := by rfl

/-- Underlying continuous map of a product in `LipschitzAlgebra X`. -/
@[simp]
lemma toContinuousMap_mul (f g : LipschitzAlgebra X) :
    (f * g).toContinuousMap = f.toContinuousMap * g.toContinuousMap := by rfl

/-- Underlying continuous map of a real scalar multiple in `LipschitzAlgebra X`. -/
@[simp]
lemma toContinuousMap_smul (r : ℝ) (f : LipschitzAlgebra X) :
    (r • f).toContinuousMap = r • f.toContinuousMap := by rfl

/-- Underlying continuous map of a natural power in `LipschitzAlgebra X`. -/
@[simp]
lemma toContinuousMap_pow (f : LipschitzAlgebra X) (n : ℕ) :
    (f ^ n).toContinuousMap = f.toContinuousMap ^ n := by rfl

/-- Pointwise evaluation of `0 : LipschitzAlgebra X`. -/
@[simp, grind =]
lemma zero_apply (x : X) : (0 : LipschitzAlgebra X) x = 0 := by rfl

/-- Pointwise evaluation of `1 : LipschitzAlgebra X`. -/
@[simp, grind =]
lemma one_apply (x : X) : (1 : LipschitzAlgebra X) x = 1 := by rfl

/-- Pointwise evaluation of a sum in `LipschitzAlgebra X`. -/
@[simp, grind =]
lemma add_apply (f g : LipschitzAlgebra X) (x : X) : (f + g) x = f x + g x := by rfl

/-- Pointwise evaluation of a negation in `LipschitzAlgebra X`. -/
@[simp, grind =]
lemma neg_apply (f : LipschitzAlgebra X) (x : X) : (-f) x = -f x := by rfl

/-- Pointwise evaluation of a difference in `LipschitzAlgebra X`. -/
@[simp, grind =]
lemma sub_apply (f g : LipschitzAlgebra X) (x : X) : (f - g) x = f x - g x := by rfl

/-- Pointwise evaluation of a product in `LipschitzAlgebra X`. -/
@[simp, grind =]
lemma mul_apply (f g : LipschitzAlgebra X) (x : X) : (f * g) x = f x * g x := by rfl

/-- Pointwise evaluation of a real scalar multiple in `LipschitzAlgebra X`. -/
@[simp, grind =]
lemma smul_apply (r : ℝ) (f : LipschitzAlgebra X) (x : X) : (r • f) x = r * f x := by rfl

/-- Pointwise evaluation of a natural power in `LipschitzAlgebra X`. -/
@[simp, grind =]
lemma pow_apply (f : LipschitzAlgebra X) (n : ℕ) (x : X) : (f ^ n) x = f x ^ n := by rfl

/-- Additive commutative group structure on `LipschitzAlgebra X`. -/
instance instAddCommGroup : AddCommGroup (LipschitzAlgebra X) :=
  toContinuousMap_injective.addCommGroup toContinuousMap
    (by rfl) (by intro _ _; rfl) (by intro _; rfl) (by intro _ _; rfl)
    (by intro _ _; rfl) (by intro _ _; rfl)

/-- Commutative ring structure on `LipschitzAlgebra X`. -/
instance instCommRing : CommRing (LipschitzAlgebra X) :=
  toContinuousMap_injective.commRing toContinuousMap
    (by rfl) (by rfl) (by intro _ _; rfl) (by intro _ _; rfl) (by intro _; rfl)
    (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl)
    (by intro _; rfl) (by intro _; rfl)

/-- Commutative `ℝ`-algebra structure on `LipschitzAlgebra X`. -/
instance instAlgebra : Algebra ℝ (LipschitzAlgebra X) where
  algebraMap :=
    { toFun := const
      map_one' := by rfl
      map_mul' := by intro _ _; ext; rfl
      map_zero' := by rfl
      map_add' := by intro _ _; ext; rfl }
  commutes' := by intro _ _; ext; exact mul_comm _ _
  smul_def' := by intro _ _; rfl

/-- Evaluating `algebraMap ℝ (LipschitzAlgebra X) r` at any point yields `r`. -/
@[simp, grind =]
lemma algebraMap_apply (r : ℝ) (x : X) : algebraMap ℝ (LipschitzAlgebra X) r x = r := by
  rfl

/-- Pointwise partial order on `LipschitzAlgebra X`. -/
instance instPartialOrder : PartialOrder (LipschitzAlgebra X) :=
  PartialOrder.lift toContinuousMap (by exact toContinuousMap_injective)

/-- Pointwise characterization of the partial order on `LipschitzAlgebra X`. -/
theorem le_def {f g : LipschitzAlgebra X} : f ≤ g ↔ ∀ x : X, f x ≤ g x :=
  Iff.rfl

/-- Pointwise characterization of `f ≤ g` in `LipschitzAlgebra X`. -/
@[simp, grind =]
lemma le_iff {f g : LipschitzAlgebra X} : f ≤ g ↔ ∀ x : X, f x ≤ g x :=
  Iff.rfl

/-- Ordered additive commutative group structure on `LipschitzAlgebra X`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (LipschitzAlgebra X) where
  add_le_add_left a b hab c x := by
    have hx : a x ≤ b x := hab x
    change a x + c x ≤ b x + c x
    linarith

/-- Monotonicity of nonnegative scalar multiplication on `LipschitzAlgebra X`. -/
instance instPosSMulMono : PosSMulMono ℝ (LipschitzAlgebra X) where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg x := by exact mul_le_mul_of_nonneg_left (hfg x) hc

/-- Supremum norm and induced metric structure on `LipschitzAlgebra X`, pulled back isometrically
along `toContinuousMap : LipschitzAlgebra X → C(X, ℝ)`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (LipschitzAlgebra X) where
  __ := MetricSpace.induced toContinuousMap toContinuousMap_injective inferInstance
  __ := instAddCommGroup
  norm f := ‖f.toContinuousMap‖
  dist_eq f g := by exact dist_eq_norm_neg_add f.toContinuousMap g.toContinuousMap

/-- The norm on `LipschitzAlgebra X` coincides with the supremum norm on `C(X, ℝ)`. -/
@[simp]
theorem norm_toContinuousMap (f : LipschitzAlgebra X) : ‖f.toContinuousMap‖ = ‖f‖ := by
  rfl

/-- Definitional characterization of the norm on `LipschitzAlgebra X`. -/
theorem norm_def (f : LipschitzAlgebra X) : ‖f‖ = ‖f.toContinuousMap‖ := by
  rfl

/-- Distance in `LipschitzAlgebra X` agrees with uniform distance in `C(X, ℝ)`. -/
@[simp]
theorem dist_toContinuousMap (f g : LipschitzAlgebra X) :
    dist f.toContinuousMap g.toContinuousMap = dist f g := by
  rfl

/-- The inclusion `toContinuousMap : LipschitzAlgebra X → C(X, ℝ)` is an isometry. -/
theorem isometry_toContinuousMap : Isometry (LipschitzAlgebra.toContinuousMap (X := X)) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Pointwise bound `|f x| ≤ ‖f‖` for `f : LipschitzAlgebra X`. -/
theorem abs_apply_le_norm (f : LipschitzAlgebra X) (x : X) : |f x| ≤ ‖f‖ :=
  f.toContinuousMap.norm_coe_le_norm x

/-- Pointwise upper bound `f x ≤ ‖f‖` for `f : LipschitzAlgebra X`. -/
theorem apply_le_norm (f : LipschitzAlgebra X) (x : X) : f x ≤ ‖f‖ :=
  f.toContinuousMap.apply_le_norm x

/-- Pointwise lower bound `-‖f‖ ≤ f x` for `f : LipschitzAlgebra X`. -/
theorem neg_norm_le_apply (f : LipschitzAlgebra X) (x : X) : -‖f‖ ≤ f x :=
  f.toContinuousMap.neg_norm_le_apply x

/-- Supremum-norm bound criterion on `LipschitzAlgebra X`: for `0 ≤ C`, `‖f‖ ≤ C` if and only if
`|f x| ≤ C` for all `x : X`. -/
theorem norm_le {f : LipschitzAlgebra X} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x : X, |f x| ≤ C :=
  f.toContinuousMap.norm_le hC

/-- Submultiplicativity of the supremum norm on `LipschitzAlgebra X`. -/
theorem norm_mul_le (f g : LipschitzAlgebra X) : ‖f * g‖ ≤ ‖f‖ * ‖g‖ :=
  _root_.norm_mul_le f.toContinuousMap g.toContinuousMap

/-- Normed `ℝ`-vector space structure on `LipschitzAlgebra X`. -/
instance instNormedSpace : NormedSpace ℝ (LipschitzAlgebra X) where
  norm_smul_le r f := by exact norm_smul_le r f.toContinuousMap

/-- Canonical `OrderUnitSpace` structure on `LipschitzAlgebra X` with order unit `1`. -/
instance instOrderUnitSpace : OrderUnitSpace (LipschitzAlgebra X) where
  orderUnit := 1
  orderUnit_nonneg := by intro _; exact zero_le_one
  exists_le_smul f := ⟨‖f‖, by intro x; simpa using f.apply_le_norm x⟩
  archimedean f hf := by
    intro x
    exact le_of_forall_pos_le_add fun r hr ↦ by simpa using hf r hr x
  norm_eq_sInf f := by
    exact OrderUnitSpace.norm_eq_sInf f.toContinuousMap

/-- The distinguished order unit of `LipschitzAlgebra X` is the constant function `1`. -/
@[simp]
theorem orderUnit_eq_one : (OrderUnitSpace.orderUnit : LipschitzAlgebra X) = 1 := by
  rfl

/-- Evaluating `scalarOrderUnitHom (LipschitzAlgebra X) r` at any point returns `r`. -/
@[grind =]
theorem scalarOrderUnitHom_apply_pt (r : ℝ) (x : X) :
    scalarOrderUnitHom (LipschitzAlgebra X) r x = r := by
  simp [scalarOrderUnitHom_apply]

/-- On an empty space `X`, `LipschitzAlgebra X` is a subsingleton. -/
instance instSubsingleton [IsEmpty X] : Subsingleton (LipschitzAlgebra X) :=
  ⟨by intro f g; ext x; exact isEmptyElim x⟩

/-- On a nonempty compact metric space `X`, `LipschitzAlgebra X` is nontrivial. -/
instance instNontrivial [Nonempty X] : Nontrivial (LipschitzAlgebra X) :=
  ⟨⟨0, 1, by
    intro h
    exact zero_ne_one (congrArg toContinuousMap h : (0 : C(X, ℝ)) = 1)⟩⟩

end AlgebraicAndOrderStructure

end LipschitzAlgebra

/-! ### Unital inclusion into `C(X, ℝ)` and distance-from-basepoint elements -/

section InclusionAndDistance

variable (X : Type*) [MetricSpace X] [CompactSpace X]

/-- Unital `ℝ`-algebra homomorphism embedding `LipschitzAlgebra X` into `C(X, ℝ)`. -/
def toContinuousMapAlgHom : LipschitzAlgebra X →ₐ[ℝ] C(X, ℝ) where
  toFun := LipschitzAlgebra.toContinuousMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Definitional unfolding of `toContinuousMapAlgHom`. -/
lemma toContinuousMapAlgHom_def (f : LipschitzAlgebra X) :
    toContinuousMapAlgHom X f = f.toContinuousMap := by
  rfl

/-- Applying `toContinuousMapAlgHom X` extracts `f.toContinuousMap`. -/
@[simp, grind =]
lemma toContinuousMapAlgHom_apply (f : LipschitzAlgebra X) :
    toContinuousMapAlgHom X f = f.toContinuousMap := by
  rfl

/-- Order-unit morphism embedding `LipschitzAlgebra X` isometrically and order-reflectingly into
`C(X, ℝ)`. -/
def toContinuousMapOrderUnitHom : OrderUnitHom (LipschitzAlgebra X) C(X, ℝ) where
  toLinearMap := (toContinuousMapAlgHom X).toLinearMap
  map_orderUnit' := rfl
  monotone' _ _ hfg := hfg

/-- Definitional characterization of `toContinuousMapOrderUnitHom`. -/
lemma toContinuousMapOrderUnitHom_def (f : LipschitzAlgebra X) :
    toContinuousMapOrderUnitHom X f = f.toContinuousMap := by
  rfl

/-- Applying `toContinuousMapOrderUnitHom X` extracts `f.toContinuousMap`. -/
@[simp, grind =]
lemma toContinuousMapOrderUnitHom_apply (f : LipschitzAlgebra X) :
    toContinuousMapOrderUnitHom X f = f.toContinuousMap := by
  rfl

/-- `toContinuousMapOrderUnitHom X` preserves the supremum norm isometrically. -/
theorem norm_toContinuousMapOrderUnitHom (f : LipschitzAlgebra X) :
    ‖toContinuousMapOrderUnitHom X f‖ = ‖f‖ := by
  rfl

/-- `toContinuousMapOrderUnitHom X` is an isometry. -/
theorem isometry_toContinuousMapOrderUnitHom : Isometry (toContinuousMapOrderUnitHom X) :=
  LipschitzAlgebra.isometry_toContinuousMap

/-- `toContinuousMapOrderUnitHom X` is injective. -/
theorem toContinuousMapOrderUnitHom_injective :
    Function.Injective (toContinuousMapOrderUnitHom X) :=
  LipschitzAlgebra.toContinuousMap_injective

/-- `toContinuousMapOrderUnitHom X` reflects and preserves the pointwise order. -/
theorem toContinuousMapOrderUnitHom_le_iff {f g : LipschitzAlgebra X} :
    toContinuousMapOrderUnitHom X f ≤ toContinuousMapOrderUnitHom X g ↔ f ≤ g :=
  Iff.rfl

variable {X}

/-- The `1`-Lipschitz distance function `x ↦ dist x₀ x` from a basepoint `x₀ : X` as an element of
`LipschitzAlgebra X`. -/
def distFromPoint (x₀ : X) : LipschitzAlgebra X where
  toContinuousMap := ⟨dist x₀, continuous_const.dist continuous_id⟩
  exists_lipschitzWith := ⟨1, LipschitzWith.dist_right x₀⟩

/-- Definitional characterization of `distFromPoint`. -/
lemma distFromPoint_def (x₀ : X) :
    distFromPoint x₀ =
      ⟨⟨dist x₀, continuous_const.dist continuous_id⟩, ⟨1, LipschitzWith.dist_right x₀⟩⟩ := by
  rfl

/-- Evaluating `distFromPoint x₀` at `x` gives `dist x₀ x`. -/
@[simp, grind =]
lemma distFromPoint_apply (x₀ x : X) : distFromPoint x₀ x = dist x₀ x := by
  rfl

/-- `distFromPoint x₀` vanishes at its basepoint `x₀`. -/
theorem distFromPoint_self (x₀ : X) : distFromPoint x₀ x₀ = 0 :=
  dist_self x₀

/-- `distFromPoint x₀` is nonnegative in `LipschitzAlgebra X`. -/
theorem distFromPoint_nonneg (x₀ : X) : 0 ≤ distFromPoint x₀ :=
  fun _ ↦ dist_nonneg

/-- `distFromPoint x₀` is `1`-Lipschitz. -/
theorem lipschitzWith_distFromPoint (x₀ : X) : LipschitzWith 1 (distFromPoint x₀) :=
  LipschitzWith.dist_right x₀

end InclusionAndDistance

/-! ### Optimal Lipschitz constant seminorm `lipSeminorm` -/

section LipSeminorm

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- The set `{k : ℝ | 0 ≤ k ∧ ∀ x y : X, |f x - f y| ≤ k * dist x y}` of nonnegative Lipschitz
constants for `f : LipschitzAlgebra X` is nonempty. -/
theorem nonempty_lipschitzConstSet (f : LipschitzAlgebra X) :
    {k : ℝ | 0 ≤ k ∧ ∀ x y : X, |f x - f y| ≤ k * dist x y}.Nonempty := by
  obtain ⟨K, hK⟩ := f.exists_lipschitzWith
  exact ⟨K, K.coe_nonneg, fun x y ↦ hK.dist_le_mul x y⟩

/-- The set `{k : ℝ | 0 ≤ k ∧ ∀ x y : X, |f x - f y| ≤ k * dist x y}` of nonnegative Lipschitz
constants for `f : LipschitzAlgebra X` is bounded below by `0`. -/
theorem bddBelow_lipschitzConstSet (f : LipschitzAlgebra X) :
    BddBelow {k : ℝ | 0 ≤ k ∧ ∀ x y : X, |f x - f y| ≤ k * dist x y} :=
  ⟨0, fun _ hk ↦ hk.1⟩

private def rawLipConst (f : LipschitzAlgebra X) : ℝ :=
  sInf {k : ℝ | 0 ≤ k ∧ ∀ x y : X, |f x - f y| ≤ k * dist x y}

private lemma rawLipConst_nonneg (f : LipschitzAlgebra X) : 0 ≤ rawLipConst f :=
  le_csInf (nonempty_lipschitzConstSet f) fun _ hk ↦ hk.1

private lemma abs_sub_le_rawLipConst_mul (f : LipschitzAlgebra X) (x y : X) :
    |f x - f y| ≤ rawLipConst f * dist x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hpos : 0 < dist x y := dist_pos.mpr hxy
    rw [← div_le_iff₀ hpos]
    exact le_csInf (nonempty_lipschitzConstSet f) fun k hk ↦ (div_le_iff₀ hpos).mpr (hk.2 x y)

private lemma rawLipConst_le_of_nonneg {f : LipschitzAlgebra X} {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ x y : X, |f x - f y| ≤ k * dist x y) : rawLipConst f ≤ k :=
  csInf_le (bddBelow_lipschitzConstSet f) ⟨hk, h⟩

variable (X) in
/-- Optimal Lipschitz constant seminorm `L(f) = inf {k ≥ 0 : ∀ x y, |f x - f y| ≤ k * dist x y}` on
`LipschitzAlgebra X`. -/
def lipSeminorm : Seminorm ℝ (LipschitzAlgebra X) :=
  Seminorm.ofSMulLE rawLipConst
    (le_antisymm (rawLipConst_le_of_nonneg le_rfl fun _ _ ↦ by simp) (rawLipConst_nonneg 0))
    (fun f g ↦ rawLipConst_le_of_nonneg
      (add_nonneg (rawLipConst_nonneg f) (rawLipConst_nonneg g)) fun x y ↦ by
        calc
          |(f + g) x - (f + g) y|
            = |(f x - f y) + (g x - g y)| := by
                simp only [LipschitzAlgebra.add_apply]
                ring_nf
          _ ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
          _ ≤ rawLipConst f * dist x y + rawLipConst g * dist x y :=
                add_le_add (abs_sub_le_rawLipConst_mul f x y) (abs_sub_le_rawLipConst_mul g x y)
          _ = (rawLipConst f + rawLipConst g) * dist x y := (add_mul _ _ _).symm)
    (fun r f ↦ rawLipConst_le_of_nonneg
      (mul_nonneg (norm_nonneg r) (rawLipConst_nonneg f)) fun x y ↦ by
        calc
          |(r • f) x - (r • f) y|
            = ‖r‖ * |f x - f y| := by
                simp only [LipschitzAlgebra.smul_apply, ← mul_sub, abs_mul, Real.norm_eq_abs]
          _ ≤ ‖r‖ * (rawLipConst f * dist x y) :=
                mul_le_mul_of_nonneg_left (abs_sub_le_rawLipConst_mul f x y) (norm_nonneg r)
          _ = (‖r‖ * rawLipConst f) * dist x y := (mul_assoc _ _ _).symm)

/-- Definitional formula for `lipSeminorm X f` as the infimum of nonnegative Lipschitz constants. -/
theorem lipSeminorm_def (f : LipschitzAlgebra X) :
    lipSeminorm X f = sInf {k : ℝ | 0 ≤ k ∧ ∀ x y : X, |f x - f y| ≤ k * dist x y} := by
  rfl

/-- Nonnegativity of the optimal Lipschitz seminorm `lipSeminorm X f`. -/
theorem lipSeminorm_nonneg (f : LipschitzAlgebra X) : 0 ≤ lipSeminorm X f :=
  rawLipConst_nonneg f

/-- Sharp Lipschitz bound `|f x - f y| ≤ lipSeminorm X f * dist x y` for every
`f : LipschitzAlgebra X` and `x, y : X`. -/
theorem abs_sub_apply_le_lipSeminorm_mul (f : LipschitzAlgebra X) (x y : X) :
    |f x - f y| ≤ lipSeminorm X f * dist x y :=
  abs_sub_le_rawLipConst_mul f x y

/-- Every `f : LipschitzAlgebra X` is `LipschitzWith` its optimal Lipschitz constant
`⟨lipSeminorm X f, lipSeminorm_nonneg f⟩`. -/
theorem lipschitzWith_lipSeminorm (f : LipschitzAlgebra X) :
    LipschitzWith ⟨lipSeminorm X f, lipSeminorm_nonneg f⟩ f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ abs_sub_apply_le_lipSeminorm_mul f x y

/-- Characterization of `lipSeminorm X f ≤ k` for `0 ≤ k` by the pointwise Lipschitz inequality. -/
theorem lipSeminorm_le_iff {f : LipschitzAlgebra X} {k : ℝ} (hk : 0 ≤ k) :
    lipSeminorm X f ≤ k ↔ ∀ x y : X, |f x - f y| ≤ k * dist x y := by
  refine ⟨fun hle x y ↦ (abs_sub_apply_le_lipSeminorm_mul f x y).trans
    (mul_le_mul_of_nonneg_right hle dist_nonneg), rawLipConst_le_of_nonneg hk⟩

/-- `lipSeminorm X f ≤ K` holds if and only if `LipschitzWith K f` holds. -/
theorem lipSeminorm_le_nnreal_iff {f : LipschitzAlgebra X} {K : ℝ≥0} :
    lipSeminorm X f ≤ K ↔ LipschitzWith K f := by
  rw [lipSeminorm_le_iff K.coe_nonneg, lipschitzWith_iff_dist_le_mul]
  rfl

/-- `lipSeminorm X f ≤ 1` holds if and only if `f` is `1`-Lipschitz. -/
theorem lipSeminorm_le_one_iff {f : LipschitzAlgebra X} :
    lipSeminorm X f ≤ 1 ↔ LipschitzWith 1 f := by
  simpa using lipSeminorm_le_nnreal_iff (f := f) (K := 1)

/-- The basepoint distance function `distFromPoint x₀` has Lipschitz seminorm at most `1`. -/
theorem lipSeminorm_distFromPoint_le_one (x₀ : X) :
    lipSeminorm X (distFromPoint x₀) ≤ 1 :=
  lipSeminorm_le_one_iff.mpr (lipschitzWith_distFromPoint x₀)

/-- Difference-quotient supremum characterization of `lipSeminorm X f` in `ℝ≥0∞`, expressing
`ENNReal.ofReal (lipSeminorm X f)` as the supremum over distinct `x, y : X` of
`ENNReal.ofReal (|f x - f y| / dist x y)`. -/
theorem ofReal_lipSeminorm_eq_iSup (f : LipschitzAlgebra X) :
    ENNReal.ofReal (lipSeminorm X f) =
      ⨆ (x : X) (y : X) (_ : x ≠ y), ENNReal.ofReal (|f x - f y| / dist x y) := by
  set S : ℝ≥0∞ := ⨆ (x : X) (y : X) (_ : x ≠ y), ENNReal.ofReal (|f x - f y| / dist x y)
  have hSle : S ≤ ENNReal.ofReal (lipSeminorm X f) := by
    refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hxy ↦ ENNReal.ofReal_le_ofReal ?_
    exact (div_le_iff₀ (dist_pos.mpr hxy)).mpr (abs_sub_apply_le_lipSeminorm_mul f x y)
  refine le_antisymm ?_ hSle
  have hStop : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSle
  rw [ENNReal.ofReal_le_iff_le_toReal hStop, lipSeminorm_le_iff ENNReal.toReal_nonneg]
  intro x y
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hpos : 0 < dist x y := dist_pos.mpr hxy
    rw [← div_le_iff₀ hpos]
    have hmem : ENNReal.ofReal (|f x - f y| / dist x y) ≤ S :=
      le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le hxy le_rfl))
    exact (ENNReal.ofReal_le_iff_le_toReal hStop).mp hmem

/-- The Lipschitz seminorm vanishes at the order unit `1`. -/
@[simp]
theorem lipSeminorm_one : lipSeminorm X (1 : LipschitzAlgebra X) = 0 :=
  le_antisymm ((lipSeminorm_le_iff le_rfl).mpr fun _ _ ↦ by simp) (lipSeminorm_nonneg 1)

/-- The Lipschitz seminorm vanishes on constant functions `LipschitzAlgebra.const c`. -/
@[simp]
theorem lipSeminorm_const (c : ℝ) : lipSeminorm X (LipschitzAlgebra.const c) = 0 :=
  le_antisymm ((lipSeminorm_le_iff le_rfl).mpr fun _ _ ↦ by simp) (lipSeminorm_nonneg _)

/-- Scalar kernel characterization of `lipSeminorm X`: `lipSeminorm X f = 0` holds if and only if
`f` lies in the range of `scalarOrderUnitHom (LipschitzAlgebra X)` (holds unconditionally whether
`X` is nonempty or empty). -/
theorem lipSeminorm_eq_zero_iff (f : LipschitzAlgebra X) :
    lipSeminorm X f = 0 ↔ f ∈ Set.range (scalarOrderUnitHom (LipschitzAlgebra X)) := by
  constructor
  · intro hf0
    by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      refine ⟨f x₀, DFunLike.ext _ _ fun x ↦ ?_⟩
      rw [LipschitzAlgebra.scalarOrderUnitHom_apply_pt]
      have hdist := abs_sub_apply_le_lipSeminorm_mul f x x₀
      rw [hf0, zero_mul, abs_nonpos_iff, sub_eq_zero] at hdist
      exact hdist.symm
    · have : IsEmpty X := not_nonempty_iff.mp hX
      exact ⟨0, Subsingleton.elim _ _⟩
  · rintro ⟨r, rfl⟩
    rw [scalarOrderUnitHom_apply, map_smul_eq_mul, LipschitzAlgebra.orderUnit_eq_one,
      lipSeminorm_one, mul_zero]

/-- Homogeneous diameter bound modulo scalars: for every `f : LipschitzAlgebra X` and basepoint
`x₀ : X`, the supremum norm of `f - scalarOrderUnitHom (LipschitzAlgebra X) (f x₀)` is at most
`lipSeminorm X f * Metric.diam Set.univ`. -/
theorem norm_sub_scalarOrderUnitHom_apply_le_mul_diam (f : LipschitzAlgebra X) (x₀ : X) :
    ‖f - scalarOrderUnitHom (LipschitzAlgebra X) (f x₀)‖ ≤
      lipSeminorm X f * Metric.diam (Set.univ : Set X) := by
  rw [LipschitzAlgebra.norm_le (mul_nonneg (lipSeminorm_nonneg f) Metric.diam_nonneg)]
  intro x
  rw [LipschitzAlgebra.sub_apply, LipschitzAlgebra.scalarOrderUnitHom_apply_pt]
  calc
    |f x - f x₀| ≤ lipSeminorm X f * dist x x₀ := abs_sub_apply_le_lipSeminorm_mul f x x₀
    _ ≤ lipSeminorm X f * Metric.diam (Set.univ : Set X) :=
      mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ x₀))
        (lipSeminorm_nonneg f)

/-- Unit-ball diameter bound modulo scalars: for any basepoint `x₀ : X` and `f : LipschitzAlgebra X`
satisfying `lipSeminorm X f ≤ 1`,
`‖f - scalarOrderUnitHom (LipschitzAlgebra X) (f x₀)‖ ≤ Metric.diam (Set.univ : Set X)`. -/
theorem norm_sub_scalarOrderUnitHom_apply_le_diam {f : LipschitzAlgebra X} (x₀ : X)
    (hf : lipSeminorm X f ≤ 1) :
    ‖f - scalarOrderUnitHom (LipschitzAlgebra X) (f x₀)‖ ≤ Metric.diam (Set.univ : Set X) :=
  (norm_sub_scalarOrderUnitHom_apply_le_mul_diam f x₀).trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hf Metric.diam_nonneg

/-- On a nonempty compact metric space `X`, every `f : LipschitzAlgebra X` with
`lipSeminorm X f ≤ 1` lies within distance `Metric.diam Set.univ` of a scalar multiple of the order
unit. -/
theorem exists_scalar_norm_sub_le_diam [Nonempty X] {f : LipschitzAlgebra X}
    (hf : lipSeminorm X f ≤ 1) :
    ∃ r : ℝ, ‖f - scalarOrderUnitHom (LipschitzAlgebra X) r‖ ≤ Metric.diam (Set.univ : Set X) :=
  let ⟨x₀⟩ := ‹Nonempty X›
  ⟨f x₀, norm_sub_scalarOrderUnitHom_apply_le_diam x₀ hf⟩

/-- **Arzelà–Ascoli total boundedness of the Lipschitz unit bi-ball**: on a compact metric space
`X`, the set `{f : LipschitzAlgebra X | lipSeminorm X f ≤ 1 ∧ ‖f‖ ≤ 1}` is totally bounded for the
supremum norm. -/
theorem totallyBounded_lipSeminorm_unitBall :
    TotallyBounded {f : LipschitzAlgebra X | lipSeminorm X f ≤ 1 ∧ ‖f‖ ≤ 1} := by
  let B : Set (LipschitzAlgebra X) := {f : LipschitzAlgebra X | lipSeminorm X f ≤ 1 ∧ ‖f‖ ≤ 1}
  let ι : LipschitzAlgebra X → (X →ᵇ ℝ) :=
    fun f ↦ BoundedContinuousFunction.mkOfCompact f.toContinuousMap
  have hι : Isometry ι := Isometry.of_dist_eq fun f g ↦ by
    change dist (BoundedContinuousFunction.mkOfCompact f.toContinuousMap)
      (BoundedContinuousFunction.mkOfCompact g.toContinuousMap) = dist f g
    rw [BoundedContinuousFunction.dist_mkOfCompact, LipschitzAlgebra.dist_toContinuousMap]
  rw [← totallyBounded_image_iff hι.isUniformInducing]
  have hcomp : IsCompact (closure (ι '' B)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-1 : ℝ) 1) isCompact_Icc (ι '' B)
      ?_ ?_
    · rintro _ x ⟨f, ⟨_, hfnorm⟩, rfl⟩
      exact abs_le.mp ((f.abs_apply_le_norm x).trans hfnorm)
    · intro x₀
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun x hx ⟨_, ⟨f, ⟨hflip, _⟩, rfl⟩⟩ ↦ ?_⟩
      change |f x₀ - f x| < ε
      have h1 : |f x₀ - f x| ≤ dist x₀ x := by
        simpa only [one_mul] using
          (abs_sub_apply_le_lipSeminorm_mul f x₀ x).trans
            (mul_le_mul_of_nonneg_right hflip dist_nonneg)
      exact h1.trans_lt (by rwa [dist_comm])
  exact hcomp.totallyBounded.subset subset_closure

end LipSeminorm

/-! ### Stone–Weierstrass density and weak-* homeomorphism of state spaces -/

section StoneWeierstrassAndStates

variable (X : Type*) [MetricSpace X] [CompactSpace X]

/-- The `ℝ`-subalgebra of `C(X, ℝ)` consisting of all Lipschitz continuous real-valued functions on
`X`, with underlying carrier `Set.range (LipschitzAlgebra.toContinuousMap (X := X))`. -/
def lipschitzSubalgebra : Subalgebra ℝ C(X, ℝ) :=
  (toContinuousMapAlgHom X).range

/-- Definitional characterization of `lipschitzSubalgebra`. -/
lemma lipschitzSubalgebra_def :
    lipschitzSubalgebra X = (toContinuousMapAlgHom X).range := by
  rfl

/-- The carrier of `lipschitzSubalgebra X` is `Set.range LipschitzAlgebra.toContinuousMap`. -/
@[simp]
theorem coe_lipschitzSubalgebra :
    (lipschitzSubalgebra X : Set C(X, ℝ)) =
      Set.range (LipschitzAlgebra.toContinuousMap (X := X)) := by
  rfl

variable {X}

/-- Membership in `lipschitzSubalgebra X` holds if and only if the function comes from
`LipschitzAlgebra X`. -/
@[simp, grind =]
theorem mem_lipschitzSubalgebra_iff {g : C(X, ℝ)} :
    g ∈ lipschitzSubalgebra X ↔ ∃ f : LipschitzAlgebra X, f.toContinuousMap = g :=
  Iff.rfl

/-- `lipschitzSubalgebra X` separates points of `X` via `distFromPoint`. -/
theorem separatesPoints_lipschitzSubalgebra : (lipschitzSubalgebra X).SeparatesPoints := by
  intro x y hxy
  refine ⟨_, ⟨(distFromPoint x).toContinuousMap, ⟨distFromPoint x, rfl⟩, rfl⟩, ?_⟩
  change dist x x ≠ dist x y
  rw [dist_self]
  exact (dist_ne_zero.mpr hxy).symm

/-- The topological closure of `lipschitzSubalgebra X` in `C(X, ℝ)` is the whole algebra `⊤`. -/
theorem topologicalClosure_lipschitzSubalgebra_eq_top :
    (lipschitzSubalgebra X).topologicalClosure = ⊤ :=
  ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints (lipschitzSubalgebra X)
    separatesPoints_lipschitzSubalgebra

/-- **Stone–Weierstrass density of Lipschitz functions**: `LipschitzAlgebra X` has dense image in
`C(X, ℝ)` with respect to the uniform norm. -/
theorem dense_range_toContinuousMap :
    Dense (Set.range (LipschitzAlgebra.toContinuousMap (X := X))) := by
  intro g
  have hmem : g ∈ (lipschitzSubalgebra X).topologicalClosure := by
    rw [topologicalClosure_lipschitzSubalgebra_eq_top]
    trivial
  exact hmem

/-- `toContinuousMapOrderUnitHom X` has dense range in `C(X, ℝ)`. -/
theorem denseRange_toContinuousMapOrderUnitHom :
    DenseRange (toContinuousMapOrderUnitHom X) :=
  dense_range_toContinuousMap

private theorem bijective_pullbackState_toContinuousMap :
    Function.Bijective (toContinuousMapOrderUnitHom X).pullbackState := by
  let ιCLM : LipschitzAlgebra X →L[ℝ] C(X, ℝ) :=
    (toContinuousMapOrderUnitHom X).toContinuousLinearMap
  have hd : DenseRange ιCLM := dense_range_toContinuousMap
  have hui : IsUniformInducing ιCLM :=
    (isometry_toContinuousMapOrderUnitHom X).isUniformInducing
  constructor
  · intro ω₁ ω₂ hω
    have heq : ω₁.toContinuousLinearMap = ω₂.toContinuousLinearMap := by
      refine ContinuousLinearMap.coeFn_injective (hd.equalizer
        ω₁.toContinuousLinearMap.continuous ω₂.toContinuousLinearMap.continuous ?_)
      ext f
      exact DFunLike.congr_fun hω f
    ext g
    exact DFunLike.congr_fun heq g
  · intro σ
    let L : C(X, ℝ) →L[ℝ] ℝ := σ.toContinuousLinearMap.extend ιCLM
    have hL_apply (f : LipschitzAlgebra X) : L f.toContinuousMap = σ f :=
      σ.toContinuousLinearMap.extend_eq hd hui f
    have hL_unit : L OrderUnitSpace.orderUnit = 1 := by
      simpa using (hL_apply 1).trans σ.map_orderUnit
    have hL_bound (h : C(X, ℝ)) : |L h| ≤ ‖h‖ := by
      refine hd.induction_on h (isClosed_le (continuous_abs.comp L.continuous) continuous_norm) ?_
      intro f
      change |L f.toContinuousMap| ≤ ‖f.toContinuousMap‖
      rw [hL_apply, LipschitzAlgebra.norm_toContinuousMap]
      exact σ.abs_apply_le_norm f
    have hL_pos (g : C(X, ℝ)) (hg : 0 ≤ g) : 0 ≤ L g := by
      set M : ℝ := ‖g‖
      have hM : 0 ≤ M := norm_nonneg g
      have hnorm : ‖M • (1 : C(X, ℝ)) - (2 : ℝ) • g‖ ≤ M := by
        refine ((M • (1 : C(X, ℝ)) - (2 : ℝ) • g).norm_le hM).mpr fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_le]
        have hx0 : 0 ≤ g x := hg x
        have hxM : g x ≤ M := g.apply_le_norm x
        simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
          smul_eq_mul, mul_one]
        constructor <;> linarith
      have hle : L (M • (1 : C(X, ℝ)) - (2 : ℝ) • g) ≤ M :=
        (le_abs_self _).trans ((hL_bound _).trans hnorm)
      have h1 : L 1 = 1 := hL_unit
      simp only [map_sub, map_smul, smul_eq_mul, h1, mul_one] at hle
      linarith
    refine ⟨State.ofLinearMap L.toLinearMap hL_pos hL_unit, ?_⟩
    ext f
    simpa [OrderUnitHom.pullbackState_apply, State.ofLinearMap_apply] using hL_apply f

/-- **State-space restriction homeomorphism**: pullback along the dense unital inclusion
`LipschitzAlgebra X → C(X, ℝ)` defines a weak-* homeomorphism
`State C(X, ℝ) ≃ₜ State (LipschitzAlgebra X)`. -/
def stateContinuousMapHomeomorph : State C(X, ℝ) ≃ₜ State (LipschitzAlgebra X) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (toContinuousMapOrderUnitHom X).pullbackState
      bijective_pullbackState_toContinuousMap)
    (toContinuousMapOrderUnitHom X).continuous_pullbackState

/-- Forward evaluation of `stateContinuousMapHomeomorph` restricts a state on `C(X, ℝ)` to
`LipschitzAlgebra X`. -/
@[simp, grind =]
theorem stateContinuousMapHomeomorph_apply (ω : State C(X, ℝ)) (f : LipschitzAlgebra X) :
    stateContinuousMapHomeomorph ω f = ω f.toContinuousMap := by
  rfl

/-- Inverse evaluation of `stateContinuousMapHomeomorph` extends a state on `LipschitzAlgebra X` to
agree on all Lipschitz functions. -/
@[simp, grind =]
theorem stateContinuousMapHomeomorph_symm_apply_toContinuousMap (σ : State (LipschitzAlgebra X))
    (f : LipschitzAlgebra X) :
    stateContinuousMapHomeomorph.symm σ f.toContinuousMap = σ f := by
  have h := DFunLike.congr_fun (stateContinuousMapHomeomorph.apply_symm_apply σ) f
  rwa [stateContinuousMapHomeomorph_apply] at h

end StoneWeierstrassAndStates

/-! ### Borel probability states, Riesz–Markov–Kakutani bijection, and Kantorovich–Rubinstein -/

section ProbabilityStates

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Point-evaluation (Dirac) state `f ↦ f x₀` on `LipschitzAlgebra X` attached to `x₀ : X`. -/
def diracState (x₀ : X) : State (LipschitzAlgebra X) where
  toOrderUnitHom :=
    { toFun := fun f ↦ f x₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_orderUnit' := rfl
      monotone' := fun _ _ hfg ↦ LipschitzAlgebra.le_iff.mp hfg x₀ }

/-- Definitional characterization of `diracState`. -/
lemma diracState_def (x₀ : X) (f : LipschitzAlgebra X) : diracState x₀ f = f x₀ := by
  rfl

/-- Applying `diracState x₀` to `f : LipschitzAlgebra X` evaluates `f` at `x₀`. -/
@[simp, grind =]
lemma diracState_apply (x₀ : X) (f : LipschitzAlgebra X) : diracState x₀ f = f x₀ := by
  rfl

/-- Evaluating `diracState x₀` at `distFromPoint x₀` yields `0`. -/
theorem diracState_distFromPoint_self (x₀ : X) : diracState x₀ (distFromPoint x₀) = 0 := by
  rw [diracState_apply, distFromPoint_self]

variable [MeasurableSpace X] [BorelSpace X]

/-- Integration state on `C(X, ℝ)` associated to a Borel probability measure `μ` on `X`. -/
def measureStateContinuousMap (μ : MeasureTheory.ProbabilityMeasure X) : State C(X, ℝ) :=
  State.ofLinearMap
    { toFun := fun f ↦ ∫ x : X, f x ∂(μ : Measure X)
      map_add' := fun f g ↦ integral_add
        (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c f ↦ by
        change ∫ x : X, c * f x ∂(μ : Measure X) = c * ∫ x : X, f x ∂(μ : Measure X)
        exact integral_const_mul c _ }
    (fun f hf ↦ integral_nonneg hf)
    (by simp [probReal_univ])

/-- Applying `measureStateContinuousMap μ` integrates `f : C(X, ℝ)` against `μ`. -/
@[simp, grind =]
lemma measureStateContinuousMap_apply (μ : MeasureTheory.ProbabilityMeasure X) (f : C(X, ℝ)) :
    measureStateContinuousMap μ f = ∫ x : X, f x ∂(μ : Measure X) := by
  rw [measureStateContinuousMap, State.ofLinearMap_apply]
  rfl

/-- Integration state `f ↦ ∫ x, f x ∂μ` on `LipschitzAlgebra X` associated to a Borel probability
measure `μ` on `X`. -/
def measureState (μ : MeasureTheory.ProbabilityMeasure X) : State (LipschitzAlgebra X) :=
  State.ofLinearMap
    { toFun := fun f ↦ ∫ x : X, f x ∂(μ : Measure X)
      map_add' := fun f g ↦ integral_add
        (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c f ↦ by
        change ∫ x : X, c * f x ∂(μ : Measure X) = c * ∫ x : X, f x ∂(μ : Measure X)
        exact integral_const_mul c _ }
    (fun f hf ↦ integral_nonneg hf)
    (by simp [probReal_univ])

/-- Applying `measureState μ` to `f : LipschitzAlgebra X` computes `∫ x, f x ∂μ`. -/
@[simp, grind =]
lemma measureState_apply (μ : MeasureTheory.ProbabilityMeasure X) (f : LipschitzAlgebra X) :
    measureState μ f = ∫ x : X, f x ∂(μ : Measure X) := by
  rw [measureState, State.ofLinearMap_apply]
  rfl

/-- Characterization of `measureState` via `measureStateContinuousMap` and
`stateContinuousMapHomeomorph`. -/
theorem measureState_eq_stateContinuousMapHomeomorph (μ : MeasureTheory.ProbabilityMeasure X) :
    measureState μ = stateContinuousMapHomeomorph (measureStateContinuousMap μ) := by
  ext f
  simp

/-- The integration state associated to the Dirac probability measure at `x₀` coincides with
`diracState x₀`. -/
@[simp]
theorem measureState_dirac (x₀ : X) :
    measureState ⟨Measure.dirac x₀, inferInstance⟩ = diracState x₀ := by
  let δ : MeasureTheory.ProbabilityMeasure X := ⟨Measure.dirac x₀, inferInstance⟩
  change measureState δ = diracState x₀
  ext f
  rw [measureState_apply, diracState_apply]
  exact integral_dirac f x₀

/-- Evaluating `measureState μ` on `distFromPoint x₀` gives the expected distance
`∫ x, dist x₀ x ∂μ` from `x₀`. -/
theorem measureState_distFromPoint (μ : MeasureTheory.ProbabilityMeasure X) (x₀ : X) :
    measureState μ (distFromPoint x₀) = ∫ x : X, dist x₀ x ∂(μ : Measure X) := by
  rw [measureState_apply]
  rfl

/-- For any Borel probability measure `μ` and basepoint `x₀ : X`,
`|measureState μ (distFromPoint x₀) - diracState x₀ (distFromPoint x₀)| = ∫ x, dist x₀ x ∂μ`. -/
theorem abs_measureState_distFromPoint_sub_diracState (μ : MeasureTheory.ProbabilityMeasure X)
    (x₀ : X) :
    |measureState μ (distFromPoint x₀) - diracState x₀ (distFromPoint x₀)| =
      ∫ x : X, dist x₀ x ∂(μ : Measure X) := by
  rw [diracState_distFromPoint_self, sub_zero, measureState_distFromPoint,
    abs_of_nonneg (integral_nonneg fun _ ↦ dist_nonneg)]

/-- Weak-* continuity of `measureState : ProbabilityMeasure X → State (LipschitzAlgebra X)`. -/
theorem continuous_measureState :
    Continuous (measureState (X := X)) :=
  State.continuous_iff_forall_continuous_eval.mpr fun f ↦ by
    simpa only [measureState_apply] using ProbabilityMeasure.continuous_integral_continuousMap f

/-- Bijectivity of `measureState : ProbabilityMeasure X → State (LipschitzAlgebra X)` on a compact
metric space, combining Stone–Weierstrass density, Riesz–Markov–Kakutani representation, and Borel
measure uniqueness. -/
theorem bijective_measureState :
    Function.Bijective (measureState (X := X)) := by
  constructor
  · intro μ ν hμν
    have hcont : measureStateContinuousMap μ = measureStateContinuousMap ν := by
      apply stateContinuousMapHomeomorph.injective
      rwa [← measureState_eq_stateContinuousMapHomeomorph,
        ← measureState_eq_stateContinuousMapHomeomorph]
    apply ProbabilityMeasure.toMeasure_injective
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    simpa only [measureStateContinuousMap_apply,
      BoundedContinuousFunction.coe_toContinuousMap] using
      DFunLike.congr_fun hcont f.toContinuousMap
  · intro σ
    let ω : State C(X, ℝ) := stateContinuousMapHomeomorph.symm σ
    have h1 : ω.toOrderUnitHom.toLinearMap 1 = 1 := by
      rw [OrderUnitHom.toLinearMap_apply, ← orderUnit_continuousMap,
        ω.toOrderUnitHom.map_orderUnit, orderUnit_real]
    have hω1 : 0 < ω.toOrderUnitHom.toLinearMap 1 := by
      rw [h1]
      exact zero_lt_one
    obtain ⟨ν, hprob, -, hν⟩ :=
      LinearMap.exists_isProbabilityMeasure_integral_eq_div ω.toOrderUnitHom.toLinearMap hω1
        (fun h hh ↦ ω.map_nonneg hh)
    let μ : MeasureTheory.ProbabilityMeasure X := ⟨ν, hprob⟩
    refine ⟨μ, ?_⟩
    ext f
    calc
      measureState μ f = ∫ x : X, f.toContinuousMap x ∂ν := by
        rw [measureState_apply]
        rfl
      _ = ω f.toContinuousMap / 1 := by simpa [h1] using hν f.toContinuousMap
      _ = ω f.toContinuousMap := div_one _
      _ = σ f := stateContinuousMapHomeomorph_symm_apply_toContinuousMap σ f

/-- **Riesz–Markov–Kakutani state homeomorphism**: on a compact metric space `X`, `measureState`
defines a homeomorphism between `MeasureTheory.ProbabilityMeasure X` (with the topology of weak
convergence of probability measures) and `State (LipschitzAlgebra X)` (with the weak-* topology). -/
def measureStateHomeomorph :
    MeasureTheory.ProbabilityMeasure X ≃ₜ State (LipschitzAlgebra X) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (measureState (X := X)) bijective_measureState)
    continuous_measureState

/-- Applying `measureStateHomeomorph` coincides with `measureState`. -/
@[simp, grind =]
theorem measureStateHomeomorph_apply (μ : MeasureTheory.ProbabilityMeasure X) :
    measureStateHomeomorph μ = measureState μ := by
  rfl

/-- Every state on `LipschitzAlgebra X` is represented as integration against
`measureStateHomeomorph.symm σ`. -/
@[simp, grind =]
theorem integral_measureStateHomeomorph_symm (σ : State (LipschitzAlgebra X))
    (f : LipschitzAlgebra X) :
    ∫ x : X, f x ∂(measureStateHomeomorph.symm σ : Measure X) = σ f := by
  have h := DFunLike.congr_fun (measureStateHomeomorph.apply_symm_apply σ) f
  rwa [measureStateHomeomorph_apply, measureState_apply] at h

/-- **Kantorovich–Rubinstein duality identity for `LipschitzAlgebra X`**: for any two Borel
probability measures `μ, ν` on a compact metric space `X`, their `1`-Wasserstein extended distance
equals the supremum of `ENNReal.ofReal |measureState μ f - measureState ν f|` over the unit
`lipSeminorm` ball `{f : LipschitzAlgebra X | lipSeminorm X f ≤ 1}`. -/
theorem wassersteinEDist_one_eq_iSup_lipSeminorm
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    TauCeti.wassersteinEDist 1 (μ : Measure X) (ν : Measure X) =
      ⨆ f ∈ {f : LipschitzAlgebra X | lipSeminorm X f ≤ 1},
        ENNReal.ofReal |measureState μ f - measureState ν f| := by
  rw [TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
  refine le_antisymm (iSup₂_le fun g hg ↦ ?_) (iSup₂_le fun f hf ↦ ?_)
  · let f : LipschitzAlgebra X := ⟨⟨g, hg.continuous⟩, ⟨1, hg⟩⟩
    have hf : f ∈ {f : LipschitzAlgebra X | lipSeminorm X f ≤ 1} :=
      lipSeminorm_le_one_iff.mpr hg
    refine le_iSup₂_of_le f hf (ENNReal.ofReal_le_ofReal ?_)
    rw [measureState_apply, measureState_apply]
    exact le_abs_self (∫ x : X, g x ∂(μ : Measure X) - ∫ x : X, g x ∂(ν : Measure X))
  · have hlip : LipschitzWith 1 f := lipSeminorm_le_one_iff.mp hf
    have hnlip : LipschitzWith 1 (-f : LipschitzAlgebra X) :=
      lipSeminorm_le_one_iff.mp ((map_neg_eq_map (lipSeminorm X) f).trans_le hf)
    rcases le_total (measureState ν f) (measureState μ f) with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), measureState_apply, measureState_apply]
      exact le_iSup₂_of_le (f : X → ℝ) hlip le_rfl
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      have hneg : -(measureState μ f - measureState ν f) =
          ∫ x : X, (-f : LipschitzAlgebra X) x ∂(μ : Measure X) -
            ∫ x : X, (-f : LipschitzAlgebra X) x ∂(ν : Measure X) := by
        simp only [measureState_apply, LipschitzAlgebra.neg_apply, integral_neg]
        ring
      rw [hneg]
      exact le_iSup₂_of_le ((-f : LipschitzAlgebra X) : X → ℝ) hnlip le_rfl

end ProbabilityStates

end Papers.arxiv_2310_14733

end

end

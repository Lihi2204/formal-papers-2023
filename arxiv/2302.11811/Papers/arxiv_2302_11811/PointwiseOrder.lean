module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar, "Ordered normed spaces of
   functions of bounded variation", arXiv:2302.11811, https://arxiv.org/abs/2302.11811. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11811.BoundedVariation

import Mathlib.Analysis.PSeries

/-!
# Pointwise Order, Supremum Norm, and Absolute Order Unit Structure on $\mathcal{BV}[x, y]$

This module formalizes the pointwise positive cone $\mathcal{BV}^+$, the supremum norm
`BV.supNorm`, the order-unit structure determined by a constant order unit $f_0 = e$, the
pointwise absolutely ordered space structure, the normed carrier `BVSup`, unconditional solidness,
abstract $M$-norm, and absolute order unit space properties, finite-interval Banach completeness,
and the unit-interval counterexample to Banach completeness under the supremum norm in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2302_11811.BV.positiveCone`,
  `Papers.arxiv_2302_11811.BV.isProperCone_positiveCone`,
  `Papers.arxiv_2302_11811.BV.instIsArchimedeanCone`,
  `Papers.arxiv_2302_11811.BV.absolutelyOrderedSpace`,
  `Papers.arxiv_2302_11811.BV.dotSup_apply`: pointwise positive cone $\mathcal{BV}^+$, properness,
  pointwise Archimedean property, and Karn's absolutely ordered space structure on `BV x y hxy Y`.
- `Papers.arxiv_2302_11811.BV.supNorm`, `Papers.arxiv_2302_11811.BV.supNorm_le_iff`,
  `Papers.arxiv_2302_11811.BV.supNorm_eq_norm_rightPt_of_nonneg_of_monotone`,
  `Papers.arxiv_2302_11811.BV.isOrderUnit_constBV`,
  `Papers.arxiv_2302_11811.BV.orderUnitNorm_constBV_eq_supNorm`: guarded supremum norm on
  `BV x y hxy Y`, monotone right-endpoint evaluation formula, constant order unit `constBV hxy e`,
  and coincidence of `orderUnitNorm (constBV hxy e)` with `BV.supNorm`.
- `Papers.arxiv_2302_11811.BVSup`, `Papers.arxiv_2302_11811.BVSup.orderUnit`,
  `Papers.arxiv_2302_11811.BVSup.isOrderUnitSpace`,
  `Papers.arxiv_2302_11811.BVSup.instIsOrderedNormedSpace`,
  `Papers.arxiv_2302_11811.BVSup.instHasSolidNorm`,
  `Papers.arxiv_2302_11811.BVSup.instHasAMNorm`,
  `Papers.arxiv_2302_11811.BVSup.algOrth_iff_absInftyOrth`,
  `Papers.arxiv_2302_11811.BVSup.isAbsoluteOrderUnitSpace`: canonical supremum-normed carrier
  $(\mathcal{BV}[x, y], \|\cdot\|_0)$ and its order-unit, $AM$-norm, and absolute order unit space
  structures.
- `Papers.arxiv_2302_11811.isBV_of_finite`,
  `Papers.arxiv_2302_11811.BVSup.completeSpace_of_finite`,
  `Papers.arxiv_2302_11811.BVSup.isAMSpace_of_finite`,
  `Papers.arxiv_2302_11811.not_completeSpace_bvSup_unitInterval_real`,
  `Papers.arxiv_2302_11811.not_isAMSpace_bvSup_unitInterval_real`: finite-interval Banach
  completeness and $AM$-space structure, together with the counterexample on $[0, 1] \subseteq
  \mathbb{R}$ with $\mathbb{Y} = \mathbb{R}$.

## Source correspondence

- `main.tex`, Section 4, Theorem 4.5 (`\label{7}`, lines 398–459):
  - Theorem 4.5(1) (lines 403, 418): `BV.positiveCone`, `BV.isProperCone_positiveCone`, and
    `BV.partialOrder_eq_of_positiveCone`.
  - Theorem 4.5(2) (lines 404, 419–434): `BV.supNorm`, `BV.isOrderUnit_constBV`,
    `BV.orderUnitNorm_constBV_eq_supNorm`, `BVSup`, and `BVSup.isOrderUnitSpace`.
  - Theorem 4.5(3) (lines 406–409, 437–446): `BV.absolutelyOrderedSpace`, `BV.dotSup_apply`, and
    `BV.dotSup_eq_sup`.
  - Theorem 4.5(4) (lines 410–413, 448–458): `BVSup.instHasSolidNorm`, `BVSup.instHasAMNorm`,
    `BVSup.algOrth_iff_absInftyOrth`, `BVSup.isAbsoluteOrderUnitSpace`,
    `BVSup.completeSpace_of_finite`, `BVSup.isAMSpace_of_finite`,
    `not_completeSpace_bvSup_unitInterval_real`, and `not_isAMSpace_bvSup_unitInterval_real`.

## Formalization Notes

- In `main.tex` (`arXiv:2302.11811`), Section 2 (lines 94–98)
  defines an $AM$-space to be a Banach lattice satisfying solidness ($|x| \le |y| \implies
  \|x\| \le \|y\|$) and $\|x \vee y\| = \max\{\|x\|, \|y\|\}$ on $\mathbb{X}^+$. In Theorem 4.5(4)
  (`\label{7}`, lines 410–413 and 448–458), the proof verifies solidness and the $AM$-norm identity
  $\|f \dot{\vee} g\|_0 = \max\{\|f\|_0, \|g\|_0\}$ on $\mathcal{BV}^+$, and infers $\perp =
  \perp_\infty^a$ via Kakutani's representation theorem without checking Banach completeness of
  $(\mathcal{BV}[x, y], \|\cdot\|_0)$. On $\mathcal{BV}[x, y]$ with $\|\cdot\|_0 =
  \|\cdot\|_\infty$, solidness (`BVSup.instHasSolidNorm`), the $AM$-norm identity
  (`BVSup.instHasAMNorm`), and the orthogonality equivalence $\perp = \perp_\infty^a$ making
  $(\mathcal{BV}, \mathcal{BV}^+, f_0, |\cdot|)$ an absolute order unit space
  (`BVSup.isAbsoluteOrderUnitSpace`) hold unconditionally without Kakutani's theorem, whereas
  Banach completeness (and hence the $AM$-space property) fails on $[0, 1] \subseteq \mathbb{R}$
  with $\mathbb{Y} = \mathbb{R}$ (`not_completeSpace_bvSup_unitInterval_real` and
  `not_isAMSpace_bvSup_unitInterval_real`), even though $\mathbb{R}$ is a Dedekind-complete
  $AM$-space and absolute order unit space with $e = 1$. Banach completeness and the full
  $AM$-space property hold whenever $[x, y]$ is finite (`BVSup.completeSpace_of_finite` and
  `BVSup.isAMSpace_of_finite`).
-/

@[expose] public section

open Filter Metric PaperLib Set Topology

namespace Papers.arxiv_2302_11811

/-! ### Pointwise Positive Cone $\mathcal{BV}^+$ and Absolutely Ordered Space Structure -/

section PointwisePositiveCone

variable {X : Type*} [PartialOrder X] {x y : X}

namespace BV

/-- The pointwise positive cone $\mathcal{BV}^+ = \{f \in \mathcal{BV}[x, y] \mid
\forall z \in [x, y],\, 0 \le f(z)\}$ of `BV x y hxy Y`. -/
def positiveCone (hxy : x ≤ y) (Y : Type*) [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
    [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y] :
    PointedCone ℝ (BV x y hxy Y) :=
  PointedCone.positive ℝ (BV x y hxy Y)

lemma positiveCone_def (hxy : x ≤ y) (Y : Type*) [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y] :
    positiveCone hxy Y = PointedCone.positive ℝ (BV x y hxy Y) := rfl

/-- The pointwise positive cone `BV.positiveCone hxy Y` is proper ($\mathcal{BV}^+ \cap
-\mathcal{BV}^+ = \{0\}$). -/
theorem isProperCone_positiveCone (hxy : x ≤ y) (Y : Type*) [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y] :
    IsProperCone (positiveCone hxy Y) :=
  isProperCone_positive

/-- For a Dedekind-complete real vector lattice `Y`, `BV x y hxy Y` equipped with the pointwise
order and pointwise modulus `|f| z = |f z|` forms Karn's absolutely ordered space. -/
theorem absolutelyOrderedSpace (hxy : x ≤ y) (Y : Type*) [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y] :
    AbsolutelyOrderedSpace (BV x y hxy Y) :=
  inferInstance

section DedekindCompleteCone

variable {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

@[simp, grind =]
lemma mem_positiveCone_iff {hxy : x ≤ y} {f : BV x y hxy Y} :
    f ∈ positiveCone hxy Y ↔ ∀ z : Set.Icc x y, 0 ≤ f z := Iff.rfl

lemma mem_positiveCone_iff_nonneg {hxy : x ≤ y} {f : BV x y hxy Y} :
    f ∈ positiveCone hxy Y ↔ 0 ≤ f := Iff.rfl

/-- The partial order induced by `BV.positiveCone hxy Y` via $g - f \in \mathcal{BV}^+$ coincides
with the pointwise partial order on `BV x y hxy Y`. -/
theorem partialOrder_eq_of_positiveCone (hxy : x ≤ y) :
    partialOrderOfProperCone (isProperCone_positiveCone hxy Y) =
      (inferInstance : PartialOrder (BV x y hxy Y)) := by
  ext f g; rw [partialOrderOfProperCone_le_iff, mem_positiveCone_iff_nonneg, sub_nonneg]

/-- Pointwise Archimedean property of the positive cone on `BV x y hxy Y` whenever `Y` has an
Archimedean positive cone. -/
instance instIsArchimedeanCone {hxy : x ≤ y} [IsArchimedeanCone Y] :
    IsArchimedeanCone (BV x y hxy Y) where
  nonneg_of_forall_pos_smul_add f g hg h z :=
    IsArchimedeanCone.nonneg_of_forall_pos_smul_add (hg z) fun ε hε ↦ by simpa using h ε hε z

/-- On `BV x y hxy Y`, Karn's binary operation `dotSup f g` coincides with the lattice join `f ⊔ g`.
-/
theorem dotSup_eq_sup {hxy : x ≤ y} (f g : BV x y hxy Y) : dotSup f g = f ⊔ g :=
  Papers.arxiv_2302_11811.dotSup_eq_sup f g

/-- Pointwise evaluation of `dotSup f g` on `BV x y hxy Y`. -/
@[simp]
theorem dotSup_apply {hxy : x ≤ y} (f g : BV x y hxy Y) (z : Set.Icc x y) :
    dotSup f g z = dotSup (f z) (g z) := by
  rw [BV.dotSup_eq_sup, Papers.arxiv_2302_11811.dotSup_eq_sup, sup_apply]

/-- Pointwise characterization of algebraic orthogonality `AlgOrth f g` on `BV x y hxy Y`. -/
theorem algOrth_iff_apply {hxy : x ≤ y} {f g : BV x y hxy Y} :
    AlgOrth f g ↔ ∀ z : Set.Icc x y, AlgOrth (f z) (g z) := by
  simp only [algOrth_iff, BV.ext_iff, funext_iff, le_iff_apply, zero_apply]
  exact ⟨fun ⟨hf, hg, h⟩ z ↦ ⟨hf z, hg z, h z⟩,
    fun h ↦ ⟨fun z ↦ (h z).1, fun z ↦ (h z).2.1, fun z ↦ (h z).2.2⟩⟩

/-- Pointwise evaluation of `aosPosPart` on `BV x y hxy Y`. -/
@[simp]
theorem aosPosPart_apply {hxy : x ≤ y} (f : BV x y hxy Y) (z : Set.Icc x y) :
    aosPosPart f z = aosPosPart (f z) := by
  rw [aosPosPart_def, aosPosPart_def, smul_apply, add_apply, abs_apply_aos]

/-- Pointwise evaluation of `aosNegPart` on `BV x y hxy Y`. -/
@[simp]
theorem aosNegPart_apply {hxy : x ≤ y} (f : BV x y hxy Y) (z : Set.Icc x y) :
    aosNegPart f z = aosNegPart (f z) := by
  rw [aosNegPart_def, aosNegPart_def, smul_apply, sub_apply, abs_apply_aos]

end DedekindCompleteCone
end BV
end PointwisePositiveCone

/-! ### Supremum Norm `BV.supNorm` and Constant Order Unit on $\mathcal{BV}[x, y]$ -/

section SupNormAndOrderUnit

variable {X : Type*} [PartialOrder X] {x y : X} {hxy : x ≤ y}

namespace BV

section SupNormDef

/-- The supremum norm $\|f\|_\infty = \sup_{z \in [x, y]} \|f(z)\|$ of a function of bounded
variation `f : BV x y hxy Y`. -/
noncomputable def supNorm {Y : Type*} [SeminormedAddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]
    (f : BV x y hxy Y) : ℝ :=
  sSup (Set.range fun z : Set.Icc x y ↦ ‖f z‖)

/-- Definitional unfolding of `BV.supNorm`. -/
lemma supNorm_def {Y : Type*} [SeminormedAddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]
    (f : BV x y hxy Y) :
    f.supNorm = sSup (Set.range fun z : Set.Icc x y ↦ ‖f z‖) := rfl

/-- The range `{‖f z‖ | z ∈ Set.Icc x y}` is nonempty (inhabited at `leftPt hxy`). -/
theorem nonempty_range_norm_apply {Y : Type*} [SeminormedAddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]
    (f : BV x y hxy Y) :
    (Set.range fun z : Set.Icc x y ↦ ‖f z‖).Nonempty :=
  ⟨‖f (leftPt hxy)‖, leftPt hxy, rfl⟩

/-- Supremum norm of a constant `BV` function `constBV hxy c` equals `‖c‖`. -/
@[simp]
theorem supNorm_constBV {Y : Type*} [SeminormedAddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]
    (c : Y) : (constBV hxy c).supNorm = ‖c‖ := by
  have hrange : (Set.range fun z : Set.Icc x y ↦ ‖constBV hxy c z‖) = {‖c‖} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨⟨leftPt hxy, rfl⟩, by rintro _ ⟨_, rfl⟩; rfl⟩
  rw [supNorm_def, hrange, csSup_singleton]

end SupNormDef

section SupNormZeroNeg

variable {Y : Type*} [SeminormedAddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- Supremum norm of the zero `BV` function vanishes. -/
@[simp]
theorem supNorm_zero : (0 : BV x y hxy Y).supNorm = 0 := by
  have hzero : (0 : BV x y hxy Y) = constBV hxy 0 := by ext; rfl
  rw [hzero, supNorm_constBV, norm_zero]

/-- Negation invariance of `BV.supNorm`. -/
@[simp]
theorem supNorm_neg (f : BV x y hxy Y) : (-f).supNorm = f.supNorm := by
  simp only [supNorm_def, neg_apply, norm_neg]

end SupNormZeroNeg

section SupNormBounds

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

/-- Pointwise norm bound `‖f z‖ ≤ ‖|f (leftPt hxy)| + f.totalVar‖` for `f : BV x y hxy Y`. -/
theorem norm_apply_le_norm_abs_leftPt_add_totalVar (f : BV x y hxy Y) (z : Set.Icc x y) :
    ‖f z‖ ≤ ‖|f (leftPt hxy)| + f.totalVar‖ := by
  have hnonneg : 0 ≤ _root_.abs (f (leftPt hxy)) + f.totalVar :=
    add_nonneg (abs_nonneg _) f.totalVar_nonneg
  have hdom : _root_.abs (f z) ≤ _root_.abs (_root_.abs (f (leftPt hxy)) + f.totalVar) := by
    rw [abs_of_nonneg hnonneg, add_comm]; simpa only [Abs.abs_eq_abs] using f.abs_apply_le z
  simpa only [Abs.abs_eq_abs] using HasSolidNorm.solid hdom

/-- For `Y` with a solid norm, `{‖f z‖ | z ∈ Set.Icc x y}` is bounded above by
`‖|f (leftPt hxy)| + f.totalVar‖`. -/
theorem bddAbove_range_norm_apply (f : BV x y hxy Y) :
    BddAbove (Set.range fun z : Set.Icc x y ↦ ‖f z‖) :=
  ⟨‖|f (leftPt hxy)| + f.totalVar‖, by
    rintro _ ⟨z, rfl⟩; exact f.norm_apply_le_norm_abs_leftPt_add_totalVar z⟩

/-- Pointwise evaluation is bounded by `BV.supNorm`: `‖f z‖ ≤ f.supNorm`. -/
theorem norm_apply_le_supNorm (f : BV x y hxy Y) (z : Set.Icc x y) : ‖f z‖ ≤ f.supNorm :=
  le_csSup f.bddAbove_range_norm_apply ⟨z, rfl⟩

/-- Nonnegativity of `BV.supNorm`. -/
theorem supNorm_nonneg (f : BV x y hxy Y) : 0 ≤ f.supNorm :=
  (norm_nonneg (f (leftPt hxy))).trans (f.norm_apply_le_supNorm (leftPt hxy))

/-- Upper-bound characterization of `BV.supNorm`: `f.supNorm ≤ r` iff `‖f z‖ ≤ r` for all
`z ∈ Set.Icc x y`. -/
theorem supNorm_le_iff {f : BV x y hxy Y} {r : ℝ} :
    f.supNorm ≤ r ↔ ∀ z : Set.Icc x y, ‖f z‖ ≤ r :=
  ⟨fun h z ↦ (f.norm_apply_le_supNorm z).trans h,
   fun h ↦ csSup_le f.nonempty_range_norm_apply (by rintro _ ⟨z, rfl⟩; exact h z)⟩

/-- Total-variation norm domination `f.supNorm ≤ ‖|f (leftPt hxy)| + f.totalVar‖`. -/
theorem supNorm_le_norm_abs_leftPt_add_totalVar (f : BV x y hxy Y) :
    f.supNorm ≤ ‖|f (leftPt hxy)| + f.totalVar‖ :=
  supNorm_le_iff.mpr f.norm_apply_le_norm_abs_leftPt_add_totalVar

end SupNormBounds

section SupNormSolidAPI

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]
  [HasSolidNorm Y]

private lemma supNorm_smul_le (α : ℝ) (f : BV x y hxy Y) :
    (α • f).supNorm ≤ _root_.abs α * f.supNorm :=
  supNorm_le_iff.mpr fun z ↦ by
    rw [smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (f.norm_apply_le_supNorm z) (abs_nonneg α)

/-- Absolute scalar homogeneity of `BV.supNorm`. -/
theorem supNorm_smul (α : ℝ) (f : BV x y hxy Y) :
    (α • f).supNorm = _root_.abs α * f.supNorm := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · refine le_antisymm (supNorm_smul_le α f) ?_
    have hinv := supNorm_smul_le α⁻¹ (α • f)
    rw [inv_smul_smul₀ hα, abs_inv] at hinv
    exact (le_inv_mul_iff₀ (abs_pos.mpr hα)).mp hinv

/-- Triangle inequality for `BV.supNorm`. -/
theorem supNorm_add_le (f g : BV x y hxy Y) : (f + g).supNorm ≤ f.supNorm + g.supNorm :=
  supNorm_le_iff.mpr fun z ↦ (norm_add_le (f z) (g z)).trans
    (add_le_add (f.norm_apply_le_supNorm z) (g.norm_apply_le_supNorm z))

/-- Subtractive triangle inequality for `BV.supNorm`. -/
theorem supNorm_sub_le (f g : BV x y hxy Y) : (f - g).supNorm ≤ f.supNorm + g.supNorm := by
  rw [sub_eq_add_neg, ← g.supNorm_neg]; exact f.supNorm_add_le (-g)

/-- Positive definiteness of `BV.supNorm`: `f.supNorm = 0` iff `f = 0`. -/
@[simp]
theorem supNorm_eq_zero_iff {f : BV x y hxy Y} : f.supNorm = 0 ↔ f = 0 :=
  ⟨fun h ↦ BV.ext (funext fun z ↦ norm_eq_zero.mp
    (le_antisymm ((f.norm_apply_le_supNorm z).trans_eq h) (norm_nonneg _))),
   by rintro rfl; exact supNorm_zero⟩

/-- Modulus invariance of `BV.supNorm`: `(_root_.abs f).supNorm = f.supNorm`. -/
@[simp]
theorem supNorm_abs (f : BV x y hxy Y) : (_root_.abs f).supNorm = f.supNorm := by
  simp only [supNorm_def, abs_apply, norm_abs_eq_norm]

/-- Modulus invariance of `BV.supNorm` written with `|f|`. -/
theorem supNorm_abs_aos (f : BV x y hxy Y) : (|f|).supNorm = f.supNorm := supNorm_abs f

/-- Solidness of `BV.supNorm`: `|f| ≤ |g|` implies `f.supNorm ≤ g.supNorm`. -/
theorem supNorm_mono_of_abs_le {f g : BV x y hxy Y} (h : |f| ≤ |g|) :
    f.supNorm ≤ g.supNorm :=
  supNorm_le_iff.mpr fun z ↦
    (HasSolidNorm.solid (by simpa only [Abs.abs_eq_abs, abs_apply] using h z)).trans
      (g.norm_apply_le_supNorm z)

/-- Monotonicity of `BV.supNorm` on nonnegative `BV` functions. -/
theorem supNorm_mono_of_nonneg {f g : BV x y hxy Y} (hf : 0 ≤ f) (hfg : f ≤ g) :
    f.supNorm ≤ g.supNorm :=
  supNorm_le_iff.mpr fun z ↦
    (norm_le_norm_of_nonneg_of_le (hf z) (hfg z)).trans (g.norm_apply_le_supNorm z)

/-- For a nonnegative monotonically increasing `BV` function `f`, `f.supNorm` is attained at the
right endpoint `rightPt hxy`. -/
theorem supNorm_eq_norm_rightPt_of_nonneg_of_monotone {f : BV x y hxy Y} (hf0 : 0 ≤ f)
    (hfm : Monotone f) : f.supNorm = ‖f (rightPt hxy)‖ :=
  le_antisymm
    (supNorm_le_iff.mpr fun z ↦
      norm_le_norm_of_nonneg_of_le (hf0 z) (hfm (apply_le_rightPt hxy z)))
    (f.norm_apply_le_supNorm (rightPt hxy))

end SupNormSolidAPI

section OrderUnitConstBV

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- When `(Y, e)` is an order unit space, the constant function `f₀ = constBV hxy e` is an order
unit of `BV x y hxy Y`. -/
theorem isOrderUnit_constBV (e : Y) [IsOrderUnitSpace Y e] : IsOrderUnit (constBV hxy e) := by
  refine isOrderUnit_iff.mpr fun f ↦ ?_
  let w : Y := f.totalVar + |f (leftPt hxy)|
  exact ⟨‖w‖, norm_nonneg w, fun z ↦
    (self_le_abs_aos (f z)).trans ((f.abs_apply_le z).trans (le_norm_smul_orderUnit e w))⟩

/-- When `(Y, e)` is an order unit space, the order-unit norm `orderUnitNorm (constBV hxy e) f` on
`BV x y hxy Y` coincides with the supremum norm `f.supNorm`. -/
theorem orderUnitNorm_constBV_eq_supNorm (e : Y) [IsOrderUnitSpace Y e] (f : BV x y hxy Y) :
    orderUnitNorm (constBV hxy e) f = f.supNorm := by
  let _ : HasSolidNorm Y := hasSolidNorm_of_isOrderUnitSpace e
  let _ : IsArchimedeanCone Y := IsOrderUnitSpace.isArchimedean (e := e)
  have he : IsOrderUnit (constBV hxy e) := isOrderUnit_constBV (hxy := hxy) e
  refine orderUnitNorm_eq_of_forall_le he f.supNorm_nonneg ⟨fun z ↦ ?_, fun z ↦ ?_⟩
    fun s hs h1 h2 ↦ supNorm_le_iff.mpr fun z ↦ (norm_le_iff_of_isOrderUnitSpace e hs).mpr
      ⟨h1 z, h2 z⟩
  · exact ((norm_le_iff_of_isOrderUnitSpace e f.supNorm_nonneg).mp (f.norm_apply_le_supNorm z)).1
  · exact ((norm_le_iff_of_isOrderUnitSpace e f.supNorm_nonneg).mp (f.norm_apply_le_supNorm z)).2

end OrderUnitConstBV

end BV

end SupNormAndOrderUnit

/-! ### Canonical Supremum-Normed Space Carrier `BVSup` -/

section BVSupCarrier

variable {X : Type*} [PartialOrder X]

/-- Canonical normed carrier equipping `BV x y hxy Y` with the supremum norm `BV.supNorm`
($\|\cdot\|_0 = \|\cdot\|_\infty$). -/
@[ext]
structure BVSup (x y : X) (hxy : x ≤ y) (Y : Type*) [AddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y] where
  /-- Underlying bounded-variation function in `BV x y hxy Y`. -/
  ofSup : BV x y hxy Y

namespace BVSup

section BasicWrapper

variable {x y : X} {hxy : x ≤ y} {Y : Type*} [AddCommGroup Y] [PartialOrder Y]
  [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]

/-- Wrap `f : BV x y hxy Y` into `BVSup x y hxy Y`. -/
def toSup (f : BV x y hxy Y) : BVSup x y hxy Y := ⟨f⟩

@[simp] lemma ofSup_toSup (f : BV x y hxy Y) : (toSup f).ofSup = f := rfl
@[simp] lemma toSup_ofSup (f : BVSup x y hxy Y) : toSup f.ofSup = f := rfl

/-- Pointwise function coercion on `BVSup x y hxy Y`. -/
instance instFunLike : FunLike (BVSup x y hxy Y) (Set.Icc x y) Y where
  coe f := f.ofSup
  coe_injective _ _ h := BVSup.ext (BV.ext h)

@[simp] lemma coe_toSup (f : BV x y hxy Y) :
    ((toSup f : BVSup x y hxy Y) : Set.Icc x y → Y) = f := rfl
@[simp] lemma toSup_apply (f : BV x y hxy Y) (z : Set.Icc x y) : toSup f z = f z := rfl
@[simp] lemma ofSup_apply (f : BVSup x y hxy Y) (z : Set.Icc x y) : f.ofSup z = f z := rfl

/-- Pointwise partial order on `BVSup x y hxy Y` lifted from `BV x y hxy Y`. -/
instance instPartialOrder : PartialOrder (BVSup x y hxy Y) :=
  PartialOrder.lift ofSup fun _ _ ↦ BVSup.ext

@[simp, grind =]
lemma le_iff_apply {f g : BVSup x y hxy Y} : f ≤ g ↔ ∀ z : Set.Icc x y, f z ≤ g z := Iff.rfl

lemma ofSup_le_ofSup {f g : BVSup x y hxy Y} : f.ofSup ≤ g.ofSup ↔ f ≤ g := Iff.rfl
lemma toSup_le_toSup {f g : BV x y hxy Y} : toSup f ≤ toSup g ↔ f ≤ g := Iff.rfl

/-- Distinguished constant element `f₀ = toSup (constBV hxy e)` in `BVSup x y hxy Y`. -/
def orderUnit (hxy : x ≤ y) (e : Y) : BVSup x y hxy Y := toSup (constBV hxy e)

/-- Definitional unfolding of `BVSup.orderUnit`. -/
lemma orderUnit_def (hxy : x ≤ y) (e : Y) : orderUnit hxy e = toSup (constBV hxy e) := rfl

@[simp] lemma ofSup_orderUnit (hxy : x ≤ y) (e : Y) : (orderUnit hxy e).ofSup = constBV hxy e := rfl
@[simp] lemma orderUnit_apply (hxy : x ≤ y) (e : Y) (z : Set.Icc x y) : orderUnit hxy e z = e := rfl

end BasicWrapper

section AlgebraAndLattice

variable {x y : X} {hxy : x ≤ y} {Y : Type*} [AddCommGroup Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- Pointwise additive group structure on `BVSup x y hxy Y`. -/
instance instAddCommGroup : AddCommGroup (BVSup x y hxy Y) :=
  let _ : Zero (BVSup x y hxy Y) := ⟨⟨0⟩⟩
  let _ : Add (BVSup x y hxy Y) := ⟨fun f g ↦ ⟨f.ofSup + g.ofSup⟩⟩
  let _ : Neg (BVSup x y hxy Y) := ⟨fun f ↦ ⟨-f.ofSup⟩⟩
  let _ : Sub (BVSup x y hxy Y) := ⟨fun f g ↦ ⟨f.ofSup - g.ofSup⟩⟩
  let _ : SMul ℕ (BVSup x y hxy Y) := ⟨fun n f ↦ ⟨n • f.ofSup⟩⟩
  let _ : SMul ℤ (BVSup x y hxy Y) := ⟨fun n f ↦ ⟨n • f.ofSup⟩⟩
  Function.Injective.addCommGroup ofSup (fun _ _ ↦ BVSup.ext) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise real vector-space structure on `BVSup x y hxy Y`. -/
instance instModuleReal : Module ℝ (BVSup x y hxy Y) :=
  let _ : SMul ℝ (BVSup x y hxy Y) := ⟨fun α f ↦ ⟨α • f.ofSup⟩⟩
  Function.Injective.module ℝ ⟨⟨ofSup, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ BVSup.ext) fun _ _ ↦ rfl

/-- Pointwise lattice structure on `BVSup x y hxy Y`. -/
instance instLattice : Lattice (BVSup x y hxy Y) where
  sup f g := ⟨f.ofSup ⊔ g.ofSup⟩
  inf f g := ⟨f.ofSup ⊓ g.ofSup⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ z := sup_le (h₁ z) (h₂ z)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ z := le_inf (h₁ z) (h₂ z)

/-- Translation-invariant ordered additive group structure on `BVSup x y hxy Y`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (BVSup x y hxy Y) :=
  Function.Injective.isOrderedAddMonoid ofSup (fun _ _ ↦ rfl) .rfl

/-- Nonnegative scalar monotonicity on `BVSup x y hxy Y`. -/
instance instPosSMulMonoReal : PosSMulMono ℝ (BVSup x y hxy Y) :=
  PosSMulMono.lift ofSup .rfl fun _ _ ↦ rfl

/-- Pointwise Archimedean property on `BVSup x y hxy Y`. -/
instance instIsArchimedeanCone [IsArchimedeanCone Y] :
    IsArchimedeanCone (BVSup x y hxy Y) where
  nonneg_of_forall_pos_smul_add _ _ hg h :=
    IsArchimedeanCone.nonneg_of_forall_pos_smul_add (X := BV x y hxy Y) hg h

@[simp] lemma ofSup_zero : (0 : BVSup x y hxy Y).ofSup = 0 := rfl
@[simp] lemma ofSup_add (f g : BVSup x y hxy Y) : (f + g).ofSup = f.ofSup + g.ofSup := rfl
@[simp] lemma ofSup_neg (f : BVSup x y hxy Y) : (-f).ofSup = -f.ofSup := rfl
@[simp] lemma ofSup_sub (f g : BVSup x y hxy Y) : (f - g).ofSup = f.ofSup - g.ofSup := rfl
@[simp] lemma ofSup_smul (α : ℝ) (f : BVSup x y hxy Y) : (α • f).ofSup = α • f.ofSup := rfl
@[simp] lemma ofSup_sup (f g : BVSup x y hxy Y) : (f ⊔ g).ofSup = f.ofSup ⊔ g.ofSup := rfl
@[simp] lemma ofSup_inf (f g : BVSup x y hxy Y) : (f ⊓ g).ofSup = f.ofSup ⊓ g.ofSup := rfl
@[simp] lemma ofSup_abs (f : BVSup x y hxy Y) : (_root_.abs f).ofSup = _root_.abs f.ofSup := rfl

@[simp] lemma toSup_zero : toSup (0 : BV x y hxy Y) = 0 := rfl
@[simp] lemma toSup_add (f g : BV x y hxy Y) : toSup (f + g) = toSup f + toSup g := rfl
@[simp] lemma toSup_neg (f : BV x y hxy Y) : toSup (-f) = -toSup f := rfl
@[simp] lemma toSup_sub (f g : BV x y hxy Y) : toSup (f - g) = toSup f - toSup g := rfl
@[simp] lemma toSup_smul (α : ℝ) (f : BV x y hxy Y) : toSup (α • f) = α • toSup f := rfl
@[simp] lemma toSup_sup (f g : BV x y hxy Y) : toSup (f ⊔ g) = toSup f ⊔ toSup g := rfl
@[simp] lemma toSup_inf (f g : BV x y hxy Y) : toSup (f ⊓ g) = toSup f ⊓ toSup g := rfl
@[simp] lemma toSup_abs (f : BV x y hxy Y) : toSup (_root_.abs f) = _root_.abs (toSup f) := rfl

@[simp] lemma zero_apply (z : Set.Icc x y) : (0 : BVSup x y hxy Y) z = 0 := rfl
@[simp] lemma add_apply (f g : BVSup x y hxy Y) (z : Set.Icc x y) : (f + g) z = f z + g z := rfl
@[simp] lemma neg_apply (f : BVSup x y hxy Y) (z : Set.Icc x y) : (-f) z = -f z := rfl
@[simp] lemma sub_apply (f g : BVSup x y hxy Y) (z : Set.Icc x y) : (f - g) z = f z - g z := rfl
@[simp] lemma smul_apply (α : ℝ) (f : BVSup x y hxy Y) (z : Set.Icc x y) :
    (α • f) z = α • f z := rfl
@[simp] lemma sup_apply (f g : BVSup x y hxy Y) (z : Set.Icc x y) : (f ⊔ g) z = f z ⊔ g z := rfl
@[simp] lemma inf_apply (f g : BVSup x y hxy Y) (z : Set.Icc x y) : (f ⊓ g) z = f z ⊓ g z := rfl
@[simp] lemma abs_apply (f : BVSup x y hxy Y) (z : Set.Icc x y) :
    (_root_.abs f) z = _root_.abs (f z) := rfl
lemma abs_apply_aos (f : BVSup x y hxy Y) (z : Set.Icc x y) : (|f|) z = |f z| := rfl

/-- Pointwise evaluation of a finite sum in `BVSup x y hxy Y`. -/
@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (F : ι → BVSup x y hxy Y) (z : Set.Icc x y) :
    (∑ i ∈ s, F i) z = ∑ i ∈ s, F i z := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

end AlgebraAndLattice

/-! ### Normed, Order-Unit, $AM$-Norm, and Absolute Order Unit Space Structure on `BVSup` -/

section NormedStructure

variable {x y : X} {hxy : x ≤ y} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]
  [HasSolidNorm Y]

/-- Additive group norm on `BVSup x y hxy Y` given by `BV.supNorm`. -/
noncomputable def supAddGroupNorm : AddGroupNorm (BVSup x y hxy Y) where
  toFun f := f.ofSup.supNorm
  map_zero' := by exact BV.supNorm_zero
  add_le' f g := by exact f.ofSup.supNorm_add_le g.ofSup
  neg' f := by exact f.ofSup.supNorm_neg
  eq_zero_of_map_eq_zero' f hf := by exact BVSup.ext (BV.supNorm_eq_zero_iff.mp hf)

/-- Supremum-normed additive group structure on `BVSup x y hxy Y`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BVSup x y hxy Y) :=
  (supAddGroupNorm (hxy := hxy) (Y := Y)).toNormedAddCommGroup

/-- Definitional unfolding of the norm on `BVSup x y hxy Y`. -/
lemma norm_def (f : BVSup x y hxy Y) : ‖f‖ = f.ofSup.supNorm := rfl

@[simp] lemma norm_toSup (f : BV x y hxy Y) : ‖toSup f‖ = f.supNorm := rfl

/-- Normed real vector-space structure on `BVSup x y hxy Y`. -/
instance instNormedSpace : NormedSpace ℝ (BVSup x y hxy Y) where
  norm_smul_le α f := by
    rw [norm_def, norm_def, ofSup_smul, Real.norm_eq_abs, f.ofSup.supNorm_smul]

/-- Pointwise evaluation bound `‖f z‖ ≤ ‖f‖` on `BVSup x y hxy Y`. -/
theorem norm_apply_le (f : BVSup x y hxy Y) (z : Set.Icc x y) : ‖f z‖ ≤ ‖f‖ :=
  f.ofSup.norm_apply_le_supNorm z

/-- Upper-bound characterization `‖f‖ ≤ r ↔ ∀ z, ‖f z‖ ≤ r` on `BVSup x y hxy Y`. -/
theorem norm_le_iff {f : BVSup x y hxy Y} {r : ℝ} :
    ‖f‖ ≤ r ↔ ∀ z : Set.Icc x y, ‖f z‖ ≤ r :=
  BV.supNorm_le_iff

/-- Norm of `BVSup.orderUnit hxy c` equals `‖c‖`. -/
@[simp]
theorem norm_orderUnit (c : Y) : ‖orderUnit hxy c‖ = ‖c‖ :=
  BV.supNorm_constBV c

/-- Solidness of the supremum norm on `BVSup x y hxy Y`: `|f| ≤ |g| → ‖f‖ ≤ ‖g‖`. -/
instance instHasSolidNorm : HasSolidNorm (BVSup x y hxy Y) where
  solid _ _ h := BV.supNorm_mono_of_abs_le fun z ↦ h z

/-- `BVSup x y hxy Y` is an ordered normed space whenever `Y` has a solid norm. -/
instance instIsOrderedNormedSpace : IsOrderedNormedSpace (BVSup x y hxy Y) :=
  IsOrderedNormedSpace.of_hasSolidNorm (BVSup x y hxy Y)

/-- Abstract $M$-norm property on `BVSup x y hxy Y`: if `Y` satisfies `HasSolidNorm` and
`HasAMNorm`, then `0 ≤ f → 0 ≤ g → ‖f ⊔ g‖ = max ‖f‖ ‖g‖`. -/
instance instHasAMNorm [HasAMNorm Y] : HasAMNorm (BVSup x y hxy Y) where
  norm_sup_eq_max f g hf hg := le_antisymm
    (norm_le_iff.mpr fun z ↦ by
      have hfz : 0 ≤ f z := hf z; have hgz : 0 ≤ g z := hg z
      rw [sup_apply, HasAMNorm.norm_sup_eq_max hfz hgz]
      exact max_le_max (norm_apply_le f z) (norm_apply_le g z))
    (max_le (norm_le_norm_of_nonneg_of_le hf le_sup_left)
      (norm_le_norm_of_nonneg_of_le hg le_sup_right))

/-- On `BVSup x y hxy Y`, algebraic orthogonality `AlgOrth` coincides with absolute
$\infty$-orthogonality `AbsInftyOrth` on nonnegative elements whenever `Y` has a solid $AM$-norm.
-/
theorem algOrth_iff_absInftyOrth [HasAMNorm Y] {f g : BVSup x y hxy Y} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    AlgOrth f g ↔ AbsInftyOrth f g :=
  algOrth_iff_absInftyOrth_of_hasSolidNorm_hasAMNorm hf hg

omit [HasSolidNorm Y] in
/-- When `(Y, e)` is an order unit space, `BVSup.orderUnit hxy e` is an order unit of
`BVSup x y hxy Y`. -/
theorem isOrderUnit_orderUnit (e : Y) [IsOrderUnitSpace Y e] :
    IsOrderUnit (orderUnit hxy e) := by
  refine isOrderUnit_iff.mpr fun f ↦ ?_
  obtain ⟨r, hr0, hrf⟩ := isOrderUnit_iff.mp (BV.isOrderUnit_constBV (hxy := hxy) e) f.ofSup
  exact ⟨r, hr0, hrf⟩

/-- When `(Y, e)` is an order unit space, `orderUnitNorm (BVSup.orderUnit hxy e) f = ‖f‖` for every
`f : BVSup x y hxy Y`. -/
theorem orderUnitNorm_orderUnit_eq_norm (e : Y) [IsOrderUnitSpace Y e] (f : BVSup x y hxy Y) :
    orderUnitNorm (orderUnit hxy e) f = ‖f‖ := by
  have heq : orderUnitGaugeSet (orderUnit hxy e) f = orderUnitGaugeSet (constBV hxy e) f.ofSup := by
    ext ε
    simp only [mem_orderUnitGaugeSet_iff, ← ofSup_le_ofSup, ofSup_zero, ofSup_add, ofSup_sub,
      ofSup_smul, ofSup_orderUnit]
  rw [orderUnitNorm_def, heq, ← orderUnitNorm_def, BV.orderUnitNorm_constBV_eq_supNorm e f.ofSup,
    norm_def]

/-- When `(Y, e)` is a Dedekind-complete vector lattice and order unit space, `BVSup x y hxy Y` is
an order unit space with order unit `BVSup.orderUnit hxy e`. -/
theorem isOrderUnitSpace (e : Y) [IsOrderUnitSpace Y e] :
    IsOrderUnitSpace (BVSup x y hxy Y) (orderUnit hxy e) where
  isOrderUnit := isOrderUnit_orderUnit e
  isArchimedean := inferInstance
  norm_eq_orderUnitNorm f := (orderUnitNorm_orderUnit_eq_norm e f).symm

/-- Typeclass instance registering `BVSup x y hxy Y` as an `IsOrderUnitSpace` with order unit
`BVSup.orderUnit hxy e`. -/
instance instIsOrderUnitSpace (e : Y) [IsOrderUnitSpace Y e] :
    IsOrderUnitSpace (BVSup x y hxy Y) (orderUnit hxy e) :=
  isOrderUnitSpace e

/-- When `(Y, e)` is a Dedekind-complete vector lattice and order unit space, `BVSup x y hxy Y` is
unconditionally an absolute order unit space (`IsAbsoluteOrderUnitSpace`) with order unit
`BVSup.orderUnit hxy e`. -/
theorem isAbsoluteOrderUnitSpace (e : Y) [IsOrderUnitSpace Y e] :
    IsAbsoluteOrderUnitSpace (BVSup x y hxy Y) (orderUnit hxy e) :=
  isAbsoluteOrderUnitSpace_of_isOrderUnitSpace_lattice (orderUnit hxy e)

/-- Typeclass instance registering `BVSup x y hxy Y` as an `IsAbsoluteOrderUnitSpace` with order
unit `BVSup.orderUnit hxy e`. -/
instance instIsAbsoluteOrderUnitSpace (e : Y) [IsOrderUnitSpace Y e] :
    IsAbsoluteOrderUnitSpace (BVSup x y hxy Y) (orderUnit hxy e) :=
  isAbsoluteOrderUnitSpace e

end NormedStructure

end BVSup

end BVSupCarrier

/-! ### Repaired Completeness and $AM$-Space Structure on Finite Intervals -/

section FiniteIntervalCompleteness

variable {X : Type*} [PartialOrder X] {x y : X}

/-- When the ordered interval `Set.Icc x y` is finite, every function `g : Set.Icc x y → Y` into a
Dedekind-complete vector lattice has bounded variation. -/
theorem isBV_of_finite {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
    [VectorLattice.IsDedekindComplete Y] (hxy : x ≤ y) [Finite (Set.Icc x y)]
    (g : Set.Icc x y → Y) :
    IsBV hxy g := by
  classical
  let _ : Fintype (Set.Icc x y) := Fintype.ofFinite (Set.Icc x y)
  let M : Y := ∑ w : Set.Icc x y, _root_.abs (g w)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun w _ ↦ abs_nonneg (g w)
  let C : Y := M + M
  have hC0 : 0 ≤ C := add_nonneg hM0 hM0
  have hstep : ∀ a b : Set.Icc x y, |g b - g a| ≤ C := fun a b ↦ by
    have ha := Finset.single_le_sum (fun w _ ↦ abs_nonneg (g w)) (Finset.mem_univ a)
    have hb := Finset.single_le_sum (fun w _ ↦ abs_nonneg (g w)) (Finset.mem_univ b)
    have htri : _root_.abs (g b - g a) ≤ _root_.abs (g b) + _root_.abs (g a) := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (g b) (-g a)
    simpa only [Abs.abs_eq_abs] using htri.trans (add_le_add hb ha)
  let rk : Set.Icc x y → ℕ := fun z ↦ (Finset.univ.filter fun w : Set.Icc x y ↦ w ≤ z).card
  have hrk_strict : ∀ ⦃a b : Set.Icc x y⦄, a < b → rk a + 1 ≤ rk b := fun a b hab ↦
    Finset.card_lt_card ⟨fun w hw ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.trans hab.le⟩, fun hsub ↦
      hab.not_ge (Finset.mem_filter.mp
        (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ b, le_rfl⟩))).2⟩
  let h : Set.Icc x y → Y := fun z ↦ rk z • C
  refine isBV_of_forall_sum_le (b := h (rightPt hxy) - h (leftPt hxy)) fun P ↦ ?_
  rw [Partition.sum_def, ← P.pairSum_sub_telescope hxy h]
  refine P.pairSum_le_pairSum hxy fun a b hab ↦ (hstep a b).trans (le_sub_iff_add_le.mpr ?_)
  simpa only [h, succ_nsmul'] using nsmul_le_nsmul_left hC0 (hrk_strict hab)

namespace BVSup

variable {hxy : x ≤ y} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- When `Set.Icc x y` is finite and `Y` is norm-complete with a solid norm, `BVSup x y hxy Y` is a
Banach space (`CompleteSpace`). -/
theorem completeSpace_of_finite [HasSolidNorm Y] [CompleteSpace Y] [Finite (Set.Icc x y)] :
    CompleteSpace (BVSup x y hxy Y) := by
  classical
  let _ : Fintype (Set.Icc x y) := Fintype.ofFinite (Set.Icc x y)
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ z : Set.Icc x y, CauchySeq (fun n ↦ u n z) := fun z ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, ← sub_apply]
      exact (norm_apply_le (u m - u n) z).trans_lt (dist_eq_norm (u m) (u n) ▸ hN m hm n hn)
  have hex : ∀ z : Set.Icc x y, ∃ w : Y, Tendsto (fun n ↦ u n z) atTop (𝓝 w) := fun z ↦
    cauchySeq_tendsto_of_complete (hpt z)
  let g : Set.Icc x y → Y := fun z ↦ (hex z).choose
  let L : BVSup x y hxy Y := toSup ⟨g, isBV_of_finite hxy g⟩
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hev : ∀ᶠ n in atTop, ∀ z : Set.Icc x y, dist (u n z) (g z) < ε / 2 :=
    Filter.eventually_all.mpr fun z ↦ Metric.tendsto_nhds.mp (hex z).choose_spec (ε / 2)
      (half_pos hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : ‖u n - L‖ ≤ ε / 2 := norm_le_iff.mpr fun z ↦ by
    have hLz : L z = g z := rfl
    rw [sub_apply, hLz, ← dist_eq_norm]; exact (hN n hn z).le
  rw [dist_eq_norm]; linarith

/-- Instance registering `CompleteSpace (BVSup x y hxy Y)` when `Set.Icc x y` is finite. -/
instance instCompleteSpaceOfFinite [HasSolidNorm Y] [CompleteSpace Y] [Finite (Set.Icc x y)] :
    CompleteSpace (BVSup x y hxy Y) := completeSpace_of_finite

/-- Repaired $AM$-space theorem: when `Y` is a Dedekind-complete $AM$-space and `Set.Icc x y` is
finite, `BVSup x y hxy Y` is an $AM$-space. -/
theorem isAMSpace_of_finite [IsAMSpace Y] [Finite (Set.Icc x y)] :
    IsAMSpace (BVSup x y hxy Y) := ⟨⟩

/-- Instance registering `IsAMSpace (BVSup x y hxy Y)` when `Y` is an $AM$-space and `Set.Icc x y`
is finite. -/
instance instIsAMSpaceOfFinite [IsAMSpace Y] [Finite (Set.Icc x y)] :
    IsAMSpace (BVSup x y hxy Y) := isAMSpace_of_finite

/-- When `(Y, e)` is a Dedekind-complete order-unit vector lattice and `Set.Icc x y` is finite,
`BVSup x y hxy Y` is an $AM$-space. -/
theorem isAMSpace_of_isOrderUnitSpace_of_finite [HasSolidNorm Y] (e : Y) [IsOrderUnitSpace Y e]
    [Finite (Set.Icc x y)] : IsAMSpace (BVSup x y hxy Y) :=
  let _ : IsAMSpace Y := isAMSpace_of_isDedekindComplete_isOrderUnitSpace e
  isAMSpace_of_finite

end BVSup
end FiniteIntervalCompleteness

/-! ### Counterexample to Banach Completeness and `IsAMSpace` on $[0, 1] \subseteq \mathbb{R}$ -/

section UnitIntervalCounterexample

private noncomputable def aPt (k : ℕ) : ℝ := 1 / (2 * ((k : ℝ) + 1))
private noncomputable def bPt (k : ℕ) : ℝ := 1 / (2 * (k : ℝ) + 1)

private lemma aPt_pos (k : ℕ) : 0 < aPt k := by dsimp [aPt]; positivity
private lemma bPt_pos (k : ℕ) : 0 < bPt k := by dsimp [bPt]; positivity
private lemma aPt_le_one (k : ℕ) : aPt k ≤ 1 :=
  div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
private lemma bPt_le_one (k : ℕ) : bPt k ≤ 1 :=
  div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
private lemma bPt_succ_lt_aPt (k : ℕ) : bPt (k + 1) < aPt k :=
  one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
private lemma aPt_lt_bPt (k : ℕ) : aPt k < bPt k :=
  one_div_lt_one_div_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)

private lemma aPt_injective : Function.Injective aPt := fun j k hjk ↦ by
  dsimp [aPt] at hjk
  have hden := (div_eq_div_iff (by positivity) (by positivity)).mp hjk
  have hcast : (j : ℝ) = (k : ℝ) := by linarith
  exact Nat.cast_injective hcast

private lemma bPt_ne_aPt (k m : ℕ) : bPt k ≠ aPt m := fun h ↦ by
  dsimp [aPt, bPt] at h
  have hden : 2 * (k : ℝ) + 1 = 2 * ((m : ℝ) + 1) := by
    linarith [(div_eq_div_iff (by positivity) (by positivity)).mp h]
  have hnat : 2 * k + 1 = 2 * (m + 1) := by exact_mod_cast hden
  omega

/-- Point-spike `BV` function at `aPt k` with height `1 / (k + 1)` on `[0, 1]`, constructed as a
scalar multiple of the difference of two step monotone functions. -/
private noncomputable def spikeBV (k : ℕ) : BV (0 : ℝ) 1 zero_le_one ℝ := by
  classical
  have hm₁ : Monotone (fun t : Set.Icc (0 : ℝ) 1 ↦ if aPt k ≤ t.1 then (1 : ℝ) else 0) :=
    fun u v huv ↦ by
      dsimp only; split_ifs with hu hv
      exacts [le_rfl, False.elim (hv (hu.trans huv)), zero_le_one, le_rfl]
  have hm₂ : Monotone (fun t : Set.Icc (0 : ℝ) 1 ↦ if aPt k < t.1 then (1 : ℝ) else 0) :=
    fun u v huv ↦ by
      dsimp only; split_ifs with hu hv
      exacts [le_rfl, False.elim (hv (hu.trans_le huv)), zero_le_one, le_rfl]
  exact (1 / ((k : ℝ) + 1)) • (BV.ofMonotone zero_le_one hm₁ - BV.ofMonotone zero_le_one hm₂)

private lemma spikeBV_apply (k : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    spikeBV k t = (by classical exact if t.1 = aPt k then 1 / ((k : ℝ) + 1) else 0) := by
  classical
  change (1 / ((k : ℝ) + 1)) *
      ((if aPt k ≤ t.1 then (1 : ℝ) else 0) - (if aPt k < t.1 then (1 : ℝ) else 0)) =
    if t.1 = aPt k then 1 / ((k : ℝ) + 1) else 0
  rcases lt_trichotomy t.1 (aPt k) with hlt | heq | hgt
  · simp [hlt.not_ge, not_lt_of_gt hlt, hlt.ne]
  · simp [heq]
  · simp [hgt.le, hgt, hgt.ne']

private noncomputable def partialSpike (N : ℕ) : BVSup (0 : ℝ) 1 zero_le_one ℝ :=
  ∑ k ∈ Finset.range N, BVSup.toSup (spikeBV k)

private lemma norm_partialSpike_sub_le {M N : ℕ} (hMN : M ≤ N) :
    ‖partialSpike N - partialSpike M‖ ≤ 1 / ((M : ℝ) + 1) := by
  classical
  refine BVSup.norm_le_iff.mpr fun t ↦ ?_
  have hdiff : (partialSpike N - partialSpike M) t =
      ∑ k ∈ Finset.Ico M N, (if t.1 = aPt k then 1 / ((k : ℝ) + 1) else 0) := by
    simp only [partialSpike, BVSup.sub_apply, BVSup.sum_apply, BVSup.toSup_apply, spikeBV_apply]
    exact sub_eq_of_eq_add' (Finset.sum_range_add_sum_Ico _ hMN).symm
  rw [hdiff, Real.norm_eq_abs]
  by_cases hex : ∃ j ∈ Finset.Ico M N, t.1 = aPt j
  · obtain ⟨j, hj, htj⟩ := hex
    have hsum : (∑ k ∈ Finset.Ico M N, (if t.1 = aPt k then 1 / ((k : ℝ) + 1) else 0)) =
        1 / ((j : ℝ) + 1) := by
      rw [Finset.sum_eq_single j]
      · simp [htj]
      · intro k _ hkj
        have hne : t.1 ≠ aPt k := fun htk ↦ hkj (aPt_injective (htk.symm.trans htj))
        simp [hne]
      · exact fun hj_not ↦ False.elim (hj_not hj)
    rw [hsum, abs_of_nonneg (by positivity)]
    have hMj : (M : ℝ) + 1 ≤ (j : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (Finset.mem_Ico.mp hj).1 1
    exact one_div_le_one_div_of_le (by positivity) hMj
  · push Not at hex
    rw [Finset.sum_eq_zero fun k hk ↦ by simp [hex k hk], abs_zero]
    positivity

private lemma cauchySeq_partialSpike : CauchySeq partialSpike := by
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  have hle_dist : ∀ {a b : ℕ}, N₀ ≤ a → a ≤ b → dist (partialSpike a) (partialSpike b) < ε := by
    intro a b ha hab
    rw [dist_comm, dist_eq_norm]
    have ha_cast : (N₀ : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr ha
    have hgt : 1 / ε < (a : ℝ) + 1 := by linarith
    have h2 : 1 / ((a : ℝ) + 1) < ε :=
      (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hε).mp hgt |>.trans_eq (mul_comm _ _))
    exact (norm_partialSpike_sub_le hab).trans_lt h2
  exact ⟨N₀, fun m hm n hn ↦ (le_total m n).elim (hle_dist hm)
    fun hnm ↦ dist_comm (partialSpike m) (partialSpike n) ▸ hle_dist hn hnm⟩

/-- On $[0, 1] \subseteq \mathbb{R}$ with $\mathbb{Y} = \mathbb{R}$, the supremum-normed space
`BVSup (0 : ℝ) 1 zero_le_one ℝ` is not norm-complete: the Cauchy sequence of disjoint spikes of
heights $1 / (k + 1)$ at $1 / (2(k + 1))$ has no limit of bounded variation because the harmonic
series diverges. -/
theorem not_completeSpace_bvSup_unitInterval_real :
    ¬ CompleteSpace (BVSup (0 : ℝ) 1 zero_le_one ℝ) := by
  intro hcomp
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete cauchySeq_partialSpike
  have hpt : ∀ t : Set.Icc (0 : ℝ) 1, Tendsto (fun N ↦ partialSpike N t) atTop (𝓝 (L t)) :=
    fun t ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, ← BVSup.sub_apply]
      exact (BVSup.norm_apply_le (partialSpike n - L) t).trans_lt
        (dist_eq_norm (partialSpike n) L ▸ hN n hn)
  let tA : ℕ → Set.Icc (0 : ℝ) 1 := fun k ↦ ⟨aPt k, (aPt_pos k).le, aPt_le_one k⟩
  let tB : ℕ → Set.Icc (0 : ℝ) 1 := fun k ↦ ⟨bPt k, (bPt_pos k).le, bPt_le_one k⟩
  have hLA : ∀ k : ℕ, L (tA k) = 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hev : (fun _ : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) =ᶠ[atTop]
        fun N : ℕ ↦ partialSpike N (tA k) := by
      refine Filter.eventually_atTop.mpr ⟨k + 1, fun N hN ↦ ?_⟩
      classical
      symm
      simp only [partialSpike, BVSup.sum_apply, BVSup.toSup_apply, spikeBV_apply]
      rw [Finset.sum_eq_single k]
      · simp [tA]
      · intro j _ hjk
        have hne : aPt k ≠ aPt j := fun h ↦ hjk (aPt_injective h).symm
        simp [tA, hne]
      · exact fun hk_not ↦ False.elim (hk_not (Finset.mem_range.mpr hN))
    exact tendsto_nhds_unique (hpt (tA k)) (tendsto_const_nhds.congr' hev)
  have hLB : ∀ k : ℕ, L (tB k) = 0 := fun k ↦ by
    have hev : ∀ N : ℕ, partialSpike N (tB k) = 0 := fun N ↦ by
      classical
      simp only [partialSpike, BVSup.sum_apply, BVSup.toSup_apply, spikeBV_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [tB, bPt_ne_aPt k j]
    exact tendsto_nhds_unique (hpt (tB k)) (by simpa only [hev] using tendsto_const_nhds)
  let f : Set.Icc (0 : ℝ) 1 → ℝ := L.ofSup
  have hf : IsBV zero_le_one f := L.ofSup.isBV
  have h0b : ∀ k : ℕ, (0 : ℝ) ≤ bPt k := fun k ↦ (bPt_pos k).le
  let fLeft : ∀ k : ℕ, Set.Icc (0 : ℝ) (bPt k) → ℝ :=
    fun k ↦ restrictLeft (h0b k) (bPt_le_one k) f
  have hfLeft : ∀ k : ℕ, IsBV (h0b k) (fLeft k) := fun k ↦ hf.restrictLeft
  have hstep : ∀ k : ℕ,
      1 / ((k : ℝ) + 1) + totalVar (h0b (k + 1)) (fLeft (k + 1)) ≤
        totalVar (h0b k) (fLeft k) := fun k ↦ by
    have hbb : bPt (k + 1) ≤ bPt k := (bPt_succ_lt_aPt k).trans (aPt_lt_bPt k) |>.le
    have hsplit := (hfLeft k).totalVar_restrict_add_le (hxz := h0b (k + 1)) (hzy := hbb)
    have hLeftEq : restrictLeft (h0b (k + 1)) hbb (fLeft k) = fLeft (k + 1) := rfl
    rw [hLeftEq] at hsplit
    let P₃ := Partition.three (bPt_succ_lt_aPt k) (aPt_lt_bPt k)
    have hsum_le := ((hfLeft k).restrictRight (hxz := h0b (k + 1)) (hzy := hbb)).sum_le_totalVar P₃
    have heval : P₃.sum hbb (restrictRight (h0b (k + 1)) hbb (fLeft k)) =
        |L (tA k) - L (tB (k + 1))| + |L (tB k) - L (tA k)| := by rw [Partition.sum_three]; rfl
    have hpos_term : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    rw [heval, hLA k, hLB (k + 1), hLB k] at hsum_le
    simp only [Abs.abs_eq_abs, sub_zero, zero_sub, abs_neg, abs_of_nonneg hpos_term] at hsum_le
    linarith
  have hind : ∀ M : ℕ,
      (∑ k ∈ Finset.range M, (1 / ((k : ℝ) + 1))) + totalVar (h0b M) (fLeft M) ≤
        totalVar (h0b 0) (fLeft 0) := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ]; linarith [hstep M]
  have htop : totalVar (h0b 0) (fLeft 0) ≤ totalVar zero_le_one f := by
    linarith [hf.totalVar_restrict_add_le (hxz := h0b 0) (hzy := bPt_le_one 0),
      (hf.restrictRight (hxz := h0b 0) (hzy := bPt_le_one 0)).totalVar_nonneg]
  obtain ⟨M, hM⟩ :=
    (Filter.tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop
      (totalVar zero_le_one f + 1)).exists
  linarith [hind M, (hfLeft M).totalVar_nonneg]

/-- On $[0, 1] \subseteq \mathbb{R}$ with $\mathbb{Y} = \mathbb{R}$, `BVSup (0 : ℝ) 1 zero_le_one ℝ`
is not an $AM$-space (`¬ IsAMSpace`) because it fails Banach completeness. -/
theorem not_isAMSpace_bvSup_unitInterval_real :
    ¬ IsAMSpace (BVSup (0 : ℝ) 1 zero_le_one ℝ) :=
  fun h ↦ not_completeSpace_bvSup_unitInterval_real h.toCompleteSpace

/-- Complete summary on $[0, 1] \subseteq \mathbb{R}$ with $\mathbb{Y} = \mathbb{R}$: `ℝ` is a
Dedekind-complete $AM$-space and absolute order unit space with unit `1`, and
`BVSup (0 : ℝ) 1 zero_le_one ℝ` satisfies `HasSolidNorm`, `HasAMNorm`, and
`IsAbsoluteOrderUnitSpace`, yet fails `CompleteSpace` and `IsAMSpace`. -/
theorem bvSup_unitInterval_real_counterexample :
    VectorLattice.IsDedekindComplete ℝ ∧
      IsAMSpace ℝ ∧
      IsAbsoluteOrderUnitSpace ℝ (1 : ℝ) ∧
      HasSolidNorm (BVSup (0 : ℝ) 1 zero_le_one ℝ) ∧
      HasAMNorm (BVSup (0 : ℝ) 1 zero_le_one ℝ) ∧
      IsAbsoluteOrderUnitSpace (BVSup (0 : ℝ) 1 zero_le_one ℝ)
        (BVSup.orderUnit zero_le_one (1 : ℝ)) ∧
      ¬ CompleteSpace (BVSup (0 : ℝ) 1 zero_le_one ℝ) ∧
      ¬ IsAMSpace (BVSup (0 : ℝ) 1 zero_le_one ℝ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_completeSpace_bvSup_unitInterval_real, not_isAMSpace_bvSup_unitInterval_real⟩

end UnitIntervalCounterexample

end Papers.arxiv_2302_11811

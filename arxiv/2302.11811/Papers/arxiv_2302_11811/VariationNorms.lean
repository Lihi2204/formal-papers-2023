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

public import Papers.arxiv_2302_11811.VariationOrder

/-!
# Total-Variation Norm, Banach Completeness, and Infimum Variation-Gauge Norm on $\mathcal{BV}$

This module formalizes the bounded-variation norm $\|f\|_{\mathcal{BV}} :=
\||f(x)| + \mathcal{V}(f)\|$ on $\mathcal{BV}[x, y]$, its equality with the supremum norm of
the variation modulus $\||f|_{\mathcal{V}}\|_\infty$, domination of the supremum norm, monotonicity
with respect to $|f|_{\mathcal{V}} \le |g|_{\mathcal{V}}$, the binary operation supremum-norm
bound $\|f \dot{\vee} g\|_0 \le \|f\|_{\mathcal{BV}} + \|g\|_{\mathcal{BV}}$, the ordered normed
space and Banach completeness structure of `BVNormed x y hxy Y`, the infimum variation-gauge norm
`BV.varBVGaugeNorm` and carrier `BVVarBVGauge`, and a concrete joint non-vacuity witness on
$[0, 1] \subseteq \mathbb{R}$ with codomain $\mathbb{R}^2$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_11811.BV.bvNorm`,
  `Papers.arxiv_2302_11811.BV.bvNorm_eq_supNorm_varModulus`,
  `Papers.arxiv_2302_11811.BV.supNorm_le_bvNorm`,
  `Papers.arxiv_2302_11811.BV.bvNorm_le_of_varModulus_le`,
  `Papers.arxiv_2302_11811.BV.supNorm_varDotSup_le_bvNorm_add_of_nonneg`,
  `Papers.arxiv_2302_11811.BV.supNorm_varDotSup_le_bvNorm_add`:
  total-variation norm $\|f\|_{\mathcal{BV}}$, norm axioms, identity
  $\|f\|_{\mathcal{BV}} = \||f|_{\mathcal{V}}\|_0$, supremum-norm domination, variation-modulus
  monotonicity, and binary-operation supremum-norm bounds (both under `HasSolidNorm Y` and
  specialized verbatim to absolute order unit spaces `(Y, e)`).
- `Papers.arxiv_2302_11811.BVNormed`,
  `Papers.arxiv_2302_11811.BVNormed.instIsOrderedNormedSpace`,
  `Papers.arxiv_2302_11811.BVNormed.completeSpace_of_isOrderUnitSpace`,
  `Papers.arxiv_2302_11811.BVNormed.completeSpace`:
  canonical normed carrier $(\mathcal{BV}[x, y], \le_0, \|\cdot\|_{\mathcal{BV}})$, ordered normed
  space structure, and Banach completeness whenever `(Y, e)` is a Dedekind-complete order-unit
  (or absolute order-unit) vector lattice.
- `Papers.arxiv_2302_11811.BV.varBVGaugeSet`,
  `Papers.arxiv_2302_11811.BV.varBVGaugeNorm`,
  `Papers.arxiv_2302_11811.BV.varBVGaugeNorm_eq_bvNorm`,
  `Papers.arxiv_2302_11811.BVVarBVGauge`,
  `Papers.arxiv_2302_11811.BVVarBVGauge.instIsOrderedNormedSpace`,
  `Papers.arxiv_2302_11811.BVVarBVGauge.toBVNormedLinearIsometryEquiv`,
  `Papers.arxiv_2302_11811.BVVarBVGauge.completeSpace`:
  infimum variation-gauge norm $\inf_{g \in \mathcal{BV}_0^+} \{\|g\|_{\mathcal{BV}} \mid
  g \pm f \in \mathcal{BV}_0^+\}$, exact coincidence with `BV.bvNorm`, linear isometric
  equivalence with `BVNormed`, ordered normed space structure, and Banach completeness.
- `Papers.arxiv_2302_11811.intended_domain_joint_nonvacuity`:
  joint non-vacuity witness on $[0, 1] \subseteq \mathbb{R}$ with 2-dimensional Dedekind-complete
  $AM$-space and absolute order unit space `Fin 2 → ℝ`.

## Source correspondence

- `main.tex`, Section 4 (lines 530–569):
  - Theorem 4.8 (`\label{3}`, lines 532–564):
    - Norm axioms and ordered normed space conclusion (lines 533, 541, 545): `BV.bvNorm`,
      `BVNormed`, and `BVNormed.instIsOrderedNormedSpace`.
    - Theorem 4.8(1) (lines 535, 547): `BV.bvNorm_eq_supNorm_varModulus` and
      `BV.bvNorm_eq_supNorm_varModulus_of_isAbsoluteOrderUnitSpace`.
    - Theorem 4.8(2) (lines 536, 548): `BV.supNorm_le_bvNorm` and
      `BV.supNorm_le_bvNorm_of_isAbsoluteOrderUnitSpace`.
    - Theorem 4.8(3) (lines 537, 549): `BVNormed.completeSpace_of_isOrderUnitSpace` and
      `BVNormed.completeSpace`.
    - Theorem 4.8(4) (lines 538, 550): `BV.bvNorm_le_of_varModulus_le` and
      `BV.bvNorm_le_of_varModulus_le_of_isAbsoluteOrderUnitSpace`.
    - Theorem 4.8(5) (lines 539, 551–562): `BV.supNorm_varDotSup_le_bvNorm_add_of_nonneg`,
      `BV.supNorm_varDotSup_le_bvNorm_add`, `BV.supNorm_dotSup_le_bvNorm_add`, and
      `BV.supNorm_varDotSup_le_bvNorm_add_of_isAbsoluteOrderUnitSpace`.
  - Corollary 4.9 (`\label{16}`, lines 566–568): `BV.varBVGaugeSet`, `BV.varBVGaugeNorm`,
    `BV.varBVGaugeNorm_eq_bvNorm`, `BVVarBVGauge`, and `BVVarBVGauge.instIsOrderedNormedSpace`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric PaperLib Set Topology

namespace Papers.arxiv_2302_11811

/-! ### Bounded-Variation Norm `BV.bvNorm` and Fundamental Inequalities -/

section BVNorm

variable {X : Type*} [PartialOrder X] {x y : X} {hxy : x ≤ y}

namespace BV

section BasicDefs

/-- Bounded-variation norm $\|f\|_{\mathcal{BV}} := \||f(x)| + \mathcal{V}(f)\|$ of a function
`f : BV x y hxy Y`. -/
noncomputable def bvNorm {Y : Type*} [NormedAddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]
    (f : BV x y hxy Y) : ℝ :=
  ‖|f (leftPt hxy)| + f.totalVar‖

/-- Definitional unfolding of `BV.bvNorm`. -/
lemma bvNorm_def {Y : Type*} [NormedAddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]
    (f : BV x y hxy Y) :
    f.bvNorm = ‖|f (leftPt hxy)| + f.totalVar‖ := rfl

/-- Nonnegativity of `BV.bvNorm`. -/
theorem bvNorm_nonneg {Y : Type*} [NormedAddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]
    (f : BV x y hxy Y) : 0 ≤ f.bvNorm :=
  norm_nonneg _

end BasicDefs

/-- Absolute scalar homogeneity $\|\alpha f\|_{\mathcal{BV}} = |\alpha| \|f\|_{\mathcal{BV}}$. -/
theorem bvNorm_smul {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]
    (α : ℝ) (f : BV x y hxy Y) :
    (α • f).bvNorm = _root_.abs α * f.bvNorm := by
  simp only [bvNorm_def, smul_apply, Abs.abs_eq_abs, VectorLattice.abs_smul,
    f.totalVar_smul, ← smul_add, norm_smul, Real.norm_eq_abs, abs_abs]

section DedekindCompleteAlgebraicNorm

variable {Y : Type*} [NormedAddCommGroup Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

@[simp]
theorem bvNorm_zero : (0 : BV x y hxy Y).bvNorm = 0 := by
  simp [bvNorm_def]

@[simp]
theorem bvNorm_neg (f : BV x y hxy Y) : (-f).bvNorm = f.bvNorm := by
  simp [bvNorm_def]

/-- Invariance of `BV.bvNorm` under `BV.varModulus`:
$\||f|_{\mathcal{V}}\|_{\mathcal{BV}} = \|f\|_{\mathcal{BV}}$. -/
@[simp]
theorem bvNorm_varModulus (f : BV x y hxy Y) : f.varModulus.bvNorm = f.bvNorm := by
  rw [bvNorm_def, bvNorm_def, f.varModulus_leftPt, abs_abs_aos, f.totalVar_varModulus]

/-- For $g \in \mathcal{BV}_0^+$, $\|g\|_{\mathcal{BV}} = \|g(y)\|$. -/
theorem bvNorm_eq_norm_rightPt_of_mem_monotoneCone {g : BV x y hxy Y}
    (hg : g ∈ monotoneCone hxy Y) : g.bvNorm = ‖g (rightPt hxy)‖ := by
  rw [bvNorm_def, Abs.abs_eq_abs, abs_of_nonneg (hg.1 (leftPt hxy)),
    totalVar_def, totalVar_eq_sub_of_monotone hg.2, add_sub_cancel]

/-- Positive definiteness of `BV.bvNorm`: `f.bvNorm = 0 ↔ f = 0`. -/
@[simp]
theorem bvNorm_eq_zero_iff {f : BV x y hxy Y} : f.bvNorm = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact bvNorm_zero⟩
  have hsum : |f (leftPt hxy)| + f.totalVar = 0 := norm_eq_zero.mp h
  have hx0 : |f (leftPt hxy)| = 0 :=
    le_antisymm ((le_add_of_nonneg_right f.totalVar_nonneg).trans_eq hsum)
      (by rw [Abs.abs_eq_abs]; exact abs_nonneg _)
  have hv0 : f.totalVar = 0 :=
    le_antisymm
      ((le_add_of_nonneg_left (by rw [Abs.abs_eq_abs]; exact abs_nonneg _)).trans_eq hsum)
      f.totalVar_nonneg
  have hfx : f (leftPt hxy) = 0 := abs_eq_zero_iff_aos.mp hx0
  exact BV.ext (funext fun z ↦ (f.totalVar_eq_zero_iff_apply.mp hv0 z).trans hfx)

end DedekindCompleteAlgebraicNorm

section SolidNormNoDedekind

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

/-- For a constant function `constBV hxy c`, `(constBV hxy c).bvNorm = ‖c‖`. -/
@[simp]
theorem bvNorm_constBV (c : Y) : (constBV hxy c).bvNorm = ‖c‖ := by
  rw [bvNorm_def, constBV_apply, totalVar_constBV, add_zero, Abs.abs_eq_abs, norm_abs_eq_norm]

/-- Pointwise evaluation bound `‖f z‖ ≤ f.bvNorm` for every `z ∈ Set.Icc x y`. -/
theorem norm_apply_le_bvNorm (f : BV x y hxy Y) (z : Set.Icc x y) :
    ‖f z‖ ≤ f.bvNorm :=
  f.norm_apply_le_norm_abs_leftPt_add_totalVar z

/-- Supremum-norm domination $\|f\|_0 \le \|f\|_{\mathcal{BV}}$. -/
theorem supNorm_le_bvNorm (f : BV x y hxy Y) : f.supNorm ≤ f.bvNorm :=
  f.supNorm_le_norm_abs_leftPt_add_totalVar

end SolidNormNoDedekind

section SolidNormInequalities

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]
  [HasSolidNorm Y]

/-- Triangle inequality $\|f + g\|_{\mathcal{BV}} \le \|f\|_{\mathcal{BV}} + \|g\|_{\mathcal{BV}}$.
-/
theorem bvNorm_add_le (f g : BV x y hxy Y) :
    (f + g).bvNorm ≤ f.bvNorm + g.bvNorm := by
  rw [bvNorm_def, bvNorm_def, bvNorm_def]
  have hnonneg : 0 ≤ |(f + g) (leftPt hxy)| + (f + g).totalVar :=
    add_nonneg (by rw [Abs.abs_eq_abs]; exact abs_nonneg _) (f + g).totalVar_nonneg
  have hx : |(f + g) (leftPt hxy)| ≤ |f (leftPt hxy)| + |g (leftPt hxy)| := by
    simpa only [add_apply, Abs.abs_eq_abs] using abs_add_le (f (leftPt hxy)) (g (leftPt hxy))
  have hdom : |(f + g) (leftPt hxy)| + (f + g).totalVar ≤
      (|f (leftPt hxy)| + f.totalVar) + (|g (leftPt hxy)| + g.totalVar) := by
    calc |(f + g) (leftPt hxy)| + (f + g).totalVar
      _ ≤ (|f (leftPt hxy)| + |g (leftPt hxy)|) + (f.totalVar + g.totalVar) :=
          add_le_add hx (f.totalVar_add_le g)
      _ = (|f (leftPt hxy)| + f.totalVar) + (|g (leftPt hxy)| + g.totalVar) := by abel
  exact (norm_le_norm_of_nonneg_of_le hnonneg hdom).trans (norm_add_le _ _)

/-- Subtractive triangle inequality
$\|f - g\|_{\mathcal{BV}} \le \|f\|_{\mathcal{BV}} + \|g\|_{\mathcal{BV}}$. -/
theorem bvNorm_sub_le (f g : BV x y hxy Y) :
    (f - g).bvNorm ≤ f.bvNorm + g.bvNorm := by
  rw [sub_eq_add_neg, ← g.bvNorm_neg]; exact f.bvNorm_add_le (-g)

/-- Identity $\|f\|_{\mathcal{BV}} = \||f(x)| + \mathcal{V}_f\|_0$ equating `BV.bvNorm` with the
supremum norm of `f.varModulus`. -/
theorem bvNorm_eq_supNorm_varModulus (f : BV x y hxy Y) :
    f.bvNorm = f.varModulus.supNorm := by
  rw [supNorm_eq_norm_rightPt_of_nonneg_of_monotone f.varModulus_nonneg f.monotone_varModulus,
    f.varModulus_rightPt, bvNorm_def]

/-- Coincidence of `BV.bvNorm` with the infimum supremum-gauge norm `BV.varSupGaugeNorm`. -/
theorem bvNorm_eq_varSupGaugeNorm (f : BV x y hxy Y) :
    f.bvNorm = f.varSupGaugeNorm :=
  (f.varSupGaugeNorm_eq_norm_abs_leftPt_add_totalVar).symm

/-- On $\mathcal{BV}_0^+$, `BV.bvNorm` and `BV.supNorm` coincide. -/
theorem bvNorm_eq_supNorm_of_mem_monotoneCone {g : BV x y hxy Y}
    (hg : g ∈ monotoneCone hxy Y) : g.bvNorm = g.supNorm := by
  rw [g.bvNorm_eq_supNorm_varModulus, varModulus_eq_self_of_mem_monotoneCone hg]

/-- Monotonicity of `BV.bvNorm` with respect to the variation modulus:
$|f|_{\mathcal{V}} \le |g|_{\mathcal{V}} \implies \|f\|_{\mathcal{BV}} \le \|g\|_{\mathcal{BV}}$. -/
theorem bvNorm_le_of_varModulus_le {f g : BV x y hxy Y}
    (h : f.varModulus ≤ g.varModulus) : f.bvNorm ≤ g.bvNorm := by
  have hr := h (rightPt hxy)
  rw [f.varModulus_rightPt, g.varModulus_rightPt] at hr
  exact norm_le_norm_of_nonneg_of_le
    (add_nonneg (by rw [Abs.abs_eq_abs]; exact abs_nonneg _) f.totalVar_nonneg) hr

/-- Variation-order monotonicity $|f|_{\mathcal{V}} \le_0 |g|_{\mathcal{V}} \implies
\|f\|_{\mathcal{BV}} \le \|g\|_{\mathcal{BV}}$. -/
theorem bvNorm_le_of_varModulus_varLe {f g : BV x y hxy Y}
    (h : f.varModulus.varLe g.varModulus) : f.bvNorm ≤ g.bvNorm :=
  bvNorm_le_of_varModulus_le (le_of_varLe h)

/-- Supremum-norm bound $\|f \dot{\vee} g\|_0 \le \|f\|_{\mathcal{BV}} + \|g\|_{\mathcal{BV}}$ for
nonnegative functions $f, g \in \mathcal{BV}^+$. -/
theorem supNorm_varDotSup_le_bvNorm_add_of_nonneg {f g : BV x y hxy Y}
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    (f.varDotSup g).supNorm ≤ f.bvNorm + g.bvNorm := by
  have hnonneg : 0 ≤ f.varDotSup g := by
    rw [varDotSup_def]
    exact smul_nonneg (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2))
      (add_nonneg (add_nonneg hf hg) (f - g).varModulus_nonneg)
  have hdom : f.varDotSup g ≤ (2 : ℝ)⁻¹ • (f + g + (f.varModulus + g.varModulus)) := by
    rw [varDotSup_def]
    exact smul_le_smul_of_nonneg_left (add_le_add le_rfl (varModulus_sub_le f g))
      (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2))
  have h1 := supNorm_mono_of_nonneg hnonneg hdom
  rw [supNorm_smul, abs_inv, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at h1
  have h2 : (f + g + (f.varModulus + g.varModulus)).supNorm ≤
      f.supNorm + g.supNorm + (f.varModulus.supNorm + g.varModulus.supNorm) :=
    ((f + g).supNorm_add_le _).trans
      (add_le_add (f.supNorm_add_le g) (f.varModulus.supNorm_add_le g.varModulus))
  rw [← f.bvNorm_eq_supNorm_varModulus, ← g.bvNorm_eq_supNorm_varModulus] at h2
  have h3 := f.supNorm_le_bvNorm
  have h4 := g.supNorm_le_bvNorm
  linarith

/-- Unconditional supremum-norm bound $\|f \dot{\vee} g\|_0 \le \|f\|_{\mathcal{BV}} +
\|g\|_{\mathcal{BV}}$ for arbitrary $f, g \in \mathcal{BV}[x, y]$. -/
theorem supNorm_varDotSup_le_bvNorm_add (f g : BV x y hxy Y) :
    (f.varDotSup g).supNorm ≤ f.bvNorm + g.bvNorm := by
  rw [varDotSup_def, supNorm_smul, abs_inv, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have h1 : (f + g + (f - g).varModulus).supNorm ≤
      (f.supNorm + g.supNorm) + (f - g).varModulus.supNorm :=
    ((f + g).supNorm_add_le _).trans (add_le_add (f.supNorm_add_le g) le_rfl)
  rw [← (f - g).bvNorm_eq_supNorm_varModulus] at h1
  have h2 := f.bvNorm_sub_le g
  have h3 := f.supNorm_le_bvNorm
  have h4 := g.supNorm_le_bvNorm
  linarith

/-- Pointwise-modulus binary-operation bound
$\|\mathrm{dotSup}\, f\, g\|_0 \le \|f\|_{\mathcal{BV}} + \|g\|_{\mathcal{BV}}$. -/
theorem supNorm_dotSup_le_bvNorm_add (f g : BV x y hxy Y) :
    (dotSup f g).supNorm ≤ f.bvNorm + g.bvNorm := by
  rw [dotSup_def, supNorm_smul, abs_inv, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have h1 : (f + g + |f - g|).supNorm ≤ (f.supNorm + g.supNorm) + (f - g).supNorm := by
    simpa only [supNorm_abs_aos] using
      ((f + g).supNorm_add_le |f - g|).trans (add_le_add (f.supNorm_add_le g) le_rfl)
  have h2 := f.supNorm_sub_le g
  have h3 := f.supNorm_le_bvNorm
  have h4 := g.supNorm_le_bvNorm
  linarith

end SolidNormInequalities

section AbsoluteOrderUnitSpecializations

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- Positive definiteness `f.bvNorm = 0 ↔ f = 0` when `(Y, e)` is an absolute order unit space. -/
theorem bvNorm_eq_zero_iff_of_isAbsoluteOrderUnitSpace (e : Y) [IsAbsoluteOrderUnitSpace Y e]
    {f : BV x y hxy Y} : f.bvNorm = 0 ↔ f = 0 :=
  let _ : HasSolidNorm Y := hasSolidNorm_of_isOrderUnitSpace e
  bvNorm_eq_zero_iff

/-- Triangle inequality `(f + g).bvNorm ≤ f.bvNorm + g.bvNorm` when `(Y, e)` is an absolute order
unit space. -/
theorem bvNorm_add_le_of_isAbsoluteOrderUnitSpace (e : Y) [IsAbsoluteOrderUnitSpace Y e]
    (f g : BV x y hxy Y) : (f + g).bvNorm ≤ f.bvNorm + g.bvNorm :=
  let _ : HasSolidNorm Y := hasSolidNorm_of_isOrderUnitSpace e
  bvNorm_add_le f g

/-- Identity `f.bvNorm = f.varModulus.supNorm` when `(Y, e)` is an absolute order unit space. -/
theorem bvNorm_eq_supNorm_varModulus_of_isAbsoluteOrderUnitSpace (e : Y)
    [IsAbsoluteOrderUnitSpace Y e] (f : BV x y hxy Y) :
    f.bvNorm = f.varModulus.supNorm :=
  let _ : HasSolidNorm Y := hasSolidNorm_of_isOrderUnitSpace e
  bvNorm_eq_supNorm_varModulus f

omit [VectorLattice.IsDedekindComplete Y] in
/-- Domination `f.supNorm ≤ f.bvNorm` when `(Y, e)` is an absolute order unit space. -/
theorem supNorm_le_bvNorm_of_isAbsoluteOrderUnitSpace (e : Y) [IsAbsoluteOrderUnitSpace Y e]
    (f : BV x y hxy Y) : f.supNorm ≤ f.bvNorm :=
  let _ : HasSolidNorm Y := hasSolidNorm_of_isOrderUnitSpace e
  supNorm_le_bvNorm f

/-- Variation-modulus monotonicity `f.varModulus ≤ g.varModulus → f.bvNorm ≤ g.bvNorm` when `(Y, e)`
is an absolute order unit space. -/
theorem bvNorm_le_of_varModulus_le_of_isAbsoluteOrderUnitSpace (e : Y)
    [IsAbsoluteOrderUnitSpace Y e] {f g : BV x y hxy Y} (h : f.varModulus ≤ g.varModulus) :
    f.bvNorm ≤ g.bvNorm :=
  let _ : HasSolidNorm Y := hasSolidNorm_of_isOrderUnitSpace e
  bvNorm_le_of_varModulus_le h

/-- Bound `(f.varDotSup g).supNorm ≤ f.bvNorm + g.bvNorm` for `0 ≤ f` and `0 ≤ g` when `(Y, e)` is
an absolute order unit space. -/
theorem supNorm_varDotSup_le_bvNorm_add_of_isAbsoluteOrderUnitSpace (e : Y)
    [IsAbsoluteOrderUnitSpace Y e] {f g : BV x y hxy Y} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    (f.varDotSup g).supNorm ≤ f.bvNorm + g.bvNorm :=
  let _ : HasSolidNorm Y := hasSolidNorm_of_isOrderUnitSpace e
  supNorm_varDotSup_le_bvNorm_add_of_nonneg hf hg

end AbsoluteOrderUnitSpecializations

end BV

end BVNorm

/-! ### Canonical Normed Carrier `BVNormed` and Banach Completeness -/

section BVNormedCarrier

section PrivateContinuityHelpers

private lemma continuous_abs_of_hasSolidNorm {Y : Type*} [NormedAddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [HasSolidNorm Y] : Continuous (fun u : Y ↦ |u|) :=
  Metric.continuous_iff.mpr fun a ε hε ↦
    ⟨ε, hε, fun {b} hb ↦ by
      rw [dist_eq_norm, Abs.abs_eq_abs, Abs.abs_eq_abs]
      exact (HasSolidNorm.solid (abs_abs_sub_abs_le b a)).trans_lt (dist_eq_norm b a ▸ hb)⟩

private lemma tendsto_partition_sum_aux {X : Type*} [PartialOrder X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] :
    ∀ (k : ℕ) {x y : X} (hxy : x ≤ y) (P : Partition x y) (_hk : P.pts.length ≤ k)
      {F : ℕ → Set.Icc x y → Y} {G : Set.Icc x y → Y}
      (_hFG : ∀ z : Set.Icc x y, Tendsto (fun n ↦ F n z) atTop (𝓝 (G z))),
      Tendsto (fun n ↦ P.sum hxy (F n)) atTop (𝓝 (P.sum hxy G)) := by
  intro k
  induction k with
  | zero =>
    intro x y _ P hk
    exact False.elim (P.nonempty (List.length_eq_zero_iff.mp (Nat.le_zero.mp hk)))
  | succ k ih =>
    intro x y hxy P hk F G hFG
    classical
    by_cases hmid : ∃ z ∈ P.pts, z ≠ x ∧ z ≠ y
    · obtain ⟨z, hz, hzx, hzy⟩ := hmid
      have hxz : x ≤ z := (P.mem_Icc_of_mem hz).1
      have hzy_le : z ≤ y := (P.mem_Icc_of_mem hz).2
      let P₁ : Partition x z := P.splitLeftOfMem hz
      let P₂ : Partition z y := P.splitRightOfMem hz
      have hP_eq : P = P₁.append P₂ := P.eq_append_splitOfMem hz
      have hlen₁ : P₁.pts.length ≤ k := by
        have hlt : P₁.pts.toFinset.card < P.pts.toFinset.card := by
          refine Finset.card_lt_card ⟨fun w hw ↦ List.mem_toFinset.mpr
            ((P.mem_splitLeftOfMem_iff hz).mp (List.mem_toFinset.mp hw)).1, fun hsub ↦ ?_⟩
          have hy_in := (P.mem_splitLeftOfMem_iff hz).mp
            (List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr P.y_mem)))
          exact hzy (le_antisymm hzy_le hy_in.2)
        rw [List.toFinset_card_of_nodup P₁.pts_nodup,
          List.toFinset_card_of_nodup P.pts_nodup] at hlt
        omega
      have hlen₂ : P₂.pts.length ≤ k := by
        have hlt : P₂.pts.toFinset.card < P.pts.toFinset.card := by
          refine Finset.card_lt_card ⟨fun w hw ↦ List.mem_toFinset.mpr
            ((P.mem_splitRightOfMem_iff hz).mp (List.mem_toFinset.mp hw)).1, fun hsub ↦ ?_⟩
          have hx_in := (P.mem_splitRightOfMem_iff hz).mp
            (List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr P.x_mem)))
          exact hzx (le_antisymm hx_in.2 hxz)
        rw [List.toFinset_card_of_nodup P₂.pts_nodup,
          List.toFinset_card_of_nodup P.pts_nodup] at hlt
        omega
      have h₁ := ih hxz P₁ hlen₁ (F := fun n ↦ restrictLeft hxz hzy_le (F n))
        (G := restrictLeft hxz hzy_le G) fun w ↦ hFG ⟨w.1, w.2.1, w.2.2.trans hzy_le⟩
      have h₂ := ih hzy_le P₂ hlen₂ (F := fun n ↦ restrictRight hxz hzy_le (F n))
        (G := restrictRight hxz hzy_le G) fun w ↦ hFG ⟨w.1, hxz.trans w.2.1, w.2.2⟩
      have hsum_eq : ∀ H : Set.Icc x y → Y,
          P.sum hxy H = P₁.sum hxz (restrictLeft hxz hzy_le H) +
            P₂.sum hzy_le (restrictRight hxz hzy_le H) := fun H ↦ by
        conv_lhs => rw [hP_eq]
        exact Partition.sum_append hxz hzy_le H P₁ P₂
      simp only [hsum_eq]
      exact h₁.add h₂
    · push Not at hmid
      have hP_triv : P = Partition.trivial hxy := by
        refine Partition.ext_mem fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
        · rw [Partition.mem_trivial_iff]
          by_cases hwx : w = x
          · exact Or.inl hwx
          · exact Or.inr (hmid w hw hwx)
        · rcases (Partition.mem_trivial_iff hxy).mp hw with rfl | rfl
          · exact P.x_mem
          · exact P.y_mem
      rw [hP_triv]
      simp only [Partition.sum_trivial]
      exact (continuous_abs_of_hasSolidNorm.tendsto _).comp
        ((hFG (rightPt hxy)).sub (hFG (leftPt hxy)))

private lemma tendsto_partition_sum {X : Type*} [PartialOrder X] {x y : X} (hxy : x ≤ y)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    (P : Partition x y) {F : ℕ → Set.Icc x y → Y} {G : Set.Icc x y → Y}
    (hFG : ∀ z : Set.Icc x y, Tendsto (fun n ↦ F n z) atTop (𝓝 (G z))) :
    Tendsto (fun n ↦ P.sum hxy (F n)) atTop (𝓝 (P.sum hxy G)) :=
  tendsto_partition_sum_aux P.pts.length hxy P le_rfl hFG

private lemma completeSpace_of_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (φ : E ≃ₗᵢ[ℝ] F) : CompleteSpace E :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hu' : CauchySeq (fun n ↦ φ (u n)) :=
      Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        rw [dist_eq_norm, ← map_sub, φ.norm_map, ← dist_eq_norm]
        exact hN m hm n hn
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hu'
    refine ⟨φ.symm b, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, ← φ.norm_map, map_sub, φ.apply_symm_apply, ← dist_eq_norm]
    exact hN n hn

end PrivateContinuityHelpers

variable {X : Type*} [PartialOrder X]

/-- Canonical ordered normed carrier equipping `BV x y hxy Y` with the variation partial order
$\le_0$ and the bounded-variation norm `BV.bvNorm` ($\|f\|_{\mathcal{BV}} =
\||f(x)| + \mathcal{V}(f)\|$). -/
@[ext]
structure BVNormed (x y : X) (hxy : x ≤ y) (Y : Type*) [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y] where
  /-- Underlying bounded-variation function in `BV x y hxy Y`. -/
  ofBVNorm : BV x y hxy Y

namespace BVNormed

section AlgebraAndOrder

variable {x y : X} {hxy : x ≤ y} {Y : Type*} [AddCommGroup Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- Wrap `f : BV x y hxy Y` into `BVNormed x y hxy Y`. -/
def toBVNorm (f : BV x y hxy Y) : BVNormed x y hxy Y := ⟨f⟩

@[simp] lemma ofBVNorm_toBVNorm (f : BV x y hxy Y) : (toBVNorm f).ofBVNorm = f := rfl
@[simp] lemma toBVNorm_ofBVNorm (f : BVNormed x y hxy Y) : toBVNorm f.ofBVNorm = f := rfl

/-- Pointwise function coercion on `BVNormed x y hxy Y`. -/
instance instFunLike : FunLike (BVNormed x y hxy Y) (Set.Icc x y) Y where
  coe f := f.ofBVNorm
  coe_injective _ _ h := BVNormed.ext (BV.ext h)

@[simp] lemma coe_toBVNorm (f : BV x y hxy Y) :
    ((toBVNorm f : BVNormed x y hxy Y) : Set.Icc x y → Y) = f := rfl
@[simp] lemma toBVNorm_apply (f : BV x y hxy Y) (z : Set.Icc x y) : toBVNorm f z = f z := rfl
@[simp] lemma ofBVNorm_apply (f : BVNormed x y hxy Y) (z : Set.Icc x y) :
    f.ofBVNorm z = f z := rfl

/-- Pointwise additive group structure on `BVNormed x y hxy Y`. -/
instance instAddCommGroup : AddCommGroup (BVNormed x y hxy Y) :=
  let _ : Zero (BVNormed x y hxy Y) := ⟨⟨0⟩⟩
  let _ : Add (BVNormed x y hxy Y) := ⟨fun f g ↦ ⟨f.ofBVNorm + g.ofBVNorm⟩⟩
  let _ : Neg (BVNormed x y hxy Y) := ⟨fun f ↦ ⟨-f.ofBVNorm⟩⟩
  let _ : Sub (BVNormed x y hxy Y) := ⟨fun f g ↦ ⟨f.ofBVNorm - g.ofBVNorm⟩⟩
  let _ : SMul ℕ (BVNormed x y hxy Y) := ⟨fun n f ↦ ⟨n • f.ofBVNorm⟩⟩
  let _ : SMul ℤ (BVNormed x y hxy Y) := ⟨fun n f ↦ ⟨n • f.ofBVNorm⟩⟩
  Function.Injective.addCommGroup ofBVNorm (fun _ _ ↦ BVNormed.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise real vector-space structure on `BVNormed x y hxy Y`. -/
instance instModuleReal : Module ℝ (BVNormed x y hxy Y) :=
  let _ : SMul ℝ (BVNormed x y hxy Y) := ⟨fun α f ↦ ⟨α • f.ofBVNorm⟩⟩
  Function.Injective.module ℝ ⟨⟨ofBVNorm, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ BVNormed.ext)
    fun _ _ ↦ rfl

@[simp] lemma ofBVNorm_zero : (0 : BVNormed x y hxy Y).ofBVNorm = 0 := rfl
@[simp] lemma ofBVNorm_add (f g : BVNormed x y hxy Y) :
    (f + g).ofBVNorm = f.ofBVNorm + g.ofBVNorm := rfl
@[simp] lemma ofBVNorm_neg (f : BVNormed x y hxy Y) : (-f).ofBVNorm = -f.ofBVNorm := rfl
@[simp] lemma ofBVNorm_sub (f g : BVNormed x y hxy Y) :
    (f - g).ofBVNorm = f.ofBVNorm - g.ofBVNorm := rfl
@[simp] lemma ofBVNorm_smul (α : ℝ) (f : BVNormed x y hxy Y) :
    (α • f).ofBVNorm = α • f.ofBVNorm := rfl

@[simp] lemma toBVNorm_zero : toBVNorm (0 : BV x y hxy Y) = 0 := rfl
@[simp] lemma toBVNorm_add (f g : BV x y hxy Y) :
    toBVNorm (f + g) = toBVNorm f + toBVNorm g := rfl
@[simp] lemma toBVNorm_neg (f : BV x y hxy Y) : toBVNorm (-f) = -toBVNorm f := rfl
@[simp] lemma toBVNorm_sub (f g : BV x y hxy Y) :
    toBVNorm (f - g) = toBVNorm f - toBVNorm g := rfl
@[simp] lemma toBVNorm_smul (α : ℝ) (f : BV x y hxy Y) :
    toBVNorm (α • f) = α • toBVNorm f := rfl

@[simp] lemma zero_apply (z : Set.Icc x y) : (0 : BVNormed x y hxy Y) z = 0 := rfl
@[simp] lemma add_apply (f g : BVNormed x y hxy Y) (z : Set.Icc x y) :
    (f + g) z = f z + g z := rfl
@[simp] lemma neg_apply (f : BVNormed x y hxy Y) (z : Set.Icc x y) : (-f) z = -f z := rfl
@[simp] lemma sub_apply (f g : BVNormed x y hxy Y) (z : Set.Icc x y) :
    (f - g) z = f z - g z := rfl
@[simp] lemma smul_apply (α : ℝ) (f : BVNormed x y hxy Y) (z : Set.Icc x y) :
    (α • f) z = α • f z := rfl

/-- Variation partial order $\le_0$ on `BVNormed x y hxy Y`. -/
instance instPartialOrder : PartialOrder (BVNormed x y hxy Y) where
  le f g := f.ofBVNorm.varLe g.ofBVNorm
  le_refl f := BV.varLe_refl f.ofBVNorm
  le_trans _ _ _ h₁₂ h₂₃ := BV.varLe_trans h₁₂ h₂₃
  le_antisymm _ _ h₁₂ h₂₁ := BVNormed.ext (BV.varLe_antisymm h₁₂ h₂₁)

@[simp, grind =]
lemma le_iff_varLe {f g : BVNormed x y hxy Y} :
    f ≤ g ↔ f.ofBVNorm.varLe g.ofBVNorm := Iff.rfl

lemma nonneg_iff_mem_monotoneCone {f : BVNormed x y hxy Y} :
    0 ≤ f ↔ f.ofBVNorm ∈ BV.monotoneCone hxy Y :=
  BV.zero_varLe_iff

/-- Translation-invariant ordered additive group structure on `BVNormed x y hxy Y`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (BVNormed x y hxy Y) where
  add_le_add_left _ _ hfg c := BV.varLe_add_right hfg c.ofBVNorm

/-- Nonnegative real scalar monotonicity on `BVNormed x y hxy Y`. -/
instance instPosSMulMonoReal : PosSMulMono ℝ (BVNormed x y hxy Y) where
  smul_le_smul_of_nonneg_left _ hα _ _ hfg := BV.smul_varLe_smul_of_nonneg hα hfg

end AlgebraAndOrder

section NormedAndComplete

variable {x y : X} {hxy : x ≤ y} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]
  [HasSolidNorm Y]

/-- Additive group norm on `BVNormed x y hxy Y` given by `BV.bvNorm`. -/
noncomputable def bvAddGroupNorm : AddGroupNorm (BVNormed x y hxy Y) where
  toFun f := f.ofBVNorm.bvNorm
  map_zero' := by exact BV.bvNorm_zero
  add_le' f g := by exact f.ofBVNorm.bvNorm_add_le g.ofBVNorm
  neg' f := by exact f.ofBVNorm.bvNorm_neg
  eq_zero_of_map_eq_zero' f hf := by exact BVNormed.ext (BV.bvNorm_eq_zero_iff.mp hf)

/-- Normed additive group structure on `BVNormed x y hxy Y` via `BV.bvNorm`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BVNormed x y hxy Y) :=
  (bvAddGroupNorm (hxy := hxy) (Y := Y)).toNormedAddCommGroup

/-- Definitional unfolding of the norm on `BVNormed x y hxy Y`. -/
lemma norm_def (f : BVNormed x y hxy Y) : ‖f‖ = f.ofBVNorm.bvNorm := rfl

@[simp]
lemma norm_toBVNorm (f : BV x y hxy Y) : ‖toBVNorm f‖ = f.bvNorm := rfl

/-- Normed real vector-space structure on `BVNormed x y hxy Y`. -/
instance instNormedSpace : NormedSpace ℝ (BVNormed x y hxy Y) where
  norm_smul_le α f := by
    rw [norm_def, norm_def, ofBVNorm_smul, Real.norm_eq_abs, f.ofBVNorm.bvNorm_smul]

/-- Pointwise evaluation bound `‖f z‖ ≤ ‖f‖` on `BVNormed x y hxy Y`. -/
theorem norm_apply_le (f : BVNormed x y hxy Y) (z : Set.Icc x y) : ‖f z‖ ≤ ‖f‖ :=
  f.ofBVNorm.norm_apply_le_bvNorm z

/-- Canonical linear isometry equivalence between `BVNormed x y hxy Y` and
`BVVarSupGauge x y hxy Y`. -/
noncomputable def toVarSupGaugeLinearIsometryEquiv :
    BVNormed x y hxy Y ≃ₗᵢ[ℝ] BVVarSupGauge x y hxy Y where
  toFun f := BVVarSupGauge.toVarSupGauge f.ofBVNorm
  invFun g := toBVNorm g.ofVarSupGauge
  left_inv f := by exact toBVNorm_ofBVNorm f
  right_inv g := by exact BVVarSupGauge.toVarSupGauge_ofVarSupGauge g
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  norm_map' f := by exact (BV.bvNorm_eq_varSupGaugeNorm f.ofBVNorm).symm

/-- Continuity of point evaluation `f ↦ f z` on `BVNormed x y hxy Y`. -/
theorem continuous_apply (z : Set.Icc x y) :
    Continuous (fun f : BVNormed x y hxy Y ↦ f z) :=
  Metric.continuous_iff.mpr fun f ε hε ↦
    ⟨ε, hε, fun {g} hg ↦ by
      rw [dist_eq_norm, ← sub_apply]
      exact (norm_apply_le (g - f) z).trans_lt (dist_eq_norm g f ▸ hg)⟩

/-- Equipped with the variation partial order $\le_0$ and the bounded-variation norm
$\|\cdot\|_{\mathcal{BV}}$, `BVNormed x y hxy Y` forms an ordered normed space. -/
instance instIsOrderedNormedSpace : IsOrderedNormedSpace (BVNormed x y hxy Y) where
  isClosed_nonneg := by
    have hY : IsClosed (Set.ofPred fun w : Y ↦ 0 ≤ w) :=
      (IsOrderedNormedSpace.of_hasSolidNorm Y).isClosed_nonneg
    have hEq : (Set.ofPred fun f : BVNormed x y hxy Y ↦ 0 ≤ f) =
        (⋂ z : Set.Icc x y, Set.ofPred fun f : BVNormed x y hxy Y ↦ 0 ≤ f z) ∩
          (⋂ z₁ : Set.Icc x y, ⋂ z₂ : Set.Icc x y, ⋂ _ : z₁ ≤ z₂,
            Set.ofPred fun f : BVNormed x y hxy Y ↦ 0 ≤ f z₂ - f z₁) := by
      ext f
      simp only [Set.mem_ofPred_eq, nonneg_iff_mem_monotoneCone, BV.mem_monotoneCone_iff,
        BV.le_iff_apply, BV.zero_apply, Monotone, Set.mem_inter_iff, Set.mem_iInter,
        ofBVNorm_apply, sub_nonneg]
    rw [hEq]
    refine IsClosed.inter
      (isClosed_iInter fun z ↦ hY.preimage (continuous_apply z))
      (isClosed_iInter fun z₁ ↦ isClosed_iInter fun z₂ ↦ isClosed_iInter fun _ ↦
        hY.preimage ((continuous_apply z₂).sub (continuous_apply z₁)))
  norm_mono_of_nonneg f g hf hfg := by
    have hg : 0 ≤ g := hf.trans hfg
    rw [norm_def, norm_def,
      BV.bvNorm_eq_supNorm_of_mem_monotoneCone (nonneg_iff_mem_monotoneCone.mp hf),
      BV.bvNorm_eq_supNorm_of_mem_monotoneCone (nonneg_iff_mem_monotoneCone.mp hg)]
    exact BV.supNorm_mono_of_nonneg (nonneg_iff_mem_monotoneCone.mp hf).1 (BV.le_of_varLe hfg)

/-- Banach completeness of $(\mathcal{BV}[x, y], \|\cdot\|_{\mathcal{BV}})$: when `(Y, e)` is a
Dedekind-complete vector lattice and order unit space, `BVNormed x y hxy Y` is norm-complete. -/
theorem completeSpace_of_isOrderUnitSpace (e : Y) [IsOrderUnitSpace Y e] :
    CompleteSpace (BVNormed x y hxy Y) := by
  let _ : CompleteSpace Y := completeSpace_of_isDedekindComplete_isOrderUnitSpace (e := e)
  have he0 : 0 ≤ e := IsOrderUnitSpace.orderUnit_nonneg e
  have hclosed_le : ∀ c : Y, IsClosed (Set.ofPred fun w : Y ↦ w ≤ c) := fun c ↦ by
    have hEq : (Set.ofPred fun w : Y ↦ w ≤ c) =
        (fun w : Y ↦ c - w) ⁻¹' (Set.ofPred fun w : Y ↦ 0 ≤ w) := by
      ext w; simp [sub_nonneg]
    rw [hEq]
    exact (isClosed_nonneg_of_isOrderUnitSpace e).preimage (continuous_const.sub continuous_id)
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ z : Set.Icc x y, CauchySeq (fun n ↦ u n z) := fun z ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, ← sub_apply]
      exact (norm_apply_le (u m - u n) z).trans_lt (dist_eq_norm (u m) (u n) ▸ hN m hm n hn)
  have hex : ∀ z : Set.Icc x y, ∃ w : Y, Tendsto (fun n ↦ u n z) atTop (𝓝 w) :=
    fun z ↦ cauchySeq_tendsto_of_complete (hpt z)
  let fLim : Set.Icc x y → Y := fun z ↦ (hex z).choose
  have hfLim_tendsto : ∀ z : Set.Icc x y, Tendsto (fun n ↦ u n z) atTop (𝓝 (fLim z)) :=
    fun z ↦ (hex z).choose_spec
  have htail_bound : ∀ {δ : ℝ}, 0 < δ → ∃ N : ℕ, ∀ m ≥ N, ∀ P : Partition x y,
      |fLim (leftPt hxy) - u m (leftPt hxy)| +
        P.sum hxy (fLim - ((u m).ofBVNorm : Set.Icc x y → Y)) ≤ δ • e := by
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu δ hδ
    refine ⟨N, fun m hm P ↦ ?_⟩
    have htend : Tendsto
        (fun n ↦ |u n (leftPt hxy) - u m (leftPt hxy)| +
          P.sum hxy (((u n).ofBVNorm - (u m).ofBVNorm : BV x y hxy Y) : Set.Icc x y → Y))
        atTop
        (𝓝 (|fLim (leftPt hxy) - u m (leftPt hxy)| +
          P.sum hxy (fLim - ((u m).ofBVNorm : Set.Icc x y → Y)))) := by
      refine Tendsto.add ?_ ?_
      · exact (continuous_abs_of_hasSolidNorm.tendsto _).comp
          ((hfLim_tendsto (leftPt hxy)).sub tendsto_const_nhds)
      · exact tendsto_partition_sum hxy P fun z ↦ (hfLim_tendsto z).sub tendsto_const_nhds
    refine (hclosed_le (δ • e)).mem_of_tendsto htend
      (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hnm : ‖u n - u m‖ ≤ δ := (dist_eq_norm (u n) (u m) ▸ hN n hn m hm).le
    have hsum_le : |u n (leftPt hxy) - u m (leftPt hxy)| +
          P.sum hxy (((u n).ofBVNorm - (u m).ofBVNorm : BV x y hxy Y) : Set.Icc x y → Y) ≤
        |(u n - u m).ofBVNorm (leftPt hxy)| + (u n - u m).ofBVNorm.totalVar := by
      have hl : u n (leftPt hxy) - u m (leftPt hxy) = (u n - u m).ofBVNorm (leftPt hxy) := rfl
      rw [hl]
      exact add_le_add le_rfl (((u n - u m).ofBVNorm).isBV.sum_le_totalVar P)
    exact hsum_le.trans
      ((le_norm_smul_orderUnit e _).trans (smul_le_smul_of_nonneg_right hnm he0))
  obtain ⟨N₁, hN₁⟩ := htail_bound zero_lt_one
  have hd_bv : IsBV hxy (fLim - ((u N₁).ofBVNorm : Set.Icc x y → Y)) :=
    isBV_of_forall_sum_le (b := (1 : ℝ) • e) fun P ↦
      (le_add_of_nonneg_left (by rw [Abs.abs_eq_abs]; exact abs_nonneg _)).trans
        (hN₁ N₁ le_rfl P)
  have hfLim_bv : IsBV hxy fLim := by
    have hEq : fLim =
        (fLim - ((u N₁).ofBVNorm : Set.Icc x y → Y)) + ((u N₁).ofBVNorm : Set.Icc x y → Y) := by
      ext z; simp
    rw [hEq]
    exact hd_bv.add (u N₁).ofBVNorm.isBV
  let L : BVNormed x y hxy Y := toBVNorm ⟨fLim, hfLim_bv⟩
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := htail_bound hε2
  refine ⟨N, fun m hm ↦ ?_⟩
  let d : BV x y hxy Y := (L - u m).ofBVNorm
  have hd_tot : |d (leftPt hxy)| + d.totalVar ≤ (ε / 2) • e := by
    refine le_sub_iff_add_le'.mp (d.isBV.totalVar_le fun P ↦ le_sub_iff_add_le'.mpr ?_)
    exact hN m hm P
  have hd_nonneg : 0 ≤ |d (leftPt hxy)| + d.totalVar :=
    add_nonneg (by rw [Abs.abs_eq_abs]; exact abs_nonneg _) d.totalVar_nonneg
  have hnorm_le : ‖L - u m‖ ≤ ε / 2 :=
    (norm_le_iff_of_isOrderUnitSpace e hε2.le).mpr
      ⟨add_nonneg (smul_nonneg hε2.le he0) hd_nonneg, sub_nonneg.mpr hd_tot⟩
  rw [dist_comm, dist_eq_norm]
  linarith

/-- Banach completeness of `BVNormed x y hxy Y` when `(Y, e)` is a Dedekind-complete absolute order
unit vector lattice. -/
theorem completeSpace (e : Y) [IsAbsoluteOrderUnitSpace Y e] :
    CompleteSpace (BVNormed x y hxy Y) :=
  completeSpace_of_isOrderUnitSpace e

private theorem completeSpace_varSupGauge_aux (e : Y) [IsOrderUnitSpace Y e] :
    CompleteSpace (BVVarSupGauge x y hxy Y) :=
  let _ : CompleteSpace (BVNormed x y hxy Y) := completeSpace_of_isOrderUnitSpace e
  completeSpace_of_linearIsometryEquiv
    (toVarSupGaugeLinearIsometryEquiv (hxy := hxy) (Y := Y)).symm

end NormedAndComplete

section ConcreteCompleteInstances

variable {x y : X} {hxy : x ≤ y}

/-- Automatic Banach completeness of `BVNormed x y hxy ℝ`. -/
instance instCompleteSpaceReal : CompleteSpace (BVNormed x y hxy ℝ) :=
  completeSpace (1 : ℝ)

/-- Automatic Banach completeness of `BVNormed x y hxy (ι → ℝ)` on finite index types `ι`. -/
instance instCompleteSpacePi {ι : Type*} [Fintype ι] :
    CompleteSpace (BVNormed x y hxy (ι → ℝ)) :=
  completeSpace (1 : ι → ℝ)

end ConcreteCompleteInstances

end BVNormed

/-- Every `BV.bvNorm`-Cauchy sequence in `BV x y hxy Y` converges in `BV.bvNorm` when `(Y, e)` is a
Dedekind-complete absolute order unit vector lattice. -/
theorem BV.exists_tendsto_bvNorm_of_isAbsoluteOrderUnitSpace
    {x y : X} {hxy : x ≤ y} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]
    (e : Y) [IsAbsoluteOrderUnitSpace Y e] {u : ℕ → BV x y hxy Y}
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (u m - u n).bvNorm < ε) :
    ∃ f : BV x y hxy Y, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, (u n - f).bvNorm < ε := by
  let _ : HasSolidNorm Y := hasSolidNorm_of_isOrderUnitSpace e
  let _ : CompleteSpace (BVNormed x y hxy Y) := BVNormed.completeSpace e
  have hcs : CauchySeq (fun n ↦ BVNormed.toBVNorm (u n)) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn ↦
        by simpa [dist_eq_norm, BVNormed.norm_def] using hN m hm n hn⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨L.ofBVNorm, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL ε hε
  exact ⟨N, fun n hn ↦ by simpa [dist_eq_norm, BVNormed.norm_def] using hN n hn⟩

/-- Banach completeness of `BVVarSupGauge x y hxy Y` when `(Y, e)` is a Dedekind-complete absolute
order unit vector lattice. -/
theorem BVVarSupGauge.completeSpace {x y : X} {hxy : x ≤ y}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y] [IsOrderedAddMonoid Y]
    [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y] [HasSolidNorm Y] (e : Y)
    [IsAbsoluteOrderUnitSpace Y e] :
    CompleteSpace (BVVarSupGauge x y hxy Y) :=
  BVNormed.completeSpace_varSupGauge_aux e

end BVNormedCarrier

/-! ### Infimum Variation-Gauge Norm `BV.varBVGaugeNorm` and Carrier `BVVarBVGauge` -/

section VarBVGaugeNorm

variable {X : Type*} [PartialOrder X] {x y : X} {hxy : x ≤ y}

namespace BV

section GaugeDefs

variable {Y : Type*} [NormedAddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- Variation-gauge set
$\{\|g\|_{\mathcal{BV}} \mid g \in \mathcal{BV}_0^+,\, g + f \in \mathcal{BV}_0^+,\,
g - f \in \mathcal{BV}_0^+\}$ associated to `f : BV x y hxy Y`. -/
def varBVGaugeSet (f : BV x y hxy Y) : Set ℝ :=
  Set.ofPred fun r : ℝ ↦ ∃ g ∈ monotoneCone hxy Y,
    g + f ∈ monotoneCone hxy Y ∧ g - f ∈ monotoneCone hxy Y ∧ r = g.bvNorm

/-- Definitional unfolding of `BV.varBVGaugeSet`. -/
lemma varBVGaugeSet_def (f : BV x y hxy Y) :
    f.varBVGaugeSet = Set.ofPred fun r : ℝ ↦ ∃ g ∈ monotoneCone hxy Y,
      g + f ∈ monotoneCone hxy Y ∧ g - f ∈ monotoneCone hxy Y ∧ r = g.bvNorm := rfl

@[simp, grind =]
lemma mem_varBVGaugeSet_iff {f : BV x y hxy Y} {r : ℝ} :
    r ∈ f.varBVGaugeSet ↔ ∃ g ∈ monotoneCone hxy Y,
      g + f ∈ monotoneCone hxy Y ∧ g - f ∈ monotoneCone hxy Y ∧ r = g.bvNorm := Iff.rfl

/-- Infimum variation-gauge norm
$\|f\| := \inf_{g \in \mathcal{BV}_0^+} \{\|g\|_{\mathcal{BV}} \mid g \pm f \in
\mathcal{BV}_0^+\}$. -/
noncomputable def varBVGaugeNorm (f : BV x y hxy Y) : ℝ :=
  sInf f.varBVGaugeSet

/-- Definitional unfolding of `BV.varBVGaugeNorm`. -/
lemma varBVGaugeNorm_def (f : BV x y hxy Y) :
    f.varBVGaugeNorm = sInf f.varBVGaugeSet := rfl

/-- Lower-bound guard: `f.varBVGaugeSet` is bounded below by `0`. -/
theorem bddBelow_varBVGaugeSet (f : BV x y hxy Y) : BddBelow f.varBVGaugeSet :=
  ⟨0, by rintro _ ⟨g, _, _, _, rfl⟩; exact g.bvNorm_nonneg⟩

/-- `f.bvNorm` belongs to `f.varBVGaugeSet` (witnessed at `g = f.varModulus`). -/
theorem bvNorm_mem_varBVGaugeSet (f : BV x y hxy Y) :
    f.bvNorm ∈ f.varBVGaugeSet :=
  ⟨f.varModulus, f.varModulus_mem_monotoneCone, f.varModulus_add_self_mem_monotoneCone,
   f.varModulus_sub_self_mem_monotoneCone, f.bvNorm_varModulus.symm⟩

/-- Nonemptiness of `BV.varBVGaugeSet`. -/
theorem nonempty_varBVGaugeSet (f : BV x y hxy Y) : f.varBVGaugeSet.Nonempty :=
  ⟨f.bvNorm, f.bvNorm_mem_varBVGaugeSet⟩

end GaugeDefs

section SolidVarBVGaugeAPI

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]
  [HasSolidNorm Y]

/-- Set-level equality `f.varBVGaugeSet = f.varSupGaugeSet` (since `g.bvNorm = g.supNorm` on
$\mathcal{BV}_0^+$). -/
theorem varBVGaugeSet_eq_varSupGaugeSet (f : BV x y hxy Y) :
    f.varBVGaugeSet = f.varSupGaugeSet := by
  ext r
  simp only [mem_varBVGaugeSet_iff, mem_varSupGaugeSet_iff]
  exact ⟨fun ⟨g, hg, hadd, hsub, hr⟩ ↦
      ⟨g, hg, hadd, hsub, hr.trans (bvNorm_eq_supNorm_of_mem_monotoneCone hg)⟩,
    fun ⟨g, hg, hadd, hsub, hr⟩ ↦
      ⟨g, hg, hadd, hsub, hr.trans (bvNorm_eq_supNorm_of_mem_monotoneCone hg).symm⟩⟩

/-- Exact coincidence of the infimum variation-gauge norm with `BV.bvNorm`:
$\inf_{g \in \mathcal{BV}_0^+, g \pm f \in \mathcal{BV}_0^+} \|g\|_{\mathcal{BV}} =
\|f\|_{\mathcal{BV}}$. -/
theorem varBVGaugeNorm_eq_bvNorm (f : BV x y hxy Y) :
    f.varBVGaugeNorm = f.bvNorm :=
  le_antisymm
    (csInf_le f.bddBelow_varBVGaugeSet f.bvNorm_mem_varBVGaugeSet)
    (le_csInf f.nonempty_varBVGaugeSet <| by
      rintro _ ⟨g, hg, hadd, hsub, rfl⟩
      refine bvNorm_le_of_varModulus_le ?_
      rw [varModulus_eq_self_of_mem_monotoneCone hg]
      exact varModulus_le_of_mem_monotoneCone_add_sub hg hadd hsub)

/-- Coincidence of `BV.varBVGaugeNorm` with `BV.varSupGaugeNorm`. -/
theorem varBVGaugeNorm_eq_varSupGaugeNorm (f : BV x y hxy Y) :
    f.varBVGaugeNorm = f.varSupGaugeNorm := by
  rw [f.varBVGaugeNorm_eq_bvNorm, f.bvNorm_eq_varSupGaugeNorm]

@[simp]
theorem varBVGaugeNorm_zero : (0 : BV x y hxy Y).varBVGaugeNorm = 0 := by
  rw [varBVGaugeNorm_eq_bvNorm, bvNorm_zero]

@[simp]
theorem varBVGaugeNorm_neg (f : BV x y hxy Y) :
    (-f).varBVGaugeNorm = f.varBVGaugeNorm := by
  rw [varBVGaugeNorm_eq_bvNorm, bvNorm_neg, ← varBVGaugeNorm_eq_bvNorm]

/-- Absolute scalar homogeneity of `BV.varBVGaugeNorm`. -/
theorem varBVGaugeNorm_smul (α : ℝ) (f : BV x y hxy Y) :
    (α • f).varBVGaugeNorm = _root_.abs α * f.varBVGaugeNorm := by
  rw [varBVGaugeNorm_eq_bvNorm, bvNorm_smul, ← varBVGaugeNorm_eq_bvNorm]

/-- Triangle inequality for `BV.varBVGaugeNorm`. -/
theorem varBVGaugeNorm_add_le (f g : BV x y hxy Y) :
    (f + g).varBVGaugeNorm ≤ f.varBVGaugeNorm + g.varBVGaugeNorm := by
  rw [varBVGaugeNorm_eq_bvNorm, varBVGaugeNorm_eq_bvNorm, varBVGaugeNorm_eq_bvNorm]
  exact f.bvNorm_add_le g

/-- Positive definiteness `f.varBVGaugeNorm = 0 ↔ f = 0`. -/
@[simp]
theorem varBVGaugeNorm_eq_zero_iff {f : BV x y hxy Y} :
    f.varBVGaugeNorm = 0 ↔ f = 0 := by
  rw [varBVGaugeNorm_eq_bvNorm, bvNorm_eq_zero_iff]

end SolidVarBVGaugeAPI

end BV

/-! ### Canonical Normed Carrier `BVVarBVGauge` Equipped with $\le_0$ and `varBVGaugeNorm` -/

/-- Canonical ordered normed carrier equipping `BV x y hxy Y` with the variation partial order
$\le_0$ and the infimum variation-gauge norm `BV.varBVGaugeNorm`. -/
@[ext]
structure BVVarBVGauge (x y : X) (hxy : x ≤ y) (Y : Type*) [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y] where
  /-- Underlying bounded-variation function in `BV x y hxy Y`. -/
  ofVarBVGauge : BV x y hxy Y

namespace BVVarBVGauge

section AlgebraAndOrder

variable {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- Wrap `f : BV x y hxy Y` into `BVVarBVGauge x y hxy Y`. -/
def toVarBVGauge (f : BV x y hxy Y) : BVVarBVGauge x y hxy Y := ⟨f⟩

@[simp] lemma ofVarBVGauge_toVarBVGauge (f : BV x y hxy Y) :
    (toVarBVGauge f).ofVarBVGauge = f := rfl
@[simp] lemma toVarBVGauge_ofVarBVGauge (f : BVVarBVGauge x y hxy Y) :
    toVarBVGauge f.ofVarBVGauge = f := rfl

/-- Pointwise function coercion on `BVVarBVGauge x y hxy Y`. -/
instance instFunLike : FunLike (BVVarBVGauge x y hxy Y) (Set.Icc x y) Y where
  coe f := f.ofVarBVGauge
  coe_injective _ _ h := BVVarBVGauge.ext (BV.ext h)

@[simp] lemma coe_toVarBVGauge (f : BV x y hxy Y) :
    ((toVarBVGauge f : BVVarBVGauge x y hxy Y) : Set.Icc x y → Y) = f := rfl
@[simp] lemma toVarBVGauge_apply (f : BV x y hxy Y) (z : Set.Icc x y) :
    toVarBVGauge f z = f z := rfl
@[simp] lemma ofVarBVGauge_apply (f : BVVarBVGauge x y hxy Y) (z : Set.Icc x y) :
    f.ofVarBVGauge z = f z := rfl

/-- Pointwise additive group structure on `BVVarBVGauge x y hxy Y`. -/
instance instAddCommGroup : AddCommGroup (BVVarBVGauge x y hxy Y) :=
  let _ : Zero (BVVarBVGauge x y hxy Y) := ⟨⟨0⟩⟩
  let _ : Add (BVVarBVGauge x y hxy Y) := ⟨fun f g ↦ ⟨f.ofVarBVGauge + g.ofVarBVGauge⟩⟩
  let _ : Neg (BVVarBVGauge x y hxy Y) := ⟨fun f ↦ ⟨-f.ofVarBVGauge⟩⟩
  let _ : Sub (BVVarBVGauge x y hxy Y) := ⟨fun f g ↦ ⟨f.ofVarBVGauge - g.ofVarBVGauge⟩⟩
  let _ : SMul ℕ (BVVarBVGauge x y hxy Y) := ⟨fun n f ↦ ⟨n • f.ofVarBVGauge⟩⟩
  let _ : SMul ℤ (BVVarBVGauge x y hxy Y) := ⟨fun n f ↦ ⟨n • f.ofVarBVGauge⟩⟩
  Function.Injective.addCommGroup ofVarBVGauge (fun _ _ ↦ BVVarBVGauge.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise real vector-space structure on `BVVarBVGauge x y hxy Y`. -/
instance instModuleReal : Module ℝ (BVVarBVGauge x y hxy Y) :=
  let _ : SMul ℝ (BVVarBVGauge x y hxy Y) := ⟨fun α f ↦ ⟨α • f.ofVarBVGauge⟩⟩
  Function.Injective.module ℝ ⟨⟨ofVarBVGauge, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ BVVarBVGauge.ext)
    fun _ _ ↦ rfl

@[simp] lemma ofVarBVGauge_zero : (0 : BVVarBVGauge x y hxy Y).ofVarBVGauge = 0 := rfl
@[simp] lemma ofVarBVGauge_add (f g : BVVarBVGauge x y hxy Y) :
    (f + g).ofVarBVGauge = f.ofVarBVGauge + g.ofVarBVGauge := rfl
@[simp] lemma ofVarBVGauge_neg (f : BVVarBVGauge x y hxy Y) :
    (-f).ofVarBVGauge = -f.ofVarBVGauge := rfl
@[simp] lemma ofVarBVGauge_sub (f g : BVVarBVGauge x y hxy Y) :
    (f - g).ofVarBVGauge = f.ofVarBVGauge - g.ofVarBVGauge := rfl
@[simp] lemma ofVarBVGauge_smul (α : ℝ) (f : BVVarBVGauge x y hxy Y) :
    (α • f).ofVarBVGauge = α • f.ofVarBVGauge := rfl

@[simp] lemma toVarBVGauge_zero : toVarBVGauge (0 : BV x y hxy Y) = 0 := rfl
@[simp] lemma toVarBVGauge_add (f g : BV x y hxy Y) :
    toVarBVGauge (f + g) = toVarBVGauge f + toVarBVGauge g := rfl
@[simp] lemma toVarBVGauge_neg (f : BV x y hxy Y) :
    toVarBVGauge (-f) = -toVarBVGauge f := rfl
@[simp] lemma toVarBVGauge_sub (f g : BV x y hxy Y) :
    toVarBVGauge (f - g) = toVarBVGauge f - toVarBVGauge g := rfl
@[simp] lemma toVarBVGauge_smul (α : ℝ) (f : BV x y hxy Y) :
    toVarBVGauge (α • f) = α • toVarBVGauge f := rfl

@[simp] lemma zero_apply (z : Set.Icc x y) : (0 : BVVarBVGauge x y hxy Y) z = 0 := rfl
@[simp] lemma add_apply (f g : BVVarBVGauge x y hxy Y) (z : Set.Icc x y) :
    (f + g) z = f z + g z := rfl
@[simp] lemma neg_apply (f : BVVarBVGauge x y hxy Y) (z : Set.Icc x y) : (-f) z = -f z := rfl
@[simp] lemma sub_apply (f g : BVVarBVGauge x y hxy Y) (z : Set.Icc x y) :
    (f - g) z = f z - g z := rfl
@[simp] lemma smul_apply (α : ℝ) (f : BVVarBVGauge x y hxy Y) (z : Set.Icc x y) :
    (α • f) z = α • f z := rfl

/-- Variation partial order $\le_0$ on `BVVarBVGauge x y hxy Y`. -/
instance instPartialOrder : PartialOrder (BVVarBVGauge x y hxy Y) where
  le f g := f.ofVarBVGauge.varLe g.ofVarBVGauge
  le_refl f := BV.varLe_refl f.ofVarBVGauge
  le_trans _ _ _ h₁₂ h₂₃ := BV.varLe_trans h₁₂ h₂₃
  le_antisymm _ _ h₁₂ h₂₁ := BVVarBVGauge.ext (BV.varLe_antisymm h₁₂ h₂₁)

@[simp, grind =]
lemma le_iff_varLe {f g : BVVarBVGauge x y hxy Y} :
    f ≤ g ↔ f.ofVarBVGauge.varLe g.ofVarBVGauge := Iff.rfl

lemma nonneg_iff_mem_monotoneCone {f : BVVarBVGauge x y hxy Y} :
    0 ≤ f ↔ f.ofVarBVGauge ∈ BV.monotoneCone hxy Y :=
  BV.zero_varLe_iff

/-- Translation-invariant ordered additive group structure on `BVVarBVGauge x y hxy Y`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (BVVarBVGauge x y hxy Y) where
  add_le_add_left _ _ hfg c := BV.varLe_add_right hfg c.ofVarBVGauge

/-- Nonnegative real scalar monotonicity on `BVVarBVGauge x y hxy Y`. -/
instance instPosSMulMonoReal : PosSMulMono ℝ (BVVarBVGauge x y hxy Y) where
  smul_le_smul_of_nonneg_left _ hα _ _ hfg := BV.smul_varLe_smul_of_nonneg hα hfg

end AlgebraAndOrder

section NormedAndOrdered

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]
  [HasSolidNorm Y]

/-- Additive group norm on `BVVarBVGauge x y hxy Y` given by `BV.varBVGaugeNorm`. -/
noncomputable def varBVGaugeAddGroupNorm : AddGroupNorm (BVVarBVGauge x y hxy Y) where
  toFun f := f.ofVarBVGauge.varBVGaugeNorm
  map_zero' := by exact BV.varBVGaugeNorm_zero
  add_le' f g := by exact f.ofVarBVGauge.varBVGaugeNorm_add_le g.ofVarBVGauge
  neg' f := by exact f.ofVarBVGauge.varBVGaugeNorm_neg
  eq_zero_of_map_eq_zero' f hf := by
    exact BVVarBVGauge.ext (BV.varBVGaugeNorm_eq_zero_iff.mp hf)

/-- Normed additive group structure on `BVVarBVGauge x y hxy Y` via `BV.varBVGaugeNorm`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BVVarBVGauge x y hxy Y) :=
  (varBVGaugeAddGroupNorm (hxy := hxy) (Y := Y)).toNormedAddCommGroup

/-- Definitional unfolding of the norm on `BVVarBVGauge x y hxy Y`. -/
lemma norm_def (f : BVVarBVGauge x y hxy Y) : ‖f‖ = f.ofVarBVGauge.varBVGaugeNorm := rfl

@[simp]
lemma norm_toVarBVGauge (f : BV x y hxy Y) : ‖toVarBVGauge f‖ = f.varBVGaugeNorm := rfl

/-- Normed real vector-space structure on `BVVarBVGauge x y hxy Y`. -/
instance instNormedSpace : NormedSpace ℝ (BVVarBVGauge x y hxy Y) where
  norm_smul_le α f := by
    rw [norm_def, norm_def, ofVarBVGauge_smul, Real.norm_eq_abs,
      f.ofVarBVGauge.varBVGaugeNorm_smul]

/-- Canonical linear isometry equivalence between `BVVarBVGauge x y hxy Y` and
`BVNormed x y hxy Y`. -/
noncomputable def toBVNormedLinearIsometryEquiv :
    BVVarBVGauge x y hxy Y ≃ₗᵢ[ℝ] BVNormed x y hxy Y where
  toFun f := BVNormed.toBVNorm f.ofVarBVGauge
  invFun g := toVarBVGauge g.ofBVNorm
  left_inv f := by exact toVarBVGauge_ofVarBVGauge f
  right_inv g := by exact BVNormed.toBVNorm_ofBVNorm g
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  norm_map' f := by exact (BV.varBVGaugeNorm_eq_bvNorm f.ofVarBVGauge).symm

/-- Continuity of point evaluation `f ↦ f z` on `BVVarBVGauge x y hxy Y`. -/
theorem continuous_apply (z : Set.Icc x y) :
    Continuous (fun f : BVVarBVGauge x y hxy Y ↦ f z) := by
  have hEq : (fun f : BVVarBVGauge x y hxy Y ↦ f z) =
      (fun g : BVNormed x y hxy Y ↦ g z) ∘
        (toBVNormedLinearIsometryEquiv (hxy := hxy) (Y := Y)) := rfl
  rw [hEq]
  exact (BVNormed.continuous_apply z).comp (toBVNormedLinearIsometryEquiv.continuous)

/-- Equipped with the variation partial order $\le_0$ and the infimum variation-gauge norm
`BV.varBVGaugeNorm`, `BVVarBVGauge x y hxy Y` forms an ordered normed space. -/
instance instIsOrderedNormedSpace : IsOrderedNormedSpace (BVVarBVGauge x y hxy Y) where
  isClosed_nonneg := by
    let φ := toBVNormedLinearIsometryEquiv (hxy := hxy) (Y := Y)
    have hEq : (Set.ofPred fun f : BVVarBVGauge x y hxy Y ↦ 0 ≤ f) =
        φ ⁻¹' (Set.ofPred fun g : BVNormed x y hxy Y ↦ 0 ≤ g) :=
      rfl
    rw [hEq]
    exact IsOrderedNormedSpace.isClosed_nonneg.preimage φ.continuous
  norm_mono_of_nonneg f g hf hfg := by
    let φ := toBVNormedLinearIsometryEquiv (hxy := hxy) (Y := Y)
    rw [← φ.norm_map f, ← φ.norm_map g]
    exact IsOrderedNormedSpace.norm_mono_of_nonneg (X := BVNormed x y hxy Y) hf hfg

/-- Banach completeness of `BVVarBVGauge x y hxy Y` when `(Y, e)` is a Dedekind-complete order unit
vector lattice. -/
theorem completeSpace_of_isOrderUnitSpace (e : Y) [IsOrderUnitSpace Y e] :
    CompleteSpace (BVVarBVGauge x y hxy Y) :=
  let _ : CompleteSpace (BVNormed x y hxy Y) := BVNormed.completeSpace_of_isOrderUnitSpace e
  completeSpace_of_linearIsometryEquiv (toBVNormedLinearIsometryEquiv (hxy := hxy) (Y := Y))

/-- Banach completeness of `BVVarBVGauge x y hxy Y` when `(Y, e)` is a Dedekind-complete absolute
order unit vector lattice. -/
theorem completeSpace (e : Y) [IsAbsoluteOrderUnitSpace Y e] :
    CompleteSpace (BVVarBVGauge x y hxy Y) :=
  completeSpace_of_isOrderUnitSpace e

end NormedAndOrdered

section ConcreteCompleteInstances

/-- Automatic Banach completeness of `BVVarBVGauge x y hxy ℝ`. -/
instance instCompleteSpaceReal : CompleteSpace (BVVarBVGauge x y hxy ℝ) :=
  completeSpace (1 : ℝ)

/-- Automatic Banach completeness of `BVVarBVGauge x y hxy (ι → ℝ)` on finite index types `ι`. -/
instance instCompleteSpacePi {ι : Type*} [Fintype ι] :
    CompleteSpace (BVVarBVGauge x y hxy (ι → ℝ)) :=
  completeSpace (1 : ι → ℝ)

end ConcreteCompleteInstances

end BVVarBVGauge

end VarBVGaugeNorm

/-! ### Concrete Intended-Domain Joint Non-Vacuity Witness on $[0, 1]$ with Codomain $\mathbb{R}^2$
-/

section IntendedDomainNonVacuity

private def pairVec (a b : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i.1 = 0 then a else b

private lemma pairVec_zero (a b : ℝ) : pairVec a b 0 = a := rfl
private lemma pairVec_one (a b : ℝ) : pairVec a b 1 = b := rfl

private noncomputable def witnessBV : BV (0 : ℝ) 1 zero_le_one (Fin 2 → ℝ) :=
  let m₁ : Set.Icc (0 : ℝ) 1 → (Fin 2 → ℝ) :=
    fun t ↦ pairVec (min t.1 (1 / 2)) (t.1 - 1 / 2)
  let m₂ : Set.Icc (0 : ℝ) 1 → (Fin 2 → ℝ) :=
    fun t ↦ pairVec (max (t.1 - 1 / 2) 0) 0
  have hm₁ : Monotone m₁ := fun a b hab i ↦ by
    have hab' : a.1 ≤ b.1 := hab
    dsimp [m₁, pairVec]
    split_ifs
    · exact min_le_min_right (1 / 2) hab'
    · linarith
  have hm₂ : Monotone m₂ := fun a b hab i ↦ by
    have hab' : a.1 ≤ b.1 := hab
    dsimp [m₂, pairVec]
    split_ifs
    · exact max_le_max_right 0 (by linarith)
    · exact le_rfl
  BV.ofMonotone zero_le_one hm₁ - BV.ofMonotone zero_le_one hm₂

private lemma witnessBV_apply (t : Set.Icc (0 : ℝ) 1) :
    witnessBV t = pairVec (min t.1 (1 / 2) - max (t.1 - 1 / 2) 0) (t.1 - 1 / 2) := by
  ext i
  change pairVec (min t.1 (1 / 2)) (t.1 - 1 / 2) i - pairVec (max (t.1 - 1 / 2) 0) 0 i =
    pairVec (min t.1 (1 / 2) - max (t.1 - 1 / 2) 0) (t.1 - 1 / 2) i
  dsimp [pairVec]
  split_ifs <;> ring

/-- Joint intended-domain non-vacuity witness on $[0, 1] \subseteq \mathbb{R}$ taking values in the
2-dimensional Dedekind-complete $AM$-space and absolute order unit space `Fin 2 → ℝ` with order
unit `1`: `BVNormed (0 : ℝ) 1 zero_le_one (Fin 2 → ℝ)` is simultaneously a Banach space and an
ordered normed space under $\le_0$, and admits a concrete non-monotone, sign-changing function `f`
satisfying `0 < f.supNorm < f.bvNorm` with coinciding supremum-gauge and variation-gauge norms. -/
theorem intended_domain_joint_nonvacuity :
    IsAbsoluteOrderUnitSpace (Fin 2 → ℝ) (1 : Fin 2 → ℝ) ∧
      VectorLattice.IsDedekindComplete (Fin 2 → ℝ) ∧
      IsAMSpace (Fin 2 → ℝ) ∧
      CompleteSpace (BVNormed (0 : ℝ) 1 zero_le_one (Fin 2 → ℝ)) ∧
      IsOrderedNormedSpace (BVNormed (0 : ℝ) 1 zero_le_one (Fin 2 → ℝ)) ∧
      ∃ f : BV (0 : ℝ) 1 zero_le_one (Fin 2 → ℝ),
        ¬ Monotone f ∧
        ¬ (0 ≤ f) ∧
        0 < f.supNorm ∧
        f.supNorm < f.bvNorm ∧
        f.varSupGaugeNorm = f.bvNorm ∧
        f.varBVGaugeNorm = f.bvNorm := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    witnessBV, ?_, ?_, ?_, ?_, (witnessBV.bvNorm_eq_varSupGaugeNorm).symm,
    witnessBV.varBVGaugeNorm_eq_bvNorm⟩
  · intro hmono
    let mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    have hle : mid ≤ rightPt zero_le_one := by change (1 / 2 : ℝ) ≤ 1; norm_num
    have h0 := hmono hle 0
    rw [witnessBV_apply, witnessBV_apply, pairVec_zero, pairVec_zero] at h0
    change min (1 / 2 : ℝ) (1 / 2) - max (1 / 2 - 1 / 2) 0 ≤
      min (1 : ℝ) (1 / 2) - max (1 - 1 / 2) 0 at h0
    norm_num at h0
  · intro hnonneg
    have h1 := hnonneg (leftPt zero_le_one) 1
    rw [witnessBV_apply, pairVec_one] at h1
    change (0 : ℝ) ≤ 0 - 1 / 2 at h1
    norm_num at h1
  · have hleft : (1 / 2 : ℝ) ≤ ‖witnessBV (leftPt zero_le_one)‖ := by
      have hcoord := norm_le_pi_norm (witnessBV (leftPt zero_le_one)) 1
      have hval : witnessBV (leftPt zero_le_one) 1 = -1 / 2 := by
        rw [witnessBV_apply, pairVec_one]
        change (0 : ℝ) - 1 / 2 = -1 / 2
        norm_num
      rw [hval, Real.norm_eq_abs] at hcoord
      norm_num at hcoord
      exact hcoord
    exact lt_of_lt_of_le (by norm_num)
      (hleft.trans (witnessBV.norm_apply_le_supNorm (leftPt zero_le_one)))
  · have hsup_le : witnessBV.supNorm ≤ 1 / 2 := by
      refine BV.supNorm_le_iff.mpr fun t ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
      rw [witnessBV_apply, Real.norm_eq_abs]
      dsimp [pairVec]
      split_ifs
      · rcases le_total t.1 (1 / 2) with ht | ht
        · rw [min_eq_left ht, max_eq_right (by linarith), sub_zero]
          exact abs_le.mpr ⟨by linarith [t.2.1], ht⟩
        · rw [min_eq_right ht, max_eq_left (by linarith)]
          exact abs_le.mpr ⟨by linarith [t.2.2], by linarith [t.2.2]⟩
      · exact abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    have hbv_ge : (1 : ℝ) ≤ witnessBV.bvNorm := by
      have hlt₁ : (0 : ℝ) < 1 / 2 := by norm_num
      have hlt₂ : (1 / 2 : ℝ) < 1 := by norm_num
      let P₃ : Partition (0 : ℝ) 1 := Partition.three hlt₁ hlt₂
      have hsum_le := witnessBV.isBV.sum_le_totalVar P₃
      have hsum0 : (P₃.sum zero_le_one witnessBV) 0 = 1 := by
        rw [Partition.sum_three]
        let mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, hlt₁.le, hlt₂.le⟩
        change _root_.abs (witnessBV mid 0 - witnessBV (leftPt zero_le_one) 0) +
          _root_.abs (witnessBV (rightPt zero_le_one) 0 - witnessBV mid 0) = 1
        rw [witnessBV_apply, witnessBV_apply, witnessBV_apply,
          pairVec_zero, pairVec_zero, pairVec_zero]
        change _root_.abs ((min (1 / 2 : ℝ) (1 / 2) - max (1 / 2 - 1 / 2) 0) -
            (min (0 : ℝ) (1 / 2) - max (0 - 1 / 2) 0)) +
          _root_.abs ((min (1 : ℝ) (1 / 2) - max (1 - 1 / 2) 0) -
            (min (1 / 2 : ℝ) (1 / 2) - max (1 / 2 - 1 / 2) 0)) = 1
        norm_num
      have hv0 : (1 : ℝ) ≤ witnessBV.totalVar 0 := by
        have hc0 := hsum_le 0
        rwa [hsum0] at hc0
      have htot0 : (1 : ℝ) ≤ (|witnessBV (leftPt zero_le_one)| + witnessBV.totalVar) 0 := by
        have habs0 : 0 ≤ (_root_.abs (witnessBV (leftPt zero_le_one)) : Fin 2 → ℝ) 0 :=
          (abs_nonneg (witnessBV (leftPt zero_le_one))) 0
        change (1 : ℝ) ≤
          (_root_.abs (witnessBV (leftPt zero_le_one)) : Fin 2 → ℝ) 0 + witnessBV.totalVar 0
        linarith
      have hpi := norm_le_pi_norm (|witnessBV (leftPt zero_le_one)| + witnessBV.totalVar) 0
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hpi
      rw [BV.bvNorm_def]
      linarith
    linarith

end IntendedDomainNonVacuity

end Papers.arxiv_2302_11811

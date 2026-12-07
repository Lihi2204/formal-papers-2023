module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto De Marchi, "Mixed-integer linearity in nonlinear optimization: a trust region approach",
arXiv:2310.17285 (v3), https://arxiv.org/abs/2310.17285. Original paper copyright (c) 2023 Alberto
De Marchi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import «Papers».arxiv_2310_17285.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Problem Setup, Standing Assumptions, PL-Geometry, and Criticality (`arXiv:2310.17285v3`)

This module formalizes the mixed-integer linear feasible set, standing assumptions `(A1)`–`(A3)`,
partial-localization balls and neighborhoods, optimality definitions, criticality measures, and
B-stationarity from Sections 1–2 (and Section 3.1) of Alberto De Marchi, *Mixed-integer linearity in
nonlinear optimization: a trust region approach* (`arXiv:2310.17285v3`):

- Mixed-integer linear feasible sets `mixedIntSet Pbar I`, fixed-integer slices `realSlice`,
  polyhedral specializations via `TauCeti.IsConvexPolyhedron`, standing assumptions
  `IsC1LocLipGrad`, `IsLinearInIntVars`, `HasBoundedIntVars`, finiteness of the integer-part
  image, and $\ell_1$-projection existence `exists_mem_mixedIntSet_isMinOn_l1Norm`.
- PL-balls `plClosedBall` / `plOpenBall`, PL-neighborhoods `IsPLNhds`, PL-isolated points
  `IsPLIsolated`, compactness of `mixedIntSet Pbar I ∩ plClosedBall p x Δ`, and equivalence with
  topological isolatedness when `I = ∅`.
- Local and global minimizers `IsPLLocalMin`, `IsPLGlobalMin`, the criticality measure
  `critMeasure` ($\Psi$), linearized subproblem solutions `IsSubproblemSol`, criticality,
  $\varepsilon$-criticality, and B-stationarity `IsBStationary` via
  `VariationalAnalysis.frechetNormalCone`.

## Main declarations

- `Papers.«arxiv-2310.17285».mixedIntSet`, `Papers.«arxiv-2310.17285».realSlice`,
  `Papers.«arxiv-2310.17285».isClosed_mixedIntSet_of_isConvexPolyhedron`,
  `Papers.«arxiv-2310.17285».isClosed_realSlice_of_isConvexPolyhedron`,
  `Papers.«arxiv-2310.17285».convex_realSlice_of_isConvexPolyhedron`,
  `Papers.«arxiv-2310.17285».IsC1LocLipGrad`, `Papers.«arxiv-2310.17285».IsLinearInIntVars`,
  `Papers.«arxiv-2310.17285».HasBoundedIntVars`,
  `Papers.«arxiv-2310.17285».finite_intPart_image_of_hasBoundedIntVars`,
  `Papers.«arxiv-2310.17285».exists_mem_mixedIntSet_isMinOn_l1Norm`.
- `Papers.«arxiv-2310.17285».plClosedBall`, `Papers.«arxiv-2310.17285».plOpenBall`,
  `Papers.«arxiv-2310.17285».IsPLNhds`, `Papers.«arxiv-2310.17285».IsPLIsolated`,
  `Papers.«arxiv-2310.17285».isCompact_mixedIntSet_inter_plClosedBall`,
  `Papers.«arxiv-2310.17285».isPLIsolated_iff_nhdsWithin_eq_pure_of_empty`.
- `Papers.«arxiv-2310.17285».IsPLLocalMin`, `Papers.«arxiv-2310.17285».IsPLGlobalMin`,
  `Papers.«arxiv-2310.17285».critMeasure`, `Papers.«arxiv-2310.17285».exists_mem_critMeasure_eq`,
  `Papers.«arxiv-2310.17285».IsSubproblemSol`, `Papers.«arxiv-2310.17285».exists_isSubproblemSol`,
  `Papers.«arxiv-2310.17285».isSubproblemSol_iff_critMeasure_eq`,
  `Papers.«arxiv-2310.17285».IsDeltaCritical`, `Papers.«arxiv-2310.17285».IsCritical`,
  `Papers.«arxiv-2310.17285».IsEpsDeltaCritical`, `Papers.«arxiv-2310.17285».IsEpsCritical`,
  `Papers.«arxiv-2310.17285».IsBStationary`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2310.17285v3`):
- Equation `\eqref{eq:P}`, Assumptions `\ref{ass:dfLipschitz}`–`\ref{ass:zbounded}`:
  `mixedIntSet`, `isClosed_mixedIntSet_of_isConvexPolyhedron`,
  `isClosed_realSlice_of_isConvexPolyhedron`, `convex_realSlice_of_isConvexPolyhedron`,
  `IsC1LocLipGrad`, `IsLinearInIntVars`, `HasBoundedIntVars`.
- Definition `\label{def:isolated}` and remark: `plOpenBall`, `IsPLNhds`, `IsPLIsolated`,
  `isPLIsolated_iff_nhdsWithin_eq_pure_of_empty`.
- Definition `\label{def:minimizer}`: `IsPLLocalMin`, `IsPLGlobalMin`,
  `isPLGlobalMin_iff_forall_le`.
- Equations `\eqref{eq:psimeas}`, `\eqref{eq:criticality_milp}`, `\eqref{eq:psimeasAlgorithm}`,
  Definitions `\label{def:criticality}` and `\label{def:approx_criticality}`, and
  B-stationarity: `critMeasure`, `exists_mem_critMeasure_eq`, `IsSubproblemSol`,
  `exists_isSubproblemSol`, `isSubproblemSol_iff_critMeasure_eq`, `IsDeltaCritical`, `IsCritical`,
  `IsDeltaCritical.of_le`, `IsEpsDeltaCritical`, `IsEpsCritical`, `IsBStationary`.
- Section 3.1 (initial feasible projection MILP): `exists_mem_mixedIntSet_isMinOn_l1Norm`.

## Formalization notes

None in the definitions of this module; see `Papers/arxiv-2310.17285/README.md`
(`## Formalization Notes`) for compiled-source discrepancies in downstream results.
-/

public section

open Filter Set
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2310_17285

/-! ### Mixed-integer feasible sets, slices, and standing assumptions -/

section ProblemSetup

variable {n : ℕ}

/-- The mixed-integer feasible set
$\mathcal{X} = \bar{\mathcal{X}} \cap \{x \mid x_i \in \mathbb{Z}\ \forall i \in \mathcal{I}\}$. -/
@[expose] def mixedIntSet (Pbar : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Pbar ∩ {x | ∀ i ∈ I, ∃ z : ℤ, (z : ℝ) = x i}

/-- Definitional unfolding of `mixedIntSet`. -/
theorem mixedIntSet_def (Pbar : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin n)) :
    mixedIntSet Pbar I = Pbar ∩ {x | ∀ i ∈ I, ∃ z : ℤ, (z : ℝ) = x i} := rfl

@[simp, grind =]
theorem mem_mixedIntSet_iff {Pbar : Set (EuclideanSpace ℝ (Fin n))} {I : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ mixedIntSet Pbar I ↔ x ∈ Pbar ∧ ∀ i ∈ I, ∃ z : ℤ, (z : ℝ) = x i := Iff.rfl

/-- Bridge between `mixedIntSet` and `mixedIntPoints`. -/
theorem mem_mixedIntSet_iff_mixedIntPoints {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    {I : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ mixedIntSet Pbar I ↔
      x ∈ Pbar ∧ WithLp.ofLp x ∈ _root_.mixedIntPoints (I : Set (Fin n)) := by
  simp [mixedIntSet, _root_.mem_mixedIntPoints_iff]

@[simp]
theorem mixedIntSet_empty (Pbar : Set (EuclideanSpace ℝ (Fin n))) :
    mixedIntSet Pbar ∅ = Pbar := by ext x; simp

private lemma isClosed_range_intCast : IsClosed (Set.range (Int.cast : ℤ → ℝ)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro r hr
  refine ⟨Set.Ioo (⌊r⌋ : ℝ) (⌊r⌋ + 1), ?_, isOpen_Ioo,
    ⟨lt_of_le_of_ne (Int.floor_le r) fun h ↦ hr ⟨⌊r⌋, h⟩, Int.lt_floor_add_one r⟩⟩
  rintro y ⟨hy1, hy2⟩ ⟨z, rfl⟩
  have hz1 : ⌊r⌋ < z := by exact_mod_cast hy1
  have hz2 : z < ⌊r⌋ + 1 := by exact_mod_cast hy2
  omega

/-- `mixedIntSet Pbar I` is closed whenever `Pbar` is closed. -/
theorem isClosed_mixedIntSet {Pbar : Set (EuclideanSpace ℝ (Fin n))} (hPbar : IsClosed Pbar)
    (I : Finset (Fin n)) : IsClosed (mixedIntSet Pbar I) := by
  have heq : mixedIntSet Pbar I = Pbar ∩
      ⋂ i ∈ I, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext x; simp [Set.mem_range]
  rw [heq]
  exact hPbar.inter (isClosed_biInter fun i _ ↦
    isClosed_range_intCast.preimage (PiLp.continuous_apply 2 _ i))

/-- Fixed-integer continuous slice `{u | realPart I u = u ∧ u + intPart I z ∈ X}`. -/
@[expose] def realSlice (X : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | realPart I u = u ∧ u + intPart I z ∈ X}

/-- Definitional unfolding of `realSlice`. -/
theorem realSlice_def (X : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    realSlice X I z = {u | realPart I u = u ∧ u + intPart I z ∈ X} := rfl

@[simp, grind =]
theorem mem_realSlice_iff {X : Set (EuclideanSpace ℝ (Fin n))} {I : Finset (Fin n)}
    {z u : EuclideanSpace ℝ (Fin n)} :
    u ∈ realSlice X I z ↔ realPart I u = u ∧ u + intPart I z ∈ X := Iff.rfl

/-- Every fixed-integer slice of `mixedIntSet Pbar I` is closed when `Pbar` is closed. -/
theorem isClosed_realSlice {Pbar : Set (EuclideanSpace ℝ (Fin n))} (hPbar : IsClosed Pbar)
    (I : Finset (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    IsClosed (realSlice (mixedIntSet Pbar I) I z) :=
  (isClosed_eq (realPart I).continuous continuous_id).inter
    ((isClosed_mixedIntSet hPbar I).preimage (continuous_id.add continuous_const))

/-- Every fixed-integer slice of `mixedIntSet Pbar I` is convex when `Pbar` is convex. -/
theorem convex_realSlice {Pbar : Set (EuclideanSpace ℝ (Fin n))} (hPbar : Convex ℝ Pbar)
    (I : Finset (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (realSlice (mixedIntSet Pbar I) I z) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  have hcomb : a • u₁ + b • u₂ + intPart I z =
      a • (u₁ + intPart I z) + b • (u₂ + intPart I z) := by
    have hz : a • intPart I z + b • intPart I z = intPart I z := by
      rw [← add_smul, hab, one_smul]
    calc a • u₁ + b • u₂ + intPart I z
        = a • u₁ + b • u₂ + (a • intPart I z + b • intPart I z) := by rw [hz]
      _ = a • (u₁ + intPart I z) + b • (u₂ + intPart I z) := by rw [smul_add, smul_add]; abel
  refine ⟨by rw [map_add, map_smul, map_smul, hu₁.1, hu₂.1],
    hcomb ▸ hPbar hu₁.2.1 hu₂.2.1 ha hb hab, fun i hi ↦ ?_⟩
  have hu1i : u₁ i = 0 := by simpa [hi] using (congr_fun (congr_arg WithLp.ofLp hu₁.1) i).symm
  have hu2i : u₂ i = 0 := by simpa [hi] using (congr_fun (congr_arg WithLp.ofLp hu₂.1) i).symm
  obtain ⟨m, hm⟩ := hu₁.2.2 i hi
  exact ⟨m, by simpa [hu1i, hu2i, hi] using hm⟩

/-- `mixedIntSet Pbar I` is closed whenever `Pbar` is a convex polyhedron. -/
theorem isClosed_mixedIntSet_of_isConvexPolyhedron {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar : TauCeti.IsConvexPolyhedron Pbar) (I : Finset (Fin n)) :
    IsClosed (mixedIntSet Pbar I) := isClosed_mixedIntSet hPbar.isClosed I

/-- Every fixed-integer slice of `mixedIntSet Pbar I` is closed when `Pbar` is a convex
polyhedron. -/
theorem isClosed_realSlice_of_isConvexPolyhedron {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar : TauCeti.IsConvexPolyhedron Pbar) (I : Finset (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    IsClosed (realSlice (mixedIntSet Pbar I) I z) := isClosed_realSlice hPbar.isClosed I z

/-- Every fixed-integer slice of `mixedIntSet Pbar I` is convex when `Pbar` is a convex
polyhedron. -/
theorem convex_realSlice_of_isConvexPolyhedron {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar : TauCeti.IsConvexPolyhedron Pbar) (I : Finset (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (realSlice (mixedIntSet Pbar I) I z) := convex_realSlice hPbar.convex I z

/-- Continuously differentiable objective with locally Lipschitz gradient (`(A1)`). -/
@[expose] def IsC1LocLipGrad (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ LocallyLipschitz (gradient f)

/-- Definitional unfolding of `IsC1LocLipGrad`. -/
theorem isC1LocLipGrad_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsC1LocLipGrad f ↔ ContDiff ℝ 1 f ∧ LocallyLipschitz (gradient f) := Iff.rfl

/-- `IsC1LocLipGrad` implies global differentiability. -/
theorem IsC1LocLipGrad.differentiable {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsC1LocLipGrad f) : Differentiable ℝ f := hf.1.differentiable one_ne_zero

/-- `IsC1LocLipGrad` implies continuity of `gradient f`. -/
theorem IsC1LocLipGrad.continuous_gradient {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsC1LocLipGrad f) : Continuous (gradient f) := hf.2.continuous

/-- `IsC1LocLipGrad` implies continuity of `f`. -/
theorem IsC1LocLipGrad.continuous {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsC1LocLipGrad f) : Continuous f := hf.1.continuous

/-- Linearity of `f` in the integer-constrained variables `I` (`(A2)`): `f x = f₁ x + ⟪f₂, x⟫_ℝ`
where `f₁` depends only on `realPart I x` and `f₂` is supported on `I`. -/
@[expose] def IsLinearInIntVars (I : Finset (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (f₁ : EuclideanSpace ℝ (Fin n) → ℝ) (f₂ : EuclideanSpace ℝ (Fin n)),
    (∀ x, f₁ (realPart I x) = f₁ x) ∧ intPart I f₂ = f₂ ∧ ∀ x, f x = f₁ x + ⟪f₂, x⟫_ℝ

/-- Definitional unfolding of `IsLinearInIntVars`. -/
theorem isLinearInIntVars_def (I : Finset (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLinearInIntVars I f ↔
      ∃ (f₁ : EuclideanSpace ℝ (Fin n) → ℝ) (f₂ : EuclideanSpace ℝ (Fin n)),
        (∀ x, f₁ (realPart I x) = f₁ x) ∧ intPart I f₂ = f₂ ∧ ∀ x, f x = f₁ x + ⟪f₂, x⟫_ℝ :=
  Iff.rfl

/-- Under `IsLinearInIntVars I f`, shifting by a pure integer-coordinate vector changes `f`
linearly with slope `f₂`. -/
theorem IsLinearInIntVars.exists_slope_sub_eq {I : Finset (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlin : IsLinearInIntVars I f) :
    ∃ f₂ : EuclideanSpace ℝ (Fin n), intPart I f₂ = f₂ ∧
      ∀ x y, f y - f x = (f (realPart I y + intPart I x) - f x) + ⟪f₂, y - x⟫_ℝ := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfeq⟩ := hlin
  refine ⟨f₂, hf₂, fun x y ↦ ?_⟩
  have h1 : f₁ (realPart I y + intPart I x) = f₁ y := by
    rw [← hf₁ (realPart I y + intPart I x), map_add, realPart_realPart, realPart_intPart,
      add_zero, hf₁]
  have h2 : ⟪f₂, realPart I y + intPart I x⟫_ℝ = ⟪f₂, x⟫_ℝ := by
    rw [← hf₂, inner_add_right, inner_intPart_realPart, zero_add, inner_intPart_left,
      intPart_intPart, ← inner_intPart_left, hf₂]
  rw [hfeq y, hfeq x, hfeq (realPart I y + intPart I x), h1, h2, inner_sub_right]; ring

/-- Under differentiability and `IsLinearInIntVars I f`, `intPart I (gradient f x)` equals the
linear slope `f₂` and is independent of `x`. -/
theorem IsLinearInIntVars.intPart_gradient_eq_slope {I : Finset (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hdiff : Differentiable ℝ f)
    (hlin : IsLinearInIntVars I f) :
    ∃ f₂ : EuclideanSpace ℝ (Fin n), intPart I f₂ = f₂ ∧
      (∀ x, intPart I (gradient f x) = f₂) ∧
      (∀ x y, realPart I x = realPart I y → f y = f x + ⟪f₂, y - x⟫_ℝ) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfeq⟩ := hlin
  have hsame : ∀ x y, realPart I x = realPart I y → f y = f x + ⟪f₂, y - x⟫_ℝ := by
    intro x y hxy; rw [hfeq y, hfeq x, ← hf₁ y, ← hf₁ x, hxy, inner_sub_right]; ring
  refine ⟨f₂, hf₂, fun x ↦ ext_inner_right ℝ fun d ↦ ?_, hsame⟩
  rw [inner_intPart_left]
  have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f x))
      (x + (0 : ℝ) • intPart I d) := by
    convert (hdiff x).hasGradientAt.hasFDerivAt using 1; simp
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t • intPart I d) (intPart I d) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (intPart I d) |>.const_add x
  have hline : HasDerivAt (fun t : ℝ ↦ f (x + t • intPart I d))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x)) (intPart I d))
      0 := by
    convert hfd.comp_hasDerivAt 0 h1; rfl
  have hlin_line : (fun t : ℝ ↦ f (x + t • intPart I d)) = fun t : ℝ ↦ f x + t * ⟪f₂, d⟫_ℝ := by
    funext t
    have hrp : realPart I x = realPart I (x + t • intPart I d) := by
      rw [map_add, map_smul, realPart_intPart, smul_zero, add_zero]
    rw [hsame x (x + t • intPart I d) hrp, add_sub_cancel_left, inner_smul_right,
      ← hf₂, inner_intPart_left, intPart_intPart, ← inner_intPart_left, hf₂]
  have hline2 : HasDerivAt (fun t : ℝ ↦ f x + t * ⟪f₂, d⟫_ℝ) ⟪f₂, d⟫_ℝ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪f₂, d⟫_ℝ).const_add (f x)
  rw [hlin_line] at hline
  exact hline.unique hline2

/-- Under differentiability and `IsLinearInIntVars I f`, `intPart I (gradient f x)` is constant
in `x`. -/
theorem IsLinearInIntVars.intPart_gradient_eq {I : Finset (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hdiff : Differentiable ℝ f)
    (hlin : IsLinearInIntVars I f) (x y : EuclideanSpace ℝ (Fin n)) :
    intPart I (gradient f x) = intPart I (gradient f y) := by
  obtain ⟨f₂, _, hgrad, _⟩ := hlin.intPart_gradient_eq_slope hdiff; rw [hgrad x, hgrad y]

/-- Under differentiability and `IsLinearInIntVars I f`, `gradient f` depends only on
`realPart I x`. -/
theorem IsLinearInIntVars.gradient_eq_of_realPart_eq {I : Finset (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hdiff : Differentiable ℝ f)
    (hlin : IsLinearInIntVars I f) {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : realPart I x = realPart I y) :
    gradient f x = gradient f y := by
  obtain ⟨f₂, _, _, hsame⟩ := hlin.intPart_gradient_eq_slope hdiff
  have hshift : ∀ w : EuclideanSpace ℝ (Fin n), f (w + (y - x)) = f w + ⟪f₂, y - x⟫_ℝ := fun w ↦ by
    simpa [add_sub_cancel_left] using
      hsame w (w + (y - x)) (by rw [map_add, map_sub, hxy, sub_self, add_zero])
  have hfd_y : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f y)) (x + (y - x)) := by
    convert (hdiff y).hasGradientAt.hasFDerivAt using 1; simp [add_sub_cancel]
  have hcomp : HasFDerivAt (fun w ↦ f (w + (y - x)))
      (InnerProductSpace.toDual ℝ _ (gradient f y)) x := by
    convert hfd_y.comp x ((hasFDerivAt_id x).add_const (y - x))
    · rfl
    · exact ContinuousLinearMap.ext fun v ↦ by simp
  have hcomp2 : HasFDerivAt (fun w ↦ f (w + (y - x)))
      (InnerProductSpace.toDual ℝ _ (gradient f x)) x := by
    rw [show (fun w ↦ f (w + (y - x))) = fun w ↦ f w + ⟪f₂, y - x⟫_ℝ from funext hshift]
    exact (hdiff x).hasGradientAt.hasFDerivAt.add_const _
  exact (InnerProductSpace.toDual ℝ _).injective (hcomp2.unique hcomp)

/-- Under differentiability and `IsLinearInIntVars I f`, moving purely in integer coordinates
changes `f` exactly by `⟪gradient f x, y - x⟫_ℝ`. -/
theorem IsLinearInIntVars.eq_add_inner_of_realPart_eq {I : Finset (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hdiff : Differentiable ℝ f)
    (hlin : IsLinearInIntVars I f) {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : realPart I x = realPart I y) :
    f y = f x + ⟪gradient f x, y - x⟫_ℝ := by
  obtain ⟨f₂, _, hgrad, hsame⟩ := hlin.intPart_gradient_eq_slope hdiff
  have hsub : y - x = intPart I (y - x) := by
    conv_lhs => rw [← realPart_add_intPart I (y - x), map_sub, hxy, sub_self, zero_add]
  rw [hsame x y hxy, ← hgrad x, inner_intPart_left, ← hsub]

/-- Under differentiability and `IsLinearInIntVars I f`, any increment `f y - f x` splits into a
continuous increment at fixed integer part plus the exact linear integer increment. -/
theorem IsLinearInIntVars.sub_eq_realPart_add_intPart {I : Finset (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hdiff : Differentiable ℝ f)
    (hlin : IsLinearInIntVars I f) (x y : EuclideanSpace ℝ (Fin n)) :
    f y - f x = (f (realPart I y + intPart I x) - f x) + ⟪gradient f x, intPart I (y - x)⟫_ℝ := by
  let xhat := realPart I y + intPart I x
  have hrp : realPart I xhat = realPart I y := by simp [xhat]
  have hstep := hlin.eq_add_inner_of_realPart_eq hdiff hrp
  have hdiff_vec : y - xhat = intPart I (y - x) := by
    ext i; by_cases hi : i ∈ I <;> simp [xhat, hi]
  have hinner : ⟪gradient f xhat, y - xhat⟫_ℝ = ⟪gradient f x, intPart I (y - x)⟫_ℝ := by
    rw [hdiff_vec, ← inner_intPart_left, hlin.intPart_gradient_eq hdiff xhat x, inner_intPart_left]
  linarith [hstep]

/-- Boundedness of the integer-valued coordinates of all feasible points in `X` (`(A3)`). -/
@[expose] def HasBoundedIntVars (I : Finset (Fin n)) (X : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Bornology.IsBounded (intPart I '' X)

/-- Definitional unfolding of `HasBoundedIntVars`. -/
theorem hasBoundedIntVars_def (I : Finset (Fin n)) (X : Set (EuclideanSpace ℝ (Fin n))) :
    HasBoundedIntVars I X ↔ Bornology.IsBounded (intPart I '' X) := Iff.rfl

/-- Under `HasBoundedIntVars`, the set of feasible integer coordinate vectors
`intPart I '' mixedIntSet Pbar I` is finite. -/
theorem finite_intPart_image_of_hasBoundedIntVars {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    {I : Finset (Fin n)} (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I)) :
    (intPart I '' mixedIntSet Pbar I).Finite := by
  rw [hasBoundedIntVars_def, Metric.isBounded_iff_subset_closedBall 0] at hbdd
  obtain ⟨R, hR⟩ := hbdd
  let M : ℤ := ⌈max R 0⌉
  let φ : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ WithLp.toLp 2 fun i ↦ if i ∈ I then (z i : ℝ) else 0
  refine ((Set.Finite.pi' fun _ : Fin n ↦ Set.finite_Icc (-M) M).image φ).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxR : ‖intPart I x‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨x, hx, rfl⟩
  let z : Fin n → ℤ := fun i ↦ if i ∈ I then ⌊x i⌋ else 0
  refine ⟨z, fun i ↦ ?_, ?_⟩
  · simp only [Set.mem_Icc]
    by_cases hi : i ∈ I
    · obtain ⟨m, hm⟩ := hx.2 i hi
      have hzi : z i = m := by simp [z, hi, ← hm]
      have habs : |(m : ℝ)| ≤ R := by
        simpa [hi, ← hm, Real.norm_eq_abs] using (PiLp.norm_apply_le (intPart I x) i).trans hxR
      have hbd : |(m : ℝ)| ≤ (M : ℝ) := habs.trans ((le_max_left R 0).trans (Int.le_ceil _))
      have hgeM : ((-M : ℤ) : ℝ) ≤ (m : ℝ) := by
        push_cast; linarith [neg_le_abs (m : ℝ), hbd]
      rw [hzi]; exact ⟨by exact_mod_cast hgeM, by exact_mod_cast (le_abs_self _).trans hbd⟩
    · have hM0 : (0 : ℤ) ≤ M := by exact_mod_cast (le_max_right R 0).trans (Int.le_ceil _)
      simp [z, hi, hM0]
  · ext i; by_cases hi : i ∈ I
    · obtain ⟨m, hm⟩ := hx.2 i hi; simp [φ, z, hi, ← hm]
    · simp [φ, hi]

/-- Existence of an $\ell_1$-projection of an arbitrary point `x₀` onto a nonempty closed
mixed-integer feasible set `mixedIntSet Pbar I` (without assuming bounded integer variables). -/
theorem exists_mem_mixedIntSet_isMinOn_l1Norm {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    {I : Finset (Fin n)} (hPbar : IsClosed Pbar) (hne : (mixedIntSet Pbar I).Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x ∈ mixedIntSet Pbar I, ∀ y ∈ mixedIntSet Pbar I, l1Norm (x - x₀) ≤ l1Norm (y - x₀) := by
  obtain ⟨y₀, hy₀⟩ := hne
  let obj : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ l1Norm (y - x₀)
  let S : Set (EuclideanSpace ℝ (Fin n)) := mixedIntSet Pbar I ∩ {y | obj y ≤ obj y₀}
  have hobj_cont : Continuous obj := continuous_l1Norm.comp (continuous_id.sub continuous_const)
  have hS_closed : IsClosed S :=
    (isClosed_mixedIntSet hPbar I).inter (isClosed_le hobj_cont continuous_const)
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall x₀]
    exact ⟨obj y₀, fun y hy ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using (norm_le_l1Norm (y - x₀)).trans hy.2⟩
  obtain ⟨x, hxS, hmin⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd).exists_isMinOn
      ⟨y₀, hy₀, show obj y₀ ≤ obj y₀ from le_rfl⟩ hobj_cont.continuousOn
  refine ⟨x, hxS.1, fun y hy ↦ ?_⟩
  by_cases hle : obj y ≤ obj y₀
  · exact hmin ⟨hy, hle⟩
  · exact (hmin ⟨hy₀, show obj y₀ ≤ obj y₀ from le_rfl⟩).trans (not_le.mp hle).le

end ProblemSetup

/-! ### PL-balls, PL-neighborhoods, PL-isolated points, and compactness -/

section PLGeometry

variable {n : ℕ} {I : Finset (Fin n)}

/-- Closed PL-ball
$\mathbb{B}_{\mathrm{PL}}(x, \Delta) = \{w \mid \|w - x\|_{\mathrm{PL}} \le \Delta\}$. -/
@[expose] def plClosedBall (p : PLNorm n I) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {w | p (w - x) ≤ Δ}

/-- Definitional unfolding of `plClosedBall`. -/
theorem plClosedBall_def (p : PLNorm n I) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    plClosedBall p x Δ = {w | p (w - x) ≤ Δ} := rfl

@[simp, grind =]
theorem mem_plClosedBall_iff {p : PLNorm n I} {x w : EuclideanSpace ℝ (Fin n)} {Δ : ℝ} :
    w ∈ plClosedBall p x Δ ↔ p (w - x) ≤ Δ := Iff.rfl

/-- Open PL-ball $\{w \mid \|w - x\|_{\mathrm{PL}} < \Delta\}$. -/
@[expose] def plOpenBall (p : PLNorm n I) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {w | p (w - x) < Δ}

/-- Definitional unfolding of `plOpenBall`. -/
theorem plOpenBall_def (p : PLNorm n I) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    plOpenBall p x Δ = {w | p (w - x) < Δ} := rfl

@[simp, grind =]
theorem mem_plOpenBall_iff {p : PLNorm n I} {x w : EuclideanSpace ℝ (Fin n)} {Δ : ℝ} :
    w ∈ plOpenBall p x Δ ↔ p (w - x) < Δ := Iff.rfl

/-- `plClosedBall` is closed. -/
theorem isClosed_plClosedBall (p : PLNorm n I) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    IsClosed (plClosedBall p x Δ) :=
  isClosed_le (p.continuous.comp (continuous_id.sub continuous_const)) continuous_const

/-- `plOpenBall` is open. -/
theorem isOpen_plOpenBall (p : PLNorm n I) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    IsOpen (plOpenBall p x Δ) :=
  isOpen_lt (p.continuous.comp (continuous_id.sub continuous_const)) continuous_const

/-- The center `x` belongs to `plClosedBall p x Δ` whenever `0 ≤ Δ`. -/
theorem self_mem_plClosedBall {p : PLNorm n I} {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) : x ∈ plClosedBall p x Δ := by simpa using hΔ

/-- Monotonicity of `plClosedBall` in the radius. -/
theorem plClosedBall_mono {p : PLNorm n I} {x : EuclideanSpace ℝ (Fin n)} {Δ₁ Δ₂ : ℝ}
    (h : Δ₁ ≤ Δ₂) : plClosedBall p x Δ₁ ⊆ plClosedBall p x Δ₂ := fun _ hw ↦ hw.trans h

/-- Inclusion `plOpenBall p x Δ ⊆ plClosedBall p x Δ`. -/
theorem plOpenBall_subset_plClosedBall (p : PLNorm n I) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    plOpenBall p x Δ ⊆ plClosedBall p x Δ :=
  fun _ hw ↦ mem_plClosedBall_iff.mpr (le_of_lt (mem_plOpenBall_iff.mp hw))

/-- A PL-neighborhood of `x` is a set containing an open PL-ball `plOpenBall p x Δ` for some
`Δ > 0`. -/
@[expose] def IsPLNhds (p : PLNorm n I) (x : EuclideanSpace ℝ (Fin n))
    (N : Set (EuclideanSpace ℝ (Fin n))) : Prop := ∃ Δ > 0, plOpenBall p x Δ ⊆ N

/-- Definitional unfolding of `IsPLNhds`. -/
theorem isPLNhds_def (p : PLNorm n I) (x : EuclideanSpace ℝ (Fin n))
    (N : Set (EuclideanSpace ℝ (Fin n))) :
    IsPLNhds p x N ↔ ∃ Δ > 0, plOpenBall p x Δ ⊆ N := Iff.rfl

/-- A point `x ∈ X` is PL-isolated in `X` if some PL-neighborhood of `x` meets `X` only at
`x`. -/
@[expose] def IsPLIsolated (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : Prop := x ∈ X ∧ ∃ N, IsPLNhds p x N ∧ X ∩ N ⊆ {x}

/-- Definitional unfolding of `IsPLIsolated`. -/
theorem isPLIsolated_def (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsPLIsolated p X x ↔ x ∈ X ∧ ∃ N, IsPLNhds p x N ∧ X ∩ N ⊆ {x} := Iff.rfl

/-- Radius characterization of `IsPLIsolated`. -/
theorem isPLIsolated_iff_exists_pos {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsPLIsolated p X x ↔ x ∈ X ∧ ∃ Δ > 0, ∀ w ∈ X, p (w - x) < Δ → w = x :=
  ⟨fun ⟨hx, _, ⟨Δ, hΔ, hsub⟩, hiso⟩ ↦
      ⟨hx, Δ, hΔ, fun _ hw hlt ↦ Set.mem_singleton_iff.mp (hiso ⟨hw, hsub hlt⟩)⟩,
    fun ⟨hx, Δ, hΔ, h⟩ ↦ ⟨hx, plOpenBall p x Δ, ⟨Δ, hΔ, Set.Subset.rfl⟩,
      fun w ⟨hwX, hwB⟩ ↦ Set.mem_singleton_iff.mpr (h w hwX hwB)⟩⟩

/-- Under closed `Pbar` and `HasBoundedIntVars I (mixedIntSet Pbar I)`,
`mixedIntSet Pbar I ∩ plClosedBall p x Δ` is compact. -/
theorem isCompact_mixedIntSet_inter_plClosedBall {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar : IsClosed Pbar) (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    (p : PLNorm n I) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    IsCompact (mixedIntSet Pbar I ∩ plClosedBall p x Δ) := by
  have hclosed := (isClosed_mixedIntSet hPbar I).inter (isClosed_plClosedBall p x Δ)
  obtain ⟨c, hc, hle⟩ := p.exists_pos_norm_realPart_le
  rw [hasBoundedIntVars_def, Metric.isBounded_iff_subset_closedBall 0] at hbdd
  obtain ⟨R, hR⟩ := hbdd
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨‖realPart I x‖ + c * max Δ 0 + max R 0, fun w ⟨hwX, hwB⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : ‖realPart I (w - x)‖ ≤ c * max Δ 0 :=
    (hle (w - x)).trans (mul_le_mul_of_nonneg_left (hwB.trans (le_max_left Δ 0)) hc.le)
  have h2 : ‖realPart I w‖ ≤ ‖realPart I x‖ + c * max Δ 0 := by
    calc ‖realPart I w‖ = ‖realPart I x + realPart I (w - x)‖ := by rw [map_sub, add_sub_cancel]
      _ ≤ ‖realPart I x‖ + ‖realPart I (w - x)‖ := norm_add_le _ _
      _ ≤ ‖realPart I x‖ + c * max Δ 0 := by linarith
  have h3 : ‖intPart I w‖ ≤ max R 0 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using (hR ⟨w, hwX, rfl⟩).trans (le_max_left R 0)
  calc ‖w‖ = ‖realPart I w + intPart I w‖ := by rw [realPart_add_intPart]
    _ ≤ ‖realPart I w‖ + ‖intPart I w‖ := norm_add_le _ _
    _ ≤ ‖realPart I x‖ + c * max Δ 0 + max R 0 := by linarith

/-- When `I = ∅`, PL-isolatedness coincides with classical topological isolatedness in `X`. -/
theorem isPLIsolated_iff_nhdsWithin_eq_pure_of_empty (p : PLNorm n ∅)
    {X : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    IsPLIsolated p X x ↔ x ∈ X ∧ 𝓝[X] x = pure x := by
  rw [isPLIsolated_iff_exists_pos]
  refine and_congr_right fun hx ↦ ?_
  have hiso : (∃ r > 0, ∀ w ∈ X, w ∈ Metric.ball x r → w = x) ↔ 𝓝[X] x = pure x := by
    rw [le_antisymm_iff, and_iff_left (pure_le_nhdsWithin hx), Filter.le_pure_iff,
      Metric.mem_nhdsWithin_iff]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h w ⟨hwB, hwX⟩ ↦ h w hwX hwB, fun h w hwX hwB ↦ h ⟨hwB, hwX⟩⟩
  rw [← hiso]
  obtain ⟨c, hc, hle_norm⟩ := p.exists_pos_norm_realPart_le
  obtain ⟨C, hC, hle_p⟩ := p.exists_pos_le_norm
  refine ⟨fun ⟨Δ, hΔ, h⟩ ↦ ⟨Δ / C, div_pos hΔ hC, fun w hwX hwB ↦ h w hwX ?_⟩,
    fun ⟨r, hr, h⟩ ↦ ⟨r / c, div_pos hr hc, fun w hwX hpw ↦ h w hwX ?_⟩⟩
  · have hdist : ‖w - x‖ < Δ / C := by simpa [Metric.mem_ball, dist_eq_norm] using hwB
    calc p (w - x) ≤ C * ‖w - x‖ := hle_p (w - x)
      _ < C * (Δ / C) := mul_lt_mul_of_pos_left hdist hC
      _ = Δ := mul_div_cancel₀ Δ hC.ne'
  · rw [Metric.mem_ball, dist_eq_norm]
    calc ‖w - x‖ ≤ c * p (w - x) := by simpa using hle_norm (w - x)
      _ < c * (r / c) := mul_lt_mul_of_pos_left hpw hc
      _ = r := mul_div_cancel₀ r hc.ne'

end PLGeometry

/-! ### Optimality, criticality measure, criticality, and B-stationarity -/

section OptimalityAndCriticality

variable {n : ℕ} {I : Finset (Fin n)}

/-- A point `x ∈ X` is a PL-local minimizer of `f` over `X` if `f x ≤ f w` for all
`w ∈ X ∩ plClosedBall p x Δ` for some `Δ > 0`. -/
@[expose] def IsPLLocalMin (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ X ∧ ∃ Δ > 0, ∀ w ∈ X ∩ plClosedBall p x Δ, f x ≤ f w

/-- Definitional unfolding of `IsPLLocalMin`. -/
theorem isPLLocalMin_def (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsPLLocalMin p X f x ↔ x ∈ X ∧ ∃ Δ > 0, ∀ w ∈ X ∩ plClosedBall p x Δ, f x ≤ f w := Iff.rfl

/-- A point `x ∈ X` is a global minimizer of `f` over `X` if `f x ≤ f w` on every PL-ball
`X ∩ plClosedBall p x Δ` for all `Δ > 0`. -/
@[expose] def IsPLGlobalMin (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ X ∧ ∀ Δ > 0, ∀ w ∈ X ∩ plClosedBall p x Δ, f x ≤ f w

/-- Definitional unfolding of `IsPLGlobalMin`. -/
theorem isPLGlobalMin_def (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsPLGlobalMin p X f x ↔ x ∈ X ∧ ∀ Δ > 0, ∀ w ∈ X ∩ plClosedBall p x Δ, f x ≤ f w := Iff.rfl

/-- Equivalence of `IsPLGlobalMin` with ordinary global minimality over `X`. -/
theorem isPLGlobalMin_iff_forall_le {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    IsPLGlobalMin p X f x ↔ x ∈ X ∧ ∀ w ∈ X, f x ≤ f w :=
  ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun w hw ↦ h (p (w - x) + 1) (by linarith [p.nonneg (w - x)])
      w ⟨hw, by simp [plClosedBall]⟩⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, fun _ _ w hw ↦ h w hw.1⟩⟩

/-- Every global minimizer is a local minimizer. -/
theorem IsPLGlobalMin.isPLLocalMin {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : IsPLGlobalMin p X f x) : IsPLLocalMin p X f x := ⟨h.1, 1, one_pos, h.2 1 one_pos⟩

/-- The trust-region criticality measure
$\Psi(x; \Delta) = \sup \{\langle \nabla f(x), x - w \rangle \mid
  w \in \mathcal{X} \cap \mathbb{B}_{\mathrm{PL}}(x, \Delta)\}$. -/
@[expose] public noncomputable def critMeasure (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) : ℝ :=
  sSup ((fun w ↦ ⟪gradient f x, x - w⟫_ℝ) '' (X ∩ plClosedBall p x Δ))

/-- Definitional unfolding of `critMeasure`. -/
theorem critMeasure_def (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    critMeasure p X f x Δ =
      sSup ((fun w ↦ ⟪gradient f x, x - w⟫_ℝ) '' (X ∩ plClosedBall p x Δ)) := rfl

private lemma continuous_critObj {x : EuclideanSpace ℝ (Fin n)}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪gradient f x, x - w⟫_ℝ) :=
  continuous_const.inner (continuous_const.sub continuous_id)

/-- Attainment of the maximum in `critMeasure` over the compact set
`mixedIntSet Pbar I ∩ plClosedBall p x Δ`. -/
theorem exists_mem_critMeasure_eq {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar : IsClosed Pbar) (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    (p : PLNorm n I) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ mixedIntSet Pbar I) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ w ∈ mixedIntSet Pbar I ∩ plClosedBall p x Δ,
      critMeasure p (mixedIntSet Pbar I) f x Δ = ⟪gradient f x, x - w⟫_ℝ ∧
      ∀ y ∈ mixedIntSet Pbar I ∩ plClosedBall p x Δ,
        ⟪gradient f x, w⟫_ℝ ≤ ⟪gradient f x, y⟫_ℝ := by
  have hcomp := isCompact_mixedIntSet_inter_plClosedBall hPbar hbdd p x Δ
  have hne : (mixedIntSet Pbar I ∩ plClosedBall p x Δ).Nonempty := ⟨x, hx, self_mem_plClosedBall hΔ⟩
  obtain ⟨w, hw, hwmax⟩ := hcomp.exists_isMaxOn hne (continuous_critObj f).continuousOn
  refine ⟨w, hw, ?_, fun y hy ↦ ?_⟩
  · rw [critMeasure_def]
    exact le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hwmax hy))
      (le_csSup (hcomp.image (continuous_critObj f)).bddAbove ⟨w, hw, rfl⟩)
  · have hle : ⟪gradient f x, x - y⟫_ℝ ≤ ⟪gradient f x, x - w⟫_ℝ := hwmax hy
    rw [inner_sub_right, inner_sub_right] at hle; linarith

/-- Upper bound for every feasible trial point in `critMeasure`. -/
theorem inner_sub_le_critMeasure {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar : IsClosed Pbar) (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    (p : PLNorm n I) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x w : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    (hw : w ∈ mixedIntSet Pbar I ∩ plClosedBall p x Δ) :
    ⟪gradient f x, x - w⟫_ℝ ≤ critMeasure p (mixedIntSet Pbar I) f x Δ :=
  le_csSup ((isCompact_mixedIntSet_inter_plClosedBall hPbar hbdd p x Δ).image
    (continuous_critObj f)).bddAbove ⟨w, hw, rfl⟩

/-- Nonnegativity of `critMeasure` at any feasible point `x` and radius `Δ ≥ 0`. -/
theorem critMeasure_nonneg {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar : IsClosed Pbar) (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    (p : PLNorm n I) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ mixedIntSet Pbar I) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    0 ≤ critMeasure p (mixedIntSet Pbar I) f x Δ := by
  simpa using inner_sub_le_critMeasure hPbar hbdd p f ⟨hx, self_mem_plClosedBall hΔ⟩

/-- Monotonicity of `critMeasure` in the trust-region radius `Δ`. -/
theorem critMeasure_mono {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar : IsClosed Pbar) (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    (p : PLNorm n I) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ mixedIntSet Pbar I)
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 ≤ Δ₁) (hle : Δ₁ ≤ Δ₂) :
    critMeasure p (mixedIntSet Pbar I) f x Δ₁ ≤ critMeasure p (mixedIntSet Pbar I) f x Δ₂ := by
  obtain ⟨w, hw, heq, _⟩ := exists_mem_critMeasure_eq hPbar hbdd p f hx hΔ₁
  exact heq ▸ inner_sub_le_critMeasure hPbar hbdd p f ⟨hw.1, plClosedBall_mono hle hw.2⟩

/-- Characterization of `critMeasure p (mixedIntSet Pbar I) f x Δ = 0`. -/
theorem critMeasure_eq_zero_iff {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar : IsClosed Pbar) (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    (p : PLNorm n I) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ mixedIntSet Pbar I) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    critMeasure p (mixedIntSet Pbar I) f x Δ = 0 ↔
      ∀ w ∈ mixedIntSet Pbar I ∩ plClosedBall p x Δ, ⟪gradient f x, x - w⟫_ℝ ≤ 0 := by
  refine ⟨fun h0 w hw ↦ (inner_sub_le_critMeasure hPbar hbdd p f hw).trans h0.le, fun hle ↦ ?_⟩
  obtain ⟨w, hw, heq, _⟩ := exists_mem_critMeasure_eq hPbar hbdd p f hx hΔ
  exact le_antisymm (heq ▸ hle w hw) (critMeasure_nonneg hPbar hbdd p f hx hΔ)

/-- Minimality predicate for the linearized trust-region subproblem at `x` with radius `Δ` over
`X` and partial-localization norm `p`. -/
@[expose] def IsSubproblemSol (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : Prop :=
  w ∈ X ∩ plClosedBall p x Δ ∧
    ∀ y ∈ X ∩ plClosedBall p x Δ, ⟪gradient f x, w⟫_ℝ ≤ ⟪gradient f x, y⟫_ℝ

/-- Definitional unfolding of `IsSubproblemSol`. -/
theorem isSubproblemSol_def (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    IsSubproblemSol p X f x Δ w ↔
      w ∈ X ∩ plClosedBall p x Δ ∧
        ∀ y ∈ X ∩ plClosedBall p x Δ, ⟪gradient f x, w⟫_ℝ ≤ ⟪gradient f x, y⟫_ℝ := Iff.rfl

/-- Logical characterization of `IsSubproblemSol`. -/
@[simp, grind =]
theorem isSubproblemSol_iff {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} :
    IsSubproblemSol p X f x Δ w ↔
      w ∈ X ∩ plClosedBall p x Δ ∧
        ∀ y ∈ X ∩ plClosedBall p x Δ, ⟪gradient f x, w⟫_ℝ ≤ ⟪gradient f x, y⟫_ℝ := Iff.rfl

/-- Existence of a solution to the linearized trust-region subproblem over `mixedIntSet Pbar I`
when `Pbar` is closed, integer variables are bounded, `x ∈ mixedIntSet Pbar I`, and `0 ≤ Δ`. -/
theorem exists_isSubproblemSol {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar : IsClosed Pbar) (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    (p : PLNorm n I) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ mixedIntSet Pbar I) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ w, IsSubproblemSol p (mixedIntSet Pbar I) f x Δ w := by
  obtain ⟨w, hw, _, hmin⟩ := exists_mem_critMeasure_eq hPbar hbdd p f hx hΔ
  exact ⟨w, isSubproblemSol_iff.mpr ⟨hw, hmin⟩⟩

/-- Equivalence between solving the linearized trust-region subproblem at `w` and achieving the
trust-region criticality value `critMeasure`. -/
theorem isSubproblemSol_iff_critMeasure_eq {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar : IsClosed Pbar) (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    {p : PLNorm n I} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x w : EuclideanSpace ℝ (Fin n)} {Δ : ℝ} :
    IsSubproblemSol p (mixedIntSet Pbar I) f x Δ w ↔
      w ∈ mixedIntSet Pbar I ∩ plClosedBall p x Δ ∧
        ⟪gradient f x, x - w⟫_ℝ = critMeasure p (mixedIntSet Pbar I) f x Δ := by
  rw [isSubproblemSol_iff]
  refine and_congr_right fun hw ↦ ⟨fun hmin ↦ ?_, fun heq y hy ↦ ?_⟩
  · refine le_antisymm (inner_sub_le_critMeasure hPbar hbdd p f hw) ?_
    rw [critMeasure_def]
    refine csSup_le ⟨⟪gradient f x, x - w⟫_ℝ, w, hw, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    have hle : ⟪gradient f x, x - y⟫_ℝ ≤ ⟪gradient f x, x - w⟫_ℝ := by
      rw [inner_sub_right, inner_sub_right]; linarith [hmin y hy]
    exact hle
  · have hle : ⟪gradient f x, x - y⟫_ℝ ≤ ⟪gradient f x, x - w⟫_ℝ :=
      (inner_sub_le_critMeasure hPbar hbdd p f hy).trans heq.symm.le
    rw [inner_sub_right, inner_sub_right] at hle; linarith

/-- $\Delta$-criticality: `x ∈ X`, `Δ > 0`, and $\Psi(x; \Delta) = 0$. -/
@[expose] def IsDeltaCritical (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ X ∧ 0 < Δ ∧ critMeasure p X f x Δ = 0

/-- Definitional unfolding of `IsDeltaCritical`. -/
theorem isDeltaCritical_def (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsDeltaCritical p X f Δ x ↔ x ∈ X ∧ 0 < Δ ∧ critMeasure p X f x Δ = 0 := Iff.rfl

/-- Criticality: `x` is $\Delta$-critical for some `Δ > 0`. -/
@[expose] def IsCritical (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ Δ > 0, IsDeltaCritical p X f Δ x

/-- Definitional unfolding of `IsCritical`. -/
theorem isCritical_def (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsCritical p X f x ↔ ∃ Δ > 0, IsDeltaCritical p X f Δ x := Iff.rfl

/-- If `x` is $\bar{\Delta}$-critical, then it is $\Delta$-critical for every
`0 < Δ ≤ \bar{\Delta}`. -/
theorem IsDeltaCritical.of_le {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar : IsClosed Pbar) (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    {p : PLNorm n I} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {Δ Δ' : ℝ} (hcrit : IsDeltaCritical p (mixedIntSet Pbar I) f Δ' x)
    (hΔ : 0 < Δ) (hle : Δ ≤ Δ') : IsDeltaCritical p (mixedIntSet Pbar I) f Δ x :=
  ⟨hcrit.1, hΔ, le_antisymm ((critMeasure_mono hPbar hbdd p f hcrit.1 hΔ.le hle).trans_eq hcrit.2.2)
    (critMeasure_nonneg hPbar hbdd p f hcrit.1 hΔ.le)⟩

/-- $\varepsilon$-$\Delta$-criticality: `x ∈ X`, `ε > 0`, `Δ > 0`, and
$\Psi(x; \Delta) \le \varepsilon$. -/
@[expose] def IsEpsDeltaCritical (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ X ∧ 0 < ε ∧ 0 < Δ ∧ critMeasure p X f x Δ ≤ ε

/-- Definitional unfolding of `IsEpsDeltaCritical`. -/
theorem isEpsDeltaCritical_def (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsEpsDeltaCritical p X f ε Δ x ↔ x ∈ X ∧ 0 < ε ∧ 0 < Δ ∧ critMeasure p X f x Δ ≤ ε := Iff.rfl

/-- $\varepsilon$-criticality: `x` is $\varepsilon$-$\Delta$-critical for some `Δ > 0`. -/
@[expose] def IsEpsCritical (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ Δ > 0, IsEpsDeltaCritical p X f ε Δ x

/-- Definitional unfolding of `IsEpsCritical`. -/
theorem isEpsCritical_def (p : PLNorm n I) (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsEpsCritical p X f ε x ↔ ∃ Δ > 0, IsEpsDeltaCritical p X f ε Δ x := Iff.rfl

/-- B-stationarity: $-\nabla f(x) \in \mathcal{N}^F_X(x)$, where $\mathcal{N}^F_X(x)$ is the
Fréchet (regular) normal cone `VariationalAnalysis.frechetNormalCone X x`. -/
@[expose] def IsBStationary (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (-gradient f x) ∈
    VariationalAnalysis.frechetNormalCone X x

/-- Definitional unfolding of `IsBStationary`. -/
theorem isBStationary_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsBStationary X f x ↔
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (-gradient f x) ∈
        VariationalAnalysis.frechetNormalCone X x := Iff.rfl

/-- Metric $\varepsilon$-$\delta$ characterization of `IsBStationary`. -/
theorem isBStationary_iff_forall_eps {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    IsBStationary X f x ↔
      x ∈ X ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ y ∈ X, ‖y - x‖ < δ → ⟪-gradient f x, y - x⟫_ℝ ≤ ε * ‖y - x‖ := by
  rw [isBStationary_def, VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
  simp only [InnerProductSpace.toDual_apply_apply]

end OptimalityAndCriticality

end Papers.arxiv_2310_17285

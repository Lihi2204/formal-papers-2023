module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Senping Luo, Juncheng Wei, "On lattice
   hexagonal crystallization for non-monotone potentials", arXiv:2302.05042,
   https://arxiv.org/abs/2302.05042, DOI: https://doi.org/10.1063/5.0200485. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.EpsteinZeta.RadialEnergy
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.DerivativeBounds
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.LatticeTheta
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.Algebra.Module.ZLattice.Determinant
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Lattice Energy Functionals, Non-Monotone Potentials, and Fundamental-Domain Symmetries

This module formalizes the foundational definitions, symmetry groups, fundamental domains,
potential families, and core differential/inversion identities of `arXiv:2302.05042` under
standard Lean axioms:

1. The general per-particle lattice energy functional `latticeEnergy` on lattices in normed spaces,
   its linear-isometry invariance, and the isometric characterization `IsUnitHexagonalLattice` of
   unit-covolume hexagonal lattices in $2$-dimensional real inner product spaces.
2. All radial interaction potentials studied in the main crystallization results:
   `polyGaussPotential`, `purePolyGaussPotential`, `diffGaussPotential`,
   `laplaceDiffGaussPotential`, `laplacePolyGaussPotential`, `diffYukawaPotential`, and
   `rationalGaussPotential`.
3. The reduced polynomial-Gaussian lattice functional `W`, its series convergence, exact bridges
   to `latticeEnergy` on unit-covolume $2$-dimensional lattices, linear deformation in $b$,
   representation via $\partial_\alpha \theta(\alpha; z)$, and identical vanishing of
   $\mathcal{W}_{1/(2\pi)}(1; z) = 0$ via modular theta inversion.
4. Fundamental domains `IsFundamentalDomain` in $\mathbb{H}$ for subgroups of
   $\mathrm{GL}_2(\mathbb{R})$, the modular group `groupS` and extended symmetry group `groupG`,
   their open fundamental domains `fdS` and `fdG` together with connectedness, closure, orbit
   covering, and stabilizer uniqueness, the vertical ray `verticalLine`, and the four parameter
   subregions `regionRa`--`regionRd`.
5. $\mathcal{G}$-invariance of `Real.latticeTheta` and `W`, joint $C^\infty$ smoothness of `W`,
   and critical-point vanishing of $\partial_x \mathcal{W}_b(\alpha; z)$ and
   $\partial_y \mathcal{W}_b(\alpha; z)$ at the hexagonal point $e^{\pi i / 3}$.

## Source correspondence

- `Lattice-Hex-2023-02-09.tex` (`arXiv:2302.05042`):
  - Section 1: `\eqref{EFL}` (`latticeEnergy`), `\eqref{L555}` (`IsUnitHexagonalLattice`,
    `exists_unitHexagonalLattice`), `\label{Th1}` / `\eqref{Hexagon}` (`polyGaussPotential`,
    `diffGaussPotential`), `\label{Th2}` (`purePolyGaussPotential`), `\label{Th4}` /
    `\eqref{FFGG}` (`laplaceDiffGaussPotential`, `laplacePolyGaussPotential`), `\label{Coro1}`
    (`diffYukawaPotential`, `rationalGaussPotential`).
  - Section 2: Definition 2.1 (`IsFundamentalDomain`), `\eqref{modular}` (`groupS`),
    `\eqref{Fd1}` (`fdS`, `isFundamentalDomain_fdS`), `\eqref{GroupG1}` (`groupG`),
    `\eqref{Fd3}` (`fdG`, `closure_fdG_eq`, `isFundamentalDomain_fdG`), `\label{G111}`
    (`latticeTheta_groupG_smul`), `\label{Geee}` (`W_groupG_smul`).
  - Section 3: `\eqref{Gfff}` (`verticalLine`), `\eqref{Wbbb}` (`W`), `\eqref{Wdeform}`
    (`W_eq_add_latticeTheta`), `\label{Lemma33}` (`W_eq_neg_one_div_pi_mul_deriv_sub`),
    `\label{Lemma35}` (`W_one_div_two_pi_one`).
  - Section 4: parameter-space decomposition (`regionRa`, `regionRb`, `regionRc`, `regionRd`,
    `region_union_eq`) and hexagonal critical-point vanishing (`deriv_W_re_hexagonalPoint`,
    `deriv_W_im_hexagonalPoint`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05042

open Complex Filter Metric Module Set Topology
open MeasureTheory hiding IsFundamentalDomain
open scoped ComplexConjugate ContDiff MatrixGroups Modular Pointwise Real UpperHalfPlane

/-! ### 1. Lattice Energy Functional and Unit-Density Hexagonal Lattices -/

/-- The per-particle lattice energy $E_f(L) = \sum_{v \in L \setminus \{0\}} f(\|v\|^2)$ of a
$\mathbb{Z}$-submodule $L \subseteq E$ under a radial potential $f$, defined via
`ZLattice.latticeEnergy` on the squared-norm profile $r \mapsto f(r^2)$. -/
def latticeEnergy {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ) (L : Submodule ℤ E) : ℝ :=
  ZLattice.latticeEnergy (fun r ↦ f (r ^ 2)) L

/-- Definitional unfolding of `latticeEnergy`. -/
lemma latticeEnergy_def {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ) (L : Submodule ℤ E) :
    latticeEnergy f L = ∑' v : {x : L // x ≠ 0}, f (‖((v : L) : E)‖ ^ 2) := by
  rfl

/-- Representation of `latticeEnergy` as a series over all of $L$ with the origin omitted by a
conditional zero value. -/
theorem latticeEnergy_eq_tsum_ite {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ)
    (L : Submodule ℤ E) [DecidableEq L] :
    latticeEnergy f L = ∑' v : L, if v = 0 then 0 else f (‖(v : E)‖ ^ 2) := by
  rw [latticeEnergy_def]
  have hs := tsum_subtype {x : L | x ≠ 0} (fun v : L ↦ f (‖(v : E)‖ ^ 2))
  refine hs.trans (tsum_congr fun v ↦ ?_)
  by_cases hv : v = 0 <;> simp [Set.indicator, hv]

/-- Splitting a summable full lattice sum $\sum_{v \in L} f(\|v\|^2)$ into $f(0)$ plus
`latticeEnergy f L`. -/
theorem tsum_eq_zero_add_latticeEnergy {E : Type*} [NormedAddCommGroup E] {f : ℝ → ℝ}
    {L : Submodule ℤ E} (hf : Summable fun v : L ↦ f (‖(v : E)‖ ^ 2)) :
    (∑' v : L, f (‖(v : E)‖ ^ 2)) = f 0 + latticeEnergy f L := by
  classical
  rw [hf.tsum_eq_add_tsum_ite (0 : L), latticeEnergy_eq_tsum_ite]
  simp

/-- Invariance of `latticeEnergy` under pullback along a real linear isometry equivalence. -/
theorem latticeEnergy_comap_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → ℝ) (L : Submodule ℤ F)
    (e : E ≃ₗᵢ[ℝ] F) :
    latticeEnergy f (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) = latticeEnergy f L := by
  let φ : L ≃ₗ[ℤ] ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap :=
    ZLattice.comap_equiv ℝ L e.toLinearEquiv
  let ψ : {x : L // x ≠ 0} ≃
      {y : ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap // y ≠ 0} :=
    { toFun := fun x ↦ ⟨φ x.1, fun h ↦ x.2 (φ.injective (by simpa using h))⟩
      invFun := fun y ↦ ⟨φ.symm y.1, fun h ↦ y.2 (φ.symm.injective (by simpa using h))⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1) }
  rw [latticeEnergy_def, latticeEnergy_def, ← ψ.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  have hnorm : ‖(((ψ x : {y : ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap // y ≠ 0}) :
      ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) : E)‖ = ‖((x : L) : F)‖ := by
    change ‖((φ x.1 : ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) : E)‖ = ‖(x.1 : F)‖
    rw [ZLattice.comap_equiv_apply]
    exact e.symm.norm_map (x.1 : F)
  rw [hnorm]

/-- A lattice $L$ in a real inner product space $E$ is a unit-density hexagonal lattice if it is
isometric to the canonical complex hexagonal unit lattice $\Lambda_{z_0}$
at $z_0 = \frac{1}{2} + i\frac{\sqrt{3}}{2}$. -/
def IsUnitHexagonalLattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) : Prop :=
  ∃ e : E ≃ₗᵢ[ℝ] ℂ,
    ZLattice.comap ℝ UpperHalfPlane.hexagonalPoint.toUnitLattice
      e.toLinearEquiv.toLinearMap = L

/-- Definitional characterization of `IsUnitHexagonalLattice`. -/
lemma isUnitHexagonalLattice_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) :
    IsUnitHexagonalLattice L ↔
      ∃ e : E ≃ₗᵢ[ℝ] ℂ,
        ZLattice.comap ℝ UpperHalfPlane.hexagonalPoint.toUnitLattice
          e.toLinearEquiv.toLinearMap = L :=
  Iff.rfl

/-- The canonical complex lattice $\Lambda_{z_0}$ at `UpperHalfPlane.hexagonalPoint` is a
unit-density hexagonal lattice. -/
theorem isUnitHexagonalLattice_toUnitLattice_hexagonalPoint :
    IsUnitHexagonalLattice UpperHalfPlane.hexagonalPoint.toUnitLattice :=
  (isUnitHexagonalLattice_iff _).mpr ⟨LinearIsometryEquiv.refl ℝ ℂ, ZLattice.comap_refl ℝ _⟩

/-- Every unit-density hexagonal lattice has covolume $1$. -/
theorem IsUnitHexagonalLattice.covolume_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : IsUnitHexagonalLattice L) :
    ZLattice.covolume L = 1 := by
  obtain ⟨e, he⟩ := (isUnitHexagonalLattice_iff L).mp hL
  have hdet := ZLattice.det_comap UpperHalfPlane.hexagonalPoint.toUnitLattice e
  rw [he, ZLattice.det_def, ZLattice.det_def, UpperHalfPlane.covolume_toUnitLattice,
    one_pow] at hdet
  have hpos : 0 ≤ ZLattice.covolume L := (ZLattice.covolume_pos L volume).le
  nlinarith

/-- Every $2$-dimensional real inner product space admits a discrete full $\mathbb{Z}$-lattice of
covolume $1$ satisfying `IsUnitHexagonalLattice`. -/
theorem exists_unitHexagonalLattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : Module.finrank ℝ E = 2) :
    ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      ZLattice.covolume L = 1 ∧ IsUnitHexagonalLattice L := by
  let e : E ≃ₗᵢ[ℝ] ℂ :=
    (Complex.isometryOfOrthonormal ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim))).symm
  let L : Submodule ℤ E :=
    ZLattice.comap ℝ UpperHalfPlane.hexagonalPoint.toUnitLattice
      e.toContinuousLinearEquiv.toLinearMap
  have hdisc : DiscreteTopology L := inferInstance
  have hlat : IsZLattice ℝ L := inferInstance
  have hhex : IsUnitHexagonalLattice L := (isUnitHexagonalLattice_iff L).mpr ⟨e, rfl⟩
  exact ⟨L, hdisc, hlat, hhex.covolume_eq_one, hhex⟩

/-- Any unit-density hexagonal lattice has the same lattice energy as $\Lambda_{z_0}$. -/
theorem IsUnitHexagonalLattice.latticeEnergy_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Submodule ℤ E} (hL : IsUnitHexagonalLattice L) (f : ℝ → ℝ) :
    latticeEnergy f L = latticeEnergy f UpperHalfPlane.hexagonalPoint.toUnitLattice := by
  obtain ⟨e, rfl⟩ := (isUnitHexagonalLattice_iff L).mp hL
  exact latticeEnergy_comap_linearIsometryEquiv f _ e

/-! ### 2. Interaction Potentials -/

/-- Polynomial-Gaussian potential $r \mapsto (r - b / \alpha) e^{-\pi \alpha r}$. -/
def polyGaussPotential (b α r : ℝ) : ℝ :=
  (r - b / α) * Real.exp (-Real.pi * α * r)

/-- Unapplied definitional unfolding of `polyGaussPotential`. -/
lemma polyGaussPotential_def (b α : ℝ) :
    polyGaussPotential b α = fun r ↦ (r - b / α) * Real.exp (-Real.pi * α * r) := by
  rfl

@[simp]
theorem polyGaussPotential_apply (b α r : ℝ) :
    polyGaussPotential b α r = (r - b / α) * Real.exp (-Real.pi * α * r) := by
  rfl

/-- Pure monomial-Gaussian potential $r \mapsto r e^{-\pi \alpha r}$. -/
def purePolyGaussPotential (α r : ℝ) : ℝ :=
  r * Real.exp (-Real.pi * α * r)

/-- Unapplied definitional unfolding of `purePolyGaussPotential`. -/
lemma purePolyGaussPotential_def (α : ℝ) :
    purePolyGaussPotential α = fun r ↦ r * Real.exp (-Real.pi * α * r) := by
  rfl

@[simp]
theorem purePolyGaussPotential_apply (α r : ℝ) :
    purePolyGaussPotential α r = r * Real.exp (-Real.pi * α * r) := by
  rfl

@[simp]
theorem polyGaussPotential_zero (α : ℝ) :
    polyGaussPotential 0 α = purePolyGaussPotential α := by
  ext r
  simp

/-- Difference-of-Gaussians potential $r \mapsto e^{-\pi \alpha r} - b e^{-\pi a \alpha r}$. -/
def diffGaussPotential (a b α r : ℝ) : ℝ :=
  Real.exp (-Real.pi * α * r) - b * Real.exp (-Real.pi * a * α * r)

/-- Unapplied definitional unfolding of `diffGaussPotential`. -/
lemma diffGaussPotential_def (a b α : ℝ) :
    diffGaussPotential a b α =
      fun r ↦ Real.exp (-Real.pi * α * r) - b * Real.exp (-Real.pi * a * α * r) := by
  rfl

@[simp]
theorem diffGaussPotential_apply (a b α r : ℝ) :
    diffGaussPotential a b α r =
      Real.exp (-Real.pi * α * r) - b * Real.exp (-Real.pi * a * α * r) := by
  rfl

/-- Laplace-superposed difference-of-Gaussians potential
$f_{\alpha, P}(r) = \int_1^\infty (e^{-\pi \alpha x r} - b e^{-\pi a \alpha x r}) P(x)\,dx$. -/
def laplaceDiffGaussPotential (a b α : ℝ) (P : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ x in Set.Ioi (1 : ℝ),
    (Real.exp (-Real.pi * α * x * r) - b * Real.exp (-Real.pi * a * α * x * r)) * P x

/-- Unapplied definitional unfolding of `laplaceDiffGaussPotential`. -/
lemma laplaceDiffGaussPotential_def (a b α : ℝ) (P : ℝ → ℝ) :
    laplaceDiffGaussPotential a b α P = fun r ↦
      ∫ x in Set.Ioi (1 : ℝ),
        (Real.exp (-Real.pi * α * x * r) - b * Real.exp (-Real.pi * a * α * x * r)) * P x := by
  rfl

@[simp]
theorem laplaceDiffGaussPotential_apply (a b α : ℝ) (P : ℝ → ℝ) (r : ℝ) :
    laplaceDiffGaussPotential a b α P r =
      ∫ x in Set.Ioi (1 : ℝ),
        (Real.exp (-Real.pi * α * x * r) - b * Real.exp (-Real.pi * a * α * x * r)) * P x := by
  rfl

/-- Laplace-superposed polynomial-Gaussian potential
$g_{\alpha, P}(r) = \int_1^\infty (r x - b / \alpha) e^{-\pi \alpha x r} P(x)\,dx$. -/
def laplacePolyGaussPotential (b α : ℝ) (P : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ x in Set.Ioi (1 : ℝ), (r * x - b / α) * Real.exp (-Real.pi * α * x * r) * P x

/-- Unapplied definitional unfolding of `laplacePolyGaussPotential`. -/
lemma laplacePolyGaussPotential_def (b α : ℝ) (P : ℝ → ℝ) :
    laplacePolyGaussPotential b α P = fun r ↦
      ∫ x in Set.Ioi (1 : ℝ), (r * x - b / α) * Real.exp (-Real.pi * α * x * r) * P x := by
  rfl

@[simp]
theorem laplacePolyGaussPotential_apply (b α : ℝ) (P : ℝ → ℝ) (r : ℝ) :
    laplacePolyGaussPotential b α P r =
      ∫ x in Set.Ioi (1 : ℝ), (r * x - b / α) * Real.exp (-Real.pi * α * x * r) * P x := by
  rfl

/-- Difference-of-Yukawa potential
$h_\alpha(r) = \frac{e^{-\pi \alpha r}}{r} - b \frac{e^{-\pi a \alpha r}}{r}$. -/
def diffYukawaPotential (a b α r : ℝ) : ℝ :=
  Real.exp (-Real.pi * α * r) / r - b * (Real.exp (-Real.pi * a * α * r) / r)

/-- Unapplied definitional unfolding of `diffYukawaPotential`. -/
lemma diffYukawaPotential_def (a b α : ℝ) :
    diffYukawaPotential a b α =
      fun r ↦ Real.exp (-Real.pi * α * r) / r - b * (Real.exp (-Real.pi * a * α * r) / r) := by
  rfl

@[simp]
theorem diffYukawaPotential_apply (a b α r : ℝ) :
    diffYukawaPotential a b α r =
      Real.exp (-Real.pi * α * r) / r - b * (Real.exp (-Real.pi * a * α * r) / r) := by
  rfl

/-- Rational-Gaussian potential $I_\alpha(r) = e^{-\pi \alpha r} \frac{r}{r + b}$. -/
def rationalGaussPotential (b α r : ℝ) : ℝ :=
  Real.exp (-Real.pi * α * r) * (r / (r + b))

/-- Unapplied definitional unfolding of `rationalGaussPotential`. -/
lemma rationalGaussPotential_def (b α : ℝ) :
    rationalGaussPotential b α = fun r ↦ Real.exp (-Real.pi * α * r) * (r / (r + b)) := by
  rfl

@[simp]
theorem rationalGaussPotential_apply (b α r : ℝ) :
    rationalGaussPotential b α r = Real.exp (-Real.pi * α * r) * (r / (r + b)) := by
  rfl

/-! ### 3. The Reduced Functional $\mathcal{W}_b(\alpha; z)$ and Structural Identities -/

/-- The reduced polynomial-Gaussian lattice functional
$\mathcal{W}_b(\alpha; z) = \sum_{(m, n) \in \mathbb{Z}^2}
\left(\frac{|m z + n|^2}{\mathrm{Im}\, z} - \frac{b}{\alpha}\right)
e^{-\pi \alpha |m z + n|^2 / \mathrm{Im}\, z}$. -/
def W (b α : ℝ) (z : ℍ) : ℝ :=
  ∑' p : ℤ × ℤ,
    (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im - b / α) *
      Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im))

/-- Definitional unfolding of `W`. -/
lemma W_def (b α : ℝ) (z : ℍ) :
    W b α z =
      ∑' p : ℤ × ℤ,
        (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im - b / α) *
          Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) := by
  rfl

/-- Summability of the defining $\mathbb{Z}^2$ series of `W b α z` for $\alpha > 0$. -/
theorem summable_W_term {α : ℝ} (hα : 0 < α) (b : ℝ) (z : ℍ) :
    Summable fun p : ℤ × ℤ ↦
      (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im - b / α) *
        Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) := by
  have h1 : Summable fun p : ℤ × ℤ ↦
      (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im) *
        Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) := by
    simpa only [pow_one] using Real.summable_latticeTheta_norm_sq_div_im_pow_mul_exp 1 hα z
  have h0 := (Real.summable_latticeTheta_term hα z).mul_left (b / α)
  exact (h1.sub h0).congr fun p ↦ by simp only [sub_mul]

private lemma norm_toUnitLatticeEquiv_sq (z : ℍ) (p : ℤ × ℤ) :
    ‖((z.toUnitLatticeEquiv p : z.toUnitLattice) : ℂ)‖ ^ 2 =
      ‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im := by
  rw [UpperHalfPlane.coe_toUnitLatticeEquiv_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg z.im)), mul_pow, inv_pow,
    Real.sq_sqrt z.im_pos.le, inv_mul_eq_div]

private lemma W_eq_tsum_sub_mul_latticeTheta {α : ℝ} (hα : 0 < α) (b : ℝ) (z : ℍ) :
    W b α z =
      (∑' p : ℤ × ℤ,
        (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im) *
          Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im))) -
        b / α * Real.latticeTheta α z := by
  have h1 : Summable fun p : ℤ × ℤ ↦
      (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im) *
        Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) := by
    simpa only [pow_one] using Real.summable_latticeTheta_norm_sq_div_im_pow_mul_exp 1 hα z
  have h0 := (Real.summable_latticeTheta_term hα z).mul_left (b / α)
  rw [W_def, show (fun p : ℤ × ℤ ↦
        (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im - b / α) *
          Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im))) =
      fun p : ℤ × ℤ ↦
        (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im) *
          Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) -
        b / α * Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) by
    ext p; ring,
    h1.tsum_sub h0, tsum_mul_left, Real.latticeTheta_def]

/-- Exact bridge between `latticeEnergy` for `polyGaussPotential b α` on $\Lambda_z$ and `W`. -/
theorem latticeEnergy_polyGaussPotential_toUnitLattice {α : ℝ} (hα : 0 < α) (b : ℝ) (z : ℍ) :
    latticeEnergy (polyGaussPotential b α) z.toUnitLattice = W b α z + b / α := by
  have hp (p : ℤ × ℤ) :
      polyGaussPotential b α
          (‖((z.toUnitLatticeEquiv.toEquiv p : z.toUnitLattice) : ℂ)‖ ^ 2) =
        (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im - b / α) *
          Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) := by
    rw [LinearEquiv.coe_toEquiv, norm_toUnitLatticeEquiv_sq, polyGaussPotential_apply]
  have hsum : Summable fun v : z.toUnitLattice ↦ polyGaussPotential b α (‖(v : ℂ)‖ ^ 2) := by
    rw [← z.toUnitLatticeEquiv.toEquiv.summable_iff]
    exact (summable_W_term hα b z).congr fun p ↦ (hp p).symm
  have htsum : (∑' v : z.toUnitLattice, polyGaussPotential b α (‖(v : ℂ)‖ ^ 2)) = W b α z := by
    rw [← z.toUnitLatticeEquiv.toEquiv.tsum_eq, W_def]
    exact tsum_congr hp
  rw [tsum_eq_zero_add_latticeEnergy hsum, polyGaussPotential_apply] at htsum
  simp only [zero_sub, mul_zero, Real.exp_zero, mul_one] at htsum
  linarith

/-- Bridge between `latticeEnergy` for `polyGaussPotential b α` on any isometric pullback of
$\Lambda_z$ and `W b α z`. -/
theorem latticeEnergy_polyGaussPotential_eq_W_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℝ} (hα : 0 < α) (b : ℝ) {L : Submodule ℤ E} {z : ℍ}
    (e : E ≃ₗᵢ[ℝ] ℂ)
    (he : ZLattice.comap ℝ z.toUnitLattice e.toLinearEquiv.toLinearMap = L) :
    latticeEnergy (polyGaussPotential b α) L = W b α z + b / α := by
  rw [← he, latticeEnergy_comap_linearIsometryEquiv,
    latticeEnergy_polyGaussPotential_toUnitLattice hα b z]

/-- Exact bridge between `latticeEnergy` for `purePolyGaussPotential α` on $\Lambda_z$ and
`W 0 α z`. -/
theorem latticeEnergy_purePolyGaussPotential_toUnitLattice {α : ℝ} (hα : 0 < α) (z : ℍ) :
    latticeEnergy (purePolyGaussPotential α) z.toUnitLattice = W 0 α z := by
  rw [← polyGaussPotential_zero, latticeEnergy_polyGaussPotential_toUnitLattice hα 0 z, zero_div,
    add_zero]

/-- Exact bridge between `latticeEnergy` for `diffGaussPotential a b α` on $\Lambda_z$ and
`Real.latticeTheta`. -/
theorem latticeEnergy_diffGaussPotential_toUnitLattice {a α : ℝ} (ha : 0 < a) (hα : 0 < α)
    (b : ℝ) (z : ℍ) :
    latticeEnergy (diffGaussPotential a b α) z.toUnitLattice =
      Real.latticeTheta α z - b * Real.latticeTheta (a * α) z - (1 - b) := by
  have hs1 := Real.summable_latticeTheta_term hα z
  have hs2 := (Real.summable_latticeTheta_term (mul_pos ha hα) z).mul_left b
  have hterm (p : ℤ × ℤ) :
      diffGaussPotential a b α
          (‖((z.toUnitLatticeEquiv.toEquiv p : z.toUnitLattice) : ℂ)‖ ^ 2) =
        Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) -
          b * Real.exp (-Real.pi * (a * α) * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im)) := by
    rw [LinearEquiv.coe_toEquiv, norm_toUnitLatticeEquiv_sq, diffGaussPotential_apply]
    ring_nf
  have hsum : Summable fun v : z.toUnitLattice ↦ diffGaussPotential a b α (‖(v : ℂ)‖ ^ 2) := by
    rw [← z.toUnitLatticeEquiv.toEquiv.summable_iff]
    exact (hs1.sub hs2).congr fun p ↦ (hterm p).symm
  have htsum : (∑' v : z.toUnitLattice, diffGaussPotential a b α (‖(v : ℂ)‖ ^ 2)) =
      Real.latticeTheta α z - b * Real.latticeTheta (a * α) z := by
    rw [← z.toUnitLatticeEquiv.toEquiv.tsum_eq,
      tsum_congr hterm, hs1.tsum_sub hs2, tsum_mul_left, Real.latticeTheta_def,
      Real.latticeTheta_def]
  rw [tsum_eq_zero_add_latticeEnergy hsum, diffGaussPotential_apply] at htsum
  simp only [mul_zero, Real.exp_zero, mul_one] at htsum
  linarith

/-- Bridge between `latticeEnergy` for `diffGaussPotential a b α` on any isometric pullback of
$\Lambda_z$ and `Real.latticeTheta`. -/
theorem latticeEnergy_diffGaussPotential_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a α : ℝ} (ha : 0 < a) (hα : 0 < α) (b : ℝ) {L : Submodule ℤ E} {z : ℍ}
    (e : E ≃ₗᵢ[ℝ] ℂ)
    (he : ZLattice.comap ℝ z.toUnitLattice e.toLinearEquiv.toLinearMap = L) :
    latticeEnergy (diffGaussPotential a b α) L =
      Real.latticeTheta α z - b * Real.latticeTheta (a * α) z - (1 - b) := by
  rw [← he, latticeEnergy_comap_linearIsometryEquiv,
    latticeEnergy_diffGaussPotential_toUnitLattice ha hα b z]

/-- Linear deformation identity in the parameter $b$:
$\mathcal{W}_b(\alpha; z) = \mathcal{W}_{b_0}(\alpha; z) + \frac{b_0 - b}{\alpha}\theta(\alpha; z)$
for $\alpha > 0$. -/
theorem W_eq_add_latticeTheta {α : ℝ} (hα : 0 < α) (b b₀ : ℝ) (z : ℍ) :
    W b α z = W b₀ α z + (b₀ - b) / α * Real.latticeTheta α z := by
  rw [W_eq_tsum_sub_mul_latticeTheta hα b z, W_eq_tsum_sub_mul_latticeTheta hα b₀ z]
  ring

/-- Differential representation
$\mathcal{W}_b(\alpha; z) = -\frac{1}{\pi}\partial_\alpha \theta(\alpha; z)
- \frac{b}{\alpha}\theta(\alpha; z)$ for $\alpha > 0$. -/
theorem W_eq_neg_one_div_pi_mul_deriv_sub {α : ℝ} (hα : 0 < α) (b : ℝ) (z : ℍ) :
    W b α z =
      -(1 / Real.pi) * deriv (fun t : ℝ ↦ Real.latticeTheta t z) α -
        b / α * Real.latticeTheta α z := by
  rw [W_eq_tsum_sub_mul_latticeTheta hα b z, Real.deriv_latticeTheta_fst hα z]
  generalize (∑' p : ℤ × ℤ,
    (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im) *
      Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + p.2‖ ^ 2 / z.im))) = S
  field_simp [Real.pi_ne_zero]

/-- Identical vanishing $\mathcal{W}_{1/(2\pi)}(1; z) = 0$ for all $z \in \mathbb{H}$, proved by
differentiating the modular inversion formula $\theta(\alpha^{-1}; z) = \alpha \theta(\alpha; z)$
at $\alpha = 1$. -/
theorem W_one_div_two_pi_one (z : ℍ) : W (1 / (2 * Real.pi)) 1 z = 0 := by
  let φ : ℝ → ℝ := fun t ↦ Real.latticeTheta t z
  have hd : HasDerivAt φ (deriv φ 1) 1 :=
    (Real.hasDerivAt_latticeTheta_fst zero_lt_one z).differentiableAt.hasDerivAt
  have hd_inv : HasDerivAt (fun t : ℝ ↦ φ t⁻¹) (-deriv φ 1) 1 := by
    have hd1 : HasDerivAt φ (deriv φ 1) (1 : ℝ)⁻¹ := by simpa using hd
    have hinv1 : HasDerivAt Inv.inv (-1 : ℝ) 1 :=
      (hasDerivAt_inv (one_ne_zero (α := ℝ))).congr_deriv (by norm_num)
    simpa only [Function.comp_def, mul_neg_one] using hd1.comp (1 : ℝ) hinv1
  have hd_rhs : HasDerivAt (fun t : ℝ ↦ t * φ t) (φ 1 + deriv φ 1) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).fun_mul hd
  have heq : (fun t : ℝ ↦ φ t⁻¹) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ t * φ t := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with t ht
    exact Real.latticeTheta_inv ht z
  have hrel : -deriv φ 1 = φ 1 + deriv φ 1 := (hd_inv.congr_of_eventuallyEq heq.symm).unique hd_rhs
  have hderiv : deriv φ 1 = -(1 / 2) * φ 1 := by linarith
  rw [W_eq_neg_one_div_pi_mul_deriv_sub zero_lt_one (1 / (2 * Real.pi)) z]
  change -(1 / Real.pi) * deriv φ 1 - 1 / (2 * Real.pi) / 1 * φ 1 = 0
  rw [hderiv]
  field_simp [Real.pi_ne_zero]
  ring

/-! ### 4. Fundamental Domains, Extended Modular Symmetry Group $\mathcal{G}$, and Regions -/

/-- A set $D \subseteq \mathbb{H}$ is a fundamental domain associated to a set
$G \subseteq \mathrm{GL}_2(\mathbb{R})$ if $D$ is connected, every point of $\mathbb{H}$ has a
$G$-translate in $\overline{D}$, and any $G$-orbit relation inside $D$ is trivial up to $\pm I$. -/
def IsFundamentalDomain (G : Set (GL (Fin 2) ℝ)) (D : Set ℍ) : Prop :=
  IsConnected D ∧
    (∀ z : ℍ, ∃ g ∈ G, g • z ∈ closure D) ∧
    (∀ z₁ ∈ D, ∀ z₂ ∈ D, ∀ g ∈ G, g • z₁ = z₂ → z₁ = z₂ ∧ (g = 1 ∨ g = -1))

/-- Definitional unfolding of `IsFundamentalDomain`. -/
lemma isFundamentalDomain_iff (G : Set (GL (Fin 2) ℝ)) (D : Set ℍ) :
    IsFundamentalDomain G D ↔
      IsConnected D ∧
        (∀ z : ℍ, ∃ g ∈ G, g • z ∈ closure D) ∧
        (∀ z₁ ∈ D, ∀ z₂ ∈ D, ∀ g ∈ G, g • z₁ = z₂ → z₁ = z₂ ∧ (g = 1 ∨ g = -1)) :=
  Iff.rfl

/-- The modular group $\mathcal{S} = \mathrm{SL}_2(\mathbb{Z})$ embedded as a subgroup of
$\mathrm{GL}_2(\mathbb{R})$. -/
def groupS : Subgroup (GL (Fin 2) ℝ) :=
  (Matrix.SpecialLinearGroup.mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range

@[simp]
theorem mem_groupS_iff (g : GL (Fin 2) ℝ) :
    g ∈ groupS ↔ ∃ γ : SL(2, ℤ), (γ : GL (Fin 2) ℝ) = g :=
  Iff.rfl

/-- The extended modular symmetry group $\mathcal{G} \le \mathrm{GL}_2(\mathbb{R})$ generated by
$S : \tau \mapsto -1/\tau$, $T : \tau \mapsto \tau + 1$, and $J : \tau \mapsto -\bar{\tau}$. -/
def groupG : Subgroup (GL (Fin 2) ℝ) :=
  Subgroup.closure
    ({(ModularGroup.S : GL (Fin 2) ℝ), (ModularGroup.T : GL (Fin 2) ℝ), UpperHalfPlane.J} :
      Set (GL (Fin 2) ℝ))

/-- Definitional unfolding of `groupG`. -/
lemma groupG_def :
    groupG =
      Subgroup.closure
        ({(ModularGroup.S : GL (Fin 2) ℝ), (ModularGroup.T : GL (Fin 2) ℝ), UpperHalfPlane.J} :
          Set (GL (Fin 2) ℝ)) := by
  rfl

theorem S_mem_groupG : (ModularGroup.S : GL (Fin 2) ℝ) ∈ groupG :=
  Subgroup.subset_closure (by simp)

theorem T_mem_groupG : (ModularGroup.T : GL (Fin 2) ℝ) ∈ groupG :=
  Subgroup.subset_closure (by simp)

theorem J_mem_groupG : UpperHalfPlane.J ∈ groupG :=
  Subgroup.subset_closure (by simp)

/-- Every element of $\mathrm{SL}_2(\mathbb{Z})$ belongs to `groupG`. -/
theorem sl2_mem_groupG (γ : SL(2, ℤ)) : (γ : GL (Fin 2) ℝ) ∈ groupG := by
  have hle : (⊤ : Subgroup SL(2, ℤ)) ≤
      groupG.comap (Matrix.SpecialLinearGroup.mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ) := by
    rw [← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact S_mem_groupG
    · exact T_mem_groupG
  exact hle (Subgroup.mem_top γ)

private lemma J_mul_self : UpperHalfPlane.J * UpperHalfPlane.J = 1 := by
  simpa only [sq] using UpperHalfPlane.J_sq

private lemma J_inv_eq_self : UpperHalfPlane.J⁻¹ = UpperHalfPlane.J :=
  inv_eq_of_mul_eq_one_right J_mul_self

/-- Coset decomposition $\mathcal{G} = \mathrm{SL}_2(\mathbb{Z}) \cup
\mathrm{SL}_2(\mathbb{Z}) J$ inside $\mathrm{GL}_2(\mathbb{R})$. -/
theorem mem_groupG_iff (g : GL (Fin 2) ℝ) :
    g ∈ groupG ↔
      (∃ γ : SL(2, ℤ), (γ : GL (Fin 2) ℝ) = g) ∨
        (∃ γ : SL(2, ℤ), (γ : GL (Fin 2) ℝ) * UpperHalfPlane.J = g) := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rw [groupG_def] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact Or.inl ⟨ModularGroup.S, rfl⟩
      · exact Or.inl ⟨ModularGroup.T, rfl⟩
      · exact Or.inr ⟨1, by simp⟩
    | one => exact Or.inl ⟨1, by simp⟩
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨γ₁, rfl⟩ | ⟨γ₁, rfl⟩ <;> rcases ihy with ⟨γ₂, rfl⟩ | ⟨γ₂, rfl⟩
      · exact Or.inl ⟨γ₁ * γ₂, by simp⟩
      · exact Or.inr ⟨γ₁ * γ₂, by simp [mul_assoc]⟩
      · refine Or.inr ⟨γ₁ * Matrix.SpecialLinearGroup.conjJ γ₂, ?_⟩
        change Matrix.SpecialLinearGroup.mapGL ℝ (γ₁ * Matrix.SpecialLinearGroup.conjJ γ₂) *
            UpperHalfPlane.J =
          Matrix.SpecialLinearGroup.mapGL ℝ γ₁ * UpperHalfPlane.J *
            Matrix.SpecialLinearGroup.mapGL ℝ γ₂
        rw [map_mul, mul_assoc, ← Matrix.SpecialLinearGroup.J_mul_mapGL, ← mul_assoc]
      · refine Or.inl ⟨γ₁ * Matrix.SpecialLinearGroup.conjJ γ₂, ?_⟩
        change Matrix.SpecialLinearGroup.mapGL ℝ (γ₁ * Matrix.SpecialLinearGroup.conjJ γ₂) =
          Matrix.SpecialLinearGroup.mapGL ℝ γ₁ * UpperHalfPlane.J *
            (Matrix.SpecialLinearGroup.mapGL ℝ γ₂ * UpperHalfPlane.J)
        rw [map_mul, ← Matrix.SpecialLinearGroup.J_mul_mapGL_mul_J]
        simp only [mul_assoc]
    | inv x _ ihx =>
      rcases ihx with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
      · exact Or.inl ⟨γ⁻¹, by simp⟩
      · refine Or.inr ⟨Matrix.SpecialLinearGroup.conjJ γ⁻¹, ?_⟩
        change Matrix.SpecialLinearGroup.mapGL ℝ (Matrix.SpecialLinearGroup.conjJ γ⁻¹) *
            UpperHalfPlane.J =
          (Matrix.SpecialLinearGroup.mapGL ℝ γ * UpperHalfPlane.J)⁻¹
        rw [mul_inv_rev, J_inv_eq_self, ← map_inv, Matrix.SpecialLinearGroup.J_mul_mapGL]
  · rintro (⟨γ, rfl⟩ | ⟨γ, rfl⟩)
    · exact sl2_mem_groupG γ
    · exact groupG.mul_mem (sl2_mem_groupG γ) J_mem_groupG

private def stripAboveArcMap (p : ℝ × ℝ) : ℍ :=
  UpperHalfPlane.ofComplex ((p.1 : ℂ) + ((Real.sqrt (1 - p.1 ^ 2) + p.2 : ℝ) : ℂ) * Complex.I)

private lemma coe_stripAboveArcMap {p : ℝ × ℝ}
    (hp : 0 < Real.sqrt (1 - p.1 ^ 2) + p.2) :
    (stripAboveArcMap p : ℂ) =
      (p.1 : ℂ) + ((Real.sqrt (1 - p.1 ^ 2) + p.2 : ℝ) : ℂ) * Complex.I := by
  rw [stripAboveArcMap, UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hp)]

private lemma stripAboveArcMap_image_eq {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) :
    stripAboveArcMap '' (Ioo a b ×ˢ Ioi (0 : ℝ)) =
      {z : ℍ | 1 < Complex.normSq (z : ℂ) ∧ a < z.re ∧ z.re < b} := by
  ext z
  constructor
  · rintro ⟨⟨x, t⟩, ⟨⟨hxa, hxb⟩, ht⟩, rfl⟩
    dsimp only at hxa hxb ht
    have hx1 : 0 ≤ 1 - x ^ 2 := by nlinarith
    have hy : 0 < Real.sqrt (1 - x ^ 2) + t := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) ht
    have hcoe := coe_stripAboveArcMap (p := (x, t)) hy
    have hre : (stripAboveArcMap (x, t)).re = x := by
      rw [← UpperHalfPlane.coe_re, hcoe]; simp
    refine ⟨?_, by rwa [hre], by rwa [hre]⟩
    rw [hcoe, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    rw [← sq, ← sq, add_sq, Real.sq_sqrt hx1]
    linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (1 - x ^ 2))) ht.le,
      sq_pos_of_pos ht]
  · rintro ⟨hnorm, hza, hzb⟩
    have hx1 : 0 ≤ 1 - z.re ^ 2 := by nlinarith
    let s : ℝ := Real.sqrt (1 - z.re ^ 2)
    have hs_sq : s ^ 2 = 1 - z.re ^ 2 := Real.sq_sqrt hx1
    have hnorm' : 1 < z.re ^ 2 + z.im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using hnorm
    have hs_lt : s < z.im := by
      nlinarith [Real.sqrt_nonneg (1 - z.re ^ 2), z.im_pos]
    refine ⟨(z.re, z.im - s), ⟨⟨hza, hzb⟩, sub_pos.mpr hs_lt⟩, ?_⟩
    dsimp only [stripAboveArcMap, s]
    rw [add_sub_cancel, UpperHalfPlane.re_add_im, UpperHalfPlane.ofComplex_apply]

private lemma isConnected_stripAboveArc {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsConnected {z : ℍ | 1 < Complex.normSq (z : ℂ) ∧ a < z.re ∧ z.re < b} := by
  let S : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioi (0 : ℝ)
  have hS_conn : IsConnected S :=
    ⟨⟨((a + b) / 2, 1), ⟨by linarith, by linarith⟩, zero_lt_one⟩,
      ((convex_Ioo a b).prod (convex_Ioi 0)).isPreconnected⟩
  have hΦ_cont : ContinuousOn stripAboveArcMap S := by
    rw [UpperHalfPlane.isOpenEmbedding_coe.continuousOn_iff]
    refine (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦
        (p.1 : ℂ) + ((Real.sqrt (1 - p.1 ^ 2) + p.2 : ℝ) : ℂ) * Complex.I)
      (by fun_prop)).congr fun p hp ↦ ?_
    exact coe_stripAboveArcMap (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hp.2)
  rw [← stripAboveArcMap_image_eq ha hb]
  exact hS_conn.image stripAboveArcMap hΦ_cont

/-- The open fundamental domain
$\mathcal{D}_{\mathcal{S}} = \{z \in \mathbb{H} : |z| > 1,\; -\frac{1}{2} < \mathrm{Re}\, z <
\frac{1}{2}\}$ associated to the modular group $\mathcal{S}$. -/
def fdS : Set ℍ :=
  ModularGroup.fdo

/-- Definitional unfolding of `fdS`. -/
lemma fdS_def : fdS = ModularGroup.fdo := by
  rfl

@[simp]
theorem mem_fdS_iff (z : ℍ) :
    z ∈ fdS ↔ 1 < Complex.normSq (z : ℂ) ∧ |z.re| < 1 / 2 :=
  Iff.rfl

theorem isOpen_fdS : IsOpen fdS :=
  ModularGroup.isOpen_fdo

theorem closure_fdS_eq_fd : closure fdS = ModularGroup.fd :=
  ModularGroup.fd_eq_closure_fdo.symm

/-- `fdS` is a fundamental domain associated to `groupS`. -/
theorem isFundamentalDomain_fdS : IsFundamentalDomain (groupS : Set (GL (Fin 2) ℝ)) fdS := by
  refine ⟨?_, ?_, ?_⟩
  · have heq :
        fdS = {z : ℍ | 1 < Complex.normSq (z : ℂ) ∧ (-1 / 2 : ℝ) < z.re ∧ z.re < 1 / 2} := by
      ext z
      simp only [mem_fdS_iff, mem_ofPred_eq, abs_lt, neg_div]
    rw [heq]
    exact isConnected_stripAboveArc (by norm_num) (by norm_num) (by norm_num)
  · intro z
    obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd z
    refine ⟨(γ : GL (Fin 2) ℝ), ⟨γ, rfl⟩, ?_⟩
    rwa [← ModularGroup.sl_moeb, closure_fdS_eq_fd]
  · rintro z₁ hz₁ z₂ hz₂ g ⟨γ, rfl⟩ hgz
    change ((γ : GL (Fin 2) ℝ) • z₁) = z₂ at hgz
    rw [← ModularGroup.sl_moeb] at hgz
    have hγ := ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz₁ (hgz ▸ hz₂)
    rcases hγ with rfl | rfl
    · exact ⟨by simpa using hgz, Or.inl (map_one _)⟩
    · refine ⟨by simpa using hgz, Or.inr ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

/-- The open fundamental domain
$\mathcal{D}_{\mathcal{G}} = \{z \in \mathbb{H} : |z| > 1,\; 0 < \mathrm{Re}\, z < \frac{1}{2}\}$
associated to the extended modular symmetry group $\mathcal{G}$. -/
def fdG : Set ℍ :=
  {z : ℍ | 1 < Complex.normSq (z : ℂ) ∧ 0 < z.re ∧ z.re < 1 / 2}

/-- Definitional unfolding of `fdG`. -/
lemma fdG_def : fdG = {z : ℍ | 1 < Complex.normSq (z : ℂ) ∧ 0 < z.re ∧ z.re < 1 / 2} := by
  rfl

@[simp]
theorem mem_fdG_iff (z : ℍ) :
    z ∈ fdG ↔ 1 < Complex.normSq (z : ℂ) ∧ 0 < z.re ∧ z.re < 1 / 2 :=
  Iff.rfl

theorem isOpen_fdG : IsOpen fdG :=
  (isOpen_lt continuous_const (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)).inter
    ((isOpen_lt continuous_const UpperHalfPlane.continuous_re).inter
      (isOpen_lt UpperHalfPlane.continuous_re continuous_const))

theorem fdG_subset_fdS : fdG ⊆ fdS := fun z ⟨h1, h2, h3⟩ ↦
  ⟨h1, abs_lt.mpr ⟨by linarith, h3⟩⟩

/-- Every point $z \in \mathcal{D}_{\mathcal{G}}$ satisfies
$\mathrm{Im}\, z > \frac{\sqrt{3}}{2}$. -/
theorem im_gt_sqrt_three_div_two_of_mem_fdG {z : ℍ} (hz : z ∈ fdG) :
    Real.sqrt 3 / 2 < z.im := by
  have hsq := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo (fdG_subset_fdS hz)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [z.im_pos, Real.sqrt_nonneg 3]

/-- Characterization of the closure $\overline{\mathcal{D}_{\mathcal{G}}} =
\{z \in \mathbb{H} : |z| \ge 1,\; 0 \le \mathrm{Re}\, z \le \frac{1}{2}\}$. -/
theorem closure_fdG_eq :
    closure fdG = {z : ℍ | 1 ≤ Complex.normSq (z : ℂ) ∧ 0 ≤ z.re ∧ z.re ≤ 1 / 2} := by
  have hclosed : IsClosed {z : ℍ | 1 ≤ Complex.normSq (z : ℂ) ∧ 0 ≤ z.re ∧ z.re ≤ 1 / 2} :=
    (isClosed_le continuous_const
      (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)).inter
      ((isClosed_le continuous_const UpperHalfPlane.continuous_re).inter
        (isClosed_le UpperHalfPlane.continuous_re continuous_const))
  refine subset_antisymm
    (hclosed.closure_subset_iff.mpr fun z hz ↦ ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) ?_
  intro z ⟨hnorm, hz0, hzhalf⟩
  let S₀ : Set (ℝ × ℝ) := Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi (0 : ℝ)
  let S₁ : Set (ℝ × ℝ) := Icc (0 : ℝ) (1 / 2) ×ˢ Ici (0 : ℝ)
  have hS_cl : closure S₀ = S₁ := by
    rw [closure_prod_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2), closure_Ioi]
  have hΦ_cont : ContinuousOn stripAboveArcMap S₁ := by
    rw [UpperHalfPlane.isOpenEmbedding_coe.continuousOn_iff]
    refine (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦
        (p.1 : ℂ) + ((Real.sqrt (1 - p.1 ^ 2) + p.2 : ℝ) : ℂ) * Complex.I)
      (by fun_prop)).congr fun p ⟨⟨hp0, hphalf⟩, hpt⟩ ↦ ?_
    have hpos : 0 < 1 - p.1 ^ 2 := by nlinarith
    exact coe_stripAboveArcMap (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hpos) hpt)
  have himg : stripAboveArcMap '' S₀ = fdG :=
    stripAboveArcMap_image_eq (by norm_num) (by norm_num)
  have hnorm' : 1 ≤ z.re ^ 2 + z.im ^ 2 := by simpa [Complex.normSq_apply, sq] using hnorm
  have hs_le : Real.sqrt (1 - z.re ^ 2) ≤ z.im :=
    Real.sqrt_le_iff.mpr ⟨z.im_pos.le, by linarith⟩
  let p₀ : ℝ × ℝ := (z.re, z.im - Real.sqrt (1 - z.re ^ 2))
  have hp₀_S₁ : p₀ ∈ S₁ := ⟨⟨hz0, hzhalf⟩, sub_nonneg.mpr hs_le⟩
  have hp₀_eq : stripAboveArcMap p₀ = z := by
    dsimp only [stripAboveArcMap, p₀]
    rw [add_sub_cancel, UpperHalfPlane.re_add_im, UpperHalfPlane.ofComplex_apply]
  have hΦ_cl : ContinuousOn stripAboveArcMap (closure S₀) := hS_cl.symm ▸ hΦ_cont
  rw [← hp₀_eq, ← himg]
  exact hΦ_cl.image_closure ⟨p₀, hS_cl.symm ▸ hp₀_S₁, rfl⟩

/-- Equivalence between $z \in \overline{\mathcal{D}_{\mathcal{G}}}$ and
$z \in \mathcal{D} \cap \{\mathrm{Re}\, z \ge 0\}$. -/
theorem mem_closure_fdG_iff_mem_fd_and_re_nonneg (z : ℍ) :
    z ∈ closure fdG ↔ z ∈ ModularGroup.fd ∧ 0 ≤ z.re := by
  rw [closure_fdG_eq]
  simp only [ModularGroup.fd, mem_ofPred_eq, abs_le]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, by linarith, h3⟩, h2⟩
  · rintro ⟨⟨h1, _, h3⟩, h2⟩
    exact ⟨h1, h2, h3⟩

/-- Every unit-covolume full lattice in a $2$-dimensional real inner product space is isometric to
$\Lambda_z$ for some $z \in \overline{\mathcal{D}_{\mathcal{G}}}$. -/
theorem exists_closure_fdG_comap_toUnitLattice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : Module.finrank ℝ E = 2) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hcov : ZLattice.covolume L = 1) :
    ∃ (z : ℍ) (e : E ≃ₗᵢ[ℝ] ℂ),
      z ∈ closure fdG ∧
        ZLattice.comap ℝ z.toUnitLattice e.toLinearEquiv.toLinearMap = L := by
  obtain ⟨z, e, hz_fd, hz_re, he⟩ := ZLattice.exists_linearIsometryEquiv_toUnitLattice hdim L
  rw [hcov, Real.sqrt_one, inv_one, one_smul] at he
  exact ⟨z, e, (mem_closure_fdG_iff_mem_fd_and_re_nonneg z).mpr ⟨hz_fd, hz_re⟩, he⟩

/-- Every point $z \in \overline{\mathcal{D}_{\mathcal{G}}}$ satisfies
$\mathrm{Im}\, z \ge \frac{\sqrt{3}}{2}$. -/
theorem im_ge_sqrt_three_div_two_of_mem_closure_fdG {z : ℍ} (hz : z ∈ closure fdG) :
    Real.sqrt 3 / 2 ≤ z.im := by
  have hfd := ((mem_closure_fdG_iff_mem_fd_and_re_nonneg z).mp hz).1
  have hsq := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hfd
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [z.im_pos, Real.sqrt_nonneg 3]

/-- Every point of $\mathbb{H}$ can be moved into $\overline{\mathcal{D}_{\mathcal{G}}}$ by an
element of `groupG`. -/
theorem exists_groupG_smul_mem_closure_fdG (z : ℍ) :
    ∃ g ∈ groupG, g • z ∈ closure fdG := by
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd z
  by_cases hre : 0 ≤ (γ • z).re
  · refine ⟨(γ : GL (Fin 2) ℝ), sl2_mem_groupG γ, ?_⟩
    rw [← ModularGroup.sl_moeb, mem_closure_fdG_iff_mem_fd_and_re_nonneg]
    exact ⟨hγ, hre⟩
  · refine ⟨UpperHalfPlane.J * (γ : GL (Fin 2) ℝ),
      groupG.mul_mem J_mem_groupG (sl2_mem_groupG γ), ?_⟩
    rw [mul_smul, ← ModularGroup.sl_moeb, closure_fdG_eq]
    have hnorm : Complex.normSq ((UpperHalfPlane.J • (γ • z) : ℍ) : ℂ) =
        Complex.normSq ((γ • z : ℍ) : ℂ) := by
      rw [UpperHalfPlane.coe_J_smul, Complex.normSq_neg, Complex.normSq_conj]
    refine ⟨hnorm ▸ hγ.1, ?_, ?_⟩
    · rw [UpperHalfPlane.J_smul_re]; linarith
    · rw [UpperHalfPlane.J_smul_re]; linarith [(abs_le.mp hγ.2).1]

/-- `fdG` is a fundamental domain associated to `groupG`. -/
theorem isFundamentalDomain_fdG : IsFundamentalDomain (groupG : Set (GL (Fin 2) ℝ)) fdG := by
  refine ⟨isConnected_stripAboveArc (by norm_num) (by norm_num) (by norm_num),
    exists_groupG_smul_mem_closure_fdG, ?_⟩
  intro z₁ hz₁ z₂ hz₂ g hg hgz
  rcases (mem_groupG_iff g).mp hg with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
  · exact isFundamentalDomain_fdS.2.2 z₁ (fdG_subset_fdS hz₁) z₂ (fdG_subset_fdS hz₂)
      (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩ hgz
  · exfalso
    rw [mul_smul, ← ModularGroup.sl_moeb] at hgz
    have hw₁ : UpperHalfPlane.J • z₁ ∈ ModularGroup.fdo := by
      refine ⟨?_, ?_⟩
      · rw [UpperHalfPlane.coe_J_smul, Complex.normSq_neg, Complex.normSq_conj]
        exact hz₁.1
      · rw [UpperHalfPlane.J_smul_re, abs_neg, abs_of_pos hz₁.2.1]
        exact hz₁.2.2
    have heq := ModularGroup.eq_smul_self_of_mem_fdo_mem_fdo hw₁ (hgz ▸ fdG_subset_fdS hz₂)
    have hre : (UpperHalfPlane.J • z₁).re = z₂.re := by rw [heq, hgz]
    rw [UpperHalfPlane.J_smul_re] at hre
    linarith [hz₁.2.1, hz₂.2.1]

/-- The right boundary vertical ray
$\Gamma = \{z \in \mathbb{H} : \mathrm{Re}\, z = \frac{1}{2},\; \mathrm{Im}\, z \ge
\frac{\sqrt{3}}{2}\}$. -/
def verticalLine : Set ℍ :=
  {z : ℍ | z.re = 1 / 2 ∧ Real.sqrt 3 / 2 ≤ z.im}

/-- Definitional unfolding of `verticalLine`. -/
lemma verticalLine_def :
    verticalLine = {z : ℍ | z.re = 1 / 2 ∧ Real.sqrt 3 / 2 ≤ z.im} := by
  rfl

@[simp]
theorem mem_verticalLine_iff (z : ℍ) :
    z ∈ verticalLine ↔ z.re = 1 / 2 ∧ Real.sqrt 3 / 2 ≤ z.im :=
  Iff.rfl

theorem hexagonalPoint_mem_verticalLine : UpperHalfPlane.hexagonalPoint ∈ verticalLine :=
  ⟨UpperHalfPlane.hexagonalPoint_re, UpperHalfPlane.hexagonalPoint_im.ge⟩

theorem verticalLine_subset_closure_fdG : verticalLine ⊆ closure fdG := by
  intro z ⟨hre, him⟩
  rw [closure_fdG_eq]
  refine ⟨?_, by linarith, by linarith⟩
  rw [Complex.normSq_apply]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hre]
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

theorem ofComplex_half_add_im_mem_verticalLine {y : ℝ} (hy : Real.sqrt 3 / 2 ≤ y) :
    UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (y : ℂ) * Complex.I) ∈ verticalLine := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  have him : 0 < (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I).im := by simpa using hy_pos
  rw [mem_verticalLine_iff, UpperHalfPlane.ofComplex_apply_of_im_pos him]
  exact ⟨by simp, by simpa using hy⟩

theorem ofComplex_half_add_sqrt_three_div_two_eq_hexagonalPoint :
    UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I) =
      UpperHalfPlane.hexagonalPoint := by
  have him : 0 < (((1 / 2 : ℝ) : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I).im := by
    simp [Real.sqrt_pos]
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him, UpperHalfPlane.coe_hexagonalPoint]
  push_cast
  ring

theorem eq_ofComplex_half_add_im_of_mem_verticalLine {z : ℍ} (hz : z ∈ verticalLine) :
    z = UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (z.im : ℂ) * Complex.I) := by
  conv_lhs => rw [← UpperHalfPlane.ofComplex_apply z, ← UpperHalfPlane.re_add_im z, hz.1]

/-- First parameter subregion
$\mathcal{R}_a = \{(\alpha, y) \in \mathbb{R}^2 : 1 \le \alpha \le \frac{6}{5},\;
\frac{\sqrt{3}}{2} \le y \le 1\}$. -/
def regionRa : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 1 ≤ p.1 ∧ p.1 ≤ 6 / 5 ∧ Real.sqrt 3 / 2 ≤ p.2 ∧ p.2 ≤ 1}

/-- Second parameter subregion
$\mathcal{R}_b = \{(\alpha, y) \in \mathbb{R}^2 : 1 \le \alpha \le \frac{6}{5},\; y \ge 1\}$. -/
def regionRb : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 1 ≤ p.1 ∧ p.1 ≤ 6 / 5 ∧ 1 ≤ p.2}

/-- Third parameter subregion
$\mathcal{R}_c = \{(\alpha, y) \in \mathbb{R}^2 : \alpha \ge \frac{6}{5},\;
y \ge \frac{5}{6}\alpha\}$. -/
def regionRc : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 6 / 5 ≤ p.1 ∧ 5 / 6 * p.1 ≤ p.2}

/-- Fourth parameter subregion
$\mathcal{R}_d = \{(\alpha, y) \in \mathbb{R}^2 : \alpha \ge \frac{6}{5},\;
\frac{\sqrt{3}}{2} \le y \le \frac{5}{6}\alpha\}$. -/
def regionRd : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 6 / 5 ≤ p.1 ∧ Real.sqrt 3 / 2 ≤ p.2 ∧ p.2 ≤ 5 / 6 * p.1}

@[simp]
theorem mem_regionRa_iff (p : ℝ × ℝ) :
    p ∈ regionRa ↔ 1 ≤ p.1 ∧ p.1 ≤ 6 / 5 ∧ Real.sqrt 3 / 2 ≤ p.2 ∧ p.2 ≤ 1 :=
  Iff.rfl

@[simp]
theorem mem_regionRb_iff (p : ℝ × ℝ) :
    p ∈ regionRb ↔ 1 ≤ p.1 ∧ p.1 ≤ 6 / 5 ∧ 1 ≤ p.2 :=
  Iff.rfl

@[simp]
theorem mem_regionRc_iff (p : ℝ × ℝ) :
    p ∈ regionRc ↔ 6 / 5 ≤ p.1 ∧ 5 / 6 * p.1 ≤ p.2 :=
  Iff.rfl

@[simp]
theorem mem_regionRd_iff (p : ℝ × ℝ) :
    p ∈ regionRd ↔ 6 / 5 ≤ p.1 ∧ Real.sqrt 3 / 2 ≤ p.2 ∧ p.2 ≤ 5 / 6 * p.1 :=
  Iff.rfl

/-- Exhaustive covering $\mathcal{R}_a \cup \mathcal{R}_b \cup \mathcal{R}_c \cup \mathcal{R}_d =
\{(\alpha, y) \in \mathbb{R}^2 : \alpha \ge 1,\; y \ge \frac{\sqrt{3}}{2}\}$. -/
theorem region_union_eq :
    regionRa ∪ regionRb ∪ regionRc ∪ regionRd =
      {p : ℝ × ℝ | 1 ≤ p.1 ∧ Real.sqrt 3 / 2 ≤ p.2} := by
  have hsqrt : Real.sqrt 3 / 2 ≤ 1 := by
    have hle : Real.sqrt 3 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  ext ⟨α, y⟩
  simp only [mem_union, mem_regionRa_iff, mem_regionRb_iff, mem_regionRc_iff, mem_regionRd_iff,
    mem_ofPred_eq]
  constructor
  · rintro (((⟨h1, _, h3, _⟩ | ⟨h1, _, h3⟩) | ⟨h1, h2⟩) | ⟨h1, h2, _⟩)
    · exact ⟨h1, h3⟩
    · exact ⟨h1, hsqrt.trans h3⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, h2⟩
  · rintro ⟨hα, hy⟩
    rcases le_total α (6 / 5) with hα_hi | hα_lo
    · rcases le_total y 1 with hy1 | hy1
      · exact Or.inl (Or.inl (Or.inl ⟨hα, hα_hi, hy, hy1⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hα, hα_hi, hy1⟩))
    · rcases le_total (5 / 6 * α) y with hy_hi | hy_lo
      · exact Or.inl (Or.inr ⟨hα_lo, hy_hi⟩)
      · exact Or.inr ⟨hα_lo, hy, hy_lo⟩

/-! ### 5. $\mathcal{G}$-Invariance, Joint Smoothness, and Hexagonal Critical Point of `W` -/

/-- Symmetry of `Real.latticeTheta` under the extended modular group `groupG` for $s > 0$. -/
theorem latticeTheta_groupG_smul {s : ℝ} (hs : 0 < s) {g : GL (Fin 2) ℝ} (hg : g ∈ groupG)
    (z : ℍ) :
    Real.latticeTheta s (g • z) = Real.latticeTheta s z := by
  have hhas : ∀ z' : ℍ,
      HasSum (fun p : ℤ × ℤ ↦
        Real.exp (-Real.pi * s * (‖(p.1 : ℂ) * ↑(g • z') + p.2‖ ^ 2 / (g • z').im)))
        (Real.latticeTheta s z') := by
    rw [groupG_def] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl <;> intro z'
      · rw [← ModularGroup.sl_moeb, ← Real.latticeTheta_smul s ModularGroup.S z']
        exact Real.hasSum_latticeTheta hs (ModularGroup.S • z')
      · rw [← ModularGroup.sl_moeb, ← Real.latticeTheta_smul s ModularGroup.T z']
        exact Real.hasSum_latticeTheta hs (ModularGroup.T • z')
      · rw [← Real.latticeTheta_J_smul s z']
        exact Real.hasSum_latticeTheta hs (UpperHalfPlane.J • z')
    | one =>
      intro z'
      simpa only [one_smul] using Real.hasSum_latticeTheta hs z'
    | mul x y _ _ ihx ihy =>
      intro z'
      rw [mul_smul, ← (ihy z').tsum_eq, ← Real.latticeTheta_def]
      exact ihx (y • z')
    | inv x _ ihx =>
      intro z'
      have heq : Real.latticeTheta s (x⁻¹ • z') = Real.latticeTheta s z' := by
        have h1 := ihx (x⁻¹ • z')
        rw [smul_inv_smul] at h1
        exact h1.unique (Real.hasSum_latticeTheta hs z')
      rw [← heq]
      exact Real.hasSum_latticeTheta hs (x⁻¹ • z')
  rw [Real.latticeTheta_def]
  exact (hhas z).tsum_eq

/-- Symmetry of `W` under the extended modular group `groupG` for $\alpha > 0$. -/
theorem W_groupG_smul {α : ℝ} (hα : 0 < α) (b : ℝ) {g : GL (Fin 2) ℝ} (hg : g ∈ groupG)
    (z : ℍ) :
    W b α (g • z) = W b α z := by
  have hev : (fun t : ℝ ↦ Real.latticeTheta t (g • z)) =ᶠ[𝓝 α]
      fun t : ℝ ↦ Real.latticeTheta t z := by
    filter_upwards [isOpen_Ioi.mem_nhds hα] with t ht
    exact latticeTheta_groupG_smul ht hg z
  rw [W_eq_neg_one_div_pi_mul_deriv_sub hα b (g • z), W_eq_neg_one_div_pi_mul_deriv_sub hα b z,
    hev.deriv_eq, latticeTheta_groupG_smul hα hg z]

/-- Modular invariance of `W` under $\mathrm{SL}_2(\mathbb{Z})$ for $\alpha > 0$. -/
theorem W_smul_sl2 {α : ℝ} (hα : 0 < α) (b : ℝ) (γ : SL(2, ℤ)) (z : ℍ) :
    W b α (γ • z) = W b α z := by
  rw [ModularGroup.sl_moeb]
  exact W_groupG_smul hα b (sl2_mem_groupG γ) z

/-- Reflection invariance of `W` under $J : z \mapsto -\bar{z}$ for $\alpha > 0$. -/
theorem W_J_smul {α : ℝ} (hα : 0 < α) (b : ℝ) (z : ℍ) :
    W b α (UpperHalfPlane.J • z) = W b α z :=
  W_groupG_smul hα b J_mem_groupG z

/-- Joint $C^\infty$ smoothness of $(\alpha, x, y) \mapsto \mathcal{W}_b(\alpha; x + i y)$ on
$(0, \infty) \times \mathbb{R} \times (0, \infty)$. -/
theorem contDiffOn_W (b : ℝ) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ × ℝ ↦
        W b q.1 (UpperHalfPlane.ofComplex ((q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I)))
      (Set.Ioi 0 ×ˢ Set.univ ×ˢ Set.Ioi 0) := by
  let Ω : Set (ℝ × ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.univ ×ˢ Set.Ioi 0
  have hΩ_open : IsOpen Ω := isOpen_Ioi.prod (isOpen_univ.prod isOpen_Ioi)
  let Θ : ℝ × ℝ × ℝ → ℝ := fun q ↦
    Real.latticeTheta q.1 (UpperHalfPlane.ofComplex ((q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I))
  have hΘ : ContDiffOn ℝ ∞ Θ Ω := Real.contDiffOn_latticeTheta
  have hfd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ fderivWithin ℝ Θ Ω q (1, (0, 0))) Ω :=
    (ContinuousLinearMap.apply ℝ ℝ (1, ((0 : ℝ), (0 : ℝ)))).contDiff.comp_contDiffOn
      (hΘ.fderivWithin hΩ_open.uniqueDiffOn (by simp))
  have hterm1 : ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ × ℝ ↦ -(1 / Real.pi) * fderivWithin ℝ Θ Ω q (1, (0, 0))) Ω :=
    contDiffOn_const.mul hfd
  have hterm2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ b / q.1 * Θ q) Ω :=
    (contDiffOn_const.div contDiffOn_fst fun q (hq : q ∈ Ω) ↦ ne_of_gt hq.1).mul hΘ
  refine (hterm1.sub hterm2).congr fun q hq ↦ ?_
  have hα : 0 < q.1 := hq.1
  have hΘ_diff : DifferentiableAt ℝ Θ q :=
    (hΘ.contDiffAt (hΩ_open.mem_nhds hq)).differentiableAt (by simp)
  let γ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (t, q.2)
  have hγ : HasDerivAt γ (1, 0) q.1 := (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hΘ_fderiv : HasFDerivAt Θ (fderiv ℝ Θ q) (γ q.1) := hΘ_diff.hasFDerivAt
  have hdir : HasDerivAt (Θ ∘ γ) (fderiv ℝ Θ q (1, 0)) q.1 :=
    hΘ_fderiv.comp_hasDerivAt q.1 hγ
  have hderiv_eq : deriv (fun t : ℝ ↦
      Real.latticeTheta t (UpperHalfPlane.ofComplex ((q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I)))
      q.1 = fderivWithin ℝ Θ Ω q (1, (0, 0)) := by
    rw [fderivWithin_of_isOpen hΩ_open hq]
    exact hdir.deriv
  rw [W_eq_neg_one_div_pi_mul_deriv_sub hα b _, hderiv_eq]

/-- Smoothness of $\alpha \mapsto \mathcal{W}_b(\alpha; z)$ on $(0, \infty)$ for fixed
$z \in \mathbb{H}$. -/
theorem contDiffOn_W_fst (b : ℝ) (z : ℍ) :
    ContDiffOn ℝ ∞ (fun α : ℝ ↦ W b α z) (Set.Ioi 0) :=
  ((contDiffOn_W b).comp
    (contDiff_id.prodMk ((contDiff_const (c := z.re)).prodMk
      (contDiff_const (c := z.im)))).contDiffOn
    fun _ hα ↦ ⟨hα, mem_univ _, z.im_pos⟩).congr fun α _ ↦ by
      simp only [Function.comp_apply, id_eq, UpperHalfPlane.re_add_im z,
        UpperHalfPlane.ofComplex_apply]

/-- Smoothness of $x \mapsto \mathcal{W}_b(\alpha; x + i y)$ on $\mathbb{R}$ for $\alpha > 0$
and $y > 0$. -/
theorem contDiff_W_re (b : ℝ) {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ W b α (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * Complex.I))) :=
  contDiffOn_univ.mp <| ((contDiffOn_W b).comp
    ((contDiff_const (c := α)).prodMk (contDiff_id.prodMk (contDiff_const (c := y)))).contDiffOn
    fun _ _ ↦ ⟨hα, mem_univ _, hy⟩).congr fun _ _ ↦ rfl

/-- Smoothness of $y \mapsto \mathcal{W}_b(\alpha; x + i y)$ on $(0, \infty)$ for $\alpha > 0$
and $x \in \mathbb{R}$. -/
theorem contDiffOn_W_im (b : ℝ) {α : ℝ} (hα : 0 < α) (x : ℝ) :
    ContDiffOn ℝ ∞
      (fun y : ℝ ↦ W b α (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * Complex.I)))
      (Set.Ioi 0) :=
  ((contDiffOn_W b).comp
    ((contDiff_const (c := α)).prodMk ((contDiff_const (c := x)).prodMk contDiff_id)).contDiffOn
    fun _ hy ↦ ⟨hα, mem_univ _, hy⟩).congr fun _ _ ↦ rfl

/-- Differentiability of $(x, y) \mapsto \mathcal{W}_b(\alpha; x + i y)$ at any $(x, y)$ with
$\alpha > 0$ and $y > 0$. -/
theorem differentiableAt_W_re_im {α : ℝ} (hα : 0 < α) (b x : ℝ) {y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ W b α (UpperHalfPlane.ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)))
      (x, y) := by
  have hmem : (α, x, y) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ ×ˢ Set.Ioi (0 : ℝ) :=
    ⟨hα, mem_univ _, hy⟩
  have hcd := ((contDiffOn_W b).contDiffAt
    ((isOpen_Ioi.prod (isOpen_univ.prod isOpen_Ioi)).mem_nhds hmem)).differentiableAt (by simp)
  change DifferentiableAt ℝ ((fun q : ℝ × ℝ × ℝ ↦
    W b q.1 (UpperHalfPlane.ofComplex ((q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I))) ∘
    fun p : ℝ × ℝ ↦ (α, p)) (x, y)
  exact hcd.comp (x, y) ((differentiableAt_const α).prodMk differentiableAt_id)

/-- Vanishing of the horizontal partial derivative
$\partial_x \mathcal{W}_b(\alpha; \frac{1}{2} + i \frac{\sqrt{3}}{2}) = 0$ at the hexagonal point
for $\alpha > 0$. -/
theorem deriv_W_re_hexagonalPoint {α : ℝ} (hα : 0 < α) (b : ℝ) :
    deriv (fun x : ℝ ↦
      W b α (UpperHalfPlane.ofComplex ((x : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I)))
      (1 / 2) = 0 :=
  UpperHalfPlane.deriv_re_eq_zero_at_hexagonalPoint_of_invariant
    (differentiableAt_W_re_im hα b (1 / 2) (by positivity))
    (W_smul_sl2 hα b ModularGroup.T)
    (W_J_smul hα b)

/-- Vanishing of the vertical partial derivative
$\partial_y \mathcal{W}_b(\alpha; \frac{1}{2} + i \frac{\sqrt{3}}{2}) = 0$ at the hexagonal point
for $\alpha > 0$. -/
theorem deriv_W_im_hexagonalPoint {α : ℝ} (hα : 0 < α) (b : ℝ) :
    deriv (fun y : ℝ ↦
      W b α (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (y : ℂ) * Complex.I)))
      (Real.sqrt 3 / 2) = 0 :=
  UpperHalfPlane.deriv_im_eq_zero_at_hexagonalPoint_of_invariant
    (differentiableAt_W_re_im hα b (1 / 2) (by positivity))
    (W_smul_sl2 hα b ModularGroup.S)
    (W_smul_sl2 hα b ModularGroup.T)
    (W_J_smul hα b)

end Papers.arxiv_2302_05042

end

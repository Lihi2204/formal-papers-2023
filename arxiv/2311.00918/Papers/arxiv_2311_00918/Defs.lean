module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, Xiaowen Zhu, "Topological
   Edge Spectrum Along Curved Interfaces", arXiv:2311.00918, https://arxiv.org/abs/2311.00918,
   DOI: https://doi.org/10.1093/imrn/rnae212. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.Normed.Lp.MapCLM

/-!
# Lattice Carriers, Short-Range Hamiltonians, and Bulk Conductance

This module develops the shared canonical carriers, geometric predicates on $\mathbb{Z}^2$,
operator block kernels on $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$, indicator and switch operators,
spectral projections via the real continuous functional calculus, bulk conductance, and the
standing bulk, interface, and gap assumptions under standard Lean axioms.

## Main declarations

- `LatticeL2`, `siteIncl`, `siteEval`, `opBlock`, `latticeBasis`: the Hilbert space
  $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$, site coordinate embeddings/evaluations, $d \times d$
  matrix blocks $A(\mathbf{x}, \mathbf{y})$, and the canonical orthonormal basis indexed by
  $(\mathbb{Z} \times \mathbb{Z}) \times \mathrm{Fin}\, d$.
- `l1Norm`, `l1Dist`, `l1Ball`, `latticeBoundary`, `edistToSet`, `expNegTwoMulEdist`,
  `fillingRadius`, `IsDeltaDenseIn`: $\ell^1$-geometry on $\mathbb{Z}^2$, domain boundary
  $\partial \Omega$, extended distance $d(\mathbf{x}, \partial \Omega)$, filling radius
  $\mathrm{Fr}(\Omega) \in [0, \infty]$, and $\delta$-density within an interval.
- `indOp`, `opComm`, `switchOp₁`, `switchOp₂`, `translateEquiv`, `translateOp`: site-indicator
  projections $\mathbf{1}_S$, operator commutator $[A, B] = AB - BA$, switch operators
  $\Lambda_1(\cdot - n_1)$ and $\Lambda_2(\cdot - n_2)$, and lattice translation unitaries
  $T_{\mathbf{n}}$.
- `IsShortRange`, `combesThomasSum`, `spectralProj`, `bulkConductanceOpWith`,
  `bulkConductanceOp`, `bulkConductance`, `IsSpectralGap`, `Assumption1`, `interfaceError`,
  `Assumption2`, `Assumption4`: short-range decay, Combes–Thomas exponential sum $S_\alpha$,
  Fermi projection $P_\lambda(H) = \mathbf{1}_{(-\infty, \lambda)}(H)$, bulk conductance
  $\sigma(H, \lambda)$, and the bulk, interface, and local-gap assumptions.

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2311.00918`):
- `\label{sec-1.2}`, `\label{eq-1c}`: `LatticeL2`, `opBlock`, `IsShortRange`, `spectralProj`,
  `switchOp₁`, `switchOp₂`, `bulkConductance`, `IsSpectralGap`.
- `\label{a1}`: `Assumption1`.
- `\label{a2}`, `\label{eq-1a}`: `latticeBoundary`, `edistToSet`, `expNegTwoMulEdist`,
  `interfaceError`, `Assumption2`.
- `\label{sec-1.3}`: `fillingRadius`, `IsDeltaDenseIn`.
- `\label{a4}`: `Assumption4`.
- Section 3.1 (`S_\alpha`): `combesThomasSum`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_00918

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace lp

/-! ### 1. Lattice $\ell^1$-Geometry, Boundary, Filling Radius, and $\delta$-Density -/

/-- The $\ell^1$-norm $|\mathbf{x}| = |x_1| + |x_2|$ of a lattice site $\mathbf{x} \in \mathbb{Z}^2$
as a natural number. -/
def l1Norm (x : ℤ × ℤ) : ℕ :=
  x.1.natAbs + x.2.natAbs

theorem l1Norm_def (x : ℤ × ℤ) : l1Norm x = x.1.natAbs + x.2.natAbs := by rfl

@[simp]
theorem l1Norm_zero : l1Norm 0 = 0 := by rfl

@[simp]
theorem l1Norm_neg (x : ℤ × ℤ) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm]

theorem l1Norm_cast_real (x : ℤ × ℤ) : (l1Norm x : ℝ) = |(x.1 : ℝ)| + |(x.2 : ℝ)| := by
  simp [l1Norm]

theorem l1Norm_add_le (x y : ℤ × ℤ) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  have h1 := Int.natAbs_add_le x.1 y.1
  have h2 := Int.natAbs_add_le x.2 y.2
  dsimp [l1Norm]
  omega

/-- Real-valued $\ell^1$-distance $|\mathbf{x} - \mathbf{y}| = |x_1 - y_1| + |x_2 - y_2|$ on
$\mathbb{Z}^2$. -/
def l1Dist (x y : ℤ × ℤ) : ℝ :=
  (l1Norm (x - y) : ℝ)

theorem l1Dist_def (x y : ℤ × ℤ) : l1Dist x y = (l1Norm (x - y) : ℝ) := by rfl

@[simp]
theorem l1Dist_self (x : ℤ × ℤ) : l1Dist x x = 0 := by
  simp [l1Dist]

theorem l1Dist_comm (x y : ℤ × ℤ) : l1Dist x y = l1Dist y x := by
  rw [l1Dist, l1Dist, ← neg_sub, l1Norm_neg]

theorem l1Dist_nonneg (x y : ℤ × ℤ) : 0 ≤ l1Dist x y :=
  Nat.cast_nonneg _

theorem l1Dist_eq_abs_add_abs (x y : ℤ × ℤ) :
    l1Dist x y = |(x.1 : ℝ) - (y.1 : ℝ)| + |(x.2 : ℝ) - (y.2 : ℝ)| := by
  rw [l1Dist, l1Norm_cast_real]
  simp [Int.cast_sub]

theorem l1Dist_triangle (x y z : ℤ × ℤ) : l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  have h : x - z = (x - y) + (y - z) := (sub_add_sub_cancel x y z).symm
  rw [l1Dist, l1Dist, l1Dist, h]
  exact_mod_cast l1Norm_add_le (x - y) (y - z)

/-- The closed $\ell^1$-ball $B_r(\mathbf{x}) = \{\mathbf{y} \in \mathbb{Z}^2 :
|\mathbf{y} - \mathbf{x}| \le r\}$ in $\mathbb{Z}^2$. -/
def l1Ball (x : ℤ × ℤ) (r : ℝ) : Set (ℤ × ℤ) :=
  {y : ℤ × ℤ | l1Dist y x ≤ r}

theorem l1Ball_def (x : ℤ × ℤ) (r : ℝ) : l1Ball x r = {y : ℤ × ℤ | l1Dist y x ≤ r} := by rfl

@[simp]
theorem mem_l1Ball_iff {x y : ℤ × ℤ} {r : ℝ} : y ∈ l1Ball x r ↔ l1Dist y x ≤ r := by rfl

theorem self_mem_l1Ball {x : ℤ × ℤ} {r : ℝ} (hr : 0 ≤ r) : x ∈ l1Ball x r := by
  simpa using hr

theorem l1Ball_mono {x : ℤ × ℤ} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : l1Ball x r₁ ⊆ l1Ball x r₂ :=
  fun _ hy ↦ hy.trans h

/-- The discrete two-sided boundary
$\partial \Omega = \{\mathbf{x} \in \Omega : B_1(\mathbf{x}) \not\subset \Omega\} \cup
\{\mathbf{x} \in \Omega^c : B_1(\mathbf{x}) \not\subset \Omega^c\}$ of a lattice domain
$\Omega \subseteq \mathbb{Z}^2$. -/
def latticeBoundary (Ω : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {x ∈ Ω | ¬ l1Ball x 1 ⊆ Ω} ∪ {x ∈ Ωᶜ | ¬ l1Ball x 1 ⊆ Ωᶜ}

theorem latticeBoundary_def (Ω : Set (ℤ × ℤ)) :
    latticeBoundary Ω = {x ∈ Ω | ¬ l1Ball x 1 ⊆ Ω} ∪ {x ∈ Ωᶜ | ¬ l1Ball x 1 ⊆ Ωᶜ} := by rfl

@[simp]
theorem latticeBoundary_compl (Ω : Set (ℤ × ℤ)) :
    latticeBoundary Ωᶜ = latticeBoundary Ω := by
  simp [latticeBoundary, Set.union_comm]

/-- Extended $\ell^1$-distance $\inf_{\mathbf{y} \in S} |\mathbf{x} - \mathbf{y}| \in [0, \infty]$
from a site $\mathbf{x} \in \mathbb{Z}^2$ to a subset $S \subseteq \mathbb{Z}^2$ (taking value
$\infty$ when $S = \emptyset$). -/
def edistToSet (x : ℤ × ℤ) (S : Set (ℤ × ℤ)) : ℝ≥0∞ :=
  ⨅ y ∈ S, (l1Norm (x - y) : ℝ≥0∞)

theorem edistToSet_def (x : ℤ × ℤ) (S : Set (ℤ × ℤ)) :
    edistToSet x S = ⨅ y ∈ S, (l1Norm (x - y) : ℝ≥0∞) := by rfl

@[simp]
theorem edistToSet_empty (x : ℤ × ℤ) : edistToSet x ∅ = ⊤ := by
  simp [edistToSet]

theorem edistToSet_le_of_mem {x y : ℤ × ℤ} {S : Set (ℤ × ℤ)} (hy : y ∈ S) :
    edistToSet x S ≤ (l1Norm (x - y) : ℝ≥0∞) :=
  iInf₂_le y hy

theorem le_edistToSet_iff {x : ℤ × ℤ} {S : Set (ℤ × ℤ)} {c : ℝ≥0∞} :
    c ≤ edistToSet x S ↔ ∀ y ∈ S, c ≤ (l1Norm (x - y) : ℝ≥0∞) :=
  le_iInf₂_iff

/-- Exponential decay weight $e^{-2\nu d(\mathbf{x}, S)}$, equal to $0$ when $S = \emptyset$
($d(\mathbf{x}, \emptyset) = \infty$) and $\exp(-2\nu d(\mathbf{x}, S))$ when $S$ is nonempty. -/
def expNegTwoMulEdist (ν : ℝ) (x : ℤ × ℤ) (S : Set (ℤ × ℤ)) : ℝ :=
  if edistToSet x S = ⊤ then 0 else Real.exp (-2 * ν * (edistToSet x S).toReal)

theorem expNegTwoMulEdist_def (ν : ℝ) (x : ℤ × ℤ) (S : Set (ℤ × ℤ)) :
    expNegTwoMulEdist ν x S =
      if edistToSet x S = ⊤ then 0 else Real.exp (-2 * ν * (edistToSet x S).toReal) := by rfl

@[simp]
theorem expNegTwoMulEdist_empty (ν : ℝ) (x : ℤ × ℤ) :
    expNegTwoMulEdist ν x ∅ = 0 := by
  simp [expNegTwoMulEdist]

theorem expNegTwoMulEdist_nonneg (ν : ℝ) (x : ℤ × ℤ) (S : Set (ℤ × ℤ)) :
    0 ≤ expNegTwoMulEdist ν x S := by
  rw [expNegTwoMulEdist]
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem expNegTwoMulEdist_le_exp_of_forall_le {ν r : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ r)
    {x : ℤ × ℤ} {S : Set (ℤ × ℤ)} (h : ∀ z ∈ S, r ≤ l1Dist x z) :
    expNegTwoMulEdist ν x S ≤ Real.exp (-2 * ν * r) := by
  rw [expNegTwoMulEdist]
  split_ifs with htop
  · exact (Real.exp_pos _).le
  · have hle : ENNReal.ofReal r ≤ edistToSet x S :=
      le_edistToSet_iff.2 fun z hz ↦ by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (h z hz)
    have hr_le : r ≤ (edistToSet x S).toReal := by
      simpa [ENNReal.toReal_ofReal hr] using ENNReal.toReal_mono htop hle
    exact Real.exp_le_exp.2 (by nlinarith)

theorem exp_le_expNegTwoMulEdist_of_mem {ν : ℝ} (hν : 0 ≤ ν) {x z : ℤ × ℤ} {S : Set (ℤ × ℤ)}
    (hz : z ∈ S) :
    Real.exp (-2 * ν * l1Dist x z) ≤ expNegTwoMulEdist ν x S := by
  have hle : edistToSet x S ≤ (l1Norm (x - z) : ℝ≥0∞) := edistToSet_le_of_mem hz
  have hne : edistToSet x S ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hle
  rw [expNegTwoMulEdist, ite_eq_right_iff.2 fun h ↦ (hne h).elim]
  have hreal : (edistToSet x S).toReal ≤ l1Dist x z := by
    simpa [l1Dist] using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hle
  exact Real.exp_le_exp.2 (by nlinarith)

/-- The filling radius
$\mathrm{Fr}(\Omega) = \sup \{ r \ge 0 : \exists \mathbf{x} \in \mathbb{Z}^2,\,
B_r(\mathbf{x}) \subseteq \Omega \} \in [0, \infty]$ of a domain $\Omega \subseteq \mathbb{Z}^2$. -/
def fillingRadius (Ω : Set (ℤ × ℤ)) : ℝ≥0∞ :=
  ⨆ (r : ℝ≥0) (_ : ∃ x : ℤ × ℤ, l1Ball x r ⊆ Ω), (r : ℝ≥0∞)

theorem fillingRadius_def (Ω : Set (ℤ × ℤ)) :
    fillingRadius Ω = ⨆ (r : ℝ≥0) (_ : ∃ x : ℤ × ℤ, l1Ball x r ⊆ Ω), (r : ℝ≥0∞) := by rfl

@[simp]
theorem fillingRadius_empty : fillingRadius ∅ = 0 := by
  rw [fillingRadius]
  refine le_antisymm (iSup₂_le fun r ⟨x, hx⟩ ↦ (hx (self_mem_l1Ball r.2)).elim) bot_le

theorem le_fillingRadius_of_subset {Ω : Set (ℤ × ℤ)} {x : ℤ × ℤ} {r : ℝ} (hr : 0 ≤ r)
    (h : l1Ball x r ⊆ Ω) : ENNReal.ofReal r ≤ fillingRadius Ω := by
  let r₀ : ℝ≥0 := ⟨r, hr⟩
  have hof : ENNReal.ofReal r = (r₀ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hr
  rw [hof, fillingRadius]
  exact le_iSup₂_of_le r₀ ⟨x, h⟩ le_rfl

/-- A set $S \subseteq \mathbb{R}$ is $\delta$-dense within $G \subseteq \mathbb{R}$ if either
$|G| < \delta$ (with respect to Lebesgue measure) or every $\lambda_* \in G$ lies within distance
$\delta$ of some $\lambda \in S$. -/
def IsDeltaDenseIn (S G : Set ℝ) (δ : ℝ) : Prop :=
  volume G < ENNReal.ofReal δ ∨ ∀ lamStar ∈ G, ∃ lam ∈ S, |lamStar - lam| ≤ δ

@[simp]
theorem isDeltaDenseIn_iff {S G : Set ℝ} {δ : ℝ} :
    IsDeltaDenseIn S G δ ↔
      volume G < ENNReal.ofReal δ ∨ ∀ lamStar ∈ G, ∃ lam ∈ S, |lamStar - lam| ≤ δ := by rfl

/-! ### 2. Ambient Space $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$, Blocks, and Orthonormal Basis -/

/-- The $d$-dimensional complex fiber $\mathbb{C}^d$ at each site of $\mathbb{Z}^2$. -/
abbrev FiberSpace (d : ℕ) : Type :=
  EuclideanSpace ℂ (Fin d)

/-- The canonical Hilbert space $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$ of square-summable
$\mathbb{C}^d$-valued configurations on $\mathbb{Z}^2$. -/
abbrev LatticeL2 (d : ℕ) : Type :=
  lp (fun _ : ℤ × ℤ ↦ FiberSpace d) 2

/-- Isometric coordinate inclusion $\iota_{\mathbf{x}} : \mathbb{C}^d \to \ell^2(\mathbb{Z}^2,
\mathbb{C}^d)$ placing a fiber vector at site $\mathbf{x} \in \mathbb{Z}^2$. -/
def siteIncl (d : ℕ) (x : ℤ × ℤ) : FiberSpace d →L[ℂ] LatticeL2 d :=
  lp.singleContinuousLinearMap ℂ (fun _ : ℤ × ℤ ↦ FiberSpace d) 2 x

theorem siteIncl_def (d : ℕ) (x : ℤ × ℤ) :
    siteIncl d x = lp.singleContinuousLinearMap ℂ (fun _ : ℤ × ℤ ↦ FiberSpace d) 2 x := by rfl

@[simp]
theorem siteIncl_apply (d : ℕ) (x : ℤ × ℤ) (v : FiberSpace d) :
    siteIncl d x v = lp.single 2 x v := by rfl

/-- Coordinate evaluation $\pi_{\mathbf{x}} : \ell^2(\mathbb{Z}^2, \mathbb{C}^d) \to \mathbb{C}^d$
at site $\mathbf{x} \in \mathbb{Z}^2$. -/
def siteEval (d : ℕ) (x : ℤ × ℤ) : LatticeL2 d →L[ℂ] FiberSpace d :=
  lp.evalCLM ℂ (fun _ : ℤ × ℤ ↦ FiberSpace d) 2 x

theorem siteEval_def (d : ℕ) (x : ℤ × ℤ) :
    siteEval d x = lp.evalCLM ℂ (fun _ : ℤ × ℤ ↦ FiberSpace d) 2 x := by rfl

@[simp]
theorem siteEval_apply (d : ℕ) (x : ℤ × ℤ) (u : LatticeL2 d) :
    siteEval d x u = u x := by rfl

@[simp]
theorem siteEval_comp_siteIncl_self (d : ℕ) (x : ℤ × ℤ) :
    (siteEval d x).comp (siteIncl d x) = ContinuousLinearMap.id ℂ (FiberSpace d) := by
  ext v
  simp

theorem siteEval_comp_siteIncl_of_ne (d : ℕ) {x y : ℤ × ℤ} (hxy : x ≠ y) :
    (siteEval d x).comp (siteIncl d y) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [comp_apply, siteIncl_apply, siteEval_apply]
  exact lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 y v hxy

@[simp]
theorem adjoint_siteIncl (d : ℕ) (x : ℤ × ℤ) :
    adjoint (siteIncl d x) = siteEval d x := by
  refine ((eq_adjoint_iff _ _).2 fun v u ↦ ?_).symm
  rw [siteIncl_apply, siteEval_apply, lp.inner_eq_tsum]
  rw [tsum_eq_single x]
  · simp
  · intro y hy
    have h0 : (lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 x u) y = 0 :=
      lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 x u hy
    rw [h0, inner_zero_right]

@[simp]
theorem adjoint_siteEval (d : ℕ) (x : ℤ × ℤ) :
    adjoint (siteEval d x) = siteIncl d x := by
  rw [← adjoint_siteIncl, adjoint_adjoint]

theorem norm_siteIncl_le (d : ℕ) (x : ℤ × ℤ) : ‖siteIncl d x‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have hiso := lp.isometry_single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) (p := 2) x
  simp [siteIncl_apply, hiso.norm_map_of_map_zero (lp.single_zero 2 x)]

theorem norm_siteEval_le (d : ℕ) (x : ℤ × ℤ) : ‖siteEval d x‖ ≤ 1 := by
  rw [← adjoint_siteIncl, LinearIsometryEquiv.norm_map]
  exact norm_siteIncl_le d x

/-- The $d \times d$ matrix block $A(\mathbf{x}, \mathbf{y}) = \pi_{\mathbf{x}} A \iota_{\mathbf{y}}
: \mathbb{C}^d \to \mathbb{C}^d$ of a bounded operator $A$ on $\ell^2(\mathbb{Z}^2,
\mathbb{C}^d)$. -/
def opBlock {d : ℕ} (A : LatticeL2 d →L[ℂ] LatticeL2 d) (x y : ℤ × ℤ) :
    FiberSpace d →L[ℂ] FiberSpace d :=
  (siteEval d x).comp (A.comp (siteIncl d y))

theorem opBlock_def {d : ℕ} (A : LatticeL2 d →L[ℂ] LatticeL2 d) (x y : ℤ × ℤ) :
    opBlock A x y = (siteEval d x).comp (A.comp (siteIncl d y)) := by rfl

@[simp]
theorem opBlock_apply {d : ℕ} (A : LatticeL2 d →L[ℂ] LatticeL2 d) (x y : ℤ × ℤ)
    (v : FiberSpace d) :
    opBlock A x y v = (A (lp.single 2 y v)) x := by rfl

@[simp]
theorem opBlock_zero (d : ℕ) (x y : ℤ × ℤ) :
    opBlock (0 : LatticeL2 d →L[ℂ] LatticeL2 d) x y = 0 := by
  ext v; simp

@[simp]
theorem opBlock_one_self (d : ℕ) (x : ℤ × ℤ) :
    opBlock (1 : LatticeL2 d →L[ℂ] LatticeL2 d) x x = 1 := by
  ext v; simp [ContinuousLinearMap.one_def]

theorem opBlock_one_of_ne (d : ℕ) {x y : ℤ × ℤ} (hxy : x ≠ y) :
    opBlock (1 : LatticeL2 d →L[ℂ] LatticeL2 d) x y = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [opBlock_apply, ContinuousLinearMap.one_def, id_apply]
  exact lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 y v hxy

@[simp]
theorem opBlock_add {d : ℕ} (A B : LatticeL2 d →L[ℂ] LatticeL2 d) (x y : ℤ × ℤ) :
    opBlock (A + B) x y = opBlock A x y + opBlock B x y := by
  ext v; simp

@[simp]
theorem opBlock_sub {d : ℕ} (A B : LatticeL2 d →L[ℂ] LatticeL2 d) (x y : ℤ × ℤ) :
    opBlock (A - B) x y = opBlock A x y - opBlock B x y := by
  ext v; simp

@[simp]
theorem opBlock_neg {d : ℕ} (A : LatticeL2 d →L[ℂ] LatticeL2 d) (x y : ℤ × ℤ) :
    opBlock (-A) x y = -opBlock A x y := by
  ext v; simp

@[simp]
theorem opBlock_smul {d : ℕ} (c : ℂ) (A : LatticeL2 d →L[ℂ] LatticeL2 d) (x y : ℤ × ℤ) :
    opBlock (c • A) x y = c • opBlock A x y := by
  ext v; simp

@[simp]
theorem opBlock_adjoint {d : ℕ} (A : LatticeL2 d →L[ℂ] LatticeL2 d) (x y : ℤ × ℤ) :
    opBlock (adjoint A) x y = adjoint (opBlock A y x) := by
  rw [opBlock_def, opBlock_def, adjoint_comp, adjoint_comp, adjoint_siteIncl, adjoint_siteEval]
  rfl

theorem norm_opBlock_le {d : ℕ} (A : LatticeL2 d →L[ℂ] LatticeL2 d) (x y : ℤ × ℤ) :
    ‖opBlock A x y‖ ≤ ‖A‖ := by
  calc ‖(siteEval d x).comp (A.comp (siteIncl d y))‖
      ≤ ‖siteEval d x‖ * ‖A.comp (siteIncl d y)‖ := opNorm_comp_le _ _
    _ ≤ 1 * (‖A‖ * ‖siteIncl d y‖) :=
        mul_le_mul (norm_siteEval_le d x) (opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖A‖ * 1) := by gcongr; exact norm_siteIncl_le d y
    _ = ‖A‖ := by ring

theorem norm_opBlock_symm_of_isSelfAdjoint {d : ℕ} {H : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hH : IsSelfAdjoint H) (x y : ℤ × ℤ) :
    ‖opBlock H x y‖ = ‖opBlock H y x‖ := by
  have hadj : adjoint H = H := isSelfAdjoint_iff'.1 hH
  calc ‖opBlock H x y‖ = ‖opBlock (adjoint H) x y‖ := by rw [hadj]
    _ = ‖adjoint (opBlock H y x)‖ := by rw [opBlock_adjoint]
    _ = ‖opBlock H y x‖ := LinearIsometryEquiv.norm_map _ _

theorem hasSum_opBlock_apply {d : ℕ} (A : LatticeL2 d →L[ℂ] LatticeL2 d)
    (u : LatticeL2 d) (x : ℤ × ℤ) :
    HasSum (fun y : ℤ × ℤ ↦ opBlock A x y (u y)) ((A u) x) := by
  have hsum := (lp.hasSum_single (p := 2) (by norm_num) u).map
    ((siteEval d x).comp A) ((siteEval d x).comp A).continuous
  exact hsum.congr_fun fun y ↦ rfl

theorem hasSum_opBlock_comp_apply {d : ℕ} (A B : LatticeL2 d →L[ℂ] LatticeL2 d)
    (x z : ℤ × ℤ) (v : FiberSpace d) :
    HasSum (fun y : ℤ × ℤ ↦ opBlock A x y (opBlock B y z v)) (opBlock (A * B) x z v) :=
  hasSum_opBlock_apply A (B (lp.single 2 z v)) x

theorem ext_opBlock {d : ℕ} {A B : LatticeL2 d →L[ℂ] LatticeL2 d}
    (h : ∀ x y : ℤ × ℤ, opBlock A x y = opBlock B x y) : A = B := by
  apply ContinuousLinearMap.ext
  intro u
  refine lp.ext (funext fun x ↦ ?_)
  exact (hasSum_opBlock_apply A u x).unique (by simpa only [h] using hasSum_opBlock_apply B u x)

/-- The canonical orthonormal basis $((\mathbf{x}, j) \mapsto \delta_{\mathbf{x}} \otimes e_j)$ of
$\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$. -/
def latticeBasis (d : ℕ) : HilbertBasis ((ℤ × ℤ) × Fin d) ℂ (LatticeL2 d) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun p : (ℤ × ℤ) × Fin d ↦
      (lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 p.1
        (EuclideanSpace.basisFun (Fin d) ℂ p.2) : LatticeL2 d))
    (by
      refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
      · have hiso := lp.isometry_single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) (p := 2) p.1
        rw [hiso.norm_map_of_map_zero (lp.single_zero 2 p.1)]
        exact (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal.1 p.2
      · change ⟪(lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 p.1
            (EuclideanSpace.basisFun (Fin d) ℂ p.2) : LatticeL2 d),
          (lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 q.1
            (EuclideanSpace.basisFun (Fin d) ℂ q.2) : LatticeL2 d)⟫_ℂ = 0
        rw [lp.inner_eq_tsum]
        by_cases hx : p.1 = q.1
        · rw [tsum_eq_single p.1]
          · cases p with | mk px pj =>
            cases q with | mk qx qj =>
            dsimp at hx ⊢
            subst hx
            simp only [Pi.single_eq_same]
            exact (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal.2
              (fun hj ↦ hpq (Prod.ext rfl hj))
          · intro z hz
            have h0 : (lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 p.1
                (EuclideanSpace.basisFun (Fin d) ℂ p.2)) z = 0 :=
              lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 p.1 _ hz
            rw [h0, inner_zero_left]
        · convert tsum_zero with z
          by_cases hzp : z = p.1
          · subst hzp
            have h0 : (lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 q.1
                (EuclideanSpace.basisFun (Fin d) ℂ q.2)) p.1 = 0 :=
              lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 q.1 _ hx
            rw [h0, inner_zero_right]
          · have h0 : (lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 p.1
                (EuclideanSpace.basisFun (Fin d) ℂ p.2)) z = 0 :=
              lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 p.1 _ hzp
            rw [h0, inner_zero_left])
    (by
      rw [Submodule.eq_bot_iff]
      intro u hu
      refine lp.ext (funext fun x ↦ ?_)
      have hx0 : u x = 0 := by
        ext j
        change (u x) j = 0
        rw [← EuclideanSpace.basisFun_inner (Fin d) ℂ (u x) j]
        have horth := (Submodule.mem_orthogonal _ _).1 hu
          (lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 x
            (EuclideanSpace.basisFun (Fin d) ℂ j))
          (Submodule.subset_span ⟨(x, j), rfl⟩)
        rw [lp.inner_eq_tsum, tsum_eq_single x] at horth
        · have hs : (lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 x
              (EuclideanSpace.basisFun (Fin d) ℂ j)) x =
              EuclideanSpace.basisFun (Fin d) ℂ j := lp.single_apply_self _ _ _
          rwa [hs] at horth
        · intro z hz
          have h0 : (lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 x
              (EuclideanSpace.basisFun (Fin d) ℂ j)) z = 0 :=
            lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 x _ hz
          rw [h0, inner_zero_left]
      simpa using hx0)

@[simp]
theorem latticeBasis_apply (d : ℕ) (p : (ℤ × ℤ) × Fin d) :
    latticeBasis d p = lp.single 2 p.1 (EuclideanSpace.basisFun (Fin d) ℂ p.2) := by
  simp [latticeBasis]

/-! ### 3. Diagonal Multipliers, Indicators, Commutators, Switch Functions, and Translations -/

/-- Bounded operator commutator $[A, B] = A B - B A$ on $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$. -/
def opComm {d : ℕ} (A B : LatticeL2 d →L[ℂ] LatticeL2 d) : LatticeL2 d →L[ℂ] LatticeL2 d :=
  A * B - B * A

theorem opComm_def {d : ℕ} (A B : LatticeL2 d →L[ℂ] LatticeL2 d) :
    opComm A B = A * B - B * A := by rfl

@[simp]
theorem opComm_self {d : ℕ} (A : LatticeL2 d →L[ℂ] LatticeL2 d) :
    opComm A A = 0 := sub_self _

theorem opComm_swap {d : ℕ} (A B : LatticeL2 d →L[ℂ] LatticeL2 d) :
    opComm B A = -opComm A B := (neg_sub _ _).symm

/-- Bounded diagonal scalar multiplication $(M_f u)(\mathbf{x}) = f(\mathbf{x}) u(\mathbf{x})$ on
$\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$. -/
def mulOp (d : ℕ) (f : ℤ × ℤ → ℂ) {K : ℝ} (hK0 : 0 ≤ K) (hf : ∀ x, ‖f x‖ ≤ K) :
    LatticeL2 d →L[ℂ] LatticeL2 d :=
  lp.mapCLM 2 (fun x ↦ f x • ContinuousLinearMap.id ℂ (FiberSpace d)) hK0 fun x ↦ by
    calc ‖f x • ContinuousLinearMap.id ℂ (FiberSpace d)‖
        = ‖f x‖ * ‖ContinuousLinearMap.id ℂ (FiberSpace d)‖ := norm_smul _ _
      _ ≤ ‖f x‖ * 1 := by gcongr; exact norm_id_le
      _ = ‖f x‖ := mul_one _
      _ ≤ K := hf x

@[simp]
theorem mulOp_apply (d : ℕ) (f : ℤ × ℤ → ℂ) {K : ℝ} (hK0 : 0 ≤ K) (hf : ∀ x, ‖f x‖ ≤ K)
    (u : LatticeL2 d) (x : ℤ × ℤ) :
    mulOp d f hK0 hf u x = f x • u x := by
  simp [mulOp]

theorem norm_mulOp_le (d : ℕ) (f : ℤ × ℤ → ℂ) {K : ℝ} (hK0 : 0 ≤ K) (hf : ∀ x, ‖f x‖ ≤ K) :
    ‖mulOp d f hK0 hf‖ ≤ K :=
  lp.norm_mapCLM_le _ _ _ _

/-- Site-indicator projection
$(\mathbf{1}_S u)(\mathbf{x}) = \mathbf{1}_S(\mathbf{x}) u(\mathbf{x})$ on
$\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$. -/
def indOp (d : ℕ) (S : Set (ℤ × ℤ)) : LatticeL2 d →L[ℂ] LatticeL2 d :=
  mulOp d (S.indicator (1 : ℤ × ℤ → ℂ)) zero_le_one fun x ↦ by
    by_cases hx : x ∈ S <;> simp [hx]

theorem indOp_def (d : ℕ) (S : Set (ℤ × ℤ)) :
    indOp d S = mulOp d (S.indicator (1 : ℤ × ℤ → ℂ)) zero_le_one
      (fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]) := by rfl

@[simp]
theorem indOp_apply (d : ℕ) (S : Set (ℤ × ℤ)) (u : LatticeL2 d) (x : ℤ × ℤ) :
    indOp d S u x = S.indicator (1 : ℤ × ℤ → ℂ) x • u x := by
  simp [indOp]

@[simp]
theorem indOp_single (d : ℕ) (S : Set (ℤ × ℤ)) (y : ℤ × ℤ) (v : FiberSpace d) :
    indOp d S (lp.single 2 y v) = lp.single 2 y (S.indicator (1 : ℤ × ℤ → ℂ) y • v) := by
  refine lp.ext (funext fun z ↦ ?_)
  by_cases hzy : z = y
  · subst hzy; simp
  · have h1 : (lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 y v) z = 0 :=
      lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 y v hzy
    have h2 : (lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 y
        (S.indicator (1 : ℤ × ℤ → ℂ) y • v)) z = 0 :=
      lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 y _ hzy
    rw [indOp_apply, h1, h2, smul_zero]

@[simp]
theorem opBlock_indOp_mul {d : ℕ} (S : Set (ℤ × ℤ)) (A : LatticeL2 d →L[ℂ] LatticeL2 d)
    (x y : ℤ × ℤ) :
    opBlock (indOp d S * A) x y = S.indicator (1 : ℤ × ℤ → ℂ) x • opBlock A x y := by
  ext v; simp

@[simp]
theorem opBlock_mul_indOp {d : ℕ} (A : LatticeL2 d →L[ℂ] LatticeL2 d) (S : Set (ℤ × ℤ))
    (x y : ℤ × ℤ) :
    opBlock (A * indOp d S) x y = S.indicator (1 : ℤ × ℤ → ℂ) y • opBlock A x y := by
  have hind : (indOp d S).comp (siteIncl d y) = S.indicator (1 : ℤ × ℤ → ℂ) y • siteIncl d y := by
    apply ContinuousLinearMap.ext
    intro v
    rw [comp_apply, smul_apply, ← map_smul, siteIncl_apply, indOp_single, siteIncl_apply]
  rw [opBlock_def, ContinuousLinearMap.mul_def, comp_assoc A, hind, comp_smul, comp_smul,
    ← opBlock_def]

theorem opBlock_opComm_indOp {d : ℕ} (A : LatticeL2 d →L[ℂ] LatticeL2 d) (S : Set (ℤ × ℤ))
    (x y : ℤ × ℤ) :
    opBlock (opComm A (indOp d S)) x y =
      (S.indicator (1 : ℤ × ℤ → ℂ) y - S.indicator (1 : ℤ × ℤ → ℂ) x) • opBlock A x y := by
  ext v
  simp [opComm_def, sub_smul]

@[simp]
theorem indOp_empty (d : ℕ) : indOp d ∅ = 0 := by
  ext u x; simp

@[simp]
theorem indOp_univ (d : ℕ) : indOp d Set.univ = 1 := by
  ext u x; simp [ContinuousLinearMap.one_def]

theorem indOp_add_indOp_compl (d : ℕ) (S : Set (ℤ × ℤ)) :
    indOp d S + indOp d Sᶜ = 1 := by
  ext u x
  by_cases hx : x ∈ S <;> simp [hx, ContinuousLinearMap.one_def]

theorem indOp_mul_indOp (d : ℕ) (S T : Set (ℤ × ℤ)) :
    indOp d S * indOp d T = indOp d (S ∩ T) := by
  ext u x
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT]

theorem isStarProjection_indOp (d : ℕ) (S : Set (ℤ × ℤ)) :
    IsStarProjection (indOp d S) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, indOp_mul_indOp, Set.inter_self]
  · rw [isSelfAdjoint_iff']
    refine ((eq_adjoint_iff _ _).2 fun u v ↦ ?_).symm
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ S <;> simp [hx]

theorem norm_indOp_le_one (d : ℕ) (S : Set (ℤ × ℤ)) : ‖indOp d S‖ ≤ 1 :=
  norm_mulOp_le _ _ _ _

/-- Horizontal half-plane switch operator $\Lambda_1(\cdot - n_1) = \mathbf{1}_{[n_1, \infty) \times
\mathbb{Z}}$ on $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$. -/
def switchOp₁ (d : ℕ) (n₁ : ℤ) : LatticeL2 d →L[ℂ] LatticeL2 d :=
  indOp d {x : ℤ × ℤ | n₁ ≤ x.1}

theorem switchOp₁_def (d : ℕ) (n₁ : ℤ) :
    switchOp₁ d n₁ = indOp d {x : ℤ × ℤ | n₁ ≤ x.1} := by rfl

/-- Vertical half-plane switch operator $\Lambda_2(\cdot - n_2) = \mathbf{1}_{\mathbb{Z} \times
[n_2, \infty)}$ on $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$. -/
def switchOp₂ (d : ℕ) (n₂ : ℤ) : LatticeL2 d →L[ℂ] LatticeL2 d :=
  indOp d {x : ℤ × ℤ | n₂ ≤ x.2}

theorem switchOp₂_def (d : ℕ) (n₂ : ℤ) :
    switchOp₂ d n₂ = indOp d {x : ℤ × ℤ | n₂ ≤ x.2} := by rfl

private theorem memℓp_subRight {d : ℕ} (n : ℤ × ℤ) (u : LatticeL2 d) :
    Memℓp (fun x : ℤ × ℤ ↦ u (x - n)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact (Equiv.subRight n).summable_iff.2 (u.2.summable (by norm_num))

/-- Unitary lattice translation $(T_{\mathbf{n}} u)(\mathbf{x}) = u(\mathbf{x} - \mathbf{n})$ on
$\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$. -/
def translateEquiv (d : ℕ) (n : ℤ × ℤ) : LatticeL2 d ≃ₗᵢ[ℂ] LatticeL2 d where
  toFun u := ⟨fun x ↦ u (x - n), memℓp_subRight n u⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨fun x ↦ u (x - -n), memℓp_subRight (-n) u⟩
  left_inv u := lp.ext (funext fun x ↦ by simp)
  right_inv u := lp.ext (funext fun x ↦ by simp)
  norm_map' u := by
    change ‖(⟨fun x ↦ u (x - n), memℓp_subRight n u⟩ : LatticeL2 d)‖ = ‖u‖
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (⟨fun x ↦ u (x - n), memℓp_subRight n u⟩ : LatticeL2 d)
    have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
    have h3 := (Equiv.subRight n).tsum_eq fun x ↦ ‖u x‖ ^ (2 : ℝ)
    simpa [Real.rpow_two] using h1.trans (h3.trans h2.symm)

@[simp]
theorem translateEquiv_apply (d : ℕ) (n : ℤ × ℤ) (u : LatticeL2 d) (x : ℤ × ℤ) :
    translateEquiv d n u x = u (x - n) := by rfl

@[simp]
theorem translateEquiv_symm (d : ℕ) (n : ℤ × ℤ) :
    (translateEquiv d n).symm = translateEquiv d (-n) := by
  ext u x
  rfl

/-- Bounded translation operator $T_{\mathbf{n}}$ on $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$. -/
def translateOp (d : ℕ) (n : ℤ × ℤ) : LatticeL2 d →L[ℂ] LatticeL2 d :=
  (translateEquiv d n).toLinearIsometry.toContinuousLinearMap

theorem translateOp_def (d : ℕ) (n : ℤ × ℤ) :
    translateOp d n = (translateEquiv d n).toLinearIsometry.toContinuousLinearMap := by rfl

@[simp]
theorem translateOp_apply (d : ℕ) (n : ℤ × ℤ) (u : LatticeL2 d) (x : ℤ × ℤ) :
    translateOp d n u x = u (x - n) := by rfl

@[simp]
theorem adjoint_translateOp (d : ℕ) (n : ℤ × ℤ) :
    adjoint (translateOp d n) = translateOp d (-n) := by
  refine ((eq_adjoint_iff _ _).2 fun u v ↦ ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [translateOp_apply, sub_neg_eq_add]
  have h := (Equiv.addRight n).tsum_eq fun y ↦ ⟪u y, v (y - n)⟫_ℂ
  refine Eq.trans ?_ h
  refine tsum_congr fun i ↦ ?_
  change ⟪u (i + n), v i⟫_ℂ = ⟪u (i + n), v (i + n - n)⟫_ℂ
  rw [add_sub_cancel_right]

/-! ### 4. Short-Range Operators, Spectral Projections, Bulk Conductance, and Assumptions -/

/-- A bounded operator $H$ on $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$ is $\nu$-short-range if
$\|H(\mathbf{x}, \mathbf{y})\| \le \nu^{-1} e^{-2\nu |\mathbf{x} - \mathbf{y}|}$ for all
$\mathbf{x}, \mathbf{y} \in \mathbb{Z}^2$. -/
def IsShortRange {d : ℕ} (ν : ℝ) (H : LatticeL2 d →L[ℂ] LatticeL2 d) : Prop :=
  ∀ x y : ℤ × ℤ, ‖opBlock H x y‖ ≤ ν⁻¹ * Real.exp (-2 * ν * l1Dist x y)

@[simp]
theorem isShortRange_iff {d : ℕ} {ν : ℝ} {H : LatticeL2 d →L[ℂ] LatticeL2 d} :
    IsShortRange ν H ↔ ∀ x y : ℤ × ℤ, ‖opBlock H x y‖ ≤ ν⁻¹ * Real.exp (-2 * ν * l1Dist x y) := by
  rfl

/-- The Combes–Thomas exponential kernel sum
$S_\alpha(H) = \sup_{\mathbf{x} \in \mathbb{Z}^2} \sum_{\mathbf{y} \in \mathbb{Z}^2}
\|H(\mathbf{x}, \mathbf{y})\| (e^{\alpha |\mathbf{x} - \mathbf{y}|} - 1)$. -/
def combesThomasSum {d : ℕ} (α : ℝ) (H : LatticeL2 d →L[ℂ] LatticeL2 d) : ℝ :=
  ⨆ x : ℤ × ℤ, ∑' y : ℤ × ℤ, ‖opBlock H x y‖ * (Real.exp (α * l1Dist x y) - 1)

theorem combesThomasSum_def {d : ℕ} (α : ℝ) (H : LatticeL2 d →L[ℂ] LatticeL2 d) :
    combesThomasSum α H =
      ⨆ x : ℤ × ℤ, ∑' y : ℤ × ℤ, ‖opBlock H x y‖ * (Real.exp (α * l1Dist x y) - 1) := by rfl

/-- The Fermi spectral projection $P_\lambda(H) = \mathbf{1}_{(-\infty, \lambda)}(H)$ below energy
$\lambda \in \mathbb{R}$, defined via the real continuous functional calculus. -/
def spectralProj {d : ℕ} (H : LatticeL2 d →L[ℂ] LatticeL2 d) (lam : ℝ) :
    LatticeL2 d →L[ℂ] LatticeL2 d :=
  cfc ((Set.Iio lam).indicator (1 : ℝ → ℝ)) H

theorem spectralProj_def {d : ℕ} (H : LatticeL2 d →L[ℂ] LatticeL2 d) (lam : ℝ) :
    spectralProj H lam = cfc ((Set.Iio lam).indicator (1 : ℝ → ℝ)) H := by rfl

theorem isStarProjection_spectralProj {d : ℕ} (H : LatticeL2 d →L[ℂ] LatticeL2 d) (lam : ℝ) :
    IsStarProjection (spectralProj H lam) :=
  TauCeti.isStarProjection_cfc_indicator H (Set.Iio lam)

/-- The commutator operator
$P_\lambda(H) [[P_\lambda(H), \Lambda_1(\cdot - n_1)], [P_\lambda(H), \Lambda_2(\cdot - n_2)]]$
at switch center $\mathbf{n} = (n_1, n_2) \in \mathbb{Z}^2$. -/
def bulkConductanceOpWith {d : ℕ} (H : LatticeL2 d →L[ℂ] LatticeL2 d) (lam : ℝ) (n : ℤ × ℤ) :
    LatticeL2 d →L[ℂ] LatticeL2 d :=
  spectralProj H lam *
    opComm (opComm (spectralProj H lam) (switchOp₁ d n.1))
      (opComm (spectralProj H lam) (switchOp₂ d n.2))

theorem bulkConductanceOpWith_def {d : ℕ} (H : LatticeL2 d →L[ℂ] LatticeL2 d) (lam : ℝ)
    (n : ℤ × ℤ) :
    bulkConductanceOpWith H lam n =
      spectralProj H lam *
        opComm (opComm (spectralProj H lam) (switchOp₁ d n.1))
          (opComm (spectralProj H lam) (switchOp₂ d n.2)) := by rfl

/-- The commutator operator
$P_\lambda(H) [[P_\lambda(H), \Lambda_1], [P_\lambda(H), \Lambda_2]]$ at the origin. -/
def bulkConductanceOp {d : ℕ} (H : LatticeL2 d →L[ℂ] LatticeL2 d) (lam : ℝ) :
    LatticeL2 d →L[ℂ] LatticeL2 d :=
  bulkConductanceOpWith H lam 0

theorem bulkConductanceOp_def {d : ℕ} (H : LatticeL2 d →L[ℂ] LatticeL2 d) (lam : ℝ) :
    bulkConductanceOp H lam =
      spectralProj H lam *
        opComm (opComm (spectralProj H lam) (switchOp₁ d 0))
          (opComm (spectralProj H lam) (switchOp₂ d 0)) := by rfl

/-- The bulk Hall conductance
$\sigma(H, \lambda) = -2\pi i \, \mathrm{Tr}\big(P_\lambda(H) [[P_\lambda(H), \Lambda_1],
[P_\lambda(H), \Lambda_2]]\big)$ at energy $\lambda \in \mathbb{R}$. -/
def bulkConductance {d : ℕ} (H : LatticeL2 d →L[ℂ] LatticeL2 d) (lam : ℝ) : ℂ :=
  (-2 * (Real.pi : ℂ) * Complex.I) * (bulkConductanceOp H lam).operatorTrace

theorem bulkConductance_def {d : ℕ} (H : LatticeL2 d →L[ℂ] LatticeL2 d) (lam : ℝ) :
    bulkConductance H lam =
      (-2 * (Real.pi : ℂ) * Complex.I) * (bulkConductanceOp H lam).operatorTrace := by rfl

/-- A nonempty order-connected interval $\mathcal{G} \subseteq \mathbb{R}$ disjoint from the real
spectrum $\Sigma(H)$ is a spectral gap of $H$. -/
def IsSpectralGap {d : ℕ} (H : LatticeL2 d →L[ℂ] LatticeL2 d) (G : Set ℝ) : Prop :=
  G.Nonempty ∧ G.OrdConnected ∧ Disjoint G (spectrum ℝ H)

@[simp]
theorem isSpectralGap_iff {d : ℕ} {H : LatticeL2 d →L[ℂ] LatticeL2 d} {G : Set ℝ} :
    IsSpectralGap H G ↔ G.Nonempty ∧ G.OrdConnected ∧ Disjoint G (spectrum ℝ H) := by rfl

/-- Standing bulk hypothesis (`\label{a1}`): $H_+$ and $H_-$ are self-adjoint $\nu$-short-range
Hamiltonians on $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$ sharing a common spectral gap $\mathcal{G}$
with distinct bulk conductances inside $\mathcal{G}$. -/
structure Assumption1 {d : ℕ} (ν : ℝ) (H_pos H_neg : LatticeL2 d →L[ℂ] LatticeL2 d)
    (G : Set ℝ) : Prop where
  /-- Self-adjointness of the interior bulk Hamiltonian $H_+$. -/
  isSelfAdjoint_pos : IsSelfAdjoint H_pos
  /-- Self-adjointness of the exterior bulk Hamiltonian $H_-$. -/
  isSelfAdjoint_neg : IsSelfAdjoint H_neg
  /-- $\nu$-short-range kernel decay of $H_+$. -/
  isShortRange_pos : IsShortRange ν H_pos
  /-- $\nu$-short-range kernel decay of $H_-$. -/
  isShortRange_neg : IsShortRange ν H_neg
  /-- $\mathcal{G}$ is a spectral gap of $H_+$. -/
  isSpectralGap_pos : IsSpectralGap H_pos G
  /-- $\mathcal{G}$ is a spectral gap of $H_-$. -/
  isSpectralGap_neg : IsSpectralGap H_neg G
  /-- Distinct bulk conductances $\sigma(H_+, \lambda) \ne \sigma(H_-, \lambda)$ across
  $\mathcal{G}$. -/
  bulkConductance_ne : ∀ lam ∈ G, bulkConductance H_pos lam ≠ bulkConductance H_neg lam

/-- The interface defect operator
$E = H_e - \mathbf{1}_\Omega H_+ \mathbf{1}_\Omega - \mathbf{1}_{\Omega^c} H_-
\mathbf{1}_{\Omega^c}$ comparing $H_e$ with the sharp bulk truncations on $\Omega$ and $\Omega^c$.
-/
def interfaceError {d : ℕ} (H_pos H_neg H_e : LatticeL2 d →L[ℂ] LatticeL2 d)
    (Ω : Set (ℤ × ℤ)) : LatticeL2 d →L[ℂ] LatticeL2 d :=
  H_e - indOp d Ω * H_pos * indOp d Ω - indOp d Ωᶜ * H_neg * indOp d Ωᶜ

theorem interfaceError_def {d : ℕ} (H_pos H_neg H_e : LatticeL2 d →L[ℂ] LatticeL2 d)
    (Ω : Set (ℤ × ℤ)) :
    interfaceError H_pos H_neg H_e Ω =
      H_e - indOp d Ω * H_pos * indOp d Ω - indOp d Ωᶜ * H_neg * indOp d Ωᶜ := by rfl

/-- Standing interface hypothesis (`\label{a2}`): $H_e$ is a self-adjoint $\nu$-short-range
Hamiltonian on $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$ whose defect $E$ decays exponentially away from
$\partial \Omega$. -/
structure Assumption2 {d : ℕ} (ν : ℝ) (H_pos H_neg H_e : LatticeL2 d →L[ℂ] LatticeL2 d)
    (Ω : Set (ℤ × ℤ)) : Prop where
  /-- Self-adjointness of the interface Hamiltonian $H_e$. -/
  isSelfAdjoint_edge : IsSelfAdjoint H_e
  /-- $\nu$-short-range kernel decay of $H_e$. -/
  isShortRange_edge : IsShortRange ν H_e
  /-- Exponential decay $\|E(\mathbf{x}, \mathbf{y})\| \le \nu^{-1} e^{-2\nu d(\mathbf{x},
  \partial \Omega)}$ away from $\partial \Omega$. -/
  norm_interfaceError_le : ∀ x y : ℤ × ℤ,
    ‖opBlock (interfaceError H_pos H_neg H_e Ω) x y‖ ≤
      ν⁻¹ * expNegTwoMulEdist ν x (latticeBoundary Ω)

/-- Local spectral-gap hypothesis (`\label{a4}`): $H$ is a self-adjoint $\nu$-short-range operator
on $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$ with $\delta \in (0, 1)$ and
$(\lambda - \delta, \lambda + \delta) \cap \Sigma(H) = \emptyset$. -/
structure Assumption4 {d : ℕ} (ν : ℝ) (H : LatticeL2 d →L[ℂ] LatticeL2 d)
    (lam δ : ℝ) : Prop where
  /-- Self-adjointness of $H$. -/
  isSelfAdjoint : IsSelfAdjoint H
  /-- $\nu$-short-range kernel decay of $H$. -/
  isShortRange : IsShortRange ν H
  /-- Gap half-width $\delta \in (0, 1)$. -/
  δ_mem : δ ∈ Set.Ioo (0 : ℝ) 1
  /-- Disjointness $(\lambda - \delta, \lambda + \delta) \cap \Sigma(H) = \emptyset$. -/
  gap_disjoint : Disjoint (Set.Ioo (lam - δ) (lam + δ)) (spectrum ℝ H)

end Papers.arxiv_2311_00918

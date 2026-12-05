module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: R. Cavoretto, F. Dell'Accio, A. De Rossi,
F. Di Tommaso, N. Siar, A. Sommariva, and M. Vianello, "Numerical cubature on scattered data by
adaptive interpolation", arXiv:2307.07203 (v1), https://arxiv.org/abs/2307.07203. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Shepard.Classical
public import Papers.arxiv_2307_07203.MultinodeBounds

import Mathlib.Analysis.PSeries

/-!
# Multinode Shepard Interpolation and $O(h^{d+1})$ Uniform Convergence

Subsection 2.4 of R. Cavoretto, F. Dell'Accio, A. De Rossi, F. Di Tommaso, N. Siar, A. Sommariva,
and M. Vianello, *Numerical cubature on scattered data by adaptive interpolation*
(`arXiv:2307.07203v1`), formalizing the Multinode Shepard (MS) scattered-data interpolation method
and proving under standard Lean axioms the Dell'Accio--Di Tommaso $O(h^{d+1})$ uniform
convergence theorem on convex bodies:

1. **Unisolvent stencil coverings, shifted Taylor-monomial Lagrange basis, and nodal rewriting**:
   `IsUnisolventStencilCover`, `msMeshParam_pos`, `stencilLagrangeBasis`, Kronecker-delta nodal
   identities, barycenter Taylor-monomial expansion `exists_barycenter_monomial_expansion`, local
   Lagrange decomposition `polyInterp_eq_sum_stencilLagrangeBasis`, nodal-rewritten MS operator
   `multinodeRewriting`, equivalence `multinodeRewriting_eq_multinodeOp`, nodal interpolation,
   exact degree-$d$ polynomial reproduction, $C^{\lceil\mu\rceil - 1}$ regularity, and resampled
   Positive-Interior cubature exactness `cubatureEval_multinodeRewriting_exact`.
2. **Local and global polynomial projector $L^\infty$ norms**: `localProjectorNorm`, operator-norm
   identity `localProjectorNorm_eq_opNorm`, lower bound `one_le_localProjectorNorm`, and
   `maxProjectorNorm`.
3. **Dell'Accio--Di Tommaso $O(h^{d+1})$ uniform convergence theorem**: shell weight decay, local
   $C^{d,1}(\Omega)$ Taylor-interpolation error with radial polynomial growth, $p$-series summation
   for $\mu > (s + d + 1) / \binom{s + d}{d}$, explicit factor `msConvergenceFactor`, uniform error
   estimate `supNormOn_sub_multinodeRewriting_le`, and resampled PI cubature error corollary
   `abs_weightedDomainIntegral_sub_cubatureEval_multinodeRewriting_le`.
4. **Intended-domain benchmark witness**: triangular Multinode Shepard ($s = 2, d = 1, \mu = 2$) on
   the unit square $[0, 1]^2 \subset \mathbb{R}^2$.

## Main declarations

* `Papers.arxiv_2307_07203.IsUnisolventStencilCover`,
  `Papers.arxiv_2307_07203.IsUnisolventStencilCover.card_eq`,
  `Papers.arxiv_2307_07203.msMeshParam_pos`, `Papers.arxiv_2307_07203.stencilLagrangeBasis`,
  `Papers.arxiv_2307_07203.stencilLagrangeBasis_mem`,
  `Papers.arxiv_2307_07203.stencilLagrangeBasis_apply_of_mem`,
  `Papers.arxiv_2307_07203.exists_barycenter_monomial_expansion`,
  `Papers.arxiv_2307_07203.polyInterp_eq_sum_stencilLagrangeBasis`.
* `Papers.arxiv_2307_07203.multinodeRewriting`,
  `Papers.arxiv_2307_07203.multinodeRewriting_eq_multinodeOp`,
  `Papers.arxiv_2307_07203.multinodeRewriting_node`,
  `Papers.arxiv_2307_07203.multinodeRewriting_eq_of_mem_euclideanPolySubspace`,
  `Papers.arxiv_2307_07203.contDiff_multinodeRewriting_regularityOrder`,
  `Papers.arxiv_2307_07203.continuous_multinodeRewriting`,
  `Papers.arxiv_2307_07203.cubatureEval_multinodeRewriting_exact`.
* `Papers.arxiv_2307_07203.localProjectorNorm`,
  `Papers.arxiv_2307_07203.localProjectorNorm_eq_opNorm`,
  `Papers.arxiv_2307_07203.one_le_localProjectorNorm`,
  `Papers.arxiv_2307_07203.maxProjectorNorm`,
  `Papers.arxiv_2307_07203.one_le_maxProjectorNorm`.
* `Papers.arxiv_2307_07203.msLocalConst`, `Papers.arxiv_2307_07203.msConvergenceFactor`,
  `Papers.arxiv_2307_07203.msConvergenceFactor_pos`,
  `Papers.arxiv_2307_07203.supNormOn_sub_multinodeRewriting_le_explicit`,
  `Papers.arxiv_2307_07203.supNormOn_sub_multinodeRewriting_le`,
  `Papers.arxiv_2307_07203.abs_weightedDomainIntegral_sub_cubatureEval_multinodeRewriting_le`,
  `Papers.arxiv_2307_07203.multinodeRewriting_unitSquare_triangle_witness`.

## Source correspondence

`main.tex` (arXiv:2307.07203v1), Subsection 2.4:
* Stencil coverings, barycentric Taylor Lagrange basis, and nodal rewriting:
  `IsUnisolventStencilCover`,
  `stencilLagrangeBasis`, `exists_barycenter_monomial_expansion`,
  `polyInterp_eq_sum_stencilLagrangeBasis`, `multinodeRewriting`,
  `multinodeRewriting_eq_multinodeOp`, `multinodeRewriting_node`,
  `multinodeRewriting_eq_of_mem_euclideanPolySubspace`.
* Local projector norm $\|\pi_j\|_\infty$ and $O(h^{d+1})$ uniform convergence on
  $C^{d,1}(\Omega)$: `localProjectorNorm`, `localProjectorNorm_eq_opNorm`,
  `maxProjectorNorm`, `msConvergenceFactor`, `supNormOn_sub_multinodeRewriting_le_explicit`,
  `supNormOn_sub_multinodeRewriting_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_07203

open Filter Set Function MeasureTheory RadialBasis Shepard
open scoped BigOperators Topology ContDiff

/-! ### 1. Unisolvent Stencil Coverings, Shifted Taylor Basis, and Nodal Rewriting -/

/-- Every degree-$d$ unisolvent stencil in $\mathbb{R}^s$ is nonempty. -/
theorem isStencilUnisolvent_nonempty {s d : ℕ} {τ : Finset (EuclideanSpace ℝ (Fin s))}
    (hτ : IsStencilUnisolvent s d τ) : τ.Nonempty :=
  Finset.card_pos.mp (hτ.card_eq ▸ Nat.choose_pos (Nat.le_add_left d s))

/-- A family $\sigma : \kappa \to \mathrm{Finset}(\mathbb{R}^s)$ is a degree-$d$ unisolvent
stencil cover of a scattered node set $X$ if every $\sigma_j \subseteq X$, their union covers $X$,
and each $\sigma_j$ is unisolvent for `RadialBasis.euclideanPolySubspace s d`. -/
def IsUnisolventStencilCover (s d : ℕ) {κ : Type*} (X : Finset (EuclideanSpace ℝ (Fin s)))
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) : Prop :=
  (∀ j, σ j ⊆ X) ∧ (∀ x ∈ X, ∃ j, x ∈ σ j) ∧ (∀ j, IsStencilUnisolvent s d (σ j))

theorem isUnisolventStencilCover_def (s d : ℕ) {κ : Type*}
    (X : Finset (EuclideanSpace ℝ (Fin s))) (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) :
    IsUnisolventStencilCover s d X σ =
      ((∀ j, σ j ⊆ X) ∧ (∀ x ∈ X, ∃ j, x ∈ σ j) ∧ (∀ j, IsStencilUnisolvent s d (σ j))) := rfl

section StencilCoverProps
variable {s d : ℕ} {κ : Type*} {X : Finset (EuclideanSpace ℝ (Fin s))}
  {σ : κ → Finset (EuclideanSpace ℝ (Fin s))}

@[simp, grind =]
theorem isUnisolventStencilCover_iff :
    IsUnisolventStencilCover s d X σ ↔
      (∀ j, σ j ⊆ X) ∧ (∀ x ∈ X, ∃ j, x ∈ σ j) ∧ (∀ j, IsStencilUnisolvent s d (σ j)) := Iff.rfl

/-- Inclusion $\sigma_j \subseteq X$ for each stencil of a unisolvent cover. -/
theorem IsUnisolventStencilCover.subset (h : IsUnisolventStencilCover s d X σ) (j : κ) :
    σ j ⊆ X := h.1 j

/-- Pointwise covering of $X$ by stencils of a unisolvent cover. -/
theorem IsUnisolventStencilCover.exists_mem (h : IsUnisolventStencilCover s d X σ)
    (x : EuclideanSpace ℝ (Fin s)) (hx : x ∈ X) : ∃ j, x ∈ σ j := h.2.1 x hx

/-- Unisolvency of each stencil $\sigma_j$ in a unisolvent cover. -/
theorem IsUnisolventStencilCover.unisolvent (h : IsUnisolventStencilCover s d X σ) (j : κ) :
    IsStencilUnisolvent s d (σ j) := h.2.2 j

/-- Every stencil in a degree-$d$ unisolvent cover in $\mathbb{R}^s$ has cardinality
$m_d = \binom{s + d}{d}$. -/
theorem IsUnisolventStencilCover.card_eq (h : IsUnisolventStencilCover s d X σ) (j : κ) :
    (σ j).card = (s + d).choose d := (h.2.2 j).card_eq

/-- Every stencil in a unisolvent cover is nonempty. -/
theorem IsUnisolventStencilCover.stencil_nonempty (h : IsUnisolventStencilCover s d X σ) (j : κ) :
    (σ j).Nonempty := isStencilUnisolvent_nonempty (h.2.2 j)

/-- Exact finite-union covering identity $\bigcup_{j \in \kappa} \sigma_j = X$. -/
theorem IsUnisolventStencilCover.biUnion_eq [Fintype κ] (h : IsUnisolventStencilCover s d X σ) :
    Finset.univ.biUnion σ = X := by
  classical
  ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ ↦ h.subset j hj, h.exists_mem x⟩

/-- Partition of unity $\sum_{j \in \kappa} W_{\mu, j}(P) = 1$ for `multinodeWeight` on a
unisolvent stencil cover of a nonempty node set $X$. -/
theorem IsUnisolventStencilCover.sum_multinodeWeight_eq_one [Fintype κ] (hX : X.Nonempty)
    (h : IsUnisolventStencilCover s d X σ) {μ : ℝ} (hμ : 0 < μ)
    (P : EuclideanSpace ℝ (Fin s)) : ∑ j : κ, multinodeWeight X σ μ j P = 1 :=
  Shepard.sum_multinodeWeight_eq_one hX h.subset h.exists_mem hμ P

end StencilCoverProps

/-- Strict positivity $0 < h = \mathrm{msMeshParam}(\Omega, \sigma)$ on a convex body
$\Omega \subset \mathbb{R}^s$ ($s \ge 1$) for any finite unisolvent stencil cover of a nonempty
node set. -/
theorem msMeshParam_pos {s d : ℕ} (hs : 1 ≤ s) {κ : Type*} [Finite κ]
    {Ω : Set (EuclideanSpace ℝ (Fin s))} (hΩ : IsConvexBody Ω)
    {X : Finset (EuclideanSpace ℝ (Fin s))} (hX : X.Nonempty)
    {σ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcov : IsUnisolventStencilCover s d X σ) :
    0 < msMeshParam Ω σ := by
  obtain ⟨x₀, hx₀⟩ := hX; obtain ⟨j₀, -⟩ := hcov.exists_mem x₀ hx₀
  have : Nonempty κ := ⟨j₀⟩
  exact (msFillParam_pos hs hΩ hcov.stencil_nonempty).trans_le (msFillParam_le_msMeshParam Ω σ)

section LagrangeBasis

/-- Local cardinal Lagrange basis polynomial $\ell_{\tau, y} \in \mathbb{P}_d(\mathbb{R}^s)$
associated with a node $y$ of a stencil $\tau$. -/
noncomputable def stencilLagrangeBasis (s d : ℕ) (τ : Finset (EuclideanSpace ℝ (Fin s)))
    (y : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) → ℝ := by
  classical
  exact polyInterp s d τ (fun z ↦ if z = y then 1 else 0)

theorem stencilLagrangeBasis_def (s d : ℕ) (τ : Finset (EuclideanSpace ℝ (Fin s)))
    (y : EuclideanSpace ℝ (Fin s)) :
    stencilLagrangeBasis s d τ y =
      (by classical exact polyInterp s d τ (fun z ↦ if z = y then 1 else 0)) := rfl

/-- Every `stencilLagrangeBasis s d τ y` belongs to `RadialBasis.euclideanPolySubspace s d`. -/
theorem stencilLagrangeBasis_mem (s d : ℕ) (τ : Finset (EuclideanSpace ℝ (Fin s)))
    (y : EuclideanSpace ℝ (Fin s)) :
    stencilLagrangeBasis s d τ y ∈ euclideanPolySubspace s d := by
  classical rw [stencilLagrangeBasis_def]; exact polyInterp_mem s d τ _

/-- Kronecker-delta nodal property of `stencilLagrangeBasis` on a unisolvent stencil $\tau$. -/
theorem stencilLagrangeBasis_apply_of_mem {s d : ℕ} {τ : Finset (EuclideanSpace ℝ (Fin s))}
    (hτ : IsStencilUnisolvent s d τ) (y : EuclideanSpace ℝ (Fin s))
    {z : EuclideanSpace ℝ (Fin s)} (hz : z ∈ τ) :
    stencilLagrangeBasis s d τ y z = (by classical exact if z = y then 1 else 0) := by
  classical rw [stencilLagrangeBasis_def]; exact polyInterp_apply_of_mem hτ _ hz

/-- Evaluation of `stencilLagrangeBasis` at its own stencil node equals $1$. -/
@[simp]
theorem stencilLagrangeBasis_self {s d : ℕ} {τ : Finset (EuclideanSpace ℝ (Fin s))}
    (hτ : IsStencilUnisolvent s d τ) {y : EuclideanSpace ℝ (Fin s)} (hy : y ∈ τ) :
    stencilLagrangeBasis s d τ y y = 1 := by
  classical simp [stencilLagrangeBasis_apply_of_mem hτ y hy]

/-- Evaluation of `stencilLagrangeBasis` at any distinct stencil node equals $0$. -/
theorem stencilLagrangeBasis_of_ne {s d : ℕ} {τ : Finset (EuclideanSpace ℝ (Fin s))}
    (hτ : IsStencilUnisolvent s d τ) {y z : EuclideanSpace ℝ (Fin s)} (hz : z ∈ τ)
    (hzy : z ≠ y) : stencilLagrangeBasis s d τ y z = 0 := by
  classical simp [stencilLagrangeBasis_apply_of_mem hτ y hz, hzy]

/-- Representation of `stencilLagrangeBasis s d τ y` in the shifted Taylor monomial basis
$(P - P_\tau^{(b)})^\alpha$ ($|\alpha| \le d$) centered at `stencilBarycenter τ`. -/
theorem exists_barycenter_monomial_expansion (s d : ℕ) (τ : Finset (EuclideanSpace ℝ (Fin s)))
    (y : EuclideanSpace ℝ (Fin s)) :
    ∃ a : MvPolynomial.PrincipalLattice s d → ℝ, ∀ P : EuclideanSpace ℝ (Fin s),
      stencilLagrangeBasis s d τ y P =
        ∑ α : MvPolynomial.PrincipalLattice s d,
          a α * euclideanMonomial s α.1 (P - stencilBarycenter τ) := by
  let b := stencilBarycenter τ
  let q : EuclideanSpace ℝ (Fin s) → ℝ := fun u ↦ stencilLagrangeBasis s d τ y (u + b)
  have hq : q ∈ euclideanPolySubspace s d :=
    comp_linearMap_add_mem_euclideanPolySubspace
      (stencilLagrangeBasis_mem s d τ y) LinearMap.id b
  let B := euclideanPolyBasis s d
  refine ⟨fun α ↦ B.repr ⟨q, hq⟩ α, fun P ↦ ?_⟩
  have hsum := congrArg (Submodule.subtype (euclideanPolySubspace s d)) (B.sum_repr ⟨q, hq⟩)
  simp only [Submodule.subtype_apply, map_sum, map_smul] at hsum
  have hP := congrFun hsum (P - b)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B, coe_euclideanPolyBasis, q, b,
    sub_add_cancel] at hP
  exact hP.symm

/-- Lagrange basis decomposition $\pi_\tau(P) = \sum_{y \in \tau} \ell_{\tau, y}(P) f(y)$ of the
local polynomial interpolant on a unisolvent stencil $\tau$. -/
theorem polyInterp_eq_sum_stencilLagrangeBasis {s d : ℕ} {τ : Finset (EuclideanSpace ℝ (Fin s))}
    (hτ : IsStencilUnisolvent s d τ) (f : EuclideanSpace ℝ (Fin s) → ℝ)
    (P : EuclideanSpace ℝ (Fin s)) :
    polyInterp s d τ f P = ∑ y ∈ τ, stencilLagrangeBasis s d τ y P * f y := by
  classical
  let q : EuclideanSpace ℝ (Fin s) → ℝ := ∑ y ∈ τ, f y • stencilLagrangeBasis s d τ y
  have hq_mem : q ∈ euclideanPolySubspace s d :=
    (euclideanPolySubspace s d).sum_mem fun y _ ↦
      (euclideanPolySubspace s d).smul_mem (f y) (stencilLagrangeBasis_mem s d τ y)
  have hvan : ∀ z : τ, (polyInterp s d τ f - q) z.1 = 0 := fun z ↦ by
    simp only [Pi.sub_apply, polyInterp_apply_of_mem hτ f z.2, q, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, stencilLagrangeBasis_apply_of_mem hτ _ z.2, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, z.2, ite_true, sub_self]
  have heq : polyInterp s d τ f = q :=
    sub_eq_zero.mp (hτ.isPolyUnisolventOn _
      ((euclideanPolySubspace s d).sub_mem (polyInterp_mem s d τ f) hq_mem) hvan)
  rw [heq]; simp only [q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _

end LagrangeBasis

section MultinodeRewriting

/-- Nodal-rewritten Multinode Shepard operator:
$\Psi_\mu(P) = \sum_{x \in X} (\sum_{j : x \in \sigma_j}
W_{\mu,j}(P)\,\ell_{\sigma_j, x}(P)) f(x)$. -/
noncomputable def multinodeRewriting (s d : ℕ) {κ : Type*} [Fintype κ]
    (X : Finset (EuclideanSpace ℝ (Fin s))) (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) (μ : ℝ)
    (f : EuclideanSpace ℝ (Fin s) → ℝ) (P : EuclideanSpace ℝ (Fin s)) : ℝ := by
  classical
  exact ∑ x ∈ X, (∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ σ j),
    multinodeWeight X σ μ j P * stencilLagrangeBasis s d (σ j) x P) * f x

theorem multinodeRewriting_def (s d : ℕ) {κ : Type*} [Fintype κ]
    (X : Finset (EuclideanSpace ℝ (Fin s))) (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) (μ : ℝ)
    (f : EuclideanSpace ℝ (Fin s) → ℝ) (P : EuclideanSpace ℝ (Fin s)) :
    multinodeRewriting s d X σ μ f P =
      (by classical exact ∑ x ∈ X, (∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ σ j),
        multinodeWeight X σ μ j P * stencilLagrangeBasis s d (σ j) x P) * f x) := rfl

section MultinodeRewritingProps

variable {s d : ℕ} {κ : Type*} [Fintype κ] {X : Finset (EuclideanSpace ℝ (Fin s))}
  {σ : κ → Finset (EuclideanSpace ℝ (Fin s))}

/-- Equivalence of the nodal-rewritten Multinode Shepard formula `multinodeRewriting` with the
stencil-blended operator `multinodeOp` on any unisolvent stencil cover. -/
theorem multinodeRewriting_eq_multinodeOp (hcov : IsUnisolventStencilCover s d X σ) (μ : ℝ)
    (f : EuclideanSpace ℝ (Fin s) → ℝ) (P : EuclideanSpace ℝ (Fin s)) :
    multinodeRewriting s d X σ μ f P =
      multinodeOp X σ (fun j ↦ polyInterp s d (σ j) f) μ P := by
  classical
  rw [multinodeRewriting_def, multinodeOp_def]
  simp_rw [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [polyInterp_eq_sum_stencilLagrangeBasis (hcov.unisolvent j) f P, Finset.mul_sum,
    ← Finset.sum_filter]
  have hfil : X.filter (fun x ↦ x ∈ σ j) = σ j := by
    ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx ↦ hcov.subset j hx
  rw [hfil]
  exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _

/-- Nodal interpolation property $\Psi_\mu(x_0) = f(x_0)$ for every $x_0 \in X$ when $\mu > 0$. -/
theorem multinodeRewriting_node (hcov : IsUnisolventStencilCover s d X σ) {μ : ℝ} (hμ : 0 < μ)
    (f : EuclideanSpace ℝ (Fin s) → ℝ) {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∈ X) :
    multinodeRewriting s d X σ μ f x₀ = f x₀ := by
  rw [multinodeRewriting_eq_multinodeOp hcov]
  exact multinodeOp_node hcov.subset hcov.exists_mem _ hμ hx₀
    fun j hj ↦ polyInterp_apply_of_mem (hcov.unisolvent j) f hj

/-- Exact polynomial reproduction $\Psi_\mu[p](P) = p(P)$ for every
$p \in \mathbb{P}_d(\mathbb{R}^s)$. -/
theorem multinodeRewriting_eq_of_mem_euclideanPolySubspace (hX : X.Nonempty)
    (hcov : IsUnisolventStencilCover s d X σ) {μ : ℝ} (hμ : 0 < μ)
    {p : EuclideanSpace ℝ (Fin s) → ℝ} (hp : p ∈ euclideanPolySubspace s d)
    (P : EuclideanSpace ℝ (Fin s)) :
    multinodeRewriting s d X σ μ p P = p P := by
  rw [multinodeRewriting_eq_multinodeOp hcov, multinodeOp_def]
  simp_rw [polyInterp_eq_self_of_mem (hcov.unisolvent _) hp, ← Finset.sum_mul,
    hcov.sum_multinodeWeight_eq_one hX hμ P, one_mul]

/-- Global $C^{\lceil\mu\rceil - 1}$ smoothness of `multinodeRewriting` for $\mu > 0$. -/
theorem contDiff_multinodeRewriting_regularityOrder (hX : X.Nonempty)
    (hcov : IsUnisolventStencilCover s d X σ) {μ : ℝ} (hμ : 0 < μ)
    (f : EuclideanSpace ℝ (Fin s) → ℝ) :
    ContDiff ℝ (regularityOrder μ : ℕ) (multinodeRewriting s d X σ μ f) := by
  rw [show multinodeRewriting s d X σ μ f =
      fun P ↦ ∑ j : κ, multinodeWeight X σ μ j P * polyInterp s d (σ j) f P from
    funext fun P ↦ (multinodeRewriting_eq_multinodeOp hcov μ f P).trans (multinodeOp_def _ _ _ _ _)]
  exact ContDiff.sum fun j _ ↦
    (contDiff_multinodeWeight_regularityOrder hX hcov.subset hcov.exists_mem hμ j).mul
      ((contDiff_polyInterp s d (σ j) f).of_le (by simp))

/-- Global continuity of `multinodeRewriting` for $\mu > 0$. -/
theorem continuous_multinodeRewriting (hX : X.Nonempty)
    (hcov : IsUnisolventStencilCover s d X σ) {μ : ℝ} (hμ : 0 < μ)
    (f : EuclideanSpace ℝ (Fin s) → ℝ) :
    Continuous (multinodeRewriting s d X σ μ f) := by
  rw [show multinodeRewriting s d X σ μ f =
      multinodeOp X σ (fun j ↦ polyInterp s d (σ j) f) μ from
    funext (multinodeRewriting_eq_multinodeOp hcov μ f)]
  exact continuous_multinodeOp hX hcov.subset hcov.exists_mem
    (fun j ↦ (contDiff_polyInterp s d (σ j) f).continuous) hμ

/-- Resampling a degree-$n$ Positive-Interior cubature rule via `multinodeRewriting` of degree $d$
is exact on `RadialBasis.euclideanPolySubspace s (min n d)`. -/
theorem cubatureEval_multinodeRewriting_exact {n ν : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin s))} {w : EuclideanSpace ℝ (Fin s) → ℝ}
    {Ξ : Fin ν → EuclideanSpace ℝ (Fin s)} {weights : Fin ν → ℝ}
    (hPI : IsPICubatureRule s n Ω w Ξ weights) (hX : X.Nonempty)
    (hcov : IsUnisolventStencilCover s d X σ) {μ : ℝ} (hμ : 0 < μ)
    {p : EuclideanSpace ℝ (Fin s) → ℝ} (hp : p ∈ euclideanPolySubspace s (min n d)) :
    cubatureEval Ξ weights (multinodeRewriting s d X σ μ p) =
      weightedDomainIntegral Ω w p :=
  hPI.cubatureEval_interp_exact_of_reproduces
    (fun q hq P _ ↦ multinodeRewriting_eq_of_mem_euclideanPolySubspace hX hcov hμ (p := q) hq P) hp

end MultinodeRewritingProps

end MultinodeRewriting

/-! ### 2. Local and Global Polynomial Projector $L^\infty$ Norms $\|\pi_j\|_\infty$ -/

section LocalProjectorNorm

/-- Local polynomial interpolation projector $L^\infty$ norm $\|\pi_\tau\|_\infty$ evaluated on the
barycentric cube $R_{2r}(P_\tau^{(b)})$. -/
noncomputable def localProjectorNorm (s d : ℕ) (r : ℝ)
    (τ : Finset (EuclideanSpace ℝ (Fin s))) : ℝ :=
  supNormOn (closedInfCube (stencilBarycenter τ) (2 * r))
    (fun Z ↦ ∑ y ∈ τ, |stencilLagrangeBasis s d τ y Z|)

theorem localProjectorNorm_def (s d : ℕ) (r : ℝ) (τ : Finset (EuclideanSpace ℝ (Fin s))) :
    localProjectorNorm s d r τ =
      supNormOn (closedInfCube (stencilBarycenter τ) (2 * r))
        (fun Z ↦ ∑ y ∈ τ, |stencilLagrangeBasis s d τ y Z|) := rfl

/-- Nonnegativity of `localProjectorNorm`. -/
theorem localProjectorNorm_nonneg (s d : ℕ) (r : ℝ) (τ : Finset (EuclideanSpace ℝ (Fin s))) :
    0 ≤ localProjectorNorm s d r τ :=
  supNormOn_nonneg _ _

private lemma bddAbove_lebesgueSum_closedInfCube (s d : ℕ) (r : ℝ)
    (τ : Finset (EuclideanSpace ℝ (Fin s))) :
    BddAbove ((fun Z ↦ |(∑ y ∈ τ, |stencilLagrangeBasis s d τ y Z|)|) ''
      closedInfCube (stencilBarycenter τ) (2 * r)) := by
  have hcont : Continuous (fun Z : EuclideanSpace ℝ (Fin s) ↦
      |(∑ y ∈ τ, |stencilLagrangeBasis s d τ y Z|)|) :=
    continuous_abs.comp (continuous_finsetSum τ fun y _ ↦
      continuous_abs.comp
        (continuous_of_mem_euclideanPolySubspace (stencilLagrangeBasis_mem s d τ y)))
  exact ((isCompact_closedInfCube (stencilBarycenter τ) (2 * r)).image hcont).bddAbove

/-- Pointwise Lebesgue sum bound on $R_{2r}(P_\tau^{(b)})$. -/
theorem sum_abs_stencilLagrangeBasis_le_localProjectorNorm {s d : ℕ} (r : ℝ)
    (τ : Finset (EuclideanSpace ℝ (Fin s))) {Z : EuclideanSpace ℝ (Fin s)}
    (hZ : Z ∈ closedInfCube (stencilBarycenter τ) (2 * r)) :
    ∑ y ∈ τ, |stencilLagrangeBasis s d τ y Z| ≤ localProjectorNorm s d r τ := by
  have hle := abs_le_supNormOn (bddAbove_lebesgueSum_closedInfCube s d r τ) hZ
  rwa [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), ← localProjectorNorm_def] at hle

/-- Pointwise operator bound $|\pi_\tau[g](Z)| \le \|\pi_\tau\|_\infty B$ on $R_{2r}(P_\tau^{(b)})$
whenever $|g(y)| \le B$ on a unisolvent stencil $\tau$. -/
theorem abs_polyInterp_le_localProjectorNorm {s d : ℕ} {r B : ℝ}
    {τ : Finset (EuclideanSpace ℝ (Fin s))} (hτ : IsStencilUnisolvent s d τ)
    {g : EuclideanSpace ℝ (Fin s) → ℝ} (hg : ∀ y ∈ τ, |g y| ≤ B)
    {Z : EuclideanSpace ℝ (Fin s)} (hZ : Z ∈ closedInfCube (stencilBarycenter τ) (2 * r)) :
    |polyInterp s d τ g Z| ≤ localProjectorNorm s d r τ * B := by
  obtain ⟨y₀, hy₀⟩ := isStencilUnisolvent_nonempty hτ
  have hB : 0 ≤ B := (abs_nonneg (g y₀)).trans (hg y₀ hy₀)
  rw [polyInterp_eq_sum_stencilLagrangeBasis hτ g Z]
  calc |∑ y ∈ τ, stencilLagrangeBasis s d τ y Z * g y|
      ≤ ∑ y ∈ τ, |stencilLagrangeBasis s d τ y Z| * |g y| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ ∑ y ∈ τ, |stencilLagrangeBasis s d τ y Z| * B :=
        Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hg y hy) (abs_nonneg _)
    _ = (∑ y ∈ τ, |stencilLagrangeBasis s d τ y Z|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ localProjectorNorm s d r τ * B :=
        mul_le_mul_of_nonneg_right (sum_abs_stencilLagrangeBasis_le_localProjectorNorm r τ hZ) hB

/-- On any unisolvent stencil $\tau$ with $r \ge 0$, `1 ≤ localProjectorNorm s d r τ`. -/
theorem one_le_localProjectorNorm {s d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {τ : Finset (EuclideanSpace ℝ (Fin s))} (hτ : IsStencilUnisolvent s d τ) :
    1 ≤ localProjectorNorm s d r τ := by
  have h1 := abs_polyInterp_le_localProjectorNorm (B := 1) hτ (g := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ by norm_num)
    (self_mem_closedInfCube (stencilBarycenter τ) (mul_nonneg zero_le_two hr))
  rw [polyInterp_eq_self_of_mem hτ (const_mem_euclideanPolySubspace s d 1)] at h1
  simpa using h1

/-- Operator-norm identity: for a unisolvent stencil $\tau$ and $r \ge 0$, `localProjectorNorm`
coincides with
$\sup_{|g| \le 1\text{ on }\tau} \sup_{Z \in R_{2r}(P_\tau^{(b)})} |\pi_\tau[g](Z)|$. -/
theorem localProjectorNorm_eq_opNorm {s d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {τ : Finset (EuclideanSpace ℝ (Fin s))} (hτ : IsStencilUnisolvent s d τ) :
    localProjectorNorm s d r τ =
      sSup ((fun g : EuclideanSpace ℝ (Fin s) → ℝ ↦
        supNormOn (closedInfCube (stencilBarycenter τ) (2 * r)) (polyInterp s d τ g)) ''
          {g | ∀ y ∈ τ, |g y| ≤ 1}) := by
  classical
  let C := closedInfCube (stencilBarycenter τ) (2 * r)
  have hC_ne : C.Nonempty := ⟨stencilBarycenter τ,
    self_mem_closedInfCube _ (mul_nonneg zero_le_two hr)⟩
  let S := (fun g : EuclideanSpace ℝ (Fin s) → ℝ ↦ supNormOn C (polyInterp s d τ g)) ''
    {g | ∀ y ∈ τ, |g y| ≤ 1}
  have hS_ne : S.Nonempty := ⟨_, ⟨0, fun _ _ ↦ by simp, rfl⟩⟩
  have hsup_le : ∀ g : EuclideanSpace ℝ (Fin s) → ℝ, (∀ y ∈ τ, |g y| ≤ 1) →
      supNormOn C (polyInterp s d τ g) ≤ localProjectorNorm s d r τ := fun g hg ↦ by
    rw [supNormOn_def]
    refine csSup_le (hC_ne.image _) ?_
    rintro _ ⟨Z, hZ, rfl⟩
    simpa using abs_polyInterp_le_localProjectorNorm (B := 1) hτ hg hZ
  have hS_bdd : BddAbove S :=
    ⟨localProjectorNorm s d r τ, by rintro _ ⟨g, hg, rfl⟩; exact hsup_le g hg⟩
  refine le_antisymm ?_ (csSup_le hS_ne <| by rintro _ ⟨g, hg, rfl⟩; exact hsup_le g hg)
  rw [localProjectorNorm_def, supNormOn_def]
  refine csSup_le (hC_ne.image _) ?_
  rintro _ ⟨Z, hZ, rfl⟩
  let gZ : EuclideanSpace ℝ (Fin s) → ℝ :=
    fun y ↦ if 0 ≤ stencilLagrangeBasis s d τ y Z then 1 else -1
  have hgZ_mem : gZ ∈ {g : EuclideanSpace ℝ (Fin s) → ℝ | ∀ y ∈ τ, |g y| ≤ 1} := fun y _ ↦ by
    dsimp only [gZ]; split_ifs <;> norm_num
  have heval : polyInterp s d τ gZ Z = ∑ y ∈ τ, |stencilLagrangeBasis s d τ y Z| := by
    rw [polyInterp_eq_sum_stencilLagrangeBasis hτ gZ Z]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [gZ]; split_ifs with hpos
    · rw [mul_one, abs_of_nonneg hpos]
    · rw [mul_neg_one, abs_of_neg (not_le.mp hpos)]
  have hbdd_gZ : BddAbove ((fun W ↦ |polyInterp s d τ gZ W|) '' C) :=
    ((isCompact_closedInfCube (stencilBarycenter τ) (2 * r)).image
      (continuous_abs.comp (contDiff_polyInterp s d τ gZ).continuous)).bddAbove
  calc |(∑ y ∈ τ, |stencilLagrangeBasis s d τ y Z|)|
      = |polyInterp s d τ gZ Z| := by rw [heval]
    _ ≤ supNormOn C (polyInterp s d τ gZ) := abs_le_supNormOn hbdd_gZ hZ
    _ ≤ sSup S := le_csSup hS_bdd ⟨gZ, hgZ_mem, rfl⟩

/-- Maximum local polynomial projector norm $\max_{j \in \kappa} \|\pi_{\sigma_j}\|_\infty$ across
all stencils of a nonempty finite family. -/
noncomputable def maxProjectorNorm (s d : ℕ) {κ : Type*} [Fintype κ] [Nonempty κ] (r : ℝ)
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) : ℝ :=
  (Finset.univ : Finset κ).sup' Finset.univ_nonempty (fun j ↦ localProjectorNorm s d r (σ j))

theorem maxProjectorNorm_def (s d : ℕ) {κ : Type*} [Fintype κ] [Nonempty κ] (r : ℝ)
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) :
    maxProjectorNorm s d r σ =
      (Finset.univ : Finset κ).sup' Finset.univ_nonempty
        (fun j ↦ localProjectorNorm s d r (σ j)) := rfl

/-- Each stencil's `localProjectorNorm` is bounded by `maxProjectorNorm`. -/
theorem localProjectorNorm_le_maxProjectorNorm {s d : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ]
    (r : ℝ) (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) (j : κ) :
    localProjectorNorm s d r (σ j) ≤ maxProjectorNorm s d r σ :=
  Finset.le_sup' (fun k ↦ localProjectorNorm s d r (σ k)) (Finset.mem_univ j)

/-- Nonnegativity of `maxProjectorNorm`. -/
theorem maxProjectorNorm_nonneg (s d : ℕ) {κ : Type*} [Fintype κ] [Nonempty κ] (r : ℝ)
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) : 0 ≤ maxProjectorNorm s d r σ := by
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  exact (localProjectorNorm_nonneg s d r (σ j₀)).trans
    (localProjectorNorm_le_maxProjectorNorm r σ j₀)

/-- Lower bound `1 ≤ maxProjectorNorm s d r σ` for $r \ge 0$ when all stencils are unisolvent. -/
theorem one_le_maxProjectorNorm {s d : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ] {r : ℝ}
    (hr : 0 ≤ r) {σ : κ → Finset (EuclideanSpace ℝ (Fin s))}
    (huni : ∀ j, IsStencilUnisolvent s d (σ j)) : 1 ≤ maxProjectorNorm s d r σ := by
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  exact (one_le_localProjectorNorm hr (huni j₀)).trans
    (localProjectorNorm_le_maxProjectorNorm r σ j₀)

end LocalProjectorNorm

/-! ### 3. Dell'Accio--Di Tommaso $O(h^{d+1})$ Uniform Convergence Theorem -/

section Convergence

/-- Local Taylor-growth prefactor $\mathrm{polyGrowthConst}(d)\,(\sqrt{s})^{2 d + 1} / (d + 1)!$. -/
noncomputable def msLocalConst (s d : ℕ) : ℝ :=
  polyGrowthConst d * (Real.sqrt s) ^ (2 * d + 1) / ((d + 1).factorial : ℝ)

theorem msLocalConst_def (s d : ℕ) : msLocalConst s d =
    polyGrowthConst d * (Real.sqrt s) ^ (2 * d + 1) / ((d + 1).factorial : ℝ) := rfl

/-- Strict positivity of `msLocalConst s d` for $s \ge 1$. -/
theorem msLocalConst_pos {s : ℕ} (hs : 1 ≤ s) (d : ℕ) : 0 < msLocalConst s d := by
  rw [msLocalConst_def]
  have hs_pos : (0 : ℝ) < Real.sqrt s := Real.sqrt_pos.mpr (by exact_mod_cast hs)
  have hpg : 0 < polyGrowthConst d := polyGrowthConst_pos d
  positivity

/-- Explicit dimension-degree-exponent constant $C(s, d, \mu) > 0$ in the uniform $O(h^{d+1})$
convergence estimate for `multinodeRewriting`. -/
noncomputable def msConvergenceFactor (s d : ℕ) (μ : ℝ) : ℝ :=
  let md : ℝ := ((s + d).choose d : ℝ)
  msLocalConst s d * ((2 : ℝ) ^ (d + 1) +
    4 * (s : ℝ) * (6 : ℝ) ^ (s - 1) * (3 * Real.sqrt s) ^ (md * μ) * (4 : ℝ) ^ (d + 1) *
      ∑' k : ℕ, (k : ℝ) ^ (((s + d : ℕ) : ℝ) - md * μ))

theorem msConvergenceFactor_def (s d : ℕ) (μ : ℝ) :
    msConvergenceFactor s d μ =
      msLocalConst s d * ((2 : ℝ) ^ (d + 1) +
        4 * (s : ℝ) * (6 : ℝ) ^ (s - 1) *
          (3 * Real.sqrt s) ^ (((s + d).choose d : ℝ) * μ) * (4 : ℝ) ^ (d + 1) *
          ∑' k : ℕ, (k : ℝ) ^ (((s + d : ℕ) : ℝ) - ((s + d).choose d : ℝ) * μ)) := rfl

/-- Strict positivity $0 < \mathrm{msConvergenceFactor}(s, d, \mu)$ for $s \ge 1$. -/
theorem msConvergenceFactor_pos {s : ℕ} (hs : 1 ≤ s) (d : ℕ) (μ : ℝ) :
    0 < msConvergenceFactor s d μ := by
  rw [msConvergenceFactor_def]
  have hloc := msLocalConst_pos hs d
  have htsum : 0 ≤ ∑' k : ℕ, (k : ℝ) ^ (((s + d : ℕ) : ℝ) - ((s + d).choose d : ℝ) * μ) :=
    tsum_nonneg fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
  have htail : 0 ≤ 4 * (s : ℝ) * (6 : ℝ) ^ (s - 1) *
      (3 * Real.sqrt s) ^ (((s + d).choose d : ℝ) * μ) * (4 : ℝ) ^ (d + 1) *
      ∑' k : ℕ, (k : ℝ) ^ (((s + d : ℕ) : ℝ) - ((s + d).choose d : ℝ) * μ) := by
    have hrpow : 0 ≤ (3 * Real.sqrt s) ^ (((s + d).choose d : ℝ) * μ) :=
      Real.rpow_nonneg (by positivity) _
    positivity
  have hsum_pos : 0 < (2 : ℝ) ^ (d + 1) + 4 * (s : ℝ) * (6 : ℝ) ^ (s - 1) *
      (3 * Real.sqrt s) ^ (((s + d).choose d : ℝ) * μ) * (4 : ℝ) ^ (d + 1) *
      ∑' k : ℕ, (k : ℝ) ^ (((s + d : ℕ) : ℝ) - ((s + d).choose d : ℝ) * μ) :=
    add_pos_of_pos_of_nonneg (by positivity) htail
  exact mul_pos hloc hsum_pos

private lemma multinodeWeight_le_one {s d : ℕ} {κ : Type*} [Fintype κ]
    {X : Finset (EuclideanSpace ℝ (Fin s))} (hX : X.Nonempty)
    {σ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcov : IsUnisolventStencilCover s d X σ)
    {μ : ℝ} (hμ : 0 < μ) (j : κ) (P : EuclideanSpace ℝ (Fin s)) :
    multinodeWeight X σ μ j P ≤ 1 :=
  (Finset.single_le_sum (fun l _ ↦ multinodeWeight_nonneg X σ μ l P)
    (Finset.mem_univ j)).trans_eq (hcov.sum_multinodeWeight_eq_one hX hμ P)

private lemma multinodeWeight_le_on_msShell {s d : ℕ} (hs : 1 ≤ s) {κ : Type*} [Fintype κ]
    [Nonempty κ] {Ω : Set (EuclideanSpace ℝ (Fin s))} (hΩ : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    {X : Finset (EuclideanSpace ℝ (Fin s))}
    {σ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcov : IsUnisolventStencilCover s d X σ)
    (hh : 0 < msMeshParam Ω σ) {μ : ℝ} (hμ : 0 < μ)
    {P : EuclideanSpace ℝ (Fin s)} (hP : P ∈ Ω) (hPX : P ∉ X) {k : ℕ} (hk : 1 ≤ k)
    {j : κ} (hj : j ∈ msShell Ω σ P k) :
    multinodeWeight X σ μ j P ≤
      (3 * Real.sqrt s) ^ (((s + d).choose d : ℝ) * μ) *
        (k : ℝ) ^ (-(((s + d).choose d : ℝ) * μ)) := by
  let h := msMeshParam Ω σ
  let md := (s + d).choose d
  have hs_pos : (0 : ℝ) < Real.sqrt s := Real.sqrt_pos.mpr (by exact_mod_cast hs)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨j₀, y₀, hy₀_P, hy₀_j₀⟩ :=
    exists_stencil_inter_closedInfCube_msMeshParam hΩ hcov.stencil_nonempty hP
  obtain ⟨Q₀, -, hQ₀_sub⟩ := exists_mem_subset_closedInfCube_msMeshParam hΩ hΩ_ne σ j₀
  have hQ₀_y₀ : Q₀ ∈ closedInfCube y₀ h := mem_closedInfCube_comm.mp (hQ₀_sub hy₀_j₀)
  have hQ₀_P : Q₀ ∈ closedInfCube P (h + h) := closedInfCube_subset_closedInfCube_add hy₀_P hQ₀_y₀
  let B : ℝ := (3 * Real.sqrt s * h) ^ μ
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by positivity) μ
  have hden_ge : (B ^ md)⁻¹ ≤ ∑ l : κ, ∏ y ∈ σ l, ‖P - y‖ ^ (-μ) := by
    have hj₀_ge : (B⁻¹) ^ md ≤ ∏ y ∈ σ j₀, ‖P - y‖ ^ (-μ) := by
      have hprod : ∏ _y ∈ σ j₀, B⁻¹ ≤ ∏ y ∈ σ j₀, ‖P - y‖ ^ (-μ) := by
        gcongr with y hy
        have hy_3h : y ∈ closedInfCube P (3 * h) := by
          rw [show (3 : ℝ) * h = (h + h) + h by ring]
          exact closedInfCube_subset_closedInfCube_add hQ₀_P (hQ₀_sub hy)
        have hy_le : ‖P - y‖ ≤ 3 * Real.sqrt s * h := by
          rw [norm_sub_rev]
          exact (norm_sub_le_of_mem_closedInfCube (by positivity) hy_3h).trans_eq (by ring)
        have hy_pos : 0 < ‖P - y‖ :=
          norm_sub_pos_iff.mpr fun heq ↦ hPX (heq ▸ hcov.subset j₀ hy)
        rw [Real.rpow_neg (norm_nonneg _)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hy_pos μ)
          (Real.rpow_le_rpow hy_pos.le hy_le hμ.le)
      rwa [Finset.prod_const, hcov.card_eq j₀] at hprod
    rw [inv_pow] at hj₀_ge
    exact hj₀_ge.trans (Finset.single_le_sum (f := fun l ↦ ∏ y ∈ σ l, ‖P - y‖ ^ (-μ))
      (fun l _ ↦ Finset.prod_nonneg fun y _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.mem_univ j₀))
  let A : ℝ := ((k : ℝ) * h) ^ μ
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (by positivity) μ
  have hnum_le : ∏ y ∈ σ j, ‖P - y‖ ^ (-μ) ≤ (A ^ md)⁻¹ := by
    obtain ⟨hnot_in, -⟩ := mem_msShell_iff.mp hj
    have hprod : ∏ y ∈ σ j, ‖P - y‖ ^ (-μ) ≤ ∏ _y ∈ σ j, A⁻¹ := by
      gcongr with y hy
      have hy_not : y ∉ closedInfCube P ((2 * (k : ℝ) - 1) * h) := fun hm ↦ hnot_in ⟨y, hm, hy⟩
      have hgt : (2 * (k : ℝ) - 1) * h < ‖P - y‖ := by
        rw [norm_sub_rev]; exact lt_norm_sub_of_notMem_closedInfCube hy_not
      have hk1_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hkh_le : (k : ℝ) * h ≤ ‖P - y‖ :=
        (mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) ≤ 2 * (k : ℝ) - 1) hh.le).trans hgt.le
      rw [Real.rpow_neg (norm_nonneg _)]
      exact inv_anti₀ hA_pos (Real.rpow_le_rpow (by positivity) hkh_le hμ.le)
    rwa [Finset.prod_const, hcov.card_eq j, inv_pow] at hprod
  rw [multinodeWeight_of_not_mem σ μ j hPX]
  have hBmd_pos : 0 < (B ^ md)⁻¹ := inv_pos.mpr (pow_pos hB_pos md)
  calc (∏ y ∈ σ j, ‖P - y‖ ^ (-μ)) / ∑ l : κ, ∏ y ∈ σ l, ‖P - y‖ ^ (-μ)
      ≤ (A ^ md)⁻¹ / (B ^ md)⁻¹ :=
        div_le_div₀ (inv_nonneg.mpr (pow_nonneg hA_pos.le md)) hnum_le hBmd_pos hden_ge
    _ = (B / A) ^ md := by
        rw [div_eq_mul_inv, inv_inv, ← div_eq_inv_mul, div_pow]
    _ = (3 * Real.sqrt s) ^ ((md : ℝ) * μ) * (k : ℝ) ^ (-((md : ℝ) * μ)) := by
        have hBA : B / A = (3 * Real.sqrt s) ^ μ * (k : ℝ) ^ (-μ) := by
          dsimp only [B, A]
          rw [← Real.div_rpow (by positivity) (by positivity) μ,
            mul_div_mul_right _ _ hh.ne', div_eq_mul_inv,
            Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow hk_pos.le, Real.rpow_neg hk_pos.le]
        rw [hBA, mul_pow, ← Real.rpow_natCast ((3 * Real.sqrt s) ^ μ) md,
          ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((k : ℝ) ^ (-μ)) md,
          ← Real.rpow_mul hk_pos.le]
        congr 2 <;> ring

private lemma abs_sub_polyInterp_le_of_inter_closedInfCube {s d : ℕ} {κ : Type*}
    [Fintype κ] [Nonempty κ] {Ω : Set (EuclideanSpace ℝ (Fin s))} (hΩ : IsConvexBody Ω)
    {X : Finset (EuclideanSpace ℝ (Fin s))} (hX_sub : (X : Set (EuclideanSpace ℝ (Fin s))) ⊆ Ω)
    {σ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcov : IsUnisolventStencilCover s d X σ)
    {f : EuclideanSpace ℝ (Fin s) → ℝ} (hf : MemCd1 s d Ω f)
    (hh : 0 < msMeshParam Ω σ) {P : EuclideanSpace ℝ (Fin s)} (hP : P ∈ Ω) {L : ℝ} (hL : 1 ≤ L)
    {j : κ}
    (hj : (closedInfCube P (L * msMeshParam Ω σ) ∩
      (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty) :
    |f P - polyInterp s d (σ j) f P| ≤
      msLocalConst s d * (1 + maxProjectorNorm s d (msMeshParam Ω σ) σ) *
        cd1Seminorm s d Ω f * (msMeshParam Ω σ) ^ (d + 1) * (L + 1) ^ (d + 1) := by
  let h := msMeshParam Ω σ
  obtain ⟨y₁, hy₁_P, hy₁_j⟩ := hj
  obtain ⟨Qj, hQj_Ω, hQj_sub⟩ :=
    exists_mem_subset_closedInfCube_msMeshParam hΩ.1 hΩ.nonempty σ j
  have hP_Qj : P ∈ closedInfCube Qj ((L + 1) * h) := by
    rw [show (L + 1) * h = h + L * h by ring]
    exact closedInfCube_subset_closedInfCube_add (hQj_sub hy₁_j) (mem_closedInfCube_comm.mp hy₁_P)
  let T := taylorPolyWithin d Ω Qj f
  have hsplit : f P - polyInterp s d (σ j) f P =
      (f P - T P) + polyInterp s d (σ j) (T - f) P := by
    rw [polyInterp_sub, Pi.sub_apply,
      polyInterp_eq_self_of_mem (hcov.unisolvent j)
        (taylorPolyWithin_mem_euclideanPolySubspace d Ω Qj f)]
    ring
  have hcd_nn : 0 ≤ cd1Seminorm s d Ω f := cd1Seminorm_nonneg s d Ω f
  let B₀ : ℝ := ((Real.sqrt s) ^ (2 * d + 1) / ((d + 1).factorial : ℝ)) *
    cd1Seminorm s d Ω f * h ^ (d + 1)
  have hB₀_nn : 0 ≤ B₀ := by positivity
  have hsqrt_pow : (Real.sqrt s) ^ d * (Real.sqrt s) ^ (d + 1) = (Real.sqrt s) ^ (2 * d + 1) := by
    rw [← pow_add, show d + (d + 1) = 2 * d + 1 by omega]
  have hterm1 : |f P - T P| ≤ msLocalConst s d * cd1Seminorm s d Ω f * h ^ (d + 1) *
      (L + 1) ^ (d + 1) := by
    have htay := abs_sub_taylorPolyWithin_le_cd1 hΩ hf hQj_Ω hP
    have hnorm : ‖P - Qj‖ ^ (d + 1) ≤
        (Real.sqrt s) ^ (d + 1) * (L + 1) ^ (d + 1) * h ^ (d + 1) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le_of_mem_closedInfCube (by positivity) hP_Qj) (d + 1)
      exact h1.trans_eq (by rw [mul_pow, mul_pow]; ring)
    have hpg := one_le_polyGrowthConst d
    calc |f P - T P|
        ≤ ((Real.sqrt s) ^ d / ((d + 1).factorial : ℝ)) * cd1Seminorm s d Ω f *
            ((Real.sqrt s) ^ (d + 1) * (L + 1) ^ (d + 1) * h ^ (d + 1)) :=
          htay.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
      _ = 1 * (((Real.sqrt s) ^ (2 * d + 1) / ((d + 1).factorial : ℝ)) *
            cd1Seminorm s d Ω f * h ^ (d + 1) * (L + 1) ^ (d + 1)) := by
          rw [← hsqrt_pow]; ring
      _ ≤ polyGrowthConst d * (((Real.sqrt s) ^ (2 * d + 1) / ((d + 1).factorial : ℝ)) *
            cd1Seminorm s d Ω f * h ^ (d + 1) * (L + 1) ^ (d + 1)) :=
          mul_le_mul_of_nonneg_right hpg (by positivity)
      _ = msLocalConst s d * cd1Seminorm s d Ω f * h ^ (d + 1) * (L + 1) ^ (d + 1) := by
          rw [msLocalConst_def]; ring
  have hterm2 : |polyInterp s d (σ j) (T - f) P| ≤
      msLocalConst s d * maxProjectorNorm s d h σ * cd1Seminorm s d Ω f * h ^ (d + 1) *
        (L + 1) ^ (d + 1) := by
    have hnode_err : ∀ y ∈ σ j, |(T - f) y| ≤ B₀ := fun y hy ↦ by
      rw [Pi.sub_apply, abs_sub_comm]
      have htay := abs_sub_taylorPolyWithin_le_cd1 hΩ hf hQj_Ω (hX_sub (hcov.subset j hy))
      have hnorm : ‖y - Qj‖ ^ (d + 1) ≤ (Real.sqrt s) ^ (d + 1) * h ^ (d + 1) :=
        (pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le_of_mem_closedInfCube hh.le (hQj_sub hy)) (d + 1)).trans_eq (mul_pow _ _ _)
      exact (htay.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))).trans_eq
        (by dsimp only [B₀]; rw [← hsqrt_pow]; ring)
    let bj := stencilBarycenter (σ j)
    have hQj_bj : Qj ∈ closedInfCube bj h :=
      mem_closedInfCube_comm.mp
        (stencilBarycenter_mem_closedInfCube (hcov.stencil_nonempty j) hQj_sub)
    have hP_bj : P ∈ closedInfCube bj (((L + 2) / 2) * (2 * h)) := by
      rw [show ((L + 2) / 2) * (2 * h) = h + (L + 1) * h by ring]
      exact closedInfCube_subset_closedInfCube_add hQj_bj hP_Qj
    have hcube_err : ∀ Z ∈ closedInfCube bj (2 * h),
        |polyInterp s d (σ j) (T - f) Z| ≤ maxProjectorNorm s d h σ * B₀ := fun Z hZ ↦
      (abs_polyInterp_le_localProjectorNorm (hcov.unisolvent j) hnode_err hZ).trans
        (mul_le_mul_of_nonneg_right (localProjectorNorm_le_maxProjectorNorm h σ j) hB₀_nn)
    have hgrow := abs_eval_le_polyGrowthConst_closedInfCube
      (polyInterp_mem s d (σ j) (T - f)) (mul_pos zero_lt_two hh) (by linarith)
      (mul_nonneg (maxProjectorNorm_nonneg s d h σ) hB₀_nn) hcube_err hP_bj
    have hK_le : ((L + 2) / 2) ^ d ≤ (L + 1) ^ (d + 1) :=
      (pow_le_pow_left₀ (by positivity) (by linarith : (L + 2) / 2 ≤ L + 1) d).trans
        (pow_le_pow_right₀ (by linarith : 1 ≤ L + 1) (Nat.le_succ d))
    calc |polyInterp s d (σ j) (T - f) P|
        ≤ polyGrowthConst d * ((L + 2) / 2) ^ d * (maxProjectorNorm s d h σ * B₀) := hgrow
      _ ≤ polyGrowthConst d * (L + 1) ^ (d + 1) * (maxProjectorNorm s d h σ * B₀) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hK_le (polyGrowthConst_pos d).le)
            (mul_nonneg (maxProjectorNorm_nonneg s d h σ) hB₀_nn)
      _ = msLocalConst s d * maxProjectorNorm s d h σ * cd1Seminorm s d Ω f * h ^ (d + 1) *
            (L + 1) ^ (d + 1) := by
          dsimp only [B₀]; rw [msLocalConst_def]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- **Explicit Dell'Accio--Di Tommaso $O(h^{d+1})$ Uniform Convergence Bound** for the Multinode
Shepard operator on a convex body $\Omega \subset \mathbb{R}^s$ ($s \ge 1$) when
$\mu > (s + d + 1) / \binom{s + d}{d}$. -/
theorem supNormOn_sub_multinodeRewriting_le_explicit {s d : ℕ} (hs : 1 ≤ s) {μ : ℝ}
    (hμ : ((s + d + 1 : ℕ) : ℝ) / ((s + d).choose d : ℝ) < μ)
    {κ : Type*} [Fintype κ] [Nonempty κ]
    {Ω : Set (EuclideanSpace ℝ (Fin s))} (hΩ : IsConvexBody Ω)
    {X : Finset (EuclideanSpace ℝ (Fin s))} (hX_ne : X.Nonempty)
    (hX_sub : (X : Set (EuclideanSpace ℝ (Fin s))) ⊆ Ω)
    {σ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcov : IsUnisolventStencilCover s d X σ)
    {f : EuclideanSpace ℝ (Fin s) → ℝ} (hf : MemCd1 s d Ω f) :
    supNormOn Ω (fun P ↦ f P - multinodeRewriting s d X σ μ f P) ≤
      msConvergenceFactor s d μ * (1 + maxProjectorNorm s d (msMeshParam Ω σ) σ) *
        (msOverlapCount Ω σ : ℝ) * cd1Seminorm s d Ω f *
        (msMeshParam Ω σ) ^ (d + 1) := by
  let h := msMeshParam Ω σ
  let md : ℝ := ((s + d).choose d : ℝ)
  have hmd_pos : 0 < md := Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left d s))
  have hμ_pos : 0 < μ := (div_pos (by positivity) hmd_pos).trans hμ
  have hh_pos : 0 < h := msMeshParam_pos hs hΩ hX_ne hcov
  let Ebase : ℝ := msLocalConst s d * (1 + maxProjectorNorm s d h σ) *
    cd1Seminorm s d Ω f * h ^ (d + 1)
  have hEbase_nn : 0 ≤ Ebase := by
    have := (msLocalConst_pos hs d).le; have := maxProjectorNorm_nonneg s d h σ
    have := cd1Seminorm_nonneg s d Ω f; positivity
  let M : ℝ := (msOverlapCount Ω σ : ℝ)
  have hM_nn : 0 ≤ M := Nat.cast_nonneg _
  have hcf_nn : 0 ≤ msConvergenceFactor s d μ := (msConvergenceFactor_pos hs d μ).le
  have hexp_lt : ((s + d : ℕ) : ℝ) - md * μ < -1 := by
    have hmul : ((s + d + 1 : ℕ) : ℝ) < md * μ := by linarith [(div_lt_iff₀ hmd_pos).mp hμ]
    push_cast at hmul ⊢; linarith
  have hsum_p : Summable (fun k : ℕ ↦ (k : ℝ) ^ (((s + d : ℕ) : ℝ) - md * μ)) :=
    Real.summable_nat_rpow.mpr hexp_lt
  rw [supNormOn_def]; refine csSup_le (hΩ.nonempty.image _) ?_; rintro _ ⟨P, hP, rfl⟩; dsimp only
  by_cases hPX : P ∈ X
  · rw [multinodeRewriting_node hcov hμ_pos f hPX, sub_self, abs_zero]
    have := maxProjectorNorm_nonneg s d h σ; have := cd1Seminorm_nonneg s d Ω f; positivity
  · have habs_le : |f P - multinodeRewriting s d X σ μ f P| ≤
        ∑ j : κ, multinodeWeight X σ μ j P * |f P - polyInterp s d (σ j) f P| := by
      have hdiff : f P - multinodeRewriting s d X σ μ f P =
          ∑ j : κ, multinodeWeight X σ μ j P * (f P - polyInterp s d (σ j) f P) := by
        rw [multinodeRewriting_eq_multinodeOp hcov, multinodeOp_def]
        conv_lhs => rw [show f P = (∑ j : κ, multinodeWeight X σ μ j P) * f P by
          rw [hcov.sum_multinodeWeight_eq_one hX_ne hμ_pos P, one_mul]]
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
      rw [hdiff]; refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (multinodeWeight_nonneg X σ μ j P)])
    obtain ⟨N, hpart⟩ := exists_sum_eq_msShellZero_add_sum_msShell hh_pos hcov.stencil_nonempty P
    have hS0 : ∑ j ∈ msShellZero Ω σ P,
        multinodeWeight X σ μ j P * |f P - polyInterp s d (σ j) f P| ≤
        (2 : ℝ) ^ (d + 1) * M * Ebase := by
      refine (Finset.sum_le_sum (g := fun _ ↦ Ebase * (2 : ℝ) ^ (d + 1)) fun j hj ↦ ?_).trans ?_
      · have hj_in : (closedInfCube P (1 * h) ∩
            (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty := by
          simpa [h] using mem_msShellZero_iff.mp hj
        have herr := abs_sub_polyInterp_le_of_inter_closedInfCube hΩ hX_sub hcov hf hh_pos
          hP le_rfl hj_in
        exact (mul_le_mul (multinodeWeight_le_one hX_ne hcov hμ_pos j P)
          (herr.trans_eq (by dsimp only [Ebase, h]; ring)) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      · rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_msShellZero_le σ hP))
          (by positivity)).trans_eq (by ring)
    let Cshell : ℝ := 4 * (s : ℝ) * (6 : ℝ) ^ (s - 1) *
      (3 * Real.sqrt s) ^ (md * μ) * (4 : ℝ) ^ (d + 1)
    have hCshell_nn : 0 ≤ Cshell := by
      have : 0 ≤ (3 * Real.sqrt s) ^ (md * μ) := Real.rpow_nonneg (by positivity) _; positivity
    have hSk : ∀ k ∈ Finset.Icc 1 N,
        (∑ j ∈ msShell Ω σ P k,
          multinodeWeight X σ μ j P * |f P - polyInterp s d (σ j) f P|) ≤
          Cshell * M * Ebase * (k : ℝ) ^ (((s + d : ℕ) : ℝ) - md * μ) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk1_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans_le hk1_r
      have hterm_k : ∀ j ∈ msShell Ω σ P k,
          multinodeWeight X σ μ j P * |f P - polyInterp s d (σ j) f P| ≤
            ((3 * Real.sqrt s) ^ (md * μ) * (k : ℝ) ^ (-(md * μ))) *
              (Ebase * (4 : ℝ) ^ (d + 1) * (k : ℝ) ^ (d + 1)) := by
        intro j hj
        have hw := multinodeWeight_le_on_msShell hs hΩ.1 hΩ.nonempty hcov hh_pos hμ_pos hP hPX
          hk1 hj
        have hj_out : (closedInfCube P ((2 * (k : ℝ) + 1) * h) ∩
            (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty := (mem_msShell_iff.mp hj).2
        have herr := abs_sub_polyInterp_le_of_inter_closedInfCube hΩ hX_sub hcov hf hh_pos hP
          (by linarith : 1 ≤ 2 * (k : ℝ) + 1) hj_out
        have hL_pow : (2 * (k : ℝ) + 1 + 1) ^ (d + 1) ≤ (4 : ℝ) ^ (d + 1) * (k : ℝ) ^ (d + 1) :=
          (pow_le_pow_left₀ (by positivity) (by linarith : 2 * (k : ℝ) + 1 + 1 ≤ 4 * (k : ℝ))
            (d + 1)).trans_eq (mul_pow _ _ _)
        have herr' : |f P - polyInterp s d (σ j) f P| ≤
            Ebase * (4 : ℝ) ^ (d + 1) * (k : ℝ) ^ (d + 1) :=
          (herr.trans (mul_le_mul_of_nonneg_left hL_pow hEbase_nn)).trans_eq
            (by dsimp only [Ebase, h]; ring)
        have hw_nn : 0 ≤ (3 * Real.sqrt s) ^ (md * μ) * (k : ℝ) ^ (-(md * μ)) :=
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hk_pos.le _)
        exact mul_le_mul hw herr' (abs_nonneg _) hw_nn
      have hcard_k : ((msShell Ω σ P k).card : ℝ) ≤
          4 * (s : ℝ) * (6 : ℝ) ^ (s - 1) * (k : ℝ) ^ (s - 1) * M := by
        have hc_nat := card_msShell_le hX_sub hcov.subset hh_pos P k
        have hc_real : ((msShell Ω σ P k).card : ℝ) ≤
            4 * (s : ℝ) * (4 * (k : ℝ) + 2) ^ (s - 1) * M := by
          dsimp only [M]; exact_mod_cast hc_nat
        have h46 : (4 * (k : ℝ) + 2) ^ (s - 1) ≤ (6 : ℝ) ^ (s - 1) * (k : ℝ) ^ (s - 1) :=
          (pow_le_pow_left₀ (by positivity) (by linarith : 4 * (k : ℝ) + 2 ≤ 6 * (k : ℝ))
            (s - 1)).trans_eq (mul_pow _ _ _)
        exact hc_real.trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h46 (by positivity)) hM_nn).trans_eq (by ring))
      have hk_rpow : (k : ℝ) ^ (s - 1) * (k : ℝ) ^ (-(md * μ)) * (k : ℝ) ^ (d + 1) =
          (k : ℝ) ^ (((s + d : ℕ) : ℝ) - md * μ) := by
        rw [← Real.rpow_natCast (k : ℝ) (s - 1), ← Real.rpow_natCast (k : ℝ) (d + 1),
          ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
        congr 1
        have hsd : ((s - 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) = ((s + d : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (s - 1) + (d + 1) = s + d)
        linarith
      let bnd : ℝ := ((3 * Real.sqrt s) ^ (md * μ) * (k : ℝ) ^ (-(md * μ))) *
        (Ebase * (4 : ℝ) ^ (d + 1) * (k : ℝ) ^ (d + 1))
      have hprod_nn : 0 ≤ bnd := by
        have := Real.rpow_nonneg (by positivity : 0 ≤ 3 * Real.sqrt s) (md * μ)
        have := Real.rpow_nonneg hk_pos.le (-(md * μ))
        positivity
      calc ∑ j ∈ msShell Ω σ P k,
            multinodeWeight X σ μ j P * |f P - polyInterp s d (σ j) f P|
          ≤ ∑ _j ∈ msShell Ω σ P k, bnd := Finset.sum_le_sum hterm_k
        _ = ((msShell Ω σ P k).card : ℝ) * bnd := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * (s : ℝ) * (6 : ℝ) ^ (s - 1) * (k : ℝ) ^ (s - 1) * M) * bnd :=
            mul_le_mul_of_nonneg_right hcard_k hprod_nn
        _ = Cshell * M * Ebase *
              ((k : ℝ) ^ (s - 1) * (k : ℝ) ^ (-(md * μ)) * (k : ℝ) ^ (d + 1)) := by
            dsimp only [Cshell, bnd]; ring
        _ = Cshell * M * Ebase * (k : ℝ) ^ (((s + d : ℕ) : ℝ) - md * μ) := by rw [hk_rpow]
    have htail_le : (∑ k ∈ Finset.Icc 1 N, ∑ j ∈ msShell Ω σ P k,
        multinodeWeight X σ μ j P * |f P - polyInterp s d (σ j) f P|) ≤
        Cshell * M * Ebase * ∑' k : ℕ, (k : ℝ) ^ (((s + d : ℕ) : ℝ) - md * μ) :=
      (Finset.sum_le_sum hSk).trans <| by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (hsum_p.sum_le_tsum (Finset.Icc 1 N) fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _)
          (by positivity)
    calc |f P - multinodeRewriting s d X σ μ f P|
        ≤ ∑ j : κ, multinodeWeight X σ μ j P * |f P - polyInterp s d (σ j) f P| := habs_le
      _ = _ := hpart _
      _ ≤ (2 : ℝ) ^ (d + 1) * M * Ebase +
            Cshell * M * Ebase * ∑' k : ℕ, (k : ℝ) ^ (((s + d : ℕ) : ℝ) - md * μ) :=
          add_le_add hS0 htail_le
      _ = msConvergenceFactor s d μ * (1 + maxProjectorNorm s d h σ) * M *
            cd1Seminorm s d Ω f * h ^ (d + 1) := by
          dsimp only [Cshell, Ebase, M, md, h]; rw [msConvergenceFactor_def]; ring

/-- **Dell'Accio--Di Tommaso $O(h^{d+1})$ Uniform Convergence Theorem** (`\cite{DADT19}`,
Subsection 2.4): for $s \ge 1$ and $\mu > (s + d + 1) / \binom{s + d}{d}$, there exists $C > 0$
depending only on $s, d, \mu$ such that on every convex body $\Omega \subset \mathbb{R}^s$, every
unisolvent stencil cover $\sigma$ of a nonempty scattered set $X \subseteq \Omega$, and every
$f \in C^{d,1}(\Omega)$,
$\|f - \Psi_\mu[f]\|_{\infty, \Omega} \le C (1 + \max_j \|\pi_j\|_\infty) M \|f\|_{d,1} h^{d+1}$. -/
theorem supNormOn_sub_multinodeRewriting_le {s d : ℕ} (hs : 1 ≤ s) {μ : ℝ}
    (hμ : ((s + d + 1 : ℕ) : ℝ) / ((s + d).choose d : ℝ) < μ) :
    ∃ C > 0, ∀ {κ : Type*} [Fintype κ] [Nonempty κ]
      {Ω : Set (EuclideanSpace ℝ (Fin s))}, IsConvexBody Ω →
      ∀ {X : Finset (EuclideanSpace ℝ (Fin s))}, X.Nonempty →
      (X : Set (EuclideanSpace ℝ (Fin s))) ⊆ Ω →
      ∀ {σ : κ → Finset (EuclideanSpace ℝ (Fin s))}, IsUnisolventStencilCover s d X σ →
      ∀ {f : EuclideanSpace ℝ (Fin s) → ℝ}, MemCd1 s d Ω f →
      supNormOn Ω (fun P ↦ f P - multinodeRewriting s d X σ μ f P) ≤
        C * (1 + maxProjectorNorm s d (msMeshParam Ω σ) σ) *
          (msOverlapCount Ω σ : ℝ) * cd1Seminorm s d Ω f *
          (msMeshParam Ω σ) ^ (d + 1) :=
  ⟨msConvergenceFactor s d μ, msConvergenceFactor_pos hs d μ,
    fun {_ _ _ _} hΩ {_} hX_ne hX_sub {_} hcov {_} hf ↦
      supNormOn_sub_multinodeRewriting_le_explicit hs hμ hΩ hX_ne hX_sub hcov hf⟩

/-- **Resampled PI Cubature Error Estimate with Multinode Shepard Interpolation**: combining
Section 2's resampled cubature bound with Subsection 2.4's $O(h^{d+1})$ uniform
convergence bound yields
$|I_\Omega(f) - Q_n(\Psi_\mu[f])| \le \|w\|_{L^1(\Omega)}
(2 E_n(f; \Omega) + C (1 + \max_j \|\pi_j\|_\infty) M \|f\|_{d,1} h^{d+1})$. -/
theorem abs_weightedDomainIntegral_sub_cubatureEval_multinodeRewriting_le {s d n ν : ℕ}
    (hs : 1 ≤ s) {μ : ℝ} (hμ : ((s + d + 1 : ℕ) : ℝ) / ((s + d).choose d : ℝ) < μ)
    {κ : Type*} [Fintype κ] [Nonempty κ]
    {Ω : Set (EuclideanSpace ℝ (Fin s))} (hΩ : IsConvexBody Ω)
    {w : EuclideanSpace ℝ (Fin s) → ℝ} (hw : IntegrableOn w Ω) (hν : 0 < ν)
    {Ξ : Fin ν → EuclideanSpace ℝ (Fin s)} {weights : Fin ν → ℝ}
    (hPI : IsPICubatureRule s n Ω w Ξ weights)
    {X : Finset (EuclideanSpace ℝ (Fin s))} (hX_ne : X.Nonempty)
    (hX_sub : (X : Set (EuclideanSpace ℝ (Fin s))) ⊆ Ω)
    {σ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcov : IsUnisolventStencilCover s d X σ)
    {f : EuclideanSpace ℝ (Fin s) → ℝ} (hf : MemCd1 s d Ω f) :
    |weightedDomainIntegral Ω w f -
        cubatureEval Ξ weights (multinodeRewriting s d X σ μ f)| ≤
      weightL1Norm Ω w *
        (2 * bestUniformPolyError s n Ω f +
          msConvergenceFactor s d μ * (1 + maxProjectorNorm s d (msMeshParam Ω σ) σ) *
            (msOverlapCount Ω σ : ℝ) * cd1Seminorm s d Ω f *
            (msMeshParam Ω σ) ^ (d + 1)) := by
  have hmd_pos : (0 : ℝ) < ((s + d).choose d : ℝ) :=
    by exact_mod_cast Nat.choose_pos (Nat.le_add_left d s)
  have hμ_pos : 0 < μ := (div_pos (by positivity) hmd_pos).trans hμ
  let g : EuclideanSpace ℝ (Fin s) → ℝ := fun P ↦ f P - multinodeRewriting s d X σ μ f P
  have hg_cont : ContinuousOn g Ω :=
    hf.1.continuousOn.sub (continuous_multinodeRewriting hX_ne hcov hμ_pos f).continuousOn
  have hbdd : BddAbove ((fun P ↦ |g P|) '' Ω) :=
    (hΩ.1.image_of_continuousOn hg_cont.abs).bddAbove
  have hnode : maxNodeInterpError hν Ξ f (multinodeRewriting s d X σ μ f) ≤
      supNormOn Ω g :=
    (maxNodeInterpError_le_iff hν Ξ f _ _).mpr fun k ↦
      abs_le_supNormOn hbdd (interior_subset (hPI.2.1 k))
  have hms := supNormOn_sub_multinodeRewriting_le_explicit hs hμ hΩ hX_ne hX_sub hcov hf
  have hcub := abs_weightedDomainIntegral_sub_cubatureEval_le hΩ.1 hw
    hf.1.continuousOn hν hPI (multinodeRewriting s d X σ μ f)
  have hw0 := weightL1Norm_nonneg Ω w
  exact hcub.trans (mul_le_mul_of_nonneg_left (by linarith) hw0)

end Convergence

/-! ### 4. Intended-Domain Non-Vacuity Witness on $[0, 1]^2 \subset \mathbb{R}^2$ -/

section Witnesses

/-- Intended-domain witness instantiating the triangular Multinode Shepard method ($s = 2, d = 1,
\mu = 2 > 4 / 3$) on the planar convex body $\Omega = [0, 1]^2$ with unisolvent triangle
$X = \{(0, 0), (1, 0), (0, 1)\} \subset \Omega$ and $f(x, y) = x^2 + y^2 \in C^{1,1}(\Omega)$. -/
theorem multinodeRewriting_unitSquare_triangle_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := planarBox 0 1 0 1
    let X : Finset (EuclideanSpace ℝ (Fin 2)) :=
      by classical exact {0, e₀, e₁}
    let σ : Unit → Finset (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ X
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun P ↦ (P 0) ^ 2 + (P 1) ^ 2
    IsConvexBody Ω ∧ X.Nonempty ∧ (X : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Ω ∧
      IsUnisolventStencilCover 2 1 X σ ∧ MemCd1 2 1 Ω f ∧
      0 < msMeshParam Ω σ ∧ msOverlapCount Ω σ = 1 ∧
      supNormOn Ω (fun P ↦ f P - multinodeRewriting 2 1 X σ 2 f P) ≤
        msConvergenceFactor 2 1 2 * (1 + maxProjectorNorm 2 1 (msMeshParam Ω σ) σ) *
          (msOverlapCount Ω σ : ℝ) * cd1Seminorm 2 1 Ω f *
          (msMeshParam Ω σ) ^ 2 := by
  classical
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := planarBox 0 1 0 1
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e₀, e₁}
  let σ : Unit → Finset (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ X
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun P ↦ (P 0) ^ 2 + (P 1) ^ 2
  have hΩ : IsConvexBody Ω := isConvexBody_planarBox zero_lt_one zero_lt_one
  have hX_ne : X.Nonempty := ⟨0, by simp [X]⟩
  have hX_sub : (X : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Ω := fun x hx ↦ by
    simp only [X, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [Ω, mem_planarBox_iff, e₀, e₁]
  have hcov : IsUnisolventStencilCover 2 1 X σ :=
    ⟨fun _ ↦ Finset.Subset.refl X, fun _ hx ↦ ⟨(), hx⟩,
      fun _ ↦ isStencilUnisolvent_triangle_fin_two⟩
  have hf_cd : ContDiff ℝ (2 : ℕ) f :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := (2 : ℕ))).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := (2 : ℕ))).pow 2)
  have hf : MemCd1 2 1 Ω f := MemCd1.of_contDiffOn_succ hΩ hf_cd.contDiffOn
  have hh_pos : 0 < msMeshParam Ω σ := msMeshParam_pos (by decide) hΩ hX_ne hcov
  have hov : msOverlapCount Ω σ = 1 :=
    le_antisymm ((msOverlapCount_le_card Ω σ).trans_eq Fintype.card_unit)
      (one_le_msOverlapCount hΩ.1 hΩ.nonempty hcov.stencil_nonempty)
  have hμ : (((2 + 1 + 1 : ℕ) : ℝ) / ((2 + 1).choose 1 : ℝ)) < (2 : ℝ) := by norm_num
  exact ⟨hΩ, hX_ne, hX_sub, hcov, hf, hh_pos, hov,
    supNormOn_sub_multinodeRewriting_le_explicit (by decide) hμ hΩ hX_ne hX_sub hcov hf⟩

end Witnesses

end Papers.arxiv_2307_07203

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Werner M. Seiler, Matthias Seiss, "On the
   Numerical Integration of Singular Initial and Boundary Value Problems for Generalised
   Lane-Emden and Thomas-Fermi Equations", arXiv:2301.01041, https://arxiv.org/abs/2301.01041.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometric Theory of Second-Order Implicit and Semi-Linear ODEs

This module formalizes under standard Lean axioms the jet-bundle, contact, and Vessiot
distribution foundations for second-order ordinary differential equations developed in
Section 2 of Seiler and Seiss (`arXiv:2301.01041v2`).

## Main declarations

* `Papers.arxiv_2301_01041.jetProj21`, `Papers.arxiv_2301_01041.jetProj10`,
  `Papers.arxiv_2301_01041.jet0Graph`, `Papers.arxiv_2301_01041.prolong1`,
  `Papers.arxiv_2301_01041.prolong2`: jet projections and curve prolongations into the
  zero-, first-, and second-order scalar jet spaces.
* `Papers.arxiv_2301_01041.implicitLocus2`, `Papers.arxiv_2301_01041.IsImplicit2SolOn`:
  the second-order differential equation locus $\mathcal{R}_2 = \{F = 0\}$ and prolonged-graph
  characterization of classical solutions.
* `Papers.arxiv_2301_01041.contactTrans`, `Papers.arxiv_2301_01041.contactVert`,
  `Papers.arxiv_2301_01041.contactDist2`, `Papers.arxiv_2301_01041.VecJet2`,
  `Papers.arxiv_2301_01041.vecContactDist2`: scalar and vector-valued second-order contact
  distributions $\mathcal{C}^{(2)}$, their dimensions ($2$ and $n + 1$ inside ambient dimension
  $3n + 1$), and prolonged-graph characterizations.
* `Papers.arxiv_2301_01041.vessiotDist2`, `Papers.arxiv_2301_01041.IsSingularity2`,
  `Papers.arxiv_2301_01041.IsRegularSingularity2`,
  `Papers.arxiv_2301_01041.IsIrregularSingularity2`,
  `Papers.arxiv_2301_01041.vessiotFieldX`: the Vessiot distribution
  $\mathcal{V}[\mathcal{R}_2]$, regular and irregular singularities, the spanning vector field
  $X$, first-integral invariance of $\mathcal{R}_2$, reparametrized prolonged-solution integral
  curves, and a singular counterexample to the converse.
* `Papers.arxiv_2301_01041.semilinearImplicit2`, `Papers.arxiv_2301_01041.projectedFieldY`,
  `Papers.arxiv_2301_01041.IsImpassePoint`, `Papers.arxiv_2301_01041.IsProperImpassePoint`,
  `Papers.arxiv_2301_01041.IsImproperImpassePoint`,
  `Papers.arxiv_2301_01041.projectedFieldYJacobian`,
  `Papers.arxiv_2301_01041.unstableEigenvector`: semi-linear reduction to $\mathcal{J}_1$,
  projection of $X$ onto $Y$, proper and improper impasse points, the Fréchet derivative and
  Jacobian of $Y$, its characteristic polynomial $(X - \delta) X (X - \gamma)$ at impasse
  points, the unstable eigenvector for eigenvalue $\delta$, and a Lane-Emden benchmark.

## Source correspondence

* Section 2, lines 170–197 (`eq:impl2`): jet spaces $\mathcal{J}_0, \mathcal{J}_1,
  \mathcal{J}_2$, prolonged graphs, locus $\mathcal{R}_2$, and implicit initial value problems.
* Section 2, lines 198–209 (`eq:condist2`) and Remark 2, lines 355–369: contact distributions
  and prolonged-graph characterizations for scalar equations and $n$-component systems.
* Section 2, lines 210–286 (`eq:vdimpl2`, `eq:Xvd`, `eq:sysvd`, Footnote 1): Vessiot
  distribution, regular and irregular singularities, autonomous system $X$, and solution curves.
* Section 2, lines 288–353 (`eq:sql2e`, `eq:Yvd`, `eq:sysvdql`): semi-linear equations,
  projected vector field $Y$, impasse points, Jacobian spectrum, and unstable tangent direction.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_01041

/-! ### 1. Jet Bundles, Prolongations, and Implicit Second-Order Equations -/

/-- Canonical projection $\pi_{2,1} : \mathcal{J}_2 \to \mathcal{J}_1$ forgetting the
second-derivative coordinate: $(x, u, u_1, u_2) \mapsto (x, u, u_1)$. -/
def jetProj21 (ρ : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (ρ.1, ρ.2.1, ρ.2.2.1)

/-- Definitional unfolding of `jetProj21`. -/
theorem jetProj21_def (ρ : ℝ × ℝ × ℝ × ℝ) : jetProj21 ρ = (ρ.1, ρ.2.1, ρ.2.2.1) := rfl

/-- Evaluation of `jetProj21` on a coordinate quadruple. -/
@[simp, grind =]
theorem jetProj21_mk (x u u₁ u₂ : ℝ) : jetProj21 (x, u, u₁, u₂) = (x, u, u₁) := rfl

/-- Canonical projection $\pi_{1,0} : \mathcal{J}_1 \to \mathcal{J}_0$ forgetting the
first-derivative coordinate: $(x, u, u_1) \mapsto (x, u)$. -/
def jetProj10 (ρ : ℝ × ℝ × ℝ) : ℝ × ℝ := (ρ.1, ρ.2.1)

/-- Definitional unfolding of `jetProj10`. -/
theorem jetProj10_def (ρ : ℝ × ℝ × ℝ) : jetProj10 ρ = (ρ.1, ρ.2.1) := rfl

/-- Evaluation of `jetProj10` on a coordinate triple. -/
@[simp, grind =]
theorem jetProj10_mk (x u u₁ : ℝ) : jetProj10 (x, u, u₁) = (x, u) := rfl

/-- Composite projection $\pi_{1,0} \circ \pi_{2,1}$ onto $\mathcal{J}_0$. -/
@[simp, grind =]
theorem jetProj10_jetProj21 (ρ : ℝ × ℝ × ℝ × ℝ) : jetProj10 (jetProj21 ρ) = (ρ.1, ρ.2.1) := rfl

/-- Zero-order graph curve $x \mapsto (x, \psi(x))$ in $\mathcal{J}_0 = \mathbb{R}^2$. -/
def jet0Graph (ψ : ℝ → ℝ) (x : ℝ) : ℝ × ℝ := (x, ψ x)

/-- Definitional unfolding of `jet0Graph`. -/
theorem jet0Graph_def (ψ : ℝ → ℝ) (x : ℝ) : jet0Graph ψ x = (x, ψ x) := rfl

/-- First-order prolonged graph $x \mapsto (x, \psi(x), \psi'(x))$ in
$\mathcal{J}_1 = \mathbb{R} \times \mathbb{R} \times \mathbb{R}$. -/
noncomputable def prolong1 (ψ : ℝ → ℝ) (x : ℝ) : ℝ × ℝ × ℝ := (x, ψ x, deriv ψ x)

/-- Definitional unfolding of `prolong1`. -/
theorem prolong1_def (ψ : ℝ → ℝ) (x : ℝ) : prolong1 ψ x = (x, ψ x, deriv ψ x) := rfl

/-- Projecting the first prolongation to $\mathcal{J}_0$ recovers the zero-order graph. -/
@[simp, grind =]
theorem jetProj10_prolong1 (ψ : ℝ → ℝ) (x : ℝ) : jetProj10 (prolong1 ψ x) = jet0Graph ψ x := rfl

/-- Second-order prolonged graph $x \mapsto (x, \psi(x), \psi'(x), \psi''(x))$ in
$\mathcal{J}_2 = \mathbb{R} \times \mathbb{R} \times \mathbb{R} \times \mathbb{R}$. -/
noncomputable def prolong2 (ψ : ℝ → ℝ) (x : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (x, ψ x, deriv ψ x, deriv (deriv ψ) x)

/-- Definitional unfolding of `prolong2`. -/
theorem prolong2_def (ψ : ℝ → ℝ) (x : ℝ) :
    prolong2 ψ x = (x, ψ x, deriv ψ x, deriv (deriv ψ) x) := rfl

/-- Projecting the second prolongation to $\mathcal{J}_1$ recovers the first prolongation. -/
@[simp, grind =]
theorem jetProj21_prolong2 (ψ : ℝ → ℝ) (x : ℝ) : jetProj21 (prolong2 ψ x) = prolong1 ψ x := rfl

/-- Zero locus $\mathcal{R}_2 = \{\rho \in \mathcal{J}_2 \mid F(\rho) = 0\}$ defining an
implicit second-order differential equation $F(x, u, u', u'') = 0$. -/
def implicitLocus2 (F : ℝ × ℝ × ℝ × ℝ → ℝ) : Set (ℝ × ℝ × ℝ × ℝ) := {ρ | F ρ = 0}

/-- Definitional unfolding of `implicitLocus2`. -/
theorem implicitLocus2_def (F : ℝ × ℝ × ℝ × ℝ → ℝ) : implicitLocus2 F = {ρ | F ρ = 0} := rfl

/-- Membership in `implicitLocus2 F` is vanishing of $F$. -/
@[simp, grind =]
theorem mem_implicitLocus2_iff (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) :
    ρ ∈ implicitLocus2 F ↔ F ρ = 0 := Iff.rfl

/-- Classical twice-differentiable solution predicate on a domain $I \subseteq \mathbb{R}$ for
the implicit second-order equation $F(x, u, u', u'') = 0$. -/
def IsImplicit2SolOn (F : ℝ × ℝ × ℝ × ℝ → ℝ) (I : Set ℝ) (ψ : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, DifferentiableAt ℝ ψ x ∧ DifferentiableAt ℝ (deriv ψ) x ∧ F (prolong2 ψ x) = 0

/-- Definitional unfolding of `IsImplicit2SolOn`. -/
theorem isImplicit2SolOn_def (F : ℝ × ℝ × ℝ × ℝ → ℝ) (I : Set ℝ) (ψ : ℝ → ℝ) :
    IsImplicit2SolOn F I ψ =
      ∀ x ∈ I, DifferentiableAt ℝ ψ x ∧ DifferentiableAt ℝ (deriv ψ) x ∧ F (prolong2 ψ x) = 0 :=
  rfl

/-- Pointwise characterization of `IsImplicit2SolOn`. -/
theorem isImplicit2SolOn_iff (F : ℝ × ℝ × ℝ × ℝ → ℝ) (I : Set ℝ) (ψ : ℝ → ℝ) :
    IsImplicit2SolOn F I ψ ↔
      ∀ x ∈ I, DifferentiableAt ℝ ψ x ∧ DifferentiableAt ℝ (deriv ψ) x ∧ F (prolong2 ψ x) = 0 :=
  Iff.rfl

/-- A twice-differentiable function $\psi$ on $I$ solves $F(x, u, u', u'') = 0$ on $I$ if and
only if its second-order prolonged graph lies entirely in $\mathcal{R}_2 = \{F = 0\}$. -/
theorem isImplicit2SolOn_iff_prolong2_mem_implicitLocus2
    (F : ℝ × ℝ × ℝ × ℝ → ℝ) (I : Set ℝ) (ψ : ℝ → ℝ)
    (hψ : ∀ x ∈ I, DifferentiableAt ℝ ψ x ∧ DifferentiableAt ℝ (deriv ψ) x) :
    IsImplicit2SolOn F I ψ ↔ ∀ x ∈ I, prolong2 ψ x ∈ implicitLocus2 F :=
  ⟨fun h x hx ↦ (h x hx).2.2, fun h x hx ↦ ⟨(hψ x hx).1, (hψ x hx).2, h x hx⟩⟩

/-- Witness that an implicit equation $F(y, u_0, u_1, u_2) = 0$ can admit distinct second-order
jet lifts over the same first-order initial datum $(y, u_0, u_1)$, requiring $u_2$ to be
prescribed in an implicit initial value problem. -/
theorem exists_distinct_implicitLocus2_lifts :
    ∃ (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ψ₁ ψ₂ : ℝ → ℝ),
      IsImplicit2SolOn F Set.univ ψ₁ ∧ IsImplicit2SolOn F Set.univ ψ₂ ∧
      prolong1 ψ₁ 0 = prolong1 ψ₂ 0 ∧ prolong2 ψ₁ 0 ≠ prolong2 ψ₂ 0 := by
  let ψ₁ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  let ψ₂ : ℝ → ℝ := fun x ↦ -(x ^ 2 / 2)
  have hd1p : deriv ψ₁ = fun x ↦ x := by
    ext x; exact (((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)).deriv
  have hd2p : deriv (deriv ψ₁) = fun _ ↦ 1 := by
    rw [hd1p]; ext x; exact (hasDerivAt_id x).deriv
  have hd1m : deriv ψ₂ = fun x ↦ -x := by
    ext x; exact ((((hasDerivAt_pow 2 x).div_const 2).neg).congr_deriv (by ring)).deriv
  have hd2m : deriv (deriv ψ₂) = fun _ ↦ -1 := by
    rw [hd1m]; ext x; exact (hasDerivAt_id x).neg.deriv
  refine ⟨fun ρ ↦ ρ.2.2.2 ^ 2 - 1, ψ₁, ψ₂, ?_, ?_, ?_, ?_⟩
  · exact fun x _ ↦ ⟨((hasDerivAt_pow 2 x).div_const 2).differentiableAt,
      by rw [hd1p]; exact differentiableAt_id, by simp [prolong2, hd2p]⟩
  · exact fun x _ ↦ ⟨(((hasDerivAt_pow 2 x).div_const 2).neg).differentiableAt,
      by rw [hd1m]; exact differentiableAt_id.neg, by simp [prolong2, hd2m]⟩
  · rw [prolong1, prolong1, hd1p, hd1m]; simp [ψ₁, ψ₂]
  · intro hEq
    have h4 := congrArg (fun ρ : ℝ × ℝ × ℝ × ℝ ↦ ρ.2.2.2) hEq
    rw [prolong2, prolong2, hd2p, hd2m] at h4; linarith

/-! ### 2. Contact Distribution $\mathcal{C}^{(2)}$ and Prolonged-Graph Characterization -/

/-- Transversal contact generator $C_{\mathrm{trans}}(\rho) = \partial_x + u' \partial_u +
u'' \partial_{u'}$ at $\rho = (x, u, u', u'') \in \mathcal{J}_2$. -/
def contactTrans (ρ : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ := (1, ρ.2.2.1, ρ.2.2.2, 0)

/-- Definitional unfolding of `contactTrans`. -/
theorem contactTrans_def (ρ : ℝ × ℝ × ℝ × ℝ) :
    contactTrans ρ = (1, ρ.2.2.1, ρ.2.2.2, 0) := rfl

/-- Evaluation of `contactTrans` on a coordinate quadruple. -/
@[simp, grind =]
theorem contactTrans_mk (x u u₁ u₂ : ℝ) : contactTrans (x, u, u₁, u₂) = (1, u₁, u₂, 0) := rfl

/-- Vertical contact generator $C_{\mathrm{vert}} = \partial_{u''}$ in $\mathcal{J}_2$. -/
def contactVert : ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 1)

/-- Definitional unfolding of `contactVert`. -/
theorem contactVert_def : contactVert = (0, 0, 0, 1) := rfl

/-- Second-order contact distribution $\mathcal{C}^{(2)}(\rho) \subseteq \mathbb{R}^4$ spanned
by $C_{\mathrm{trans}}(\rho)$ and $C_{\mathrm{vert}}$. -/
def contactDist2 (ρ : ℝ × ℝ × ℝ × ℝ) : Submodule ℝ (ℝ × ℝ × ℝ × ℝ) :=
  Submodule.span ℝ {contactTrans ρ, contactVert}

/-- Definitional unfolding of `contactDist2`. -/
theorem contactDist2_def (ρ : ℝ × ℝ × ℝ × ℝ) :
    contactDist2 ρ = Submodule.span ℝ {contactTrans ρ, contactVert} := rfl

/-- $C_{\mathrm{trans}}(\rho)$ belongs to $\mathcal{C}^{(2)}(\rho)$. -/
theorem contactTrans_mem_contactDist2 (ρ : ℝ × ℝ × ℝ × ℝ) : contactTrans ρ ∈ contactDist2 ρ :=
  Submodule.subset_span (by simp)

/-- $C_{\mathrm{vert}}$ belongs to $\mathcal{C}^{(2)}(\rho)$. -/
theorem contactVert_mem_contactDist2 (ρ : ℝ × ℝ × ℝ × ℝ) : contactVert ∈ contactDist2 ρ :=
  Submodule.subset_span (by simp)

/-- Uniqueness of coefficients for linear combinations of $C_{\mathrm{trans}}(\rho)$ and
$C_{\mathrm{vert}}$. -/
@[simp, grind =]
theorem smul_contactTrans_add_smul_contactVert_eq_zero_iff
    (ρ : ℝ × ℝ × ℝ × ℝ) (a b : ℝ) :
    a • contactTrans ρ + b • contactVert = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ha := congrArg Prod.fst h
    have hb := congrArg (fun v : ℝ × ℝ × ℝ × ℝ ↦ v.2.2.2) h
    simp only [Prod.fst_add, Prod.smul_fst, contactTrans, smul_eq_mul, mul_one,
      contactVert, mul_zero, add_zero] at ha
    simp only [Prod.snd_add, Prod.smul_snd, contactTrans, smul_eq_mul, mul_zero,
      contactVert, mul_one, zero_add] at hb
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- Linear independence of the contact basis pair $(C_{\mathrm{trans}}(\rho), C_{\mathrm{vert}})$
at every point $\rho \in \mathcal{J}_2$. -/
theorem linearIndependent_contactPair (ρ : ℝ × ℝ × ℝ × ℝ) :
    LinearIndependent ℝ ![contactTrans ρ, contactVert] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg; rw [Fin.sum_univ_two] at hg
  have h01 := (smul_contactTrans_add_smul_contactVert_eq_zero_iff ρ (g 0) (g 1)).mp hg
  intro i; fin_cases i
  · exact h01.1
  · exact h01.2

/-- Contact-form characterization of $\mathcal{C}^{(2)}(\rho)$: a vector $v = (v_x, v_u, v_{u_1},
v_{u_2})$ belongs to $\mathcal{C}^{(2)}(\rho)$ if and only if $v_u = u_1 v_x$ and
$v_{u_1} = u_2 v_x$. -/
theorem mem_contactDist2_iff (ρ v : ℝ × ℝ × ℝ × ℝ) :
    v ∈ contactDist2 ρ ↔ v.2.1 = ρ.2.2.1 * v.1 ∧ v.2.2.1 = ρ.2.2.2 * v.1 := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · simp [contactTrans]
      · rcases Set.mem_singleton_iff.mp hw with rfl; simp [contactVert]
    · simp
    · intro w₁ w₂ _ _ hw₁ hw₂
      simp only [Prod.fst_add, Prod.snd_add, hw₁.1, hw₂.1, hw₁.2, hw₂.2]; constructor <;> ring
    · intro c w _ hw
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hw.1, hw.2]; constructor <;> ring
  · rintro ⟨hu, hu₁⟩
    have hv_decomp : v = v.1 • contactTrans ρ + v.2.2.2 • contactVert := by
      ext <;> simp [contactTrans, contactVert, hu, hu₁, mul_comm]
    rw [hv_decomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (contactTrans_mem_contactDist2 ρ))
      (Submodule.smul_mem _ _ (contactVert_mem_contactDist2 ρ))

/-- Explicit coordinate decomposition of vectors in $\mathcal{C}^{(2)}(\rho)$ along
$C_{\mathrm{trans}}(\rho)$ and $C_{\mathrm{vert}}$. -/
theorem mem_contactDist2_iff_eq_smul_add_smul (ρ v : ℝ × ℝ × ℝ × ℝ) :
    v ∈ contactDist2 ρ ↔ v = v.1 • contactTrans ρ + v.2.2.2 • contactVert := by
  rw [mem_contactDist2_iff]
  constructor
  · rintro ⟨hu, hu₁⟩; ext <;> simp [contactTrans, contactVert, hu, hu₁, mul_comm]
  · intro hv
    have hu := congrArg (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.2.1) hv
    have hu₁ := congrArg (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.2.2.1) hv
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, contactTrans,
      contactVert, smul_eq_mul, mul_zero, add_zero] at hu hu₁
    exact ⟨by linarith, by linarith⟩

/-- The scalar second-order contact distribution $\mathcal{C}^{(2)}(\rho)$ has dimension $2$ at
every point $\rho \in \mathcal{J}_2$. -/
@[simp]
theorem finrank_contactDist2 (ρ : ℝ × ℝ × ℝ × ℝ) : Module.finrank ℝ (contactDist2 ρ) = 2 := by
  have hrange : Set.range ![contactTrans ρ, contactVert] = {contactTrans ρ, contactVert} := by
    ext v; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi], ?_⟩
    rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  rw [contactDist2, ← hrange, finrank_span_eq_card (linearIndependent_contactPair ρ),
    Fintype.card_fin]

private theorem hasDerivAt_jet2Curve {ψ₀ ψ₁ ψ₂ : ℝ → ℝ} {x : ℝ}
    (h₀ : DifferentiableAt ℝ ψ₀ x) (h₁ : DifferentiableAt ℝ ψ₁ x)
    (h₂ : DifferentiableAt ℝ ψ₂ x) :
    HasDerivAt (fun t ↦ (t, ψ₀ t, ψ₁ t, ψ₂ t))
      (1, deriv ψ₀ x, deriv ψ₁ x, deriv ψ₂ x) x :=
  (hasDerivAt_id x).prodMk (h₀.hasDerivAt.prodMk (h₁.hasDerivAt.prodMk h₂.hasDerivAt))

/-- Prolonged-graph characterization on a domain $I \subseteq \mathbb{R}$: a differentiable
section $x \mapsto (x, \psi_0(x), \psi_1(x), \psi_2(x))$ of $\mathcal{J}_2$ is tangent to the
contact distribution $\mathcal{C}^{(2)}$ everywhere on $I$ if and only if $\psi_1 = \psi_0'$ and
$\psi_2 = \psi_1'$ on $I$. -/
theorem deriv_mem_contactDist2_iff_on {I : Set ℝ} {ψ₀ ψ₁ ψ₂ : ℝ → ℝ}
    (hdiff : ∀ x ∈ I, DifferentiableAt ℝ ψ₀ x ∧ DifferentiableAt ℝ ψ₁ x ∧
      DifferentiableAt ℝ ψ₂ x) :
    (∀ x ∈ I, deriv (fun t ↦ (t, ψ₀ t, ψ₁ t, ψ₂ t)) x ∈
      contactDist2 (x, ψ₀ x, ψ₁ x, ψ₂ x)) ↔
      ∀ x ∈ I, ψ₁ x = deriv ψ₀ x ∧ ψ₂ x = deriv ψ₁ x := by
  constructor
  · intro h x hx
    obtain ⟨h₀, h₁, h₂⟩ := hdiff x hx
    have hmem := h x hx
    rw [(hasDerivAt_jet2Curve h₀ h₁ h₂).deriv, mem_contactDist2_iff] at hmem
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  · intro h x hx
    obtain ⟨h₀, h₁, h₂⟩ := hdiff x hx
    rw [(hasDerivAt_jet2Curve h₀ h₁ h₂).deriv, mem_contactDist2_iff]
    exact ⟨by linarith [(h x hx).1], by linarith [(h x hx).2]⟩

/-- On an open domain $I \subseteq \mathbb{R}$, a differentiable section
$x \mapsto (x, \psi_0(x), \psi_1(x), \psi_2(x))$ has all tangent vectors in the contact
distribution $\mathcal{C}^{(2)}$ if and only if it coincides on $I$ with the second-order
prolongation `prolong2 ψ₀`. -/
theorem deriv_mem_contactDist2_iff_eq_prolong2 {I : Set ℝ} {ψ₀ ψ₁ ψ₂ : ℝ → ℝ}
    (hI : IsOpen I)
    (hdiff : ∀ x ∈ I, DifferentiableAt ℝ ψ₀ x ∧ DifferentiableAt ℝ ψ₁ x ∧
      DifferentiableAt ℝ ψ₂ x) :
    (∀ x ∈ I, deriv (fun t ↦ (t, ψ₀ t, ψ₁ t, ψ₂ t)) x ∈
      contactDist2 (x, ψ₀ x, ψ₁ x, ψ₂ x)) ↔
      ∀ x ∈ I, (x, ψ₀ x, ψ₁ x, ψ₂ x) = prolong2 ψ₀ x := by
  rw [deriv_mem_contactDist2_iff_on hdiff]
  constructor
  · intro h x hx
    have heq : ψ₁ =ᶠ[nhds x] deriv ψ₀ :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hx) fun y hy ↦ (h y hy).1
    simp [prolong2, (h x hx).1, (h x hx).2, heq.deriv_eq]
  · intro h x hx
    have h₁_on : ∀ y ∈ I, ψ₁ y = deriv ψ₀ y := fun y hy ↦
      congrArg (fun ρ : ℝ × ℝ × ℝ × ℝ ↦ ρ.2.2.1) (h y hy)
    have h₂_x : ψ₂ x = deriv (deriv ψ₀) x :=
      congrArg (fun ρ : ℝ × ℝ × ℝ × ℝ ↦ ρ.2.2.2) (h x hx)
    have heq : ψ₁ =ᶠ[nhds x] deriv ψ₀ := Filter.eventuallyEq_of_mem (hI.mem_nhds hx) h₁_on
    exact ⟨h₁_on x hx, by rw [h₂_x, heq.deriv_eq]⟩

/-! #### Vector-valued second-order jet space and contact distribution -/

/-- Second-order jet space $\mathcal{J}_2 \cong \mathbb{R} \times \mathbb{R}^n \times
\mathbb{R}^n \times \mathbb{R}^n$ for an $n$-component unknown $\mathbf{u} : \mathbb{R} \to
\mathbb{R}^n$, with coordinates $(x, \mathbf{u}, \mathbf{u}', \mathbf{u}'')$. -/
abbrev VecJet2 (n : ℕ) : Type := ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)

/-- The vector-valued second-order jet space $\mathcal{J}_2$ over $\mathbb{R}^n$ has dimension
$3n + 1$. -/
theorem finrank_vecJet2 (n : ℕ) : Module.finrank ℝ (VecJet2 n) = 3 * n + 1 := by
  simp only [VecJet2, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]; omega

/-- Second-order prolonged graph $x \mapsto (x, \boldsymbol{\psi}(x), \boldsymbol{\psi}'(x),
\boldsymbol{\psi}''(x))$ in `VecJet2 n`. -/
noncomputable def vecProlong2 {n : ℕ} (ψ : ℝ → Fin n → ℝ) (x : ℝ) : VecJet2 n :=
  (x, ψ x, deriv ψ x, deriv (deriv ψ) x)

/-- Definitional unfolding of `vecProlong2`. -/
theorem vecProlong2_def {n : ℕ} (ψ : ℝ → Fin n → ℝ) (x : ℝ) :
    vecProlong2 ψ x = (x, ψ x, deriv ψ x, deriv (deriv ψ) x) := rfl

/-- Transversal contact generator $C_{\mathrm{trans}}(\rho) = \partial_x +
\mathbf{u}' \cdot \partial_{\mathbf{u}} + \mathbf{u}'' \cdot \partial_{\mathbf{u}'}$ in
`VecJet2 n`. -/
def vecContactTrans {n : ℕ} (ρ : VecJet2 n) : VecJet2 n := (1, ρ.2.2.1, ρ.2.2.2, 0)

/-- Definitional unfolding of `vecContactTrans`. -/
theorem vecContactTrans_def {n : ℕ} (ρ : VecJet2 n) :
    vecContactTrans ρ = (1, ρ.2.2.1, ρ.2.2.2, 0) := rfl

/-- $i$-th vertical contact generator $C_{\mathrm{vert}, i} = \partial_{u_i''}$ in `VecJet2 n`. -/
def vecContactVert {n : ℕ} (i : Fin n) : VecJet2 n := (0, 0, 0, Pi.single i 1)

/-- Definitional unfolding of `vecContactVert`. -/
theorem vecContactVert_def {n : ℕ} (i : Fin n) : vecContactVert i = (0, 0, 0, Pi.single i 1) := rfl

/-- Vector-valued second-order contact distribution $\mathcal{C}^{(2)}(\rho) \subseteq
\mathrm{VecJet2}(n)$ spanned by $C_{\mathrm{trans}}(\rho)$ and the $n$ vertical generators
$\partial_{u_i''}$. -/
def vecContactDist2 {n : ℕ} (ρ : VecJet2 n) : Submodule ℝ (VecJet2 n) :=
  Submodule.span ℝ ({vecContactTrans ρ} ∪ Set.range (@vecContactVert n))

/-- Definitional unfolding of `vecContactDist2`. -/
theorem vecContactDist2_def {n : ℕ} (ρ : VecJet2 n) :
    vecContactDist2 ρ = Submodule.span ℝ ({vecContactTrans ρ} ∪ Set.range (@vecContactVert n)) :=
  rfl

private def vecContactGen {n : ℕ} (ρ : VecJet2 n) : Fin (n + 1) → VecJet2 n :=
  Fin.cases (vecContactTrans ρ) (@vecContactVert n)

private theorem range_vecContactGen {n : ℕ} (ρ : VecJet2 n) :
    Set.range (vecContactGen ρ) = {vecContactTrans ρ} ∪ Set.range (@vecContactVert n) := by
  ext v; simp [vecContactGen, Fin.exists_fin_succ, eq_comm]

private theorem sum_vecContactVert {n : ℕ} (w : Fin n → ℝ) :
    ∑ i : Fin n, w i • vecContactVert i = ((0, 0, 0, w) : VecJet2 n) := by
  have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hterm : ∀ i : Fin n, w i • vecContactVert i =
      ((0, 0, 0, w i • Pi.single i (1 : ℝ)) : VecJet2 n) := fun i ↦ by
    ext <;> simp [vecContactVert]
  simp only [hterm]
  ext j
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, Prod.fst_sum]
  · simp [Prod.snd_sum, Prod.fst_sum]
  · simp only [Prod.snd_sum]; exact (congrFun hw j).symm

private theorem linearIndependent_vecContactGen {n : ℕ} (ρ : VecJet2 n) :
    LinearIndependent ℝ (vecContactGen ρ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc; rw [Fin.sum_univ_succ] at hc
  change c 0 • vecContactTrans ρ + ∑ i : Fin n, c i.succ • vecContactVert i = 0 at hc
  rw [sum_vecContactVert] at hc
  have hc0 : c 0 = 0 := by simpa [vecContactTrans] using congrArg Prod.fst hc
  have hci : ∀ j : Fin n, c j.succ = 0 := fun j ↦ by
    simpa [vecContactTrans] using congrArg (fun v : VecJet2 n ↦ v.2.2.2 j) hc
  exact Fin.cases hc0 hci

/-- The vector-valued second-order contact distribution $\mathcal{C}^{(2)}(\rho)$ has dimension
$n + 1$ at every point $\rho \in \mathrm{VecJet2}(n)$. -/
@[simp]
theorem finrank_vecContactDist2 {n : ℕ} (ρ : VecJet2 n) :
    Module.finrank ℝ (vecContactDist2 ρ) = n + 1 := by
  rw [vecContactDist2, ← range_vecContactGen ρ,
    finrank_span_eq_card (linearIndependent_vecContactGen ρ), Fintype.card_fin]

/-- Contact-form characterization of `vecContactDist2 ρ`: a vector
$v = (v_x, \mathbf{v}_u, \mathbf{v}_{u'}, \mathbf{v}_{u''})$ lies in $\mathcal{C}^{(2)}(\rho)$
if and only if $\mathbf{v}_u = v_x \mathbf{u}'$ and $\mathbf{v}_{u'} = v_x \mathbf{u}''$. -/
theorem mem_vecContactDist2_iff {n : ℕ} (ρ v : VecJet2 n) :
    v ∈ vecContactDist2 ρ ↔ v.2.1 = v.1 • ρ.2.2.1 ∧ v.2.2.1 = v.1 • ρ.2.2.2 := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro w hw
      rcases hw with hw | ⟨i, rfl⟩
      · rcases Set.mem_singleton_iff.mp hw with rfl; simp [vecContactTrans]
      · simp [vecContactVert]
    · simp
    · intro w₁ w₂ _ _ hw₁ hw₂
      exact ⟨by simp [hw₁.1, hw₂.1, add_smul], by simp [hw₁.2, hw₂.2, add_smul]⟩
    · intro a w _ hw
      exact ⟨by simp [hw.1, mul_smul], by simp [hw.2, mul_smul]⟩
  · rintro ⟨hu, hu₁⟩
    have hv_decomp :
        v = v.1 • vecContactTrans ρ + ∑ i : Fin n, v.2.2.2 i • vecContactVert i := by
      rw [sum_vecContactVert]; ext <;> simp [vecContactTrans, hu, hu₁]
    rw [hv_decomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩)))

/-- Prolonged-graph characterization for vector-valued curves in `VecJet2 n`. -/
theorem deriv_mem_vecContactDist2_iff_on {n : ℕ} {I : Set ℝ} {ψ₀ ψ₁ ψ₂ : ℝ → Fin n → ℝ}
    (hdiff : ∀ x ∈ I, DifferentiableAt ℝ ψ₀ x ∧ DifferentiableAt ℝ ψ₁ x ∧
      DifferentiableAt ℝ ψ₂ x) :
    (∀ x ∈ I, deriv (fun t ↦ (t, ψ₀ t, ψ₁ t, ψ₂ t)) x ∈
      vecContactDist2 (x, ψ₀ x, ψ₁ x, ψ₂ x)) ↔
      ∀ x ∈ I, ψ₁ x = deriv ψ₀ x ∧ ψ₂ x = deriv ψ₁ x := by
  constructor
  · intro h x hx
    obtain ⟨h₀, h₁, h₂⟩ := hdiff x hx
    have hd : HasDerivAt (fun t ↦ (t, ψ₀ t, ψ₁ t, ψ₂ t))
        (1, deriv ψ₀ x, deriv ψ₁ x, deriv ψ₂ x) x :=
      (hasDerivAt_id x).prodMk (h₀.hasDerivAt.prodMk (h₁.hasDerivAt.prodMk h₂.hasDerivAt))
    have hmem := h x hx
    rw [hd.deriv, mem_vecContactDist2_iff, one_smul, one_smul] at hmem
    exact ⟨hmem.1.symm, hmem.2.symm⟩
  · intro h x hx
    obtain ⟨h₀, h₁, h₂⟩ := hdiff x hx
    have hd : HasDerivAt (fun t ↦ (t, ψ₀ t, ψ₁ t, ψ₂ t))
        (1, deriv ψ₀ x, deriv ψ₁ x, deriv ψ₂ x) x :=
      (hasDerivAt_id x).prodMk (h₀.hasDerivAt.prodMk (h₁.hasDerivAt.prodMk h₂.hasDerivAt))
    rw [hd.deriv, mem_vecContactDist2_iff, one_smul, one_smul]
    exact ⟨(h x hx).1.symm, (h x hx).2.symm⟩

/-- On an open domain $I \subseteq \mathbb{R}$, a differentiable section in `VecJet2 n` is
tangent to `vecContactDist2` everywhere on $I$ if and only if it equals `vecProlong2 ψ₀` on $I$. -/
theorem deriv_mem_vecContactDist2_iff_eq_vecProlong2 {n : ℕ} {I : Set ℝ}
    {ψ₀ ψ₁ ψ₂ : ℝ → Fin n → ℝ} (hI : IsOpen I)
    (hdiff : ∀ x ∈ I, DifferentiableAt ℝ ψ₀ x ∧ DifferentiableAt ℝ ψ₁ x ∧
      DifferentiableAt ℝ ψ₂ x) :
    (∀ x ∈ I, deriv (fun t ↦ (t, ψ₀ t, ψ₁ t, ψ₂ t)) x ∈
      vecContactDist2 (x, ψ₀ x, ψ₁ x, ψ₂ x)) ↔
      ∀ x ∈ I, (x, ψ₀ x, ψ₁ x, ψ₂ x) = vecProlong2 ψ₀ x := by
  rw [deriv_mem_vecContactDist2_iff_on hdiff]
  constructor
  · intro h x hx
    have heq : ψ₁ =ᶠ[nhds x] deriv ψ₀ :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hx) fun y hy ↦ (h y hy).1
    simp [vecProlong2, (h x hx).1, (h x hx).2, heq.deriv_eq]
  · intro h x hx
    have h₁_on : ∀ y ∈ I, ψ₁ y = deriv ψ₀ y := fun y hy ↦
      congrArg (fun ρ : VecJet2 n ↦ ρ.2.2.1) (h y hy)
    have h₂_x : ψ₂ x = deriv (deriv ψ₀) x :=
      congrArg (fun ρ : VecJet2 n ↦ ρ.2.2.2) (h x hx)
    have heq : ψ₁ =ᶠ[nhds x] deriv ψ₀ := Filter.eventuallyEq_of_mem (hI.mem_nhds hx) h₁_on
    exact ⟨h₁_on x hx, by rw [h₂_x, heq.deriv_eq]⟩

/-! ### 3. Vessiot Distribution $\mathcal{V}[\mathcal{R}_2]$, Singularities, and Vector Field $X$ -/

/-- Partial derivative $F_x(\rho)$ on $\mathcal{J}_2$. -/
noncomputable def jet2PartX (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ F (x, ρ.2.1, ρ.2.2.1, ρ.2.2.2)) ρ.1

/-- Partial derivative $F_u(\rho)$ on $\mathcal{J}_2$. -/
noncomputable def jet2PartU (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun u ↦ F (ρ.1, u, ρ.2.2.1, ρ.2.2.2)) ρ.2.1

/-- Partial derivative $F_{u'}(\rho)$ on $\mathcal{J}_2$. -/
noncomputable def jet2PartU1 (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun u₁ ↦ F (ρ.1, ρ.2.1, u₁, ρ.2.2.2)) ρ.2.2.1

/-- Partial derivative $F_{u''}(\rho)$ on $\mathcal{J}_2$. -/
noncomputable def jet2PartU2 (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun u₂ ↦ F (ρ.1, ρ.2.1, ρ.2.2.1, u₂)) ρ.2.2.2

/-- Transversal contact directional derivative
$(F_x + u' F_u + u'' F_{u'})(\rho) = C_{\mathrm{trans}}(F)(\rho)$. -/
noncomputable def jet2TotalTrans (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  jet2PartX F ρ + ρ.2.2.1 * jet2PartU F ρ + ρ.2.2.2 * jet2PartU1 F ρ

/-- Definitional unfolding of `jet2TotalTrans`. -/
theorem jet2TotalTrans_def (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) :
    jet2TotalTrans F ρ = jet2PartX F ρ + ρ.2.2.1 * jet2PartU F ρ + ρ.2.2.2 * jet2PartU1 F ρ :=
  rfl

/-- Identification of $F_x(\rho)$ with `fderiv ℝ F ρ (1, 0, 0, 0)`. -/
theorem jet2PartX_eq_fderiv {F : ℝ × ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F ρ) : jet2PartX F ρ = fderiv ℝ F ρ (1, 0, 0, 0) :=
  (hF.hasFDerivAt.comp_hasDerivAt ρ.1
    ((hasDerivAt_id ρ.1).prodMk (hasDerivAt_const ρ.1 _))).deriv

/-- Identification of $F_u(\rho)$ with `fderiv ℝ F ρ (0, 1, 0, 0)`. -/
theorem jet2PartU_eq_fderiv {F : ℝ × ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F ρ) : jet2PartU F ρ = fderiv ℝ F ρ (0, 1, 0, 0) :=
  (hF.hasFDerivAt.comp_hasDerivAt ρ.2.1
    ((hasDerivAt_const ρ.2.1 ρ.1).prodMk
      ((hasDerivAt_id ρ.2.1).prodMk (hasDerivAt_const ρ.2.1 _)))).deriv

/-- Identification of $F_{u'}(\rho)$ with `fderiv ℝ F ρ (0, 0, 1, 0)`. -/
theorem jet2PartU1_eq_fderiv {F : ℝ × ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F ρ) : jet2PartU1 F ρ = fderiv ℝ F ρ (0, 0, 1, 0) :=
  (hF.hasFDerivAt.comp_hasDerivAt ρ.2.2.1
    ((hasDerivAt_const ρ.2.2.1 ρ.1).prodMk
      ((hasDerivAt_const ρ.2.2.1 ρ.2.1).prodMk
        ((hasDerivAt_id ρ.2.2.1).prodMk (hasDerivAt_const ρ.2.2.1 ρ.2.2.2))))).deriv

/-- Identification of $F_{u''}(\rho)$ with `fderiv ℝ F ρ contactVert`. -/
theorem jet2PartU2_eq_fderiv {F : ℝ × ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F ρ) : jet2PartU2 F ρ = fderiv ℝ F ρ contactVert :=
  (hF.hasFDerivAt.comp_hasDerivAt ρ.2.2.2
    ((hasDerivAt_const ρ.2.2.2 ρ.1).prodMk
      ((hasDerivAt_const ρ.2.2.2 ρ.2.1).prodMk
        ((hasDerivAt_const ρ.2.2.2 ρ.2.2.1).prodMk (hasDerivAt_id ρ.2.2.2))))).deriv

/-- Coordinate expansion of the Fréchet derivative of $F$ on $\mathcal{J}_2$ in terms of its
four partial derivatives. -/
theorem fderiv_jet2_apply {F : ℝ × ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F ρ) (v : ℝ × ℝ × ℝ × ℝ) :
    fderiv ℝ F ρ v = jet2PartX F ρ * v.1 + jet2PartU F ρ * v.2.1 +
      jet2PartU1 F ρ * v.2.2.1 + jet2PartU2 F ρ * v.2.2.2 := by
  have hv : v = v.1 • ((1, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) + v.2.1 • ((0, 1, 0, 0) : ℝ × ℝ × ℝ × ℝ) +
      v.2.2.1 • ((0, 0, 1, 0) : ℝ × ℝ × ℝ × ℝ) + v.2.2.2 • contactVert := by
    ext <;> simp [contactVert]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, ← jet2PartX_eq_fderiv hF,
    ← jet2PartU_eq_fderiv hF, ← jet2PartU1_eq_fderiv hF, ← jet2PartU2_eq_fderiv hF]
  ring

/-- Identification of `jet2TotalTrans F ρ` with `fderiv ℝ F ρ (contactTrans ρ)`. -/
theorem jet2TotalTrans_eq_fderiv_contactTrans {F : ℝ × ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F ρ) : jet2TotalTrans F ρ = fderiv ℝ F ρ (contactTrans ρ) := by
  rw [fderiv_jet2_apply hF, jet2TotalTrans]; simp [contactTrans]; ring

/-- Vessiot distribution $\mathcal{V}[\mathcal{R}_2](\rho) = \ker(dF_\rho) \cap
\mathcal{C}^{(2)}(\rho)$ of an implicit second-order equation $F = 0$. -/
noncomputable def vessiotDist2 (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) :
    Submodule ℝ (ℝ × ℝ × ℝ × ℝ) :=
  LinearMap.ker (fderiv ℝ F ρ).toLinearMap ⊓ contactDist2 ρ

/-- Definitional unfolding of `vessiotDist2`. -/
theorem vessiotDist2_def (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) :
    vessiotDist2 F ρ = LinearMap.ker (fderiv ℝ F ρ).toLinearMap ⊓ contactDist2 ρ := rfl

/-- Membership characterization for `vessiotDist2 F ρ`. -/
@[simp, grind =]
theorem mem_vessiotDist2_iff (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ v : ℝ × ℝ × ℝ × ℝ) :
    v ∈ vessiotDist2 F ρ ↔ fderiv ℝ F ρ v = 0 ∧ v ∈ contactDist2 ρ := Iff.rfl

/-- Linear equation characterizing Vessiot vectors written in the contact frame
$a C_{\mathrm{trans}}(\rho) + b C_{\mathrm{vert}}$:
$(F_x + u' F_u + u'' F_{u'})(\rho) a + F_{u''}(\rho) b = 0$. -/
theorem mem_vessiotDist2_contact_iff {F : ℝ × ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F ρ) (a b : ℝ) :
    a • contactTrans ρ + b • contactVert ∈ vessiotDist2 F ρ ↔
      jet2TotalTrans F ρ * a + jet2PartU2 F ρ * b = 0 := by
  rw [mem_vessiotDist2_iff]
  have hmem : a • contactTrans ρ + b • contactVert ∈ contactDist2 ρ :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (contactTrans_mem_contactDist2 ρ))
      (Submodule.smul_mem _ _ (contactVert_mem_contactDist2 ρ))
  simp only [hmem, and_true, map_add, map_smul, smul_eq_mul,
    ← jet2TotalTrans_eq_fderiv_contactTrans hF, ← jet2PartU2_eq_fderiv hF]
  constructor <;> intro h <;> linarith

/-- Singularity of $F(x, u, u', u'') = 0$: a point $\rho \in \mathcal{R}_2$ where $F_{u''}(\rho)$
vanishes. -/
def IsSingularity2 (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) : Prop :=
  ρ ∈ implicitLocus2 F ∧ jet2PartU2 F ρ = 0

/-- Definitional unfolding of `IsSingularity2`. -/
theorem isSingularity2_def (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) :
    IsSingularity2 F ρ = (ρ ∈ implicitLocus2 F ∧ jet2PartU2 F ρ = 0) := rfl

/-- Characterization of `IsSingularity2`. -/
@[simp, grind =]
theorem isSingularity2_iff (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) :
    IsSingularity2 F ρ ↔ F ρ = 0 ∧ jet2PartU2 F ρ = 0 := Iff.rfl

/-- Regular singularity of $F = 0$: a singularity $\rho \in \mathcal{R}_2$ where
$(F_x + u' F_u + u'' F_{u'})(\rho) \neq 0$. -/
def IsRegularSingularity2 (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) : Prop :=
  IsSingularity2 F ρ ∧ jet2TotalTrans F ρ ≠ 0

/-- Definitional unfolding of `IsRegularSingularity2`. -/
theorem isRegularSingularity2_def (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) :
    IsRegularSingularity2 F ρ = (IsSingularity2 F ρ ∧ jet2TotalTrans F ρ ≠ 0) := rfl

/-- Irregular singularity of $F = 0$: a singularity $\rho \in \mathcal{R}_2$ where both
$F_{u''}(\rho) = 0$ and $(F_x + u' F_u + u'' F_{u'})(\rho) = 0$. -/
def IsIrregularSingularity2 (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) : Prop :=
  IsSingularity2 F ρ ∧ jet2TotalTrans F ρ = 0

/-- Definitional unfolding of `IsIrregularSingularity2`. -/
theorem isIrregularSingularity2_def (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) :
    IsIrregularSingularity2 F ρ = (IsSingularity2 F ρ ∧ jet2TotalTrans F ρ = 0) := rfl

/-- Every singularity is either regular or irregular, and never both. -/
theorem isSingularity2_iff_regular_or_irregular
    (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) :
    IsSingularity2 F ρ ↔ IsRegularSingularity2 F ρ ∨ IsIrregularSingularity2 F ρ := by
  by_cases h : jet2TotalTrans F ρ = 0 <;> simp [IsRegularSingularity2, IsIrregularSingularity2, h]

/-- Canonical vector field $X(\rho) = F_{u''}(\rho) C_{\mathrm{trans}}(\rho) -
(F_x + u' F_u + u'' F_{u'})(\rho) C_{\mathrm{vert}}$ spanning the Vessiot distribution outside
irregular singularities. -/
noncomputable def vessiotFieldX (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  jet2PartU2 F ρ • contactTrans ρ - jet2TotalTrans F ρ • contactVert

/-- Definitional unfolding of `vessiotFieldX`. -/
theorem vessiotFieldX_def (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) :
    vessiotFieldX F ρ = jet2PartU2 F ρ • contactTrans ρ - jet2TotalTrans F ρ • contactVert :=
  rfl

/-- Explicit four-dimensional autonomous ODE system representation of `vessiotFieldX`:
$(F_{u''}, u' F_{u''}, u'' F_{u''}, -(F_x + u' F_u + u'' F_{u'}))$. -/
theorem vessiotFieldX_eq_coords (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) :
    vessiotFieldX F ρ = (jet2PartU2 F ρ, ρ.2.2.1 * jet2PartU2 F ρ, ρ.2.2.2 * jet2PartU2 F ρ,
      -jet2TotalTrans F ρ) := by
  ext <;> simp [vessiotFieldX, contactTrans, contactVert, mul_comm]

/-- `vessiotFieldX F ρ` always lies in the contact distribution $\mathcal{C}^{(2)}(\rho)$. -/
theorem vessiotFieldX_mem_contactDist2 (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) :
    vessiotFieldX F ρ ∈ contactDist2 ρ :=
  Submodule.sub_mem _
    (Submodule.smul_mem _ _ (contactTrans_mem_contactDist2 ρ))
    (Submodule.smul_mem _ _ (contactVert_mem_contactDist2 ρ))

/-- `vessiotFieldX F ρ` annihilates $dF_\rho$ whenever $F$ is differentiable at $\rho$. -/
theorem fderiv_vessiotFieldX_eq_zero {F : ℝ × ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F ρ) : fderiv ℝ F ρ (vessiotFieldX F ρ) = 0 := by
  rw [vessiotFieldX, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← jet2TotalTrans_eq_fderiv_contactTrans hF, ← jet2PartU2_eq_fderiv hF]
  ring

/-- `vessiotFieldX F ρ` belongs to the Vessiot distribution $\mathcal{V}[\mathcal{R}_2](\rho)$
whenever $F$ is differentiable at $\rho$. -/
theorem vessiotFieldX_mem_vessiotDist2 {F : ℝ × ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F ρ) : vessiotFieldX F ρ ∈ vessiotDist2 F ρ :=
  ⟨fderiv_vessiotFieldX_eq_zero hF, vessiotFieldX_mem_contactDist2 F ρ⟩

/-- First-integral property: $F$ has zero derivative along any integral curve $\gamma$ of
`vessiotFieldX F`. -/
theorem hasDerivAt_comp_vessiotFieldX_eq_zero {F : ℝ × ℝ × ℝ × ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × ℝ × ℝ} {s : ℝ}
    (hγ : HasDerivAt γ (vessiotFieldX F (γ s)) s) (hF : DifferentiableAt ℝ F (γ s)) :
    HasDerivAt (F ∘ γ) 0 s := by
  simpa [fderiv_vessiotFieldX_eq_zero hF] using hF.hasFDerivAt.comp_hasDerivAt s hγ

/-- Flow invariance of $\mathcal{R}_2 = \{F = 0\}$: any integral curve $\gamma$ of
`vessiotFieldX F` on a convex parameter interval $I$ starting on $\mathcal{R}_2$ stays in
$\mathcal{R}_2$ for all $s \in I$. -/
theorem implicitLocus2_invariant_vessiotFieldX {F : ℝ × ℝ × ℝ × ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × ℝ × ℝ} {I : Set ℝ} {s₀ : ℝ}
    (hI : Convex ℝ I) (hs₀ : s₀ ∈ I) (hγ₀ : γ s₀ ∈ implicitLocus2 F)
    (hγ : ∀ s ∈ I, HasDerivAt γ (vessiotFieldX F (γ s)) s)
    (hF : ∀ s ∈ I, DifferentiableAt ℝ F (γ s)) :
    ∀ s ∈ I, γ s ∈ implicitLocus2 F := by
  have hzero : ∀ t ∈ I, HasDerivAt (F ∘ γ) 0 t := fun t ht ↦
    hasDerivAt_comp_vessiotFieldX_eq_zero (hγ t ht) (hF t ht)
  have hconst_le : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a < b → F (γ a) = F (γ b) := by
    intro a b ha hb hab
    have hsub : Set.Icc a b ⊆ I := hI.ordConnected.out ha hb
    have hcont : ContinuousOn (F ∘ γ) (Set.Icc a b) := fun t ht ↦
      (hzero t (hsub ht)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (F ∘ γ) (Set.Ioo a b) := fun t ht ↦
      (hzero t (hsub (Set.Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (F ∘ γ) hab hcont hdiff
    have hsl0 : (F (γ b) - F (γ a)) / (b - a) = 0 := by
      simpa [(hzero c (hsub (Set.Ioo_subset_Icc_self hc))).deriv] using hslope.symm
    rcases div_eq_zero_iff.mp hsl0 with hsub_eq | hab_eq <;> linarith
  intro s hs; rw [mem_implicitLocus2_iff] at hγ₀ ⊢
  rcases lt_trichotomy s s₀ with hlt | rfl | hgt
  · linarith [hconst_le hs hs₀ hlt]
  · exact hγ₀
  · linarith [hconst_le hs₀ hs hgt]

/-- Characterization of stationary points of `vessiotFieldX F`: $X(\rho) = 0$ if and only if
$F_{u''}(\rho) = 0$ and $(F_x + u' F_u + u'' F_{u'})(\rho) = 0$. -/
theorem vessiotFieldX_eq_zero_iff (F : ℝ × ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) :
    vessiotFieldX F ρ = 0 ↔ jet2PartU2 F ρ = 0 ∧ jet2TotalTrans F ρ = 0 := by
  rw [vessiotFieldX, sub_eq_add_neg, ← neg_smul,
    smul_contactTrans_add_smul_contactVert_eq_zero_iff, neg_eq_zero]

/-- On the differential equation locus $\mathcal{R}_2$, irregular singularities coincide
precisely with the stationary points of `vessiotFieldX F`. -/
theorem isIrregularSingularity2_iff_vessiotFieldX_eq_zero
    {F : ℝ × ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ × ℝ} (hρ : ρ ∈ implicitLocus2 F) :
    IsIrregularSingularity2 F ρ ↔ vessiotFieldX F ρ = 0 := by
  simp [IsIrregularSingularity2, IsSingularity2, hρ, vessiotFieldX_eq_zero_iff]

/-- On $\mathcal{R}_2$, a point is not an irregular singularity if and only if
`vessiotFieldX F ρ ≠ 0`. -/
theorem not_isIrregularSingularity2_iff_vessiotFieldX_ne_zero
    {F : ℝ × ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ × ℝ} (hρ : ρ ∈ implicitLocus2 F) :
    ¬ IsIrregularSingularity2 F ρ ↔ vessiotFieldX F ρ ≠ 0 :=
  (isIrregularSingularity2_iff_vessiotFieldX_eq_zero hρ).not

/-- Outside irregular singularities on $\mathcal{R}_2$, the Vessiot distribution is spanned by
`vessiotFieldX F ρ`. -/
theorem vessiotDist2_eq_span_vessiotFieldX {F : ℝ × ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F ρ) (hρ : ρ ∈ implicitLocus2 F)
    (hirr : ¬ IsIrregularSingularity2 F ρ) :
    vessiotDist2 F ρ = Submodule.span ℝ {vessiotFieldX F ρ} := by
  apply le_antisymm
  · intro v hv
    rw [mem_vessiotDist2_iff] at hv
    have hv_decomp := (mem_contactDist2_iff_eq_smul_add_smul ρ v).mp hv.2
    have hlin : jet2TotalTrans F ρ * v.1 + jet2PartU2 F ρ * v.2.2.2 = 0 := by
      have hv_vess : v.1 • contactTrans ρ + v.2.2.2 • contactVert ∈ vessiotDist2 F ρ := by
        rw [← hv_decomp]; exact ⟨hv.1, hv.2⟩
      exact (mem_vessiotDist2_contact_iff hF v.1 v.2.2.2).mp hv_vess
    rw [Submodule.mem_span_singleton]
    by_cases hu2 : jet2PartU2 F ρ = 0
    · have htot : jet2TotalTrans F ρ ≠ 0 := fun htot0 ↦ hirr ⟨⟨hρ, hu2⟩, htot0⟩
      have hv1 : v.1 = 0 := by
        rw [hu2, zero_mul, add_zero] at hlin; exact (mul_eq_zero.mp hlin).resolve_left htot
      refine ⟨-v.2.2.2 / jet2TotalTrans F ρ, ?_⟩
      have hmul : -v.2.2.2 / jet2TotalTrans F ρ * jet2TotalTrans F ρ = -v.2.2.2 :=
        div_mul_cancel₀ _ htot
      conv_rhs => rw [hv_decomp]
      rw [hv1, zero_smul, zero_add, vessiotFieldX, hu2, zero_smul, zero_sub,
        smul_neg, smul_smul, hmul, neg_smul, neg_neg]
    · refine ⟨v.1 / jet2PartU2 F ρ, ?_⟩
      have hc1 : v.1 / jet2PartU2 F ρ * jet2PartU2 F ρ = v.1 := div_mul_cancel₀ _ hu2
      have hc2 : -(v.1 / jet2PartU2 F ρ * jet2TotalTrans F ρ) = v.2.2.2 := by
        apply mul_right_cancel₀ hu2
        calc
          -(v.1 / jet2PartU2 F ρ * jet2TotalTrans F ρ) * jet2PartU2 F ρ
              = -(v.1 / jet2PartU2 F ρ * jet2PartU2 F ρ) * jet2TotalTrans F ρ := by ring
          _ = -v.1 * jet2TotalTrans F ρ := by rw [hc1]
          _ = v.2.2.2 * jet2PartU2 F ρ := by linarith
      conv_rhs => rw [hv_decomp]
      rw [vessiotFieldX, smul_sub, smul_smul, smul_smul, hc1, sub_eq_add_neg, ← neg_smul, hc2]
  · rw [Submodule.span_singleton_le_iff_mem]; exact vessiotFieldX_mem_vessiotDist2 hF

/-- Outside irregular singularities on $\mathcal{R}_2$, the Vessiot distribution is
one-dimensional. -/
theorem finrank_vessiotDist2 {F : ℝ × ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F ρ) (hρ : ρ ∈ implicitLocus2 F)
    (hirr : ¬ IsIrregularSingularity2 F ρ) : Module.finrank ℝ (vessiotDist2 F ρ) = 1 := by
  rw [vessiotDist2_eq_span_vessiotFieldX hF hρ hirr]
  exact finrank_span_singleton
    ((not_isIrregularSingularity2_iff_vessiotFieldX_ne_zero hρ).mp hirr)

/-- Sharpness at irregular singularities: when $\rho$ is an irregular singularity and $F$ is
differentiable at $\rho$, the Vessiot distribution coincides with the full two-dimensional
contact distribution $\mathcal{C}^{(2)}(\rho)$. -/
theorem vessiotDist2_eq_contactDist2_of_isIrregularSingularity2
    {F : ℝ × ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F ρ) (hirr : IsIrregularSingularity2 F ρ) :
    vessiotDist2 F ρ = contactDist2 ρ := by
  apply le_antisymm inf_le_right; intro v hv
  have hv_decomp := (mem_contactDist2_iff_eq_smul_add_smul ρ v).mp hv
  change v ∈ vessiotDist2 F ρ
  rw [hv_decomp, mem_vessiotDist2_contact_iff hF, hirr.2, hirr.1.2]; ring

/-- At any regular singularity, `vessiotFieldX F ρ` is nonzero and purely vertical (its $x$-,
$u$-, and $u'$-components all vanish). -/
theorem vessiotFieldX_vertical_of_isRegularSingularity2
    {F : ℝ × ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ × ℝ} (hreg : IsRegularSingularity2 F ρ) :
    vessiotFieldX F ρ ≠ 0 ∧ (vessiotFieldX F ρ).1 = 0 ∧
      (vessiotFieldX F ρ).2.1 = 0 ∧ (vessiotFieldX F ρ).2.2.1 = 0 := by
  have hne : vessiotFieldX F ρ ≠ 0 := by
    rw [ne_eq, vessiotFieldX_eq_zero_iff]; exact fun h ↦ hreg.2 h.2
  refine ⟨hne, ?_⟩
  rw [vessiotFieldX_eq_coords]
  exact ⟨by simp [hreg.1.2], by simp [hreg.1.2], by simp [hreg.1.2]⟩

private theorem hasDerivAt_prolong2_of_contDiffAt3 {ψ : ℝ → ℝ} {x : ℝ}
    (hψ : ContDiffAt ℝ 3 ψ x) :
    HasDerivAt (prolong2 ψ)
      (contactTrans (prolong2 ψ x) + deriv (deriv (deriv ψ)) x • contactVert) x := by
  have h0 : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by norm_num)
  have hc1 : ContDiffAt ℝ 2 (deriv ψ) x := hψ.derivWithin (by norm_num)
  have h1 : DifferentiableAt ℝ (deriv ψ) x := hc1.differentiableAt (by norm_num)
  have hc2 : ContDiffAt ℝ 1 (deriv (deriv ψ)) x := hc1.derivWithin (by norm_num)
  have h2 : DifferentiableAt ℝ (deriv (deriv ψ)) x := hc2.differentiableAt (by norm_num)
  have hd : HasDerivAt (prolong2 ψ)
      (1, deriv ψ x, deriv (deriv ψ) x, deriv (deriv (deriv ψ)) x) x :=
    hasDerivAt_jet2Curve h0 h1 h2
  have heq : ((1, deriv ψ x, deriv (deriv ψ) x, deriv (deriv (deriv ψ)) x) : ℝ × ℝ × ℝ × ℝ) =
      contactTrans (prolong2 ψ x) + deriv (deriv (deriv ψ)) x • contactVert := by
    ext <;> simp [contactTrans, contactVert, prolong2]
  rw [← heq]; exact hd

/-- Along any $C^3$ solution $\psi$ of $F(x, u, u', u'') = 0$ on a neighborhood of $x$, the
Vessiot vector field satisfies $X(j^2\psi(x)) = F_{u''}(j^2\psi(x)) \cdot (j^2\psi)'(x)$. -/
theorem vessiotFieldX_prolong2_eq_smul_deriv {F : ℝ × ℝ × ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} {x : ℝ}
    (hψ : ContDiffAt ℝ 3 ψ x) (hsol : ∀ᶠ y in nhds x, F (prolong2 ψ y) = 0)
    (hF : DifferentiableAt ℝ F (prolong2 ψ x)) :
    vessiotFieldX F (prolong2 ψ x) =
      jet2PartU2 F (prolong2 ψ x) • deriv (prolong2 ψ) x := by
  have hd_prol := hasDerivAt_prolong2_of_contDiffAt3 hψ
  have hd_comp := hF.hasFDerivAt.comp_hasDerivAt x hd_prol
  have hd_zero := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hsol
  have hrel : jet2TotalTrans F (prolong2 ψ x) +
      deriv (deriv (deriv ψ)) x * jet2PartU2 F (prolong2 ψ x) = 0 := by
    simpa [map_add, map_smul, smul_eq_mul,
      ← jet2TotalTrans_eq_fderiv_contactTrans hF, ← jet2PartU2_eq_fderiv hF] using
      hd_comp.unique hd_zero
  rw [hd_prol.deriv, vessiotFieldX, smul_add, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2; linarith

/-- Reparametrizing a $C^3$ prolonged solution $j^2\psi$ by $dx/ds = F_{u''}(j^2\psi(x(s)))$
yields an integral curve of `vessiotFieldX F`. -/
theorem hasDerivAt_prolong2_comp_reparam {F : ℝ × ℝ × ℝ × ℝ → ℝ} {ψ τ : ℝ → ℝ} {s : ℝ}
    (hτ : HasDerivAt τ (jet2PartU2 F (prolong2 ψ (τ s))) s)
    (hψ : ContDiffAt ℝ 3 ψ (τ s))
    (hsol : ∀ᶠ y in nhds (τ s), F (prolong2 ψ y) = 0)
    (hF : DifferentiableAt ℝ F (prolong2 ψ (τ s))) :
    HasDerivAt (fun t ↦ prolong2 ψ (τ t)) (vessiotFieldX F (prolong2 ψ (τ s))) s := by
  have hd_prol := hasDerivAt_prolong2_of_contDiffAt3 hψ
  have hcomp : HasDerivAt (fun t ↦ prolong2 ψ (τ t))
      (jet2PartU2 F (prolong2 ψ (τ s)) •
        (contactTrans (prolong2 ψ (τ s)) +
          deriv (deriv (deriv ψ)) (τ s) • contactVert)) s := hd_prol.scomp s hτ
  rw [← hd_prol.deriv, ← vessiotFieldX_prolong2_eq_smul_deriv hψ hsol hF] at hcomp
  exact hcomp

/-- Singular counterexample to the converse: for the polynomial implicit ODE
$F(x, u, u', u'') = x u'' - u' - x = 0$, the non-stationary vertical curve
$\gamma(s) = (0, 0, 0, s)$ lies entirely in $\mathcal{R}_2$ along regular singularities and is
an integral curve of `vessiotFieldX F`, yet cannot be obtained as a reparametrized prolonged
graph of any function $\psi : \mathbb{R} \to \mathbb{R}$. -/
theorem exists_singular_integralCurve_not_prolongedGraph :
    ∃ (F : ℝ × ℝ × ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ × ℝ × ℝ),
      (∀ s : ℝ, γ s ∈ implicitLocus2 F) ∧
      (∀ s : ℝ, IsRegularSingularity2 F (γ s)) ∧
      (∀ s : ℝ, HasDerivAt γ (vessiotFieldX F (γ s)) s) ∧
      ¬ ∃ (ψ τ : ℝ → ℝ), ∀ s : ℝ, γ s = prolong2 ψ (τ s) := by
  let F : ℝ × ℝ × ℝ × ℝ → ℝ := fun ρ ↦ ρ.1 * ρ.2.2.2 - ρ.2.2.1 - ρ.1
  have hu2 : ∀ s : ℝ, jet2PartU2 F (0, 0, 0, s) = 0 := fun s ↦ by simp [jet2PartU2, F]
  have hx : ∀ s : ℝ, jet2PartX F (0, 0, 0, s) = s - 1 := fun s ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ F (x, 0, 0, s)) (1 * s - 1) 0 := by
      have h0 : HasDerivAt (fun x : ℝ ↦ x * s - x) (1 * s - 1) 0 :=
        HasDerivAt.sub ((hasDerivAt_id (0 : ℝ)).mul_const s) (hasDerivAt_id (0 : ℝ))
      exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp [F])
    change deriv (fun x : ℝ ↦ F (x, 0, 0, s)) 0 = s - 1
    rw [hd.deriv]; ring
  have hu1 : ∀ s : ℝ, jet2PartU1 F (0, 0, 0, s) = -1 := fun s ↦ by
    have hfun : (fun u₁ : ℝ ↦ F (0, 0, u₁, s)) = fun u₁ : ℝ ↦ -u₁ := by ext u₁; simp [F]
    rw [jet2PartU1, hfun]; exact (hasDerivAt_id (0 : ℝ)).neg.deriv
  have htot : ∀ s : ℝ, jet2TotalTrans F (0, 0, 0, s) = -1 := fun s ↦ by
    rw [jet2TotalTrans, hx s, hu1 s]; ring
  refine ⟨F, fun s ↦ (0, 0, 0, s), fun s ↦ by simp [implicitLocus2, F],
    fun s ↦ ⟨⟨by simp [implicitLocus2, F], hu2 s⟩, by simp [htot s]⟩, ?_, ?_⟩
  · intro s
    have hX : vessiotFieldX F (0, 0, 0, s) = (0, 0, 0, 1) := by
      rw [vessiotFieldX_eq_coords, hu2 s, htot s]; simp
    rw [hX]
    exact (hasDerivAt_const s (0 : ℝ)).prodMk ((hasDerivAt_const s (0 : ℝ)).prodMk
      ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s)))
  · rintro ⟨ψ, τ, hγ⟩
    have hτ0 : τ 0 = 0 := (congrArg Prod.fst (hγ 0)).symm
    have hτ1 : τ 1 = 0 := (congrArg Prod.fst (hγ 1)).symm
    have h0 := hγ 0; have h1 := hγ 1
    rw [hτ0] at h0; rw [hτ1, ← h0] at h1
    linarith [congrArg (fun ρ : ℝ × ℝ × ℝ × ℝ ↦ ρ.2.2.2) h1]

/-! ### 4. Semi-Linear Equations, Projected Field $Y$, Impasse Points, and Jacobian -/

/-- Semi-linear second-order differential operator $F(x, u, u', u'') = g(x) u'' - f(x, u, u')$
on $\mathcal{J}_2$. -/
def semilinearImplicit2 (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  g ρ.1 * ρ.2.2.2 - f (jetProj21 ρ)

/-- Definitional unfolding of `semilinearImplicit2`. -/
theorem semilinearImplicit2_def (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) :
    semilinearImplicit2 g f ρ = g ρ.1 * ρ.2.2.2 - f (jetProj21 ρ) := rfl

/-- Membership in $\mathcal{R}_2$ for a semi-linear equation $g(x) u'' - f(x, u, u') = 0$. -/
@[grind =]
theorem mem_implicitLocus2_semilinearImplicit2_iff
    (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) :
    ρ ∈ implicitLocus2 (semilinearImplicit2 g f) ↔ g ρ.1 * ρ.2.2.2 = f (jetProj21 ρ) := by
  simp [implicitLocus2, semilinearImplicit2, sub_eq_zero]

/-- For a semi-linear operator $F = g(x) u'' - f(x, u, u')$, the partial derivative $F_{u''}$
equals $g(x)$ everywhere on $\mathcal{J}_2$. -/
@[simp, grind =]
theorem jet2PartU2_semilinearImplicit2
    (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ × ℝ) :
    jet2PartU2 (semilinearImplicit2 g f) ρ = g ρ.1 := by
  change deriv (fun u₂ : ℝ ↦ g ρ.1 * u₂ - f (ρ.1, ρ.2.1, ρ.2.2.1)) ρ.2.2.2 = g ρ.1
  have hd : HasDerivAt (fun u₂ : ℝ ↦ g ρ.1 * u₂ - f (ρ.1, ρ.2.1, ρ.2.2.1))
      (g ρ.1 * 1) ρ.2.2.2 :=
    ((hasDerivAt_id ρ.2.2.2).const_mul (g ρ.1)).sub_const (f (ρ.1, ρ.2.1, ρ.2.2.1))
  rw [hd.deriv, mul_one]

/-- A point $\rho = (y, u_0, u_1, u_2) \in \mathcal{R}_2$ of the semi-linear equation
$g(x) u'' - f(x, u, u') = 0$ is a singularity if and only if $g(y) = 0$. -/
theorem isSingularity2_semilinearImplicit2_iff {g : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    {ρ : ℝ × ℝ × ℝ × ℝ} (hρ : ρ ∈ implicitLocus2 (semilinearImplicit2 g f)) :
    IsSingularity2 (semilinearImplicit2 g f) ρ ↔ g ρ.1 = 0 := by simp [IsSingularity2, hρ]

/-- Projected Vessiot vector field $Y(x, u, u') = g(x) \partial_x + g(x) u' \partial_u +
f(x, u, u') \partial_{u'}$ extended to the first-order jet space $\mathcal{J}_1$. -/
def projectedFieldY (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (g ρ.1, g ρ.1 * ρ.2.2, f ρ)

/-- Definitional unfolding of `projectedFieldY`. -/
theorem projectedFieldY_def (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) :
    projectedFieldY g f ρ = (g ρ.1, g ρ.1 * ρ.2.2, f ρ) := rfl

/-- Evaluation of `projectedFieldY` on a coordinate triple. -/
@[simp, grind =]
theorem projectedFieldY_mk (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (x u u₁ : ℝ) :
    projectedFieldY g f (x, u, u₁) = (g x, g x * u₁, f (x, u, u₁)) := rfl

/-- At every point $\rho \in \mathcal{R}_2$ of the semi-linear equation
$g(x) u'' - f(x, u, u') = 0$, projecting the Vessiot vector field $X(\rho) \in \mathcal{J}_2$
via $\pi_{2,1}$ yields $Y(\pi_{2,1}(\rho)) \in \mathcal{J}_1$. -/
theorem jetProj21_vessiotFieldX_semilinear {g : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    {ρ : ℝ × ℝ × ℝ × ℝ} (hρ : ρ ∈ implicitLocus2 (semilinearImplicit2 g f)) :
    jetProj21 (vessiotFieldX (semilinearImplicit2 g f) ρ) =
      projectedFieldY g f (jetProj21 ρ) := by
  have heq := (mem_implicitLocus2_semilinearImplicit2_iff g f ρ).mp hρ
  rw [vessiotFieldX_eq_coords, jet2PartU2_semilinearImplicit2]
  ext
  · rfl
  · exact mul_comm _ _
  · change ρ.2.2.2 * g ρ.1 = f (jetProj21 ρ); linarith

/-- First-order prolonged solutions $s \mapsto j^1\psi(\tau(s))$ reparametrized by
$d\tau/ds = g(\tau(s))$ are integral curves of `projectedFieldY g f`. -/
theorem hasDerivAt_prolong1_comp_semilinear {g : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    {ψ τ : ℝ → ℝ} {s : ℝ} (hτ : HasDerivAt τ (g (τ s)) s)
    (hψ0 : DifferentiableAt ℝ ψ (τ s)) (hψ1 : DifferentiableAt ℝ (deriv ψ) (τ s))
    (hsol : prolong2 ψ (τ s) ∈ implicitLocus2 (semilinearImplicit2 g f)) :
    HasDerivAt (fun t ↦ prolong1 ψ (τ t)) (projectedFieldY g f (prolong1 ψ (τ s))) s := by
  have hd_prol1 : HasDerivAt (prolong1 ψ) (1, deriv ψ (τ s), deriv (deriv ψ) (τ s)) (τ s) :=
    (hasDerivAt_id (τ s)).prodMk (hψ0.hasDerivAt.prodMk hψ1.hasDerivAt)
  have heq : g (τ s) * deriv (deriv ψ) (τ s) = f (prolong1 ψ (τ s)) := by
    have h0 := (mem_implicitLocus2_semilinearImplicit2_iff g f _).mp hsol
    rwa [jetProj21_prolong2] at h0
  have hcomp : HasDerivAt (fun t ↦ prolong1 ψ (τ t))
      (g (τ s) • ((1, deriv ψ (τ s), deriv (deriv ψ) (τ s)) : ℝ × ℝ × ℝ)) s :=
    hd_prol1.scomp s hτ
  have hvec : g (τ s) • ((1, deriv ψ (τ s), deriv (deriv ψ) (τ s)) : ℝ × ℝ × ℝ) =
      projectedFieldY g f (prolong1 ψ (τ s)) := by ext <;> simp [projectedFieldY, prolong1, heq]
  rw [← hvec]; exact hcomp

/-- Impasse point of a semi-linear equation $g(x) u'' - f(x, u, u') = 0$ in $\mathcal{J}_1$:
a point $\rho = (y, u_0, u_1)$ where `projectedFieldY g f ρ` is not transversal (its
$x$-component vanishes). -/
def IsImpassePoint (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) : Prop :=
  (projectedFieldY g f ρ).1 = 0

/-- Definitional unfolding of `IsImpassePoint`. -/
theorem isImpassePoint_def (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) :
    IsImpassePoint g f ρ = ((projectedFieldY g f ρ).1 = 0) := rfl

/-- A point $\rho = (y, u_0, u_1) \in \mathcal{J}_1$ is an impasse point if and only if
$g(y) = 0$. -/
@[simp, grind =]
theorem isImpassePoint_iff (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) :
    IsImpassePoint g f ρ ↔ g ρ.1 = 0 := Iff.rfl

/-- Proper impasse point in $\mathcal{J}_1$: an impasse point $\rho = (y, u_0, u_1)$ onto which
at least one point of $\mathcal{R}_2$ projects. -/
def IsProperImpassePoint (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) : Prop :=
  IsImpassePoint g f ρ ∧
    ∃ u₂ : ℝ, (ρ.1, ρ.2.1, ρ.2.2, u₂) ∈ implicitLocus2 (semilinearImplicit2 g f)

/-- Definitional unfolding of `IsProperImpassePoint`. -/
theorem isProperImpassePoint_def (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) :
    IsProperImpassePoint g f ρ = (IsImpassePoint g f ρ ∧
      ∃ u₂ : ℝ, (ρ.1, ρ.2.1, ρ.2.2, u₂) ∈ implicitLocus2 (semilinearImplicit2 g f)) := rfl

/-- Improper impasse point in $\mathcal{J}_1$: an impasse point $\rho = (y, u_0, u_1)$ having no
preimage in $\mathcal{R}_2$ under $\pi_{2,1}$. -/
def IsImproperImpassePoint (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) : Prop :=
  IsImpassePoint g f ρ ∧
    ¬ ∃ u₂ : ℝ, (ρ.1, ρ.2.1, ρ.2.2, u₂) ∈ implicitLocus2 (semilinearImplicit2 g f)

/-- Definitional unfolding of `IsImproperImpassePoint`. -/
theorem isImproperImpassePoint_def (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) :
    IsImproperImpassePoint g f ρ = (IsImpassePoint g f ρ ∧
      ¬ ∃ u₂ : ℝ, (ρ.1, ρ.2.1, ρ.2.2, u₂) ∈ implicitLocus2 (semilinearImplicit2 g f)) := rfl

/-- Algebraic characterization of proper impasse points: $\rho = (y, u_0, u_1)$ is a proper
impasse point if and only if $g(y) = 0$ and $f(y, u_0, u_1) = 0$. -/
theorem isProperImpassePoint_iff (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) :
    IsProperImpassePoint g f ρ ↔ g ρ.1 = 0 ∧ f ρ = 0 := by
  constructor
  · rintro ⟨hg, u₂, hu₂⟩; rw [isImpassePoint_iff] at hg
    rw [mem_implicitLocus2_semilinearImplicit2_iff, jetProj21_mk, Prod.mk.eta, hg,
      zero_mul] at hu₂
    exact ⟨hg, hu₂.symm⟩
  · rintro ⟨hg, hf⟩; refine ⟨hg, 0, ?_⟩
    rw [mem_implicitLocus2_semilinearImplicit2_iff, jetProj21_mk, Prod.mk.eta, hg, hf, zero_mul]

/-- Proper impasse points are precisely the stationary points of `projectedFieldY g f`. -/
theorem isProperImpassePoint_iff_projectedFieldY_eq_zero
    (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) :
    IsProperImpassePoint g f ρ ↔ projectedFieldY g f ρ = 0 := by
  rw [isProperImpassePoint_iff]
  exact ⟨fun ⟨hg, hf⟩ ↦ by ext <;> simp [projectedFieldY, hg, hf],
    fun hY ↦ ⟨congrArg Prod.fst hY, congrArg (fun v : ℝ × ℝ × ℝ ↦ v.2.2) hY⟩⟩

/-- Algebraic characterization of improper impasse points: $\rho = (y, u_0, u_1)$ is an improper
impasse point if and only if $g(y) = 0$ and $f(y, u_0, u_1) \neq 0$. -/
theorem isImproperImpassePoint_iff (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) :
    IsImproperImpassePoint g f ρ ↔ g ρ.1 = 0 ∧ f ρ ≠ 0 := by
  constructor
  · rintro ⟨hg, hnot⟩; rw [isImpassePoint_iff] at hg
    refine ⟨hg, fun hf ↦ hnot ⟨0, ?_⟩⟩
    rw [mem_implicitLocus2_semilinearImplicit2_iff, jetProj21_mk, Prod.mk.eta, hg, hf, zero_mul]
  · rintro ⟨hg, hf⟩; refine ⟨hg, fun ⟨u₂, hu₂⟩ ↦ ?_⟩
    rw [mem_implicitLocus2_semilinearImplicit2_iff, jetProj21_mk, Prod.mk.eta, hg,
      zero_mul] at hu₂
    exact hf hu₂.symm

/-- Every impasse point is either proper or improper. -/
theorem isImpassePoint_iff_proper_or_improper
    (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) :
    IsImpassePoint g f ρ ↔ IsProperImpassePoint g f ρ ∨ IsImproperImpassePoint g f ρ := by
  by_cases hf : f ρ = 0 <;> simp [isProperImpassePoint_iff, isImproperImpassePoint_iff, hf]

/-! #### Partial derivatives, Jacobian, and spectral structure of `projectedFieldY` -/

/-- Partial derivative $f_x(\rho)$ on $\mathcal{J}_1 = \mathbb{R} \times \mathbb{R} \times
\mathbb{R}$. -/
noncomputable def jet1PartX (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ f (x, ρ.2.1, ρ.2.2)) ρ.1

/-- Partial derivative $f_u(\rho)$ on $\mathcal{J}_1$. -/
noncomputable def jet1PartU (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun u ↦ f (ρ.1, u, ρ.2.2)) ρ.2.1

/-- Partial derivative $f_{u'}(\rho)$ on $\mathcal{J}_1$. -/
noncomputable def jet1PartU1 (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun w ↦ f (ρ.1, ρ.2.1, w)) ρ.2.2

/-- Coordinate expansion of `fderiv ℝ f ρ` on $\mathcal{J}_1$. -/
theorem fderiv_jet1_apply {f : ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f ρ) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ f ρ v = jet1PartX f ρ * v.1 + jet1PartU f ρ * v.2.1 + jet1PartU1 f ρ * v.2.2 := by
  have hx : jet1PartX f ρ = fderiv ℝ f ρ (1, 0, 0) :=
    (hf.hasFDerivAt.comp_hasDerivAt ρ.1
      ((hasDerivAt_id ρ.1).prodMk (hasDerivAt_const ρ.1 (ρ.2.1, ρ.2.2)))).deriv
  have hu : jet1PartU f ρ = fderiv ℝ f ρ (0, 1, 0) :=
    (hf.hasFDerivAt.comp_hasDerivAt ρ.2.1
      ((hasDerivAt_const ρ.2.1 ρ.1).prodMk
        ((hasDerivAt_id ρ.2.1).prodMk (hasDerivAt_const ρ.2.1 ρ.2.2)))).deriv
  have hu1 : jet1PartU1 f ρ = fderiv ℝ f ρ (0, 0, 1) :=
    (hf.hasFDerivAt.comp_hasDerivAt ρ.2.2
      ((hasDerivAt_const ρ.2.2 ρ.1).prodMk
        ((hasDerivAt_const ρ.2.2 ρ.2.1).prodMk (hasDerivAt_id ρ.2.2)))).deriv
  have hv : v = v.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + v.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) +
      v.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, ← hx, ← hu, ← hu1]
  ring

/-- Canonical coordinate identification $\mathbb{R} \times \mathbb{R} \times \mathbb{R} \to
(\mathrm{Fin}\,3 \to \mathbb{R})$. -/
def jet1ToVec (v : ℝ × ℝ × ℝ) : Fin 3 → ℝ := ![v.1, v.2.1, v.2.2]

/-- Definitional unfolding of `jet1ToVec`. -/
theorem jet1ToVec_def (v : ℝ × ℝ × ℝ) : jet1ToVec v = ![v.1, v.2.1, v.2.2] := rfl

/-- Evaluation of `jet1ToVec` at coordinates `0, 1, 2`. -/
@[simp, grind =]
theorem jet1ToVec_zero (v : ℝ × ℝ × ℝ) : jet1ToVec v 0 = v.1 := rfl

@[simp, grind =]
theorem jet1ToVec_one (v : ℝ × ℝ × ℝ) : jet1ToVec v 1 = v.2.1 := rfl

@[simp, grind =]
theorem jet1ToVec_two (v : ℝ × ℝ × ℝ) : jet1ToVec v 2 = v.2.2 := rfl

/-- Inverse coordinate identification $(\mathrm{Fin}\,3 \to \mathbb{R}) \to
\mathbb{R} \times \mathbb{R} \times \mathbb{R}$. -/
def vecToJet1 (w : Fin 3 → ℝ) : ℝ × ℝ × ℝ := (w 0, w 1, w 2)

/-- Definitional unfolding of `vecToJet1`. -/
theorem vecToJet1_def (w : Fin 3 → ℝ) : vecToJet1 w = (w 0, w 1, w 2) := rfl

/-- Coordinate evaluation of `vecToJet1`. -/
@[simp, grind =]
theorem vecToJet1_apply (w : Fin 3 → ℝ) : vecToJet1 w = (w 0, w 1, w 2) := rfl

/-- `vecToJet1` is a left inverse to `jet1ToVec`. -/
@[grind =]
theorem vecToJet1_jet1ToVec (v : ℝ × ℝ × ℝ) : vecToJet1 (jet1ToVec v) = v := rfl

/-- Jacobian matrix $J(\rho) \in \mathbb{R}^{3 \times 3}$ of `projectedFieldY g f` at
$\rho = (y, u_0, u_1) \in \mathcal{J}_1$, with rows $(g'(y), 0, 0)$, $(g'(y) u_1, 0, g(y))$,
and $(f_x(\rho), f_u(\rho), f_{u'}(\rho))$. At any impasse point ($g(y) = 0$), the middle row
simplifies to $(g'(y) u_1, 0, 0)$. -/
noncomputable def projectedFieldYJacobian (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ)
    (ρ : ℝ × ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then deriv g ρ.1 else 0
    else if i = 1 then
      if j = 0 then deriv g ρ.1 * ρ.2.2 else if j = 2 then g ρ.1 else 0
    else
      if j = 0 then jet1PartX f ρ else if j = 1 then jet1PartU f ρ else jet1PartU1 f ρ

/-- Continuous linear map on $\mathcal{J}_1$ induced by `projectedFieldYJacobian g f ρ`. -/
noncomputable def projectedFieldYFDeriv (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ)
    (ρ : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  let Lx : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Lu : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Lu1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  (deriv g ρ.1 • Lx).prod
    (((deriv g ρ.1 * ρ.2.2) • Lx + g ρ.1 • Lu1).prod
      (jet1PartX f ρ • Lx + jet1PartU f ρ • Lu + jet1PartU1 f ρ • Lu1))

/-- Action of `projectedFieldYFDeriv g f ρ` agrees with multiplication by
`projectedFieldYJacobian g f ρ` under `jet1ToVec`/`vecToJet1`. -/
theorem projectedFieldYFDeriv_apply (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ v : ℝ × ℝ × ℝ) :
    projectedFieldYFDeriv g f ρ v =
      vecToJet1 ((projectedFieldYJacobian g f ρ).mulVec (jet1ToVec v)) := by
  ext <;> simp [projectedFieldYFDeriv, vecToJet1, jet1ToVec, projectedFieldYJacobian,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Exact Fréchet-derivative bridge for `projectedFieldY g f` at $\rho = (y, u_0, u_1)$: when
$g$ is differentiable at $y$ and $f$ is differentiable at $\rho$, `projectedFieldY g f` has
Fréchet derivative `projectedFieldYFDeriv g f ρ` represented by `projectedFieldYJacobian g f ρ`. -/
theorem hasFDerivAt_projectedFieldY {g : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ}
    (hg : DifferentiableAt ℝ g ρ.1) (hf : DifferentiableAt ℝ f ρ) :
    HasFDerivAt (projectedFieldY g f) (projectedFieldYFDeriv g f ρ) ρ := by
  let Lx : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Lu : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Lu1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hgx : HasFDerivAt (fun σ : ℝ × ℝ × ℝ ↦ g σ.1) (deriv g ρ.1 • Lx) ρ :=
    hg.hasDerivAt.comp_hasFDerivAt ρ Lx.hasFDerivAt
  have hg_mul : HasFDerivAt (fun σ : ℝ × ℝ × ℝ ↦ g σ.1 * σ.2.2)
      ((deriv g ρ.1 * ρ.2.2) • Lx + g ρ.1 • Lu1) ρ := by
    have hmul : HasFDerivAt (fun σ : ℝ × ℝ × ℝ ↦ g σ.1 * σ.2.2)
        (g ρ.1 • Lu1 + ρ.2.2 • (deriv g ρ.1 • Lx)) ρ := hgx.mul Lu1.hasFDerivAt
    have heq : g ρ.1 • Lu1 + ρ.2.2 • (deriv g ρ.1 • Lx) =
        (deriv g ρ.1 * ρ.2.2) • Lx + g ρ.1 • Lu1 := by
      apply ContinuousLinearMap.ext; intro v; simp [Lx, Lu1]; ring
    rw [heq] at hmul; exact hmul
  have hf_lin : fderiv ℝ f ρ =
      jet1PartX f ρ • Lx + jet1PartU f ρ • Lu + jet1PartU1 f ρ • Lu1 := by
    apply ContinuousLinearMap.ext; intro v; simp [fderiv_jet1_apply hf, Lx, Lu, Lu1]
  have hf_fderiv : HasFDerivAt f
      (jet1PartX f ρ • Lx + jet1PartU f ρ • Lu + jet1PartU1 f ρ • Lu1) ρ := by
    rw [← hf_lin]; exact hf.hasFDerivAt
  exact hgx.prodMk (hg_mul.prodMk hf_fderiv)

/-- Matrix evaluation of `fderiv ℝ (projectedFieldY g f) ρ` via `projectedFieldYJacobian`. -/
theorem fderiv_projectedFieldY_apply {g : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ}
    (hg : DifferentiableAt ℝ g ρ.1) (hf : DifferentiableAt ℝ f ρ) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (projectedFieldY g f) ρ v =
      vecToJet1 ((projectedFieldYJacobian g f ρ).mulVec (jet1ToVec v)) := by
  rw [(hasFDerivAt_projectedFieldY hg hf).fderiv, projectedFieldYFDeriv_apply]

/-- General characteristic polynomial of `projectedFieldYJacobian g f ρ` at an arbitrary point
$\rho \in \mathcal{J}_1$. -/
theorem charpoly_projectedFieldYJacobian_general
    (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) :
    (projectedFieldYJacobian g f ρ).charpoly =
      (Polynomial.X - Polynomial.C (deriv g ρ.1)) *
        (Polynomial.X * (Polynomial.X - Polynomial.C (jet1PartU1 f ρ)) -
          Polynomial.C (g ρ.1) * Polynomial.C (jet1PartU f ρ)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, projectedFieldYJacobian, Matrix.diagonal]; ring

/-- At any impasse point $\rho = (y, u_0, u_1)$ ($g(y) = 0$), the characteristic polynomial of
`projectedFieldYJacobian g f ρ` factors into linear terms with eigenvalues $\delta = g'(y)$,
$0$, and $\gamma = f_{u'}(y, u_0, u_1)$. -/
theorem charpoly_projectedFieldYJacobian {g : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ}
    (hg0 : g ρ.1 = 0) :
    (projectedFieldYJacobian g f ρ).charpoly =
      (Polynomial.X - Polynomial.C (deriv g ρ.1)) * Polynomial.X *
        (Polynomial.X - Polynomial.C (jet1PartU1 f ρ)) := by
  rw [charpoly_projectedFieldYJacobian_general, hg0, map_zero, zero_mul, sub_zero, mul_assoc]

/-- Eigenvalue characterization at an impasse point ($g(y) = 0$): the roots of the
characteristic polynomial of `projectedFieldYJacobian g f ρ` are precisely $\delta = g'(y)$,
$0$, and $\gamma = f_{u'}(\rho)$. -/
theorem eval_charpoly_projectedFieldYJacobian_eq_zero_iff
    {g : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ} (hg0 : g ρ.1 = 0) (μ : ℝ) :
    Polynomial.eval μ (projectedFieldYJacobian g f ρ).charpoly = 0 ↔
      μ = deriv g ρ.1 ∨ μ = 0 ∨ μ = jet1PartU1 f ρ := by
  rw [charpoly_projectedFieldYJacobian hg0]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, sub_eq_zero]
  tauto

/-- Hypothesis-sharpness for the zero eigenvalue: away from impasse points ($g(y) \neq 0$), if
$g'(y) \neq 0$ and $f_u(\rho) \neq 0$, then $0$ is not a root of the characteristic polynomial
of `projectedFieldYJacobian g f ρ`. -/
theorem eval_zero_charpoly_projectedFieldYJacobian_ne_zero
    {g : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ}
    (hδ : deriv g ρ.1 ≠ 0) (hg : g ρ.1 ≠ 0) (hfu : jet1PartU f ρ ≠ 0) :
    Polynomial.eval 0 (projectedFieldYJacobian g f ρ).charpoly ≠ 0 := by
  rw [charpoly_projectedFieldYJacobian_general]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    zero_sub, zero_mul, neg_mul_neg]
  exact mul_ne_zero hδ (mul_ne_zero hg hfu)

/-- Unstable eigenvector $\mathbf{v} = (1, u_1, (f_x(\rho) + u_1 f_u(\rho)) / (\delta - \gamma))$
of `projectedFieldYJacobian g f ρ` associated with the eigenvalue $\delta = g'(y)$ at a proper
impasse point $\rho = (y, u_0, u_1)$. -/
noncomputable def unstableEigenvector
    (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) : Fin 3 → ℝ :=
  ![1, ρ.2.2, (jet1PartX f ρ + ρ.2.2 * jet1PartU f ρ) / (deriv g ρ.1 - jet1PartU1 f ρ)]

/-- Definitional unfolding of `unstableEigenvector`. -/
theorem unstableEigenvector_def (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) :
    unstableEigenvector g f ρ =
      ![1, ρ.2.2, (jet1PartX f ρ + ρ.2.2 * jet1PartU f ρ) / (deriv g ρ.1 - jet1PartU1 f ρ)] :=
  rfl

/-- `unstableEigenvector g f ρ` is everywhere nonzero since its first component is $1$. -/
theorem unstableEigenvector_ne_zero (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) :
    unstableEigenvector g f ρ ≠ 0 := by
  intro h; have h0 := congrFun h 0; simp [unstableEigenvector] at h0

/-- Eigenvector identity at an impasse point ($g(y) = 0$): whenever $\delta = g'(y)$ is distinct
from $\gamma = f_{u'}(\rho)$, `unstableEigenvector g f ρ` is an eigenvector of
`projectedFieldYJacobian g f ρ` with eigenvalue $\delta$. -/
theorem mulVec_projectedFieldYJacobian_unstableEigenvector
    {g : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ}
    (hg0 : g ρ.1 = 0) (hδγ : deriv g ρ.1 ≠ jet1PartU1 f ρ) :
    (projectedFieldYJacobian g f ρ).mulVec (unstableEigenvector g f ρ) =
      deriv g ρ.1 • unstableEigenvector g f ρ := by
  have hsub : deriv g ρ.1 - jet1PartU1 f ρ ≠ 0 := sub_ne_zero.mpr hδγ
  have hrow0 : ((projectedFieldYJacobian g f ρ).mulVec (unstableEigenvector g f ρ)) 0 =
      (deriv g ρ.1 • unstableEigenvector g f ρ) 0 := by
    simp [projectedFieldYJacobian, unstableEigenvector, Matrix.mulVec, dotProduct]
  have hrow1 : ((projectedFieldYJacobian g f ρ).mulVec (unstableEigenvector g f ρ)) 1 =
      (deriv g ρ.1 • unstableEigenvector g f ρ) 1 := by
    simp [projectedFieldYJacobian, unstableEigenvector, Matrix.mulVec, dotProduct, hg0]
  have hrow2 : ((projectedFieldYJacobian g f ρ).mulVec (unstableEigenvector g f ρ)) 2 =
      (deriv g ρ.1 • unstableEigenvector g f ρ) 2 := by
    simp only [projectedFieldYJacobian, unstableEigenvector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Fin.isValue, one_ne_zero,
      (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte,
      Matrix.cons_val_zero, mul_one, Matrix.cons_val_one, Matrix.cons_val,
      Pi.smul_apply, smul_eq_mul]
    field_simp [hsub]; ring
  ext i; fin_cases i
  · exact hrow0
  · exact hrow1
  · exact hrow2

/-- Opposite-sign specialization: when $g(y) = 0$ and $\delta = g'(y)$, $\gamma = f_{u'}(\rho)$
are nonzero of opposite sign ($\delta \gamma < 0$), both $\delta \neq 0$ and $\delta \neq \gamma$
hold automatically and `unstableEigenvector g f ρ` spans the $\delta$-eigendirection. -/
theorem mulVec_projectedFieldYJacobian_unstableEigenvector_of_mul_neg
    {g : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ}
    (hg0 : g ρ.1 = 0) (hsign : deriv g ρ.1 * jet1PartU1 f ρ < 0) :
    deriv g ρ.1 ≠ 0 ∧ jet1PartU1 f ρ ≠ 0 ∧
      (projectedFieldYJacobian g f ρ).mulVec (unstableEigenvector g f ρ) =
        deriv g ρ.1 • unstableEigenvector g f ρ := by
  have hδ : deriv g ρ.1 ≠ 0 := fun h0 ↦ by simp [h0] at hsign
  have hγ : jet1PartU1 f ρ ≠ 0 := fun h0 ↦ by simp [h0] at hsign
  have hδγ : deriv g ρ.1 ≠ jet1PartU1 f ρ := fun heq ↦ by
    rw [heq] at hsign; nlinarith [mul_self_nonneg (jet1PartU1 f ρ)]
  exact ⟨hδ, hγ, mulVec_projectedFieldYJacobian_unstableEigenvector hg0 hδγ⟩

/-! ### 5. Non-Vacuity Benchmark on the Classical $N = 3, n = 0$ Lane-Emden Equation -/

/-- End-to-end non-vacuity and tangency verification on the three-dimensional polytropic
Lane-Emden equation $x u'' + 2 u' + x = 0$ ($g(x) = x$, $f(x, u, u') = -x - 2 u'$) and its exact
smooth solution $\psi(x) = 1 - x^2 / 6$:
1. $\psi$ solves the semi-linear implicit equation globally on $\mathbb{R}$;
2. $j^1\psi(0) = (0, 1, 0)$ is a proper impasse point while $(0, 1, 1)$ is an improper impasse
   point;
3. at $j^1\psi(0)$, the eigenvalues $\delta = 1$ and $\gamma = -2$ have opposite signs;
4. the tangent vector $(j^1\psi)'(0) = (1, 0, -1/3)$ of the prolonged solution graph equals the
   unstable eigenvector of `projectedFieldYJacobian` for eigenvalue $\delta = 1$. -/
theorem laneEmden_polytropicZero_benchmark :
    let g : ℝ → ℝ := fun x ↦ x
    let f : ℝ × ℝ × ℝ → ℝ := fun ρ ↦ -ρ.1 - 2 * ρ.2.2
    let ψ : ℝ → ℝ := fun x ↦ 1 - x ^ 2 / 6
    IsImplicit2SolOn (semilinearImplicit2 g f) Set.univ ψ ∧
      IsProperImpassePoint g f (prolong1 ψ 0) ∧
      IsImproperImpassePoint g f (0, 1, 1) ∧
      deriv g (prolong1 ψ 0).1 * jet1PartU1 f (prolong1 ψ 0) < 0 ∧
      jet1ToVec (deriv (prolong1 ψ) 0) = unstableEigenvector g f (prolong1 ψ 0) := by
  dsimp only
  have hψ_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / 6) (-x / 3) x := fun x ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 6) (2 * x ^ (2 - 1) / 6) x :=
      (hasDerivAt_pow 2 x).div_const 6
    exact (HasDerivAt.sub (hasDerivAt_const x (1 : ℝ)) hp).congr_deriv (by ring)
  have hd1 : deriv (fun t : ℝ ↦ 1 - t ^ 2 / 6) = fun x ↦ -x / 3 := by
    ext x; exact (hψ_deriv x).deriv
  have hd2 : deriv (deriv (fun t : ℝ ↦ 1 - t ^ 2 / 6)) = fun _ ↦ -1 / 3 := by
    rw [hd1]; ext x; exact (((hasDerivAt_id x).neg).div_const 3).deriv
  have hprol0 : prolong1 (fun t : ℝ ↦ 1 - t ^ 2 / 6) 0 = (0, 1, 0) := by
    rw [prolong1, hd1]; simp
  have hdg : deriv (fun x : ℝ ↦ x) 0 = 1 := (hasDerivAt_id (0 : ℝ)).deriv
  have hfu1 : jet1PartU1 (fun ρ : ℝ × ℝ × ℝ ↦ -ρ.1 - 2 * ρ.2.2) (0, 1, 0) = -2 := by
    have hd : HasDerivAt (fun w : ℝ ↦ -(0 : ℝ) - 2 * w) (0 - 2 * 1) 0 :=
      HasDerivAt.sub (hasDerivAt_const (0 : ℝ) (-(0 : ℝ))) ((hasDerivAt_id (0 : ℝ)).const_mul 2)
    change deriv (fun w : ℝ ↦ -(0 : ℝ) - 2 * w) 0 = -2
    rw [hd.deriv]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun x _ ↦ ⟨(hψ_deriv x).differentiableAt,
      by rw [hd1]; exact (differentiableAt_id.neg).div_const 3,
      by rw [semilinearImplicit2, prolong2, hd2, hd1, jetProj21_mk]; ring⟩
  · rw [hprol0, isProperImpassePoint_iff]; simp
  · rw [isImproperImpassePoint_iff]; simp
  · rw [hprol0]; change deriv (fun x : ℝ ↦ x) 0 *
      jet1PartU1 (fun ρ : ℝ × ℝ × ℝ ↦ -ρ.1 - 2 * ρ.2.2) (0, 1, 0) < 0
    rw [hdg, hfu1]; norm_num
  · have hd_prol1 : HasDerivAt (prolong1 (fun t : ℝ ↦ 1 - t ^ 2 / 6)) (1, 0, -1 / 3) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (((hψ_deriv 0).congr_deriv (by ring)).prodMk
        (by rw [hd1]; exact ((hasDerivAt_id (0 : ℝ)).neg).div_const 3))
    have hfx : jet1PartX (fun ρ : ℝ × ℝ × ℝ ↦ -ρ.1 - 2 * ρ.2.2) (0, 1, 0) = -1 := by
      have hfun : (fun x : ℝ ↦ -x - 2 * (0 : ℝ)) = fun x : ℝ ↦ -x := by ext x; simp
      change deriv (fun x : ℝ ↦ -x - 2 * (0 : ℝ)) 0 = -1
      rw [hfun]; exact (hasDerivAt_id (0 : ℝ)).neg.deriv
    rw [hd_prol1.deriv, hprol0, unstableEigenvector]
    change jet1ToVec (1, 0, -1 / 3) =
      ![1, (0 : ℝ), (jet1PartX (fun ρ : ℝ × ℝ × ℝ ↦ -ρ.1 - 2 * ρ.2.2) (0, 1, 0) +
        0 * jet1PartU (fun ρ : ℝ × ℝ × ℝ ↦ -ρ.1 - 2 * ρ.2.2) (0, 1, 0)) /
          (deriv (fun x : ℝ ↦ x) 0 -
            jet1PartU1 (fun ρ : ℝ × ℝ × ℝ ↦ -ρ.1 - 2 * ρ.2.2) (0, 1, 0))]
    rw [hfx, hdg, hfu1]; ext i; fin_cases i <;> simp [jet1ToVec]; ring

end Papers.arxiv_2301_01041

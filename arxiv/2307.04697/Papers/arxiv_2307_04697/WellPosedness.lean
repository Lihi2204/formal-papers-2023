module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afaf Ahmima, Abdelfeteh Fareh, "On the time
   behavior of a porous thermoelastic system with only thermal dissipation given by
   Gurtin–Pipkin law", arXiv:2307.04697, https://arxiv.org/abs/2307.04697, DOI:
   https://doi.org/10.1007/s40687-025-00549-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.HilbertGeneration
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Papers.arxiv_2307_04697.Operator
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Semigroups.Generator.Closed

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# Maximal Monotonicity, Semigroup Generation, Well-Posedness, and Energy Dissipation

Lax–Milgram variational resolvent analysis for $I + \mathcal{A}$ (`Lemma \ref{L3}`), graph-norm
Banach structure on `OperatorDomain A`, abstract maximal-monotone generation (`Theorem \ref{TH2}`),
mild and classical well-posedness of the porous thermoelastic Gurtin–Pipkin Cauchy problem
(`Theorem \ref{TH1}`, `Remark 3`), componentwise trajectory derivatives, and the energy dissipation
identities (`Lemma \ref{e1}`, `Remark \ref{e2}`) of Ahmima and Fareh (`arXiv:2307.04697`,
Sections 2–3), formalized under standard Lean axioms.

## Main declarations

* Variational resolvent and maximal monotonicity (`Lemma \ref{L3}`): `LaxMilgramSpace`,
  `resolventBilinForm`, `resolventBilinForm_isCoercive`, `resolventFunctional`,
  `systemOperator_id_add_surjective`, `isMaximalMonotone_systemOperator`, `dense_systemDomain`.
* Graph-normed operator domain `OperatorDomain A`: normed space instances, `OperatorDomain.valL`,
  `OperatorDomain.applyL`, `OperatorDomain.continuousOn_iff`,
  `OperatorDomain.completeSpace_of_isClosed`, `isClosed_systemOperator`,
  `instCompleteSpaceOperatorDomainSystemOperator`.
* Hille–Yosida maximal-monotone generation (`Theorem \ref{TH2}`) and well-posedness
  (`Theorem \ref{TH1}`, `Remark 3`): `hille_yosida_maximal_monotone`, `solutionSemigroup`,
  `well_posedness_mild`, `well_posedness_classical`.
* Zero-mean primitive identities on $D(\mathcal{A})$, componentwise classical trajectory
  derivatives, and energy dissipation (`Lemma \ref{e1}`, `Remark \ref{e2}`):
  `zeroMeanPrimitiveL_gradientZeroMeanL`, `valueL_zeroMeanPrimitiveL_domPhixx`,
  `valueL_zeroMeanPrimitiveL_systemOperator_psi`, `solutionSemigroup_mem_domain`,
  `solutionDomainElem`, `hasDerivWithinAt_solution_*`, `hasDerivWithinAt_energy_solution`,
  `hasDerivAt_energy_solution`, `hasDerivWithinAt_energy_dissipation`, `energy_antitoneOn`.

## Source correspondence

`Stability_of_a_porous_thermoelastic_system_with_G-P_law.tex`:
* Section 2, Lemma `\ref{e1}` (`\eqref{e1}`): `hasDerivWithinAt_energy_solution`,
  `hasDerivAt_energy_solution`.
* Section 3, Theorem `\ref{TH1}` and Remark 3: `solutionSemigroup`, `well_posedness_mild`,
  `well_posedness_classical`.
* Section 3, Theorem `\ref{TH2}`: `hille_yosida_maximal_monotone`.
* Section 3, Remark `\ref{e2}` (`\eqref{e2}`): `hasDerivWithinAt_energy_dissipation`,
  `hasDerivAt_energy_dissipation`, `energy_antitoneOn`.
* Section 3, Lemma `\ref{L3}` (`\eqref{9}`–`\eqref{16}`): `resolventBilinForm`,
  `resolventBilinForm_isCoercive`, `resolventFunctional`, `systemOperator_id_add_surjective`,
  `isMaximalMonotone_systemOperator`, `dense_systemDomain`.

## Formalization Notes

* In Lemma `\ref{L3}` (`\eqref{15}`–`\eqref{16}`), the proof writes $(I - \mathcal{A}) U = F$ in
  prose (line 837) while displaying the component system $(I + \mathcal{A}) U = F$ (`\eqref{9}`–
  `\eqref{14}`), prints $(1 - e^s)$ instead of $(1 - e^{-s})$ in `\eqref{15a}`, omits the spatial
  derivatives on $\beta \theta_x$, $\beta \phi_x$, and $\beta f^3_x$, and states $\mathcal{W}$ with
  third factor $L^2(0, \pi)$ despite differentiating $\theta_x \theta_x^*$ in `\eqref{16}`. Here
  `LaxMilgramSpace` uses $H_0^1(0, \pi) \times H_*^1(0, \pi) \times H_0^1(0, \pi)$ and the
  derivative-consistent bilinear/linear forms from `\eqref{8}`, yielding $(I + \mathcal{A}) U = F$.
* In Lemma `\ref{e1}` (`\eqref{e1}`) and Remark `\ref{e2}` (`\eqref{e2}`), the exact dissipation
  identity $\frac{d}{dt} E(t) = \langle T \eta, \eta \rangle_{\mathcal{V}} \le 0$ holds for the
  properly $1/2$-weighted norm energy `energy U = (1 / 2) * ‖U‖ ^ 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04697

open Filter MeasureTheory Set TopologicalSpace IntervalSobolev WeightedHistory TauCeti
open TauCeti.Semigroups
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.W1p0.instInnerProductSpace

/-! ### Section 1: Lax–Milgram Variational Resolvent and Lemma `\ref{L3}` -/

/-- Zero-mean $H^1(0, \pi)$ viewed as a `Submodule ℝ H1ZeroPi` so that $L^2$-product spaces inherit
aligned `AddCommGroup`, `Module ℝ`, and `InnerProductSpace ℝ` instances. -/
abbrev H1ZeroMeanSubspace : Submodule ℝ H1ZeroPi := H1ZeroMean.toSubmodule

/-- Additive commutative group structure on `H1ZeroMeanSubspace`. -/
local instance instAddCommGroupH1ZeroMeanSubspace : AddCommGroup H1ZeroMeanSubspace :=
  Submodule.addCommGroup H1ZeroMeanSubspace
/-- Real module structure on `H1ZeroMeanSubspace`. -/
local instance instModuleH1ZeroMeanSubspace : Module ℝ H1ZeroMeanSubspace :=
  Submodule.module H1ZeroMeanSubspace
/-- Normed additive commutative group structure on `H1ZeroMeanSubspace`. -/
local instance instNormedAddCommGroupH1ZeroMeanSubspace : NormedAddCommGroup H1ZeroMeanSubspace :=
  Submodule.normedAddCommGroup H1ZeroMeanSubspace
/-- Real inner product space structure on `H1ZeroMeanSubspace`. -/
local instance instInnerProductSpaceH1ZeroMeanSubspace : InnerProductSpace ℝ H1ZeroMeanSubspace :=
  Submodule.innerProductSpace H1ZeroMeanSubspace
local instance instCompleteSpaceH1ZeroMeanSubspace : CompleteSpace H1ZeroMeanSubspace :=
  IsComplete.completeSpace_coe H1ZeroMean.isClosed.isComplete

/-- Tail $L^2$-product $H_*^1(0, \pi) \times H_0^1(0, \pi)$ of `LaxMilgramSpace`. -/
abbrev LaxMilgramTail := WithLp 2 (H1ZeroMeanSubspace × DirichletH1)

/-- Additive commutative group structure on `LaxMilgramTail`. -/
local instance instAddCommGroupLaxMilgramTail : AddCommGroup LaxMilgramTail :=
  WithLp.instAddCommGroup 2 (H1ZeroMeanSubspace × DirichletH1)
/-- Real module structure on `LaxMilgramTail`. -/
local instance instModuleLaxMilgramTail : Module ℝ LaxMilgramTail :=
  WithLp.instModule 2 ℝ (H1ZeroMeanSubspace × DirichletH1)
/-- Normed additive commutative group structure on `LaxMilgramTail`. -/
local instance instNormedAddCommGroupLaxMilgramTail : NormedAddCommGroup LaxMilgramTail :=
  inferInstance
/-- Real inner product space structure on `LaxMilgramTail`. -/
local instance instInnerProductSpaceLaxMilgramTail : InnerProductSpace ℝ LaxMilgramTail :=
  inferInstance
local instance instCompleteSpaceLaxMilgramTail : CompleteSpace LaxMilgramTail := inferInstance

/-- Variational Hilbert space
$\mathcal{W} = H_0^1(0, \pi) \times H_*^1(0, \pi) \times H_0^1(0, \pi)$ equipped with the $L^2$
product inner product for solving $(I + \mathcal{A}) U = F$ (`\eqref{16}`). -/
abbrev LaxMilgramSpace := WithLp 2 (DirichletH1 × LaxMilgramTail)

/-- Additive commutative group structure on `LaxMilgramSpace`. -/
local instance instAddCommGroupLaxMilgramSpace : AddCommGroup LaxMilgramSpace :=
  WithLp.instAddCommGroup 2 (DirichletH1 × LaxMilgramTail)
/-- Real module structure on `LaxMilgramSpace`. -/
local instance instModuleLaxMilgramSpace : Module ℝ LaxMilgramSpace :=
  WithLp.instModule 2 ℝ (DirichletH1 × LaxMilgramTail)
/-- Normed additive commutative group structure on `LaxMilgramSpace`. -/
local instance instNormedAddCommGroupLaxMilgramSpace : NormedAddCommGroup LaxMilgramSpace :=
  inferInstance
/-- Real inner product space structure on `LaxMilgramSpace`. -/
local instance instInnerProductSpaceLaxMilgramSpace : InnerProductSpace ℝ LaxMilgramSpace :=
  inferInstance
local instance instCompleteSpaceLaxMilgramSpace : CompleteSpace LaxMilgramSpace := inferInstance

namespace LaxMilgramSpace

/-- Convert `φ : H1ZeroMean` to `H1ZeroMeanSubspace`. -/
def ofH1ZeroMean (φ : H1ZeroMean) : H1ZeroMeanSubspace := ⟨φ.1, φ.2⟩
/-- Convert `φ : H1ZeroMeanSubspace` to `H1ZeroMean`. -/
def toH1ZeroMean (φ : H1ZeroMeanSubspace) : H1ZeroMean := ⟨φ.1, φ.2⟩

/-- Embed $u^* \in H_0^1(0, \pi)$ as $(u^*, 0, 0) \in \mathcal{W}$. -/
def mkU (u : DirichletH1) : LaxMilgramSpace := WithLp.toLp 2 (u, 0)
/-- Embed $\phi^* \in H_*^1(0, \pi)$ as $(0, \phi^*, 0) \in \mathcal{W}$. -/
def mkPhi (φ : H1ZeroMean) : LaxMilgramSpace := WithLp.toLp 2 (0, WithLp.toLp 2 (ofH1ZeroMean φ, 0))
/-- Embed $\theta^* \in H_0^1(0, \pi)$ as $(0, 0, \theta^*) \in \mathcal{W}$. -/
def mkTheta (θ : DirichletH1) : LaxMilgramSpace := WithLp.toLp 2 (0, WithLp.toLp 2 (0, θ))

/-- Continuous linear projection onto the first component $u \in H_0^1(0, \pi)$. -/
def uProjL : LaxMilgramSpace →L[ℝ] DirichletH1 := WithLp.fstL 2 ℝ DirichletH1 LaxMilgramTail
private def tailProjL : LaxMilgramSpace →L[ℝ] LaxMilgramTail :=
  WithLp.sndL 2 ℝ DirichletH1 LaxMilgramTail
/-- Continuous linear projection onto the second component in `H1ZeroMeanSubspace`. -/
def phiSubProjL : LaxMilgramSpace →L[ℝ] H1ZeroMeanSubspace :=
  (WithLp.fstL 2 ℝ H1ZeroMeanSubspace DirichletH1).comp tailProjL
/-- Continuous linear projection of the second component into $H^1(0, \pi)$. -/
def phiW1pProjL : LaxMilgramSpace →L[ℝ] H1ZeroPi := H1ZeroMeanSubspace.subtypeL.comp phiSubProjL
/-- Second-component projection into `H1ZeroMean`. -/
def phiProj (W : LaxMilgramSpace) : H1ZeroMean := toH1ZeroMean (phiSubProjL W)
/-- Continuous linear $L^2$ value projection of the second component. -/
def phiValueL : LaxMilgramSpace →L[ℝ] L2ZeroPi := W1p.valueL.comp phiW1pProjL
/-- Continuous linear $L^2$ weak-gradient projection of the second component. -/
def phiGradL : LaxMilgramSpace →L[ℝ] L2ZeroPi := W1p.gradientL.comp phiW1pProjL
/-- Continuous linear projection onto the third component $\theta \in H_0^1(0, \pi)$. -/
def thetaProjL : LaxMilgramSpace →L[ℝ] DirichletH1 :=
  (WithLp.sndL 2 ℝ H1ZeroMeanSubspace DirichletH1).comp tailProjL

theorem phiValueL_eq (W : LaxMilgramSpace) : phiValueL W = H1ZeroMean.valueL (phiProj W) :=
  (W1p.valueL_apply _).trans (H1ZeroMean.valueL_apply (phiProj W)).symm
theorem phiGradL_eq (W : LaxMilgramSpace) : phiGradL W = H1ZeroMean.gradientL (phiProj W) :=
  (W1p.gradientL_apply _).trans (H1ZeroMean.gradientL_apply (phiProj W)).symm
theorem phiValueL_mkPhi (φ : H1ZeroMean) : phiValueL (mkPhi φ) = H1ZeroMean.valueL φ :=
  (W1p.valueL_apply _).trans (H1ZeroMean.valueL_apply φ).symm
theorem phiGradL_mkPhi (φ : H1ZeroMean) : phiGradL (mkPhi φ) = H1ZeroMean.gradientL φ :=
  (W1p.gradientL_apply _).trans (H1ZeroMean.gradientL_apply φ).symm
theorem phiValueL_mkU (u : DirichletH1) : phiValueL (mkU u) = 0 := by
  change W1p.valueL (H1ZeroMeanSubspace.subtypeL 0) = 0; rw [map_zero, map_zero]
theorem phiGradL_mkU (u : DirichletH1) : phiGradL (mkU u) = 0 := by
  change W1p.gradientL (H1ZeroMeanSubspace.subtypeL 0) = 0; rw [map_zero, map_zero]
theorem phiValueL_mkTheta (θ : DirichletH1) : phiValueL (mkTheta θ) = 0 := by
  change W1p.valueL (H1ZeroMeanSubspace.subtypeL 0) = 0; rw [map_zero, map_zero]
theorem phiGradL_mkTheta (θ : DirichletH1) : phiGradL (mkTheta θ) = 0 := by
  change W1p.gradientL (H1ZeroMeanSubspace.subtypeL 0) = 0; rw [map_zero, map_zero]

/-- Squared norm decomposition on `LaxMilgramSpace`:
$\|(u, \phi, \theta)\|_{\mathcal{W}}^2 = \|u\|_{H_0^1}^2 + \|\phi\|_{H_*^1}^2 +
\|\theta\|_{H_0^1}^2$. -/
theorem norm_sq_eq (W : LaxMilgramSpace) :
    ‖W‖ ^ 2 = ‖uProjL W‖ ^ 2 + ‖phiProj W‖ ^ 2 + ‖thetaProjL W‖ ^ 2 := by
  have h1 := WithLp.prod_norm_sq_eq_of_L2 W; have h2 := WithLp.prod_norm_sq_eq_of_L2 (tailProjL W)
  change ‖W‖ ^ 2 = ‖W.ofLp.1‖ ^ 2 + ‖((W.ofLp.2).ofLp.1 : H1ZeroPi)‖ ^ 2 + ‖(W.ofLp.2).ofLp.2‖ ^ 2
  change ‖W‖ ^ 2 = ‖W.ofLp.1‖ ^ 2 + ‖W.ofLp.2‖ ^ 2 at h1
  change ‖W.ofLp.2‖ ^ 2 = ‖((W.ofLp.2).ofLp.1 : H1ZeroPi)‖ ^ 2 + ‖(W.ofLp.2).ofLp.2‖ ^ 2 at h2
  linarith

end LaxMilgramSpace

private def bilinInnerL {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f g : V →L[ℝ] E) : V →L[ℝ] V →L[ℝ] ℝ :=
  ((((innerSL ℝ).comp f).flip).comp g).flip

private def resolventBilinVal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : PorousMedium) (K : MemoryKernel)
    (ux u0 phix phi0 thx th0 ux' u0' phix' phi0' thx' th0' : E) : ℝ :=
  P.μ * ⟪ux, ux'⟫_ℝ - P.b * ⟪phix, u0'⟫_ℝ + P.ρ * ⟪u0, u0'⟫_ℝ + P.α * ⟪phix, phix'⟫_ℝ +
    P.b * ⟪ux, phi0'⟫_ℝ + P.β * ⟪thx, phi0'⟫_ℝ + (P.J + P.ξ) * ⟪phi0, phi0'⟫_ℝ +
    K.cKappa * ⟪thx, thx'⟫_ℝ + P.c * ⟪th0, th0'⟫_ℝ + P.β * ⟪phix, th0'⟫_ℝ

private def resolventFuncVal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : PorousMedium) (fu_v fphi_psi fphix fth wVx u0' phi0' th0' thx' : E) : ℝ :=
  P.ρ * ⟪fu_v, u0'⟫_ℝ + P.J * ⟪fphi_psi, phi0'⟫_ℝ + P.β * ⟪fphix, th0'⟫_ℝ +
    P.c * ⟪fth, th0'⟫_ℝ - ⟪wVx, thx'⟫_ℝ

/-- Continuous bilinear form $B : \mathcal{W} \times \mathcal{W} \to \mathbb{R}$ for the elliptic
resolvent system `\eqref{15}`–`\eqref{16}`. -/
def resolventBilinForm (P : PorousMedium) (K : MemoryKernel) :
    LaxMilgramSpace →L[ℝ] LaxMilgramSpace →L[ℝ] ℝ :=
  let ux := DirichletH1.gradientL.comp LaxMilgramSpace.uProjL
  let u0 := DirichletH1.valueL.comp LaxMilgramSpace.uProjL
  let phix := LaxMilgramSpace.phiGradL; let phi0 := LaxMilgramSpace.phiValueL
  let thx := DirichletH1.gradientL.comp LaxMilgramSpace.thetaProjL
  let th0 := DirichletH1.valueL.comp LaxMilgramSpace.thetaProjL
  P.μ • bilinInnerL ux ux - P.b • bilinInnerL phix u0 + P.ρ • bilinInnerL u0 u0 +
    P.α • bilinInnerL phix phix + P.b • bilinInnerL ux phi0 + P.β • bilinInnerL thx phi0 +
    (P.J + P.ξ) • bilinInnerL phi0 phi0 + K.cKappa • bilinInnerL thx thx +
    P.c • bilinInnerL th0 th0 + P.β • bilinInnerL phix th0

private lemma resolventBilinVal_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : PorousMedium) (K : MemoryKernel)
    (ux u0 : E) {phix1 phix2 phi01 phi02 : E} (thx th0 ux' u0' : E)
    {phix1' phix2' phi01' phi02' : E} (thx' th0' : E)
    (h1 : phix1 = phix2) (h2 : phi01 = phi02) (h3 : phix1' = phix2') (h4 : phi01' = phi02') :
    resolventBilinVal P K ux u0 phix1 phi01 thx th0 ux' u0' phix1' phi01' thx' th0' =
      resolventBilinVal P K ux u0 phix2 phi02 thx th0 ux' u0' phix2' phi02' thx' th0' := by
  rw [h1, h2, h3, h4]

/-- Explicit evaluation formula for `resolventBilinForm P K` (`\eqref{16}`). -/
theorem resolventBilinForm_apply (P : PorousMedium) (K : MemoryKernel)
    (W Wstar : LaxMilgramSpace) :
    resolventBilinForm P K W Wstar =
      P.μ * ⟪DirichletH1.gradientL (LaxMilgramSpace.uProjL W),
          DirichletH1.gradientL (LaxMilgramSpace.uProjL Wstar)⟫_ℝ -
        P.b * ⟪H1ZeroMean.gradientL (LaxMilgramSpace.phiProj W),
          DirichletH1.valueL (LaxMilgramSpace.uProjL Wstar)⟫_ℝ +
        P.ρ * ⟪DirichletH1.valueL (LaxMilgramSpace.uProjL W),
          DirichletH1.valueL (LaxMilgramSpace.uProjL Wstar)⟫_ℝ +
        P.α * ⟪H1ZeroMean.gradientL (LaxMilgramSpace.phiProj W),
          H1ZeroMean.gradientL (LaxMilgramSpace.phiProj Wstar)⟫_ℝ +
        P.b * ⟪DirichletH1.gradientL (LaxMilgramSpace.uProjL W),
          H1ZeroMean.valueL (LaxMilgramSpace.phiProj Wstar)⟫_ℝ +
        P.β * ⟪DirichletH1.gradientL (LaxMilgramSpace.thetaProjL W),
          H1ZeroMean.valueL (LaxMilgramSpace.phiProj Wstar)⟫_ℝ +
        (P.J + P.ξ) * ⟪H1ZeroMean.valueL (LaxMilgramSpace.phiProj W),
          H1ZeroMean.valueL (LaxMilgramSpace.phiProj Wstar)⟫_ℝ +
        K.cKappa * ⟪DirichletH1.gradientL (LaxMilgramSpace.thetaProjL W),
          DirichletH1.gradientL (LaxMilgramSpace.thetaProjL Wstar)⟫_ℝ +
        P.c * ⟪DirichletH1.valueL (LaxMilgramSpace.thetaProjL W),
          DirichletH1.valueL (LaxMilgramSpace.thetaProjL Wstar)⟫_ℝ +
        P.β * ⟪H1ZeroMean.gradientL (LaxMilgramSpace.phiProj W),
          DirichletH1.valueL (LaxMilgramSpace.thetaProjL Wstar)⟫_ℝ :=
  resolventBilinVal_congr P K _ _ _ _ _ _ _ _ (LaxMilgramSpace.phiGradL_eq W)
    (LaxMilgramSpace.phiValueL_eq W) (LaxMilgramSpace.phiGradL_eq Wstar)
    (LaxMilgramSpace.phiValueL_eq Wstar)

private lemma resolventQuad_diag {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : PorousMedium) (K : MemoryKernel) (ux u0 phix phi0 thx th0 : E)
    (hb : ⟪phix, u0⟫_ℝ = -⟪phi0, ux⟫_ℝ) (hβ : ⟪phix, th0⟫_ℝ = -⟪thx, phi0⟫_ℝ) :
    P.μ * ⟪ux, ux⟫_ℝ - P.b * ⟪phix, u0⟫_ℝ + P.ρ * ⟪u0, u0⟫_ℝ + P.α * ⟪phix, phix⟫_ℝ +
        P.b * ⟪ux, phi0⟫_ℝ + P.β * ⟪thx, phi0⟫_ℝ + (P.J + P.ξ) * ⟪phi0, phi0⟫_ℝ +
        K.cKappa * ⟪thx, thx⟫_ℝ + P.c * ⟪th0, th0⟫_ℝ + P.β * ⟪phix, th0⟫_ℝ =
      (P.μ * ‖ux‖ ^ 2 + P.ξ * ‖phi0‖ ^ 2 + 2 * P.b * ⟪phi0, ux⟫_ℝ) +
        P.ρ * ‖u0‖ ^ 2 + P.J * ‖phi0‖ ^ 2 + P.α * ‖phix‖ ^ 2 +
        K.cKappa * ‖thx‖ ^ 2 + P.c * ‖th0‖ ^ 2 := by
  rw [hb, hβ, real_inner_comm ux phi0, real_inner_self_eq_norm_sq ux,
    real_inner_self_eq_norm_sq u0, real_inner_self_eq_norm_sq phix,
    real_inner_self_eq_norm_sq phi0, real_inner_self_eq_norm_sq thx,
    real_inner_self_eq_norm_sq th0]
  ring

/-- Coercivity of `resolventBilinForm P K` on `LaxMilgramSpace` (`Lemma \ref{L3}`). -/
theorem resolventBilinForm_isCoercive (P : PorousMedium) (K : MemoryKernel) :
    IsCoercive (resolventBilinForm P K) := by
  let cPhi : ℝ := min P.J P.α
  let c₀ : ℝ := min P.mechLowerConst (min cPhi K.cKappa)
  have hc₀ : 0 < c₀ := lt_min P.mechLowerConst_pos (lt_min (lt_min P.hJ P.hα) K.cKappa_pos)
  refine ⟨c₀, hc₀, fun W ↦ ?_⟩
  let u := LaxMilgramSpace.uProjL W
  let φ := LaxMilgramSpace.phiProj W
  let θ := LaxMilgramSpace.thetaProjL W
  have hibp_b : ⟪H1ZeroMean.gradientL φ, DirichletH1.valueL u⟫_ℝ =
      -⟪H1ZeroMean.valueL φ, DirichletH1.gradientL u⟫_ℝ :=
    H1ZeroMean.inner_gradient_dirichlet_eq_neg φ u
  have hibp_β : ⟪H1ZeroMean.gradientL φ, DirichletH1.valueL θ⟫_ℝ =
      -⟪DirichletH1.gradientL θ, H1ZeroMean.valueL φ⟫_ℝ := by
    rw [H1ZeroMean.inner_gradient_dirichlet_eq_neg φ θ, real_inner_comm]
  have hdiag := (resolventBilinForm_apply P K W W).trans
    (resolventQuad_diag P K _ _ _ _ _ _ hibp_b hibp_β)
  have hmech := mechanical_energy_lower_bound P (DirichletH1.gradientL u) (H1ZeroMean.valueL φ)
  have hu_le : c₀ * ‖u‖ ^ 2 ≤
      P.mechLowerConst * (‖DirichletH1.gradientL u‖ ^ 2 + ‖H1ZeroMean.valueL φ‖ ^ 2) := by
    rw [DirichletH1.norm_sq_eq u]
    have h1 : c₀ * ‖DirichletH1.gradientL u‖ ^ 2 ≤
        P.mechLowerConst * ‖DirichletH1.gradientL u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    linarith [mul_nonneg P.mechLowerConst_pos.le (sq_nonneg ‖H1ZeroMean.valueL φ‖)]
  have hphi_le : c₀ * ‖φ‖ ^ 2 ≤
      P.J * ‖H1ZeroMean.valueL φ‖ ^ 2 + P.α * ‖H1ZeroMean.gradientL φ‖ ^ 2 := by
    rw [H1ZeroMean.norm_sq_eq φ]
    have hc1 : c₀ ≤ P.J := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hc2 : c₀ ≤ P.α := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith [mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖H1ZeroMean.valueL φ‖),
      mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖H1ZeroMean.gradientL φ‖)]
  have htheta_le : c₀ * ‖θ‖ ^ 2 ≤ K.cKappa * ‖DirichletH1.gradientL θ‖ ^ 2 := by
    rw [DirichletH1.norm_sq_eq θ]
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg _)
  have hW_sq : c₀ * ‖W‖ * ‖W‖ = c₀ * (‖u‖ ^ 2 + ‖φ‖ ^ 2 + ‖θ‖ ^ 2) := by
    have hsq : c₀ * ‖W‖ * ‖W‖ = c₀ * ‖W‖ ^ 2 := by ring
    rw [hsq, LaxMilgramSpace.norm_sq_eq W]
  rw [hdiag, hW_sq]
  linarith [mul_nonneg P.hρ.le (sq_nonneg ‖DirichletH1.valueL u‖),
    mul_nonneg P.hc.le (sq_nonneg ‖DirichletH1.valueL θ‖)]

/-- Continuous linear forcing functional $L \in \mathcal{W}^*$ on `LaxMilgramSpace` associated to
$F \in \mathcal{H}$ (`\eqref{16}`). -/
def resolventFunctional (P : PorousMedium) (K : MemoryKernel) (F : EnergySpace P K) :
    StrongDual ℝ LaxMilgramSpace :=
  let wV : DirichletH1 :=
    historyIntegralL K
      (WeightedHistory.weightedHistoryVolterraL DirichletH1 K.toIsWeightedHistoryKernel F.eta)
  P.ρ • (innerSL ℝ (DirichletH1.valueL F.u + F.v)).comp
      (DirichletH1.valueL.comp LaxMilgramSpace.uProjL) +
    P.J • (innerSL ℝ (H1ZeroMean.valueL F.phi + (F.psi : L2ZeroPi))).comp
      LaxMilgramSpace.phiValueL +
    P.β • (innerSL ℝ (H1ZeroMean.gradientL F.phi)).comp
      (DirichletH1.valueL.comp LaxMilgramSpace.thetaProjL) +
    P.c • (innerSL ℝ F.theta).comp (DirichletH1.valueL.comp LaxMilgramSpace.thetaProjL) -
    (innerSL ℝ (DirichletH1.gradientL wV)).comp
      (DirichletH1.gradientL.comp LaxMilgramSpace.thetaProjL)

private lemma resolventFuncVal_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : PorousMedium) (fu_v fphi_psi fphix fth wVx u0' : E) {phi01' phi02' : E} (th0' thx' : E)
    (h : phi01' = phi02') :
    resolventFuncVal P fu_v fphi_psi fphix fth wVx u0' phi01' th0' thx' =
      resolventFuncVal P fu_v fphi_psi fphix fth wVx u0' phi02' th0' thx' := by
  rw [h]

/-- Explicit evaluation formula for `resolventFunctional P K F` (`\eqref{16}`). -/
theorem resolventFunctional_apply (P : PorousMedium) (K : MemoryKernel)
    (F : EnergySpace P K) (Wstar : LaxMilgramSpace) :
    resolventFunctional P K F Wstar =
      P.ρ * ⟪DirichletH1.valueL F.u + F.v,
          DirichletH1.valueL (LaxMilgramSpace.uProjL Wstar)⟫_ℝ +
        P.J * ⟪H1ZeroMean.valueL F.phi + (F.psi : L2ZeroPi),
          H1ZeroMean.valueL (LaxMilgramSpace.phiProj Wstar)⟫_ℝ +
        P.β * ⟪H1ZeroMean.gradientL F.phi,
          DirichletH1.valueL (LaxMilgramSpace.thetaProjL Wstar)⟫_ℝ +
        P.c * ⟪F.theta, DirichletH1.valueL (LaxMilgramSpace.thetaProjL Wstar)⟫_ℝ -
        ⟪DirichletH1.gradientL (historyIntegralL K
            (WeightedHistory.weightedHistoryVolterraL DirichletH1
              K.toIsWeightedHistoryKernel F.eta)),
          DirichletH1.gradientL (LaxMilgramSpace.thetaProjL Wstar)⟫_ℝ :=
  resolventFuncVal_congr P _ _ _ _ _ _ _ _ (LaxMilgramSpace.phiValueL_eq Wstar)

private lemma resolventVal_mkU {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : PorousMedium) (K : MemoryKernel)
    (ux u0 phix phi0 thx th0 fu_v fphi_psi fphix fth wVx ux' u0' : E) :
    (resolventBilinVal P K ux u0 phix phi0 thx th0 ux' u0' 0 0 0 0 =
      resolventFuncVal P fu_v fphi_psi fphix fth wVx u0' 0 0 0) ↔
    (P.μ * ⟪ux, ux'⟫_ℝ - P.b * ⟪phix, u0'⟫_ℝ + P.ρ * ⟪u0, u0'⟫_ℝ = P.ρ * ⟪fu_v, u0'⟫_ℝ) := by
  simp only [resolventBilinVal, resolventFuncVal, inner_zero_right, mul_zero, add_zero, sub_zero]

private lemma resolventVal_mkPhi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : PorousMedium) (K : MemoryKernel)
    (ux u0 phix phi0 thx th0 fu_v fphi_psi fphix fth wVx phix' phi0' : E) :
    (resolventBilinVal P K ux u0 phix phi0 thx th0 0 0 phix' phi0' 0 0 =
      resolventFuncVal P fu_v fphi_psi fphix fth wVx 0 phi0' 0 0) ↔
    (P.α * ⟪phix, phix'⟫_ℝ + P.b * ⟪ux, phi0'⟫_ℝ + P.β * ⟪thx, phi0'⟫_ℝ +
      (P.J + P.ξ) * ⟪phi0, phi0'⟫_ℝ = P.J * ⟪fphi_psi, phi0'⟫_ℝ) := by
  simp only [resolventBilinVal, resolventFuncVal, inner_zero_right, mul_zero, zero_add, add_zero,
    sub_zero]

private lemma resolventVal_mkTheta {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : PorousMedium) (K : MemoryKernel)
    (ux u0 phix phi0 thx th0 fu_v fphi_psi fphix fth wVx thx' th0' : E) :
    (resolventBilinVal P K ux u0 phix phi0 thx th0 0 0 0 0 thx' th0' =
      resolventFuncVal P fu_v fphi_psi fphix fth wVx 0 0 th0' thx') ↔
    (K.cKappa * ⟪thx, thx'⟫_ℝ + P.c * ⟪th0, th0'⟫_ℝ + P.β * ⟪phix, th0'⟫_ℝ =
      P.β * ⟪fphix, th0'⟫_ℝ + P.c * ⟪fth, th0'⟫_ℝ - ⟪wVx, thx'⟫_ℝ) := by
  simp only [resolventBilinVal, resolventFuncVal, inner_zero_right, mul_zero, zero_add, add_zero,
    sub_zero]

private lemma resolvent_eq_mkU {P : PorousMedium} {K : MemoryKernel} {W : LaxMilgramSpace}
    {F : EnergySpace P K} {ustar : DirichletH1}
    (h : resolventBilinForm P K W (LaxMilgramSpace.mkU ustar) =
      resolventFunctional P K F (LaxMilgramSpace.mkU ustar)) :
    P.μ * ⟪DirichletH1.gradientL (LaxMilgramSpace.uProjL W), DirichletH1.gradientL ustar⟫_ℝ -
        P.b * ⟪H1ZeroMean.gradientL (LaxMilgramSpace.phiProj W), DirichletH1.valueL ustar⟫_ℝ +
        P.ρ * ⟪DirichletH1.valueL (LaxMilgramSpace.uProjL W), DirichletH1.valueL ustar⟫_ℝ =
      P.ρ * ⟪DirichletH1.valueL F.u + F.v, DirichletH1.valueL ustar⟫_ℝ := by
  have h1 : resolventBilinVal P K (DirichletH1.gradientL (LaxMilgramSpace.uProjL W))
      (DirichletH1.valueL (LaxMilgramSpace.uProjL W)) (LaxMilgramSpace.phiGradL W)
      (LaxMilgramSpace.phiValueL W) (DirichletH1.gradientL (LaxMilgramSpace.thetaProjL W))
      (DirichletH1.valueL (LaxMilgramSpace.thetaProjL W)) (DirichletH1.gradientL ustar)
      (DirichletH1.valueL ustar) (LaxMilgramSpace.phiGradL (LaxMilgramSpace.mkU ustar))
      (LaxMilgramSpace.phiValueL (LaxMilgramSpace.mkU ustar))
      (DirichletH1.gradientL 0) (DirichletH1.valueL 0) =
    resolventFuncVal P (DirichletH1.valueL F.u + F.v)
      (H1ZeroMean.valueL F.phi + (F.psi : L2ZeroPi)) (H1ZeroMean.gradientL F.phi) F.theta
      (DirichletH1.gradientL (historyIntegralL K
        (WeightedHistory.weightedHistoryVolterraL DirichletH1 K.toIsWeightedHistoryKernel F.eta)))
      (DirichletH1.valueL ustar) (LaxMilgramSpace.phiValueL (LaxMilgramSpace.mkU ustar))
      (DirichletH1.valueL 0) (DirichletH1.gradientL 0) := h
  rw [LaxMilgramSpace.phiGradL_mkU, LaxMilgramSpace.phiValueL_mkU, DirichletH1.gradientL.map_zero,
    DirichletH1.valueL.map_zero, LaxMilgramSpace.phiGradL_eq W] at h1
  exact (resolventVal_mkU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h1

private lemma resolventMkPhi_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : PorousMedium) (ux thx fphi_psi : E) {g1 g2 v1 v2 g1' g2' v1' v2' : E}
    (h1 : g1 = g2) (h2 : v1 = v2) (h3 : g1' = g2') (h4 : v1' = v2')
    (hp : P.α * ⟪g1, g1'⟫_ℝ + P.b * ⟪ux, v1'⟫_ℝ + P.β * ⟪thx, v1'⟫_ℝ +
      (P.J + P.ξ) * ⟪v1, v1'⟫_ℝ = P.J * ⟪fphi_psi, v1'⟫_ℝ) :
    P.α * ⟪g2, g2'⟫_ℝ + P.b * ⟪ux, v2'⟫_ℝ + P.β * ⟪thx, v2'⟫_ℝ + (P.J + P.ξ) * ⟪v2, v2'⟫_ℝ =
      P.J * ⟪fphi_psi, v2'⟫_ℝ := by
  rwa [← h1, ← h2, ← h3, ← h4]

private lemma resolvent_eq_mkPhi {P : PorousMedium} {K : MemoryKernel} {W : LaxMilgramSpace}
    {F : EnergySpace P K} {phistar : H1ZeroMean}
    (h : resolventBilinForm P K W (LaxMilgramSpace.mkPhi phistar) =
      resolventFunctional P K F (LaxMilgramSpace.mkPhi phistar)) :
    P.α * ⟪H1ZeroMean.gradientL (LaxMilgramSpace.phiProj W), H1ZeroMean.gradientL phistar⟫_ℝ +
        P.b * ⟪DirichletH1.gradientL (LaxMilgramSpace.uProjL W), H1ZeroMean.valueL phistar⟫_ℝ +
        P.β * ⟪DirichletH1.gradientL (LaxMilgramSpace.thetaProjL W), H1ZeroMean.valueL phistar⟫_ℝ +
        (P.J + P.ξ) * ⟪H1ZeroMean.valueL (LaxMilgramSpace.phiProj W),
          H1ZeroMean.valueL phistar⟫_ℝ =
      P.J * ⟪H1ZeroMean.valueL F.phi + (F.psi : L2ZeroPi), H1ZeroMean.valueL phistar⟫_ℝ := by
  have h1 : resolventBilinVal P K (DirichletH1.gradientL (LaxMilgramSpace.uProjL W))
      (DirichletH1.valueL (LaxMilgramSpace.uProjL W)) (LaxMilgramSpace.phiGradL W)
      (LaxMilgramSpace.phiValueL W) (DirichletH1.gradientL (LaxMilgramSpace.thetaProjL W))
      (DirichletH1.valueL (LaxMilgramSpace.thetaProjL W)) (DirichletH1.gradientL 0)
      (DirichletH1.valueL 0) (LaxMilgramSpace.phiGradL (LaxMilgramSpace.mkPhi phistar))
      (LaxMilgramSpace.phiValueL (LaxMilgramSpace.mkPhi phistar))
      (DirichletH1.gradientL 0) (DirichletH1.valueL 0) =
    resolventFuncVal P (DirichletH1.valueL F.u + F.v)
      (H1ZeroMean.valueL F.phi + (F.psi : L2ZeroPi)) (H1ZeroMean.gradientL F.phi) F.theta
      (DirichletH1.gradientL (historyIntegralL K
        (WeightedHistory.weightedHistoryVolterraL DirichletH1 K.toIsWeightedHistoryKernel F.eta)))
      (DirichletH1.valueL 0) (LaxMilgramSpace.phiValueL (LaxMilgramSpace.mkPhi phistar))
      (DirichletH1.valueL 0) (DirichletH1.gradientL 0) := h
  rw [DirichletH1.gradientL.map_zero, DirichletH1.valueL.map_zero] at h1
  exact resolventMkPhi_congr P _ _ _ (LaxMilgramSpace.phiGradL_eq W)
    (LaxMilgramSpace.phiValueL_eq W) (LaxMilgramSpace.phiGradL_mkPhi phistar)
    (LaxMilgramSpace.phiValueL_mkPhi phistar)
    ((resolventVal_mkPhi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h1)

private lemma resolvent_eq_mkTheta {P : PorousMedium} {K : MemoryKernel} {W : LaxMilgramSpace}
    {F : EnergySpace P K} {thstar : DirichletH1}
    (h : resolventBilinForm P K W (LaxMilgramSpace.mkTheta thstar) =
      resolventFunctional P K F (LaxMilgramSpace.mkTheta thstar)) :
    K.cKappa * ⟪DirichletH1.gradientL (LaxMilgramSpace.thetaProjL W),
          DirichletH1.gradientL thstar⟫_ℝ +
        P.c * ⟪DirichletH1.valueL (LaxMilgramSpace.thetaProjL W), DirichletH1.valueL thstar⟫_ℝ +
        P.β * ⟪H1ZeroMean.gradientL (LaxMilgramSpace.phiProj W), DirichletH1.valueL thstar⟫_ℝ =
      P.β * ⟪H1ZeroMean.gradientL F.phi, DirichletH1.valueL thstar⟫_ℝ +
        P.c * ⟪F.theta, DirichletH1.valueL thstar⟫_ℝ -
        ⟪DirichletH1.gradientL (historyIntegralL K
            (WeightedHistory.weightedHistoryVolterraL DirichletH1
              K.toIsWeightedHistoryKernel F.eta)),
          DirichletH1.gradientL thstar⟫_ℝ := by
  have h1 : resolventBilinVal P K (DirichletH1.gradientL (LaxMilgramSpace.uProjL W))
      (DirichletH1.valueL (LaxMilgramSpace.uProjL W)) (LaxMilgramSpace.phiGradL W)
      (LaxMilgramSpace.phiValueL W) (DirichletH1.gradientL (LaxMilgramSpace.thetaProjL W))
      (DirichletH1.valueL (LaxMilgramSpace.thetaProjL W)) (DirichletH1.gradientL 0)
      (DirichletH1.valueL 0) (LaxMilgramSpace.phiGradL (LaxMilgramSpace.mkTheta thstar))
      (LaxMilgramSpace.phiValueL (LaxMilgramSpace.mkTheta thstar))
      (DirichletH1.gradientL thstar) (DirichletH1.valueL thstar) =
    resolventFuncVal P (DirichletH1.valueL F.u + F.v)
      (H1ZeroMean.valueL F.phi + (F.psi : L2ZeroPi)) (H1ZeroMean.gradientL F.phi) F.theta
      (DirichletH1.gradientL (historyIntegralL K
        (WeightedHistory.weightedHistoryVolterraL DirichletH1 K.toIsWeightedHistoryKernel F.eta)))
      (DirichletH1.valueL 0) (LaxMilgramSpace.phiValueL (LaxMilgramSpace.mkTheta thstar))
      (DirichletH1.valueL thstar) (DirichletH1.gradientL thstar) := h
  rw [LaxMilgramSpace.phiGradL_mkTheta, LaxMilgramSpace.phiValueL_mkTheta,
    DirichletH1.gradientL.map_zero, DirichletH1.valueL.map_zero,
    LaxMilgramSpace.phiGradL_eq W] at h1
  exact (resolventVal_mkTheta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h1

private lemma inner_lincomb3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c₁ c₂ c₃ : ℝ) (x₁ x₂ x₃ y : E) :
    ⟪c₁ • x₁ + c₂ • x₂ + c₃ • x₃, y⟫_ℝ =
      c₁ * ⟪x₁, y⟫_ℝ + c₂ * ⟪x₂, y⟫_ℝ + c₃ * ⟪x₃, y⟫_ℝ := by
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]

private lemma inner_lincomb4_wp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c₁ c₂ c₃ c₄ : ℝ) (x₁ x₂ x₃ x₄ y : E) :
    ⟪c₁ • x₁ + c₂ • x₂ + c₃ • x₃ + c₄ • x₄, y⟫_ℝ =
      c₁ * ⟪x₁, y⟫_ℝ + c₂ * ⟪x₂, y⟫_ℝ + c₃ * ⟪x₃, y⟫_ℝ + c₄ * ⟪x₄, y⟫_ℝ := by
  rw [inner_add_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left]

private lemma inner_sub_smul_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) {x a b : E} (y : E) (h : x = a - b) :
    (-β) * ⟪x, y⟫_ℝ = -β * ⟪a, y⟫_ℝ + β * ⟪b, y⟫_ℝ := by
  rw [h, inner_sub_left]; ring

private lemma cancel_resolvent_v {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : PorousMedium) {v_part a_part u0 fu fv phix uxx gu : E}
    (hv : v_part = u0 - fu) (ha : a_part = -(P.μ / P.ρ) • uxx - (P.b / P.ρ) • phix)
    (huxx : uxx = -gu)
    (hgu : gu = (P.b / P.μ) • phix + (-P.ρ / P.μ) • u0 + (P.ρ / P.μ) • (fu + fv)) :
    v_part + a_part = fv := by
  subst hv ha huxx hgu; have hρ := P.hρ.ne'; have hμ := P.hμ.ne'
  rw [smul_neg, neg_smul, neg_neg, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  have hc1 : (P.μ / P.ρ) * (P.b / P.μ) = P.b / P.ρ := by field_simp [hρ, hμ]
  have hc2 : (P.μ / P.ρ) * (-P.ρ / P.μ) = -1 := by field_simp [hρ, hμ]
  have hc3 : (P.μ / P.ρ) * (P.ρ / P.μ) = 1 := by field_simp [hρ, hμ]
  rw [hc1, hc2, hc3, neg_one_smul, one_smul]; abel

private lemma cancel_resolvent_psi {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : PorousMedium) {psi_part a_part phi0 fphi fpsi ux thx phixx gphi : E}
    (hpsi : psi_part = phi0 - fphi)
    (ha : a_part = (-(P.α / P.J)) • phixx + (P.ξ / P.J) • phi0 +
      (P.b / P.J) • ux + (P.β / P.J) • thx)
    (hphixx : phixx = -gphi)
    (hgphi : gphi = (-P.b / P.α) • ux + (-P.β / P.α) • thx +
      (-(P.J + P.ξ) / P.α) • phi0 + (P.J / P.α) • (fphi + fpsi)) :
    psi_part + a_part = fpsi := by
  subst hpsi ha hphixx hgphi; have hJ := P.hJ.ne'; have hα := P.hα.ne'
  rw [smul_neg, neg_smul, neg_neg, smul_add, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul]
  have hc1 : (P.α / P.J) * (-P.b / P.α) = -(P.b / P.J) := by field_simp [hJ, hα]
  have hc2 : (P.α / P.J) * (-P.β / P.α) = -(P.β / P.J) := by field_simp [hJ, hα]
  have hc3 : (P.α / P.J) * (-(P.J + P.ξ) / P.α) = -1 - P.ξ / P.J := by field_simp [hJ, hα]; ring
  have hc4 : (P.α / P.J) * (P.J / P.α) = 1 := by field_simp [hJ, hα]
  rw [hc1, hc2, hc3, hc4, neg_smul, neg_smul, sub_smul, neg_one_smul, one_smul]; abel

private lemma cancel_resolvent_theta {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : PorousMedium) {a_part th0 ftheta psix wxx gw : E}
    (ha : a_part = (P.β / P.c) • psix - (1 / P.c) • wxx) (hwxx : wxx = -gw)
    (hgw : gw = (-P.β) • psix + P.c • ftheta + (-P.c) • th0) :
    th0 + a_part = ftheta := by
  subst ha hwxx hgw; have hc := P.hc.ne'
  rw [smul_neg, sub_neg_eq_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  have hc1 : (1 / P.c) * (-P.β) = -(P.β / P.c) := by field_simp [hc]
  have hc2 : (1 / P.c) * P.c = 1 := by field_simp [hc]
  have hc3 : (1 / P.c) * (-P.c) = -1 := by field_simp [hc]
  rw [hc1, hc2, hc3, neg_smul, one_smul, neg_one_smul]; abel

private lemma cancel_resolvent_eta {G : Type*} [AddCommGroup G] {a b c d f : G}
    (hb : b = -c - d) (hres : a - d = c + f) : a + b = f := by
  subst hb
  calc a + (-c - d) = (a - d) - c := by abel
    _ = (c + f) - c := by rw [hres]
    _ = f := by abel

/-- **Lemma `\ref{L3}` (resolvent surjectivity):** for every $F \in \mathcal{H}$, there exists
$U \in D(\mathcal{A})$ solving $(I + \mathcal{A}) U = F$. -/
theorem systemOperator_id_add_surjective (P : PorousMedium) (K : MemoryKernel) :
    Function.Surjective (fun U : (systemOperator P K).domain ↦
      (U : EnergySpace P K) + systemOperator P K U) := by
  intro F
  obtain ⟨Wsol, hvar⟩ : ∃ Wsol : LaxMilgramSpace, ∀ Wstar : LaxMilgramSpace,
      resolventBilinForm P K Wsol Wstar = resolventFunctional P K F Wstar :=
    ⟨(resolventBilinForm_isCoercive P K).solutionOfFunctional (resolventFunctional P K F),
      (resolventBilinForm_isCoercive P K).apply_solutionOfFunctional_eq _⟩
  let u : DirichletH1 := LaxMilgramSpace.uProjL Wsol
  let φ : H1ZeroMean := LaxMilgramSpace.phiProj Wsol
  let θ₁ : DirichletH1 := LaxMilgramSpace.thetaProjL Wsol
  -- Step 1: Elliptic regularity for `u` testing with `(u*, 0, 0)`.
  obtain ⟨gu, hgu_def⟩ : ∃ gu : L2ZeroPi, gu =
      (P.b / P.μ) • H1ZeroMean.gradientL φ + (-P.ρ / P.μ) • DirichletH1.valueL u +
        (P.ρ / P.μ) • (DirichletH1.valueL F.u + F.v) := ⟨_, rfl⟩
  have hweak_u : ∀ v ∈ w1p0Submodule volume domainZeroPi 2,
      ⟪W1p.gradient (DirichletH1.toW1pL u), W1p.gradient v⟫_ℝ = ⟪gu, W1p.value v⟫_ℝ := by
    intro v hv
    let ustar : DirichletH1 := ⟨⟨v, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hv⟩⟩
    have hv1 := resolvent_eq_mkU (hvar (LaxMilgramSpace.mkU ustar))
    have hgu_in : ⟪gu, DirichletH1.valueL ustar⟫_ℝ =
        (P.b / P.μ) * ⟪H1ZeroMean.gradientL φ, DirichletH1.valueL ustar⟫_ℝ +
          (-P.ρ / P.μ) * ⟪DirichletH1.valueL u, DirichletH1.valueL ustar⟫_ℝ +
          (P.ρ / P.μ) * ⟪DirichletH1.valueL F.u + F.v, DirichletH1.valueL ustar⟫_ℝ := by
      rw [hgu_def]; exact inner_lincomb3 _ _ _ _ _ _ _
    have hmu_ne : P.μ ≠ 0 := P.hμ.ne'
    have hgu_eq : ⟪DirichletH1.gradientL u, DirichletH1.gradientL ustar⟫_ℝ =
        ⟪gu, DirichletH1.valueL ustar⟫_ℝ := by
      rw [hgu_in]
      apply mul_left_cancel₀ hmu_ne
      calc
        P.μ * ⟪DirichletH1.gradientL u, DirichletH1.gradientL ustar⟫_ℝ =
            P.b * ⟪H1ZeroMean.gradientL φ, DirichletH1.valueL ustar⟫_ℝ -
              P.ρ * ⟪DirichletH1.valueL u, DirichletH1.valueL ustar⟫_ℝ +
              P.ρ * ⟪DirichletH1.valueL F.u + F.v, DirichletH1.valueL ustar⟫_ℝ := by linarith
        _ = P.μ * ((P.b / P.μ) * ⟪H1ZeroMean.gradientL φ, DirichletH1.valueL ustar⟫_ℝ +
              (-P.ρ / P.μ) * ⟪DirichletH1.valueL u, DirichletH1.valueL ustar⟫_ℝ +
              (P.ρ / P.μ) * ⟪DirichletH1.valueL F.u + F.v, DirichletH1.valueL ustar⟫_ℝ) := by
          field_simp [hmu_ne]; ring
    rw [DirichletH1.toW1pL_apply u, ← DirichletH1.gradientL_apply u]
    have hg_ustar : DirichletH1.gradientL ustar = W1p.gradient v := DirichletH1.gradientL_apply _
    have hv_ustar : DirichletH1.valueL ustar = W1p.value v := DirichletH1.valueL_apply _
    rwa [hg_ustar, hv_ustar] at hgu_eq
  obtain ⟨U₂, hU₂_low, hU₂_ae⟩ :=
    IntervalSobolev.exists_of_weak_dirichlet_Ioo Real.pi_pos (DirichletH1.toW1pL u) gu hweak_u
  have hU₂_xx : secondDerivL U₂ = -gu :=
    secondDerivL_eq_of_iteratedGradient_ae (hU₂_ae.trans (Lp.coeFn_neg gu).symm)
  -- Step 2: Neumann elliptic regularity for `φ` testing with `(0, φ*, 0)`.
  obtain ⟨gphi, hgphi_def⟩ : ∃ gphi : L2ZeroPi, gphi =
      (-P.b / P.α) • DirichletH1.gradientL u + (-P.β / P.α) • DirichletH1.gradientL θ₁ +
        (-(P.J + P.ξ) / P.α) • H1ZeroMean.valueL φ +
        (P.J / P.α) • (H1ZeroMean.valueL F.phi + (F.psi : L2ZeroPi)) := ⟨_, rfl⟩
  have hgphi_zm : gphi ∈ L2ZeroMean := by
    rw [hgphi_def, ← ClosedSubmodule.mem_toSubmodule_iff]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 (DirichletH1.gradient_mem_zeroMeanL2 u))
    · exact Submodule.smul_mem _ _
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 (DirichletH1.gradient_mem_zeroMeanL2 θ₁))
    · exact Submodule.smul_mem _ _
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 (H1ZeroMean.value_mem_zeroMeanL2 φ))
    · exact Submodule.smul_mem _ _ (Submodule.add_mem _
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 (H1ZeroMean.value_mem_zeroMeanL2 F.phi))
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 F.psi.2))
  have hweak_phi : ∀ ψ ∈ H1ZeroMean,
      ⟪W1p.gradient (H1ZeroMean.toW1pL φ), W1p.gradient ψ⟫_ℝ = ⟪gphi, W1p.value ψ⟫_ℝ := by
    intro ψ hψ
    let phistar : H1ZeroMean := ⟨ψ, hψ⟩
    have hv2 := resolvent_eq_mkPhi (hvar (LaxMilgramSpace.mkPhi phistar))
    have hgphi_in : ⟪gphi, H1ZeroMean.valueL phistar⟫_ℝ =
        (-P.b / P.α) * ⟪DirichletH1.gradientL u, H1ZeroMean.valueL phistar⟫_ℝ +
          (-P.β / P.α) * ⟪DirichletH1.gradientL θ₁, H1ZeroMean.valueL phistar⟫_ℝ +
          (-(P.J + P.ξ) / P.α) * ⟪H1ZeroMean.valueL φ, H1ZeroMean.valueL phistar⟫_ℝ +
          (P.J / P.α) * ⟪H1ZeroMean.valueL F.phi + (F.psi : L2ZeroPi),
            H1ZeroMean.valueL phistar⟫_ℝ := by
      rw [hgphi_def]; exact inner_lincomb4_wp _ _ _ _ _ _ _ _ _
    have hα_ne : P.α ≠ 0 := P.hα.ne'
    have hgphi_eq : ⟪H1ZeroMean.gradientL φ, H1ZeroMean.gradientL phistar⟫_ℝ =
        ⟪gphi, H1ZeroMean.valueL phistar⟫_ℝ := by
      rw [hgphi_in]
      apply mul_left_cancel₀ hα_ne
      calc
        P.α * ⟪H1ZeroMean.gradientL φ, H1ZeroMean.gradientL phistar⟫_ℝ =
            -P.b * ⟪DirichletH1.gradientL u, H1ZeroMean.valueL phistar⟫_ℝ -
              P.β * ⟪DirichletH1.gradientL θ₁, H1ZeroMean.valueL phistar⟫_ℝ -
              (P.J + P.ξ) * ⟪H1ZeroMean.valueL φ, H1ZeroMean.valueL phistar⟫_ℝ +
              P.J * ⟪H1ZeroMean.valueL F.phi + (F.psi : L2ZeroPi),
                H1ZeroMean.valueL phistar⟫_ℝ := by linarith
        _ = P.α * ((-P.b / P.α) * ⟪DirichletH1.gradientL u, H1ZeroMean.valueL phistar⟫_ℝ +
              (-P.β / P.α) * ⟪DirichletH1.gradientL θ₁, H1ZeroMean.valueL phistar⟫_ℝ +
              (-(P.J + P.ξ) / P.α) * ⟪H1ZeroMean.valueL φ, H1ZeroMean.valueL phistar⟫_ℝ +
              (P.J / P.α) * ⟪H1ZeroMean.valueL F.phi + (F.psi : L2ZeroPi),
                H1ZeroMean.valueL phistar⟫_ℝ) := by
          field_simp [hα_ne]; ring
    rw [H1ZeroMean.gradientL_apply φ, H1ZeroMean.gradientL_apply phistar,
      H1ZeroMean.valueL_apply phistar] at hgphi_eq
    exact (congrArg (fun x ↦ ⟪W1p.gradient x, W1p.gradient ψ⟫_ℝ)
      (H1ZeroMean.toW1pL_apply φ)).trans hgphi_eq
  obtain ⟨Φ₂, hΦ₂_low, hΦ₂_ae, hΦ₂_tr⟩ :=
    IntervalSobolev.exists_of_weak_neumann_Ioo Real.pi_pos (H1ZeroMean.toW1pL φ) hgphi_zm hweak_phi
  have hΦ₂_xx : secondDerivL Φ₂ = -gphi :=
    secondDerivL_eq_of_iteratedGradient_ae (hΦ₂_ae.trans (Lp.coeFn_neg gphi).symm)
  -- Step 3: Volterra resolvent for `η` and Dirichlet regularity for `w = historyIntegralL K η`.
  obtain ⟨η, hη_mem, hη_res, hη_int⟩ : ∃ η : HistorySpace K,
      ∃ hη : η ∈ (WeightedHistory.historyShiftOp DirichletH1 K.toIsWeightedHistoryKernel).domain,
        η - WeightedHistory.historyShiftOp DirichletH1 K.toIsWeightedHistoryKernel ⟨η, hη⟩ =
          WeightedHistory.weightedHistoryConstL DirichletH1 K.toIsWeightedHistoryKernel θ₁ +
            F.eta ∧
        WeightedHistory.weightedHistoryIntegralL DirichletH1 K.toIsWeightedHistoryKernel η =
          (∫ s in Ioi 0, K.κ s * (1 - Real.exp (-s))) • θ₁ +
            WeightedHistory.weightedHistoryIntegralL DirichletH1 K.toIsWeightedHistoryKernel
              (WeightedHistory.weightedHistoryVolterraL DirichletH1 K.toIsWeightedHistoryKernel
                F.eta) :=
    ⟨_, WeightedHistory.historyShiftOp_resolvent K.toIsWeightedHistoryKernel θ₁ F.eta⟩
  have hw_eq : historyIntegralL K η = K.cKappa • θ₁ + historyIntegralL K
      (WeightedHistory.weightedHistoryVolterraL DirichletH1 K.toIsWeightedHistoryKernel F.eta) := by
    rw [historyIntegralL_def, hη_int, ← K.cKappa_def, ← historyIntegralL_def]
  obtain ⟨ψ₁, hψ₁_w1p, hψ₁_grad, hψ₁_val⟩ : ∃ ψ₁ : H1ZeroMean,
      H1ZeroMean.toW1pL ψ₁ = H1ZeroMean.toW1pL φ - H1ZeroMean.toW1pL F.phi ∧
      H1ZeroMean.gradientL ψ₁ = H1ZeroMean.gradientL φ - H1ZeroMean.gradientL F.phi ∧
      (H1ZeroMean.valueZeroMeanL ψ₁ : L2ZeroPi) = H1ZeroMean.valueL φ - H1ZeroMean.valueL F.phi :=
    ⟨φ - F.phi, H1ZeroMean.toW1pL.map_sub φ F.phi, H1ZeroMean.gradientL.map_sub φ F.phi,
      (H1ZeroMean.coe_valueZeroMeanL _).trans (H1ZeroMean.valueL.map_sub φ F.phi)⟩
  have hψ₁_add : φ + -ψ₁ = F.phi := by
    apply H1ZeroMean.toW1pL_injective
    calc
      H1ZeroMean.toW1pL (φ + -ψ₁) = H1ZeroMean.toW1pL φ + -H1ZeroMean.toW1pL ψ₁ :=
        (H1ZeroMean.toW1pL.map_add φ (-ψ₁)).trans
          (congrArg (H1ZeroMean.toW1pL φ + ·) (H1ZeroMean.toW1pL.map_neg ψ₁))
      _ = H1ZeroMean.toW1pL φ + -(H1ZeroMean.toW1pL φ - H1ZeroMean.toW1pL F.phi) := by rw [hψ₁_w1p]
      _ = H1ZeroMean.toW1pL F.phi := by abel
  obtain ⟨gw, hgw_def⟩ : ∃ gw : L2ZeroPi, gw =
      (-P.β) • H1ZeroMean.gradientL ψ₁ + P.c • F.theta + (-P.c) • DirichletH1.valueL θ₁ := ⟨_, rfl⟩
  have hweak_w : ∀ v ∈ w1p0Submodule volume domainZeroPi 2,
      ⟪W1p.gradient (DirichletH1.toW1pL (historyIntegralL K η)), W1p.gradient v⟫_ℝ =
        ⟪gw, W1p.value v⟫_ℝ := by
    intro v hv
    let thstar : DirichletH1 := ⟨⟨v, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hv⟩⟩
    have hv3 := resolvent_eq_mkTheta (hvar (LaxMilgramSpace.mkTheta thstar))
    have hwx_in : ⟪DirichletH1.gradientL (historyIntegralL K η), DirichletH1.gradientL thstar⟫_ℝ =
        K.cKappa * ⟪DirichletH1.gradientL θ₁, DirichletH1.gradientL thstar⟫_ℝ +
          ⟪DirichletH1.gradientL (historyIntegralL K
              (WeightedHistory.weightedHistoryVolterraL DirichletH1
                K.toIsWeightedHistoryKernel F.eta)),
            DirichletH1.gradientL thstar⟫_ℝ := by
      rw [hw_eq, map_add, map_smul, inner_add_left, real_inner_smul_left]
    have hpsi_in := inner_sub_smul_left P.β (DirichletH1.valueL thstar) hψ₁_grad
    have hgw_in : ⟪gw, DirichletH1.valueL thstar⟫_ℝ =
        (-P.β) * ⟪H1ZeroMean.gradientL ψ₁, DirichletH1.valueL thstar⟫_ℝ +
          P.c * ⟪F.theta, DirichletH1.valueL thstar⟫_ℝ +
          (-P.c) * ⟪DirichletH1.valueL θ₁, DirichletH1.valueL thstar⟫_ℝ := by
      rw [hgw_def]; exact inner_lincomb3 _ _ _ _ _ _ _
    have hgw_eq : ⟪DirichletH1.gradientL (historyIntegralL K η), DirichletH1.gradientL thstar⟫_ℝ =
        ⟪gw, DirichletH1.valueL thstar⟫_ℝ := by linarith [hwx_in, hgw_in, hpsi_in, hv3]
    rw [DirichletH1.gradientL_apply (historyIntegralL K η), DirichletH1.gradientL_apply thstar,
      DirichletH1.valueL_apply thstar] at hgw_eq
    exact (congrArg (fun x ↦ ⟪W1p.gradient x, W1p.gradient v⟫_ℝ)
      (DirichletH1.toW1pL_apply (historyIntegralL K η))).trans hgw_eq
  obtain ⟨W₂, hW₂_low, hW₂_ae⟩ := IntervalSobolev.exists_of_weak_dirichlet_Ioo Real.pi_pos
    (DirichletH1.toW1pL (historyIntegralL K η)) gw hweak_w
  have hW₂_xx : secondDerivL W₂ = -gw :=
    secondDerivL_eq_of_iteratedGradient_ae (hW₂_ae.trans (Lp.coeFn_neg gw).symm)
  -- Step 4: Assemble `U ∈ D(A)` and verify `U + A U = F`.
  obtain ⟨v₁, hv₁_def⟩ : ∃ v₁ : DirichletH1, v₁ = u - F.u := ⟨_, rfl⟩
  have hv₁_val : DirichletH1.valueL v₁ = DirichletH1.valueL u - DirichletH1.valueL F.u :=
    (congrArg DirichletH1.valueL hv₁_def).trans (DirichletH1.valueL.map_sub u F.u)
  have hv₁_add : u + -v₁ = F.u := by rw [hv₁_def]; abel
  have hη_dom : η ∈ (historyShiftOp K).domain := by rwa [historyShiftOp_def]
  have hres : η - historyShiftOp K ⟨η, hη_dom⟩ = historyConstL K θ₁ + F.eta := by
    simpa only [historyShiftOp_def, historyConstL_def] using hη_res
  let U : EnergySpace P K :=
    ⟨u, DirichletH1.valueL v₁, φ, H1ZeroMean.valueZeroMeanL ψ₁, DirichletH1.valueL θ₁, η⟩
  have hU_mem : U ∈ (systemOperator P K).domain := mem_systemDomain_of_witnesses
    U₂ hU₂_low v₁ rfl Φ₂ hΦ₂_low hΦ₂_tr ψ₁ rfl θ₁ rfl hη_dom W₂ hW₂_low
  obtain ⟨hAu, hAv, hAphi, hApsi, hAtheta, hAeta⟩ := systemOperator_apply_of_witnesses
    U₂ hU₂_low v₁ rfl Φ₂ hΦ₂_low ψ₁ rfl θ₁ rfl hη_dom W₂ hW₂_low hU_mem
  refine ⟨⟨U, hU_mem⟩, EnergySpace.ext ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact (EnergySpace.u_add _ _).trans ((congrArg (u + ·) hAu).trans hv₁_add)
  · exact (EnergySpace.v_add _ _).trans (cancel_resolvent_v P hv₁_val hAv hU₂_xx hgu_def)
  · exact (EnergySpace.phi_add _ _).trans ((congrArg (φ + ·) hAphi).trans hψ₁_add)
  · exact Subtype.val_injective ((congrArg Subtype.val (EnergySpace.psi_add _ _)).trans
      ((L2ZeroMean.toL2L_apply _).symm.trans ((L2ZeroMean.toL2L.map_add _ _).trans
        (cancel_resolvent_psi P ((L2ZeroMean.toL2L_apply _).trans hψ₁_val)
          ((L2ZeroMean.toL2L_apply _).trans hApsi) hΦ₂_xx hgphi_def))))
  · exact (EnergySpace.theta_add _ _).trans (cancel_resolvent_theta P hAtheta hW₂_xx hgw_def)
  · exact (EnergySpace.eta_add _ _).trans (cancel_resolvent_eta hAeta hres)

/-- **Lemmas `\ref{L2}` and `\ref{L3}` combined:** `systemOperator P K` is maximal monotone on
`EnergySpace P K`. -/
theorem isMaximalMonotone_systemOperator (P : PorousMedium) (K : MemoryKernel) :
    LinearPMap.IsMaximalMonotone (systemOperator P K) :=
  (LinearPMap.isMaximalMonotone_iff (systemOperator P K)).mpr
    ⟨systemOperator_monotone P K, systemOperator_id_add_surjective P K⟩

/-- Automatic density of $D(\mathcal{A})$ in $\mathcal{H}$ (`EnergySpace P K`). -/
theorem dense_systemDomain (P : PorousMedium) (K : MemoryKernel) :
    Dense ((systemOperator P K).domain : Set (EnergySpace P K)) :=
  (isMaximalMonotone_systemOperator P K).dense_domain

/-! ### Section 2: Graph-Normed `OperatorDomain A` and Theorem `\ref{TH2}` -/

namespace OperatorDomain

section NormedStructure

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {A : H →ₗ.[ℝ] H}

/-- Injectivity of `OperatorDomain.elem`. -/
theorem elem_injective : Function.Injective (OperatorDomain.elem (A := A)) :=
  fun _ _ h ↦ OperatorDomain.ext h

instance instZero : Zero (OperatorDomain A) := ⟨⟨0⟩⟩
instance instAdd : Add (OperatorDomain A) := ⟨fun x y ↦ ⟨x.elem + y.elem⟩⟩
instance instNeg : Neg (OperatorDomain A) := ⟨fun x ↦ ⟨-x.elem⟩⟩
instance instSub : Sub (OperatorDomain A) := ⟨fun x y ↦ ⟨x.elem - y.elem⟩⟩
instance instSMulReal : SMul ℝ (OperatorDomain A) := ⟨fun r x ↦ ⟨r • x.elem⟩⟩
instance instSMulNat : SMul ℕ (OperatorDomain A) := ⟨fun n x ↦ ⟨n • x.elem⟩⟩
instance instSMulInt : SMul ℤ (OperatorDomain A) := ⟨fun n x ↦ ⟨n • x.elem⟩⟩

@[simp] theorem elem_zero : (0 : OperatorDomain A).elem = 0 := by rfl
@[simp] theorem elem_add (x y : OperatorDomain A) : (x + y).elem = x.elem + y.elem := by rfl
@[simp] theorem elem_neg (x : OperatorDomain A) : (-x).elem = -x.elem := by rfl
@[simp] theorem elem_sub (x y : OperatorDomain A) : (x - y).elem = x.elem - y.elem := by rfl
@[simp] theorem elem_smul (r : ℝ) (x : OperatorDomain A) : (r • x).elem = r • x.elem := by rfl

instance instAddCommGroup : AddCommGroup (OperatorDomain A) :=
  fast_instance% elem_injective.addCommGroup _ elem_zero elem_add elem_neg elem_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ (OperatorDomain A) :=
  fast_instance% elem_injective.module ℝ
    { toFun := elem, map_zero' := elem_zero, map_add' := elem_add } elem_smul

/-- Graph-embedding linear map sending $x \in D(A)$ to $(x, A x) \in H \times_{L^2} H$. -/
def toGraphLinear : OperatorDomain A →ₗ[ℝ] WithLp 2 (H × H) where
  toFun x := WithLp.toLp 2 ((x.elem : H), A x.elem)
  map_add' x y := WithLp.ofLp_injective 2 (Prod.ext rfl (A.map_add x.elem y.elem))
  map_smul' r x := WithLp.ofLp_injective 2 (Prod.ext rfl (A.map_smul r x.elem))

theorem toGraphLinear_injective : Function.Injective (toGraphLinear (A := A)) := fun _ _ h ↦
  OperatorDomain.ext (Subtype.ext (congrArg (fun p ↦ p.ofLp.1) h))

/-- Graph-normed additive commutative group structure on `OperatorDomain A`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (OperatorDomain A) :=
  NormedAddCommGroup.induced (OperatorDomain A) (WithLp 2 (H × H)) toGraphLinear
    toGraphLinear_injective

/-- Real normed vector space structure on `OperatorDomain A`. -/
instance instNormedSpace : NormedSpace ℝ (OperatorDomain A) :=
  NormedSpace.induced ℝ (OperatorDomain A) (WithLp 2 (H × H)) toGraphLinear

/-- Squared graph norm $\|x\|_{D(A)}^2 = \|x\|_H^2 + \|A x\|_H^2$. -/
theorem norm_sq_eq (x : OperatorDomain A) :
    ‖x‖ ^ 2 = ‖(x.elem : H)‖ ^ 2 + ‖A x.elem‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 (toGraphLinear x)

/-- Isometric graph embedding of `OperatorDomain A` into `WithLp 2 (H × H)`. -/
def toGraphL : OperatorDomain A →L[ℝ] WithLp 2 (H × H) :=
  toGraphLinear.mkContinuous 1 fun x ↦ by change ‖toGraphLinear x‖ ≤ 1 * ‖x‖; rw [one_mul]; rfl

theorem isometry_toGraphL : Isometry (toGraphL (A := A)) := fun _ _ ↦ rfl

/-- Continuous linear inclusion `OperatorDomain A →L[ℝ] H`. -/
def valL : OperatorDomain A →L[ℝ] H := (WithLp.fstL 2 ℝ H H).comp toGraphL
/-- Continuous linear evaluation `OperatorDomain A →L[ℝ] H` sending $x$ to $A x.\mathrm{elem}$. -/
def applyL : OperatorDomain A →L[ℝ] H := (WithLp.sndL 2 ℝ H H).comp toGraphL

@[simp] theorem valL_apply (x : OperatorDomain A) : valL x = (x.elem : H) := by rfl
@[simp] theorem applyL_apply (x : OperatorDomain A) : applyL x = A x.elem := by rfl

/-- Continuity into `OperatorDomain A` on a set `s` is equivalent to continuity of both
$t \mapsto (g(t) : H)$ and $t \mapsto A(g(t))$ in $H$. -/
theorem continuousOn_iff {α : Type*} [TopologicalSpace α] {g : α → OperatorDomain A} {s : Set α} :
    ContinuousOn g s ↔
      ContinuousOn (fun t ↦ ((g t).elem : H)) s ∧ ContinuousOn (fun t ↦ A (g t).elem) s := by
  refine ⟨fun hg ↦ ⟨valL.continuous.comp_continuousOn hg, applyL.continuous.comp_continuousOn hg⟩,
    fun ⟨hg1, hg2⟩ ↦ ?_⟩
  rw [(Isometry.isUniformInducing (isometry_toGraphL (A := A))).isInducing.continuousOn_iff]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous.comp_continuousOn
    (hg1.prodMk hg2)

/-- Whenever $A$ is a closed operator on a Banach space $H$, `OperatorDomain A` is complete in its
graph norm. -/
theorem completeSpace_of_isClosed [CompleteSpace H] (hA : A.IsClosed) :
    CompleteSpace (OperatorDomain A) := by
  refine (Isometry.isUniformInducing (isometry_toGraphL (A := A))).completeSpace
    (IsClosed.isComplete ?_)
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  have hrange : Set.range (toGraphL (A := A)) = e ⁻¹' (A.graph : Set (H × H)) := by
    ext p
    simp only [Set.mem_range, Set.mem_preimage, SetLike.mem_coe, LinearPMap.mem_graph_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ ⟨x.elem, rfl, rfl⟩,
      fun ⟨x, hx1, hx2⟩ ↦ ⟨⟨x⟩, WithLp.ofLp_injective 2 (Prod.ext hx1 hx2)⟩⟩
  rw [hrange]; exact hA.preimage e.continuous

end NormedStructure
end OperatorDomain

private theorem isClosed_of_neg_isClosed {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {A : H →ₗ.[ℝ] H} (hneg : (-A).IsClosed) : A.IsClosed := by
  rw [LinearPMap.IsClosed] at hneg ⊢
  have hgraph : (A.graph : Set (H × H)) =
      (fun p : H × H ↦ (p.1, -p.2)) ⁻¹' ((-A).graph : Set (H × H)) := by
    ext ⟨x, y⟩; change (x, y) ∈ A.graph ↔ (x, -y) ∈ (-A).graph
    rw [LinearPMap.mem_graph_iff, LinearPMap.mem_graph_iff]; constructor
    · rintro ⟨z, rfl, rfl⟩; exact ⟨z, rfl, LinearPMap.neg_apply A z⟩
    · rintro ⟨z, rfl, hz⟩; exact ⟨z, rfl, neg_inj.mp ((LinearPMap.neg_apply A z).symm.trans hz)⟩
  rw [hgraph]; exact hneg.preimage (continuous_fst.prodMk continuous_snd.neg)

/-- Every maximal monotone linear operator on a real Hilbert space is closed. -/
theorem isClosed_of_isMaximalMonotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ.[ℝ] H}
    (hA : LinearPMap.IsMaximalMonotone A) : A.IsClosed := by
  have hgen := hA.contractionSemigroup.toStronglyContinuousSemigroup.isClosed_generator
  rw [hA.contractionSemigroup_generator] at hgen; exact isClosed_of_neg_isClosed hgen

/-- Closedness of the porous thermoelastic operator $\mathcal{A}$ (`systemOperator P K`). -/
theorem isClosed_systemOperator (P : PorousMedium) (K : MemoryKernel) :
    (systemOperator P K).IsClosed :=
  isClosed_of_isMaximalMonotone (isMaximalMonotone_systemOperator P K)

/-- Graph-norm completeness of `OperatorDomain (systemOperator P K)`. -/
instance instCompleteSpaceOperatorDomainSystemOperator (P : PorousMedium) (K : MemoryKernel) :
    CompleteSpace (OperatorDomain (systemOperator P K)) :=
  OperatorDomain.completeSpace_of_isClosed (isClosed_systemOperator P K)

/-- **Theorem `\ref{TH2}` (Hille–Yosida / maximal-monotone generation on Hilbert spaces):**
for any maximal monotone linear operator $A$ on a real Hilbert space $H$ and any $u_0 \in D(A)$,
the contraction-semigroup orbit $u(t) = e^{-t A} u_0$ is the unique classical solution of
$u'(t) + A u(t) = 0$, $u(0) = u_0$ on $[0, \infty)$, satisfying
$u \in C^1([0, \infty); H) \cap C([0, \infty); D(A))$ (and hence on $(0, \infty)$ as well). -/
theorem hille_yosida_maximal_monotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ.[ℝ] H}
    (hA : LinearPMap.IsMaximalMonotone A) (u₀ : A.domain) :
    let u := fun t ↦ hA.contractionSemigroup.toStronglyContinuousSemigroup.realOperator t (u₀ : H)
    IsClassicalSolution (-A) (u₀ : H) u ∧ u 0 = (u₀ : H) ∧
      ContDiffOn ℝ 1 u (Ici 0) ∧ ContDiffOn ℝ 1 u (Ioi 0) ∧
      (∃ uDom : ℝ → OperatorDomain A, (∀ t : ℝ, ((uDom t).elem : H) = u t) ∧
        ContinuousOn uDom (Ici 0) ∧ ContinuousOn uDom (Ioi 0) ∧
        (∀ t ≥ 0, HasDerivWithinAt u (-A (uDom t).elem) (Ici 0) t) ∧
        (∀ t > 0, HasDerivAt u (-A (uDom t).elem) t)) ∧
      ∀ v : ℝ → H, IsClassicalSolution (-A) (u₀ : H) v → EqOn v u (Ici 0) := by
  intro u
  let S := hA.contractionSemigroup.toStronglyContinuousSemigroup
  have hu₀_S : (u₀ : H) ∈ S.domain := by
    rw [← S.generator_domain, hA.contractionSemigroup_generator, LinearPMap.neg_domain]; exact u₀.2
  have hu_mem : ∀ t : ℝ, u t ∈ A.domain := fun t ↦ by
    have hm : S.realOperator t (u₀ : H) ∈ S.generator.domain := by
      rw [S.generator_domain]; exact S.realOperator_mem_domain hu₀_S
    rwa [hA.contractionSemigroup_generator, LinearPMap.neg_domain] at hm
  let uDom : ℝ → OperatorDomain A := fun t ↦ ⟨⟨u t, hu_mem t⟩⟩
  have hgen_eq : ∀ (x : H) (hxS : x ∈ S.generator.domain) (hxA : x ∈ A.domain),
      S.generator ⟨x, hxS⟩ = -A ⟨x, hxA⟩ := fun x hxS hxA ↦ by
    have h1 : ∀ (B : H →ₗ.[ℝ] H) (hB : S.generator = B) (hx : x ∈ B.domain),
        S.generator ⟨x, hB ▸ hx⟩ = B ⟨x, hx⟩ := by rintro _ rfl _; rfl
    exact (h1 (-A) hA.contractionSemigroup_generator hxA).trans (LinearPMap.neg_apply A ⟨x, hxA⟩)
  have hAu_eq : ∀ t : ℝ, A (uDom t).elem = S.realOperator t (A u₀) := fun t ↦ by
    have hcomm := S.realOperator_generator_map (s := t) ⟨(u₀ : H), hu₀_S⟩
    rw [hgen_eq _ _ (hu_mem t), hgen_eq _ _ u₀.2, map_neg] at hcomm
    exact (neg_inj.mp hcomm).trans (congrArg (S.realOperator t) (congrArg A (Subtype.ext rfl)))
  have hu_class : IsClassicalSolution (-A) (u₀ : H) u :=
    hA.isClassicalSolution_contractionSemigroup u₀
  have hderiv_Ici : ∀ t ≥ 0, HasDerivWithinAt u (-A (uDom t).elem) (Ici 0) t := fun t ht ↦ by
    have hd := hu_class.hasDerivWithinAt ht; rwa [LinearPMap.neg_apply] at hd
  have hderiv_Ioi : ∀ t > 0, HasDerivAt u (-A (uDom t).elem) t := fun t ht ↦
    (hderiv_Ici t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have huDom_cont : ContinuousOn uDom (Ici 0) :=
    (OperatorDomain.continuousOn_iff).2 ⟨S.realOperator_continuousOn_Ici (u₀ : H),
      (S.realOperator_continuousOn_Ici (A u₀)).congr fun t _ ↦ hAu_eq t⟩
  have hu_c1 : ContDiffOn ℝ 1 u (Ici 0) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht ↦ (hderiv_Ici t ht).differentiableWithinAt,
      (S.realOperator_continuousOn_Ici (-A u₀)).congr fun t ht ↦ ?_⟩
    dsimp only; rw [(hderiv_Ici t ht).derivWithin (uniqueDiffOn_Ici 0 t ht), hAu_eq t,
      (S.realOperator t).map_neg]
  exact ⟨hu_class, hu_class.apply_zero, hu_c1, hu_c1.mono Ioi_subset_Ici_self,
    ⟨uDom, fun _ ↦ rfl, huDom_cont, huDom_cont.mono Ioi_subset_Ici_self, hderiv_Ici, hderiv_Ioi⟩,
    fun _ hv ↦ hA.isClassicalSolution_eqOn_contractionSemigroup hv⟩

/-! ### Section 3: Contraction Semigroup and Theorem `\ref{TH1}` (Well-Posedness) -/

/-- Contraction $C_0$-semigroup $S(t) = e^{-t \mathcal{A}}$ on `EnergySpace P K` (`Remark 3`). -/
def solutionSemigroup (P : PorousMedium) (K : MemoryKernel) :
    ContractionSemigroup (EnergySpace P K) :=
  (isMaximalMonotone_systemOperator P K).contractionSemigroup

/-- Infinitesimal generator of `solutionSemigroup P K` equals `-systemOperator P K`. -/
@[simp] theorem solutionSemigroup_generator (P : PorousMedium) (K : MemoryKernel) :
    (solutionSemigroup P K).toStronglyContinuousSemigroup.generator = -systemOperator P K :=
  (isMaximalMonotone_systemOperator P K).contractionSemigroup_generator

/-- Invariance of $D(\mathcal{A})$ under `solutionSemigroup P K` for all $t \in \mathbb{R}$. -/
theorem solutionSemigroup_mem_domain (P : PorousMedium) (K : MemoryKernel)
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) (t : ℝ) :
    (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀ ∈
      (systemOperator P K).domain := by
  let S := (solutionSemigroup P K).toStronglyContinuousSemigroup
  have hS0 : U₀ ∈ S.domain := by
    rw [← S.generator_domain, solutionSemigroup_generator, LinearPMap.neg_domain]; exact hU₀
  have hSt : S.realOperator t U₀ ∈ S.generator.domain := by
    rw [S.generator_domain]; exact S.realOperator_mem_domain hS0
  rwa [solutionSemigroup_generator, LinearPMap.neg_domain] at hSt

/-- Classical orbit element in `(systemOperator P K).domain` starting from `U₀` at time `t`. -/
def solutionDomainElem (P : PorousMedium) (K : MemoryKernel)
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) (t : ℝ) :
    (systemOperator P K).domain :=
  ⟨(solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀,
    solutionSemigroup_mem_domain P K hU₀ t⟩

@[simp] theorem coe_solutionDomainElem (P : PorousMedium) (K : MemoryKernel)
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) (t : ℝ) :
    (solutionDomainElem P K hU₀ t : EnergySpace P K) =
      (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀ := by rfl

/-- **Theorem `\ref{TH1}` (part 1) and Remark 3 — mild well-posedness:** for every initial state
$U_0 \in \mathcal{H}$, the orbit $t \mapsto S(t) U_0$ is the unique mild solution of
$U_t + \mathcal{A} U = 0$, $U(0) = U_0$ on $[0, \infty)$, with
$U \in C([0, \infty); \mathcal{H}) \cap C((0, \infty); \mathcal{H})$. -/
theorem well_posedness_mild (P : PorousMedium) (K : MemoryKernel) (U₀ : EnergySpace P K) :
    let U := fun t ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀
    IsMildSolution (-systemOperator P K) U₀ U ∧ ContinuousOn U (Ici 0) ∧ ContinuousOn U (Ioi 0) ∧
      ∀ V : ℝ → EnergySpace P K, IsMildSolution (-systemOperator P K) U₀ V → EqOn V U (Ici 0) := by
  intro U
  have hmild := (isMaximalMonotone_systemOperator P K).isMildSolution_contractionSemigroup U₀
  exact ⟨hmild, hmild.continuousOn, hmild.continuousOn.mono Ioi_subset_Ici_self,
    fun _ hV ↦ (isMaximalMonotone_systemOperator P K).isMildSolution_eqOn_contractionSemigroup hV⟩

/-- **Theorem `\ref{TH1}` (part 2) — classical well-posedness:** for every initial state
$U_0 \in D(\mathcal{A})$, the orbit $t \mapsto S(t) U_0$ is the unique classical solution of
$U_t + \mathcal{A} U = 0$, $U(0) = U_0$, lying in
$C([0, \infty); D(\mathcal{A})) \cap C^1([0, \infty); \mathcal{H})$ (and on $(0, \infty)$). -/
theorem well_posedness_classical (P : PorousMedium) (K : MemoryKernel)
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) :
    let U := fun t ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀
    let UDom : ℝ → OperatorDomain (systemOperator P K) := fun t ↦ ⟨solutionDomainElem P K hU₀ t⟩
    IsClassicalSolution (-systemOperator P K) U₀ U ∧ U 0 = U₀ ∧
      ContDiffOn ℝ 1 U (Ici 0) ∧ ContDiffOn ℝ 1 U (Ioi 0) ∧
      ContinuousOn UDom (Ici 0) ∧ ContinuousOn UDom (Ioi 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt U (-systemOperator P K (solutionDomainElem P K hU₀ t))
        (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt U (-systemOperator P K (solutionDomainElem P K hU₀ t)) t) ∧
      ∀ V : ℝ → EnergySpace P K, IsClassicalSolution (-systemOperator P K) U₀ V →
        EqOn V U (Ici 0) := by
  intro U UDom
  obtain ⟨hu_cl, hu0, hc1_Ici, hc1_Ioi,
      ⟨uDom, huDom_val, huDom_Ici, huDom_Ioi, hd_Ici, hd_Ioi⟩, huniq⟩ :=
    hille_yosida_maximal_monotone (isMaximalMonotone_systemOperator P K) ⟨U₀, hU₀⟩
  have hDom_eq : uDom = UDom := funext fun t ↦ OperatorDomain.ext (Subtype.ext (huDom_val t))
  rw [hDom_eq] at huDom_Ici huDom_Ioi hd_Ici hd_Ioi
  exact ⟨hu_cl, hu0, hc1_Ici, hc1_Ioi, huDom_Ici, huDom_Ioi, hd_Ici, hd_Ioi, huniq⟩

/-! ### Section 4: Primitive Identities, Trajectory Derivatives, and Energy Dissipation -/

/-- `zeroMeanPrimitiveL` inverts `DirichletH1.gradientZeroMeanL` on `DirichletH1`:
$\int_0^x w_y(y)\,dy = w(x)$ for every $w \in H_0^1(0, \pi)$. -/
@[simp] theorem zeroMeanPrimitiveL_gradientZeroMeanL (w : DirichletH1) :
    zeroMeanPrimitiveL (DirichletH1.gradientZeroMeanL w) = w :=
  DirichletH1.gradientL_injective ((gradientL_zeroMeanPrimitiveL _).trans
    (DirichletH1.coe_gradientZeroMeanL w))

/-- For $U \in D(\mathcal{A})$, the homogeneous Neumann trace $\phi_x(0) = \phi_x(\pi) = 0$ implies
$\int_0^x \phi_{yy}(y)\,dy = \phi_x(x)$ in $L^2(0, \pi)$. -/
theorem valueL_zeroMeanPrimitiveL_domPhixx (P : PorousMedium) (K : MemoryKernel)
    (U : (systemOperator P K).domain) :
    DirichletH1.valueL (zeroMeanPrimitiveL ⟨domPhixx P K U, domPhixx_mem_zeroMeanL2 P K U⟩) =
      H1ZeroMean.gradientL U.1.phi := by
  let dΦ : H1ZeroPi := Wkp.derivW1pL 0 Real.pi 2 (domPhi2 P K U)
  have hdΦ_mem : dΦ ∈ w1p0Submodule volume domainZeroPi 2 :=
    (W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) Real.pi_pos dΦ).2
      (domPhi2_trace P K U)
  let dΦ0 : DirichletH1 := ⟨⟨dΦ, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hdΦ_mem⟩⟩
  have heq : zeroMeanPrimitiveL ⟨domPhixx P K U, domPhixx_mem_zeroMeanL2 P K U⟩ = dΦ0 := by
    apply DirichletH1.gradientL_injective
    rw [gradientL_zeroMeanPrimitiveL, DirichletH1.gradientL_apply]
    change domPhixx P K U = W1p.gradient dΦ; rw [domPhixx_def, secondDerivL_apply]
  rw [heq, DirichletH1.valueL_apply]
  change W1p.value (Wkp.derivW1pL 0 Real.pi 2 (domPhi2 P K U)) = H1ZeroMean.gradientL U.1.phi
  rw [Wkp.value_derivW1pL, domPhi2_lowerOrder, H1ZeroMean.toW1pL_apply, H1ZeroMean.gradientL_apply]

private lemma valueL_zeroMeanPrimitiveL_lincomb4 (c₁ c₂ c₃ c₄ : ℝ) (z₁ z₂ z₃ z₄ : L2ZeroMean) :
    DirichletH1.valueL (zeroMeanPrimitiveL (c₁ • z₁ + c₂ • z₂ + c₃ • z₃ + c₄ • z₄)) =
      c₁ • DirichletH1.valueL (zeroMeanPrimitiveL z₁) +
        c₂ • DirichletH1.valueL (zeroMeanPrimitiveL z₂) +
        c₃ • DirichletH1.valueL (zeroMeanPrimitiveL z₃) +
        c₄ • DirichletH1.valueL (zeroMeanPrimitiveL z₄) := by
  let L : L2ZeroMean →L[ℝ] L2ZeroPi := DirichletH1.valueL.comp zeroMeanPrimitiveL
  change L (c₁ • z₁ + c₂ • z₂ + c₃ • z₃ + c₄ • z₄) = c₁ • L z₁ + c₂ • L z₂ + c₃ • L z₃ + c₄ • L z₄
  rw [L.map_add, L.map_add, L.map_add, L.map_smul, L.map_smul, L.map_smul, L.map_smul]

private lemma smul_lincomb4_congr {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c₁ c₂ c₃ c₄ : ℝ) {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : E}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) :
    c₁ • a₁ + c₂ • a₂ + c₃ • a₃ + c₄ • a₄ = c₁ • b₁ + c₂ • b₂ + c₃ • b₃ + c₄ • b₄ := by
  rw [h₁, h₂, h₃, h₄]

/-- Spatial primitive of `(systemOperator P K U).psi` on $D(\mathcal{A})$: integrating
$-(\alpha/J)\phi_{xx} + (\xi/J)\phi + (b/J)u_x + (\beta/J)\theta_x$ from $0$ to $x$ gives
$-(\alpha/J)\phi_x + (\xi/J)\int_0^x \phi + (b/J)u + (\beta/J)\theta$. -/
theorem valueL_zeroMeanPrimitiveL_systemOperator_psi (P : PorousMedium) (K : MemoryKernel)
    (U : (systemOperator P K).domain) :
    DirichletH1.valueL (zeroMeanPrimitiveL (systemOperator P K U).psi) =
      (-(P.α / P.J)) • H1ZeroMean.gradientL U.1.phi +
        (P.ξ / P.J) • DirichletH1.valueL (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL U.1.phi)) +
        (P.b / P.J) • DirichletH1.valueL U.1.u + (P.β / P.J) • U.1.theta := by
  let z1 : L2ZeroMean := ⟨domPhixx P K U, domPhixx_mem_zeroMeanL2 P K U⟩
  let z2 : L2ZeroMean := H1ZeroMean.valueZeroMeanL U.1.phi
  let z3 : L2ZeroMean := DirichletH1.gradientZeroMeanL U.1.u
  let z4 : L2ZeroMean := DirichletH1.gradientZeroMeanL (domTheta1 P K U)
  have hpsi : (systemOperator P K U).psi =
      (-(P.α / P.J)) • z1 + (P.ξ / P.J) • z2 + (P.b / P.J) • z3 + (P.β / P.J) • z4 := by
    apply Subtype.val_injective
    rw [← L2ZeroMean.toL2L_apply, ← L2ZeroMean.toL2L_apply, map_add, map_add, map_add, map_smul,
      map_smul, map_smul, map_smul, L2ZeroMean.toL2L_apply, systemOperator_psi_coe,
      L2ZeroMean.toL2L_apply z1, L2ZeroMean.toL2L_apply z2, L2ZeroMean.toL2L_apply z3,
      L2ZeroMean.toL2L_apply z4, H1ZeroMean.coe_valueZeroMeanL, DirichletH1.coe_gradientZeroMeanL,
      DirichletH1.coe_gradientZeroMeanL]
  have h1 := congrArg (fun z ↦ DirichletH1.valueL (zeroMeanPrimitiveL z)) hpsi
  have h2 := valueL_zeroMeanPrimitiveL_lincomb4 (-(P.α / P.J)) (P.ξ / P.J) (P.b / P.J)
    (P.β / P.J) z1 z2 z3 z4
  have hz1 : DirichletH1.valueL (zeroMeanPrimitiveL z1) = H1ZeroMean.gradientL U.1.phi :=
    valueL_zeroMeanPrimitiveL_domPhixx P K U
  have hz3 : DirichletH1.valueL (zeroMeanPrimitiveL z3) = DirichletH1.valueL U.1.u :=
    congrArg DirichletH1.valueL (zeroMeanPrimitiveL_gradientZeroMeanL U.1.u)
  have hz4 : DirichletH1.valueL (zeroMeanPrimitiveL z4) = U.1.theta :=
    (congrArg DirichletH1.valueL
      (zeroMeanPrimitiveL_gradientZeroMeanL (domTheta1 P K U))).trans (domTheta1_valueL P K U)
  exact h1.trans (h2.trans (smul_lincomb4_congr _ _ _ _ hz1 rfl hz3 hz4))

private lemma clm_hasDerivWithinAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {f' : E} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) (L : E →L[ℝ] F) :
    HasDerivWithinAt (fun τ ↦ L (f τ)) (L f') s t :=
  L.hasFDerivAt.comp_hasDerivWithinAt t hf

section TrajectoryDerivatives

variable (P : PorousMedium) (K : MemoryKernel)

/-- Classical Cauchy-problem derivative of the orbit $t \mapsto S(t) U_0$ within $[0, \infty)$. -/
theorem hasDerivWithinAt_solution
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀)
      (-systemOperator P K (solutionDomainElem P K hU₀ t)) (Ici 0) t :=
  (well_posedness_classical P K hU₀).2.2.2.2.2.2.1 t ht

/-- Two-sided derivative of the classical orbit $t \mapsto S(t) U_0$ at any $t > 0$. -/
theorem hasDerivAt_solution
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀)
      (-systemOperator P K (solutionDomainElem P K hU₀ t)) t :=
  (hasDerivWithinAt_solution P K hU₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Time derivative of $(U(t)).u$ in `DirichletH1` within $[0, \infty)$. -/
theorem hasDerivWithinAt_solution_u
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).u)
      (domV1 P K (solutionDomainElem P K hU₀ t)) (Ici 0) t := by
  have hd := clm_hasDerivWithinAt (hasDerivWithinAt_solution P K hU₀ ht) EnergySpace.uL
  simpa only [EnergySpace.uL_apply, EnergySpace.u_neg, systemOperator_u, neg_neg] using hd

/-- Time derivative of `DirichletH1.gradientL (U(t)).u` in $L^2(0, \pi)$ within $[0, \infty)$. -/
theorem hasDerivWithinAt_solution_u_gradientL
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ DirichletH1.gradientL
        ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).u)
      (DirichletH1.gradientL (domV1 P K (solutionDomainElem P K hU₀ t))) (Ici 0) t :=
  clm_hasDerivWithinAt (hasDerivWithinAt_solution_u P K hU₀ ht) DirichletH1.gradientL

/-- Time derivative of `DirichletH1.valueL (U(t)).u` in $L^2(0, \pi)$ equals $(U(t)).v$. -/
theorem hasDerivWithinAt_solution_u_valueL
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ DirichletH1.valueL
        ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).u)
      (((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).v) (Ici 0) t := by
  have hd := clm_hasDerivWithinAt (hasDerivWithinAt_solution_u P K hU₀ ht) DirichletH1.valueL
  simpa only [domV1_valueL, coe_solutionDomainElem] using hd

/-- Time derivative of $(U(t)).v$ in $L^2(0, \pi)$ within $[0, \infty)$. -/
theorem hasDerivWithinAt_solution_v
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).v)
      ((P.μ / P.ρ) • domUxx P K (solutionDomainElem P K hU₀ t) +
        (P.b / P.ρ) • H1ZeroMean.gradientL
          ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).phi)
      (Ici 0) t := by
  let Ut := solutionDomainElem P K hU₀ t
  have hd := clm_hasDerivWithinAt (hasDerivWithinAt_solution P K hU₀ ht) EnergySpace.vL
  have hval : EnergySpace.vL (-systemOperator P K Ut) = (P.μ / P.ρ) • domUxx P K Ut +
      (P.b / P.ρ) • H1ZeroMean.gradientL (Ut : EnergySpace P K).phi := by
    rw [EnergySpace.vL_apply, EnergySpace.v_neg, systemOperator_v]
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg, neg_smul]; abel
  rw [hval, coe_solutionDomainElem] at hd
  exact hd.congr (fun _ _ ↦ (EnergySpace.vL_apply _).symm) (EnergySpace.vL_apply _).symm

/-- Time derivative of $(U(t)).\mathrm{phi}$ in $H_*^1(0, \pi)$ within $[0, \infty)$. -/
theorem hasDerivWithinAt_solution_phi
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).phi)
      (domPsi1 P K (solutionDomainElem P K hU₀ t)) (Ici 0) t := by
  have hd := clm_hasDerivWithinAt (F := H1ZeroMean)
    (hasDerivWithinAt_solution P K hU₀ ht) (EnergySpace.phiL (P := P) (K := K))
  have hval : EnergySpace.phiL (-systemOperator P K (solutionDomainElem P K hU₀ t)) =
      domPsi1 P K (solutionDomainElem P K hU₀ t) := by
    rw [EnergySpace.phiL_apply, EnergySpace.phi_neg, systemOperator_phi]
    exact Subtype.ext (neg_neg _)
  rw [hval] at hd
  exact hd.congr (fun _ _ ↦ (EnergySpace.phiL_apply _).symm) (EnergySpace.phiL_apply _).symm

/-- Time derivative of `H1ZeroMean.valueZeroMeanL (U(t)).phi` in $L_*^2(0, \pi)$. -/
theorem hasDerivWithinAt_solution_phi_valueZeroMeanL
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ H1ZeroMean.valueZeroMeanL
        ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).phi)
      (((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).psi)
      (Ici 0) t := by
  have hd := clm_hasDerivWithinAt
    (hasDerivWithinAt_solution_phi P K hU₀ ht) H1ZeroMean.valueZeroMeanL
  rwa [domPsi1_valueZeroMeanL, coe_solutionDomainElem] at hd

/-- Time derivative of `H1ZeroMean.valueL (U(t)).phi` in $L^2(0, \pi)$. -/
theorem hasDerivWithinAt_solution_phi_valueL
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ H1ZeroMean.valueL
        ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).phi)
      ((((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).psi : L2ZeroPi))
      (Ici 0) t := by
  have hd := clm_hasDerivWithinAt (hasDerivWithinAt_solution_phi P K hU₀ ht) H1ZeroMean.valueL
  rwa [domPsi1_valueL, coe_solutionDomainElem] at hd

/-- Time derivative of `H1ZeroMean.gradientL (U(t)).phi` in $L^2(0, \pi)$ within $[0, \infty)$. -/
theorem hasDerivWithinAt_solution_phi_gradientL
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ H1ZeroMean.gradientL
        ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).phi)
      (H1ZeroMean.gradientL (domPsi1 P K (solutionDomainElem P K hU₀ t))) (Ici 0) t :=
  clm_hasDerivWithinAt (hasDerivWithinAt_solution_phi P K hU₀ ht) H1ZeroMean.gradientL

/-- Time derivative of `zeroMeanPrimitiveL (... (U(t)).phi)` in `DirichletH1`. -/
theorem hasDerivWithinAt_solution_primitive_phi
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL
        ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).phi))
      (zeroMeanPrimitiveL
        ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).psi) (Ici 0) t :=
  clm_hasDerivWithinAt (hasDerivWithinAt_solution_phi_valueZeroMeanL P K hU₀ ht) zeroMeanPrimitiveL

/-- Time derivative of the $L^2(0, \pi)$ value of `zeroMeanPrimitiveL` on `(U(t)).phi`. -/
theorem hasDerivWithinAt_solution_primitive_phi_valueL
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ DirichletH1.valueL (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL
        ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).phi)))
      (DirichletH1.valueL (zeroMeanPrimitiveL
        ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).psi)) (Ici 0) t :=
  clm_hasDerivWithinAt (hasDerivWithinAt_solution_primitive_phi P K hU₀ ht) DirichletH1.valueL

/-- Time derivative of $(U(t)).\mathrm{psi}$ in $L_*^2(0, \pi)$ within $[0, \infty)$. -/
theorem hasDerivWithinAt_solution_psi
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).psi)
      (-(systemOperator P K (solutionDomainElem P K hU₀ t)).psi) (Ici 0) t := by
  have hd := clm_hasDerivWithinAt (hasDerivWithinAt_solution P K hU₀ ht) EnergySpace.psiL
  simpa only [EnergySpace.psiL_apply, EnergySpace.psi_neg] using hd

/-- Time derivative of $((U(t)).\mathrm{psi} : L^2(0, \pi))$ within $[0, \infty)$. -/
theorem hasDerivWithinAt_solution_psi_coe
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ (((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).psi :
        L2ZeroPi))
      ((P.α / P.J) • domPhixx P K (solutionDomainElem P K hU₀ t) -
        (P.ξ / P.J) • H1ZeroMean.valueL
          ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).phi -
        (P.b / P.J) • DirichletH1.gradientL
          ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).u -
        (P.β / P.J) • DirichletH1.gradientL (domTheta1 P K (solutionDomainElem P K hU₀ t)))
      (Ici 0) t := by
  let Ut := solutionDomainElem P K hU₀ t
  have hd := clm_hasDerivWithinAt (hasDerivWithinAt_solution_psi P K hU₀ ht) L2ZeroMean.toL2L
  have hval : L2ZeroMean.toL2L (-(systemOperator P K Ut).psi) =
      (P.α / P.J) • domPhixx P K Ut - (P.ξ / P.J) • H1ZeroMean.valueL (Ut : EnergySpace P K).phi -
        (P.b / P.J) • DirichletH1.gradientL (Ut : EnergySpace P K).u -
        (P.β / P.J) • DirichletH1.gradientL (domTheta1 P K Ut) := by
    rw [map_neg, L2ZeroMean.toL2L_apply, systemOperator_psi_coe]
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg, neg_smul]; abel
  rw [hval, coe_solutionDomainElem] at hd
  simpa only [L2ZeroMean.toL2L_apply] using hd

/-- Time derivative of `zeroMeanPrimitiveL (U(t)).psi` in `DirichletH1` within $[0, \infty)$. -/
theorem hasDerivWithinAt_solution_primitive_psi
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ zeroMeanPrimitiveL
        ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).psi)
      (-zeroMeanPrimitiveL (systemOperator P K (solutionDomainElem P K hU₀ t)).psi) (Ici 0) t := by
  have hd := clm_hasDerivWithinAt (hasDerivWithinAt_solution_psi P K hU₀ ht) zeroMeanPrimitiveL
  rwa [map_neg] at hd

/-- Time derivative of `DirichletH1.valueL (zeroMeanPrimitiveL (U(t)).psi)` in $L^2(0, \pi)$
expanded explicitly via `valueL_zeroMeanPrimitiveL_systemOperator_psi` (`\eqref{24}`). -/
theorem hasDerivWithinAt_solution_primitive_psi_valueL
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ DirichletH1.valueL (zeroMeanPrimitiveL
        ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).psi))
      ((P.α / P.J) • H1ZeroMean.gradientL
          ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).phi -
        (P.ξ / P.J) • DirichletH1.valueL (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL
          ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).phi)) -
        (P.b / P.J) • DirichletH1.valueL
          ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).u -
        (P.β / P.J) •
          ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).theta)
      (Ici 0) t := by
  let Ut := solutionDomainElem P K hU₀ t
  have hd := clm_hasDerivWithinAt
    (hasDerivWithinAt_solution_primitive_psi P K hU₀ ht) DirichletH1.valueL
  have hval : DirichletH1.valueL (-zeroMeanPrimitiveL (systemOperator P K Ut).psi) =
      (P.α / P.J) • H1ZeroMean.gradientL (Ut : EnergySpace P K).phi -
        (P.ξ / P.J) • DirichletH1.valueL
          (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL (Ut : EnergySpace P K).phi)) -
        (P.b / P.J) • DirichletH1.valueL (Ut : EnergySpace P K).u -
        (P.β / P.J) • (Ut : EnergySpace P K).theta := by
    rw [map_neg, valueL_zeroMeanPrimitiveL_systemOperator_psi]
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg, neg_smul]; abel
  rw [coe_solutionDomainElem] at hval; rwa [hval] at hd

/-- Time derivative of $(U(t)).\mathrm{theta}$ in $L^2(0, \pi)$ within $[0, \infty)$. -/
theorem hasDerivWithinAt_solution_theta
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).theta)
      (-(P.β / P.c) • H1ZeroMean.gradientL (domPsi1 P K (solutionDomainElem P K hU₀ t)) +
        (1 / P.c) • domWxx P K (solutionDomainElem P K hU₀ t)) (Ici 0) t := by
  have hd := clm_hasDerivWithinAt (hasDerivWithinAt_solution P K hU₀ ht) EnergySpace.thetaL
  have hval : -(systemOperator P K (solutionDomainElem P K hU₀ t)).theta =
      -(P.β / P.c) • H1ZeroMean.gradientL (domPsi1 P K (solutionDomainElem P K hU₀ t)) +
        (1 / P.c) • domWxx P K (solutionDomainElem P K hU₀ t) := by
    rw [systemOperator_theta]; simp only [sub_eq_add_neg, neg_add_rev, neg_neg, neg_smul]; abel
  simpa only [EnergySpace.thetaL_apply, EnergySpace.theta_neg, hval] using hd

/-- Time derivative of $(U(t)).\mathrm{eta}$ in `HistorySpace K` within $[0, \infty)$. -/
theorem hasDerivWithinAt_solution_eta
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).eta)
      (historyConstL K (domTheta1 P K (solutionDomainElem P K hU₀ t)) +
        historyShiftOp K (domEta P K (solutionDomainElem P K hU₀ t))) (Ici 0) t := by
  have hd := clm_hasDerivWithinAt (hasDerivWithinAt_solution P K hU₀ ht) EnergySpace.etaL
  have hval : -(systemOperator P K (solutionDomainElem P K hU₀ t)).eta =
      historyConstL K (domTheta1 P K (solutionDomainElem P K hU₀ t)) +
        historyShiftOp K (domEta P K (solutionDomainElem P K hU₀ t)) := by
    rw [systemOperator_eta]; abel
  simpa only [EnergySpace.etaL_apply, EnergySpace.eta_neg, hval] using hd

/-- Time derivative of `historyIntegralL K (U(t)).eta` in `DirichletH1` within $[0, \infty)$. -/
theorem hasDerivWithinAt_solution_historyIntegral
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ historyIntegralL K
        ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).eta)
      (K.gZero • domTheta1 P K (solutionDomainElem P K hU₀ t) +
        ∫ s in Ioi 0, K.κ' s •
          (((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).eta s))
      (Ici 0) t := by
  have hd := clm_hasDerivWithinAt (hasDerivWithinAt_solution_eta P K hU₀ ht) (historyIntegralL K)
  rwa [map_add, historyIntegralL_historyConstL, historyIntegralL_historyShiftOp, domEta_coe,
    coe_solutionDomainElem] at hd

/-- Time derivative of `DirichletH1.valueL (historyIntegralL K (U(t)).eta)` in $L^2(0, \pi)$. -/
theorem hasDerivWithinAt_solution_historyIntegral_valueL
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ DirichletH1.valueL (historyIntegralL K
        ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).eta))
      (K.gZero • ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).theta +
        ∫ s in Ioi 0, K.κ' s • DirichletH1.valueL
          (((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).eta s))
      (Ici 0) t := by
  let ηt := ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).eta
  have hd := clm_hasDerivWithinAt
    (hasDerivWithinAt_solution_historyIntegral P K hU₀ ht) DirichletH1.valueL
  have hint := integrableOn_κ'_smul_of_mem_historyShiftOp K
    (domEta P K (solutionDomainElem P K hU₀ t))
  rw [domEta_coe, coe_solutionDomainElem] at hint
  have hcomm : DirichletH1.valueL (∫ s in Ioi 0, K.κ' s • ηt s) =
      ∫ s in Ioi 0, K.κ' s • DirichletH1.valueL (ηt s) :=
    (DirichletH1.valueL.integral_comp_comm hint).symm.trans
      (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ map_smul DirichletH1.valueL _ _)
  rwa [map_add, map_smul, domTheta1_valueL, coe_solutionDomainElem, hcomm] at hd

/-- Time derivative of `DirichletH1.gradientL (historyIntegralL K (U(t)).eta)` in $L^2(0, \pi)$. -/
theorem hasDerivWithinAt_solution_historyIntegral_gradientL
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ DirichletH1.gradientL (historyIntegralL K
        ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀).eta))
      (K.gZero • DirichletH1.gradientL (domTheta1 P K (solutionDomainElem P K hU₀ t)) +
        ∫ s in Ioi 0, K.κ' s • DirichletH1.gradientL
          (((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).eta s))
      (Ici 0) t := by
  let ηt := ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).eta
  have hd := clm_hasDerivWithinAt
    (hasDerivWithinAt_solution_historyIntegral P K hU₀ ht) DirichletH1.gradientL
  have hint := integrableOn_κ'_smul_of_mem_historyShiftOp K
    (domEta P K (solutionDomainElem P K hU₀ t))
  rw [domEta_coe, coe_solutionDomainElem] at hint
  have hcomm : DirichletH1.gradientL (∫ s in Ioi 0, K.κ' s • ηt s) =
      ∫ s in Ioi 0, K.κ' s • DirichletH1.gradientL (ηt s) :=
    (DirichletH1.gradientL.integral_comp_comm hint).symm.trans
      (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ map_smul DirichletH1.gradientL _ _)
  rwa [map_add, map_smul, hcomm] at hd

/-- **Lemma `\ref{e1}` (`\eqref{e1}`):** along any classical trajectory $U(t) = S(t) U_0$
($U_0 \in D(\mathcal{A})$), $\frac{d}{dt} E(U(t)) = \langle T \eta^t, \eta^t \rangle_{\mathcal{V}}$
within $[0, \infty)$ for all $t \ge 0$. -/
theorem hasDerivWithinAt_energy_solution
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ energy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀))
      ⟪historyShiftOp K (domEta P K (solutionDomainElem P K hU₀ t)),
        ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).eta⟫_ℝ
      (Ici 0) t := by
  have hd := ((hasDerivWithinAt_solution P K hU₀ ht).norm_sq).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (2 * ⟪(solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator
        t U₀, -systemOperator P K (solutionDomainElem P K hU₀ t)⟫_ℝ) =
      ⟪historyShiftOp K (domEta P K (solutionDomainElem P K hU₀ t)),
        ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).eta⟫_ℝ := by
    rw [inner_neg_right, real_inner_comm]
    have hsys := inner_systemOperator_self P K (solutionDomainElem P K hU₀ t)
    rw [coe_solutionDomainElem] at hsys; linarith
  rw [hval] at hd; exact hd.congr (fun _ _ ↦ energy_def _) (energy_def _)

/-- Two-sided derivative version of **Lemma `\ref{e1}`** at any $t > 0$. -/
theorem hasDerivAt_energy_solution
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun τ ↦ energy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀))
      ⟪historyShiftOp K (domEta P K (solutionDomainElem P K hU₀ t)),
        ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).eta⟫_ℝ t :=
  (hasDerivWithinAt_energy_solution P K hU₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- **Remark `\ref{e2}` (`\eqref{e2}`):** along any classical trajectory $U(t) = S(t) U_0$
($U_0 \in D(\mathcal{A})$),
$\frac{d}{dt} E(U(t)) = \frac{1}{2} \int_0^\infty \kappa'(s) \|\eta_x^t(s)\|_{L^2}^2\,ds \le 0$
within $[0, \infty)$ for all $t \ge 0$. -/
theorem hasDerivWithinAt_energy_dissipation
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ energy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀))
      ((1 / 2 : ℝ) * ∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL
        (((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).eta s)‖ ^ 2)
      (Ici 0) t ∧
    (1 / 2 : ℝ) * ∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL
      (((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).eta s)‖ ^ 2 ≤
        0 := by
  have hd := hasDerivWithinAt_energy_solution P K hU₀ ht
  have hle := inner_historyShiftOp_self_nonpos K (domEta P K (solutionDomainElem P K hU₀ t))
  have hint := inner_historyShiftOp_self K (domEta P K (solutionDomainElem P K hU₀ t))
  rw [domEta_coe, coe_solutionDomainElem] at hle hint
  rw [hint] at hd hle; exact ⟨hd, hle⟩

/-- Two-sided derivative version of **Remark `\ref{e2}`** at any $t > 0$. -/
theorem hasDerivAt_energy_dissipation
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun τ ↦ energy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀))
      ((1 / 2 : ℝ) * ∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL
        (((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀).eta s)‖ ^ 2) t :=
  ((hasDerivWithinAt_energy_dissipation P K hU₀ ht.le).1).hasDerivAt (Ici_mem_nhds ht)

/-- Nonincreasing energy `energy (S(t) U₀)` on $[0, \infty)$ for every mild or classical initial
datum $U_0 \in \mathcal{H}$ (`Remark \ref{e2}`). -/
theorem energy_antitoneOn (U₀ : EnergySpace P K) :
    AntitoneOn
      (fun t ↦ energy ((solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator t U₀))
      (Ici 0) := by
  intro s hs t _ hst
  let S := (solutionSemigroup P K).toStronglyContinuousSemigroup
  have hadd : S.realOperator t U₀ = S.realOperator (t - s) (S.realOperator s U₀) := by
    rw [← S.realOperator_add_apply (t - s) s (sub_nonneg.2 hst) hs, sub_add_cancel]
  have hnorm : ‖S.realOperator t U₀‖ ≤ ‖S.realOperator s U₀‖ := by
    rw [hadd]
    calc ‖S.realOperator (t - s) (S.realOperator s U₀)‖ ≤
          ‖S.realOperator (t - s)‖ * ‖S.realOperator s U₀‖ := (S.realOperator _).le_opNorm _
      _ ≤ 1 * ‖S.realOperator s U₀‖ :=
          mul_le_mul_of_nonneg_right ((solutionSemigroup P K).contracting_real (t - s))
            (norm_nonneg _)
      _ = ‖S.realOperator s U₀‖ := one_mul _
  dsimp only; rw [energy_def, energy_def]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)

end TrajectoryDerivatives

end Papers.arxiv_2307_04697

end

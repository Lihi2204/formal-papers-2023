module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Nicks, Robert Allen, Stephen
   Coombes, "Insights into oscillator network dynamics using a phase-isostable framework",
   arXiv:2310.02725v1, https://arxiv.org/abs/2310.02725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02725.Defs
public import PaperLib.Dynamics.PhaseReduction.Isochrons
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Phase-Isostable Network Reduction Foundations

Foundational phase-isostable network reduction theorems for Nicks, Allen, and Coombes,
*Insights into oscillator network dynamics using a phase-isostable framework*
(`arXiv:2310.02725v1`), stated on the shared network and interaction carriers in
`Papers.«arxiv-2310.02725».Defs` and upstream `PaperLib.Dynamics.PhaseReduction`:

1. **Exact phase-isostable network reduction and constructive Wilson isostable coordinate**:
   exact chain-rule reduction `phaseIsoNetworkExact` for `coupledNetworkRHS` via
   `HasDerivAt.phase_of_perturbed_gradient`, together with the constructive isostable limit
   `isostableLimit`, flow equivariance `isostableLimit_flow_shift`, and uncoupled exponential
   decay derivative `hasDerivAt_isostable_flow`.
2. **Bilinear conservation and off-cycle PRC/IRC adjoint equations**: pointwise and global
   bilinear conservation for the linearized/adjoint PRC pair $(v, Z)$ and the Floquet/iIRC pair
   $(g^{(1)}, I^{(0)})$, plus Fréchet-calculus derivations of the off-cycle PRC adjoint equation
   (`hasDerivAt_offCyclePRC`) and off-cycle IRC adjoint equation (`hasDerivAt_offCycleIRC`) from
   local phase and isostable invariance identities and Hessian symmetry.
3. **Rotating-frame first-order period averaging and higher-order interaction counting**:
   period-averaging theorems `periodAverage_unaveragedPhaseRHS` and
   `periodAverage_unaveragedIsoRHS` bridging `unaveragedPhaseRHS` and `unaveragedIsoRHS` to
   `averagedPhaseRHS` and `averagedIsoRHS`, and the exact monomial index set
   `interactionMonomialIndices` proving that the $O(\varepsilon^m)$ truncation of the
   phase-isostable network equations contains $m(m + 1)$ interaction functions.
4. **Planar witness**: a non-vacuous Stuart–Landau-type unit-circle witness
   `planarWitness_exists` on `EuclideanSpace ℝ (Fin 2)` realizing explicit non-constant averaged
   interaction functions $H_1, \ldots, H_6$.

## Main declarations

- `Papers.«arxiv-2310.02725».phaseIsoNetworkExact`: exact chain-rule phase-isostable reduction of
  `coupledNetworkRHS`.
- `Papers.«arxiv-2310.02725».isostableLimit`,
  `Papers.«arxiv-2310.02725».isostableLimit_flow_shift`,
  `Papers.«arxiv-2310.02725».hasDerivAt_isostable_flow`: constructive Wilson isostable limit, flow
  equivariance, and exponential decay law $\dot{\psi} = \kappa \psi$.
- `Papers.«arxiv-2310.02725».hasDerivAt_dotProduct_adjoint_zero`,
  `Papers.«arxiv-2310.02725».dotProduct_adjoint_eq_const`,
  `Papers.«arxiv-2310.02725».hasDerivAt_dotProduct_floquet_zero`,
  `Papers.«arxiv-2310.02725».dotProduct_floquet_eq_const`,
  `Papers.«arxiv-2310.02725».hasDerivAt_offCyclePRC`,
  `Papers.«arxiv-2310.02725».hasDerivAt_offCycleIRC`:
  on-cycle bilinear conservation laws and off-cycle PRC/IRC adjoint ODEs.
- `Papers.«arxiv-2310.02725».periodAverage_unaveragedPhaseRHS`,
  `Papers.«arxiv-2310.02725».periodAverage_unaveragedIsoRHS`:
  first-order rotating-frame period averaging for the phase and isostable equations.
- `Papers.«arxiv-2310.02725».interactionMonomialIndices`,
  `Papers.«arxiv-2310.02725».mem_interactionMonomialIndices`,
  `Papers.«arxiv-2310.02725».card_interactionMonomialIndices`:
  index set and cardinality $m(m + 1)$ of interaction functions retained to $O(\varepsilon^m)$.
- `Papers.«arxiv-2310.02725».planarWitness_exists`: non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Corresponds to `PINetworks.tex` (`arXiv:2310.02725v1`):
- `\label{sec:background}`, `\label{sec:backgroundiso}`:
  - `\label{eq:isostablesWilson}`: `isostableLimit`, `isostableLimit_flow_shift`,
    `hasDerivAt_isostable_flow`.
  - `\label{eqs:pinetwork}` (`\label{eq:phaseiso}`, `\label{eq:phaseiso2}`):
    `phaseIsoNetworkExact`.
  - `\label{eq:PRCadjoint}`, `\label{eq:eigODE}`, `\label{eq:PRCODE}`, `\label{eq:IRCODE}`:
    `hasDerivAt_dotProduct_adjoint_zero`, `dotProduct_adjoint_eq_const`,
    `hasDerivAt_dotProduct_floquet_zero`, `dotProduct_floquet_eq_const`.
  - Line 220 ("to $O(\epsilon^m)$ there are $m(m+1)$ interaction functions"):
    `interactionMonomialIndices`, `mem_interactionMonomialIndices`,
    `card_interactionMonomialIndices`, `card_interactionMonomialIndices_one`,
    `card_interactionMonomialIndices_two`, `card_interactionMonomialIndices_three`.
  - `\label{eqs:pinetwork1}`, `\label{eqs:piaveraged}`, `\label{eq:Hk}`:
    `periodAverage_unaveragedPhaseRHS`, `periodAverage_unaveragedIsoRHS`, `planarWitness_exists`.
- `\label{sec:AppendixA}` (`\label{eq:Zadjoint}`, `\label{eq:Iadjoint}`):
  `hasDerivAt_offCyclePRC`, `hasDerivAt_offCycleIRC`.
-/

@[expose] public section

namespace Papers.arxiv_2310_02725

open Dynamics Filter MeasureTheory
open scoped Topology RealInnerProductSpace Matrix BigOperators

/-! ### Exact phase-isostable network reduction -/

section CoupledNetworkExact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact phase-isostable network reduction: if oscillator $i$ satisfies the coupled network ODE
$\dot{x}_i = F(x_i) + \varepsilon \sum_j w_{ij} G(x_i, x_j)$ at time $t$, while the phase map
$\theta$ has gradient $g_\theta$ at $x_i(t)$ with $\langle g_\theta, F(x_i(t)) \rangle = \omega$
and the isostable map $\psi$ has gradient $g_\psi$ at $x_i(t)$ with
$\langle g_\psi, F(x_i(t)) \rangle = \kappa \psi(x_i(t))$, then $\theta \circ x_i$ and
$\psi \circ x_i$ satisfy the exact phase-isostable network equations at $t$. -/
theorem phaseIsoNetworkExact [CompleteSpace E] {N : ℕ}
    {F : E → E} {G : E → E → E} {ε ω κ t : ℝ} {w : Fin N → Fin N → ℝ}
    {x : Fin N → ℝ → E} {i : Fin N} {θ ψ : E → ℝ} {gθ gψ : E}
    (hx : HasDerivAt (x i) (coupledNetworkRHS F G ε w (fun j ↦ x j t) i) t)
    (hθ : HasGradientAt θ gθ (x i t)) (hω : ⟪gθ, F (x i t)⟫ = ω)
    (hψ : HasGradientAt ψ gψ (x i t)) (hκ : ⟪gψ, F (x i t)⟫ = κ * ψ (x i t)) :
    HasDerivAt (fun s ↦ θ (x i s))
      (ω + ε * ∑ j : Fin N, w i j * ⟪gθ, G (x i t) (x j t)⟫) t ∧
    HasDerivAt (fun s ↦ ψ (x i s))
      (κ * ψ (x i t) + ε * ∑ j : Fin N, w i j * ⟪gψ, G (x i t) (x j t)⟫) t := by
  let P : E → ℝ → E := fun y s ↦ ε • ∑ j : Fin N, w i j • G y (x j s)
  have hxP : HasDerivAt (x i) (F (x i t) + P (x i t) t) t := by rwa [coupledNetworkRHS_def] at hx
  have hinner (g : E) : ⟪g, P (x i t) t⟫ =
      ε * ∑ j : Fin N, w i j * ⟪g, G (x i t) (x j t)⟫ := by
    dsimp only [P]
    rw [inner_smul_right, inner_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ inner_smul_right _ _ _
  exact ⟨by simpa only [hinner gθ] using hxP.phase_of_perturbed_gradient hθ hω,
    by simpa only [hinner gψ] using hxP.phase_of_perturbed_gradient hψ hκ⟩

end CoupledNetworkExact

/-! ### Constructive Wilson isostable limit and flow equivariance -/

section ConstructiveIsostable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Constructive Wilson isostable limit
$\lim_{k \to \infty} \langle w, \phi(t_k, x) - x_0^\gamma \rangle e^{-\kappa t_k}$
associated to a left Floquet eigenvector $w$, reference basepoint $x_0^\gamma$ on the limit cycle,
Floquet exponent $\kappa$, flow $\phi$, and isochron transversal time sequence $t_k$. -/
noncomputable def isostableLimit (φ : ℝ → E → E) (w x₀ : E) (κ : ℝ)
    (tSeq : ℕ → ℝ) (x : E) : ℝ :=
  limUnder atTop (fun k ↦ ⟪w, φ (tSeq k) x - x₀⟫ * Real.exp (-κ * tSeq k))

theorem isostableLimit_def (φ : ℝ → E → E) (w x₀ : E) (κ : ℝ) (tSeq : ℕ → ℝ) (x : E) :
    isostableLimit φ w x₀ κ tSeq x =
      limUnder atTop (fun k ↦ ⟪w, φ (tSeq k) x - x₀⟫ * Real.exp (-κ * tSeq k)) :=
  rfl

/-- Flow equivariance of the constructive isostable limit: if the sequence of limit terms for $x$
at return times $t_k$ converges to $L$, and the flow satisfies
$\phi(s + t, x) = \phi(s, \phi(t, x))$ for all $s$, then evaluating the limit at $\phi(t, x)$
along the shifted sequence $k \mapsto t_k - t$ multiplies the limit by $e^{\kappa t}$. -/
theorem isostableLimit_flow_shift {φ : ℝ → E → E} {w x₀ : E} {κ t L : ℝ}
    {tSeq : ℕ → ℝ} {x : E}
    (hflow : ∀ s, φ (s + t) x = φ s (φ t x))
    (hlim : Tendsto (fun k ↦ ⟪w, φ (tSeq k) x - x₀⟫ * Real.exp (-κ * tSeq k)) atTop (𝓝 L)) :
    isostableLimit φ w x₀ κ (fun k ↦ tSeq k - t) (φ t x) = Real.exp (κ * t) * L := by
  have hterm :
      (fun k ↦ ⟪w, φ (tSeq k - t) (φ t x) - x₀⟫ * Real.exp (-κ * (tSeq k - t))) =
      fun k ↦ Real.exp (κ * t) * (⟪w, φ (tSeq k) x - x₀⟫ * Real.exp (-κ * tSeq k)) := by
    funext k
    have hphi : φ (tSeq k - t) (φ t x) = φ (tSeq k) x := by
      rw [← hflow (tSeq k - t), sub_add_cancel]
    have hexp : Real.exp (-κ * (tSeq k - t)) = Real.exp (κ * t) * Real.exp (-κ * tSeq k) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hphi, hexp]
    ring
  rw [isostableLimit_def, hterm]
  exact (hlim.const_mul (Real.exp (κ * t))).limUnder_eq

end ConstructiveIsostable

/-- Under the exponential flow equivariance law $\psi(\phi(t, x)) = e^{\kappa t} \psi(x)$, an
isostable coordinate satisfies the uncoupled linear decay ODE
$\frac{\mathrm{d}}{\mathrm{d}t} \psi(\phi(t, x)) = \kappa \psi(\phi(t, x))$ for every $t$. -/
theorem hasDerivAt_isostable_flow {E : Type*} {φ : ℝ → E → E} {ψ : E → ℝ} {κ : ℝ} {x : E}
    (heq : ∀ t, ψ (φ t x) = Real.exp (κ * t) * ψ x) (t : ℝ) :
    HasDerivAt (fun s ↦ ψ (φ s x)) (κ * ψ (φ t x)) t := by
  rw [show (fun s ↦ ψ (φ s x)) = fun s ↦ Real.exp (κ * s) * ψ x from funext heq, heq t]
  have h1 : HasDerivAt (fun s ↦ κ * s) κ t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul κ
  exact ((h1.exp).mul_const (ψ x)).congr_deriv (by ring)

/-! ### Bilinear conservation and off-cycle PRC/IRC adjoint equations -/

section AdjointEquations

private lemma hasDerivAt_dotProduct {n : ℕ} {u v : ℝ → Fin n → ℝ} {u' v' : Fin n → ℝ} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s ↦ u s i) (u' i) t)
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (v' i) t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ v s) (u' ⬝ᵥ v t + u t ⬝ᵥ v') t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin n, u s i * v s i)
      (∑ i : Fin n, (u' i * v t i + u t i * v' i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hu i).mul (hv i)
  simpa only [dotProduct, Finset.sum_add_distrib] using hsum

/-- Pointwise bilinear conservation for the linearized variational equation $\dot{v} = J(t) v$
and the PRC adjoint equation $\dot{Z} = -J(t)^T Z$: the dot product $Z(t) \cdot v(t)$ has zero
derivative at $t$. -/
theorem hasDerivAt_dotProduct_adjoint_zero {n : ℕ}
    {J : ℝ → Matrix (Fin n) (Fin n) ℝ} {v Z : ℝ → Fin n → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) ((J t *ᵥ v t) i) t)
    (hZ : ∀ i, HasDerivAt (fun s ↦ Z s i) ((-(J t)ᵀ *ᵥ Z t) i) t) :
    HasDerivAt (fun s ↦ Z s ⬝ᵥ v s) 0 t := by
  refine (hasDerivAt_dotProduct hZ hv).congr_deriv ?_
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.neg_mulVec, neg_dotProduct,
    neg_add_cancel]

/-- Global bilinear conservation for the linearized/adjoint PRC pair on $\mathbb{R}$: if
$\dot{v} = J v$ and $\dot{Z} = -J^T Z$ everywhere on $\mathbb{R}$, then
$Z(t) \cdot v(t) = Z(0) \cdot v(0)$ for all $t \in \mathbb{R}$. -/
theorem dotProduct_adjoint_eq_const {n : ℕ}
    {J : ℝ → Matrix (Fin n) (Fin n) ℝ} {v Z : ℝ → Fin n → ℝ}
    (hv : ∀ t i, HasDerivAt (fun s ↦ v s i) ((J t *ᵥ v t) i) t)
    (hZ : ∀ t i, HasDerivAt (fun s ↦ Z s i) ((-(J t)ᵀ *ᵥ Z t) i) t) (t : ℝ) :
    Z t ⬝ᵥ v t = Z 0 ⬝ᵥ v 0 := by
  have hd (s : ℝ) := hasDerivAt_dotProduct_adjoint_zero (hv s) (hZ s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Pointwise bilinear conservation for the Floquet eigenfunction equation
$\dot{g}^{(1)} = (J(t) - \kappa I_n) g^{(1)}$ and the iIRC adjoint equation
$\dot{I}^{(0)} = -(J(t)^T - \kappa I_n) I^{(0)}$: the dot product $I^{(0)}(t) \cdot g^{(1)}(t)$
has zero derivative at $t$. -/
theorem hasDerivAt_dotProduct_floquet_zero {n : ℕ}
    {J : ℝ → Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} {g1 I0 : ℝ → Fin n → ℝ} {t : ℝ}
    (hg1 : ∀ i, HasDerivAt (fun s ↦ g1 s i)
      (((J t - κ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ g1 t) i) t)
    (hI0 : ∀ i, HasDerivAt (fun s ↦ I0 s i)
      ((-((J t)ᵀ - κ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ I0 t) i) t) :
    HasDerivAt (fun s ↦ I0 s ⬝ᵥ g1 s) 0 t := by
  let Jκ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ J s - κ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have htrans : (Jκ t)ᵀ = (J t)ᵀ - κ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp only [Jκ, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
  exact hasDerivAt_dotProduct_adjoint_zero (J := Jκ) hg1 (by simpa only [htrans] using hI0)

/-- Global bilinear conservation for the Floquet eigenfunction / iIRC pair on $\mathbb{R}$: if
$\dot{g}^{(1)} = (J - \kappa I_n) g^{(1)}$ and $\dot{I}^{(0)} = -(J^T - \kappa I_n) I^{(0)}$
everywhere on $\mathbb{R}$, then $I^{(0)}(t) \cdot g^{(1)}(t) = I^{(0)}(0) \cdot g^{(1)}(0)$
for all $t \in \mathbb{R}$. -/
theorem dotProduct_floquet_eq_const {n : ℕ}
    {J : ℝ → Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} {g1 I0 : ℝ → Fin n → ℝ}
    (hg1 : ∀ t i, HasDerivAt (fun s ↦ g1 s i)
      (((J t - κ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ g1 t) i) t)
    (hI0 : ∀ t i, HasDerivAt (fun s ↦ I0 s i)
      ((-((J t)ᵀ - κ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ I0 t) i) t) (t : ℝ) :
    I0 t ⬝ᵥ g1 t = I0 0 ⬝ᵥ g1 0 := by
  have hd (s : ℝ) := hasDerivAt_dotProduct_floquet_zero (hg1 s) (hI0 s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

private lemma hasDerivAt_coord_of_hasDerivAt {n : ℕ} {u : ℝ → Fin n → ℝ} {u' : Fin n → ℝ}
    {t : ℝ} (hu : HasDerivAt u u' t) (i : Fin n) :
    HasDerivAt (fun s ↦ u s i) (u' i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hu

private lemma hasDerivAt_ray {n : ℕ} (x₀ v : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x₀

private lemma tendsto_ray_zero {n : ℕ} (x₀ v : Fin n → ℝ) :
    Tendsto (fun s : ℝ ↦ x₀ + s • v) (𝓝 0) (𝓝 x₀) := by
  simpa only [ContinuousAt, zero_smul, add_zero] using (hasDerivAt_ray x₀ v).continuousAt

private lemma hasDerivAt_ray_dotProduct {n : ℕ}
    {G F : (Fin n → ℝ) → (Fin n → ℝ)} {DG DF : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} (hG : HasFDerivAt G DG x₀) (hF : HasFDerivAt F DF x₀) (v : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ ↦ G (x₀ + s • v) ⬝ᵥ F (x₀ + s • v))
      (DG v ⬝ᵥ F x₀ + G x₀ ⬝ᵥ DF v) 0 := by
  have hr : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v 0 := hasDerivAt_ray x₀ v
  have hr0 : x₀ + (0 : ℝ) • v = x₀ := by simp only [zero_smul, add_zero]
  have hGr : HasDerivAt (fun s : ℝ ↦ G (x₀ + s • v)) (DG v) 0 :=
    (show HasFDerivAt G DG (x₀ + (0 : ℝ) • v) by rwa [hr0]).comp_hasDerivAt 0 hr
  have hFr : HasDerivAt (fun s : ℝ ↦ F (x₀ + s • v)) (DF v) 0 :=
    (show HasFDerivAt F DF (x₀ + (0 : ℝ) • v) by rwa [hr0]).comp_hasDerivAt 0 hr
  simpa only [hr0] using hasDerivAt_dotProduct
    (fun k ↦ hasDerivAt_coord_of_hasDerivAt hGr k) (fun k ↦ hasDerivAt_coord_of_hasDerivAt hFr k)

private lemma transpose_jacobian_mulVec_apply {n : ℕ}
    (DF : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (w : Fin n → ℝ) (i : Fin n) :
    ((Matrix.of fun r c ↦ DF (Pi.single c 1) r)ᵀ *ᵥ w) i = w ⬝ᵥ DF (Pi.single i 1) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma dotProduct_piSingle_one {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    w ⬝ᵥ Pi.single i (1 : ℝ) = w i := by
  simp only [dotProduct_single, mul_one]

/-- Off-cycle phase response curve adjoint equation: if a trajectory $x$ satisfies
$\dot{x}(t) = F(x(t))$, the vector field $F$ has Fréchet derivative $DF$ at $x(t)$, and the
phase-gradient map $Z$ has symmetric Fréchet derivative $HZ$ at $x(t)$ while satisfying the local
phase invariance identity $Z(y) \cdot F(y) = \omega$ near $x(t)$, then $s \mapsto Z(x(s))$
satisfies the off-cycle adjoint equation $\dot{\mathcal{Z}} = -DF(x(t))^T \mathcal{Z}$ at $t$. -/
theorem hasDerivAt_offCyclePRC {n : ℕ}
    {F Z : (Fin n → ℝ) → (Fin n → ℝ)} {x : ℝ → Fin n → ℝ}
    {DF HZ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {ω t : ℝ}
    (hx : HasDerivAt x (F (x t)) t) (hF : HasFDerivAt F DF (x t))
    (hZ : HasFDerivAt Z HZ (x t)) (hsym : ∀ u v, HZ u ⬝ᵥ v = HZ v ⬝ᵥ u)
    (hinv : ∀ᶠ y in 𝓝 (x t), Z y ⬝ᵥ F y = ω) :
    HasDerivAt (fun s ↦ Z (x s))
      ((-(Matrix.of fun i j ↦ DF (Pi.single j 1) i)ᵀ) *ᵥ Z (x t)) t := by
  refine (hZ.comp_hasDerivAt t hx).congr_deriv ?_
  ext i
  let eᵢ : Fin n → ℝ := Pi.single i 1
  have hd₁ := hasDerivAt_ray_dotProduct hZ hF eᵢ
  have hd₀ : HasDerivAt (fun s : ℝ ↦ Z (x t + s • eᵢ) ⬝ᵥ F (x t + s • eᵢ)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) ω).congr_of_eventuallyEq
      ((tendsto_ray_zero (x t) eᵢ).eventually hinv)
  have hi : HZ (F (x t)) i = -(Z (x t) ⬝ᵥ DF eᵢ) := by
    rw [← dotProduct_piSingle_one (HZ (F (x t))) i, hsym (F (x t)) eᵢ]
    exact eq_neg_of_add_eq_zero_left (hd₁.unique hd₀)
  rw [hi, Matrix.neg_mulVec, Pi.neg_apply, transpose_jacobian_mulVec_apply]

/-- Off-cycle isostable response curve adjoint equation: if a trajectory $x$ satisfies
$\dot{x}(t) = F(x(t))$, $F$ has Fréchet derivative $DF$ at $x(t)$, the isostable map $\psi$ has
Fréchet derivative $d\psi(v) = I_{\mathrm{map}}(x(t)) \cdot v$ at $x(t)$, and $I_{\mathrm{map}}$
has symmetric Fréchet derivative $HI$ at $x(t)$ while satisfying the local isostable invariance
identity $I_{\mathrm{map}}(y) \cdot F(y) = \kappa \psi(y)$ near $x(t)$, then
$s \mapsto I_{\mathrm{map}}(x(s))$ satisfies the off-cycle adjoint equation
$\dot{\mathcal{I}} = -(DF(x(t))^T - \kappa I_n)\mathcal{I}$ at $t$. -/
theorem hasDerivAt_offCycleIRC {n : ℕ}
    {F I_map : (Fin n → ℝ) → (Fin n → ℝ)} {ψ : (Fin n → ℝ) → ℝ} {x : ℝ → Fin n → ℝ}
    {DF HI : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {dψ : (Fin n → ℝ) →L[ℝ] ℝ} {κ t : ℝ}
    (hx : HasDerivAt x (F (x t)) t) (hF : HasFDerivAt F DF (x t))
    (hψ : HasFDerivAt ψ dψ (x t)) (hdψ : ∀ v, dψ v = I_map (x t) ⬝ᵥ v)
    (hI : HasFDerivAt I_map HI (x t)) (hsym : ∀ u v, HI u ⬝ᵥ v = HI v ⬝ᵥ u)
    (hinv : ∀ᶠ y in 𝓝 (x t), I_map y ⬝ᵥ F y = κ * ψ y) :
    HasDerivAt (fun s ↦ I_map (x s))
      (-(((Matrix.of fun i j ↦ DF (Pi.single j 1) i)ᵀ -
        κ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ I_map (x t))) t := by
  refine (hI.comp_hasDerivAt t hx).congr_deriv ?_
  ext i
  let eᵢ : Fin n → ℝ := Pi.single i 1
  have hd₁ := hasDerivAt_ray_dotProduct hI hF eᵢ
  have hr : HasDerivAt (fun s : ℝ ↦ x t + s • eᵢ) eᵢ 0 := hasDerivAt_ray (x t) eᵢ
  have hr0 : x t + (0 : ℝ) • eᵢ = x t := by simp only [zero_smul, add_zero]
  have hdψ_ray : HasDerivAt (fun s : ℝ ↦ κ * ψ (x t + s • eᵢ)) (κ * dψ eᵢ) 0 :=
    ((show HasFDerivAt ψ dψ (x t + (0 : ℝ) • eᵢ) by rwa [hr0]).comp_hasDerivAt 0 hr).const_mul κ
  have hd₂ := hdψ_ray.congr_of_eventuallyEq ((tendsto_ray_zero (x t) eᵢ).eventually hinv)
  have hbal : HI eᵢ ⬝ᵥ F (x t) + I_map (x t) ⬝ᵥ DF eᵢ = κ * I_map (x t) i := by
    rw [hd₁.unique hd₂, hdψ eᵢ, dotProduct_piSingle_one]
  have hi : HI (F (x t)) i = κ * I_map (x t) i - I_map (x t) ⬝ᵥ DF eᵢ := by
    rw [← dotProduct_piSingle_one (HI (F (x t))) i, hsym (F (x t)) eᵢ]
    exact eq_sub_of_add_eq hbal
  rw [hi, Pi.neg_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, transpose_jacobian_mulVec_apply]
  ring

end AdjointEquations

/-! ### Rotating-frame period averaging and interaction-function counting -/

section PeriodAveragingAndCounting

private lemma periodAverage_bivariate_linear {T ω : ℝ}
    (hω : 0 < ω) (hT : T = 2 * Real.pi / ω) {h₁ h₂ h₃ : ℝ → ℝ → ℝ}
    (hp₁ : ∀ u v, h₁ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₁ u v)
    (hp₂ : ∀ u v, h₂ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₂ u v)
    (hp₃ : ∀ u v, h₃ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₃ u v)
    (ϕᵢ ϕⱼ ψᵢ ψⱼ : ℝ)
    (hi₁ : IntervalIntegrable (fun t ↦ h₁ (ω * t + ϕᵢ) (ω * t + ϕⱼ)) volume 0 T)
    (hi₂ : IntervalIntegrable (fun t ↦ h₂ (ω * t + ϕᵢ) (ω * t + ϕⱼ)) volume 0 T)
    (hi₃ : IntervalIntegrable (fun t ↦ h₃ (ω * t + ϕᵢ) (ω * t + ϕⱼ)) volume 0 T) :
    periodAverage T (fun t ↦
        h₁ (ω * t + ϕᵢ) (ω * t + ϕⱼ) +
          ψᵢ * h₂ (ω * t + ϕᵢ) (ω * t + ϕⱼ) +
          ψⱼ * h₃ (ω * t + ϕᵢ) (ω * t + ϕⱼ)) =
      averagedKernel h₁ (ϕⱼ - ϕᵢ) +
        ψᵢ * averagedKernel h₂ (ϕⱼ - ϕᵢ) +
        ψⱼ * averagedKernel h₃ (ϕⱼ - ϕᵢ) := by
  have hi12 : IntervalIntegrable (fun t ↦
      h₁ (ω * t + ϕᵢ) (ω * t + ϕⱼ) + ψᵢ * h₂ (ω * t + ϕᵢ) (ω * t + ϕⱼ)) volume 0 T :=
    hi₁.add (hi₂.const_mul ψᵢ)
  rw [periodAverage_add hi12 (hi₃.const_mul ψⱼ), periodAverage_add hi₁ (hi₂.const_mul ψᵢ),
    periodAverage_smul, periodAverage_smul,
    periodAverage_comp_mul_eq_phaseAverage hω hT (fun u ↦ h₁ (u + ϕᵢ) (u + ϕⱼ)),
    periodAverage_comp_mul_eq_phaseAverage hω hT (fun u ↦ h₂ (u + ϕᵢ) (u + ϕⱼ)),
    periodAverage_comp_mul_eq_phaseAverage hω hT (fun u ↦ h₃ (u + ϕᵢ) (u + ϕⱼ)),
    phaseAverage_shift_eq_averagedKernel hp₁ ϕᵢ ϕⱼ,
    phaseAverage_shift_eq_averagedKernel hp₂ ϕᵢ ϕⱼ,
    phaseAverage_shift_eq_averagedKernel hp₃ ϕᵢ ϕⱼ]

/-- First-order period averaging for the phase equation: for angular frequency $\omega > 0$,
period $T = 2\pi / \omega$, and jointly $2\pi$-periodic interaction kernels $h_1, h_2, h_3$,
averaging `unaveragedPhaseRHS` over one period $[0, T]$ in the rotating frame
$\theta_k(t) = \omega t + \phi_k$ yields `averagedPhaseRHS` with averaged kernels
`averagedKernel h₁`, `averagedKernel h₂`, and `averagedKernel h₃`. -/
theorem periodAverage_unaveragedPhaseRHS {T ω ε : ℝ} {N : ℕ}
    (hω : 0 < ω) (hT : T = 2 * Real.pi / ω) (w : Matrix (Fin N) (Fin N) ℝ)
    {h₁ h₂ h₃ : ℝ → ℝ → ℝ}
    (hp₁ : ∀ u v, h₁ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₁ u v)
    (hp₂ : ∀ u v, h₂ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₂ u v)
    (hp₃ : ∀ u v, h₃ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₃ u v)
    (ϕ ψ : Fin N → ℝ) (i : Fin N)
    (hi₁ : ∀ j : Fin N, IntervalIntegrable (fun t ↦ h₁ (ω * t + ϕ i) (ω * t + ϕ j)) volume 0 T)
    (hi₂ : ∀ j : Fin N, IntervalIntegrable (fun t ↦ h₂ (ω * t + ϕ i) (ω * t + ϕ j)) volume 0 T)
    (hi₃ : ∀ j : Fin N, IntervalIntegrable (fun t ↦ h₃ (ω * t + ϕ i) (ω * t + ϕ j)) volume 0 T) :
    periodAverage T
        (fun t ↦ unaveragedPhaseRHS ω ε w h₁ h₂ h₃ (fun j ↦ ω * t + ϕ j) ψ i) =
      averagedPhaseRHS ω ε w (averagedKernel h₁) (averagedKernel h₂) (averagedKernel h₃)
        ϕ ψ i := by
  have hTne : T ≠ 0 := hT ▸ div_ne_zero Real.two_pi_pos.ne' hω.ne'
  have htermInt (j : Fin N) : IntervalIntegrable
      (fun t ↦ w i j * (h₁ (ω * t + ϕ i) (ω * t + ϕ j) +
        ψ i * h₂ (ω * t + ϕ i) (ω * t + ϕ j) +
        ψ j * h₃ (ω * t + ϕ i) (ω * t + ϕ j))) volume 0 T :=
    (((hi₁ j).add ((hi₂ j).const_mul (ψ i))).add ((hi₃ j).const_mul (ψ j))).const_mul (w i j)
  have hsumInt : IntervalIntegrable
      (fun t ↦ ε * ∑ j : Fin N, w i j * (h₁ (ω * t + ϕ i) (ω * t + ϕ j) +
        ψ i * h₂ (ω * t + ϕ i) (ω * t + ϕ j) +
        ψ j * h₃ (ω * t + ϕ i) (ω * t + ϕ j))) volume 0 T := by
    simpa only [Finset.sum_apply] using
      (IntervalIntegrable.sum Finset.univ fun j _ ↦ htermInt j).const_mul ε
  have hunav : (fun t ↦ unaveragedPhaseRHS ω ε w h₁ h₂ h₃ (fun j ↦ ω * t + ϕ j) ψ i) =
      fun t ↦ ω + ε * ∑ j : Fin N, w i j *
        (h₁ (ω * t + ϕ i) (ω * t + ϕ j) + ψ i * h₂ (ω * t + ϕ i) (ω * t + ϕ j) +
          ψ j * h₃ (ω * t + ϕ i) (ω * t + ϕ j)) :=
    funext fun t ↦ unaveragedPhaseRHS_def ω ε w h₁ h₂ h₃ (fun j ↦ ω * t + ϕ j) ψ i
  rw [hunav, averagedPhaseRHS_def, periodAverage_add intervalIntegrable_const hsumInt,
    periodAverage_const hTne, periodAverage_smul, periodAverage_sum (fun j _ ↦ htermInt j)]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [periodAverage_smul,
    periodAverage_bivariate_linear hω hT hp₁ hp₂ hp₃ (ϕ i) (ϕ j) (ψ i) (ψ j)
      (hi₁ j) (hi₂ j) (hi₃ j)]

/-- First-order period averaging for the isostable equation: for angular frequency $\omega > 0$,
period $T = 2\pi / \omega$, and jointly $2\pi$-periodic interaction kernels $h_4, h_5, h_6$,
averaging `unaveragedIsoRHS` over one period $[0, T]$ in the rotating frame
$\theta_k(t) = \omega t + \phi_k$ yields `averagedIsoRHS` with averaged kernels
`averagedKernel h₄`, `averagedKernel h₅`, and `averagedKernel h₆`. -/
theorem periodAverage_unaveragedIsoRHS {T ω κ ε : ℝ} {N : ℕ}
    (hω : 0 < ω) (hT : T = 2 * Real.pi / ω) (w : Matrix (Fin N) (Fin N) ℝ)
    {h₄ h₅ h₆ : ℝ → ℝ → ℝ}
    (hp₄ : ∀ u v, h₄ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₄ u v)
    (hp₅ : ∀ u v, h₅ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₅ u v)
    (hp₆ : ∀ u v, h₆ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₆ u v)
    (ϕ ψ : Fin N → ℝ) (i : Fin N)
    (hi₄ : ∀ j : Fin N, IntervalIntegrable (fun t ↦ h₄ (ω * t + ϕ i) (ω * t + ϕ j)) volume 0 T)
    (hi₅ : ∀ j : Fin N, IntervalIntegrable (fun t ↦ h₅ (ω * t + ϕ i) (ω * t + ϕ j)) volume 0 T)
    (hi₆ : ∀ j : Fin N, IntervalIntegrable (fun t ↦ h₆ (ω * t + ϕ i) (ω * t + ϕ j)) volume 0 T) :
    periodAverage T
        (fun t ↦ unaveragedIsoRHS κ ε w h₄ h₅ h₆ (fun j ↦ ω * t + ϕ j) ψ i) =
      averagedIsoRHS κ ε w (averagedKernel h₄) (averagedKernel h₅) (averagedKernel h₆)
        ϕ ψ i := by
  have hTne : T ≠ 0 := hT ▸ div_ne_zero Real.two_pi_pos.ne' hω.ne'
  have htermInt (j : Fin N) : IntervalIntegrable
      (fun t ↦ w i j * (h₄ (ω * t + ϕ i) (ω * t + ϕ j) +
        ψ i * h₅ (ω * t + ϕ i) (ω * t + ϕ j) +
        ψ j * h₆ (ω * t + ϕ i) (ω * t + ϕ j))) volume 0 T :=
    (((hi₄ j).add ((hi₅ j).const_mul (ψ i))).add ((hi₆ j).const_mul (ψ j))).const_mul (w i j)
  have hsumInt : IntervalIntegrable
      (fun t ↦ ε * ∑ j : Fin N, w i j * (h₄ (ω * t + ϕ i) (ω * t + ϕ j) +
        ψ i * h₅ (ω * t + ϕ i) (ω * t + ϕ j) +
        ψ j * h₆ (ω * t + ϕ i) (ω * t + ϕ j))) volume 0 T := by
    simpa only [Finset.sum_apply] using
      (IntervalIntegrable.sum Finset.univ fun j _ ↦ htermInt j).const_mul ε
  have hunav : (fun t ↦ unaveragedIsoRHS κ ε w h₄ h₅ h₆ (fun j ↦ ω * t + ϕ j) ψ i) =
      fun t ↦ κ * ψ i + ε * ∑ j : Fin N, w i j *
        (h₄ (ω * t + ϕ i) (ω * t + ϕ j) + ψ i * h₅ (ω * t + ϕ i) (ω * t + ϕ j) +
          ψ j * h₆ (ω * t + ϕ i) (ω * t + ϕ j)) :=
    funext fun t ↦ unaveragedIsoRHS_def κ ε w h₄ h₅ h₆ (fun j ↦ ω * t + ϕ j) ψ i
  rw [hunav, averagedIsoRHS_def, periodAverage_add intervalIntegrable_const hsumInt,
    periodAverage_const hTne, periodAverage_smul, periodAverage_sum (fun j _ ↦ htermInt j)]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [periodAverage_smul,
    periodAverage_bivariate_linear hω hT hp₄ hp₅ hp₆ (ϕ i) (ϕ j) (ψ i) (ψ j)
      (hi₄ j) (hi₅ j) (hi₆ j)]

/-- Finite index set of interaction functions retained up to $O(\varepsilon^m)$ in the coupled
phase-isostable network equations: each triple `(eq, a, b)` pairs the equation selector
`eq : Fin 2` (phase vs. isostable equation) with bivariate isostable monomial exponents `(a, b)`
for $\psi_i^a \psi_j^b$ of total degree $a + b < m$ inside $\varepsilon \sum_j w_{ij} [\cdots]$
(where $\psi_k = O(\varepsilon)$). -/
def interactionMonomialIndices (m : ℕ) : Finset (Fin 2 × ℕ × ℕ) :=
  Finset.univ ×ˢ ((Finset.range m ×ˢ Finset.range m).filter fun p ↦ p.1 + p.2 < m)

theorem interactionMonomialIndices_def (m : ℕ) :
    interactionMonomialIndices m =
      Finset.univ ×ˢ ((Finset.range m ×ˢ Finset.range m).filter fun p ↦ p.1 + p.2 < m) :=
  rfl

/-- Membership characterization for `interactionMonomialIndices m`: a phase/isostable equation
index `eq : Fin 2` and bivariate isostable exponent pair `(a, b)` belong to the $O(\varepsilon^m)$
truncation if and only if $a + b < m$. -/
@[simp]
theorem mem_interactionMonomialIndices {m : ℕ} {eq : Fin 2} {a b : ℕ} :
    (eq, a, b) ∈ interactionMonomialIndices m ↔ a + b < m := by
  simp only [interactionMonomialIndices_def, Finset.mem_product, Finset.mem_univ,
    Finset.mem_filter, Finset.mem_range, true_and]
  omega

private lemma two_mul_card_exponent_triangle (m : ℕ) :
    2 * ((Finset.range m ×ˢ Finset.range m).filter fun p ↦ p.1 + p.2 < m).card =
      m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let T (k : ℕ) : Finset (ℕ × ℕ) :=
      (Finset.range k ×ˢ Finset.range k).filter fun p ↦ p.1 + p.2 < k
    let D : Finset (ℕ × ℕ) :=
      (Finset.range (m + 1)).map ⟨fun a ↦ (a, m - a), fun a₁ a₂ h ↦ (Prod.mk.inj h).1⟩
    have hsplit : T (m + 1) = T m ∪ D := by
      ext ⟨a, b⟩
      simp only [T, D, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_union, Finset.mem_map]
      refine ⟨fun ⟨_, hlt⟩ ↦ ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inl ⟨⟨by omega, by omega⟩, h⟩
        · exact Or.inr ⟨a, by omega, Prod.ext rfl (by change m - a = b; omega)⟩
      · rintro (⟨_, h⟩ | ⟨c, hc, hpair⟩)
        · omega
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          omega
    have hdisj : Disjoint (T m) D := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ hT hD
      simp only [T, D, Finset.mem_filter, Finset.mem_map, Finset.mem_range] at hT hD
      rcases hD with ⟨c, hc, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      omega
    have hcard : (T (m + 1)).card = (T m).card + (m + 1) := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj]; simp [D]
    change 2 * (T (m + 1)).card = (m + 1) * (m + 2)
    rw [hcard, mul_add, ih]
    ring

/-- Truncating the phase-isostable network expansion to $O(\varepsilon^m)$ yields exactly
$m(m + 1)$ interaction functions across the phase and isostable equations. -/
@[simp]
theorem card_interactionMonomialIndices (m : ℕ) :
    (interactionMonomialIndices m).card = m * (m + 1) := by
  rw [interactionMonomialIndices_def, Finset.card_product]
  simpa using two_mul_card_exponent_triangle m

/-- At first order $O(\varepsilon^1)$ ($m = 1$), there are $2$ zeroth-order interaction functions
($h_1$ and $h_4$). -/
theorem card_interactionMonomialIndices_one : (interactionMonomialIndices 1).card = 2 := by simp

/-- At second order $O(\varepsilon^2)$ ($m = 2$), there are $6$ interaction functions
($h_1, \ldots, h_6$). -/
theorem card_interactionMonomialIndices_two : (interactionMonomialIndices 2).card = 6 := by simp

/-- At third order $O(\varepsilon^3)$ ($m = 3$), there are $12$ interaction functions. -/
theorem card_interactionMonomialIndices_three :
    (interactionMonomialIndices 3).card = 12 := by simp

end PeriodAveragingAndCounting

/-! ### Concrete planar witness on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitness

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: for the Stuart–Landau-type unit-circle
limit cycle $x^\gamma(\theta) = (\cos \theta, \sin \theta)$ with radial Floquet eigenfunction
$g^{(1)}(\theta) = (\cos \theta, \sin \theta)$, iPRC
$Z^{(0)}(\theta) = (-\sin \theta, \cos \theta)$, iIRC
$I^{(0)}(\theta) = (\cos \theta, \sin \theta)$, $Z^{(1)} = I^{(1)} = 0$, and identity diffusive
coupling $G(x, y) = y - x$, the averaged phase-isostable interaction functions are explicitly
$H_1(\chi) = \sin \chi$, $H_2(\chi) = 0$, $H_3(\chi) = \sin \chi$,
$H_4(\chi) = \cos \chi - 1$, $H_5(\chi) = -1$, and $H_6(\chi) = \cos \chi$, satisfying the
diffusive identities at $\chi = 0$ and having strictly non-constant dynamics. -/
theorem planarWitness_exists :
    ∃ (Z₀ Z₁ I₀ I₁ g₁ xγ : ℝ → EuclideanSpace ℝ (Fin 2))
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      let H := averagedInteractions Z₀ Z₁ I₀ I₁ g₁ xγ
        (fun x y ↦ L (y - x)) (fun _ _ ↦ -L) (fun _ _ ↦ L)
      (∀ χ, H.H₁ χ = Real.sin χ) ∧ (∀ χ, H.H₂ χ = 0) ∧ (∀ χ, H.H₃ χ = Real.sin χ) ∧
      (∀ χ, H.H₄ χ = Real.cos χ - 1) ∧ (∀ χ, H.H₅ χ = -1) ∧ (∀ χ, H.H₆ χ = Real.cos χ) := by
  let vec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]
  let xγ (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := vec (Real.cos θ) (Real.sin θ)
  let Z₀ (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := vec (-Real.sin θ) (Real.cos θ)
  let z0 : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.id ℝ _
  have hinner (a b c d : ℝ) : ⟪vec a b, vec c d⟫ = a * c + b * d := by
    simp only [vec, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    change c * a + d * b = a * c + b * d; ring
  have hsub (a b c d : ℝ) : vec a b - vec c d = vec (a - c) (b - d) := by
    ext i; fin_cases i <;> rfl
  refine ⟨Z₀, z0, xγ, z0, xγ, xγ, L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro χ
    have h1 (u : ℝ) : interactionH1 Z₀ xγ (fun x y ↦ L (y - x)) u (u + χ) = Real.sin χ := by
      rw [interactionH1_def]; dsimp only [Z₀, xγ, L, ContinuousLinearMap.id_apply]
      rw [hsub, hinner, Real.cos_add, Real.sin_add]
      linear_combination Real.sin χ * Real.sin_sq_add_cos_sq u
    change averagedKernel (interactionH1 Z₀ xγ fun x y ↦ L (y - x)) χ = Real.sin χ
    simp only [averagedKernel_def, h1, phaseAverage_const]
  · intro χ
    have h2 (u : ℝ) :
        interactionH2 Z₀ z0 xγ xγ (fun x y ↦ L (y - x)) (fun _ _ ↦ -L) u (u + χ) = 0 := by
      rw [interactionH2_def]; dsimp only [Z₀, z0, xγ, L]
      rw [inner_zero_left, add_zero, neg_apply, ContinuousLinearMap.id_apply,
        inner_neg_right, hinner]
      ring
    change averagedKernel (interactionH2 Z₀ z0 xγ xγ (fun x y ↦ L (y - x)) fun _ _ ↦ -L) χ = 0
    simp only [averagedKernel_def, h2, phaseAverage_const]
  · intro χ
    have h3 (u : ℝ) : interactionH3 Z₀ xγ (fun _ _ ↦ L) u (u + χ) = Real.sin χ := by
      rw [interactionH3_def]; dsimp only [Z₀, xγ, L, ContinuousLinearMap.id_apply]
      rw [hinner, Real.cos_add, Real.sin_add]
      linear_combination Real.sin χ * Real.sin_sq_add_cos_sq u
    change averagedKernel (interactionH3 Z₀ xγ fun _ _ ↦ L) χ = Real.sin χ
    simp only [averagedKernel_def, h3, phaseAverage_const]
  · intro χ
    have h4 (u : ℝ) : interactionH4 xγ xγ (fun x y ↦ L (y - x)) u (u + χ) = Real.cos χ - 1 := by
      rw [interactionH4_def]; dsimp only [xγ, L, ContinuousLinearMap.id_apply]
      rw [hsub, hinner, Real.cos_add, Real.sin_add]
      linear_combination (Real.cos χ - 1) * Real.sin_sq_add_cos_sq u
    change averagedKernel (interactionH4 xγ xγ fun x y ↦ L (y - x)) χ = Real.cos χ - 1
    simp only [averagedKernel_def, h4, phaseAverage_const]
  · intro χ
    have h5 (u : ℝ) :
        interactionH5 xγ z0 xγ xγ (fun x y ↦ L (y - x)) (fun _ _ ↦ -L) u (u + χ) = -1 := by
      rw [interactionH5_def]; dsimp only [xγ, z0, L]
      rw [inner_zero_left, add_zero, neg_apply, ContinuousLinearMap.id_apply,
        inner_neg_right, hinner]
      linear_combination -Real.sin_sq_add_cos_sq u
    change averagedKernel (interactionH5 xγ z0 xγ xγ (fun x y ↦ L (y - x)) fun _ _ ↦ -L) χ = -1
    simp only [averagedKernel_def, h5, phaseAverage_const]
  · intro χ
    have h6 (u : ℝ) : interactionH6 xγ xγ (fun _ _ ↦ L) u (u + χ) = Real.cos χ := by
      rw [interactionH6_def]; dsimp only [xγ, L, ContinuousLinearMap.id_apply]
      rw [hinner, Real.cos_add, Real.sin_add]
      linear_combination Real.cos χ * Real.sin_sq_add_cos_sq u
    change averagedKernel (interactionH6 xγ xγ fun _ _ ↦ L) χ = Real.cos χ
    simp only [averagedKernel_def, h6, phaseAverage_const]

end PlanarWitness

end Papers.arxiv_2310_02725

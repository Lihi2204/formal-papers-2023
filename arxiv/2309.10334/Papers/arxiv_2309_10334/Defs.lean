/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsuyoshi Mizohata, Tetsuya J. Kobayashi,
   Louis-S. Bouchard, Hideyuki Miyahara, "Information geometric bound on general chemical
   reaction networks", arXiv:2309.10334 (v1), https://arxiv.org/abs/2309.10334v1, DOI:
   https://doi.org/10.1103/PhysRevE.109.044308. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.MassAction
public import PaperLib.Optimization.FirstOrder.EntropicMirror
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions for Information-Geometric Bounds on Chemical Reaction Networks

Core structures and functions for the hypergraph formulation of reversible mass-action chemical
reaction networks (CRNs), Legendre duality between thermodynamic forces and fluxes, Bregman and
Kullback--Leibler divergences, natural gradient and Newton updates, and upper-bound network
matrices.

## Main declarations

- `Papers.arxiv_2309_10334.HypergraphCRN`: reversible mass-action chemical reaction network
  with `N_X` species, `N_v` hypervertices (complexes), and `N_e` reversible reactions, bridged to
  `ODE.MassActionNetwork`.
- `Papers.arxiv_2309_10334.HypergraphCRN.incidenceMatrix`, `incidencePos`, `incidenceNeg`,
  `stoichiometricMatrix`, `reactionOrder`, `activityExponentMatrix`.
- `Papers.arxiv_2309_10334.HypergraphCRN.forwardFlux`, `reverseFlux`, `netFlux`, `force`,
  `freneticActivity`.
- `Papers.arxiv_2309_10334.dissipationPotentialStar`, `gradDissipationPotentialStar`: convex
  dissipation potential `\Psi^*_\omega(f)` and its gradient `\omega \circ \sinh(f)`.
- `Papers.arxiv_2309_10334.bregmanDiv`, `klDivVec`, `gradKlDivVec`, `klPotentialAlpha`,
  `l2Potential`, `diagInvHessian`.
- `Papers.arxiv_2309_10334.naturalGradientStep`, `newtonStep`, `upperBoundStoichiometricMatrix`,
  `upperBoundActivityExponentMatrix`, `upperBoundFreneticActivity`.

## Source correspondence

- `paper_speed-limit_CRN_000_001_main.tex` (`arXiv:2309.10334v1`):
  - Section II.A (`\label{main_eq_def_hyperedge_001_001}`--`\label{main_eq_def_S_001_001}`):
    `HypergraphCRN`, `reactionOrder`, `stoichiometricMatrix`, `incidenceMatrix`.
  - Section II.B (`\label{main_eq_flux_j_001_001}`--`\label{main_eq_x_dot_j_001_001}`):
    `incidencePos`, `incidenceNeg`, `forwardFlux`, `reverseFlux`, `netFlux`.
  - Section II.C (`\label{main_eq_def_force_001_001}`--`\label{main_eq_partial_Psi_001_001}`):
    `force`, `freneticActivity`, `dissipationPotentialStar`, `gradDissipationPotentialStar`.
  - Section II.D
    (`\label{main_eq_def_Bregman_divergence_001_001}`--`\label{main_eq_def_R_001_001}`):
    `bregmanDiv`, `klPotentialAlpha`, `klDivVec`, `gradKlDivVec`, `activityExponentMatrix`.
  - Section III.A and Section IV.A: `klInvHessian`, `newtonUpdate`,
    `naturalGradientStep`.
  - Section V.B:
    `upperBoundStoichiometricMatrix`, `upperBoundActivityExponentMatrix`,
    `upperBoundFreneticActivity`.
  - Appendix A and Appendix B: `klPotentialAlpha`,
    `l2Potential`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for constant-factor discrepancies in
the Lagrangian normalization of Section IV.A and the `L^2` Hessian of Appendix B.
-/

@[expose] public section

namespace Papers.arxiv_2309_10334

open Matrix ODE Optimization Real
open scoped Matrix.Norms.Frobenius

/-- A reversible mass-action chemical reaction network on a directed hypergraph with `N_X`
chemical species, `N_v` hypervertices (complexes), and `N_e` reversible reaction edges. -/
@[ext]
structure HypergraphCRN (N_X N_v N_e : ℕ) where
  /-- Complex stoichiometry matrix `\Gamma \in \mathbb{N}^{N_X \times N_v}`. -/
  gamma : Matrix (Fin N_X) (Fin N_v) ℕ
  /-- Head (reactant) hypervertex index `v_e^+` of each reaction edge `e`. -/
  head : Fin N_e → Fin N_v
  /-- Tail (product) hypervertex index `v_e^-` of each reaction edge `e`. -/
  tail : Fin N_e → Fin N_v
  /-- Forward reaction rate constants `k_e^+`. -/
  kPlus : Fin N_e → ℝ
  /-- Reverse reaction rate constants `k_e^-`. -/
  kMinus : Fin N_e → ℝ

namespace HypergraphCRN

variable {N_X N_v N_e : ℕ} (C : HypergraphCRN N_X N_v N_e)

/-- Underlying forward `ODE.MassActionNetwork` associated to `C`. -/
def forwardNetwork : ODE.MassActionNetwork (Fin N_X) (Fin N_v) (Fin N_e) ℝ :=
  ⟨C.gamma, C.head, C.tail, C.kPlus⟩

theorem forwardNetwork_def :
    C.forwardNetwork = ⟨C.gamma, C.head, C.tail, C.kPlus⟩ := rfl

/-- Underlying reverse `ODE.MassActionNetwork` associated to `C`. -/
def reverseNetwork : ODE.MassActionNetwork (Fin N_X) (Fin N_v) (Fin N_e) ℝ :=
  ⟨C.gamma, C.tail, C.head, C.kMinus⟩

theorem reverseNetwork_def :
    C.reverseNetwork = ⟨C.gamma, C.tail, C.head, C.kMinus⟩ := rfl

/-- All forward and reverse rate constants of `C` are strictly positive. -/
def HasPosRates : Prop :=
  (∀ e : Fin N_e, 0 < C.kPlus e) ∧ (∀ e : Fin N_e, 0 < C.kMinus e)

theorem hasPosRates_def :
    C.HasPosRates ↔ (∀ e : Fin N_e, 0 < C.kPlus e) ∧ (∀ e : Fin N_e, 0 < C.kMinus e) := Iff.rfl

/-- Every reaction edge has distinct head and tail hypervertices (`v_e^+ \ne v_e^-`). -/
def HasDistinctEndpoints : Prop :=
  ∀ e : Fin N_e, C.head e ≠ C.tail e

theorem hasDistinctEndpoints_def :
    C.HasDistinctEndpoints ↔ ∀ e : Fin N_e, C.head e ≠ C.tail e := Iff.rfl

/-- Hypergraph incidence matrix `B \in \mathbb{R}^{N_v \times N_e}` with `B_{i,e} = 1` at the
head, `-1` at the tail, and `0` otherwise. -/
noncomputable def incidenceMatrix : Matrix (Fin N_v) (Fin N_e) ℝ :=
  Matrix.of fun i e ↦ (if i = C.head e then (1 : ℝ) else 0) - if i = C.tail e then 1 else 0

theorem incidenceMatrix_def :
    C.incidenceMatrix = Matrix.of fun i e ↦
      (if i = C.head e then (1 : ℝ) else 0) - if i = C.tail e then 1 else 0 := rfl

@[simp, grind =]
theorem incidenceMatrix_apply (i : Fin N_v) (e : Fin N_e) :
    C.incidenceMatrix i e =
      (if i = C.head e then (1 : ℝ) else 0) - if i = C.tail e then 1 else 0 := rfl

/-- Positive part `B^+ = \max(B, 0)` of the incidence matrix. -/
noncomputable def incidencePos : Matrix (Fin N_v) (Fin N_e) ℝ :=
  Matrix.of fun i e ↦ max (C.incidenceMatrix i e) 0

theorem incidencePos_def :
    C.incidencePos = Matrix.of fun i e ↦ max (C.incidenceMatrix i e) 0 := rfl

@[simp, grind =]
theorem incidencePos_apply (i : Fin N_v) (e : Fin N_e) :
    C.incidencePos i e = max (C.incidenceMatrix i e) 0 := rfl

/-- Negative part `B^- = -\min(B, 0)` of the incidence matrix. -/
noncomputable def incidenceNeg : Matrix (Fin N_v) (Fin N_e) ℝ :=
  Matrix.of fun i e ↦ -min (C.incidenceMatrix i e) 0

theorem incidenceNeg_def :
    C.incidenceNeg = Matrix.of fun i e ↦ -min (C.incidenceMatrix i e) 0 := rfl

@[simp, grind =]
theorem incidenceNeg_apply (i : Fin N_v) (e : Fin N_e) :
    C.incidenceNeg i e = -min (C.incidenceMatrix i e) 0 := rfl

/-- Real stoichiometric matrix `S \in \mathbb{R}^{N_X \times N_e}` with entries
`s_{j,e} = \beta_{j,e} - \alpha_{j,e}`. -/
def stoichiometricMatrix : Matrix (Fin N_X) (Fin N_e) ℝ :=
  C.forwardNetwork.stoichiometricMatrixRing ℝ

theorem stoichiometricMatrix_def :
    C.stoichiometricMatrix = C.forwardNetwork.stoichiometricMatrixRing ℝ := rfl

@[simp, grind =]
theorem stoichiometricMatrix_apply (j : Fin N_X) (e : Fin N_e) :
    C.stoichiometricMatrix j e =
      (C.gamma j (C.tail e) : ℝ) - (C.gamma j (C.head e) : ℝ) := by
  simp [stoichiometricMatrix, forwardNetwork, ODE.MassActionNetwork.stoichiometricMatrixRing_apply]

/-- Order of reaction `m = \max_{j,e} \{ \alpha_{j,e}, \beta_{j,e} \}` across all reactions and
species. -/
def reactionOrder : ℕ :=
  Finset.univ.sup fun p : Fin N_X × Fin N_e ↦
    max (C.gamma p.1 (C.head p.2)) (C.gamma p.1 (C.tail p.2))

theorem reactionOrder_def :
    C.reactionOrder = Finset.univ.sup fun p : Fin N_X × Fin N_e ↦
      max (C.gamma p.1 (C.head p.2)) (C.gamma p.1 (C.tail p.2)) := rfl

/-- Activity exponent matrix `R = \Gamma (B^+ + B^-) \in \mathbb{R}^{N_X \times N_e}`. -/
noncomputable def activityExponentMatrix : Matrix (Fin N_X) (Fin N_e) ℝ :=
  C.forwardNetwork.complexMatrixRing ℝ * (C.incidencePos + C.incidenceNeg)

theorem activityExponentMatrix_def :
    C.activityExponentMatrix =
      C.forwardNetwork.complexMatrixRing ℝ * (C.incidencePos + C.incidenceNeg) := rfl

@[simp, grind =]
theorem activityExponentMatrix_apply (j : Fin N_X) (e : Fin N_e) :
    C.activityExponentMatrix j e =
      ∑ i : Fin N_v, (C.gamma j i : ℝ) * (C.incidencePos i e + C.incidenceNeg i e) := by
  simp [activityExponentMatrix, forwardNetwork, Matrix.mul_apply]

/-- Forward mass-action reaction flux vector `j^+(x)`. -/
noncomputable def forwardFlux (x : Fin N_X → ℝ) (e : Fin N_e) : ℝ :=
  C.kPlus e * ∑ i : Fin N_v, C.incidencePos i e * C.forwardNetwork.complexMonomial x i

theorem forwardFlux_def (x : Fin N_X → ℝ) (e : Fin N_e) :
    C.forwardFlux x e =
      C.kPlus e * ∑ i : Fin N_v, C.incidencePos i e * C.forwardNetwork.complexMonomial x i := rfl

/-- Reverse mass-action reaction flux vector `j^-(x)`. -/
noncomputable def reverseFlux (x : Fin N_X → ℝ) (e : Fin N_e) : ℝ :=
  C.kMinus e * ∑ i : Fin N_v, C.incidenceNeg i e * C.forwardNetwork.complexMonomial x i

theorem reverseFlux_def (x : Fin N_X → ℝ) (e : Fin N_e) :
    C.reverseFlux x e =
      C.kMinus e * ∑ i : Fin N_v, C.incidenceNeg i e * C.forwardNetwork.complexMonomial x i := rfl

/-- Net mass-action flux vector `j(x) = j^+(x) - j^-(x)`. -/
noncomputable def netFlux (x : Fin N_X → ℝ) (e : Fin N_e) : ℝ :=
  C.forwardFlux x e - C.reverseFlux x e

theorem netFlux_def (x : Fin N_X → ℝ) (e : Fin N_e) :
    C.netFlux x e = C.forwardFlux x e - C.reverseFlux x e := rfl

/-- Chemical rate equation (CRE) drift vector `S j(x)`. -/
noncomputable def creDrift (x : Fin N_X → ℝ) : Fin N_X → ℝ :=
  C.stoichiometricMatrix *ᵥ C.netFlux x

theorem creDrift_def (x : Fin N_X → ℝ) :
    C.creDrift x = C.stoichiometricMatrix *ᵥ C.netFlux x := rfl

/-- Thermodynamic force vector `f_e(x) = \frac{1}{2} \ln(j_e^+(x) / j_e^-(x))`. -/
noncomputable def force (x : Fin N_X → ℝ) (e : Fin N_e) : ℝ :=
  (1 / 2 : ℝ) * Real.log (C.forwardFlux x e / C.reverseFlux x e)

theorem force_def (x : Fin N_X → ℝ) (e : Fin N_e) :
    C.force x e = (1 / 2 : ℝ) * Real.log (C.forwardFlux x e / C.reverseFlux x e) := rfl

/-- Frenetic activity vector `\omega_e(x) = 2 \sqrt{j_e^+(x) j_e^-(x)}`. -/
noncomputable def freneticActivity (x : Fin N_X → ℝ) (e : Fin N_e) : ℝ :=
  2 * Real.sqrt (C.forwardFlux x e * C.reverseFlux x e)

theorem freneticActivity_def (x : Fin N_X → ℝ) (e : Fin N_e) :
    C.freneticActivity x e = 2 * Real.sqrt (C.forwardFlux x e * C.reverseFlux x e) := rfl

/-- Equilibrium concentration set `V_{\mathrm{eq}} = \{ x > 0 \mid j(x) = 0 \}`. -/
def equilibriumSet : Set (Fin N_X → ℝ) :=
  {x | (∀ j, 0 < x j) ∧ C.netFlux x = 0}

theorem mem_equilibriumSet_iff (x : Fin N_X → ℝ) :
    x ∈ C.equilibriumSet ↔ (∀ j, 0 < x j) ∧ C.netFlux x = 0 := Iff.rfl

/-- Detailed balance condition (DBC) at reference equilibrium state `x_{\mathrm{eq}} > 0`:
`\ln(k_e^+ / k_e^-) = (S^\intercal \ln x_{\mathrm{eq}})_e` for all `e`. -/
noncomputable def SatisfiesDetailedBalance (xEq : Fin N_X → ℝ) : Prop :=
  (∀ j, 0 < xEq j) ∧
    ∀ e : Fin N_e,
      Real.log (C.kPlus e / C.kMinus e) = (C.stoichiometricMatrixᵀ *ᵥ fun j ↦ Real.log (xEq j)) e

theorem satisfiesDetailedBalance_def (xEq : Fin N_X → ℝ) :
    C.SatisfiesDetailedBalance xEq ↔
      (∀ j, 0 < xEq j) ∧
        ∀ e : Fin N_e,
          Real.log (C.kPlus e / C.kMinus e) =
            (C.stoichiometricMatrixᵀ *ᵥ fun j ↦ Real.log (xEq j)) e := Iff.rfl

end HypergraphCRN

/-! ## Dissipation Function, Divergences, and Natural Gradient Steps -/

section DivergencesAndNG

variable {n m : ℕ}

/-- Convex dissipation potential `\Psi^*_\omega(f) = \sum_e \omega_e (\cosh(f_e) - 1)`. -/
noncomputable def dissipationPotentialStar (omega f : Fin m → ℝ) : ℝ :=
  ∑ e : Fin m, omega e * (Real.cosh (f e) - 1)

theorem dissipationPotentialStar_def (omega f : Fin m → ℝ) :
    dissipationPotentialStar omega f = ∑ e : Fin m, omega e * (Real.cosh (f e) - 1) := rfl

/-- Gradient `\partial_f \Psi^*_\omega(f) = \omega \circ \sinh(f)` of the dissipation
potential. -/
noncomputable def gradDissipationPotentialStar (omega f : Fin m → ℝ) (e : Fin m) : ℝ :=
  omega e * Real.sinh (f e)

theorem gradDissipationPotentialStar_def (omega f : Fin m → ℝ) (e : Fin m) :
    gradDissipationPotentialStar omega f e = omega e * Real.sinh (f e) := rfl

/-- Bregman divergence `D_\phi(x \Vert y) = \phi(x) - \phi(y) - \langle x - y, g_y \rangle`
associated to potential `\phi` and gradient vector `g_y = \nabla\phi(y)`. -/
def bregmanDiv (phi : (Fin n → ℝ) → ℝ) (gradPhiY x y : Fin n → ℝ) : ℝ :=
  phi x - phi y - ∑ i : Fin n, (x i - y i) * gradPhiY i

theorem bregmanDiv_def (phi : (Fin n → ℝ) → ℝ) (gradPhiY x y : Fin n → ℝ) :
    bregmanDiv phi gradPhiY x y =
      phi x - phi y - ∑ i : Fin n, (x i - y i) * gradPhiY i := rfl

/-- Parameterized KL potential `\phi_{\mathrm{KL}}^{(\alpha)}(x) = \sum_i x_i (\ln x_i - \alpha)`.
-/
noncomputable def klPotentialAlpha (alpha : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * (Real.log (x i) - alpha)

theorem klPotentialAlpha_def (alpha : ℝ) (x : Fin n → ℝ) :
    klPotentialAlpha alpha x = ∑ i : Fin n, x i * (Real.log (x i) - alpha) := rfl

/-- Gradient `\nabla \phi_{\mathrm{KL}}^{(\alpha)}(y)_i = \ln y_i - \alpha + 1`. -/
noncomputable def gradKlPotentialAlpha (alpha : ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.log (y i) - alpha + 1

theorem gradKlPotentialAlpha_def (alpha : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    gradKlPotentialAlpha alpha y i = Real.log (y i) - alpha + 1 := rfl

/-- Unnormalized Kullback--Leibler divergence `D_{\mathrm{KL}}(x \Vert y) = \sum_i (x_i \ln(x_i/y_i)
- x_i + y_i)`. -/
noncomputable def klDivVec (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, Optimization.klDivergenceScalar (x i) (y i)

theorem klDivVec_def (x y : Fin n → ℝ) :
    klDivVec x y = ∑ i : Fin n, Optimization.klDivergenceScalar (x i) (y i) := rfl

/-- Gradient `\nabla_x D_{\mathrm{KL}}(x \Vert y)_i = \ln x_i - \ln y_i`. -/
noncomputable def gradKlDivVec (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.log (x i) - Real.log (y i)

theorem gradKlDivVec_def (x y : Fin n → ℝ) (i : Fin n) :
    gradKlDivVec x y i = Real.log (x i) - Real.log (y i) := rfl

/-- Squared Euclidean (`L^2`) potential `\phi_{L^2}(x) = \sum_i x_i^2`. -/
def l2Potential (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2

theorem l2Potential_def (x : Fin n → ℝ) :
    l2Potential x = ∑ i : Fin n, (x i) ^ 2 := rfl

/-- Gradient `\nabla \phi_{L^2}(y)_i = 2 y_i`. -/
def gradL2Potential (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  2 * y i

theorem gradL2Potential_def (y : Fin n → ℝ) (i : Fin n) :
    gradL2Potential y i = 2 * y i := rfl

/-- Diagonal KL Hessian `G_{\phi_{\mathrm{KL}}}(x) = \mathrm{diag}(1/x_1, \dots, 1/x_n)`. -/
noncomputable def klHessian (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ (x i)⁻¹

theorem klHessian_def (x : Fin n → ℝ) :
    klHessian x = Matrix.diagonal fun i ↦ (x i)⁻¹ := rfl

/-- Inverse diagonal KL Hessian `G_{\phi_{\mathrm{KL}}}(x)^{-1} = \mathrm{diag}(x_1, \dots, x_n)`.
-/
def klInvHessian (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal x

theorem klInvHessian_def (x : Fin n → ℝ) :
    klInvHessian x = Matrix.diagonal x := rfl

/-- Natural gradient displacement vector `\Delta x(\epsilon)` from Eq. (4.14):
`-\sqrt{\epsilon / (g^\intercal G^{-1} g)} G^{-1} g`. -/
noncomputable def naturalGradientStep (GInv : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    (eps : ℝ) : Fin n → ℝ :=
  (-Real.sqrt (eps / dotProduct g (GInv *ᵥ g))) • (GInv *ᵥ g)

theorem naturalGradientStep_def (GInv : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (eps : ℝ) :
    naturalGradientStep GInv g eps =
      (-Real.sqrt (eps / dotProduct g (GInv *ᵥ g))) • (GInv *ᵥ g) := rfl

/-- Newton update `x_{t+1} = x_t - G^{-1} g`. -/
def newtonUpdate (x : Fin n → ℝ) (GInv : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) : Fin n → ℝ :=
  x - GInv *ᵥ g

theorem newtonUpdate_def (x : Fin n → ℝ) (GInv : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    newtonUpdate x GInv g = x - GInv *ᵥ g := rfl

/-- Entrywise absolute value vector `\|v\|_{\mathrm{abs}} = (|v_1|, \dots, |v_n|)`. -/
def absVec (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  |v i|

theorem absVec_def (v : Fin n → ℝ) (i : Fin n) : absVec v i = |v i| := rfl

/-- Constant vector repeating the Euclidean (`L^2`) norm `\|v\|_2` across `m` coordinates,
corresponding to `\|v\|_{\mathrm{F}}^{N_X \to N_e}` in Eq. (5.7). -/
noncomputable def frobeniusBroadcast (v : Fin n → ℝ) (_e : Fin m) : ℝ :=
  ‖Matrix.replicateCol (Fin 1) v‖

theorem frobeniusBroadcast_def (v : Fin n → ℝ) (e : Fin m) :
    frobeniusBroadcast v e = ‖Matrix.replicateCol (Fin 1) v‖ := rfl

/-- Upper-bound stoichiometric matrix `S_{\mathrm{ub}} \in \mathbb{R}^{N_X \times N_e}` with
constant entry `m` (Eq. (5.13)). -/
def upperBoundStoichiometricMatrix (N_X N_e m : ℕ) : Matrix (Fin N_X) (Fin N_e) ℝ :=
  Matrix.of fun _ _ ↦ (m : ℝ)

theorem upperBoundStoichiometricMatrix_def (N_X N_e m : ℕ) :
    upperBoundStoichiometricMatrix N_X N_e m = Matrix.of fun _ _ ↦ (m : ℝ) := rfl

@[simp, grind =]
theorem upperBoundStoichiometricMatrix_apply (N_X N_e m : ℕ) (i : Fin N_X) (e : Fin N_e) :
    upperBoundStoichiometricMatrix N_X N_e m i e = (m : ℝ) := rfl

/-- Indicator-switched upper-bound activity exponent matrix `R_{\mathrm{ub}}(x)` from Eq. (5.14):
`[R_{\mathrm{ub}}]_{i,e} = \mathbb{1}[x_i \le 1] \min_{i'} R_{i',e} + \mathbb{1}[x_i > 1]
\max_{i'} R_{i',e}`. -/
noncomputable def upperBoundActivityExponentMatrix {N_X N_e : ℕ} [NeZero N_X]
    (R : Matrix (Fin N_X) (Fin N_e) ℝ) (x : Fin N_X → ℝ)
    (i : Fin N_X) (e : Fin N_e) : ℝ :=
  if x i ≤ 1 then
    Finset.univ.inf' Finset.univ_nonempty (fun i' : Fin N_X ↦ R i' e)
  else
    Finset.univ.sup' Finset.univ_nonempty (fun i' : Fin N_X ↦ R i' e)

theorem upperBoundActivityExponentMatrix_def {N_X N_e : ℕ} [NeZero N_X]
    (R : Matrix (Fin N_X) (Fin N_e) ℝ) (x : Fin N_X → ℝ)
    (i : Fin N_X) (e : Fin N_e) :
    upperBoundActivityExponentMatrix R x i e =
      if x i ≤ 1 then
        Finset.univ.inf' Finset.univ_nonempty (fun i' : Fin N_X ↦ R i' e)
      else
        Finset.univ.sup' Finset.univ_nonempty (fun i' : Fin N_X ↦ R i' e) := rfl

/-- Upper-bound frenetic activity `\omega_{\mathrm{ub}}(x)` from Eq. (5.16):
`[\omega_{\mathrm{ub}}(x)]_e = 2 \sqrt{k_e^+ k_e^-} \prod_i x_i^{[R_{\mathrm{ub}}]_{i,e} / 2}`. -/
noncomputable def upperBoundFreneticActivity {N_X N_v N_e : ℕ} [NeZero N_X]
    (C : HypergraphCRN N_X N_v N_e) (x : Fin N_X → ℝ) (e : Fin N_e) : ℝ :=
  2 * Real.sqrt (C.kPlus e * C.kMinus e) *
    ∏ i : Fin N_X, (x i) ^ (upperBoundActivityExponentMatrix C.activityExponentMatrix x i e / 2)

theorem upperBoundFreneticActivity_def {N_X N_v N_e : ℕ} [NeZero N_X]
    (C : HypergraphCRN N_X N_v N_e) (x : Fin N_X → ℝ) (e : Fin N_e) :
    upperBoundFreneticActivity C x e =
      2 * Real.sqrt (C.kPlus e * C.kMinus e) *
        ∏ i : Fin N_X,
          (x i) ^ (upperBoundActivityExponentMatrix C.activityExponentMatrix x i e / 2) := rfl

end DivergencesAndNG

end Papers.arxiv_2309_10334

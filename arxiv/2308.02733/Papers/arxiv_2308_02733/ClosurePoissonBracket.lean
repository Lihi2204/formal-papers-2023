module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, "Variable-moment fluid
   closures with Hamiltonian structure", arXiv:2308.02733 (v1),
   https://arxiv.org/abs/2308.02733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02733.ComomentLieAlgebra
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic

/-!
# Direct-Sum Fluid Closure Poisson Bracket and Jacobi Identity

This module formalizes the general direct-sum fluid closure Poisson bracket from Section 4
(`\label{sec:PB}`) of J. W. Burby, *"Variable-moment fluid closures with Hamiltonian structure"*
(`arXiv:2308.02733v1`), covering the canonical bracket $\{\cdot, \cdot\}_0$ on
$C(Q) \times C^*(Q)$, the Lie-Poisson bracket $\{\cdot, \cdot\}_1^{m_0}$ on
$\mathcal{M}_1^{m_0} = (\mathcal{C}_1^{m_0})^*$, the direct-sum closure Poisson bracket
$\{\cdot, \cdot\}_{m_0}$ (Eq. `\eqref{fundamental_bracket}`) on
$P_{m_0} = C(Q) \times C^*(Q) \times \mathcal{M}_1^{m_0}$, and the Jacobi identity via Theorem 2
and second-variation symmetry. Explicit $m_0 = 0, 1, 2$ specializations and Section 5 collective
Hamiltonian derivations live in `ClosureBracketSpecializations`. All theorems are proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.02733».canonicalBracket0Dual`,
  `Papers.«arxiv-2308.02733».canonicalBracket0Smooth`: canonical Poisson bracket
  $\{\cdot, \cdot\}_0$ on $C(Q) \times C^*(Q)$ in dual-pairing and smooth $L^2$ integral forms.
* `Papers.«arxiv-2308.02733».MomentDual`,
  `Papers.«arxiv-2308.02733».liePoissonMomentBracketDual`,
  `Papers.«arxiv-2308.02733».liePoissonMomentBracketSmooth`: Lie-Poisson bracket
  $\{\cdot, \cdot\}_1^{m_0}$ induced by `comomentBracket m₀` from Theorem 2.
* `Papers.«arxiv-2308.02733».closurePoissonBracketDual`,
  `Papers.«arxiv-2308.02733».closurePoissonBracketSmooth`,
  `Papers.«arxiv-2308.02733».HasClosureVariationalDeriv`,
  `Papers.«arxiv-2308.02733».closurePoissonBracket_jacobi_linear`,
  `Papers.«arxiv-2308.02733».closurePoissonBracket_jacobi_of_symmSndVar`: direct-sum closure
  Poisson bracket Eq. `\eqref{fundamental_bracket}`, directional variational derivatives, and
  the Jacobi identity for linear and general $C^2$ functionals.

## Source correspondence

* Section 4 (`\label{sec:PB}`, lines 426–442): canonical bracket $\{\cdot, \cdot\}_0$,
  Lie-Poisson bracket $\{\cdot, \cdot\}_1^{m_0}$, direct-sum closure Poisson bracket
  Eq. (7), and the Jacobi identity.
-/

public section

namespace Papers.arxiv_2308_02733

open Finset Function MeasureTheory
open scoped ContDiff Manifold Topology

/-! ### Canonical Bracket $\{\cdot, \cdot\}_0$ on $C(Q) \times C^*(Q)$ -/

/-- Canonical Poisson bracket $\{F, G\}_0 = \langle \delta F/\delta\psi, \delta G/\delta n \rangle
- \langle \delta G/\delta\psi, \delta F/\delta n \rangle$ on $C(Q) \times C^*(Q)$ (line 431) in
abstract dual-pairing form. -/
def canonicalBracket0Dual {N : ℕ}
    (dψ₁ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn₁ : ConfigSpaceFunc N)
    (dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn₂ : ConfigSpaceFunc N) : ℝ :=
  dψ₁ dn₂ - dψ₂ dn₁

@[simp]
theorem canonicalBracket0Dual_apply {N : ℕ}
    (dψ₁ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn₁ : ConfigSpaceFunc N)
    (dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn₂ : ConfigSpaceFunc N) :
    canonicalBracket0Dual dψ₁ dn₁ dψ₂ dn₂ = dψ₁ dn₂ - dψ₂ dn₁ := by rfl

theorem canonicalBracket0Dual_skew {N : ℕ}
    (dψ₁ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn₁ : ConfigSpaceFunc N)
    (dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn₂ : ConfigSpaceFunc N) :
    canonicalBracket0Dual dψ₁ dn₁ dψ₂ dn₂ = -canonicalBracket0Dual dψ₂ dn₂ dψ₁ dn₁ := by
  simp [canonicalBracket0Dual]

theorem canonicalBracket0Dual_self {N : ℕ}
    (dψ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn : ConfigSpaceFunc N) :
    canonicalBracket0Dual dψ dn dψ dn = 0 := by
  simp [canonicalBracket0Dual]

/-- Canonical Poisson bracket $\{F, G\}_0$ on $C(Q) \times C^*(Q)$ using the smooth $L^2$
configuration-space integral pairing
$\int_Q (\frac{\delta F}{\delta\psi} \frac{\delta G}{\delta n} -
\frac{\delta G}{\delta\psi} \frac{\delta F}{\delta n})\,dq$. -/
noncomputable def canonicalBracket0Smooth {N : ℕ}
    (dψ₁ : ScalarField N) (dn₁ : ConfigSpaceFunc N)
    (dψ₂ : ScalarField N) (dn₂ : ConfigSpaceFunc N) : ℝ :=
  ∫ q : ConfigSpace N, (dψ₁ q * dn₂ q - dψ₂ q * dn₁ q)

@[simp]
theorem canonicalBracket0Smooth_apply {N : ℕ}
    (dψ₁ : ScalarField N) (dn₁ : ConfigSpaceFunc N)
    (dψ₂ : ScalarField N) (dn₂ : ConfigSpaceFunc N) :
    canonicalBracket0Smooth dψ₁ dn₁ dψ₂ dn₂ =
      ∫ q : ConfigSpace N, (dψ₁ q * dn₂ q - dψ₂ q * dn₁ q) := by rfl

theorem canonicalBracket0Smooth_skew {N : ℕ}
    (dψ₁ : ScalarField N) (dn₁ : ConfigSpaceFunc N)
    (dψ₂ : ScalarField N) (dn₂ : ConfigSpaceFunc N) :
    canonicalBracket0Smooth dψ₁ dn₁ dψ₂ dn₂ = -canonicalBracket0Smooth dψ₂ dn₂ dψ₁ dn₁ := by
  simp only [canonicalBracket0Smooth_apply, ← integral_neg]
  congr 1; funext q; ring

theorem canonicalBracket0Smooth_self {N : ℕ}
    (dψ : ScalarField N) (dn : ConfigSpaceFunc N) :
    canonicalBracket0Smooth dψ dn dψ dn = 0 := by
  simp [canonicalBracket0Smooth_apply]

/-- Represent an $L^2$-integrable scalar field $f$ as a linear functional in
$C^*(Q) = \mathrm{Module.Dual}\;\mathbb{R}\;C(Q)$ via $g \mapsto \int_Q f(q)\,g(q)\,dq$. -/
noncomputable def scalarFieldToDual {N : ℕ} (f : ScalarField N)
    (hf : ∀ g : ConfigSpaceFunc N, Integrable (fun q : ConfigSpace N ↦ f q * g q)) :
    Module.Dual ℝ (ConfigSpaceFunc N) where
  toFun g := ∫ q : ConfigSpace N, f q * g q
  map_add' g₁ g₂ := by
    rw [show (fun q : ConfigSpace N ↦ f q * (g₁ + g₂) q) = fun q ↦ f q * g₁ q + f q * g₂ q from
      funext fun q ↦ mul_add _ _ _]
    exact integral_add (hf g₁) (hf g₂)
  map_smul' c g := by
    rw [show (fun q : ConfigSpace N ↦ f q * (c • g) q) = fun q ↦ c * (f q * g q) from
      funext fun q ↦ by change f q * (c * g q) = _; ring, RingHom.id_apply]
    exact integral_const_mul c _

@[simp]
theorem scalarFieldToDual_apply {N : ℕ} (f : ScalarField N)
    (hf : ∀ g : ConfigSpaceFunc N, Integrable (fun q : ConfigSpace N ↦ f q * g q))
    (g : ConfigSpaceFunc N) :
    scalarFieldToDual f hf g = ∫ q : ConfigSpace N, f q * g q := by rfl

theorem canonicalBracket0Smooth_eq_dual {N : ℕ}
    (dψ₁ : ScalarField N) (dn₁ : ConfigSpaceFunc N)
    (dψ₂ : ScalarField N) (dn₂ : ConfigSpaceFunc N)
    (h₁ : ∀ g : ConfigSpaceFunc N, Integrable (fun q : ConfigSpace N ↦ dψ₁ q * g q))
    (h₂ : ∀ g : ConfigSpaceFunc N, Integrable (fun q : ConfigSpace N ↦ dψ₂ q * g q)) :
    canonicalBracket0Smooth dψ₁ dn₁ dψ₂ dn₂ =
      canonicalBracket0Dual (scalarFieldToDual dψ₁ h₁) dn₁ (scalarFieldToDual dψ₂ h₂) dn₂ :=
  integral_sub (h₁ dn₂) (h₂ dn₁)

/-! ### Lie-Poisson Bracket $\{\cdot, \cdot\}_1^{m_0}$ on $\mathcal{M}_1^{m_0}$ -/

/-- Algebraic dual space $(\mathcal{C}_n^{m_0})^*$ of smooth fluid comoment vectors, representing
distributional fluid moment vectors $\mathcal{M}_n^{m_0}$ (lines 370, 427). -/
abbrev MomentDual (N n m₀ : ℕ) := Module.Dual ℝ (SmoothComomentVec N n m₀)

/-- Lie-Poisson bracket $\{F, G\}_1^{m_0}(\bm{\mu}) =
\langle \bm{\mu}, [\delta F/\delta\bm{\mu}, \delta G/\delta\bm{\mu}]_{m_0} \rangle$ on
$(\mathcal{C}_1^{m_0})^*$ induced by `comomentBracket m₀` (Theorem 2). -/
noncomputable def liePoissonMomentBracketDual {N m₀ : ℕ} (μ : MomentDual N 1 m₀)
    (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀) : ℝ := μ (comomentBracket m₀ dμ₁ dμ₂)

@[simp]
theorem liePoissonMomentBracketDual_apply {N m₀ : ℕ} (μ : MomentDual N 1 m₀)
    (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀) :
    liePoissonMomentBracketDual μ dμ₁ dμ₂ = μ (comomentBracket m₀ dμ₁ dμ₂) := by rfl

theorem liePoissonMomentBracketDual_skew {N m₀ : ℕ} (μ : MomentDual N 1 m₀)
    (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀) :
    liePoissonMomentBracketDual μ dμ₁ dμ₂ = -liePoissonMomentBracketDual μ dμ₂ dμ₁ := by
  rw [liePoissonMomentBracketDual_apply, liePoissonMomentBracketDual_apply,
    ← comomentBracket_def, ← comomentBracket_def, ← lie_skew dμ₁ dμ₂, map_neg]

theorem liePoissonMomentBracketDual_self {N m₀ : ℕ} (μ : MomentDual N 1 m₀)
    (dμ : SmoothComomentVec N 1 m₀) : liePoissonMomentBracketDual μ dμ dμ = 0 := by
  simp only [liePoissonMomentBracketDual_apply, ← comomentBracket_def, lie_self, map_zero]

theorem liePoissonMomentBracketDual_jacobi {N m₀ : ℕ} (μ : MomentDual N 1 m₀)
    (C₁ C₂ C₃ : SmoothComomentVec N 1 m₀) :
    liePoissonMomentBracketDual μ C₁ (comomentBracket m₀ C₂ C₃) +
      liePoissonMomentBracketDual μ C₂ (comomentBracket m₀ C₃ C₁) +
      liePoissonMomentBracketDual μ C₃ (comomentBracket m₀ C₁ C₂) = 0 := by
  simp only [liePoissonMomentBracketDual_apply, ← map_add, theorem2_comoment_jacobi, map_zero]

/-- Smooth-density form of the Lie-Poisson bracket $\{F, G\}_1^{m_0}(\bm{\mu}) =
\langle \bm{\mu}, [\delta F/\delta\bm{\mu}, \delta G/\delta\bm{\mu}]_{m_0} \rangle$ for
$\bm{\mu} \in \mathcal{M}_1^{m_0}$ evaluated against `momentComomentPairing`. -/
noncomputable def liePoissonMomentBracketSmooth {N m₀ : ℕ} (μ : FluidMomentVec N 1 m₀)
    (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀) : ℝ :=
  momentComomentPairing μ (comomentBracket m₀ dμ₁ dμ₂)

@[simp]
theorem liePoissonMomentBracketSmooth_apply {N m₀ : ℕ} (μ : FluidMomentVec N 1 m₀)
    (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀) :
    liePoissonMomentBracketSmooth μ dμ₁ dμ₂ =
      momentComomentPairing μ (comomentBracket m₀ dμ₁ dμ₂) := by rfl

theorem liePoissonMomentBracketSmooth_skew {N m₀ : ℕ} (μ : FluidMomentVec N 1 m₀)
    (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀) :
    liePoissonMomentBracketSmooth μ dμ₁ dμ₂ = -liePoissonMomentBracketSmooth μ dμ₂ dμ₁ := by
  rw [liePoissonMomentBracketSmooth_apply, liePoissonMomentBracketSmooth_apply,
    ← comomentBracket_def, ← comomentBracket_def, ← lie_skew dμ₁ dμ₂, ← neg_one_smul ℝ,
    momentComomentPairing_smul_right, neg_one_mul]

/-- View an integrable smooth fluid moment vector $\bm{M} \in \mathcal{M}_n^{m_0}$ as an
element of `MomentDual N n m₀` via `momentComomentPairing`. -/
noncomputable def momentVecToDual {N n m₀ : ℕ} (M : FluidMomentVec N n m₀)
    (hM : ∀ (C : SmoothComomentVec N n m₀) (k : Finset.Icc n m₀),
      Integrable (tensorContraction (M k).val (C k).val)) : MomentDual N n m₀ where
  toFun C := momentComomentPairing M C
  map_add' C₁ C₂ := momentComomentPairing_add_right M C₁ C₂ (hM C₁) (hM C₂)
  map_smul' c C := by rw [RingHom.id_apply]; exact momentComomentPairing_smul_right M c C

@[simp]
theorem momentVecToDual_apply {N n m₀ : ℕ} (M : FluidMomentVec N n m₀)
    (hM : ∀ (C : SmoothComomentVec N n m₀) (k : Finset.Icc n m₀),
      Integrable (tensorContraction (M k).val (C k).val))
    (C : SmoothComomentVec N n m₀) :
    momentVecToDual M hM C = momentComomentPairing M C := by rfl

theorem liePoissonMomentBracketSmooth_eq_dual {N m₀ : ℕ} (μ : FluidMomentVec N 1 m₀)
    (hμ : ∀ (C : SmoothComomentVec N 1 m₀) (k : Finset.Icc 1 m₀),
      Integrable (tensorContraction (μ k).val (C k).val))
    (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀) :
    liePoissonMomentBracketSmooth μ dμ₁ dμ₂ =
      liePoissonMomentBracketDual (momentVecToDual μ hμ) dμ₁ dμ₂ := by rfl

/-! ### Direct-Sum Closure Poisson Bracket Eq. `\eqref{fundamental_bracket}` and Jacobi -/

/-- Dual-space realization of the closure phase space
$P_{m_0} = C(Q) \times C^*(Q) \times \mathcal{M}_1^{m_0}$ (line 356). -/
abbrev ClosurePhaseSpaceDual (N m₀ : ℕ) :=
  ConfigSpaceFunc N × Module.Dual ℝ (ConfigSpaceFunc N) × MomentDual N 1 m₀

/-- Cotangent / variational-gradient space $C^*(Q) \times C(Q) \times \mathcal{C}_1^{m_0}$ for
functionals on `ClosurePhaseSpaceDual N m₀`. -/
abbrev ClosureCotangent (N m₀ : ℕ) :=
  Module.Dual ℝ (ConfigSpaceFunc N) × ConfigSpaceFunc N × SmoothComomentVec N 1 m₀

/-- Canonical duality pairing between a variational gradient
$(\delta F/\delta\psi, \delta F/\delta n, \delta F/\delta\bm{\mu})$ and a perturbation
$(\delta\psi, \delta n, \delta\bm{\mu})$ in `ClosurePhaseSpaceDual N m₀`. -/
def closurePairing {N m₀ : ℕ} (ξ : ClosureCotangent N m₀)
    (δx : ClosurePhaseSpaceDual N m₀) : ℝ :=
  ξ.1 δx.1 + δx.2.1 ξ.2.1 + δx.2.2 ξ.2.2

@[simp]
theorem closurePairing_apply {N m₀ : ℕ} (ξ : ClosureCotangent N m₀)
    (δx : ClosurePhaseSpaceDual N m₀) :
    closurePairing ξ δx = ξ.1 δx.1 + δx.2.1 ξ.2.1 + δx.2.2 ξ.2.2 := by rfl

/-- Direct-sum closure Poisson bracket Eq. `\eqref{fundamental_bracket}` on
$P_{m_0} = (C(Q) \times C^*(Q)) \times \mathcal{M}_1^{m_0}$ in dual-pairing form:
$\{F, G\}_{m_0} = \{F, G\}_0 + \{F, G\}_1^{m_0}$. -/
noncomputable def closurePoissonBracketDual {N m₀ : ℕ} (μ : MomentDual N 1 m₀)
    (dψ₁ dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn₁ dn₂ : ConfigSpaceFunc N)
    (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀) : ℝ :=
  canonicalBracket0Dual dψ₁ dn₁ dψ₂ dn₂ + liePoissonMomentBracketDual μ dμ₁ dμ₂

@[simp]
theorem closurePoissonBracketDual_apply {N m₀ : ℕ} (μ : MomentDual N 1 m₀)
    (dψ₁ dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn₁ dn₂ : ConfigSpaceFunc N)
    (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀) :
    closurePoissonBracketDual μ dψ₁ dψ₂ dn₁ dn₂ dμ₁ dμ₂ =
      canonicalBracket0Dual dψ₁ dn₁ dψ₂ dn₂ + liePoissonMomentBracketDual μ dμ₁ dμ₂ := by rfl

/-- Direct-sum closure Poisson bracket Eq. `\eqref{fundamental_bracket}` in smooth $L^2$
integral form for $\bm{\mu} \in \mathcal{M}_1^{m_0}$. -/
noncomputable def closurePoissonBracketSmooth {N m₀ : ℕ} (μ : FluidMomentVec N 1 m₀)
    (dψ₁ dψ₂ : ScalarField N) (dn₁ dn₂ : ConfigSpaceFunc N)
    (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀) : ℝ :=
  canonicalBracket0Smooth dψ₁ dn₁ dψ₂ dn₂ + liePoissonMomentBracketSmooth μ dμ₁ dμ₂

@[simp]
theorem closurePoissonBracketSmooth_apply {N m₀ : ℕ} (μ : FluidMomentVec N 1 m₀)
    (dψ₁ dψ₂ : ScalarField N) (dn₁ dn₂ : ConfigSpaceFunc N)
    (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀) :
    closurePoissonBracketSmooth μ dψ₁ dψ₂ dn₁ dn₂ dμ₁ dμ₂ =
      canonicalBracket0Smooth dψ₁ dn₁ dψ₂ dn₂ + liePoissonMomentBracketSmooth μ dμ₁ dμ₂ := by rfl

theorem closurePoissonBracketDual_skew {N m₀ : ℕ} (μ : MomentDual N 1 m₀)
    (dψ₁ dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn₁ dn₂ : ConfigSpaceFunc N)
    (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀) :
    closurePoissonBracketDual μ dψ₁ dψ₂ dn₁ dn₂ dμ₁ dμ₂ =
      -closurePoissonBracketDual μ dψ₂ dψ₁ dn₂ dn₁ dμ₂ dμ₁ := by
  rw [closurePoissonBracketDual_apply, closurePoissonBracketDual_apply,
    canonicalBracket0Dual_skew, liePoissonMomentBracketDual_skew]
  ring

theorem closurePoissonBracketSmooth_skew {N m₀ : ℕ} (μ : FluidMomentVec N 1 m₀)
    (dψ₁ dψ₂ : ScalarField N) (dn₁ dn₂ : ConfigSpaceFunc N)
    (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀) :
    closurePoissonBracketSmooth μ dψ₁ dψ₂ dn₁ dn₂ dμ₁ dμ₂ =
      -closurePoissonBracketSmooth μ dψ₂ dψ₁ dn₂ dn₁ dμ₂ dμ₁ := by
  rw [closurePoissonBracketSmooth_apply, closurePoissonBracketSmooth_apply,
    canonicalBracket0Smooth_skew, liePoissonMomentBracketSmooth_skew]; ring

theorem closurePoissonBracketSmooth_eq_dual {N m₀ : ℕ} (μ : FluidMomentVec N 1 m₀)
    (hμ : ∀ (C : SmoothComomentVec N 1 m₀) (k : Finset.Icc 1 m₀),
      Integrable (tensorContraction (μ k).val (C k).val))
    (dψ₁ dψ₂ : ScalarField N) (dn₁ dn₂ : ConfigSpaceFunc N)
    (h₁ : ∀ g : ConfigSpaceFunc N, Integrable (fun q : ConfigSpace N ↦ dψ₁ q * g q))
    (h₂ : ∀ g : ConfigSpaceFunc N, Integrable (fun q : ConfigSpace N ↦ dψ₂ q * g q))
    (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀) :
    closurePoissonBracketSmooth μ dψ₁ dψ₂ dn₁ dn₂ dμ₁ dμ₂ =
      closurePoissonBracketDual (momentVecToDual μ hμ)
        (scalarFieldToDual dψ₁ h₁) (scalarFieldToDual dψ₂ h₂) dn₁ dn₂ dμ₁ dμ₂ := by
  rw [closurePoissonBracketSmooth_apply, closurePoissonBracketDual_apply,
    canonicalBracket0Smooth_eq_dual, liePoissonMomentBracketSmooth_eq_dual]

/-- Directional variational derivative predicate for a functional
$F : C(Q) \times C^*(Q) \times (\mathcal{C}_1^{m_0})^* \to \mathbb{R}$ at
$x = (\psi, n, \bm{\mu})$: $\left.\frac{d}{dt}\right|_{t=0} F(x + t\,\delta x) =
\langle \delta F/\delta\psi, \delta\psi \rangle + \langle \delta n, \delta F/\delta n \rangle +
\langle \delta\bm{\mu}, \delta F/\delta\bm{\mu} \rangle$ for every perturbation $\delta x$. -/
def HasClosureVariationalDeriv {N m₀ : ℕ}
    (F : ClosurePhaseSpaceDual N m₀ → ℝ) (x : ClosurePhaseSpaceDual N m₀)
    (dψ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn : ConfigSpaceFunc N)
    (dμ : SmoothComomentVec N 1 m₀) : Prop :=
  ∀ δx : ClosurePhaseSpaceDual N m₀,
    HasDerivAt (fun t : ℝ ↦ F (x + t • δx)) (dψ δx.1 + δx.2.1 dn + δx.2.2 dμ) 0

theorem hasClosureVariationalDeriv_iff {N m₀ : ℕ}
    (F : ClosurePhaseSpaceDual N m₀ → ℝ) (x : ClosurePhaseSpaceDual N m₀)
    (dψ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn : ConfigSpaceFunc N)
    (dμ : SmoothComomentVec N 1 m₀) :
    HasClosureVariationalDeriv F x dψ dn dμ ↔
      ∀ δx : ClosurePhaseSpaceDual N m₀,
        HasDerivAt (fun t : ℝ ↦ F (x + t • δx)) (dψ δx.1 + δx.2.1 dn + δx.2.2 dμ) 0 := Iff.rfl

/-- Hamiltonian vector field $X_G(x) = (\delta G/\delta n, -\delta G/\delta\psi,
\mathrm{ad}^*_{\delta G/\delta\bm{\mu}} \bm{\mu})$ on `ClosurePhaseSpaceDual N m₀`. -/
noncomputable def closureHamVecField {N m₀ : ℕ} (x : ClosurePhaseSpaceDual N m₀)
    (dψ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn : ConfigSpaceFunc N)
    (dμ : SmoothComomentVec N 1 m₀) : ClosurePhaseSpaceDual N m₀ :=
  (dn, -dψ,
    { toFun := fun C ↦ x.2.2 (comomentBracket m₀ C dμ)
      map_add' := fun _ _ ↦ by simp only [← comomentBracket_def, add_lie, map_add]
      map_smul' := fun _ _ ↦ by
        simp only [← comomentBracket_def, smul_lie, map_smul, RingHom.id_apply] })

@[simp]
theorem closureHamVecField_fst {N m₀ : ℕ} (x : ClosurePhaseSpaceDual N m₀)
    (dψ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn : ConfigSpaceFunc N)
    (dμ : SmoothComomentVec N 1 m₀) : (closureHamVecField x dψ dn dμ).1 = dn := by rfl

@[simp]
theorem closureHamVecField_snd_fst {N m₀ : ℕ} (x : ClosurePhaseSpaceDual N m₀)
    (dψ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn : ConfigSpaceFunc N)
    (dμ : SmoothComomentVec N 1 m₀) : (closureHamVecField x dψ dn dμ).2.1 = -dψ := by rfl

@[simp]
theorem closureHamVecField_snd_snd {N m₀ : ℕ} (x : ClosurePhaseSpaceDual N m₀)
    (dψ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn : ConfigSpaceFunc N)
    (dμ : SmoothComomentVec N 1 m₀) (C : SmoothComomentVec N 1 m₀) :
    (closureHamVecField x dψ dn dμ).2.2 C = x.2.2 (comomentBracket m₀ C dμ) := by rfl

theorem closurePairing_closureHamVecField {N m₀ : ℕ} (x : ClosurePhaseSpaceDual N m₀)
    (dψ₁ dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn₁ dn₂ : ConfigSpaceFunc N)
    (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀) :
    closurePairing (dψ₁, dn₁, dμ₁) (closureHamVecField x dψ₂ dn₂ dμ₂) =
      closurePoissonBracketDual x.2.2 dψ₁ dψ₂ dn₁ dn₂ dμ₁ dμ₂ := by
  simp only [closurePairing_apply, closureHamVecField_fst, closureHamVecField_snd_fst,
    closureHamVecField_snd_snd, LinearMap.neg_apply, closurePoissonBracketDual_apply,
    canonicalBracket0Dual_apply, liePoissonMomentBracketDual_apply]; ring

theorem closureBracket_eq_deriv_along_hamVec {N m₀ : ℕ}
    {F : ClosurePhaseSpaceDual N m₀ → ℝ} {x : ClosurePhaseSpaceDual N m₀}
    {dψ₁ dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N)} {dn₁ dn₂ : ConfigSpaceFunc N}
    {dμ₁ dμ₂ : SmoothComomentVec N 1 m₀}
    (hF : HasClosureVariationalDeriv F x dψ₁ dn₁ dμ₁) :
    HasDerivAt (fun t : ℝ ↦ F (x + t • closureHamVecField x dψ₂ dn₂ dμ₂))
      (closurePoissonBracketDual x.2.2 dψ₁ dψ₂ dn₁ dn₂ dμ₁ dμ₂) 0 := by
  simpa only [← closurePairing_closureHamVecField, closurePairing_apply] using
    hF (closureHamVecField x dψ₂ dn₂ dμ₂)

/-- Linear functional $L(\psi, n, \bm{\mu}) =
\langle a_\psi, \psi \rangle + \langle n, a_n \rangle + \langle \bm{\mu}, a_{\bm{\mu}} \rangle$
on `ClosurePhaseSpaceDual N m₀`. -/
def linearClosureFunctional {N m₀ : ℕ}
    (aψ : Module.Dual ℝ (ConfigSpaceFunc N)) (an : ConfigSpaceFunc N)
    (aμ : SmoothComomentVec N 1 m₀) (x : ClosurePhaseSpaceDual N m₀) : ℝ :=
  aψ x.1 + x.2.1 an + x.2.2 aμ

theorem hasClosureVariationalDeriv_linear {N m₀ : ℕ}
    (aψ : Module.Dual ℝ (ConfigSpaceFunc N)) (an : ConfigSpaceFunc N)
    (aμ : SmoothComomentVec N 1 m₀) (x : ClosurePhaseSpaceDual N m₀) :
    HasClosureVariationalDeriv (linearClosureFunctional aψ an aμ) x aψ an aμ := by
  intro δx
  rw [show (fun t : ℝ ↦ linearClosureFunctional aψ an aμ (x + t • δx)) = fun t : ℝ ↦
      (aψ x.1 + x.2.1 an + x.2.2 aμ) + t * (aψ δx.1 + δx.2.1 an + δx.2.2 aμ) from
    funext fun t ↦ by
      simp only [linearClosureFunctional, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul]
      ring]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (aψ δx.1 + δx.2.1 an + δx.2.2 aμ)).const_add
    (aψ x.1 + x.2.1 an + x.2.2 aμ)

theorem hasClosureVariationalDeriv_bracket_linear {N m₀ : ℕ}
    (aψ₁ aψ₂ : Module.Dual ℝ (ConfigSpaceFunc N)) (an₁ an₂ : ConfigSpaceFunc N)
    (aμ₁ aμ₂ : SmoothComomentVec N 1 m₀) (x : ClosurePhaseSpaceDual N m₀) :
    HasClosureVariationalDeriv
      (fun y : ClosurePhaseSpaceDual N m₀ ↦
        closurePoissonBracketDual y.2.2 aψ₁ aψ₂ an₁ an₂ aμ₁ aμ₂)
      x 0 0 (comomentBracket m₀ aμ₁ aμ₂) := by
  intro δx
  rw [show (fun t : ℝ ↦ closurePoissonBracketDual (x + t • δx).2.2 aψ₁ aψ₂ an₁ an₂ aμ₁ aμ₂) =
      fun t : ℝ ↦ closurePoissonBracketDual x.2.2 aψ₁ aψ₂ an₁ an₂ aμ₁ aμ₂ +
        t * ((0 : Module.Dual ℝ (ConfigSpaceFunc N)) δx.1 + δx.2.1 (0 : ConfigSpaceFunc N) +
          δx.2.2 (comomentBracket m₀ aμ₁ aμ₂)) from funext fun t ↦ by
      simp only [closurePoissonBracketDual_apply, canonicalBracket0Dual_apply,
        liePoissonMomentBracketDual_apply, Prod.snd_add, Prod.smul_snd, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, map_zero, zero_add]; ring]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add
    (closurePoissonBracketDual x.2.2 aψ₁ aψ₂ an₁ an₂ aμ₁ aμ₂)

/-- **Direct-sum Jacobi identity for linear functionals** on `ClosurePhaseSpaceDual N m₀`,
using Theorem 2 (`theorem2_comoment_jacobi`) and the directional variational derivatives of
`{Fᵢ, Fⱼ}`. -/
theorem closurePoissonBracket_jacobi_linear {N m₀ : ℕ}
    (aψ₁ aψ₂ aψ₃ : Module.Dual ℝ (ConfigSpaceFunc N)) (an₁ an₂ an₃ : ConfigSpaceFunc N)
    (aμ₁ aμ₂ aμ₃ : SmoothComomentVec N 1 m₀) (x : ClosurePhaseSpaceDual N m₀) :
    let F₁ := linearClosureFunctional aψ₁ an₁ aμ₁
    let F₂ := linearClosureFunctional aψ₂ an₂ aμ₂
    let F₃ := linearClosureFunctional aψ₃ an₃ aμ₃
    let F₂₃ := fun y : ClosurePhaseSpaceDual N m₀ ↦
      closurePoissonBracketDual y.2.2 aψ₂ aψ₃ an₂ an₃ aμ₂ aμ₃
    let F₃₁ := fun y : ClosurePhaseSpaceDual N m₀ ↦
      closurePoissonBracketDual y.2.2 aψ₃ aψ₁ an₃ an₁ aμ₃ aμ₁
    let F₁₂ := fun y : ClosurePhaseSpaceDual N m₀ ↦
      closurePoissonBracketDual y.2.2 aψ₁ aψ₂ an₁ an₂ aμ₁ aμ₂
    HasClosureVariationalDeriv F₁ x aψ₁ an₁ aμ₁ ∧
      HasClosureVariationalDeriv F₂ x aψ₂ an₂ aμ₂ ∧
      HasClosureVariationalDeriv F₃ x aψ₃ an₃ aμ₃ ∧
      HasClosureVariationalDeriv F₂₃ x 0 0 (comomentBracket m₀ aμ₂ aμ₃) ∧
      HasClosureVariationalDeriv F₃₁ x 0 0 (comomentBracket m₀ aμ₃ aμ₁) ∧
      HasClosureVariationalDeriv F₁₂ x 0 0 (comomentBracket m₀ aμ₁ aμ₂) ∧
      closurePoissonBracketDual x.2.2 aψ₁ 0 an₁ 0 aμ₁ (comomentBracket m₀ aμ₂ aμ₃) +
        closurePoissonBracketDual x.2.2 aψ₂ 0 an₂ 0 aμ₂ (comomentBracket m₀ aμ₃ aμ₁) +
        closurePoissonBracketDual x.2.2 aψ₃ 0 an₃ 0 aμ₃ (comomentBracket m₀ aμ₁ aμ₂) = 0 := by
  refine ⟨hasClosureVariationalDeriv_linear aψ₁ an₁ aμ₁ x,
    hasClosureVariationalDeriv_linear aψ₂ an₂ aμ₂ x,
    hasClosureVariationalDeriv_linear aψ₃ an₃ aμ₃ x,
    hasClosureVariationalDeriv_bracket_linear aψ₂ aψ₃ an₂ an₃ aμ₂ aμ₃ x,
    hasClosureVariationalDeriv_bracket_linear aψ₃ aψ₁ an₃ an₁ aμ₃ aμ₁ x,
    hasClosureVariationalDeriv_bracket_linear aψ₁ aψ₂ an₁ an₂ aμ₁ aμ₂ x, ?_⟩
  simp only [closurePoissonBracketDual_apply, canonicalBracket0Dual_apply, LinearMap.zero_apply,
    map_zero, sub_zero, zero_add]
  exact liePoissonMomentBracketDual_jacobi x.2.2 aμ₁ aμ₂ aμ₃

/-- Pointwise evaluation of the direct-sum closure Poisson bracket $\{F, G\}_{m_0}(y)$ given
variational derivative fields `dF, dG : ClosurePhaseSpaceDual N m₀ → ClosureCotangent N m₀`. -/
noncomputable def closureBracketEval {N m₀ : ℕ}
    (dF dG : ClosurePhaseSpaceDual N m₀ → ClosureCotangent N m₀)
    (y : ClosurePhaseSpaceDual N m₀) : ℝ :=
  closurePoissonBracketDual y.2.2 (dF y).1 (dG y).1 (dF y).2.1 (dG y).2.1 (dF y).2.2 (dG y).2.2

private theorem schwarz_mixed_variational_deriv {N m₀ : ℕ}
    (F : ClosurePhaseSpaceDual N m₀ → ℝ)
    (dF : ClosurePhaseSpaceDual N m₀ → ClosureCotangent N m₀)
    (hF : ∀ y, HasClosureVariationalDeriv F y (dF y).1 (dF y).2.1 (dF y).2.2)
    (x u v : ClosurePhaseSpaceDual N m₀)
    (hC2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F (x + p.1 • u + p.2 • v)) (0, 0)) :
    deriv (fun s : ℝ ↦ closurePairing (dF (x + s • u)) v) 0 =
      deriv (fun t : ℝ ↦ closurePairing (dF (x + t • v)) u) 0 := by
  let φ : ℝ × ℝ → ℝ := fun p ↦ F (x + p.1 • u + p.2 • v)
  have hDiff : ∀ᶠ p in 𝓝 (0, 0), DifferentiableAt ℝ φ p :=
    (hC2.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by simp)
  have hg₁ (s : ℝ) : HasDerivAt (fun t : ℝ ↦ (s, t)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))
  have hg₂ (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s, t)) ((1 : ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t)
  have hev1 : (fun s : ℝ ↦ closurePairing (dF (x + s • u)) v) =ᶠ[𝓝 0]
      fun s : ℝ ↦ fderiv ℝ φ (s, 0) (0, 1) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds hDiff] with s hs
    have h1 := hs.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (s, t)) (0 : ℝ) (hg₁ s)
    have h2 : HasDerivAt (fun t : ℝ ↦ φ (s, t)) (closurePairing (dF (x + s • u)) v) 0 := by
      simpa only [φ, closurePairing_apply] using hF (x + s • u) v
    exact (h1.unique h2).symm
  have hev2 : (fun t : ℝ ↦ closurePairing (dF (x + t • v)) u) =ᶠ[𝓝 0]
      fun t : ℝ ↦ fderiv ℝ φ (0, t) (1, 0) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds hDiff] with t ht
    have h1 := ht.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, t)) (0 : ℝ) (hg₂ t)
    have h2 : HasDerivAt (fun s : ℝ ↦ φ (s, t)) (closurePairing (dF (x + t • v)) u) 0 := by
      rw [show (fun s : ℝ ↦ φ (s, t)) = fun s : ℝ ↦ F ((x + t • v) + s • u) from
        funext fun s ↦ by simp only [φ]; congr 1; abel, closurePairing_apply]
      exact hF (x + t • v) u
    exact (h1.unique h2).symm
  rw [hev1.deriv_eq, hev2.deriv_eq]
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ φ) (0, 0) :=
    (hC2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hL1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ φ (s, 0) (0, 1))
      (fderiv ℝ (fderiv ℝ φ) (0, 0) (1, 0) (0, 1)) 0 := by
    simpa using (hfderiv.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, (0 : ℝ))) (0 : ℝ)
      (hg₂ 0)).clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ), (1 : ℝ)))
  have hL2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (0, t) (1, 0))
      (fderiv ℝ (fderiv ℝ φ) (0, 0) (0, 1) (1, 0)) 0 := by
    simpa using (hfderiv.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ ((0 : ℝ), t)) (0 : ℝ)
      (hg₁ 0)).clm_apply (hasDerivAt_const (0 : ℝ) ((1 : ℝ), (0 : ℝ)))
  rw [hL1.deriv, hL2.deriv]
  exact (hC2.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private theorem hasDerivAt_mul_of_continuousAt {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    HasDerivAt (fun t : ℝ ↦ t * f t) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hfun : (fun t : ℝ ↦ slope (fun s ↦ s * f s) 0 t) =ᶠ[𝓝[≠] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp [slope, vsub_eq_sub, sub_zero, smul_eq_mul, ht]
  exact (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' hfun.symm

private theorem deriv_closureBracketEval_along_dir {N m₀ : ℕ}
    (dG dH : ClosurePhaseSpaceDual N m₀ → ClosureCotangent N m₀)
    (x u : ClosurePhaseSpaceDual N m₀)
    (hDiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦
      (dG (x + p.1 • u)).1 (dH (x + p.2 • u)).2.1 -
        (dH (x + p.2 • u)).1 (dG (x + p.1 • u)).2.1 +
        x.2.2 (comomentBracket m₀ (dG (x + p.1 • u)).2.2 (dH (x + p.2 • u)).2.2)) (0, 0))
    (hCont : ContinuousAt (fun t : ℝ ↦
      u.2.2 (comomentBracket m₀ (dG (x + t • u)).2.2 (dH (x + t • u)).2.2)) 0) :
    HasDerivAt (fun t : ℝ ↦ closureBracketEval dG dH (x + t • u))
      (deriv (fun s : ℝ ↦ closurePairing (dG (x + s • u))
          (closureHamVecField x (dH x).1 (dH x).2.1 (dH x).2.2)) 0 -
        deriv (fun s : ℝ ↦ closurePairing (dH (x + s • u))
          (closureHamVecField x (dG x).1 (dG x).2.1 (dG x).2.2)) 0 +
        u.2.2 (comomentBracket m₀ (dG x).2.2 (dH x).2.2)) 0 := by
  let Ψ : ℝ × ℝ → ℝ := fun p ↦
    (dG (x + p.1 • u)).1 (dH (x + p.2 • u)).2.1 -
      (dH (x + p.2 • u)).1 (dG (x + p.1 • u)).2.1 +
      x.2.2 (comomentBracket m₀ (dG (x + p.1 • u)).2.2 (dH (x + p.2 • u)).2.2)
  have hdiag : HasDerivAt (fun t : ℝ ↦ Ψ (t, t)) (fderiv ℝ Ψ (0, 0) ((1 : ℝ), (1 : ℝ))) 0 :=
    hDiff.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (t, t)) (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
  have h1 : HasDerivAt (fun s : ℝ ↦ Ψ (s, 0)) (fderiv ℝ Ψ (0, 0) ((1 : ℝ), (0 : ℝ))) 0 :=
    hDiff.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, (0 : ℝ))) (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  have h2 : HasDerivAt (fun s : ℝ ↦ Ψ (0, s)) (fderiv ℝ Ψ (0, 0) ((0 : ℝ), (1 : ℝ))) 0 :=
    hDiff.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ ((0 : ℝ), s)) (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
  have hsplit : fderiv ℝ Ψ (0, 0) ((1 : ℝ), (1 : ℝ)) =
      deriv (fun s : ℝ ↦ Ψ (s, 0)) 0 + deriv (fun s : ℝ ↦ Ψ (0, s)) 0 := by
    rw [h1.deriv, h2.deriv, ← map_add,
      show ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) from by ext <;> simp]
  have hfun1 : (fun s : ℝ ↦ Ψ (s, 0)) = fun s : ℝ ↦
      closurePairing (dG (x + s • u)) (closureHamVecField x (dH x).1 (dH x).2.1 (dH x).2.2) :=
    funext fun s ↦ by
      simp only [Ψ, zero_smul, add_zero, closurePairing_apply, closureHamVecField_fst,
        closureHamVecField_snd_fst, closureHamVecField_snd_snd, LinearMap.neg_apply]; ring
  have hfun2 : (fun s : ℝ ↦ Ψ (0, s)) = -fun s : ℝ ↦
      closurePairing (dH (x + s • u)) (closureHamVecField x (dG x).1 (dG x).2.1 (dG x).2.2) := by
    funext s
    simp only [Ψ, zero_smul, add_zero, Pi.neg_apply, closurePairing_apply, closureHamVecField_fst,
      closureHamVecField_snd_fst, closureHamVecField_snd_snd, LinearMap.neg_apply]
    have hsk : comomentBracket m₀ (dG x).2.2 (dH (x + s • u)).2.2 =
        -comomentBracket m₀ (dH (x + s • u)).2.2 (dG x).2.2 := by
      rw [← comomentBracket_def, ← comomentBracket_def, ← lie_skew]
    rw [hsk, map_neg]; ring
  rw [hfun1, hfun2, deriv.neg, ← sub_eq_add_neg] at hsplit
  rw [hsplit] at hdiag
  have htot := hdiag.add (by simpa using hasDerivAt_mul_of_continuousAt hCont)
  exact htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    simp only [Pi.add_apply, Ψ, closureBracketEval, closurePoissonBracketDual_apply,
      canonicalBracket0Dual_apply, liePoissonMomentBracketDual_apply, Prod.snd_add,
      Prod.smul_snd, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring)

/-- **General $C^2$ Jacobi identity** for the direct-sum closure Poisson bracket Eq.
`\eqref{fundamental_bracket}` when $F_1, F_2, F_3$ have directional variational derivatives,
$C^2$ 2-dimensional plane restrictions at $x$ (Schwarz symmetry of second variations), regular
pairwise bracket slices along the Hamiltonian vector fields, and variational derivatives
`d₂₃, d₃₁, d₁₂` for $\{F_j, F_k\}$ at $x$. -/
theorem closurePoissonBracket_jacobi_of_symmSndVar {N m₀ : ℕ}
    (F₁ F₂ F₃ : ClosurePhaseSpaceDual N m₀ → ℝ)
    (dF₁ dF₂ dF₃ : ClosurePhaseSpaceDual N m₀ → ClosureCotangent N m₀)
    (hF₁ : ∀ y, HasClosureVariationalDeriv F₁ y (dF₁ y).1 (dF₁ y).2.1 (dF₁ y).2.2)
    (hF₂ : ∀ y, HasClosureVariationalDeriv F₂ y (dF₂ y).1 (dF₂ y).2.1 (dF₂ y).2.2)
    (hF₃ : ∀ y, HasClosureVariationalDeriv F₃ y (dF₃ y).1 (dF₃ y).2.1 (dF₃ y).2.2)
    (x : ClosurePhaseSpaceDual N m₀) (d₂₃ d₃₁ d₁₂ : ClosureCotangent N m₀)
    (h₂₃ : HasClosureVariationalDeriv (closureBracketEval dF₂ dF₃) x d₂₃.1 d₂₃.2.1 d₂₃.2.2)
    (h₃₁ : HasClosureVariationalDeriv (closureBracketEval dF₃ dF₁) x d₃₁.1 d₃₁.2.1 d₃₁.2.2)
    (h₁₂ : HasClosureVariationalDeriv (closureBracketEval dF₁ dF₂) x d₁₂.1 d₁₂.2.1 d₁₂.2.2)
    (hC₂₁ : ∀ u v : ClosurePhaseSpaceDual N m₀,
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F₁ (x + p.1 • u + p.2 • v)) (0, 0))
    (hC₂₂ : ∀ u v : ClosurePhaseSpaceDual N m₀,
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F₂ (x + p.1 • u + p.2 • v)) (0, 0))
    (hC₂₃ : ∀ u v : ClosurePhaseSpaceDual N m₀,
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F₃ (x + p.1 • u + p.2 • v)) (0, 0))
    (hDiff₂₃ : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦
      let u := closureHamVecField x (dF₁ x).1 (dF₁ x).2.1 (dF₁ x).2.2
      (dF₂ (x + p.1 • u)).1 (dF₃ (x + p.2 • u)).2.1 -
        (dF₃ (x + p.2 • u)).1 (dF₂ (x + p.1 • u)).2.1 +
        x.2.2 (comomentBracket m₀ (dF₂ (x + p.1 • u)).2.2 (dF₃ (x + p.2 • u)).2.2)) (0, 0))
    (hCont₂₃ : ContinuousAt (fun t : ℝ ↦
      let u := closureHamVecField x (dF₁ x).1 (dF₁ x).2.1 (dF₁ x).2.2
      u.2.2 (comomentBracket m₀ (dF₂ (x + t • u)).2.2 (dF₃ (x + t • u)).2.2)) 0)
    (hDiff₃₁ : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦
      let u := closureHamVecField x (dF₂ x).1 (dF₂ x).2.1 (dF₂ x).2.2
      (dF₃ (x + p.1 • u)).1 (dF₁ (x + p.2 • u)).2.1 -
        (dF₁ (x + p.2 • u)).1 (dF₃ (x + p.1 • u)).2.1 +
        x.2.2 (comomentBracket m₀ (dF₃ (x + p.1 • u)).2.2 (dF₁ (x + p.2 • u)).2.2)) (0, 0))
    (hCont₃₁ : ContinuousAt (fun t : ℝ ↦
      let u := closureHamVecField x (dF₂ x).1 (dF₂ x).2.1 (dF₂ x).2.2
      u.2.2 (comomentBracket m₀ (dF₃ (x + t • u)).2.2 (dF₁ (x + t • u)).2.2)) 0)
    (hDiff₁₂ : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦
      let u := closureHamVecField x (dF₃ x).1 (dF₃ x).2.1 (dF₃ x).2.2
      (dF₁ (x + p.1 • u)).1 (dF₂ (x + p.2 • u)).2.1 -
        (dF₂ (x + p.2 • u)).1 (dF₁ (x + p.1 • u)).2.1 +
        x.2.2 (comomentBracket m₀ (dF₁ (x + p.1 • u)).2.2 (dF₂ (x + p.2 • u)).2.2)) (0, 0))
    (hCont₁₂ : ContinuousAt (fun t : ℝ ↦
      let u := closureHamVecField x (dF₃ x).1 (dF₃ x).2.1 (dF₃ x).2.2
      u.2.2 (comomentBracket m₀ (dF₁ (x + t • u)).2.2 (dF₂ (x + t • u)).2.2)) 0) :
    closurePoissonBracketDual x.2.2 (dF₁ x).1 d₂₃.1 (dF₁ x).2.1 d₂₃.2.1 (dF₁ x).2.2 d₂₃.2.2 +
      closurePoissonBracketDual x.2.2 (dF₂ x).1 d₃₁.1 (dF₂ x).2.1 d₃₁.2.1 (dF₂ x).2.2 d₃₁.2.2 +
      closurePoissonBracketDual x.2.2 (dF₃ x).1 d₁₂.1 (dF₃ x).2.1 d₁₂.2.1 (dF₃ x).2.2 d₁₂.2.2 =
      0 := by
  have he (dF dA dB : ClosurePhaseSpaceDual N m₀ → ClosureCotangent N m₀)
      (dK : ClosureCotangent N m₀)
      (hK : HasClosureVariationalDeriv (closureBracketEval dA dB) x dK.1 dK.2.1 dK.2.2) :
      closurePoissonBracketDual x.2.2 (dF x).1 dK.1 (dF x).2.1 dK.2.1 (dF x).2.2 dK.2.2 =
        -deriv (fun t : ℝ ↦ closureBracketEval dA dB
          (x + t • closureHamVecField x (dF x).1 (dF x).2.1 (dF x).2.2)) 0 := by
    rw [closurePoissonBracketDual_skew, ← (closureBracket_eq_deriv_along_hamVec hK).deriv]
  rw [he dF₁ dF₂ dF₃ d₂₃ h₂₃, he dF₂ dF₃ dF₁ d₃₁ h₃₁, he dF₃ dF₁ dF₂ d₁₂ h₁₂]
  let X₁ := closureHamVecField x (dF₁ x).1 (dF₁ x).2.1 (dF₁ x).2.2
  let X₂ := closureHamVecField x (dF₂ x).1 (dF₂ x).2.1 (dF₂ x).2.2
  let X₃ := closureHamVecField x (dF₃ x).1 (dF₃ x).2.1 (dF₃ x).2.2
  have hd₂₃ := (deriv_closureBracketEval_along_dir dF₂ dF₃ x X₁ hDiff₂₃ hCont₂₃).deriv
  have hd₃₁ := (deriv_closureBracketEval_along_dir dF₃ dF₁ x X₂ hDiff₃₁ hCont₃₁).deriv
  have hd₁₂ := (deriv_closureBracketEval_along_dir dF₁ dF₂ x X₃ hDiff₁₂ hCont₁₂).deriv
  have hs₁ := schwarz_mixed_variational_deriv F₁ dF₁ hF₁ x X₂ X₃ (hC₂₁ X₂ X₃)
  have hs₂ := schwarz_mixed_variational_deriv F₂ dF₂ hF₂ x X₃ X₁ (hC₂₂ X₃ X₁)
  have hs₃ := schwarz_mixed_variational_deriv F₃ dF₃ hF₃ x X₁ X₂ (hC₂₃ X₁ X₂)
  have hsk (A B C : SmoothComomentVec N 1 m₀) :
      -x.2.2 (comomentBracket m₀ (comomentBracket m₀ A B) C) =
        x.2.2 (comomentBracket m₀ C (comomentBracket m₀ A B)) := by
    rw [← comomentBracket_def, ← comomentBracket_def, ← lie_skew, map_neg, neg_neg,
      comomentBracket_def, comomentBracket_def]
  have hjac := liePoissonMomentBracketDual_jacobi x.2.2 (dF₁ x).2.2 (dF₂ x).2.2 (dF₃ x).2.2
  simp only [liePoissonMomentBracketDual_apply, ← hsk,
    ← closureHamVecField_snd_snd x (dF₁ x).1 (dF₁ x).2.1 (dF₁ x).2.2,
    ← closureHamVecField_snd_snd x (dF₂ x).1 (dF₂ x).2.1 (dF₂ x).2.2,
    ← closureHamVecField_snd_snd x (dF₃ x).1 (dF₃ x).2.1 (dF₃ x).2.2] at hjac
  dsimp only [X₁, X₂, X₃] at hs₁ hs₂ hs₃ hjac
  rw [hd₂₃, hd₃₁, hd₁₂, hs₁, hs₂, hs₃]; linarith [hjac]

end Papers.arxiv_2308_02733

end

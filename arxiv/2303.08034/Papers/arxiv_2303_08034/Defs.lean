module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Anahory Simoes, David Martín de
   Diego, Bernhard Maschke, "Discrete gradient methods for irreversible port-Hamiltonian
   systems", arXiv:2303.08034, https://arxiv.org/abs/2303.08034v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGradient
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Matrix.Block

/-!
# Definitions for Discrete Gradient Methods on Irreversible Port-Hamiltonian Systems

Algebraic brackets, port-interface skew-symmetric operators, continuous irreversible
port-Hamiltonian systems (IPHS), and constant-structure discrete-gradient IPHS discretizations
from Simoes, Martín de Diego, and Maschke (`arXiv:2303.08034`, Section 2), formulated on
`Fin n → ℝ` and `Fin m → ℝ` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_08034

open PaperLib
open scoped Matrix

/-- Extended port-Hamiltonian block matrix $\begin{pmatrix} J & g \\ -g^\top & 0 \end{pmatrix}$. -/
@[expose] noncomputable def Dynamics.extendedPortMatrix {n m : ℕ}
    (J : Matrix (Fin n) (Fin n) ℝ) (g : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks J g (-g.transpose) 0

theorem Dynamics.extendedPortMatrix_def {n m : ℕ}
    (J : Matrix (Fin n) (Fin n) ℝ) (g : Matrix (Fin n) (Fin m) ℝ) :
    Dynamics.extendedPortMatrix J g = Matrix.fromBlocks J g (-g.transpose) 0 := rfl

/-- Port-interface skew-symmetric block matrix
$\begin{pmatrix} 0 & g \\ -g^\top & 0 \end{pmatrix}$. -/
@[expose] noncomputable def Dynamics.interfacePortMatrix {n m : ℕ}
    (g : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Dynamics.extendedPortMatrix 0 g

theorem Dynamics.interfacePortMatrix_def {n m : ℕ} (g : Matrix (Fin n) (Fin m) ℝ) :
    Dynamics.interfacePortMatrix g = Dynamics.extendedPortMatrix 0 g := rfl

@[simp] theorem Dynamics.interfacePortMatrix_inl_inl {n m : ℕ} (g : Matrix (Fin n) (Fin m) ℝ)
    (i j : Fin n) : Dynamics.interfacePortMatrix g (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp] theorem Dynamics.interfacePortMatrix_inl_inr {n m : ℕ} (g : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) :
    Dynamics.interfacePortMatrix g (Sum.inl i) (Sum.inr j) = g i j := rfl

@[simp] theorem Dynamics.interfacePortMatrix_inr_inl {n m : ℕ} (g : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin m) (j : Fin n) :
    Dynamics.interfacePortMatrix g (Sum.inr i) (Sum.inl j) = -g j i := rfl

@[simp] theorem Dynamics.interfacePortMatrix_inr_inr {n m : ℕ} (g : Matrix (Fin n) (Fin m) ℝ)
    (i j : Fin m) : Dynamics.interfacePortMatrix g (Sum.inr i) (Sum.inr j) = 0 := rfl

/-! ### Almost-Poisson Brackets, Extended Potentials, and Port Brackets -/

/-- Almost-Poisson bracket $\{f, g\}_J(x) = \nabla f(x) \cdot (J \nabla g(x))$. -/
@[expose] noncomputable def almostPoissonBracket {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (f g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  Dynamics.noncanonicalBracket (fun _ ↦ J) f g x

theorem almostPoissonBracket_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (f g : (Fin n → ℝ) → ℝ) :
    almostPoissonBracket J f g = Dynamics.noncanonicalBracket (fun _ ↦ J) f g := rfl

@[simp, grind =] theorem almostPoissonBracket_apply {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (f g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    almostPoissonBracket J f g x = Dynamics.noncanonicalBracket (fun _ ↦ J) f g x := rfl

/-- Extended Hamiltonian $H_{\mathrm{tot}}(x, \xi) = H(x) + u \cdot \xi$. -/
@[expose] def extendedHamiltonian {n m : ℕ} (H : (Fin n → ℝ) → ℝ) (u : Fin m → ℝ)
    (x : Fin n → ℝ) (xi : Fin m → ℝ) : ℝ :=
  H x + dotProduct u xi

theorem extendedHamiltonian_def {n m : ℕ} (H : (Fin n → ℝ) → ℝ) (u : Fin m → ℝ) :
    extendedHamiltonian H u = fun x xi ↦ H x + dotProduct u xi := rfl

/-- Extended entropy $S_{\mathrm{tot}}(x, \xi) = S(x) + \tau \cdot \xi$. -/
@[expose] def extendedEntropy {n m : ℕ} (S : (Fin n → ℝ) → ℝ) (tau : Fin m → ℝ)
    (x : Fin n → ℝ) (xi : Fin m → ℝ) : ℝ :=
  S x + dotProduct tau xi

theorem extendedEntropy_def {n m : ℕ} (S : (Fin n → ℝ) → ℝ) (tau : Fin m → ℝ) :
    extendedEntropy S tau = fun x xi ↦ S x + dotProduct tau xi := rfl

/-- Port-interface skew-symmetric matrix
$J_{\mathrm{port}, g} = \begin{pmatrix} 0 & g \\ -g^\top & 0 \end{pmatrix}$. -/
@[expose] noncomputable def portSkewMatrix {n m : ℕ} (g : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Dynamics.interfacePortMatrix g

theorem portSkewMatrix_def {n m : ℕ} (g : Matrix (Fin n) (Fin m) ℝ) :
    portSkewMatrix g = Dynamics.interfacePortMatrix g := rfl

/-- Port bracket $\{S_{\mathrm{tot}}, H_{\mathrm{tot}}\}_{J_{\mathrm{port}, g}} =
(g^\top \nabla S(x)) \cdot u - \tau \cdot (g^\top \nabla H(x))$. -/
@[expose] noncomputable def portBracket {n m : ℕ} (g : Matrix (Fin n) (Fin m) ℝ)
    (S H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (u tau : Fin m → ℝ) : ℝ :=
  dotProduct (g.transpose.mulVec (Dynamics.grad S x)) u -
    dotProduct tau (g.transpose.mulVec (Dynamics.grad H x))

theorem portBracket_def {n m : ℕ} (g : Matrix (Fin n) (Fin m) ℝ)
    (S H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (u tau : Fin m → ℝ) :
    portBracket g S H x u tau =
      dotProduct (g.transpose.mulVec (Dynamics.grad S x)) u -
        dotProduct tau (g.transpose.mulVec (Dynamics.grad H x)) := rfl

/-! ### Continuous Irreversible Port-Hamiltonian Systems -/

/-- Continuous irreversible port-Hamiltonian system (IPHS) on open domains
`stateDomain ⊆ ℝ^n` and `inputDomain ⊆ ℝ^m` (Definition 1 of `arXiv:2303.08034`). -/
structure IrreversiblePortHamiltonian (n m k l kBar lBar : ℕ) where
  /-- Open state domain in $\mathbb{R}^n$. -/
  stateDomain : Set (Fin n → ℝ) := Set.univ
  /-- Open control input domain in $\mathbb{R}^m$. -/
  inputDomain : Set (Fin m → ℝ) := Set.univ
  isOpen_stateDomain : IsOpen stateDomain := by exact isOpen_univ
  isOpen_inputDomain : IsOpen inputDomain := by exact isOpen_univ
  /-- Total energy (Hamiltonian) potential $H : \mathbb{R}^n \to \mathbb{R}$. -/
  H : (Fin n → ℝ) → ℝ
  /-- Entropy potential $S : \mathbb{R}^n \to \mathbb{R}$. -/
  S : (Fin n → ℝ) → ℝ
  /-- State-dependent skew-symmetric matrices $J_i(x)$ for irreversible internal couplings. -/
  J : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- State-dependent skew-symmetric matrices $M_\alpha(x)$ for reversible internal couplings. -/
  M : Fin l → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Strictly positive internal dissipation modulation functions $\hat{\gamma}_i(x)$. -/
  gamma : Fin k → (Fin n → ℝ) → ℝ
  /-- State-dependent input matrices $g_j(x)$ for irreversible port maps. -/
  g : Fin kBar → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ
  /-- Strictly positive port modulation functions $\widehat{\gamma_{\mathrm{port},j}}(x, u)$. -/
  gammaPort : Fin kBar → (Fin n → ℝ) → (Fin m → ℝ) → ℝ
  /-- State-dependent input matrices $g_{S\beta}(x)$ for reversible port maps. -/
  gS : Fin lBar → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ
  hH : ContDiffOn ℝ (⊤ : ℕ∞) H stateDomain
  hS : ContDiffOn ℝ (⊤ : ℕ∞) S stateDomain
  hJ_smooth : ∀ i a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ J i x a b) stateDomain
  hJ_skew : ∀ i, ∀ x ∈ stateDomain, (J i x).transpose = -(J i x)
  hM_smooth : ∀ α a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ M α x a b) stateDomain
  hM_skew : ∀ α, ∀ x ∈ stateDomain, (M α x).transpose = -(M α x)
  hgamma_smooth : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (gamma i) stateDomain
  hgamma_pos : ∀ i, ∀ x ∈ stateDomain, 0 < gamma i x
  hg_smooth : ∀ j a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ g j x a b) stateDomain
  hgammaPort_smooth : ∀ j,
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (gammaPort j)) (stateDomain ×ˢ inputDomain)
  hgammaPort_pos : ∀ j, ∀ x ∈ stateDomain, ∀ u ∈ inputDomain, 0 < gammaPort j x u
  hgS_smooth : ∀ β a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ gS β x a b) stateDomain

/-- Construct a global `IrreversiblePortHamiltonian` on `Set.univ`. -/
@[expose] def IrreversiblePortHamiltonian.ofGlobal {n m k l kBar lBar : ℕ}
    (H S : (Fin n → ℝ) → ℝ)
    (J : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (M : Fin l → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (gamma : Fin k → (Fin n → ℝ) → ℝ)
    (g : Fin kBar → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (gammaPort : Fin kBar → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (gS : Fin lBar → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hS : ContDiff ℝ (⊤ : ℕ∞) S)
    (hJ_smooth : ∀ i a b, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ J i x a b))
    (hJ_skew : ∀ i x, (J i x).transpose = -(J i x))
    (hM_smooth : ∀ α a b, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ M α x a b))
    (hM_skew : ∀ α x, (M α x).transpose = -(M α x))
    (hgamma_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (gamma i)) (hgamma_pos : ∀ i x, 0 < gamma i x)
    (hg_smooth : ∀ j a b, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ g j x a b))
    (hgammaPort_smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (gammaPort j)))
    (hgammaPort_pos : ∀ j x u, 0 < gammaPort j x u)
    (hgS_smooth : ∀ β a b, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ gS β x a b)) :
    IrreversiblePortHamiltonian n m k l kBar lBar where
  H := H; S := S; J := J; M := M; gamma := gamma; g := g; gammaPort := gammaPort; gS := gS
  hH := hH.contDiffOn; hS := hS.contDiffOn
  hJ_smooth := fun i a b ↦ (hJ_smooth i a b).contDiffOn; hJ_skew := fun i x _ ↦ hJ_skew i x
  hM_smooth := fun α a b ↦ (hM_smooth α a b).contDiffOn; hM_skew := fun α x _ ↦ hM_skew α x
  hgamma_smooth := fun i ↦ (hgamma_smooth i).contDiffOn; hgamma_pos := fun i x _ ↦ hgamma_pos i x
  hg_smooth := fun j a b ↦ (hg_smooth j a b).contDiffOn
  hgammaPort_smooth := fun j ↦ (hgammaPort_smooth j).contDiffOn
  hgammaPort_pos := fun j x _ u _ ↦ hgammaPort_pos j x u
  hgS_smooth := fun β a b ↦ (hgS_smooth β a b).contDiffOn

section OfGlobalSimp

variable {n m k l kBar lBar : ℕ}
  {H S : (Fin n → ℝ) → ℝ}
  {J : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
  {M : Fin l → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
  {gamma : Fin k → (Fin n → ℝ) → ℝ}
  {g : Fin kBar → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
  {gammaPort : Fin kBar → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
  {gS : Fin lBar → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
  {hH : ContDiff ℝ (⊤ : ℕ∞) H} {hS : ContDiff ℝ (⊤ : ℕ∞) S}
  {hJ_smooth : ∀ i a b, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ J i x a b)}
  {hJ_skew : ∀ i x, (J i x).transpose = -(J i x)}
  {hM_smooth : ∀ α a b, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ M α x a b)}
  {hM_skew : ∀ α x, (M α x).transpose = -(M α x)}
  {hgamma_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (gamma i)} {hgamma_pos : ∀ i x, 0 < gamma i x}
  {hg_smooth : ∀ j a b, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ g j x a b)}
  {hgammaPort_smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (gammaPort j))}
  {hgammaPort_pos : ∀ j x u, 0 < gammaPort j x u}
  {hgS_smooth : ∀ β a b, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ gS β x a b)}

@[simp] theorem IrreversiblePortHamiltonian.ofGlobal_stateDomain :
    (IrreversiblePortHamiltonian.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_smooth hJ_skew
      hM_smooth hM_skew hgamma_smooth hgamma_pos hg_smooth hgammaPort_smooth hgammaPort_pos
      hgS_smooth).stateDomain = Set.univ := rfl

@[simp] theorem IrreversiblePortHamiltonian.ofGlobal_inputDomain :
    (IrreversiblePortHamiltonian.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_smooth hJ_skew
      hM_smooth hM_skew hgamma_smooth hgamma_pos hg_smooth hgammaPort_smooth hgammaPort_pos
      hgS_smooth).inputDomain = Set.univ := rfl

@[simp] theorem IrreversiblePortHamiltonian.ofGlobal_H :
    (IrreversiblePortHamiltonian.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_smooth hJ_skew
      hM_smooth hM_skew hgamma_smooth hgamma_pos hg_smooth hgammaPort_smooth hgammaPort_pos
      hgS_smooth).H = H := rfl

@[simp] theorem IrreversiblePortHamiltonian.ofGlobal_S :
    (IrreversiblePortHamiltonian.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_smooth hJ_skew
      hM_smooth hM_skew hgamma_smooth hgamma_pos hg_smooth hgammaPort_smooth hgammaPort_pos
      hgS_smooth).S = S := rfl

@[simp] theorem IrreversiblePortHamiltonian.ofGlobal_J :
    (IrreversiblePortHamiltonian.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_smooth hJ_skew
      hM_smooth hM_skew hgamma_smooth hgamma_pos hg_smooth hgammaPort_smooth hgammaPort_pos
      hgS_smooth).J = J := rfl

@[simp] theorem IrreversiblePortHamiltonian.ofGlobal_M :
    (IrreversiblePortHamiltonian.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_smooth hJ_skew
      hM_smooth hM_skew hgamma_smooth hgamma_pos hg_smooth hgammaPort_smooth hgammaPort_pos
      hgS_smooth).M = M := rfl

@[simp] theorem IrreversiblePortHamiltonian.ofGlobal_gamma :
    (IrreversiblePortHamiltonian.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_smooth hJ_skew
      hM_smooth hM_skew hgamma_smooth hgamma_pos hg_smooth hgammaPort_smooth hgammaPort_pos
      hgS_smooth).gamma = gamma := rfl

@[simp] theorem IrreversiblePortHamiltonian.ofGlobal_g :
    (IrreversiblePortHamiltonian.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_smooth hJ_skew
      hM_smooth hM_skew hgamma_smooth hgamma_pos hg_smooth hgammaPort_smooth hgammaPort_pos
      hgS_smooth).g = g := rfl

@[simp] theorem IrreversiblePortHamiltonian.ofGlobal_gammaPort :
    (IrreversiblePortHamiltonian.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_smooth hJ_skew
      hM_smooth hM_skew hgamma_smooth hgamma_pos hg_smooth hgammaPort_smooth hgammaPort_pos
      hgS_smooth).gammaPort = gammaPort := rfl

@[simp] theorem IrreversiblePortHamiltonian.ofGlobal_gS :
    (IrreversiblePortHamiltonian.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_smooth hJ_skew
      hM_smooth hM_skew hgamma_smooth hgamma_pos hg_smooth hgammaPort_smooth hgammaPort_pos
      hgS_smooth).gS = gS := rfl

end OfGlobalSimp

/-- Reversible-port neutrality $\{S_{\mathrm{tot}}, H_{\mathrm{tot}}\}_{J_{\mathrm{port},
g_{S\beta}}} = 0$ on `stateDomain ×ˢ inputDomain`. -/
@[expose] noncomputable def IrreversiblePortHamiltonian.IsReversiblePort
    {n m k l kBar lBar : ℕ} (sys : IrreversiblePortHamiltonian n m k l kBar lBar)
    (tau : Fin m → ℝ) : Prop :=
  ∀ β, ∀ x ∈ sys.stateDomain, ∀ u ∈ sys.inputDomain,
    portBracket (sys.gS β x) sys.S sys.H x u tau = 0

theorem IrreversiblePortHamiltonian.isReversiblePort_def
    {n m k l kBar lBar : ℕ} (sys : IrreversiblePortHamiltonian n m k l kBar lBar)
    (tau : Fin m → ℝ) :
    sys.IsReversiblePort tau =
      (∀ β, ∀ x ∈ sys.stateDomain, ∀ u ∈ sys.inputDomain,
        portBracket (sys.gS β x) sys.S sys.H x u tau = 0) := rfl

@[simp, grind =] theorem IrreversiblePortHamiltonian.isReversiblePort_iff
    {n m k l kBar lBar : ℕ} (sys : IrreversiblePortHamiltonian n m k l kBar lBar)
    (tau : Fin m → ℝ) :
    sys.IsReversiblePort tau ↔
      ∀ β, ∀ x ∈ sys.stateDomain, ∀ u ∈ sys.inputDomain,
        portBracket (sys.gS β x) sys.S sys.H x u tau = 0 := Iff.rfl

/-- Entropy Casimir condition $M_\alpha(x)\,\nabla S(x) = 0$ on `stateDomain`. -/
@[expose] noncomputable def IrreversiblePortHamiltonian.IsEntropyCasimir
    {n m k l kBar lBar : ℕ} (sys : IrreversiblePortHamiltonian n m k l kBar lBar) : Prop :=
  ∀ α, ∀ x ∈ sys.stateDomain, (sys.M α x).mulVec (Dynamics.grad sys.S x) = 0

theorem IrreversiblePortHamiltonian.isEntropyCasimir_def
    {n m k l kBar lBar : ℕ} (sys : IrreversiblePortHamiltonian n m k l kBar lBar) :
    sys.IsEntropyCasimir =
      (∀ α, ∀ x ∈ sys.stateDomain, (sys.M α x).mulVec (Dynamics.grad sys.S x) = 0) := rfl

@[simp, grind =] theorem IrreversiblePortHamiltonian.isEntropyCasimir_iff
    {n m k l kBar lBar : ℕ} (sys : IrreversiblePortHamiltonian n m k l kBar lBar) :
    sys.IsEntropyCasimir ↔
      ∀ α, ∀ x ∈ sys.stateDomain, (sys.M α x).mulVec (Dynamics.grad sys.S x) = 0 := Iff.rfl

/-- Strong reversible-port Casimir condition $g_{S\beta}(x)\,\tau = 0$ and
$g_{S\beta}(x)^\top \nabla S(x) = 0$ on `stateDomain`. -/
@[expose] noncomputable def IrreversiblePortHamiltonian.IsReversiblePortCasimir
    {n m k l kBar lBar : ℕ} (sys : IrreversiblePortHamiltonian n m k l kBar lBar)
    (tau : Fin m → ℝ) : Prop :=
  ∀ β, ∀ x ∈ sys.stateDomain,
    (sys.gS β x).mulVec tau = 0 ∧
      (sys.gS β x).transpose.mulVec (Dynamics.grad sys.S x) = 0

theorem IrreversiblePortHamiltonian.isReversiblePortCasimir_def
    {n m k l kBar lBar : ℕ} (sys : IrreversiblePortHamiltonian n m k l kBar lBar)
    (tau : Fin m → ℝ) :
    sys.IsReversiblePortCasimir tau =
      (∀ β, ∀ x ∈ sys.stateDomain,
        (sys.gS β x).mulVec tau = 0 ∧
          (sys.gS β x).transpose.mulVec (Dynamics.grad sys.S x) = 0) := rfl

/-- State-velocity vector field $\dot{x}$ of an `IrreversiblePortHamiltonian`. -/
@[expose] noncomputable def IrreversiblePortHamiltonian.stateVecField
    {n m k l kBar lBar : ℕ} (sys : IrreversiblePortHamiltonian n m k l kBar lBar)
    (x : Fin n → ℝ) (u tau : Fin m → ℝ) : Fin n → ℝ :=
  (∑ i : Fin k,
    (sys.gamma i x * almostPoissonBracket (sys.J i x) sys.S sys.H x) •
      (sys.J i x).mulVec (Dynamics.grad sys.H x)) +
  (∑ α : Fin l, (sys.M α x).mulVec (Dynamics.grad sys.H x)) +
  (∑ j : Fin kBar,
    (sys.gammaPort j x u * portBracket (sys.g j x) sys.S sys.H x u tau) •
      (sys.g j x).mulVec u) +
  (∑ β : Fin lBar, (sys.gS β x).mulVec u)

theorem IrreversiblePortHamiltonian.stateVecField_def
    {n m k l kBar lBar : ℕ} (sys : IrreversiblePortHamiltonian n m k l kBar lBar)
    (x : Fin n → ℝ) (u tau : Fin m → ℝ) :
    sys.stateVecField x u tau =
      (∑ i : Fin k,
        (sys.gamma i x * almostPoissonBracket (sys.J i x) sys.S sys.H x) •
          (sys.J i x).mulVec (Dynamics.grad sys.H x)) +
      (∑ α : Fin l, (sys.M α x).mulVec (Dynamics.grad sys.H x)) +
      (∑ j : Fin kBar,
        (sys.gammaPort j x u * portBracket (sys.g j x) sys.S sys.H x u tau) •
          (sys.g j x).mulVec u) +
      (∑ β : Fin lBar, (sys.gS β x).mulVec u) := rfl

/-- Collocated port output vector $y$ of an `IrreversiblePortHamiltonian`. -/
@[expose] noncomputable def IrreversiblePortHamiltonian.outputVec
    {n m k l kBar lBar : ℕ} (sys : IrreversiblePortHamiltonian n m k l kBar lBar)
    (x : Fin n → ℝ) (u tau : Fin m → ℝ) : Fin m → ℝ :=
  (∑ j : Fin kBar,
    (sys.gammaPort j x u * portBracket (sys.g j x) sys.S sys.H x u tau) •
      (sys.g j x).transpose.mulVec (Dynamics.grad sys.H x)) +
  (∑ β : Fin lBar, (sys.gS β x).transpose.mulVec (Dynamics.grad sys.H x))

theorem IrreversiblePortHamiltonian.outputVec_def
    {n m k l kBar lBar : ℕ} (sys : IrreversiblePortHamiltonian n m k l kBar lBar)
    (x : Fin n → ℝ) (u tau : Fin m → ℝ) :
    sys.outputVec x u tau =
      (∑ j : Fin kBar,
        (sys.gammaPort j x u * portBracket (sys.g j x) sys.S sys.H x u tau) •
          (sys.g j x).transpose.mulVec (Dynamics.grad sys.H x)) +
      (∑ β : Fin lBar, (sys.gS β x).transpose.mulVec (Dynamics.grad sys.H x)) := rfl

/-- Extended $(n + m) \times (n + m)$ skew-symmetric interconnection matrix of an IPHS. -/
@[expose] noncomputable def IrreversiblePortHamiltonian.blockOperator
    {n m k l kBar lBar : ℕ} (sys : IrreversiblePortHamiltonian n m k l kBar lBar)
    (x : Fin n → ℝ) (u tau : Fin m → ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  (∑ i : Fin k,
    (sys.gamma i x * almostPoissonBracket (sys.J i x) sys.S sys.H x) •
      Matrix.fromBlocks (sys.J i x) 0 0 0) +
  (∑ α : Fin l, Matrix.fromBlocks (sys.M α x) 0 0 0) +
  (∑ j : Fin kBar,
    (sys.gammaPort j x u * portBracket (sys.g j x) sys.S sys.H x u tau) •
      portSkewMatrix (sys.g j x)) +
  (∑ β : Fin lBar, portSkewMatrix (sys.gS β x))

theorem IrreversiblePortHamiltonian.blockOperator_def
    {n m k l kBar lBar : ℕ} (sys : IrreversiblePortHamiltonian n m k l kBar lBar)
    (x : Fin n → ℝ) (u tau : Fin m → ℝ) :
    sys.blockOperator x u tau =
      (∑ i : Fin k,
        (sys.gamma i x * almostPoissonBracket (sys.J i x) sys.S sys.H x) •
          Matrix.fromBlocks (sys.J i x) 0 0 0) +
      (∑ α : Fin l, Matrix.fromBlocks (sys.M α x) 0 0 0) +
      (∑ j : Fin kBar,
        (sys.gammaPort j x u * portBracket (sys.g j x) sys.S sys.H x u tau) •
          portSkewMatrix (sys.g j x)) +
      (∑ β : Fin lBar, portSkewMatrix (sys.gS β x)) := rfl

/-- Pointwise solution predicate at time `t` for an `IrreversiblePortHamiltonian`. -/
@[expose] noncomputable def IrreversiblePortHamiltonian.IsSolutionAt
    {n m k l kBar lBar : ℕ} (sys : IrreversiblePortHamiltonian n m k l kBar lBar)
    (x : ℝ → Fin n → ℝ) (u y tau : ℝ → Fin m → ℝ) (t : ℝ) : Prop :=
  x t ∈ sys.stateDomain ∧ u t ∈ sys.inputDomain ∧
    HasDerivAt x (sys.stateVecField (x t) (u t) (tau t)) t ∧
    y t = sys.outputVec (x t) (u t) (tau t)

theorem IrreversiblePortHamiltonian.isSolutionAt_def
    {n m k l kBar lBar : ℕ} (sys : IrreversiblePortHamiltonian n m k l kBar lBar)
    (x : ℝ → Fin n → ℝ) (u y tau : ℝ → Fin m → ℝ) (t : ℝ) :
    sys.IsSolutionAt x u y tau t =
      (x t ∈ sys.stateDomain ∧ u t ∈ sys.inputDomain ∧
        HasDerivAt x (sys.stateVecField (x t) (u t) (tau t)) t ∧
        y t = sys.outputVec (x t) (u t) (tau t)) := rfl

/-! ### Constant-Structure IPHS and Discrete-Gradient Discretization -/

/-- Divided discrete-gradient skew step $h^{-1}(x' - x) = \tilde{J}(x, x', h)\,\bar{\nabla}H(x, x')$
(Section 2.3 of `arXiv:2303.08034`). -/
@[expose] noncomputable def IsPaperDiscreteSkewStep {n : ℕ}
    (Jtilde : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (h : ℝ) (x x' : Fin n → ℝ) : Prop :=
  h⁻¹ • (x' - x) = (Jtilde x x' h).mulVec (dgH x x')

theorem isPaperDiscreteSkewStep_def {n : ℕ}
    (Jtilde : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (h : ℝ) (x x' : Fin n → ℝ) :
    IsPaperDiscreteSkewStep Jtilde dgH h x x' =
      (h⁻¹ • (x' - x) = (Jtilde x x' h).mulVec (dgH x x')) := rfl

/-- Constant-structure IPHS with state-independent skew-symmetric matrices $J_i, M_\alpha$ and
port matrices $g_j, g_{S\beta}$ (Section 2.4 of `arXiv:2303.08034`). -/
structure ConstStructureIPHS (n m k l kBar lBar : ℕ) where
  /-- Open state domain in $\mathbb{R}^n$. -/
  stateDomain : Set (Fin n → ℝ) := Set.univ
  /-- Open control input domain in $\mathbb{R}^m$. -/
  inputDomain : Set (Fin m → ℝ) := Set.univ
  isOpen_stateDomain : IsOpen stateDomain := by exact isOpen_univ
  isOpen_inputDomain : IsOpen inputDomain := by exact isOpen_univ
  /-- Total energy (Hamiltonian) potential $H : \mathbb{R}^n \to \mathbb{R}$. -/
  H : (Fin n → ℝ) → ℝ
  /-- Entropy potential $S : \mathbb{R}^n \to \mathbb{R}$. -/
  S : (Fin n → ℝ) → ℝ
  /-- Constant skew-symmetric matrices $J_i$ for irreversible internal couplings. -/
  J : Fin k → Matrix (Fin n) (Fin n) ℝ
  /-- Constant skew-symmetric matrices $M_\alpha$ for reversible internal couplings. -/
  M : Fin l → Matrix (Fin n) (Fin n) ℝ
  /-- Strictly positive internal dissipation modulation functions $\hat{\gamma}_i(x)$. -/
  gamma : Fin k → (Fin n → ℝ) → ℝ
  /-- Constant input matrices $g_j$ for irreversible port maps. -/
  g : Fin kBar → Matrix (Fin n) (Fin m) ℝ
  /-- Strictly positive port modulation functions $\widehat{\gamma_{\mathrm{port},j}}(x, u)$. -/
  gammaPort : Fin kBar → (Fin n → ℝ) → (Fin m → ℝ) → ℝ
  /-- Constant input matrices $g_{S\beta}$ for reversible port maps. -/
  gS : Fin lBar → Matrix (Fin n) (Fin m) ℝ
  hH : ContDiffOn ℝ (⊤ : ℕ∞) H stateDomain
  hS : ContDiffOn ℝ (⊤ : ℕ∞) S stateDomain
  hJ_skew : ∀ i, (J i).transpose = -(J i)
  hM_skew : ∀ α, (M α).transpose = -(M α)
  hgamma_smooth : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (gamma i) stateDomain
  hgamma_pos : ∀ i, ∀ x ∈ stateDomain, 0 < gamma i x
  hgammaPort_smooth : ∀ j,
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (gammaPort j)) (stateDomain ×ˢ inputDomain)
  hgammaPort_pos : ∀ j, ∀ x ∈ stateDomain, ∀ u ∈ inputDomain, 0 < gammaPort j x u

/-- Construct a global `ConstStructureIPHS` on `Set.univ`. -/
@[expose] def ConstStructureIPHS.ofGlobal {n m k l kBar lBar : ℕ}
    (H S : (Fin n → ℝ) → ℝ)
    (J : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (M : Fin l → Matrix (Fin n) (Fin n) ℝ)
    (gamma : Fin k → (Fin n → ℝ) → ℝ)
    (g : Fin kBar → Matrix (Fin n) (Fin m) ℝ)
    (gammaPort : Fin kBar → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (gS : Fin lBar → Matrix (Fin n) (Fin m) ℝ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hS : ContDiff ℝ (⊤ : ℕ∞) S)
    (hJ_skew : ∀ i, (J i).transpose = -(J i))
    (hM_skew : ∀ α, (M α).transpose = -(M α))
    (hgamma_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (gamma i)) (hgamma_pos : ∀ i x, 0 < gamma i x)
    (hgammaPort_smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (gammaPort j)))
    (hgammaPort_pos : ∀ j x u, 0 < gammaPort j x u) :
    ConstStructureIPHS n m k l kBar lBar where
  H := H; S := S; J := J; M := M; gamma := gamma; g := g; gammaPort := gammaPort; gS := gS
  hH := hH.contDiffOn; hS := hS.contDiffOn
  hJ_skew := hJ_skew; hM_skew := hM_skew
  hgamma_smooth := fun i ↦ (hgamma_smooth i).contDiffOn; hgamma_pos := fun i x _ ↦ hgamma_pos i x
  hgammaPort_smooth := fun j ↦ (hgammaPort_smooth j).contDiffOn
  hgammaPort_pos := fun j x _ u _ ↦ hgammaPort_pos j x u

section ConstOfGlobalSimp

variable {n m k l kBar lBar : ℕ}
  {H S : (Fin n → ℝ) → ℝ}
  {J : Fin k → Matrix (Fin n) (Fin n) ℝ}
  {M : Fin l → Matrix (Fin n) (Fin n) ℝ}
  {gamma : Fin k → (Fin n → ℝ) → ℝ}
  {g : Fin kBar → Matrix (Fin n) (Fin m) ℝ}
  {gammaPort : Fin kBar → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
  {gS : Fin lBar → Matrix (Fin n) (Fin m) ℝ}
  {hH : ContDiff ℝ (⊤ : ℕ∞) H} {hS : ContDiff ℝ (⊤ : ℕ∞) S}
  {hJ_skew : ∀ i, (J i).transpose = -(J i)}
  {hM_skew : ∀ α, (M α).transpose = -(M α)}
  {hgamma_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (gamma i)} {hgamma_pos : ∀ i x, 0 < gamma i x}
  {hgammaPort_smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (gammaPort j))}
  {hgammaPort_pos : ∀ j x u, 0 < gammaPort j x u}

@[simp] theorem ConstStructureIPHS.ofGlobal_stateDomain :
    (ConstStructureIPHS.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_skew hM_skew
      hgamma_smooth hgamma_pos hgammaPort_smooth hgammaPort_pos).stateDomain = Set.univ := rfl

@[simp] theorem ConstStructureIPHS.ofGlobal_inputDomain :
    (ConstStructureIPHS.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_skew hM_skew
      hgamma_smooth hgamma_pos hgammaPort_smooth hgammaPort_pos).inputDomain = Set.univ := rfl

@[simp] theorem ConstStructureIPHS.ofGlobal_H :
    (ConstStructureIPHS.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_skew hM_skew
      hgamma_smooth hgamma_pos hgammaPort_smooth hgammaPort_pos).H = H := rfl

@[simp] theorem ConstStructureIPHS.ofGlobal_S :
    (ConstStructureIPHS.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_skew hM_skew
      hgamma_smooth hgamma_pos hgammaPort_smooth hgammaPort_pos).S = S := rfl

@[simp] theorem ConstStructureIPHS.ofGlobal_J :
    (ConstStructureIPHS.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_skew hM_skew
      hgamma_smooth hgamma_pos hgammaPort_smooth hgammaPort_pos).J = J := rfl

@[simp] theorem ConstStructureIPHS.ofGlobal_M :
    (ConstStructureIPHS.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_skew hM_skew
      hgamma_smooth hgamma_pos hgammaPort_smooth hgammaPort_pos).M = M := rfl

@[simp] theorem ConstStructureIPHS.ofGlobal_gamma :
    (ConstStructureIPHS.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_skew hM_skew
      hgamma_smooth hgamma_pos hgammaPort_smooth hgammaPort_pos).gamma = gamma := rfl

@[simp] theorem ConstStructureIPHS.ofGlobal_g :
    (ConstStructureIPHS.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_skew hM_skew
      hgamma_smooth hgamma_pos hgammaPort_smooth hgammaPort_pos).g = g := rfl

@[simp] theorem ConstStructureIPHS.ofGlobal_gammaPort :
    (ConstStructureIPHS.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_skew hM_skew
      hgamma_smooth hgamma_pos hgammaPort_smooth hgammaPort_pos).gammaPort = gammaPort := rfl

@[simp] theorem ConstStructureIPHS.ofGlobal_gS :
    (ConstStructureIPHS.ofGlobal H S J M gamma g gammaPort gS hH hS hJ_skew hM_skew
      hgamma_smooth hgamma_pos hgammaPort_smooth hgammaPort_pos).gS = gS := rfl

end ConstOfGlobalSimp

/-- Forgetful embedding of a `ConstStructureIPHS` into an `IrreversiblePortHamiltonian`. -/
@[expose] def ConstStructureIPHS.toIrreversiblePortHamiltonian
    {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar) :
    IrreversiblePortHamiltonian n m k l kBar lBar where
  stateDomain := sys.stateDomain; inputDomain := sys.inputDomain
  isOpen_stateDomain := sys.isOpen_stateDomain; isOpen_inputDomain := sys.isOpen_inputDomain
  H := sys.H; S := sys.S
  J := fun i _ ↦ sys.J i; M := fun α _ ↦ sys.M α; gamma := sys.gamma
  g := fun j _ ↦ sys.g j; gammaPort := sys.gammaPort; gS := fun β _ ↦ sys.gS β
  hH := sys.hH; hS := sys.hS
  hJ_smooth := fun _ _ _ ↦ contDiffOn_const; hJ_skew := fun i _ _ ↦ sys.hJ_skew i
  hM_smooth := fun _ _ _ ↦ contDiffOn_const; hM_skew := fun α _ _ ↦ sys.hM_skew α
  hgamma_smooth := sys.hgamma_smooth; hgamma_pos := sys.hgamma_pos
  hg_smooth := fun _ _ _ ↦ contDiffOn_const
  hgammaPort_smooth := sys.hgammaPort_smooth; hgammaPort_pos := sys.hgammaPort_pos
  hgS_smooth := fun _ _ _ ↦ contDiffOn_const

section ToIPHSSimp

variable {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)

@[simp] theorem ConstStructureIPHS.toIrreversiblePortHamiltonian_stateDomain :
    sys.toIrreversiblePortHamiltonian.stateDomain = sys.stateDomain := rfl

@[simp] theorem ConstStructureIPHS.toIrreversiblePortHamiltonian_inputDomain :
    sys.toIrreversiblePortHamiltonian.inputDomain = sys.inputDomain := rfl

@[simp] theorem ConstStructureIPHS.toIrreversiblePortHamiltonian_H :
    sys.toIrreversiblePortHamiltonian.H = sys.H := rfl

@[simp] theorem ConstStructureIPHS.toIrreversiblePortHamiltonian_S :
    sys.toIrreversiblePortHamiltonian.S = sys.S := rfl

@[simp] theorem ConstStructureIPHS.toIrreversiblePortHamiltonian_J (i : Fin k) (x : Fin n → ℝ) :
    sys.toIrreversiblePortHamiltonian.J i x = sys.J i := rfl

@[simp] theorem ConstStructureIPHS.toIrreversiblePortHamiltonian_M (α : Fin l) (x : Fin n → ℝ) :
    sys.toIrreversiblePortHamiltonian.M α x = sys.M α := rfl

@[simp] theorem ConstStructureIPHS.toIrreversiblePortHamiltonian_gamma :
    sys.toIrreversiblePortHamiltonian.gamma = sys.gamma := rfl

@[simp] theorem ConstStructureIPHS.toIrreversiblePortHamiltonian_g
    (j : Fin kBar) (x : Fin n → ℝ) :
    sys.toIrreversiblePortHamiltonian.g j x = sys.g j := rfl

@[simp] theorem ConstStructureIPHS.toIrreversiblePortHamiltonian_gammaPort :
    sys.toIrreversiblePortHamiltonian.gammaPort = sys.gammaPort := rfl

@[simp] theorem ConstStructureIPHS.toIrreversiblePortHamiltonian_gS
    (β : Fin lBar) (x : Fin n → ℝ) :
    sys.toIrreversiblePortHamiltonian.gS β x = sys.gS β := rfl

end ToIPHSSimp

/-- Midpoint state $x_{k+1/2} = \frac{1}{2}(x + x')$. -/
@[expose] noncomputable def midpointState {n : ℕ} (x x' : Fin n → ℝ) : Fin n → ℝ :=
  (1 / 2 : ℝ) • (x + x')

theorem midpointState_def {n : ℕ} (x x' : Fin n → ℝ) :
    midpointState x x' = (1 / 2 : ℝ) • (x + x') := rfl

@[simp, grind =] theorem midpointState_apply {n : ℕ} (x x' : Fin n → ℝ) (i : Fin n) :
    midpointState x x' i = (1 / 2 : ℝ) * (x i + x' i) := rfl

/-- Discrete bracket
$\{S, H\}^d_J(x, x') = \bar{\nabla} S(x, x') \cdot (J \bar{\nabla} H(x, x'))$. -/
@[expose] noncomputable def discreteBracket {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) (x x' : Fin n → ℝ) : ℝ :=
  dotProduct (dgS x x') (J.mulVec (dgH x x'))

theorem discreteBracket_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) (x x' : Fin n → ℝ) :
    discreteBracket J dgS dgH x x' = dotProduct (dgS x x') (J.mulVec (dgH x x')) := rfl

/-- Discrete port bracket $\{S_{\mathrm{tot}}, H_{\mathrm{tot}}\}^d_{J_{\mathrm{port}, g}}(x, x') =
(g^\top \bar{\nabla} S(x, x')) \cdot u - \tau \cdot (g^\top \bar{\nabla} H(x, x'))$. -/
@[expose] noncomputable def discretePortBracket {n m : ℕ} (g : Matrix (Fin n) (Fin m) ℝ)
    (dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (x x' : Fin n → ℝ) (u tau : Fin m → ℝ) : ℝ :=
  dotProduct (g.transpose.mulVec (dgS x x')) u -
    dotProduct tau (g.transpose.mulVec (dgH x x'))

theorem discretePortBracket_def {n m : ℕ} (g : Matrix (Fin n) (Fin m) ℝ)
    (dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (x x' : Fin n → ℝ) (u tau : Fin m → ℝ) :
    discretePortBracket g dgS dgH x x' u tau =
      dotProduct (g.transpose.mulVec (dgS x x')) u -
        dotProduct tau (g.transpose.mulVec (dgH x x')) := rfl

/-- Discrete entropy Casimir condition $M_\alpha\,\bar{\nabla} S(x, x') = 0$ on `stateDomain`. -/
@[expose] noncomputable def ConstStructureIPHS.IsDiscreteEntropyCasimir
    {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)
    (dgS : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ α, ∀ x ∈ sys.stateDomain, ∀ x' ∈ sys.stateDomain, (sys.M α).mulVec (dgS x x') = 0

theorem ConstStructureIPHS.isDiscreteEntropyCasimir_def
    {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)
    (dgS : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) :
    sys.IsDiscreteEntropyCasimir dgS =
      (∀ α, ∀ x ∈ sys.stateDomain, ∀ x' ∈ sys.stateDomain,
        (sys.M α).mulVec (dgS x x') = 0) := rfl

@[simp, grind =] theorem ConstStructureIPHS.isDiscreteEntropyCasimir_iff
    {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)
    (dgS : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) :
    sys.IsDiscreteEntropyCasimir dgS ↔
      ∀ α, ∀ x ∈ sys.stateDomain, ∀ x' ∈ sys.stateDomain,
        (sys.M α).mulVec (dgS x x') = 0 := Iff.rfl

/-- Discrete reversible-port neutrality $\{S_{\mathrm{tot}}, H_{\mathrm{tot}}\}^d_{J_{\mathrm{port},
g_{S\beta}}} = 0$ on `stateDomain ×ˢ inputDomain`. -/
@[expose] noncomputable def ConstStructureIPHS.IsDiscreteReversiblePort
    {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)
    (dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) (tau : Fin m → ℝ) : Prop :=
  ∀ β, ∀ x ∈ sys.stateDomain, ∀ x' ∈ sys.stateDomain, ∀ u ∈ sys.inputDomain,
    discretePortBracket (sys.gS β) dgS dgH x x' u tau = 0

theorem ConstStructureIPHS.isDiscreteReversiblePort_def
    {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)
    (dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) (tau : Fin m → ℝ) :
    sys.IsDiscreteReversiblePort dgS dgH tau =
      (∀ β, ∀ x ∈ sys.stateDomain, ∀ x' ∈ sys.stateDomain, ∀ u ∈ sys.inputDomain,
        discretePortBracket (sys.gS β) dgS dgH x x' u tau = 0) := rfl

@[simp, grind =] theorem ConstStructureIPHS.isDiscreteReversiblePort_iff
    {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)
    (dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) (tau : Fin m → ℝ) :
    sys.IsDiscreteReversiblePort dgS dgH tau ↔
      ∀ β, ∀ x ∈ sys.stateDomain, ∀ x' ∈ sys.stateDomain, ∀ u ∈ sys.inputDomain,
        discretePortBracket (sys.gS β) dgS dgH x x' u tau = 0 := Iff.rfl

/-- Strong discrete reversible-port Casimir condition $g_{S\beta}\,\tau = 0$ and
$g_{S\beta}^\top\,\bar{\nabla} S(x, x') = 0$ on `stateDomain`. -/
@[expose] noncomputable def ConstStructureIPHS.IsDiscreteReversiblePortCasimir
    {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)
    (dgS : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) (tau : Fin m → ℝ) : Prop :=
  ∀ β, ∀ x ∈ sys.stateDomain, ∀ x' ∈ sys.stateDomain,
    (sys.gS β).mulVec tau = 0 ∧ (sys.gS β).transpose.mulVec (dgS x x') = 0

theorem ConstStructureIPHS.isDiscreteReversiblePortCasimir_def
    {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)
    (dgS : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) (tau : Fin m → ℝ) :
    sys.IsDiscreteReversiblePortCasimir dgS tau =
      (∀ β, ∀ x ∈ sys.stateDomain, ∀ x' ∈ sys.stateDomain,
        (sys.gS β).mulVec tau = 0 ∧ (sys.gS β).transpose.mulVec (dgS x x') = 0) := rfl

/-- Discrete-gradient state-step right-hand side of a `ConstStructureIPHS` (Section 2.4). -/
@[expose] noncomputable def ConstStructureIPHS.discreteStateRHS
    {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)
    (dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (x x' : Fin n → ℝ) (u tau : Fin m → ℝ) : Fin n → ℝ :=
  (∑ i : Fin k,
    (sys.gamma i (midpointState x x') * discreteBracket (sys.J i) dgS dgH x x') •
      (sys.J i).mulVec (dgH x x')) +
  (∑ α : Fin l, (sys.M α).mulVec (dgH x x')) +
  (∑ j : Fin kBar,
    (sys.gammaPort j (midpointState x x') u *
      discretePortBracket (sys.g j) dgS dgH x x' u tau) •
      (sys.g j).mulVec u) +
  (∑ β : Fin lBar, (sys.gS β).mulVec u)

theorem ConstStructureIPHS.discreteStateRHS_def
    {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)
    (dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (x x' : Fin n → ℝ) (u tau : Fin m → ℝ) :
    sys.discreteStateRHS dgS dgH x x' u tau =
      (∑ i : Fin k,
        (sys.gamma i (midpointState x x') * discreteBracket (sys.J i) dgS dgH x x') •
          (sys.J i).mulVec (dgH x x')) +
      (∑ α : Fin l, (sys.M α).mulVec (dgH x x')) +
      (∑ j : Fin kBar,
        (sys.gammaPort j (midpointState x x') u *
          discretePortBracket (sys.g j) dgS dgH x x' u tau) •
          (sys.g j).mulVec u) +
      (∑ β : Fin lBar, (sys.gS β).mulVec u) := rfl

/-- Discrete-gradient collocated port output $y_k$ of a `ConstStructureIPHS` (Section 2.4). -/
@[expose] noncomputable def ConstStructureIPHS.discreteOutput
    {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)
    (dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (x x' : Fin n → ℝ) (u tau : Fin m → ℝ) : Fin m → ℝ :=
  (∑ j : Fin kBar,
    (sys.gammaPort j (midpointState x x') u *
      discretePortBracket (sys.g j) dgS dgH x x' u tau) •
      (sys.g j).transpose.mulVec (dgH x x')) +
  (∑ β : Fin lBar, (sys.gS β).transpose.mulVec (dgH x x'))

theorem ConstStructureIPHS.discreteOutput_def
    {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)
    (dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (x x' : Fin n → ℝ) (u tau : Fin m → ℝ) :
    sys.discreteOutput dgS dgH x x' u tau =
      (∑ j : Fin kBar,
        (sys.gammaPort j (midpointState x x') u *
          discretePortBracket (sys.g j) dgS dgH x x' u tau) •
          (sys.g j).transpose.mulVec (dgH x x')) +
      (∑ β : Fin lBar, (sys.gS β).transpose.mulVec (dgH x x')) := rfl

/-- Extended $(n + m) \times (n + m)$ skew-symmetric block operator of a discrete IPHS step. -/
@[expose] noncomputable def ConstStructureIPHS.discreteBlockOperator
    {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)
    (dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (x x' : Fin n → ℝ) (u tau : Fin m → ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  (∑ i : Fin k,
    (sys.gamma i (midpointState x x') * discreteBracket (sys.J i) dgS dgH x x') •
      Matrix.fromBlocks (sys.J i) 0 0 0) +
  (∑ α : Fin l, Matrix.fromBlocks (sys.M α) 0 0 0) +
  (∑ j : Fin kBar,
    (sys.gammaPort j (midpointState x x') u *
      discretePortBracket (sys.g j) dgS dgH x x' u tau) •
      portSkewMatrix (sys.g j)) +
  (∑ β : Fin lBar, portSkewMatrix (sys.gS β))

theorem ConstStructureIPHS.discreteBlockOperator_def
    {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)
    (dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (x x' : Fin n → ℝ) (u tau : Fin m → ℝ) :
    sys.discreteBlockOperator dgS dgH x x' u tau =
      (∑ i : Fin k,
        (sys.gamma i (midpointState x x') * discreteBracket (sys.J i) dgS dgH x x') •
          Matrix.fromBlocks (sys.J i) 0 0 0) +
      (∑ α : Fin l, Matrix.fromBlocks (sys.M α) 0 0 0) +
      (∑ j : Fin kBar,
        (sys.gammaPort j (midpointState x x') u *
          discretePortBracket (sys.g j) dgS dgH x x' u tau) •
          portSkewMatrix (sys.g j)) +
      (∑ β : Fin lBar, portSkewMatrix (sys.gS β)) := rfl

/-- One step of the discrete-gradient integrator for a `ConstStructureIPHS` (Section 2.4). -/
@[expose] noncomputable def ConstStructureIPHS.IsDiscreteStep
    {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)
    (dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (h : ℝ) (x x' : Fin n → ℝ) (u y tau : Fin m → ℝ) : Prop :=
  x ∈ sys.stateDomain ∧ x' ∈ sys.stateDomain ∧ u ∈ sys.inputDomain ∧
    x' - x = h • sys.discreteStateRHS dgS dgH x x' u tau ∧
    y = sys.discreteOutput dgS dgH x x' u tau

theorem ConstStructureIPHS.isDiscreteStep_def
    {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)
    (dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (h : ℝ) (x x' : Fin n → ℝ) (u y tau : Fin m → ℝ) :
    sys.IsDiscreteStep dgS dgH h x x' u y tau =
      (x ∈ sys.stateDomain ∧ x' ∈ sys.stateDomain ∧ u ∈ sys.inputDomain ∧
        x' - x = h • sys.discreteStateRHS dgS dgH x x' u tau ∧
        y = sys.discreteOutput dgS dgH x x' u tau) := rfl

end Papers.arxiv_2303_08034

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Natali, Gabriel E. Bittencourt
   Moraes, "Transverse instability of periodic standing waves for the generalized nonlinear
   Schrodinger equation", arXiv:2310.03467, https://arxiv.org/abs/2310.03467. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Definitions for Transverse Instability of Periodic Standing Waves (arXiv:2310.03467)

This module defines the periodic Sobolev spaces $L^2_{\mathrm{per}}(\mathbb{T}_L)$,
$H^1_{\mathrm{per}}(\mathbb{T}_L)$, $H^2_{\mathrm{per}}(\mathbb{T}_L)$ and their real-product
counterparts $\mathbb{L}^2_{\mathrm{per}}$, $\mathbb{H}^1_{\mathrm{per}}$,
$\mathbb{H}^2_{\mathrm{per}}$, the even and odd symmetry subspaces, the 1D Fourier evaluation map,
the constrained variational functionals $\mathcal{B}_\omega$, $\mathcal{Y}_\tau$,
$\mathcal{X}_\upsilon$, the standing-wave ODE \eqref{edo}, the Hill operators $\mathcal{L}_1$,
$\mathcal{L}_2$, $\mathcal{L}$, the symplectic operator $J$, the transverse operator
$\mathcal{S}(\kappa)$, and Definition 1.1 of transverse stability/instability.
-/

public section

noncomputable section

open Complex MeasureTheory Set Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_03467

/-! ### 1. Periodic Sobolev Spaces and Product Hilbert Spaces -/

/-- Real periodic $L^2$ space $L^2_{\mathrm{per}}(\mathbb{T}_L)$ modeled on
`UnitAddTorus.periodicBoxMeasure 1 L`. -/
abbrev L2Per (L : ℝ) : Type :=
  Lp ℝ 2 (periodicBoxMeasure 1 L)

/-- Real periodic Sobolev space $H^1_{\mathrm{per}}(\mathbb{T}_L)$. -/
abbrev H1Per (L : ℝ) : Type :=
  PeriodicSobolev 1 L 1

/-- Real periodic Sobolev space $H^2_{\mathrm{per}}(\mathbb{T}_L)$. -/
abbrev H2Per (L : ℝ) : Type :=
  PeriodicSobolev 1 L 2

/-- Real-product Hilbert space $\mathbb{L}^2_{\mathrm{per}} = L^2_{\mathrm{per}} \times
L^2_{\mathrm{per}}$. -/
abbrev ProdL2Per (L : ℝ) : Type :=
  WithLp 2 (L2Per L × L2Per L)

/-- Real-product Hilbert space $\mathbb{H}^1_{\mathrm{per}} = H^1_{\mathrm{per}} \times
H^1_{\mathrm{per}}$. -/
abbrev ProdH1Per (L : ℝ) : Type :=
  WithLp 2 (H1Per L × H1Per L)

/-- Real-product Hilbert space $\mathbb{H}^2_{\mathrm{per}} = H^2_{\mathrm{per}} \times
H^2_{\mathrm{per}}$. -/
abbrev ProdH2Per (L : ℝ) : Type :=
  WithLp 2 (H2Per L × H2Per L)

private def prodWithLpCLM {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (f : E₁ →L[ℝ] F₁) (g : E₂ →L[ℝ] F₂) :
    WithLp 2 (E₁ × E₂) →L[ℝ] WithLp 2 (F₁ × F₂) :=
  { toFun := fun w ↦ WithLp.toLp 2 (f w.ofLp.1, g w.ofLp.2)
    map_add' := fun u v ↦ by
      apply (WithLp.ofLp_injective 2)
      ext <;> simp [map_add]
    map_smul' := fun c u ↦ by
      apply (WithLp.ofLp_injective 2)
      ext <;> simp [map_smul]
    cont := by
      have h1 : Continuous (fun w : WithLp 2 (E₁ × E₂) ↦ w.ofLp) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).continuous
      have h2 : Continuous (fun p : F₁ × F₂ ↦ WithLp.toLp 2 p) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ F₁ F₂).symm.continuous
      exact h2.comp ((f.continuous.comp (continuous_fst.comp h1)).prodMk
        (g.continuous.comp (continuous_snd.comp h1))) }

/-- Continuous inclusion $\mathbb{H}^2_{\mathrm{per}} \to \mathbb{L}^2_{\mathrm{per}}$. -/
def prodH2ToL2 (L : ℝ) [Fact (0 < L)] : ProdH2Per L →L[ℝ] ProdL2Per L :=
  prodWithLpCLM (PeriodicSobolev.toL2 (d := 1) (L := L) (m := 2))
    (PeriodicSobolev.toL2 (d := 1) (L := L) (m := 2))

/-- Definitional unfolding of `prodH2ToL2`. -/
theorem prodH2ToL2_def (L : ℝ) [Fact (0 < L)] (w : ProdH2Per L) :
    prodH2ToL2 L w =
      WithLp.toLp 2 (PeriodicSobolev.toL2 w.ofLp.1, PeriodicSobolev.toL2 w.ofLp.2) := by
  rfl

/-- First coordinate of `prodH2ToL2`. -/
@[simp]
theorem prodH2ToL2_fst (L : ℝ) [Fact (0 < L)] (w : ProdH2Per L) :
    WithLp.fst (prodH2ToL2 L w) = PeriodicSobolev.toL2 (WithLp.fst w) := by
  rfl

/-- Second coordinate of `prodH2ToL2`. -/
@[simp]
theorem prodH2ToL2_snd (L : ℝ) [Fact (0 < L)] (w : ProdH2Per L) :
    WithLp.snd (prodH2ToL2 L w) = PeriodicSobolev.toL2 (WithLp.snd w) := by
  rfl

/-- Continuous inclusion $\mathbb{H}^1_{\mathrm{per}} \to \mathbb{L}^2_{\mathrm{per}}$. -/
def prodH1ToL2 (L : ℝ) [Fact (0 < L)] : ProdH1Per L →L[ℝ] ProdL2Per L :=
  prodWithLpCLM (PeriodicSobolev.toL2 (d := 1) (L := L) (m := 1))
    (PeriodicSobolev.toL2 (d := 1) (L := L) (m := 1))

/-- First coordinate of `prodH1ToL2`. -/
@[simp]
theorem prodH1ToL2_fst (L : ℝ) [Fact (0 < L)] (w : ProdH1Per L) :
    WithLp.fst (prodH1ToL2 L w) = PeriodicSobolev.toL2 (WithLp.fst w) := by
  rfl

/-- Second coordinate of `prodH1ToL2`. -/
@[simp]
theorem prodH1ToL2_snd (L : ℝ) [Fact (0 < L)] (w : ProdH1Per L) :
    WithLp.snd (prodH1ToL2 L w) = PeriodicSobolev.toL2 (WithLp.snd w) := by
  rfl

/-! ### 2. Even and Odd Parity Subspaces -/

/-- Predicate that an $L^2_{\mathrm{per}}$ function is even (all sine Fourier coefficients
vanish). -/
def IsEvenL2 {L : ℝ} (u : L2Per L) : Prop :=
  ∀ k : Fin 1 → ℤ, torusSinCoeff u k = 0

/-- Definitional unfolding of `IsEvenL2`. -/
theorem isEvenL2_def {L : ℝ} (u : L2Per L) :
    IsEvenL2 u ↔ ∀ k : Fin 1 → ℤ, torusSinCoeff u k = 0 := by
  rfl

/-- Predicate that an $L^2_{\mathrm{per}}$ function is odd (all cosine Fourier coefficients
vanish). -/
def IsOddL2 {L : ℝ} (u : L2Per L) : Prop :=
  ∀ k : Fin 1 → ℤ, torusCosCoeff u k = 0

/-- Definitional unfolding of `IsOddL2`. -/
theorem isOddL2_def {L : ℝ} (u : L2Per L) :
    IsOddL2 u ↔ ∀ k : Fin 1 → ℤ, torusCosCoeff u k = 0 := by
  rfl

/-- Even subspace $H^m_{\mathrm{per,even}}(\mathbb{T}_L)$. -/
def evenSubmodule (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) : Submodule ℝ (PeriodicSobolev 1 L m) where
  carrier := { u | IsEvenL2 u.val }
  add_mem' {u v} hu hv k := by
    change torusSinCoeff (u.val + v.val) k = 0
    rw [torusSinCoeff_add_periodic hL.out, hu k, hv k, add_zero]
  zero_mem' k := by
    change torusSinCoeff (0 : L2Per L) k = 0
    exact torusSinCoeff_zero_periodic hL.out k
  smul_mem' c {u} hu k := by
    change torusSinCoeff (c • u.val) k = 0
    rw [torusSinCoeff_smul_periodic hL.out, hu k, mul_zero]

/-- Membership in `evenSubmodule`. -/
@[simp]
theorem mem_evenSubmodule_iff {L : ℝ} [Fact (0 < L)] {m : ℕ} (u : PeriodicSobolev 1 L m) :
    u ∈ evenSubmodule L m ↔ IsEvenL2 u.val := by
  rfl

/-- `evenSubmodule L m` is a closed subspace of `PeriodicSobolev 1 L m`. -/
theorem isClosed_evenSubmodule (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    IsClosed (evenSubmodule L m : Set (PeriodicSobolev 1 L m)) := by
  have heq : (evenSubmodule L m : Set (PeriodicSobolev 1 L m)) =
      ⋂ k : Fin 1 → ℤ, { u | PeriodicSobolev.sinCoeffCLM (d := 1) (L := L) (m := m) k u = 0 } := by
    ext u
    simp only [SetLike.mem_coe, mem_evenSubmodule_iff, isEvenL2_def, mem_iInter, mem_ofPred_eq,
      PeriodicSobolev.sinCoeffCLM_apply]
  rw [heq]
  exact isClosed_iInter fun k ↦
    isClosed_eq
      (PeriodicSobolev.sinCoeffCLM (d := 1) (L := L) (m := m) k).continuous continuous_const

/-- `evenSubmodule L m` is a complete Hilbert space. -/
instance instCompleteSpaceEvenSubmodule (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    CompleteSpace (evenSubmodule L m) :=
  (isClosed_evenSubmodule L m).completeSpace_coe

/-- Odd subspace $H^m_{\mathrm{per,odd}}(\mathbb{T}_L)$. -/
def oddSubmodule (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) : Submodule ℝ (PeriodicSobolev 1 L m) where
  carrier := { u | IsOddL2 u.val }
  add_mem' {u v} hu hv k := by
    change torusCosCoeff (u.val + v.val) k = 0
    rw [torusCosCoeff_add_periodic hL.out, hu k, hv k, add_zero]
  zero_mem' k := by
    change torusCosCoeff (0 : L2Per L) k = 0
    exact torusCosCoeff_zero_periodic hL.out k
  smul_mem' c {u} hu k := by
    change torusCosCoeff (c • u.val) k = 0
    rw [torusCosCoeff_smul_periodic hL.out, hu k, mul_zero]

/-- Membership in `oddSubmodule`. -/
@[simp]
theorem mem_oddSubmodule_iff {L : ℝ} [Fact (0 < L)] {m : ℕ} (u : PeriodicSobolev 1 L m) :
    u ∈ oddSubmodule L m ↔ IsOddL2 u.val := by
  rfl

/-- `oddSubmodule L m` is a closed subspace of `PeriodicSobolev 1 L m`. -/
theorem isClosed_oddSubmodule (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    IsClosed (oddSubmodule L m : Set (PeriodicSobolev 1 L m)) := by
  have heq : (oddSubmodule L m : Set (PeriodicSobolev 1 L m)) =
      ⋂ k : Fin 1 → ℤ, { u | PeriodicSobolev.cosCoeffCLM (d := 1) (L := L) (m := m) k u = 0 } := by
    ext u
    simp only [SetLike.mem_coe, mem_oddSubmodule_iff, isOddL2_def, mem_iInter, mem_ofPred_eq,
      PeriodicSobolev.cosCoeffCLM_apply]
  rw [heq]
  exact isClosed_iInter fun k ↦
    isClosed_eq
      (PeriodicSobolev.cosCoeffCLM (d := 1) (L := L) (m := m) k).continuous continuous_const

/-- `oddSubmodule L m` is a complete Hilbert space. -/
instance instCompleteSpaceOddSubmodule (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    CompleteSpace (oddSubmodule L m) :=
  (isClosed_oddSubmodule L m).completeSpace_coe

/-- Even $L^2$ subspace $L^2_{\mathrm{per,even}}(\mathbb{T}_L)$. -/
def evenL2Submodule (L : ℝ) [hL : Fact (0 < L)] : Submodule ℝ (L2Per L) where
  carrier := { u | IsEvenL2 u }
  add_mem' {u v} hu hv k := by rw [torusSinCoeff_add_periodic hL.out, hu k, hv k, add_zero]
  zero_mem' k := torusSinCoeff_zero_periodic hL.out k
  smul_mem' c {u} hu k := by rw [torusSinCoeff_smul_periodic hL.out, hu k, mul_zero]

/-- Membership in `evenL2Submodule`. -/
@[simp]
theorem mem_evenL2Submodule_iff {L : ℝ} [Fact (0 < L)] (u : L2Per L) :
    u ∈ evenL2Submodule L ↔ IsEvenL2 u := by
  rfl

/-- Odd $L^2$ subspace $L^2_{\mathrm{per,odd}}(\mathbb{T}_L)$. -/
def oddL2Submodule (L : ℝ) [hL : Fact (0 < L)] : Submodule ℝ (L2Per L) where
  carrier := { u | IsOddL2 u }
  add_mem' {u v} hu hv k := by rw [torusCosCoeff_add_periodic hL.out, hu k, hv k, add_zero]
  zero_mem' k := torusCosCoeff_zero_periodic hL.out k
  smul_mem' c {u} hu k := by rw [torusCosCoeff_smul_periodic hL.out, hu k, mul_zero]

/-- Membership in `oddL2Submodule`. -/
@[simp]
theorem mem_oddL2Submodule_iff {L : ℝ} [Fact (0 < L)] (u : L2Per L) :
    u ∈ oddL2Submodule L ↔ IsOddL2 u := by
  rfl

/-! ### 3. 1D Torus Map and Pointwise Fourier Evaluation -/

/-- Canonical projection $\mathbb{R} \to \mathbb{T}_1 = (\mathbb{R}/\mathbb{Z})^1$ rescaled by
period $L$: $x \mapsto (x / L \bmod 1)$. -/
def toTorus1 (L : ℝ) (x : ℝ) : UnitAddTorus (Fin 1) :=
  fun _ ↦ ((x / L : ℝ) : AddCircle (1 : ℝ))

/-- Definitional unfolding of `toTorus1`. -/
theorem toTorus1_def (L : ℝ) (x : ℝ) :
    toTorus1 L x = fun _ ↦ ((x / L : ℝ) : AddCircle (1 : ℝ)) := by
  rfl

/-- `toTorus1 L` is $L$-periodic when `L ≠ 0`. -/
theorem toTorus1_add_period {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    toTorus1 L (x + L) = toTorus1 L x := by
  funext i
  simp only [toTorus1_def, add_div, div_self hL, QuotientAddGroup.mk_add,
    AddCircle.coe_period, add_zero]

/-- `toTorus1 L` is odd. -/
theorem toTorus1_neg (L : ℝ) (x : ℝ) :
    toTorus1 L (-x) = -toTorus1 L x := by
  funext i
  simp only [toTorus1_def, Pi.neg_apply, neg_div, QuotientAddGroup.mk_neg]

/-- `toTorus1 L` is continuous. -/
theorem continuous_toTorus1 (L : ℝ) : Continuous (toTorus1 L) :=
  continuous_pi fun _ ↦
    QuotientAddGroup.continuous_mk.comp (continuous_id.div_const L)

/-- Pointwise Fourier series evaluation on `UnitAddTorus (Fin 1)`. -/
def evalTorus {L : ℝ} (u : H1Per L) (z : UnitAddTorus (Fin 1)) : ℝ :=
  ∑' k : Fin 1 → ℤ,
    (torusCosCoeff u.val k * (mFourier k z).re -
     torusSinCoeff u.val k * (mFourier k z).im)

/-- Definitional unfolding of `evalTorus`. -/
theorem evalTorus_def {L : ℝ} (u : H1Per L) (z : UnitAddTorus (Fin 1)) :
    evalTorus u z = ∑' k : Fin 1 → ℤ,
      (torusCosCoeff u.val k * (mFourier k z).re -
       torusSinCoeff u.val k * (mFourier k z).im) := by
  rfl

/-- Pointwise Fourier series evaluation of an $H^1_{\mathrm{per}}(\mathbb{T}_L)$ function on
$\mathbb{R}$. -/
def eval1D {L : ℝ} (u : H1Per L) (x : ℝ) : ℝ :=
  evalTorus u (toTorus1 L x)

/-- Definitional unfolding of `eval1D`. -/
theorem eval1D_def {L : ℝ} (u : H1Per L) (x : ℝ) :
    eval1D u x = ∑' k : Fin 1 → ℤ,
      (torusCosCoeff u.val k * (mFourier k (toTorus1 L x)).re -
       torusSinCoeff u.val k * (mFourier k (toTorus1 L x)).im) := by
  rfl

/-- `eval1D u x = evalTorus u (toTorus1 L x)`. -/
theorem eval1D_eq_evalTorus {L : ℝ} (u : H1Per L) (x : ℝ) :
    eval1D u x = evalTorus u (toTorus1 L x) := by
  rfl

/-- `eval1D u` is $L$-periodic whenever `L ≠ 0`. -/
theorem eval1D_periodic {L : ℝ} (hL : L ≠ 0) (u : H1Per L) :
    Function.Periodic (eval1D u) L := fun x ↦ by
  rw [eval1D_eq_evalTorus, eval1D_eq_evalTorus, toTorus1_add_period hL]

/-! ### 4. Variational Functional, Constraint Sets, and Standing-Wave ODE -/

/-- Variational energy functional $\mathcal{B}_\omega(u) = \frac{1}{2} \int_0^L (|u_x|^2 +
\omega |u|^2)\,dx$ on $\mathbb{H}^1_{\mathrm{per}}(\mathbb{T}_L)$. -/
def energyB (L ω : ℝ) (u : ProdH1Per L) : ℝ :=
  (1 / 2 : ℝ) * (periodicGradEnergy 1 L u.ofLp.1 + periodicGradEnergy 1 L u.ofLp.2 +
    ω * (‖u.ofLp.1.val‖ ^ 2 + ‖u.ofLp.2.val‖ ^ 2))

/-- Definitional unfolding of `energyB`. -/
theorem energyB_def (L ω : ℝ) (u : ProdH1Per L) :
    energyB L ω u =
      (1 / 2 : ℝ) * (periodicGradEnergy 1 L u.ofLp.1 + periodicGradEnergy 1 L u.ofLp.2 +
        ω * (‖u.ofLp.1.val‖ ^ 2 + ‖u.ofLp.2.val‖ ^ 2)) := by
  rfl

/-- $L^{\alpha+2}$ constraint integral $\int_0^L |u(x)|^{\alpha+2}\,dx$ for
$u = (u_1, u_2) \in \mathbb{H}^1_{\mathrm{per}}(\mathbb{T}_L)$. -/
def lpPowerIntegral (L α : ℝ) (u : ProdH1Per L) : ℝ :=
  ∫ x in (0 : ℝ)..L, ((eval1D u.ofLp.1 x) ^ 2 + (eval1D u.ofLp.2 x) ^ 2) ^ ((α + 2) / 2)

/-- Definitional unfolding of `lpPowerIntegral`. -/
theorem lpPowerIntegral_def (L α : ℝ) (u : ProdH1Per L) :
    lpPowerIntegral L α u =
      ∫ x in (0 : ℝ)..L,
        ((eval1D u.ofLp.1 x) ^ 2 + (eval1D u.ofLp.2 x) ^ 2) ^ ((α + 2) / 2) := by
  rfl

/-- Even constraint manifold $\mathcal{Y}_\tau = \{ u \in \mathbb{H}^1_{\mathrm{per,even}} :
\int_0^L |u|^{\alpha+2}\,dx = \tau \}$. -/
def evenConstraintSet (L α τ : ℝ) : Set (ProdH1Per L) :=
  { u | IsEvenL2 u.ofLp.1.val ∧ IsEvenL2 u.ofLp.2.val ∧ lpPowerIntegral L α u = τ }

/-- Membership in `evenConstraintSet`. -/
@[simp]
theorem mem_evenConstraintSet_iff (L α τ : ℝ) (u : ProdH1Per L) :
    u ∈ evenConstraintSet L α τ ↔
      IsEvenL2 u.ofLp.1.val ∧ IsEvenL2 u.ofLp.2.val ∧ lpPowerIntegral L α u = τ := by
  rfl

/-- Odd constraint manifold $\mathcal{X}_\upsilon = \{ u \in \mathbb{H}^1_{\mathrm{per,odd}} :
\int_0^L |u|^{\alpha+2}\,dx = \upsilon \}$. -/
def oddConstraintSet (L α υ : ℝ) : Set (ProdH1Per L) :=
  { u | IsOddL2 u.ofLp.1.val ∧ IsOddL2 u.ofLp.2.val ∧ lpPowerIntegral L α u = υ }

/-- Membership in `oddConstraintSet`. -/
@[simp]
theorem mem_oddConstraintSet_iff (L α υ : ℝ) (u : ProdH1Per L) :
    u ∈ oddConstraintSet L α υ ↔
      IsOddL2 u.ofLp.1.val ∧ IsOddL2 u.ofLp.2.val ∧ lpPowerIntegral L α u = υ := by
  rfl

/-- Infimum $\Gamma_\omega = \inf_{u \in \mathcal{Y}_\tau} \mathcal{B}_\omega(u)$ of
\eqref{min-problem}. -/
def infEvenEnergy (L α ω τ : ℝ) : ℝ :=
  sInf (energyB L ω '' evenConstraintSet L α τ)

/-- Definitional unfolding of `infEvenEnergy`. -/
theorem infEvenEnergy_def (L α ω τ : ℝ) :
    infEvenEnergy L α ω τ = sInf (energyB L ω '' evenConstraintSet L α τ) := by
  rfl

/-- Infimum $\Omega_\omega = \inf_{u \in \mathcal{X}_\upsilon} \mathcal{B}_\omega(u)$ of
\eqref{min-problem-odd}. -/
def infOddEnergy (L α ω υ : ℝ) : ℝ :=
  sInf (energyB L ω '' oddConstraintSet L α υ)

/-- Definitional unfolding of `infOddEnergy`. -/
theorem infOddEnergy_def (L α ω υ : ℝ) :
    infOddEnergy L α ω υ = sInf (energyB L ω '' oddConstraintSet L α υ) := by
  rfl

/-- Classical real $L$-periodic solution of the standing-wave ODE \eqref{edo}:
$-\varphi'' + \omega \varphi - |\varphi|^\alpha \varphi = 0$. -/
def IsPeriodicWaveSol (L α ω : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ Function.Periodic φ L ∧
    ∀ x : ℝ, -(deriv (deriv φ) x) + ω * φ x - |φ x| ^ α * φ x = 0

/-- Characterization of `IsPeriodicWaveSol`. -/
theorem isPeriodicWaveSol_iff (L α ω : ℝ) (φ : ℝ → ℝ) :
    IsPeriodicWaveSol L α ω φ ↔
      ContDiff ℝ 2 φ ∧ Function.Periodic φ L ∧
        ∀ x : ℝ, -(deriv (deriv φ) x) + ω * φ x - |φ x| ^ α * φ x = 0 := by
  rfl

/-- Classical complex $L$-periodic solution of $-\Phi'' + \omega \Phi = c_2 |\Phi|^\alpha \Phi$
(the Euler-Lagrange equation \eqref{eqtiwhc2}; $c_2 = 1$ gives \eqref{eq-min-problem}). -/
def IsComplexWaveSolWithMult (L α ω c₂ : ℝ) (Φ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 Φ ∧ Function.Periodic Φ L ∧
    ∀ x : ℝ, -(deriv (deriv Φ) x) + (ω : ℂ) * Φ x = (c₂ : ℂ) * ((‖Φ x‖ ^ α : ℝ) : ℂ) * Φ x

/-- Characterization of `IsComplexWaveSolWithMult`. -/
theorem isComplexWaveSolWithMult_iff (L α ω c₂ : ℝ) (Φ : ℝ → ℂ) :
    IsComplexWaveSolWithMult L α ω c₂ Φ ↔
      ContDiff ℝ 2 Φ ∧ Function.Periodic Φ L ∧
        ∀ x : ℝ,
          -(deriv (deriv Φ) x) + (ω : ℂ) * Φ x = (c₂ : ℂ) * ((‖Φ x‖ ^ α : ℝ) : ℂ) * Φ x := by
  rfl

/-- Classical complex $L$-periodic solution of \eqref{eq-min-problem}:
$-\Phi'' + \omega \Phi - |\Phi|^\alpha \Phi = 0$. -/
def IsComplexWaveSol (L α ω : ℝ) (Φ : ℝ → ℂ) : Prop :=
  IsComplexWaveSolWithMult L α ω 1 Φ

/-- Characterization of `IsComplexWaveSol`. -/
theorem isComplexWaveSol_iff (L α ω : ℝ) (Φ : ℝ → ℂ) :
    IsComplexWaveSol L α ω Φ ↔ IsComplexWaveSolWithMult L α ω 1 Φ := by
  rfl

/-- A function `φ : ℝ → ℝ` has minimal period `L > 0`. -/
def HasMinimalPeriod (φ : ℝ → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ Function.Periodic φ L ∧ ∀ T : ℝ, 0 < T → T < L → ¬ Function.Periodic φ T

/-- Characterization of `HasMinimalPeriod`. -/
theorem hasMinimalPeriod_iff (φ : ℝ → ℝ) (L : ℝ) :
    HasMinimalPeriod φ L ↔
      0 < L ∧ Function.Periodic φ L ∧ ∀ T : ℝ, 0 < T → T < L → ¬ Function.Periodic φ T := by
  rfl

/-! ### 5. Potential Multiplication, Hill Operators, Symplectic Matrix, and $\mathcal{S}(\kappa)$ -/

private theorem liftPeriodic_desc {L : ℝ} {q : ℝ → ℝ} (hq_per : Function.Periodic q L)
    {a b : ℝ} (hab : (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ))) :
    q (L * a) = q (L * b) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hab
  rcases hab with ⟨n, hn⟩
  have hba : b = a + (n : ℝ) := by
    have : (-a) + b = (n : ℝ) * 1 := by simpa [zsmul_eq_mul] using hn.symm
    linarith
  rw [hba, mul_add, mul_comm L (n : ℝ), hq_per.int_mul n (L * a)]

/-- Lift an $L$-periodic function `q : ℝ → ℝ` to `UnitAddTorus (Fin 1) → ℝ`. -/
def liftPeriodicToTorus (L : ℝ) (q : ℝ → ℝ) (hq_per : Function.Periodic q L)
    (z : UnitAddTorus (Fin 1)) : ℝ :=
  Quotient.liftOn' (z 0) (fun a : ℝ ↦ q (L * a))
    (fun _ _ h ↦ liftPeriodic_desc hq_per (Quotient.sound' h))

/-- Pointwise evaluation of `liftPeriodicToTorus` on `toTorus1 L x`. -/
@[simp]
theorem liftPeriodicToTorus_toTorus1 {L : ℝ} (hL : L ≠ 0) (q : ℝ → ℝ)
    (hq_per : Function.Periodic q L) (x : ℝ) :
    liftPeriodicToTorus L q hq_per (toTorus1 L x) = q x := by
  change q (L * (x / L)) = q x
  rw [mul_div_cancel₀ x hL]

/-- Continuity of `liftPeriodicToTorus`. -/
theorem continuous_liftPeriodicToTorus {L : ℝ} {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_per : Function.Periodic q L) :
    Continuous (liftPeriodicToTorus L q hq_per) := by
  have hq : Continuous (fun t : AddCircle (1 : ℝ) ↦
      Quotient.liftOn' t (fun a : ℝ ↦ q (L * a))
        (fun _ _ h ↦ liftPeriodic_desc hq_per (Quotient.sound' h))) :=
    continuous_quot_lift _ (hq_cont.comp (continuous_const.mul continuous_id))
  exact hq.comp (continuous_apply 0)

private theorem mulPotential_bound {L : ℝ} {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_per : Function.Periodic q L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : UnitAddTorus (Fin 1), ‖liftPeriodicToTorus L q hq_per x‖ ≤ C := by
  have hcont := continuous_liftPeriodicToTorus hq_cont hq_per
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact ⟨max M 0, le_max_right M 0, fun x ↦ (hM x (mem_univ x)).trans (le_max_left M 0)⟩

private theorem mulPotential_eLpNorm_le {L : ℝ} {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_per : Function.Periodic q L) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : UnitAddTorus (Fin 1), ‖liftPeriodicToTorus L q hq_per x‖ ≤ C) (u : L2Per L) :
    eLpNorm (fun x ↦ liftPeriodicToTorus L q hq_per x * u x) 2 (periodicBoxMeasure 1 L) ≤
      ENNReal.ofReal C * eLpNorm u 2 (periodicBoxMeasure 1 L) := by
  have h1 : eLpNorm (fun x ↦ liftPeriodicToTorus L q hq_per x * u x) 2 (periodicBoxMeasure 1 L) ≤
      eLpNorm (C • (u : UnitAddTorus (Fin 1) → ℝ)) 2 (periodicBoxMeasure 1 L) := by
    refine eLpNorm_mono
      ((continuous_liftPeriodicToTorus hq_cont hq_per).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable u)) fun x ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Real.norm_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have h2 : eLpNorm (C • (u : UnitAddTorus (Fin 1) → ℝ)) 2 (periodicBoxMeasure 1 L) =
      ENNReal.ofReal C * eLpNorm u 2 (periodicBoxMeasure 1 L) := by
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hC0]
  exact h1.trans_eq h2

private theorem mulPotential_memLp {L : ℝ} {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_per : Function.Periodic q L) (u : L2Per L) :
    MemLp (fun x ↦ liftPeriodicToTorus L q hq_per x * u x) 2 (periodicBoxMeasure 1 L) := by
  obtain ⟨C, hC0, hC⟩ := mulPotential_bound hq_cont hq_per
  exact lt_of_le_of_lt (mulPotential_eLpNorm_le hq_cont hq_per hC0 hC u)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top u))

/-- Bounded multiplication operator $u \mapsto q \cdot u$ on `L2Per L` for a continuous $L$-periodic
potential `q : ℝ → ℝ`. -/
def mulPotentialCLM (L : ℝ) (q : ℝ → ℝ) (hq_cont : Continuous q)
    (hq_per : Function.Periodic q L) : L2Per L →L[ℝ] L2Per L := by
  have hbdd := mulPotential_bound hq_cont hq_per
  let C : ℝ := Classical.choose hbdd
  have hC0 : 0 ≤ C := (Classical.choose_spec hbdd).1
  have hC : ∀ x : UnitAddTorus (Fin 1), ‖liftPeriodicToTorus L q hq_per x‖ ≤ C :=
    (Classical.choose_spec hbdd).2
  let fLin : L2Per L →ₗ[ℝ] L2Per L :=
    { toFun := fun u ↦ (mulPotential_memLp hq_cont hq_per u).toLp
        (fun x ↦ liftPeriodicToTorus L q hq_per x * u x)
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (mulPotential_memLp hq_cont hq_per u),
          MemLp.coeFn_toLp (mulPotential_memLp hq_cont hq_per v),
          MemLp.coeFn_toLp (mulPotential_memLp hq_cont hq_per (u + v)),
          Lp.coeFn_add u v,
          Lp.coeFn_add ((mulPotential_memLp hq_cont hq_per u).toLp _)
            ((mulPotential_memLp hq_cont hq_per v).toLp _)] with x hu hv huv hadd1 hadd2
        rw [huv, hadd2, Pi.add_apply, hu, hv, hadd1, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (mulPotential_memLp hq_cont hq_per u),
          MemLp.coeFn_toLp (mulPotential_memLp hq_cont hq_per (c • u)),
          Lp.coeFn_smul c u,
          Lp.coeFn_smul c ((mulPotential_memLp hq_cont hq_per u).toLp _)] with x hu hcu hsm1 hsm2
        simp only [RingHom.id_apply]
        rw [hcu, hsm2, Pi.smul_apply, hu, hsm1, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
  exact fLin.mkContinuous C fun u ↦ by
    change ‖(mulPotential_memLp hq_cont hq_per u).toLp
      (fun x ↦ liftPeriodicToTorus L q hq_per x * u x)‖ ≤ C * ‖u‖
    rw [Lp.norm_toLp]
    have hle := mulPotential_eLpNorm_le hq_cont hq_per hC0 hC u
    calc (eLpNorm (fun x ↦ liftPeriodicToTorus L q hq_per x * u x) 2
          (periodicBoxMeasure 1 L)).toReal
        ≤ (ENNReal.ofReal C * eLpNorm u 2 (periodicBoxMeasure 1 L)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) hle
      _ = C * ‖u‖ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0, Lp.norm_def]

/-- Almost-everywhere pointwise action of `mulPotentialCLM`. -/
theorem mulPotentialCLM_coeFn {L : ℝ} {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_per : Function.Periodic q L) (u : L2Per L) :
    (mulPotentialCLM L q hq_cont hq_per u : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      fun x ↦ liftPeriodicToTorus L q hq_per x * u x := by
  exact MemLp.coeFn_toLp (mulPotential_memLp hq_cont hq_per u)

/-- `mulPotentialCLM` is symmetric on `L2Per L`. -/
theorem inner_mulPotentialCLM_symm {L : ℝ} {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_per : Function.Periodic q L) (u v : L2Per L) :
    ⟪mulPotentialCLM L q hq_cont hq_per u, v⟫_ℝ = ⟪u, mulPotentialCLM L q hq_cont hq_per v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulPotentialCLM_coeFn hq_cont hq_per u,
    mulPotentialCLM_coeFn hq_cont hq_per v] with x hu hv
  rw [hu, hv]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Potential of $\mathcal{L}_1$: $Q_1(x) = \omega - (\alpha + 1)|\varphi(x)|^\alpha$. -/
def potential1 (α ω : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ω - (α + 1) * |φ x| ^ α

/-- Pointwise evaluation of `potential1`. -/
@[simp]
theorem potential1_apply (α ω : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    potential1 α ω φ x = ω - (α + 1) * |φ x| ^ α := by
  rfl

/-- Potential of $\mathcal{L}_2$: $Q_2(x) = \omega - |\varphi(x)|^\alpha$. -/
def potential2 (α ω : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ω - |φ x| ^ α

/-- Pointwise evaluation of `potential2`. -/
@[simp]
theorem potential2_apply (α ω : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    potential2 α ω φ x = ω - |φ x| ^ α := by
  rfl

/-- Continuity of `potential1` for `0 < α` and continuous `φ`. -/
theorem continuous_potential1 {α ω : ℝ} (hα : 0 < α) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (potential1 α ω φ) := by
  unfold potential1
  exact continuous_const.sub
    (continuous_const.mul ((hφ.abs).rpow_const fun _ ↦ Or.inr hα.le))

/-- Periodicity of `potential1` for $L$-periodic `φ`. -/
theorem periodic_potential1 {L α ω : ℝ} {φ : ℝ → ℝ} (hφ : Function.Periodic φ L) :
    Function.Periodic (potential1 α ω φ) L := fun x ↦ by
  simp [potential1, hφ x]

/-- Continuity of `potential2` for `0 < α` and continuous `φ`. -/
theorem continuous_potential2 {α ω : ℝ} (hα : 0 < α) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (potential2 α ω φ) := by
  unfold potential2
  exact continuous_const.sub ((hφ.abs).rpow_const fun _ ↦ Or.inr hα.le)

/-- Periodicity of `potential2` for $L$-periodic `φ`. -/
theorem periodic_potential2 {L α ω : ℝ} {φ : ℝ → ℝ} (hφ : Function.Periodic φ L) :
    Function.Periodic (potential2 α ω φ) L := fun x ↦ by
  simp [potential2, hφ x]

/-- Hill operator $\mathcal{L}_1 = -\partial_x^2 + \omega - (\alpha + 1)|\varphi|^\alpha :
H^2_{\mathrm{per}} \to L^2_{\mathrm{per}}$. -/
def hillOp1 (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ) (hφ_cont : Continuous φ)
    (hφ_per : Function.Periodic φ L) : H2Per L →L[ℝ] L2Per L :=
  -(PeriodicSobolev.toL2 (d := 1) (L := L) (m := 0)).comp (periodicLaplacianL 1 L 0) +
    (mulPotentialCLM L (potential1 α ω φ) (continuous_potential1 hα hφ_cont)
      (periodic_potential1 hφ_per)).comp (PeriodicSobolev.toL2 (d := 1) (L := L) (m := 2))

/-- Action of `hillOp1` on an element of `H2Per L`. -/
theorem hillOp1_apply (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) (u : H2Per L) :
    hillOp1 L α ω hα φ hφ_cont hφ_per u =
      -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 u) +
        mulPotentialCLM L (potential1 α ω φ) (continuous_potential1 hα hφ_cont)
          (periodic_potential1 hφ_per) (PeriodicSobolev.toL2 u) := by
  rfl

/-- Hill operator $\mathcal{L}_2 = -\partial_x^2 + \omega - |\varphi|^\alpha :
H^2_{\mathrm{per}} \to L^2_{\mathrm{per}}$. -/
def hillOp2 (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ) (hφ_cont : Continuous φ)
    (hφ_per : Function.Periodic φ L) : H2Per L →L[ℝ] L2Per L :=
  -(PeriodicSobolev.toL2 (d := 1) (L := L) (m := 0)).comp (periodicLaplacianL 1 L 0) +
    (mulPotentialCLM L (potential2 α ω φ) (continuous_potential2 hα hφ_cont)
      (periodic_potential2 hφ_per)).comp (PeriodicSobolev.toL2 (d := 1) (L := L) (m := 2))

/-- Action of `hillOp2` on an element of `H2Per L`. -/
theorem hillOp2_apply (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) (u : H2Per L) :
    hillOp2 L α ω hα φ hφ_cont hφ_per u =
      -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 u) +
        mulPotentialCLM L (potential2 α ω φ) (continuous_potential2 hα hφ_cont)
          (periodic_potential2 hφ_per) (PeriodicSobolev.toL2 u) := by
  rfl

/-- Diagonal linearized operator $\mathcal{L} = \mathrm{diag}(\mathcal{L}_1, \mathcal{L}_2) :
\mathbb{H}^2_{\mathrm{per}} \to \mathbb{L}^2_{\mathrm{per}}$ of \eqref{operator-Lcal}. -/
def diagOpL (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ) (hφ_cont : Continuous φ)
    (hφ_per : Function.Periodic φ L) : ProdH2Per L →L[ℝ] ProdL2Per L :=
  prodWithLpCLM (hillOp1 L α ω hα φ hφ_cont hφ_per) (hillOp2 L α ω hα φ hφ_cont hφ_per)

/-- First coordinate of `diagOpL`. -/
@[simp]
theorem diagOpL_fst (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) (w : ProdH2Per L) :
    WithLp.fst (diagOpL L α ω hα φ hφ_cont hφ_per w) =
      hillOp1 L α ω hα φ hφ_cont hφ_per (WithLp.fst w) := by
  rfl

/-- Second coordinate of `diagOpL`. -/
@[simp]
theorem diagOpL_snd (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) (w : ProdH2Per L) :
    WithLp.snd (diagOpL L α ω hα φ hφ_cont hφ_per w) =
      hillOp2 L α ω hα φ hφ_cont hφ_per (WithLp.snd w) := by
  rfl

/-- Symplectic operator $J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ on
$\mathbb{L}^2_{\mathrm{per}}$. -/
def symplecticJ (L : ℝ) : ProdL2Per L →L[ℝ] ProdL2Per L :=
  { toFun := fun w ↦ WithLp.toLp 2 (-w.ofLp.2, w.ofLp.1)
    map_add' := fun u v ↦ by
      apply (WithLp.ofLp_injective 2)
      exact Prod.ext (by change -(u.ofLp.2 + v.ofLp.2) = -u.ofLp.2 + -v.ofLp.2; abel) rfl
    map_smul' := fun c u ↦ by
      apply (WithLp.ofLp_injective 2)
      exact Prod.ext (by change -(c • u.ofLp.2) = c • (-u.ofLp.2); exact (smul_neg c _).symm) rfl
    cont := by
      have h1 : Continuous (fun w : ProdL2Per L ↦ w.ofLp) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Per L) (L2Per L)).continuous
      have h2 : Continuous (fun p : L2Per L × L2Per L ↦ WithLp.toLp 2 p) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Per L) (L2Per L)).symm.continuous
      exact h2.comp ((continuous_snd.comp h1).neg.prodMk (continuous_fst.comp h1)) }

/-- First coordinate of `symplecticJ`. -/
@[simp]
theorem symplecticJ_fst (L : ℝ) (w : ProdL2Per L) :
    WithLp.fst (symplecticJ L w) = -WithLp.snd w := by
  rfl

/-- Second coordinate of `symplecticJ`. -/
@[simp]
theorem symplecticJ_snd (L : ℝ) (w : ProdL2Per L) :
    WithLp.snd (symplecticJ L w) = WithLp.fst w := by
  rfl

/-- $J^2 = -\mathrm{Id}$. -/
theorem symplecticJ_comp_symplecticJ (L : ℝ) (w : ProdL2Per L) :
    symplecticJ L (symplecticJ L w) = -w := by
  apply (WithLp.ofLp_injective 2)
  exact Prod.ext rfl rfl

/-- $J$ is skew-adjoint: $\langle J u, v \rangle = -\langle u, J v \rangle$. -/
theorem inner_symplecticJ_left (L : ℝ) (u v : ProdL2Per L) :
    ⟪symplecticJ L u, v⟫_ℝ = -⟪u, symplecticJ L v⟫_ℝ := by
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, symplecticJ_fst,
    symplecticJ_snd, inner_neg_left, inner_neg_right]
  ring

/-- Transverse operator $\mathcal{S}(\kappa) = J^{-1} \mathrm{diag}(\mathcal{L}_1 + \kappa^2,
\mathcal{L}_2 + \kappa^2) J = \mathrm{diag}(\mathcal{L}_2 + \kappa^2, \mathcal{L}_1 +
\kappa^2)$ of \eqref{Sk}. -/
def transverseOpS (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) (κ : ℝ) :
    ProdH2Per L →L[ℝ] ProdL2Per L :=
  prodWithLpCLM
    (hillOp2 L α ω hα φ hφ_cont hφ_per +
      (κ ^ 2) • PeriodicSobolev.toL2 (d := 1) (L := L) (m := 2))
    (hillOp1 L α ω hα φ hφ_cont hφ_per +
      (κ ^ 2) • PeriodicSobolev.toL2 (d := 1) (L := L) (m := 2))

/-- First coordinate of `transverseOpS`. -/
@[simp]
theorem transverseOpS_fst (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) (κ : ℝ) (w : ProdH2Per L) :
    WithLp.fst (transverseOpS L α ω hα φ hφ_cont hφ_per κ w) =
      hillOp2 L α ω hα φ hφ_cont hφ_per (WithLp.fst w) +
        (κ ^ 2) • PeriodicSobolev.toL2 (WithLp.fst w) := by
  rfl

/-- Second coordinate of `transverseOpS`. -/
@[simp]
theorem transverseOpS_snd (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) (κ : ℝ) (w : ProdH2Per L) :
    WithLp.snd (transverseOpS L α ω hα φ hφ_cont hφ_per κ w) =
      hillOp1 L α ω hα φ hφ_cont hφ_per (WithLp.snd w) +
        (κ ^ 2) • PeriodicSobolev.toL2 (WithLp.snd w) := by
  rfl

/-- Verification of the conjugation identity \eqref{Sk}:
$\mathcal{S}(\kappa) w = -J ((\mathcal{L} + \kappa^2) (J w))$ for $w \in \mathbb{H}^2$. -/
theorem transverseOpS_eq_conj_diagOpL (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) (κ : ℝ) (w : ProdH2Per L) :
    transverseOpS L α ω hα φ hφ_cont hφ_per κ w =
      -symplecticJ L
        (diagOpL L α ω hα φ hφ_cont hφ_per (WithLp.toLp 2 (-w.ofLp.2, w.ofLp.1)) +
          (κ ^ 2) • symplecticJ L (prodH2ToL2 L w)) := by
  apply (WithLp.ofLp_injective 2)
  refine Prod.ext ?_ ?_
  · change hillOp2 L α ω hα φ hφ_cont hφ_per w.ofLp.1 +
        (κ ^ 2) • PeriodicSobolev.toL2 w.ofLp.1 =
      -(-(hillOp2 L α ω hα φ hφ_cont hφ_per w.ofLp.1 +
        (κ ^ 2) • PeriodicSobolev.toL2 w.ofLp.1))
    rw [neg_neg]
  · change hillOp1 L α ω hα φ hφ_cont hφ_per w.ofLp.2 +
        (κ ^ 2) • PeriodicSobolev.toL2 w.ofLp.2 =
      -(hillOp1 L α ω hα φ hφ_cont hφ_per (-w.ofLp.2) +
        (κ ^ 2) • (-PeriodicSobolev.toL2 w.ofLp.2))
    rw [map_neg, smul_neg, ← neg_add, neg_neg]

/-- Derivative operator $\mathcal{S}'(\kappa) = 2\kappa\,\mathrm{Id}$ of $\mathcal{S}(\kappa)$ with
respect to $\kappa$. -/
def transverseOpSDeriv (L : ℝ) [Fact (0 < L)] (κ : ℝ) : ProdH2Per L →L[ℝ] ProdL2Per L :=
  (2 * κ) • prodH2ToL2 L

/-- Action of `transverseOpSDeriv`. -/
@[simp]
theorem transverseOpSDeriv_apply (L : ℝ) [Fact (0 < L)] (κ : ℝ) (w : ProdH2Per L) :
    transverseOpSDeriv L κ w = (2 * κ) • prodH2ToL2 L w := by
  rfl

/-! ### 6. Quadratic Forms and Definition 1.1 (Transverse Stability / Instability) -/

/-- Bilinear form associated to $\mathcal{L}_1$ on $H^1_{\mathrm{per}}(\mathbb{T}_L)$. -/
def hillForm1 (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) (u v : H1Per L) : ℝ :=
  periodicGradInner 1 L u v +
    ⟪mulPotentialCLM L (potential1 α ω φ) (continuous_potential1 hα hφ_cont)
      (periodic_potential1 hφ_per) (PeriodicSobolev.toL2 u), PeriodicSobolev.toL2 v⟫_ℝ

/-- Evaluation of `hillForm1`. -/
theorem hillForm1_apply (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) (u v : H1Per L) :
    hillForm1 L α ω hα φ hφ_cont hφ_per u v =
      periodicGradInner 1 L u v +
        ⟪mulPotentialCLM L (potential1 α ω φ) (continuous_potential1 hα hφ_cont)
          (periodic_potential1 hφ_per) (PeriodicSobolev.toL2 u), PeriodicSobolev.toL2 v⟫_ℝ := by
  rfl

/-- Bilinear form associated to $\mathcal{L}_2$ on $H^1_{\mathrm{per}}(\mathbb{T}_L)$. -/
def hillForm2 (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) (u v : H1Per L) : ℝ :=
  periodicGradInner 1 L u v +
    ⟪mulPotentialCLM L (potential2 α ω φ) (continuous_potential2 hα hφ_cont)
      (periodic_potential2 hφ_per) (PeriodicSobolev.toL2 u), PeriodicSobolev.toL2 v⟫_ℝ

/-- Evaluation of `hillForm2`. -/
theorem hillForm2_apply (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) (u v : H1Per L) :
    hillForm2 L α ω hα φ hφ_cont hφ_per u v =
      periodicGradInner 1 L u v +
        ⟪mulPotentialCLM L (potential2 α ω φ) (continuous_potential2 hα hφ_cont)
          (periodic_potential2 hφ_per) (PeriodicSobolev.toL2 u), PeriodicSobolev.toL2 v⟫_ℝ := by
  rfl

/-- Real generalized spectral problem \eqref{L(k)A(k)}: $\mathcal{S}(\kappa) w = \lambda J w$
for $w \in \mathbb{H}^2_{\mathrm{per}}$. -/
def SatisfiesRealSpectralProblem (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L)
    (κ lam : ℝ) (w : ProdH2Per L) : Prop :=
  transverseOpS L α ω hα φ hφ_cont hφ_per κ w = lam • symplecticJ L (prodH2ToL2 L w)

/-- Characterization of `SatisfiesRealSpectralProblem`. -/
theorem satisfiesRealSpectralProblem_iff (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L)
    (κ lam : ℝ) (w : ProdH2Per L) :
    SatisfiesRealSpectralProblem L α ω hα φ hφ_cont hφ_per κ lam w ↔
      transverseOpS L α ω hα φ hφ_cont hφ_per κ w = lam • symplecticJ L (prodH2ToL2 L w) := by
  rfl

/-- Complexified generalized spectral problem \eqref{L(k)A(k)} for $\lambda \in \mathbb{C}$ and
$w = w_{\mathrm{re}} + i w_{\mathrm{im}} \in \mathbb{H}^2_{\mathrm{per}} \times
\mathbb{H}^2_{\mathrm{per}}$: $\mathcal{S}(\kappa) w = \lambda J w$. -/
def SatisfiesComplexSpectralProblem (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L)
    (κ : ℝ) (lam : ℂ) (w : ProdH2Per L × ProdH2Per L) : Prop :=
  transverseOpS L α ω hα φ hφ_cont hφ_per κ w.1 =
    lam.re • symplecticJ L (prodH2ToL2 L w.1) - lam.im • symplecticJ L (prodH2ToL2 L w.2) ∧
  transverseOpS L α ω hα φ hφ_cont hφ_per κ w.2 =
    lam.re • symplecticJ L (prodH2ToL2 L w.2) + lam.im • symplecticJ L (prodH2ToL2 L w.1)

/-- Characterization of `SatisfiesComplexSpectralProblem`. -/
theorem satisfiesComplexSpectralProblem_iff (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L)
    (κ : ℝ) (lam : ℂ) (w : ProdH2Per L × ProdH2Per L) :
    SatisfiesComplexSpectralProblem L α ω hα φ hφ_cont hφ_per κ lam w ↔
      transverseOpS L α ω hα φ hφ_cont hφ_per κ w.1 =
        lam.re • symplecticJ L (prodH2ToL2 L w.1) - lam.im • symplecticJ L (prodH2ToL2 L w.2) ∧
      transverseOpS L α ω hα φ hφ_cont hφ_per κ w.2 =
        lam.re • symplecticJ L (prodH2ToL2 L w.2) + lam.im • symplecticJ L (prodH2ToL2 L w.1) := by
  rfl

/-- Definition 1.1 (`defi`, transverse instability): $\varphi$ is transversally unstable if there
exist $\kappa > 0$, $\lambda \in \mathbb{C}$ with $\mathrm{Re}(\lambda) > 0$, and a nonzero
$w$ satisfying the spectral problem \eqref{L(k)A(k)}. -/
def IsTransversallyUnstable (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) : Prop :=
  ∃ κ > 0, ∃ lam : ℂ, 0 < lam.re ∧ ∃ w : ProdH2Per L × ProdH2Per L,
    w ≠ 0 ∧ SatisfiesComplexSpectralProblem L α ω hα φ hφ_cont hφ_per κ lam w

/-- Characterization of `IsTransversallyUnstable`. -/
theorem isTransversallyUnstable_iff (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) :
    IsTransversallyUnstable L α ω hα φ hφ_cont hφ_per ↔
      ∃ κ > 0, ∃ lam : ℂ, 0 < lam.re ∧ ∃ w : ProdH2Per L × ProdH2Per L,
        w ≠ 0 ∧ SatisfiesComplexSpectralProblem L α ω hα φ hφ_cont hφ_per κ lam w := by
  rfl

/-- Definition 1.1 (`defi`, transverse stability): $\varphi$ is transversally stable if every
eigenvalue $\lambda \in \mathbb{C}$ of \eqref{L(k)A(k)} for $\kappa > 0$ lies on $i\mathbb{R}$. -/
def IsTransversallyStable (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) : Prop :=
  ∀ κ > 0, ∀ lam : ℂ, ∀ w : ProdH2Per L × ProdH2Per L, w ≠ 0 →
    SatisfiesComplexSpectralProblem L α ω hα φ hφ_cont hφ_per κ lam w → lam.re = 0

/-- Characterization of `IsTransversallyStable`. -/
theorem isTransversallyStable_iff (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) :
    IsTransversallyStable L α ω hα φ hφ_cont hφ_per ↔
      ∀ κ > 0, ∀ lam : ℂ, ∀ w : ProdH2Per L × ProdH2Per L, w ≠ 0 →
        SatisfiesComplexSpectralProblem L α ω hα φ hφ_cont hφ_per κ lam w → lam.re = 0 := by
  rfl

/-- A real unstable eigenpair ($\lambda > 0$, $\kappa > 0$, $w \in \mathbb{H}^2_{\mathrm{per}}
\setminus \{0\}$ solving $\mathcal{S}(\kappa) w = \lambda J w$) implies transverse instability
(Definition 1.1) and refutes transverse stability. -/
theorem isTransversallyUnstable_of_real_eigenpair {L α ω : ℝ} [Fact (0 < L)] {hα : 0 < α}
    {φ : ℝ → ℝ} {hφ_cont : Continuous φ} {hφ_per : Function.Periodic φ L}
    {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) {w : ProdH2Per L} (hw : w ≠ 0)
    (heq : SatisfiesRealSpectralProblem L α ω hα φ hφ_cont hφ_per κ lam w) :
    IsTransversallyUnstable L α ω hα φ hφ_cont hφ_per ∧
      ¬ IsTransversallyStable L α ω hα φ hφ_cont hφ_per := by
  have hspec : SatisfiesComplexSpectralProblem L α ω hα φ hφ_cont hφ_per κ (lam : ℂ) (w, 0) := by
    refine ⟨?_, ?_⟩
    · simpa [SatisfiesRealSpectralProblem] using heq
    · simp
  have hw0 : (w, (0 : ProdH2Per L)) ≠ 0 := by
    intro h
    exact hw (congrArg Prod.fst h)
  refine ⟨⟨κ, hκ, (lam : ℂ), by simpa using hlam, (w, 0), hw0, hspec⟩, fun hstab ↦ ?_⟩
  have hzero := hstab κ hκ (lam : ℂ) (w, 0) hw0 hspec
  simp only [Complex.ofReal_re] at hzero
  linarith

end Papers.arxiv_2310_03467

end

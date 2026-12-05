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

public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Papers.arxiv_2307_04697.Kernel

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# Spatial Sobolev Subspaces, Zero-Mean Primitive, and Past-History Space

Functional-analytic infrastructure for the spatial Sobolev spaces $H_0^1(0, \pi)$, $H_*^1(0, \pi)$,
and $L_*^2(0, \pi)$, the bounded zero-mean primitive operator
$\psi \mapsto \int_0^x \psi(y)\,dy \in H_0^1(0, \pi)$, and the weighted past-history Hilbert space
$\mathcal{V} = L^2_\kappa((0, \infty); H_0^1(0, \pi))$ of Ahmima and Fareh (`arXiv:2307.04697`,
Section 2), formalized under standard Lean axioms.

## Main declarations

* `DirichletH1` Hilbert space API: `DirichletH1.equivW1p0`, `DirichletH1.instCompleteSpace`,
  `DirichletH1.toW1pL`, `DirichletH1.valueL`, `DirichletH1.gradientL`,
  `DirichletH1.valueL_injective`, `DirichletH1.gradientL_injective`, `DirichletH1.inner_eq`,
  `DirichletH1.norm_sq_eq`, `DirichletH1.norm_eq_norm_gradientL`, `DirichletH1.norm_value_le`,
  `DirichletH1.inner_value_gradient_eq_neg`, `DirichletH1.inner_gradient_value_eq_neg`,
  `DirichletH1.gradient_mem_zeroMeanL2`, `DirichletH1.gradientZeroMeanL`.
* `L2ZeroMean` and `H1ZeroMean` API: `L2ZeroMean.toL2L`, `L2ZeroMean.integral_eq_zero`,
  `H1ZeroMean.toW1pL`, `H1ZeroMean.valueL`, `H1ZeroMean.gradientL`, `H1ZeroMean.valueZeroMeanL`,
  `H1ZeroMean.valueL_injective`, `H1ZeroMean.valueZeroMeanL_injective`,
  `H1ZeroMean.norm_value_le`, `H1ZeroMean.inner_value_gradient_eq_neg_of_dirichlet`,
  `H1ZeroMean.inner_gradient_dirichlet_eq_neg`.
* Bounded zero-mean primitive operator: `zeroMeanPrimitiveL`, `gradientL_zeroMeanPrimitiveL`,
  `valueL_zeroMeanPrimitiveL_ae`, `norm_zeroMeanPrimitiveL`, `norm_valueL_zeroMeanPrimitiveL_le`,
  `inner_gradient_valueL_zeroMeanPrimitiveL`.
* Weighted history space $\mathcal{V}$ (`HistorySpace K`): `HistorySpace.inner_eq`,
  `HistorySpace.norm_sq_eq`, `HistorySpace.gradientLpL`, `HistorySpace.gradientLp`,
  `HistorySpace.coeFn_gradientLp_Ioi`, `HistorySpace.inner_gradientLp`,
  `HistorySpace.norm_gradientLp`, `historyConstL`, `historyIntegralL`,
  `gradientL_historyIntegralL`, `valueL_historyIntegralL`.

## Source correspondence

`Stability_of_a_porous_thermoelastic_system_with_G-P_law.tex`:
* Section 2 (Preliminaries, spaces $V_1 = H_0^1(0, \pi)$, $H_*^1(0, \pi)$, and $\mathcal{V}$):
  `DirichletH1.equivW1p0`, `DirichletH1.inner_eq`, `DirichletH1.norm_value_le`,
  `H1ZeroMean.norm_value_le`, `HistorySpace.inner_eq`, `HistorySpace.norm_sq_eq`.
* Sections 3–4 (elliptic compatibility, primitive test functions $\int_0^x \psi(y)\,dy$, and
  weighted history integrals $\int_0^\infty \kappa(s)\eta(s)\,ds$):
  `DirichletH1.gradient_mem_zeroMeanL2`, `zeroMeanPrimitiveL`, `historyConstL`,
  `historyIntegralL`, `gradientL_historyIntegralL`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04697

open Filter MeasureTheory Set TopologicalSpace IntervalSobolev WeightedHistory TauCeti
open scoped ENNReal InnerProductSpace Real Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.W1p0.instInnerProductSpace

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  have hle := sq_le_sq.mp h
  rwa [abs_of_nonneg ha, abs_of_nonneg hb] at hle

/-! ### Section 1: Homogeneous Dirichlet Space $H_0^1(0, \pi)$ (`DirichletH1`) -/

namespace DirichletH1

private theorem norm_eq_gradient (u : DirichletH1) :
    ‖u‖ = ‖W1p.gradient (u.toW1p0 : H1ZeroPi)‖ :=
  (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg _)).mp (norm_sq_def u)

private theorem norm_value_toW1p0_le (u : DirichletH1) :
    ‖W1p.value (u.toW1p0 : H1ZeroPi)‖ ≤ Real.pi * ‖u‖ := by
  have h := IntervalSobolev.norm_value_le_of_mem_w1p0Submodule_Ioo Real.pi_pos
    (coe_toW1p0_mem_w1p0Submodule u)
  rwa [sub_zero, ← norm_eq_gradient u] at h

/-- Squared Sobolev graph-norm bound $\|u.\mathrm{toW1p0}\|_{H^1}^2 \le (\pi^2 + 1) \|u\|^2$. -/
theorem norm_toW1p0_sq_le (u : DirichletH1) :
    ‖u.toW1p0‖ ^ 2 ≤ (Real.pi ^ 2 + 1) * ‖u‖ ^ 2 := by
  have hcoe : ‖u.toW1p0‖ = ‖(u.toW1p0 : H1ZeroPi)‖ := rfl
  rw [hcoe, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, ← norm_eq_gradient u]
  linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_value_toW1p0_le u) 2]

/-- Gradient-norm bound $\|u\| \le \|u.\mathrm{toW1p0}\|_{H^1}$. -/
theorem norm_le_norm_toW1p0 (u : DirichletH1) : ‖u‖ ≤ ‖u.toW1p0‖ := by
  rw [norm_eq_gradient]
  exact W1p.norm_gradient_le (u.toW1p0 : H1ZeroPi)

/-- Continuous linear map sending `u : DirichletH1` to `u.toW1p0` in the Sobolev graph norm. -/
def toW1p0L : DirichletH1 →L[ℝ] W1p0 volume domainZeroPi 2 :=
  LinearMap.mkContinuous { toFun := toW1p0, map_add' := toW1p0_add, map_smul' := toW1p0_smul }
    (Real.sqrt (Real.pi ^ 2 + 1)) fun u ↦ by
      change ‖u.toW1p0‖ ≤ Real.sqrt (Real.pi ^ 2 + 1) * ‖u‖
      refine le_of_sq_le_sq_nonneg (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)) ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact norm_toW1p0_sq_le u

/-- Continuous linear map wrapping `w : W1p0` as an element of `DirichletH1`. -/
def ofW1p0L : W1p0 volume domainZeroPi 2 →L[ℝ] DirichletH1 :=
  LinearMap.mkContinuous
    { toFun := DirichletH1.mk
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun w ↦ by
      change ‖DirichletH1.mk w‖ ≤ 1 * ‖w‖
      simpa only [one_mul] using norm_le_norm_toW1p0 ⟨w⟩

@[grind =]
theorem toW1p0L_apply (u : DirichletH1) : toW1p0L u = u.toW1p0 := by rfl

@[grind =]
theorem ofW1p0L_apply (w : W1p0 volume domainZeroPi 2) : ofW1p0L w = ⟨w⟩ := by rfl

/-- Continuous linear equivalence between `DirichletH1` (gradient norm) and `TauCeti.W1p0`. -/
def equivW1p0 : DirichletH1 ≃L[ℝ] W1p0 volume domainZeroPi 2 :=
  ContinuousLinearEquiv.equivOfInverse toW1p0L ofW1p0L (fun _ ↦ rfl) (fun _ ↦ rfl)

@[grind =]
theorem equivW1p0_apply (u : DirichletH1) : equivW1p0 u = u.toW1p0 := by rfl

@[grind =]
theorem equivW1p0_symm_apply (w : W1p0 volume domainZeroPi 2) : equivW1p0.symm w = ⟨w⟩ := by rfl

/-- Completeness of `DirichletH1`, transferred from `TauCeti.W1p0` via `equivW1p0`. -/
instance instCompleteSpace : CompleteSpace DirichletH1 :=
  (UniformEquiv.completeSpace_iff
    ⟨equivW1p0.toEquiv, equivW1p0.toContinuousLinearMap.uniformContinuous,
      equivW1p0.symm.toContinuousLinearMap.uniformContinuous⟩).2
    inferInstance

/-- Continuous linear inclusion of `DirichletH1` into $H^1(0, \pi)$ (`H1ZeroPi`). -/
def toW1pL : DirichletH1 →L[ℝ] H1ZeroPi :=
  (w1p0Submodule volume domainZeroPi 2).toSubmodule.subtypeL.comp equivW1p0.toContinuousLinearMap

/-- Continuous linear value projection `DirichletH1 →L[ℝ] L2ZeroPi`. -/
def valueL : DirichletH1 →L[ℝ] L2ZeroPi := W1p.valueL.comp toW1pL

/-- Continuous linear weak-gradient projection `DirichletH1 →L[ℝ] L2ZeroPi`. -/
def gradientL : DirichletH1 →L[ℝ] L2ZeroPi := W1p.gradientL.comp toW1pL

@[grind =]
theorem toW1pL_apply (u : DirichletH1) : toW1pL u = (u.toW1p0 : H1ZeroPi) := by rfl

@[grind =]
theorem valueL_apply (u : DirichletH1) : valueL u = W1p.value (u.toW1p0 : H1ZeroPi) := by
  rw [valueL, ContinuousLinearMap.comp_apply, toW1pL_apply, W1p.valueL_apply]

@[grind =]
theorem gradientL_apply (u : DirichletH1) : gradientL u = W1p.gradient (u.toW1p0 : H1ZeroPi) := by
  rw [gradientL, ContinuousLinearMap.comp_apply, toW1pL_apply, W1p.gradientL_apply]

/-- Injectivity of `DirichletH1.toW1pL`. -/
theorem toW1pL_injective : Function.Injective toW1pL := by
  intro u v h
  rw [toW1pL_apply, toW1pL_apply] at h
  exact DirichletH1.ext (Subtype.ext h)

/-- Injectivity of `DirichletH1.valueL` on $H_0^1(0, \pi)$. -/
theorem valueL_injective : Function.Injective valueL := by
  intro u v h
  rw [valueL_apply, valueL_apply] at h
  exact DirichletH1.ext (Subtype.ext (W1p.ext_value h))

/-- Inner product formula $\langle u, v \rangle = \langle u_x, v_x \rangle_{L^2(0, \pi)}$. -/
theorem inner_eq (u v : DirichletH1) : ⟪u, v⟫_ℝ = ⟪gradientL u, gradientL v⟫_ℝ := by
  rw [gradientL_apply, gradientL_apply, inner_def]

/-- Squared norm formula $\|u\|_{H_0^1}^2 = \|u_x\|_{L^2(0, \pi)}^2$. -/
theorem norm_sq_eq (u : DirichletH1) : ‖u‖ ^ 2 = ‖gradientL u‖ ^ 2 := by
  rw [gradientL_apply, norm_sq_def]

/-- Norm identity $\|u\|_{H_0^1} = \|u_x\|_{L^2(0, \pi)}$. -/
theorem norm_eq_norm_gradientL (u : DirichletH1) : ‖u‖ = ‖gradientL u‖ := by
  rw [gradientL_apply]; exact norm_eq_gradient u

/-- Injectivity of `DirichletH1.gradientL` on $H_0^1(0, \pi)$. -/
theorem gradientL_injective : Function.Injective gradientL := by
  intro u v h
  have hsub : gradientL (u - v) = 0 := by rw [map_sub, h, sub_self]
  have hnorm : ‖u - v‖ = 0 := by rw [norm_eq_norm_gradientL, hsub, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- One-dimensional Dirichlet Poincaré inequality $\|u\|_{L^2(0, \pi)} \le \pi \|u\|_{H_0^1}$. -/
theorem norm_value_le (u : DirichletH1) : ‖valueL u‖ ≤ Real.pi * ‖u‖ := by
  rw [valueL_apply]; exact norm_value_toW1p0_le u

/-- Integration by parts $\langle u, w_x \rangle_{L^2} = -\langle u_x, w \rangle_{L^2}$ for
$u \in H_0^1(0, \pi)$ and $w \in H^1(0, \pi)$. -/
theorem inner_value_gradient_eq_neg (u : DirichletH1) (w : H1ZeroPi) :
    ⟪valueL u, W1p.gradient w⟫_ℝ = -⟪gradientL u, W1p.value w⟫_ℝ := by
  rw [valueL_apply, gradientL_apply]
  exact IntervalSobolev.inner_value_gradient_eq_neg_of_mem_w1p0_left Real.pi_pos
    (coe_toW1p0_mem_w1p0Submodule u) w

/-- Integration by parts $\langle w, u_x \rangle_{L^2} = -\langle w_x, u \rangle_{L^2}$ for
$w \in H^1(0, \pi)$ and $u \in H_0^1(0, \pi)$. -/
theorem inner_gradient_value_eq_neg (w : H1ZeroPi) (u : DirichletH1) :
    ⟪W1p.value w, gradientL u⟫_ℝ = -⟪W1p.gradient w, valueL u⟫_ℝ := by
  rw [valueL_apply, gradientL_apply]
  exact IntervalSobolev.inner_value_gradient_eq_neg_of_mem_w1p0_right Real.pi_pos w
    (coe_toW1p0_mem_w1p0Submodule u)

/-- Every $u \in H_0^1(0, \pi)$ has zero-mean weak derivative:
$\int_0^\pi u_x(x)\,dx = u(\pi) - u(0) = 0$, so $u_x \in L_*^2(0, \pi)$. -/
theorem gradient_mem_zeroMeanL2 (u : DirichletH1) : gradientL u ∈ L2ZeroMean := by
  have : IsFiniteMeasure (volume.restrict (domainZeroPi : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 Real.pi
  rw [IntervalSobolev.mem_zeroMeanL2Submodule_iff]
  have hibp := inner_gradient_value_eq_neg
    (W1p.const (mu := volume) (Omega := domainZeroPi) (p := 2) (1 : ℝ)) u
  rw [W1p.value_const, W1p.gradient_const, inner_zero_left, neg_zero] at hibp
  change ⟪Lp.const 2 (volume.restrict (Ioo 0 Real.pi)) (1 : ℝ), gradientL u⟫_ℝ = 0 at hibp
  rwa [IntervalSobolev.inner_lpConst_left, one_mul] at hibp

/-- Continuous linear weak-gradient map from `DirichletH1` into $L_*^2(0, \pi)$. -/
def gradientZeroMeanL : DirichletH1 →L[ℝ] L2ZeroMean :=
  gradientL.codRestrict L2ZeroMean.toSubmodule fun u ↦
    (ClosedSubmodule.mem_toSubmodule_iff _ _).2 (gradient_mem_zeroMeanL2 u)

@[simp, grind =]
theorem coe_gradientZeroMeanL (u : DirichletH1) :
    (gradientZeroMeanL u : L2ZeroPi) = gradientL u := by
  rfl

end DirichletH1

/-! ### Section 2: Zero-Mean Subspaces $L_*^2(0, \pi)$, $H_*^1(0, \pi)$, and Primitive Operator -/

namespace L2ZeroMean

/-- Continuous linear inclusion of $L_*^2(0, \pi)$ into $L^2(0, \pi)$. -/
def toL2L : L2ZeroMean →L[ℝ] L2ZeroPi := L2ZeroMean.toSubmodule.subtypeL

@[simp, grind =]
theorem toL2L_apply (ψ : L2ZeroMean) : toL2L ψ = (ψ : L2ZeroPi) := by rfl

/-- Every $\psi \in L_*^2(0, \pi)$ has zero integral over $(0, \pi)$. -/
theorem integral_eq_zero (ψ : L2ZeroMean) :
    ∫ x in Ioo 0 Real.pi, (ψ : L2ZeroPi) x = 0 :=
  (IntervalSobolev.mem_zeroMeanL2Submodule_iff 0 Real.pi (ψ : L2ZeroPi)).mp ψ.2

end L2ZeroMean

namespace H1ZeroMean

/-- Continuous linear inclusion of $H_*^1(0, \pi)$ into $H^1(0, \pi)$. -/
def toW1pL : H1ZeroMean →L[ℝ] H1ZeroPi := H1ZeroMean.toSubmodule.subtypeL

/-- Continuous linear value projection $H_*^1(0, \pi) \to L^2(0, \pi)$. -/
def valueL : H1ZeroMean →L[ℝ] L2ZeroPi := W1p.valueL.comp toW1pL

/-- Continuous linear weak-gradient projection $H_*^1(0, \pi) \to L^2(0, \pi)$. -/
def gradientL : H1ZeroMean →L[ℝ] L2ZeroPi := W1p.gradientL.comp toW1pL

@[grind =]
theorem toW1pL_apply (φ : H1ZeroMean) : toW1pL φ = (φ : H1ZeroPi) := by rfl

@[grind =]
theorem valueL_apply (φ : H1ZeroMean) : valueL φ = W1p.value (φ : H1ZeroPi) := by
  rw [valueL, ContinuousLinearMap.comp_apply, toW1pL_apply, W1p.valueL_apply]

@[grind =]
theorem gradientL_apply (φ : H1ZeroMean) : gradientL φ = W1p.gradient (φ : H1ZeroPi) := by
  rw [gradientL, ContinuousLinearMap.comp_apply, toW1pL_apply, W1p.gradientL_apply]

/-- Injectivity of `H1ZeroMean.toW1pL`. -/
theorem toW1pL_injective : Function.Injective toW1pL :=
  Subtype.val_injective

/-- Injectivity of `H1ZeroMean.valueL`. -/
theorem valueL_injective : Function.Injective valueL := by
  intro φ₁ φ₂ h
  rw [valueL_apply, valueL_apply] at h
  exact Subtype.ext (W1p.ext_value h)

/-- Every $\varphi \in H_*^1(0, \pi)$ has zero integral over $(0, \pi)$. -/
theorem integral_value_eq_zero (φ : H1ZeroMean) :
    ∫ x in Ioo 0 Real.pi, valueL φ x = 0 := by
  rw [valueL_apply]
  exact (IntervalSobolev.mem_zeroMeanH1Submodule_iff 0 Real.pi (φ : H1ZeroPi)).mp φ.2

/-- The $L^2$ value of any $\varphi \in H_*^1(0, \pi)$ lies in $L_*^2(0, \pi)$. -/
theorem value_mem_zeroMeanL2 (φ : H1ZeroMean) : valueL φ ∈ L2ZeroMean :=
  (IntervalSobolev.mem_zeroMeanL2Submodule_iff 0 Real.pi _).mpr (integral_value_eq_zero φ)

/-- Continuous linear value embedding $H_*^1(0, \pi) \to L_*^2(0, \pi)$. -/
def valueZeroMeanL : H1ZeroMean →L[ℝ] L2ZeroMean :=
  valueL.codRestrict L2ZeroMean.toSubmodule fun φ ↦
    (ClosedSubmodule.mem_toSubmodule_iff _ _).2 (value_mem_zeroMeanL2 φ)

@[grind =]
theorem coe_valueZeroMeanL (φ : H1ZeroMean) :
    (valueZeroMeanL φ : L2ZeroPi) = valueL φ := by
  rfl

/-- Injectivity of `H1ZeroMean.valueZeroMeanL`. -/
theorem valueZeroMeanL_injective : Function.Injective valueZeroMeanL := by
  intro φ₁ φ₂ h
  exact valueL_injective (congrArg Subtype.val h)

/-- Zero-mean Poincaré inequality $\|\varphi\|_{L^2(0, \pi)} \le \pi \|\varphi_x\|_{L^2(0, \pi)}$.
-/
theorem norm_value_le (φ : H1ZeroMean) : ‖valueL φ‖ ≤ Real.pi * ‖gradientL φ‖ := by
  rw [valueL_apply, gradientL_apply]
  simpa only [sub_zero] using IntervalSobolev.norm_value_le_of_mem_zeroMeanH1Submodule Real.pi_pos
    φ.2

/-- Squared Sobolev norm decomposition $\|\varphi\|_{H_*^1}^2 = \|\varphi\|_{L^2}^2 +
\|\varphi_x\|_{L^2}^2$. -/
theorem norm_sq_eq (φ : H1ZeroMean) :
    ‖φ‖ ^ 2 = ‖valueL φ‖ ^ 2 + ‖gradientL φ‖ ^ 2 := by
  rw [valueL_apply, gradientL_apply]
  exact W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (φ : H1ZeroPi)

/-- Integration by parts $\langle \varphi, u_x \rangle_{L^2} = -\langle \varphi_x, u \rangle_{L^2}$
for $\varphi \in H_*^1(0, \pi)$ and $u \in H_0^1(0, \pi)$. -/
theorem inner_value_gradient_eq_neg_of_dirichlet (φ : H1ZeroMean) (u : DirichletH1) :
    ⟪valueL φ, DirichletH1.gradientL u⟫_ℝ = -⟪gradientL φ, DirichletH1.valueL u⟫_ℝ := by
  rw [valueL_apply, gradientL_apply]
  exact DirichletH1.inner_gradient_value_eq_neg (φ : H1ZeroPi) u

/-- Integration by parts $\langle \varphi_x, u \rangle_{L^2} = -\langle \varphi, u_x \rangle_{L^2}$
for $\varphi \in H_*^1(0, \pi)$ and $u \in H_0^1(0, \pi)$. -/
theorem inner_gradient_dirichlet_eq_neg (φ : H1ZeroMean) (u : DirichletH1) :
    ⟪gradientL φ, DirichletH1.valueL u⟫_ℝ = -⟪valueL φ, DirichletH1.gradientL u⟫_ℝ := by
  linarith [inner_value_gradient_eq_neg_of_dirichlet φ u]

end H1ZeroMean

/-- Bounded linear primitive operator `L_*²(0, π) →L[ℝ] DirichletH1` sending a zero-mean function
$\psi \in L_*^2(0, \pi)$ to $x \mapsto \int_0^x \psi(y)\,dy$ in $H_0^1(0, \pi)$. -/
def zeroMeanPrimitiveL : L2ZeroMean →L[ℝ] DirichletH1 :=
  DirichletH1.ofW1p0L.comp
    (((IntervalSobolev.primitiveL Real.pi_pos).comp L2ZeroMean.toL2L).codRestrict
      (w1p0Submodule volume domainZeroPi 2).toSubmodule fun ψ ↦ by
        rw [ClosedSubmodule.mem_toSubmodule_iff, ContinuousLinearMap.comp_apply,
          L2ZeroMean.toL2L_apply, IntervalSobolev.primitiveL_mem_w1p0Submodule_iff Real.pi_pos]
        exact ψ.2)

/-- Underlying $H^1(0, \pi)$ element of `zeroMeanPrimitiveL ψ` is
`IntervalSobolev.primitiveL Real.pi_pos (ψ : L2ZeroPi)`. -/
theorem toW1pL_zeroMeanPrimitiveL (ψ : L2ZeroMean) :
    DirichletH1.toW1pL (zeroMeanPrimitiveL ψ) =
      IntervalSobolev.primitiveL Real.pi_pos (ψ : L2ZeroPi) := by
  rfl

/-- Weak spatial derivative of `zeroMeanPrimitiveL ψ` equals `(ψ : L2ZeroPi)`. -/
@[simp, grind =]
theorem gradientL_zeroMeanPrimitiveL (ψ : L2ZeroMean) :
    DirichletH1.gradientL (zeroMeanPrimitiveL ψ) = (ψ : L2ZeroPi) := by
  rw [DirichletH1.gradientL_apply, ← DirichletH1.toW1pL_apply, toW1pL_zeroMeanPrimitiveL]
  exact IntervalSobolev.gradient_primitiveL Real.pi_pos (ψ : L2ZeroPi)

/-- Almost everywhere on $(0, \pi)$, `DirichletH1.valueL (zeroMeanPrimitiveL ψ)` is given by the
indefinite integral $x \mapsto \int_0^x \psi(s)\,ds$. -/
theorem valueL_zeroMeanPrimitiveL_ae (ψ : L2ZeroMean) :
    (DirichletH1.valueL (zeroMeanPrimitiveL ψ) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun x ↦ ∫ s in (0 : ℝ)..x, (ψ : L2ZeroPi) s := by
  have hval : DirichletH1.valueL (zeroMeanPrimitiveL ψ) =
      W1p.value (IntervalSobolev.primitiveL Real.pi_pos (ψ : L2ZeroPi)) := by
    rw [DirichletH1.valueL_apply, ← DirichletH1.toW1pL_apply, toW1pL_zeroMeanPrimitiveL]
  rw [hval]
  exact IntervalSobolev.value_primitiveL_ae Real.pi_pos (ψ : L2ZeroPi)

/-- `zeroMeanPrimitiveL` is an isometry from $L_*^2(0, \pi)$ into `DirichletH1`. -/
@[simp]
theorem norm_zeroMeanPrimitiveL (ψ : L2ZeroMean) :
    ‖zeroMeanPrimitiveL ψ‖ = ‖(ψ : L2ZeroPi)‖ := by
  rw [DirichletH1.norm_eq_norm_gradientL, gradientL_zeroMeanPrimitiveL]

/-- Explicit $L^2(0, \pi)$ bound $\|\int_0^x \psi(s)\,ds\|_{L^2} \le \pi \|\psi\|_{L^2}$ for
$\psi \in L_*^2(0, \pi)$. -/
theorem norm_valueL_zeroMeanPrimitiveL_le (ψ : L2ZeroMean) :
    ‖DirichletH1.valueL (zeroMeanPrimitiveL ψ)‖ ≤ Real.pi * ‖(ψ : L2ZeroPi)‖ := by
  simpa only [norm_zeroMeanPrimitiveL] using DirichletH1.norm_value_le (zeroMeanPrimitiveL ψ)

/-- Integration by parts against `zeroMeanPrimitiveL ψ`: for every $w \in H^1(0, \pi)$,
$\langle w_x, \int_0^x \psi(y)\,dy \rangle_{L^2} = -\langle w, \psi \rangle_{L^2}$. -/
theorem inner_gradient_valueL_zeroMeanPrimitiveL (w : H1ZeroPi) (ψ : L2ZeroMean) :
    ⟪W1p.gradient w, DirichletH1.valueL (zeroMeanPrimitiveL ψ)⟫_ℝ =
      -⟪W1p.value w, (ψ : L2ZeroPi)⟫_ℝ := by
  have hibp := DirichletH1.inner_gradient_value_eq_neg w (zeroMeanPrimitiveL ψ)
  rw [gradientL_zeroMeanPrimitiveL] at hibp
  linarith

/-! ### Section 3: Weighted Past-History Space $\mathcal{V}$ (`HistorySpace K`) -/

namespace HistorySpace

/-- Inner product in $\mathcal{V} = L^2_\kappa((0, \infty); H_0^1(0, \pi))$ as a weighted integral
of spatial gradient $L^2(0, \pi)$ inner products. -/
theorem inner_eq {K : MemoryKernel} (η ζ : HistorySpace K) :
    ⟪η, ζ⟫_ℝ =
      ∫ s in Ioi 0, K.κ s * ⟪DirichletH1.gradientL (η s), DirichletH1.gradientL (ζ s)⟫_ℝ := by
  rw [WeightedHistory.inner_lp_weightedHistoryMeasure K.toIsWeightedHistoryKernel η ζ]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [DirichletH1.inner_eq]

/-- Squared norm in $\mathcal{V} = L^2_\kappa((0, \infty); H_0^1(0, \pi))$ as
$\int_0^\infty \kappa(s) \|\eta_x(s)\|_{L^2(0, \pi)}^2\,ds$. -/
theorem norm_sq_eq {K : MemoryKernel} (η : HistorySpace K) :
    ‖η‖ ^ 2 = ∫ s in Ioi 0, K.κ s * ‖DirichletH1.gradientL (η s)‖ ^ 2 := by
  rw [WeightedHistory.norm_sq_lp_weightedHistoryMeasure K.toIsWeightedHistoryKernel η]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [DirichletH1.norm_sq_eq]

/-- Continuous linear map lifting the spatial weak gradient to
$L^2_\kappa((0, \infty); L^2(0, \pi))$. -/
def gradientLpL (K : MemoryKernel) :
    HistorySpace K →L[ℝ] Lp L2ZeroPi 2 (weightedHistoryMeasure K.κ) :=
  DirichletH1.gradientL.compLpL 2 (weightedHistoryMeasure K.κ)

/-- Spatial weak gradient $\eta \mapsto (s \mapsto \eta_x(s))$ in
$L^2_\kappa((0, \infty); L^2(0, \pi))$. -/
def gradientLp {K : MemoryKernel} (η : HistorySpace K) :
    Lp L2ZeroPi 2 (weightedHistoryMeasure K.κ) :=
  gradientLpL K η

/-- Definitional formula for `HistorySpace.gradientLp`. -/
theorem gradientLp_def {K : MemoryKernel} (η : HistorySpace K) :
    gradientLp η = DirichletH1.gradientL.compLpL 2 (weightedHistoryMeasure K.κ) η := by
  rfl

@[simp, grind =]
theorem gradientLpL_apply (K : MemoryKernel) (η : HistorySpace K) :
    gradientLpL K η = gradientLp η := by
  rfl

/-- Almost-everywhere evaluation of `HistorySpace.gradientLp` under `weightedHistoryMeasure K.κ`. -/
theorem coeFn_gradientLp {K : MemoryKernel} (η : HistorySpace K) :
    (gradientLp η : ℝ → L2ZeroPi) =ᵐ[weightedHistoryMeasure K.κ]
      fun s ↦ DirichletH1.gradientL (η s) :=
  DirichletH1.gradientL.coeFn_compLpL η

/-- Almost-everywhere evaluation of `HistorySpace.gradientLp` on $(0, \infty)$ under Lebesgue
measure. -/
theorem coeFn_gradientLp_Ioi {K : MemoryKernel} (η : HistorySpace K) :
    (gradientLp η : ℝ → L2ZeroPi) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ DirichletH1.gradientL (η s) :=
  K.toIsWeightedHistoryKernel.ae_iff.mp (coeFn_gradientLp η)

/-- `HistorySpace.gradientLp` preserves inner products isometrically. -/
theorem inner_gradientLp {K : MemoryKernel} (η ζ : HistorySpace K) :
    ⟪gradientLp η, gradientLp ζ⟫_ℝ = ⟪η, ζ⟫_ℝ := by
  rw [WeightedHistory.inner_lp_weightedHistoryMeasure K.toIsWeightedHistoryKernel, inner_eq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_gradientLp_Ioi η, coeFn_gradientLp_Ioi ζ] with s hη hζ
  rw [hη, hζ]

/-- `HistorySpace.gradientLp` is norm-preserving:
$\|\eta_x\|_{L^2_\kappa(L^2)} = \|\eta\|_{\mathcal{V}}$. -/
@[simp]
theorem norm_gradientLp {K : MemoryKernel} (η : HistorySpace K) :
    ‖gradientLp η‖ = ‖η‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_gradientLp]

end HistorySpace

/-- Constant history embedding `DirichletH1 →L[ℝ] HistorySpace K` sending $u \in H_0^1(0, \pi)$ to
$s \mapsto u$. -/
def historyConstL (K : MemoryKernel) : DirichletH1 →L[ℝ] HistorySpace K :=
  WeightedHistory.weightedHistoryConstL DirichletH1 K.toIsWeightedHistoryKernel

/-- Definitional formula for `historyConstL`. -/
theorem historyConstL_def (K : MemoryKernel) :
    historyConstL K =
      WeightedHistory.weightedHistoryConstL DirichletH1 K.toIsWeightedHistoryKernel := by
  rfl

/-- Almost-everywhere formula on $(0, \infty)$ for `historyConstL K u`. -/
theorem coeFn_historyConstL_Ioi (K : MemoryKernel) (u : DirichletH1) :
    (historyConstL K u : ℝ → DirichletH1) =ᵐ[volume.restrict (Ioi 0)] fun _ ↦ u := by
  rw [historyConstL_def]
  exact WeightedHistory.coeFn_weightedHistoryConstL_Ioi K.toIsWeightedHistoryKernel u

/-- Exact squared norm $\|s \mapsto u\|_{\mathcal{V}}^2 = g(0) \|u\|_{H_0^1}^2$. -/
@[simp]
theorem norm_sq_historyConstL (K : MemoryKernel) (u : DirichletH1) :
    ‖historyConstL K u‖ ^ 2 = K.gZero * ‖u‖ ^ 2 := by
  rw [historyConstL_def, WeightedHistory.norm_sq_weightedHistoryConstL,
    K.integral_Ioi_κ_eq_gZero]

/-- Inner product against `historyConstL K u`. -/
theorem inner_historyConstL (K : MemoryKernel) (u : DirichletH1) (η : HistorySpace K) :
    ⟪historyConstL K u, η⟫_ℝ =
      ∫ s in Ioi 0, K.κ s * ⟪DirichletH1.gradientL u, DirichletH1.gradientL (η s)⟫_ℝ := by
  rw [historyConstL_def, WeightedHistory.inner_weightedHistoryConstL]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [DirichletH1.inner_eq]

/-- Weighted history integral operator `HistorySpace K →L[ℝ] DirichletH1` sending
$\eta \in \mathcal{V}$ to $\int_0^\infty \kappa(s) \eta(s)\,ds \in H_0^1(0, \pi)$. -/
def historyIntegralL (K : MemoryKernel) : HistorySpace K →L[ℝ] DirichletH1 :=
  WeightedHistory.weightedHistoryIntegralL DirichletH1 K.toIsWeightedHistoryKernel

/-- Definitional formula for `historyIntegralL`. -/
theorem historyIntegralL_def (K : MemoryKernel) :
    historyIntegralL K =
      WeightedHistory.weightedHistoryIntegralL DirichletH1 K.toIsWeightedHistoryKernel := by
  rfl

/-- Explicit Bochner integral evaluation of `historyIntegralL K η`. -/
theorem historyIntegralL_apply (K : MemoryKernel) (η : HistorySpace K) :
    historyIntegralL K η = ∫ s in Ioi 0, K.κ s • η s := by
  rw [historyIntegralL_def, WeightedHistory.weightedHistoryIntegralL_apply]

/-- Norm bound
$\|\int_0^\infty \kappa(s)\eta(s)\,ds\|_{H_0^1} \le \sqrt{g(0)}\,\|\eta\|_{\mathcal{V}}$. -/
theorem norm_historyIntegralL_le (K : MemoryKernel) (η : HistorySpace K) :
    ‖historyIntegralL K η‖ ≤ Real.sqrt K.gZero * ‖η‖ := by
  rw [historyIntegralL_def, ← K.integral_Ioi_κ_eq_gZero]
  exact WeightedHistory.norm_weightedHistoryIntegralL_le K.toIsWeightedHistoryKernel η

/-- Squared norm bound
$\|\int_0^\infty \kappa(s)\eta(s)\,ds\|_{H_0^1}^2 \le g(0)\,\|\eta\|_{\mathcal{V}}^2$. -/
theorem norm_historyIntegralL_sq_le (K : MemoryKernel) (η : HistorySpace K) :
    ‖historyIntegralL K η‖ ^ 2 ≤ K.gZero * ‖η‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_historyIntegralL_le K η) 2
  rwa [mul_pow, Real.sq_sqrt K.gZero_pos.le] at h

/-- Adjoint identity $\langle \int_0^\infty \kappa(s)\eta(s)\,ds, u \rangle_{H_0^1} =
\langle \eta, s \mapsto u \rangle_{\mathcal{V}}$. -/
theorem inner_historyIntegralL (K : MemoryKernel) (η : HistorySpace K) (u : DirichletH1) :
    ⟪historyIntegralL K η, u⟫_ℝ = ⟪η, historyConstL K u⟫_ℝ := by
  rw [historyIntegralL_def, historyConstL_def]
  exact WeightedHistory.inner_weightedHistoryIntegralL K.toIsWeightedHistoryKernel η u

/-- Commutation of `DirichletH1.gradientL` with `historyIntegralL`:
$(\int_0^\infty \kappa(s)\eta(s)\,ds)_x = \int_0^\infty \kappa(s)\eta_x(s)\,ds$ via
`HistorySpace.gradientLp`. -/
theorem gradientL_historyIntegralL (K : MemoryKernel) (η : HistorySpace K) :
    DirichletH1.gradientL (historyIntegralL K η) =
      WeightedHistory.weightedHistoryIntegralL L2ZeroPi K.toIsWeightedHistoryKernel
        (HistorySpace.gradientLp η) := by
  rw [historyIntegralL_def, HistorySpace.gradientLp_def]
  exact WeightedHistory.clm_weightedHistoryIntegralL K.toIsWeightedHistoryKernel
    DirichletH1.gradientL η

/-- Explicit $L^2(0, \pi)$ Bochner-integral formula for
`DirichletH1.gradientL (historyIntegralL K η)`. -/
theorem gradientL_historyIntegralL_eq_integral (K : MemoryKernel) (η : HistorySpace K) :
    DirichletH1.gradientL (historyIntegralL K η) =
      ∫ s in Ioi 0, K.κ s • DirichletH1.gradientL (η s) := by
  rw [historyIntegralL_apply]
  have hint := WeightedHistory.integrableOn_κ_smul_of_mem_weightedHistory
    K.toIsWeightedHistoryKernel η
  rw [← DirichletH1.gradientL.integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  exact map_smul DirichletH1.gradientL (K.κ s) (η s)

/-- Commutation of `DirichletH1.valueL` with `historyIntegralL`. -/
theorem valueL_historyIntegralL (K : MemoryKernel) (η : HistorySpace K) :
    DirichletH1.valueL (historyIntegralL K η) =
      WeightedHistory.weightedHistoryIntegralL L2ZeroPi K.toIsWeightedHistoryKernel
        (DirichletH1.valueL.compLpL 2 (weightedHistoryMeasure K.κ) η) := by
  rw [historyIntegralL_def]
  exact WeightedHistory.clm_weightedHistoryIntegralL K.toIsWeightedHistoryKernel
    DirichletH1.valueL η

/-- Explicit $L^2(0, \pi)$ Bochner-integral formula for
`DirichletH1.valueL (historyIntegralL K η)`. -/
theorem valueL_historyIntegralL_eq_integral (K : MemoryKernel) (η : HistorySpace K) :
    DirichletH1.valueL (historyIntegralL K η) =
      ∫ s in Ioi 0, K.κ s • DirichletH1.valueL (η s) := by
  rw [historyIntegralL_apply]
  have hint := WeightedHistory.integrableOn_κ_smul_of_mem_weightedHistory
    K.toIsWeightedHistoryKernel η
  rw [← DirichletH1.valueL.integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  exact map_smul DirichletH1.valueL (K.κ s) (η s)

/-- Weighted integral of `historyConstL K u` equals $g(0) \cdot u$. -/
@[simp]
theorem historyIntegralL_historyConstL (K : MemoryKernel) (u : DirichletH1) :
    historyIntegralL K (historyConstL K u) = K.gZero • u := by
  rw [historyIntegralL_apply]
  have hcongr : ∫ s in Ioi 0, K.κ s • (historyConstL K u : ℝ → DirichletH1) s =
      ∫ s in Ioi 0, K.κ s • u := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_historyConstL_Ioi K u] with s hs
    rw [hs]
  rw [hcongr, integral_smul_const, K.integral_Ioi_κ_eq_gZero]

end Papers.arxiv_2307_04697

end

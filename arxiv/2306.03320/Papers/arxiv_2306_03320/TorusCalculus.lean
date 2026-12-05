module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "A parametrisation method for high-order phase reduction in coupled oscillator
   networks", arXiv:2306.03320 (v1), https://arxiv.org/abs/2306.03320. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Calculus and Fourier analysis on the $2\pi$-periodic torus

This file develops smooth calculus, directional and higher Fréchet derivatives, and Fourier
expansions on the $m$-dimensional $2\pi$-periodic torus `Torus2Pi m := Fin m → AddCircle (2 * π)`
used throughout `arXiv:2306.03320v1`.

## Main declarations

* `Torus2Pi`: the $m$-dimensional $2\pi$-periodic torus $(\mathbb{R} / 2\pi\mathbb{Z})^m$.
* `torusCoe`, `torusLift`, `IsSmoothOnTorus`: lifting functions on `Torus2Pi m` to
  $(2\pi\mathbb{Z})^m$-periodic functions on `Fin m → ℝ` and defining smoothness.
* `toUnitTorus`, `ofUnitTorus`: the canonical additive/topological rescaling isomorphism between
  `UnitAddTorus (Fin m)` and `Torus2Pi m`.
* `torusDirDeriv`: the directional derivative $\partial_\omega f$ along $\omega \in \mathbb{R}^m$.
* `torusDeriv`, `torusSecondDeriv`: first and second Fréchet derivatives on `Torus2Pi m`, proved
  independent of the chosen lift preimage and satisfying Schwarz symmetry.
* `torusFourierCoeff`, `torusFourierMonomial`: Fourier coefficients and monomials on `Torus2Pi m`,
  bridged to `TauCeti.UnitAddTorus` together with derivative multipliers, uniqueness, Fourier
  inversion, rapid-decay reconstruction, and the exponential time-average limit.

## Source correspondence

* Equation `(e0G0first)` (`\partial_\omega e_0`): `torusDirDeriv`, `torusDirDeriv_torusCoe`.
* Section `solutionsection` Fourier series, conjugates, and real-valuedness:
  `torusFourierCoeff_torusDirDeriv`, `torusFourierCoeff_conj_neg`,
  `hasSum_torusFourier_of_isSmoothOnTorus`, `tsum_torusFourier_isSmoothOnTorus_of_bounded`,
  `im_tsum_torusFourier_eq_zero_of_conj`.
* Remark on time-averaging of quasi-periodic flows: `tendsto_timeAvg_cexp_mul`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped Real ContDiff ComplexConjugate

namespace Papers.arxiv_2306_03320

/-! ### 1. Canonical torus carrier and smoothness -/

/-- The $m$-dimensional $2\pi$-periodic torus $(\mathbb{R} / 2\pi\mathbb{Z})^m$. -/
abbrev Torus2Pi (m : ℕ) := Fin m → AddCircle (2 * Real.pi)

/-- The canonical quotient projection from `Fin m → ℝ` to `Torus2Pi m`. -/
@[expose]
def torusCoe {m : ℕ} (x : Fin m → ℝ) : Torus2Pi m :=
  fun i ↦ (x i : AddCircle (2 * Real.pi))

/-- The lift of a function `f : Torus2Pi m → E` to a $(2\pi\mathbb{Z})^m$-periodic function on
`Fin m → ℝ`. -/
@[expose]
def torusLift {m : ℕ} {E : Type*} (f : Torus2Pi m → E) (x : Fin m → ℝ) : E :=
  f (torusCoe x)

/-- A function on `Torus2Pi m` is smooth when its lift to `Fin m → ℝ` is $C^\infty$. -/
@[expose]
def IsSmoothOnTorus {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2Pi m → E) : Prop :=
  ContDiff ℝ ∞ (torusLift f)

theorem torusCoe_def {m : ℕ} (x : Fin m → ℝ) :
    torusCoe x = fun i ↦ (x i : AddCircle (2 * Real.pi)) :=
  rfl

theorem torusLift_def {m : ℕ} {E : Type*} (f : Torus2Pi m → E) (x : Fin m → ℝ) :
    torusLift f x = f (torusCoe x) :=
  rfl

theorem isSmoothOnTorus_def {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2Pi m → E) :
    IsSmoothOnTorus f ↔ ContDiff ℝ ∞ (torusLift f) :=
  Iff.rfl

theorem isSmoothOnTorus_iff {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2Pi m → E) :
    IsSmoothOnTorus f ↔ ContDiff ℝ ∞ (fun x : Fin m → ℝ ↦ f (torusCoe x)) :=
  Iff.rfl

@[simp, grind =]
theorem torusCoe_apply {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    torusCoe x i = (x i : AddCircle (2 * Real.pi)) :=
  rfl

@[simp, grind =]
theorem torusLift_apply {m : ℕ} {E : Type*} (f : Torus2Pi m → E) (x : Fin m → ℝ) :
    torusLift f x = f (torusCoe x) :=
  rfl

@[simp]
theorem torusCoe_zero {m : ℕ} : torusCoe (0 : Fin m → ℝ) = 0 := by
  ext i
  simp [torusCoe]

@[simp]
theorem torusCoe_add {m : ℕ} (x y : Fin m → ℝ) :
    torusCoe (x + y) = torusCoe x + torusCoe y := by
  ext i
  simp [torusCoe]

@[simp]
theorem torusCoe_sub {m : ℕ} (x y : Fin m → ℝ) :
    torusCoe (x - y) = torusCoe x - torusCoe y := by
  ext i
  simp [torusCoe]

@[simp]
theorem torusCoe_neg {m : ℕ} (x : Fin m → ℝ) :
    torusCoe (-x) = -torusCoe x := by
  ext i
  simp [torusCoe]

/-- Every point of `Torus2Pi m` lifts to a point of `Fin m → ℝ`. -/
theorem surjective_torusCoe {m : ℕ} : Function.Surjective (torusCoe (m := m)) := fun φ ↦
  ⟨fun i ↦ (φ i).out, by ext i; simp [torusCoe]⟩

/-- The projection `torusCoe : (Fin m → ℝ) → Torus2Pi m` is an open quotient map. -/
theorem isOpenQuotientMap_torusCoe {m : ℕ} : IsOpenQuotientMap (torusCoe (m := m)) :=
  IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk

/-- Two vectors in `Fin m → ℝ` project to the same point on `Torus2Pi m` if and only if they
differ by a $(2\pi\mathbb{Z})^m$-lattice vector. -/
theorem torusCoe_eq_torusCoe_iff {m : ℕ} {x y : Fin m → ℝ} :
    torusCoe x = torusCoe y ↔ ∃ k : Fin m → ℤ, y = x + fun i ↦ (k i : ℝ) * (2 * Real.pi) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · choose k hk using fun i ↦ AddSubgroup.mem_zmultiples_iff.1
      (QuotientAddGroup.eq_iff_sub_mem.1 (congr_fun h i).symm)
    refine ⟨k, funext fun i ↦ ?_⟩
    have hi := hk i
    simp only [zsmul_eq_mul] at hi
    simp only [Pi.add_apply]
    linarith
  · rintro ⟨k, rfl⟩
    ext i
    simp only [torusCoe_apply, Pi.add_apply]
    rw [AddCircle.coe_add, left_eq_add, AddCircle.coe_eq_zero_iff]
    exact ⟨k i, zsmul_eq_mul _ _⟩

/-- The lift of a function on `Torus2Pi m` is periodic in each $(2\pi\mathbb{Z})^m$-shift. -/
theorem periodic_torusLift {m : ℕ} {E : Type*} (f : Torus2Pi m → E) (k : Fin m → ℤ) :
    Function.Periodic (torusLift f) (fun i ↦ (k i : ℝ) * (2 * Real.pi)) := fun x ↦ by
  simp only [torusLift]
  exact congrArg f (torusCoe_eq_torusCoe_iff.2 ⟨k, rfl⟩).symm

/-- Constant functions on `Torus2Pi m` are smooth. -/
theorem isSmoothOnTorus_const {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) : IsSmoothOnTorus (fun _ : Torus2Pi m ↦ c) :=
  contDiff_const

/-- Smoothness on `Torus2Pi m` is closed under addition. -/
theorem IsSmoothOnTorus.add {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Torus2Pi m → E} (hf : IsSmoothOnTorus f) (hg : IsSmoothOnTorus g) :
    IsSmoothOnTorus (f + g) :=
  ContDiff.add hf hg

/-- Smoothness on `Torus2Pi m` is closed under negation. -/
theorem IsSmoothOnTorus.neg {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2Pi m → E} (hf : IsSmoothOnTorus f) :
    IsSmoothOnTorus (-f) :=
  ContDiff.neg hf

/-- Smoothness on `Torus2Pi m` is closed under subtraction. -/
theorem IsSmoothOnTorus.sub {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Torus2Pi m → E} (hf : IsSmoothOnTorus f) (hg : IsSmoothOnTorus g) :
    IsSmoothOnTorus (f - g) :=
  ContDiff.sub hf hg

/-- Smoothness on `Torus2Pi m` is closed under scalar multiplication. -/
theorem IsSmoothOnTorus.smul {m : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E] {c : Torus2Pi m → 𝕜} {f : Torus2Pi m → E}
    (hc : IsSmoothOnTorus c) (hf : IsSmoothOnTorus f) :
    IsSmoothOnTorus (fun φ ↦ c φ • f φ) :=
  ContDiff.smul (ContDiff.restrict_scalars (𝕜 := ℝ) hc) hf

/-- Smoothness on `Torus2Pi m` is closed under constant scalar multiplication. -/
theorem IsSmoothOnTorus.const_smul {m : ℕ} {𝕜 E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DistribSMul 𝕜 E] [ContinuousConstSMul 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (k : 𝕜) {f : Torus2Pi m → E} (hf : IsSmoothOnTorus f) :
    IsSmoothOnTorus (k • f) := by
  rw [isSmoothOnTorus_def] at hf ⊢
  exact hf.const_smul k

/-- Smoothness on `Torus2Pi m` is preserved by postcomposition with a smooth map. -/
theorem IsSmoothOnTorus.comp {m : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} (hG : ContDiff ℝ ∞ G)
    {f : Torus2Pi m → E} (hf : IsSmoothOnTorus f) :
    IsSmoothOnTorus (G ∘ f) :=
  hG.comp hf

/-- Smooth functions on `Torus2Pi m` are continuous. -/
theorem continuous_of_isSmoothOnTorus {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2Pi m → E} (hf : IsSmoothOnTorus f) :
    Continuous f :=
  isOpenQuotientMap_torusCoe.isQuotientMap.continuous_iff.2 hf.continuous

/-- A function on `Torus2Pi m` with `ContDiff ℝ 1` lift is continuous. -/
theorem continuous_of_contDiff_one_torusLift {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Torus2Pi m → E} (hf : ContDiff ℝ 1 (torusLift f)) :
    Continuous f :=
  isOpenQuotientMap_torusCoe.isQuotientMap.continuous_iff.2 hf.continuous

/-! ### 2. Equivalence with `UnitAddTorus (Fin m)` -/

private lemma two_pi_ne_zero : (2 * Real.pi : ℝ) ≠ 0 := by
  positivity

/-- The canonical rescaling map from `UnitAddTorus (Fin m)` to `Torus2Pi m`, scaling each
coordinate by $2\pi$. -/
def toUnitTorus {m : ℕ} (z : UnitAddTorus (Fin m)) : Torus2Pi m :=
  fun i ↦ AddCircle.equivAddCircle 1 (2 * Real.pi) one_ne_zero two_pi_ne_zero (z i)

/-- The canonical inverse rescaling map from `Torus2Pi m` to `UnitAddTorus (Fin m)`, scaling each
coordinate by $(2\pi)^{-1}$. -/
def ofUnitTorus {m : ℕ} (φ : Torus2Pi m) : UnitAddTorus (Fin m) :=
  fun i ↦ (AddCircle.equivAddCircle 1 (2 * Real.pi) one_ne_zero two_pi_ne_zero).symm (φ i)

@[simp]
theorem toUnitTorus_coe {m : ℕ} (x : Fin m → ℝ) :
    toUnitTorus (fun i ↦ (x i : UnitAddCircle)) = torusCoe ((2 * Real.pi) • x) := by
  ext i
  simp [toUnitTorus, torusCoe, mul_comm (2 * Real.pi)]

@[simp]
theorem ofUnitTorus_torusCoe {m : ℕ} (x : Fin m → ℝ) :
    ofUnitTorus (torusCoe x) = fun i ↦ (((2 * Real.pi)⁻¹ * x i : ℝ) : UnitAddCircle) := by
  ext i
  simp [ofUnitTorus, torusCoe, mul_comm]

@[simp]
theorem toUnitTorus_ofUnitTorus {m : ℕ} (φ : Torus2Pi m) :
    toUnitTorus (ofUnitTorus φ) = φ := by
  ext i
  simp [toUnitTorus, ofUnitTorus]

@[simp]
theorem ofUnitTorus_toUnitTorus {m : ℕ} (z : UnitAddTorus (Fin m)) :
    ofUnitTorus (toUnitTorus z) = z := by
  ext i
  simp [toUnitTorus, ofUnitTorus]

@[simp]
theorem toUnitTorus_zero {m : ℕ} : toUnitTorus (0 : UnitAddTorus (Fin m)) = 0 := by
  ext i
  simp [toUnitTorus]

@[simp]
theorem toUnitTorus_add {m : ℕ} (z w : UnitAddTorus (Fin m)) :
    toUnitTorus (z + w) = toUnitTorus z + toUnitTorus w := by
  ext i
  simp [toUnitTorus]

@[simp]
theorem toUnitTorus_sub {m : ℕ} (z w : UnitAddTorus (Fin m)) :
    toUnitTorus (z - w) = toUnitTorus z - toUnitTorus w := by
  ext i
  simp [toUnitTorus]

@[simp]
theorem toUnitTorus_neg {m : ℕ} (z : UnitAddTorus (Fin m)) :
    toUnitTorus (-z) = -toUnitTorus z := by
  ext i
  simp [toUnitTorus]

@[simp]
theorem ofUnitTorus_zero {m : ℕ} : ofUnitTorus (0 : Torus2Pi m) = 0 := by
  ext i
  simp [ofUnitTorus]

@[simp]
theorem ofUnitTorus_add {m : ℕ} (φ ψ : Torus2Pi m) :
    ofUnitTorus (φ + ψ) = ofUnitTorus φ + ofUnitTorus ψ := by
  ext i
  simp [ofUnitTorus]

@[simp]
theorem ofUnitTorus_sub {m : ℕ} (φ ψ : Torus2Pi m) :
    ofUnitTorus (φ - ψ) = ofUnitTorus φ - ofUnitTorus ψ := by
  ext i
  simp [ofUnitTorus]

@[simp]
theorem ofUnitTorus_neg {m : ℕ} (φ : Torus2Pi m) :
    ofUnitTorus (-φ) = -ofUnitTorus φ := by
  ext i
  simp [ofUnitTorus]

@[continuity, fun_prop]
theorem continuous_toUnitTorus {m : ℕ} : Continuous (toUnitTorus (m := m)) := by
  refine continuous_pi fun i ↦ ?_
  exact (AddCircle.continuous_equivAddCircle (p := (1 : ℝ)) (q := 2 * Real.pi) one_ne_zero
    two_pi_ne_zero).comp (continuous_apply i)

@[continuity, fun_prop]
theorem continuous_ofUnitTorus {m : ℕ} : Continuous (ofUnitTorus (m := m)) := by
  refine continuous_pi fun i ↦ ?_
  exact (AddCircle.homeomorphAddCircle 1 (2 * Real.pi) one_ne_zero
    two_pi_ne_zero).symm.continuous.comp (continuous_apply i)

/-- A complex-valued function `f` on `Torus2Pi m` is smooth if and only if `f ∘ toUnitTorus`
belongs to `TauCeti.UnitAddTorus.smoothFunctions (Fin m)`. -/
theorem isSmoothOnTorus_iff_comp_toUnitTorus_mem_smoothFunctions {m : ℕ} (f : Torus2Pi m → ℂ) :
    IsSmoothOnTorus f ↔ (f ∘ toUnitTorus) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin m) := by
  rw [isSmoothOnTorus_iff, TauCeti.UnitAddTorus.mem_smoothFunctions]
  have hL : (fun x : Fin m → ℝ ↦ (f ∘ toUnitTorus) fun i ↦ (x i : UnitAddCircle)) =
      (fun x : Fin m → ℝ ↦ f (torusCoe x)) ∘
        ((2 * Real.pi) • ContinuousLinearMap.id ℝ (Fin m → ℝ)) := by
    ext x
    simp [Function.comp_apply]
  have hR : (fun x : Fin m → ℝ ↦ f (torusCoe x)) =
      (fun x : Fin m → ℝ ↦ (f ∘ toUnitTorus) fun i ↦ (x i : UnitAddCircle)) ∘
        ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ (Fin m → ℝ)) := by
    ext x
    simp only [Function.comp_apply, toUnitTorus_coe, smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, mul_inv_cancel₀ two_pi_ne_zero, one_smul]
  constructor
  · intro hf
    rw [hL]
    exact hf.comp (((2 * Real.pi) • ContinuousLinearMap.id ℝ (Fin m → ℝ)).contDiff.of_le
      (mod_cast le_top))
  · intro hf
    rw [hR]
    exact hf.comp (((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ (Fin m → ℝ)).contDiff.of_le
      (mod_cast le_top))

/-- If `f : Torus2Pi m → ℂ` is smooth, then `f ∘ toUnitTorus` lies in
`TauCeti.UnitAddTorus.smoothFunctions (Fin m)`. -/
theorem comp_toUnitTorus_mem_smoothFunctions {m : ℕ} {f : Torus2Pi m → ℂ} (hf : IsSmoothOnTorus f) :
    (f ∘ toUnitTorus) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin m) :=
  (isSmoothOnTorus_iff_comp_toUnitTorus_mem_smoothFunctions f).1 hf

/-- Conversely, if `f ∘ toUnitTorus` lies in `TauCeti.UnitAddTorus.smoothFunctions (Fin m)`, then
`f : Torus2Pi m → ℂ` is smooth. -/
theorem isSmoothOnTorus_of_comp_toUnitTorus {m : ℕ} {f : Torus2Pi m → ℂ}
    (hf : (f ∘ toUnitTorus) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin m)) :
    IsSmoothOnTorus f :=
  (isSmoothOnTorus_iff_comp_toUnitTorus_mem_smoothFunctions f).2 hf

/-- If `g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin m)`, then `g ∘ ofUnitTorus` is smooth on
`Torus2Pi m`. -/
theorem isSmoothOnTorus_comp_ofUnitTorus {m : ℕ} {g : UnitAddTorus (Fin m) → ℂ}
    (hg : g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin m)) :
    IsSmoothOnTorus (g ∘ ofUnitTorus) := by
  rw [isSmoothOnTorus_iff_comp_toUnitTorus_mem_smoothFunctions]
  convert hg using 1
  ext z
  simp

/-! ### 3. Directional derivatives on `Torus2Pi m` -/

/-- The directional derivative $\partial_v f$ of a function `f : Torus2Pi m → E` along
$v \in \mathbb{R}^m$, defined by $\partial_v f(\varphi) = \left.\frac{d}{ds}\right|_{s=0}
f(\varphi + sv)$. -/
@[expose]
noncomputable def torusDirDeriv {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin m → ℝ) (f : Torus2Pi m → E) (φ : Torus2Pi m) : E :=
  deriv (fun s : ℝ ↦ f (φ + torusCoe (s • v))) 0

theorem torusDirDeriv_def {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin m → ℝ) (f : Torus2Pi m → E) (φ : Torus2Pi m) :
    torusDirDeriv v f φ = deriv (fun s : ℝ ↦ f (φ + torusCoe (s • v))) 0 :=
  rfl

private theorem torusDirDeriv_line_eq {m : ℕ} {E : Type*} (v : Fin m → ℝ) (f : Torus2Pi m → E)
    (x : Fin m → ℝ) :
    (fun s : ℝ ↦ f (torusCoe x + torusCoe (s • v))) =
      fun s : ℝ ↦ torusLift f (x + s • v) := by
  funext s
  simp [torusLift]

/-- At the image of `x : Fin m → ℝ`, the directional derivative `torusDirDeriv v f (torusCoe x)`
agrees with the Fréchet derivative of `torusLift f` evaluated on `v`. -/
theorem torusDirDeriv_torusCoe {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin m → ℝ) {f : Torus2Pi m → E} {x : Fin m → ℝ}
    (hf : DifferentiableAt ℝ (torusLift f) x) :
    torusDirDeriv v f (torusCoe x) = fderiv ℝ (torusLift f) x v := by
  rw [torusDirDeriv, torusDirDeriv_line_eq]
  have h1 : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf0 : HasFDerivAt (torusLift f) (fderiv ℝ (torusLift f) x) (x + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  exact (hf0.comp_hasDerivAt 0 h1).deriv

private theorem differentiableAt_torusCurve {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : Fin m → ℝ) {f : Torus2Pi m → E}
    (hf : Differentiable ℝ (torusLift f)) (φ : Torus2Pi m) :
    DifferentiableAt ℝ (fun s : ℝ ↦ f (φ + torusCoe (s • v))) 0 := by
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ
  rw [torusDirDeriv_line_eq]
  exact DifferentiableAt.comp (g := torusLift f) (f := fun s : ℝ ↦ x + s • v) 0 (hf _)
    (by fun_prop)

private theorem hasDerivAt_torusCurve {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : Fin m → ℝ) {f : Torus2Pi m → E}
    (hf : Differentiable ℝ (torusLift f)) (φ : Torus2Pi m) :
    HasDerivAt (fun s : ℝ ↦ f (φ + torusCoe (s • v))) (torusDirDeriv v f φ) 0 :=
  (differentiableAt_torusCurve v hf φ).hasDerivAt

/-- The directional derivative of a constant function on `Torus2Pi m` vanishes. -/
@[simp]
theorem torusDirDeriv_const {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin m → ℝ) (c : E) :
    torusDirDeriv v (fun _ : Torus2Pi m ↦ c) = 0 := by
  funext φ
  simp [torusDirDeriv]

/-- The directional derivative on `Torus2Pi m` is additive for differentiable functions. -/
theorem torusDirDeriv_add {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin m → ℝ) {f g : Torus2Pi m → E}
    (hf : Differentiable ℝ (torusLift f)) (hg : Differentiable ℝ (torusLift g)) :
    torusDirDeriv v (f + g) = torusDirDeriv v f + torusDirDeriv v g := by
  funext φ
  exact deriv_add (differentiableAt_torusCurve v hf φ) (differentiableAt_torusCurve v hg φ)

/-- The directional derivative on `Torus2Pi m` is negated under negation. -/
theorem torusDirDeriv_neg {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin m → ℝ) (f : Torus2Pi m → E) :
    torusDirDeriv v (-f) = -torusDirDeriv v f := by
  funext φ
  simp [torusDirDeriv]

/-- The directional derivative on `Torus2Pi m` is subtractive for differentiable functions. -/
theorem torusDirDeriv_sub {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin m → ℝ) {f g : Torus2Pi m → E}
    (hf : Differentiable ℝ (torusLift f)) (hg : Differentiable ℝ (torusLift g)) :
    torusDirDeriv v (f - g) = torusDirDeriv v f - torusDirDeriv v g := by
  funext φ
  exact deriv_sub (differentiableAt_torusCurve v hf φ) (differentiableAt_torusCurve v hg φ)

/-- The directional derivative on `Torus2Pi m` commutes with constant scalar multiplication. -/
theorem torusDirDeriv_smul {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin m → ℝ) (c : ℝ) (f : Torus2Pi m → E) :
    torusDirDeriv v (c • f) = c • torusDirDeriv v f := by
  funext φ
  simp only [torusDirDeriv, Pi.smul_apply]
  exact deriv_fun_const_smul_field c (fun s : ℝ ↦ f (φ + torusCoe (s • v)))

/-- The directional derivative on `Torus2Pi m` commutes with postcomposition by a continuous
linear map. -/
theorem torusDirDeriv_clm_comp {m : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Fin m → ℝ) (L : E →L[ℝ] F)
    {f : Torus2Pi m → E} (hf : Differentiable ℝ (torusLift f)) :
    torusDirDeriv v (fun φ ↦ L (f φ)) = fun φ ↦ L (torusDirDeriv v f φ) := by
  funext φ
  exact (L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_torusCurve v hf φ)).deriv

/-- Chain rule for the directional derivative on `Torus2Pi m`:
$\partial_v(G \circ f)(\varphi) = G'(f(\varphi)) \cdot \partial_v f(\varphi)$. -/
theorem torusDirDeriv_comp {m : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Fin m → ℝ) {G : E → F}
    {f : Torus2Pi m → E} (hG : Differentiable ℝ G) (hf : Differentiable ℝ (torusLift f)) :
    torusDirDeriv v (G ∘ f) = fun φ ↦ fderiv ℝ G (f φ) (torusDirDeriv v f φ) := by
  funext φ
  have hG0 : HasFDerivAt G (fderiv ℝ G (f φ)) (f (φ + torusCoe ((0 : ℝ) • v))) := by
    simpa using (hG (f φ)).hasFDerivAt
  exact (hG0.comp_hasDerivAt 0 (hasDerivAt_torusCurve v hf φ)).deriv

/-- Product rule for the directional derivative of a family of continuous linear maps applied to a
function on `Torus2Pi m`:
$\partial_v(L u)(\varphi) = (\partial_v L(\varphi))(u(\varphi)) +
L(\varphi)(\partial_v u(\varphi))$. -/
theorem torusDirDeriv_clm_apply {m : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Fin m → ℝ)
    {L : Torus2Pi m → (E →L[ℝ] F)} {u : Torus2Pi m → E}
    (hL : Differentiable ℝ (torusLift L)) (hu : Differentiable ℝ (torusLift u)) :
    torusDirDeriv v (fun φ ↦ L φ (u φ)) =
      fun φ ↦ torusDirDeriv v L φ (u φ) + L φ (torusDirDeriv v u φ) := by
  funext φ
  have h :=
    deriv_clm_apply (differentiableAt_torusCurve v hL φ) (differentiableAt_torusCurve v hu φ)
  simpa [torusDirDeriv] using h

/-- The directional derivative of a smooth function on `Torus2Pi m` is smooth. -/
theorem IsSmoothOnTorus.torusDirDeriv {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : Fin m → ℝ) {f : Torus2Pi m → E} (hf : IsSmoothOnTorus f) :
    IsSmoothOnTorus (Papers.arxiv_2306_03320.torusDirDeriv v f) := by
  rw [isSmoothOnTorus_def] at hf ⊢
  have heq : torusLift (Papers.arxiv_2306_03320.torusDirDeriv v f) =
      fun x ↦ fderiv ℝ (torusLift f) x v := by
    funext x
    exact torusDirDeriv_torusCoe v (hf.differentiable (by simp) x)
  rw [heq]
  exact (contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const

/-! ### 4. First and second Fréchet derivatives on `Torus2Pi m` -/

private noncomputable def torusPreimage {m : ℕ} (φ : Torus2Pi m) : Fin m → ℝ :=
  Classical.choose (surjective_torusCoe φ)

private theorem torusCoe_torusPreimage {m : ℕ} (φ : Torus2Pi m) :
    torusCoe (torusPreimage φ) = φ :=
  Classical.choose_spec (surjective_torusCoe φ)

private theorem fderiv_torusLift_eq_of_torusCoe_eq {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Torus2Pi m → E) {x y : Fin m → ℝ}
    (hxy : torusCoe x = torusCoe y) :
    fderiv ℝ (torusLift f) x = fderiv ℝ (torusLift f) y := by
  obtain ⟨k, rfl⟩ := torusCoe_eq_torusCoe_iff.1 hxy
  exact ((periodic_torusLift f k).fderiv (𝕜 := ℝ) x).symm

private theorem fderiv_fderiv_torusLift_eq_of_torusCoe_eq {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Torus2Pi m → E) {x y : Fin m → ℝ}
    (hxy : torusCoe x = torusCoe y) :
    fderiv ℝ (fderiv ℝ (torusLift f)) x = fderiv ℝ (fderiv ℝ (torusLift f)) y := by
  obtain ⟨k, rfl⟩ := torusCoe_eq_torusCoe_iff.1 hxy
  exact ((Function.Periodic.fderiv (𝕜 := ℝ) (periodic_torusLift f k)).fderiv (𝕜 := ℝ) x).symm

/-- The first Fréchet derivative `torusDeriv f φ : (Fin m → ℝ) →L[ℝ] E` of a function on
`Torus2Pi m`, defined via the Fréchet derivative of `torusLift f` at a lift preimage of `φ`. -/
noncomputable def torusDeriv {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2Pi m → E) (φ : Torus2Pi m) : (Fin m → ℝ) →L[ℝ] E :=
  fderiv ℝ (torusLift f) (torusPreimage φ)

/-- The second Fréchet derivative
`torusSecondDeriv f φ : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) →L[ℝ] E` of a function on `Torus2Pi m`,
defined via the second Fréchet derivative of `torusLift f` at a lift preimage of `φ`. -/
noncomputable def torusSecondDeriv {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2Pi m → E) (φ : Torus2Pi m) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) →L[ℝ] E :=
  fderiv ℝ (fderiv ℝ (torusLift f)) (torusPreimage φ)

/-- `torusDeriv` is independent of the chosen preimage in `Fin m → ℝ`. -/
@[simp]
theorem torusDeriv_torusCoe {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2Pi m → E) (x : Fin m → ℝ) :
    torusDeriv f (torusCoe x) = fderiv ℝ (torusLift f) x :=
  fderiv_torusLift_eq_of_torusCoe_eq f (torusCoe_torusPreimage (torusCoe x))

/-- `torusSecondDeriv` is independent of the chosen preimage in `Fin m → ℝ`. -/
@[simp]
theorem torusSecondDeriv_torusCoe {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2Pi m → E) (x : Fin m → ℝ) :
    torusSecondDeriv f (torusCoe x) = fderiv ℝ (fderiv ℝ (torusLift f)) x :=
  fderiv_fderiv_torusLift_eq_of_torusCoe_eq f (torusCoe_torusPreimage (torusCoe x))

/-- The directional derivative $\partial_v f(\varphi)$ equals `torusDeriv f φ v` whenever
`torusLift f` is differentiable. -/
theorem torusDirDeriv_eq_torusDeriv_apply {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : Fin m → ℝ) {f : Torus2Pi m → E}
    (hf : Differentiable ℝ (torusLift f)) (φ : Torus2Pi m) :
    torusDirDeriv v f φ = torusDeriv f φ v := by
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ
  rw [torusDirDeriv_torusCoe v (hf x), torusDeriv_torusCoe]

/-- Linearity of `torusDirDeriv` in the direction vector. -/
theorem torusDirDeriv_add_dir {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v w : Fin m → ℝ) {f : Torus2Pi m → E} (hf : Differentiable ℝ (torusLift f)) :
    torusDirDeriv (v + w) f = torusDirDeriv v f + torusDirDeriv w f := by
  funext φ
  simp [torusDirDeriv_eq_torusDeriv_apply _ hf]

/-- Scaling of `torusDirDeriv` in the direction vector. -/
theorem torusDirDeriv_smul_dir {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (v : Fin m → ℝ) {f : Torus2Pi m → E} (hf : Differentiable ℝ (torusLift f)) :
    torusDirDeriv (c • v) f = c • torusDirDeriv v f := by
  funext φ
  simp [torusDirDeriv_eq_torusDeriv_apply _ hf]

/-- Schwarz symmetry of `torusSecondDeriv` when `torusLift f` is $C^2$. -/
theorem torusSecondDeriv_symm {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2Pi m → E} (hf : ContDiff ℝ 2 (torusLift f)) (φ : Torus2Pi m)
    (u v : Fin m → ℝ) :
    torusSecondDeriv f φ u v = torusSecondDeriv f φ v u := by
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ
  rw [torusSecondDeriv_torusCoe]
  exact (ContDiffAt.isSymmSndFDerivAt (hf.contDiffAt (x := x)) (by simp)).eq u v

/-- Commutation between `torusDeriv` and `torusDirDeriv`:
$(\partial_v f)'(\varphi) \cdot u = f''(\varphi)(v, u)$ when `torusLift f` is $C^2$. -/
theorem torusDeriv_torusDirDeriv_apply {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : Fin m → ℝ) {f : Torus2Pi m → E}
    (hf : ContDiff ℝ 2 (torusLift f)) (φ : Torus2Pi m) (u : Fin m → ℝ) :
    torusDeriv (torusDirDeriv v f) φ u = torusSecondDeriv f φ v u := by
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ
  have hlift : torusLift (torusDirDeriv v f) = fun y ↦ fderiv ℝ (torusLift f) y v := by
    funext y
    exact torusDirDeriv_torusCoe v (hf.differentiable (by simp) y)
  have hdf' : DifferentiableAt ℝ (fderiv ℝ (torusLift f)) x :=
    (((contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := 1)).1 (hf.of_le le_rfl)).2.2.differentiable
      one_ne_zero) x
  rw [torusDeriv_torusCoe, hlift, fderiv_clm_apply hdf' (differentiableAt_const v),
    torusSecondDeriv_torusCoe]
  simp only [add_apply, ContinuousLinearMap.comp_apply, fderiv_const_apply,
    zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (ContDiffAt.isSymmSndFDerivAt (hf.contDiffAt (x := x)) (by simp)).eq u v

/-- Product rule for `torusDeriv`:
$(L u)'(\varphi) \cdot v = (L'(\varphi) \cdot v)(u(\varphi)) + L(\varphi)(u'(\varphi) \cdot v)$. -/
theorem torusDeriv_clm_apply {m : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : Torus2Pi m → (E →L[ℝ] F)}
    {u : Torus2Pi m → E} (hL : Differentiable ℝ (torusLift L))
    (hu : Differentiable ℝ (torusLift u)) (φ : Torus2Pi m) (v : Fin m → ℝ) :
    torusDeriv (fun ψ ↦ L ψ (u ψ)) φ v =
      torusDeriv L φ v (u φ) + L φ (torusDeriv u φ v) := by
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ
  have hlift : torusLift (fun ψ ↦ L ψ (u ψ)) = fun y ↦ torusLift L y (torusLift u y) := rfl
  rw [torusDeriv_torusCoe, hlift, fderiv_clm_apply (hL x) (hu x), torusDeriv_torusCoe,
    torusDeriv_torusCoe]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    torusLift_apply]
  rw [add_comm]

/-- The first Fréchet derivative of a smooth function on `Torus2Pi m` is smooth. -/
theorem IsSmoothOnTorus.torusDeriv {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2Pi m → E} (hf : IsSmoothOnTorus f) :
    IsSmoothOnTorus (Papers.arxiv_2306_03320.torusDeriv f) := by
  rw [isSmoothOnTorus_def] at hf ⊢
  have heq : torusLift (Papers.arxiv_2306_03320.torusDeriv f) = fderiv ℝ (torusLift f) := by
    funext x
    exact torusDeriv_torusCoe f x
  rw [heq]
  exact (contDiff_infty_iff_fderiv.1 hf).2

/-- The second Fréchet derivative of a smooth function on `Torus2Pi m` is smooth. -/
theorem IsSmoothOnTorus.torusSecondDeriv {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Torus2Pi m → E} (hf : IsSmoothOnTorus f) :
    IsSmoothOnTorus (Papers.arxiv_2306_03320.torusSecondDeriv f) := by
  rw [isSmoothOnTorus_def] at hf ⊢
  have heq : torusLift (Papers.arxiv_2306_03320.torusSecondDeriv f) =
      fderiv ℝ (fderiv ℝ (torusLift f)) := by
    funext x
    exact torusSecondDeriv_torusCoe f x
  rw [heq]
  exact (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hf).2).2

/-! ### 5. Fourier series on `Torus2Pi m` -/

/-- The $k$-th Fourier coefficient of `f : Torus2Pi m → ℂ`, defined via the equivalence with
`UnitAddTorus (Fin m)`. -/
@[expose]
noncomputable def torusFourierCoeff {m : ℕ} (f : Torus2Pi m → ℂ) (k : Fin m → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff (f ∘ toUnitTorus) k

/-- The $k$-th Fourier monomial $\varphi \mapsto e^{i \langle k, \varphi \rangle}$ on
`Torus2Pi m`. -/
@[expose]
noncomputable def torusFourierMonomial {m : ℕ} (k : Fin m → ℤ) (φ : Torus2Pi m) : ℂ :=
  UnitAddTorus.mFourier k (ofUnitTorus φ)

theorem torusFourierCoeff_def {m : ℕ} (f : Torus2Pi m → ℂ) (k : Fin m → ℤ) :
    torusFourierCoeff f k = UnitAddTorus.mFourierCoeff (f ∘ toUnitTorus) k :=
  rfl

theorem torusFourierMonomial_def {m : ℕ} (k : Fin m → ℤ) (φ : Torus2Pi m) :
    torusFourierMonomial k φ = UnitAddTorus.mFourier k (ofUnitTorus φ) :=
  rfl

@[simp, grind =]
theorem torusFourierMonomial_torusCoe {m : ℕ} (k : Fin m → ℤ) (x : Fin m → ℝ) :
    torusFourierMonomial k (torusCoe x) =
      Complex.exp (Complex.I * ∑ i, (k i : ℂ) * x i) := by
  rw [torusFourierMonomial_def, ofUnitTorus_torusCoe, TauCeti.UnitAddTorus.mFourier_coe_apply]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast two_pi_ne_zero
  field_simp [hpi]

@[simp]
theorem torusFourierMonomial_neg {m : ℕ} (k : Fin m → ℤ) (φ : Torus2Pi m) :
    torusFourierMonomial (-k) φ = star (torusFourierMonomial k φ) := by
  simpa [torusFourierMonomial_def] using UnitAddTorus.mFourier_neg (n := k) (x := ofUnitTorus φ)

@[simp]
theorem norm_torusFourierMonomial {m : ℕ} (k : Fin m → ℤ) (φ : Torus2Pi m) :
    ‖torusFourierMonomial k φ‖ = 1 :=
  UnitAddTorus.norm_mFourier_apply k (ofUnitTorus φ)

/-- Differentiating `f` along $v$ multiplies its $k$-th Fourier coefficient by
$i \langle k, v \rangle$. -/
theorem torusFourierCoeff_torusDirDeriv {m : ℕ} (v : Fin m → ℝ) {f : Torus2Pi m → ℂ}
    (hf : IsSmoothOnTorus f) (k : Fin m → ℤ) :
    torusFourierCoeff (torusDirDeriv v f) k =
      (Complex.I * ∑ i, (k i : ℂ) * v i) * torusFourierCoeff f k := by
  have hf_unit : (f ∘ toUnitTorus) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin m) :=
    comp_toUnitTorus_mem_smoothFunctions hf
  have hline : (torusDirDeriv v f ∘ toUnitTorus) =
      UnitAddTorus.lineDeriv (f ∘ toUnitTorus) ((2 * Real.pi)⁻¹ • v) := by
    ext z
    obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    have h1 := hasDerivAt_torusCurve v (hf.differentiable (by simp))
      (toUnitTorus (fun i ↦ (x i : UnitAddCircle)))
    have h2 := UnitAddTorus.hasDerivAt_lineDeriv hf_unit ((2 * Real.pi)⁻¹ • v)
      (z := fun i ↦ (x i : UnitAddCircle))
    have hfun : (fun s : ℝ ↦ f (toUnitTorus (fun i ↦ (x i : UnitAddCircle)) +
          torusCoe (s • v))) =
        fun t : ℝ ↦ (f ∘ toUnitTorus)
          ((fun i ↦ (x i : UnitAddCircle)) +
            fun i ↦ ((t * ((2 * Real.pi)⁻¹ • v) i : ℝ) : UnitAddCircle)) := by
      funext s
      simp only [Function.comp_apply, toUnitTorus_coe, Pi.smul_apply, smul_eq_mul]
      congr 1
      have harg : (fun i ↦ (x i : UnitAddCircle)) +
          (fun i ↦ ((s * ((2 * Real.pi)⁻¹ * v i) : ℝ) : UnitAddCircle)) =
          fun i ↦ ((x i + s * ((2 * Real.pi)⁻¹ * v i) : ℝ) : UnitAddCircle) := by
        ext i
        simp
      rw [harg, toUnitTorus_coe]
      ext i
      simp only [torusCoe_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← AddCircle.coe_add]
      congr 1
      field_simp [two_pi_ne_zero]
    rw [hfun] at h1
    exact h1.unique h2
  rw [torusFourierCoeff_def, hline, UnitAddTorus.mFourierCoeff_lineDeriv hf_unit,
    ← torusFourierCoeff_def]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast two_pi_ne_zero
  field_simp [hpi]

/-- Linearity of `torusFourierCoeff` under addition of smooth functions on `Torus2Pi m`. -/
theorem torusFourierCoeff_add {m : ℕ} {f g : Torus2Pi m → ℂ} (hf : IsSmoothOnTorus f)
    (hg : IsSmoothOnTorus g) (k : Fin m → ℤ) :
    torusFourierCoeff (f + g) k = torusFourierCoeff f k + torusFourierCoeff g k := by
  have hfu := TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
    (comp_toUnitTorus_mem_smoothFunctions hf)
  have hgu := TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
    (comp_toUnitTorus_mem_smoothFunctions hg)
  have hcomp : ((f + g) ∘ toUnitTorus) = (f ∘ toUnitTorus) + (g ∘ toUnitTorus) := rfl
  rw [torusFourierCoeff_def, hcomp, UnitAddTorus.mFourierCoeff_add hfu hgu k,
    ← torusFourierCoeff_def, ← torusFourierCoeff_def]

/-- Linearity of `torusFourierCoeff` under scalar multiplication. -/
theorem torusFourierCoeff_smul {m : ℕ} (c : ℂ) (f : Torus2Pi m → ℂ) (k : Fin m → ℤ) :
    torusFourierCoeff (c • f) k = c * torusFourierCoeff f k := by
  have hcomp : ((c • f) ∘ toUnitTorus) = c • (f ∘ toUnitTorus) := rfl
  rw [torusFourierCoeff_def, hcomp, UnitAddTorus.mFourierCoeff_smul c (f ∘ toUnitTorus) k,
    smul_eq_mul, ← torusFourierCoeff_def]

/-- Linearity of `torusFourierCoeff` under subtraction of smooth functions on `Torus2Pi m`. -/
theorem torusFourierCoeff_sub {m : ℕ} {f g : Torus2Pi m → ℂ} (hf : IsSmoothOnTorus f)
    (hg : IsSmoothOnTorus g) (k : Fin m → ℤ) :
    torusFourierCoeff (f - g) k = torusFourierCoeff f k - torusFourierCoeff g k := by
  rw [sub_eq_add_neg, torusFourierCoeff_add hf hg.neg]
  have hneg : (-g) = (-1 : ℂ) • g := by ext φ; simp
  rw [hneg, torusFourierCoeff_smul]
  ring

/-- For a real-valued function on `Torus2Pi m` (viewed in `ℂ`), the $(-k)$-th Fourier
coefficient is the complex conjugate of the $k$-th coefficient. -/
theorem torusFourierCoeff_conj_neg {m : ℕ} {f : Torus2Pi m → ℂ} {g : Torus2Pi m → ℝ}
    (hfg : ∀ φ, f φ = (g φ : ℂ)) (k : Fin m → ℤ) :
    torusFourierCoeff f (-k) = star (torusFourierCoeff f k) := by
  rw [torusFourierCoeff_def, torusFourierCoeff_def,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hint :
      (fun z : UnitAddTorus (Fin m) ↦ UnitAddTorus.mFourier (-(-k)) z • (f ∘ toUnitTorus) z) =
        fun z ↦ conj (UnitAddTorus.mFourier (-k) z • (f ∘ toUnitTorus) z) := by
    funext z
    simp only [neg_neg, Function.comp_apply, hfg, smul_eq_mul, map_mul, Complex.conj_ofReal]
    rw [← UnitAddTorus.mFourier_neg]
    simp [mul_comm]
  rw [hint, integral_conj]
  rfl

/-- Two smooth complex-valued functions on `Torus2Pi m` with the same Fourier coefficients are
equal. -/
theorem eq_of_torusFourierCoeff_eq {m : ℕ} {f g : Torus2Pi m → ℂ} (hf : IsSmoothOnTorus f)
    (hg : IsSmoothOnTorus g) (h : ∀ k, torusFourierCoeff f k = torusFourierCoeff g k) :
    f = g := by
  have heq := TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (comp_toUnitTorus_mem_smoothFunctions hf) (comp_toUnitTorus_mem_smoothFunctions hg) h
  ext φ
  have hφ := congrFun heq (ofUnitTorus φ)
  simpa [Function.comp_apply] using hφ

/-- A smooth complex-valued function on `Torus2Pi m` equals the pointwise sum of its Fourier
series. -/
theorem hasSum_torusFourier_of_isSmoothOnTorus {m : ℕ} {f : Torus2Pi m → ℂ}
    (hf : IsSmoothOnTorus f) (φ : Torus2Pi m) :
    HasSum (fun k : Fin m → ℤ ↦ torusFourierCoeff f k * torusFourierMonomial k φ) (f φ) := by
  have h := TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier
    (comp_toUnitTorus_mem_smoothFunctions hf)
  have hpt := (Pi.hasSum.1 h) (ofUnitTorus φ)
  simpa [torusFourierCoeff_def, torusFourierMonomial_def, Function.comp_apply, smul_eq_mul] using
    hpt

private theorem summable_norm_of_rapidDecay {m : ℕ} {c : (Fin m → ℤ) → ℂ}
    (hc : ∀ N : ℕ, ∃ C : ℝ, ∀ k : Fin m → ℤ, ‖k‖ ^ N * ‖c k‖ ≤ C) :
    Summable fun k : Fin m → ℤ ↦ ‖c k‖ := by
  let K := m + 1
  obtain ⟨C₀, hC₀⟩ := hc 0
  obtain ⟨C, hC⟩ := hc K
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin m)).mul_left (2 ^ K * (C₀ + C)))
  have hpow : (1 + ‖k‖) ^ K ≤ 2 ^ K * (1 + ‖k‖ ^ K) := by
    calc (1 + ‖k‖) ^ K ≤ 2 ^ (K - 1) * (1 ^ K + ‖k‖ ^ K) := add_pow_le zero_le_one (norm_nonneg k) K
      _ ≤ 2 ^ K * (1 + ‖k‖ ^ K) := by
          rw [one_pow]
          gcongr
          exacts [one_le_two, Nat.sub_le K 1]
  have h0 := hC₀ k
  rw [pow_zero, one_mul] at h0
  have hK : (1 + ‖k‖) ^ K * ‖c k‖ ≤ 2 ^ K * (C₀ + C) := by
    calc (1 + ‖k‖) ^ K * ‖c k‖ ≤ 2 ^ K * (1 + ‖k‖ ^ K) * ‖c k‖ := by gcongr
      _ = 2 ^ K * (‖c k‖ + ‖k‖ ^ K * ‖c k‖) := by ring
      _ ≤ 2 ^ K * (C₀ + C) := by gcongr; exact hC k
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hcard : Fintype.card (Fin m) + 1 = K := by simp [K]
  rw [hcard]
  calc ‖c k‖ * (1 + ‖k‖) ^ K = (1 + ‖k‖) ^ K * ‖c k‖ := mul_comm _ _
    _ ≤ 2 ^ K * (C₀ + C) := hK

/-- Rapidly decaying coefficients $c_k$ define a smooth function on `Torus2Pi m` with Fourier
coefficients $c_k$. -/
theorem tsum_torusFourier_isSmoothOnTorus_of_bounded {m : ℕ} {c : (Fin m → ℤ) → ℂ}
    (hc : ∀ N : ℕ, ∃ C : ℝ, ∀ k : Fin m → ℤ, ‖k‖ ^ N * ‖c k‖ ≤ C) :
    IsSmoothOnTorus (fun φ : Torus2Pi m ↦ ∑' k, c k * torusFourierMonomial k φ) ∧
      (∀ k, torusFourierCoeff (fun φ : Torus2Pi m ↦ ∑' j, c j * torusFourierMonomial j φ) k =
        c k) := by
  have hs : (fun z : UnitAddTorus (Fin m) ↦ ∑' k, c k • UnitAddTorus.mFourier k z) ∈
      TauCeti.UnitAddTorus.smoothFunctions (Fin m) :=
    TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions_of_bounded hc
  have heq : (fun φ : Torus2Pi m ↦ ∑' k, c k * torusFourierMonomial k φ) =
      (fun z : UnitAddTorus (Fin m) ↦ ∑' k, c k • UnitAddTorus.mFourier k z) ∘ ofUnitTorus := by
    ext φ
    simp [torusFourierMonomial_def, smul_eq_mul]
  refine ⟨heq ▸ isSmoothOnTorus_comp_ofUnitTorus hs, fun k ↦ ?_⟩
  rw [torusFourierCoeff_def]
  have hcomp :
      (fun φ : Torus2Pi m ↦ ∑' j, c j * torusFourierMonomial j φ) ∘ toUnitTorus =
        fun z : UnitAddTorus (Fin m) ↦ ∑' j, c j • UnitAddTorus.mFourier j z := by
    ext z
    simp [torusFourierMonomial_def, smul_eq_mul]
  rw [hcomp]
  exact TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier (summable_norm_of_rapidDecay hc) k

/-- If rapidly decaying Fourier coefficients satisfy $c_{-k} = \overline{c_k}$, then the
resulting Fourier series is real-valued on `Torus2Pi m`. -/
theorem im_tsum_torusFourier_eq_zero_of_conj {m : ℕ} {c : (Fin m → ℤ) → ℂ}
    (hc : ∀ N : ℕ, ∃ C : ℝ, ∀ k : Fin m → ℤ, ‖k‖ ^ N * ‖c k‖ ≤ C)
    (hconj : ∀ k : Fin m → ℤ, c (-k) = star (c k)) (φ : Torus2Pi m) :
    (∑' k : Fin m → ℤ, c k * torusFourierMonomial k φ).im = 0 := by
  have hsum : Summable fun k : Fin m → ℤ ↦ c k * torusFourierMonomial k φ := by
    refine Summable.of_norm ?_
    simpa [norm_mul, norm_torusFourierMonomial] using summable_norm_of_rapidDecay hc
  have hstar : star (∑' k : Fin m → ℤ, c k * torusFourierMonomial k φ) =
      ∑' k : Fin m → ℤ, c k * torusFourierMonomial k φ := by
    calc star (∑' k : Fin m → ℤ, c k * torusFourierMonomial k φ)
        = ∑' k : Fin m → ℤ, star (c k * torusFourierMonomial k φ) := Complex.conj_tsum _
      _ = ∑' k : Fin m → ℤ, c (-k) * torusFourierMonomial (-k) φ := by
          refine tsum_congr fun k ↦ ?_
          rw [star_mul', hconj, torusFourierMonomial_neg]
      _ = ∑' k : Fin m → ℤ, c k * torusFourierMonomial k φ :=
          Equiv.tsum_eq (Equiv.neg (Fin m → ℤ))
            (fun k ↦ c k * torusFourierMonomial k φ)
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- If rapidly decaying Fourier coefficients satisfy $c_{-k} = \overline{c_k}$, then the real
part of the Fourier series is smooth on `Torus2Pi m` and casts back to the complex series. -/
theorem re_tsum_torusFourier_isSmoothOnTorus_of_conj {m : ℕ} {c : (Fin m → ℤ) → ℂ}
    (hc : ∀ N : ℕ, ∃ C : ℝ, ∀ k : Fin m → ℤ, ‖k‖ ^ N * ‖c k‖ ≤ C)
    (hconj : ∀ k : Fin m → ℤ, c (-k) = star (c k)) :
    IsSmoothOnTorus (fun φ : Torus2Pi m ↦ (∑' k, c k * torusFourierMonomial k φ).re) ∧
      (∀ φ : Torus2Pi m,
        ((∑' k, c k * torusFourierMonomial k φ).re : ℂ) =
          ∑' k, c k * torusFourierMonomial k φ) := by
  refine ⟨?_, fun φ ↦ ?_⟩
  · exact IsSmoothOnTorus.comp (Complex.reCLM.contDiff.of_le (mod_cast le_top))
      (tsum_torusFourier_isSmoothOnTorus_of_bounded hc).1
  · apply Complex.ext
    · simp
    · simpa using (im_tsum_torusFourier_eq_zero_of_conj hc hconj φ).symm

/-- Time-average of the complex exponential $t \mapsto e^{i \alpha t}$ as $T \to \infty$:
$\lim_{T \to \infty} \frac{1}{T} \int_0^T e^{i \alpha t}\,dt = 1$ if $\alpha = 0$, and $0$ if
$\alpha \neq 0$. -/
theorem tendsto_timeAvg_cexp_mul (α : ℝ) :
    Filter.Tendsto
      (fun T : ℝ ↦ (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (α * t)))
      Filter.atTop (nhds (if α = 0 then 1 else 0)) := by
  by_cases hα : α = 0
  · subst hα
    simp only [↓reduceIte, Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero]
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
    simpa [smul_eq_mul] using inv_mul_cancel₀ hTc
  · rw [ite_eq_right (fun h ↦ False.elim (hα h))]
    have hIα : (Complex.I * α : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.2 hα)
    have heval (T : ℝ) :
        (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (α * t)) =
          (T : ℂ)⁻¹ * ((Complex.exp ((Complex.I * α) * T) - 1) / (Complex.I * α)) := by
      have hint : (fun t : ℝ ↦ Complex.exp (Complex.I * (α * t))) =
          fun t : ℝ ↦ Complex.exp ((Complex.I * α) * t) := by
        funext t
        ring_nf
      rw [hint, integral_exp_mul_complex hIα]
      simp
    simp_rw [heval]
    have hnorm (T : ℝ) :
        ‖(T : ℂ)⁻¹ * ((Complex.exp ((Complex.I * α) * T) - 1) / (Complex.I * α))‖ ≤
          |T|⁻¹ * (2 / |α|) := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_mul, norm_I,
        Complex.norm_real, Real.norm_eq_abs, one_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (abs_nonneg T))
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg α)
      refine (norm_sub_le _ _).trans ?_
      have hexp1 : ‖Complex.exp ((Complex.I * (α : ℂ)) * (T : ℂ))‖ = 1 := by
        rw [Complex.norm_exp, mul_assoc]
        simp
      rw [hexp1, norm_one]
      norm_num
    refine squeeze_zero_norm' (a := fun T : ℝ ↦ |T|⁻¹ * (2 / |α|)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
      exact hnorm T
    · have hinv : Filter.Tendsto (fun T : ℝ ↦ |T|⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop
      simpa using hinv.mul_const (2 / |α|)

end Papers.arxiv_2306_03320

end

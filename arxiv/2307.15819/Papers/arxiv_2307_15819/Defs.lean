module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Duca, Eugenio Pozzoli,
   "Small-Time Controllability for the Nonlinear Schrödinger Equation on \(\mathbb{R}^N\) via
   Bilinear Electromagnetic Fields", arXiv:2307.15819v2, https://arxiv.org/abs/2307.15819v2, DOI:
   https://doi.org/10.1137/23m1590305. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.FrequencyEnvelope.BesselMultiplier
public import PaperLib.Probability.ParabolicSPDE.RealBessel
public import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
public import TauCeti.Analysis.Sobolev.BesselPotential.Algebra
public import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz

/-!
# Core Definitions and Electromagnetic Gauge Identity for Bilinear NLS Control

This module defines the canonical state spaces, differential operators, multivariate Hermite
functions, piecewise constant control laws, linear unitary propagators, and mild solution
predicates for the bilinearly controlled nonlinear Schrödinger equation on `\mathbb{R}^N`
studied in `arXiv:2307.15819`:
`i \partial_t \psi = [-\Delta + u_0(t) h_{\vec{0}} + \langle u(t), P\rangle +
\kappa|\psi|^{2p}]\psi`.

## Main declarations

* `Papers.«arxiv-2307.15819».Space`: Euclidean configuration space `\mathbb{R}^N`.
* `Papers.«arxiv-2307.15819».StateSpace`: complex Bessel potential space
  `H^s(\mathbb{R}^N, \mathbb{C})`.
* `Papers.«arxiv-2307.15819».RealStateSpace`: real-valued Sobolev space
  `H^s(\mathbb{R}^N, \mathbb{R})`.
* `Papers.«arxiv-2307.15819».momentumOp`: momentum operator
  `P_j = i \partial_{x_j} : H^s \to H^{s-1}`.
* `Papers.«arxiv-2307.15819».laplacianOp`: Laplacian `\Delta = \sum_j \partial_{x_j}^2`.
* `Papers.«arxiv-2307.15819».electromagneticOp_eq_nlsControlOp`: exact gauge identity rewriting
  `-(\mathrm{div}+iA)\circ(\nabla+iA) + E + \kappa|\psi|^{2p}` into `(NLS)` under `A = -u/2` and
  `E = u_0 h_{\vec{0}} - |u|^2 / 4` (Section 2, eqs. (2.1)–(2.3)).
* `Papers.«arxiv-2307.15819».hermiteMulti`, `Papers.«arxiv-2307.15819».hermiteMultiSchwartz`:
  `N`-dimensional tensor-product Hermite functions `h_{n_1,\dots,n_N}` and their Schwartz lifts.
* `Papers.«arxiv-2307.15819».ControlLaw`, `Papers.«arxiv-2307.15819».IsPiecewiseConstantOn`,
  `Papers.«arxiv-2307.15819».concatControl`: piecewise constant controls and concatenation `v * u`.
* `Papers.«arxiv-2307.15819».freePropagator`: unitary drift-momentum propagators on `H^s`.

## Source correspondence

* Section 1.1 & Section 2 (`eq:schro_intro`, `eq:schro`, `fields`, `eq:preliminaries_1`).
* Section 5 (`def:hermite`), Section 6 (`v * u` control concatenation).
-/

public section

noncomputable section

open scoped SchwartzMap InnerProductSpace FourierTransform
open MeasureTheory Set Filter

namespace Papers.arxiv_2307_15819

/-- Euclidean configuration space `\mathbb{R}^N`. -/
abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- Complex Sobolev state space `H^s(\mathbb{R}^N, \mathbb{C})`. -/
abbrev StateSpace (N : ℕ) (s : ℝ) := BesselPotentialSpace (E := Space N) (F := ℂ) s 2

/-- Real-valued Sobolev space `H^s(\mathbb{R}^N, \mathbb{R})`. -/
abbrev RealStateSpace (N : ℕ) (s : ℝ) := ProbabilityTheory.RealBesselSpace (Space N) s

/-- Purely imaginary Sobolev states `H^s(\mathbb{R}^N, i\mathbb{R})`, characterized by
`i \cdot \psi` being real-valued in `H^s`. -/
@[expose] def IsImagBesselPotential {N : ℕ} {s : ℝ} (ψ : StateSpace N s) : Prop :=
  ProbabilityTheory.IsRealBesselPotential (Complex.I • ψ)

@[simp]
theorem isImagBesselPotential_iff {N : ℕ} {s : ℝ} (ψ : StateSpace N s) :
    IsImagBesselPotential ψ ↔ ProbabilityTheory.IsRealBesselPotential (Complex.I • ψ) :=
  Iff.rfl

/-- Multiplication by `i` embeds `RealStateSpace N s` into purely imaginary states of
`StateSpace N s`. -/
@[expose] def imagOfRealState {N : ℕ} (s : ℝ) (φ : RealStateSpace N s) : StateSpace N s :=
  Complex.I • φ.1

@[simp]
theorem norm_imagOfRealState {N : ℕ} (s : ℝ) (φ : RealStateSpace N s) :
    ‖imagOfRealState s φ‖ = ‖φ‖ := by
  rw [imagOfRealState, norm_smul, Complex.norm_I, one_mul,
    ProbabilityTheory.realBesselSpace_norm_eq]

theorem isImagBesselPotential_imagOfRealState {N : ℕ} (s : ℝ) (φ : RealStateSpace N s) :
    IsImagBesselPotential (imagOfRealState s φ) := by
  rw [isImagBesselPotential_iff, imagOfRealState, smul_smul, Complex.I_mul_I, neg_one_smul]
  refine ProbabilityTheory.IsRealBesselPotential.neg ?_
  exact (ProbabilityTheory.mem_realBesselSubmodule_iff).mp φ.2

/-- The `j`-th momentum operator `P_j = i \partial_{x_j} : H^s(\mathbb{R}^N, \mathbb{C}) \to
H^{s-1}(\mathbb{R}^N, \mathbb{C})`. -/
@[expose] def momentumOp (N : ℕ) (s : ℝ) (j : Fin N) :
    StateSpace N s →L[ℂ] StateSpace N (s - 1) :=
  Complex.I • BesselPotentialSpace.lineDerivCLM s (EuclideanSpace.single j (1 : ℝ))

@[simp]
theorem momentumOp_apply (N : ℕ) (s : ℝ) (j : Fin N) (ψ : StateSpace N s) :
    momentumOp N s j ψ =
      Complex.I • BesselPotentialSpace.lineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) ψ :=
  rfl

/-- The Laplacian `\Delta = \sum_{j=1}^N \partial_{x_j}^2 : H^s(\mathbb{R}^N, \mathbb{C}) \to
H^{s-1-1}(\mathbb{R}^N, \mathbb{C})`. -/
@[expose] def laplacianOp (N : ℕ) (s : ℝ) : StateSpace N s →L[ℂ] StateSpace N (s - 1 - 1) :=
  ∑ j : Fin N,
    BesselPotentialSpace.lineDerivCLM (s - 1) (EuclideanSpace.single j (1 : ℝ)) ∘L
      BesselPotentialSpace.lineDerivCLM s (EuclideanSpace.single j (1 : ℝ))

/-! ### Multivariate Hermite Functions and Schwartz Lifts -/

/-- The `N`-dimensional Hermite function `h_{n_1,\dots,n_N}(x) = \prod_{j=1}^N h_{n_j}(x_j)`,
where `h_m` is the `m`-th normalized 1D Hermite function `TauCeti.hermiteFunction m`. -/
@[expose] def hermiteMulti (N : ℕ) (n : Fin N → ℕ) (x : Space N) : ℝ :=
  ∏ j : Fin N, TauCeti.hermiteFunction (n j) (x j)

/-- Pointwise formula for the zeroth `N`-dimensional Hermite function
`h_{\vec{0}}(x) = \pi^{-N/4} e^{-|x|^2/2}` (Section 1.1). -/
theorem hermiteMulti_zero_eq (N : ℕ) (x : Space N) :
    hermiteMulti N 0 x = Real.pi ^ (-(N : ℝ) / 4) * Real.exp (-‖x‖ ^ 2 / 2) := by
  rw [hermiteMulti]
  simp only [Pi.zero_apply, TauCeti.hermiteFunction_zero]
  rw [Finset.prod_div_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : Real.sqrt (Real.sqrt Real.pi) = Real.pi ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hpi.le]
    norm_num
  rw [hsqrt, ← Real.rpow_natCast, ← Real.rpow_mul hpi.le, div_eq_mul_inv,
    ← Real.rpow_neg hpi.le, mul_comm, Finset.sum_neg_distrib, ← Finset.sum_div]
  congr 1
  · congr 1; ring
  · congr 1; ring

private def spaceSuccCLE (N : ℕ) : Space (N + 1) ≃L[ℝ] ℝ × Space N :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ (x.ofLp 0, WithLp.toLp 2 (Fin.tail x.ofLp))
      invFun := fun p ↦ WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp)
      map_add' := fun x y ↦ by
        ext <;> simp [Fin.tail]
      map_smul' := fun r x ↦ by
        ext <;> simp [Fin.tail]
      left_inv := fun x ↦ by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp [Fin.tail]
      right_inv := fun p ↦ by
        ext <;> simp [Fin.tail] }

private theorem spaceSuccCLE_apply (N : ℕ) (x : Space (N + 1)) :
    spaceSuccCLE N x = (x.ofLp 0, WithLp.toLp 2 (Fin.tail x.ofLp)) :=
  rfl

/-- Real Schwartz-space representative of `h_{n_1,\dots,n_N}` on `\mathbb{R}^N`, built recursively
via tensor products `SchwartzMap.prodSMul` of 1D `TauCeti.hermiteSchwartzMap`. -/
def hermiteMultiRealSchwartz : (N : ℕ) → (Fin N → ℕ) → 𝓢(Space N, ℝ)
  | 0, _ =>
      (HasCompactSupport.of_compactSpace (fun _ : Space 0 ↦ (1 : ℝ))).toSchwartzMap contDiff_const
  | N + 1, n =>
      SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (spaceSuccCLE N)
        (SchwartzMap.prodSMul (TauCeti.hermiteSchwartzMap (n 0))
          (hermiteMultiRealSchwartz N (Fin.tail n)))

@[simp]
theorem hermiteMultiRealSchwartz_apply :
    ∀ (N : ℕ) (n : Fin N → ℕ) (x : Space N),
      hermiteMultiRealSchwartz N n x = hermiteMulti N n x
  | 0, _, x => by
      simp [hermiteMultiRealSchwartz, hermiteMulti]
  | N + 1, n, x => by
      rw [hermiteMultiRealSchwartz, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
        Function.comp_apply, SchwartzMap.prodSMul_apply, spaceSuccCLE_apply,
        TauCeti.hermiteSchwartzMap_apply, hermiteMultiRealSchwartz_apply N (Fin.tail n)]
      unfold hermiteMulti
      rw [Fin.prod_univ_succ]
      simp [smul_eq_mul, Fin.tail]

/-- Complex Schwartz-space representative of `h_{n_1,\dots,n_N}` on `\mathbb{R}^N`. -/
def hermiteMultiSchwartz (N : ℕ) (n : Fin N → ℕ) : 𝓢(Space N, ℂ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (hermiteMultiRealSchwartz N n)

@[simp]
theorem hermiteMultiSchwartz_apply (N : ℕ) (n : Fin N → ℕ) (x : Space N) :
    hermiteMultiSchwartz N n x = (hermiteMulti N n x : ℂ) := by
  rw [hermiteMultiSchwartz, SchwartzMap.postcompCLM_apply, hermiteMultiRealSchwartz_apply]
  rfl

/-- The `N`-dimensional Hermite function `h_{\vec{n}}` embedded in
`H^s(\mathbb{R}^N, \mathbb{C})`. -/
@[expose] def hermiteMultiSobolev (N : ℕ) (s : ℝ) (n : Fin N → ℕ) : StateSpace N s :=
  SchwartzMap.toBesselPotentialSpaceCLM s 2 (hermiteMultiSchwartz N n)

/-- Pointwise multiplication by the zeroth Hermite function `h_{\vec{0}}` as a bounded linear
operator on `H^s(\mathbb{R}^N, \mathbb{C})`. -/
@[expose] def potentialMulOp (N : ℕ) (s : ℝ) : StateSpace N s →L[ℂ] StateSpace N s :=
  BesselPotentialSpace.smulLeftCLM s (hermiteMultiSchwartz N 0)

/-! ### Electromagnetic Gauge Equivalence (Section 1.1 & Section 2) -/

/-- Directional partial derivative `\partial_{x_j} \psi(x)` along the `j`-th standard basis
vector of `\mathbb{R}^N`. -/
@[expose] def coordDeriv {N : ℕ} (j : Fin N) (ψ : Space N → ℂ) (x : Space N) : ℂ :=
  fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ))

/-- Electromagnetic nonlinear Schrödinger spatial operator (eq. (1.1) / (2.2) for time-independent
magnetic vector potential `A \in \mathbb{R}^N` and scalar electric potential
`E : \mathbb{R}^N \to \mathbb{R}`):
`[-(\mathrm{div} + i A) \circ (\nabla + i A) + E(x) + \kappa |\psi(x)|^{2p}] \psi(x)`. -/
@[expose] def electromagneticOp {N : ℕ} (A : Fin N → ℝ) (E : Space N → ℝ) (κ : ℝ) (p : ℕ)
    (ψ : Space N → ℂ) (x : Space N) : ℂ :=
  -(∑ j : Fin N,
      (coordDeriv j (fun y ↦ coordDeriv j ψ y + Complex.I * (A j : ℂ) * ψ y) x +
        Complex.I * (A j : ℂ) * (coordDeriv j ψ x + Complex.I * (A j : ℂ) * ψ x))) +
    (E x : ℂ) * ψ x + (κ : ℂ) * ((‖ψ x‖ ^ 2) ^ p : ℝ) * ψ x

/-- Bilinearly controlled nonlinear Schrödinger spatial operator (eq. `(NLS)`):
`[-\Delta + u_0 h_{\vec{0}}(x) + \langle u, P \rangle + \kappa |\psi(x)|^{2p}] \psi(x)`
with `P_j = i \partial_{x_j}`. -/
@[expose] def nlsControlOp {N : ℕ} (u₀ : ℝ) (u : Fin N → ℝ) (κ : ℝ) (p : ℕ)
    (ψ : Space N → ℂ) (x : Space N) : ℂ :=
  -(∑ j : Fin N, coordDeriv j (coordDeriv j ψ) x) +
    (u₀ * hermiteMulti N 0 x : ℂ) * ψ x +
    (∑ j : Fin N, (u j : ℂ) * (Complex.I * coordDeriv j ψ x)) +
    (κ : ℂ) * ((‖ψ x‖ ^ 2) ^ p : ℝ) * ψ x

/-- **Electromagnetic gauge identity (Section 1.1 & Section 2, eqs. (2.1)–(2.3)).**
For any `C^2` state `\psi : \mathbb{R}^N \to \mathbb{C}` and control values
`(u_0, u) \in \mathbb{R} \times \mathbb{R}^N`, setting `A = -\frac{1}{2} u` and
`E(x) = u_0 h_{\vec{0}}(x) - \frac{1}{4}|u|^2` transforms the magnetic-electric Schrödinger
operator into `nlsControlOp u₀ u κ p ψ`. -/
theorem electromagneticOp_eq_nlsControlOp {N : ℕ} (u₀ : ℝ) (u : Fin N → ℝ) (κ : ℝ) (p : ℕ)
    {ψ : Space N → ℂ} (hψ : ContDiff ℝ 2 ψ) (x : Space N) :
    electromagneticOp (fun j ↦ -(1 / 2 : ℝ) * u j)
      (fun y ↦ u₀ * hermiteMulti N 0 y - (1 / 4 : ℝ) * ∑ j : Fin N, (u j) ^ 2) κ p ψ x =
      nlsControlOp u₀ u κ p ψ x := by
  have hdiff0 : Differentiable ℝ ψ := hψ.differentiable two_ne_zero
  have hdiff1 : ∀ j : Fin N, Differentiable ℝ (coordDeriv j ψ) := by
    intro j
    have h1 : ContDiff ℝ 1 (fderiv ℝ ψ) :=
      hψ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact (h1.differentiable one_ne_zero).clm_apply (differentiable_const _)
  have hterm : ∀ j : Fin N,
      coordDeriv j (fun y ↦ coordDeriv j ψ y +
        Complex.I * ((-(1 / 2 : ℝ) * u j : ℝ) : ℂ) * ψ y) x +
      Complex.I * ((-(1 / 2 : ℝ) * u j : ℝ) : ℂ) *
        (coordDeriv j ψ x + Complex.I * ((-(1 / 2 : ℝ) * u j : ℝ) : ℂ) * ψ x) =
      coordDeriv j (coordDeriv j ψ) x -
        (u j : ℂ) * (Complex.I * coordDeriv j ψ x) -
        (((1 / 4 : ℝ) * (u j) ^ 2 : ℝ) : ℂ) * ψ x := by
    intro j
    set c : ℂ := Complex.I * ((-(1 / 2 : ℝ) * u j : ℝ) : ℂ)
    have hcd : coordDeriv j (fun y ↦ coordDeriv j ψ y + c * ψ y) x =
        coordDeriv j (coordDeriv j ψ) x + c * coordDeriv j ψ x := by
      have heq : (fun y ↦ coordDeriv j ψ y + c * ψ y) = coordDeriv j ψ + fun y ↦ c * ψ y := rfl
      change (fderiv ℝ (fun y ↦ coordDeriv j ψ y + c * ψ y) x)
        (EuclideanSpace.single j (1 : ℝ)) = _
      rw [heq, fderiv_add (hdiff1 j).differentiableAt (hdiff0.differentiableAt.const_mul c),
        fderiv_const_mul hdiff0.differentiableAt c]
      simp [coordDeriv, smul_eq_mul]
    rw [hcd]
    dsimp only [c]
    push_cast
    linear_combination ((u j : ℂ) ^ 2 * ψ x / 4) * Complex.I_sq
  unfold electromagneticOp nlsControlOp
  simp only [hterm, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul]
  push_cast
  rw [← Finset.mul_sum]
  ring

/-! ### Piecewise Constant Controls and Concatenation (Section 1.1 & Section 6) -/

/-- A time-dependent control signal `(u_0(t), u(t)) \in \mathbb{R} \times \mathbb{R}^N`. -/
abbrev ControlLaw (N : ℕ) := ℝ → ℝ × (Fin N → ℝ)

/-- A control law is piecewise constant on `[0, T]` if there exists a finite ordered partition
`0 = t_0 \le t_1 \le \dots \le t_m = T` such that the control takes a constant value on each
subinterval `[t_k, t_{k+1})` (and `[t_{m-1}, t_m]` on the final piece). -/
@[expose] def IsPiecewiseConstantOn (N : ℕ) (T : ℝ) (ctrl : ControlLaw N) : Prop :=
  ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (val : Fin m → ℝ × (Fin N → ℝ)),
    t 0 = 0 ∧ t (Fin.last m) = T ∧ Monotone t ∧
    ∀ (k : Fin m) {r : ℝ}, t k.castSucc ≤ r →
      (k.1 + 1 = m → r ≤ t k.succ) → (k.1 + 1 < m → r < t k.succ) → ctrl r = val k

/-- Constant control law `(u_0, u)` on all times. -/
@[expose] def constControl (N : ℕ) (u₀ : ℝ) (u : Fin N → ℝ) : ControlLaw N :=
  fun _ ↦ (u₀, u)

@[simp]
theorem constControl_apply (N : ℕ) (u₀ : ℝ) (u : Fin N → ℝ) (t : ℝ) :
    constControl N u₀ u t = (u₀, u) :=
  rfl

/-- Any constant control is piecewise constant on `[0, T]` for `0 ≤ T`. -/
theorem IsPiecewiseConstantOn.const {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u₀ : ℝ) (u : Fin N → ℝ) :
    IsPiecewiseConstantOn N T (constControl N u₀ u) := by
  refine ⟨1, ![0, T], fun _ ↦ (u₀, u), rfl, rfl, ?_, fun _ _ _ _ _ ↦ rfl⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Concatenation `(v * u)(t)` of two control laws `u` on `[0, T₁]` and `v` on `[0, T₂]`,
defined by `u(t)` for `t ≤ T₁` and `v(t - T₁)` for `t > T₁` (Section 6). -/
@[expose] def concatControl (N : ℕ) (T₁ : ℝ) (u v : ControlLaw N) : ControlLaw N :=
  fun t ↦ if t ≤ T₁ then u t else v (t - T₁)

theorem concatControl_def (N : ℕ) (T₁ : ℝ) (u v : ControlLaw N) (t : ℝ) :
    concatControl N T₁ u v t = if t ≤ T₁ then u t else v (t - T₁) :=
  rfl

theorem concatControl_apply_of_le {N : ℕ} {T₁ t : ℝ} (ht : t ≤ T₁) (u v : ControlLaw N) :
    concatControl N T₁ u v t = u t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem concatControl_apply_of_gt {N : ℕ} {T₁ t : ℝ} (ht : T₁ < t) (u v : ControlLaw N) :
    concatControl N T₁ u v t = v (t - T₁) :=
  ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr h)

/-! ### Linear Drift-Momentum Propagators and Control Momentum Integrals -/

/-- Fourier phase symbol `\omega_{a, b}(\xi) = -4\pi^2 a \|\xi\|^2 + 2\pi \sum_j b_j \xi_j`
corresponding to `\exp(i a \Delta - i \langle b, P \rangle)` in Mathlib's Fourier convention. -/
@[expose] def driftTransportSymbol (N : ℕ) (a : ℝ) (b : Fin N → ℝ) : C(Space N, ℝ) :=
  ⟨fun ξ ↦ -(4 * Real.pi ^ 2 * a * ‖ξ‖ ^ 2) + 2 * Real.pi * ∑ j : Fin N, b j * ξ j, by fun_prop⟩

@[simp]
theorem driftTransportSymbol_apply (N : ℕ) (a : ℝ) (b : Fin N → ℝ) (ξ : Space N) :
    driftTransportSymbol N a b ξ =
      -(4 * Real.pi ^ 2 * a * ‖ξ‖ ^ 2) + 2 * Real.pi * ∑ j : Fin N, b j * ξ j :=
  rfl

/-- Unitary propagator `\exp(i a \Delta - i \langle b, P \rangle)` on
`H^s(\mathbb{R}^N, \mathbb{C})`. -/
@[expose] def freePropagator (N : ℕ) (s a : ℝ) (b : Fin N → ℝ) :
    StateSpace N s →L[ℂ] StateSpace N s :=
  BesselPotentialSpace.phasePropagator s (driftTransportSymbol N a b) 1

theorem freePropagator_def (N : ℕ) (s a : ℝ) (b : Fin N → ℝ) :
    freePropagator N s a b =
      BesselPotentialSpace.phasePropagator s (driftTransportSymbol N a b) 1 :=
  rfl

@[simp]
theorem norm_freePropagator_apply (N : ℕ) (s a : ℝ) (b : Fin N → ℝ) (ψ : StateSpace N s) :
    ‖freePropagator N s a b ψ‖ = ‖ψ‖ :=
  BesselPotentialSpace.norm_phasePropagator_apply s (driftTransportSymbol N a b) 1 ψ

@[simp]
theorem freePropagator_zero (N : ℕ) (s : ℝ) :
    freePropagator N s 0 0 = ContinuousLinearMap.id ℂ (StateSpace N s) := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  refine BesselPotentialSpace.injective_toLp (E := Space N) (F := ℂ) (s := s) (p := 2) ?_
  rw [freePropagator, BesselPotentialSpace.toLp_phasePropagator, ContinuousLinearMap.id_apply]
  refine (Lp.fourierTransformₗᵢ (Space N) ℂ).injective (Lp.ext ?_)
  filter_upwards [TauCeti.coeFn_fourier_phasePropagator (F := ℂ)
    (driftTransportSymbol N 0 0) 1 ψ.toLp] with ξ hξ
  change (𝓕 (TauCeti.phasePropagator ℂ (driftTransportSymbol N 0 0) 1 ψ.toLp) :
      Lp ℂ 2 volume) ξ = (𝓕 ψ.toLp : Lp ℂ 2 volume) ξ
  simp [hξ, TauCeti.phaseSymbol_apply]

/-- Integrated momentum control `\int_\tau^t u(r)\,dr \in \mathbb{R}^N`. -/
@[expose] def controlMomentumIntegral (N : ℕ) (ctrl : ControlLaw N) (τ t : ℝ) : Fin N → ℝ :=
  fun j ↦ ∫ r in τ..t, (ctrl r).2 j

theorem controlMomentumIntegral_def (N : ℕ) (ctrl : ControlLaw N) (τ t : ℝ) (j : Fin N) :
    controlMomentumIntegral N ctrl τ t j = ∫ r in τ..t, (ctrl r).2 j :=
  rfl

end Papers.arxiv_2307_15819

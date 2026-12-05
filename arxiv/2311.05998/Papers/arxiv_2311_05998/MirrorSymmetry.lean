module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Alexopoulos, Bryn Davies,
   "Topologically protected modes in dispersive materials: the case of undamped systems",
   arXiv:2311.05998, https://arxiv.org/abs/2311.05998. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05998.Defs

import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Surface Impedance Gluing, Dispersion Monotonicity, and Mirror Symmetry

This module formalizes the analytical foundations of interface modes and mirror-symmetric
Floquet-Bloch eigenmodes for one-dimensional dispersive photonic crystals studied in Alexopoulos
and Davies (`arXiv:2311.05998`):

1. **Interface impedance matching**: A nontrivial piecewise eigenmode across an interface `x₀`
   satisfies continuity of the wavefield and normal flux `ε₁(ω)⁻¹ ∂ₓu` if and only if the left
   and right surface impedances satisfy `Z⁻(ω) + Z⁺(ω) = 0`.
2. **Dispersion relation monotonicity and evenness**: On `[0, π]`, any smooth dispersion curve
   `2 cos κ = f(ω(κ))` has `ω'(κ) ≠ 0` on `(0, π)`, is strictly monotone on `[0, π]`, and attains
   its extrema at `κ = 0` and `κ = π`; wherever `f` is injective, `ω_n(-κ) = ω_n(κ)`.
3. **Mirror symmetry, formal symmetry, and band-edge parity**: When `ε(·, ω)` is mirror-symmetric
   across `[0, 1]`, the parity operator `(𝒫 f)(x) = f(1 - x)` sends `κ`-quasiperiodic Bloch
   eigenmodes to `(-κ)`-quasiperiodic Bloch eigenmodes with the same eigenvalue, commutes with the
   Helmholtz operator at `κ ∈ {0, π, -π}`, forces nondegenerate band-edge eigenmodes to be
   symmetric or anti-symmetric, and exchanges the parity of `u` and `u'`. Integration by parts
   establishes formal symmetry of `ℒ(κ, ω)` on `1`-periodic media, reality of Bloch eigenvalues,
   and eigenvalue matching for `(-κ)`-modes not orthogonal to `𝒫 u`. When `u_n^{[0]}` and
   `u_n^{[π]}` share the same mirror parity, boundary vanishing at `x = 0` follows; opposite
   parities yield explicit smooth non-degenerate counterexamples (`cePermittivity`).

## Main definitions

* `Papers.arxiv_2311_05998.HasInterfaceGluing`
* `Papers.arxiv_2311_05998.ceFluxCoeff`, `Papers.arxiv_2311_05998.cePermittivity`,
  `Papers.arxiv_2311_05998.ceModeZero`, `Papers.arxiv_2311_05998.ceModeZeroDeriv`,
  `Papers.arxiv_2311_05998.ceModePi`, `Papers.arxiv_2311_05998.ceModePiDeriv`

## Main results

* `Papers.arxiv_2311_05998.impedance_gluing_iff`,
  `Papers.arxiv_2311_05998.exists_mem_interface_gluing_iff`
* `Papers.arxiv_2311_05998.dispersion_deriv_eq`,
  `Papers.arxiv_2311_05998.dispersion_deriv_ne_zero`,
  `Papers.arxiv_2311_05998.dispersion_deriv_eq_zero_mem`,
  `Papers.arxiv_2311_05998.dispersion_strictMonotoneOn`,
  `Papers.arxiv_2311_05998.dispersion_extrema_at_endpoints`,
  `Papers.arxiv_2311_05998.dispersion_freq_even`
* `Papers.arxiv_2311_05998.parityOp_isQuasiPeriodic`,
  `Papers.arxiv_2311_05998.isQuasiPeriodic_neg_pi_iff`,
  `Papers.arxiv_2311_05998.isBlochEigenmode_neg_pi_iff`,
  `Papers.arxiv_2311_05998.helmholtzOp_parityOp`,
  `Papers.arxiv_2311_05998.helmholtzOp_comm_parityOp_at_edges`,
  `Papers.arxiv_2311_05998.isBlochEigenmode_parityOp`,
  `Papers.arxiv_2311_05998.isBlochEigenmode_neg_kappa_of_dispersion`,
  `Papers.arxiv_2311_05998.helmholtzOp_formal_symmetry`,
  `Papers.arxiv_2311_05998.isBlochEigenmode_eigenvalue_real`,
  `Papers.arxiv_2311_05998.isBlochEigenmode_neg_kappa_of_mirror_inner`,
  `Papers.arxiv_2311_05998.nonvacuity_isBlochEigenmode_neg_kappa`,
  `Papers.arxiv_2311_05998.isBlochEigenmode_parityOp_at_edges`,
  `Papers.arxiv_2311_05998.bloch_edge_mode_parity_or_antiparity`,
  `Papers.arxiv_2311_05998.deriv_parity_of_mode_parity`,
  `Papers.arxiv_2311_05998.bloch_edge_mode_and_deriv_symmetry`
* `Papers.arxiv_2311_05998.zero_quasiPeriodic_antisym_val_zero`,
  `Papers.arxiv_2311_05998.zero_quasiPeriodic_antisym_deriv_zero`,
  `Papers.arxiv_2311_05998.zero_quasiPeriodic_sym_deriv_zero`,
  `Papers.arxiv_2311_05998.pi_quasiPeriodic_sym_val_zero`,
  `Papers.arxiv_2311_05998.pi_quasiPeriodic_sym_deriv_zero`,
  `Papers.arxiv_2311_05998.pi_quasiPeriodic_antisym_deriv_zero`,
  `Papers.arxiv_2311_05998.edge_boundary_vanishing_of_same_parity`,
  `Papers.arxiv_2311_05998.cePermittivity_sym`,
  `Papers.arxiv_2311_05998.ceModeZero_isBlochEigenmode`,
  `Papers.arxiv_2311_05998.ce_kappa_zero_nondegenerate`,
  `Papers.arxiv_2311_05998.ceModePi_flux_hasDerivAt`,
  `Papers.arxiv_2311_05998.ceModePi_isBlochEigenmode`,
  `Papers.arxiv_2311_05998.ce_kappa_pi_nondegenerate`,
  `Papers.arxiv_2311_05998.counterexample_lemma_u_u_deriv_without_same_parity`,
  `Papers.arxiv_2311_05998.counterexample_lemma_u_u_deriv_nondegenerate`

## References

- `main.tex` (`\label{lemma:impedance}`,
  `\eqref{eq:impedancecondition}`, `\eqref{eq:paritysymmetry}`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2311_05998

/-! ### Surface Impedance Gluing Criterion -/

/-- Continuity of the wavefield and normal flux `(1 / ε₁(ω)) * u'` across an interface `x₀` when
the left mode `(u_A, u_A')` and right mode `(u_B, u_B')` are scaled by `c_A` and `c_B`. -/
def HasInterfaceGluing (ε₁ : ℝ → ℝ) (u_A u_A' u_B u_B' : ℝ → ℝ)
    (x₀ ω c_A c_B : ℝ) : Prop :=
  c_A * ConservationLaw.leftLimit u_A x₀ = c_B * ConservationLaw.rightLimit u_B x₀ ∧
    c_A * ((1 / ε₁ ω) * ConservationLaw.leftLimit u_A' x₀) =
      c_B * ((1 / ε₁ ω) * ConservationLaw.rightLimit u_B' x₀)

/-- Characterization of `HasInterfaceGluing`. -/
@[grind =]
theorem hasInterfaceGluing_iff (ε₁ : ℝ → ℝ) (u_A u_A' u_B u_B' : ℝ → ℝ)
    (x₀ ω c_A c_B : ℝ) :
    HasInterfaceGluing ε₁ u_A u_A' u_B u_B' x₀ ω c_A c_B ↔
      c_A * ConservationLaw.leftLimit u_A x₀ = c_B * ConservationLaw.rightLimit u_B x₀ ∧
        c_A * ((1 / ε₁ ω) * ConservationLaw.leftLimit u_A' x₀) =
          c_B * ((1 / ε₁ ω) * ConservationLaw.rightLimit u_B' x₀) :=
  Iff.rfl

/-- Nontrivial interface gluing holds if and only if the left and right surface impedances satisfy
`Z⁻(ω) + Z⁺(ω) = 0`. -/
theorem impedance_gluing_iff {ε₁ : ℝ → ℝ} {u_A u_A' u_B u_B' : ℝ → ℝ} {x₀ ω : ℝ}
    (hA : (1 / ε₁ ω) * ConservationLaw.leftLimit u_A' x₀ ≠ 0)
    (hB : (1 / ε₁ ω) * ConservationLaw.rightLimit u_B' x₀ ≠ 0) :
    (∃ c_A c_B : ℝ, (c_A ≠ 0 ∨ c_B ≠ 0) ∧
        HasInterfaceGluing ε₁ u_A u_A' u_B u_B' x₀ ω c_A c_B) ↔
      surfaceImpedanceMinus ε₁ u_A u_A' x₀ ω + surfaceImpedancePlus ε₁ u_B u_B' x₀ ω = 0 := by
  rw [surfaceImpedanceMinus_def, surfaceImpedancePlus_def]
  set uL := ConservationLaw.leftLimit u_A x₀
  set fL := (1 / ε₁ ω) * ConservationLaw.leftLimit u_A' x₀
  set uR := ConservationLaw.rightLimit u_B x₀
  set fR := (1 / ε₁ ω) * ConservationLaw.rightLimit u_B' x₀
  constructor
  · rintro ⟨c_A, c_B, hc, hu, hf⟩
    have hu' : c_A * uL = c_B * uR := hu
    have hf' : c_A * fL = c_B * fR := hf
    have hcross : uL * fR = uR * fL := by
      rcases hc with hcA | hcB
      · exact mul_left_cancel₀ hcA (by linear_combination fR * hu' - uR * hf')
      · exact mul_left_cancel₀ hcB (by linear_combination fL * hu' - uL * hf')
    rw [show -(uL / fL) + uR / fR = (uR * fL - uL * fR) / (fL * fR) by field_simp [hA, hB]; ring]
    rw [hcross, sub_self, zero_div]
  · intro hz
    have hdiv : (uR * fL - uL * fR) / (fL * fR) = 0 := by
      rwa [show (uR * fL - uL * fR) / (fL * fR) = -(uL / fL) + uR / fR by
        field_simp [hA, hB]; ring]
    have hcross : uL * fR = uR * fL := by
      linarith [(div_eq_zero_iff.mp hdiv).resolve_right (mul_ne_zero hA hB)]
    exact ⟨fR, fL, Or.inl hB, by rw [mul_comm fR, mul_comm fL]; exact hcross, mul_comm fR fL⟩

/-- Existence of a frequency `ω ∈ A` admitting a nontrivial interface gluing holds if and only
if `Z⁻(ω) + Z⁺(ω) = 0` for some `ω ∈ A`. -/
theorem exists_mem_interface_gluing_iff {A : Set ℝ} {ε₁ : ℝ → ℝ}
    {u_A u_A' u_B u_B' : ℝ → ℝ → ℝ} {x₀ : ℝ}
    (hA : ∀ ω ∈ A, (1 / ε₁ ω) * ConservationLaw.leftLimit (fun x ↦ u_A' x ω) x₀ ≠ 0)
    (hB : ∀ ω ∈ A, (1 / ε₁ ω) * ConservationLaw.rightLimit (fun x ↦ u_B' x ω) x₀ ≠ 0) :
    (∃ ω ∈ A, ∃ c_A c_B : ℝ, (c_A ≠ 0 ∨ c_B ≠ 0) ∧
        HasInterfaceGluing ε₁ (fun x ↦ u_A x ω) (fun x ↦ u_A' x ω)
          (fun x ↦ u_B x ω) (fun x ↦ u_B' x ω) x₀ ω c_A c_B) ↔
      ∃ ω ∈ A,
        freqSurfaceImpedanceMinus ε₁ u_A u_A' x₀ ω +
          freqSurfaceImpedancePlus ε₁ u_B u_B' x₀ ω = 0 := by
  refine exists_congr fun ω ↦ and_congr_right fun hω ↦ ?_
  rw [freqSurfaceImpedanceMinus_def, freqSurfaceImpedancePlus_def]
  exact impedance_gluing_iff (hA ω hω) (hB ω hω)

/-! ### Dispersion Relation Frequency Monotonicity -/

/-- Differentiating the dispersion relation `2 cos κ = f(ω(κ))` on `[0, π]` yields
`-2 sin κ = f'(ω(κ)) ω'(κ)`. -/
theorem dispersion_deriv_eq {f ω ω' f' : ℝ → ℝ}
    (hdisp : ∀ κ ∈ Set.Icc 0 Real.pi, 2 * Real.cos κ = f (ω κ))
    (hω : ∀ κ ∈ Set.Icc 0 Real.pi, HasDerivAt ω (ω' κ) κ)
    (hf : ∀ κ ∈ Set.Icc 0 Real.pi, HasDerivAt f (f' (ω κ)) (ω κ))
    {κ : ℝ} (hκ : κ ∈ Set.Icc 0 Real.pi) :
    -2 * Real.sin κ = f' (ω κ) * ω' κ := by
  have h1 : HasDerivWithinAt (fun x ↦ 2 * Real.cos x) (-2 * Real.sin κ) (Set.Icc 0 Real.pi) κ := by
    have hcos := ((Real.hasDerivAt_cos κ).const_mul 2).hasDerivWithinAt (s := Set.Icc 0 Real.pi)
    convert hcos using 1
    ring
  have h2 : HasDerivWithinAt (fun x ↦ f (ω x)) (f' (ω κ) * ω' κ) (Set.Icc 0 Real.pi) κ :=
    ((hf κ hκ).comp (h₂ := f) κ (hω κ hκ)).hasDerivWithinAt
  have h2' : HasDerivWithinAt (fun x ↦ 2 * Real.cos x) (f' (ω κ) * ω' κ) (Set.Icc 0 Real.pi) κ :=
    h2.congr (fun x hx ↦ hdisp x hx) (hdisp κ hκ)
  have hu := uniqueDiffOn_Icc Real.pi_pos κ hκ
  exact (h1.derivWithin hu).symm.trans (h2'.derivWithin hu)

/-- Along a smooth dispersion curve `2 cos κ = f(ω(κ))`, `ω'(κ) ≠ 0` throughout `(0, π)`. -/
theorem dispersion_deriv_ne_zero {f ω ω' f' : ℝ → ℝ}
    (hdisp : ∀ κ ∈ Set.Icc 0 Real.pi, 2 * Real.cos κ = f (ω κ))
    (hω : ∀ κ ∈ Set.Icc 0 Real.pi, HasDerivAt ω (ω' κ) κ)
    (hf : ∀ κ ∈ Set.Icc 0 Real.pi, HasDerivAt f (f' (ω κ)) (ω κ))
    {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 Real.pi) :
    ω' κ ≠ 0 := by
  have heq := dispersion_deriv_eq hdisp hω hf (Set.Ioo_subset_Icc_self hκ)
  have hsin : 0 < Real.sin κ := Real.sin_pos_of_mem_Ioo hκ
  intro hzero
  rw [hzero, mul_zero] at heq
  linarith

/-- Any critical point of `ω` in `[0, π]` along `2 cos κ = f(ω(κ))` lies at `κ = 0` or `κ = π`. -/
theorem dispersion_deriv_eq_zero_mem {f ω ω' f' : ℝ → ℝ}
    (hdisp : ∀ κ ∈ Set.Icc 0 Real.pi, 2 * Real.cos κ = f (ω κ))
    (hω : ∀ κ ∈ Set.Icc 0 Real.pi, HasDerivAt ω (ω' κ) κ)
    (hf : ∀ κ ∈ Set.Icc 0 Real.pi, HasDerivAt f (f' (ω κ)) (ω κ))
    {κ : ℝ} (hκ : κ ∈ Set.Icc 0 Real.pi) (hzero : ω' κ = 0) :
    κ = 0 ∨ κ = Real.pi := by
  by_contra hnot
  push Not at hnot
  have hmem : κ ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_of_le_of_ne hκ.1 (Ne.symm hnot.1), lt_of_le_of_ne hκ.2 hnot.2⟩
  exact dispersion_deriv_ne_zero hdisp hω hf hmem hzero

/-- Every smooth dispersion branch `2 cos κ = f(ω(κ))` is either strictly increasing or strictly
decreasing on the reduced Brillouin zone `[0, π]`. -/
theorem dispersion_strictMonotoneOn {f ω ω' f' : ℝ → ℝ}
    (hdisp : ∀ κ ∈ Set.Icc 0 Real.pi, 2 * Real.cos κ = f (ω κ))
    (hω : ∀ κ ∈ Set.Icc 0 Real.pi, HasDerivAt ω (ω' κ) κ)
    (hf : ∀ κ ∈ Set.Icc 0 Real.pi, HasDerivAt f (f' (ω κ)) (ω κ)) :
    StrictMonoOn ω (Set.Icc 0 Real.pi) ∨ StrictAntiOn ω (Set.Icc 0 Real.pi) := by
  have hcont : ContinuousOn ω (Set.Icc 0 Real.pi) :=
    fun κ hκ ↦ (hω κ hκ).continuousAt.continuousWithinAt
  have hsign := hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne
    (convex_Ioo 0 Real.pi)
    (fun κ hκ ↦ (hω κ (Set.Ioo_subset_Icc_self hκ)).hasDerivWithinAt)
    (fun κ hκ ↦ dispersion_deriv_ne_zero hdisp hω hf hκ)
  rcases hsign with hneg | hpos
  · right
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) hcont fun κ hκ ↦ ?_
    rw [interior_Icc] at hκ
    rw [(hω κ (Set.Ioo_subset_Icc_self hκ)).deriv]
    exact hneg κ hκ
  · left
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) hcont fun κ hκ ↦ ?_
    rw [interior_Icc] at hκ
    rw [(hω κ (Set.Ioo_subset_Icc_self hκ)).deriv]
    exact hpos κ hκ

/-- A smooth dispersion branch `2 cos κ = f(ω(κ))` attains its minimum and maximum on `[0, π]` at
the endpoints `κ = 0` and `κ = π`. -/
theorem dispersion_extrema_at_endpoints {f ω ω' f' : ℝ → ℝ}
    (hdisp : ∀ κ ∈ Set.Icc 0 Real.pi, 2 * Real.cos κ = f (ω κ))
    (hω : ∀ κ ∈ Set.Icc 0 Real.pi, HasDerivAt ω (ω' κ) κ)
    (hf : ∀ κ ∈ Set.Icc 0 Real.pi, HasDerivAt f (f' (ω κ)) (ω κ))
    {κ : ℝ} (hκ : κ ∈ Set.Icc 0 Real.pi) :
    min (ω 0) (ω Real.pi) ≤ ω κ ∧ ω κ ≤ max (ω 0) (ω Real.pi) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := left_mem_Icc.mpr Real.pi_pos.le
  have hpi : Real.pi ∈ Set.Icc 0 Real.pi := right_mem_Icc.mpr Real.pi_pos.le
  rcases dispersion_strictMonotoneOn hdisp hω hf with hmono | hanti
  · exact ⟨le_trans (min_le_left _ _) (hmono.monotoneOn h0 hκ hκ.1),
      le_trans (hmono.monotoneOn hκ hpi hκ.2) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (hanti.antitoneOn hκ hpi hκ.2),
      le_trans (hanti.antitoneOn h0 hκ hκ.1) (le_max_left _ _)⟩

/-- Along a dispersion relation `2 cos κ = f(ω_n(κ))` where `f` is injective on a set `J`
containing `ω_n(κ)` and `ω_n(-κ)`, the band frequency is even: `ω_n(-κ) = ω_n(κ)`. -/
theorem dispersion_freq_even {f ω_n : ℝ → ℝ} {J : Set ℝ} {κ : ℝ}
    (hdisp_pos : 2 * Real.cos κ = f (ω_n κ))
    (hdisp_neg : 2 * Real.cos (-κ) = f (ω_n (-κ)))
    (hinj : Set.InjOn f J) (hmem_pos : ω_n κ ∈ J) (hmem_neg : ω_n (-κ) ∈ J) :
    ω_n (-κ) = ω_n κ := by
  apply hinj hmem_neg hmem_pos
  rw [← hdisp_neg, ← hdisp_pos, Real.cos_neg]

/-! ### Mirror Symmetry, Parity Intertwining, and Band-Edge Modes -/

/-- Applying parity reflection `(𝒫 u)(x) = u(1 - x)` sends `κ`-quasiperiodic states `(u, u')`
to `(-κ)`-quasiperiodic states `(𝒫 u, -𝒫 u')`. -/
theorem parityOp_isQuasiPeriodic {κ : ℝ} {u u' : ℝ → ℂ} (hu : IsQuasiPeriodic κ u u') :
    IsQuasiPeriodic (-κ) (parityOp u) (fun x ↦ -parityOp u' x) := by
  rw [isQuasiPeriodic_def] at hu ⊢
  intro x
  have hshift : 1 - x = -x + 1 := by ring
  have hsub : 1 - (x + 1) = -x := by ring
  obtain ⟨hu1, hu2⟩ := hu (-x)
  have hexp : Complex.exp (Complex.I * ↑(-κ)) * Complex.exp (Complex.I * ↑κ) = 1 := by
    rw [← Complex.exp_add]
    have hzero : Complex.I * ↑(-κ) + Complex.I * ↑κ = 0 := by
      push_cast
      ring
    rw [hzero, Complex.exp_zero]
  constructor
  · simp only [parityOp_apply, hsub, hshift]
    rw [hu1, ← mul_assoc, hexp, one_mul]
  · simp only [parityOp_apply, hsub, hshift]
    rw [hu2]
    calc
      -u' (-x) = -(1 * u' (-x)) := by ring
      _ = -(Complex.exp (Complex.I * ↑(-κ)) * Complex.exp (Complex.I * ↑κ) * u' (-x)) := by
        rw [hexp]
      _ = Complex.exp (Complex.I * ↑(-κ)) * -(Complex.exp (Complex.I * ↑κ) * u' (-x)) := by ring

/-- `(-π)`-quasiperiodicity is equivalent to `π`-quasiperiodicity since
`e^{-iπ} = e^{iπ} = -1`. -/
theorem isQuasiPeriodic_neg_pi_iff (u u' : ℝ → ℂ) :
    IsQuasiPeriodic (-Real.pi) u u' ↔ IsQuasiPeriodic Real.pi u u' := by
  have hexp : Complex.exp (Complex.I * ↑(-Real.pi)) = Complex.exp (Complex.I * ↑Real.pi) := by
    have h1 : Complex.I * ↑(-Real.pi) = -(Real.pi * Complex.I) := by
      push_cast
      ring
    have h2 : Complex.I * ↑Real.pi = Real.pi * Complex.I := mul_comm _ _
    rw [h1, h2, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  simp only [isQuasiPeriodic_def, hexp]

/-- `(-π)`-quasiperiodic Bloch eigenmodes coincide with `π`-quasiperiodic Bloch eigenmodes. -/
theorem isBlochEigenmode_neg_pi_iff (μ₀ ω : ℝ) (ε : ℝ → ℝ → ℝ) (lam : ℂ) (u u' : ℝ → ℂ) :
    IsBlochEigenmode μ₀ ε (-Real.pi) ω lam u u' ↔
      IsBlochEigenmode μ₀ ε Real.pi ω lam u u' := by
  rw [isBlochEigenmode_def, isBlochEigenmode_def, isQuasiPeriodic_neg_pi_iff]

private theorem hasDerivAt_neg_parityOp_flux {ω : ℝ} {ε : ℝ → ℝ → ℝ}
    (hε : IsSymmetricCellFn (fun y ↦ ε y ω)) {u' : ℝ → ℂ} {x : ℝ}
    (hdiff : DifferentiableAt ℝ (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y) (1 - x)) :
    HasDerivAt (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * -parityOp u' y)
      (deriv (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y) (1 - x)) x := by
  rw [isSymmetricCellFn_iff] at hε
  set g : ℝ → ℂ := fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y
  have hfun : (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * -parityOp u' y) = fun y ↦ -g (1 - y) := by
    ext y
    simp only [g, parityOp_apply, hε y]
    ring
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1 : ℝ) x :=
    ((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hcomp : HasDerivAt (fun y ↦ -g (1 - y)) (deriv g (1 - x)) x := by
    have h := (hdiff.hasDerivAt.scomp x hlin).neg
    have hval : -((-1 : ℝ) • deriv g (1 - x)) = deriv g (1 - x) := by
      rw [neg_smul, one_smul, neg_neg]
    rw [hval] at h
    exact h
  rwa [hfun]

/-- Under mirror symmetry `ε(1 - y, ω) = ε(y, ω)`, the Helmholtz operator intertwines parity
reflection via `ℒ(ω)(-𝒫 u')(x) = (𝒫 (ℒ(ω) u'))(x)`. -/
theorem helmholtzOp_parityOp {μ₀ ω : ℝ} {ε : ℝ → ℝ → ℝ}
    (hε : IsSymmetricCellFn (fun y ↦ ε y ω)) {u' : ℝ → ℂ} {x : ℝ}
    (hdiff : DifferentiableAt ℝ (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y) (1 - x)) :
    helmholtzOp μ₀ ε ω (fun y ↦ -parityOp u' y) x =
      parityOp (helmholtzOp μ₀ ε ω u') x := by
  rw [helmholtzOp_apply, parityOp_apply, helmholtzOp_apply,
    (hasDerivAt_neg_parityOp_flux hε hdiff).deriv]

/-- At the band edges `κ ∈ {0, π, -π}`, parity preserves `κ`-quasiperiodicity and commutes with
the mirror-symmetric Helmholtz differential operator. -/
theorem helmholtzOp_comm_parityOp_at_edges {μ₀ ω : ℝ} {ε : ℝ → ℝ → ℝ}
    (hε : IsSymmetricCellFn (fun y ↦ ε y ω)) {κ : ℝ}
    (hκ : κ ∈ ({0, Real.pi, -Real.pi} : Set ℝ)) {u u' : ℝ → ℂ}
    (hdiff : ∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y) x) :
    (IsQuasiPeriodic κ u u' → IsQuasiPeriodic κ (parityOp u) (fun x ↦ -parityOp u' x)) ∧
      ∀ x : ℝ,
        helmholtzOp μ₀ ε ω (fun y ↦ -parityOp u' y) x =
          parityOp (helmholtzOp μ₀ ε ω u') x := by
  refine ⟨fun hqp ↦ ?_, fun x ↦ helmholtzOp_parityOp hε (hdiff (1 - x))⟩
  have hqp_neg := parityOp_isQuasiPeriodic hqp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hκ
  rcases hκ with rfl | rfl | rfl
  · rw [neg_zero] at hqp_neg; exact hqp_neg
  · exact (isQuasiPeriodic_neg_pi_iff _ _).mp hqp_neg
  · rw [neg_neg] at hqp_neg
    exact (isQuasiPeriodic_neg_pi_iff _ _).mpr hqp_neg

/-- Under mirror symmetry `ε(1 - y, ω) = ε(y, ω)`, reflecting a `κ`-quasiperiodic Bloch eigenmode
`(u, u')` gives a `(-κ)`-quasiperiodic Bloch eigenmode `(𝒫 u, -𝒫 u')` with the same eigenvalue. -/
theorem isBlochEigenmode_parityOp {μ₀ κ ω : ℝ} {ε : ℝ → ℝ → ℝ} {lam : ℂ} {u u' : ℝ → ℂ}
    (hε : IsSymmetricCellFn (fun y ↦ ε y ω))
    (hu : IsBlochEigenmode μ₀ ε κ ω lam u u') :
    IsBlochEigenmode μ₀ ε (-κ) ω lam (parityOp u) (fun y ↦ -parityOp u' y) := by
  rw [isBlochEigenmode_def] at hu ⊢
  obtain ⟨hμ₀, hεne, ⟨x₀, hx₀⟩, hderiv, hdiff, hqp, heig⟩ := hu
  refine ⟨hμ₀, hεne, ⟨1 - x₀, ?_⟩, fun x ↦ ?_,
    fun x ↦ (hasDerivAt_neg_parityOp_flux hε (hdiff (1 - x))).differentiableAt,
    parityOp_isQuasiPeriodic hqp, fun x ↦ ?_⟩
  · rw [parityOp_apply, sub_sub_cancel]; exact hx₀
  · have hlin : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1 : ℝ) x :=
      ((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hcomp := (hderiv (1 - x)).scomp x hlin
    rw [parityOp_def, parityOp_apply]
    exact hcomp.congr_deriv (by rw [neg_smul, one_smul])
  · rw [helmholtzOp_parityOp hε (hdiff (1 - x))]
    simp only [parityOp_apply, heig (1 - x)]

/-- From the dispersion relation `2 cos κ = f(ω_n(κ))` (with `f` injective on a set `J`
containing `ω_n(κ)` and `ω_n(-κ)`), an eigenmode `(u_neg, u_neg')` of `ℒ(-κ, ω)` with eigenvalue
`(ω_n(-κ))²` satisfies `ω_n(-κ) = ω_n(κ)` and is an eigenmode of `ℒ(-κ, ω)` with eigenvalue
`(ω_n(κ))²`. -/
theorem isBlochEigenmode_neg_kappa_of_dispersion {μ₀ κ ω : ℝ} {ε : ℝ → ℝ → ℝ}
    {f ω_n : ℝ → ℝ} {J : Set ℝ} {u_neg u_neg' : ℝ → ℂ}
    (hdisp_pos : 2 * Real.cos κ = f (ω_n κ))
    (hdisp_neg : 2 * Real.cos (-κ) = f (ω_n (-κ)))
    (hinj : Set.InjOn f J) (hmem_pos : ω_n κ ∈ J) (hmem_neg : ω_n (-κ) ∈ J)
    (hu_neg : IsBlochEigenmode μ₀ ε (-κ) ω ((ω_n (-κ) : ℂ) ^ 2) u_neg u_neg') :
    ω_n (-κ) = ω_n κ ∧
      IsBlochEigenmode μ₀ ε (-κ) ω ((ω_n κ : ℂ) ^ 2) u_neg u_neg' := by
  have heven : ω_n (-κ) = ω_n κ :=
    dispersion_freq_even hdisp_pos hdisp_neg hinj hmem_pos hmem_neg
  exact ⟨heven, heven ▸ hu_neg⟩

private theorem hasDerivAt_conj_comp {f : ℝ → ℂ} {a : ℂ} {x : ℝ} (hf : HasDerivAt f a x) :
    HasDerivAt (fun y ↦ starRingEnd ℂ (f y)) (starRingEnd ℂ a) x :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hf

private theorem hasDerivAt_flux_of_eigenmode {μ₀ κ ω : ℝ} {ε : ℝ → ℝ → ℝ} {lam : ℂ}
    {u u' : ℝ → ℂ} (hu : IsBlochEigenmode μ₀ ε κ ω lam u u') (x : ℝ) :
    HasDerivAt (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y) (-(μ₀ : ℂ) * lam * u x) x := by
  obtain ⟨hμ₀, _, _, _, hdiff, _, heig⟩ := (isBlochEigenmode_def _ _ _ _ _ _ _).mp hu
  have hμ₀C : (μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₀
  have h := heig x; rw [helmholtzOp_apply] at h
  have hd : deriv (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y) x = -(μ₀ : ℂ) * lam * u x := by
    have hmul := congrArg ((μ₀ : ℂ) * ·) h
    have hcan : (μ₀ : ℂ) * (-(1 / (μ₀ : ℂ)) * deriv (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y) x) =
        -deriv (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y) x := by field_simp [hμ₀C]
    linear_combination -(hcan.symm.trans hmul)
  exact hd ▸ (hdiff x).hasDerivAt

private theorem periodic_int_shift {α : Type*} {g : ℝ → α} (hper : ∀ x : ℝ, g (x + 1) = g x) :
    ∀ (n : ℤ) (y : ℝ), g (y + n) = g y := fun n y ↦ by
  induction n using Int.induction_on with
  | zero => simp only [Int.cast_zero, add_zero]
  | succ k ih =>
    rw [show y + (((k : ℤ) + 1 : ℤ) : ℝ) = (y + ((k : ℤ) : ℝ)) + 1 by push_cast; ring, hper, ih]
  | pred k ih =>
    have hstep := hper (y + ((-k - 1 : ℤ) : ℝ))
    rw [show (y + ((-k - 1 : ℤ) : ℝ)) + 1 = y + ((-k : ℤ) : ℝ) by push_cast; ring] at hstep
    exact hstep.symm.trans (by push_cast at ih ⊢; exact ih)

/-- Formal symmetry (Lagrange–Green identity) of the `1`-periodic Helmholtz operator on
`κ`-quasiperiodic Bloch eigenmodes: boundary terms at `x = 0` and `x = 1` cancel because
`e^{iκ} · conj(e^{iκ}) = 1`, yielding `(λ₁ - conj(λ₂)) ∫₀¹ u₁(x) conj(u₂(x)) dx = 0`. -/
theorem helmholtzOp_formal_symmetry {μ₀ κ ω : ℝ} {ε : ℝ → ℝ → ℝ} {lam₁ lam₂ : ℂ}
    {u₁ u₁' u₂ u₂' : ℝ → ℂ}
    (hε_per : ∀ x : ℝ, ε (x + 1) ω = ε x ω)
    (hu₁ : IsBlochEigenmode μ₀ ε κ ω lam₁ u₁ u₁')
    (hu₂ : IsBlochEigenmode μ₀ ε κ ω lam₂ u₂ u₂') :
    (lam₁ - starRingEnd ℂ lam₂) * ∫ x in (0 : ℝ)..1, u₁ x * starRingEnd ℂ (u₂ x) = 0 := by
  have hF₁d := hasDerivAt_flux_of_eigenmode hu₁
  have hF₂d := hasDerivAt_flux_of_eigenmode hu₂
  obtain ⟨hμ₀, _, _, hd₁, _, hqp₁, _⟩ := (isBlochEigenmode_def _ _ _ _ _ _ _).mp hu₁
  obtain ⟨_, _, _, hd₂, _, hqp₂, _⟩ := (isBlochEigenmode_def _ _ _ _ _ _ _).mp hu₂
  have hμ₀C : (μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₀
  let F₁ : ℝ → ℂ := fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u₁' y
  let F₂ : ℝ → ℂ := fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u₂' y
  let B : ℝ → ℂ := fun y ↦ F₁ y * starRingEnd ℂ (u₂ y) - u₁ y * starRingEnd ℂ (F₂ y)
  have hBd : ∀ x : ℝ, HasDerivAt B
      (-(μ₀ : ℂ) * (lam₁ - starRingEnd ℂ lam₂) * (u₁ x * starRingEnd ℂ (u₂ x))) x := fun x ↦ by
    convert ((hF₁d x).mul (hasDerivAt_conj_comp (hd₂ x))).sub
      ((hd₁ x).mul (hasDerivAt_conj_comp (hF₂d x))) using 1
    simp only [map_mul, map_neg, Complex.conj_ofReal]; ring
  have hexp_conj :
      Complex.exp (Complex.I * κ) * starRingEnd ℂ (Complex.exp (Complex.I * κ)) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add,
      show Complex.I * (κ : ℂ) + -Complex.I * (κ : ℂ) = 0 by ring, Complex.exp_zero]
  have hB_eq : B 1 = B 0 := by
    have hε01 : ε 1 ω = ε 0 ω := by have h := hε_per 0; rw [zero_add] at h; exact h
    obtain ⟨hu₁1, hu₁'1⟩ := (isQuasiPeriodic_def _ _ _).mp hqp₁ 0
    obtain ⟨hu₂1, hu₂'1⟩ := (isQuasiPeriodic_def _ _ _).mp hqp₂ 0
    simp only [zero_add] at hu₁1 hu₁'1 hu₂1 hu₂'1
    simp only [B, F₁, F₂, hε01, hu₁1, hu₁'1, hu₂1, hu₂'1, map_mul, Complex.conj_ofReal]
    linear_combination (((1 / ε 0 ω : ℝ) : ℂ) * u₁' 0 * starRingEnd ℂ (u₂ 0) -
      u₁ 0 * (((1 / ε 0 ω : ℝ) : ℂ) * starRingEnd ℂ (u₂' 0))) * hexp_conj
  have hcont_int : Continuous (fun x ↦ u₁ x * starRingEnd ℂ (u₂ x)) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hd₁ x).continuousAt).mul
      (Complex.continuous_conj.comp
        (continuous_iff_continuousAt.mpr fun x ↦ (hd₂ x).continuousAt))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hBd x)
    ((hcont_int.const_mul (-(μ₀ : ℂ) * (lam₁ - starRingEnd ℂ lam₂))).intervalIntegrable 0 1)
  rw [hB_eq, sub_self, intervalIntegral.integral_const_mul, mul_assoc] at hftc
  exact (mul_eq_zero.mp hftc).resolve_left (neg_ne_zero.mpr hμ₀C)

/-- Every Bloch eigenmode of a `1`-periodic real permittivity has real eigenvalue
`conj(λ) = λ`. -/
theorem isBlochEigenmode_eigenvalue_real {μ₀ κ ω : ℝ} {ε : ℝ → ℝ → ℝ} {lam : ℂ}
    {u u' : ℝ → ℂ}
    (hε_per : ∀ x : ℝ, ε (x + 1) ω = ε x ω)
    (hu : IsBlochEigenmode μ₀ ε κ ω lam u u') :
    starRingEnd ℂ lam = lam := by
  have hsym := helmholtzOp_formal_symmetry hε_per hu hu
  obtain ⟨_, _, ⟨x₀, hx₀⟩, hd, _, hqp, _⟩ := (isBlochEigenmode_def _ _ _ _ _ _ _).mp hu
  have hnorm_per : ∀ x : ℝ, ‖u (x + 1)‖ = ‖u x‖ := fun x ↦ by
    rw [((isQuasiPeriodic_def _ _ _).mp hqp x).1, norm_mul,
      show Complex.I * (κ : ℂ) = (κ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  let y₀ : ℝ := x₀ - (⌊x₀⌋ : ℝ)
  have hy₀ : y₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x₀),
      le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x₀))⟩
  have hy₀_pos : 0 < ‖u y₀‖ ^ 2 := by
    have hnorm_eq : ‖u y₀‖ = ‖u x₀‖ := by
      have h := (periodic_int_shift (g := fun x ↦ ‖u x‖) hnorm_per ⌊x₀⌋ y₀).symm
      dsimp only [y₀] at h; rw [sub_add_cancel] at h; exact h
    rw [hnorm_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  have hcont : Continuous (fun x ↦ ‖u x‖ ^ 2) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt).norm.pow 2
  have hint_pos : 0 < ∫ x in (0 : ℝ)..1, ‖u x‖ ^ 2 :=
    intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
      (fun x _ ↦ sq_nonneg _) ⟨y₀, hy₀, hy₀_pos⟩
  have hint_eq :
      ∫ x in (0 : ℝ)..1, u x * starRingEnd ℂ (u x) = ((∫ x in (0 : ℝ)..1, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    congr 1; ext x; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hint_eq] at hsym
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hsym).resolve_right
    (Complex.ofReal_ne_zero.mpr hint_pos.ne'))).symm

/-- Under mirror symmetry `ε(1 - y, ω) = ε(y, ω)` and `1`-periodicity of `ε(·, ω)`, if
`(u, u')` is a `κ`-quasiperiodic Bloch eigenmode with eigenvalue `lam` and `(u_neg, u_neg')` is a
`(-κ)`-quasiperiodic Bloch eigenmode with eigenvalue `lam_neg` that is not `L²(0, 1)`-orthogonal
to `𝒫 u`, then `lam_neg = lam` and `(u_neg, u_neg')` is a `(-κ)`-quasiperiodic Bloch eigenmode
with eigenvalue `lam`. -/
theorem isBlochEigenmode_neg_kappa_of_mirror_inner {μ₀ κ ω : ℝ} {ε : ℝ → ℝ → ℝ}
    {lam lam_neg : ℂ} {u u' u_neg u_neg' : ℝ → ℂ}
    (hε : IsSymmetricCellFn (fun y ↦ ε y ω))
    (hε_per : ∀ x : ℝ, ε (x + 1) ω = ε x ω)
    (hu : IsBlochEigenmode μ₀ ε κ ω lam u u')
    (hu_neg : IsBlochEigenmode μ₀ ε (-κ) ω lam_neg u_neg u_neg')
    (hinner : ∫ x in (0 : ℝ)..1, u_neg x * starRingEnd ℂ (parityOp u x) ≠ 0) :
    lam_neg = lam ∧ IsBlochEigenmode μ₀ ε (-κ) ω lam u_neg u_neg' := by
  have hsym := helmholtzOp_formal_symmetry hε_per hu_neg (isBlochEigenmode_parityOp hε hu)
  rw [isBlochEigenmode_eigenvalue_real hε_per hu] at hsym
  have hlam : lam_neg = lam := sub_eq_zero.mp ((mul_eq_zero.mp hsym).resolve_right hinner)
  exact ⟨hlam, hlam ▸ hu_neg⟩

/-- Unconditional non-vacuity witness instantiating both `isBlochEigenmode_neg_kappa_of_dispersion`
and `isBlochEigenmode_neg_kappa_of_mirror_inner` on the homogeneous cell `μ₀ = 1`, `ε ≡ 1` at
`κ = π / 3` with plane-wave eigenmodes `u(x) = e^{i(π/3)x}` and `u_neg(x) = e^{-i(π/3)x}`. -/
theorem nonvacuity_isBlochEigenmode_neg_kappa :
    let ε : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let κ : ℝ := Real.pi / 3
    let u : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (κ : ℂ) * x)
    let u' : ℝ → ℂ := fun x ↦ Complex.I * (κ : ℂ) * Complex.exp (Complex.I * (κ : ℂ) * x)
    let u_neg : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (κ : ℂ) * x)
    let u_neg' : ℝ → ℂ := fun x ↦ -Complex.I * (κ : ℂ) * Complex.exp (-Complex.I * (κ : ℂ) * x)
    let f : ℝ → ℝ := fun w ↦ 2 * Real.cos w
    let ω_n : ℝ → ℝ := fun k ↦ |k|
    (2 * Real.cos κ = f (ω_n κ) ∧ IsBlochEigenmode 1 ε κ κ ((κ : ℂ) ^ 2) u u') ∧
      (ω_n (-κ) = ω_n κ ∧ IsBlochEigenmode 1 ε (-κ) κ ((ω_n κ : ℂ) ^ 2) u_neg u_neg') ∧
      (((κ : ℂ) ^ 2) = ((κ : ℂ) ^ 2) ∧
        IsBlochEigenmode 1 ε (-κ) κ ((κ : ℂ) ^ 2) u_neg u_neg') := by
  intro ε κ u u' u_neg u_neg' f ω_n
  have hκ_pos : 0 < κ := by positivity
  have hκ_mem : κ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hκ_pos.le, by dsimp [κ]; linarith [Real.pi_pos]⟩
  have hmode : ∀ c : ℝ,
      IsBlochEigenmode 1 ε c κ ((c : ℂ) ^ 2)
        (fun x ↦ Complex.exp (Complex.I * (c : ℂ) * x))
        (fun x ↦ Complex.I * (c : ℂ) * Complex.exp (Complex.I * (c : ℂ) * x)) := fun c ↦ by
    have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * y))
        (Complex.I * (c : ℂ) * Complex.exp (Complex.I * (c : ℂ) * x)) x := fun x ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * (c : ℂ) * (y : ℂ))
          (Complex.I * (c : ℂ)) x :=
        ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (c : ℂ))).congr_deriv
          (by rw [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one])
      exact ((Complex.hasDerivAt_exp (Complex.I * (c : ℂ) * (x : ℂ))).scomp x hlin).congr_deriv
        (by rw [smul_eq_mul])
    have hfd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ ((1 / ε y κ : ℝ) : ℂ) *
        (Complex.I * (c : ℂ) * Complex.exp (Complex.I * (c : ℂ) * y)))
        (-(c : ℂ) ^ 2 * Complex.exp (Complex.I * (c : ℂ) * x)) x := fun x ↦ by
      rw [show (fun y : ℝ ↦ ((1 / ε y κ : ℝ) : ℂ) * (Complex.I * (c : ℂ) *
        Complex.exp (Complex.I * (c : ℂ) * y))) =
        fun y : ℝ ↦ Complex.I * (c : ℂ) * Complex.exp (Complex.I * (c : ℂ) * y) from
          funext fun y ↦ by dsimp only [ε]; rw [one_div_one, Complex.ofReal_one, one_mul]]
      exact ((hd x).const_mul (Complex.I * (c : ℂ))).congr_deriv (by
        rw [show Complex.I * (c : ℂ) * (Complex.I * (c : ℂ) *
          Complex.exp (Complex.I * (c : ℂ) * x)) =
          (Complex.I * Complex.I) * (c : ℂ) ^ 2 * Complex.exp (Complex.I * (c : ℂ) * x) by ring,
          Complex.I_mul_I]
        ring)
    rw [isBlochEigenmode_def]
    refine ⟨one_ne_zero, fun _ ↦ one_ne_zero, ⟨0, Complex.exp_ne_zero _⟩, hd,
      fun x ↦ (hfd x).differentiableAt, (isQuasiPeriodic_def _ _ _).mpr fun x ↦ ?_,
      fun x ↦ by rw [helmholtzOp_apply, (hfd x).deriv, Complex.ofReal_one, one_div_one]; ring⟩
    have hexp : Complex.exp (Complex.I * (c : ℂ) * ((x + 1 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (c : ℂ)) * Complex.exp (Complex.I * (c : ℂ) * x) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    exact ⟨hexp, by rw [hexp]; ring⟩
  have hu : IsBlochEigenmode 1 ε κ κ ((κ : ℂ) ^ 2) u u' := hmode κ
  have hu_neg : IsBlochEigenmode 1 ε (-κ) κ ((κ : ℂ) ^ 2) u_neg u_neg' := by
    have h := hmode (-κ)
    rwa [show (fun x : ℝ ↦ Complex.exp (Complex.I * ((-κ : ℝ) : ℂ) * x)) = u_neg from
        funext fun x ↦ by simp only [u_neg, Complex.ofReal_neg]; congr 1; ring,
      show (fun x : ℝ ↦ Complex.I * ((-κ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-κ : ℝ) : ℂ) * x)) = u_neg' from
        funext fun x ↦ by
          simp only [u_neg', Complex.ofReal_neg]
          rw [show Complex.I * -(κ : ℂ) * (x : ℂ) = -Complex.I * (κ : ℂ) * (x : ℂ) by ring]; ring,
      show (((-κ : ℝ) : ℂ) ^ 2) = (κ : ℂ) ^ 2 by push_cast; ring] at h
  have hdisp_res := isBlochEigenmode_neg_kappa_of_dispersion (μ₀ := 1) (κ := κ) (ω := κ)
    (ε := ε) (f := f) (ω_n := ω_n) (J := Set.Icc (0 : ℝ) Real.pi)
    (u_neg := u_neg) (u_neg' := u_neg')
    (by simp only [f, ω_n, Real.cos_abs]) (by simp only [f, ω_n, Real.cos_abs])
    (fun a ha b hb hab ↦ Real.strictAntiOn_cos.injOn ha hb (by dsimp [f] at hab; linarith))
    (by dsimp [ω_n]; rw [abs_of_pos hκ_pos]; exact hκ_mem)
    (by dsimp [ω_n]; rw [abs_neg, abs_of_pos hκ_pos]; exact hκ_mem)
    (by dsimp [ω_n]; rw [abs_neg, abs_of_pos hκ_pos]; exact hu_neg)
  have hinner : ∫ x in (0 : ℝ)..1, u_neg x * starRingEnd ℂ (parityOp u x) ≠ 0 := by
    rw [show (fun x : ℝ ↦ u_neg x * starRingEnd ℂ (parityOp u x)) =
      fun _ ↦ Complex.exp (-Complex.I * (κ : ℂ)) from funext fun x ↦ by
        simp only [u_neg, u, parityOp_apply, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.conj_ofReal, ← Complex.exp_add]; congr 1; push_cast; ring]
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
    exact Complex.exp_ne_zero _
  exact ⟨⟨by simp only [f, ω_n, Real.cos_abs], hu⟩, hdisp_res,
    isBlochEigenmode_neg_kappa_of_mirror_inner
      (isSymmetricCellFn_iff.mpr fun _ ↦ rfl) (fun _ ↦ rfl) hu hu_neg hinner⟩

/-- At the band edges `κ ∈ {0, π, -π}`, `(𝒫 u, -𝒫 u')` is a Bloch eigenmode at the same
quasimomentum `κ` and eigenvalue `lam`. -/
theorem isBlochEigenmode_parityOp_at_edges {μ₀ κ ω : ℝ} {ε : ℝ → ℝ → ℝ} {lam : ℂ}
    {u u' : ℝ → ℂ}
    (hε : IsSymmetricCellFn (fun y ↦ ε y ω))
    (hκ : κ ∈ ({0, Real.pi, -Real.pi} : Set ℝ))
    (hu : IsBlochEigenmode μ₀ ε κ ω lam u u') :
    IsBlochEigenmode μ₀ ε κ ω lam (parityOp u) (fun y ↦ -parityOp u' y) := by
  have hneg := isBlochEigenmode_parityOp hε hu
  obtain ⟨_, _, _, _, hdiff, hqp₀, _⟩ := (isBlochEigenmode_def μ₀ ε κ ω lam u u') ▸ hu
  rw [isBlochEigenmode_def] at hneg ⊢
  obtain ⟨hμ₀, hεne, hne, hderiv, hdiffP, _, heig⟩ := hneg
  refine ⟨hμ₀, hεne, hne, hderiv, hdiffP, ?_, heig⟩
  exact (helmholtzOp_comm_parityOp_at_edges (μ₀ := μ₀) hε hκ hdiff).1 hqp₀

/-- A nondegenerate Bloch eigenmode at a band edge `κ ∈ {0, π, -π}` of a mirror-symmetric
crystal is either symmetric (`𝒫 u = u`) or anti-symmetric (`𝒫 u = -u`). -/
theorem bloch_edge_mode_parity_or_antiparity {μ₀ κ ω : ℝ} {ε : ℝ → ℝ → ℝ} {lam : ℂ}
    {u u' : ℝ → ℂ}
    (hε : IsSymmetricCellFn (fun y ↦ ε y ω))
    (hκ : κ ∈ ({0, Real.pi, -Real.pi} : Set ℝ))
    (hu : IsBlochEigenmode μ₀ ε κ ω lam u u')
    (hnd : ∀ v v' : ℝ → ℂ,
      IsBlochEigenmode μ₀ ε κ ω lam v v' → ∃ c : ℂ, v = fun x ↦ c * u x) :
    IsSymmetricCellFn u ∨ IsAntisymmetricCellFn u := by
  have hP := isBlochEigenmode_parityOp_at_edges hε hκ hu
  obtain ⟨c, hc⟩ := hnd (parityOp u) (fun y ↦ -parityOp u' y) hP
  obtain ⟨_, _, ⟨x₀, hx₀⟩, _, _, _, _⟩ := (isBlochEigenmode_def μ₀ ε κ ω lam u u') ▸ hu
  have hc_at : ∀ x : ℝ, u (1 - x) = c * u x := fun x ↦ by
    have h := congrFun hc x; rw [parityOp_apply] at h; exact h
  have hinv : u (1 - (1 - x₀)) = u x₀ := by rw [sub_sub_cancel]
  have hP2 : u x₀ = c ^ 2 * u x₀ := by
    calc
      u x₀ = u (1 - (1 - x₀)) := hinv.symm
      _ = c * u (1 - x₀) := hc_at (1 - x₀)
      _ = c * (c * u x₀) := by rw [hc_at x₀]
      _ = c ^ 2 * u x₀ := by ring
  have hc2 : c ^ 2 = 1 := by
    apply mul_right_cancel₀ hx₀
    calc
      c ^ 2 * u x₀ = u x₀ := hP2.symm
      _ = 1 * u x₀ := (one_mul _).symm
  rcases sq_eq_one_iff.mp hc2 with rfl | rfl
  · left
    rw [isSymmetricCellFn_iff]
    intro x
    have h := hc_at x; rw [one_mul] at h; exact h
  · right
    rw [isAntisymmetricCellFn_iff]
    intro x
    have h := hc_at x; rw [neg_one_mul] at h; exact h

/-- Spatial differentiation reverses cell parity: if `u` is symmetric then `u'` is
anti-symmetric, and if `u` is anti-symmetric then `u'` is symmetric. -/
theorem deriv_parity_of_mode_parity {u u' : ℝ → ℂ}
    (hderiv : ∀ x : ℝ, HasDerivAt u (u' x) x) :
    (IsSymmetricCellFn u → IsAntisymmetricCellFn u') ∧
      (IsAntisymmetricCellFn u → IsSymmetricCellFn u') := by
  constructor
  · intro hsym
    rw [isSymmetricCellFn_iff] at hsym
    rw [isAntisymmetricCellFn_iff]
    intro x
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1 : ℝ) x :=
      ((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun y ↦ u (1 - y)) (-u' (1 - x)) x :=
      ((hderiv (1 - x)).scomp x hlin).congr_deriv (by rw [neg_smul, one_smul])
    have hfun : (fun y ↦ u (1 - y)) = u := funext hsym
    rw [hfun] at hcomp
    have heq := (hderiv x).unique hcomp
    linear_combination heq
  · intro hanti
    rw [isAntisymmetricCellFn_iff] at hanti
    rw [isSymmetricCellFn_iff]
    intro x
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1 : ℝ) x :=
      ((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun y ↦ u (1 - y)) (-u' (1 - x)) x :=
      ((hderiv (1 - x)).scomp x hlin).congr_deriv (by rw [neg_smul, one_smul])
    have hfun : (fun y ↦ u (1 - y)) = fun y ↦ -u y := funext hanti
    rw [hfun] at hcomp
    have heq := (hderiv x).neg.unique hcomp
    linear_combination heq

/-- A nondegenerate band-edge Bloch eigenmode `(u, u')` at `κ ∈ {0, π, -π}` of a mirror-symmetric
crystal satisfies either (`u` symmetric and `u'` anti-symmetric) or (`u` anti-symmetric and `u'`
symmetric). -/
theorem bloch_edge_mode_and_deriv_symmetry {μ₀ κ ω : ℝ} {ε : ℝ → ℝ → ℝ} {lam : ℂ}
    {u u' : ℝ → ℂ}
    (hε : IsSymmetricCellFn (fun y ↦ ε y ω))
    (hκ : κ ∈ ({0, Real.pi, -Real.pi} : Set ℝ))
    (hu : IsBlochEigenmode μ₀ ε κ ω lam u u')
    (hnd : ∀ v v' : ℝ → ℂ,
      IsBlochEigenmode μ₀ ε κ ω lam v v' → ∃ c : ℂ, v = fun x ↦ c * u x) :
    (IsSymmetricCellFn u ∧ IsAntisymmetricCellFn u') ∨
      (IsAntisymmetricCellFn u ∧ IsSymmetricCellFn u') := by
  have hderiv : ∀ x : ℝ, HasDerivAt u (u' x) x :=
    ((isBlochEigenmode_def _ _ _ _ _ _ _) ▸ hu).2.2.2.1
  have hrev := deriv_parity_of_mode_parity hderiv
  rcases bloch_edge_mode_parity_or_antiparity hε hκ hu hnd with hsym | hanti
  · exact Or.inl ⟨hsym, hrev.1 hsym⟩
  · exact Or.inr ⟨hanti, hrev.2 hanti⟩

/-! ### Boundary Vanishing at `x = 0` for Band-Edge Modes -/

private theorem zero_quasiPeriodic_antisym_eq_zero {f : ℝ → ℂ}
    (hper : f (0 + 1) = Complex.exp (Complex.I * 0) * f 0)
    (hanti : IsAntisymmetricCellFn f) :
    f 0 = 0 := by
  rw [isAntisymmetricCellFn_iff] at hanti
  have h1 : f 1 = -f 0 := by have h := hanti 0; rw [sub_zero] at h; exact h
  have h2 : f 1 = f 0 := by
    have h := hper; rw [zero_add, mul_zero, Complex.exp_zero, one_mul] at h; exact h
  have hsum : (2 : ℂ) * f 0 = 0 := by linear_combination h1 - h2
  exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)

private theorem pi_quasiPeriodic_sym_eq_zero {f : ℝ → ℂ}
    (hper : f (0 + 1) = Complex.exp (Complex.I * Real.pi) * f 0)
    (hsym : IsSymmetricCellFn f) :
    f 0 = 0 := by
  rw [isSymmetricCellFn_iff] at hsym
  have h1 : f 1 = f 0 := by have h := hsym 0; rw [sub_zero] at h; exact h
  have hexp : Complex.exp (Complex.I * Real.pi) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have h2 : f 1 = -f 0 := by have h := hper; rw [zero_add, hexp, neg_one_mul] at h; exact h
  have hsum : (2 : ℂ) * f 0 = 0 := by linear_combination h2 - h1
  exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)

/-- An anti-symmetric `0`-quasiperiodic function vanishes at `x = 0`. -/
theorem zero_quasiPeriodic_antisym_val_zero {u u' : ℝ → ℂ}
    (hqp : IsQuasiPeriodic 0 u u') (hanti : IsAntisymmetricCellFn u) :
    u 0 = 0 :=
  zero_quasiPeriodic_antisym_eq_zero ((isQuasiPeriodic_def _ _ _ ▸ hqp) 0).1 hanti

/-- A `0`-quasiperiodic pair `(u, u')` with anti-symmetric `u'` satisfies `u'(0) = 0`. -/
theorem zero_quasiPeriodic_antisym_deriv_zero {u u' : ℝ → ℂ}
    (hqp : IsQuasiPeriodic 0 u u') (hanti' : IsAntisymmetricCellFn u') :
    u' 0 = 0 :=
  zero_quasiPeriodic_antisym_eq_zero ((isQuasiPeriodic_def _ _ _ ▸ hqp) 0).2 hanti'

/-- A differentiable symmetric `0`-quasiperiodic mode satisfies `u'(0) = 0`. -/
theorem zero_quasiPeriodic_sym_deriv_zero {u u' : ℝ → ℂ}
    (hderiv : ∀ x : ℝ, HasDerivAt u (u' x) x)
    (hqp : IsQuasiPeriodic 0 u u') (hsym : IsSymmetricCellFn u) :
    u' 0 = 0 :=
  zero_quasiPeriodic_antisym_deriv_zero hqp ((deriv_parity_of_mode_parity hderiv).1 hsym)

/-- A symmetric `π`-quasiperiodic function vanishes at `x = 0`. -/
theorem pi_quasiPeriodic_sym_val_zero {u u' : ℝ → ℂ}
    (hqp : IsQuasiPeriodic Real.pi u u') (hsym : IsSymmetricCellFn u) :
    u 0 = 0 :=
  pi_quasiPeriodic_sym_eq_zero ((isQuasiPeriodic_def _ _ _ ▸ hqp) 0).1 hsym

/-- A `π`-quasiperiodic pair `(u, u')` with symmetric `u'` satisfies `u'(0) = 0`. -/
theorem pi_quasiPeriodic_sym_deriv_zero {u u' : ℝ → ℂ}
    (hqp : IsQuasiPeriodic Real.pi u u') (hsym' : IsSymmetricCellFn u') :
    u' 0 = 0 :=
  pi_quasiPeriodic_sym_eq_zero ((isQuasiPeriodic_def _ _ _ ▸ hqp) 0).2 hsym'

/-- A differentiable anti-symmetric `π`-quasiperiodic mode satisfies `u'(0) = 0`. -/
theorem pi_quasiPeriodic_antisym_deriv_zero {u u' : ℝ → ℂ}
    (hderiv : ∀ x : ℝ, HasDerivAt u (u' x) x)
    (hqp : IsQuasiPeriodic Real.pi u u') (hanti : IsAntisymmetricCellFn u) :
    u' 0 = 0 :=
  pi_quasiPeriodic_sym_deriv_zero hqp ((deriv_parity_of_mode_parity hderiv).2 hanti)

/-- When the band-edge modes `u₀` (at `κ = 0`) and `uπ` (at `κ = π`) share the same mirror parity,
either `uπ(0) = 0` and `u₀'(0) = 0`, or `u₀(0) = 0` and `uπ'(0) = 0`. -/
theorem edge_boundary_vanishing_of_same_parity {u₀ u₀' uπ uπ' : ℝ → ℂ}
    (hderiv₀ : ∀ x : ℝ, HasDerivAt u₀ (u₀' x) x)
    (hqp₀ : IsQuasiPeriodic 0 u₀ u₀')
    (hderivπ : ∀ x : ℝ, HasDerivAt uπ (uπ' x) x)
    (hqpπ : IsQuasiPeriodic Real.pi uπ uπ')
    (hpar : (IsSymmetricCellFn u₀ ∧ IsSymmetricCellFn uπ) ∨
      (IsAntisymmetricCellFn u₀ ∧ IsAntisymmetricCellFn uπ)) :
    (uπ 0 = 0 ∧ u₀' 0 = 0) ∨ (u₀ 0 = 0 ∧ uπ' 0 = 0) := by
  rcases hpar with ⟨hsym₀, hsymπ⟩ | ⟨hanti₀, hantiπ⟩
  · left
    exact ⟨pi_quasiPeriodic_sym_val_zero hqpπ hsymπ,
      zero_quasiPeriodic_sym_deriv_zero hderiv₀ hqp₀ hsym₀⟩
  · right
    exact ⟨zero_quasiPeriodic_antisym_val_zero hqp₀ hanti₀,
      pi_quasiPeriodic_antisym_deriv_zero hderivπ hqpπ hantiπ⟩

/-- Counterexample showing that without assuming equal parity of `u₀` and `uπ`, the disjunction
`(uπ(0) = 0 ∧ u₀'(0) = 0) ∨ (u₀(0) = 0 ∧ uπ'(0) = 0)` fails for genuine Bloch eigenmodes of the
homogeneous unit-cell operator `μ₀ = 1`, `ε ≡ 1`: `u₀(x) = 1` (`κ = 0`, `λ = 0`, symmetric) and
`uπ(x) = cos(π x)` (`κ = π`, `λ = π²`, anti-symmetric) both satisfy `u₀(0) = uπ(0) = 1 ≠ 0`. -/
theorem counterexample_lemma_u_u_deriv_without_same_parity :
    let ε : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let u₀ : ℝ → ℂ := fun _ ↦ 1
    let u₀' : ℝ → ℂ := fun _ ↦ 0
    let uπ : ℝ → ℂ := fun x ↦ Complex.cos (Real.pi * x)
    let uπ' : ℝ → ℂ := fun x ↦ -(Real.pi : ℂ) * Complex.sin (Real.pi * x)
    IsSymmetricCellFn (fun y ↦ ε y 0) ∧
      IsSymmetricCellFn (fun y ↦ ε y Real.pi) ∧
      IsBlochEigenmode 1 ε 0 0 0 u₀ u₀' ∧
      IsBlochEigenmode 1 ε Real.pi Real.pi ((Real.pi : ℂ) ^ 2) uπ uπ' ∧
      IsSymmetricCellFn u₀ ∧
      IsAntisymmetricCellFn uπ ∧
      ¬ ((uπ 0 = 0 ∧ u₀' 0 = 0) ∨ (u₀ 0 = 0 ∧ uπ' 0 = 0)) := by
  intro ε u₀ u₀' uπ uπ'
  have hε0 : IsSymmetricCellFn (fun y ↦ ε y 0) := isSymmetricCellFn_iff.mpr fun _ ↦ rfl
  have hεpi : IsSymmetricCellFn (fun y ↦ ε y Real.pi) := isSymmetricCellFn_iff.mpr fun _ ↦ rfl
  have hmode0 : IsBlochEigenmode 1 ε 0 0 0 u₀ u₀' := by
    rw [isBlochEigenmode_def]
    refine ⟨one_ne_zero, fun _ ↦ one_ne_zero, ⟨0, one_ne_zero⟩,
      fun x ↦ hasDerivAt_const x (1 : ℂ), fun _ ↦ ?_,
      (isQuasiPeriodic_def _ _ _).mpr fun x ↦ by
        dsimp only [u₀, u₀']
        rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_zero]; exact ⟨rfl, rfl⟩,
      fun x ↦ by
        simp only [helmholtzOp_apply, u₀', mul_zero, deriv_const', zero_mul]⟩
    rw [show (fun y : ℝ ↦ ((1 / ε y 0 : ℝ) : ℂ) * u₀' y) = fun _ ↦ (0 : ℂ) from
      funext fun _ ↦ by dsimp only [u₀']; rw [mul_zero]]
    exact differentiableAt_const (0 : ℂ)
  have hderiv_pi : ∀ x : ℝ, HasDerivAt uπ (uπ' x) x := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ (Real.pi : ℂ) * y) (Real.pi : ℂ) x :=
      ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Real.pi : ℂ)).congr_deriv
        (by rw [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one])
    have hfun : (Complex.cos ∘ fun y : ℝ ↦ (Real.pi : ℂ) * y) = uπ := by
      ext y; dsimp only [uπ]; simp only [Function.comp_apply]
    rw [← hfun]
    exact ((Complex.hasDerivAt_cos ((Real.pi : ℂ) * x)).comp x hlin).congr_deriv
      (by dsimp only [uπ']; ring)
  have hderiv2_pi : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ ((1 / ε y Real.pi : ℝ) : ℂ) * uπ' y)
      (-(Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * x) * (Real.pi : ℂ))) x := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ (Real.pi : ℂ) * y) (Real.pi : ℂ) x :=
      ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Real.pi : ℂ)).congr_deriv
        (by rw [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one])
    have hsin : HasDerivAt (Complex.sin ∘ fun y : ℝ ↦ (Real.pi : ℂ) * y)
        (Complex.cos ((Real.pi : ℂ) * x) * (Real.pi : ℂ)) x :=
      (Complex.hasDerivAt_sin ((Real.pi : ℂ) * x)).comp x hlin
    rw [show (fun y : ℝ ↦ ((1 / ε y Real.pi : ℝ) : ℂ) * uπ' y) =
      fun y : ℝ ↦ -(Real.pi : ℂ) * (Complex.sin ∘ fun z : ℝ ↦ (Real.pi : ℂ) * z) y from
        funext fun y ↦ by
          dsimp only [ε, uπ']; simp only [Function.comp_apply]
          rw [one_div_one, Complex.ofReal_one, one_mul]]
    exact hsin.const_mul (-(Real.pi : ℂ))
  have hmode_pi : IsBlochEigenmode 1 ε Real.pi Real.pi ((Real.pi : ℂ) ^ 2) uπ uπ' := by
    rw [isBlochEigenmode_def]
    refine ⟨one_ne_zero, fun _ ↦ one_ne_zero,
      ⟨0, by dsimp only [uπ]; push_cast; rw [mul_zero, Complex.cos_zero]; exact one_ne_zero⟩,
      hderiv_pi, fun x ↦ (hderiv2_pi x).differentiableAt,
      (isQuasiPeriodic_def _ _ _).mpr fun x ↦ ?_, fun x ↦ ?_⟩
    · have hexp : Complex.exp (Complex.I * Real.pi) = -1 := by rw [mul_comm, Complex.exp_pi_mul_I]
      have harg : (Real.pi : ℂ) * ((x + 1 : ℝ) : ℂ) = (Real.pi : ℂ) * x + Real.pi := by
        push_cast; ring
      dsimp [uπ, uπ']; rw [harg, Complex.cos_add_pi, Complex.sin_add_pi, hexp]
      constructor <;> ring
    · rw [helmholtzOp_apply, (hderiv2_pi x).deriv]; dsimp [uπ]; simp only [one_div_one]; ring
  have hsym0 : IsSymmetricCellFn u₀ := isSymmetricCellFn_iff.mpr fun _ ↦ rfl
  have hanti_pi : IsAntisymmetricCellFn uπ := isAntisymmetricCellFn_iff.mpr fun x ↦ by
    have harg : (Real.pi : ℂ) * ((1 - x : ℝ) : ℂ) = Real.pi - (Real.pi : ℂ) * x := by
      push_cast; ring
    dsimp [uπ]; rw [harg, Complex.cos_pi_sub]
  refine ⟨hε0, hεpi, hmode0, hmode_pi, hsym0, hanti_pi, ?_⟩
  dsimp only [u₀, uπ]; push_cast; rw [mul_zero, Complex.cos_zero]; norm_num

/-! ### Non-Degenerate Smooth Mirror-Symmetric Counterexample -/

/-- Inverse permittivity `E_ce(x) = (9/10 + (2/15) sin²(π x)) / (1/10 + (6/5) sin²(π x))` for
the non-degenerate smooth mirror-symmetric band-edge counterexample. -/
noncomputable def ceFluxCoeff (x : ℝ) : ℝ :=
  (9 / 10 + 2 / 15 * Real.sin (Real.pi * x) ^ 2) /
    (1 / 10 + 6 / 5 * Real.sin (Real.pi * x) ^ 2)

/-- Definitional unfolding of `ceFluxCoeff`. -/
theorem ceFluxCoeff_def (x : ℝ) :
    ceFluxCoeff x =
      (9 / 10 + 2 / 15 * Real.sin (Real.pi * x) ^ 2) /
        (1 / 10 + 6 / 5 * Real.sin (Real.pi * x) ^ 2) := by unfold ceFluxCoeff; rfl

/-- Evaluation of `ceFluxCoeff`. -/
@[simp, grind =]
theorem ceFluxCoeff_apply (x : ℝ) :
    ceFluxCoeff x =
      (9 / 10 + 2 / 15 * Real.sin (Real.pi * x) ^ 2) /
        (1 / 10 + 6 / 5 * Real.sin (Real.pi * x) ^ 2) := by unfold ceFluxCoeff; rfl

/-- Smooth, strictly positive, `1`-periodic, mirror-symmetric permittivity
`ε_ce(x, ω) := 1 / E_ce(x)` for the non-degenerate band-edge counterexample. -/
noncomputable def cePermittivity (x _ω : ℝ) : ℝ := 1 / ceFluxCoeff x

/-- Definitional unfolding of `cePermittivity`. -/
theorem cePermittivity_def (x ω : ℝ) :
    cePermittivity x ω = 1 / ceFluxCoeff x := by unfold cePermittivity; rfl

/-- Evaluation of `cePermittivity`. -/
@[simp, grind =]
theorem cePermittivity_apply (x ω : ℝ) :
    cePermittivity x ω = 1 / ceFluxCoeff x := by unfold cePermittivity; rfl

/-- Symmetric `κ = 0` band-edge mode `u₀(x) = 1` for `cePermittivity`. -/
def ceModeZero (_x : ℝ) : ℂ := 1

/-- Definitional unfolding of `ceModeZero`. -/
theorem ceModeZero_def : ceModeZero = fun _ : ℝ ↦ (1 : ℂ) := by
  ext x; unfold ceModeZero; rfl

/-- Evaluation of `ceModeZero`. -/
@[simp, grind =]
theorem ceModeZero_apply (x : ℝ) : ceModeZero x = 1 := by unfold ceModeZero; rfl

/-- Spatial derivative `u₀'(x) = 0` of `ceModeZero`. -/
def ceModeZeroDeriv (_x : ℝ) : ℂ := 0

/-- Definitional unfolding of `ceModeZeroDeriv`. -/
theorem ceModeZeroDeriv_def : ceModeZeroDeriv = fun _ : ℝ ↦ (0 : ℂ) := by
  ext x; unfold ceModeZeroDeriv; rfl

/-- Evaluation of `ceModeZeroDeriv`. -/
@[simp, grind =]
theorem ceModeZeroDeriv_apply (x : ℝ) : ceModeZeroDeriv x = 0 := by unfold ceModeZeroDeriv; rfl

/-- Anti-symmetric `κ = π` band-edge mode `uπ(x) = cos(π x) - (1 / 10) cos(3 π x)` for
`cePermittivity`. -/
noncomputable def ceModePi (x : ℝ) : ℂ :=
  Complex.cos (Real.pi * x) - (1 / 10 : ℂ) * Complex.cos (3 * Real.pi * x)

/-- Definitional unfolding of `ceModePi`. -/
theorem ceModePi_def :
    ceModePi =
      fun x : ℝ ↦ Complex.cos (Real.pi * x) - (1 / 10 : ℂ) * Complex.cos (3 * Real.pi * x) := by
  ext x; unfold ceModePi; rfl

/-- Evaluation of `ceModePi`. -/
@[simp, grind =]
theorem ceModePi_apply (x : ℝ) :
    ceModePi x = Complex.cos (Real.pi * x) - (1 / 10 : ℂ) * Complex.cos (3 * Real.pi * x) := by
  unfold ceModePi; rfl

/-- Spatial derivative `uπ'(x) = -π sin(π x) + (3 π / 10) sin(3 π x)` of `ceModePi`. -/
noncomputable def ceModePiDeriv (x : ℝ) : ℂ :=
  -(Real.pi : ℂ) * Complex.sin (Real.pi * x) +
    (3 * Real.pi / 10 : ℂ) * Complex.sin (3 * Real.pi * x)

/-- Definitional unfolding of `ceModePiDeriv`. -/
theorem ceModePiDeriv_def :
    ceModePiDeriv = fun x : ℝ ↦
      -(Real.pi : ℂ) * Complex.sin (Real.pi * x) +
        (3 * Real.pi / 10 : ℂ) * Complex.sin (3 * Real.pi * x) := by
  ext x; unfold ceModePiDeriv; rfl

/-- Evaluation of `ceModePiDeriv`. -/
@[simp, grind =]
theorem ceModePiDeriv_apply (x : ℝ) :
    ceModePiDeriv x =
      -(Real.pi : ℂ) * Complex.sin (Real.pi * x) +
        (3 * Real.pi / 10 : ℂ) * Complex.sin (3 * Real.pi * x) := by
  unfold ceModePiDeriv; rfl

private theorem ceFluxCoeff_den_pos (x : ℝ) :
    0 < 1 / 10 + 6 / 5 * Real.sin (Real.pi * x) ^ 2 := by
  have h := sq_nonneg (Real.sin (Real.pi * x)); linarith

private theorem ceFluxCoeff_num_pos (x : ℝ) :
    0 < 9 / 10 + 2 / 15 * Real.sin (Real.pi * x) ^ 2 := by
  have h := sq_nonneg (Real.sin (Real.pi * x)); linarith

private theorem ceFluxCoeff_pos (x : ℝ) : 0 < ceFluxCoeff x :=
  ceFluxCoeff_apply x ▸ div_pos (ceFluxCoeff_num_pos x) (ceFluxCoeff_den_pos x)

private theorem cePermittivity_pos (x ω : ℝ) : 0 < cePermittivity x ω :=
  cePermittivity_apply x ω ▸ one_div_pos.mpr (ceFluxCoeff_pos x)

private theorem cePermittivity_inv (x ω : ℝ) : 1 / cePermittivity x ω = ceFluxCoeff x := by
  rw [cePermittivity_apply, one_div_one_div]

private theorem cePermittivity_eq (x ω : ℝ) :
    cePermittivity x ω =
      (1 / 10 + 6 / 5 * Real.sin (Real.pi * x) ^ 2) /
        (9 / 10 + 2 / 15 * Real.sin (Real.pi * x) ^ 2) := by
  rw [cePermittivity_apply, ceFluxCoeff_apply, one_div_div]

private theorem cePermittivity_ge (x ω : ℝ) : 3 / 31 ≤ cePermittivity x ω := by
  rw [cePermittivity_eq, le_div_iff₀ (ceFluxCoeff_num_pos x)]
  have := Real.sin_sq_le_one (Real.pi * x); have := sq_nonneg (Real.sin (Real.pi * x)); nlinarith

private theorem cePermittivity_le_cos (x ω : ℝ) :
    cePermittivity x ω ≤ 7 / 9 + 2 / 3 * Real.cos (2 * Real.pi * (1 / 2 - x)) := by
  have hcos : Real.cos (2 * Real.pi * (1 / 2 - x)) = 2 * Real.sin (Real.pi * x) ^ 2 - 1 := by
    rw [show 2 * Real.pi * (1 / 2 - x) = Real.pi - 2 * (Real.pi * x) by ring,
      Real.cos_pi_sub, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
  rw [hcos, cePermittivity_eq, div_le_iff₀ (ceFluxCoeff_num_pos x)]
  have h1 : 0 ≤ Real.sin (Real.pi * x) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (Real.sin (Real.pi * x) ^ 2) ^ 2 := sq_nonneg _
  nlinarith

private theorem cePermittivity_continuous (ω : ℝ) :
    Continuous (fun x ↦ cePermittivity x ω) := by
  rw [show (fun x ↦ cePermittivity x ω) = fun x ↦
      (1 / 10 + 6 / 5 * Real.sin (Real.pi * x) ^ 2) /
        (9 / 10 + 2 / 15 * Real.sin (Real.pi * x) ^ 2) from funext fun x ↦ cePermittivity_eq x ω]
  have hsin : Continuous (fun x ↦ Real.sin (Real.pi * x) ^ 2) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
  exact (continuous_const.add (continuous_const.mul hsin)).div
    (continuous_const.add (continuous_const.mul hsin)) fun x ↦ (ceFluxCoeff_num_pos x).ne'

/-- Mirror symmetry of the counterexample permittivity `cePermittivity`. -/
theorem cePermittivity_sym (ω : ℝ) : IsSymmetricCellFn (fun y ↦ cePermittivity y ω) :=
  isSymmetricCellFn_iff.mpr fun x ↦ by
    simp only [cePermittivity_apply, ceFluxCoeff_apply]
    rw [show Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) by
      rw [mul_sub, mul_one, Real.sin_pi_sub]]

private theorem cePermittivity_periodic (x ω : ℝ) :
    cePermittivity (x + 1) ω = cePermittivity x ω := by
  simp only [cePermittivity_apply, ceFluxCoeff_apply]
  rw [show Real.sin (Real.pi * (x + 1)) ^ 2 = Real.sin (Real.pi * x) ^ 2 by
    rw [mul_add, mul_one, Real.sin_add_pi, neg_sq]]

/-- `ceModeZero` is a `κ = 0` Bloch eigenmode of `cePermittivity` with eigenvalue `0`. -/
theorem ceModeZero_isBlochEigenmode :
    IsBlochEigenmode 1 cePermittivity 0 0 0 ceModeZero ceModeZeroDeriv := by
  rw [isBlochEigenmode_def]
  refine ⟨one_ne_zero, fun x ↦ (cePermittivity_pos x 0).ne',
    ⟨0, by rw [ceModeZero_apply]; exact one_ne_zero⟩,
    fun x ↦ by rw [ceModeZero_def, ceModeZeroDeriv_apply]; exact hasDerivAt_const x (1 : ℂ),
    fun _ ↦ ?_,
    (isQuasiPeriodic_def _ _ _).mpr fun x ↦ by
      simp only [ceModeZero_apply, ceModeZeroDeriv_apply, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one, and_self],
    fun x ↦ by
      simp only [helmholtzOp_apply, ceModeZeroDeriv_apply, mul_zero, deriv_const', zero_mul]⟩
  rw [show (fun y ↦ ((1 / cePermittivity y 0 : ℝ) : ℂ) * ceModeZeroDeriv y) = fun _ ↦ (0 : ℂ) from
    funext fun _ ↦ by rw [ceModeZeroDeriv_apply, mul_zero]]
  exact differentiableAt_const (0 : ℂ)

/-- Non-degeneracy of the `κ = 0` eigenvalue `0` of `cePermittivity`. -/
theorem ce_kappa_zero_nondegenerate (v v' : ℝ → ℂ)
    (hv : IsBlochEigenmode 1 cePermittivity 0 0 0 v v') :
    ∃ c : ℂ, v = fun x ↦ c * ceModeZero x := by
  rw [isBlochEigenmode_def] at hv
  obtain ⟨_, _, _, hv_deriv, hdiff, hv_qp, hv_eig⟩ := hv
  let F : ℝ → ℂ := fun y ↦ ((1 / cePermittivity y 0 : ℝ) : ℂ) * v' y
  have hF_deriv : ∀ x : ℝ, HasDerivAt F 0 x := fun x ↦ by
    have heig := hv_eig x; rw [helmholtzOp_apply, zero_mul] at heig
    rw [← (mul_eq_zero.mp heig).resolve_left (by norm_num : -(1 / (1 : ℂ)) ≠ 0)]
    exact (hdiff x).hasDerivAt
  have hF_const : ∀ x : ℝ, F x = F 0 := fun x ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ hF_deriv y) intervalIntegrable_const (a := 0) (b := x)
    simp only [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  have hv'_eq : ∀ x : ℝ, v' x = F 0 * ((cePermittivity x 0 : ℝ) : ℂ) := fun x ↦ by
    have hmul : ((cePermittivity x 0 : ℝ) : ℂ) * ((ceFluxCoeff x : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, cePermittivity_apply, one_div_mul_cancel (ceFluxCoeff_pos x).ne',
        Complex.ofReal_one]
    calc v' x = (((cePermittivity x 0 : ℝ) : ℂ) * ((ceFluxCoeff x : ℝ) : ℂ)) * v' x := by
          rw [hmul, one_mul]
      _ = F 0 * ((cePermittivity x 0 : ℝ) : ℂ) := by
          rw [mul_assoc, show ((ceFluxCoeff x : ℝ) : ℂ) * v' x = F 0 by
            rw [← cePermittivity_inv x 0]; exact hF_const x, mul_comm]
  have hv'_int : IntervalIntegrable v' volume 0 1 := by
    rw [funext hv'_eq]
    exact (Continuous.const_mul (Complex.continuous_ofReal.comp (cePermittivity_continuous 0))
      (F 0)).intervalIntegrable 0 1
  have hv_int_zero : ∫ x in (0 : ℝ)..1, v' x = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hv_deriv x) hv'_int
    have hper : v 1 = v 0 := by
      have h := ((isQuasiPeriodic_def _ _ _).mp hv_qp 0).1
      rw [zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h
      exact h
    rw [hftc, hper, sub_self]
  have hε_int_pos : 0 < ∫ x in (0 : ℝ)..1, cePermittivity x 0 := by
    have hmono : ∫ x in (0 : ℝ)..1, (3 / 31 : ℝ) ≤ ∫ x in (0 : ℝ)..1, cePermittivity x 0 :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        ((cePermittivity_continuous 0).intervalIntegrable 0 1) fun x _ ↦ cePermittivity_ge x 0
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
    linarith
  have hF0_zero : F 0 = 0 := by
    have hrewrite : ∫ x in (0 : ℝ)..1, v' x =
        F 0 * ((∫ x in (0 : ℝ)..1, cePermittivity x 0 : ℝ) : ℂ) := by
      rw [funext hv'_eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    rw [hv_int_zero] at hrewrite
    exact (mul_eq_zero.mp hrewrite.symm).resolve_right
      (Complex.ofReal_ne_zero.mpr hε_int_pos.ne')
  have hv_d0 : ∀ y : ℝ, HasDerivAt v 0 y := fun y ↦ by
    have h := hv_deriv y; rw [hv'_eq y, hF0_zero, zero_mul] at h; exact h
  refine ⟨v 0, funext fun x ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hv_d0 y) intervalIntegrable_const (a := 0) (b := x)
  simp only [intervalIntegral.integral_zero] at hftc
  rw [sub_eq_zero.mp hftc.symm, ceModeZero_apply, mul_one]

private theorem ceModePi_hasDerivAt (x : ℝ) : HasDerivAt ceModePi (ceModePiDeriv x) x := by
  have hlin1 : HasDerivAt (fun y : ℝ ↦ (Real.pi : ℂ) * y) (Real.pi : ℂ) x :=
    ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Real.pi : ℂ)).congr_deriv
      (by rw [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one])
  have hlin3 : HasDerivAt (fun y : ℝ ↦ (3 * Real.pi : ℂ) * y) (3 * Real.pi : ℂ) x :=
    ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (3 * Real.pi : ℂ)).congr_deriv
      (by rw [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one])
  have hsub := ((Complex.hasDerivAt_cos ((Real.pi : ℂ) * x)).comp x hlin1).sub
    (((Complex.hasDerivAt_cos ((3 * Real.pi : ℂ) * x)).comp x hlin3).const_mul (1 / 10 : ℂ))
  have hfun : (Complex.cos ∘ fun y : ℝ ↦ (Real.pi : ℂ) * y) -
      (fun y : ℝ ↦ (1 / 10 : ℂ) * (Complex.cos ∘ fun y : ℝ ↦ (3 * Real.pi : ℂ) * y) y) =
      ceModePi := by ext y; simp only [Pi.sub_apply, Function.comp_apply, ceModePi_apply]
  rw [hfun] at hsub
  convert hsub using 1
  rw [ceModePiDeriv_apply]; ring

private theorem ceModePi_isQuasiPeriodic : IsQuasiPeriodic Real.pi ceModePi ceModePiDeriv := by
  rw [isQuasiPeriodic_def]
  intro x
  have hexp : Complex.exp (Complex.I * Real.pi) = -1 := by rw [mul_comm, Complex.exp_pi_mul_I]
  have harg1 : (Real.pi : ℂ) * ((x + 1 : ℝ) : ℂ) = (Real.pi : ℂ) * x + Real.pi := by
    push_cast; ring
  have harg3 : (3 * Real.pi : ℂ) * ((x + 1 : ℝ) : ℂ) =
      (((3 * Real.pi : ℂ) * x + Real.pi) + Real.pi) + Real.pi := by push_cast; ring
  have hcos3 : Complex.cos ((3 * Real.pi : ℂ) * ((x + 1 : ℝ) : ℂ)) =
      -Complex.cos ((3 * Real.pi : ℂ) * x) := by
    rw [harg3, Complex.cos_add_pi, Complex.cos_add_pi, Complex.cos_add_pi]; ring
  have hsin3 : Complex.sin ((3 * Real.pi : ℂ) * ((x + 1 : ℝ) : ℂ)) =
      -Complex.sin ((3 * Real.pi : ℂ) * x) := by
    rw [harg3, Complex.sin_add_pi, Complex.sin_add_pi, Complex.sin_add_pi]; ring
  simp only [ceModePi_apply, ceModePiDeriv_apply, hexp]
  rw [harg1, Complex.cos_add_pi, Complex.sin_add_pi, hcos3, hsin3]; constructor <;> ring

private theorem ceModePi_anti : IsAntisymmetricCellFn ceModePi := by
  rw [isAntisymmetricCellFn_iff]
  intro x
  have harg1 : (Real.pi : ℂ) * ((1 - x : ℝ) : ℂ) = Real.pi - (Real.pi : ℂ) * x := by
    push_cast; ring
  have hcos3 : Complex.cos ((3 * Real.pi : ℂ) * ((1 - x : ℝ) : ℂ)) =
      -Complex.cos ((3 * Real.pi : ℂ) * x) := by
    rw [show (3 * Real.pi : ℂ) * ((1 - x : ℝ) : ℂ) =
      ((Real.pi - (3 * Real.pi : ℂ) * x) + Real.pi) + Real.pi by push_cast; ring,
      Complex.cos_add_pi, Complex.cos_add_pi, Complex.cos_pi_sub]; ring
  simp only [ceModePi_apply]; rw [harg1, Complex.cos_pi_sub, hcos3]; ring

/-- Spatial flux derivative of `ceModePi` for `cePermittivity`. -/
theorem ceModePi_flux_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y ↦ ((1 / cePermittivity y Real.pi : ℝ) : ℂ) * ceModePiDeriv y)
      (-(Real.pi : ℂ) ^ 2 * ceModePi x) x := by
  let s : ℝ → ℂ := Complex.sin ∘ fun y : ℝ ↦ (Real.pi : ℂ) * y
  have hflux : (fun y : ℝ ↦ ((1 / cePermittivity y Real.pi : ℝ) : ℂ) * ceModePiDeriv y) =
      fun y : ℝ ↦ -(Real.pi : ℂ) * ((9 / 10 : ℂ) * s y + (2 / 15 : ℂ) * (s y * (s y * s y))) := by
    ext y
    rw [cePermittivity_inv, ceFluxCoeff_apply, ceModePiDeriv_apply]
    have hsin3 := Complex.sin_three_mul ((Real.pi : ℂ) * y)
    have hden_ne : (1 / 10 : ℂ) + 6 / 5 * s y ^ 2 ≠ 0 := by
      have hpos : (0 : ℝ) < 1 / 10 + 6 / 5 * Real.sin (Real.pi * y) ^ 2 := ceFluxCoeff_den_pos y
      have hcast : ((1 / 10 + 6 / 5 * Real.sin (Real.pi * y) ^ 2 : ℝ) : ℂ) =
          (1 / 10 : ℂ) + 6 / 5 * s y ^ 2 := by
        push_cast; rfl
      exact hcast ▸ Complex.ofReal_ne_zero.mpr hpos.ne'
    push_cast
    have hs : Complex.sin ((Real.pi : ℂ) * y) = s y := rfl
    rw [show 3 * (Real.pi : ℂ) * (y : ℂ) = 3 * ((Real.pi : ℂ) * y) by ring, hsin3, hs]
    rw [div_mul_eq_mul_div, div_eq_iff hden_ne]; ring
  have hlin : HasDerivAt (fun y : ℝ ↦ (Real.pi : ℂ) * y) (Real.pi : ℂ) x :=
    ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Real.pi : ℂ)).congr_deriv
      (by rw [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one])
  have hsin : HasDerivAt s (Complex.cos ((Real.pi : ℂ) * x) * (Real.pi : ℂ)) x :=
    (Complex.hasDerivAt_sin ((Real.pi : ℂ) * x)).comp x hlin
  have hpoly := ((hsin.const_mul (9 / 10 : ℂ)).add
    ((hsin.mul (hsin.mul hsin)).const_mul (2 / 15 : ℂ))).const_mul (-(Real.pi : ℂ))
  rw [hflux]
  refine hpoly.congr_deriv ?_
  rw [ceModePi_apply]
  rw [show 3 * (Real.pi : ℂ) * (x : ℂ) = 3 * ((Real.pi : ℂ) * x) by ring, Complex.cos_three_mul]
  simp only [Pi.mul_apply]
  have hsq : s x ^ 2 + Complex.cos ((Real.pi : ℂ) * x) ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
  linear_combination -(2 / 5 : ℂ) * (Real.pi : ℂ) ^ 2 * Complex.cos ((Real.pi : ℂ) * x) * hsq

/-- `ceModePi` is a `κ = π` Bloch eigenmode of `cePermittivity` with eigenvalue `π^2`. -/
theorem ceModePi_isBlochEigenmode :
    IsBlochEigenmode 1 cePermittivity Real.pi Real.pi ((Real.pi : ℂ) ^ 2)
      ceModePi ceModePiDeriv := by
  rw [isBlochEigenmode_def]
  refine ⟨one_ne_zero, fun x ↦ (cePermittivity_pos x Real.pi).ne',
    ⟨0, by simp only [ceModePi_apply, Complex.ofReal_zero, mul_zero, Complex.cos_zero]; norm_num⟩,
    ceModePi_hasDerivAt, fun x ↦ (ceModePi_flux_hasDerivAt x).differentiableAt,
    ceModePi_isQuasiPeriodic, fun x ↦ ?_⟩
  rw [helmholtzOp_apply, (ceModePi_flux_hasDerivAt x).deriv, Complex.ofReal_one, one_div_one]; ring

private theorem ce_linear_comb_props {ε : ℝ → ℝ → ℝ} {ω : ℝ} {lam : ℂ}
    {u₁ u₁' u₂ u₂' : ℝ → ℂ} (a b : ℂ)
    (hd₁ : ∀ x, HasDerivAt u₁ (u₁' x) x) (hd₂ : ∀ x, HasDerivAt u₂ (u₂' x) x)
    (hdiff₁ : ∀ x, DifferentiableAt ℝ (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u₁' y) x)
    (hdiff₂ : ∀ x, DifferentiableAt ℝ (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u₂' y) x)
    (heig₁ : ∀ x, helmholtzOp 1 ε ω u₁' x = lam * u₁ x)
    (heig₂ : ∀ x, helmholtzOp 1 ε ω u₂' x = lam * u₂ x)
    (hqp₁ : IsQuasiPeriodic Real.pi u₁ u₁') (hqp₂ : IsQuasiPeriodic Real.pi u₂ u₂') :
    (∀ x, HasDerivAt (fun y ↦ a * u₁ y + b * u₂ y) (a * u₁' x + b * u₂' x) x) ∧
      (∀ x, DifferentiableAt ℝ
        (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * (a * u₁' y + b * u₂' y)) x) ∧
      (∀ x, helmholtzOp 1 ε ω (fun y ↦ a * u₁' y + b * u₂' y) x =
        lam * (a * u₁ x + b * u₂ x)) ∧
      IsQuasiPeriodic Real.pi (fun y ↦ a * u₁ y + b * u₂ y) (fun y ↦ a * u₁' y + b * u₂' y) := by
  have hflux : (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * (a * u₁' y + b * u₂' y)) =
      fun y ↦ a * (((1 / ε y ω : ℝ) : ℂ) * u₁' y) +
        b * (((1 / ε y ω : ℝ) : ℂ) * u₂' y) := by ext y; ring
  have hd_sum : ∀ x, HasDerivAt
      (fun y ↦ a * (((1 / ε y ω : ℝ) : ℂ) * u₁' y) + b * (((1 / ε y ω : ℝ) : ℂ) * u₂' y))
      (a * deriv (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u₁' y) x +
        b * deriv (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u₂' y) x) x :=
    fun x ↦ ((hdiff₁ x).hasDerivAt.const_mul a).add ((hdiff₂ x).hasDerivAt.const_mul b)
  refine ⟨fun x ↦ ((hd₁ x).const_mul a).add ((hd₂ x).const_mul b),
    fun x ↦ hflux ▸ (hd_sum x).differentiableAt, fun x ↦ ?_, ?_⟩
  · have h1 := heig₁ x; have h2 := heig₂ x
    rw [helmholtzOp_apply] at h1 h2 ⊢; rw [hflux, (hd_sum x).deriv]
    linear_combination a * h1 + b * h2
  · rw [isQuasiPeriodic_def] at hqp₁ hqp₂ ⊢; intro x
    obtain ⟨h1a, h1b⟩ := hqp₁ x; obtain ⟨h2a, h2b⟩ := hqp₂ x
    constructor <;> [rw [h1a, h2a]; rw [h1b, h2b]] <;> ring

private theorem ce_pi_kernel_integral :
    ∫ t in (0 : ℝ)..(1 / 2),
      (1 / 2 - t) * (7 / 9 + 2 / 3 * Real.cos (2 * Real.pi * (1 / 2 - t))) =
      7 / 72 - 1 / (3 * Real.pi ^ 2) := by
  let G : ℝ → ℝ := fun t ↦
    -(7 / 18 : ℝ) * ((1 / 2 - t) * (1 / 2 - t)) -
      (1 / (3 * Real.pi)) * (1 / 2 - t) * Real.sin (2 * Real.pi * (1 / 2 - t)) -
      (1 / (6 * Real.pi ^ 2)) * Real.cos (2 * Real.pi * (1 / 2 - t))
  have hG : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
      HasDerivAt G
        ((1 / 2 - t) * (7 / 9 + 2 / 3 * Real.cos (2 * Real.pi * (1 / 2 - t)))) t := by
    intro t _
    have hu : HasDerivAt (fun y : ℝ ↦ 1 / 2 - y) (-1 : ℝ) t :=
      ((hasDerivAt_id t).const_sub (1 / 2 : ℝ)).congr_deriv (by ring)
    have harg : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * (1 / 2 - y)) (-2 * Real.pi) t := by
      convert hu.const_mul (2 * Real.pi) using 1; ring
    have hsin := (Real.hasDerivAt_sin (2 * Real.pi * (1 / 2 - t))).comp t harg
    have hcos := (Real.hasDerivAt_cos (2 * Real.pi * (1 / 2 - t))).comp t harg
    have hd_raw := (((hu.mul hu).const_mul (-(7 / 18 : ℝ))).sub
      ((hu.const_mul (1 / (3 * Real.pi))).mul hsin)).sub
      (hcos.const_mul (1 / (6 * Real.pi ^ 2)))
    refine (hd_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
      rfl
    · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      simp only [Function.comp_apply]; field_simp; ring
  have hint : IntervalIntegrable
      (fun t ↦ (1 / 2 - t) * (7 / 9 + 2 / 3 * Real.cos (2 * Real.pi * (1 / 2 - t))))
      volume 0 (1 / 2) := by
    have hu : Continuous (fun t : ℝ ↦ 1 / 2 - t) := continuous_const.sub continuous_id
    exact (hu.mul (continuous_const.add (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul hu))))).intervalIntegrable 0 (1 / 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
  dsimp [G]
  rw [show 2 * Real.pi * (1 / 2 - (0 : ℝ)) = Real.pi by ring,
    show 2 * Real.pi * (1 / 2 - (1 / 2 : ℝ)) = 0 by ring,
    Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi]
  ring

private theorem ce_pi_zero_of_zero_bc {h h' : ℝ → ℂ}
    (hderiv : ∀ x : ℝ, HasDerivAt h (h' x) x)
    (hdiff : ∀ x : ℝ,
      DifferentiableAt ℝ (fun y ↦ ((1 / cePermittivity y Real.pi : ℝ) : ℂ) * h' y) x)
    (heig : ∀ x : ℝ, helmholtzOp 1 cePermittivity Real.pi h' x = (Real.pi : ℂ) ^ 2 * h x)
    (hper : ∀ x : ℝ, h (x + 1) = -h x)
    (hpar : IsSymmetricCellFn h ∨ IsAntisymmetricCellFn h)
    (ha : h 0 = 0 ∨ h (1 / 2) = 0) (hh' : h' (1 / 2) = 0) :
    ∀ x : ℝ, h x = 0 := by
  have hcont_h : Continuous h := continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt
  obtain ⟨x₀, hx₀, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr (by norm_num)⟩ : (Set.Icc (0 : ℝ) (1 / 2)).Nonempty)
    hcont_h.norm.continuousOn
  set M : ℝ := ‖h x₀‖
  have hF_deriv : ∀ y : ℝ, HasDerivAt
      (fun z ↦ ((1 / cePermittivity z Real.pi : ℝ) : ℂ) * h' z)
      (-(Real.pi : ℂ) ^ 2 * h y) y := fun y ↦ by
    have hy := heig y; rw [helmholtzOp_apply] at hy
    rw [show -(1 / ((1 : ℝ) : ℂ)) = (-1 : ℂ) by norm_num] at hy
    rw [← (by linear_combination -hy :
      deriv (fun z ↦ ((1 / cePermittivity z Real.pi : ℝ) : ℂ) * h' z) y =
        -(Real.pi : ℂ) ^ 2 * h y)]
    exact (hdiff y).hasDerivAt
  have hh'_cont : Continuous h' := by
    let F : ℝ → ℂ := fun z ↦ ((1 / cePermittivity z Real.pi : ℝ) : ℂ) * h' z
    have hfun : h' = fun y ↦ ((cePermittivity y Real.pi : ℝ) : ℂ) * F y := by
      ext y; simp only [F, cePermittivity_inv]
      have hmul : ((cePermittivity y Real.pi : ℝ) : ℂ) * ((ceFluxCoeff y : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, cePermittivity_apply, one_div_mul_cancel (ceFluxCoeff_pos y).ne',
          Complex.ofReal_one]
      rw [← mul_assoc, hmul, one_mul]
    rw [hfun]
    exact (Complex.continuous_ofReal.comp (cePermittivity_continuous Real.pi)).mul
      (continuous_iff_continuousAt.mpr fun y ↦ (hF_deriv y).continuousAt)
  have hh'_bound : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      ‖h' t‖ ≤ M * Real.pi ^ 2 *
        ((1 / 2 - t) * (7 / 9 + 2 / 3 * Real.cos (2 * Real.pi * (1 / 2 - t)))) := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
      ((Continuous.const_mul hcont_h (-(Real.pi : ℂ) ^ 2)).intervalIntegrable t (1 / 2))
    rw [show ((1 / cePermittivity (1 / 2) Real.pi : ℝ) : ℂ) * h' (1 / 2) = 0 by
      rw [hh', mul_zero], zero_sub] at hftc
    have hneg : ∫ s in t..(1 / 2), (Real.pi : ℂ) ^ 2 * h s =
        -(∫ s in t..(1 / 2), -(Real.pi : ℂ) ^ 2 * h s) := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext s; ring
    have hFt : ((1 / cePermittivity t Real.pi : ℝ) : ℂ) * h' t =
        ∫ s in t..(1 / 2), (Real.pi : ℂ) ^ 2 * h s := by rw [hneg, hftc, neg_neg]
    have hnorm_Ft : ‖((1 / cePermittivity t Real.pi : ℝ) : ℂ) * h' t‖ ≤
        Real.pi ^ 2 * M * (1 / 2 - t) := by
      rw [hFt]
      have hle := intervalIntegral.norm_integral_le_integral_norm
        (f := fun s ↦ (Real.pi : ℂ) ^ 2 * h s) (μ := volume) ht.2
      have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.2
        ((Continuous.const_mul hcont_h _).norm.intervalIntegrable t (1 / 2))
        (intervalIntegrable_const (μ := volume)) fun s hs ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
          exact mul_le_mul_of_nonneg_left (hx₀_max ⟨le_trans ht.1 hs.1, hs.2⟩) (sq_nonneg _)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith
    have hnorm_h't : ‖h' t‖ =
        cePermittivity t Real.pi * ‖((1 / cePermittivity t Real.pi : ℝ) : ℂ) * h' t‖ := by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (one_div_nonneg.mpr (cePermittivity_pos t Real.pi).le)]
      have hne : cePermittivity t Real.pi ≠ 0 := (cePermittivity_pos t Real.pi).ne'; field_simp
    have hnonneg : 0 ≤ Real.pi ^ 2 * M * (1 / 2 - t) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (sub_nonneg.mpr ht.2)
    calc ‖h' t‖ = cePermittivity t Real.pi * ‖((1 / cePermittivity t Real.pi : ℝ) : ℂ) * h' t‖ :=
          hnorm_h't
      _ ≤ cePermittivity t Real.pi * (Real.pi ^ 2 * M * (1 / 2 - t)) :=
          mul_le_mul_of_nonneg_left hnorm_Ft (cePermittivity_pos t Real.pi).le
      _ ≤ (7 / 9 + 2 / 3 * Real.cos (2 * Real.pi * (1 / 2 - t))) *
            (Real.pi ^ 2 * M * (1 / 2 - t)) :=
          mul_le_mul_of_nonneg_right (cePermittivity_le_cos t Real.pi) hnonneg
      _ = M * Real.pi ^ 2 *
            ((1 / 2 - t) * (7 / 9 + 2 / 3 * Real.cos (2 * Real.pi * (1 / 2 - t)))) := by ring
  have hM_le_int : M ≤ ∫ t in (0 : ℝ)..(1 / 2), ‖h' t‖ := by
    have hint_norm : IntervalIntegrable (fun t ↦ ‖h' t‖) volume 0 (1 / 2) :=
      hh'_cont.norm.intervalIntegrable 0 (1 / 2)
    rcases ha with h0 | hhalf
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hderiv t) (hh'_cont.intervalIntegrable 0 x₀)
      rw [h0, sub_zero] at hftc
      exact le_trans (by calc M = ‖∫ t in (0 : ℝ)..x₀, h' t‖ := by rw [hftc]
        _ ≤ ∫ t in (0 : ℝ)..x₀, ‖h' t‖ := intervalIntegral.norm_integral_le_integral_norm hx₀.1)
        (intervalIntegral.integral_mono_interval le_rfl hx₀.1 hx₀.2
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_norm)
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hderiv t) (hh'_cont.intervalIntegrable x₀ (1 / 2))
      rw [hhalf, zero_sub] at hftc
      have hx0_eq : h x₀ = -(∫ t in x₀..(1 / 2), h' t) := by linear_combination hftc
      exact le_trans
        (by
          calc M = ‖∫ t in x₀..(1 / 2), h' t‖ := by
                rw [show M = ‖h x₀‖ from rfl, hx0_eq, norm_neg]
            _ ≤ ∫ t in x₀..(1 / 2), ‖h' t‖ := intervalIntegral.norm_integral_le_integral_norm hx₀.2)
        (intervalIntegral.integral_mono_interval hx₀.1 hx₀.2 le_rfl
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_norm)
  have hint_ker : IntervalIntegrable
      (fun t ↦ M * Real.pi ^ 2 *
        ((1 / 2 - t) * (7 / 9 + 2 / 3 * Real.cos (2 * Real.pi * (1 / 2 - t)))))
      volume 0 (1 / 2) := by
    have hu : Continuous (fun t : ℝ ↦ 1 / 2 - t) := continuous_const.sub continuous_id
    exact ((hu.mul (continuous_const.add (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul hu))))).const_mul
      (M * Real.pi ^ 2)).intervalIntegrable 0 (1 / 2)
  have hint_bound : ∫ t in (0 : ℝ)..(1 / 2), ‖h' t‖ ≤ M * (7 * Real.pi ^ 2 / 72 - 1 / 3) := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (hh'_cont.norm.intervalIntegrable 0 (1 / 2)) hint_ker hh'_bound
    rw [intervalIntegral.integral_const_mul, ce_pi_kernel_integral] at hmono
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rwa [show M * Real.pi ^ 2 * (7 / 72 - 1 / (3 * Real.pi ^ 2)) =
      M * (7 * Real.pi ^ 2 / 72 - 1 / 3) by field_simp] at hmono
  have hM_zero : M = 0 := by
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have hcoeff : 7 * Real.pi ^ 2 / 72 - 1 / 3 < 1 := by linarith
    have hM_nonneg : 0 ≤ M := norm_nonneg (h x₀)
    nlinarith
  have h_zero_half : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), h x = 0 := fun x hx ↦
    norm_le_zero_iff.mp (hM_zero ▸ hx₀_max hx)
  have h_zero_cell : ∀ x ∈ Set.Icc (0 : ℝ) 1, h x = 0 := fun x hx ↦ by
    by_cases hx_half : x ≤ 1 / 2
    · exact h_zero_half x ⟨hx.1, hx_half⟩
    · have h1x := h_zero_half (1 - x) ⟨by linarith [hx.2], by linarith⟩
      rcases hpar with hsym | hanti
      · rw [(isSymmetricCellFn_iff.mp hsym x).symm, h1x]
      · exact neg_eq_zero.mp (h1x ▸ (isAntisymmetricCellFn_iff.mp hanti x).symm)
  intro x
  have hnorm_per : ∀ y : ℝ, ‖h (y + 1)‖ = ‖h y‖ := fun y ↦ by rw [hper, norm_neg]
  have hrem : x - (⌊x⌋ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x),
      le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x))⟩
  have hnorm_zero : ‖h x‖ = 0 := by
    have hshift := periodic_int_shift (g := fun y ↦ ‖h y‖) hnorm_per ⌊x⌋ (x - (⌊x⌋ : ℝ))
    rw [sub_add_cancel, h_zero_cell _ hrem, norm_zero] at hshift
    exact hshift
  exact norm_eq_zero.mp hnorm_zero

/-- Non-degeneracy of the `κ = π` eigenvalue `π^2` of `cePermittivity`. -/
theorem ce_kappa_pi_nondegenerate (v v' : ℝ → ℂ)
    (hv : IsBlochEigenmode 1 cePermittivity Real.pi Real.pi ((Real.pi : ℂ) ^ 2) v v') :
    ∃ c : ℂ, v = fun x ↦ c * ceModePi x := by
  have hεsym := cePermittivity_sym Real.pi
  have hv_refl := isBlochEigenmode_parityOp_at_edges hεsym
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) hv
  rw [isBlochEigenmode_def] at hv hv_refl
  obtain ⟨_, _, _, hv_d, hdiff, hv_qp, hv_eig⟩ := hv
  obtain ⟨_, _, _, hpr_d, hv_refl_diff, hpr_qp, hpr_eig⟩ := hv_refl
  let g_even : ℝ → ℂ := fun x ↦ (1 / 2 : ℂ) * v x + (1 / 2 : ℂ) * parityOp v x
  let g_even' : ℝ → ℂ := fun x ↦ (1 / 2 : ℂ) * v' x + (1 / 2 : ℂ) * (-parityOp v' x)
  obtain ⟨he_d, he_diff, he_eig, he_qp⟩ := ce_linear_comb_props (1 / 2 : ℂ) (1 / 2 : ℂ)
    hv_d hpr_d hdiff hv_refl_diff hv_eig hpr_eig hv_qp hpr_qp
  have he_sym : IsSymmetricCellFn g_even := isSymmetricCellFn_iff.mpr fun x ↦ by
    simp only [g_even, parityOp_apply, sub_sub_cancel]; ring
  have hexp : Complex.exp (Complex.I * Real.pi) = -1 := by rw [mul_comm, Complex.exp_pi_mul_I]
  have he_per : ∀ x : ℝ, g_even (x + 1) = -g_even x := fun x ↦ by
    have h1 := ((isQuasiPeriodic_def _ _ _).mp he_qp x).1; rw [hexp, neg_one_mul] at h1; exact h1
  have he_deriv_half : g_even' (1 / 2) = 0 := by simp only [g_even', parityOp_apply]; norm_num
  have he_zero := ce_pi_zero_of_zero_bc he_d he_diff he_eig he_per (Or.inl he_sym)
    (Or.inl (pi_quasiPeriodic_sym_val_zero he_qp he_sym)) he_deriv_half
  let g_odd : ℝ → ℂ := fun x ↦ (1 / 2 : ℂ) * v x + (-(1 / 2 : ℂ)) * parityOp v x
  let g_odd' : ℝ → ℂ := fun x ↦ (1 / 2 : ℂ) * v' x + (-(1 / 2 : ℂ)) * (-parityOp v' x)
  obtain ⟨ho_d, ho_diff, ho_eig, ho_qp⟩ := ce_linear_comb_props (1 / 2 : ℂ) (-(1 / 2 : ℂ))
    hv_d hpr_d hdiff hv_refl_diff hv_eig hpr_eig hv_qp hpr_qp
  have huπ_half_ne : ceModePiDeriv (1 / 2) ≠ 0 := by
    rw [ceModePiDeriv_apply, show (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) by
      push_cast; ring, show (3 * Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) =
      ((Real.pi / 2 : ℂ) + Real.pi) by push_cast; ring, Complex.sin_add_pi,
      Complex.sin_pi_div_two, show -(Real.pi : ℂ) * 1 + (3 * Real.pi / 10 : ℂ) * (-1) =
      -(13 / 10 : ℂ) * (Real.pi : ℂ) by ring]
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  let c : ℂ := g_odd' (1 / 2) / ceModePiDeriv (1 / 2)
  let h : ℝ → ℂ := fun x ↦ 1 * g_odd x + (-c) * ceModePi x
  let h' : ℝ → ℂ := fun x ↦ 1 * g_odd' x + (-c) * ceModePiDeriv x
  obtain ⟨hh_d, hh_diff, hh_eig, hh_qp⟩ := ce_linear_comb_props (1 : ℂ) (-c)
    ho_d ceModePi_hasDerivAt ho_diff (fun x ↦ (ceModePi_flux_hasDerivAt x).differentiableAt)
    ho_eig ((isBlochEigenmode_def _ _ _ _ _ _ _).mp ceModePi_isBlochEigenmode).2.2.2.2.2.2
    ho_qp ceModePi_isQuasiPeriodic
  have hh_anti : IsAntisymmetricCellFn h := isAntisymmetricCellFn_iff.mpr fun x ↦ by
    have hpi := isAntisymmetricCellFn_iff.mp ceModePi_anti x
    simp only [h, g_odd, parityOp_apply, sub_sub_cancel, hpi]; ring
  have hh_per : ∀ x : ℝ, h (x + 1) = -h x := fun x ↦ by
    have h1 := ((isQuasiPeriodic_def _ _ _).mp hh_qp x).1; rw [hexp, neg_one_mul] at h1; exact h1
  have hh_half : h (1 / 2) = 0 := by
    have h1 := isAntisymmetricCellFn_iff.mp hh_anti (1 / 2); norm_num at h1
    exact (mul_eq_zero.mp (by linear_combination h1 : (2 : ℂ) * h (1 / 2) = 0)).resolve_left
      (by norm_num)
  have hh_zero := ce_pi_zero_of_zero_bc hh_d hh_diff hh_eig hh_per (Or.inr hh_anti)
    (Or.inr hh_half) (by dsimp [h', c]; field_simp [huπ_half_ne]; ring)
  refine ⟨c, funext fun x ↦ ?_⟩
  have h1 := he_zero x; have h2 := hh_zero x
  linear_combination h1 + h2

/-- Non-degenerate smooth mirror-symmetric counterexample showing that even when `ε` is strictly
positive, `1`-periodic, and mirror-symmetric and both band-edge eigenvalues (`λ = 0` at `κ = 0` and
`λ = π²` at `κ = π`) are non-degenerate, opposite mirror parities (`u₀` symmetric, `uπ`
anti-symmetric) can satisfy `u₀(0) = 1 ≠ 0` and `uπ(0) = 9/10 ≠ 0`. -/
theorem counterexample_lemma_u_u_deriv_nondegenerate :
    (∀ x ω : ℝ, 0 < cePermittivity x ω) ∧
      (∀ ω : ℝ, IsSymmetricCellFn (fun y ↦ cePermittivity y ω)) ∧
      (∀ x ω : ℝ, cePermittivity (x + 1) ω = cePermittivity x ω) ∧
      IsBlochEigenmode 1 cePermittivity 0 0 0 ceModeZero ceModeZeroDeriv ∧
      (∀ v v' : ℝ → ℂ, IsBlochEigenmode 1 cePermittivity 0 0 0 v v' →
        ∃ c : ℂ, v = fun x ↦ c * ceModeZero x) ∧
      IsBlochEigenmode 1 cePermittivity Real.pi Real.pi ((Real.pi : ℂ) ^ 2)
        ceModePi ceModePiDeriv ∧
      (∀ v v' : ℝ → ℂ,
        IsBlochEigenmode 1 cePermittivity Real.pi Real.pi ((Real.pi : ℂ) ^ 2) v v' →
        ∃ c : ℂ, v = fun x ↦ c * ceModePi x) ∧
      IsSymmetricCellFn ceModeZero ∧ IsAntisymmetricCellFn ceModePi ∧
      ceModeZero 0 = 1 ∧ ceModePi 0 = 9 / 10 ∧
      ceModeZeroDeriv 0 = 0 ∧ ceModePiDeriv 0 = 0 ∧
      ¬ ((ceModePi 0 = 0 ∧ ceModeZeroDeriv 0 = 0) ∨
        (ceModeZero 0 = 0 ∧ ceModePiDeriv 0 = 0)) := by
  have hu0_0 : ceModeZero 0 = 1 := ceModeZero_apply 0
  have hupi_0 : ceModePi 0 = 9 / 10 := by
    simp only [ceModePi_apply, Complex.ofReal_zero, mul_zero, Complex.cos_zero]; norm_num
  refine ⟨cePermittivity_pos, cePermittivity_sym, cePermittivity_periodic,
    ceModeZero_isBlochEigenmode, ce_kappa_zero_nondegenerate,
    ceModePi_isBlochEigenmode, ce_kappa_pi_nondegenerate,
    isSymmetricCellFn_iff.mpr fun _ ↦ rfl, ceModePi_anti,
    hu0_0, hupi_0, ceModeZeroDeriv_apply 0,
    by simp only [ceModePiDeriv_apply, Complex.ofReal_zero, mul_zero, Complex.sin_zero, add_zero],
    ?_⟩
  rw [hu0_0, hupi_0]; norm_num

end Papers.arxiv_2311_05998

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

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Papers.arxiv_2311_05998.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Surface Impedance Properties and Wronskian Monotonicity

This module formalizes Sections 3.4, 3.5.1, 3.5.2, and Appendix A.1 of Alexopoulos and Davies
(`arXiv:2311.05998`), together with the flux-continuous piecewise-`C¹` Helmholtz Wronskian
monotonicity framework and reusable band-gap interval/endpoint helpers:

1. **Bulk topological index**: `bulkIndex` (`±1`) from unit-cell mirror
   parity and real/complex parity bridge lemmas.
2. **Band-edge surface impedance evaluation**: vanishing and pole
   behavior of `Z⁻`, `Z⁺` at `κ = 0` and `κ = π`.
3. **Strict frequency decrease of surface impedances (`\label{thm:Z:decrease}`, Appendix A.1)**:
   `impedanceWronskian`, half-line integration bounds, pointwise negative frequency derivatives
   and strict anti-monotonicity wired to the Helmholtz PDE, plus a dispersive non-vacuity witness.
4. **Flux-continuous piecewise-`C¹` Wronskian monotonicity**: `fluxWronskian`, finite-exception
   FTC `integral_eq_sub_of_hasDerivAt_off_finite`, half-line Wronskian sign bounds across
   locally-finite interface sets `S`, and pointwise derivative / strict anti-monotonicity theorems.
5. **Band-gap sign and intermediate-value helpers**: positivity/negativity on open band-gap
   intervals and uniqueness of roots for continuous strictly anti-monotone functions.

## Main definitions

* `Papers.arxiv_2311_05998.impedanceWronskian`, `Papers.arxiv_2311_05998.fluxWronskian`

## Main results

* `Papers.arxiv_2311_05998.bulkIndex_eq_one_of_sym`, `bulkIndex_eq_neg_one_of_antisym`,
  `impedance_eval_at_band_edges_of_same_parity`
* `Papers.arxiv_2311_05998.hasDerivAt_impedanceWronskian`,
  `hasDerivAt_freqSurfaceImpedancePlus_neg_of_helmholtz`,
  `hasDerivAt_freqSurfaceImpedanceMinus_neg_of_helmholtz`,
  `freqSurfaceImpedancePlus_strictAntiOn_of_helmholtz`,
  `freqSurfaceImpedanceMinus_strictAntiOn_of_helmholtz`,
  `nonvacuity_freqSurfaceImpedancePlus_strictAntiOn_of_helmholtz`
* `Papers.arxiv_2311_05998.hasDerivAt_fluxWronskian`,
  `integral_eq_sub_of_hasDerivAt_off_finite`, `fluxWronskian_zero_neg_right`,
  `fluxWronskian_zero_pos_left`, `hasDerivAt_fluxImpedancePlus_neg_of_helmholtz`,
  `hasDerivAt_fluxImpedanceMinus_neg_of_helmholtz`,
  `fluxImpedancePlus_strictAntiOn_of_helmholtz`, `fluxImpedanceMinus_strictAntiOn_of_helmholtz`
* `Papers.arxiv_2311_05998.strictly_pos_on_Ioo_of_strictAntiOn_tendsto_nonneg`,
  `strictly_neg_on_Ioo_of_strictAntiOn_tendsto_nonpos`,
  `existsUnique_zero_of_continuousOn_strictAntiOn`

## References

- K. Alexopoulos and B. Davies, *Topologically protected modes in dispersive materials: the case
  of undamped systems*, `arXiv:2311.05998`, Sections 3.4–3.5 and Appendix A.1.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2311_05998

/-! ### Section 3.4: Bulk Topological Index -/

/-- If the lower band-edge mode `u_edge` is mirror-symmetric (`𝒫 u_edge = u_edge`), then its bulk
topological index equals `+1`. -/
theorem bulkIndex_eq_one_of_sym {E : Type*} {u_edge : ℝ → E}
    (hsym : IsSymmetricCellFn u_edge) :
    bulkIndex u_edge = 1 := by
  classical
  rw [isSymmetricCellFn_def] at hsym
  rw [bulkIndex_def, ite_eq_left_iff]
  intro hne
  exact absurd hsym hne

/-- If `u_edge` is nontrivial and mirror-antisymmetric (`𝒫 u_edge = -u_edge`), then its bulk
topological index equals `-1`. -/
theorem bulkIndex_eq_neg_one_of_antisym {E : Type*} [AddGroup E] [IsAddTorsionFree E]
    {u_edge : ℝ → E} (hne : ∃ x : ℝ, u_edge x ≠ 0) (hanti : IsAntisymmetricCellFn u_edge) :
    bulkIndex u_edge = -1 := by
  classical
  rw [isAntisymmetricCellFn_def] at hanti
  rw [bulkIndex_def, ite_eq_right_iff]
  intro heq
  obtain ⟨x, hx⟩ := hne
  have hval : -u_edge x = u_edge x := congr_fun (hanti.symm.trans heq) x
  have htwo : 2 • u_edge x = 0 := by
    rw [two_nsmul]
    exact eq_neg_iff_add_eq_zero.mp hval.symm
  exact False.elim (hx ((nsmul_eq_zero_iff.mp htwo).resolve_right (by decide)))

/-- Every bulk topological index belongs to `{1, -1}`. -/
theorem bulkIndex_mem_pair {E : Type*} (u_edge : ℝ → E) :
    bulkIndex u_edge = 1 ∨ bulkIndex u_edge = -1 := by
  rw [bulkIndex_def]
  split_ifs <;> simp

/-- The sum of two bulk topological indices vanishes if and only if they are negatives of each
other. -/
theorem bulkIndex_add_eq_zero_iff {E₁ E₂ : Type*} (u_A : ℝ → E₁) (u_B : ℝ → E₂) :
    bulkIndex u_A + bulkIndex u_B = 0 ↔ bulkIndex u_A = -bulkIndex u_B :=
  add_eq_zero_iff_eq_neg

/-- When the sum of two bulk topological indices in `{1, -1}` is nonzero, the two indices are
equal. -/
theorem bulkIndex_eq_of_add_ne_zero {E₁ E₂ : Type*} (u_A : ℝ → E₁) (u_B : ℝ → E₂)
    (hne : bulkIndex u_A + bulkIndex u_B ≠ 0) :
    bulkIndex u_A = bulkIndex u_B := by
  rcases bulkIndex_mem_pair u_A with hA | hA <;>
    rcases bulkIndex_mem_pair u_B with hB | hB <;>
    omega

/-- When the sum of two bulk topological indices in `{1, -1}` vanishes, one equals `1` and the
other equals `-1`. -/
theorem bulkIndex_cases_of_add_eq_zero {E₁ E₂ : Type*} (u_A : ℝ → E₁) (u_B : ℝ → E₂)
    (hsum : bulkIndex u_A + bulkIndex u_B = 0) :
    (bulkIndex u_A = 1 ∧ bulkIndex u_B = -1) ∨ (bulkIndex u_A = -1 ∧ bulkIndex u_B = 1) := by
  rcases bulkIndex_mem_pair u_A with hA | hA <;>
    rcases bulkIndex_mem_pair u_B with hB | hB <;>
    omega

private theorem bulkIndex_eq_neg_one_of_not_sym {E : Type*} {u_edge : ℝ → E}
    (hnot : ¬ IsSymmetricCellFn u_edge) :
    bulkIndex u_edge = -1 := by
  classical
  rw [isSymmetricCellFn_def] at hnot
  rw [bulkIndex_def, ite_eq_right_iff]
  intro heq
  exact absurd heq hnot

/-- A real-valued function on `ℝ` is mirror-symmetric as a `ℂ`-valued function if and only if it
is mirror-symmetric as an `ℝ`-valued function. -/
theorem isSymmetricCellFn_ofReal_iff (f : ℝ → ℝ) :
    IsSymmetricCellFn (fun x ↦ (f x : ℂ)) ↔ IsSymmetricCellFn f := by
  simp only [isSymmetricCellFn_iff, Complex.ofReal_inj]

/-- A real-valued function on `ℝ` is mirror-antisymmetric as a `ℂ`-valued function if and only if
it is mirror-antisymmetric as an `ℝ`-valued function. -/
theorem isAntisymmetricCellFn_ofReal_iff (f : ℝ → ℝ) :
    IsAntisymmetricCellFn (fun x ↦ (f x : ℂ)) ↔ IsAntisymmetricCellFn f := by
  simp only [isAntisymmetricCellFn_iff, ← Complex.ofReal_neg, Complex.ofReal_inj]

/-- Taking the real part preserves unit-cell mirror symmetry. -/
theorem isSymmetricCellFn_re_of {f : ℝ → ℂ} (hsym : IsSymmetricCellFn f) :
    IsSymmetricCellFn (fun x ↦ (f x).re) := by
  rw [isSymmetricCellFn_iff] at hsym ⊢
  intro x
  rw [hsym x]

/-- Taking the real part preserves unit-cell mirror antisymmetry. -/
theorem isAntisymmetricCellFn_re_of {f : ℝ → ℂ} (hanti : IsAntisymmetricCellFn f) :
    IsAntisymmetricCellFn (fun x ↦ (f x).re) := by
  rw [isAntisymmetricCellFn_iff] at hanti ⊢
  intro x
  rw [hanti x, Complex.neg_re]

/-- Embedding a real-valued mode into `ℂ` preserves its bulk topological index. -/
theorem bulkIndex_ofReal_eq (f : ℝ → ℝ) :
    bulkIndex (fun x ↦ (f x : ℂ)) = bulkIndex f := by
  by_cases h : IsSymmetricCellFn f
  · rw [bulkIndex_eq_one_of_sym ((isSymmetricCellFn_ofReal_iff f).mpr h),
      bulkIndex_eq_one_of_sym h]
  · rw [bulkIndex_eq_neg_one_of_not_sym (fun hc ↦ h ((isSymmetricCellFn_ofReal_iff f).mp hc)),
      bulkIndex_eq_neg_one_of_not_sym h]

/-- Scaling a real-valued mode by a nonzero complex constant `c` preserves its bulk topological
index. -/
theorem bulkIndex_eq_of_smul_real {c : ℂ} (hc : c ≠ 0) {f : ℝ → ℂ} {g : ℝ → ℝ}
    (hfg : f = fun x ↦ c * (g x : ℂ)) :
    bulkIndex f = bulkIndex g := by
  have hiff : IsSymmetricCellFn f ↔ IsSymmetricCellFn g := by
    rw [isSymmetricCellFn_iff, isSymmetricCellFn_iff, hfg]
    refine forall_congr' fun x ↦ ?_
    constructor
    · intro h
      exact Complex.ofReal_inj.mp (mul_left_cancel₀ hc h)
    · intro h
      dsimp only
      rw [h]
  by_cases hg : IsSymmetricCellFn g
  · rw [bulkIndex_eq_one_of_sym (hiff.mpr hg), bulkIndex_eq_one_of_sym hg]
  · rw [bulkIndex_eq_neg_one_of_not_sym (fun hf ↦ hg (hiff.mp hf)),
      bulkIndex_eq_neg_one_of_not_sym hg]

/-! ### Section 3.5.1: Band-Edge Surface Impedance Evaluation -/

private theorem deriv_reflect_at_zero {u u' : ℝ → ℝ} (hderiv : ∀ x : ℝ, HasDerivAt u (u' x) x) :
    HasDerivAt (fun x ↦ u (1 - x)) (-u' 1) 0 := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
  have h2 : HasDerivAt u (u' ((1 : ℝ) - 0)) ((1 : ℝ) - 0) := hderiv ((1 : ℝ) - 0)
  have hcomp := HasDerivAt.comp (0 : ℝ) h2 h1
  simpa only [Function.comp_def, sub_zero, mul_neg, mul_one] using hcomp

/-- At `κ = 0` (`1`-periodic mode), an antisymmetric mode satisfies `u(0) = 0` and `u'(0) ≠ 0`,
so both surface impedances vanish: `Z⁻_0(ω) = 0` and `Z⁺_0(ω) = 0`. -/
theorem impedance_zero_edge_of_antisym (ε₁ : ℝ → ℝ) {u u' : ℝ → ℝ} (ω : ℝ)
    (hu_cont : ContinuousAt u 0)
    (hnondeg : u 0 ≠ 0 ∨ u' 0 ≠ 0)
    (hper_u : ∀ x : ℝ, u (x + 1) = u x)
    (hanti : IsAntisymmetricCellFn u) :
    u 0 = 0 ∧ u' 0 ≠ 0 ∧
      surfaceImpedanceMinus ε₁ u u' 0 ω = 0 ∧
      surfaceImpedancePlus ε₁ u u' 0 ω = 0 := by
  rw [isAntisymmetricCellFn_iff] at hanti
  have hu1_anti : u 1 = -u 0 := by simpa using hanti 0
  have hu1_per : u 1 = u 0 := by simpa using hper_u 0
  have hu0 : u 0 = 0 := by linarith
  have hu'0 : u' 0 ≠ 0 := hnondeg.resolve_left (not_not.mpr hu0)
  have hlim_left : ConservationLaw.leftLimit u 0 = 0 :=
    (ConservationLaw.leftLimit_eq_of_continuousAt hu_cont).trans hu0
  have hlim_right : ConservationLaw.rightLimit u 0 = 0 :=
    (ConservationLaw.rightLimit_eq_of_continuousAt hu_cont).trans hu0
  refine ⟨hu0, hu'0, ?_, ?_⟩
  · rw [surfaceImpedanceMinus_def, hlim_left, zero_div, neg_zero]
  · rw [surfaceImpedancePlus_def, hlim_right, zero_div]

/-- At `κ = 0` (`1`-periodic mode), a symmetric mode satisfies `u'(0) = 0` and `u(0) ≠ 0`, so the
impedance denominators `(1 / ε₁(ω)) u'(0⁻)` and `(1 / ε₁(ω)) u'(0⁺)` vanish (`Z^±_0 = ±∞`). -/
theorem impedance_pole_edge_of_sym (ε₁ : ℝ → ℝ) {u u' : ℝ → ℝ} (ω : ℝ)
    (hu'_cont : ContinuousAt u' 0)
    (hnondeg : u 0 ≠ 0 ∨ u' 0 ≠ 0)
    (hderiv : ∀ x : ℝ, HasDerivAt u (u' x) x)
    (hper_u' : ∀ x : ℝ, u' (x + 1) = u' x)
    (hsym : IsSymmetricCellFn u) :
    u' 0 = 0 ∧ u 0 ≠ 0 ∧
      (1 / ε₁ ω) * ConservationLaw.leftLimit u' 0 = 0 ∧
      (1 / ε₁ ω) * ConservationLaw.rightLimit u' 0 = 0 := by
  rw [isSymmetricCellFn_iff] at hsym
  have hrefl : HasDerivAt (fun x ↦ u (1 - x)) (-u' 1) 0 := deriv_reflect_at_zero hderiv
  have heq_fn : (fun x ↦ u (1 - x)) = u := funext hsym
  rw [heq_fn] at hrefl
  have hu'1_sym : -u' 1 = u' 0 := hrefl.unique (hderiv 0)
  have hu'1_per : u' 1 = u' 0 := by simpa using hper_u' 0
  have hu'0 : u' 0 = 0 := by linarith
  have hu0 : u 0 ≠ 0 := hnondeg.resolve_right (not_not.mpr hu'0)
  have hlim_left : ConservationLaw.leftLimit u' 0 = 0 :=
    (ConservationLaw.leftLimit_eq_of_continuousAt hu'_cont).trans hu'0
  have hlim_right : ConservationLaw.rightLimit u' 0 = 0 :=
    (ConservationLaw.rightLimit_eq_of_continuousAt hu'_cont).trans hu'0
  refine ⟨hu'0, hu0, ?_, ?_⟩
  · rw [hlim_left, mul_zero]
  · rw [hlim_right, mul_zero]

/-- At `κ = π` (`1`-antiperiodic mode), a symmetric mode satisfies `u(0) = 0` and `u'(0) ≠ 0`, so
both surface impedances vanish: `Z⁻_π(ω) = 0` and `Z⁺_π(ω) = 0`. -/
theorem impedance_pi_edge_of_sym (ε₁ : ℝ → ℝ) {u u' : ℝ → ℝ} (ω : ℝ)
    (hu_cont : ContinuousAt u 0)
    (hnondeg : u 0 ≠ 0 ∨ u' 0 ≠ 0)
    (hanti_u : ∀ x : ℝ, u (x + 1) = -u x)
    (hsym : IsSymmetricCellFn u) :
    u 0 = 0 ∧ u' 0 ≠ 0 ∧
      surfaceImpedanceMinus ε₁ u u' 0 ω = 0 ∧
      surfaceImpedancePlus ε₁ u u' 0 ω = 0 := by
  rw [isSymmetricCellFn_iff] at hsym
  have hu1_sym : u 1 = u 0 := by simpa using hsym 0
  have hu1_anti : u 1 = -u 0 := by simpa using hanti_u 0
  have hu0 : u 0 = 0 := by linarith
  have hu'0 : u' 0 ≠ 0 := hnondeg.resolve_left (not_not.mpr hu0)
  have hlim_left : ConservationLaw.leftLimit u 0 = 0 :=
    (ConservationLaw.leftLimit_eq_of_continuousAt hu_cont).trans hu0
  have hlim_right : ConservationLaw.rightLimit u 0 = 0 :=
    (ConservationLaw.rightLimit_eq_of_continuousAt hu_cont).trans hu0
  refine ⟨hu0, hu'0, ?_, ?_⟩
  · rw [surfaceImpedanceMinus_def, hlim_left, zero_div, neg_zero]
  · rw [surfaceImpedancePlus_def, hlim_right, zero_div]

/-- At `κ = π` (`1`-antiperiodic mode), an antisymmetric mode satisfies `u'(0) = 0` and `u(0) ≠ 0`,
so the impedance denominators `(1 / ε₁(ω)) u'(0⁻)` and `(1 / ε₁(ω)) u'(0⁺)` vanish
(`Z^±_π = ±∞`). -/
theorem impedance_pi_pole_of_antisym (ε₁ : ℝ → ℝ) {u u' : ℝ → ℝ} (ω : ℝ)
    (hu'_cont : ContinuousAt u' 0)
    (hnondeg : u 0 ≠ 0 ∨ u' 0 ≠ 0)
    (hderiv : ∀ x : ℝ, HasDerivAt u (u' x) x)
    (hanti_u' : ∀ x : ℝ, u' (x + 1) = -u' x)
    (hanti : IsAntisymmetricCellFn u) :
    u' 0 = 0 ∧ u 0 ≠ 0 ∧
      (1 / ε₁ ω) * ConservationLaw.leftLimit u' 0 = 0 ∧
      (1 / ε₁ ω) * ConservationLaw.rightLimit u' 0 = 0 := by
  rw [isAntisymmetricCellFn_iff] at hanti
  have hrefl : HasDerivAt (fun x ↦ u (1 - x)) (-u' 1) 0 := deriv_reflect_at_zero hderiv
  have heq_fn : (fun x ↦ u (1 - x)) = -u := funext hanti
  rw [heq_fn] at hrefl
  have hu'1_anti_sym : -u' 1 = -u' 0 := hrefl.unique (hderiv 0).neg
  have hu'1_anti : u' 1 = -u' 0 := by simpa using hanti_u' 0
  have hu'0 : u' 0 = 0 := by linarith
  have hu0 : u 0 ≠ 0 := hnondeg.resolve_right (not_not.mpr hu'0)
  have hlim_left : ConservationLaw.leftLimit u' 0 = 0 :=
    (ConservationLaw.leftLimit_eq_of_continuousAt hu'_cont).trans hu'0
  have hlim_right : ConservationLaw.rightLimit u' 0 = 0 :=
    (ConservationLaw.rightLimit_eq_of_continuousAt hu'_cont).trans hu'0
  refine ⟨hu'0, hu0, ?_, ?_⟩
  · rw [hlim_left, mul_zero]
  · rw [hlim_right, mul_zero]

/-- **Lemma 3.11**: when the band-edge modes `(u₀, u₀')` at `κ = 0` and
`(uπ, uπ')` at `κ = π` share the same unit-cell parity, either `Z^±_0 = ±∞` and `Z^±_π = 0`, or
`Z^±_0 = 0` and `Z^±_π = ±∞`. -/
theorem impedance_eval_at_band_edges_of_same_parity (ε₁ : ℝ → ℝ)
    {u₀ u₀' uπ uπ' : ℝ → ℝ} (ω : ℝ)
    (h0_u_cont : ContinuousAt u₀ 0) (h0_u'_cont : ContinuousAt u₀' 0)
    (h0_nondeg : u₀ 0 ≠ 0 ∨ u₀' 0 ≠ 0)
    (h0_deriv : ∀ x : ℝ, HasDerivAt u₀ (u₀' x) x)
    (h0_per_u : ∀ x : ℝ, u₀ (x + 1) = u₀ x)
    (h0_per_u' : ∀ x : ℝ, u₀' (x + 1) = u₀' x)
    (hpi_u_cont : ContinuousAt uπ 0)
    (hpi_u'_cont : ContinuousAt uπ' 0)
    (hpi_nondeg : uπ 0 ≠ 0 ∨ uπ' 0 ≠ 0)
    (hpi_deriv : ∀ x : ℝ, HasDerivAt uπ (uπ' x) x)
    (hpi_anti_u : ∀ x : ℝ, uπ (x + 1) = -uπ x)
    (hpi_anti_u' : ∀ x : ℝ, uπ' (x + 1) = -uπ' x)
    (hparity : (IsSymmetricCellFn u₀ ∧ IsSymmetricCellFn uπ) ∨
      (IsAntisymmetricCellFn u₀ ∧ IsAntisymmetricCellFn uπ)) :
    (u₀' 0 = 0 ∧ u₀ 0 ≠ 0 ∧
      surfaceImpedanceMinus ε₁ uπ uπ' 0 ω = 0 ∧
      surfaceImpedancePlus ε₁ uπ uπ' 0 ω = 0) ∨
    (surfaceImpedanceMinus ε₁ u₀ u₀' 0 ω = 0 ∧
      surfaceImpedancePlus ε₁ u₀ u₀' 0 ω = 0 ∧
      uπ' 0 = 0 ∧ uπ 0 ≠ 0) := by
  rcases hparity with ⟨hsym0, hsympi⟩ | ⟨hanti0, hantipi⟩
  · left
    obtain ⟨h1, h2, _⟩ :=
      impedance_pole_edge_of_sym ε₁ ω h0_u'_cont h0_nondeg h0_deriv h0_per_u' hsym0
    obtain ⟨_, _, h3, h4⟩ :=
      impedance_pi_edge_of_sym ε₁ ω hpi_u_cont hpi_nondeg hpi_anti_u hsympi
    exact ⟨h1, h2, h3, h4⟩
  · right
    obtain ⟨_, _, h1, h2⟩ :=
      impedance_zero_edge_of_antisym ε₁ ω h0_u_cont h0_nondeg h0_per_u hanti0
    obtain ⟨h3, h4, _⟩ :=
      impedance_pi_pole_of_antisym ε₁ ω hpi_u'_cont hpi_nondeg hpi_deriv hpi_anti_u' hantipi
    exact ⟨h1, h2, h3, h4⟩

/-! ### Section 3.5.2 & Appendix A.1: Strict Frequency Decrease of Surface Impedances -/

/-- Dispersive Wronskian `\eqref{eq:Wronskian}`:
`𝒲(x) := E(x) u'(x) ϕ(x) - u(x) ((∂_ω E)(x) u'(x) + E(x) ϕ'(x))`. -/
def impedanceWronskian (E dE_dω u u' ϕ ϕ' : ℝ → ℝ) (x : ℝ) : ℝ :=
  E x * u' x * ϕ x - u x * (dE_dω x * u' x + E x * ϕ' x)

/-- Definitional unfolding of `impedanceWronskian`. -/
theorem impedanceWronskian_def (E dE_dω u u' ϕ ϕ' : ℝ → ℝ) :
    impedanceWronskian E dE_dω u u' ϕ ϕ' =
      fun x ↦ E x * u' x * ϕ x - u x * (dE_dω x * u' x + E x * ϕ' x) := by
  ext x; unfold impedanceWronskian; rfl

/-- Pointwise evaluation of `impedanceWronskian`. -/
@[simp, grind =]
theorem impedanceWronskian_apply (E dE_dω u u' ϕ ϕ' : ℝ → ℝ) (x : ℝ) :
    impedanceWronskian E dE_dω u u' ϕ ϕ' x =
      E x * u' x * ϕ x - u x * (dE_dω x * u' x + E x * ϕ' x) := by
  unfold impedanceWronskian; rfl

/-- Spatial derivative identity `\eqref{eq:Wronskian:deriv}`:
`𝒲'(x) = 2 μ₀ ω u(x)^2 - u'(x)^2 (∂_ω E)(x)` along solutions of the Helmholtz equation and its
frequency-differentiated counterpart. -/
theorem hasDerivAt_impedanceWronskian {E dE_dω u u' ϕ ϕ' : ℝ → ℝ} {μ₀ ω x : ℝ}
    (hu : HasDerivAt u (u' x) x)
    (hϕ : HasDerivAt ϕ (ϕ' x) x)
    (hhelm : HasDerivAt (fun y ↦ E y * u' y) (-μ₀ * ω ^ 2 * u x) x)
    (hhelm_deriv : HasDerivAt (fun y ↦ dE_dω y * u' y + E y * ϕ' y)
      (-2 * μ₀ * ω * u x - μ₀ * ω ^ 2 * ϕ x) x) :
    HasDerivAt (impedanceWronskian E dE_dω u u' ϕ ϕ')
      (2 * μ₀ * ω * u x ^ 2 - u' x ^ 2 * dE_dω x) x := by
  have h1 : HasDerivAt (fun y ↦ E y * u' y * ϕ y)
      ((-μ₀ * ω ^ 2 * u x) * ϕ x + (E x * u' x) * ϕ' x) x := hhelm.mul hϕ
  have h2 : HasDerivAt (fun y ↦ u y * (dE_dω y * u' y + E y * ϕ' y))
      (u' x * (dE_dω x * u' x + E x * ϕ' x) +
        u x * (-2 * μ₀ * ω * u x - μ₀ * ω ^ 2 * ϕ x)) x := hu.mul hhelm_deriv
  rw [impedanceWronskian_def]
  convert h1.sub h2 using 1
  ring

/-- Integrating `𝒲'` on `[0, +∞)` yields `𝒲(0) < 0` when `𝒲(x) → 0` as `x → +∞`, `μ₀ > 0`,
`ω > 0`, `∫_0^∞ u^2 > 0`, and `∂_ω E ≤ 0` on `(0, +∞)`. -/
theorem impedanceWronskian_zero_neg_right {E dE_dω u u' ϕ ϕ' : ℝ → ℝ} {μ₀ ω : ℝ}
    (hW_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (impedanceWronskian E dE_dω u u' ϕ ϕ')
      (2 * μ₀ * ω * u x ^ 2 - u' x ^ 2 * dE_dω x) x)
    (hW_cont : ContinuousWithinAt (impedanceWronskian E dE_dω u u' ϕ ϕ') (Ici 0) 0)
    (hW_tendsto : Tendsto (impedanceWronskian E dE_dω u u' ϕ ϕ') atTop (𝓝 0))
    (hμ₀ : 0 < μ₀) (hω : 0 < ω)
    (hu_int : IntegrableOn (fun x ↦ u x ^ 2) (Ioi 0))
    (hu_pos : 0 < ∫ x in Ioi (0 : ℝ), u x ^ 2)
    (hdE_int : IntegrableOn (fun x ↦ u' x ^ 2 * dE_dω x) (Ioi 0))
    (hdE_nonpos : ∀ x ∈ Ioi (0 : ℝ), dE_dω x ≤ 0) :
    impedanceWronskian E dE_dω u u' ϕ ϕ' 0 < 0 := by
  have hW_int : IntegrableOn (fun x ↦ 2 * μ₀ * ω * u x ^ 2 - u' x ^ 2 * dE_dω x) (Ioi 0) :=
    (hu_int.const_mul (2 * μ₀ * ω)).sub hdE_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hW_cont hW_deriv hW_int hW_tendsto
  have hsplit : ∫ x in Ioi (0 : ℝ), (2 * μ₀ * ω * u x ^ 2 - u' x ^ 2 * dE_dω x) =
      2 * μ₀ * ω * (∫ x in Ioi (0 : ℝ), u x ^ 2) - ∫ x in Ioi (0 : ℝ), u' x ^ 2 * dE_dω x := by
    rw [integral_sub (hu_int.const_mul (2 * μ₀ * ω)) hdE_int, integral_const_mul]
  have hterm1 : 0 < 2 * μ₀ * ω * (∫ x in Ioi (0 : ℝ), u x ^ 2) :=
    mul_pos (mul_pos (mul_pos zero_lt_two hμ₀) hω) hu_pos
  have hterm2 : ∫ x in Ioi (0 : ℝ), u' x ^ 2 * dE_dω x ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioi fun x hx ↦ ?_
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hdE_nonpos x hx)
  linarith

/-- Integrating `𝒲'` on `(-∞, 0]` yields `0 < 𝒲(0)` when `𝒲(x) → 0` as `x → -∞`, `μ₀ > 0`,
`ω > 0`, `∫_{-∞}^0 u^2 > 0`, and `∂_ω E ≤ 0` on `(-∞, 0)`. -/
theorem impedanceWronskian_zero_pos_left {E dE_dω u u' ϕ ϕ' : ℝ → ℝ} {μ₀ ω : ℝ}
    (hW_deriv : ∀ x ∈ Iio (0 : ℝ), HasDerivAt (impedanceWronskian E dE_dω u u' ϕ ϕ')
      (2 * μ₀ * ω * u x ^ 2 - u' x ^ 2 * dE_dω x) x)
    (hW_cont : ContinuousWithinAt (impedanceWronskian E dE_dω u u' ϕ ϕ') (Iic 0) 0)
    (hW_tendsto : Tendsto (impedanceWronskian E dE_dω u u' ϕ ϕ') atBot (𝓝 0))
    (hμ₀ : 0 < μ₀) (hω : 0 < ω)
    (hu_int : IntegrableOn (fun x ↦ u x ^ 2) (Iic 0))
    (hu_pos : 0 < ∫ x in Iic (0 : ℝ), u x ^ 2)
    (hdE_int : IntegrableOn (fun x ↦ u' x ^ 2 * dE_dω x) (Iic 0))
    (hdE_nonpos : ∀ x ∈ Iic (0 : ℝ), dE_dω x ≤ 0) :
    0 < impedanceWronskian E dE_dω u u' ϕ ϕ' 0 := by
  have hW_int : IntegrableOn (fun x ↦ 2 * μ₀ * ω * u x ^ 2 - u' x ^ 2 * dE_dω x) (Iic 0) :=
    (hu_int.const_mul (2 * μ₀ * ω)).sub hdE_int
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto hW_cont hW_deriv hW_int hW_tendsto
  have hsplit : ∫ x in Iic (0 : ℝ), (2 * μ₀ * ω * u x ^ 2 - u' x ^ 2 * dE_dω x) =
      2 * μ₀ * ω * (∫ x in Iic (0 : ℝ), u x ^ 2) - ∫ x in Iic (0 : ℝ), u' x ^ 2 * dE_dω x := by
    rw [integral_sub (hu_int.const_mul (2 * μ₀ * ω)) hdE_int, integral_const_mul]
  have hterm1 : 0 < 2 * μ₀ * ω * (∫ x in Iic (0 : ℝ), u x ^ 2) :=
    mul_pos (mul_pos (mul_pos zero_lt_two hμ₀) hω) hu_pos
  have hterm2 : ∫ x in Iic (0 : ℝ), u' x ^ 2 * dE_dω x ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Iic fun x hx ↦ ?_
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hdE_nonpos x hx)
  linarith

/-- Equation `\eqref{eq:dE_dw}`: if `ε(x, ·)` is differentiable at `ω` with `ε(x, ω) ≠ 0` and
`∂_ω ε(x, ω) ≥ 0`, then `E(x, w) = 1 / ε(x, w)` has nonpositive derivative `-dε / ε(x, ω)^2`. -/
theorem deriv_inv_permittivity_nonpos {ε : ℝ → ℝ → ℝ} {x ω dε : ℝ}
    (hε : HasDerivAt (ε x) dε ω) (hε_ne : ε x ω ≠ 0) (hdε : 0 ≤ dε) :
    HasDerivAt (fun w ↦ 1 / ε x w) (-dε / ε x ω ^ 2) ω ∧ -dε / ε x ω ^ 2 ≤ 0 := by
  refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdε) (sq_nonneg _)⟩
  simp only [one_div]
  exact hε.inv hε_ne

/-- Evaluation of `freqSurfaceImpedancePlus` at `x₀ = 0` when `u(·, ω)` and `u'(·, ω)` are
continuous at `0`. -/
theorem freqSurfaceImpedancePlus_eq_div_of_continuousAt (ε₁ : ℝ → ℝ) (u u' : ℝ → ℝ → ℝ) (ω : ℝ)
    (hu : ContinuousAt (fun x ↦ u x ω) 0) (hu' : ContinuousAt (fun x ↦ u' x ω) 0) :
    freqSurfaceImpedancePlus ε₁ u u' 0 ω = u 0 ω / ((1 / ε₁ ω) * u' 0 ω) := by
  rw [freqSurfaceImpedancePlus_def, surfaceImpedancePlus_def,
    ConservationLaw.rightLimit_eq_of_continuousAt hu,
    ConservationLaw.rightLimit_eq_of_continuousAt hu']

/-- Evaluation of `freqSurfaceImpedanceMinus` at `x₀ = 0` when `u(·, ω)` and `u'(·, ω)` are
continuous at `0`. -/
theorem freqSurfaceImpedanceMinus_eq_neg_div_of_continuousAt (ε₁ : ℝ → ℝ) (u u' : ℝ → ℝ → ℝ)
    (ω : ℝ) (hu : ContinuousAt (fun x ↦ u x ω) 0) (hu' : ContinuousAt (fun x ↦ u' x ω) 0) :
    freqSurfaceImpedanceMinus ε₁ u u' 0 ω = -(u 0 ω / ((1 / ε₁ ω) * u' 0 ω)) := by
  rw [freqSurfaceImpedanceMinus_def, surfaceImpedanceMinus_def,
    ConservationLaw.leftLimit_eq_of_continuousAt hu,
    ConservationLaw.leftLimit_eq_of_continuousAt hu']

private theorem hasDerivAt_freqSurfaceImpedancePlus_neg_of_wronskian (ε₁ : ℝ → ℝ)
    (u u' : ℝ → ℝ → ℝ) (dE_dω ϕ ϕ' : ℝ → ℝ) (ω : ℝ)
    (heq : ∀ᶠ w in 𝓝 ω, freqSurfaceImpedancePlus ε₁ u u' 0 w = u 0 w / ((1 / ε₁ w) * u' 0 w))
    (hden_ne : (1 / ε₁ ω) * u' 0 ω ≠ 0)
    (hnum : HasDerivAt (fun w ↦ u 0 w) (ϕ 0) ω)
    (hden : HasDerivAt (fun w ↦ (1 / ε₁ w) * u' 0 w)
      (dE_dω 0 * u' 0 ω + (1 / ε₁ ω) * ϕ' 0) ω)
    (hW_neg : impedanceWronskian (fun _ ↦ 1 / ε₁ ω) dE_dω
      (fun x ↦ u x ω) (fun x ↦ u' x ω) ϕ ϕ' 0 < 0) :
    ∃ dZp : ℝ, HasDerivAt (freqSurfaceImpedancePlus ε₁ u u' 0) dZp ω ∧ dZp < 0 := by
  refine ⟨(ϕ 0 * ((1 / ε₁ ω) * u' 0 ω) - u 0 ω * (dE_dω 0 * u' 0 ω + (1 / ε₁ ω) * ϕ' 0)) /
      ((1 / ε₁ ω) * u' 0 ω) ^ 2, (hnum.div hden hden_ne).congr_of_eventuallyEq heq, ?_⟩
  apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero hden_ne)
  rw [impedanceWronskian_apply] at hW_neg; linarith

private theorem hasDerivAt_freqSurfaceImpedanceMinus_neg_of_wronskian (ε₁ : ℝ → ℝ)
    (u u' : ℝ → ℝ → ℝ) (dE_dω ϕ ϕ' : ℝ → ℝ) (ω : ℝ)
    (heq : ∀ᶠ w in 𝓝 ω,
      freqSurfaceImpedanceMinus ε₁ u u' 0 w = -(u 0 w / ((1 / ε₁ w) * u' 0 w)))
    (hden_ne : (1 / ε₁ ω) * u' 0 ω ≠ 0)
    (hnum : HasDerivAt (fun w ↦ u 0 w) (ϕ 0) ω)
    (hden : HasDerivAt (fun w ↦ (1 / ε₁ w) * u' 0 w)
      (dE_dω 0 * u' 0 ω + (1 / ε₁ ω) * ϕ' 0) ω)
    (hW_pos : 0 < impedanceWronskian (fun _ ↦ 1 / ε₁ ω) dE_dω
      (fun x ↦ u x ω) (fun x ↦ u' x ω) ϕ ϕ' 0) :
    ∃ dZm : ℝ, HasDerivAt (freqSurfaceImpedanceMinus ε₁ u u' 0) dZm ω ∧ dZm < 0 := by
  refine ⟨-((ϕ 0 * ((1 / ε₁ ω) * u' 0 ω) - u 0 ω * (dE_dω 0 * u' 0 ω + (1 / ε₁ ω) * ϕ' 0)) /
      ((1 / ε₁ ω) * u' 0 ω) ^ 2), (hnum.div hden hden_ne).neg.congr_of_eventuallyEq heq, ?_⟩
  rw [neg_lt_zero]
  apply div_pos _ (sq_pos_of_ne_zero hden_ne)
  rw [impedanceWronskian_apply] at hW_pos; linarith

/-- Strict anti-monotonicity of `freqSurfaceImpedancePlus` on a convex band-gap interval `A`. -/
theorem strictAntiOn_freqSurfaceImpedancePlus (ε₁ : ℝ → ℝ) (u u' : ℝ → ℝ → ℝ) (A : Set ℝ)
    (hA : Convex ℝ A) (hcont : ContinuousOn (freqSurfaceImpedancePlus ε₁ u u' 0) A)
    (hderiv : ∀ ω ∈ interior A,
      ∃ dZp : ℝ, HasDerivAt (freqSurfaceImpedancePlus ε₁ u u' 0) dZp ω ∧ dZp < 0) :
    StrictAntiOn (freqSurfaceImpedancePlus ε₁ u u' 0) A :=
  strictAntiOn_of_deriv_neg hA hcont fun ω hω ↦ by
    obtain ⟨_, hd, hd_neg⟩ := hderiv ω hω; rwa [hd.deriv]

/-- Strict anti-monotonicity of `freqSurfaceImpedanceMinus` on a convex band-gap interval `A`. -/
theorem strictAntiOn_freqSurfaceImpedanceMinus (ε₁ : ℝ → ℝ) (u u' : ℝ → ℝ → ℝ) (A : Set ℝ)
    (hA : Convex ℝ A) (hcont : ContinuousOn (freqSurfaceImpedanceMinus ε₁ u u' 0) A)
    (hderiv : ∀ ω ∈ interior A,
      ∃ dZm : ℝ, HasDerivAt (freqSurfaceImpedanceMinus ε₁ u u' 0) dZm ω ∧ dZm < 0) :
    StrictAntiOn (freqSurfaceImpedanceMinus ε₁ u u' 0) A :=
  strictAntiOn_of_deriv_neg hA hcont fun ω hω ↦ by
    obtain ⟨_, hd, hd_neg⟩ := hderiv ω hω; rwa [hd.deriv]

private theorem hasDerivAt_flux_denom {ε dε : ℝ → ℝ → ℝ} {ε₁ : ℝ → ℝ} {ω : ℝ}
    {u' ϕ' : ℝ → ℝ → ℝ}
    (hε_match : ∀ᶠ w in 𝓝 ω, ε 0 w = ε₁ w) (hε_deriv : HasDerivAt (ε 0) (dε 0 ω) ω)
    (hε_ne : ε 0 ω ≠ 0) (hu'_deriv : HasDerivAt (fun w ↦ u' 0 w) (ϕ' 0 ω) ω) :
    HasDerivAt (fun w ↦ (1 / ε₁ w) * u' 0 w)
      ((-dε 0 ω / ε 0 ω ^ 2) * u' 0 ω + (1 / ε₁ ω) * ϕ' 0 ω) ω := by
  have hinv_ε : HasDerivAt (fun w ↦ 1 / ε 0 w) (-dε 0 ω / ε 0 ω ^ 2) ω := by
    simpa only [one_div] using hε_deriv.fun_inv hε_ne
  have hinv_eq : ∀ᶠ w in 𝓝 ω, 1 / ε₁ w = 1 / ε 0 w := hε_match.mono fun _ hw ↦ by rw [hw]
  have heq0 : 1 / ε 0 ω = 1 / ε₁ ω := (Filter.Eventually.self_of_nhds hinv_eq).symm
  simpa only [heq0] using (hinv_ε.congr_of_eventuallyEq hinv_eq).fun_mul hu'_deriv

private theorem continuousOn_impedance_quot {ε₁ : ℝ → ℝ} {u u' : ℝ → ℝ → ℝ} {A : Set ℝ}
    (hu0 : ContinuousOn (fun w ↦ u 0 w) A) (hu'0 : ContinuousOn (fun w ↦ u' 0 w) A)
    (hε₁ : ContinuousOn ε₁ A)
    (hε₁_ne : ∀ w ∈ A, ε₁ w ≠ 0) (hu'0_ne : ∀ w ∈ A, u' 0 w ≠ 0) :
    ContinuousOn (fun w ↦ u 0 w / ((1 / ε₁ w) * u' 0 w)) A :=
  hu0.div ((continuousOn_const.div hε₁ hε₁_ne).mul hu'0) fun w hw ↦
    mul_ne_zero (one_div_ne_zero (hε₁_ne w hw)) (hu'0_ne w hw)

/-- **Theorem 3.12 (`\label{thm:Z:decrease}`, Appendix A.1, right impedance derivative)**: at any
frequency `ω > 0`, the Helmholtz PDE, its frequency-differentiated equation, `0 ≤ ∂_ω ε`,
asymptotic decay of `𝒲` at `+∞`, and `0 < ∫_0^∞ u^2 < ∞` imply `dZ⁺/dω(ω) < 0`. -/
theorem hasDerivAt_freqSurfaceImpedancePlus_neg_of_helmholtz
    (ε dε : ℝ → ℝ → ℝ) (ε₁ : ℝ → ℝ) (u u' ϕ ϕ' : ℝ → ℝ → ℝ) (μ₀ ω : ℝ)
    (hμ₀ : 0 < μ₀) (hω : 0 < ω)
    (hu_cont_x : ∀ᶠ w in 𝓝 ω, ContinuousAt (fun x ↦ u x w) 0)
    (hu'_cont_x : ∀ᶠ w in 𝓝 ω, ContinuousAt (fun x ↦ u' x w) 0)
    (hu'0_ne : u' 0 ω ≠ 0)
    (hε_match : ∀ᶠ w in 𝓝 ω, ε 0 w = ε₁ w)
    (hε_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (ε x) (dε x ω) ω)
    (hε_ne : ∀ x ∈ Ici (0 : ℝ), ε x ω ≠ 0)
    (hdε_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ dε x ω)
    (hu_deriv_w : HasDerivAt (fun w ↦ u 0 w) (ϕ 0 ω) ω)
    (hu'_deriv_w : HasDerivAt (fun w ↦ u' 0 w) (ϕ' 0 ω) ω)
    (hu_deriv_x : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y ↦ u y ω) (u' x ω) x)
    (hϕ_deriv_x : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y ↦ ϕ y ω) (ϕ' x ω) x)
    (hhelm : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ (1 / ε y ω) * u' y ω) (-μ₀ * ω ^ 2 * u x ω) x)
    (hhelm_deriv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ (-dε y ω / ε y ω ^ 2) * u' y ω + (1 / ε y ω) * ϕ' y ω)
        (-2 * μ₀ * ω * u x ω - μ₀ * ω ^ 2 * ϕ x ω) x)
    (hW_cont : ContinuousWithinAt
      (impedanceWronskian (fun y ↦ 1 / ε y ω) (fun y ↦ -dε y ω / ε y ω ^ 2)
        (fun y ↦ u y ω) (fun y ↦ u' y ω) (fun y ↦ ϕ y ω) (fun y ↦ ϕ' y ω)) (Ici 0) 0)
    (hW_tendsto : Tendsto
      (impedanceWronskian (fun y ↦ 1 / ε y ω) (fun y ↦ -dε y ω / ε y ω ^ 2)
        (fun y ↦ u y ω) (fun y ↦ u' y ω) (fun y ↦ ϕ y ω) (fun y ↦ ϕ' y ω)) atTop (𝓝 0))
    (hu_int : IntegrableOn (fun x ↦ u x ω ^ 2) (Ioi 0))
    (hu_pos : 0 < ∫ x in Ioi (0 : ℝ), u x ω ^ 2)
    (hdE_int : IntegrableOn (fun x ↦ u' x ω ^ 2 * (-dε x ω / ε x ω ^ 2)) (Ioi 0)) :
    ∃ dZp : ℝ, HasDerivAt (freqSurfaceImpedancePlus ε₁ u u' 0) dZp ω ∧ dZp < 0 := by
  have heq : ∀ᶠ w in 𝓝 ω,
      freqSurfaceImpedancePlus ε₁ u u' 0 w = u 0 w / ((1 / ε₁ w) * u' 0 w) := by
    filter_upwards [hu_cont_x, hu'_cont_x] with w huc hu'c
    exact freqSurfaceImpedancePlus_eq_div_of_continuousAt ε₁ u u' w huc hu'c
  have hε0_eq : ε 0 ω = ε₁ ω := hε_match.self_of_nhds
  have hε₁_ne : ε₁ ω ≠ 0 := hε0_eq ▸ hε_ne 0 le_rfl
  have hden_ne : (1 / ε₁ ω) * u' 0 ω ≠ 0 :=
    mul_ne_zero (one_div_ne_zero hε₁_ne) hu'0_ne
  have hden := hasDerivAt_flux_denom hε_match (hε_deriv 0 le_rfl) (hε_ne 0 le_rfl) hu'_deriv_w
  have hW_neg_full := impedanceWronskian_zero_neg_right
    (fun x hx ↦ hasDerivAt_impedanceWronskian (hu_deriv_x x hx) (hϕ_deriv_x x hx)
      (hhelm x hx) (hhelm_deriv x hx))
    hW_cont hW_tendsto hμ₀ hω hu_int hu_pos hdE_int
    (fun x hx ↦ (deriv_inv_permittivity_nonpos (hε_deriv x (le_of_lt hx))
      (hε_ne x (le_of_lt hx)) (hdε_nonneg x hx)).2)
  have hW_neg : impedanceWronskian (fun _ ↦ 1 / ε₁ ω) (fun y ↦ -dε y ω / ε y ω ^ 2)
      (fun x ↦ u x ω) (fun x ↦ u' x ω) (fun x ↦ ϕ x ω) (fun x ↦ ϕ' x ω) 0 < 0 := by
    simpa only [impedanceWronskian_apply, hε0_eq] using hW_neg_full
  exact hasDerivAt_freqSurfaceImpedancePlus_neg_of_wronskian ε₁ u u'
    (fun y ↦ -dε y ω / ε y ω ^ 2) (fun x ↦ ϕ x ω) (fun x ↦ ϕ' x ω) ω
    heq hden_ne hu_deriv_w hden hW_neg

/-- **Theorem 3.12 (`\label{thm:Z:decrease}`, Appendix A.1, left impedance derivative)**: at any
frequency `ω > 0`, the Helmholtz PDE, its frequency-differentiated equation, `0 ≤ ∂_ω ε`,
asymptotic decay of `𝒲` at `-∞`, and `0 < ∫_{-∞}^0 u^2 < ∞` imply `dZ⁻/dω(ω) < 0`. -/
theorem hasDerivAt_freqSurfaceImpedanceMinus_neg_of_helmholtz
    (ε dε : ℝ → ℝ → ℝ) (ε₁ : ℝ → ℝ) (u u' ϕ ϕ' : ℝ → ℝ → ℝ) (μ₀ ω : ℝ)
    (hμ₀ : 0 < μ₀) (hω : 0 < ω)
    (hu_cont_x : ∀ᶠ w in 𝓝 ω, ContinuousAt (fun x ↦ u x w) 0)
    (hu'_cont_x : ∀ᶠ w in 𝓝 ω, ContinuousAt (fun x ↦ u' x w) 0)
    (hu'0_ne : u' 0 ω ≠ 0)
    (hε_match : ∀ᶠ w in 𝓝 ω, ε 0 w = ε₁ w)
    (hε_deriv : ∀ x ∈ Iic (0 : ℝ), HasDerivAt (ε x) (dε x ω) ω)
    (hε_ne : ∀ x ∈ Iic (0 : ℝ), ε x ω ≠ 0)
    (hdε_nonneg : ∀ x ∈ Iic (0 : ℝ), 0 ≤ dε x ω)
    (hu_deriv_w : HasDerivAt (fun w ↦ u 0 w) (ϕ 0 ω) ω)
    (hu'_deriv_w : HasDerivAt (fun w ↦ u' 0 w) (ϕ' 0 ω) ω)
    (hu_deriv_x : ∀ x ∈ Iio (0 : ℝ), HasDerivAt (fun y ↦ u y ω) (u' x ω) x)
    (hϕ_deriv_x : ∀ x ∈ Iio (0 : ℝ), HasDerivAt (fun y ↦ ϕ y ω) (ϕ' x ω) x)
    (hhelm : ∀ x ∈ Iio (0 : ℝ),
      HasDerivAt (fun y ↦ (1 / ε y ω) * u' y ω) (-μ₀ * ω ^ 2 * u x ω) x)
    (hhelm_deriv : ∀ x ∈ Iio (0 : ℝ),
      HasDerivAt (fun y ↦ (-dε y ω / ε y ω ^ 2) * u' y ω + (1 / ε y ω) * ϕ' y ω)
        (-2 * μ₀ * ω * u x ω - μ₀ * ω ^ 2 * ϕ x ω) x)
    (hW_cont : ContinuousWithinAt
      (impedanceWronskian (fun y ↦ 1 / ε y ω) (fun y ↦ -dε y ω / ε y ω ^ 2)
        (fun y ↦ u y ω) (fun y ↦ u' y ω) (fun y ↦ ϕ y ω) (fun y ↦ ϕ' y ω)) (Iic 0) 0)
    (hW_tendsto : Tendsto
      (impedanceWronskian (fun y ↦ 1 / ε y ω) (fun y ↦ -dε y ω / ε y ω ^ 2)
        (fun y ↦ u y ω) (fun y ↦ u' y ω) (fun y ↦ ϕ y ω) (fun y ↦ ϕ' y ω)) atBot (𝓝 0))
    (hu_int : IntegrableOn (fun x ↦ u x ω ^ 2) (Iic 0))
    (hu_pos : 0 < ∫ x in Iic (0 : ℝ), u x ω ^ 2)
    (hdE_int : IntegrableOn (fun x ↦ u' x ω ^ 2 * (-dε x ω / ε x ω ^ 2)) (Iic 0)) :
    ∃ dZm : ℝ, HasDerivAt (freqSurfaceImpedanceMinus ε₁ u u' 0) dZm ω ∧ dZm < 0 := by
  have heq : ∀ᶠ w in 𝓝 ω,
      freqSurfaceImpedanceMinus ε₁ u u' 0 w = -(u 0 w / ((1 / ε₁ w) * u' 0 w)) := by
    filter_upwards [hu_cont_x, hu'_cont_x] with w huc hu'c
    exact freqSurfaceImpedanceMinus_eq_neg_div_of_continuousAt ε₁ u u' w huc hu'c
  have hε0_eq : ε 0 ω = ε₁ ω := hε_match.self_of_nhds
  have hε₁_ne : ε₁ ω ≠ 0 := hε0_eq ▸ hε_ne 0 le_rfl
  have hden_ne : (1 / ε₁ ω) * u' 0 ω ≠ 0 :=
    mul_ne_zero (one_div_ne_zero hε₁_ne) hu'0_ne
  have hden := hasDerivAt_flux_denom hε_match (hε_deriv 0 le_rfl) (hε_ne 0 le_rfl) hu'_deriv_w
  have hW_pos_full := impedanceWronskian_zero_pos_left
    (fun x hx ↦ hasDerivAt_impedanceWronskian (hu_deriv_x x hx) (hϕ_deriv_x x hx)
      (hhelm x hx) (hhelm_deriv x hx))
    hW_cont hW_tendsto hμ₀ hω hu_int hu_pos hdE_int
    (fun x hx ↦ (deriv_inv_permittivity_nonpos (hε_deriv x hx)
      (hε_ne x hx) (hdε_nonneg x hx)).2)
  have hW_pos : 0 < impedanceWronskian (fun _ ↦ 1 / ε₁ ω) (fun y ↦ -dε y ω / ε y ω ^ 2)
      (fun x ↦ u x ω) (fun x ↦ u' x ω) (fun x ↦ ϕ x ω) (fun x ↦ ϕ' x ω) 0 := by
    simpa only [impedanceWronskian_apply, hε0_eq] using hW_pos_full
  exact hasDerivAt_freqSurfaceImpedanceMinus_neg_of_wronskian ε₁ u u'
    (fun y ↦ -dε y ω / ε y ω ^ 2) (fun x ↦ ϕ x ω) (fun x ↦ ϕ' x ω) ω
    heq hden_ne hu_deriv_w hden hW_pos

/-- **Theorem 3.12 (`\label{thm:Z:decrease}`, Appendix A.1, right impedance)**: end-to-end strict
anti-monotonicity of `Z⁺` on a convex band-gap interval `A`, derived from the Helmholtz PDE, its
frequency-differentiated equation, `0 ≤ ∂_ω ε`, asymptotic decay of `𝒲` at `+∞`, and
`0 < ∫_0^∞ u^2 < ∞`. -/
theorem freqSurfaceImpedancePlus_strictAntiOn_of_helmholtz
    (ε dε : ℝ → ℝ → ℝ) (ε₁ : ℝ → ℝ) (u u' ϕ ϕ' : ℝ → ℝ → ℝ) (μ₀ : ℝ)
    (A : Set ℝ) (hA : Convex ℝ A) (hμ₀ : 0 < μ₀) (hω_pos : ∀ ω ∈ interior A, 0 < ω)
    (hu_cont_x : ∀ w ∈ A, ContinuousAt (fun x ↦ u x w) 0)
    (hu'_cont_x : ∀ w ∈ A, ContinuousAt (fun x ↦ u' x w) 0)
    (hu0_cont_w : ContinuousOn (fun w ↦ u 0 w) A)
    (hu'0_cont_w : ContinuousOn (fun w ↦ u' 0 w) A)
    (hε₁_cont : ContinuousOn ε₁ A)
    (hε₁_ne : ∀ w ∈ A, ε₁ w ≠ 0) (hu'0_ne : ∀ w ∈ A, u' 0 w ≠ 0)
    (hε_match : ∀ w ∈ A, ε 0 w = ε₁ w)
    (hε_deriv : ∀ ω ∈ interior A, ∀ x ∈ Ici (0 : ℝ), HasDerivAt (ε x) (dε x ω) ω)
    (hε_ne : ∀ ω ∈ interior A, ∀ x ∈ Ici (0 : ℝ), ε x ω ≠ 0)
    (hdε_nonneg : ∀ ω ∈ interior A, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ dε x ω)
    (hu_deriv_w : ∀ ω ∈ interior A, ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun w ↦ u x w) (ϕ x ω) ω)
    (hu'_deriv_w : ∀ ω ∈ interior A, ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun w ↦ u' x w) (ϕ' x ω) ω)
    (hu_deriv_x : ∀ ω ∈ interior A, ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y ↦ u y ω) (u' x ω) x)
    (hϕ_deriv_x : ∀ ω ∈ interior A, ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y ↦ ϕ y ω) (ϕ' x ω) x)
    (hhelm : ∀ ω ∈ interior A, ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ (1 / ε y ω) * u' y ω) (-μ₀ * ω ^ 2 * u x ω) x)
    (hhelm_deriv : ∀ ω ∈ interior A, ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ (-dε y ω / ε y ω ^ 2) * u' y ω + (1 / ε y ω) * ϕ' y ω)
        (-2 * μ₀ * ω * u x ω - μ₀ * ω ^ 2 * ϕ x ω) x)
    (hW_cont : ∀ ω ∈ interior A, ContinuousWithinAt
      (impedanceWronskian (fun y ↦ 1 / ε y ω) (fun y ↦ -dε y ω / ε y ω ^ 2)
        (fun y ↦ u y ω) (fun y ↦ u' y ω) (fun y ↦ ϕ y ω) (fun y ↦ ϕ' y ω)) (Ici 0) 0)
    (hW_tendsto : ∀ ω ∈ interior A, Tendsto
      (impedanceWronskian (fun y ↦ 1 / ε y ω) (fun y ↦ -dε y ω / ε y ω ^ 2)
        (fun y ↦ u y ω) (fun y ↦ u' y ω) (fun y ↦ ϕ y ω) (fun y ↦ ϕ' y ω)) atTop (𝓝 0))
    (hu_int : ∀ ω ∈ interior A, IntegrableOn (fun x ↦ u x ω ^ 2) (Ioi 0))
    (hu_pos : ∀ ω ∈ interior A, 0 < ∫ x in Ioi (0 : ℝ), u x ω ^ 2)
    (hdE_int : ∀ ω ∈ interior A,
      IntegrableOn (fun x ↦ u' x ω ^ 2 * (-dε x ω / ε x ω ^ 2)) (Ioi 0)) :
    StrictAntiOn (freqSurfaceImpedancePlus ε₁ u u' 0) A := by
  refine strictAntiOn_freqSurfaceImpedancePlus ε₁ u u' A hA ?_ ?_
  · refine (continuousOn_impedance_quot hu0_cont_w hu'0_cont_w hε₁_cont hε₁_ne hu'0_ne).congr
      fun w hw ↦ ?_
    exact freqSurfaceImpedancePlus_eq_div_of_continuousAt ε₁ u u' w
      (hu_cont_x w hw) (hu'_cont_x w hw)
  · intro ω hω
    have hnhds := mem_interior_iff_mem_nhds.mp hω
    exact hasDerivAt_freqSurfaceImpedancePlus_neg_of_helmholtz ε dε ε₁ u u' ϕ ϕ' μ₀ ω hμ₀
      (hω_pos ω hω) (Eventually.mono hnhds hu_cont_x) (Eventually.mono hnhds hu'_cont_x)
      (hu'0_ne ω (interior_subset hω)) (Eventually.mono hnhds hε_match)
      (hε_deriv ω hω) (hε_ne ω hω) (hdε_nonneg ω hω)
      (hu_deriv_w ω hω 0 le_rfl) (hu'_deriv_w ω hω 0 le_rfl)
      (hu_deriv_x ω hω) (hϕ_deriv_x ω hω) (hhelm ω hω) (hhelm_deriv ω hω)
      (hW_cont ω hω) (hW_tendsto ω hω) (hu_int ω hω) (hu_pos ω hω) (hdE_int ω hω)

/-- **Theorem 3.12 (`\label{thm:Z:decrease}`, Appendix A.1, left impedance)**: end-to-end strict
anti-monotonicity of `Z⁻` on a convex band-gap interval `A`, derived from the Helmholtz PDE, its
frequency-differentiated equation, `0 ≤ ∂_ω ε`, asymptotic decay of `𝒲` at `-∞`, and
`0 < ∫_{-∞}^0 u^2 < ∞`. -/
theorem freqSurfaceImpedanceMinus_strictAntiOn_of_helmholtz
    (ε dε : ℝ → ℝ → ℝ) (ε₁ : ℝ → ℝ) (u u' ϕ ϕ' : ℝ → ℝ → ℝ) (μ₀ : ℝ)
    (A : Set ℝ) (hA : Convex ℝ A) (hμ₀ : 0 < μ₀) (hω_pos : ∀ ω ∈ interior A, 0 < ω)
    (hu_cont_x : ∀ w ∈ A, ContinuousAt (fun x ↦ u x w) 0)
    (hu'_cont_x : ∀ w ∈ A, ContinuousAt (fun x ↦ u' x w) 0)
    (hu0_cont_w : ContinuousOn (fun w ↦ u 0 w) A)
    (hu'0_cont_w : ContinuousOn (fun w ↦ u' 0 w) A)
    (hε₁_cont : ContinuousOn ε₁ A)
    (hε₁_ne : ∀ w ∈ A, ε₁ w ≠ 0) (hu'0_ne : ∀ w ∈ A, u' 0 w ≠ 0)
    (hε_match : ∀ w ∈ A, ε 0 w = ε₁ w)
    (hε_deriv : ∀ ω ∈ interior A, ∀ x ∈ Iic (0 : ℝ), HasDerivAt (ε x) (dε x ω) ω)
    (hε_ne : ∀ ω ∈ interior A, ∀ x ∈ Iic (0 : ℝ), ε x ω ≠ 0)
    (hdε_nonneg : ∀ ω ∈ interior A, ∀ x ∈ Iic (0 : ℝ), 0 ≤ dε x ω)
    (hu_deriv_w : ∀ ω ∈ interior A, ∀ x ∈ Iic (0 : ℝ), HasDerivAt (fun w ↦ u x w) (ϕ x ω) ω)
    (hu'_deriv_w : ∀ ω ∈ interior A, ∀ x ∈ Iic (0 : ℝ), HasDerivAt (fun w ↦ u' x w) (ϕ' x ω) ω)
    (hu_deriv_x : ∀ ω ∈ interior A, ∀ x ∈ Iio (0 : ℝ), HasDerivAt (fun y ↦ u y ω) (u' x ω) x)
    (hϕ_deriv_x : ∀ ω ∈ interior A, ∀ x ∈ Iio (0 : ℝ), HasDerivAt (fun y ↦ ϕ y ω) (ϕ' x ω) x)
    (hhelm : ∀ ω ∈ interior A, ∀ x ∈ Iio (0 : ℝ),
      HasDerivAt (fun y ↦ (1 / ε y ω) * u' y ω) (-μ₀ * ω ^ 2 * u x ω) x)
    (hhelm_deriv : ∀ ω ∈ interior A, ∀ x ∈ Iio (0 : ℝ),
      HasDerivAt (fun y ↦ (-dε y ω / ε y ω ^ 2) * u' y ω + (1 / ε y ω) * ϕ' y ω)
        (-2 * μ₀ * ω * u x ω - μ₀ * ω ^ 2 * ϕ x ω) x)
    (hW_cont : ∀ ω ∈ interior A, ContinuousWithinAt
      (impedanceWronskian (fun y ↦ 1 / ε y ω) (fun y ↦ -dε y ω / ε y ω ^ 2)
        (fun y ↦ u y ω) (fun y ↦ u' y ω) (fun y ↦ ϕ y ω) (fun y ↦ ϕ' y ω)) (Iic 0) 0)
    (hW_tendsto : ∀ ω ∈ interior A, Tendsto
      (impedanceWronskian (fun y ↦ 1 / ε y ω) (fun y ↦ -dε y ω / ε y ω ^ 2)
        (fun y ↦ u y ω) (fun y ↦ u' y ω) (fun y ↦ ϕ y ω) (fun y ↦ ϕ' y ω)) atBot (𝓝 0))
    (hu_int : ∀ ω ∈ interior A, IntegrableOn (fun x ↦ u x ω ^ 2) (Iic 0))
    (hu_pos : ∀ ω ∈ interior A, 0 < ∫ x in Iic (0 : ℝ), u x ω ^ 2)
    (hdE_int : ∀ ω ∈ interior A,
      IntegrableOn (fun x ↦ u' x ω ^ 2 * (-dε x ω / ε x ω ^ 2)) (Iic 0)) :
    StrictAntiOn (freqSurfaceImpedanceMinus ε₁ u u' 0) A := by
  refine strictAntiOn_freqSurfaceImpedanceMinus ε₁ u u' A hA ?_ ?_
  · refine (continuousOn_impedance_quot hu0_cont_w hu'0_cont_w hε₁_cont hε₁_ne hu'0_ne).neg.congr
      fun w hw ↦ ?_
    exact freqSurfaceImpedanceMinus_eq_neg_div_of_continuousAt ε₁ u u' w
      (hu_cont_x w hw) (hu'_cont_x w hw)
  · intro ω hω
    have hnhds := mem_interior_iff_mem_nhds.mp hω
    exact hasDerivAt_freqSurfaceImpedanceMinus_neg_of_helmholtz ε dε ε₁ u u' ϕ ϕ' μ₀ ω hμ₀
      (hω_pos ω hω) (Eventually.mono hnhds hu_cont_x) (Eventually.mono hnhds hu'_cont_x)
      (hu'0_ne ω (interior_subset hω)) (Eventually.mono hnhds hε_match)
      (hε_deriv ω hω) (hε_ne ω hω) (hdε_nonneg ω hω)
      (hu_deriv_w ω hω 0 le_rfl) (hu'_deriv_w ω hω 0 le_rfl)
      (hu_deriv_x ω hω) (hϕ_deriv_x ω hω) (hhelm ω hω) (hhelm_deriv ω hω)
      (hW_cont ω hω) (hW_tendsto ω hω) (hu_int ω hω) (hu_pos ω hω) (hdE_int ω hω)

private theorem nw_eps_deriv {ω : ℝ} (hω : 0 < ω) :
    HasDerivAt (fun w : ℝ ↦ -(w + 1) ^ 2 / w ^ 2) (2 * (ω + 1) / ω ^ 3) ω := by
  have hωne := ne_of_gt hω
  have hlin : HasDerivAt (fun w : ℝ ↦ -(w + 1)) (-1) ω :=
    ((hasDerivAt_id ω).add_const 1).neg
  have h1 : HasDerivAt (fun t : ℝ ↦ -((t + 1) ^ 2)) (-(2 * (ω + 1))) ω := by
    refine ((((hlin.fun_mul hlin).const_mul (-1)).congr_deriv ?_).congr_of_eventuallyEq ?_)
    · ring
    · exact Filter.Eventually.of_forall fun t ↦ by ring
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * ω) ω := by
    refine (hasDerivAt_pow 2 ω).congr_deriv ?_
    ring
  refine (h1.div h2 (pow_ne_zero 2 hωne)).congr_deriv ?_
  field_simp [hωne]
  ring

private theorem nw_helm {ω x : ℝ} (hω : 0 < ω) :
    HasDerivAt
      (fun y : ℝ ↦ (1 / (-(ω + 1) ^ 2 / ω ^ 2)) * (-(ω + 1) * Real.exp (-(ω + 1) * y)))
      (-1 * ω ^ 2 * Real.exp (-(ω + 1) * x)) x := by
  have harg : HasDerivAt (fun y : ℝ ↦ -(ω + 1) * y) (-(ω + 1)) x := by
    simpa using (hasDerivAt_id x).const_mul (-(ω + 1))
  have hE : 1 / (-(ω + 1) ^ 2 / ω ^ 2) = -(ω ^ 2 / (ω + 1) ^ 2) := by
    field_simp [ne_of_gt hω]
  refine ((harg.exp.const_mul (-(ω + 1))).const_mul
    (1 / (-(ω + 1) ^ 2 / ω ^ 2))).congr_deriv ?_
  rw [hE]
  field_simp

private theorem nw_helm_deriv {ω x : ℝ} (hω : 0 < ω) (hω1 : 0 < ω + 1) :
    HasDerivAt
      (fun y : ℝ ↦
        (-(2 * (ω + 1) / ω ^ 3) / (-(ω + 1) ^ 2 / ω ^ 2) ^ 2) *
            (-(ω + 1) * Real.exp (-(ω + 1) * y)) +
          (1 / (-(ω + 1) ^ 2 / ω ^ 2)) *
            ((-1 + (ω + 1) * y) * Real.exp (-(ω + 1) * y)))
      (-2 * 1 * ω * Real.exp (-(ω + 1) * x) -
        1 * ω ^ 2 * (-x * Real.exp (-(ω + 1) * x))) x := by
  have hwne := ne_of_gt hω
  have hw1ne := ne_of_gt hω1
  let A₀ := (2 * ω + ω ^ 2) / (ω + 1) ^ 2
  let B₀ := -(ω ^ 2 / (ω + 1))
  have harg : HasDerivAt (fun y : ℝ ↦ -(ω + 1) * y) (-(ω + 1)) x := by
    simpa using (hasDerivAt_id x).const_mul (-(ω + 1))
  have hlin : HasDerivAt (fun y : ℝ ↦ A₀ + B₀ * y) B₀ x := by
    simpa using ((hasDerivAt_id x).const_mul B₀).const_add A₀
  refine ((hlin.mul harg.exp).congr_deriv ?_).congr_of_eventuallyEq ?_
  · dsimp [A₀, B₀]; field_simp [hw1ne]; ring
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    dsimp [A₀, B₀]; field_simp [hw1ne, hwne]; ring

private theorem nw_wronskian_cont (ω : ℝ) :
    ContinuousWithinAt
      (impedanceWronskian (fun _ ↦ 1 / (-(ω + 1) ^ 2 / ω ^ 2))
        (fun _ ↦ -(2 * (ω + 1) / ω ^ 3) / (-(ω + 1) ^ 2 / ω ^ 2) ^ 2)
        (fun y ↦ Real.exp (-(ω + 1) * y))
        (fun y ↦ -(ω + 1) * Real.exp (-(ω + 1) * y))
        (fun y ↦ -y * Real.exp (-(ω + 1) * y))
        (fun y ↦ (-1 + (ω + 1) * y) * Real.exp (-(ω + 1) * y)))
      (Ici 0) 0 := by
  have hcont : Continuous
      (impedanceWronskian (fun _ ↦ 1 / (-(ω + 1) ^ 2 / ω ^ 2))
        (fun _ ↦ -(2 * (ω + 1) / ω ^ 3) / (-(ω + 1) ^ 2 / ω ^ 2) ^ 2)
        (fun y ↦ Real.exp (-(ω + 1) * y))
        (fun y ↦ -(ω + 1) * Real.exp (-(ω + 1) * y))
        (fun y ↦ -y * Real.exp (-(ω + 1) * y))
        (fun y ↦ (-1 + (ω + 1) * y) * Real.exp (-(ω + 1) * y))) := by
    simp_rw [impedanceWronskian_def]
    fun_prop
  exact hcont.continuousAt.continuousWithinAt

private theorem nw_wronskian_tendsto {ω : ℝ} (hω : 0 < ω) (hω1 : 0 < ω + 1) :
    Tendsto
      (impedanceWronskian (fun _ ↦ 1 / (-(ω + 1) ^ 2 / ω ^ 2))
        (fun _ ↦ -(2 * (ω + 1) / ω ^ 3) / (-(ω + 1) ^ 2 / ω ^ 2) ^ 2)
        (fun y ↦ Real.exp (-(ω + 1) * y))
        (fun y ↦ -(ω + 1) * Real.exp (-(ω + 1) * y))
        (fun y ↦ -y * Real.exp (-(ω + 1) * y))
        (fun y ↦ (-1 + (ω + 1) * y) * Real.exp (-(ω + 1) * y)))
      atTop (𝓝 0) := by
  let A₀ := (2 * ω + ω ^ 2) / (ω + 1) ^ 2
  have hW_eq : ∀ x,
      impedanceWronskian (fun _ ↦ 1 / (-(ω + 1) ^ 2 / ω ^ 2))
        (fun _ ↦ -(2 * (ω + 1) / ω ^ 3) / (-(ω + 1) ^ 2 / ω ^ 2) ^ 2)
        (fun y ↦ Real.exp (-(ω + 1) * y))
        (fun y ↦ -(ω + 1) * Real.exp (-(ω + 1) * y))
        (fun y ↦ -y * Real.exp (-(ω + 1) * y))
        (fun y ↦ (-1 + (ω + 1) * y) * Real.exp (-(ω + 1) * y)) x =
      -A₀ * Real.exp (-(2 * (ω + 1) * x)) := fun x ↦ by
    rw [impedanceWronskian_apply]
    dsimp [A₀]
    rw [show -(2 * (ω + 1) * x) = -(ω + 1) * x + -(ω + 1) * x by ring, Real.exp_add]
    field_simp [ne_of_gt hω1, ne_of_gt hω]
    ring
  rw [funext hW_eq]
  have hcomp : Tendsto (fun x : ℝ ↦ Real.exp (-(2 * (ω + 1) * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (mul_pos two_pos hω1))
  simpa only [mul_zero] using hcomp.const_mul (-A₀)

/-- Non-vacuity witness for `freqSurfaceImpedancePlus_strictAntiOn_of_helmholtz`: on
`A = [1/2, 2]` with `μ₀ = 1`, dispersive permittivity `ε₁(w) = -(w + 1)^2 / w^2`, and decaying
Helmholtz solution `u(x, w) = exp(-(w + 1) x)`, every hypothesis holds jointly and
`Z⁺(w) = (w + 1) / w^2` is strictly anti-monotone on `[1/2, 2]`. -/
theorem nonvacuity_freqSurfaceImpedancePlus_strictAntiOn_of_helmholtz :
    let ε₁ : ℝ → ℝ := fun w ↦ -(w + 1) ^ 2 / w ^ 2
    let u : ℝ → ℝ → ℝ := fun x w ↦ Real.exp (-(w + 1) * x)
    let u' : ℝ → ℝ → ℝ := fun x w ↦ -(w + 1) * Real.exp (-(w + 1) * x)
    StrictAntiOn (freqSurfaceImpedancePlus ε₁ u u' 0) (Icc (1 / 2) 2) ∧
      ∀ w ∈ Icc (1 / 2 : ℝ) 2, freqSurfaceImpedancePlus ε₁ u u' 0 w = (w + 1) / w ^ 2 := by
  intro ε₁ u u'
  let ε : ℝ → ℝ → ℝ := fun _ w ↦ ε₁ w
  let dε : ℝ → ℝ → ℝ := fun _ w ↦ 2 * (w + 1) / w ^ 3
  let ϕ : ℝ → ℝ → ℝ := fun x w ↦ -x * Real.exp (-(w + 1) * x)
  let ϕ' : ℝ → ℝ → ℝ := fun x w ↦ (-1 + (w + 1) * x) * Real.exp (-(w + 1) * x)
  have hw_pos : ∀ w ∈ Icc (1 / 2 : ℝ) 2, (0 : ℝ) < w := fun w hw ↦ by linarith [hw.1]
  have hw1_pos : ∀ w ∈ Icc (1 / 2 : ℝ) 2, (0 : ℝ) < w + 1 := fun w hw ↦ by linarith [hw.1]
  have hε_ne : ∀ w ∈ Icc (1 / 2 : ℝ) 2, ε₁ w ≠ 0 := fun w hw ↦ by
    dsimp [ε₁]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt (hw1_pos w hw))))
      (pow_ne_zero 2 (ne_of_gt (hw_pos w hw)))
  have hlin_w : ∀ ω, HasDerivAt (fun w : ℝ ↦ -(w + 1)) (-1) ω := fun ω ↦
    ((hasDerivAt_id ω).add_const 1).neg
  have harg_x : ∀ ω x, HasDerivAt (fun y : ℝ ↦ -(ω + 1) * y) (-(ω + 1)) x := fun ω x ↦ by
    simpa using (hasDerivAt_id x).const_mul (-(ω + 1))
  have hsq_exp : ∀ ω x, (Real.exp (-(ω + 1) * x)) ^ 2 = Real.exp (-2 * (ω + 1) * x) :=
    fun ω x ↦ by rw [← Real.exp_nat_mul]; congr 1; ring
  have hanti := freqSurfaceImpedancePlus_strictAntiOn_of_helmholtz ε dε ε₁ u u' ϕ ϕ' 1
    (Icc (1 / 2) 2) (convex_Icc _ _) zero_lt_one (fun w hw ↦ hw_pos w (interior_subset hw))
    (fun w _ ↦ by dsimp [u]; fun_prop) (fun w _ ↦ by dsimp [u']; fun_prop)
    (by simp only [u, mul_zero, Real.exp_zero]; exact continuousOn_const)
    (by
      have hsub : ContinuousOn (fun w : ℝ ↦ -(w + 1)) (Icc (1 / 2) 2) := by fun_prop
      simpa [u'] using hsub)
    (by
      dsimp [ε₁]
      exact fun w hw ↦ ContinuousAt.continuousWithinAt
        (by fun_prop (disch := exact pow_ne_zero 2 (ne_of_gt (hw_pos w hw)))))
    hε_ne
    (fun w hw ↦ mul_ne_zero (neg_ne_zero.mpr (ne_of_gt (hw1_pos w hw))) (Real.exp_ne_zero _))
    (fun _ _ ↦ rfl)
    (fun ω hω _ _ ↦ nw_eps_deriv (hw_pos ω (interior_subset hω)))
    (fun ω hω _ _ ↦ hε_ne ω (interior_subset hω))
    (fun ω hω _ _ ↦ div_nonneg (by linarith [(interior_subset hω).1])
      (pow_pos (hw_pos ω (interior_subset hω)) 3).le)
    (fun ω _ x _ ↦ (((hlin_w ω).mul_const x).exp).congr_deriv (by dsimp [ϕ]; ring))
    (fun ω _ x _ ↦
      ((hlin_w ω).fun_mul ((hlin_w ω).mul_const x).exp).congr_deriv (by dsimp [ϕ']; ring))
    (fun ω _ x _ ↦ ((harg_x ω x).exp).congr_deriv (by dsimp [u']; ring))
    (fun ω _ x _ ↦
      ((hasDerivAt_neg x).fun_mul (harg_x ω x).exp).congr_deriv (by dsimp [ϕ']; ring))
    (fun ω hω _ _ ↦ nw_helm (hw_pos ω (interior_subset hω)))
    (fun ω hω _ _ ↦
      nw_helm_deriv (hw_pos ω (interior_subset hω)) (hw1_pos ω (interior_subset hω)))
    (fun ω _ ↦ nw_wronskian_cont ω)
    (fun ω hω ↦
      nw_wronskian_tendsto (hw_pos ω (interior_subset hω)) (hw1_pos ω (interior_subset hω)))
    (fun ω hω ↦ MeasureTheory.IntegrableOn.congr_fun
      (integrableOn_exp_mul_Ioi (by linarith [hw1_pos ω (interior_subset hω)]) 0)
      (fun x _ ↦ (hsq_exp ω x).symm) measurableSet_Ioi)
    (fun ω hω ↦ by
      have h2κ : -2 * (ω + 1) < 0 := by linarith [hw1_pos ω (interior_subset hω)]
      have heq : (∫ x in Ioi (0 : ℝ), u x ω ^ 2) =
          ∫ x in Ioi (0 : ℝ), Real.exp (-2 * (ω + 1) * x) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hsq_exp ω x
      rw [heq, integral_exp_mul_Ioi h2κ 0]; simp only [mul_zero, Real.exp_zero]
      exact div_pos_of_neg_of_neg (by norm_num) (by linarith))
    (fun ω hω ↦ by
      let c := (ω + 1) ^ 2 * (-dε 0 ω / ε 0 ω ^ 2)
      have hexp : IntegrableOn (fun x ↦ Real.exp (-2 * (ω + 1) * x)) (Ioi 0) :=
        integrableOn_exp_mul_Ioi (by linarith [hw1_pos ω (interior_subset hω)]) 0
      exact MeasureTheory.IntegrableOn.congr_fun (hexp.const_mul c)
        (fun x _ ↦ by dsimp [c, u', ε, dε]; rw [mul_pow, hsq_exp ω x]; ring) measurableSet_Ioi)
  refine ⟨hanti, fun w hw ↦ ?_⟩
  rw [freqSurfaceImpedancePlus_eq_div_of_continuousAt ε₁ u u' w
    (by dsimp [u]; fun_prop) (by dsimp [u']; fun_prop)]
  dsimp [u, u', ε₁]; simp only [mul_zero, Real.exp_zero, mul_one]
  field_simp [ne_of_gt (hw1_pos w hw), ne_of_gt (hw_pos w hw)]

/-! ### Flux-Continuous Piecewise-`C¹` Helmholtz Wronskian Monotonicity -/

/-- Flux-form dispersive Wronskian `𝒲(x) := v(x) ϕ(x) - u(x) ψ(x)` for a flux-continuous solution
`(u, v)` (`v = (1 / ε) u'`) and its frequency derivative `(ϕ, ψ) = (∂_ω u, ∂_ω v)`. -/
def fluxWronskian (u v ϕ ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  v x * ϕ x - u x * ψ x

/-- Definitional unfolding of `fluxWronskian`. -/
theorem fluxWronskian_def (u v ϕ ψ : ℝ → ℝ) :
    fluxWronskian u v ϕ ψ = fun x ↦ v x * ϕ x - u x * ψ x := by
  ext x; unfold fluxWronskian; rfl

/-- Pointwise evaluation of `fluxWronskian`. -/
@[simp, grind =]
theorem fluxWronskian_apply (u v ϕ ψ : ℝ → ℝ) (x : ℝ) :
    fluxWronskian u v ϕ ψ x = v x * ϕ x - u x * ψ x := by
  unfold fluxWronskian; rfl

/-- Spatial derivative identity for `fluxWronskian` along the first-order flux Helmholtz system
`u' = ε v`, `v' = -μ₀ ω² u` and its frequency-differentiated system
`ϕ' = dε · v + ε · ψ`, `ψ' = -2 μ₀ ω u - μ₀ ω² ϕ`:
`𝒲'(x) = 2 μ₀ ω u(x)² + dε(x) v(x)²`. -/
theorem hasDerivAt_fluxWronskian {ε dε u v ϕ ψ : ℝ → ℝ} {μ₀ ω x : ℝ}
    (hu : HasDerivAt u (ε x * v x) x)
    (hv : HasDerivAt v (-μ₀ * ω ^ 2 * u x) x)
    (hϕ : HasDerivAt ϕ (dε x * v x + ε x * ψ x) x)
    (hψ : HasDerivAt ψ (-2 * μ₀ * ω * u x - μ₀ * ω ^ 2 * ϕ x) x) :
    HasDerivAt (fluxWronskian u v ϕ ψ) (2 * μ₀ * ω * u x ^ 2 + dε x * v x ^ 2) x := by
  rw [fluxWronskian_def]
  convert (hv.mul hϕ).sub (hu.mul hψ) using 1
  ring

/-- Fundamental theorem of calculus for a continuous function on `[a, b]` that is differentiable
with derivative `f'` outside a finite set of interface points in `(a, b)`. -/
theorem integral_eq_sub_of_hasDerivAt_off_finite {f f' : ℝ → ℝ} {a b : ℝ} {S : Set ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b)) (hfin : (S ∩ Ioo a b).Finite)
    (hderiv : ∀ x ∈ Ioo a b, x ∉ S → HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    ∫ x in a..b, f' x = f b - f a := by
  have hmain : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → ContinuousOn f (Icc a b) →
      ∀ (hfin : (S ∩ Ioo a b).Finite), hfin.toFinset.card = n →
      (∀ x ∈ Ioo a b, x ∉ S → HasDerivAt f (f' x) x) →
      IntervalIntegrable f' volume a b →
      ∫ x in a..b, f' x = f b - f a := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hab hcont hfin hcard hderiv hint
      by_cases hemp : hfin.toFinset = ∅
      · refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
          (fun x hx ↦ hderiv x hx fun hxS ↦ ?_) hint
        have hmem : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hxS, hx⟩
        simp [hemp] at hmem
      · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have ⟨_, hac, hcb⟩ : c ∈ S ∧ a < c ∧ c < b := hfin.mem_toFinset.mp hc
        have hsub_ac : S ∩ Ioo a c ⊆ S ∩ Ioo a b :=
          inter_subset_inter_right S (Ioo_subset_Ioo_right hcb.le)
        have hsub_cb : S ∩ Ioo c b ⊆ S ∩ Ioo a b :=
          inter_subset_inter_right S (Ioo_subset_Ioo_left hac.le)
        have hfin_ac : (S ∩ Ioo a c).Finite := hfin.subset hsub_ac
        have hfin_cb : (S ∩ Ioo c b).Finite := hfin.subset hsub_cb
        have hssub_ac : hfin_ac.toFinset ⊂ hfin.toFinset :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨fun x hx ↦ hfin.mem_toFinset.mpr (hsub_ac (hfin_ac.mem_toFinset.mp hx)),
             fun heq ↦ lt_irrefl c (hfin_ac.mem_toFinset.mp (heq.symm ▸ hc)).2.2⟩
        have hssub_cb : hfin_cb.toFinset ⊂ hfin.toFinset :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨fun x hx ↦ hfin.mem_toFinset.mpr (hsub_cb (hfin_cb.mem_toFinset.mp hx)),
             fun heq ↦ lt_irrefl c (hfin_cb.mem_toFinset.mp (heq.symm ▸ hc)).2.1⟩
        have hint_ac : IntervalIntegrable f' volume a c :=
          hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hac.le hcb.le))
        have hint_cb : IntervalIntegrable f' volume c b :=
          hint.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hac.le hcb.le) right_mem_uIcc)
        have hI_ac := ih _ (hcard ▸ Finset.card_lt_card hssub_ac) a c hac.le
          (hcont.mono (Icc_subset_Icc_right hcb.le)) hfin_ac rfl
          (fun x hx hxS ↦ hderiv x ⟨hx.1, hx.2.trans hcb⟩ hxS) hint_ac
        have hI_cb := ih _ (hcard ▸ Finset.card_lt_card hssub_cb) c b hcb.le
          (hcont.mono (Icc_subset_Icc_left hac.le)) hfin_cb rfl
          (fun x hx hxS ↦ hderiv x ⟨hac.trans hx.1, hx.2⟩ hxS) hint_cb
        rw [← intervalIntegral.integral_add_adjacent_intervals hint_ac hint_cb, hI_ac, hI_cb]
        ring
  exact hmain _ a b hab hcont hfin rfl hderiv hint

/-- Integrating `fluxWronskian`'s derivative on `[0, +∞)` across a locally-finite interface set `S`
yields `fluxWronskian u v ϕ ψ 0 < 0` when `𝒲(x) → 0` as `x → +∞`, `μ₀ > 0`, `ω > 0`,
`∫_0^∞ u² > 0`, and `0 ≤ dε` off `S`. -/
theorem fluxWronskian_zero_neg_right {dε u v ϕ ψ : ℝ → ℝ} {S : Set ℝ} {μ₀ ω : ℝ}
    (hS : ∀ b > (0 : ℝ), (S ∩ Ioo 0 b).Finite)
    (hW_deriv : ∀ x ∈ Ioi (0 : ℝ), x ∉ S →
      HasDerivAt (fluxWronskian u v ϕ ψ) (2 * μ₀ * ω * u x ^ 2 + dε x * v x ^ 2) x)
    (hW_cont : ContinuousOn (fluxWronskian u v ϕ ψ) (Ici 0))
    (hW_tendsto : Tendsto (fluxWronskian u v ϕ ψ) atTop (𝓝 0))
    (hμ₀ : 0 < μ₀) (hω : 0 < ω)
    (hu_int : IntegrableOn (fun x ↦ u x ^ 2) (Ioi 0))
    (hu_pos : 0 < ∫ x in Ioi (0 : ℝ), u x ^ 2)
    (hdε_int : IntegrableOn (fun x ↦ dε x * v x ^ 2) (Ioi 0))
    (hdε_nonneg : ∀ x ∈ Ioi (0 : ℝ), x ∉ S → 0 ≤ dε x) :
    fluxWronskian u v ϕ ψ 0 < 0 := by
  let f' : ℝ → ℝ := fun x ↦ 2 * μ₀ * ω * u x ^ 2 + dε x * v x ^ 2
  have hW_int : IntegrableOn f' (Ioi 0) := (hu_int.const_mul (2 * μ₀ * ω)).add hdε_int
  have hev_eq : (fun b ↦ ∫ x in (0 : ℝ)..b, f' x) =ᶠ[atTop]
      fun b ↦ fluxWronskian u v ϕ ψ b - fluxWronskian u v ϕ ψ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    exact integral_eq_sub_of_hasDerivAt_off_finite hb.le (hW_cont.mono Icc_subset_Ici_self)
      (hS b hb) (fun x hx hxS ↦ hW_deriv x hx.1 hxS)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
        (hW_int.mono_set Ioc_subset_Ioi_self))
  have hftc : ∫ x in Ioi (0 : ℝ), f' x = 0 - fluxWronskian u v ϕ ψ 0 :=
    tendsto_nhds_unique
      ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hW_int tendsto_id).congr' hev_eq)
      (hW_tendsto.sub_const _)
  have hsplit : ∫ x in Ioi (0 : ℝ), f' x =
      2 * μ₀ * ω * (∫ x in Ioi (0 : ℝ), u x ^ 2) + ∫ x in Ioi (0 : ℝ), dε x * v x ^ 2 := by
    dsimp only [f']
    rw [integral_add (hu_int.const_mul (2 * μ₀ * ω)) hdε_int, integral_const_mul]
  have hterm1 : 0 < 2 * μ₀ * ω * (∫ x in Ioi (0 : ℝ), u x ^ 2) :=
    mul_pos (mul_pos (mul_pos zero_lt_two hμ₀) hω) hu_pos
  have hS_cnt : (S ∩ Ioi (0 : ℝ)).Countable :=
    (Set.countable_iUnion fun n : ℕ ↦ (hS (n + 1) (by positivity)).countable).mono
      fun x ⟨hxS, hx0⟩ ↦ by
        refine Set.mem_iUnion.mpr ⟨Nat.floor x, ?_⟩
        exact ⟨hxS, hx0, Nat.lt_floor_add_one x⟩
  have hS_ae : ∀ᵐ x ∂volume, x ∉ S ∩ Ioi (0 : ℝ) := by
    rw [ae_iff]
    simpa only [Classical.not_not, Set.ofPred_mem_eq] using hS_cnt.measure_zero volume
  have hterm2 : 0 ≤ ∫ x in Ioi (0 : ℝ), dε x * v x ^ 2 :=
    setIntegral_nonneg_ae measurableSet_Ioi <| hS_ae.mono fun x hx hx_mem ↦
      mul_nonneg (hdε_nonneg x hx_mem fun hxS ↦ hx ⟨hxS, hx_mem⟩) (sq_nonneg _)
  linarith

/-- Integrating `fluxWronskian`'s derivative on `(-∞, 0]` across a locally-finite interface set `S`
yields `0 < fluxWronskian u v ϕ ψ 0` when `𝒲(x) → 0` as `x → -∞`, `μ₀ > 0`, `ω > 0`,
`∫_{-∞}^0 u² > 0`, and `0 ≤ dε` off `S`. -/
theorem fluxWronskian_zero_pos_left {dε u v ϕ ψ : ℝ → ℝ} {S : Set ℝ} {μ₀ ω : ℝ}
    (hS : ∀ a < (0 : ℝ), (S ∩ Ioo a 0).Finite)
    (hW_deriv : ∀ x ∈ Iio (0 : ℝ), x ∉ S →
      HasDerivAt (fluxWronskian u v ϕ ψ) (2 * μ₀ * ω * u x ^ 2 + dε x * v x ^ 2) x)
    (hW_cont : ContinuousOn (fluxWronskian u v ϕ ψ) (Iic 0))
    (hW_tendsto : Tendsto (fluxWronskian u v ϕ ψ) atBot (𝓝 0))
    (hμ₀ : 0 < μ₀) (hω : 0 < ω)
    (hu_int : IntegrableOn (fun x ↦ u x ^ 2) (Iio 0))
    (hu_pos : 0 < ∫ x in Iio (0 : ℝ), u x ^ 2)
    (hdε_int : IntegrableOn (fun x ↦ dε x * v x ^ 2) (Iio 0))
    (hdε_nonneg : ∀ x ∈ Iio (0 : ℝ), x ∉ S → 0 ≤ dε x) :
    0 < fluxWronskian u v ϕ ψ 0 := by
  let f' : ℝ → ℝ := fun x ↦ 2 * μ₀ * ω * u x ^ 2 + dε x * v x ^ 2
  have hW_int_Iio : IntegrableOn f' (Iio 0) := (hu_int.const_mul (2 * μ₀ * ω)).add hdε_int
  have hW_int_Iic : IntegrableOn f' (Iic 0) := hW_int_Iio.congr_set_ae Iio_ae_eq_Iic.symm
  have hev_eq : (fun a ↦ ∫ x in a..(0 : ℝ), f' x) =ᶠ[atBot]
      fun a ↦ fluxWronskian u v ϕ ψ 0 - fluxWronskian u v ϕ ψ a := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with a ha
    exact integral_eq_sub_of_hasDerivAt_off_finite ha.le (hW_cont.mono Icc_subset_Iic_self)
      (hS a ha) (fun x hx hxS ↦ hW_deriv x hx.2 hxS)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr
        (hW_int_Iic.mono_set Ioc_subset_Iic_self))
  have hftc : ∫ x in Iic (0 : ℝ), f' x = fluxWronskian u v ϕ ψ 0 - 0 :=
    tendsto_nhds_unique
      ((MeasureTheory.intervalIntegral_tendsto_integral_Iic 0 hW_int_Iic tendsto_id).congr' hev_eq)
      (tendsto_const_nhds.sub hW_tendsto)
  rw [MeasureTheory.integral_Iic_eq_integral_Iio] at hftc
  have hsplit : ∫ x in Iio (0 : ℝ), f' x =
      2 * μ₀ * ω * (∫ x in Iio (0 : ℝ), u x ^ 2) + ∫ x in Iio (0 : ℝ), dε x * v x ^ 2 := by
    dsimp only [f']
    rw [integral_add (hu_int.const_mul (2 * μ₀ * ω)) hdε_int, integral_const_mul]
  have hterm1 : 0 < 2 * μ₀ * ω * (∫ x in Iio (0 : ℝ), u x ^ 2) :=
    mul_pos (mul_pos (mul_pos zero_lt_two hμ₀) hω) hu_pos
  have hS_cnt : (S ∩ Iio (0 : ℝ)).Countable :=
    (Set.countable_iUnion fun n : ℕ ↦
      (hS (-((n : ℝ) + 1)) (neg_lt_zero.mpr (by positivity))).countable).mono
      fun x ⟨hxS, hx0⟩ ↦ by
        refine Set.mem_iUnion.mpr ⟨Nat.floor (-x), ?_⟩
        exact ⟨hxS, by linarith [Nat.lt_floor_add_one (-x)], hx0⟩
  have hS_ae : ∀ᵐ x ∂volume, x ∉ S ∩ Iio (0 : ℝ) := by
    rw [ae_iff]
    simpa only [Classical.not_not, Set.ofPred_mem_eq] using hS_cnt.measure_zero volume
  have hterm2 : 0 ≤ ∫ x in Iio (0 : ℝ), dε x * v x ^ 2 :=
    setIntegral_nonneg_ae measurableSet_Iio <| hS_ae.mono fun x hx hx_mem ↦
      mul_nonneg (hdε_nonneg x hx_mem fun hxS ↦ hx ⟨hxS, hx_mem⟩) (sq_nonneg _)
  linarith

/-- Pointwise negative frequency derivative of the right flux surface impedance
`ω ↦ u(0, ω) / v(0, ω)` for a flux-continuous piecewise-`C¹` Helmholtz solution on `[0, +∞)`
with locally-finite interface set `S`. -/
theorem hasDerivAt_fluxImpedancePlus_neg_of_helmholtz
    (ε dε u v ϕ ψ : ℝ → ℝ → ℝ) (S : Set ℝ) (μ₀ ω : ℝ)
    (hμ₀ : 0 < μ₀) (hω : 0 < ω) (hv0_ne : v 0 ω ≠ 0)
    (hS : ∀ b > (0 : ℝ), (S ∩ Ioo 0 b).Finite)
    (hdε_nonneg : ∀ x ∈ Ioi (0 : ℝ), x ∉ S → 0 ≤ dε x ω)
    (hu_deriv_w : HasDerivAt (fun w ↦ u 0 w) (ϕ 0 ω) ω)
    (hv_deriv_w : HasDerivAt (fun w ↦ v 0 w) (ψ 0 ω) ω)
    (hu_deriv_x : ∀ x ∈ Ioi (0 : ℝ), x ∉ S →
      HasDerivAt (fun y ↦ u y ω) (ε x ω * v x ω) x)
    (hv_deriv_x : ∀ x ∈ Ioi (0 : ℝ), x ∉ S →
      HasDerivAt (fun y ↦ v y ω) (-μ₀ * ω ^ 2 * u x ω) x)
    (hϕ_deriv_x : ∀ x ∈ Ioi (0 : ℝ), x ∉ S →
      HasDerivAt (fun y ↦ ϕ y ω) (dε x ω * v x ω + ε x ω * ψ x ω) x)
    (hψ_deriv_x : ∀ x ∈ Ioi (0 : ℝ), x ∉ S →
      HasDerivAt (fun y ↦ ψ y ω) (-2 * μ₀ * ω * u x ω - μ₀ * ω ^ 2 * ϕ x ω) x)
    (hW_cont : ContinuousOn (fluxWronskian (fun y ↦ u y ω) (fun y ↦ v y ω)
      (fun y ↦ ϕ y ω) (fun y ↦ ψ y ω)) (Ici 0))
    (hW_tendsto : Tendsto (fluxWronskian (fun y ↦ u y ω) (fun y ↦ v y ω)
      (fun y ↦ ϕ y ω) (fun y ↦ ψ y ω)) atTop (𝓝 0))
    (hu_int : IntegrableOn (fun x ↦ u x ω ^ 2) (Ioi 0))
    (hu_pos : 0 < ∫ x in Ioi (0 : ℝ), u x ω ^ 2)
    (hdε_int : IntegrableOn (fun x ↦ dε x ω * v x ω ^ 2) (Ioi 0)) :
    ∃ dZp : ℝ, HasDerivAt (fun w ↦ u 0 w / v 0 w) dZp ω ∧ dZp < 0 := by
  have hW_neg : fluxWronskian (fun y ↦ u y ω) (fun y ↦ v y ω)
      (fun y ↦ ϕ y ω) (fun y ↦ ψ y ω) 0 < 0 :=
    fluxWronskian_zero_neg_right (dε := fun y ↦ dε y ω) hS
      (fun x hx hxS ↦ hasDerivAt_fluxWronskian (ε := fun y ↦ ε y ω) (dε := fun y ↦ dε y ω)
        (hu_deriv_x x hx hxS) (hv_deriv_x x hx hxS)
        (hϕ_deriv_x x hx hxS) (hψ_deriv_x x hx hxS))
      hW_cont hW_tendsto hμ₀ hω hu_int hu_pos hdε_int hdε_nonneg
  refine ⟨(ϕ 0 ω * v 0 ω - u 0 ω * ψ 0 ω) / v 0 ω ^ 2, hu_deriv_w.div hv_deriv_w hv0_ne, ?_⟩
  apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero hv0_ne)
  rw [fluxWronskian_apply] at hW_neg
  linarith

/-- Pointwise negative frequency derivative of the left flux surface impedance
`ω ↦ -(u(0, ω) / v(0, ω))` for a flux-continuous piecewise-`C¹` Helmholtz solution on `(-∞, 0]`
with locally-finite interface set `S`. -/
theorem hasDerivAt_fluxImpedanceMinus_neg_of_helmholtz
    (ε dε u v ϕ ψ : ℝ → ℝ → ℝ) (S : Set ℝ) (μ₀ ω : ℝ)
    (hμ₀ : 0 < μ₀) (hω : 0 < ω) (hv0_ne : v 0 ω ≠ 0)
    (hS : ∀ a < (0 : ℝ), (S ∩ Ioo a 0).Finite)
    (hdε_nonneg : ∀ x ∈ Iio (0 : ℝ), x ∉ S → 0 ≤ dε x ω)
    (hu_deriv_w : HasDerivAt (fun w ↦ u 0 w) (ϕ 0 ω) ω)
    (hv_deriv_w : HasDerivAt (fun w ↦ v 0 w) (ψ 0 ω) ω)
    (hu_deriv_x : ∀ x ∈ Iio (0 : ℝ), x ∉ S →
      HasDerivAt (fun y ↦ u y ω) (ε x ω * v x ω) x)
    (hv_deriv_x : ∀ x ∈ Iio (0 : ℝ), x ∉ S →
      HasDerivAt (fun y ↦ v y ω) (-μ₀ * ω ^ 2 * u x ω) x)
    (hϕ_deriv_x : ∀ x ∈ Iio (0 : ℝ), x ∉ S →
      HasDerivAt (fun y ↦ ϕ y ω) (dε x ω * v x ω + ε x ω * ψ x ω) x)
    (hψ_deriv_x : ∀ x ∈ Iio (0 : ℝ), x ∉ S →
      HasDerivAt (fun y ↦ ψ y ω) (-2 * μ₀ * ω * u x ω - μ₀ * ω ^ 2 * ϕ x ω) x)
    (hW_cont : ContinuousOn (fluxWronskian (fun y ↦ u y ω) (fun y ↦ v y ω)
      (fun y ↦ ϕ y ω) (fun y ↦ ψ y ω)) (Iic 0))
    (hW_tendsto : Tendsto (fluxWronskian (fun y ↦ u y ω) (fun y ↦ v y ω)
      (fun y ↦ ϕ y ω) (fun y ↦ ψ y ω)) atBot (𝓝 0))
    (hu_int : IntegrableOn (fun x ↦ u x ω ^ 2) (Iio 0))
    (hu_pos : 0 < ∫ x in Iio (0 : ℝ), u x ω ^ 2)
    (hdε_int : IntegrableOn (fun x ↦ dε x ω * v x ω ^ 2) (Iio 0)) :
    ∃ dZm : ℝ, HasDerivAt (fun w ↦ -(u 0 w / v 0 w)) dZm ω ∧ dZm < 0 := by
  have hW_pos : 0 < fluxWronskian (fun y ↦ u y ω) (fun y ↦ v y ω)
      (fun y ↦ ϕ y ω) (fun y ↦ ψ y ω) 0 :=
    fluxWronskian_zero_pos_left (dε := fun y ↦ dε y ω) hS
      (fun x hx hxS ↦ hasDerivAt_fluxWronskian (ε := fun y ↦ ε y ω) (dε := fun y ↦ dε y ω)
        (hu_deriv_x x hx hxS) (hv_deriv_x x hx hxS)
        (hϕ_deriv_x x hx hxS) (hψ_deriv_x x hx hxS))
      hW_cont hW_tendsto hμ₀ hω hu_int hu_pos hdε_int hdε_nonneg
  refine ⟨-((ϕ 0 ω * v 0 ω - u 0 ω * ψ 0 ω) / v 0 ω ^ 2),
    (hu_deriv_w.div hv_deriv_w hv0_ne).neg, ?_⟩
  rw [neg_lt_zero]
  apply div_pos _ (sq_pos_of_ne_zero hv0_ne)
  rw [fluxWronskian_apply] at hW_pos
  linarith

/-- End-to-end strict anti-monotonicity of the right flux surface impedance `ω ↦ u(0, ω) / v(0, ω)`
on a convex band-gap interval `A`, for a flux-continuous piecewise-`C¹` Helmholtz solution on
`[0, +∞)` with locally-finite layer-interface set `S`. -/
theorem fluxImpedancePlus_strictAntiOn_of_helmholtz
    (ε dε u v ϕ ψ : ℝ → ℝ → ℝ) (S : Set ℝ) (μ₀ : ℝ) (A : Set ℝ)
    (hA : Convex ℝ A) (hμ₀ : 0 < μ₀) (hω_pos : ∀ ω ∈ interior A, 0 < ω)
    (hS : ∀ b > (0 : ℝ), (S ∩ Ioo 0 b).Finite)
    (hu0_cont : ContinuousOn (fun w ↦ u 0 w) A)
    (hv0_cont : ContinuousOn (fun w ↦ v 0 w) A)
    (hv0_ne : ∀ w ∈ A, v 0 w ≠ 0)
    (hdε_nonneg : ∀ ω ∈ interior A, ∀ x ∈ Ioi (0 : ℝ), x ∉ S → 0 ≤ dε x ω)
    (hu_deriv_w : ∀ ω ∈ interior A, HasDerivAt (fun w ↦ u 0 w) (ϕ 0 ω) ω)
    (hv_deriv_w : ∀ ω ∈ interior A, HasDerivAt (fun w ↦ v 0 w) (ψ 0 ω) ω)
    (hu_deriv_x : ∀ ω ∈ interior A, ∀ x ∈ Ioi (0 : ℝ), x ∉ S →
      HasDerivAt (fun y ↦ u y ω) (ε x ω * v x ω) x)
    (hv_deriv_x : ∀ ω ∈ interior A, ∀ x ∈ Ioi (0 : ℝ), x ∉ S →
      HasDerivAt (fun y ↦ v y ω) (-μ₀ * ω ^ 2 * u x ω) x)
    (hϕ_deriv_x : ∀ ω ∈ interior A, ∀ x ∈ Ioi (0 : ℝ), x ∉ S →
      HasDerivAt (fun y ↦ ϕ y ω) (dε x ω * v x ω + ε x ω * ψ x ω) x)
    (hψ_deriv_x : ∀ ω ∈ interior A, ∀ x ∈ Ioi (0 : ℝ), x ∉ S →
      HasDerivAt (fun y ↦ ψ y ω) (-2 * μ₀ * ω * u x ω - μ₀ * ω ^ 2 * ϕ x ω) x)
    (hW_cont : ∀ ω ∈ interior A, ContinuousOn (fluxWronskian (fun y ↦ u y ω) (fun y ↦ v y ω)
      (fun y ↦ ϕ y ω) (fun y ↦ ψ y ω)) (Ici 0))
    (hW_tendsto : ∀ ω ∈ interior A, Tendsto (fluxWronskian (fun y ↦ u y ω) (fun y ↦ v y ω)
      (fun y ↦ ϕ y ω) (fun y ↦ ψ y ω)) atTop (𝓝 0))
    (hu_int : ∀ ω ∈ interior A, IntegrableOn (fun x ↦ u x ω ^ 2) (Ioi 0))
    (hu_pos : ∀ ω ∈ interior A, 0 < ∫ x in Ioi (0 : ℝ), u x ω ^ 2)
    (hdε_int : ∀ ω ∈ interior A, IntegrableOn (fun x ↦ dε x ω * v x ω ^ 2) (Ioi 0)) :
    StrictAntiOn (fun w ↦ u 0 w / v 0 w) A := by
  refine strictAntiOn_of_deriv_neg hA (hu0_cont.div hv0_cont hv0_ne) fun ω hω ↦ ?_
  obtain ⟨dZp, hd, hd_neg⟩ := hasDerivAt_fluxImpedancePlus_neg_of_helmholtz ε dε u v ϕ ψ S μ₀ ω
    hμ₀ (hω_pos ω hω) (hv0_ne ω (interior_subset hω)) hS (hdε_nonneg ω hω)
    (hu_deriv_w ω hω) (hv_deriv_w ω hω) (hu_deriv_x ω hω) (hv_deriv_x ω hω)
    (hϕ_deriv_x ω hω) (hψ_deriv_x ω hω) (hW_cont ω hω) (hW_tendsto ω hω)
    (hu_int ω hω) (hu_pos ω hω) (hdε_int ω hω)
  rwa [hd.deriv]

/-- End-to-end strict anti-monotonicity of the left flux surface impedance
`ω ↦ -(u(0, ω) / v(0, ω))` on a convex band-gap interval `A`, for a flux-continuous piecewise-`C¹`
Helmholtz solution on `(-∞, 0]` with locally-finite layer-interface set `S`. -/
theorem fluxImpedanceMinus_strictAntiOn_of_helmholtz
    (ε dε u v ϕ ψ : ℝ → ℝ → ℝ) (S : Set ℝ) (μ₀ : ℝ) (A : Set ℝ)
    (hA : Convex ℝ A) (hμ₀ : 0 < μ₀) (hω_pos : ∀ ω ∈ interior A, 0 < ω)
    (hS : ∀ a < (0 : ℝ), (S ∩ Ioo a 0).Finite)
    (hu0_cont : ContinuousOn (fun w ↦ u 0 w) A)
    (hv0_cont : ContinuousOn (fun w ↦ v 0 w) A)
    (hv0_ne : ∀ w ∈ A, v 0 w ≠ 0)
    (hdε_nonneg : ∀ ω ∈ interior A, ∀ x ∈ Iio (0 : ℝ), x ∉ S → 0 ≤ dε x ω)
    (hu_deriv_w : ∀ ω ∈ interior A, HasDerivAt (fun w ↦ u 0 w) (ϕ 0 ω) ω)
    (hv_deriv_w : ∀ ω ∈ interior A, HasDerivAt (fun w ↦ v 0 w) (ψ 0 ω) ω)
    (hu_deriv_x : ∀ ω ∈ interior A, ∀ x ∈ Iio (0 : ℝ), x ∉ S →
      HasDerivAt (fun y ↦ u y ω) (ε x ω * v x ω) x)
    (hv_deriv_x : ∀ ω ∈ interior A, ∀ x ∈ Iio (0 : ℝ), x ∉ S →
      HasDerivAt (fun y ↦ v y ω) (-μ₀ * ω ^ 2 * u x ω) x)
    (hϕ_deriv_x : ∀ ω ∈ interior A, ∀ x ∈ Iio (0 : ℝ), x ∉ S →
      HasDerivAt (fun y ↦ ϕ y ω) (dε x ω * v x ω + ε x ω * ψ x ω) x)
    (hψ_deriv_x : ∀ ω ∈ interior A, ∀ x ∈ Iio (0 : ℝ), x ∉ S →
      HasDerivAt (fun y ↦ ψ y ω) (-2 * μ₀ * ω * u x ω - μ₀ * ω ^ 2 * ϕ x ω) x)
    (hW_cont : ∀ ω ∈ interior A, ContinuousOn (fluxWronskian (fun y ↦ u y ω) (fun y ↦ v y ω)
      (fun y ↦ ϕ y ω) (fun y ↦ ψ y ω)) (Iic 0))
    (hW_tendsto : ∀ ω ∈ interior A, Tendsto (fluxWronskian (fun y ↦ u y ω) (fun y ↦ v y ω)
      (fun y ↦ ϕ y ω) (fun y ↦ ψ y ω)) atBot (𝓝 0))
    (hu_int : ∀ ω ∈ interior A, IntegrableOn (fun x ↦ u x ω ^ 2) (Iio 0))
    (hu_pos : ∀ ω ∈ interior A, 0 < ∫ x in Iio (0 : ℝ), u x ω ^ 2)
    (hdε_int : ∀ ω ∈ interior A, IntegrableOn (fun x ↦ dε x ω * v x ω ^ 2) (Iio 0)) :
    StrictAntiOn (fun w ↦ -(u 0 w / v 0 w)) A := by
  refine strictAntiOn_of_deriv_neg hA (hu0_cont.div hv0_cont hv0_ne).neg fun ω hω ↦ ?_
  obtain ⟨dZm, hd, hd_neg⟩ := hasDerivAt_fluxImpedanceMinus_neg_of_helmholtz ε dε u v ϕ ψ S μ₀ ω
    hμ₀ (hω_pos ω hω) (hv0_ne ω (interior_subset hω)) hS (hdε_nonneg ω hω)
    (hu_deriv_w ω hω) (hv_deriv_w ω hω) (hu_deriv_x ω hω) (hv_deriv_x ω hω)
    (hϕ_deriv_x ω hω) (hψ_deriv_x ω hω) (hW_cont ω hω) (hW_tendsto ω hω)
    (hu_int ω hω) (hu_pos ω hω) (hdε_int ω hω)
  rwa [hd.deriv]

/-! ### Band-Gap Endpoint and Intermediate-Value Helpers -/

/-- A strictly anti-monotone function on `(ω_low, ω_high)` with a nonnegative left-hand limit at
`ω_high` is strictly positive throughout `(ω_low, ω_high)`. -/
theorem strictly_pos_on_Ioo_of_strictAntiOn_tendsto_nonneg {f : ℝ → ℝ} {ω_low ω_high L : ℝ}
    (hanti : StrictAntiOn f (Ioo ω_low ω_high))
    (htend : Tendsto f (𝓝[<] ω_high) (𝓝 L)) (hL : 0 ≤ L) :
    ∀ ω ∈ Ioo ω_low ω_high, 0 < f ω := by
  intro ω hω
  have hy_gt : ω < (ω + ω_high) / 2 := by linarith [hω.2]
  have hy_lt : (ω + ω_high) / 2 < ω_high := by linarith [hω.2]
  have hy_mem : (ω + ω_high) / 2 ∈ Ioo ω_low ω_high := ⟨hω.1.trans hy_gt, hy_lt⟩
  have hfy_le_L : L ≤ f ((ω + ω_high) / 2) := by
    refine le_of_tendsto htend ?_
    have hev : ∀ᶠ z in 𝓝[<] ω_high, z ∈ Ioo ((ω + ω_high) / 2) ω_high := Ioo_mem_nhdsLT hy_lt
    rw [eventually_nhdsWithin_iff] at hev ⊢
    filter_upwards [hev] with z hz hz_lt
    have hz_in := hz hz_lt
    exact (hanti hy_mem ⟨hy_mem.1.trans hz_in.1, hz_lt⟩ hz_in.1).le
  exact lt_of_le_of_lt (hL.trans hfy_le_L) (hanti hω hy_mem hy_gt)

/-- A strictly anti-monotone function on `(ω_low, ω_high)` with a nonpositive right-hand limit at
`ω_low` is strictly negative throughout `(ω_low, ω_high)`. -/
theorem strictly_neg_on_Ioo_of_strictAntiOn_tendsto_nonpos {f : ℝ → ℝ} {ω_low ω_high L : ℝ}
    (hanti : StrictAntiOn f (Ioo ω_low ω_high))
    (htend : Tendsto f (𝓝[>] ω_low) (𝓝 L)) (hL : L ≤ 0) :
    ∀ ω ∈ Ioo ω_low ω_high, f ω < 0 := by
  intro ω hω
  have hy_gt : ω_low < (ω_low + ω) / 2 := by linarith [hω.1]
  have hy_lt : (ω_low + ω) / 2 < ω := by linarith [hω.1]
  have hy_mem : (ω_low + ω) / 2 ∈ Ioo ω_low ω_high := ⟨hy_gt, hy_lt.trans hω.2⟩
  have hL_le_fy : f ((ω_low + ω) / 2) ≤ L := by
    refine ge_of_tendsto htend ?_
    have hev : ∀ᶠ z in 𝓝[>] ω_low, z ∈ Ioo ω_low ((ω_low + ω) / 2) := Ioo_mem_nhdsGT hy_gt
    rw [eventually_nhdsWithin_iff] at hev ⊢
    filter_upwards [hev] with z hz hz_gt
    have hz_in := hz hz_gt
    exact (hanti ⟨hz_gt, hz_in.2.trans hy_mem.2⟩ hy_mem hz_in.2).le
  exact lt_of_lt_of_le (hanti hy_mem hω hy_lt) (hL_le_fy.trans hL)

/-- If `Z₀(ω) → +∞` as `ω ↓ ω_low` and `ω_low < ω_high`, then `Z₀(ω₁) > 0` for some
`ω₁ ∈ (ω_low, ω_high)`. -/
theorem exists_pos_of_tendsto_nhdsGT_atTop {Z₀ : ℝ → ℝ} {ω_low ω_high : ℝ}
    (hω : ω_low < ω_high) (htop : Tendsto Z₀ (𝓝[>] ω_low) atTop) :
    ∃ ω₁ ∈ Ioo ω_low ω_high, 0 < Z₀ ω₁ := by
  obtain ⟨ω₁, hZ, hmem⟩ := ((tendsto_atTop.mp htop 1).and (Ioo_mem_nhdsGT hω)).exists
  exact ⟨ω₁, hmem, by linarith⟩

/-- If `Z₀(ω) → -∞` as `ω ↑ ω_high` and `ω_low < ω_high`, then `Z₀(ω₂) < 0` for some
`ω₂ ∈ (ω_low, ω_high)`. -/
theorem exists_neg_of_tendsto_nhdsLT_atBot {Z₀ : ℝ → ℝ} {ω_low ω_high : ℝ}
    (hω : ω_low < ω_high) (hbot : Tendsto Z₀ (𝓝[<] ω_high) atBot) :
    ∃ ω₂ ∈ Ioo ω_low ω_high, Z₀ ω₂ < 0 := by
  obtain ⟨ω₂, hZ, hmem⟩ := ((tendsto_atBot.mp hbot (-1)).and (Ioo_mem_nhdsLT hω)).exists
  exact ⟨ω₂, hmem, by linarith⟩

/-- If `Z₀(ω) → L_low > 0` as `ω ↓ ω_low` and `ω_low < ω_high`, then `Z₀(ω₁) > 0` for some
`ω₁ ∈ (ω_low, ω_high)`. -/
theorem exists_pos_of_tendsto_nhdsGT_pos {Z₀ : ℝ → ℝ} {ω_low ω_high L_low : ℝ}
    (hω : ω_low < ω_high) (hlim : Tendsto Z₀ (𝓝[>] ω_low) (𝓝 L_low)) (hL : 0 < L_low) :
    ∃ ω₁ ∈ Ioo ω_low ω_high, 0 < Z₀ ω₁ := by
  obtain ⟨ω₁, hZ, hmem⟩ := ((hlim.eventually (Ioi_mem_nhds hL)).and (Ioo_mem_nhdsGT hω)).exists
  exact ⟨ω₁, hmem, hZ⟩

/-- If `Z₀(ω) → L_high < 0` as `ω ↑ ω_high` and `ω_low < ω_high`, then `Z₀(ω₂) < 0` for some
`ω₂ ∈ (ω_low, ω_high)`. -/
theorem exists_neg_of_tendsto_nhdsLT_neg {Z₀ : ℝ → ℝ} {ω_low ω_high L_high : ℝ}
    (hω : ω_low < ω_high) (hlim : Tendsto Z₀ (𝓝[<] ω_high) (𝓝 L_high)) (hL : L_high < 0) :
    ∃ ω₂ ∈ Ioo ω_low ω_high, Z₀ ω₂ < 0 := by
  obtain ⟨ω₂, hZ, hmem⟩ := ((hlim.eventually (Iio_mem_nhds hL)).and (Ioo_mem_nhdsLT hω)).exists
  exact ⟨ω₂, hmem, hZ⟩

/-- Endpoint sign helper for `Z₀(ω) = Z⁻(ω) + Z⁺(ω)` on `(ω_low, ω_high)`: whenever the lower
boundary approaches `+∞` or a strictly positive finite limit and the upper boundary approaches
`-∞` or a strictly negative finite limit, `Z₀` takes both strictly positive and strictly negative
values on `(ω_low, ω_high)`. -/
theorem exists_pos_and_neg_of_tendsto_atTop_atBot {Z₀ : ℝ → ℝ} {ω_low ω_high : ℝ}
    (hω : ω_low < ω_high)
    (hleft : Tendsto Z₀ (𝓝[>] ω_low) atTop ∨
      ∃ L_low : ℝ, Tendsto Z₀ (𝓝[>] ω_low) (𝓝 L_low) ∧ 0 < L_low)
    (hright : Tendsto Z₀ (𝓝[<] ω_high) atBot ∨
      ∃ L_high : ℝ, Tendsto Z₀ (𝓝[<] ω_high) (𝓝 L_high) ∧ L_high < 0) :
    (∃ ω₁ ∈ Ioo ω_low ω_high, 0 < Z₀ ω₁) ∧
      (∃ ω₂ ∈ Ioo ω_low ω_high, Z₀ ω₂ < 0) :=
  ⟨hleft.elim (exists_pos_of_tendsto_nhdsGT_atTop hω)
      (fun ⟨_, hlim, hL⟩ ↦ exists_pos_of_tendsto_nhdsGT_pos hω hlim hL),
   hright.elim (exists_neg_of_tendsto_nhdsLT_atBot hω)
      (fun ⟨_, hlim, hL⟩ ↦ exists_neg_of_tendsto_nhdsLT_neg hω hlim hL)⟩

/-- A continuous, strictly anti-monotone function on `(ω_low, ω_high)` taking both strictly
positive and strictly negative values has a unique root in `(ω_low, ω_high)`. -/
theorem existsUnique_zero_of_continuousOn_strictAntiOn {Z₀ : ℝ → ℝ} {ω_low ω_high : ℝ}
    (hcont : ContinuousOn Z₀ (Ioo ω_low ω_high))
    (hanti : StrictAntiOn Z₀ (Ioo ω_low ω_high))
    (hpos : ∃ ω₁ ∈ Ioo ω_low ω_high, 0 < Z₀ ω₁)
    (hneg : ∃ ω₂ ∈ Ioo ω_low ω_high, Z₀ ω₂ < 0) :
    ∃! ω_m ∈ Ioo ω_low ω_high, Z₀ ω_m = 0 := by
  obtain ⟨ω₁, hω₁, hZ₁⟩ := hpos
  obtain ⟨ω₂, hω₂, hZ₂⟩ := hneg
  have hω₁₂ : ω₁ < ω₂ := by
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact not_lt_of_gt (hanti hω₂ hω₁ hlt) (hZ₂.trans hZ₁)
    · exact lt_irrefl _ (hZ₂.trans hZ₁)
  have hsub : Icc ω₁ ω₂ ⊆ Ioo ω_low ω_high := Icc_subset_Ioo hω₁.1 hω₂.2
  obtain ⟨ω_m, hω_m_sub, hZ_m⟩ := intermediate_value_Ioo' hω₁₂.le (hcont.mono hsub) ⟨hZ₂, hZ₁⟩
  have hω_m : ω_m ∈ Ioo ω_low ω_high := Ioo_subset_Icc_self.trans hsub hω_m_sub
  exact ⟨ω_m, ⟨hω_m, hZ_m⟩, fun ω' ⟨hω', hZ'⟩ ↦ hanti.injOn hω' hω_m (hZ'.trans hZ_m.symm)⟩

end Papers.arxiv_2311_05998

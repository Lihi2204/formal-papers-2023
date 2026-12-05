module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistühler,
   "On Phase Boundaries in Relativistic Korteweg Fluids", arXiv:2308.12135 (v1),
   https://arxiv.org/abs/2308.12135. Original paper copyright (c) 2023 Heinrich Freistühler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Papers.arxiv_2308_12135.VanDerWaals

/-!
# Rankine–Hugoniot Equilibrium States and Maxwell Construction

Formalization of the Rankine–Hugoniot equilibrium conditions and Maxwell construction
(`\label{RHem}`–`\label{Maxwell}`, `lines 456–511`) from Section 4.1 of Heinrich Freistühler,
*On Phase Boundaries in Relativistic Korteweg Fluids* (`arXiv:2308.12135v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Rankine–Hugoniot conditions**:
  `rankineHugoniotEuler`, `rankineHugoniotMass`, `reducedRH`,
  `rankineHugoniot_iff_reducedRH`, `rankineHugoniot_zero_iff_reducedRH`.
- **Relativistic Maxwell states** (Lemma 4.1):
  `maxwellEqualAreaIntegral`, `deriv_sub_eq_maxwellEqualAreaIntegral`,
  `existsUnique_barotropicPressure_roots`, `existsUnique_maxwellState`, `maxwellEquilibrium`,
  `maxwellSoundIndex`, `maxwellMomentumFlux`, `maxwellLiquidDensity`, `maxwellVaporDensity`.
- **Counterexamples**:
  - `not_exists_maxwellState_rBoundedVdW`: shows why the vapor-pressure reachability hypothesis
    `∃ ν > νB, barotropicPressure r νA ≤ barotropicPressure r ν` is essential for Lemma 4.1,
    using `rBoundedVdW`.
  - `not_deriv_sub_eq_integral_pressure_div_id_polyVdW`: counterexample on `polyVdW` showing the
    misprinted integrand $\check p(\nu)/\nu$ in `\label{Maxwell}` (`line 501`) does not equal
    $r'(\nu_+) - r'(\nu_-)$; the exact integrand is $(\check p(\nu) - \pi)/\nu^2$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_12135

open Filter MeasureTheory Set Topology
open scoped Interval

section RankineHugoniot

/-- Rankine–Hugoniot jump relations for the 1D ideal barotropic Euler equations:
$(\rho + p) U^0 U^1 = q^0$ and $(\rho + p) (U^1)^2 + p = q^1$ with $\rho = r(\nu)$ and
$p = \check p(\nu)$. -/
def rankineHugoniotEuler (r : ℝ → ℝ) (q0 q1 ν U0 U1 : ℝ) : Prop :=
  (r ν + barotropicPressure r ν) * U0 * U1 = q0 ∧
    (r ν + barotropicPressure r ν) * U1 ^ 2 + barotropicPressure r ν = q1

/-- Definitional unfolding lemma for `rankineHugoniotEuler`. -/
theorem rankineHugoniotEuler_def (r : ℝ → ℝ) (q0 q1 ν U0 U1 : ℝ) :
    rankineHugoniotEuler r q0 q1 ν U0 U1 ↔
      (r ν + barotropicPressure r ν) * U0 * U1 = q0 ∧
        (r ν + barotropicPressure r ν) * U1 ^ 2 + barotropicPressure r ν = q1 :=
  Iff.rfl

/-- Rankine–Hugoniot mass/entropy flux relation $\nu U^1 = m$. -/
def rankineHugoniotMass (m ν U1 : ℝ) : Prop :=
  ν * U1 = m

/-- Definitional unfolding lemma for `rankineHugoniotMass`. -/
theorem rankineHugoniotMass_def (m ν U1 : ℝ) :
    rankineHugoniotMass m ν U1 ↔ ν * U1 = m :=
  Iff.rfl

/-- Reduced Rankine–Hugoniot equilibrium system:
$(r'(\nu))^2 (1 + m^2 / \nu^2) = c^2$ and $\check p(\nu) + (r'(\nu) / \nu) m^2 = q^1$. -/
def reducedRH (r : ℝ → ℝ) (m c q1 ν : ℝ) : Prop :=
  (deriv r ν) ^ 2 * (1 + m ^ 2 / ν ^ 2) = c ^ 2 ∧
    barotropicPressure r ν + (deriv r ν / ν) * m ^ 2 = q1

/-- Definitional unfolding lemma for `reducedRH`. -/
theorem reducedRH_def (r : ℝ → ℝ) (m c q1 ν : ℝ) :
    reducedRH r m c q1 ν ↔
      (deriv r ν) ^ 2 * (1 + m ^ 2 / ν ^ 2) = c ^ 2 ∧
        barotropicPressure r ν + (deriv r ν / ν) * m ^ 2 = q1 :=
  Iff.rfl

/-- Equivalence between the full Rankine–Hugoniot system and the reduced system for $m > 0$ with
$q^0 = c m$, $c > 0$, $\nu > 0$, $U^0 > 0$, and unit-timelike normalization
$(U^0)^2 - (U^1)^2 = 1$. -/
theorem rankineHugoniot_iff_reducedRH {r : ℝ → ℝ} [IsBarotropicFluidEOS r]
    {m c q1 ν U0 U1 : ℝ} (hm : 0 < m) (hc : 0 < c) (hν : 0 < ν) (hU0 : 0 < U0)
    (hunit : U0 ^ 2 - U1 ^ 2 = 1) :
    (rankineHugoniotEuler r (c * m) q1 ν U0 U1 ∧ rankineHugoniotMass m ν U1) ↔
      (U1 = m / ν ∧ reducedRH r m c q1 ν) := by
  have hdr_pos : 0 < deriv r ν := IsBarotropicFluidEOS.deriv_pos hν
  have hρp : r ν + barotropicPressure r ν = ν * deriv r ν := add_barotropicPressure_self r ν
  constructor
  · rintro ⟨⟨h1, h2⟩, hmass⟩
    rw [rankineHugoniotMass_def] at hmass
    have hU1 : U1 = m / ν := (eq_div_iff hν.ne').mpr (by linarith)
    have hU0_sq : U0 ^ 2 = 1 + m ^ 2 / ν ^ 2 := by
      rw [hU1] at hunit; linarith [show (m / ν) ^ 2 = m ^ 2 / ν ^ 2 by ring]
    rw [hρp, hU1] at h1 h2
    have h1' : deriv r ν * U0 * m = c * m := by
      calc deriv r ν * U0 * m = ν * deriv r ν * U0 * (m / ν) := by field_simp [hν.ne']
        _ = c * m := h1
    have h1'' : deriv r ν * U0 = c := mul_right_cancel₀ hm.ne' h1'
    have hred1 : (deriv r ν) ^ 2 * (1 + m ^ 2 / ν ^ 2) = c ^ 2 := by rw [← hU0_sq]; nlinarith
    have hred2 : barotropicPressure r ν + (deriv r ν / ν) * m ^ 2 = q1 := by
      calc barotropicPressure r ν + (deriv r ν / ν) * m ^ 2 =
            ν * deriv r ν * (m / ν) ^ 2 + barotropicPressure r ν := by field_simp [hν.ne']; ring
        _ = q1 := h2
    exact ⟨hU1, hred1, hred2⟩
  · rintro ⟨hU1, hred1, hred2⟩
    have hmass : rankineHugoniotMass m ν U1 := by
      rw [rankineHugoniotMass_def, hU1]; exact mul_div_cancel₀ m hν.ne'
    have hU0_sq : U0 ^ 2 = 1 + m ^ 2 / ν ^ 2 := by
      rw [hU1] at hunit; linarith [show (m / ν) ^ 2 = m ^ 2 / ν ^ 2 by ring]
    have hsq : (deriv r ν * U0) ^ 2 = c ^ 2 := by
      calc (deriv r ν * U0) ^ 2 = (deriv r ν) ^ 2 * U0 ^ 2 := by ring
        _ = (deriv r ν) ^ 2 * (1 + m ^ 2 / ν ^ 2) := by rw [hU0_sq]
        _ = c ^ 2 := hred1
    have hprod_pos : 0 < deriv r ν * U0 := mul_pos hdr_pos hU0
    have h1'' : deriv r ν * U0 = c := by nlinarith
    refine ⟨⟨?_, ?_⟩, hmass⟩
    · rw [hρp, hU1]
      calc ν * deriv r ν * U0 * (m / ν) = (deriv r ν * U0) * m := by field_simp [hν.ne']
        _ = c * m := by rw [h1'']
    · rw [hρp, hU1]
      calc ν * deriv r ν * (m / ν) ^ 2 + barotropicPressure r ν =
            barotropicPressure r ν + (deriv r ν / ν) * m ^ 2 := by field_simp [hν.ne']; ring
        _ = q1 := hred2

/-- Equivalence between the zero-flux Rankine–Hugoniot equations and the zero-flux reduced
system. -/
theorem rankineHugoniot_zero_iff_reducedRH {r : ℝ → ℝ} [IsBarotropicFluidEOS r]
    {q0 q1 ν U0 U1 : ℝ} (hν : 0 < ν) (hU0 : 0 < U0) (hunit : U0 ^ 2 - U1 ^ 2 = 1) :
    (rankineHugoniotEuler r q0 q1 ν U0 U1 ∧ rankineHugoniotMass 0 ν U1) ↔
      (U1 = 0 ∧ U0 = 1 ∧ q0 = 0 ∧ ∃ c > 0, reducedRH r 0 c q1 ν) := by
  have hdr_pos : 0 < deriv r ν := IsBarotropicFluidEOS.deriv_pos hν
  constructor
  · rintro ⟨⟨h1, h2⟩, hmass⟩
    rw [rankineHugoniotMass_def] at hmass
    have hU1 : U1 = 0 := (mul_eq_zero.mp hmass).resolve_left hν.ne'
    have hU0_sq : U0 ^ 2 = 1 := by rw [hU1] at hunit; linarith
    have hU0_eq : U0 = 1 := by nlinarith
    have hq0 : q0 = 0 := by rw [hU1, mul_zero] at h1; exact h1.symm
    have hp : barotropicPressure r ν = q1 := by rw [hU1] at h2; simpa using h2
    refine ⟨hU1, hU0_eq, hq0, deriv r ν, hdr_pos, ?_⟩
    rw [reducedRH_def]
    simp [hp]
  · rintro ⟨hU1, _, hq0, c, _, _, hred2⟩
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at hred2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hU1, hq0]; ring
    · rw [hU1, hred2]; ring
    · rw [rankineHugoniotMass_def, hU1, mul_zero]

end RankineHugoniot

section MaxwellLemma

/-- Relativistic Maxwell equal-area integral
$\int_a^b \frac{\check p(\nu) - \pi}{\nu^2}\,d\nu$. -/
def maxwellEqualAreaIntegral (r : ℝ → ℝ) (π a b : ℝ) : ℝ :=
  ∫ ν in a..b, (barotropicPressure r ν - π) / ν ^ 2

/-- Definitional unfolding lemma for `maxwellEqualAreaIntegral`. -/
theorem maxwellEqualAreaIntegral_def (r : ℝ → ℝ) (π a b : ℝ) :
    maxwellEqualAreaIntegral r π a b =
      ∫ ν in a..b, (barotropicPressure r ν - π) / ν ^ 2 :=
  rfl

/-- First derivative $r'$ is differentiable at every $\nu > 0$ for a van der Waals EOS. -/
theorem differentiableAt_deriv_of_vdW {r : ℝ → ℝ} {νA νB : ℝ}
    [IsVanDerWaalsEOS r νA νB] {ν : ℝ} (hν : 0 < ν) :
    DifferentiableAt ℝ (deriv r) ν := by
  have h1 : ContDiffOn ℝ 1 (deriv r) (Ioi 0) :=
    (IsVanDerWaalsEOS.contDiffOn_two (r := r)).deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact (h1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hν)

/-- First derivative $r'$ is continuous on $(0, \infty)$ for a van der Waals EOS. -/
theorem continuousOn_deriv_of_vdW {r : ℝ → ℝ} {νA νB : ℝ}
    [IsVanDerWaalsEOS r νA νB] : ContinuousOn (deriv r) (Ioi 0) :=
  fun _ hν ↦
    (differentiableAt_deriv_of_vdW (νA := νA) (νB := νB) hν).continuousAt.continuousWithinAt

/-- Barotropic pressure $\check p$ is continuous on $(0, \infty)$ for a van der Waals EOS. -/
theorem continuousOn_barotropicPressure_of_vdW {r : ℝ → ℝ} {νA νB : ℝ}
    [IsVanDerWaalsEOS r νA νB] : ContinuousOn (barotropicPressure r) (Ioi 0) := by
  have heq : EqOn (barotropicPressure r) (fun ν ↦ ν * deriv r ν - r ν) (Ioi 0) :=
    fun _ _ ↦ rfl
  exact ((continuousOn_id.mul (continuousOn_deriv_of_vdW (νA := νA) (νB := νB))).sub
    (IsBarotropicFluidEOS.continuousOn (r := r))).congr heq

/-- Fundamental calculus identity underlying the relativistic Maxwell construction: for
$0 < a \le b$ with $\check p(a) = \check p(b) = \pi$,
$r'(b) - r'(a) = \int_a^b \frac{\check p(\nu) - \pi}{\nu^2}\,d\nu$. -/
theorem deriv_sub_eq_maxwellEqualAreaIntegral {r : ℝ → ℝ} {νA νB : ℝ}
    [IsVanDerWaalsEOS r νA νB] {π a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hpa : barotropicPressure r a = π) (hpb : barotropicPressure r b = π) :
    deriv r b - deriv r a = maxwellEqualAreaIntegral r π a b := by
  let F : ℝ → ℝ := fun ν ↦ deriv r ν - (barotropicPressure r ν - π) / ν
  have hsub : uIcc a b ⊆ Ioi 0 := fun ν hν ↦ ha.trans_le ((uIcc_of_le hab) ▸ hν).1
  have hF_deriv : ∀ ν ∈ uIcc a b,
      HasDerivAt F ((barotropicPressure r ν - π) / ν ^ 2) ν := by
    intro ν hν
    have hν_pos : 0 < ν := hsub hν
    have hdr : HasDerivAt (deriv r) (deriv (deriv r) ν) ν :=
      (differentiableAt_deriv_of_vdW (νA := νA) (νB := νB) hν_pos).hasDerivAt
    have hp : HasDerivAt (fun x ↦ barotropicPressure r x - π) (ν * deriv (deriv r) ν) ν :=
      (hasDerivAt_barotropicPressure (νA := νA) (νB := νB) hν_pos).sub_const π
    have hdiv := hp.fun_div (hasDerivAt_id ν) hν_pos.ne'
    refine (hdr.sub hdiv).congr_deriv ?_
    simp only [id_eq]
    field_simp [hν_pos.ne']
    ring
  have hcont_int :
      IntervalIntegrable (fun ν ↦ (barotropicPressure r ν - π) / ν ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    have hnum : ContinuousOn (fun ν ↦ barotropicPressure r ν - π) (uIcc a b) :=
      ((continuousOn_barotropicPressure_of_vdW (νA := νA) (νB := νB)).sub
        continuousOn_const).mono hsub
    have hden : ContinuousOn (fun ν : ℝ ↦ ν ^ 2) (uIcc a b) := continuousOn_id.pow 2
    exact hnum.div hden fun ν hν ↦ pow_ne_zero 2 (hsub hν).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont_int
  rw [maxwellEqualAreaIntegral_def, hftc]
  dsimp only [F]
  rw [hpa, hpb]
  ring

/-- Existence and uniqueness of left and right pressure roots $\nu_-(\pi) \in (0, \nu_A)$ and
$\nu_+(\pi) \in (\nu_B, \infty)$ for $\pi \in (\check p(\nu_B), \check p(\nu_A))$ under vapor
pressure reachability. -/
theorem existsUnique_barotropicPressure_roots {r : ℝ → ℝ} {νA νB : ℝ}
    [IsVanDerWaalsEOS r νA νB]
    (hvapor : ∃ ν > νB, barotropicPressure r νA ≤ barotropicPressure r ν)
    {π : ℝ} (hπB : barotropicPressure r νB < π) (hπA : π < barotropicPressure r νA) :
    (∃! ν : ℝ, ν ∈ Ioo 0 νA ∧ barotropicPressure r ν = π) ∧
      (∃! ν : ℝ, ν ∈ Ioi νB ∧ barotropicPressure r ν = π) := by
  have hνA : 0 < νA := IsVanDerWaalsEOS.hνA r
  have hAB : νA < νB := IsVanDerWaalsEOS.hAB r
  have hcont_p : ContinuousOn (barotropicPressure r) (Ioi 0) :=
    continuousOn_barotropicPressure_of_vdW (νA := νA) (νB := νB)
  constructor
  · have htend := tendsto_barotropicPressure_nhdsGT_zero (r := r) (νA := νA) (νB := νB)
    have hπ_pos : 0 < π :=
      (IsBarotropicFluidEOS.barotropicPressure_pos (r := r) (hνA.trans hAB)).trans hπB
    have hev : ∀ᶠ δ in 𝓝[>] 0, barotropicPressure r δ < π ∧ δ ∈ Ioo 0 νA :=
      (htend.eventually (gt_mem_nhds hπ_pos)).and (Ioo_mem_nhdsGT hνA)
    obtain ⟨δ, hδ_p, hδ_mem⟩ := hev.exists
    have hδ_pos : 0 < δ := hδ_mem.1
    have hδ_lt : δ < νA := hδ_mem.2
    have hIcc_sub : Icc δ νA ⊆ Ioi 0 := fun _ hx ↦ hδ_pos.trans_le hx.1
    obtain ⟨ν₁, hν₁_mem, hν₁_eq⟩ := intermediate_value_Icc hδ_lt.le (hcont_p.mono hIcc_sub)
      ⟨hδ_p.le, hπA.le⟩
    have hν₁_lt : ν₁ < νA := lt_of_le_of_ne hν₁_mem.2 fun h ↦ by subst h; linarith
    refine ⟨ν₁, ⟨⟨hδ_pos.trans_le hν₁_mem.1, hν₁_lt⟩, hν₁_eq⟩, ?_⟩
    rintro ν ⟨hν_mem, hν_eq⟩
    exact (strictMonoOn_barotropicPressure_left (νA := νA) (νB := νB)).injOn
      ⟨hν_mem.1, hν_mem.2.le⟩ ⟨hδ_pos.trans_le hν₁_mem.1, hν₁_lt.le⟩ (hν_eq.trans hν₁_eq.symm)
  · obtain ⟨νhi, hνhi_gt, hνhi_p⟩ := exists_vapor_pressure_gt_of_ge hvapor
    have hIcc_sub : Icc νB νhi ⊆ Ioi 0 := fun _ hx ↦ (hνA.trans hAB).trans_le hx.1
    obtain ⟨ν₂, hν₂_mem, hν₂_eq⟩ := intermediate_value_Icc hνhi_gt.le (hcont_p.mono hIcc_sub)
      ⟨hπB.le, (hπA.trans hνhi_p).le⟩
    have hν₂_gt : νB < ν₂ := lt_of_le_of_ne hν₂_mem.1 fun h ↦ by subst h; linarith
    refine ⟨ν₂, ⟨hν₂_gt, hν₂_eq⟩, ?_⟩
    rintro ν ⟨hν_gt, hν_eq⟩
    exact (strictMonoOn_barotropicPressure_right (νA := νA) (νB := νB)).injOn
      hν_gt.le hν₂_gt.le (hν_eq.trans hν₂_eq.symm)

private lemma continuousOn_inverse_Icc {f g : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hf_mono : StrictMonoOn f (Icc a b))
    (hg_mem : ∀ y ∈ Icc c d, g y ∈ Icc a b)
    (hg_inv : ∀ y ∈ Icc c d, f (g y) = y) :
    ContinuousOn g (Icc c d) := by
  rw [Metric.continuousOn_iff]
  intro y hy ε hε
  have hgy : g y ∈ Icc a b := hg_mem y hy
  have hleft : ∃ δ₁ > 0, ∀ y' ∈ Icc c d, y - y' < δ₁ → g y - ε < g y' := by
    by_cases hga : a < g y
    · set x₁ := max a (g y - ε / 2)
      have hx₁_mem : x₁ ∈ Icc a b := ⟨le_max_left _ _, max_le hab (by linarith [hgy.2])⟩
      have hx₁_lt : x₁ < g y := max_lt hga (by linarith)
      have hfx₁ : f x₁ < y := by
        rw [← hg_inv y hy]
        exact hf_mono hx₁_mem hgy hx₁_lt
      refine ⟨y - f x₁, sub_pos.mpr hfx₁, fun y' hy' hdiff ↦ ?_⟩
      have hfy' : f x₁ < f (g y') := by rw [hg_inv y' hy']; linarith
      have hx₁_lt' : x₁ < g y' := by
        by_contra hle
        exact not_lt.mpr (hf_mono.monotoneOn (hg_mem y' hy') hx₁_mem (not_lt.mp hle)) hfy'
      have hge : g y - ε / 2 ≤ x₁ := le_max_right _ _
      linarith
    · refine ⟨1, zero_lt_one, fun y' hy' _ ↦ ?_⟩
      have hle : g y ≤ a := not_lt.mp hga
      linarith [(hg_mem y' hy').1]
  have hright : ∃ δ₂ > 0, ∀ y' ∈ Icc c d, y' - y < δ₂ → g y' < g y + ε := by
    by_cases hgb : g y < b
    · set x₂ := min b (g y + ε / 2)
      have hx₂_mem : x₂ ∈ Icc a b := ⟨le_min hab (by linarith [hgy.1]), min_le_left _ _⟩
      have hx₂_gt : g y < x₂ := lt_min hgb (by linarith)
      have hfx₂ : y < f x₂ := by
        rw [← hg_inv y hy]
        exact hf_mono hgy hx₂_mem hx₂_gt
      refine ⟨f x₂ - y, sub_pos.mpr hfx₂, fun y' hy' hdiff ↦ ?_⟩
      have hfy' : f (g y') < f x₂ := by rw [hg_inv y' hy']; linarith
      have hx₂_gt' : g y' < x₂ := by
        by_contra hle
        exact not_lt.mpr (hf_mono.monotoneOn hx₂_mem (hg_mem y' hy') (not_lt.mp hle)) hfy'
      have hle : x₂ ≤ g y + ε / 2 := min_le_right _ _
      linarith
    · refine ⟨1, zero_lt_one, fun y' hy' _ ↦ ?_⟩
      have hge : b ≤ g y := not_lt.mp hgb
      linarith [(hg_mem y' hy').2]
  obtain ⟨δ₁, hδ₁, h1⟩ := hleft
  obtain ⟨δ₂, hδ₂, h2⟩ := hright
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y' hy' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rw [abs_lt] at hdist ⊢
  constructor
  · have := h1 y' hy' (by linarith [min_le_left δ₁ δ₂])
    linarith
  · have := h2 y' hy' (by linarith [min_le_right δ₁ δ₂])
    linarith

/-- Maxwell state existence and uniqueness for zero flux on a van der Waals equation of state
with vapor pressure reachability: there exists a unique value $(c, q^1) \in (0, \infty)^2$ for
which the reduced Rankine–Hugoniot system at $m = 0$ has a unique liquid solution
$\nu_0^- \in (0, \nu_A)$ and a unique vapor solution $\nu_0^+ \in (\nu_B, \infty)$. -/
theorem existsUnique_maxwellState {r : ℝ → ℝ} {νA νB : ℝ}
    [IsVanDerWaalsEOS r νA νB]
    (hvapor : ∃ ν > νB, barotropicPressure r νA ≤ barotropicPressure r ν) :
    ∃! p : ℝ × ℝ, p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∧
      (∃! ν₀L : ℝ, ν₀L ∈ Ioo 0 νA ∧ reducedRH r 0 p.1 p.2 ν₀L) ∧
      (∃! ν₀R : ℝ, ν₀R ∈ Ioi νB ∧ reducedRH r 0 p.1 p.2 ν₀R) := by
  have hνA : 0 < νA := IsVanDerWaalsEOS.hνA r
  have hAB : νA < νB := IsVanDerWaalsEOS.hAB r
  set πB := barotropicPressure r νB
  set πA := barotropicPressure r νA
  have hπB_pos : 0 < πB := IsBarotropicFluidEOS.barotropicPressure_pos (r := r) (hνA.trans hAB)
  have hπBA : πB < πA := barotropicPressure_lt_of_vdW (r := r) (νA := νA) (νB := νB)
  have hcont_p : ContinuousOn (barotropicPressure r) (Ioi 0) :=
    continuousOn_barotropicPressure_of_vdW (νA := νA) (νB := νB)
  obtain ⟨δ₀, hδ₀_p, hδ₀_pos, hδ₀_lt⟩ :=
    ((tendsto_barotropicPressure_nhdsGT_zero (r := r) (νA := νA) (νB := νB)).eventually
      (gt_mem_nhds hπB_pos)).and (Ioo_mem_nhdsGT hνA) |>.exists
  obtain ⟨νhi₀, hνhi₀_gt, hνhi₀_p⟩ := exists_vapor_pressure_gt_of_ge hvapor
  have hex_left : ∀ π ∈ Icc πB πA, ∃ ν ∈ Icc δ₀ νA, barotropicPressure r ν = π := fun π hπ ↦
    intermediate_value_Icc hδ₀_lt.le (hcont_p.mono fun _ hx ↦ hδ₀_pos.trans_le hx.1)
      ⟨hδ₀_p.le.trans hπ.1, hπ.2⟩
  have hex_right : ∀ π ∈ Icc πB πA, ∃ ν ∈ Icc νB νhi₀, barotropicPressure r ν = π := fun π hπ ↦
    intermediate_value_Icc hνhi₀_gt.le
      (hcont_p.mono fun _ hx ↦ (hνA.trans hAB).trans_le hx.1)
      ⟨hπ.1, hπ.2.trans hνhi₀_p.le⟩
  let νL : ℝ → ℝ := fun π ↦
    if h : π ∈ Icc πB πA then Classical.choose (hex_left π h) else νA
  let νR : ℝ → ℝ := fun π ↦
    if h : π ∈ Icc πB πA then Classical.choose (hex_right π h) else νB
  have hνL_mem : ∀ π ∈ Icc πB πA, νL π ∈ Icc δ₀ νA := fun π hπ ↦ by
    simp only [νL, hπ, ↓reduceDIte]; exact (Classical.choose_spec (hex_left π hπ)).1
  have hνL_eq : ∀ π ∈ Icc πB πA, barotropicPressure r (νL π) = π := fun π hπ ↦ by
    simp only [νL, hπ, ↓reduceDIte]; exact (Classical.choose_spec (hex_left π hπ)).2
  have hνR_mem : ∀ π ∈ Icc πB πA, νR π ∈ Icc νB νhi₀ := fun π hπ ↦ by
    simp only [νR, hπ, ↓reduceDIte]; exact (Classical.choose_spec (hex_right π hπ)).1
  have hνR_eq : ∀ π ∈ Icc πB πA, barotropicPressure r (νR π) = π := fun π hπ ↦ by
    simp only [νR, hπ, ↓reduceDIte]; exact (Classical.choose_spec (hex_right π hπ)).2
  have hmonoL_Icc : StrictMonoOn (barotropicPressure r) (Icc δ₀ νA) :=
    (strictMonoOn_barotropicPressure_left (νA := νA) (νB := νB)).mono
      fun _ hx ↦ ⟨hδ₀_pos.trans_le hx.1, hx.2⟩
  have hmonoR_Icc : StrictMonoOn (barotropicPressure r) (Icc νB νhi₀) :=
    (strictMonoOn_barotropicPressure_right (νA := νA) (νB := νB)).mono
      fun _ hx ↦ hx.1
  have hcont_νL : ContinuousOn νL (Icc πB πA) :=
    continuousOn_inverse_Icc hδ₀_lt.le hmonoL_Icc hνL_mem hνL_eq
  have hcont_νR : ContinuousOn νR (Icc πB πA) :=
    continuousOn_inverse_Icc hνhi₀_gt.le hmonoR_Icc hνR_mem hνR_eq
  have hνR_πB : νR πB = νB :=
    hmonoR_Icc.injOn (hνR_mem πB (left_mem_Icc.mpr hπBA.le)) (left_mem_Icc.mpr hνhi₀_gt.le)
      (hνR_eq πB (left_mem_Icc.mpr hπBA.le))
  have hνL_πB_lt : νL πB < νA := by
    refine lt_of_le_of_ne (hνL_mem πB (left_mem_Icc.mpr hπBA.le)).2 fun h ↦ ?_
    have heq := hνL_eq πB (left_mem_Icc.mpr hπBA.le)
    rw [h] at heq
    linarith
  have hνL_πA : νL πA = νA :=
    hmonoL_Icc.injOn (hνL_mem πA (right_mem_Icc.mpr hπBA.le)) (right_mem_Icc.mpr hδ₀_lt.le)
      (hνL_eq πA (right_mem_Icc.mpr hπBA.le))
  have hνR_πA_gt : νB < νR πA := by
    refine lt_of_le_of_ne (hνR_mem πA (right_mem_Icc.mpr hπBA.le)).1 fun h ↦ ?_
    have heq := hνR_eq πA (right_mem_Icc.mpr hπBA.le)
    rw [← h] at heq
    linarith
  let I : ℝ → ℝ := fun π ↦ deriv r (νR π) - deriv r (νL π)
  have hcont_I : ContinuousOn I (Icc πB πA) := by
    have h1 : ContinuousOn (fun π ↦ deriv r (νR π)) (Icc πB πA) :=
      (continuousOn_deriv_of_vdW (νA := νA) (νB := νB)).comp hcont_νR
        fun π hπ ↦ (hνA.trans hAB).trans_le (hνR_mem π hπ).1
    have h2 : ContinuousOn (fun π ↦ deriv r (νL π)) (Icc πB πA) :=
      (continuousOn_deriv_of_vdW (νA := νA) (νB := νB)).comp hcont_νL
        fun π hπ ↦ hδ₀_pos.trans_le (hνL_mem π hπ).1
    exact h1.sub h2
  have hI_πB_pos : 0 < I πB := by
    dsimp only [I]
    rw [hνR_πB]
    have hνL_pos : 0 < νL πB := hδ₀_pos.trans_le (hνL_mem πB (left_mem_Icc.mpr hπBA.le)).1
    have hle : νL πB ≤ νB := hνL_πB_lt.le.trans hAB.le
    rw [deriv_sub_eq_maxwellEqualAreaIntegral (νA := νA) (νB := νB) hνL_pos hle
      (hνL_eq πB (left_mem_Icc.mpr hπBA.le)) rfl, maxwellEqualAreaIntegral_def]
    refine intervalIntegral.integral_pos (hνL_πB_lt.trans hAB) ?_ ?_ ?_
    · refine (((continuousOn_barotropicPressure_of_vdW (νA := νA) (νB := νB)).sub
        continuousOn_const).div (continuousOn_id.pow 2)
        fun ν (hν : 0 < ν) ↦ pow_ne_zero 2 hν.ne').mono ?_
      intro ν hν
      exact hνL_pos.trans_le hν.1
    · intro ν hν
      have hnonneg_num : 0 ≤ barotropicPressure r ν - πB := by
        by_cases hleA : ν ≤ νA
        · have hgt : πB < barotropicPressure r ν := by
            rw [← hνL_eq πB (left_mem_Icc.mpr hπBA.le)]
            exact strictMonoOn_barotropicPressure_left (νA := νA) (νB := νB)
              ⟨hνL_pos, hνL_πB_lt.le⟩ ⟨hνL_pos.trans hν.1, hleA⟩ hν.1
          linarith
        · have hgtA : νA < ν := not_le.mp hleA
          exact sub_nonneg.mpr
            ((strictAntiOn_barotropicPressure_mid (νA := νA) (νB := νB)).antitoneOn
              ⟨hgtA.le, hν.2⟩ (right_mem_Icc.mpr hAB.le) hν.2)
      exact div_nonneg hnonneg_num (sq_nonneg ν)
    · refine ⟨νA, ⟨hνL_πB_lt.le, hAB.le⟩, ?_⟩
      exact div_pos (sub_pos.mpr hπBA) (sq_pos_of_pos hνA)
  have hI_πA_neg : I πA < 0 := by
    dsimp only [I]
    rw [hνL_πA]
    have hle : νA ≤ νR πA := hAB.le.trans hνR_πA_gt.le
    rw [deriv_sub_eq_maxwellEqualAreaIntegral (νA := νA) (νB := νB) hνA hle
      rfl (hνR_eq πA (right_mem_Icc.mpr hπBA.le)), maxwellEqualAreaIntegral_def]
    have hneg_int :
        (∫ ν in νA..νR πA, (πA - barotropicPressure r ν) / ν ^ 2) > 0 := by
      refine intervalIntegral.integral_pos (hAB.trans hνR_πA_gt) ?_ ?_ ?_
      · refine ((continuousOn_const.sub
          (continuousOn_barotropicPressure_of_vdW (νA := νA) (νB := νB))).div
          (continuousOn_id.pow 2)
          fun ν (hν : 0 < ν) ↦ pow_ne_zero 2 hν.ne').mono ?_
        intro ν hν
        exact hνA.trans_le hν.1
      · intro ν hν
        have hnonneg_num : 0 ≤ πA - barotropicPressure r ν := by
          by_cases hleB : ν ≤ νB
          · have hlt : barotropicPressure r ν < πA :=
              strictAntiOn_barotropicPressure_mid (νA := νA) (νB := νB)
                (left_mem_Icc.mpr hAB.le) ⟨hν.1.le, hleB⟩ hν.1
            linarith
          · have hgtB : νB < ν := not_le.mp hleB
            have hleR : barotropicPressure r ν ≤ πA := by
              rw [← hνR_eq πA (right_mem_Icc.mpr hπBA.le)]
              exact (strictMonoOn_barotropicPressure_right (νA := νA) (νB := νB)).monotoneOn
                hgtB.le hνR_πA_gt.le hν.2
            linarith
        exact div_nonneg hnonneg_num (sq_nonneg ν)
      · refine ⟨νB, ⟨hAB.le, hνR_πA_gt.le⟩, ?_⟩
        exact div_pos (sub_pos.mpr hπBA) (sq_pos_of_pos (hνA.trans hAB))
    have heq_neg :
        (∫ ν in νA..νR πA, (barotropicPressure r ν - πA) / ν ^ 2) =
          -(∫ ν in νA..νR πA, (πA - barotropicPressure r ν) / ν ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun ν _ ↦ ?_
      ring
    linarith
  have hI_anti : StrictAntiOn I (Ioo πB πA) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo πB πA)
      (hcont_I.mono Ioo_subset_Icc_self) fun π hπ ↦ ?_
    rw [interior_Ioo] at hπ
    have hπ_Icc : π ∈ Icc πB πA := Ioo_subset_Icc_self hπ
    have hνL_in : νL π ∈ Ioo 0 νA := by
      refine ⟨hδ₀_pos.trans_le (hνL_mem π hπ_Icc).1, ?_⟩
      refine lt_of_le_of_ne (hνL_mem π hπ_Icc).2 fun h ↦ ?_
      have := hνL_eq π hπ_Icc
      rw [h] at this
      linarith [hπ.2]
    have hνR_in : νR π ∈ Ioi νB := by
      refine lt_of_le_of_ne (hνR_mem π hπ_Icc).1 fun h ↦ ?_
      have := hνR_eq π hπ_Icc
      rw [← h] at this
      linarith [hπ.1]
    have hdL_p : HasDerivAt (barotropicPressure r)
        (νL π * deriv (deriv r) (νL π)) (νL π) :=
      hasDerivAt_barotropicPressure (νA := νA) (νB := νB) hνL_in.1
    have hdR_p : HasDerivAt (barotropicPressure r)
        (νR π * deriv (deriv r) (νR π)) (νR π) :=
      hasDerivAt_barotropicPressure (νA := νA) (νB := νB) ((hνA.trans hAB).trans hνR_in)
    have h2L_pos : 0 < deriv (deriv r) (νL π) :=
      IsVanDerWaalsEOS.secondDeriv_pos_left (νL π) hνL_in
    have h2R_pos : 0 < deriv (deriv r) (νR π) :=
      IsVanDerWaalsEOS.secondDeriv_pos_right (νR π) hνR_in
    have hinvL : HasDerivAt νL (νL π * deriv (deriv r) (νL π))⁻¹ π := by
      refine HasDerivAt.of_local_left_inverse (f := barotropicPressure r)
        (hcont_νL.continuousAt (Icc_mem_nhds hπ.1 hπ.2)) ?_
        (mul_ne_zero hνL_in.1.ne' h2L_pos.ne') ?_
      · exact hdL_p
      · filter_upwards [Icc_mem_nhds hπ.1 hπ.2] with y hy
        exact hνL_eq y hy
    have hinvR : HasDerivAt νR (νR π * deriv (deriv r) (νR π))⁻¹ π := by
      refine HasDerivAt.of_local_left_inverse (f := barotropicPressure r)
        (hcont_νR.continuousAt (Icc_mem_nhds hπ.1 hπ.2)) ?_
        (mul_ne_zero ((hνA.trans hAB).trans hνR_in).ne' h2R_pos.ne') ?_
      · exact hdR_p
      · filter_upwards [Icc_mem_nhds hπ.1 hπ.2] with y hy
        exact hνR_eq y hy
    have hcompL : HasDerivAt (fun y ↦ deriv r (νL y)) ((νL π)⁻¹) π := by
      refine ((differentiableAt_deriv_of_vdW (νA := νA) (νB := νB) hνL_in.1).hasDerivAt.comp
        π hinvL).congr_deriv ?_
      field_simp [hνL_in.1.ne', h2L_pos.ne']
    have hcompR : HasDerivAt (fun y ↦ deriv r (νR y)) ((νR π)⁻¹) π := by
      have hνR_pos : 0 < νR π := (hνA.trans hAB).trans hνR_in
      refine ((differentiableAt_deriv_of_vdW (νA := νA) (νB := νB) hνR_pos).hasDerivAt.comp
        π hinvR).congr_deriv ?_
      field_simp [hνR_pos.ne', h2R_pos.ne']
    have hI_deriv : HasDerivAt I ((νR π)⁻¹ - (νL π)⁻¹) π := hcompR.sub hcompL
    rw [hI_deriv.deriv]
    have hlt : νL π < νR π := hνL_in.2.trans (hAB.trans hνR_in)
    have hinv_lt : (νR π)⁻¹ < (νL π)⁻¹ := inv_strictAnti₀ hνL_in.1 hlt
    linarith
  have hzero_Icc : (0 : ℝ) ∈ Icc (-I πB) (-I πA) := ⟨by linarith, by linarith⟩
  obtain ⟨πStar, hπStar_mem, hπStar_neg⟩ :=
    intermediate_value_Icc hπBA.le hcont_I.neg hzero_Icc
  have hI_πStar : I πStar = 0 := neg_eq_zero.mp hπStar_neg
  have hπStar_gt : πB < πStar := lt_of_le_of_ne hπStar_mem.1 fun h ↦ by
    rw [← h] at hI_πStar; linarith
  have hπStar_lt : πStar < πA := lt_of_le_of_ne hπStar_mem.2 fun h ↦ by
    rw [h] at hI_πStar; linarith
  have hπStar_pos : 0 < πStar := hπB_pos.trans hπStar_gt
  set cStar := deriv r (νL πStar)
  have hνL_star_in : νL πStar ∈ Ioo 0 νA := by
    refine ⟨hδ₀_pos.trans_le (hνL_mem πStar hπStar_mem).1, ?_⟩
    refine lt_of_le_of_ne (hνL_mem πStar hπStar_mem).2 fun h ↦ ?_
    have := hνL_eq πStar hπStar_mem; rw [h] at this; linarith
  have hνR_star_in : νR πStar ∈ Ioi νB := by
    refine lt_of_le_of_ne (hνR_mem πStar hπStar_mem).1 fun h ↦ ?_
    have := hνR_eq πStar hπStar_mem; rw [← h] at this; linarith
  have hcStar_pos : 0 < cStar := IsBarotropicFluidEOS.deriv_pos (r := r) hνL_star_in.1
  have hcStar_R : deriv r (νR πStar) = cStar := by
    dsimp only [I] at hI_πStar
    linarith
  have hred_star : ∀ {ν : ℝ}, 0 < ν →
      (reducedRH r 0 cStar πStar ν ↔ deriv r ν = cStar ∧ barotropicPressure r ν = πStar) := by
    intro ν hν
    rw [reducedRH_def]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, mul_one, mul_zero]
    constructor
    · rintro ⟨h1, h2⟩
      have hdr_pos : 0 < deriv r ν := IsBarotropicFluidEOS.deriv_pos hν
      exact ⟨by nlinarith, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1], h2⟩
  obtain ⟨huniqL, huniqR⟩ := existsUnique_barotropicPressure_roots (νA := νA) (νB := νB)
    hvapor hπStar_gt hπStar_lt
  refine ⟨(cStar, πStar), ⟨⟨hcStar_pos, hπStar_pos⟩, ?_, ?_⟩, ?_⟩
  · refine ⟨νL πStar, ⟨hνL_star_in, (hred_star hνL_star_in.1).mpr
      ⟨rfl, hνL_eq πStar hπStar_mem⟩⟩, ?_⟩
    rintro ν ⟨hν_in, hred⟩
    exact huniqL.unique ⟨hν_in, ((hred_star hν_in.1).mp hred).2⟩
      ⟨hνL_star_in, hνL_eq πStar hπStar_mem⟩
  · refine ⟨νR πStar, ⟨hνR_star_in, (hred_star ((hνA.trans hAB).trans hνR_star_in)).mpr
      ⟨hcStar_R, hνR_eq πStar hπStar_mem⟩⟩, ?_⟩
    rintro ν ⟨hν_in, hred⟩
    exact huniqR.unique ⟨hν_in, ((hred_star ((hνA.trans hAB).trans hν_in)).mp hred).2⟩
      ⟨hνR_star_in, hνR_eq πStar hπStar_mem⟩
  · rintro ⟨c, q1⟩ ⟨⟨hc, _⟩, ⟨ν₁, ⟨hν₁_in, hred₁⟩, _⟩, ⟨ν₂, ⟨hν₂_in, hred₂⟩, _⟩⟩
    have hc_pos : 0 < c := hc
    rw [reducedRH_def] at hred₁ hred₂
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, mul_one, mul_zero] at hred₁ hred₂
    have hq1_lt : q1 < πA := by
      rw [← hred₁.2]
      exact strictMonoOn_barotropicPressure_left (νA := νA) (νB := νB)
        ⟨hν₁_in.1, hν₁_in.2.le⟩ (right_mem_Ioc.mpr hνA) hν₁_in.2
    have hq1_gt : πB < q1 := by
      rw [← hred₂.2]
      exact strictMonoOn_barotropicPressure_right (νA := νA) (νB := νB)
        (le_refl νB) hν₂_in.le hν₂_in
    have hq1_Icc : q1 ∈ Icc πB πA := ⟨hq1_gt.le, hq1_lt.le⟩
    have hν₁_eq : ν₁ = νL q1 :=
      (strictMonoOn_barotropicPressure_left (νA := νA) (νB := νB)).injOn
        ⟨hν₁_in.1, hν₁_in.2.le⟩ ⟨hδ₀_pos.trans_le (hνL_mem q1 hq1_Icc).1,
          (hνL_mem q1 hq1_Icc).2⟩ (hred₁.2.trans (hνL_eq q1 hq1_Icc).symm)
    have hν₂_eq : ν₂ = νR q1 :=
      (strictMonoOn_barotropicPressure_right (νA := νA) (νB := νB)).injOn
        hν₂_in.le (hνR_mem q1 hq1_Icc).1 (hred₂.2.trans (hνR_eq q1 hq1_Icc).symm)
    have hc1 : deriv r ν₁ = c := by
      have hd₁ := IsBarotropicFluidEOS.deriv_pos (r := r) hν₁_in.1
      nlinarith only [hred₁.1, hc_pos, hd₁]
    have hc2 : deriv r ν₂ = c := by
      have hd₂ := IsBarotropicFluidEOS.deriv_pos (r := r) ((hνA.trans hAB).trans hν₂_in)
      nlinarith only [hred₂.1, hc_pos, hd₂]
    have hIq1 : I q1 = 0 := by
      dsimp only [I]
      rw [← hν₁_eq, ← hν₂_eq, hc1, hc2, sub_self]
    have hq1_star : q1 = πStar :=
      hI_anti.injOn ⟨hq1_gt, hq1_lt⟩ ⟨hπStar_gt, hπStar_lt⟩ (hIq1.trans hI_πStar.symm)
    have hc_star : c = cStar := by
      rw [← hc1, hν₁_eq, hq1_star]
    exact Prod.ext hc_star hq1_star

/-- Canonical Maxwell equilibrium pair $(c_0, q^1_0) \in (0, \infty)^2$ for a van der Waals
equation of state satisfying vapor pressure reachability. -/
def maxwellEquilibrium (r : ℝ → ℝ) (νA νB : ℝ) [IsVanDerWaalsEOS r νA νB]
    (hvapor : ∃ ν > νB, barotropicPressure r νA ≤ barotropicPressure r ν) : ℝ × ℝ :=
  Classical.choose (existsUnique_maxwellState (r := r) (νA := νA) (νB := νB) hvapor)

/-- Maxwell sound/Lichnerowicz index $c_0 > 0$. -/
def maxwellSoundIndex (r : ℝ → ℝ) (νA νB : ℝ) [IsVanDerWaalsEOS r νA νB]
    (hvapor : ∃ ν > νB, barotropicPressure r νA ≤ barotropicPressure r ν) : ℝ :=
  (maxwellEquilibrium r νA νB hvapor).1

/-- Maxwell equilibrium momentum flux / pressure $q^1_0 > 0$. -/
def maxwellMomentumFlux (r : ℝ → ℝ) (νA νB : ℝ) [IsVanDerWaalsEOS r νA νB]
    (hvapor : ∃ ν > νB, barotropicPressure r νA ≤ barotropicPressure r ν) : ℝ :=
  (maxwellEquilibrium r νA νB hvapor).2

/-- Liquid-branch Maxwell specific volume $\nu_0^- \in (0, \nu_A)$. -/
def maxwellLiquidDensity (r : ℝ → ℝ) (νA νB : ℝ) [IsVanDerWaalsEOS r νA νB]
    (hvapor : ∃ ν > νB, barotropicPressure r νA ≤ barotropicPressure r ν) : ℝ :=
  Classical.choose
    (Classical.choose_spec
      (existsUnique_maxwellState (r := r) (νA := νA) (νB := νB) hvapor)).1.2.1

/-- Vapor-branch Maxwell specific volume $\nu_0^+ \in (\nu_B, \infty)$. -/
def maxwellVaporDensity (r : ℝ → ℝ) (νA νB : ℝ) [IsVanDerWaalsEOS r νA νB]
    (hvapor : ∃ ν > νB, barotropicPressure r νA ≤ barotropicPressure r ν) : ℝ :=
  Classical.choose
    (Classical.choose_spec
      (existsUnique_maxwellState (r := r) (νA := νA) (νB := νB) hvapor)).1.2.2

section MaxwellAPI

variable {r : ℝ → ℝ} {νA νB : ℝ} [IsVanDerWaalsEOS r νA νB]
  (hvapor : ∃ ν > νB, barotropicPressure r νA ≤ barotropicPressure r ν)

/-- Definitional characterization of `maxwellEquilibrium` via its components. -/
theorem maxwellEquilibrium_def :
    maxwellEquilibrium r νA νB hvapor =
      (maxwellSoundIndex r νA νB hvapor, maxwellMomentumFlux r νA νB hvapor) :=
  rfl

/-- Positivity of the Maxwell enthalpy parameter $c_0 > 0$. -/
theorem maxwellSoundIndex_pos : 0 < maxwellSoundIndex r νA νB hvapor :=
  (Classical.choose_spec
    (existsUnique_maxwellState (r := r) (νA := νA) (νB := νB) hvapor)).1.1.1

/-- Positivity of the Maxwell pressure parameter $q^1_0 > 0$. -/
theorem maxwellMomentumFlux_pos : 0 < maxwellMomentumFlux r νA νB hvapor :=
  (Classical.choose_spec
    (existsUnique_maxwellState (r := r) (νA := νA) (νB := νB) hvapor)).1.1.2

/-- Liquid-branch Maxwell specific volume $\nu_0^- \in (0, \nu_A)$. -/
theorem maxwellLiquidDensity_mem : maxwellLiquidDensity r νA νB hvapor ∈ Ioo 0 νA :=
  (Classical.choose_spec
    (Classical.choose_spec
      (existsUnique_maxwellState (r := r) (νA := νA) (νB := νB) hvapor)).1.2.1).1.1

/-- Vapor-branch Maxwell specific volume $\nu_0^+ \in (\nu_B, \infty)$. -/
theorem maxwellVaporDensity_mem : maxwellVaporDensity r νA νB hvapor ∈ Ioi νB :=
  (Classical.choose_spec
    (Classical.choose_spec
      (existsUnique_maxwellState (r := r) (νA := νA) (νB := νB) hvapor)).1.2.2).1.1

/-- Strict ordering $\nu_0^- < \nu_0^+$ between the liquid and vapor Maxwell states. -/
theorem maxwellLiquidDensity_lt_vaporDensity :
    maxwellLiquidDensity r νA νB hvapor < maxwellVaporDensity r νA νB hvapor :=
  (maxwellLiquidDensity_mem hvapor).2.trans
    ((IsVanDerWaalsEOS.hAB r).trans (maxwellVaporDensity_mem hvapor))

/-- Reduced Rankine–Hugoniot relation at $\nu_0^-$ for $m = 0$. -/
theorem maxwellLiquidDensity_reducedRH :
    reducedRH r 0 (maxwellSoundIndex r νA νB hvapor)
      (maxwellMomentumFlux r νA νB hvapor) (maxwellLiquidDensity r νA νB hvapor) :=
  (Classical.choose_spec
    (Classical.choose_spec
      (existsUnique_maxwellState (r := r) (νA := νA) (νB := νB) hvapor)).1.2.1).1.2

/-- Reduced Rankine–Hugoniot relation at $\nu_0^+$ for $m = 0$. -/
theorem maxwellVaporDensity_reducedRH :
    reducedRH r 0 (maxwellSoundIndex r νA νB hvapor)
      (maxwellMomentumFlux r νA νB hvapor) (maxwellVaporDensity r νA νB hvapor) :=
  (Classical.choose_spec
    (Classical.choose_spec
      (existsUnique_maxwellState (r := r) (νA := νA) (νB := νB) hvapor)).1.2.2).1.2

/-- Equal Lichnerowicz index $r'(\nu_0^-) = c_0 = r'(\nu_0^+)$ at the Maxwell states. -/
theorem maxwellStates_deriv_eq :
    deriv r (maxwellLiquidDensity r νA νB hvapor) = maxwellSoundIndex r νA νB hvapor ∧
      deriv r (maxwellVaporDensity r νA νB hvapor) = maxwellSoundIndex r νA νB hvapor := by
  have hc := maxwellSoundIndex_pos hvapor
  have hνL := maxwellLiquidDensity_mem hvapor
  have hνR := maxwellVaporDensity_mem hvapor
  have hνA : 0 < νA := IsVanDerWaalsEOS.hνA r
  have hAB : νA < νB := IsVanDerWaalsEOS.hAB r
  have h1 := (maxwellLiquidDensity_reducedRH hvapor).1
  have h2 := (maxwellVaporDensity_reducedRH hvapor).1
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, mul_one] at h1 h2
  have hd1 := IsBarotropicFluidEOS.deriv_pos (r := r) hνL.1
  have hd2 := IsBarotropicFluidEOS.deriv_pos (r := r) ((hνA.trans hAB).trans hνR)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Equal barotropic pressure $\check p(\nu_0^-) = q^1_0 = \check p(\nu_0^+)$ at the Maxwell
states. -/
theorem maxwellStates_pressure_eq :
    barotropicPressure r (maxwellLiquidDensity r νA νB hvapor) =
        maxwellMomentumFlux r νA νB hvapor ∧
      barotropicPressure r (maxwellVaporDensity r νA νB hvapor) =
        maxwellMomentumFlux r νA νB hvapor := by
  have h1 := (maxwellLiquidDensity_reducedRH hvapor).2
  have h2 := (maxwellVaporDensity_reducedRH hvapor).2
  simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at h1 h2
  exact ⟨h1, h2⟩

end MaxwellAPI

/-- Counterexample showing that vapor-branch pressure reachability is indispensable for Maxwell
states: on the bounded-vapor van der Waals equation of state `rBoundedVdW` over $(2, 3)$, no
$(c, q^1) \in (0, \infty)^2$ admits simultaneous zero-flux reduced Rankine–Hugoniot roots in
$(0, 2)$ and $(3, \infty)$. -/
theorem not_exists_maxwellState_rBoundedVdW :
    ¬ ∃ (c q1 ν₀L ν₀R : ℝ), 0 < c ∧ 0 < q1 ∧ ν₀L ∈ Ioo 0 2 ∧ ν₀R ∈ Ioi 3 ∧
      reducedRH rBoundedVdW 0 c q1 ν₀L ∧ reducedRH rBoundedVdW 0 c q1 ν₀R := by
  rintro ⟨c, q1, ν₀L, ν₀R, hc, _, hνL, hνR, hredL, hredR⟩
  rw [reducedRH_def] at hredL hredR
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, mul_one, mul_zero] at hredL hredR
  have hνR_pos : 0 < ν₀R := lt_trans (by norm_num) hνR
  have hdL_pos : 0 < deriv rBoundedVdW ν₀L := IsBarotropicFluidEOS.deriv_pos hνL.1
  have hdR_pos : 0 < deriv rBoundedVdW ν₀R := IsBarotropicFluidEOS.deriv_pos hνR_pos
  have hcL : deriv rBoundedVdW ν₀L = c := by nlinarith [hredL.1]
  have hcR : deriv rBoundedVdW ν₀R = c := by nlinarith [hredR.1]
  have hc_gt : 9 / 2 < c := hcR ▸ deriv_rBoundedVdW_gt_of_three_lt hνR
  have h32_lt : (3 / 2 : ℝ) < ν₀L := by
    by_contra! hle
    have hmono := (strictMonoOn_deriv_left (r := rBoundedVdW) (νA := 2) (νB := 3)).monotoneOn
      ⟨hνL.1, hνL.2.le⟩ ⟨by norm_num, by norm_num⟩ hle
    rw [hcL, deriv_rBoundedVdW_three_halves] at hmono
    linarith
  have hp_gt : 153 / 64 < q1 := by
    have hlt := strictMonoOn_barotropicPressure_left (r := rBoundedVdW) (νA := 2) (νB := 3)
      ⟨by norm_num, by norm_num⟩ ⟨hνL.1, hνL.2.le⟩ h32_lt
    rw [barotropicPressure_rBoundedVdW_three_halves, hredL.2] at hlt
    exact hlt
  have hp_lt : q1 < 117 / 50 := by
    rw [← hredR.2]
    exact barotropicPressure_rBoundedVdW_lt_of_three_lt hνR
  linarith

/-- Counterexample for the misprinted equal-area integrand $\check p(\nu)/\nu$: for the
non-degenerate quartic van der Waals EOS `polyVdW` on $(2, 3)$, at the Maxwell states
$(\nu_0^-, \nu_0^+)$, $r'(\nu_0^+) - r'(\nu_0^-) = 0$, whereas
$\int_{\nu_0^-}^{\nu_0^+} \frac{\check p(\nu)}{\nu}\,d\nu > 0$. -/
theorem not_deriv_sub_eq_integral_pressure_div_id_polyVdW :
    let νL := maxwellLiquidDensity polyVdW 2 3 exists_vapor_pressure_ge_polyVdW
    let νR := maxwellVaporDensity polyVdW 2 3 exists_vapor_pressure_ge_polyVdW
    deriv polyVdW νR - deriv polyVdW νL ≠
      ∫ ν in νL..νR, barotropicPressure polyVdW ν / ν := by
  intro νL νR
  have hνL : νL ∈ Ioo 0 2 := maxwellLiquidDensity_mem exists_vapor_pressure_ge_polyVdW
  have hνR : νR ∈ Ioi 3 := maxwellVaporDensity_mem exists_vapor_pressure_ge_polyVdW
  have hd := maxwellStates_deriv_eq exists_vapor_pressure_ge_polyVdW
  have hlhs : deriv polyVdW νR - deriv polyVdW νL = 0 := by
    dsimp only [νL, νR]
    rw [hd.2, hd.1, sub_self]
  have hlt : νL < νR := hνL.2.trans (lt_trans (by norm_num) hνR)
  have hrhs_pos : 0 < ∫ ν in νL..νR, barotropicPressure polyVdW ν / ν := by
    refine intervalIntegral.integral_pos hlt ?_ ?_ ?_
    · refine ((continuousOn_barotropicPressure_of_vdW (r := polyVdW) (νA := 2) (νB := 3)).div
        continuousOn_id fun ν (hν : 0 < ν) ↦ ne_of_gt hν).mono ?_
      intro ν hν
      exact hνL.1.trans_le hν.1
    · intro ν hν
      have hν_pos : 0 < ν := hνL.1.trans hν.1
      exact div_nonneg
        (IsBarotropicFluidEOS.barotropicPressure_pos (r := polyVdW) hν_pos).le hν_pos.le
    · refine ⟨2, ⟨hνL.2.le, (lt_trans (by norm_num) hνR).le⟩, ?_⟩
      exact div_pos
        (IsBarotropicFluidEOS.barotropicPressure_pos (r := polyVdW) (by norm_num)) (by norm_num)
  linarith

end MaxwellLemma

end Papers.arxiv_2308_12135

end

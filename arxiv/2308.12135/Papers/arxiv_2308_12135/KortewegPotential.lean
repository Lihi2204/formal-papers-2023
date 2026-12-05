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

public import Papers.arxiv_2308_12135.RankineHugoniotCurve

/-!
# Effective Korteweg Potential and Stationary-Point Classification

Formalization of the effective 1D Korteweg potential $j_m$, the traveling-wave first integral
$J_{mc}$ (`\label{J}`, `lines 568–595`), and the three-stationary-point saddle/maximum theorem
(Lemma 4.4, `lines 596–636`) from Section 4 of Heinrich Freistühler,
*On Phase Boundaries in Relativistic Korteweg Fluids* (`arXiv:2308.12135v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- `kortewegRelTerm`, `hasDerivAt_kortewegRelTerm`, `deriv_kortewegRelTerm_eq_div_sqrt`,
  `hasDerivAt_deriv_kortewegRelTerm`: flux term $a_{mc}(\nu) = c\sqrt{m^2 + \nu^2}$ and derivatives.
- `kortewegPotential1D`, `hasDerivAt_kortewegPotential1D`, `hasDerivAt_deriv_kortewegPotential1D`:
  1D effective potential $j_{mc}(\nu) = r(\nu) - a_{mc}(\nu)$.
- `kortewegFirstIntegral`, `hasFDerivAt_kortewegFirstIntegral`,
  `fderiv_kortewegFirstIntegral_eq_zero_iff`, `hessian_kortewegFirstIntegral_zero_right`: first
  integral $J_{mc}(\nu, \omega)$, Fréchet derivative, and Hessian at $\omega = 0$.
- `deriv_kortewegPotential1D_eq_zero_of_reducedRH`, `kortewegPotential1D_eq_neg_of_reducedRH`,
  `kortewegFirstIntegral_zero_eq_neg_of_reducedRH`: Rankine–Hugoniot stationary and level bridges.
- `exists_kortewegPotential_stationaryPoints` (Lemma 4.4).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_12135

open Filter Set Topology

section KortewegEffectivePotential

/-- Relativistic kinetic/flux potential term $a_{mc}(\nu) = c\sqrt{m^2 + \nu^2}$. -/
def kortewegRelTerm (m c ν : ℝ) : ℝ := c * Real.sqrt (m ^ 2 + ν ^ 2)

/-- Definitional unfolding lemma for `kortewegRelTerm`. -/
theorem kortewegRelTerm_def (m c ν : ℝ) :
    kortewegRelTerm m c ν = c * Real.sqrt (m ^ 2 + ν ^ 2) := rfl

/-- First $\nu$-derivative of `kortewegRelTerm m c` at $\nu > 0$. -/
theorem hasDerivAt_kortewegRelTerm {m c ν : ℝ} (hν : 0 < ν) :
    HasDerivAt (kortewegRelTerm m c) (c * ν / Real.sqrt (m ^ 2 + ν ^ 2)) ν := by
  have hpos : 0 < m ^ 2 + ν ^ 2 := by positivity
  have hsq : HasDerivAt (fun x : ℝ ↦ m ^ 2 + x ^ 2) (2 * ν) ν := by
    simpa using (hasDerivAt_pow 2 ν).const_add (m ^ 2)
  refine ((hsq.sqrt hpos.ne').const_mul c).congr_deriv ?_
  have hs : Real.sqrt (m ^ 2 + ν ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hs]

/-- Closed-form first derivative of `kortewegRelTerm m c` for $\nu > 0$. -/
theorem deriv_kortewegRelTerm {m c ν : ℝ} (hν : 0 < ν) :
    deriv (kortewegRelTerm m c) ν = c * ν / Real.sqrt (m ^ 2 + ν ^ 2) :=
  (hasDerivAt_kortewegRelTerm hν).deriv

/-- Normalized form $a_{mc}'(\nu) = c / \sqrt{1 + (m / \nu)^2}$ for $\nu > 0$. -/
theorem deriv_kortewegRelTerm_eq_div_sqrt {m c ν : ℝ} (hν : 0 < ν) :
    deriv (kortewegRelTerm m c) ν = c / Real.sqrt (1 + (m / ν) ^ 2) := by
  rw [deriv_kortewegRelTerm hν]
  have hfac : m ^ 2 + ν ^ 2 = ν ^ 2 * (1 + (m / ν) ^ 2) := by field_simp [hν.ne']; ring
  rw [hfac, Real.sqrt_mul (sq_nonneg ν), Real.sqrt_sq hν.le, mul_comm c ν,
    mul_div_mul_left _ _ hν.ne']

/-- Second $\nu$-derivative of `kortewegRelTerm m c` at $\nu > 0$. -/
theorem hasDerivAt_deriv_kortewegRelTerm {m c ν : ℝ} (hν : 0 < ν) :
    HasDerivAt (deriv (kortewegRelTerm m c))
      (c * m ^ 2 / (Real.sqrt (m ^ 2 + ν ^ 2)) ^ 3) ν := by
  have hpos : 0 < m ^ 2 + ν ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (m ^ 2 + ν ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : HasDerivAt (fun x : ℝ ↦ m ^ 2 + x ^ 2) (2 * ν) ν := by
    simpa using (hasDerivAt_pow 2 ν).const_add (m ^ 2)
  have hs_d : HasDerivAt (fun x : ℝ ↦ Real.sqrt (m ^ 2 + x ^ 2))
      (ν / Real.sqrt (m ^ 2 + ν ^ 2)) ν :=
    (hsq.sqrt hpos.ne').congr_deriv (by field_simp [hs_pos.ne'])
  have hnum : HasDerivAt (fun x : ℝ ↦ c * x) c ν := by simpa using (hasDerivAt_id ν).const_mul c
  have hev : deriv (kortewegRelTerm m c) =ᶠ[𝓝 ν] fun x ↦ c * x / Real.sqrt (m ^ 2 + x ^ 2) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hν) fun _ hx ↦ deriv_kortewegRelTerm hx
  refine ((hnum.fun_div hs_d hs_pos.ne').congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hs_pos.ne']; rw [Real.sq_sqrt hpos.le]; ring

/-- Closed-form second derivative of `kortewegRelTerm m c` for $\nu > 0$. -/
theorem secondDeriv_kortewegRelTerm {m c ν : ℝ} (hν : 0 < ν) :
    deriv (deriv (kortewegRelTerm m c)) ν = c * m ^ 2 / (Real.sqrt (m ^ 2 + ν ^ 2)) ^ 3 :=
  (hasDerivAt_deriv_kortewegRelTerm hν).deriv

/-- One-dimensional effective Korteweg potential $j_{mc}(\nu) = r(\nu) - a_{mc}(\nu)$. -/
def kortewegPotential1D (r : ℝ → ℝ) (m c ν : ℝ) : ℝ := r ν - kortewegRelTerm m c ν

/-- Definitional unfolding lemma for `kortewegPotential1D`. -/
theorem kortewegPotential1D_def (r : ℝ → ℝ) (m c ν : ℝ) :
    kortewegPotential1D r m c ν = r ν - kortewegRelTerm m c ν := rfl

/-- First $\nu$-derivative of `kortewegPotential1D r m c` at $\nu > 0$. -/
theorem hasDerivAt_kortewegPotential1D {r : ℝ → ℝ} [IsBarotropicFluidEOS r]
    {m c ν : ℝ} (hν : 0 < ν) :
    HasDerivAt (kortewegPotential1D r m c)
      (deriv r ν - c * ν / Real.sqrt (m ^ 2 + ν ^ 2)) ν :=
  (IsBarotropicFluidEOS.hasDerivAt hν).sub (hasDerivAt_kortewegRelTerm hν)

/-- Closed-form first derivative of `kortewegPotential1D r m c` for $\nu > 0$. -/
theorem deriv_kortewegPotential1D {r : ℝ → ℝ} [IsBarotropicFluidEOS r]
    {m c ν : ℝ} (hν : 0 < ν) :
    deriv (kortewegPotential1D r m c) ν = deriv r ν - c * ν / Real.sqrt (m ^ 2 + ν ^ 2) :=
  (hasDerivAt_kortewegPotential1D hν).deriv

/-- Second $\nu$-derivative of `kortewegPotential1D r m c` at $\nu > 0$. -/
theorem hasDerivAt_deriv_kortewegPotential1D {r : ℝ → ℝ} {νA νB : ℝ} [IsVanDerWaalsEOS r νA νB]
    {m c ν : ℝ} (hν : 0 < ν) :
    HasDerivAt (deriv (kortewegPotential1D r m c))
      (deriv (deriv r) ν - c * m ^ 2 / (Real.sqrt (m ^ 2 + ν ^ 2)) ^ 3) ν := by
  have hdr := (differentiableAt_deriv_of_vdW (r := r) (νA := νA) (νB := νB) hν).hasDerivAt
  have hd_rel := (hasDerivAt_deriv_kortewegRelTerm (m := m) (c := c) hν).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hν) fun _ hx ↦ (deriv_kortewegRelTerm hx).symm)
  exact (hdr.fun_sub hd_rel).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hν) fun _ hx ↦ deriv_kortewegPotential1D hx)

/-- Closed-form second derivative of `kortewegPotential1D r m c` for $\nu > 0$. -/
theorem secondDeriv_kortewegPotential1D {r : ℝ → ℝ} {νA νB : ℝ} [IsVanDerWaalsEOS r νA νB]
    {m c ν : ℝ} (hν : 0 < ν) :
    deriv (deriv (kortewegPotential1D r m c)) ν =
      deriv (deriv r) ν - c * m ^ 2 / (Real.sqrt (m ^ 2 + ν ^ 2)) ^ 3 :=
  (hasDerivAt_deriv_kortewegPotential1D hν).deriv

/-- First integral $J_{mc}(\nu, \omega) = r(\nu) - \frac{1}{2}\kappa(\nu)\omega^2 - a_{mc}(\nu)$. -/
def kortewegFirstIntegral (r κ : ℝ → ℝ) (m c ν ω : ℝ) : ℝ :=
  r ν - (1 / 2) * κ ν * ω ^ 2 - kortewegRelTerm m c ν

/-- Definitional unfolding lemma for `kortewegFirstIntegral`. -/
theorem kortewegFirstIntegral_def (r κ : ℝ → ℝ) (m c ν ω : ℝ) :
    kortewegFirstIntegral r κ m c ν ω =
      r ν - (1 / 2) * κ ν * ω ^ 2 - kortewegRelTerm m c ν := rfl

/-- Decomposition $J_{mc}(\nu, \omega) = j_{mc}(\nu) - \frac{1}{2}\kappa(\nu)\omega^2$. -/
theorem kortewegFirstIntegral_eq_potential_sub (r κ : ℝ → ℝ) (m c ν ω : ℝ) :
    kortewegFirstIntegral r κ m c ν ω =
      kortewegPotential1D r m c ν - (1 / 2) * κ ν * ω ^ 2 := by
  rw [kortewegFirstIntegral_def, kortewegPotential1D_def]; ring

/-- At $\omega = 0$, the first integral reduces to the 1D potential $j_{mc}(\nu)$. -/
@[simp, grind =]
theorem kortewegFirstIntegral_zero_right (r κ : ℝ → ℝ) (m c ν : ℝ) :
    kortewegFirstIntegral r κ m c ν 0 = kortewegPotential1D r m c ν := by
  rw [kortewegFirstIntegral_eq_potential_sub]; ring

/-- Positive roots of `reducedRH r m c q1` with $c > 0$ are stationary points of $j_{mc}$. -/
theorem deriv_kortewegPotential1D_eq_zero_of_reducedRH {r : ℝ → ℝ} [IsBarotropicFluidEOS r]
    {m c q1 ν : ℝ} (hc : 0 < c) (hν : 0 < ν) (hred : reducedRH r m c q1 ν) :
    deriv (kortewegPotential1D r m c) ν = 0 := by
  rw [reducedRH_def] at hred
  have hpos : 0 < m ^ 2 + ν ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (m ^ 2 + ν ^ 2) := Real.sqrt_pos.mpr hpos
  have hs2 : Real.sqrt (m ^ 2 + ν ^ 2) ^ 2 = m ^ 2 + ν ^ 2 := Real.sq_sqrt hpos.le
  have h1 := hred.1
  have hmul : (deriv r ν) ^ 2 * (ν ^ 2 + m ^ 2) = c ^ 2 * ν ^ 2 := by
    field_simp [hν.ne'] at h1; linarith
  have hsq_eq : (deriv r ν * Real.sqrt (m ^ 2 + ν ^ 2)) ^ 2 = (c * ν) ^ 2 := by
    nlinarith only [hs2, hmul]
  have hp1 : 0 < deriv r ν * Real.sqrt (m ^ 2 + ν ^ 2) :=
    mul_pos (IsBarotropicFluidEOS.deriv_pos hν) hs_pos
  have hp2 : 0 < c * ν := mul_pos hc hν
  have heq : deriv r ν * Real.sqrt (m ^ 2 + ν ^ 2) = c * ν := by nlinarith only [hsq_eq, hp1, hp2]
  rw [deriv_kortewegPotential1D hν, (eq_div_iff hs_pos.ne').mpr heq, sub_self]

/-- Positive roots of `reducedRH r m c q1` with $c > 0$ satisfy $j_{mc}(\nu) = -q^1$. -/
theorem kortewegPotential1D_eq_neg_of_reducedRH {r : ℝ → ℝ} [IsBarotropicFluidEOS r]
    {m c q1 ν : ℝ} (hc : 0 < c) (hν : 0 < ν) (hred : reducedRH r m c q1 ν) :
    kortewegPotential1D r m c ν = -q1 := by
  have hd0 := deriv_kortewegPotential1D_eq_zero_of_reducedRH hc hν hred
  rw [deriv_kortewegPotential1D hν, sub_eq_zero] at hd0
  have hpos : 0 < m ^ 2 + ν ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (m ^ 2 + ν ^ 2) := Real.sqrt_pos.mpr hpos
  have h1 : deriv r ν * Real.sqrt (m ^ 2 + ν ^ 2) = c * ν := (eq_div_iff hs_pos.ne').mp hd0
  have hcs : c * Real.sqrt (m ^ 2 + ν ^ 2) = deriv r ν * (m ^ 2 + ν ^ 2) / ν := by
    rw [eq_div_iff hν.ne']
    calc c * Real.sqrt (m ^ 2 + ν ^ 2) * ν = (c * ν) * Real.sqrt (m ^ 2 + ν ^ 2) := by ring
      _ = deriv r ν * Real.sqrt (m ^ 2 + ν ^ 2) ^ 2 := by rw [← h1]; ring
      _ = deriv r ν * (m ^ 2 + ν ^ 2) := by rw [Real.sq_sqrt hpos.le]
  rw [kortewegPotential1D_def, kortewegRelTerm_def, hcs, ← (reducedRH_def r m c q1 ν |>.mp hred).2,
    barotropicPressure_def]
  field_simp [hν.ne']; ring

/-- At a positive root of `reducedRH r m c q1` with $c > 0$, $J_{mc}(\nu, 0) = -q^1$. -/
theorem kortewegFirstIntegral_zero_eq_neg_of_reducedRH {r : ℝ → ℝ} [IsBarotropicFluidEOS r]
    (κ : ℝ → ℝ) {m c q1 ν : ℝ} (hc : 0 < c) (hν : 0 < ν) (hred : reducedRH r m c q1 ν) :
    kortewegFirstIntegral r κ m c ν 0 = -q1 := by
  rw [kortewegFirstIntegral_zero_right, kortewegPotential1D_eq_neg_of_reducedRH hc hν hred]

/-- Fréchet derivative of $(\nu, \omega) \mapsto J_{mc}(\nu, \omega)$ at $(\nu, \omega)$ with
$\nu > 0$. -/
theorem hasFDerivAt_kortewegFirstIntegral {r κ : ℝ → ℝ} [IsBarotropicFluidEOS r]
    {m c ν ω : ℝ} (hν : 0 < ν) (hκ : DifferentiableAt ℝ κ ν) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ kortewegFirstIntegral r κ m c p.1 p.2)
      ((deriv (kortewegPotential1D r m c) ν - (1 / 2) * deriv κ ν * ω ^ 2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ -
        (κ ν * ω) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ν, ω) := by
  have hj := (hasDerivAt_kortewegPotential1D (r := r) (m := m) (c := c) hν).comp_hasFDerivAt
    (ν, ω) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hκ1 := (hκ.hasDerivAt.const_mul (1 / 2 : ℝ)).comp_hasFDerivAt
    (ν, ω) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hω2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (ν, ω))).pow 2
  have hfun : (fun p : ℝ × ℝ ↦ kortewegFirstIntegral r κ m c p.1 p.2) =
      fun p : ℝ × ℝ ↦ kortewegPotential1D r m c p.1 - (1 / 2) * κ p.1 * p.2 ^ 2 :=
    funext fun _ ↦ kortewegFirstIntegral_eq_potential_sub _ _ _ _ _ _
  rw [hfun]
  refine (hj.sub (hκ1.mul hω2)).congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_)
  rw [deriv_kortewegPotential1D hν]; simp [smul_eq_mul]; ring

/-- Stationary-point criterion $DJ_{mc}(\nu, \omega) = 0 \iff j_{mc}'(\nu) = 0 \land \omega = 0$
for $\nu > 0$. -/
theorem fderiv_kortewegFirstIntegral_eq_zero_iff {r κ : ℝ → ℝ} [IsBarotropicFluidEOS r]
    {m c ν ω : ℝ} (hν : 0 < ν) (hκ : DifferentiableAt ℝ κ ν) (hκ_pos : 0 < κ ν) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ kortewegFirstIntegral r κ m c p.1 p.2) (ν, ω) = 0 ↔
      deriv (kortewegPotential1D r m c) ν = 0 ∧ ω = 0 := by
  rw [(hasFDerivAt_kortewegFirstIntegral (r := r) (m := m) (c := c) (ω := ω) hν hκ).fderiv]
  refine ⟨fun h0 ↦ ?_, fun ⟨hd, hω⟩ ↦ ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [hd, hω]⟩
  have h_snd : - (κ ν * ω) = 0 := by simpa using ContinuousLinearMap.ext_iff.mp h0 (0, 1)
  have hω : ω = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h_snd)).resolve_left hκ_pos.ne'
  exact ⟨by simpa [hω] using ContinuousLinearMap.ext_iff.mp h0 (1, 0), hω⟩

/-- Second Fréchet derivative (Hessian bilinear form) of $(\nu, \omega) \mapsto J_{mc}(\nu, \omega)$
at $(\nu, 0)$ for $\nu > 0$: the Hessian matrix is $\mathrm{diag}(j_{mc}''(\nu), -\kappa(\nu))$. -/
theorem hessian_kortewegFirstIntegral_zero_right {r κ : ℝ → ℝ} {νA νB : ℝ}
    [IsVanDerWaalsEOS r νA νB] (hκ_reg : ContDiffOn ℝ 2 κ (Ioi 0))
    {m c ν : ℝ} (hν : 0 < ν) (u v : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ kortewegFirstIntegral r κ m c p.1 p.2)) (ν, 0) u v =
      deriv (deriv (kortewegPotential1D r m c)) ν * u.1 * v.1 - κ ν * u.2 * v.2 := by
  let G : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦
    (deriv (kortewegPotential1D r m c) p.1 - (1 / 2) * deriv κ p.1 * p.2 ^ 2) •
        ContinuousLinearMap.fst ℝ ℝ ℝ - (κ p.1 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hκ1 : ContDiffOn ℝ 1 (deriv κ) (Ioi 0) :=
    hκ_reg.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hκ_diff_on : DifferentiableOn ℝ κ (Ioi 0) :=
    (hκ_reg.of_le (by norm_num)).differentiableOn one_ne_zero
  have hev : fderiv ℝ (fun p : ℝ × ℝ ↦ kortewegFirstIntegral r κ m c p.1 p.2) =ᶠ[𝓝 (ν, 0)] G := by
    filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hν, trivial⟩] with p hp
    exact (hasFDerivAt_kortewegFirstIntegral (r := r) (m := m) (c := c) (ω := p.2) hp.1
      (hκ_diff_on.differentiableAt (isOpen_Ioi.mem_nhds hp.1))).fderiv
  have hd_j2 := (hasDerivAt_deriv_kortewegPotential1D (r := r) (νA := νA) (νB := νB)
    (m := m) (c := c) hν).comp_hasFDerivAt (ν, 0) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hd_dκ := ((((hκ1.differentiableOn one_ne_zero).differentiableAt
    (isOpen_Ioi.mem_nhds hν)).hasDerivAt).const_mul (1 / 2 : ℝ)).comp_hasFDerivAt
    (ν, 0) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hd_ω2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (ν, 0))).pow 2
  have hg₁ : HasFDerivAt
      (fun p : ℝ × ℝ ↦ deriv (kortewegPotential1D r m c) p.1 -
        ((1 / 2 : ℝ) * deriv κ p.1) * p.2 ^ 2)
      (deriv (deriv (kortewegPotential1D r m c)) ν • ContinuousLinearMap.fst ℝ ℝ ℝ) (ν, 0) :=
    (hd_j2.sub (hd_dκ.mul hd_ω2)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by rw [secondDeriv_kortewegPotential1D hν]; simp)
  have hg₂ : HasFDerivAt (fun p : ℝ × ℝ ↦ κ p.1 * p.2)
      (κ ν • ContinuousLinearMap.snd ℝ ℝ ℝ) (ν, 0) := by
    have hκ_at :=
      ((hκ_diff_on.differentiableAt (isOpen_Ioi.mem_nhds hν)).hasDerivAt).comp_hasFDerivAt
        (ν, 0) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact (hκ_at.mul (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp)
  let L₁ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let L₂ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hG : HasFDerivAt G
      (L₁.comp (deriv (deriv (kortewegPotential1D r m c)) ν • ContinuousLinearMap.fst ℝ ℝ ℝ) -
        L₂.comp (κ ν • ContinuousLinearMap.snd ℝ ℝ ℝ)) (ν, 0) := by
    have hG_eq : G = fun p ↦ L₁ (deriv (kortewegPotential1D r m c) p.1 -
        ((1 / 2 : ℝ) * deriv κ p.1) * p.2 ^ 2) - L₂ (κ p.1 * p.2) :=
      funext fun p ↦ by simp [G, L₁, L₂, mul_assoc]
    rw [hG_eq]
    exact (L₁.hasFDerivAt.comp (ν, 0) hg₁).sub (L₂.hasFDerivAt.comp (ν, 0) hg₂)
  rw [(hG.congr_of_eventuallyEq hev).fderiv]
  simp [L₁, L₂, smul_eq_mul]; ring

/-- Existence and classification of the three stationary points of the Korteweg first integral for
small flux $m \in [0, \tilde m]$: in $(\nu_{\min}, \nu_{\max}) \times \mathbb{R}$, $J_m$ has
exactly three stationary points $(\nu^-(m), 0)$, $(\nu^0(m), 0)$, and $(\nu^+(m), 0)$ with
$\nu^-(m) < \nu^0(m) < \nu^+(m)$, consisting of two nondegenerate saddles at level $-q^1(m)$ and a
strict nondegenerate maximum at $(\nu^0(m), 0)$, with $j_m(\nu) > -q^1(m)$ on
$(\nu^-(m), \nu^+(m))$. -/
theorem exists_kortewegPotential_stationaryPoints {r κ : ℝ → ℝ} {νA νB : ℝ}
    [IsVanDerWaalsEOS r νA νB]
    (hvapor : ∃ ν > νB, barotropicPressure r νA ≤ barotropicPressure r ν)
    (hκ_reg : ContDiffOn ℝ 2 κ (Ioi 0))
    (hκ_pos : ∀ ν ∈ Ioi (0 : ℝ), 0 < κ ν) :
    ∃ (mTilde νMin νMax : ℝ) (νMinus νZero νPlus c q1 : ℝ → ℝ),
      0 < mTilde ∧ 0 < νMin ∧ νMin < νMax ∧
      ContinuousOn νMinus (Icc 0 mTilde) ∧ ContinuousOn νPlus (Icc 0 mTilde) ∧
      ContinuousOn c (Icc 0 mTilde) ∧ ContinuousOn q1 (Icc 0 mTilde) ∧
      νMinus 0 = maxwellLiquidDensity r νA νB hvapor ∧
      νPlus 0 = maxwellVaporDensity r νA νB hvapor ∧
      ∀ m ∈ Icc 0 mTilde,
        νMinus m ∈ Ioo νMin νA ∧ νZero m ∈ Ioo νA νB ∧ νPlus m ∈ Ioo νB νMax ∧
        νMinus m < νZero m ∧ νZero m < νPlus m ∧ 0 < c m ∧ 0 < q1 m ∧
        rkCurve r m (νMinus m) = rkCurve r m (νPlus m) ∧
        rkTransverseDet r m (νMinus m) (νPlus m) ≠ 0 ∧
        reducedRH r m (c m) (q1 m) (νMinus m) ∧ reducedRH r m (c m) (q1 m) (νPlus m) ∧
        (∀ ν ω : ℝ,
          (fderiv ℝ (fun p : ℝ × ℝ ↦ kortewegFirstIntegral r κ m (c m) p.1 p.2) (ν, ω) = 0 ∧
              ν ∈ Ioo νMin νMax) ↔
            ((ν = νMinus m ∧ ω = 0) ∨ (ν = νZero m ∧ ω = 0) ∨ (ν = νPlus m ∧ ω = 0))) ∧
        0 < deriv (deriv (kortewegPotential1D r m (c m))) (νMinus m) ∧
        0 < deriv (deriv (kortewegPotential1D r m (c m))) (νPlus m) ∧
        deriv (deriv (kortewegPotential1D r m (c m))) (νZero m) < 0 ∧
        -κ (νMinus m) * deriv (deriv (kortewegPotential1D r m (c m))) (νMinus m) < 0 ∧
        -κ (νPlus m) * deriv (deriv (kortewegPotential1D r m (c m))) (νPlus m) < 0 ∧
        0 < -κ (νZero m) * deriv (deriv (kortewegPotential1D r m (c m))) (νZero m) ∧
        deriv (deriv (kortewegPotential1D r m (c m))) (νZero m) - κ (νZero m) < 0 ∧
        (∀ p ∈ Ioo (νMinus m) (νPlus m) ×ˢ (univ : Set ℝ), p ≠ (νZero m, 0) →
          kortewegFirstIntegral r κ m (c m) p.1 p.2 <
            kortewegFirstIntegral r κ m (c m) (νZero m) 0) ∧
        kortewegFirstIntegral r κ m (c m) (νMinus m) 0 = -q1 m ∧
        kortewegFirstIntegral r κ m (c m) (νPlus m) 0 = -q1 m ∧
        -q1 m < kortewegFirstIntegral r κ m (c m) (νZero m) 0 ∧
        (∀ ν ∈ Ioo (νMinus m) (νPlus m), -q1 m < kortewegPotential1D r m (c m) ν) := by
  have hνA : 0 < νA := IsVanDerWaalsEOS.hνA r; have hAB : νA < νB := IsVanDerWaalsEOS.hAB r
  let ν₀L := maxwellLiquidDensity r νA νB hvapor; let ν₀R := maxwellVaporDensity r νA νB hvapor
  have hν₀L : ν₀L ∈ Ioo 0 νA := maxwellLiquidDensity_mem hvapor
  have hν₀R : νB < ν₀R := maxwellVaporDensity_mem hvapor
  have hd_eq : deriv r ν₀L = maxwellSoundIndex r νA νB hvapor ∧
      deriv r ν₀R = maxwellSoundIndex r νA νB hvapor := maxwellStates_deriv_eq hvapor
  obtain ⟨mBar, νMinus, νPlus, c, q1, hmBar_pos, hcont_νM, hcont_νP, hcont_c, hcont_q1,
    hνM0, hνP0, hbranch, _⟩ := exists_rkSelfIntersectionBranch hvapor
  change νMinus 0 = ν₀L at hνM0; change νPlus 0 = ν₀R at hνP0
  let νMin := ν₀L / 2; let νMax := ν₀R + 1; let δL := (νA - ν₀L) / 2; let δR := (ν₀R - νB) / 2
  have hνMin_pos : 0 < νMin := half_pos hν₀L.1; have hMin_L : νMin < ν₀L := half_lt_self hν₀L.1
  have hL_Aδ : ν₀L < νA - δL := by dsimp only [δL]; linarith [hν₀L.2]
  have hAδ_A : νA - δL < νA := by dsimp only [δL]; linarith [hν₀L.2]
  have hB_Bδ : νB < νB + δR := by dsimp only [δR]; linarith [hν₀R]
  have hBδ_R : νB + δR < ν₀R := by dsimp only [δR]; linarith [hν₀R]
  have hR_Max : ν₀R < νMax := lt_add_one ν₀R; have hνMin_lt_Max : νMin < νMax := by linarith
  have hdr1 : ContDiffOn ℝ 1 (deriv r) (Ioi 0) :=
    (IsVanDerWaalsEOS.contDiffOn_two (r := r)).deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hdr2_cont : ContinuousOn (deriv (deriv r)) (Ioi 0) :=
    (hdr1.deriv_of_isOpen (m := 0) (n := 1) isOpen_Ioi (by norm_num)).continuousOn
  obtain ⟨x₁, hx₁_mem, hx₁_min⟩ := (isCompact_Icc (a := νMin) (b := νA - δL)).exists_isMinOn
    (nonempty_Icc.mpr (hMin_L.trans hL_Aδ).le) (hdr2_cont.mono fun _ hx ↦ hνMin_pos.trans_le hx.1)
  obtain ⟨x₄, hx₄_mem, hx₄_min⟩ := (isCompact_Icc (a := νB + δR) (b := νMax)).exists_isMinOn
    (nonempty_Icc.mpr (hBδ_R.trans hR_Max).le)
    (hdr2_cont.mono fun _ hx ↦ ((hνA.trans hAB).trans hB_Bδ).trans_le hx.1)
  have hμ₁_pos := IsVanDerWaalsEOS.secondDeriv_pos_left (r := r) x₁
    ⟨hνMin_pos.trans_le hx₁_mem.1, hx₁_mem.2.trans_lt hAδ_A⟩
  have hμ₄_pos := IsVanDerWaalsEOS.secondDeriv_pos_right (r := r) x₄ (hB_Bδ.trans_le hx₄_mem.1)
  set μ := min (deriv (deriv r) x₁) (deriv (deriv r) x₄)
  have hμ_pos : 0 < μ := lt_min hμ₁_pos hμ₄_pos
  have hc0_eq : c 0 = deriv r ν₀L := by
    obtain ⟨_, _, _, _, hc0_pos, _, hred0, _⟩ := hbranch 0 (left_mem_Icc.mpr hmBar_pos.le)
    rw [hνM0, reducedRH_def] at hred0
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, mul_one] at hred0
    have hdr_pos : 0 < deriv r ν₀L := IsBarotropicFluidEOS.deriv_pos hν₀L.1
    nlinarith only [hred0.1, hc0_pos, hdr_pos]
  have hc0_R : c 0 = deriv r ν₀R := hc0_eq.trans (hd_eq.1.trans hd_eq.2.symm)
  have hdr_K₂ : c 0 < deriv r (νA - δL) := hc0_eq ▸ strictMonoOn_deriv_left (νA := νA) (νB := νB)
    ⟨hν₀L.1, hν₀L.2.le⟩ ⟨hν₀L.1.trans hL_Aδ, hAδ_A.le⟩ hL_Aδ
  have hdr_K₃ : deriv r (νB + δR) < c 0 :=
    hc0_R ▸ strictMonoOn_deriv_right (νA := νA) (νB := νB) hB_Bδ.le hν₀R.le hBδ_R
  have hm0_Icc : (0 : ℝ) ∈ Icc 0 mBar := left_mem_Icc.mpr hmBar_pos.le
  have hev1 : ∀ᶠ m in 𝓝[Icc 0 mBar] 0, νMinus m ∈ Ioo νMin (νA - δL) :=
    (hcont_νM 0 hm0_Icc).eventually (isOpen_Ioo.mem_nhds (by rw [hνM0]; exact ⟨hMin_L, hL_Aδ⟩))
  have hev2 : ∀ᶠ m in 𝓝[Icc 0 mBar] 0, νPlus m ∈ Ioo (νB + δR) νMax :=
    (hcont_νP 0 hm0_Icc).eventually (isOpen_Ioo.mem_nhds (by rw [hνP0]; exact ⟨hBδ_R, hR_Max⟩))
  have hev3 : ∀ᶠ m in 𝓝[Icc 0 mBar] 0, c m * m ^ 2 / νMin ^ 3 < μ :=
    (((hcont_c 0 hm0_Icc).mul (continuousWithinAt_id.pow 2)).div_const (νMin ^ 3)).eventually
      (gt_mem_nhds (by simpa using hμ_pos))
  have hev4 : ∀ᶠ m in 𝓝[Icc 0 mBar] 0, c m < deriv r (νA - δL) :=
    (hcont_c 0 hm0_Icc).eventually (gt_mem_nhds hdr_K₂)
  have hev5 : ∀ᶠ m in 𝓝[Icc 0 mBar] 0, deriv r (νB + δR) < c m * νB / (νB + m) := by
    have hνB_pos : 0 < νB := hνA.trans hAB
    have hc_w : ContinuousWithinAt (fun m ↦ c m * νB / (νB + m)) (Icc 0 mBar) 0 :=
      ((hcont_c 0 hm0_Icc).mul continuousWithinAt_const).div
        (continuousWithinAt_const.add continuousWithinAt_id) (by linarith)
    exact hc_w.eventually
      (lt_mem_nhds (by simpa [mul_div_cancel_right₀ _ hνB_pos.ne'] using hdr_K₃))
  have hev_all := hev1.and (hev2.and (hev3.and (hev4.and hev5)))
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev_all
  obtain ⟨ε, hε_pos, hε_ball⟩ := hev_all
  set mTilde := min mBar (ε / 2)
  have hmTilde_pos : 0 < mTilde := lt_min hmBar_pos (half_pos hε_pos)
  have hmTilde_le : mTilde ≤ mBar := min_le_left _ _
  have hm_props : ∀ {m : ℝ}, m ∈ Icc 0 mTilde →
      νMinus m ∈ Ioo νMin (νA - δL) ∧ νPlus m ∈ Ioo (νB + δR) νMax ∧
      c m * m ^ 2 / νMin ^ 3 < μ ∧ c m < deriv r (νA - δL) ∧
      deriv r (νB + δR) < c m * νB / (νB + m) := fun {m} hm ↦ by
    refine hε_ball ⟨?_, ⟨hm.1, hm.2.trans hmTilde_le⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hm.1]
    exact hm.2.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos))
  have hj_deriv_cont : ∀ m cVal : ℝ,
      ContinuousOn (deriv (kortewegPotential1D r m cVal)) (Ioi 0) := fun m cVal ↦
    ContinuousOn.congr ((continuousOn_deriv_of_vdW (νA := νA) (νB := νB)).sub
      ((continuousOn_const.mul continuousOn_id).div
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (continuousOn_id.pow 2)))
        fun ν (hν : 0 < ν) ↦ (Real.sqrt_pos.mpr (by dsimp; positivity)).ne'))
      fun _ hν ↦ deriv_kortewegPotential1D hν
  have hj_K₂_pos : ∀ {m : ℝ}, m ∈ Icc 0 mTilde → ∀ ν ∈ Icc (νA - δL) νA,
      0 < deriv (kortewegPotential1D r m (c m)) ν := fun {m} hm ν hν ↦ by
    obtain ⟨_, _, _, hc_lt, _⟩ := hm_props hm
    have hc_pos : 0 < c m := (hbranch m ⟨hm.1, hm.2.trans hmTilde_le⟩).2.2.2.2.1
    have hν_pos : 0 < ν := (hν₀L.1.trans hL_Aδ).trans_le hν.1
    rw [deriv_kortewegPotential1D hν_pos]
    have hdr_ge : deriv r (νA - δL) ≤ deriv r ν :=
      (strictMonoOn_deriv_left (νA := νA) (νB := νB)).monotoneOn
        ⟨hν₀L.1.trans hL_Aδ, hAδ_A.le⟩ ⟨hν_pos, hν.2⟩ hν.1
    have hs_ge : ν ≤ Real.sqrt (m ^ 2 + ν ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg m])
    have hs_pos : 0 < Real.sqrt (m ^ 2 + ν ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hd : c m * ν / Real.sqrt (m ^ 2 + ν ^ 2) ≤ c m := (div_le_iff₀ hs_pos).mpr (by nlinarith)
    linarith
  have hj_K₃_neg : ∀ {m : ℝ}, m ∈ Icc 0 mTilde → ∀ ν ∈ Icc νB (νB + δR),
      deriv (kortewegPotential1D r m (c m)) ν < 0 := fun {m} hm ν hν ↦ by
    obtain ⟨_, _, _, _, hc_gt⟩ := hm_props hm
    have hc_pos : 0 < c m := (hbranch m ⟨hm.1, hm.2.trans hmTilde_le⟩).2.2.2.2.1
    have hνB_pos : 0 < νB := hνA.trans hAB; have hν_pos : 0 < ν := hνB_pos.trans_le hν.1
    rw [deriv_kortewegPotential1D hν_pos]
    have hdr_le : deriv r ν ≤ deriv r (νB + δR) :=
      (strictMonoOn_deriv_right (νA := νA) (νB := νB)).monotoneOn hν.1 hB_Bδ.le hν.2
    have hsqrt_le : Real.sqrt (m ^ 2 + ν ^ 2) ≤ ν + m :=
      Real.sqrt_le_iff.mpr ⟨by linarith [hm.1], by nlinarith [hm.1]⟩
    have hs_pos : 0 < Real.sqrt (m ^ 2 + ν ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h1 : c m * ν / (ν + m) ≤ c m * ν / Real.sqrt (m ^ 2 + ν ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hs_pos hsqrt_le
    have h2 : c m * νB / (νB + m) ≤ c m * ν / (ν + m) := by
      rw [div_le_div_iff₀ (by linarith [hm.1]) (by linarith [hm.1])]
      have hlin : νB * (ν + m) ≤ ν * (νB + m) := by nlinarith [hm.1, hν.1]
      linarith [mul_le_mul_of_nonneg_left hlin hc_pos.le]
    linarith
  have hex_mid : ∀ m ∈ Icc 0 mTilde,
      ∃ ν ∈ Icc νA νB, deriv (kortewegPotential1D r m (c m)) ν = 0 := fun m hm ↦ by
    have hjA := hj_K₂_pos hm νA ⟨hAδ_A.le, le_refl νA⟩
    have hjB := hj_K₃_neg hm νB ⟨le_refl νB, hB_Bδ.le⟩
    have hcont_mid : ContinuousOn (fun x ↦ -deriv (kortewegPotential1D r m (c m)) x) (Icc νA νB) :=
      ((hj_deriv_cont m (c m)).mono fun _ (hx : _ ∈ Icc νA νB) ↦ hνA.trans_le hx.1).neg
    obtain ⟨ν₀, hν₀_mem, hν₀_neg⟩ := intermediate_value_Icc hAB.le hcont_mid
      (show (0 : ℝ) ∈ Icc (-deriv (kortewegPotential1D r m (c m)) νA)
        (-deriv (kortewegPotential1D r m (c m)) νB) from ⟨by linarith, by linarith⟩)
    exact ⟨ν₀, hν₀_mem, neg_eq_zero.mp hν₀_neg⟩
  let νZero : ℝ → ℝ := fun m ↦
    if h : m ∈ Icc 0 mTilde then Classical.choose (hex_mid m h) else (νA + νB) / 2
  have hκ_diff_on : DifferentiableOn ℝ κ (Ioi 0) :=
    (hκ_reg.of_le (by norm_num)).differentiableOn one_ne_zero
  refine ⟨mTilde, νMin, νMax, νMinus, νZero, νPlus, c, q1, hmTilde_pos, hνMin_pos,
    hνMin_lt_Max, hcont_νM.mono (Icc_subset_Icc_right hmTilde_le),
    hcont_νP.mono (Icc_subset_Icc_right hmTilde_le),
    hcont_c.mono (Icc_subset_Icc_right hmTilde_le),
    hcont_q1.mono (Icc_subset_Icc_right hmTilde_le), hνM0, hνP0, ?_⟩
  intro m hm
  obtain ⟨hνM_sub, hνP_sub, hcm_μ, _, _⟩ := hm_props hm
  obtain ⟨_, _, hXeq, hdet, hc_pos, hq1_pos, hredM, hredP⟩ :=
    hbranch m ⟨hm.1, hm.2.trans hmTilde_le⟩
  have hνZ_Icc : νZero m ∈ Icc νA νB := by
    simp only [νZero, hm, ↓reduceDIte]; exact (Classical.choose_spec (hex_mid m hm)).1
  have hνZ_eq0 : deriv (kortewegPotential1D r m (c m)) (νZero m) = 0 := by
    simp only [νZero, hm, ↓reduceDIte]; exact (Classical.choose_spec (hex_mid m hm)).2
  have hνZ_in : νZero m ∈ Ioo νA νB :=
    ⟨lt_of_le_of_ne hνZ_Icc.1 fun h ↦ by linarith [h ▸ hj_K₂_pos hm νA ⟨hAδ_A.le, le_refl νA⟩],
      lt_of_le_of_ne hνZ_Icc.2 fun h ↦ by linarith [h ▸ hj_K₃_neg hm νB ⟨le_refl νB, hB_Bδ.le⟩]⟩
  have hνM_in : νMinus m ∈ Ioo νMin νA := ⟨hνM_sub.1, hνM_sub.2.trans hAδ_A⟩
  have hνP_in : νPlus m ∈ Ioo νB νMax := ⟨hB_Bδ.trans hνP_sub.1, hνP_sub.2⟩
  have hνM_pos : 0 < νMinus m := hνMin_pos.trans hνM_in.1
  have hνZ_pos : 0 < νZero m := hνA.trans hνZ_in.1
  have hνP_pos : 0 < νPlus m := (hνA.trans hAB).trans hνP_in.1
  have hj2_bound : ∀ {ν : ℝ}, νMin ≤ ν →
      c m * m ^ 2 / (Real.sqrt (m ^ 2 + ν ^ 2)) ^ 3 ≤ c m * m ^ 2 / νMin ^ 3 := fun {ν} hν ↦
    div_le_div_of_nonneg_left (by positivity) (pow_pos hνMin_pos 3)
      (pow_le_pow_left₀ hνMin_pos.le
        (hν.trans (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg m]))) 3)
  have hj2_K₁ : ∀ ν ∈ Icc νMin (νA - δL),
      0 < deriv (deriv (kortewegPotential1D r m (c m))) ν := fun ν hν ↦ by
    rw [secondDeriv_kortewegPotential1D (hνMin_pos.trans_le hν.1)]
    have hμ_le : μ ≤ deriv (deriv r) ν := (min_le_left _ _).trans (isMinOn_iff.mp hx₁_min ν hν)
    linarith [hμ_le, hcm_μ, hj2_bound hν.1]
  have hj2_K₄ : ∀ ν ∈ Icc (νB + δR) νMax,
      0 < deriv (deriv (kortewegPotential1D r m (c m))) ν := fun ν hν ↦ by
    have hge_min : νMin ≤ ν := by linarith [hν.1]
    rw [secondDeriv_kortewegPotential1D (hνMin_pos.trans_le hge_min)]
    have hμ_le : μ ≤ deriv (deriv r) ν := (min_le_right _ _).trans (isMinOn_iff.mp hx₄_min ν hν)
    linarith [hμ_le, hcm_μ, hj2_bound hge_min]
  have hj2_mid : ∀ ν ∈ Ioo νA νB,
      deriv (deriv (kortewegPotential1D r m (c m))) ν < 0 := fun ν hν ↦ by
    rw [secondDeriv_kortewegPotential1D (hνA.trans hν.1)]
    have hnonneg : 0 ≤ c m * m ^ 2 / (Real.sqrt (m ^ 2 + ν ^ 2)) ^ 3 := by positivity
    linarith [IsVanDerWaalsEOS.secondDeriv_neg_mid (r := r) ν hν]
  have hmono_K₁ : StrictMonoOn (deriv (kortewegPotential1D r m (c m))) (Icc νMin (νA - δL)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((hj_deriv_cont m (c m)).mono fun _ hx ↦ hνMin_pos.trans_le hx.1)
      fun ν hν ↦ hj2_K₁ ν (interior_subset hν)
  have hanti_mid : StrictAntiOn (deriv (kortewegPotential1D r m (c m))) (Icc νA νB) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((hj_deriv_cont m (c m)).mono fun _ hx ↦ hνA.trans_le hx.1)
      fun ν hν ↦ by rw [interior_Icc] at hν; exact hj2_mid ν hν
  have hmono_K₄ : StrictMonoOn (deriv (kortewegPotential1D r m (c m))) (Icc (νB + δR) νMax) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((hj_deriv_cont m (c m)).mono fun _ hx ↦ ((hνA.trans hAB).trans hB_Bδ).trans_le hx.1)
      fun ν hν ↦ hj2_K₄ ν (interior_subset hν)
  have hj1_M := deriv_kortewegPotential1D_eq_zero_of_reducedRH hc_pos hνM_pos hredM
  have hj1_P := deriv_kortewegPotential1D_eq_zero_of_reducedRH hc_pos hνP_pos hredP
  have hj_M := kortewegPotential1D_eq_neg_of_reducedRH hc_pos hνM_pos hredM
  have hj_P := kortewegPotential1D_eq_neg_of_reducedRH hc_pos hνP_pos hredP
  have hj1_pos_left : ∀ ν ∈ Ioo (νMinus m) (νZero m),
      0 < deriv (kortewegPotential1D r m (c m)) ν := fun ν hν ↦ by
    by_cases h1 : ν ≤ νA - δL
    · exact hj1_M ▸ hmono_K₁ (Ioo_subset_Icc_self hνM_sub) ⟨hνM_sub.1.le.trans hν.1.le, h1⟩ hν.1
    · by_cases h2 : ν ≤ νA
      · exact hj_K₂_pos hm ν ⟨(not_le.mp h1).le, h2⟩
      · exact hνZ_eq0 ▸ hanti_mid ⟨(not_le.mp h2).le, hν.2.le.trans hνZ_in.2.le⟩
          (Ioo_subset_Icc_self hνZ_in) hν.2
  have hj1_neg_right : ∀ ν ∈ Ioo (νZero m) (νPlus m),
      deriv (kortewegPotential1D r m (c m)) ν < 0 := fun ν hν ↦ by
    by_cases h1 : ν ≤ νB
    · exact hνZ_eq0 ▸ hanti_mid (Ioo_subset_Icc_self hνZ_in) ⟨hνZ_in.1.le.trans hν.1.le, h1⟩ hν.1
    · by_cases h2 : ν ≤ νB + δR
      · exact hj_K₃_neg hm ν ⟨(not_le.mp h1).le, h2⟩
      · exact hj1_P ▸ hmono_K₄ ⟨(not_le.mp h2).le, hν.2.le.trans hνP_sub.2.le⟩
          (Ioo_subset_Icc_self hνP_sub) hν.2
  have hj_cont : ContinuousOn (kortewegPotential1D r m (c m)) (Ioi 0) :=
    (IsBarotropicFluidEOS.continuousOn (r := r)).sub
      (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.add (continuousOn_id.pow 2))))
  have hj_mono_MZ : StrictMonoOn (kortewegPotential1D r m (c m)) (Icc (νMinus m) (νZero m)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hj_cont.mono fun _ hx ↦ hνM_pos.trans_le hx.1)
      fun ν hν ↦ by rw [interior_Icc] at hν; exact hj1_pos_left ν hν
  have hj_anti_ZP : StrictAntiOn (kortewegPotential1D r m (c m)) (Icc (νZero m) (νPlus m)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (hj_cont.mono fun _ hx ↦ hνZ_pos.trans_le hx.1)
      fun ν hν ↦ by rw [interior_Icc] at hν; exact hj1_neg_right ν hν
  have hMZ : νMinus m < νZero m := hνM_in.2.trans hνZ_in.1
  have hZP : νZero m < νPlus m := hνZ_in.2.trans hνP_in.1
  have hbarrier : ∀ ν ∈ Ioo (νMinus m) (νPlus m),
      -q1 m < kortewegPotential1D r m (c m) ν := fun ν hν ↦ by
    rcases le_or_gt ν (νZero m) with hle | hgt
    · exact hj_M ▸ hj_mono_MZ (left_mem_Icc.mpr hMZ.le) ⟨hν.1.le, hle⟩ hν.1
    · exact hj_P ▸ hj_anti_ZP ⟨hgt.le, hν.2.le⟩ (right_mem_Icc.mpr hZP.le) hν.2
  have hj2_M_pos := hj2_K₁ (νMinus m) (Ioo_subset_Icc_self hνM_sub)
  have hj2_P_pos := hj2_K₄ (νPlus m) (Ioo_subset_Icc_self hνP_sub)
  have hj2_Z_neg := hj2_mid (νZero m) hνZ_in
  have hκM := hκ_pos (νMinus m) hνM_pos; have hκZ := hκ_pos (νZero m) hνZ_pos
  have hκP := hκ_pos (νPlus m) hνP_pos
  refine ⟨hνM_in, hνZ_in, hνP_in, hMZ, hZP, hc_pos, hq1_pos, hXeq, hdet, hredM, hredP,
    ?_, hj2_M_pos, hj2_P_pos, hj2_Z_neg, by nlinarith only [hκM, hj2_M_pos],
    by nlinarith only [hκP, hj2_P_pos], by nlinarith only [hκZ, hj2_Z_neg], by linarith,
    ?_, by rw [kortewegFirstIntegral_zero_right, hj_M],
    by rw [kortewegFirstIntegral_zero_right, hj_P],
    by rw [kortewegFirstIntegral_zero_right]; exact hbarrier (νZero m) ⟨hMZ, hZP⟩, hbarrier⟩
  · intro ν ω; constructor
    · rintro ⟨hf, hν_mem⟩
      have hν_pos : 0 < ν := hνMin_pos.trans hν_mem.1
      obtain ⟨hd0, rfl⟩ := (fderiv_kortewegFirstIntegral_eq_zero_iff (r := r)
        (m := m) (c := c m) (ω := ω) hν_pos
        (hκ_diff_on.differentiableAt (isOpen_Ioi.mem_nhds hν_pos)) (hκ_pos ν hν_pos)).mp hf
      rcases lt_trichotomy ν (νMinus m) with hltM | rfl | hgtM
      · exfalso; linarith [hmono_K₁ ⟨hν_mem.1.le, hltM.le.trans hνM_sub.2.le⟩
          (Ioo_subset_Icc_self hνM_sub) hltM]
      · exact Or.inl ⟨rfl, rfl⟩
      · rcases lt_trichotomy ν (νZero m) with hltZ | rfl | hgtZ
        · exfalso; linarith [hj1_pos_left ν ⟨hgtM, hltZ⟩]
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · rcases lt_trichotomy ν (νPlus m) with hltP | rfl | hgtP
          · exfalso; linarith [hj1_neg_right ν ⟨hgtZ, hltP⟩]
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exfalso; linarith [hmono_K₄ (Ioo_subset_Icc_self hνP_sub)
              ⟨hνP_sub.1.le.trans hgtP.le, hν_mem.2.le⟩ hgtP]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨(fderiv_kortewegFirstIntegral_eq_zero_iff hνM_pos
          (hκ_diff_on.differentiableAt (isOpen_Ioi.mem_nhds hνM_pos)) hκM).mpr ⟨hj1_M, rfl⟩,
          ⟨hνM_in.1, by linarith [hνP_in.2]⟩⟩
      · exact ⟨(fderiv_kortewegFirstIntegral_eq_zero_iff hνZ_pos
          (hκ_diff_on.differentiableAt (isOpen_Ioi.mem_nhds hνZ_pos)) hκZ).mpr ⟨hνZ_eq0, rfl⟩,
          ⟨by linarith [hνM_in.1], by linarith [hνP_in.2]⟩⟩
      · exact ⟨(fderiv_kortewegFirstIntegral_eq_zero_iff hνP_pos
          (hκ_diff_on.differentiableAt (isOpen_Ioi.mem_nhds hνP_pos)) hκP).mpr ⟨hj1_P, rfl⟩,
          ⟨by linarith [hνM_in.1], hνP_in.2⟩⟩
  · rintro ⟨ν, ω⟩ ⟨hν_mem, _⟩ hne
    rw [kortewegFirstIntegral_eq_potential_sub, kortewegFirstIntegral_zero_right]
    have hκ_ν : 0 < κ ν := hκ_pos ν (hνM_pos.trans hν_mem.1)
    by_cases hω : ω = 0
    · subst hω
      rcases lt_or_gt_of_ne (fun h ↦ hne (Prod.ext h rfl)) with hlt | hgt
      · linarith [hj_mono_MZ ⟨hν_mem.1.le, hlt.le⟩ (right_mem_Icc.mpr hMZ.le) hlt]
      · linarith [hj_anti_ZP (left_mem_Icc.mpr hZP.le) ⟨hgt.le, hν_mem.2.le⟩ hgt]
    · have hj_le : kortewegPotential1D r m (c m) ν ≤ kortewegPotential1D r m (c m) (νZero m) := by
        rcases le_or_gt ν (νZero m) with hle | hgt
        · exact hj_mono_MZ.monotoneOn ⟨hν_mem.1.le, hle⟩ (right_mem_Icc.mpr hMZ.le) hle
        · exact hj_anti_ZP.antitoneOn (left_mem_Icc.mpr hZP.le) ⟨hgt.le, hν_mem.2.le⟩ hgt.le
      have hω_pos : 0 < (1 / 2 : ℝ) * κ ν * ω ^ 2 := by
        have : 0 < ω ^ 2 := sq_pos_of_ne_zero hω; positivity
      linarith

end KortewegEffectivePotential

end Papers.arxiv_2308_12135

end

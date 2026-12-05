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

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Relativistic Barotropic Thermodynamics and Spinodal Sound Speed

Formalization of Section 2.1 and Section 2.3 of Heinrich Freistühler,
*On Phase Boundaries in Relativistic Korteweg Fluids* (`arXiv:2308.12135v1`,
`main.tex`).

- **Stable barotropic EOS & Legendre duality** (`\label{barotropic}`–`\label{rhoofnu}`):
  `IsStableBarotropicEOS`, `conjIndex` ($\hat\nu$), `lichnerowiczIndex` ($\hat f$, repaired),
  `lichnerowiczIndexLit` (literal lower limit $1$), `energyOfConjIndex` ($r$),
  `pressureOfLichnerowicz` ($\pi$), `conjIndex_mul_lichnerowiczIndex_eq`,
  `secondDeriv_energyOfConjIndex_pos`, `secondDeriv_pressureOfLichnerowicz_pos`,
  `legendre_identity`, `dual_deriv_energy`, `dual_deriv_pressure`, `energy_eq_legendre`,
  `pressure_eq_legendre`, and Erratum 1 (`not_legendre_identity_lichnerowiczIndexLit_id`, where
  `\label{fnu}`$_1$ gives $\hat f(1) = 1$ instead of $\hat f(\hat p(1)) = 1 + \hat p(1)$).
- **General barotropic EOS & spinodal region** (`\label{nonconvex}`, `lines 321–345`):
  `barotropicPressure`, `IsBarotropicFluidEOS`, `pressureOfEnergy`,
  `pressureOfEnergy_apply_energy`, `deriv_pressureOfEnergy_eq`, `deriv_pressureOfEnergy_neg_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2308_12135

open Filter MeasureTheory Set
open scoped Topology

/-! ### Private calculus and interval-inversion helpers -/

private lemma uIcc_subset_Ioi_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    uIcc a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ (lt_min ha hb).trans_le hx.1

private lemma isOpen_image_Ioi_of_strictMonoOn {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ioi 0)) (hmono : StrictMonoOn f (Ioi 0)) : IsOpen (f '' Ioi 0) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  have hsub : Icc (x / 2) (x + 1) ⊆ Ioi (0 : ℝ) := fun _ hz ↦ (half_pos hx).trans_le hz.1
  have himg := ContinuousOn.image_Ioo_of_strictMonoOn
    ((half_lt_self hx).trans (lt_add_one x)).le (hcont.mono hsub) (hmono.mono hsub)
  have hx_mem : x ∈ Ioo (x / 2) (x + 1) := ⟨half_lt_self hx, lt_add_one x⟩
  refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds (himg ▸ mem_image_of_mem f hx_mem)) ?_
  rw [← himg]; exact image_mono (Ioo_subset_Icc_self.trans hsub)

private lemma strictMonoOn_invFunOn_Ioi {f : ℝ → ℝ} (hmono : StrictMonoOn f (Ioi 0)) :
    StrictMonoOn (Function.invFunOn f (Ioi 0)) (f '' Ioi 0) := by
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hlt
  rw [hmono.injOn.leftInvOn_invFunOn hx₁, hmono.injOn.leftInvOn_invFunOn hx₂]
  by_contra! hle; exact hlt.not_ge (hmono.monotoneOn hx₂ hx₁ hle)

private lemma continuousAt_invFunOn_Ioi {f : ℝ → ℝ} (hcont : ContinuousOn f (Ioi 0))
    (hmono : StrictMonoOn f (Ioi 0)) {y : ℝ} (hy : y ∈ f '' Ioi 0) :
    ContinuousAt (Function.invFunOn f (Ioi 0)) y := by
  refine (strictMonoOn_invFunOn_Ioi hmono).continuousAt_of_image_mem_nhds
    ((isOpen_image_Ioi_of_strictMonoOn hcont hmono).mem_nhds hy) ?_
  rw [hmono.injOn.invFunOn_image Subset.rfl]
  exact isOpen_Ioi.mem_nhds ((surjOn_image f (Ioi 0)).mapsTo_invFunOn hy)

private lemma hasDerivAt_invFunOn_Ioi {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioi (0 : ℝ), 0 < f' x) {y : ℝ} (hy : y ∈ f '' Ioi 0) :
    HasDerivAt (Function.invFunOn f (Ioi 0)) (f' (Function.invFunOn f (Ioi 0) y))⁻¹ y := by
  have hcont : ContinuousOn f (Ioi 0) := fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Ioi 0) := strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont
    fun x hx ↦ by rw [interior_Ioi] at hx; rw [(hderiv x hx).deriv]; exact hf' x hx
  have hx := (surjOn_image f (Ioi 0)).mapsTo_invFunOn hy
  exact (hderiv _ hx).of_local_left_inverse (continuousAt_invFunOn_Ioi hcont hmono hy)
    (hf' _ hx).ne' (Filter.eventually_of_mem
      ((isOpen_image_Ioi_of_strictMonoOn hcont hmono).mem_nhds hy)
      fun _ hz ↦ (surjOn_image f (Ioi 0)).rightInvOn_invFunOn hz)

private lemma hasDerivAt_exp_integral_inv {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg_cont : ContinuousOn g (Ioi 0)) (hg_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < g x)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u ↦ Real.exp (∫ t in a..u, (g t)⁻¹))
      (Real.exp (∫ t in a..x, (g t)⁻¹) / g x) x := by
  have hinv : ContinuousOn (fun t ↦ (g t)⁻¹) (Ioi 0) := hg_cont.inv₀ fun t ht ↦ (hg_pos t ht).ne'
  have hint : IntervalIntegrable (fun t ↦ (g t)⁻¹) volume a x :=
    (hinv.mono (uIcc_subset_Ioi_of_pos ha hx)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun t ↦ (g t)⁻¹) (𝓝 x) volume :=
    hinv.stronglyMeasurableAtFilter isOpen_Ioi x hx
  rw [div_eq_mul_inv]
  exact (Real.hasDerivAt_exp _).comp x (intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hinv.continuousAt (isOpen_Ioi.mem_nhds hx)))

private lemma hasDerivAt_invFunOn_div {f d : ℝ → ℝ}
    (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f x / d x) x)
    (hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < f x / d x) {y : ℝ} (hy : y ∈ f '' Ioi 0) :
    HasDerivAt (Function.invFunOn f (Ioi 0)) (d (Function.invFunOn f (Ioi 0) y) / y) y := by
  simpa only [inv_div, (surjOn_image f (Ioi 0)).rightInvOn_invFunOn hy] using
    hasDerivAt_invFunOn_Ioi hderiv hpos hy

private lemma secondDeriv_reciprocal_add_eq {s : Set ℝ} (hs : IsOpen s) (g' : ℝ → ℝ) {f g : ℝ → ℝ}
    {x : ℝ} (hx : x ∈ s) (hx0 : x ≠ 0) (hf : ∀ y ∈ s, HasDerivAt f ((g (f y) + f y) / y) y)
    (hg : HasDerivAt g (g' (f x)) (f x)) : deriv (deriv f) x = g' (f x) * deriv f x / x := by
  have hfx : HasDerivAt f (deriv f x) x := by rw [(hf x hx).deriv]; exact hf x hx
  have hcomp : HasDerivAt (fun y ↦ g (f y)) (g' (f x) * deriv f x) x := hg.comp x hfx
  have hev : deriv f =ᶠ[𝓝 x] fun y ↦ (g (f y) + f y) / y :=
    Filter.eventually_of_mem (hs.mem_nhds hx) fun y hy ↦ (hf y hy).deriv
  have hsum : g (f x) + f x = deriv f x * x := (div_eq_iff hx0).mp (hf x hx).deriv.symm
  have hd := (((hcomp.add hfx).fun_div (hasDerivAt_id x) hx0).congr_of_eventuallyEq hev).deriv
  dsimp only [Pi.add_apply, id_eq] at hd
  rw [hd, mul_one, hsum]; field_simp [hx0]; ring

/-! ### Stable barotropic equations of state and thermodynamic indices -/

/-- A stable relativistic barotropic equation of state: mutually inverse
differentiable maps $\hat p, \hat\rho : (0,\infty) \to (0,\infty)$ with strictly positive
derivatives. -/
class IsStableBarotropicEOS (pHat : ℝ → ℝ) (rhoHat : outParam (ℝ → ℝ)) : Prop where
  /-- Pressure $\hat p(\rho)$ is strictly positive for positive energy density $\rho$. -/
  pHat_mem_Ioi : ∀ ρ ∈ Ioi (0 : ℝ), pHat ρ ∈ Ioi (0 : ℝ)
  /-- Energy density $\hat\rho(p)$ is strictly positive for positive pressure $p$. -/
  rhoHat_mem_Ioi : ∀ p ∈ Ioi (0 : ℝ), rhoHat p ∈ Ioi (0 : ℝ)
  /-- $\hat p$ is differentiable on $(0, \infty)$. -/
  differentiableAt_pHat : ∀ ρ ∈ Ioi (0 : ℝ), DifferentiableAt ℝ pHat ρ
  /-- $\hat\rho$ is differentiable on $(0, \infty)$. -/
  differentiableAt_rhoHat : ∀ p ∈ Ioi (0 : ℝ), DifferentiableAt ℝ rhoHat p
  /-- $\hat p'$ is strictly positive on $(0, \infty)$. -/
  deriv_pHat_pos : ∀ ρ ∈ Ioi (0 : ℝ), 0 < deriv pHat ρ
  /-- $\hat\rho'$ is strictly positive on $(0, \infty)$. -/
  deriv_rhoHat_pos : ∀ p ∈ Ioi (0 : ℝ), 0 < deriv rhoHat p
  /-- $\hat\rho \circ \hat p = \mathrm{id}$ on $(0, \infty)$. -/
  rhoHat_pHat : ∀ ρ ∈ Ioi (0 : ℝ), rhoHat (pHat ρ) = ρ
  /-- $\hat p \circ \hat\rho = \mathrm{id}$ on $(0, \infty)$. -/
  pHat_rhoHat : ∀ p ∈ Ioi (0 : ℝ), pHat (rhoHat p) = p

namespace IsStableBarotropicEOS

variable {pHat rhoHat : ℝ → ℝ}

/-- Pressure $\hat p(\rho)$ is positive whenever $\rho > 0$. -/
theorem pHat_pos [h : IsStableBarotropicEOS pHat rhoHat] {ρ : ℝ} (hρ : 0 < ρ) : 0 < pHat ρ :=
  h.pHat_mem_Ioi ρ hρ

/-- Energy density $\hat\rho(p)$ is positive whenever $p > 0$. -/
theorem rhoHat_pos (pHat : ℝ → ℝ) [h : IsStableBarotropicEOS pHat rhoHat] {p : ℝ} (hp : 0 < p) :
    0 < rhoHat p := h.rhoHat_mem_Ioi p hp

/-- Derivative positivity $\hat p'(\rho) > 0$ for $\rho > 0$. -/
theorem deriv_pHat_pos_of_pos [h : IsStableBarotropicEOS pHat rhoHat] {ρ : ℝ} (hρ : 0 < ρ) :
    0 < deriv pHat ρ := h.deriv_pHat_pos ρ hρ

/-- Derivative positivity $\hat\rho'(p) > 0$ for $p > 0$. -/
theorem deriv_rhoHat_pos_of_pos (pHat : ℝ → ℝ) [h : IsStableBarotropicEOS pHat rhoHat]
    {p : ℝ} (hp : 0 < p) : 0 < deriv rhoHat p := h.deriv_rhoHat_pos p hp

/-- Left inverse identity $\hat\rho(\hat p(\rho)) = \rho$ for $\rho > 0$. -/
theorem rhoHat_pHat_eq [h : IsStableBarotropicEOS pHat rhoHat] {ρ : ℝ} (hρ : 0 < ρ) :
    rhoHat (pHat ρ) = ρ := h.rhoHat_pHat ρ hρ

/-- Right inverse identity $\hat p(\hat\rho(p)) = p$ for $p > 0$. -/
theorem pHat_rhoHat_eq [h : IsStableBarotropicEOS pHat rhoHat] {p : ℝ} (hp : 0 < p) :
    pHat (rhoHat p) = p := h.pHat_rhoHat p hp

/-- The sum $\rho + \hat p(\rho)$ is strictly positive for $\rho > 0$. -/
theorem add_pHat_pos [IsStableBarotropicEOS pHat rhoHat] {ρ : ℝ} (hρ : 0 < ρ) :
    0 < ρ + pHat ρ := add_pos hρ (pHat_pos hρ)

/-- The sum $\hat\rho(p) + p$ is strictly positive for $p > 0$. -/
theorem rhoHat_add_pos (pHat : ℝ → ℝ) [IsStableBarotropicEOS pHat rhoHat] {p : ℝ} (hp : 0 < p) :
    0 < rhoHat p + p := add_pos (rhoHat_pos pHat hp) hp

/-- The pressure law $\hat p$ has derivative `deriv pHat ρ` at every $\rho > 0$. -/
theorem hasDerivAt_pHat [h : IsStableBarotropicEOS pHat rhoHat] {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt pHat (deriv pHat ρ) ρ := (h.differentiableAt_pHat ρ hρ).hasDerivAt

/-- The energy law $\hat\rho$ has derivative `deriv rhoHat p` at every $p > 0$. -/
theorem hasDerivAt_rhoHat (pHat : ℝ → ℝ) [h : IsStableBarotropicEOS pHat rhoHat]
    {p : ℝ} (hp : 0 < p) : HasDerivAt rhoHat (deriv rhoHat p) p :=
  (h.differentiableAt_rhoHat p hp).hasDerivAt

/-- The pressure law $\hat p$ is continuous on $(0, \infty)$. -/
theorem continuousOn_pHat [h : IsStableBarotropicEOS pHat rhoHat] :
    ContinuousOn pHat (Ioi (0 : ℝ)) :=
  fun ρ hρ ↦ (h.differentiableAt_pHat ρ hρ).continuousAt.continuousWithinAt

/-- The energy law $\hat\rho$ is continuous on $(0, \infty)$. -/
theorem continuousOn_rhoHat (pHat : ℝ → ℝ) [h : IsStableBarotropicEOS pHat rhoHat] :
    ContinuousOn rhoHat (Ioi (0 : ℝ)) :=
  fun p hp ↦ (h.differentiableAt_rhoHat p hp).continuousAt.continuousWithinAt

/-- The pressure law $\hat p$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_pHat [h : IsStableBarotropicEOS pHat rhoHat] :
    StrictMonoOn pHat (Ioi (0 : ℝ)) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_pHat (rhoHat := rhoHat))
    fun ρ hρ ↦ by rw [interior_Ioi] at hρ; exact h.deriv_pHat_pos ρ hρ

/-- The energy law $\hat\rho$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_rhoHat (pHat : ℝ → ℝ) [h : IsStableBarotropicEOS pHat rhoHat] :
    StrictMonoOn rhoHat (Ioi (0 : ℝ)) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_rhoHat pHat)
    fun p hp ↦ by rw [interior_Ioi] at hp; exact h.deriv_rhoHat_pos p hp

/-- The pressure law $\hat p$ is injective on $(0, \infty)$. -/
theorem injOn_pHat [IsStableBarotropicEOS pHat rhoHat] : InjOn pHat (Ioi (0 : ℝ)) :=
  (strictMonoOn_pHat (rhoHat := rhoHat)).injOn

/-- The energy law $\hat\rho$ is injective on $(0, \infty)$. -/
theorem injOn_rhoHat (pHat : ℝ → ℝ) [IsStableBarotropicEOS pHat rhoHat] :
    InjOn rhoHat (Ioi (0 : ℝ)) := (strictMonoOn_rhoHat pHat).injOn

private lemma deriv_inv_comp_eq {f g : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : HasDerivAt f (deriv f x) x) (hg : HasDerivAt g (deriv g (f x)) (f x))
    (hid : ∀ y ∈ Ioi (0 : ℝ), g (f y) = y) : deriv g (f x) = (deriv f x)⁻¹ := by
  have hev : id =ᶠ[𝓝 x] fun y ↦ g (f y) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ (hid y hy).symm
  exact eq_inv_of_mul_eq_one_left
    (((hg.comp x hf).congr_of_eventuallyEq hev).unique (hasDerivAt_id x))

/-- Inverse derivative rule $\hat\rho'(\hat p(\rho)) = (\hat p'(\rho))^{-1}$ for $\rho > 0$. -/
theorem deriv_rhoHat_pHat [IsStableBarotropicEOS pHat rhoHat] {ρ : ℝ} (hρ : 0 < ρ) :
    deriv rhoHat (pHat ρ) = (deriv pHat ρ)⁻¹ :=
  deriv_inv_comp_eq hρ (hasDerivAt_pHat (rhoHat := rhoHat) hρ)
    (hasDerivAt_rhoHat pHat (pHat_pos hρ)) fun _ hx ↦ rhoHat_pHat_eq (pHat := pHat) hx

/-- Inverse derivative rule $\hat p'(\hat\rho(p)) = (\hat\rho'(p))^{-1}$ for $p > 0$. -/
theorem deriv_pHat_rhoHat [IsStableBarotropicEOS pHat rhoHat] {p : ℝ} (hp : 0 < p) :
    deriv pHat (rhoHat p) = (deriv rhoHat p)⁻¹ :=
  deriv_inv_comp_eq hp (hasDerivAt_rhoHat pHat hp)
    (hasDerivAt_pHat (pHat := pHat) (rhoHat_pos pHat hp))
    fun _ hx ↦ pHat_rhoHat_eq (pHat := pHat) hx

end IsStableBarotropicEOS

/-- Conjugate index $\hat\nu(\rho) = \exp\int_1^\rho \frac{ds}{s + \hat p(s)}$. -/
noncomputable def conjIndex (pHat : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  Real.exp (∫ s in (1 : ℝ)..ρ, (s + pHat s)⁻¹)

/-- Definitional unfolding lemma for `conjIndex`. -/
theorem conjIndex_def (pHat : ℝ → ℝ) (ρ : ℝ) :
    conjIndex pHat ρ = Real.exp (∫ s in (1 : ℝ)..ρ, (s + pHat s)⁻¹) := rfl

/-- Lichnerowicz index $\hat f(p) = (1 + \hat p(1)) \exp\int_{\hat p(1)}^p
\frac{dq}{\hat\rho(q) + q}$ (repaired normalization consistent with Legendre duality). -/
noncomputable def lichnerowiczIndex (pHat rhoHat : ℝ → ℝ) (p : ℝ) : ℝ :=
  (1 + pHat 1) * Real.exp (∫ q in pHat 1..p, (rhoHat q + q)⁻¹)

/-- Definitional unfolding lemma for `lichnerowiczIndex`. -/
theorem lichnerowiczIndex_def (pHat rhoHat : ℝ → ℝ) (p : ℝ) :
    lichnerowiczIndex pHat rhoHat p =
      (1 + pHat 1) * Real.exp (∫ q in pHat 1..p, (rhoHat q + q)⁻¹) := rfl

/-- Literal lower-limit-$1$ Lichnerowicz index $\exp\int_1^p \frac{dq}{\hat\rho(q) + q}$
as written in `\label{fnu}`$_1$ (without the $1 + \hat p(1)$ normalization). -/
noncomputable def lichnerowiczIndexLit (rhoHat : ℝ → ℝ) (p : ℝ) : ℝ :=
  Real.exp (∫ q in (1 : ℝ)..p, (rhoHat q + q)⁻¹)

/-- Definitional unfolding lemma for `lichnerowiczIndexLit`. -/
theorem lichnerowiczIndexLit_def (rhoHat : ℝ → ℝ) (p : ℝ) :
    lichnerowiczIndexLit rhoHat p = Real.exp (∫ q in (1 : ℝ)..p, (rhoHat q + q)⁻¹) := rfl

/-- Energy density $r(\nu) = \hat\nu^{-1}(\nu)$ as a function of the conjugate index. -/
noncomputable def energyOfConjIndex (pHat : ℝ → ℝ) (ν : ℝ) : ℝ :=
  Function.invFunOn (conjIndex pHat) (Ioi 0) ν

/-- Definitional unfolding lemma for `energyOfConjIndex`. -/
theorem energyOfConjIndex_def (pHat : ℝ → ℝ) (ν : ℝ) :
    energyOfConjIndex pHat ν = Function.invFunOn (conjIndex pHat) (Ioi 0) ν := rfl

/-- Pressure $\pi(f) = \hat f^{-1}(f)$ as a function of the Lichnerowicz index. -/
noncomputable def pressureOfLichnerowicz (pHat rhoHat : ℝ → ℝ) (f : ℝ) : ℝ :=
  Function.invFunOn (lichnerowiczIndex pHat rhoHat) (Ioi 0) f

/-- Definitional unfolding lemma for `pressureOfLichnerowicz`. -/
theorem pressureOfLichnerowicz_def (pHat rhoHat : ℝ → ℝ) (f : ℝ) :
    pressureOfLichnerowicz pHat rhoHat f =
      Function.invFunOn (lichnerowiczIndex pHat rhoHat) (Ioi 0) f := rfl

section Indices

variable {pHat rhoHat : ℝ → ℝ}

/-- The conjugate index $\hat\nu(\rho)$ is strictly positive for all $\rho \in \mathbb{R}$. -/
theorem conjIndex_pos (pHat : ℝ → ℝ) (ρ : ℝ) : 0 < conjIndex pHat ρ := Real.exp_pos _

/-- Every element in the range $\hat\nu((0, \infty))$ is strictly positive. -/
theorem pos_of_mem_image_conjIndex {ν : ℝ} (hν : ν ∈ conjIndex pHat '' Ioi 0) : 0 < ν := by
  rcases hν with ⟨ρ, _, rfl⟩; exact conjIndex_pos pHat ρ

@[simp, grind =] theorem conjIndex_one (pHat : ℝ → ℝ) :
    conjIndex pHat 1 = 1 := by simp [conjIndex_def]
@[simp, grind =] theorem lichnerowiczIndex_pHat_one (pHat rhoHat : ℝ → ℝ) :
    lichnerowiczIndex pHat rhoHat (pHat 1) = 1 + pHat 1 := by simp [lichnerowiczIndex_def]
@[simp, grind =] theorem conjIndex_energyOfConjIndex {ν : ℝ}
    (hν : ν ∈ conjIndex pHat '' Ioi 0) : conjIndex pHat (energyOfConjIndex pHat ν) = ν :=
  (surjOn_image (conjIndex pHat) (Ioi 0)).rightInvOn_invFunOn hν

/-- Energy density $r(\nu)$ is strictly positive for $\nu \in \hat\nu((0, \infty))$. -/
theorem energyOfConjIndex_pos {ν : ℝ} (hν : ν ∈ conjIndex pHat '' Ioi 0) :
    0 < energyOfConjIndex pHat ν := (surjOn_image (conjIndex pHat) (Ioi 0)).mapsTo_invFunOn hν

@[simp, grind =] theorem lichnerowiczIndex_pressureOfLichnerowicz {f : ℝ}
    (hf : f ∈ lichnerowiczIndex pHat rhoHat '' Ioi 0) :
    lichnerowiczIndex pHat rhoHat (pressureOfLichnerowicz pHat rhoHat f) = f :=
  (surjOn_image (lichnerowiczIndex pHat rhoHat) (Ioi 0)).rightInvOn_invFunOn hf

/-- Pressure $\pi(f)$ is strictly positive for $f \in \hat f((0, \infty))$. -/
theorem pressureOfLichnerowicz_pos {f : ℝ} (hf : f ∈ lichnerowiczIndex pHat rhoHat '' Ioi 0) :
    0 < pressureOfLichnerowicz pHat rhoHat f :=
  (surjOn_image (lichnerowiczIndex pHat rhoHat) (Ioi 0)).mapsTo_invFunOn hf

section WithStableEOS

/-- The conjugate index $\hat\nu$ has derivative $\hat\nu(\rho) / (\rho + \hat p(\rho))$ at
every $\rho > 0$. -/
theorem hasDerivAt_conjIndex {pHat rhoHat : ℝ → ℝ} [IsStableBarotropicEOS pHat rhoHat]
    {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (conjIndex pHat) (conjIndex pHat ρ / (ρ + pHat ρ)) ρ := by
  have hcont : ContinuousOn (fun s ↦ s + pHat s) (Ioi 0) :=
    continuousOn_id.add (IsStableBarotropicEOS.continuousOn_pHat (rhoHat := rhoHat))
  rw [show conjIndex pHat = fun u ↦ Real.exp (∫ t in (1 : ℝ)..u, (t + pHat t)⁻¹) from
    funext (conjIndex_def pHat)]
  exact hasDerivAt_exp_integral_inv one_pos hcont
    (fun _ hs ↦ IsStableBarotropicEOS.add_pHat_pos hs) hρ

/-- The derivative of $\hat\nu$ at $\rho > 0$ equals $\hat\nu(\rho) / (\rho + \hat p(\rho))$. -/
theorem deriv_conjIndex {pHat rhoHat : ℝ → ℝ} [IsStableBarotropicEOS pHat rhoHat]
    {ρ : ℝ} (hρ : 0 < ρ) :
    deriv (conjIndex pHat) ρ = conjIndex pHat ρ / (ρ + pHat ρ) := (hasDerivAt_conjIndex hρ).deriv

private lemma continuousOn_conjIndex {pHat rhoHat : ℝ → ℝ}
    [IsStableBarotropicEOS pHat rhoHat] : ContinuousOn (conjIndex pHat) (Ioi 0) :=
  fun _ hρ ↦ (hasDerivAt_conjIndex hρ).continuousAt.continuousWithinAt

/-- The conjugate index $\hat\nu$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_conjIndex {pHat rhoHat : ℝ → ℝ} [IsStableBarotropicEOS pHat rhoHat] :
    StrictMonoOn (conjIndex pHat) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_conjIndex (rhoHat := rhoHat))
    fun ρ hρ ↦ by
      rw [interior_Ioi] at hρ; rw [deriv_conjIndex hρ]
      exact div_pos (conjIndex_pos pHat ρ) (IsStableBarotropicEOS.add_pHat_pos hρ)

/-- The range $\hat\nu((0, \infty))$ of the conjugate index is an open subset of $\mathbb{R}$. -/
theorem isOpen_image_conjIndex {pHat rhoHat : ℝ → ℝ} [IsStableBarotropicEOS pHat rhoHat] :
    IsOpen (conjIndex pHat '' Ioi 0) :=
  isOpen_image_Ioi_of_strictMonoOn
    (continuousOn_conjIndex (rhoHat := rhoHat)) (strictMonoOn_conjIndex (rhoHat := rhoHat))

/-- The Lichnerowicz index $\hat f(p)$ is strictly positive for all $p \in \mathbb{R}$. -/
theorem lichnerowiczIndex_pos [IsStableBarotropicEOS pHat rhoHat] (p : ℝ) :
    0 < lichnerowiczIndex pHat rhoHat p := by
  rw [lichnerowiczIndex_def]
  have hp1 : 0 < 1 + pHat 1 := by
    linarith [IsStableBarotropicEOS.pHat_pos (pHat := pHat) (zero_lt_one' ℝ)]
  exact mul_pos hp1 (Real.exp_pos _)

/-- The Lichnerowicz index $\hat f$ has derivative $\hat f(p) / (\hat\rho(p) + p)$ at every
$p > 0$. -/
theorem hasDerivAt_lichnerowiczIndex [IsStableBarotropicEOS pHat rhoHat] {p : ℝ} (hp : 0 < p) :
    HasDerivAt (lichnerowiczIndex pHat rhoHat)
      (lichnerowiczIndex pHat rhoHat p / (rhoHat p + p)) p := by
  have hcont : ContinuousOn (fun q ↦ rhoHat q + q) (Ioi 0) :=
    (IsStableBarotropicEOS.continuousOn_rhoHat pHat).add continuousOn_id
  have hp1 : 0 < pHat 1 := IsStableBarotropicEOS.pHat_pos (pHat := pHat) one_pos
  have hexp := hasDerivAt_exp_integral_inv hp1 hcont
    (fun _ hq ↦ IsStableBarotropicEOS.rhoHat_add_pos pHat hq) hp
  rw [show lichnerowiczIndex pHat rhoHat =
    fun u ↦ (1 + pHat 1) * Real.exp (∫ t in pHat 1..u, (rhoHat t + t)⁻¹) from
    funext (lichnerowiczIndex_def pHat rhoHat), mul_div_assoc]
  exact hexp.const_mul (1 + pHat 1)

/-- The derivative of $\hat f$ at $p > 0$ equals $\hat f(p) / (\hat\rho(p) + p)$. -/
theorem deriv_lichnerowiczIndex [IsStableBarotropicEOS pHat rhoHat] {p : ℝ} (hp : 0 < p) :
    deriv (lichnerowiczIndex pHat rhoHat) p =
      lichnerowiczIndex pHat rhoHat p / (rhoHat p + p) := (hasDerivAt_lichnerowiczIndex hp).deriv

private lemma continuousOn_lichnerowiczIndex [IsStableBarotropicEOS pHat rhoHat] :
    ContinuousOn (lichnerowiczIndex pHat rhoHat) (Ioi 0) :=
  fun _ hp ↦ (hasDerivAt_lichnerowiczIndex hp).continuousAt.continuousWithinAt

/-- The Lichnerowicz index $\hat f$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_lichnerowiczIndex [IsStableBarotropicEOS pHat rhoHat] :
    StrictMonoOn (lichnerowiczIndex pHat rhoHat) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) continuousOn_lichnerowiczIndex fun p hp ↦ by
    rw [interior_Ioi] at hp; rw [deriv_lichnerowiczIndex hp]
    exact div_pos (lichnerowiczIndex_pos p) (IsStableBarotropicEOS.rhoHat_add_pos pHat hp)

/-- The range $\hat f((0, \infty))$ of the Lichnerowicz index is an open subset of $\mathbb{R}$. -/
theorem isOpen_image_lichnerowiczIndex [IsStableBarotropicEOS pHat rhoHat] :
    IsOpen (lichnerowiczIndex pHat rhoHat '' Ioi 0) :=
  isOpen_image_Ioi_of_strictMonoOn continuousOn_lichnerowiczIndex strictMonoOn_lichnerowiczIndex

/-- Every element in the range $\hat f((0, \infty))$ is strictly positive. -/
theorem pos_of_mem_image_lichnerowiczIndex [IsStableBarotropicEOS pHat rhoHat] {f : ℝ}
    (hf : f ∈ lichnerowiczIndex pHat rhoHat '' Ioi 0) : 0 < f := by
  rcases hf with ⟨p, _, rfl⟩; exact lichnerowiczIndex_pos p

/-- Fundamental product identity $\hat\nu(\rho)\,\hat f(\hat p(\rho)) = \rho + \hat p(\rho)$ for
every $\rho > 0$. -/
theorem conjIndex_mul_lichnerowiczIndex_eq [IsStableBarotropicEOS pHat rhoHat]
    {ρ : ℝ} (hρ : 0 < ρ) :
    conjIndex pHat ρ * lichnerowiczIndex pHat rhoHat (pHat ρ) = ρ + pHat ρ := by
  let F : ℝ → ℝ :=
    fun s ↦ conjIndex pHat s * lichnerowiczIndex pHat rhoHat (pHat s) / (s + pHat s)
  have hF_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt F 0 s := fun s hs ↦ by
    have hD_pos : 0 < s + pHat s := IsStableBarotropicEOS.add_pHat_pos hs
    have hnu : HasDerivAt (conjIndex pHat) (conjIndex pHat s / (s + pHat s)) s :=
      hasDerivAt_conjIndex hs
    have hf : HasDerivAt (fun x ↦ lichnerowiczIndex pHat rhoHat (pHat x))
        (lichnerowiczIndex pHat rhoHat (pHat s) / (rhoHat (pHat s) + pHat s) * deriv pHat s)
        s :=
      (hasDerivAt_lichnerowiczIndex (IsStableBarotropicEOS.pHat_pos hs)).comp s
        (IsStableBarotropicEOS.hasDerivAt_pHat hs)
    have hden : HasDerivAt (fun x ↦ x + pHat x) (1 + deriv pHat s) s :=
      (hasDerivAt_id s).add (IsStableBarotropicEOS.hasDerivAt_pHat hs)
    convert (hnu.fun_mul hf).fun_div hden hD_pos.ne' using 1
    rw [IsStableBarotropicEOS.rhoHat_pHat_eq (pHat := pHat) hs]
    field_simp [hD_pos.ne']; ring
  have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun s hs ↦ (hF_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hF_deriv s hs).deriv) hρ one_pos
  have hF1 : F 1 = 1 := by
    have h1 : 0 < (1 : ℝ) + pHat 1 := IsStableBarotropicEOS.add_pHat_pos (pHat := pHat) one_pos
    simp only [F, conjIndex_one, lichnerowiczIndex_pHat_one, one_mul]; exact div_self h1.ne'
  rw [hF1] at hconst
  exact (div_eq_one_iff_eq (IsStableBarotropicEOS.add_pHat_pos (pHat := pHat) hρ).ne').mp hconst

/-! ### Inverse thermodynamic functions and Legendre duality -/

@[simp, grind =] theorem energyOfConjIndex_conjIndex {pHat rhoHat : ℝ → ℝ}
    [IsStableBarotropicEOS pHat rhoHat] {ρ : ℝ} (hρ : 0 < ρ) :
    energyOfConjIndex pHat (conjIndex pHat ρ) = ρ :=
  (strictMonoOn_conjIndex (rhoHat := rhoHat)).injOn.leftInvOn_invFunOn hρ

/-- On $\hat\nu((0, \infty))$, $r = \hat\nu^{-1}$ has derivative
$(r(\nu) + \hat p(r(\nu))) / \nu$. -/
theorem hasDerivAt_energyOfConjIndex {pHat rhoHat : ℝ → ℝ} [IsStableBarotropicEOS pHat rhoHat]
    {ν : ℝ} (hν : ν ∈ conjIndex pHat '' Ioi 0) :
    HasDerivAt (energyOfConjIndex pHat)
      ((energyOfConjIndex pHat ν + pHat (energyOfConjIndex pHat ν)) / ν) ν := by
  rw [show energyOfConjIndex pHat = Function.invFunOn (conjIndex pHat) (Ioi 0) from
    funext (energyOfConjIndex_def pHat)]
  exact hasDerivAt_invFunOn_div (fun _ hρ ↦ hasDerivAt_conjIndex hρ)
    (fun ρ hρ ↦ div_pos (conjIndex_pos pHat ρ) (IsStableBarotropicEOS.add_pHat_pos hρ)) hν

/-- Formula for $r'(\nu)$ on $\hat\nu((0, \infty))$. -/
theorem deriv_energyOfConjIndex {pHat rhoHat : ℝ → ℝ} [IsStableBarotropicEOS pHat rhoHat]
    {ν : ℝ} (hν : ν ∈ conjIndex pHat '' Ioi 0) :
    deriv (energyOfConjIndex pHat) ν =
      (energyOfConjIndex pHat ν + pHat (energyOfConjIndex pHat ν)) / ν :=
  (hasDerivAt_energyOfConjIndex (rhoHat := rhoHat) hν).deriv

/-- Strict positivity $r'(\nu) > 0$ on $\hat\nu((0, \infty))$. -/
theorem deriv_energyOfConjIndex_pos {pHat rhoHat : ℝ → ℝ} [IsStableBarotropicEOS pHat rhoHat]
    {ν : ℝ} (hν : ν ∈ conjIndex pHat '' Ioi 0) : 0 < deriv (energyOfConjIndex pHat) ν := by
  rw [deriv_energyOfConjIndex (rhoHat := rhoHat) hν]
  exact div_pos (IsStableBarotropicEOS.add_pHat_pos (energyOfConjIndex_pos hν))
    (pos_of_mem_image_conjIndex hν)

/-- Sound-speed identity $r''(\nu) = \hat p'(r(\nu))\,r'(\nu) / \nu$ on $\hat\nu((0, \infty))$. -/
theorem secondDeriv_energyOfConjIndex_eq {pHat rhoHat : ℝ → ℝ}
    [IsStableBarotropicEOS pHat rhoHat] {ν : ℝ} (hν : ν ∈ conjIndex pHat '' Ioi 0) :
    deriv (deriv (energyOfConjIndex pHat)) ν =
      deriv pHat (energyOfConjIndex pHat ν) * deriv (energyOfConjIndex pHat) ν / ν :=
  secondDeriv_reciprocal_add_eq (isOpen_image_conjIndex (rhoHat := rhoHat)) (deriv pHat) hν
    (pos_of_mem_image_conjIndex hν).ne'
    (fun _ hμ ↦ by rw [add_comm]; exact hasDerivAt_energyOfConjIndex (rhoHat := rhoHat) hμ)
    (IsStableBarotropicEOS.hasDerivAt_pHat (rhoHat := rhoHat) (energyOfConjIndex_pos hν))

/-- Strict convexity $r''(\nu) > 0$ on $\hat\nu((0, \infty))$. -/
theorem secondDeriv_energyOfConjIndex_pos {pHat rhoHat : ℝ → ℝ}
    [IsStableBarotropicEOS pHat rhoHat] {ν : ℝ} (hν : ν ∈ conjIndex pHat '' Ioi 0) :
    0 < deriv (deriv (energyOfConjIndex pHat)) ν := by
  rw [secondDeriv_energyOfConjIndex_eq (rhoHat := rhoHat) hν]
  exact div_pos (mul_pos (IsStableBarotropicEOS.deriv_pHat_pos_of_pos (energyOfConjIndex_pos hν))
    (deriv_energyOfConjIndex_pos (rhoHat := rhoHat) hν)) (pos_of_mem_image_conjIndex hν)

@[simp, grind =] theorem pressureOfLichnerowicz_lichnerowiczIndex
    [IsStableBarotropicEOS pHat rhoHat] {p : ℝ} (hp : 0 < p) :
    pressureOfLichnerowicz pHat rhoHat (lichnerowiczIndex pHat rhoHat p) = p :=
  strictMonoOn_lichnerowiczIndex.injOn.leftInvOn_invFunOn hp

/-- On $\hat f((0, \infty))$, $\pi = \hat f^{-1}$ has derivative
$(\hat\rho(\pi(f)) + \pi(f)) / f$. -/
theorem hasDerivAt_pressureOfLichnerowicz [IsStableBarotropicEOS pHat rhoHat] {f : ℝ}
    (hf : f ∈ lichnerowiczIndex pHat rhoHat '' Ioi 0) :
    HasDerivAt (pressureOfLichnerowicz pHat rhoHat)
      ((rhoHat (pressureOfLichnerowicz pHat rhoHat f) +
        pressureOfLichnerowicz pHat rhoHat f) / f) f := by
  rw [show pressureOfLichnerowicz pHat rhoHat =
    Function.invFunOn (lichnerowiczIndex pHat rhoHat) (Ioi 0) from
    funext (pressureOfLichnerowicz_def pHat rhoHat)]
  exact hasDerivAt_invFunOn_div (fun _ hp ↦ hasDerivAt_lichnerowiczIndex hp)
    (fun p hp ↦ div_pos (lichnerowiczIndex_pos p) (IsStableBarotropicEOS.rhoHat_add_pos pHat hp)) hf

/-- Formula for $\pi'(f)$ on $\hat f((0, \infty))$. -/
theorem deriv_pressureOfLichnerowicz [IsStableBarotropicEOS pHat rhoHat] {f : ℝ}
    (hf : f ∈ lichnerowiczIndex pHat rhoHat '' Ioi 0) :
    deriv (pressureOfLichnerowicz pHat rhoHat) f =
      (rhoHat (pressureOfLichnerowicz pHat rhoHat f) +
        pressureOfLichnerowicz pHat rhoHat f) / f :=
  (hasDerivAt_pressureOfLichnerowicz hf).deriv

/-- Strict positivity $\pi'(f) > 0$ on $\hat f((0, \infty))$. -/
theorem deriv_pressureOfLichnerowicz_pos [IsStableBarotropicEOS pHat rhoHat] {f : ℝ}
    (hf : f ∈ lichnerowiczIndex pHat rhoHat '' Ioi 0) :
    0 < deriv (pressureOfLichnerowicz pHat rhoHat) f := by
  rw [deriv_pressureOfLichnerowicz hf]
  exact div_pos (IsStableBarotropicEOS.rhoHat_add_pos pHat (pressureOfLichnerowicz_pos hf))
    (pos_of_mem_image_lichnerowiczIndex hf)

/-- Second derivative formula $\pi''(f) = \hat\rho'(\pi(f))\,\pi'(f) / f$ on
$\hat f((0, \infty))$. -/
theorem secondDeriv_pressureOfLichnerowicz_eq [IsStableBarotropicEOS pHat rhoHat] {f : ℝ}
    (hf : f ∈ lichnerowiczIndex pHat rhoHat '' Ioi 0) :
    deriv (deriv (pressureOfLichnerowicz pHat rhoHat)) f =
      deriv rhoHat (pressureOfLichnerowicz pHat rhoHat f) *
        deriv (pressureOfLichnerowicz pHat rhoHat) f / f :=
  secondDeriv_reciprocal_add_eq isOpen_image_lichnerowiczIndex (deriv rhoHat) hf
    (pos_of_mem_image_lichnerowiczIndex hf).ne'
    (fun _ hg ↦ hasDerivAt_pressureOfLichnerowicz hg)
    (IsStableBarotropicEOS.hasDerivAt_rhoHat pHat (pressureOfLichnerowicz_pos hf))

/-- Strict convexity $\pi''(f) > 0$ on $\hat f((0, \infty))$. -/
theorem secondDeriv_pressureOfLichnerowicz_pos [IsStableBarotropicEOS pHat rhoHat] {f : ℝ}
    (hf : f ∈ lichnerowiczIndex pHat rhoHat '' Ioi 0) :
    0 < deriv (deriv (pressureOfLichnerowicz pHat rhoHat)) f := by
  rw [secondDeriv_pressureOfLichnerowicz_eq hf]
  exact div_pos (mul_pos (IsStableBarotropicEOS.deriv_rhoHat_pos_of_pos pHat
    (pressureOfLichnerowicz_pos hf)) (deriv_pressureOfLichnerowicz_pos hf))
    (pos_of_mem_image_lichnerowiczIndex hf)

/-- Dual-variable relation $r'(\nu) = \hat f(\hat p(r(\nu)))$ on $\hat\nu((0, \infty))$
(`\label{fnuLeg}`$_1$). -/
theorem dual_deriv_energy [IsStableBarotropicEOS pHat rhoHat]
    {ν : ℝ} (hν : ν ∈ conjIndex pHat '' Ioi 0) :
    deriv (energyOfConjIndex pHat) ν =
      lichnerowiczIndex pHat rhoHat (pHat (energyOfConjIndex pHat ν)) := by
  have hprod := conjIndex_mul_lichnerowiczIndex_eq (pHat := pHat) (rhoHat := rhoHat)
    (energyOfConjIndex_pos hν)
  rw [conjIndex_energyOfConjIndex hν] at hprod
  rw [deriv_energyOfConjIndex (rhoHat := rhoHat) hν, ← hprod,
    mul_div_cancel_left₀ _ (pos_of_mem_image_conjIndex hν).ne']

/-- Dual-variable relation $\pi'(f) = \hat\nu(\hat\rho(\pi(f)))$ on $\hat f((0, \infty))$
(`\label{fnuLeg}`$_2$). -/
theorem dual_deriv_pressure [IsStableBarotropicEOS pHat rhoHat]
    {f : ℝ} (hf : f ∈ lichnerowiczIndex pHat rhoHat '' Ioi 0) :
    deriv (pressureOfLichnerowicz pHat rhoHat) f =
      conjIndex pHat (rhoHat (pressureOfLichnerowicz pHat rhoHat f)) := by
  have hpi := pressureOfLichnerowicz_pos hf
  have hprod := conjIndex_mul_lichnerowiczIndex_eq (pHat := pHat) (rhoHat := rhoHat)
    (IsStableBarotropicEOS.rhoHat_pos pHat hpi)
  rw [IsStableBarotropicEOS.pHat_rhoHat_eq (pHat := pHat) hpi,
    lichnerowiczIndex_pressureOfLichnerowicz hf] at hprod
  rw [deriv_pressureOfLichnerowicz hf, ← hprod,
    mul_div_cancel_right₀ _ (pos_of_mem_image_lichnerowiczIndex hf).ne']

/-- Legendre duality identity $r(\nu) + \pi(f) = \nu f$ for corresponding states
satisfying $\hat p(r(\nu)) = \pi(f)$. -/
theorem legendre_identity [IsStableBarotropicEOS pHat rhoHat]
    {ν f : ℝ} (hν : ν ∈ conjIndex pHat '' Ioi 0)
    (hf : f ∈ lichnerowiczIndex pHat rhoHat '' Ioi 0)
    (hp : pHat (energyOfConjIndex pHat ν) = pressureOfLichnerowicz pHat rhoHat f) :
    energyOfConjIndex pHat ν + pressureOfLichnerowicz pHat rhoHat f = ν * f := by
  have hprod := conjIndex_mul_lichnerowiczIndex_eq (pHat := pHat) (rhoHat := rhoHat)
    (energyOfConjIndex_pos hν)
  rw [conjIndex_energyOfConjIndex hν, hp, lichnerowiczIndex_pressureOfLichnerowicz hf] at hprod
  exact hprod.symm

/-- Legendre representation of energy $\rho = r(\pi'(f)) = f\pi'(f) - \pi(f)$ on
$\hat f((0, \infty))$. -/
theorem energy_eq_legendre [IsStableBarotropicEOS pHat rhoHat]
    {f : ℝ} (hf : f ∈ lichnerowiczIndex pHat rhoHat '' Ioi 0) :
    energyOfConjIndex pHat (deriv (pressureOfLichnerowicz pHat rhoHat) f) =
      f * deriv (pressureOfLichnerowicz pHat rhoHat) f -
        pressureOfLichnerowicz pHat rhoHat f := by
  conv_lhs =>
    rw [dual_deriv_pressure hf, energyOfConjIndex_conjIndex
      (IsStableBarotropicEOS.rhoHat_pos pHat (pressureOfLichnerowicz_pos hf))]
  rw [deriv_pressureOfLichnerowicz hf,
    mul_div_cancel₀ _ (pos_of_mem_image_lichnerowiczIndex hf).ne']; ring

/-- Legendre representation of pressure $p = \pi(r'(\nu)) = \nu r'(\nu) - r(\nu)$ on
$\hat\nu((0, \infty))$. -/
theorem pressure_eq_legendre [IsStableBarotropicEOS pHat rhoHat]
    {ν : ℝ} (hν : ν ∈ conjIndex pHat '' Ioi 0) :
    pressureOfLichnerowicz pHat rhoHat (deriv (energyOfConjIndex pHat) ν) =
      ν * deriv (energyOfConjIndex pHat) ν - energyOfConjIndex pHat ν := by
  conv_lhs =>
    rw [dual_deriv_energy hν, pressureOfLichnerowicz_lichnerowiczIndex
      (IsStableBarotropicEOS.pHat_pos (pHat := pHat) (energyOfConjIndex_pos hν))]
  rw [deriv_energyOfConjIndex (rhoHat := rhoHat) hν,
    mul_div_cancel₀ _ (pos_of_mem_image_conjIndex hν).ne']; ring

end WithStableEOS

end Indices

/-! ### Section 2 Erratum 1: literal lower-limit-1 Lichnerowicz index counterexample -/

/-- The linear equation of state $\hat p(\rho) = \rho$, $\hat\rho(p) = p$ is a stable barotropic
equation of state. -/
instance instIsStableBarotropicEOSId : IsStableBarotropicEOS id id where
  pHat_mem_Ioi _ hρ := hρ
  rhoHat_mem_Ioi _ hp := hp
  differentiableAt_pHat _ _ := differentiableAt_id
  differentiableAt_rhoHat _ _ := differentiableAt_id
  deriv_pHat_pos _ _ := by simp
  deriv_rhoHat_pos _ _ := by simp
  rhoHat_pHat _ _ := rfl
  pHat_rhoHat _ _ := rfl

private lemma exp_integral_self_add_self {x : ℝ} (hx : 0 < x) :
    Real.exp (∫ s in (1 : ℝ)..x, (s + s)⁻¹) = √x := by
  have hint : ∫ s in (1 : ℝ)..x, (s + s)⁻¹ = (2 : ℝ)⁻¹ * Real.log x := by
    rw [show (fun s : ℝ ↦ (s + s)⁻¹) = fun s ↦ (2 : ℝ)⁻¹ * s⁻¹ from by ext s; ring_nf,
      intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos hx, div_one]
  rw [hint, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]; congr 1; ring

/-- For $\hat p = \mathrm{id}$, $\hat\nu(\rho) = \sqrt{\rho}$ on $(0, \infty)$. -/
theorem conjIndex_id {ρ : ℝ} (hρ : 0 < ρ) : conjIndex id ρ = √ρ := exp_integral_self_add_self hρ

/-- For $\hat\rho = \mathrm{id}$, the literal formula `\label{fnu}`$_1$ gives
$\hat f_{\mathrm{lit}}(p) = \sqrt{p}$ on $(0, \infty)$. -/
theorem lichnerowiczIndexLit_id {p : ℝ} (hp : 0 < p) : lichnerowiczIndexLit id p = √p :=
  exp_integral_self_add_self hp

/-- For $\hat p = \mathrm{id}$, the inverse energy function is $r(\nu) = \nu^2$ on $(0, \infty)$. -/
theorem energyOfConjIndex_id {ν : ℝ} (hν : 0 < ν) : energyOfConjIndex id ν = ν ^ 2 := by
  conv_lhs => rw [← Real.sqrt_sq hν.le, ← conjIndex_id (sq_pos_of_pos hν)]
  exact energyOfConjIndex_conjIndex (sq_pos_of_pos hν)

/-- For $\hat\rho = \mathrm{id}$, the inverse of `lichnerowiczIndexLit id` on $(0, \infty)$ is
$\pi_{\mathrm{lit}}(f) = f^2$ for $f > 0$. -/
theorem invFunOn_lichnerowiczIndexLit_id {f : ℝ} (hf : 0 < f) :
    Function.invFunOn (lichnerowiczIndexLit id) (Ioi 0) f = f ^ 2 := by
  have hinj : InjOn (lichnerowiczIndexLit id) (Ioi 0) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    rw [lichnerowiczIndexLit_id hp₁, lichnerowiczIndexLit_id hp₂] at heq
    exact (Real.sqrt_inj hp₁.le hp₂.le).mp heq
  conv_lhs => rw [← Real.sqrt_sq hf.le, ← lichnerowiczIndexLit_id (sq_pos_of_pos hf)]
  exact hinj.leftInvOn_invFunOn (sq_pos_of_pos hf)

/-- Counterexample for the literal lower-limit-$1$ Lichnerowicz index `\label{fnu}`$_1$:
at $\rho = 1$ on $\hat p = \mathrm{id}$, both $r(\nu) + \pi_{\mathrm{lit}}(f) = \nu f$ and
$r'(\nu) = f$ fail. -/
theorem not_legendre_identity_lichnerowiczIndexLit_id :
    energyOfConjIndex id (conjIndex id 1) +
      Function.invFunOn (lichnerowiczIndexLit id) (Ioi 0) (lichnerowiczIndexLit id (id 1)) ≠
        conjIndex id 1 * lichnerowiczIndexLit id (id 1) ∧
      deriv (energyOfConjIndex id) (conjIndex id 1) ≠ lichnerowiczIndexLit id (id 1) := by
  have hderiv1 : deriv (energyOfConjIndex id) 1 = 2 := by
    have hev : energyOfConjIndex id =ᶠ[𝓝 (1 : ℝ)] fun ν ↦ ν ^ 2 :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds one_pos) fun _ hν ↦ energyOfConjIndex_id hν
    simpa using ((hasDerivAt_pow 2 (1 : ℝ)).congr_of_eventuallyEq hev).deriv
  rw [conjIndex_one id, show lichnerowiczIndexLit id (id 1) = 1 from by
    simpa [id] using lichnerowiczIndexLit_id one_pos, energyOfConjIndex_id one_pos,
    invFunOn_lichnerowiczIndexLit_id one_pos, hderiv1]
  constructor <;> norm_num

/-! ### General barotropic equations of state and spinodal sound speed -/

/-- Barotropic pressure $\check p(\nu) = \nu r'(\nu) - r(\nu)$. -/
noncomputable def barotropicPressure (r : ℝ → ℝ) (ν : ℝ) : ℝ := ν * deriv r ν - r ν

/-- Definitional unfolding lemma for `barotropicPressure`. -/
theorem barotropicPressure_def (r : ℝ → ℝ) (ν : ℝ) :
    barotropicPressure r ν = ν * deriv r ν - r ν := rfl

@[simp, grind =] theorem barotropicPressure_add_self (r : ℝ → ℝ) (ν : ℝ) :
    barotropicPressure r ν + r ν = ν * deriv r ν := by rw [barotropicPressure_def]; ring
@[simp, grind =] theorem add_barotropicPressure_self (r : ℝ → ℝ) (ν : ℝ) :
    r ν + barotropicPressure r ν = ν * deriv r ν := by rw [barotropicPressure_def]; ring
@[simp] theorem barotropicPressure_zero (r : ℝ → ℝ) :
    barotropicPressure r 0 = -r 0 := by simp [barotropicPressure_def]
@[simp] theorem barotropicPressure_const (c ν : ℝ) :
    barotropicPressure (fun _ ↦ c) ν = -c := by simp [barotropicPressure_def]

/-- General relativistic barotropic fluid equation of state:
differentiable on $(0, \infty)$ with $r(\nu) > 0$ and $\nu r'(\nu) > r(\nu)$, without requiring
global convexity $r'' > 0$. -/
class IsBarotropicFluidEOS (r : ℝ → ℝ) : Prop where
  /-- $r$ is differentiable at every $\nu > 0$. -/
  differentiableAt : ∀ ν ∈ Ioi (0 : ℝ), DifferentiableAt ℝ r ν
  /-- Energy density $r(\nu) > 0$ for every $\nu > 0$. -/
  pos : ∀ ν ∈ Ioi (0 : ℝ), 0 < r ν
  /-- Positive pressure condition $r(\nu) < \nu r'(\nu)$ for every $\nu > 0$. -/
  pressure_pos : ∀ ν ∈ Ioi (0 : ℝ), r ν < ν * deriv r ν

namespace IsBarotropicFluidEOS

variable {r : ℝ → ℝ} [IsBarotropicFluidEOS r]

/-- Barotropic pressure $\check p(\nu) = \nu r'(\nu) - r(\nu)$ is positive for $\nu > 0$. -/
theorem barotropicPressure_pos {ν : ℝ} (hν : 0 < ν) : 0 < barotropicPressure r ν :=
  sub_pos.mpr (pressure_pos ν hν)

/-- Derivative $r'(\nu)$ is strictly positive for $\nu > 0$. -/
theorem deriv_pos {ν : ℝ} (hν : 0 < ν) : 0 < deriv r ν :=
  pos_of_mul_pos_right ((pos ν hν).trans (pressure_pos ν hν)) hν.le

/-- Energy density $r$ has derivative `deriv r ν` at every $\nu > 0$. -/
theorem hasDerivAt {ν : ℝ} (hν : 0 < ν) : HasDerivAt r (deriv r ν) ν :=
  (differentiableAt ν hν).hasDerivAt

/-- Energy density $r$ is continuous on $(0, \infty)$. -/
theorem continuousOn : ContinuousOn r (Ioi (0 : ℝ)) :=
  fun ν hν ↦ (differentiableAt ν hν).continuousAt.continuousWithinAt

/-- Energy density $r$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_r : StrictMonoOn r (Ioi (0 : ℝ)) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) continuousOn fun ν hν ↦ by
    rw [interior_Ioi] at hν; exact deriv_pos hν

/-- Specific energy per conjugate index $\nu \mapsto r(\nu) / \nu$ is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_div_id : StrictMonoOn (fun ν ↦ r ν / ν) (Ioi (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (continuousOn.div continuousOn_id fun _ hν ↦ ne_of_gt hν) fun ν hν ↦ ?_
  rw [interior_Ioi] at hν
  rw [(show HasDerivAt (fun x ↦ r x / x) ((deriv r ν * ν - r ν * 1) / ν ^ 2) ν from
    (hasDerivAt hν).fun_div (hasDerivAt_id ν) hν.ne').deriv]
  have hp := barotropicPressure_pos (r := r) hν; rw [barotropicPressure_def] at hp
  exact div_pos (by linarith) (sq_pos_of_pos hν)

/-- The ratio $r(\nu) / \nu$ converges to its infimum on $(0, \infty)$ as $\nu \to 0^+$. -/
theorem tendsto_div_id_nhdsGT_zero :
    Tendsto (fun ν ↦ r ν / ν) (𝓝[>] 0) (𝓝 (sInf ((fun ν ↦ r ν / ν) '' Ioi 0))) :=
  (strictMonoOn_div_id (r := r)).monotoneOn.tendsto_nhdsGT
    ⟨0, by rintro _ ⟨ν, hν, rfl⟩; exact (div_pos (pos ν hν) hν).le⟩

/-- Energy density $r(\nu)$ tends to $0$ as $\nu \to 0^+$. -/
theorem tendsto_zero_nhdsGT_zero : Tendsto r (𝓝[>] 0) (𝓝 0) := by
  have hmul := (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul
    (tendsto_div_id_nhdsGT_zero (r := r))
  rw [zero_mul] at hmul
  exact hmul.congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ν (hν : 0 < ν) ↦ mul_div_cancel₀ _ hν.ne')

end IsBarotropicFluidEOS

/-- Pressure expressed as a function of energy density $\hat p(\rho) = \check p(r^{-1}(\rho))$
(`lines 323–335`), well-defined for any barotropic EOS with strictly increasing $r$ even when
$\hat p$ is non-monotone. -/
noncomputable def pressureOfEnergy (r : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  barotropicPressure r (Function.invFunOn r (Ioi 0) ρ)

/-- Definitional unfolding lemma for `pressureOfEnergy`. -/
theorem pressureOfEnergy_def (r : ℝ → ℝ) (ρ : ℝ) :
    pressureOfEnergy r ρ = barotropicPressure r (Function.invFunOn r (Ioi 0) ρ) := rfl

@[simp] theorem pressureOfEnergy_apply_energy {r : ℝ → ℝ} [IsBarotropicFluidEOS r]
    {ν : ℝ} (hν : 0 < ν) : pressureOfEnergy r (r ν) = barotropicPressure r ν := by
  rw [pressureOfEnergy_def,
    (IsBarotropicFluidEOS.strictMonoOn_r (r := r)).injOn.leftInvOn_invFunOn hν]

/-- Squared sound-speed formula $\hat p'(r(\nu)) = \nu r''(\nu) / r'(\nu)$ (`lines 331–335`)
for any $C^2$ general barotropic fluid equation of state. -/
theorem deriv_pressureOfEnergy_eq {r : ℝ → ℝ} [IsBarotropicFluidEOS r]
    (hr2 : ContDiffOn ℝ 2 r (Ioi 0)) {ν : ℝ} (hν : 0 < ν) :
    deriv (pressureOfEnergy r) (r ν) = ν * deriv (deriv r) ν / deriv r ν := by
  have hdr : HasDerivAt (deriv r) (deriv (deriv r) ν) ν :=
    (((hr2.deriv_of_isOpen isOpen_Ioi (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds hν)).hasDerivAt
  have hp : HasDerivAt (barotropicPressure r) (ν * deriv (deriv r) ν) ν := by
    have hm := ((hasDerivAt_id ν).fun_mul hdr).fun_sub (IsBarotropicFluidEOS.hasDerivAt (r := r) hν)
    convert hm using 1
    · ext x; simp [barotropicPressure_def]
    · simp only [id_eq]; ring
  have hinv := hasDerivAt_invFunOn_Ioi (f := r) (f' := deriv r)
    (fun _ h ↦ IsBarotropicFluidEOS.hasDerivAt (r := r) h)
    (fun _ h ↦ IsBarotropicFluidEOS.deriv_pos (r := r) h) (mem_image_of_mem r hν)
  have hleft : Function.invFunOn r (Ioi 0) (r ν) = ν :=
    (IsBarotropicFluidEOS.strictMonoOn_r (r := r)).injOn.leftInvOn_invFunOn hν
  rw [hleft] at hinv
  have hp' : HasDerivAt (barotropicPressure r) (ν * deriv (deriv r) ν)
      (Function.invFunOn r (Ioi 0) (r ν)) := hleft.symm ▸ hp
  rw [show pressureOfEnergy r = barotropicPressure r ∘ Function.invFunOn r (Ioi 0) from
    funext (pressureOfEnergy_def r), (hp'.comp (r ν) hinv).deriv, div_eq_mul_inv]

/-- Characterization of the spinodal region $\{\nu : r''(\nu) < 0\}$ (`line 330`) where
$\hat p'(r(\nu)) < 0$. -/
theorem deriv_pressureOfEnergy_neg_iff {r : ℝ → ℝ} [IsBarotropicFluidEOS r]
    (hr2 : ContDiffOn ℝ 2 r (Ioi 0)) {ν : ℝ} (hν : 0 < ν) :
    deriv (pressureOfEnergy r) (r ν) < 0 ↔ deriv (deriv r) ν < 0 := by
  have hdr_pos : 0 < deriv r ν := IsBarotropicFluidEOS.deriv_pos hν
  rw [deriv_pressureOfEnergy_eq hr2 hν]
  constructor
  · intro h; by_contra! hle; exact h.not_ge (div_nonneg (mul_nonneg hν.le hle) hdr_pos.le)
  · intro h; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hν h) hdr_pos

end Papers.arxiv_2308_12135

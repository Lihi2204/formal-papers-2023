module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Thea Kosche, Ping Liu, "Exponentially localised interface eigenmodes
   in finite chains of resonators", arXiv:2312.09667 (v2), https://arxiv.org/abs/2312.09667.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2312_09667.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2312_09667.ToeplitzEigenpairs

/-!
# Shooting Formulation and Zero-Contrast Limit for 1D Coupled Helmholtz Chains

This module develops the entire shooting map, 1D Helmholtz ODE uniqueness along resonator and gap
intervals, zero-contrast shooting polynomials `shootPolyAB` / `shootPoly`, characteristic polynomial
identification, and piecewise-linear `extendedHatBasis` / `hatBasis` interpolation used by
`HelmholtzReduction` for Proposition 2.2 of
arXiv:2312.09667v2 under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2312_09667

open Filter Matrix Polynomial Topology
open scoped BigOperators

/-! ## Entire Helmholtz Sinc Kernel and 1D ODE Uniqueness -/

/-- Entire complex sinc kernel `sin z / z` defined via `dslope Complex.sin 0`. -/
noncomputable def cSinc (z : ℂ) : ℂ := dslope Complex.sin 0 z

/-- Value of `cSinc` at `0`. -/
theorem cSinc_zero : cSinc 0 = 1 := by simp [cSinc, dslope_same]

private theorem mul_cSinc (z : ℂ) : z * cSinc z = Complex.sin z := by
  simpa [cSinc] using sub_smul_dslope_of_zero Complex.sin_zero z

/-- Evenness of `cSinc`. -/
theorem cSinc_neg (z : ℂ) : cSinc (-z) = cSinc z := by
  rcases eq_or_ne z 0 with rfl | hz; · simp
  have h1 := mul_cSinc (-z); rw [Complex.sin_neg] at h1
  exact mul_left_cancel₀ hz (by linear_combination -h1 - mul_cSinc z)

private theorem analyticAt_cSinc (z : ℂ) : AnalyticAt ℂ cSinc z :=
  Complex.analyticAt_sin.dslope 0

/-- Smoothness of `cSinc` on `ℂ`. -/
theorem contDiff_cSinc {n : WithTop ℕ∞} : ContDiff ℂ n cSinc :=
  contDiff_iff_contDiffAt.mpr fun z ↦ (analyticAt_cSinc z).contDiffAt

/-- Scaled entire Helmholtz sinc kernel `t * cSinc (κ * t)`. -/
noncomputable def helmSinc (κ : ℂ) (t : ℝ) : ℂ := (t : ℂ) * cSinc (κ * (t : ℂ))

/-- Pointwise formula for `helmSinc`. -/
theorem helmSinc_apply (κ : ℂ) (t : ℝ) : helmSinc κ t = (t : ℂ) * cSinc (κ * (t : ℂ)) := by rfl

/-- Evaluation of `helmSinc` at zero wavenumber. -/
theorem helmSinc_zero_left (t : ℝ) : helmSinc 0 t = (t : ℂ) := by
  simp [helmSinc, cSinc_zero]

private theorem mul_helmSinc (κ : ℂ) (t : ℝ) : κ * helmSinc κ t = Complex.sin (κ * (t : ℂ)) := by
  rw [helmSinc, ← mul_assoc, mul_cSinc]

private theorem helmSinc_of_ne_zero {κ : ℂ} (hκ : κ ≠ 0) (t : ℝ) :
    helmSinc κ t = Complex.sin (κ * (t : ℂ)) / κ := by
  rw [eq_div_iff hκ, mul_comm, mul_helmSinc]

/-- Fundamental solution piece `A cos(κ(x - x₀)) + B helmSinc κ (x - x₀)`. -/
noncomputable def helmPiece (κ : ℂ) (x₀ : ℝ) (A B : ℂ) (x : ℝ) : ℂ :=
  A * Complex.cos (κ * ((x : ℂ) - (x₀ : ℂ))) + B * helmSinc κ (x - x₀)

/-- Pointwise formula for `helmPiece`. -/
theorem helmPiece_apply (κ : ℂ) (x₀ : ℝ) (A B : ℂ) (x : ℝ) :
    helmPiece κ x₀ A B x =
      A * Complex.cos (κ * ((x : ℂ) - (x₀ : ℂ))) + B * helmSinc κ (x - x₀) := by rfl

private noncomputable def helmPieceDeriv (κ : ℂ) (x₀ : ℝ) (A B : ℂ) (x : ℝ) : ℂ :=
  -A * κ * Complex.sin (κ * ((x : ℂ) - (x₀ : ℂ))) + B * Complex.cos (κ * ((x : ℂ) - (x₀ : ℂ)))

/-- Value of `helmPiece` at the anchor point `x₀`. -/
theorem helmPiece_self (κ : ℂ) (x₀ : ℝ) (A B : ℂ) : helmPiece κ x₀ A B x₀ = A := by
  simp [helmPiece, helmSinc]

private theorem helmPieceDeriv_self (κ : ℂ) (x₀ : ℝ) (A B : ℂ) :
    helmPieceDeriv κ x₀ A B x₀ = B := by simp [helmPieceDeriv]

private theorem mul_helmPiece (c κ : ℂ) (x₀ : ℝ) (A B : ℂ) (x : ℝ) :
    c * helmPiece κ x₀ A B x = helmPiece κ x₀ (c * A) (c * B) x := by dsimp [helmPiece]; ring

private theorem mul_helmPieceDeriv (c κ : ℂ) (x₀ : ℝ) (A B : ℂ) (x : ℝ) :
    c * helmPieceDeriv κ x₀ A B x = helmPieceDeriv κ x₀ (c * A) (c * B) x := by
  dsimp [helmPieceDeriv]; ring

private theorem hasDerivAt_linear_mul (κ : ℂ) (x₀ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ κ * ((y : ℂ) - (x₀ : ℂ))) κ x := by
  simpa using ((hasDerivAt_id x).ofReal_comp.sub_const (x₀ : ℂ)).const_mul κ

private theorem hasDerivAt_sin_sub (κ : ℂ) (x₀ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.sin (κ * ((y : ℂ) - (x₀ : ℂ))))
      (κ * Complex.cos (κ * ((x : ℂ) - (x₀ : ℂ)))) x := by
  simpa [Function.comp_def] using
    (Complex.hasDerivAt_sin _).scomp x (hasDerivAt_linear_mul κ x₀ x)

private theorem hasDerivAt_cos_sub (κ : ℂ) (x₀ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.cos (κ * ((y : ℂ) - (x₀ : ℂ))))
      (κ * -Complex.sin (κ * ((x : ℂ) - (x₀ : ℂ)))) x := by
  simpa [Function.comp_def] using
    (Complex.hasDerivAt_cos _).scomp x (hasDerivAt_linear_mul κ x₀ x)

private theorem hasDerivAt_helmSinc_sub (κ : ℂ) (x₀ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ helmSinc κ (y - x₀)) (Complex.cos (κ * ((x : ℂ) - (x₀ : ℂ)))) x := by
  by_cases hκ : κ = 0
  · subst hκ
    simpa [show (fun y : ℝ ↦ helmSinc 0 (y - x₀)) = fun y : ℝ ↦ 1 * ((y : ℂ) - (x₀ : ℂ))
      by ext y; simp [helmSinc, cSinc_zero]] using hasDerivAt_linear_mul 1 x₀ x
  · rw [show (fun y : ℝ ↦ helmSinc κ (y - x₀)) = fun y : ℝ ↦ Complex.sin (κ * (↑y - ↑x₀)) / κ by
      ext y; rw [helmSinc_of_ne_zero hκ, Complex.ofReal_sub]]
    convert (hasDerivAt_sin_sub κ x₀ x).div_const κ using 1; field_simp [hκ]

private theorem hasDerivAt_helmPiece (κ : ℂ) (x₀ : ℝ) (A B : ℂ) (x : ℝ) :
    HasDerivAt (helmPiece κ x₀ A B) (helmPieceDeriv κ x₀ A B x) x :=
  (((hasDerivAt_cos_sub κ x₀ x).const_mul A).add
    ((hasDerivAt_helmSinc_sub κ x₀ x).const_mul B)).congr_deriv (by dsimp [helmPieceDeriv]; ring)

private theorem hasDerivAt_helmPieceDeriv (κ : ℂ) (x₀ : ℝ) (A B : ℂ) (x : ℝ) :
    HasDerivAt (helmPieceDeriv κ x₀ A B) (-κ ^ 2 * helmPiece κ x₀ A B x) x :=
  (((hasDerivAt_sin_sub κ x₀ x).const_mul (-A * κ)).add
    ((hasDerivAt_cos_sub κ x₀ x).const_mul B)).congr_deriv (by
      dsimp [helmPiece]; rw [← Complex.ofReal_sub]; linear_combination B * κ * mul_helmSinc κ _)

private theorem deriv_helmPiece (κ : ℂ) (x₀ : ℝ) (A B : ℂ) :
    deriv (helmPiece κ x₀ A B) = helmPieceDeriv κ x₀ A B :=
  funext fun x ↦ (hasDerivAt_helmPiece κ x₀ A B x).deriv

private theorem continuous_helmPiece (κ : ℂ) (x₀ : ℝ) (A B : ℂ) :
    Continuous (helmPiece κ x₀ A B) :=
  Differentiable.continuous fun x ↦ (hasDerivAt_helmPiece κ x₀ A B x).differentiableAt

private theorem continuous_helmPieceDeriv (κ : ℂ) (x₀ : ℝ) (A B : ℂ) :
    Continuous (helmPieceDeriv κ x₀ A B) :=
  Differentiable.continuous fun x ↦ (hasDerivAt_helmPieceDeriv κ x₀ A B x).differentiableAt

private theorem hasDerivAt_cexp_linear (μ : ℂ) (x₀ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (μ * ((y : ℂ) - (x₀ : ℂ))))
      (μ * Complex.exp (μ * ((x : ℂ) - (x₀ : ℂ)))) x := by
  simpa [Function.comp_def] using
    (Complex.hasDerivAt_exp _).scomp x (hasDerivAt_linear_mul μ x₀ x)

private theorem helmPiece_on_Icc_props {a b : ℝ} (hab : a < b) (κ A B : ℂ) {u : ℝ → ℂ}
    (heq : ∀ x ∈ Set.Icc a b, u x = helmPiece κ a A B x) :
    ContinuousWithinAt u (Set.Ici a) a ∧ ContinuousWithinAt u (Set.Iic b) b ∧
    (∀ x ∈ Set.Ioo a b, ContinuousAt u x ∧ DifferentiableAt ℝ u x ∧
      DifferentiableAt ℝ (deriv u) x ∧ deriv (deriv u) x + κ ^ 2 * u x = 0) ∧
    Tendsto (deriv u) (nhdsWithin a (Set.Ioi a)) (nhds B) ∧
    Tendsto (deriv u) (nhdsWithin b (Set.Iio b)) (nhds (helmPieceDeriv κ a A B b)) := by
  have hIoo x (hx : x ∈ Set.Ioo a b) : u =ᶠ[nhds x] helmPiece κ a A B :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ heq y ⟨hy.1.le, hy.2.le⟩
  refine ⟨(continuous_helmPiece κ a A B).continuousWithinAt.congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhdsGE hab) heq) (heq a ⟨le_rfl, hab.le⟩),
    (continuous_helmPiece κ a A B).continuousWithinAt.congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhdsLE hab) heq) (heq b ⟨hab.le, le_rfl⟩),
    fun x hx ↦ ?_, ?_, ?_⟩
  · have hloc := hIoo x hx; have hdu := hloc.deriv.trans (.of_eq (deriv_helmPiece κ a A B))
    refine ⟨(continuous_helmPiece κ a A B).continuousAt.congr hloc.symm,
      (hasDerivAt_helmPiece κ a A B x).differentiableAt.congr_of_eventuallyEq hloc,
      (hasDerivAt_helmPieceDeriv κ a A B x).differentiableAt.congr_of_eventuallyEq hdu, ?_⟩
    rw [hdu.deriv_eq, (hasDerivAt_helmPieceDeriv κ a A B x).deriv, heq x ⟨hx.1.le, hx.2.le⟩]
    ring
  · simpa [helmPieceDeriv_self] using (((continuous_helmPieceDeriv κ a A B).continuousAt
      (x := a)).tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_of_mem (Ioo_mem_nhdsGT hab) fun x hx ↦
        ((hIoo x hx).deriv_eq.trans (congrFun (deriv_helmPiece κ a A B) x)).symm)
  · exact (((continuous_helmPieceDeriv κ a A B).continuousAt (x := b)).tendsto.mono_left
      nhdsWithin_le_nhds).congr' (eventually_of_mem (Ioo_mem_nhdsLT hab) fun x hx ↦
        ((hIoo x hx).deriv_eq.trans (congrFun (deriv_helmPiece κ a A B) x)).symm)

private theorem cexp_halfline_props (x₀ : ℝ) (μ A : ℂ) {s o : Set ℝ} (hso : IsOpen o)
    (hos : o ⊆ s) (hx₀ : x₀ ∈ s) {u : ℝ → ℂ}
    (heq : ∀ x ∈ s, u x = A * Complex.exp (μ * ((x : ℂ) - (x₀ : ℂ)))) :
    ContinuousWithinAt u s x₀ ∧
    (∀ x ∈ o, ContinuousAt u x ∧ DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
      deriv (deriv u) x - μ ^ 2 * u x = 0 ∧ deriv u x = μ * u x) ∧
    Tendsto (deriv u) (nhdsWithin x₀ o) (nhds (μ * A)) := by
  let f (x : ℝ) : ℂ := A * Complex.exp (μ * ((x : ℂ) - (x₀ : ℂ)))
  have hf1 x : HasDerivAt f (μ * f x) x :=
    ((hasDerivAt_cexp_linear μ x₀ x).const_mul A).congr_deriv (by dsimp [f]; ring)
  have hf2 x : HasDerivAt (deriv f) (μ ^ 2 * f x) x := by
    rw [show deriv f = fun y ↦ μ * f y from funext fun y ↦ (hf1 y).deriv]
    exact ((hf1 x).const_mul μ).congr_deriv (by ring)
  have hf_cont : Continuous f := Differentiable.continuous fun x ↦ (hf1 x).differentiableAt
  have ho x (hx : x ∈ o) : u =ᶠ[nhds x] f :=
    eventually_of_mem (hso.mem_nhds hx) fun y hy ↦ heq y (hos hy)
  refine ⟨hf_cont.continuousWithinAt.congr heq (heq x₀ hx₀), fun x hx ↦ ?_, ?_⟩
  · have hloc := ho x hx; have hdu := hloc.deriv
    exact ⟨hf_cont.continuousAt.congr hloc.symm,
      (hf1 x).differentiableAt.congr_of_eventuallyEq hloc,
      (hf2 x).differentiableAt.congr_of_eventuallyEq hdu,
      by rw [hdu.deriv_eq, (hf2 x).deriv, heq x (hos hx)]; dsimp [f]; ring,
      by rw [hloc.deriv_eq, (hf1 x).deriv, heq x (hos hx)]⟩
  · simpa [f] using (((hf_cont.const_mul μ).continuousAt (x := x₀)).tendsto.mono_left
      nhdsWithin_le_nhds).congr' (eventually_of_mem self_mem_nhdsWithin fun x hx ↦
        ((ho x hx).deriv_eq.trans (hf1 x).deriv).symm)

private theorem eq_zero_of_hasDerivAt_mul {a b : ℝ} (hab : a < b) (μ : ℂ) {f : ℝ → ℂ}
    (hlim : Tendsto f (nhdsWithin a (Set.Ioi a)) (nhds 0))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (μ * f x) x) : ∀ x ∈ Set.Ioo a b, f x = 0 := by
  let g (x : ℝ) : ℂ := Complex.exp (-μ * ((x : ℂ) - (a : ℂ))) * f x
  have hg' x (hx : x ∈ Set.Ioo a b) : HasDerivAt g 0 x :=
    ((hasDerivAt_cexp_linear (-μ) a x).mul (hd x hx)).congr_deriv (by ring)
  have hexp : Tendsto (fun x : ℝ ↦ Complex.exp (-μ * (↑x - ↑a))) (nhdsWithin a (Set.Ioi a))
      (nhds 1) := by
    simpa using ((Differentiable.continuous fun x ↦
      (hasDerivAt_cexp_linear (-μ) a x).differentiableAt).continuousAt
        (x := a)).tendsto.mono_left nhdsWithin_le_nhds
  have hg_lim : Tendsto g (nhdsWithin a (Set.Ioi a)) (nhds 0) := by simpa [g] using hexp.mul hlim
  intro x hx
  have hconst y (hy : y ∈ Set.Ioo a b) : g y = g x :=
    IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
      (fun z hz ↦ (hg' z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hg' z hz).deriv) hy hx
  have : (nhdsWithin a (Set.Ioi a)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hg0 := (tendsto_nhds_unique
    (hg_lim.congr' (eventually_of_mem (Ioo_mem_nhdsGT hab) hconst)) tendsto_const_nhds).symm
  exact (mul_eq_zero.mp hg0).resolve_left (Complex.exp_ne_zero _)

private theorem helmholtz_unique_on_Icc {a b : ℝ} (hab : a < b) (κ : ℂ) {u : ℝ → ℂ} {dR : ℂ}
    (hcont : ContinuousOn u (Set.Icc a b))
    (hode : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
      deriv (deriv u) x + κ ^ 2 * u x = 0)
    (hdR : Tendsto (deriv u) (nhdsWithin a (Set.Ioi a)) (nhds dR)) :
    (∀ x ∈ Set.Icc a b, u x = helmPiece κ a (u a) dR x) ∧
    Tendsto (deriv u) (nhdsWithin b (Set.Iio b)) (nhds (helmPieceDeriv κ a (u a) dR b)) := by
  let v := helmPiece κ a (u a) dR; let w (x : ℝ) := u x - v x
  have hw_cont : ContinuousOn w (Set.Icc a b) :=
    hcont.sub (continuous_helmPiece κ a (u a) dR).continuousOn
  have hw_lim : Tendsto w (nhdsWithin a (Set.Ioi a)) (nhds 0) := by
    simpa [w, v, helmPiece_self] using
      (hw_cont a ⟨le_rfl, hab.le⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT hab))
  have hdw_has x (hx : x ∈ Set.Ioo a b) :=
    (hode x hx).1.hasDerivAt.sub (hasDerivAt_helmPiece κ a (u a) dR x)
  have hdw_eq x (hx : x ∈ Set.Ioo a b) : deriv w x = deriv u x - helmPieceDeriv κ a (u a) dR x :=
    (hdw_has x hx).deriv
  have hdw_lim : Tendsto (deriv w) (nhdsWithin a (Set.Ioi a)) (nhds 0) := by
    have hv' : Tendsto (helmPieceDeriv κ a (u a) dR) (nhdsWithin a (Set.Ioi a)) (nhds dR) := by
      simpa [helmPieceDeriv_self] using ((continuous_helmPieceDeriv κ a (u a) dR).continuousAt
        (x := a)).tendsto.mono_left nhdsWithin_le_nhds
    exact Tendsto.congr' (eventually_of_mem (Ioo_mem_nhdsGT hab) fun x hx ↦ (hdw_eq x hx).symm)
      (by simpa using hdR.sub hv')
  have hf1_zero := eq_zero_of_hasDerivAt_mul hab (-(Complex.I * κ))
    (by simpa using hdw_lim.sub (hw_lim.const_mul (Complex.I * κ))) fun x hx ↦ by
      obtain ⟨_, hddu, heq⟩ := hode x hx
      have hdw2 : HasDerivAt (deriv w) (-κ ^ 2 * w x) x :=
        ((hddu.hasDerivAt.sub (hasDerivAt_helmPieceDeriv κ a (u a) dR x)).congr_of_eventuallyEq
          (eventually_of_mem (isOpen_Ioo.mem_nhds hx) hdw_eq)).congr_deriv
          (by dsimp [w, v]; linear_combination heq)
      exact (hdw2.sub ((hdw_eq x hx ▸ hdw_has x hx).const_mul (Complex.I * κ))).congr_deriv
        (by linear_combination -w x * κ ^ 2 * Complex.I_sq)
  have hw_Ioo := eq_zero_of_hasDerivAt_mul hab (Complex.I * κ) hw_lim fun x hx ↦
    sub_eq_zero.mp (hf1_zero x hx) ▸ hdw_eq x hx ▸ hdw_has x hx
  have hu_eq x (hx : x ∈ Set.Icc a b) : u x = v x := sub_eq_zero.mp
    (Set.EqOn.of_subset_closure hw_Ioo hw_cont continuousOn_const Set.Ioo_subset_Icc_self
      (closure_Ioo hab.ne).symm.subset hx)
  exact ⟨hu_eq, (helmPiece_on_Icc_props hab κ (u a) dR hu_eq).2.2.2.2⟩

private theorem halfline_exp_unique (x₀ : ℝ) (μ : ℂ) {s o : Set ℝ} (hso : IsOpen o)
    (hpc : IsPreconnected o) (hos : o ⊆ s) (hx₀ : x₀ ∈ s) (heq_or : ∀ x ∈ s, x = x₀ ∨ x ∈ o)
    (hne : (nhdsWithin x₀ o).NeBot) {u : ℝ → ℂ} (hcont : Continuous u)
    (hdiff : ∀ x ∈ o, DifferentiableAt ℝ u x) (hrad : ∀ x ∈ o, deriv u x = μ * u x) :
    (∀ x ∈ s, u x = u x₀ * Complex.exp (μ * ((x : ℂ) - (x₀ : ℂ)))) ∧
    Tendsto (deriv u) (nhdsWithin x₀ o) (nhds (μ * u x₀)) := by
  let g (x : ℝ) : ℂ := Complex.exp (-μ * ((x : ℂ) - (x₀ : ℂ))) * u x
  have hg_deriv x (hx : x ∈ o) : HasDerivAt g 0 x :=
    ((hasDerivAt_cexp_linear (-μ) x₀ x).mul (hdiff x hx).hasDerivAt).congr_deriv
      (by rw [hrad x hx]; ring)
  have hg_const x (hx : x ∈ o) : g x = u x₀ := by
    have hconst y (hy : y ∈ o) : g y = g x := IsOpen.is_const_of_deriv_eq_zero hso hpc
      (fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hg_deriv z hz).deriv) hy hx
    have hg_cont : Continuous g := (Differentiable.continuous fun z ↦
      (hasDerivAt_cexp_linear (-μ) x₀ z).differentiableAt).mul hcont
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (hconst y hy).symm))
      (by simpa [g] using (hg_cont.continuousAt (x := x₀)).tendsto.mono_left nhdsWithin_le_nhds)
  have hu_eq x (hx : x ∈ s) : u x = u x₀ * Complex.exp (μ * ((x : ℂ) - (x₀ : ℂ))) := by
    rcases heq_or x hx with rfl | hxo; · simp
    rw [← hg_const x hxo]; dsimp [g]; rw [mul_comm _ (u x), mul_assoc, ← Complex.exp_add,
      show -μ * (↑x - ↑x₀) + μ * (↑x - ↑x₀) = 0 by ring, Complex.exp_zero, mul_one]
  exact ⟨hu_eq, (cexp_halfline_props x₀ μ (u x₀) hso hos hx₀ hu_eq).2.2⟩

/-! ## Interval Partition and Entire Shooting Reduction -/

/-- Left resonator index `p` adjacent to the `p`-th background gap. -/
abbrev gapL {N : ℕ} (p : Fin (N - 1)) : Fin N := ⟨p.1, by have := p.2; omega⟩

/-- Right resonator index `p + 1` adjacent to the `p`-th background gap. -/
abbrev gapR {N : ℕ} (p : Fin (N - 1)) : Fin N := ⟨p.1 + 1, by have := p.2; omega⟩

/-- Last index `N - 1` in `Fin N` when `0 < N`. -/
abbrev finLast {N : ℕ} (hN : 0 < N) : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩

private theorem le_finLast {N : ℕ} (hN : 0 < N) (i : Fin N) : i ≤ finLast hN :=
  show i.1 ≤ N - 1 from Nat.le_sub_one_of_lt i.2

/-- Monotonicity of left resonator endpoints along `Fin N`. -/
theorem xL_mono {N : ℕ} (c : ResonatorChain N) {i j : Fin N} (hij : i ≤ j) :
    c.xL i ≤ c.xL j := by
  rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
  exact (c.xL_lt_xR i).le.trans (c.xR_lt_xL_of_lt hlt).le

/-- Monotonicity of right resonator endpoints along `Fin N`. -/
theorem xR_mono {N : ℕ} (c : ResonatorChain N) {i j : Fin N} (hij : i ≤ j) :
    c.xR i ≤ c.xR j := by
  rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
  exact (c.xR_lt_xL_of_lt hlt).le.trans (c.xL_lt_xR j).le

private theorem resonator_Icc_unique {N : ℕ} (c : ResonatorChain N) {i j : Fin N} {x : ℝ}
    (hi : x ∈ Set.Icc (c.xL i) (c.xR i)) (hj : x ∈ Set.Icc (c.xL j) (c.xR j)) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · linarith [hi.2, hj.1, c.xR_lt_xL_of_lt hlt]
  · rfl
  · linarith [hj.2, hi.1, c.xR_lt_xL_of_lt hgt]

private theorem gap_Ioo_unique {N : ℕ} (c : ResonatorChain N) {p q : Fin (N - 1)} {x : ℝ}
    (hp : x ∈ Set.Ioo (c.xR (gapL p)) (c.xL (gapR p)))
    (hq : x ∈ Set.Ioo (c.xR (gapL q)) (c.xL (gapR q))) : p = q := by
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · linarith [hp.2, hq.1, c.xL_lt_xR (gapL q),
      xL_mono c (show gapR p ≤ gapL q by change p.1 + 1 ≤ q.1; have : p.1 < q.1 := hlt; omega)]
  · rfl
  · linarith [hq.2, hp.1, c.xL_lt_xR (gapL p),
      xL_mono c (show gapR q ≤ gapL p by change q.1 + 1 ≤ p.1; have : q.1 < p.1 := hgt; omega)]

private theorem mem_exteriorSet_of_lt_xL_zero {N : ℕ} (c : ResonatorChain N) (hN : 0 < N)
    {x : ℝ} (hx : x < c.xL ⟨0, hN⟩) : x ∈ c.exteriorSet := by
  rw [ResonatorChain.exteriorSet_def, Set.mem_compl_iff, Set.mem_iUnion]
  rintro ⟨i, hi⟩; linarith [hi.1, xL_mono c (show (⟨0, hN⟩ : Fin N) ≤ i from Nat.zero_le _)]

private theorem mem_exteriorSet_of_xR_last_lt {N : ℕ} (c : ResonatorChain N) (hN : 0 < N)
    {x : ℝ} (hx : c.xR (finLast hN) < x) : x ∈ c.exteriorSet := by
  rw [ResonatorChain.exteriorSet_def, Set.mem_compl_iff, Set.mem_iUnion]
  rintro ⟨i, hi⟩; linarith [hi.2, xR_mono c (le_finLast hN i)]

private theorem mem_exteriorSet_of_mem_gap {N : ℕ} (c : ResonatorChain N) (p : Fin (N - 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (c.xR (gapL p)) (c.xL (gapR p))) : x ∈ c.exteriorSet := by
  rw [ResonatorChain.exteriorSet_def, Set.mem_compl_iff, Set.mem_iUnion]; rintro ⟨i, hi⟩
  by_cases hip : i.1 ≤ p.1
  · linarith [hi.2, hx.1, xR_mono c (show i ≤ gapL p from hip)]
  · linarith [hi.1, hx.2, xL_mono c (show gapR p ≤ i by change p.1 + 1 ≤ i.1; omega)]

/-- Partition of `ℝ` into left exterior, closed resonators, open gaps, and right exterior. -/
theorem chain_point_trichotomy {N : ℕ} (c : ResonatorChain N) (hN : 0 < N) (x : ℝ) :
    x < c.xL ⟨0, hN⟩ ∨ (∃ i : Fin N, x ∈ Set.Icc (c.xL i) (c.xR i)) ∨
    (∃ p : Fin (N - 1), x ∈ Set.Ioo (c.xR (gapL p)) (c.xL (gapR p))) ∨
    c.xR (finLast hN) < x := by
  classical
  by_cases hL : x < c.xL ⟨0, hN⟩; · exact Or.inl hL
  by_cases hR : c.xR (finLast hN) < x; · exact Or.inr (Or.inr (Or.inr hR))
  by_cases hres : ∃ i : Fin N, x ∈ Set.Icc (c.xL i) (c.xR i); · exact Or.inr (Or.inl hres)
  push Not at hL hR hres
  let S := Finset.univ.filter fun i : Fin N ↦ c.xL i ≤ x
  have hS_ne : S.Nonempty := ⟨⟨0, hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩
  let imax := S.max' hS_ne
  have himax_gt : c.xR imax < x :=
    lt_of_not_ge fun hle ↦ hres imax ⟨(Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2, hle⟩
  have himax_lt : imax.1 < N - 1 := by
    by_contra hge
    rw [show imax = finLast hN from Fin.ext (by dsimp; have := imax.2; omega)] at himax_gt
    linarith
  have hinext_gt : x < c.xL ⟨imax.1 + 1, by omega⟩ := by
    by_contra hle; push Not at hle
    have hmax := Finset.le_max' S ⟨imax.1 + 1, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    change imax.1 + 1 ≤ imax.1 at hmax; omega
  exact Or.inr (Or.inr (Or.inl ⟨⟨imax.1, himax_lt⟩, ⟨himax_gt, hinext_gt⟩⟩))

/-- Scaled wavenumber `σ * z / v`. -/
noncomputable def shootKappa (v : ℝ) (σ z : ℂ) : ℂ := σ * z / (v : ℂ)

/-- Pointwise formula for `shootKappa`. -/
theorem shootKappa_apply (v : ℝ) (σ z : ℂ) : shootKappa v σ z = σ * z / (v : ℂ) := by rfl

/-- Value at the right endpoint of a resonator propagated from `(α, β)` at its left endpoint. -/
noncomputable def shootResUR {N : ℕ} (c : ResonatorChain N) (vB : ℝ) (σ z α β : ℂ) : ℂ :=
  α * Complex.cos (shootKappa vB σ z * (c.ell : ℂ)) +
    σ ^ 2 * β * helmSinc (shootKappa vB σ z) c.ell

/-- Pointwise formula for `shootResUR`. -/
theorem shootResUR_apply {N : ℕ} (c : ResonatorChain N) (vB : ℝ) (σ z α β : ℂ) :
    shootResUR c vB σ z α β = α * Complex.cos (shootKappa vB σ z * (c.ell : ℂ)) +
      σ ^ 2 * β * helmSinc (shootKappa vB σ z) c.ell := by rfl

/-- Exterior right-hand flux parameter propagated across a single resonator. -/
noncomputable def shootResDR {N : ℕ} (c : ResonatorChain N) (vB : ℝ) (σ z α β : ℂ) : ℂ :=
  -α * (z / (vB : ℂ)) ^ 2 * helmSinc (shootKappa vB σ z) c.ell +
    β * Complex.cos (shootKappa vB σ z * (c.ell : ℂ))

/-- Pointwise formula for `shootResDR`. -/
theorem shootResDR_apply {N : ℕ} (c : ResonatorChain N) (vB : ℝ) (σ z α β : ℂ) :
    shootResDR c vB σ z α β = -α * (z / (vB : ℂ)) ^ 2 * helmSinc (shootKappa vB σ z) c.ell +
      β * Complex.cos (shootKappa vB σ z * (c.ell : ℂ)) := by rfl

/-- Propagation step `(uR, dR) ↦ (uL', dL')` across a background gap of length `s`. -/
noncomputable def shootGapStep (v s : ℝ) (σ z uR dR : ℂ) : ℂ × ℂ :=
  (uR * Complex.cos (shootKappa v σ z * (s : ℂ)) + dR * helmSinc (shootKappa v σ z) s,
   -uR * (shootKappa v σ z) ^ 2 * helmSinc (shootKappa v σ z) s +
     dR * Complex.cos (shootKappa v σ z * (s : ℂ)))

/-- Pointwise formula for `shootGapStep`. -/
theorem shootGapStep_apply (v s : ℝ) (σ z uR dR : ℂ) :
    shootGapStep v s σ z uR dR =
      (uR * Complex.cos (shootKappa v σ z * (s : ℂ)) + dR * helmSinc (shootKappa v σ z) s,
       -uR * (shootKappa v σ z) ^ 2 * helmSinc (shootKappa v σ z) s +
         dR * Complex.cos (shootKappa v σ z * (s : ℂ))) := by rfl

/-- Shooting state `(u(x_k^L), u'|_L(x_k^L))` at the left endpoint of the `k`-th resonator. -/
noncomputable def shootAB {N : ℕ} (c : ResonatorChain N) (v vB : ℝ) (σ z : ℂ) : ℕ → ℂ × ℂ
  | 0 => (1, -(Complex.I * shootKappa v σ z))
  | k + 1 =>
      let ab := shootAB c v vB σ z k
      let s := if hk : k < N - 1 then c.spacing ⟨k, hk⟩ else 0
      shootGapStep v s σ z (shootResUR c vB σ z ab.1 ab.2) (shootResDR c vB σ z ab.1 ab.2)

/-- Base step of `shootAB`. -/
theorem shootAB_zero {N : ℕ} (c : ResonatorChain N) (v vB : ℝ) (σ z : ℂ) :
    shootAB c v vB σ z 0 = (1, -(Complex.I * shootKappa v σ z)) := by rfl

/-- Inductive step of `shootAB`. -/
theorem shootAB_succ {N : ℕ} (c : ResonatorChain N) (v vB : ℝ) (σ z : ℂ) (k : ℕ) :
    shootAB c v vB σ z (k + 1) =
      let ab := shootAB c v vB σ z k
      let s := if hk : k < N - 1 then c.spacing ⟨k, hk⟩ else 0
      shootGapStep v s σ z (shootResUR c vB σ z ab.1 ab.2) (shootResDR c vB σ z ab.1 ab.2) := by
  rfl

/-- Right-hand outgoing radiation mismatch of the normalized shooting solution. -/
noncomputable def shootResidual {N : ℕ} (c : ResonatorChain N) (v vB : ℝ) (σ z : ℂ) : ℂ :=
  let ab := shootAB c v vB σ z (N - 1)
  shootResDR c vB σ z ab.1 ab.2 - Complex.I * shootKappa v σ z * shootResUR c vB σ z ab.1 ab.2

/-- Definition formula for `shootResidual`. -/
theorem shootResidual_def {N : ℕ} (c : ResonatorChain N) (v vB : ℝ) (σ z : ℂ) :
    shootResidual c v vB σ z =
      let ab := shootAB c v vB σ z (N - 1)
      shootResDR c vB σ z ab.1 ab.2 -
        Complex.I * shootKappa v σ z * shootResUR c vB σ z ab.1 ab.2 := by rfl

private theorem contDiff_helmSinc_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : WithTop ℕ∞} {f : E → ℂ} (hf : ContDiff ℂ n f) (t : ℝ) :
    ContDiff ℂ n (fun p : E ↦ helmSinc (f p) t) :=
  contDiff_const.mul (contDiff_cSinc.comp (hf.mul contDiff_const))

private theorem contDiff_shootRes_pair {N : ℕ} (c : ResonatorChain N) (vB : ℝ) {n : WithTop ℕ∞}
    {f : ℂ × ℂ → ℂ × ℂ} (hf : ContDiff ℂ n f) :
    ContDiff ℂ n (fun p : ℂ × ℂ ↦ shootResUR c vB p.1 p.2 (f p).1 (f p).2) ∧
    ContDiff ℂ n (fun p : ℂ × ℂ ↦ shootResDR c vB p.1 p.2 (f p).1 (f p).2) := by
  have hκB : ContDiff ℂ n (fun p : ℂ × ℂ ↦ shootKappa vB p.1 p.2) :=
    (contDiff_fst.mul contDiff_snd).div_const (vB : ℂ)
  have hcosB := Complex.contDiff_cos.comp (hκB.mul (contDiff_const (c := (c.ell : ℂ))))
  have hsincB := contDiff_helmSinc_comp hκB c.ell
  have hα := contDiff_fst.comp hf; have hβ := contDiff_snd.comp hf
  exact ⟨(hα.mul hcosB).add (((contDiff_fst.pow 2).mul hβ).mul hsincB),
    ((hα.neg.mul ((contDiff_snd.div_const (vB : ℂ)).pow 2)).mul hsincB).add (hβ.mul hcosB)⟩

/-- Smoothness of `(σ, z) ↦ shootAB c v vB σ z k` on `ℂ × ℂ`. -/
theorem contDiff_shootAB {N : ℕ} (c : ResonatorChain N) (v vB : ℝ) {n : WithTop ℕ∞} (k : ℕ) :
    ContDiff ℂ n (fun p : ℂ × ℂ ↦ shootAB c v vB p.1 p.2 k) := by
  have hκ : ContDiff ℂ n (fun p : ℂ × ℂ ↦ shootKappa v p.1 p.2) :=
    (contDiff_fst.mul contDiff_snd).div_const (v : ℂ)
  induction k with
  | zero => exact contDiff_const.prodMk (contDiff_const.mul hκ).neg
  | succ k ih =>
    let s := if hk : k < N - 1 then c.spacing ⟨k, hk⟩ else 0
    obtain ⟨huR, hdR⟩ := contDiff_shootRes_pair c vB ih
    have hcosG := Complex.contDiff_cos.comp (hκ.mul (contDiff_const (c := (s : ℂ))))
    have hsincG := contDiff_helmSinc_comp hκ s
    exact ((huR.mul hcosG).add (hdR.mul hsincG)).prodMk
      (((huR.neg.mul (hκ.pow 2)).mul hsincG).add (hdR.mul hcosG))

/-- Smoothness of `(σ, z) ↦ shootResidual c v vB σ z` on `ℂ × ℂ`. -/
theorem contDiff_shootResidual {N : ℕ} (c : ResonatorChain N) (v vB : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℂ n (fun p : ℂ × ℂ ↦ shootResidual c v vB p.1 p.2) := by
  obtain ⟨huR, hdR⟩ := contDiff_shootRes_pair c vB (contDiff_shootAB c v vB (n := n) (N - 1))
  exact hdR.sub ((contDiff_const.mul ((contDiff_fst.mul contDiff_snd).div_const (v : ℂ))).mul huR)

private theorem helmPiece_resonator_right {N : ℕ} (c : ResonatorChain N) (vB : ℝ)
    (σ z α β : ℂ) (i : Fin N) :
    helmPiece (shootKappa vB σ z) (c.xL i) α (σ ^ 2 * β) (c.xR i) = shootResUR c vB σ z α β := by
  simp only [helmPiece, shootResUR, ← Complex.ofReal_sub, c.xR_sub_xL]

private theorem helmPieceDeriv_resonator_right {N : ℕ} (c : ResonatorChain N) (vB : ℝ)
    (σ z α β : ℂ) (i : Fin N) :
    helmPieceDeriv (shootKappa vB σ z) (c.xL i) α (σ ^ 2 * β) (c.xR i) =
      σ ^ 2 * shootResDR c vB σ z α β := by
  simp only [helmPieceDeriv, shootResDR, ← Complex.ofReal_sub, c.xR_sub_xL]
  rw [← mul_helmSinc (shootKappa vB σ z) c.ell]; dsimp only [shootKappa]; ring

private theorem helmPiece_gap_right {N : ℕ} (c : ResonatorChain N) (v : ℝ) (σ z uR dR : ℂ)
    (p : Fin (N - 1)) :
    helmPiece (shootKappa v σ z) (c.xR ⟨p.1, by have := p.2; omega⟩) uR dR
      (c.xL ⟨p.1 + 1, by have := p.2; omega⟩) = (shootGapStep v (c.spacing p) σ z uR dR).1 := by
  simp only [helmPiece, shootGapStep, ← Complex.ofReal_sub, c.xL_succ_sub_xR]

private theorem helmPieceDeriv_gap_right {N : ℕ} (c : ResonatorChain N) (v : ℝ) (σ z uR dR : ℂ)
    (p : Fin (N - 1)) :
    helmPieceDeriv (shootKappa v σ z) (c.xR ⟨p.1, by have := p.2; omega⟩) uR dR
      (c.xL ⟨p.1 + 1, by have := p.2; omega⟩) = (shootGapStep v (c.spacing p) σ z uR dR).2 := by
  simp only [helmPieceDeriv, shootGapStep, ← Complex.ofReal_sub, c.xL_succ_sub_xR]
  rw [← mul_helmSinc (shootKappa v σ z) (c.spacing p)]; ring

/-- Normalized shooting solution `shootMode` across the exterior half-lines, resonators, and
background gaps, normalized to `1` at `c.xL ⟨0, hN⟩`. -/
noncomputable def shootMode {N : ℕ} (c : ResonatorChain N) (hN : 0 < N) (v vB : ℝ)
    (σ z : ℂ) (x : ℝ) : ℂ :=
  let κ := shootKappa v σ z; let κB := shootKappa vB σ z
  if x < c.xL ⟨0, hN⟩ then Complex.exp (-(Complex.I * κ) * ((x : ℂ) - (c.xL ⟨0, hN⟩ : ℂ)))
  else @dite _ (∃ i : Fin N, x ∈ Set.Icc (c.xL i) (c.xR i)) (Classical.propDecidable _)
    (fun hres ↦
      let i := hres.choose; let ab := shootAB c v vB σ z i.1
      helmPiece κB (c.xL i) ab.1 (σ ^ 2 * ab.2) x)
    (fun _ ↦ @dite _ (∃ p : Fin (N - 1), x ∈ Set.Ioo (c.xR (gapL p)) (c.xL (gapR p)))
      (Classical.propDecidable _)
      (fun hgap ↦
        let p := hgap.choose; let ab := shootAB c v vB σ z p.1
        helmPiece κ (c.xR (gapL p))
          (shootResUR c vB σ z ab.1 ab.2) (shootResDR c vB σ z ab.1 ab.2) x)
      (fun _ ↦
        let ab := shootAB c v vB σ z (N - 1)
        shootResUR c vB σ z ab.1 ab.2 *
          Complex.exp (Complex.I * κ * ((x : ℂ) - (c.xR (finLast hN) : ℂ)))))

/-- Evaluation of `shootMode` on the closed `i`-th resonator interval. -/
theorem shootMode_of_mem_resonator_Icc {N : ℕ} (c : ResonatorChain N) (hN : 0 < N)
    (v vB : ℝ) (σ z : ℂ) (i : Fin N) {x : ℝ} (hx : x ∈ Set.Icc (c.xL i) (c.xR i)) :
    shootMode c hN v vB σ z x = helmPiece (shootKappa vB σ z) (c.xL i)
      (shootAB c v vB σ z i.1).1 (σ ^ 2 * (shootAB c v vB σ z i.1).2) x := by
  classical
  have hnotL : ¬ x < c.xL ⟨0, hN⟩ := not_lt.mpr ((xL_mono c (Nat.zero_le _)).trans hx.1)
  have hRes : ∃ j : Fin N, x ∈ Set.Icc (c.xL j) (c.xR j) := ⟨i, hx⟩
  simp only [shootMode, hnotL, hRes, ↓reduceIte, ↓reduceDIte]
  rw [resonator_Icc_unique c hRes.choose_spec hx]

/-- Evaluation of `shootMode` on the left exterior half-line `(-∞, x_1^L]`. -/
theorem shootMode_of_le_xL_zero {N : ℕ} (c : ResonatorChain N) (hN : 0 < N)
    (v vB : ℝ) (σ z : ℂ) {x : ℝ} (hx : x ≤ c.xL ⟨0, hN⟩) :
    shootMode c hN v vB σ z x =
      Complex.exp (-(Complex.I * shootKappa v σ z) * ((x : ℂ) - (c.xL ⟨0, hN⟩ : ℂ))) := by
  classical
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [shootMode_of_mem_resonator_Icc c hN v vB σ z ⟨0, hN⟩ ⟨le_rfl, (c.xL_lt_xR _).le⟩,
      helmPiece_self]; simp [shootAB]
  · dsimp only [shootMode]; split_ifs with h1; · rfl
    exact (h1 hlt).elim

/-- Evaluation of `shootMode` on the closed `p`-th background gap interval. -/
theorem shootMode_of_mem_gap_Icc {N : ℕ} (c : ResonatorChain N) (hN : 0 < N)
    (v vB : ℝ) (σ z : ℂ) (p : Fin (N - 1)) {x : ℝ}
    (hx : x ∈ Set.Icc (c.xR (gapL p)) (c.xL (gapR p))) :
    shootMode c hN v vB σ z x = helmPiece (shootKappa v σ z) (c.xR (gapL p))
      (shootResUR c vB σ z (shootAB c v vB σ z p.1).1 (shootAB c v vB σ z p.1).2)
      (shootResDR c vB σ z (shootAB c v vB σ z p.1).1 (shootAB c v vB σ z p.1).2) x := by
  classical
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · rw [shootMode_of_mem_resonator_Icc c hN v vB σ z (gapL p) ⟨(c.xL_lt_xR _).le, le_rfl⟩,
      helmPiece_self, helmPiece_resonator_right]
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [shootMode_of_mem_resonator_Icc c hN v vB σ z (gapR p) ⟨le_rfl, (c.xL_lt_xR _).le⟩,
        helmPiece_self, helmPiece_gap_right]; simp [shootAB, p.2]
    · have hIoo : x ∈ Set.Ioo (c.xR (gapL p)) (c.xL (gapR p)) := ⟨hgt, hlt⟩
      have hext := mem_exteriorSet_of_mem_gap c p hIoo
      have hnotL : ¬ x < c.xL ⟨0, hN⟩ :=
        not_lt.mpr (((xL_mono c (Nat.zero_le _)).trans (c.xL_lt_xR (gapL p)).le).trans hgt.le)
      have hnotRes : ¬ ∃ i : Fin N, x ∈ Set.Icc (c.xL i) (c.xR i) := by
        rwa [ResonatorChain.exteriorSet_def, Set.mem_compl_iff, Set.mem_iUnion] at hext
      have hGap : ∃ q : Fin (N - 1), x ∈ Set.Ioo (c.xR (gapL q)) (c.xL (gapR q)) := ⟨p, hIoo⟩
      simp only [shootMode, hnotL, hnotRes, hGap, ↓reduceIte, ↓reduceDIte,
        gap_Ioo_unique c hGap.choose_spec hIoo]

/-- Evaluation of `shootMode` on the right exterior half-line `[x_N^R, ∞)`. -/
theorem shootMode_of_xR_last_le {N : ℕ} (c : ResonatorChain N) (hN : 0 < N)
    (v vB : ℝ) (σ z : ℂ) {x : ℝ} (hx : c.xR (finLast hN) ≤ x) :
    shootMode c hN v vB σ z x =
      shootResUR c vB σ z (shootAB c v vB σ z (N - 1)).1 (shootAB c v vB σ z (N - 1)).2 *
        Complex.exp (Complex.I * shootKappa v σ z * ((x : ℂ) - (c.xR (finLast hN) : ℂ))) := by
  classical
  rcases eq_or_lt_of_le hx with rfl | hgt
  · rw [shootMode_of_mem_resonator_Icc c hN v vB σ z (finLast hN) ⟨(c.xL_lt_xR _).le, le_rfl⟩,
      helmPiece_resonator_right]; simp [finLast]
  · have hext := mem_exteriorSet_of_xR_last_lt c hN hgt
    have hnotL : ¬ x < c.xL ⟨0, hN⟩ :=
      not_lt.mpr (((xL_mono c (Nat.zero_le _)).trans (c.xL_lt_xR (finLast hN)).le).trans hgt.le)
    have hnotRes : ¬ ∃ i : Fin N, x ∈ Set.Icc (c.xL i) (c.xR i) := by
      rwa [ResonatorChain.exteriorSet_def, Set.mem_compl_iff, Set.mem_iUnion] at hext
    have hnotGap : ¬ ∃ p : Fin (N - 1), x ∈ Set.Ioo (c.xR (gapL p)) (c.xL (gapR p)) := by
      rintro ⟨p, hp⟩; linarith [hp.2, hgt, c.xL_lt_xR (finLast hN),
        xL_mono c (show gapR p ≤ finLast hN by change p.1 + 1 ≤ N - 1; have := p.2; omega)]
    simp only [shootMode, hnotL, hnotRes, hnotGap, ↓reduceIte, ↓reduceDIte]

/-- Any scalar multiple `A * shootMode` solves the coupled 1D Helmholtz system when the shooting
residual vanishes. -/
theorem isHelmholtzSolution_smul_shootMode_of_residual_eq_zero {N : ℕ}
    (c : ResonatorChain N) (hN : 0 < N) (v vB : ℝ) (σ z A : ℂ)
    (hδ : (σ ^ 2).im = 0) (hres_eq : A * σ ^ 2 * shootResidual c v vB σ z = 0) :
    IsHelmholtzSolution c v vB (σ ^ 2).re (σ * z) (fun x ↦ A * shootMode c hN v vB σ z x) := by
  rw [isHelmholtzSolution_iff]
  have hδ_cast : ((σ ^ 2).re : ℂ) = σ ^ 2 := by apply Complex.ext <;> simp [hδ]
  let u (x : ℝ) : ℂ := A * shootMode c hN v vB σ z x
  let κ := shootKappa v σ z; let κB := shootKappa vB σ z
  have hLeft := cexp_halfline_props (c.xL ⟨0, hN⟩) (-(Complex.I * κ)) A
    isOpen_Iio Set.Iio_subset_Iic_self le_rfl (u := u) fun x hx ↦ by
      dsimp [u]; rw [shootMode_of_le_xL_zero c hN v vB σ z hx]
  have hRight := cexp_halfline_props (c.xR (finLast hN)) (Complex.I * κ)
    (A * shootResUR c vB σ z (shootAB c v vB σ z (N - 1)).1 (shootAB c v vB σ z (N - 1)).2)
    isOpen_Ioi Set.Ioi_subset_Ici_self le_rfl (u := u) fun x hx ↦ by
      dsimp [u, κ]; rw [shootMode_of_xR_last_le c hN v vB σ z hx]; ring
  have hRes (i : Fin N) := helmPiece_on_Icc_props (c.xL_lt_xR i) κB
    (A * (shootAB c v vB σ z i.1).1) (A * (σ ^ 2 * (shootAB c v vB σ z i.1).2))
    (u := u) fun x hx ↦ by
      dsimp [u]; rw [shootMode_of_mem_resonator_Icc c hN v vB σ z i hx, mul_helmPiece]
  have hGap (p : Fin (N - 1)) := helmPiece_on_Icc_props (c.xR_lt_xL_succ p) κ
    (A * shootResUR c vB σ z (shootAB c v vB σ z p.1).1 (shootAB c v vB σ z p.1).2)
    (A * shootResDR c vB σ z (shootAB c v vB σ z p.1).1 (shootAB c v vB σ z p.1).2)
    (u := u) fun x hx ↦ by
      dsimp [u]; rw [shootMode_of_mem_gap_Icc c hN v vB σ z p hx, mul_helmPiece]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rcases chain_point_trichotomy c hN x with hL | ⟨i, hi⟩ | ⟨p, hp⟩ | hR
    · obtain ⟨_, hdu, hddu, heq, _⟩ := hLeft.2.1 x hL; dsimp [κ, shootKappa] at heq
      exact ⟨hdu, hddu, by linear_combination heq + (σ * z / (v : ℂ)) ^ 2 * u x * Complex.I_sq⟩
    · rw [ResonatorChain.exteriorSet_def, Set.mem_compl_iff, Set.mem_iUnion] at hx
      exact (hx ⟨i, hi⟩).elim
    · exact ((hGap p).2.2.1 x hp).2
    · obtain ⟨_, hdu, hddu, heq, _⟩ := hRight.2.1 x hR; dsimp [κ, shootKappa] at heq
      exact ⟨hdu, hddu, by linear_combination heq + (σ * z / (v : ℂ)) ^ 2 * u x * Complex.I_sq⟩
  · intro x hx; rw [ResonatorChain.resonatorSet_def, Set.mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx; exact ((hRes i).2.2.1 x hi).2
  · rw [continuous_iff_continuousAt]; intro x
    rcases chain_point_trichotomy c hN x with hL | ⟨i, hi⟩ | ⟨p, hp⟩ | hR
    · exact (hLeft.2.1 x hL).1
    · rcases eq_or_lt_of_le hi.1 with rfl | hgt
      · rw [continuousAt_iff_continuous_left_right]; refine ⟨?_, (hRes i).1⟩
        by_cases hi0 : i.1 = 0
        · rw [show i = ⟨0, hN⟩ from Fin.ext hi0]; exact hLeft.1
        · let p : Fin (N - 1) := ⟨i.1 - 1, by have := i.2; omega⟩
          simpa [show gapR p = i from Fin.ext (by dsimp [p]; omega)] using (hGap p).2.1
      · rcases eq_or_lt_of_le hi.2 with rfl | hlt
        · rw [continuousAt_iff_continuous_left_right]; refine ⟨(hRes i).2.1, ?_⟩
          by_cases hiL : i.1 < N - 1; · exact (hGap ⟨i.1, hiL⟩).1
          rw [show i = finLast hN from Fin.ext (by dsimp [finLast]; have := i.2; omega)]
          exact hRight.1
        · exact ((hRes i).2.2.1 x ⟨hgt, hlt⟩).1
    · exact ((hGap p).2.2.1 x hp).1
    · exact (hRight.2.1 x hR).1
  · intro i; let ab := shootAB c v vB σ z i.1
    refine ⟨A * ab.2, A * (σ ^ 2 * ab.2), ?_, (hRes i).2.2.2.1, by rw [hδ_cast]; ring⟩
    by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, hN⟩ from Fin.ext hi0,
        ← show -(Complex.I * κ) * A = A * ab.2 by simp [ab, hi0, shootAB, κ]; ring]
      exact hLeft.2.2
    · let p : Fin (N - 1) := ⟨i.1 - 1, by have := i.2; omega⟩
      have hlim := (hGap p).2.2.2.2
      rw [← mul_helmPieceDeriv, helmPieceDeriv_gap_right,
        congrArg c.xL (show gapR p = i from Fin.ext (by dsimp [p]; omega))] at hlim
      have hi_eq : i.1 = p.1 + 1 := by dsimp [p]; omega
      rwa [show (shootGapStep v (c.spacing p) σ z
        (shootResUR c vB σ z (shootAB c v vB σ z p.1).1 (shootAB c v vB σ z p.1).2)
        (shootResDR c vB σ z (shootAB c v vB σ z p.1).1 (shootAB c v vB σ z p.1).2)).2 = ab.2 by
          simp [ab, hi_eq, shootAB, p.2]] at hlim
  · intro i; let ab := shootAB c v vB σ z i.1; have hdL := (hRes i).2.2.2.2
    rw [← mul_helmPieceDeriv, helmPieceDeriv_resonator_right] at hdL
    by_cases hiL : i.1 < N - 1
    · exact ⟨_, _, hdL, (hGap ⟨i.1, hiL⟩).2.2.2.1, by rw [hδ_cast]; ring⟩
    · have hi_eq : i = finLast hN := Fin.ext (by dsimp [finLast]; have := i.2; omega)
      refine ⟨_, _, hdL, hi_eq ▸ hRight.2.2, ?_⟩
      rw [hδ_cast, show i.1 = N - 1 by have := i.2; omega]
      dsimp [shootResidual] at hres_eq; linear_combination -hres_eq
  · intro hN'
    exact ⟨fun x hx ↦ by rw [(hLeft.2.1 x hx).2.2.2.2]; dsimp [κ, shootKappa]; ring,
      fun x hx ↦ by rw [(hRight.2.1 x hx).2.2.2.2]; dsimp [κ, shootKappa]; ring⟩

/-- Every classical solution of `IsHelmholtzSolution` at `δ > 0` equals
`u (c.xL ⟨0, hN⟩) * shootMode` and satisfies the vanishing-residual condition. -/
theorem eq_shootMode_of_isHelmholtzSolution {N : ℕ} (c : ResonatorChain N) (hN : 0 < N)
    {v vB δ : ℝ} (hδ : 0 < δ) (ω : ℂ) {u : ℝ → ℂ} (hu : IsHelmholtzSolution c v vB δ ω u) :
    let σ : ℂ := (Real.sqrt δ : ℂ); let z : ℂ := ω / σ
    (∀ x : ℝ, u x = u (c.xL ⟨0, hN⟩) * shootMode c hN v vB σ z x) ∧
    u (c.xL ⟨0, hN⟩) * shootResidual c v vB σ z = 0 := by
  dsimp only; rw [isHelmholtzSolution_iff] at hu
  let σ : ℂ := (Real.sqrt δ : ℂ); let z : ℂ := ω / σ
  have hσ_ne : σ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hδ).ne'
  have hσ2 : σ ^ 2 = (δ : ℂ) := by dsimp [σ]; rw [← Complex.ofReal_pow, Real.sq_sqrt hδ.le]
  have hσz : σ * z = ω := mul_div_cancel₀ ω hσ_ne
  obtain ⟨hext, hres, hcont, htrL, htrR, hrad⟩ := hu; obtain ⟨hradL, hradR⟩ := hrad hN
  let A := u (c.xL ⟨0, hN⟩); let κ := shootKappa v σ z; let κB := shootKappa vB σ z
  have hκ_eq : κ = ω / (v : ℂ) := by dsimp [κ, shootKappa]; rw [hσz]
  have hκB_eq : κB = ω / (vB : ℂ) := by dsimp [κB, shootKappa]; rw [hσz]
  have hleft := halfline_exp_unique (c.xL ⟨0, hN⟩) (-(Complex.I * κ))
    isOpen_Iio isPreconnected_Iio Set.Iio_subset_Iic_self le_rfl
    (fun _ hx ↦ eq_or_lt_of_le hx) (nhdsWithin_Iio_neBot le_rfl) hcont
    (fun x hx ↦ (hext x (mem_exteriorSet_of_lt_xL_zero c hN hx)).1)
    (fun x hx ↦ by have h := hradL x hx; rw [← hκ_eq] at h; linear_combination -h)
  have hres_step (i : Fin N) (huL : u (c.xL i) = A * (shootAB c v vB σ z i.1).1)
      (hdL : Tendsto (deriv u) (nhdsWithin (c.xL i) (Set.Iio (c.xL i)))
        (nhds (A * (shootAB c v vB σ z i.1).2))) :
      let ab := shootAB c v vB σ z i.1
      u (c.xR i) = A * shootResUR c vB σ z ab.1 ab.2 ∧
      Tendsto (deriv u) (nhdsWithin (c.xR i) (Set.Iio (c.xR i)))
        (nhds (A * (σ ^ 2 * shootResDR c vB σ z ab.1 ab.2))) ∧
      (∀ x ∈ Set.Icc (c.xL i) (c.xR i), u x = A * shootMode c hN v vB σ z x) := by
    dsimp only; obtain ⟨dLi, dRi, hdLi_lim, hdRi_lim, hjumpi⟩ := htrL i
    have : (nhdsWithin (c.xL i) (Set.Iio (c.xL i))).NeBot := nhdsWithin_Iio_neBot le_rfl
    rw [← hσ2, tendsto_nhds_unique hdLi_lim hdL] at hjumpi
    rw [show dRi = A * (σ ^ 2 * (shootAB c v vB σ z i.1).2) by linear_combination hjumpi]
      at hdRi_lim
    have hresi := helmholtz_unique_on_Icc (c.xL_lt_xR i) κB hcont.continuousOn
      (fun x hx ↦ by
        rw [hκB_eq]; exact hres x (c.resonatorSet_def ▸ Set.mem_iUnion.mpr ⟨i, hx⟩)) hdRi_lim
    refine ⟨by rw [hresi.1 (c.xR i) ⟨(c.xL_lt_xR i).le, le_rfl⟩, huL, ← mul_helmPiece,
        helmPiece_resonator_right],
      by have h := hresi.2; rwa [huL, ← mul_helmPieceDeriv, helmPieceDeriv_resonator_right] at h,
      fun x hx ↦ by
        rw [hresi.1 x hx, huL, shootMode_of_mem_resonator_Icc c hN v vB σ z i hx, mul_helmPiece]⟩
  have hstep : ∀ k : ℕ, (hk : k < N) →
      let ab := shootAB c v vB σ z k
      u (c.xR ⟨k, hk⟩) = A * shootResUR c vB σ z ab.1 ab.2 ∧
      Tendsto (deriv u) (nhdsWithin (c.xR ⟨k, hk⟩) (Set.Iio (c.xR ⟨k, hk⟩)))
        (nhds (A * (σ ^ 2 * shootResDR c vB σ z ab.1 ab.2))) ∧
      (∀ x ≤ c.xR ⟨k, hk⟩, u x = A * shootMode c hN v vB σ z x) := by
    intro k; induction k with
    | zero =>
      intro hk; dsimp only; let i0 : Fin N := ⟨0, hk⟩; have hi0 : i0 = ⟨0, hN⟩ := rfl
      obtain ⟨huR0, hdR0, hu_res⟩ := hres_step i0 (by simp [hi0, A, shootAB])
        (by simpa [hi0, A, shootAB, mul_comm, mul_left_comm] using hleft.2)
      refine ⟨huR0, hdR0, fun x hx ↦ ?_⟩
      by_cases hx0 : x ≤ c.xL i0
      · rw [hi0] at hx0; rw [hleft.1 x hx0, shootMode_of_le_xL_zero c hN v vB σ z hx0]
      · exact hu_res x ⟨le_of_not_ge hx0, hx⟩
    | succ k ih =>
      intro hk1; dsimp only; have hk : k < N := by omega
      have hk_gap : k < N - 1 := by omega
      let iK : Fin N := ⟨k, hk⟩; let iS : Fin N := ⟨k + 1, hk1⟩; let p : Fin (N - 1) := ⟨k, hk_gap⟩
      obtain ⟨huR_k, hdL_Rk, hprev_k⟩ := ih hk
      obtain ⟨dLRk, dRRk, hdLRk_lim, hdRRk_lim, hjumpR⟩ := htrR iK
      have : (nhdsWithin (c.xR iK) (Set.Iio (c.xR iK))).NeBot := nhdsWithin_Iio_neBot le_rfl
      rw [← hσ2, tendsto_nhds_unique hdLRk_lim hdL_Rk] at hjumpR
      have hdRRk_eq : dRRk = A * shootResDR c vB σ z
          (shootAB c v vB σ z k).1 (shootAB c v vB σ z k).2 :=
        mul_left_cancel₀ (pow_ne_zero 2 hσ_ne) (by linear_combination hjumpR)
      rw [hdRRk_eq] at hdRRk_lim
      have hgap_k := helmholtz_unique_on_Icc (c.xR_lt_xL_succ p) κ hcont.continuousOn
        (fun x hx ↦ by rw [hκ_eq]; exact hext x (mem_exteriorSet_of_mem_gap c p hx)) hdRRk_lim
      have hu_gap x (hx : x ∈ Set.Icc (c.xR iK) (c.xL iS)) : u x = A * shootMode c hN v vB σ z x :=
        by rw [hgap_k.1 x hx, huR_k, shootMode_of_mem_gap_Icc c hN v vB σ z p hx, mul_helmPiece]
      have huL_S : u (c.xL iS) = A * (shootAB c v vB σ z (k + 1)).1 := by
        rw [hu_gap (c.xL iS) ⟨(c.xR_lt_xL_succ p).le, le_rfl⟩,
          shootMode_of_mem_resonator_Icc c hN v vB σ z iS ⟨le_rfl, (c.xL_lt_xR iS).le⟩,
          helmPiece_self]
      have hg2 := hgap_k.2
      rw [show (⟨p.1, by have := p.2; omega⟩ : Fin N) = iK from rfl, huR_k, ← mul_helmPieceDeriv,
        show iK = ⟨p.1, by have := p.2; omega⟩ from rfl, helmPieceDeriv_gap_right] at hg2
      obtain ⟨huRS, hdRS, hu_resS⟩ :=
        hres_step iS huL_S (by simpa [iS, p, shootAB, hk_gap] using hg2)
      refine ⟨huRS, hdRS, fun x hx ↦ ?_⟩
      by_cases hx1 : x ≤ c.xR iK; · exact hprev_k x hx1
      by_cases hx2 : x ≤ c.xL iS; · exact hu_gap x ⟨le_of_not_ge hx1, hx2⟩
      exact hu_resS x ⟨le_of_not_ge hx2, hx⟩
  obtain ⟨huR_last, hdL_Rlast, hprev_last⟩ := hstep (N - 1) (Nat.sub_lt hN zero_lt_one)
  have hright := halfline_exp_unique (c.xR (finLast hN)) (Complex.I * κ)
    isOpen_Ioi isPreconnected_Ioi Set.Ioi_subset_Ici_self le_rfl
    (fun _ hx ↦ (eq_or_lt_of_le hx).imp Eq.symm id) (nhdsWithin_Ioi_neBot le_rfl) hcont
    (fun x hx ↦ (hext x (mem_exteriorSet_of_xR_last_lt c hN hx)).1)
    (fun x hx ↦ by have h := hradR x hx; rw [← hκ_eq] at h; linear_combination h)
  obtain ⟨dLR, dRR, hdLR_lim, hdRR_lim, hjumpR⟩ := htrR (finLast hN)
  have : (nhdsWithin (c.xR (finLast hN)) (Set.Iio (c.xR (finLast hN)))).NeBot :=
    nhdsWithin_Iio_neBot le_rfl
  have : (nhdsWithin (c.xR (finLast hN)) (Set.Ioi (c.xR (finLast hN)))).NeBot :=
    nhdsWithin_Ioi_neBot le_rfl
  rw [← hσ2, tendsto_nhds_unique hdLR_lim hdL_Rlast,
    tendsto_nhds_unique hdRR_lim hright.2, huR_last] at hjumpR
  refine ⟨fun x ↦ ?_, mul_left_cancel₀ (pow_ne_zero 2 hσ_ne) (by
    dsimp [shootResidual]; linear_combination -hjumpR)⟩
  by_cases hx : x ≤ c.xR (finLast hN); · exact hprev_last x hx
  rw [hright.1 x (le_of_not_ge hx), huR_last,
    shootMode_of_xR_last_le c hN v vB σ z (le_of_not_ge hx), mul_assoc]

/-! ## Zero-Contrast Limit, Characteristic Polynomial, and Hat-Basis Interpolation -/

/-- Shooting polynomial pair in `ℝ[X]` at zero contrast `σ = 0`. -/
noncomputable def shootPolyAB {N : ℕ} (c : ResonatorChain N) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 0)
  | k + 1 =>
      let ab := shootPolyAB c k; let dR := ab.2 - X * ab.1
      let s := if hk : k < N - 1 then c.spacing ⟨k, hk⟩ else 0
      (ab.1 + C s * dR, dR)

/-- Base step of `shootPolyAB`. -/
theorem shootPolyAB_zero {N : ℕ} (c : ResonatorChain N) : shootPolyAB c 0 = (1, 0) := by rfl

/-- Inductive step of `shootPolyAB`. -/
theorem shootPolyAB_succ {N : ℕ} (c : ResonatorChain N) (k : ℕ) :
    shootPolyAB c (k + 1) =
      let ab := shootPolyAB c k; let dR := ab.2 - X * ab.1
      let s := if hk : k < N - 1 then c.spacing ⟨k, hk⟩ else 0
      (ab.1 + C s * dR, dR) := by rfl

/-- Zero-contrast shooting characteristic polynomial in `ℝ[X]`. -/
noncomputable def shootPoly {N : ℕ} (c : ResonatorChain N) : ℝ[X] :=
  (shootPolyAB c (N - 1)).2 - X * (shootPolyAB c (N - 1)).1

/-- Definition formula for `shootPoly`. -/
theorem shootPoly_def {N : ℕ} (c : ResonatorChain N) :
    shootPoly c = (shootPolyAB c (N - 1)).2 - X * (shootPolyAB c (N - 1)).1 := by rfl

/-- Evaluation of `shootAB` at `σ = 0` via `shootPolyAB`. -/
theorem shootAB_zero_eq_aeval {N : ℕ} (c : ResonatorChain N) (v vB : ℝ) (z : ℂ) (k : ℕ) :
    let μ : ℂ := (z / (vB : ℂ)) ^ 2 * (c.ell : ℂ)
    shootAB c v vB 0 z k =
      (Polynomial.aeval μ (shootPolyAB c k).1, Polynomial.aeval μ (shootPolyAB c k).2) := by
  dsimp only; induction k with
  | zero => simp [shootAB, shootPolyAB, shootKappa]
  | succ k ih =>
    simp only [shootAB, shootPolyAB, ih, shootResUR, shootResDR, shootGapStep, shootKappa,
      zero_mul, zero_div, Complex.cos_zero, mul_one, zero_pow (by omega : 2 ≠ 0),
      helmSinc_zero_left, map_add, map_sub, map_mul, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one]
    ext <;> (split_ifs <;> simp <;> ring)

/-- Evaluation of `shootResidual` at `σ = 0` via `shootPoly`. -/
theorem shootResidual_zero_eq_aeval {N : ℕ} (c : ResonatorChain N) (v vB : ℝ) (z : ℂ) :
    shootResidual c v vB 0 z =
      Polynomial.aeval ((z / (vB : ℂ)) ^ 2 * (c.ell : ℂ)) (shootPoly c) := by
  simp only [shootResidual, shootAB_zero_eq_aeval, shootPoly, shootResDR, shootKappa, zero_mul,
    zero_div, Complex.cos_zero, mul_one, helmSinc_zero_left, map_sub, map_mul, aeval_X]; ring

private theorem leadingCoeff_add_left_of_lt {A B : ℝ[X]} (h : B.natDegree < A.natDegree) :
    (A + B).leadingCoeff = A.leadingCoeff := by
  rw [leadingCoeff, natDegree_add_eq_left_of_natDegree_lt h, coeff_add,
    coeff_eq_zero_of_natDegree_lt h, add_zero]; rfl

private theorem deg_lc_sub_X_mul {P Q : ℝ[X]} {k : ℕ} (hdP : P.natDegree = k)
    (hlcP : P.leadingCoeff ≠ 0) (hdQ : Q.natDegree ≤ k) :
    (Q - X * P).natDegree = k + 1 ∧ (Q - X * P).leadingCoeff ≠ 0 := by
  have hXP : (-(X * P)).natDegree = k + 1 := by
    rw [natDegree_neg, natDegree_X_mul (leadingCoeff_ne_zero.mp hlcP), hdP]
  have hlt : Q.natDegree < (-(X * P)).natDegree := hXP ▸ Nat.lt_succ_of_le hdQ
  rw [show Q - X * P = -(X * P) + Q by ring]
  refine ⟨by rw [natDegree_add_eq_left_of_natDegree_lt hlt, hXP], ?_⟩
  rw [leadingCoeff_add_left_of_lt hlt, leadingCoeff_neg, leadingCoeff_mul, leadingCoeff_X, one_mul]
  exact neg_ne_zero.mpr hlcP

private theorem shootPolyAB_degree_and_leadingCoeff {N : ℕ} (c : ResonatorChain N) :
    ∀ k : ℕ, k ≤ N - 1 → (shootPolyAB c k).1.natDegree = k ∧
      (shootPolyAB c k).1.leadingCoeff ≠ 0 ∧ (shootPolyAB c k).2.natDegree ≤ k := by
  intro k; induction k with
  | zero => intro _; simp [shootPolyAB]
  | succ k ih =>
    intro hk1; have hk : k < N - 1 := by omega
    obtain ⟨hdegP, hlcP, hdegQ⟩ := ih hk.le
    obtain ⟨hdR_deg, hdR_lc⟩ := deg_lc_sub_X_mul hdegP hlcP hdegQ
    have hs_ne := (c.hspacing ⟨k, hk⟩).ne'
    let R := C (c.spacing ⟨k, hk⟩) * ((shootPolyAB c k).2 - X * (shootPolyAB c k).1)
    have hR_deg : R.natDegree = k + 1 := by dsimp [R]; rw [natDegree_C_mul hs_ne, hdR_deg]
    have hlt : (shootPolyAB c k).1.natDegree < R.natDegree := by
      rw [hdegP, hR_deg]; exact Nat.lt_succ_self k
    simp only [shootPolyAB, hk, ↓reduceDIte]
    exact ⟨by rw [add_comm, natDegree_add_eq_left_of_natDegree_lt hlt, hR_deg],
      by rw [add_comm, leadingCoeff_add_left_of_lt hlt]; dsimp [R]
         rw [leadingCoeff_mul, leadingCoeff_C]; exact mul_ne_zero hs_ne hdR_lc, hdR_deg.le⟩

/-- Degree `N` and non-vanishing leading coefficient of `shootPoly c`. -/
theorem natDegree_shootPoly {N : ℕ} (c : ResonatorChain N) (hN : 0 < N) :
    (shootPoly c).natDegree = N ∧ (shootPoly c).leadingCoeff ≠ 0 := by
  obtain ⟨hdegP, hlcP, hdegQ⟩ := shootPolyAB_degree_and_leadingCoeff c (N - 1) le_rfl
  obtain ⟨hd, hlc⟩ := deg_lc_sub_X_mul hdegP hlcP hdegQ
  exact ⟨by dsimp [shootPoly]; omega, hlc⟩

/-- Flux form of row `i` of `capacitanceMatrix s *ᵥ v`. -/
theorem capacitanceMatrix_mulVec_apply_flux {N : ℕ} (s : Fin (N - 1) → ℝ)
    (v : Fin N → ℝ) (i : Fin N) :
    (capacitanceMatrix s *ᵥ v) i =
      (if h1 : 0 < i.1 then
        (s ⟨i.1 - 1, by have := i.2; omega⟩)⁻¹ * (v i - v ⟨i.1 - 1, by have := i.2; omega⟩)
       else 0) +
      (if h2 : i.1 < N - 1 then (s ⟨i.1, h2⟩)⁻¹ * (v i - v ⟨i.1 + 1, by omega⟩) else 0) := by
  have hpt (j : Fin N) : capacitanceMatrix s i j * v j =
      (if j = i then ((if h1 : 0 < i.1 then (s ⟨i.1 - 1, by have := i.2; omega⟩)⁻¹ else 0) +
        (if h2 : i.1 < N - 1 then (s ⟨i.1, h2⟩)⁻¹ else 0)) * v i else 0) +
      (if h1 : 0 < i.1 then if j = ⟨i.1 - 1, by have := i.2; omega⟩ then
          -(s ⟨i.1 - 1, by have := i.2; omega⟩)⁻¹ * v j else 0 else 0) +
      (if h2 : i.1 < N - 1 then if j = ⟨i.1 + 1, by omega⟩ then
          -(s ⟨i.1, h2⟩)⁻¹ * v j else 0 else 0) := by
    rw [capacitanceMatrix_apply]
    by_cases hij : i = j
    · subst hij; split_ifs <;> try (exfalso; simp only [Fin.ext_iff] at *; omega)
      all_goals ring
    · by_cases h12 : i.1 + 1 = j.1
      · split_ifs <;> try (exfalso; have := j.2; simp only [Fin.ext_iff] at *; omega)
        all_goals ring
      · by_cases h21 : j.1 + 1 = i.1
        · have hs_eq : (⟨j.1, by omega⟩ : Fin (N - 1)) = ⟨i.1 - 1, by have := i.2; omega⟩ :=
            Fin.ext (by dsimp; omega)
          split_ifs <;> try (exfalso; simp only [Fin.ext_iff] at *; omega)
          all_goals rw [hs_eq]; ring
        · split_ifs <;> try (exfalso; simp only [Fin.ext_iff] at *; omega)
          all_goals ring
  simp only [Matrix.mulVec, dotProduct, hpt, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs with h1 h2 <;> simp <;> ring

private theorem capacitanceMatrix_sub_mulVec_shootPolyAB {N : ℕ} (c : ResonatorChain N)
    (μ : ℝ) (i : Fin N) :
    ((capacitanceMatrix c.spacing - μ • 1) *ᵥ
      fun j : Fin N ↦ ((shootPolyAB c j.1).1).eval μ) i =
      if i.1 < N - 1 then 0 else (shootPoly c).eval μ := by
  let α (j : Fin N) : ℝ := ((shootPolyAB c j.1).1).eval μ
  let β (k : ℕ) : ℝ := ((shootPolyAB c k).2).eval μ
  have hstep (p : Fin (N - 1)) : β (p.1 + 1) = β p.1 - μ * α (gapL p) ∧
      (c.spacing p)⁻¹ * (α (gapR p) - α (gapL p)) = β (p.1 + 1) :=
    ⟨by simp [β, α, shootPolyAB], by
      rw [show α (gapR p) = α (gapL p) + c.spacing p * β (p.1 + 1) by
        simp [α, β, gapR, gapL, shootPolyAB, p.2]]
      field_simp [(c.hspacing p).ne']; ring⟩
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  change (capacitanceMatrix c.spacing *ᵥ α) i - μ * α i = _
  rw [capacitanceMatrix_mulVec_apply_flux]
  have hleft : (if h1 : 0 < i.1 then (c.spacing ⟨i.1 - 1, by have := i.2; omega⟩)⁻¹ *
      (α i - α ⟨i.1 - 1, by have := i.2; omega⟩) else 0) = β i.1 := by
    split_ifs with h1
    · let p : Fin (N - 1) := ⟨i.1 - 1, by have := i.2; omega⟩
      have h2 := (hstep p).2; rw [show gapR p = i from Fin.ext (by dsimp [p]; omega)] at h2
      simpa [p, show i.1 - 1 + 1 = i.1 by omega] using h2
    · simp [β, show i.1 = 0 by omega, shootPolyAB]
  rw [hleft]; split_ifs with h2
  · let p : Fin (N - 1) := ⟨i.1, h2⟩
    have hp0 : gapL p = i := Fin.ext rfl
    have h2' := (hstep p).2; rw [hp0] at h2'
    rw [show (c.spacing p)⁻¹ * (α i - α ⟨i.1 + 1, by omega⟩) = -β (p.1 + 1) by linarith,
      (hstep p).1, hp0]; ring
  · simp only [shootPoly, β, α, show i.1 = N - 1 by have := i.2; omega, eval_sub, eval_mul, eval_X]
    ring

/-- Proportionality of every eigenvector `a` of `capacitanceMatrix c.spacing` to the shooting
polynomial evaluation `j ↦ (shootPolyAB c j.1).1.eval μ`, and vanishing of `shootPoly`. -/
theorem shootPolyAB_eval_eq_eigenvector {N : ℕ} (c : ResonatorChain N) (hN : 0 < N)
    {μ : ℝ} {a : Fin N → ℝ} (ha_ne : a ≠ 0) (ha_eig : capacitanceMatrix c.spacing *ᵥ a = μ • a) :
    a ⟨0, hN⟩ ≠ 0 ∧ (∀ j : Fin N, a ⟨0, hN⟩ * ((shootPolyAB c j.1).1).eval μ = a j) ∧
    (shootPoly c).eval μ = 0 := by
  have ha0 : a ⟨0, hN⟩ ≠ 0 := fun h0 ↦
    ha_ne (eq_zero_of_mulVec_eq_smul_of_tridiagonal hN (capacitanceMatrix c.spacing)
      (fun i j hij ↦ capacitanceMatrix_eq_zero_of_dist c.spacing
        (fun h ↦ by have := congrArg Fin.val h; omega) (by omega) (by omega))
      (fun i ↦ by
        rw [capacitanceMatrix_superdiag]
        exact neg_ne_zero.mpr (inv_ne_zero (c.hspacing i).ne'))
      ha_eig h0)
  let α : Fin N → ℝ := fun j ↦ ((shootPolyAB c j.1).1).eval μ
  let d : Fin N → ℝ := fun j ↦ a ⟨0, hN⟩ * α j - a j
  have ha_sub : (capacitanceMatrix c.spacing - μ • 1) *ᵥ a = 0 := by
    rw [Matrix.sub_mulVec, ha_eig, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have hd_rows (k : ℕ) (hk : k < N - 1) : ((capacitanceMatrix c.spacing - μ • 1) *ᵥ d)
      ⟨k, Nat.lt_of_lt_of_le hk (Nat.sub_le N 1)⟩ = 0 := by
    let ik : Fin N := ⟨k, Nat.lt_of_lt_of_le hk (Nat.sub_le N 1)⟩
    have hα_row := capacitanceMatrix_sub_mulVec_shootPolyAB c μ ik
    simp only [ik, hk, ↓reduceIte] at hα_row
    change ((capacitanceMatrix c.spacing - μ • 1) *ᵥ (a ⟨0, hN⟩ • α - a)) ik = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hα_row, congrFun ha_sub ik, Pi.zero_apply, mul_zero, sub_zero]
  have hind : ∀ k : ℕ, (hk : k < N) → d ⟨k, hk⟩ = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rcases k with _ | r; · simp [d, α, shootPolyAB]
      have hrow := hd_rows r (by omega)
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, capacitanceMatrix_mulVec_apply_flux] at hrow
      simpa [ih r (Nat.lt_succ_self r) (by omega), ih (r - 1) (by omega) (by omega),
        show r < N - 1 by omega, (c.hspacing ⟨r, by omega⟩).ne'] using hrow
  have heq (j : Fin N) : a ⟨0, hN⟩ * α j = a j := sub_eq_zero.mp (hind j.1 j.2)
  refine ⟨ha0, heq, ?_⟩; refine (mul_eq_zero.mp ?_).resolve_left ha0
  have hlast := capacitanceMatrix_sub_mulVec_shootPolyAB c μ (finLast hN)
  simp only [show ¬ (finLast hN).1 < N - 1 by simp, ↓reduceIte] at hlast
  have hmul_a := congrFun ha_sub (finLast hN)
  rw [show a = a ⟨0, hN⟩ • α from funext fun j ↦ (heq j).symm, Matrix.mulVec_smul] at hmul_a
  rwa [← hlast]

/-- Exact proportionality of `shootPoly c` to `(capacitanceMatrix c.spacing).charpoly`. -/
theorem shootPoly_eq_leadingCoeff_mul_charpoly {N : ℕ} (c : ResonatorChain N) (hN : 0 < N) :
    shootPoly c = C (shootPoly c).leadingCoeff * (capacitanceMatrix c.spacing).charpoly := by
  obtain ⟨hdegS, hlcS⟩ := natDegree_shootPoly c hN
  let hH := isHermitian_capacitanceMatrix c.spacing
  let P := C (shootPoly c).leadingCoeff * (capacitanceMatrix c.spacing).charpoly
  have hP_deg : P.natDegree = N := by rw [natDegree_C_mul hlcS]; simp
  have hP_lc : P.leadingCoeff = (shootPoly c).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C,
      (Matrix.charpoly_monic (capacitanceMatrix c.spacing)).leadingCoeff, mul_one]
  by_contra hne; have hsub_ne : shootPoly c - P ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_le : (shootPoly c - P).natDegree ≤ N - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_; rw [coeff_sub]
    rcases eq_or_lt_of_le (show N ≤ m by omega) with rfl | hgt
    · have hc1 : (shootPoly c).coeff (shootPoly c).natDegree = (shootPoly c).leadingCoeff := rfl
      have hc2 : P.coeff P.natDegree = P.leadingCoeff := rfl
      rw [hdegS] at hc1; rw [hP_deg] at hc2; rw [hc1, hc2, hP_lc, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hdegS.trans_lt hgt),
        coeff_eq_zero_of_natDegree_lt (hP_deg.trans_lt hgt), sub_self]
  let S : Finset ℝ := Finset.univ.image hH.eigenvalues
  have hS_card : S.card = N := by
    rw [Finset.card_image_of_injective _ (simple_eigenvalues_capacitanceMatrix c.hspacing).2.1,
      Finset.card_fin]
  have hS_roots : S.val ≤ (shootPoly c - P).roots := by
    rw [Multiset.le_iff_count]; intro μ; by_cases hμ : μ ∈ S; swap; · simp [hμ]
    rw [Multiset.count_eq_one_of_mem S.nodup hμ]; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hμ
    let ui : EuclideanSpace ℝ (Fin N) := hH.eigenvectorBasis i
    have hui_nz : (⇑ui : Fin N → ℝ) ≠ 0 := fun h0 ↦ by
      have hnorm : ‖ui‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      rw [show ui = 0 by ext k; exact congrFun h0 k, norm_zero] at hnorm; norm_num at hnorm
    have hs0 := (shootPolyAB_eval_eq_eigenvector c hN hui_nz (hH.mulVec_eigenvectorBasis i)).2.2
    have hc0 : (capacitanceMatrix c.spacing).charpoly.eval (hH.eigenvalues i) = 0 := by
      rw [hH.charpoly_eq, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
    exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr
      ((mem_roots hsub_ne).mpr (by simp [IsRoot, P, hs0, hc0])))
  have hcard_le := (Multiset.card_le_card hS_roots).trans (card_roots' (shootPoly c - P))
  change S.card ≤ _ at hcard_le; omega

/-- Derivative of a separable real polynomial does not vanish at any root. -/
theorem separable_eval_derivative_ne_zero {P : ℝ[X]} (hsep : P.Separable) {x : ℝ}
    (hx : P.eval x = 0) : P.derivative.eval x ≠ 0 := by
  obtain ⟨a, b, hab⟩ := hsep; intro hd0
  have h1 := congrArg (Polynomial.eval x) hab; simp [hx, hd0] at h1

/-- Agreement of `extendedHatBasis` and `hatBasis` on the chain interval `[x_1^L, x_N^R]`. -/
theorem extendedHatBasis_eq_hatBasis_on_chain {N : ℕ} (c : ResonatorChain N)
    (hN : 0 < N) (j : Fin N) {x : ℝ} (hx : x ∈ Set.Icc (c.xL ⟨0, hN⟩) (c.xR (finLast hN))) :
    extendedHatBasis c j x = hatBasis c j x := by
  rw [extendedHatBasis_apply]; split_ifs with hL hR
  · linarith [hx.1, (Fin.ext hL.1 : j = (⟨0, hN⟩ : Fin N)) ▸ hL.2]
  · linarith [hx.2, (Fin.ext (by dsimp [finLast]; omega) : j = finLast hN) ▸ hR.2]
  · rfl

/-- Vanishing of `hatBasis c j x` strictly to the left of `c.xL j` and at most `c.xR (j - 1)`. -/
theorem hatBasis_eq_zero_of_left_bound {N : ℕ} (c : ResonatorChain N) (j : Fin N)
    {x : ℝ} (hxL : x < c.xL j)
    (hprev : ∀ hj : 0 < j.1, x ≤ c.xR ⟨j.1 - 1, by have := j.2; omega⟩) :
    hatBasis c j x = 0 := by
  have hltR : x < c.xR j := hxL.trans (c.xL_lt_xR j)
  rw [hatBasis_apply]; split_ifs with hI hjL hgapL hjR hgapR hjR2 hgapR2 <;> try rfl
  all_goals first | linarith [hI.1] | linarith [hgapL.1, hprev hjL] | linarith [hgapR.1] |
    linarith [hgapR2.1]

/-- Vanishing of `hatBasis c j x` strictly to the right of `c.xR j` and at least `c.xL (j + 1)`. -/
theorem hatBasis_eq_zero_of_right_bound {N : ℕ} (c : ResonatorChain N) (j : Fin N)
    {x : ℝ} (hxR : c.xR j < x) (hnext : ∀ hj : j.1 + 1 < N, c.xL ⟨j.1 + 1, hj⟩ ≤ x) :
    hatBasis c j x = 0 := by
  have hgtL : c.xL j < x := (c.xL_lt_xR j).trans hxR
  rw [hatBasis_apply]; split_ifs with hI hjL hgapL hjR hgapR hjR2 hgapR2 <;> try rfl
  all_goals first | linarith [hI.2] | linarith [hgapL.2] | linarith [hgapR.2, hnext hjR] |
    linarith [hgapR2.2, hnext hjR2]

/-- Vanishing of `hatBasis c j x` on any other closed resonator interval `[x_i^L, x_i^R]`. -/
theorem hatBasis_eq_zero_of_mem_other_Icc {N : ℕ} (c : ResonatorChain N) {i j : Fin N}
    (hij : j ≠ i) {x : ℝ} (hi : x ∈ Set.Icc (c.xL i) (c.xR i)) : hatBasis c j x = 0 := by
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · exact hatBasis_eq_zero_of_right_bound c j ((c.xR_lt_xL_of_lt hlt).trans_le hi.1) fun hjN ↦
      (xL_mono c (show ⟨j.1 + 1, hjN⟩ ≤ i by
        change j.1 + 1 ≤ i.1; have : j.1 < i.1 := hlt; omega)).trans hi.1
  · exact (hij rfl).elim
  · exact hatBasis_eq_zero_of_left_bound c j (hi.2.trans_lt (c.xR_lt_xL_of_lt hgt)) fun _ ↦
      hi.2.trans (xR_mono c (show i ≤ ⟨j.1 - 1, _⟩ by
        change i.1 ≤ j.1 - 1; have : i.1 < j.1 := hgt; omega))

private theorem hatBasis_of_mem_right_gap {N : ℕ} (c : ResonatorChain N) (p : Fin (N - 1))
    {x : ℝ} (hp : x ∈ Set.Ioo (c.xR (gapL p)) (c.xL (gapR p))) :
    hatBasis c (gapL p) x = (c.xL (gapR p) - x) / c.spacing p := by
  have hnotI : ¬ (c.xL (gapL p) ≤ x ∧ x ≤ c.xR (gapL p)) := fun h ↦ by linarith [h.2, hp.1]
  have hnotGapL : ∀ hj : 0 < (gapL p).1,
      ¬ (c.xR ⟨(gapL p).1 - 1, by have := (gapL p).2; omega⟩ < x ∧ x < c.xL (gapL p)) :=
    fun _ h ↦ by linarith [h.2, c.xL_lt_xR (gapL p), hp.1]
  have hiL_lt : (gapL p).1 + 1 < N := by dsimp [gapL]; have := p.2; omega
  have hGapR : c.xR (gapL p) < x ∧ x < c.xL ⟨(gapL p).1 + 1, hiL_lt⟩ := hp
  rw [hatBasis_apply]; by_cases hj : 0 < (gapL p).1
  · simp [hnotI, hj, hnotGapL hj, hiL_lt, hGapR, gapL, gapR]
  · simp [hnotI, hj, hiL_lt, hGapR, gapL, gapR]

private theorem hatBasis_of_mem_left_gap {N : ℕ} (c : ResonatorChain N) (p : Fin (N - 1))
    {x : ℝ} (hp : x ∈ Set.Ioo (c.xR (gapL p)) (c.xL (gapR p))) :
    hatBasis c (gapR p) x = (x - c.xR (gapL p)) / c.spacing p := by
  have hnotI : ¬ (c.xL (gapR p) ≤ x ∧ x ≤ c.xR (gapR p)) := fun h ↦ by linarith [h.1, hp.2]
  have hj : 0 < (gapR p).1 := by dsimp [gapR]; omega
  have hGapL : c.xR ⟨(gapR p).1 - 1, by have := (gapR p).2; omega⟩ < x ∧ x < c.xL (gapR p) := by
    simpa [gapR] using hp
  rw [hatBasis_apply]; simp only [hnotI, hj, hGapL, ↓reduceIte, ↓reduceDIte]; simp [gapL]

/-- Zero-contrast shooting mode expansion in terms of `extendedHatBasis`. -/
theorem shootMode_zero_eq_sum_extendedHatBasis {N : ℕ} (c : ResonatorChain N)
    (hN : 0 < N) (v vB : ℝ) (z : ℂ) (x : ℝ) :
    let μ : ℂ := (z / (vB : ℂ)) ^ 2 * (c.ell : ℂ)
    shootMode c hN v vB 0 z x =
      ∑ j : Fin N, Polynomial.aeval μ (shootPolyAB c j.1).1 * (extendedHatBasis c j x : ℂ) := by
  dsimp only; let μ : ℂ := (z / (vB : ℂ)) ^ 2 * (c.ell : ℂ)
  let α : Fin N → ℂ := fun j ↦ Polynomial.aeval μ (shootPolyAB c j.1).1
  rcases chain_point_trichotomy c hN x with hL | ⟨i, hi⟩ | ⟨p, hp⟩ | hR
  · rw [shootMode_of_le_xL_zero c hN v vB 0 z hL.le]
    simp only [shootKappa, zero_mul, zero_div, mul_zero, neg_zero, Complex.exp_zero]; symm
    refine (Finset.sum_eq_single ⟨0, hN⟩ (fun j _ hj ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
    · have hnotR : ¬ c.xR j < x :=
        not_lt.mpr (hL.le.trans ((xL_mono c (Nat.zero_le _)).trans (c.xL_lt_xR j).le))
      have hhat0 := hatBasis_eq_zero_of_left_bound c j
        (hL.trans_le (xL_mono c (Nat.zero_le _))) fun _ ↦
          hL.le.trans ((xL_mono c (Nat.zero_le _)).trans (c.xL_lt_xR _).le)
      rw [extendedHatBasis_apply]; simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h), hnotR, hhat0]
    · rw [extendedHatBasis_apply, ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, hL⟩).elim]
      simp [shootPolyAB]
  · rw [shootMode_of_mem_resonator_Icc c hN v vB 0 z i hi, shootAB_zero_eq_aeval]
    simp only [helmPiece, shootKappa, zero_mul, zero_div, Complex.cos_zero, mul_one,
      zero_pow (by omega : 2 ≠ 0), add_zero]
    have hx_chain : x ∈ Set.Icc (c.xL ⟨0, hN⟩) (c.xR (finLast hN)) :=
      ⟨(xL_mono c (Nat.zero_le _)).trans hi.1,
       hi.2.trans (xR_mono c (show i ≤ finLast hN by change i.1 ≤ N - 1; have := i.2; omega))⟩
    symm; refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
    · rw [extendedHatBasis_eq_hatBasis_on_chain c hN j hx_chain,
        hatBasis_eq_zero_of_mem_other_Icc c hj hi, Complex.ofReal_zero, mul_zero]
    · rw [extendedHatBasis_of_mem_Icc c i hi, Complex.ofReal_one, mul_one]
  · have hLR : gapL p ≠ gapR p := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hx_chain : x ∈ Set.Icc (c.xL ⟨0, hN⟩) (c.xR (finLast hN)) :=
      ⟨((xL_mono c (Nat.zero_le _)).trans (c.xL_lt_xR (gapL p)).le).trans hp.1.le,
       hp.2.le.trans ((c.xL_lt_xR (gapR p)).le.trans
         (xR_mono c (show gapR p ≤ finLast hN by change p.1 + 1 ≤ N - 1; have := p.2; omega)))⟩
    rw [shootMode_of_mem_gap_Icc c hN v vB 0 z p ⟨hp.1.le, hp.2.le⟩, shootAB_zero_eq_aeval]
    simp only [helmPiece, shootResUR, shootResDR, shootKappa, zero_mul, zero_div,
      Complex.cos_zero, mul_one, zero_pow (by omega : 2 ≠ 0), add_zero, helmSinc_zero_left]
    have hdR_eq : (-Polynomial.aeval μ (shootPolyAB c p.1).1 * (z / (vB : ℂ)) ^ 2 * (c.ell : ℂ) +
        Polynomial.aeval μ (shootPolyAB c p.1).2) =
        (α (gapR p) - α (gapL p)) / (c.spacing p : ℂ) := by
      rw [show α (gapR p) = α (gapL p) + (c.spacing p : ℂ) *
          (Polynomial.aeval μ (shootPolyAB c p.1).2 - μ * α (gapL p)) by
        simp [α, gapR, gapL, shootPolyAB, p.2, map_add, map_sub, map_mul, aeval_X, aeval_C,
          Algebra.algebraMap_eq_smul_one]]
      field_simp [Complex.ofReal_ne_zero.mpr (c.hspacing p).ne']; dsimp [μ, α, gapL]; ring
    rw [hdR_eq]; symm
    rw [(Finset.sum_subset (Finset.subset_univ {gapL p, gapR p}) fun j _ hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [extendedHatBasis_eq_hatBasis_on_chain c hN j hx_chain]
      have hhat0 : hatBasis c j x = 0 := by
        rcases lt_trichotomy j (gapL p) with hlt | rfl | hgt
        · exact hatBasis_eq_zero_of_right_bound c j
            (((c.xR_lt_xL_of_lt hlt).trans (c.xL_lt_xR (gapL p))).trans hp.1) fun hjN ↦
            (xL_mono c (show ⟨j.1 + 1, hjN⟩ ≤ gapL p by
              change j.1 + 1 ≤ p.1; have : j.1 < p.1 := hlt; omega)).trans
              ((c.xL_lt_xR (gapL p)).le.trans hp.1.le)
        · exact (hj.1 rfl).elim
        · have hgtR : gapR p < j := lt_of_le_of_ne
            (show gapR p ≤ j by change p.1 + 1 ≤ j.1; have : p.1 < j.1 := hgt; omega)
            (Ne.symm hj.2)
          exact hatBasis_eq_zero_of_left_bound c j
            (hp.2.trans ((c.xL_lt_xR (gapR p)).trans (c.xR_lt_xL_of_lt hgtR))) fun _ ↦
            hp.2.le.trans ((c.xL_lt_xR (gapR p)).le.trans (xR_mono c (show gapR p ≤ ⟨j.1 - 1, _⟩ by
              change p.1 + 1 ≤ j.1 - 1; have : p.1 + 1 < j.1 := hgtR; omega)))
      rw [hhat0, Complex.ofReal_zero, mul_zero]).symm, Finset.sum_pair hLR,
      extendedHatBasis_eq_hatBasis_on_chain c hN (gapL p) hx_chain,
      extendedHatBasis_eq_hatBasis_on_chain c hN (gapR p) hx_chain,
      hatBasis_of_mem_right_gap c p hp, hatBasis_of_mem_left_gap c p hp,
      show c.xL (gapR p) = c.xR (gapL p) + c.spacing p by linarith [c.xL_succ_sub_xR p]]
    dsimp [α, μ, gapL, gapR]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (c.hspacing p).ne']; ring
  · rw [shootMode_of_xR_last_le c hN v vB 0 z hR.le, shootAB_zero_eq_aeval]
    simp only [shootResUR, shootKappa, zero_mul, zero_div, Complex.cos_zero, mul_one,
      zero_pow (by omega : 2 ≠ 0)]; symm
    refine (Finset.sum_eq_single (finLast hN) (fun j _ hj ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
    · have hjnot0 : ¬ (j.1 = 0 ∧ x < c.xL j) := fun h ↦ by
        linarith [h.2, hR, c.xL_lt_xR j, xR_mono c (show j ≤ finLast hN by
          change j.1 ≤ N - 1; have := j.2; omega)]
      have hjnotL : ¬ (j.1 + 1 = N ∧ c.xR j < x) := fun h ↦
        hj (Fin.ext (by dsimp [finLast]; omega))
      have hhat0 := hatBasis_eq_zero_of_right_bound c j
        ((xR_mono c (show j ≤ finLast hN by change j.1 ≤ N - 1; have := j.2; omega)).trans_lt hR)
        fun hjN ↦ ((c.xL_lt_xR ⟨j.1 + 1, hjN⟩).le.trans
          (xR_mono c (show ⟨j.1 + 1, hjN⟩ ≤ finLast hN by change j.1 + 1 ≤ N - 1; omega))).trans
          hR.le
      rw [extendedHatBasis_apply]; simp [hjnot0, hjnotL, hhat0]
    · rw [extendedHatBasis_apply]
      have hnot0 : ¬ ((finLast hN).1 = 0 ∧ x < c.xL (finLast hN)) := fun h ↦ by
        linarith [h.2, hR, c.xL_lt_xR (finLast hN)]
      simp [hnot0, show (finLast hN).1 + 1 = N ∧ c.xR (finLast hN) < x from
        ⟨by dsimp [finLast]; omega, hR⟩]

end Papers.arxiv_2312_09667

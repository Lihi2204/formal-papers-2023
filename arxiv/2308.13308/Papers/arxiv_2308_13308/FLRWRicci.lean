module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Savvopoulos, Panayiotis Stavrinos,
   "Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime",
   arXiv:2308.13308 (v1), https://arxiv.org/abs/2308.13308, DOI:
   https://doi.org/10.1103/PhysRevD.108.044048. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13308.Defs
public import Papers.arxiv_2308_13308.AdaptedCalculus
public import Papers.arxiv_2308_13308.Curvature
public import Papers.arxiv_2308_13308.RicciCurvature
public import Papers.arxiv_2308_13308.FLRWBase

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# 4D FLRW Base Ricci Curvature and Base Scalar Curvature

Formalizes the 4-dimensional FLRW base Riemannian Ricci tensor `K_{νρ}` and scalar curvature `K`
for `flrwBaseMetric a κ = diag(-1, a² / (1 - κ r²), (r a)², (r a sin θ)²)` from Section 5 of
*Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime*
(`arXiv:2308.13308v1`). Bundle adapted differential operators and conformal FLRW Ricci
decompositions (`R_{νρ}`, `S_{bc}`, `R`, `S`, `ℛ`) appear in
`Papers/arxiv_2308_13308/FLRWConformalRicci.lean`.

## Main declarations

* FLRW base Ricci tensor and base scalar curvature: `baseRicci_flrw_00`, `baseRicci_flrw_11`,
  `baseRicci_flrw_22`, `baseRicci_flrw_33`, `baseRicci_flrw_of_ne`, `baseScalarK_flrw`.

## Source correspondence

* `apssamp.tex` (Section 5 `\label{secFRW}`, Eqs. (457)--(460), (494)): 4D FLRW base Ricci tensor
  `K_{νρ}` and base Ricci scalar `K`.

## Formalization Notes

None in the base Riemannian Ricci tensor `K_{νρ}` or scalar `K`; conformal perturbation terms in
Section 5 are compared in `Papers/arxiv_2308_13308/FLRWConformalRicci.lean`,
`Papers/arxiv_2308_13308/ErrataCounterexamples.lean`, and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13308

open Filter Matrix Set Topology FinslerGeometry
open scoped ContDiff

/-! ### 1. FLRW Base Ricci Curvature and Base Scalar Curvature -/

section FLRWBaseRicci

private lemma partialDeriv_congr
    {f₁ f₂ : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (h : f₁ =ᶠ[𝓝 x] f₂) (mu : Fin 4) :
    partialDeriv f₁ x mu = partialDeriv f₂ x mu := by
  simp only [partialDeriv_apply, h.fderiv_eq]

private lemma partialDeriv_eq_deriv_line
    {f : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hf : DifferentiableAt ℝ f x) (mu : Fin 4) {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single mu 1)) d 0) :
    partialDeriv f x mu = d := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single mu (1 : ℝ))
      (EuclideanSpace.single mu 1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single mu (1 : ℝ)))
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single mu (1 : ℝ)) := by
    simpa [zero_smul, add_zero] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hline).unique hd

private lemma hasDerivAt_shift (c : ℝ) : HasDerivAt (fun s : ℝ ↦ c + s) 1 0 := by
  simpa using (hasDerivAt_const (0 : ℝ) c).fun_add (hasDerivAt_id (0 : ℝ))

private lemma hasDerivAt_comp_shift {f : ℝ → ℝ} {c f' : ℝ} (hf : HasDerivAt f f' c) :
    HasDerivAt (fun s : ℝ ↦ f (c + s)) f' 0 := by
  simpa [Function.comp_def] using hf.comp_of_eq 0 (hasDerivAt_shift c) (add_zero c).symm

private lemma partialDeriv_const_on_coord {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} {mu : Fin 4}
    (hconst : ∀ s : ℝ, φ (x + s • EuclideanSpace.single mu 1) = φ x) :
    partialDeriv φ x mu = 0 := by
  by_cases hd : DifferentiableAt ℝ φ x
  · refine partialDeriv_eq_deriv_line hd mu ?_
    simp_rw [hconst]
    exact hasDerivAt_const (0 : ℝ) (φ x)
  · simp [partialDeriv_apply, fderiv_zero_of_not_differentiableAt hd]

private lemma flrw_baseChristoffel_eventuallyEq_of
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) {lam mu nu : Fin 4}
    (f : EuclideanSpace ℝ (Fin 4) → ℝ)
    (hf : ∀ z, DifferentiableAt ℝ a (z 0) → a (z 0) ≠ 0 → 1 - κ * z 1 ^ 2 ≠ 0 →
      z 1 ≠ 0 → Real.sin (z 2) ≠ 0 →
      baseChristoffel (flrwBaseMetric a κ) z lam mu nu = f z) :
    (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z lam mu nu) =ᶠ[𝓝 x] f := by
  have hp0 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt
  have hp1 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt
  have hp2 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.continuousAt
  have hdiff_nhds : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ a (z 0) :=
    hp0.eventually (ha2.eventually_differentiableAt one_le_two)
  have ha_nhds : ∀ᶠ z in 𝓝 x, a (z 0) ≠ 0 :=
    (ha2.continuousAt.comp_of_eq hp0 rfl).eventually_ne ha
  have hk_nhds : ∀ᶠ z in 𝓝 x, 1 - κ * z 1 ^ 2 ≠ 0 :=
    (continuousAt_const.sub (continuousAt_const.mul (hp1.pow 2))).eventually_ne hk
  have hr_nhds : ∀ᶠ z in 𝓝 x, z 1 ≠ 0 := hp1.eventually_ne hr
  have hsin_nhds : ∀ᶠ z in 𝓝 x, Real.sin (z 2) ≠ 0 :=
    (Real.continuous_sin.continuousAt.comp_of_eq hp2 rfl).eventually_ne hsin
  filter_upwards [hdiff_nhds, ha_nhds, hk_nhds, hr_nhds, hsin_nhds] with z hzd hza hzk hzr hzsin
  exact hf z hzd hza hzk hzr hzsin

private lemma partialDeriv_mul_deriv_t {a : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) {g : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hg_diff : DifferentiableAt ℝ g x)
    (hg_const : ∀ s : ℝ, g (x + s • EuclideanSpace.single 0 1) = g x) :
    partialDeriv (fun z ↦ g z * (a (z 0) * deriv a (z 0))) x 0 =
      g x * (deriv a (x 0) ^ 2 + a (x 0) * deriv (deriv a) (x 0)) := by
  have hp0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt
  have ha1 : DifferentiableAt ℝ a (x 0) := ha2.differentiableAt (by norm_num)
  have hda1 : DifferentiableAt ℝ (deriv a) (x 0) := ha2.differentiableAt_deriv_two
  have hax : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ a (z 0)) x :=
    ha1.comp (f := fun z ↦ z 0) x hp0
  have hdax : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ deriv a (z 0)) x :=
    hda1.comp (f := fun z ↦ z 0) x hp0
  have hf : DifferentiableAt ℝ (fun z ↦ g z * (a (z 0) * deriv a (z 0))) x :=
    hg_diff.fun_mul (hax.fun_mul hdax)
  refine partialDeriv_eq_deriv_line hf 0 ?_
  have h0 := hasDerivAt_comp_shift ha1.hasDerivAt
  have h1 := hasDerivAt_comp_shift hda1.hasDerivAt
  have hm := (h0.fun_mul h1).const_mul (g x)
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, ↓reduceIte, mul_one,
    hg_const]
  convert hm using 1
  simp only [add_zero]
  ring

private lemma partialDeriv_div_a_t {a : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) :
    partialDeriv (fun z ↦ deriv a (z 0) / a (z 0)) x 0 =
      (deriv (deriv a) (x 0) * a (x 0) - deriv a (x 0) ^ 2) / a (x 0) ^ 2 := by
  have hp0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt
  have ha1 : DifferentiableAt ℝ a (x 0) := ha2.differentiableAt (by norm_num)
  have hda1 : DifferentiableAt ℝ (deriv a) (x 0) := ha2.differentiableAt_deriv_two
  have hax : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ a (z 0)) x :=
    ha1.comp (f := fun z ↦ z 0) x hp0
  have hdax : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ deriv a (z 0)) x :=
    hda1.comp (f := fun z ↦ z 0) x hp0
  have hf : DifferentiableAt ℝ (fun z ↦ deriv a (z 0) / a (z 0)) x := by
    simp_rw [div_eq_mul_inv]
    exact hdax.fun_mul (hax.fun_inv ha)
  refine partialDeriv_eq_deriv_line hf 0 ?_
  have h0 := hasDerivAt_comp_shift ha1.hasDerivAt
  have h1 := hasDerivAt_comp_shift hda1.hasDerivAt
  have hd := h1.fun_div h0 (by simpa using ha)
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, ↓reduceIte, mul_one]
  convert hd using 1
  simp only [add_zero]
  ring

private lemma partialDeriv_r_cubic (κ : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    {g : EuclideanSpace ℝ (Fin 4) → ℝ} (hg_diff : DifferentiableAt ℝ g x)
    (hg_const : ∀ s : ℝ, g (x + s • EuclideanSpace.single 1 1) = g x) :
    partialDeriv (fun z ↦ (-z 1 * (1 - κ * z 1 ^ 2)) * g z) x 1 =
      (-1 + 3 * κ * x 1 ^ 2) * g x := by
  have hp1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).differentiableAt
  have hc1 : DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin 4) ↦ (1 : ℝ)) x :=
    differentiableAt_const _
  have hf : DifferentiableAt ℝ (fun z ↦ (-z 1 * (1 - κ * z 1 ^ 2)) * g z) x :=
    (hp1.fun_neg.fun_mul (hc1.fun_sub ((hp1.fun_pow 2).const_mul κ))).fun_mul hg_diff
  refine partialDeriv_eq_deriv_line hf 1 ?_
  have hs := hasDerivAt_shift (x 1)
  have h1c : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 := hasDerivAt_const (0 : ℝ) (1 : ℝ)
  have hp := (hs.fun_neg.fun_mul (h1c.fun_sub ((hs.fun_pow 2).const_mul κ))).mul_const (g x)
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, ↓reduceIte, mul_one,
    hg_const]
  convert hp using 1
  simp only [add_zero]
  ring

private lemma partialDeriv_inv_r {x : EuclideanSpace ℝ (Fin 4)} (hr : x 1 ≠ 0) :
    partialDeriv (fun z ↦ 1 / z 1) x 1 = -(1 / x 1 ^ 2) := by
  have hp1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).differentiableAt
  have hf : DifferentiableAt ℝ (fun z ↦ 1 / z 1) x := by
    simp_rw [one_div]
    exact hp1.fun_inv hr
  refine partialDeriv_eq_deriv_line hf 1 ?_
  have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div (hasDerivAt_shift (x 1))
    (by simpa using hr)
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, ↓reduceIte, mul_one]
  convert hd using 1
  simp only [add_zero]
  ring

private lemma partialDeriv_neg_sin_cos (x : EuclideanSpace ℝ (Fin 4)) :
    partialDeriv (fun z ↦ -Real.sin (z 2) * Real.cos (z 2)) x 2 =
      Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2 := by
  have hp2 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).differentiableAt
  have hf : DifferentiableAt ℝ (fun z ↦ -Real.sin (z 2) * Real.cos (z 2)) x :=
    hp2.sin.fun_neg.fun_mul hp2.cos
  refine partialDeriv_eq_deriv_line hf 2 ?_
  have hs := hasDerivAt_comp_shift (Real.hasDerivAt_sin (x 2))
  have hc := hasDerivAt_comp_shift (Real.hasDerivAt_cos (x 2))
  have hm := hs.fun_neg.fun_mul hc
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, ↓reduceIte, mul_one]
  convert hm using 1
  simp only [add_zero]
  ring

private lemma partialDeriv_cot {x : EuclideanSpace ℝ (Fin 4)} (hsin : Real.sin (x 2) ≠ 0) :
    partialDeriv (fun z ↦ Real.cos (z 2) / Real.sin (z 2)) x 2 = -(1 / Real.sin (x 2) ^ 2) := by
  have hp2 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).differentiableAt
  have hf : DifferentiableAt ℝ (fun z ↦ Real.cos (z 2) / Real.sin (z 2)) x := by
    simp_rw [div_eq_mul_inv]
    exact hp2.cos.fun_mul (hp2.sin.fun_inv hsin)
  refine partialDeriv_eq_deriv_line hf 2 ?_
  have hs := hasDerivAt_comp_shift (Real.hasDerivAt_sin (x 2))
  have hc := hasDerivAt_comp_shift (Real.hasDerivAt_cos (x 2))
  have hd := hc.fun_div hs (by simpa using hsin)
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, ↓reduceIte, mul_one]
  convert hd using 1
  simp only [add_zero]
  have h1 := Real.sin_sq_add_cos_sq (x 2)
  field_simp [hsin]
  linarith

private lemma partialDeriv_flrwChr_const
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) {lam mu nu sigma : Fin 4}
    (f : EuclideanSpace ℝ (Fin 4) → ℝ)
    (hf : ∀ z, DifferentiableAt ℝ a (z 0) → a (z 0) ≠ 0 → 1 - κ * z 1 ^ 2 ≠ 0 →
      z 1 ≠ 0 → Real.sin (z 2) ≠ 0 →
      baseChristoffel (flrwBaseMetric a κ) z lam mu nu = f z)
    (hc : ∀ s : ℝ, f (x + s • EuclideanSpace.single sigma 1) = f x) :
    partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z lam mu nu) x sigma = 0 := by
  rw [partialDeriv_congr (flrw_baseChristoffel_eventuallyEq_of ha2 ha hk hr hsin f hf) sigma]
  exact partialDeriv_const_on_coord hc

private lemma partialDeriv_flrwChr_zero
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) {lam mu nu : Fin 4}
    (hmem : (lam, mu, nu) ∉
      ({(0, 1, 1), (0, 2, 2), (0, 3, 3),
        (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 2, 2), (1, 3, 3),
        (2, 0, 2), (2, 2, 0), (2, 1, 2), (2, 2, 1), (2, 3, 3),
        (3, 0, 3), (3, 3, 0), (3, 1, 3), (3, 3, 1), (3, 2, 3), (3, 3, 2)} :
        Finset (Fin 4 × Fin 4 × Fin 4)))
    (sigma : Fin 4) :
    partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z lam mu nu) x sigma = 0 :=
  partialDeriv_flrwChr_const ha2 ha hk hr hsin (fun _ ↦ 0)
    (fun _ h1 h2 h3 h4 h5 ↦ baseChristoffel_flrw_eq_zero h1 h2 h3 h4 h5 hmem)
    (fun _ ↦ rfl)

private lemma partialDeriv_flrwChr_011_0
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 0 1 1) x 0 =
      (deriv a (x 0) ^ 2 + a (x 0) * deriv (deriv a) (x 0)) / (1 - κ * x 1 ^ 2) := by
  have heq := flrw_baseChristoffel_eventuallyEq_of ha2 ha hk hr hsin
    (fun z ↦ (1 / (1 - κ * z 1 ^ 2)) * (a (z 0) * deriv a (z 0)))
    (fun _ h1 h2 h3 h4 h5 ↦ by rw [baseChristoffel_flrw_011 h1 h2 h3 h4 h5]; ring)
  have hp1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).differentiableAt
  have hc1 : DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin 4) ↦ (1 : ℝ)) x :=
    differentiableAt_const _
  have hg : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ 1 / (1 - κ * z 1 ^ 2)) x := by
    simp_rw [one_div]
    exact (hc1.fun_sub ((hp1.fun_pow 2).const_mul κ)).fun_inv hk
  rw [partialDeriv_congr heq 0, partialDeriv_mul_deriv_t ha2 hg (fun s ↦ by simp)]
  ring

private lemma partialDeriv_flrwChr_022_0
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 0 2 2) x 0 =
      x 1 ^ 2 * (deriv a (x 0) ^ 2 + a (x 0) * deriv (deriv a) (x 0)) := by
  have heq := flrw_baseChristoffel_eventuallyEq_of ha2 ha hk hr hsin
    (fun z ↦ z 1 ^ 2 * (a (z 0) * deriv a (z 0)))
    (fun _ h1 h2 h3 h4 h5 ↦ by rw [baseChristoffel_flrw_022 h1 h2 h3 h4 h5]; ring)
  have hp1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).differentiableAt
  rw [partialDeriv_congr heq 0,
    partialDeriv_mul_deriv_t ha2 (hp1.fun_pow 2) (fun s ↦ by simp)]

private lemma partialDeriv_flrwChr_033_0
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 0 3 3) x 0 =
      x 1 ^ 2 * Real.sin (x 2) ^ 2 * (deriv a (x 0) ^ 2 + a (x 0) * deriv (deriv a) (x 0)) := by
  have heq := flrw_baseChristoffel_eventuallyEq_of ha2 ha hk hr hsin
    (fun z ↦ (z 1 ^ 2 * Real.sin (z 2) ^ 2) * (a (z 0) * deriv a (z 0)))
    (fun _ h1 h2 h3 h4 h5 ↦ by rw [baseChristoffel_flrw_033 h1 h2 h3 h4 h5]; ring)
  have hp1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).differentiableAt
  have hp2 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).differentiableAt
  have hd : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦
      z 1 ^ 2 * Real.sin (z 2) ^ 2) x :=
    (hp1.fun_pow 2).fun_mul (hp2.sin.fun_pow 2)
  rw [partialDeriv_congr heq 0, partialDeriv_mul_deriv_t ha2 hd (fun s ↦ by simp)]

private lemma partialDeriv_flrwChr_122_1
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 1 2 2) x 1 =
      -1 + 3 * κ * x 1 ^ 2 := by
  have heq := flrw_baseChristoffel_eventuallyEq_of ha2 ha hk hr hsin
    (fun z ↦ (-z 1 * (1 - κ * z 1 ^ 2)) * 1)
    (fun _ h1 h2 h3 h4 h5 ↦ by rw [baseChristoffel_flrw_122 h1 h2 h3 h4 h5]; ring)
  rw [partialDeriv_congr heq 1,
    partialDeriv_r_cubic κ (differentiableAt_const (1 : ℝ)) (fun _ ↦ rfl), mul_one]

private lemma partialDeriv_flrwChr_133_1
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 1 3 3) x 1 =
      (-1 + 3 * κ * x 1 ^ 2) * Real.sin (x 2) ^ 2 := by
  have heq := flrw_baseChristoffel_eventuallyEq_of ha2 ha hk hr hsin
    (fun z ↦ (-z 1 * (1 - κ * z 1 ^ 2)) * Real.sin (z 2) ^ 2)
    (fun _ h1 h2 h3 h4 h5 ↦ baseChristoffel_flrw_133 h1 h2 h3 h4 h5)
  have hp2 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).differentiableAt
  rw [partialDeriv_congr heq 1,
    partialDeriv_r_cubic κ (hp2.sin.fun_pow 2) (fun s ↦ by simp)]

private lemma partialDeriv_flrwChr_233_2
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 2 3 3) x 2 =
      Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2 := by
  have heq := flrw_baseChristoffel_eventuallyEq_of ha2 ha hk hr hsin
    (fun z ↦ -Real.sin (z 2) * Real.cos (z 2))
    (fun _ h1 h2 h3 h4 h5 ↦ baseChristoffel_flrw_233 h1 h2 h3 h4 h5)
  rw [partialDeriv_congr heq 2, partialDeriv_neg_sin_cos x]

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

/-- `(0, 0)` component of the 4D FLRW base Ricci tensor: `K_{00} = -3 a'' / a`. -/
theorem baseRicci_flrw_00
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseRicci (flrwBaseMetric a κ) x 0 0 = -3 * deriv (deriv a) (x 0) / a (x 0) := by
  have hdiff := ha2.differentiableAt (by norm_num)
  have h000 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 0 0 0) x 0 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 0
  have h100 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 1 0 0) x 1 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 1
  have h200 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 2 0 0) x 2 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 2
  have h300 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 3 0 0) x 3 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 3
  have h110 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 1 1 0) x 0 =
      (deriv (deriv a) (x 0) * a (x 0) - deriv a (x 0) ^ 2) / a (x 0) ^ 2 := by
    rw [partialDeriv_congr (flrw_baseChristoffel_eventuallyEq_of ha2 ha hk hr hsin
      (fun z ↦ deriv a (z 0) / a (z 0)) (fun _ h1 h2 h3 h4 h5 ↦
        baseChristoffel_flrw_110 h1 h2 h3 h4 h5)) 0]
    exact partialDeriv_div_a_t ha2 ha
  have h220 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 2 2 0) x 0 =
      (deriv (deriv a) (x 0) * a (x 0) - deriv a (x 0) ^ 2) / a (x 0) ^ 2 := by
    rw [partialDeriv_congr (flrw_baseChristoffel_eventuallyEq_of ha2 ha hk hr hsin
      (fun z ↦ deriv a (z 0) / a (z 0)) (fun _ h1 h2 h3 h4 h5 ↦
        baseChristoffel_flrw_220 h1 h2 h3 h4 h5)) 0]
    exact partialDeriv_div_a_t ha2 ha
  have h330 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 3 3 0) x 0 =
      (deriv (deriv a) (x 0) * a (x 0) - deriv a (x 0) ^ 2) / a (x 0) ^ 2 := by
    rw [partialDeriv_congr (flrw_baseChristoffel_eventuallyEq_of ha2 ha hk hr hsin
      (fun z ↦ deriv a (z 0) / a (z 0)) (fun _ h1 h2 h3 h4 h5 ↦
        baseChristoffel_flrw_330 h1 h2 h3 h4 h5)) 0]
    exact partialDeriv_div_a_t ha2 ha
  rw [baseRicci_def, Fin.sum_univ_four]
  simp only [baseRiemannK_def, Fin.sum_univ_four]
  rw [h000, h100, h200, h300, h110, h220, h330]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]
  field_simp [ha]
  ring

/-- `(1, 1)` component of the 4D FLRW base Ricci tensor:
`K_{11} = (a a'' + 2 a'² + 2 κ) / (1 - κ r²)`. -/
theorem baseRicci_flrw_11
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseRicci (flrwBaseMetric a κ) x 1 1 =
      (a (x 0) * deriv (deriv a) (x 0) + 2 * deriv a (x 0) ^ 2 + 2 * κ) /
        (1 - κ * x 1 ^ 2) := by
  have hdiff := ha2.differentiableAt (by norm_num)
  have h011 := partialDeriv_flrwChr_011_0 ha2 ha hk hr hsin
  have h001 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 0 0 1) x 1 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 1
  have h211 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 2 1 1) x 2 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 2
  have h311 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 3 1 1) x 3 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 3
  have h221 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 2 2 1) x 1 =
      -(1 / x 1 ^ 2) := by
    rw [partialDeriv_congr (flrw_baseChristoffel_eventuallyEq_of ha2 ha hk hr hsin
      (fun z ↦ 1 / z 1) (fun _ h1 h2 h3 h4 h5 ↦ baseChristoffel_flrw_221 h1 h2 h3 h4 h5)) 1]
    exact partialDeriv_inv_r hr
  have h331 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 3 3 1) x 1 =
      -(1 / x 1 ^ 2) := by
    rw [partialDeriv_congr (flrw_baseChristoffel_eventuallyEq_of ha2 ha hk hr hsin
      (fun z ↦ 1 / z 1) (fun _ h1 h2 h3 h4 h5 ↦ baseChristoffel_flrw_331 h1 h2 h3 h4 h5)) 1]
    exact partialDeriv_inv_r hr
  rw [baseRicci_def, Fin.sum_univ_four]
  simp only [baseRiemannK_def, Fin.sum_univ_four]
  rw [h011, h001, h211, h311, h221, h331, sub_self]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]
  field_simp [ha, hk, hr]
  ring

/-- `(2, 2)` component of the 4D FLRW base Ricci tensor:
`K_{22} = r² (a a'' + 2 a'² + 2 κ)`. -/
theorem baseRicci_flrw_22
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseRicci (flrwBaseMetric a κ) x 2 2 =
      x 1 ^ 2 * (a (x 0) * deriv (deriv a) (x 0) + 2 * deriv a (x 0) ^ 2 + 2 * κ) := by
  have hdiff := ha2.differentiableAt (by norm_num)
  have h022 := partialDeriv_flrwChr_022_0 ha2 ha hk hr hsin
  have h122 := partialDeriv_flrwChr_122_1 ha2 ha hk hr hsin
  have h002 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 0 0 2) x 2 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 2
  have h112 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 1 1 2) x 2 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 2
  have h222 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 2 2 2) x 2 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 2
  have h322 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 3 2 2) x 3 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 3
  have h332 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 3 3 2) x 2 =
      -(1 / Real.sin (x 2) ^ 2) := by
    rw [partialDeriv_congr (flrw_baseChristoffel_eventuallyEq_of ha2 ha hk hr hsin
      (fun z ↦ Real.cos (z 2) / Real.sin (z 2))
      (fun _ h1 h2 h3 h4 h5 ↦ baseChristoffel_flrw_332 h1 h2 h3 h4 h5)) 2]
    exact partialDeriv_cot hsin
  rw [baseRicci_def, Fin.sum_univ_four]
  simp only [baseRiemannK_def, Fin.sum_univ_four]
  rw [h022, h122, h002, h112, h222, h322, h332]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]
  have hk' : 1 - x 1 ^ 2 * κ ≠ 0 := by rwa [mul_comm]
  have hcos2 : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  field_simp [ha, hk, hk', hr, hsin]
  rw [hcos2]
  ring

/-- `(3, 3)` component of the 4D FLRW base Ricci tensor:
`K_{33} = r² sin²θ (a a'' + 2 a'² + 2 κ)`. -/
theorem baseRicci_flrw_33
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseRicci (flrwBaseMetric a κ) x 3 3 =
      x 1 ^ 2 * Real.sin (x 2) ^ 2 *
        (a (x 0) * deriv (deriv a) (x 0) + 2 * deriv a (x 0) ^ 2 + 2 * κ) := by
  have hdiff := ha2.differentiableAt (by norm_num)
  have h033 := partialDeriv_flrwChr_033_0 ha2 ha hk hr hsin
  have h133 := partialDeriv_flrwChr_133_1 ha2 ha hk hr hsin
  have h233 := partialDeriv_flrwChr_233_2 ha2 ha hk hr hsin
  have h003 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 0 0 3) x 3 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 3
  have h113 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 1 1 3) x 3 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 3
  have h223 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 2 2 3) x 3 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 3
  have h333 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 3 3 3) x 3 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 3
  rw [baseRicci_def, Fin.sum_univ_four]
  simp only [baseRiemannK_def, Fin.sum_univ_four]
  rw [h033, h133, h233, h003, h113, h223, h333]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]
  have hk' : 1 - x 1 ^ 2 * κ ≠ 0 := by rwa [mul_comm]
  field_simp [ha, hk, hk', hr, hsin]
  ring

private lemma baseRicci_flrw_0_pos
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) {rho : Fin 4} (hrho : rho ≠ 0) :
    baseRicci (flrwBaseMetric a κ) x 0 rho = 0 := by
  have hdiff := ha2.differentiableAt (by norm_num)
  have h0r0 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 0 rho 0) x 0 = 0 := by
    rcases fin4_cases rho with rfl | rfl | rfl | rfl
    · exact absurd rfl hrho
    · exact partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 0
    · exact partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 0
    · exact partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 0
  have h1r0 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 1 rho 0) x 1 = 0 := by
    rcases fin4_cases rho with rfl | rfl | rfl | rfl
    · exact absurd rfl hrho
    · exact partialDeriv_flrwChr_const ha2 ha hk hr hsin
        (fun z ↦ deriv a (z 0) / a (z 0))
        (fun _ h1 h2 h3 h4 h5 ↦ baseChristoffel_flrw_110 h1 h2 h3 h4 h5) (fun _ ↦ by simp)
    · exact partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 1
    · exact partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 1
  have h2r0 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 2 rho 0) x 2 = 0 := by
    rcases fin4_cases rho with rfl | rfl | rfl | rfl
    · exact absurd rfl hrho
    · exact partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 2
    · exact partialDeriv_flrwChr_const ha2 ha hk hr hsin
        (fun z ↦ deriv a (z 0) / a (z 0))
        (fun _ h1 h2 h3 h4 h5 ↦ baseChristoffel_flrw_220 h1 h2 h3 h4 h5) (fun _ ↦ by simp)
    · exact partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 2
  have h3r0 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 3 rho 0) x 3 = 0 := by
    rcases fin4_cases rho with rfl | rfl | rfl | rfl
    · exact absurd rfl hrho
    · exact partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 3
    · exact partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 3
    · exact partialDeriv_flrwChr_const ha2 ha hk hr hsin
        (fun z ↦ deriv a (z 0) / a (z 0))
        (fun _ h1 h2 h3 h4 h5 ↦ baseChristoffel_flrw_330 h1 h2 h3 h4 h5) (fun _ ↦ by simp)
  have h000 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 0 0 0) x rho = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) rho
  have h110 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 1 1 0) x rho = 0 :=
    partialDeriv_flrwChr_const ha2 ha hk hr hsin (fun z ↦ deriv a (z 0) / a (z 0))
      (fun _ h1 h2 h3 h4 h5 ↦ baseChristoffel_flrw_110 h1 h2 h3 h4 h5) (fun _ ↦ by
        rcases fin4_cases rho with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hrho | simp)
  have h220 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 2 2 0) x rho = 0 :=
    partialDeriv_flrwChr_const ha2 ha hk hr hsin (fun z ↦ deriv a (z 0) / a (z 0))
      (fun _ h1 h2 h3 h4 h5 ↦ baseChristoffel_flrw_220 h1 h2 h3 h4 h5) (fun _ ↦ by
        rcases fin4_cases rho with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hrho | simp)
  have h330 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 3 3 0) x rho = 0 :=
    partialDeriv_flrwChr_const ha2 ha hk hr hsin (fun z ↦ deriv a (z 0) / a (z 0))
      (fun _ h1 h2 h3 h4 h5 ↦ baseChristoffel_flrw_330 h1 h2 h3 h4 h5) (fun _ ↦ by
        rcases fin4_cases rho with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hrho | simp)
  rw [baseRicci_def, Fin.sum_univ_four]
  simp only [baseRiemannK_def, Fin.sum_univ_four]
  rw [h0r0, h1r0, h2r0, h3r0, h000, h110, h220, h330]
  rcases fin4_cases rho with rfl | rfl | rfl | rfl
  · exact absurd rfl hrho
  · simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring
  · simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring
  · simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

private lemma baseRicci_flrw_1_23
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) {rho : Fin 4} (hrho : rho = 2 ∨ rho = 3) :
    baseRicci (flrwBaseMetric a κ) x 1 rho = 0 := by
  have hdiff := ha2.differentiableAt (by norm_num)
  have h0r1 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 0 rho 1) x 0 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by rcases hrho with rfl | rfl <;> decide) 0
  have h1r1 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 1 rho 1) x 1 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by rcases hrho with rfl | rfl <;> decide) 1
  have h2r1 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 2 rho 1) x 2 = 0 := by
    rcases hrho with rfl | rfl
    · exact partialDeriv_flrwChr_const ha2 ha hk hr hsin (fun z ↦ 1 / z 1)
        (fun _ h1 h2 h3 h4 h5 ↦ baseChristoffel_flrw_221 h1 h2 h3 h4 h5) (fun _ ↦ by simp)
    · exact partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 2
  have h3r1 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 3 rho 1) x 3 = 0 := by
    rcases hrho with rfl | rfl
    · exact partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 3
    · exact partialDeriv_flrwChr_const ha2 ha hk hr hsin (fun z ↦ 1 / z 1)
        (fun _ h1 h2 h3 h4 h5 ↦ baseChristoffel_flrw_331 h1 h2 h3 h4 h5) (fun _ ↦ by simp)
  have h001 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 0 0 1) x rho = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) rho
  have h111 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 1 1 1) x rho = 0 :=
    partialDeriv_flrwChr_const ha2 ha hk hr hsin (fun z ↦ κ * z 1 / (1 - κ * z 1 ^ 2))
      (fun _ h1 h2 h3 h4 h5 ↦ baseChristoffel_flrw_111 h1 h2 h3 h4 h5)
      (fun _ ↦ by rcases hrho with rfl | rfl <;> simp)
  have h221 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 2 2 1) x rho = 0 :=
    partialDeriv_flrwChr_const ha2 ha hk hr hsin (fun z ↦ 1 / z 1)
      (fun _ h1 h2 h3 h4 h5 ↦ baseChristoffel_flrw_221 h1 h2 h3 h4 h5)
      (fun _ ↦ by rcases hrho with rfl | rfl <;> simp)
  have h331 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 3 3 1) x rho = 0 :=
    partialDeriv_flrwChr_const ha2 ha hk hr hsin (fun z ↦ 1 / z 1)
      (fun _ h1 h2 h3 h4 h5 ↦ baseChristoffel_flrw_331 h1 h2 h3 h4 h5)
      (fun _ ↦ by rcases hrho with rfl | rfl <;> simp)
  rw [baseRicci_def, Fin.sum_univ_four]
  simp only [baseRiemannK_def, Fin.sum_univ_four]
  rw [h0r1, h1r1, h2r1, h3r1, h001, h111, h221, h331]
  rcases hrho with rfl | rfl <;>
    (simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring)

private lemma baseRicci_flrw_2_3
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseRicci (flrwBaseMetric a κ) x 2 3 = 0 := by
  have hdiff := ha2.differentiableAt (by norm_num)
  have h032 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 0 3 2) x 0 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 0
  have h132 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 1 3 2) x 1 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 1
  have h232 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 2 3 2) x 2 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 2
  have h332 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 3 3 2) x 3 = 0 :=
    partialDeriv_flrwChr_const ha2 ha hk hr hsin
      (fun z ↦ Real.cos (z 2) / Real.sin (z 2))
      (fun _ h1 h2 h3 h4 h5 ↦ baseChristoffel_flrw_332 h1 h2 h3 h4 h5) (fun _ ↦ by simp)
  have h002 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 0 0 2) x 3 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 3
  have h112 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 1 1 2) x 3 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 3
  have h222 : partialDeriv (fun z ↦ baseChristoffel (flrwBaseMetric a κ) z 2 2 2) x 3 = 0 :=
    partialDeriv_flrwChr_zero ha2 ha hk hr hsin (by decide) 3
  rw [baseRicci_def, Fin.sum_univ_four]
  simp only [baseRiemannK_def, Fin.sum_univ_four]
  rw [h032, h132, h232, h332, h002, h112, h222]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]
  ring

/-- Off-diagonal components of the 4D FLRW base Ricci tensor vanish (`K_{νρ} = 0` for `ν ≠ ρ`). -/
theorem baseRicci_flrw_of_ne
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) {nu rho : Fin 4} (hne : nu ≠ rho) :
    baseRicci (flrwBaseMetric a κ) x nu rho = 0 := by
  have hsymm : ∀ nu' rho',
      baseRicci (flrwBaseMetric a κ) x nu' rho' = baseRicci (flrwBaseMetric a κ) x rho' nu' :=
    baseRicci_symm (contDiffAt_flrwBaseMetric ha2 hk)
      (flrwBaseMetric_eventually_isSymm a κ x) (flrwBaseMetric_nondegenerate ha hk hr hsin)
  rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases rho with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · exact baseRicci_flrw_0_pos ha2 ha hk hr hsin (by decide)
  · exact baseRicci_flrw_0_pos ha2 ha hk hr hsin (by decide)
  · exact baseRicci_flrw_0_pos ha2 ha hk hr hsin (by decide)
  · rw [hsymm]; exact baseRicci_flrw_0_pos ha2 ha hk hr hsin (by decide)
  · exact absurd rfl hne
  · exact baseRicci_flrw_1_23 ha2 ha hk hr hsin (Or.inl rfl)
  · exact baseRicci_flrw_1_23 ha2 ha hk hr hsin (Or.inr rfl)
  · rw [hsymm]; exact baseRicci_flrw_0_pos ha2 ha hk hr hsin (by decide)
  · rw [hsymm]; exact baseRicci_flrw_1_23 ha2 ha hk hr hsin (Or.inl rfl)
  · exact absurd rfl hne
  · exact baseRicci_flrw_2_3 ha2 ha hk hr hsin
  · rw [hsymm]; exact baseRicci_flrw_0_pos ha2 ha hk hr hsin (by decide)
  · rw [hsymm]; exact baseRicci_flrw_1_23 ha2 ha hk hr hsin (Or.inr rfl)
  · rw [hsymm]; exact baseRicci_flrw_2_3 ha2 ha hk hr hsin
  · exact absurd rfl hne

/-- Base scalar curvature of the 4D FLRW metric:
`K = 6 (a'' / a + (a' / a)² + κ / a²)`. -/
theorem baseScalarK_flrw
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    baseScalarK (flrwBaseMetric a κ) x =
      6 * (deriv (deriv a) (x 0) / a (x 0) + (deriv a (x 0) / a (x 0)) ^ 2 +
        κ / a (x 0) ^ 2) := by
  rw [baseScalarK_def, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, flrwMetricInv_zero_zero ha hk hr hsin,
    flrwMetricInv_one_one ha hk hr hsin, flrwMetricInv_two_two ha hk hr hsin,
    flrwMetricInv_three_three ha hk hr hsin,
    flrwMetricInv_of_ne ha hk hr hsin (by decide : (0 : Fin 4) ≠ 1),
    flrwMetricInv_of_ne ha hk hr hsin (by decide : (0 : Fin 4) ≠ 2),
    flrwMetricInv_of_ne ha hk hr hsin (by decide : (0 : Fin 4) ≠ 3),
    flrwMetricInv_of_ne ha hk hr hsin (by decide : (1 : Fin 4) ≠ 0),
    flrwMetricInv_of_ne ha hk hr hsin (by decide : (1 : Fin 4) ≠ 2),
    flrwMetricInv_of_ne ha hk hr hsin (by decide : (1 : Fin 4) ≠ 3),
    flrwMetricInv_of_ne ha hk hr hsin (by decide : (2 : Fin 4) ≠ 0),
    flrwMetricInv_of_ne ha hk hr hsin (by decide : (2 : Fin 4) ≠ 1),
    flrwMetricInv_of_ne ha hk hr hsin (by decide : (2 : Fin 4) ≠ 3),
    flrwMetricInv_of_ne ha hk hr hsin (by decide : (3 : Fin 4) ≠ 0),
    flrwMetricInv_of_ne ha hk hr hsin (by decide : (3 : Fin 4) ≠ 1),
    flrwMetricInv_of_ne ha hk hr hsin (by decide : (3 : Fin 4) ≠ 2),
    zero_mul, add_zero, zero_add]
  rw [baseRicci_flrw_00 ha2 ha hk hr hsin, baseRicci_flrw_11 ha2 ha hk hr hsin,
    baseRicci_flrw_22 ha2 ha hk hr hsin, baseRicci_flrw_33 ha2 ha hk hr hsin]
  have hk' : 1 - x 1 ^ 2 * κ ≠ 0 := by rwa [mul_comm]
  field_simp [ha, hk, hk', hr, hsin]
  ring

end FLRWBaseRicci

end Papers.arxiv_2308_13308

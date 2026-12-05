module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, Aya
   Mohammad Abdelhaq, "New vistas on the Laplace-Runge-Lenz vector", arXiv:2305.04229,
   https://arxiv.org/abs/2305.04229, DOI: https://doi.org/10.1016/j.revip.2023.100084. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Geometry.Lorentzian.TrappedSurface
public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import Papers.arxiv_2305_04229.CubicInverseLRL
public import Papers.arxiv_2305_04229.KeplerHarmonic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Relativistic Laplace–Runge–Lenz Vectors and Schwarzschild–(Anti-)de Sitter Metrics

Formalization of Sections 4.5, 4.6, and Appendix A of Batic, Nowakowski, and Abdelhaq, *"New
vistas on the Laplace–Runge–Lenz vector"* (`arXiv:2305.04229`), using standard Lean axioms:
- Section 4.5: Schwarzschild diagonal metric (connected to `TauCeti.Manifold.schwarzschildLapse`),
  equatorial massive/massless radial equations, identification with `V_eff_cubicInv` yielding a
  proper-time GR LRL vector, and the photon-sphere maximum at `r = 3 G_N M / c²`.
- Section 4.6: Minkowski metric `TauCeti.Manifold.minkowskiBilin4`, special relativistic Coulomb
  four-force equations, conserved `L` and `ℰ`, effective Kepler correspondence for `L² > k²`,
  and conserved proper-time SR Coulomb LRL vector.
- Appendix A: Einstein–Λ tensor, FLRW metric and Friedmann + continuity equations, cosmological
  density/length-scale relations, Kottler/SdS metric and Newtonian potential, weak-field bounds,
  critical radius `r_max = (3 r_s r_Λ²)^(1/3)`, and confining SAdS potential.

Source correspondence (`Marek_main5.tex`): `\label{geo1}`–
`\label{SPGR}` (`L1597-1640`), `\label{N2}`–`\label{ab}` (`L1642-1738`), `\label{eq:2}`–
`\label{max}` and SAdS (`L2080-2260`).

Source discrepancies formalized here:
- `\label{N2}` (`L1652`): prints `p^μ = m₀ d²x^μ/dτ²` instead of `m₀ dx^μ/dτ`
  (`erratum_sr_fourVelocity_not_second_deriv`).
- `\label{eq:65}` (`L2201`): prints `-r_s L² / (2 r³)` instead of `-r_s L² / r³`
  (`erratum_kottler_Ueff_half_factor`).
-/

public section

namespace Papers.arxiv_2305_04229

open scoped InnerProductSpace Real Topology
open Filter Set TauCeti.Manifold

section
local notation "Vec3" => EuclideanSpace ℝ (Fin 3)
local notation "Vec4" => EuclideanSpace ℝ (Fin 4)

/-- Diagonal symmetric bilinear form on `ℝ⁴` with diagonal entries `(d₀, d₁, d₂, d₃)`. -/
noncomputable def diagBilin4 (d₀ d₁ d₂ d₃ : ℝ) : LinearMap.BilinForm ℝ Vec4 :=
  (d₀ • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))) +
    d₁ • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))) +
    d₂ • ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))) +
    d₃ • ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)))).toBilinForm

theorem diagBilin4_def :
    diagBilin4 = fun d₀ d₁ d₂ d₃ ↦
      (d₀ • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))) +
        d₁ • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))) +
        d₂ • ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))) +
        d₃ • ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)))).toBilinForm := by rfl

@[simp, grind =] theorem diagBilin4_apply (d₀ d₁ d₂ d₃ : ℝ) (u v : Vec4) :
    diagBilin4 d₀ d₁ d₂ d₃ u v =
      d₀ * (u 0 * v 0) + d₁ * (u 1 * v 1) + d₂ * (u 2 * v 2) + d₃ * (u 3 * v 3) := by
  simp [diagBilin4, ContinuousLinearMap.toBilinForm_apply]

theorem diagBilin4_isSymm (d₀ d₁ d₂ d₃ : ℝ) : (diagBilin4 d₀ d₁ d₂ d₃).IsSymm :=
  ⟨fun u v ↦ by rw [diagBilin4_apply, diagBilin4_apply]; ring⟩

/-! ### Section 1 (Sec 4.5): Schwarzschild Metric, GR Radial Equation, and Photon Sphere -/

/-- Schwarzschild metric lapse `B(r) = 1 - 2 G_N M / (c² r)` `(1615)`, linked to
`TauCeti.Manifold.schwarzschildLapse`. -/
noncomputable def schwarzschildB (G_N M c r : ℝ) : ℝ :=
  schwarzschildLapse (G_N * M / c ^ 2) 0 r
theorem schwarzschildB_def :
    schwarzschildB = fun G_N M c r ↦ schwarzschildLapse (G_N * M / c ^ 2) 0 r := by rfl
@[simp, grind =] theorem schwarzschildB_apply (G_N M c r : ℝ) :
    schwarzschildB G_N M c r = schwarzschildLapse (G_N * M / c ^ 2) 0 r := by rfl

private theorem schwarzschildLapse_val (M t r : ℝ) :
    schwarzschildLapse M t r = 1 - 2 * M / r := rfl

/-- Explicit rational formula `B(r) = 1 - 2 G_N M / (c² r)` for `schwarzschildB`. -/
theorem schwarzschildB_eq (G_N M c r : ℝ) :
    schwarzschildB G_N M c r = 1 - 2 * G_N * M / (c ^ 2 * r) := by
  rw [schwarzschildB_apply, schwarzschildLapse_val]; ring

/-- Radial metric factor `A(r) = B(r)⁻¹` `(1615)`. -/
noncomputable def schwarzschildA (G_N M c r : ℝ) : ℝ := (schwarzschildB G_N M c r)⁻¹
theorem schwarzschildA_def :
    schwarzschildA = fun G_N M c r ↦ (schwarzschildB G_N M c r)⁻¹ := by rfl
@[simp, grind =] theorem schwarzschildA_apply (G_N M c r : ℝ) :
    schwarzschildA G_N M c r = (schwarzschildB G_N M c r)⁻¹ := by rfl

/-- Schwarzschild diagonal metric bilinear form `(1614)` in coordinates `(t, r, θ, φ)` with
signature `(+,-,-,-)`. -/
noncomputable def schwarzschildBilin (G_N M c r θ : ℝ) : LinearMap.BilinForm ℝ Vec4 :=
  diagBilin4 (schwarzschildB G_N M c r * c ^ 2) (-schwarzschildA G_N M c r)
    (-(r ^ 2)) (-(r ^ 2 * Real.sin θ ^ 2))
theorem schwarzschildBilin_def :
    schwarzschildBilin = fun G_N M c r θ ↦
      diagBilin4 (schwarzschildB G_N M c r * c ^ 2) (-schwarzschildA G_N M c r)
        (-(r ^ 2)) (-(r ^ 2 * Real.sin θ ^ 2)) := by rfl
@[simp, grind =] theorem schwarzschildBilin_apply (G_N M c r θ : ℝ) (u v : Vec4) :
    schwarzschildBilin G_N M c r θ u v =
      schwarzschildB G_N M c r * c ^ 2 * (u 0 * v 0) -
        schwarzschildA G_N M c r * (u 1 * v 1) -
        r ^ 2 * (u 2 * v 2) - r ^ 2 * Real.sin θ ^ 2 * (u 3 * v 3) := by
  rw [schwarzschildBilin, diagBilin4_apply]; ring

/-- Symmetry of the Schwarzschild bilinear form. -/
theorem schwarzschildBilin_isSymm (G_N M c r θ : ℝ) :
    (schwarzschildBilin G_N M c r θ).IsSymm := diagBilin4_isSymm _ _ _ _

/-- Massive Schwarzschild effective potential `(1625)`. -/
noncomputable def V_eff_GR_massive (G_N M c ℓ r : ℝ) : ℝ :=
  ℓ ^ 2 / (2 * r ^ 2) - G_N * M / r - G_N * M * ℓ ^ 2 / (c ^ 2 * r ^ 3)
theorem V_eff_GR_massive_def :
    V_eff_GR_massive = fun G_N M c ℓ r ↦
      ℓ ^ 2 / (2 * r ^ 2) - G_N * M / r - G_N * M * ℓ ^ 2 / (c ^ 2 * r ^ 3) := by rfl
@[simp, grind =] theorem V_eff_GR_massive_apply (G_N M c ℓ r : ℝ) :
    V_eff_GR_massive G_N M c ℓ r =
      ℓ ^ 2 / (2 * r ^ 2) - G_N * M / r - G_N * M * ℓ ^ 2 / (c ^ 2 * r ^ 3) := by rfl

/-- Massless Schwarzschild effective potential `(1626)`. -/
noncomputable def V_eff_GR_massless (G_N M c ℓ r : ℝ) : ℝ :=
  ℓ ^ 2 / (2 * r ^ 2) - G_N * M * ℓ ^ 2 / (c ^ 2 * r ^ 3)
theorem V_eff_GR_massless_def :
    V_eff_GR_massless = fun G_N M c ℓ r ↦
      ℓ ^ 2 / (2 * r ^ 2) - G_N * M * ℓ ^ 2 / (c ^ 2 * r ^ 3) := by rfl
@[simp, grind =] theorem V_eff_GR_massless_apply (G_N M c ℓ r : ℝ) :
    V_eff_GR_massless G_N M c ℓ r =
      ℓ ^ 2 / (2 * r ^ 2) - G_N * M * ℓ ^ 2 / (c ^ 2 * r ^ 3) := by rfl

/-- Equatorial massive Schwarzschild geodesic radial equation `(1619)`, `(1625)`: from
`g(u, u) = c²`, `u 2 = 0`, `E_kill = B(r) * u 0`, and `ℓ = r² * u 3`. -/
theorem schwarzschild_radial_eq_massive {G_N M c r E_kill ℓ : ℝ} {u : Vec4}
    (hc : c ≠ 0) (hr : r ≠ 0) (hB : schwarzschildB G_N M c r ≠ 0)
    (heq : u 2 = 0) (hE : E_kill = schwarzschildB G_N M c r * u 0)
    (hℓ : ℓ = r ^ 2 * u 3) (hgeo : schwarzschildBilin G_N M c r (π / 2) u u = c ^ 2) :
    u 1 ^ 2 / 2 + V_eff_GR_massive G_N M c ℓ r = c ^ 2 * (E_kill ^ 2 - 1) / 2 := by
  rw [schwarzschildBilin_apply, Real.sin_pi_div_two, one_pow, mul_one, heq,
    schwarzschildA_apply] at hgeo
  have hu0 : u 0 = E_kill / schwarzschildB G_N M c r := by
    rw [eq_div_iff hB]; linarith
  have hu3 : u 3 = ℓ / r ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 hr)]; linarith
  rw [hu0, hu3] at hgeo
  have hmul : c ^ 2 * E_kill ^ 2 - u 1 ^ 2 -
      schwarzschildB G_N M c r * (ℓ ^ 2 / r ^ 2) = schwarzschildB G_N M c r * c ^ 2 := by
    have := congrArg (schwarzschildB G_N M c r * ·) hgeo
    field_simp [hB, hr] at this ⊢; linarith
  rw [schwarzschildB_eq] at hmul
  rw [V_eff_GR_massive_apply]
  field_simp [hc, hr] at hmul ⊢; linarith

/-- Equatorial massless Schwarzschild geodesic radial equation `(1619)`, `(1626)`: from
`g(u, u) = 0`, `u 2 = 0`, `E_kill = B(r) * u 0`, and `ℓ = r² * u 3`. -/
theorem schwarzschild_radial_eq_massless {G_N M c r E_kill ℓ : ℝ} {u : Vec4}
    (hc : c ≠ 0) (hr : r ≠ 0) (hB : schwarzschildB G_N M c r ≠ 0)
    (heq : u 2 = 0) (hE : E_kill = schwarzschildB G_N M c r * u 0)
    (hℓ : ℓ = r ^ 2 * u 3) (hgeo : schwarzschildBilin G_N M c r (π / 2) u u = 0) :
    u 1 ^ 2 / 2 + V_eff_GR_massless G_N M c ℓ r = c ^ 2 * E_kill ^ 2 / 2 := by
  rw [schwarzschildBilin_apply, Real.sin_pi_div_two, one_pow, mul_one, heq,
    schwarzschildA_apply] at hgeo
  have hu0 : u 0 = E_kill / schwarzschildB G_N M c r := by
    rw [eq_div_iff hB]; linarith
  have hu3 : u 3 = ℓ / r ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 hr)]; linarith
  rw [hu0, hu3] at hgeo
  have hmul : c ^ 2 * E_kill ^ 2 - u 1 ^ 2 -
      schwarzschildB G_N M c r * (ℓ ^ 2 / r ^ 2) = 0 := by
    have := congrArg (schwarzschildB G_N M c r * ·) hgeo
    field_simp [hB, hr] at this ⊢; linarith
  rw [schwarzschildB_eq] at hmul
  rw [V_eff_GR_massless_apply]
  field_simp [hc, hr] at hmul ⊢; linarith

/-- Identification `(1634)-(1635)` of `V_eff_GR_massive` with `V_eff_cubicInv` for
`k = G_N M` and `B = G_N M ℓ² / c²`. -/
theorem V_eff_GR_massive_eq_cubicInv (G_N M c ℓ r : ℝ) :
    V_eff_GR_massive G_N M c ℓ r =
      V_eff_cubicInv ℓ (G_N * M) (G_N * M * ℓ ^ 2 / c ^ 2) r := by
  rw [V_eff_GR_massive_apply, V_eff_cubicInv_apply]; ring

/-- Proper-time conservation and modulus of the GR Schwarzschild LRL vector (`L1637-1640`),
obtained by specializing `cubicInv_LRL_conserved_and_modulus` to `k = G_N M`,
`B = G_N M ℓ² / c²`, `m = 1`. -/
theorem schwarzschild_LRL_conserved_and_modulus {G_N M c ℓ ℰ r₀ r₁ r₂ c₁ c₂ : ℝ}
    (hℓ : 0 < ℓ) (hE : ℰ < 0) (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁)
    (hQ : ∀ u, Q_cubicInv (G_N * M) ℓ (G_N * M * ℓ ^ 2 / c ^ 2) ℰ u =
      2 * |ℰ| * (u - r₀) * (u - r₁) * (r₂ - u))
    {f : ℝ → ℝ} {r r' r'' : ℝ → Vec3} {τ : ℝ} (hr : HasDerivAt r (r' τ) τ)
    (hr' : HasDerivAt r' (r'' τ) τ) (hNL : (1 : ℝ) • r'' τ = (f ‖r τ‖ / ‖r τ‖) • r τ)
    (hℓ_eq : ℓ = ‖specAngMomVec (r τ) (r' τ)‖)
    (hf : f ‖r τ‖ = -(V_eff'_cubicInv ℓ (G_N * M) (G_N * M * ℓ ^ 2 / c ^ 2) ‖r τ‖ +
      ℓ ^ 2 / ‖r τ‖ ^ 3))
    (hEn : radialSpeed (r τ) (r' τ) ^ 2 / 2 + V_eff_GR_massive G_N M c ℓ ‖r τ‖ = ℰ)
    (hmem : ‖r τ‖ ∈ Ioo r₁ r₂) :
    HasDerivAt (fun s ↦ genLRL (gLin_repaired_cubicInv r₀ r₁ r₂ ℓ ℰ c₁ c₂)
      (hLin_cubicInv (G_N * M) ℓ (G_N * M * ℓ ^ 2 / c ^ 2) ℰ r₀ r₁ r₂ c₁ c₂) (r s) (r' s)) 0 τ ∧
    ‖genLRL (gLin_repaired_cubicInv r₀ r₁ r₂ ℓ ℰ c₁ c₂)
      (hLin_cubicInv (G_N * M) ℓ (G_N * M * ℓ ^ 2 / c ^ 2) ℰ r₀ r₁ r₂ c₁ c₂) (r τ) (r' τ)‖ ^ 2 =
      (c₁ ^ 2 + c₂ ^ 2) * ℓ ^ 2 := by
  rw [V_eff_GR_massive_eq_cubicInv] at hEn
  have hres := cubicInv_LRL_conserved_and_modulus (m := 1) (c₁ := c₁) (c₂ := c₂) one_ne_zero
    hℓ hE hr₀ hr₀₁ hQ hr hr' hNL hℓ_eq (by simpa using hf) hEn hmem
  exact ⟨hres.1, hres.2.1⟩

/-- Massless photon-sphere analysis (`L1640`): `V_eff_GR_massless` has derivative
`ℓ² (3 G_N M / c² - r) / r⁴`, is strictly increasing on `(0, 3 G_N M / c²]` and strictly
decreasing on `[3 G_N M / c², ∞)`, and attains its unique global maximum on `(0, ∞)` at
`r_ph = 3 G_N M / c²` with value `ℓ² c⁴ / (54 G_N² M²)`. -/
theorem V_eff_GR_massless_photonSphere_max {G_N M c ℓ : ℝ} (hG : 0 < G_N) (hM : 0 < M)
    (hc : c ≠ 0) (hℓ : ℓ ≠ 0) :
    let r_ph := 3 * G_N * M / c ^ 2
    (∀ r ≠ 0, HasDerivAt (V_eff_GR_massless G_N M c ℓ)
      (ℓ ^ 2 * (r_ph - r) / r ^ 4) r) ∧
    StrictMonoOn (V_eff_GR_massless G_N M c ℓ) (Ioc 0 r_ph) ∧
    StrictAntiOn (V_eff_GR_massless G_N M c ℓ) (Ici r_ph) ∧
    (∀ r > 0, r ≠ r_ph →
      V_eff_GR_massless G_N M c ℓ r < V_eff_GR_massless G_N M c ℓ r_ph) ∧
    V_eff_GR_massless G_N M c ℓ r_ph = ℓ ^ 2 * c ^ 4 / (54 * G_N ^ 2 * M ^ 2) := by
  intro r_ph
  have hr_ph_pos : 0 < r_ph := div_pos (by positivity) (sq_pos_of_ne_zero hc)
  have hderiv : ∀ r ≠ 0, HasDerivAt (V_eff_GR_massless G_N M c ℓ)
      (ℓ ^ 2 * (r_ph - r) / r ^ 4) r := fun r hr ↦ by
    have h1 : HasDerivAt (fun x ↦ ℓ ^ 2 / (2 * x ^ 2)) (-(ℓ ^ 2 / r ^ 3)) r := by
      have hd := ((hasDerivAt_pow 2 r).const_mul 2).inv (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr))
      refine ((hd.const_mul (ℓ ^ 2)).congr_of_eventuallyEq
        (.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
      field_simp [hr]; ring
    have h2 : HasDerivAt (fun x ↦ G_N * M * ℓ ^ 2 / (c ^ 2 * x ^ 3))
        (-(3 * G_N * M * ℓ ^ 2 / (c ^ 2 * r ^ 4))) r := by
      have hd := ((hasDerivAt_pow 3 r).const_mul (c ^ 2)).inv
        (mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 3 hr))
      refine ((hd.const_mul (G_N * M * ℓ ^ 2)).congr_of_eventuallyEq
        (.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
      field_simp [hc, hr]; ring
    refine ((h1.sub h2).congr_of_eventuallyEq
      (.of_forall fun x ↦ (V_eff_GR_massless_apply G_N M c ℓ x).symm)).congr_deriv ?_
    dsimp [r_ph]; field_simp [hc, hr]; ring
  have hcont_pos : ContinuousOn (V_eff_GR_massless G_N M c ℓ) (Ioi 0) :=
    fun r hr ↦ (hderiv r (ne_of_gt hr)).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (V_eff_GR_massless G_N M c ℓ) (Ioc 0 r_ph) :=
    strictMonoOn_of_deriv_pos (convex_Ioc 0 r_ph)
      (hcont_pos.mono fun x hx ↦ hx.1) fun x hx ↦ by
        rw [interior_Ioc] at hx
        rw [(hderiv x (ne_of_gt hx.1)).deriv]
        exact div_pos (mul_pos (sq_pos_of_ne_zero hℓ) (sub_pos.mpr hx.2)) (pow_pos hx.1 4)
  have hanti : StrictAntiOn (V_eff_GR_massless G_N M c ℓ) (Ici r_ph) :=
    strictAntiOn_of_deriv_neg (convex_Ici r_ph)
      (hcont_pos.mono fun x hx ↦ lt_of_lt_of_le hr_ph_pos hx) fun x hx ↦ by
        rw [interior_Ici] at hx
        have hx0 : 0 < x := lt_trans hr_ph_pos hx
        rw [(hderiv x (ne_of_gt hx0)).deriv]
        exact div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hℓ) (sub_neg.mpr hx)) (pow_pos hx0 4)
  have hmax : ∀ r > 0, r ≠ r_ph →
      V_eff_GR_massless G_N M c ℓ r < V_eff_GR_massless G_N M c ℓ r_ph := fun r hr hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨hr, hlt.le⟩ ⟨hr_ph_pos, le_rfl⟩ hlt
    · exact hanti le_rfl hgt.le hgt
  have hval : V_eff_GR_massless G_N M c ℓ r_ph = ℓ ^ 2 * c ^ 4 / (54 * G_N ^ 2 * M ^ 2) := by
    rw [V_eff_GR_massless_apply]; dsimp [r_ph]; field_simp [hG.ne', hM.ne', hc]; ring
  exact ⟨hderiv, hmono, hanti, hmax, hval⟩

/-! ### Section 2 (Sec 4.6): Special Relativistic Coulomb LRL Vector `(1642)-(1738)` -/

/-- Planar four-velocity in `(t, x, y, z)` coordinates matching `TauCeti.Manifold.minkowskiBilin4`:
`(γ, r' cos φ - r φ' sin φ, r' sin φ + r φ' cos φ, 0)`. -/
noncomputable def srFourVel (γ r r' φ φ' : ℝ) : Vec4 :=
  WithLp.toLp 2 ![γ, r' * Real.cos φ - r * φ' * Real.sin φ,
    r' * Real.sin φ + r * φ' * Real.cos φ, 0]
theorem srFourVel_def :
    srFourVel = fun γ r r' φ φ' ↦
      WithLp.toLp 2 ![γ, r' * Real.cos φ - r * φ' * Real.sin φ,
        r' * Real.sin φ + r * φ' * Real.cos φ, 0] := by rfl
@[simp, grind =] theorem srFourVel_apply (γ r r' φ φ' : ℝ) :
    srFourVel γ r r' φ φ' =
      WithLp.toLp 2 ![γ, r' * Real.cos φ - r * φ' * Real.sin φ,
        r' * Real.sin φ + r * φ' * Real.cos φ, 0] := by rfl

/-- Minkowski squared norm `(1712)` of `srFourVel`:
`minkowskiBilin4 u u = r'² + r² φ'² - γ²`. -/
theorem minkowskiBilin4_srFourVel_self (γ r r' φ φ' : ℝ) :
    minkowskiBilin4 (srFourVel γ r r' φ φ') (srFourVel γ r r' φ φ') =
      r' ^ 2 + r ^ 2 * φ' ^ 2 - γ ^ 2 := by
  rw [minkowskiBilin4_apply, srFourVel_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (r' ^ 2 + r ^ 2 * φ' ^ 2) * Real.cos_sq_add_sin_sq φ

/-- Erratum `(1652)`: the paper prints `p^μ = m₀ u^μ = m₀ d²x^μ/dτ²` (second derivative instead
of first derivative `dx^μ/dτ`). On the rest worldline `x(τ) = (τ, 0, 0, 0)` with `m₀ ≠ 0`,
`m₀ • dx/dτ` has Minkowski norm `-m₀² ≠ 0`, whereas `m₀ • d²x/dτ² = 0`. -/
theorem erratum_sr_fourVelocity_not_second_deriv {m₀ : ℝ} (hm₀ : m₀ ≠ 0) :
    let x : ℝ → Vec4 := fun τ ↦ WithLp.toLp 2 ![τ, 0, 0, 0]
    let u : Vec4 := WithLp.toLp 2 ![1, 0, 0, 0]
    let a : Vec4 := 0
    (∀ τ, HasDerivAt x u τ) ∧ (∀ τ, HasDerivAt (fun _ : ℝ ↦ u) a τ) ∧
    minkowskiBilin4 u u = -1 ∧ m₀ • a ≠ m₀ • u := by
  intro x u a
  have hx : ∀ τ, HasDerivAt x u τ := fun τ ↦ by
    have hpi : HasDerivAt (fun s : ℝ ↦ ![s, (0 : ℝ), 0, 0]) ![1, 0, 0, 0] τ := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact hasDerivAt_id' τ
      · exact hasDerivAt_const τ (0 : ℝ)
      · exact hasDerivAt_const τ (0 : ℝ)
      · exact hasDerivAt_const τ (0 : ℝ)
    exact (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt
      |>.comp_hasDerivAt τ hpi
  have hu : minkowskiBilin4 u u = -1 := by
    rw [minkowskiBilin4_apply]; simp [u]
  have hne : m₀ • a ≠ m₀ • u := by
    intro h
    have h0 := congrArg (fun v : Vec4 ↦ v 0) h
    simp [a, u] at h0
    exact hm₀ h0.symm
  exact ⟨hx, fun τ ↦ hasDerivAt_const τ u, hu, hne⟩

/-- Conservation of special-relativistic angular momentum `L = m₀ r² φ'` `(1693)` from `(1687)`. -/
theorem hasDerivAt_srAngMom_zero {m₀ : ℝ} {r r' φ' : ℝ → ℝ} {φ'' τ : ℝ}
    (hr : HasDerivAt r (r' τ) τ) (hφ' : HasDerivAt φ' φ'' τ)
    (haz : m₀ * (2 * r' τ * φ' τ + r τ * φ'') = 0) :
    HasDerivAt (fun s ↦ m₀ * r s ^ 2 * φ' s) 0 τ := by
  have hd := (((hr.pow 2).const_mul m₀).mul hφ')
  refine hd.congr_deriv ?_
  calc m₀ * (↑2 * r τ ^ (2 - 1) * r' τ) * φ' τ + m₀ * r τ ^ 2 * φ''
      = r τ * (m₀ * (2 * r' τ * φ' τ + r τ * φ'')) := by ring
    _ = 0 := by rw [haz, mul_zero]

/-- Conservation of special-relativistic energy `ℰ = m₀ γ + k / r` `(1698)` from `(1688)`. -/
theorem hasDerivAt_srEnergy_zero {m₀ k : ℝ} {r r' γ : ℝ → ℝ} {γ' τ : ℝ}
    (hr : HasDerivAt r (r' τ) τ) (hr0 : r τ ≠ 0) (hγ : HasDerivAt γ γ' τ)
    (hen : r' τ * (k / r τ ^ 2) = m₀ * γ') :
    HasDerivAt (fun s ↦ m₀ * γ s + k / r s) 0 τ := by
  have hdiv : HasDerivAt (fun s ↦ k / r s) (-(k * r' τ / r τ ^ 2)) τ := by
    refine (((hr.inv hr0).const_mul k).congr_of_eventuallyEq
      (.of_forall fun s ↦ (div_eq_mul_inv k (r s)).symm)).congr_deriv ?_
    ring
  refine ((hγ.const_mul m₀).add hdiv).congr_deriv ?_
  linear_combination -hen

/-- Effective centrifugal parameter `a = L² - k²` `(1728)`. -/
def srEffA (L k : ℝ) : ℝ := L ^ 2 - k ^ 2
theorem srEffA_def : srEffA = fun L k ↦ L ^ 2 - k ^ 2 := by rfl
@[simp, grind =] theorem srEffA_apply (L k : ℝ) : srEffA L k = L ^ 2 - k ^ 2 := by rfl

/-- Effective Coulomb coupling `b = ℰ k / m₀²` `(1728)`. -/
noncomputable def srEffB (ℰ k m₀ : ℝ) : ℝ := ℰ * k / m₀ ^ 2
theorem srEffB_def : srEffB = fun ℰ k m₀ ↦ ℰ * k / m₀ ^ 2 := by rfl
@[simp, grind =] theorem srEffB_apply (ℰ k m₀ : ℝ) : srEffB ℰ k m₀ = ℰ * k / m₀ ^ 2 := by rfl

/-- Effective radial energy `ε = (ℰ² / m₀² - 1) / 2` `(1724)`. -/
noncomputable def srEffEnergy (ℰ m₀ : ℝ) : ℝ := (ℰ ^ 2 / m₀ ^ 2 - 1) / 2
theorem srEffEnergy_def : srEffEnergy = fun ℰ m₀ ↦ (ℰ ^ 2 / m₀ ^ 2 - 1) / 2 := by rfl
@[simp, grind =] theorem srEffEnergy_apply (ℰ m₀ : ℝ) :
    srEffEnergy ℰ m₀ = (ℰ ^ 2 / m₀ ^ 2 - 1) / 2 := by rfl

/-- Effective special-relativistic radial potential `(1722)`:
`a / (2 m₀² r²) + b / r`. -/
noncomputable def V_eff_SR (L k ℰ m₀ r : ℝ) : ℝ :=
  srEffA L k / (2 * m₀ ^ 2 * r ^ 2) + srEffB ℰ k m₀ / r
theorem V_eff_SR_def :
    V_eff_SR = fun L k ℰ m₀ r ↦
      srEffA L k / (2 * m₀ ^ 2 * r ^ 2) + srEffB ℰ k m₀ / r := by rfl
@[simp, grind =] theorem V_eff_SR_apply (L k ℰ m₀ r : ℝ) :
    V_eff_SR L k ℰ m₀ r = srEffA L k / (2 * m₀ ^ 2 * r ^ 2) + srEffB ℰ k m₀ / r := by rfl

/-- Derivation of the effective radial energy equation `(1722)` from the Minkowski constraint
`minkowskiBilin4 u u = -1` `(1706)-(1712)`, `L = m₀ r² φ'` `(1693)`, and `ℰ = m₀ γ + k / r`
`(1698)`. -/
theorem sr_radial_eq {m₀ k L ℰ γ r r' φ φ' : ℝ} (hm₀ : m₀ ≠ 0) (hr : r ≠ 0)
    (hL : L = m₀ * r ^ 2 * φ') (hE : ℰ = m₀ * γ + k / r)
    (hnorm : minkowskiBilin4 (srFourVel γ r r' φ φ') (srFourVel γ r r' φ φ') = -1) :
    r' ^ 2 / 2 + V_eff_SR L k ℰ m₀ r = srEffEnergy ℰ m₀ := by
  rw [minkowskiBilin4_srFourVel_self] at hnorm
  have hγ : γ = ℰ / m₀ - k / (m₀ * r) := by
    field_simp [hm₀, hr]; linarith [show m₀ * γ * r + k = ℰ * r by field_simp [hr] at hE; linarith]
  have hφ' : φ' = L / (m₀ * r ^ 2) := by
    rw [eq_div_iff (mul_ne_zero hm₀ (pow_ne_zero 2 hr))]; linarith
  rw [hγ, hφ'] at hnorm
  rw [V_eff_SR_apply, srEffA_apply, srEffB_apply, srEffEnergy_apply]
  field_simp [hm₀, hr] at hnorm ⊢; linarith

/-- Kepler correspondence `(1730)`: when `L² > k²`, `V_eff_SR` equals `V_eff_kepler` with
effective angular momentum `ℓ_eff = √(L² - k²) / m₀` and coupling `k_eff = -ℰ k / m₀²`. -/
theorem V_eff_SR_eq_kepler {L k ℰ m₀ r : ℝ} (hLk : k ^ 2 < L ^ 2) :
    V_eff_SR L k ℰ m₀ r = V_eff_kepler (√(L ^ 2 - k ^ 2) / m₀) (-(ℰ * k) / m₀ ^ 2) r := by
  rw [V_eff_SR_apply, srEffA_apply, srEffB_apply, V_eff_kepler_apply, div_pow,
    Real.sq_sqrt (sub_nonneg.mpr hLk.le)]
  ring

/-- Conserved proper-time SR Coulomb LRL vector `(1730)-(1738)`: for `L² > k²`, `L > 0`, `m₀ > 0`,
rescaling the polar angle by `ω = √(L² - k²) / L` transforms any solution of the SR Coulomb
equations `(1686)-(1688)` + `(1712)` into an exact proper-time Kepler motion with
`ℓ_eff = √(L² - k²) / m₀` and `k_eff = -ℰ k / m₀²`, yielding a conserved proper-time LRL vector
via `hasDerivAt_genLRL_kepler1_zero`. -/
theorem sr_coulomb_LRL_conserved {e₁ e₂ : Vec3} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {m₀ k L ℰ c₁ : ℝ} (hm₀ : 0 < m₀) (hLpos : 0 < L)
    (hLk : k ^ 2 < L ^ 2) {rad rad' φ φ' γ : ℝ → ℝ} {rad'' φ'' τ : ℝ}
    (hrad : HasDerivAt rad (rad' τ) τ) (hrad' : HasDerivAt rad' rad'' τ)
    (hφ : HasDerivAt φ (φ' τ) τ) (hφ' : HasDerivAt φ' φ'' τ)
    (hrad_pos : 0 < rad τ)
    (hL : L = m₀ * rad τ ^ 2 * φ' τ)
    (hE : ℰ = m₀ * γ τ + k / rad τ)
    (hrad_eom : γ τ * (k / rad τ ^ 2) = m₀ * (rad'' - rad τ * φ' τ ^ 2))
    (haz_eom : m₀ * (2 * rad' τ * φ' τ + rad τ * φ'') = 0)
    (hnorm : minkowskiBilin4 (srFourVel (γ τ) (rad τ) (rad' τ) (φ τ) (φ' τ))
      (srFourVel (γ τ) (rad τ) (rad' τ) (φ τ) (φ' τ)) = -1) :
    let ω := √(L ^ 2 - k ^ 2) / L
    let ℓ_eff := √(L ^ 2 - k ^ 2) / m₀
    let k_eff := -(ℰ * k) / m₀ ^ 2
    let r_eff : ℝ → Vec3 := fun s ↦ rad s • rHat e₁ e₂ (ω * φ s)
    let r_eff' : ℝ → Vec3 := fun s ↦
      rad' s • rHat e₁ e₂ (ω * φ s) + (rad s * (ω * φ' s)) • phiHat e₁ e₂ (ω * φ s)
    HasDerivAt (fun s ↦ genLRL (g1_kepler c₁ ℓ_eff k_eff) (fun _ ↦ c₁) (r_eff s) (r_eff' s)) 0 τ ∧
    ‖genLRL (g1_kepler c₁ ℓ_eff k_eff) (fun _ ↦ c₁) (r_eff τ) (r_eff' τ)‖ ^ 2 =
      c₁ ^ 2 * (k_eff ^ 2 + 2 * srEffEnergy ℰ m₀ * ℓ_eff ^ 2) := by
  intro ω ℓ_eff k_eff r_eff r_eff'
  have hψ : HasDerivAt (fun s ↦ ω * φ s) (ω * φ' τ) τ := hφ.const_mul ω
  have hψ' : HasDerivAt (fun s ↦ ω * φ' s) (ω * φ'') τ := hφ'.const_mul ω
  have hr_d : HasDerivAt r_eff (r_eff' τ) τ := hasDerivAt_polar_vel e₁ e₂ hrad hψ
  let r_eff'' : ℝ → Vec3 := fun _ ↦
    (rad'' - rad τ * (ω * φ' τ) ^ 2) • rHat e₁ e₂ (ω * φ τ) +
      (rad τ * (ω * φ'') + 2 * rad' τ * (ω * φ' τ)) • phiHat e₁ e₂ (ω * φ τ)
  have hr'_d : HasDerivAt r_eff' (r_eff'' τ) τ :=
    hasDerivAt_polar_accel e₁ e₂ hrad hrad' hψ hψ'
  have hnorm_r : ‖r_eff τ‖ = rad τ := by
    dsimp [r_eff]; rw [norm_smul, Real.norm_of_nonneg hrad_pos.le, norm_rHat he₁ he₂ he₁₂, mul_one]
  have hrt : r_eff τ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm_r; linarith
  have hφ'_pos : 0 < φ' τ := by
    have : 0 < m₀ * rad τ ^ 2 := mul_pos hm₀ (sq_pos_of_pos hrad_pos)
    nlinarith
  have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hLk)) hLpos
  have haz0 : rad τ * (ω * φ'') + 2 * rad' τ * (ω * φ' τ) = 0 := by
    have : 2 * rad' τ * φ' τ + rad τ * φ'' = 0 :=
      (mul_eq_zero.mp haz_eom).resolve_left hm₀.ne'
    linear_combination ω * this
  have hγ : γ τ = ℰ / m₀ - k / (m₀ * rad τ) := by
    field_simp [hm₀.ne', hrad_pos.ne']
    have := congrArg (rad τ * ·) hE; field_simp [hrad_pos.ne'] at this; linarith
  have hφ'_val : φ' τ = L / (m₀ * rad τ ^ 2) := by
    rw [eq_div_iff (mul_ne_zero hm₀.ne' (pow_ne_zero 2 hrad_pos.ne'))]; linarith
  have hrad_acc : rad'' - rad τ * (ω * φ' τ) ^ 2 = -(k_eff / rad τ ^ 2) := by
    have h1 : rad'' - rad τ * φ' τ ^ 2 = γ τ * (k / (m₀ * rad τ ^ 2)) := by
      field_simp [hm₀.ne', hrad_pos.ne'] at hrad_eom ⊢; linarith
    have hωsq : ω ^ 2 = (L ^ 2 - k ^ 2) / L ^ 2 := by
      dsimp [ω]; rw [div_pow, Real.sq_sqrt (sub_nonneg.mpr hLk.le)]
    have hstep : rad'' - rad τ * (ω * φ' τ) ^ 2 =
        (rad'' - rad τ * φ' τ ^ 2) + rad τ * φ' τ ^ 2 * (1 - ω ^ 2) := by ring
    rw [hstep, h1, hγ, hφ'_val, hωsq]
    dsimp [k_eff]; field_simp [hm₀.ne', hLpos.ne', hrad_pos.ne']; ring
  have hNL : (1 : ℝ) • r_eff'' τ = (-(k_eff * 1 / ‖r_eff τ‖ ^ 2) / ‖r_eff τ‖) • r_eff τ := by
    rw [one_smul, hnorm_r]
    dsimp [r_eff'', r_eff]
    rw [haz0, zero_smul, add_zero, hrad_acc, smul_smul]
    congr 1; field_simp [hrad_pos.ne']
  have hradSpeed : radialSpeed (r_eff τ) (r_eff' τ) = rad' τ := by
    rw [radialSpeed_apply, hnorm_r]
    dsimp [r_eff, r_eff']
    have hrp := inner_rHat_phiHat he₁ he₂ he₁₂ (ω * φ τ)
    simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_rHat he₁ he₂ he₁₂, one_pow, hrp, mul_zero, add_zero,
      mul_one]
    field_simp [hrad_pos.ne']
  have hℓ_eq : ℓ_eff = ‖specAngMomVec (r_eff τ) (r_eff' τ)‖ := by
    have hperp : rPerp (r_eff τ) (r_eff' τ) = (rad τ * (ω * φ' τ)) • phiHat e₁ e₂ (ω * φ τ) := by
      rw [rPerp_apply, hradSpeed, hnorm_r]; dsimp [r_eff, r_eff']
      rw [smul_smul, div_mul_cancel₀ _ hrad_pos.ne']; abel
    rw [norm_specAngMomVec_eq, hnorm_r, hperp, norm_smul, norm_phiHat he₁ he₂ he₁₂, mul_one,
      Real.norm_of_nonneg (mul_pos hrad_pos (mul_pos hω_pos hφ'_pos)).le]
    dsimp [ℓ_eff, ω]; rw [hφ'_val]; field_simp [hm₀.ne', hLpos.ne', hrad_pos.ne']
  have hEn : radialSpeed (r_eff τ) (r_eff' τ) ^ 2 / 2 + V_eff_kepler ℓ_eff k_eff ‖r_eff τ‖ =
      srEffEnergy ℰ m₀ := by
    rw [hradSpeed, hnorm_r, ← V_eff_SR_eq_kepler hLk]
    exact sr_radial_eq hm₀.ne' hrad_pos.ne' hL hE hnorm
  exact ⟨hasDerivAt_genLRL_kepler1_zero one_ne_zero hr_d hr'_d hrt hNL hℓ_eq hEn,
    norm_sq_genLRL_kepler1 c₁ ℓ_eff k_eff (srEffEnergy ℰ m₀) hrt hℓ_eq hEn⟩

/-! ### Section 3 (Appendix A): Einstein–Λ Tensor, FLRW, and Kottler/SdS & SAdS Metrics -/

/-- Einstein tensor with cosmological constant `(eq:2)`:
`G_Λ = Ric - (R / 2) • g + Λ • g`. -/
noncomputable def einsteinLambdaTensor {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ric g : LinearMap.BilinForm ℝ V) (R Λ : ℝ) : LinearMap.BilinForm ℝ V :=
  Ric - (R / 2) • g + Λ • g
theorem einsteinLambdaTensor_def {V : Type*} [AddCommGroup V] [Module ℝ V] :
    einsteinLambdaTensor (V := V) = fun Ric g R Λ ↦ Ric - (R / 2) • g + Λ • g := by rfl
@[simp, grind =] theorem einsteinLambdaTensor_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ric g : LinearMap.BilinForm ℝ V) (R Λ : ℝ) (u v : V) :
    einsteinLambdaTensor Ric g R Λ u v = Ric u v - (R / 2) * g u v + Λ * g u v := by
  simp [einsteinLambdaTensor]

/-- Symmetry of the Einstein–Λ tensor for symmetric `Ric` and `g`. -/
theorem einsteinLambdaTensor_isSymm {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Ric g : LinearMap.BilinForm ℝ V} (hRic : Ric.IsSymm) (hg : g.IsSymm) (R Λ : ℝ) :
    (einsteinLambdaTensor Ric g R Λ).IsSymm :=
  ⟨fun u v ↦ by rw [einsteinLambdaTensor_apply, einsteinLambdaTensor_apply, hRic.eq u v, hg.eq u v]⟩

/-- FLRW diagonal metric bilinear form `(eq:3)` in coordinates `(t, r, θ, φ)`. -/
noncomputable def flrwBilin (a R₀ k r θ : ℝ) : LinearMap.BilinForm ℝ Vec4 :=
  diagBilin4 (-1) (a ^ 2 * R₀ ^ 2 / (1 - k * r ^ 2))
    (a ^ 2 * R₀ ^ 2 * r ^ 2) (a ^ 2 * R₀ ^ 2 * r ^ 2 * Real.sin θ ^ 2)
theorem flrwBilin_def :
    flrwBilin = fun a R₀ k r θ ↦
      diagBilin4 (-1) (a ^ 2 * R₀ ^ 2 / (1 - k * r ^ 2))
        (a ^ 2 * R₀ ^ 2 * r ^ 2) (a ^ 2 * R₀ ^ 2 * r ^ 2 * Real.sin θ ^ 2) := by rfl
@[simp, grind =] theorem flrwBilin_apply (a R₀ k r θ : ℝ) (u v : Vec4) :
    flrwBilin a R₀ k r θ u v =
      -(u 0 * v 0) + (a ^ 2 * R₀ ^ 2 / (1 - k * r ^ 2)) * (u 1 * v 1) +
        a ^ 2 * R₀ ^ 2 * r ^ 2 * (u 2 * v 2) +
        a ^ 2 * R₀ ^ 2 * r ^ 2 * Real.sin θ ^ 2 * (u 3 * v 3) := by
  rw [flrwBilin, diagBilin4_apply]; ring

/-- Cosmological continuity equation `ρ' + 3 H (ρ + p) = 0` deduced from the two FLRW Friedmann
equations `(eq:4)` and `(eq:5)` (for any `k ∈ {-1, 0, 1}`). -/
theorem friedmann_continuity {G_N Λ R₀ k : ℝ} (hG : G_N ≠ 0) (hR₀ : R₀ ≠ 0)
    {a a' ρ p : ℝ → ℝ} {a'' ρ' t : ℝ} (ha : HasDerivAt a (a' t) t)
    (ha' : HasDerivAt a' a'' t) (hρ : HasDerivAt ρ ρ' t) (ha0 : a t ≠ 0)
    (hF1 : ∀ s, (a' s / a s) ^ 2 = 8 * π * G_N / 3 * ρ s + Λ / 3 - k / (a s ^ 2 * R₀ ^ 2))
    (hF2 : a'' / a t = -(4 * π * G_N / 3) * (ρ t + 3 * p t) + Λ / 3) :
    ρ' + 3 * (a' t / a t) * (ρ t + p t) = 0 := by
  have hLHS : HasDerivAt (fun s ↦ (a' s / a s) ^ 2)
      (2 * (a' t / a t) * ((a'' * a t - a' t * a' t) / a t ^ 2)) t := by
    have hq : HasDerivAt (fun s ↦ a' s / a s) ((a'' * a t - a' t * a' t) / a t ^ 2) t :=
      ha'.fun_div ha ha0
    refine (hq.fun_pow 2).congr_deriv ?_; ring
  have hRHS : HasDerivAt (fun s ↦ 8 * π * G_N / 3 * ρ s + Λ / 3 - k / (a s ^ 2 * R₀ ^ 2))
      (8 * π * G_N / 3 * ρ' + 2 * k * a' t / (a t ^ 3 * R₀ ^ 2)) t := by
    have h1 := (hρ.const_mul (8 * π * G_N / 3)).add_const (Λ / 3)
    have h2 : HasDerivAt (fun s ↦ k / (a s ^ 2 * R₀ ^ 2))
        (-(2 * k * a' t / (a t ^ 3 * R₀ ^ 2))) t := by
      have hden : HasDerivAt (fun s ↦ a s ^ 2 * R₀ ^ 2) (2 * a t * a' t * R₀ ^ 2) t := by
        refine ((ha.fun_pow 2).mul_const (R₀ ^ 2)).congr_deriv ?_; ring
      have hd := hden.inv (mul_ne_zero (pow_ne_zero 2 ha0) (pow_ne_zero 2 hR₀))
      refine ((hd.const_mul k).congr_of_eventuallyEq
        (.of_forall fun s ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
      field_simp [ha0, hR₀]
    refine (h1.sub h2).congr_deriv ?_; ring
  have hEq : (fun s ↦ (a' s / a s) ^ 2) =
      fun s ↦ 8 * π * G_N / 3 * ρ s + Λ / 3 - k / (a s ^ 2 * R₀ ^ 2) := funext hF1
  have hdEq := (hEq ▸ hLHS).unique hRHS
  have hF1t := hF1 t
  have hdiff : (a'' * a t - a' t * a' t) / a t ^ 2 = a'' / a t - (a' t / a t) ^ 2 := by
    field_simp [ha0]
  rw [hdiff, hF2, hF1t] at hdEq
  have hprod : (a t ^ 3 * R₀ ^ 2) * ((8 * π * G_N / 3) * (ρ' + 3 * (a' t / a t) * (ρ t + p t))) =
      0 := by
    field_simp [ha0, hR₀] at hdEq ⊢; linarith
  have hfac : a t ^ 3 * R₀ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 3 ha0) (pow_ne_zero 2 hR₀)
  have hprod' := (mul_eq_zero.mp hprod).resolve_left hfac
  have hcoeff : 8 * π * G_N / 3 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG) (by norm_num)
  exact (mul_eq_zero.mp hprod').resolve_left hcoeff

/-- Critical density `ρ_crit = 3 H₀² / (8 π G_N)` `(eq:12)`. -/
noncomputable def rhoCrit (H₀ G_N : ℝ) : ℝ := 3 * H₀ ^ 2 / (8 * π * G_N)
theorem rhoCrit_def : rhoCrit = fun H₀ G_N ↦ 3 * H₀ ^ 2 / (8 * π * G_N) := by rfl
@[simp, grind =] theorem rhoCrit_apply (H₀ G_N : ℝ) :
    rhoCrit H₀ G_N = 3 * H₀ ^ 2 / (8 * π * G_N) := by rfl

/-- Vacuum energy density `ρ_vac = Λ / (8 π G_N)` `(eq:13)`. -/
noncomputable def rhoVac (Λ G_N : ℝ) : ℝ := Λ / (8 * π * G_N)
theorem rhoVac_def : rhoVac = fun Λ G_N ↦ Λ / (8 * π * G_N) := by rfl
@[simp, grind =] theorem rhoVac_apply (Λ G_N : ℝ) : rhoVac Λ G_N = Λ / (8 * π * G_N) := by rfl

/-- Cosmological constant length scale `r_Λ = 1 / √Λ` `(eq:15)`. -/
noncomputable def rLambda (Λ : ℝ) : ℝ := 1 / √Λ
theorem rLambda_def : rLambda = fun Λ ↦ 1 / √Λ := by rfl
@[simp, grind =] theorem rLambda_apply (Λ : ℝ) : rLambda Λ = 1 / √Λ := by rfl

/-- Cosmological density and length-scale identities `(eq:12)`, `(eq:14)`, `(eq:15)`. -/
theorem cosmological_scale_identities {H₀ G_N Λ m_pl : ℝ} (hH₀ : 0 < H₀) (hG : 0 < G_N)
    (hΛ : 0 < Λ) (hmpl : m_pl ^ 2 = 1 / G_N) :
    rhoCrit H₀ G_N = 3 / (8 * π) * H₀ ^ 2 * m_pl ^ 2 ∧
    Λ = 3 * (rhoVac Λ G_N / rhoCrit H₀ G_N) * H₀ ^ 2 ∧
    rLambda Λ = (1 / √3) * (rhoVac Λ G_N / rhoCrit H₀ G_N) ^ (-(1 / 2 : ℝ)) * H₀⁻¹ := by
  have hpi : 0 < π := Real.pi_pos
  have h1 : rhoCrit H₀ G_N = 3 / (8 * π) * H₀ ^ 2 * m_pl ^ 2 := by
    rw [rhoCrit_apply, hmpl]; field_simp [hG.ne', hpi.ne']
  have h2 : Λ = 3 * (rhoVac Λ G_N / rhoCrit H₀ G_N) * H₀ ^ 2 := by
    rw [rhoVac_apply, rhoCrit_apply]; field_simp [hH₀.ne', hG.ne', hpi.ne']
  have hratio : rhoVac Λ G_N / rhoCrit H₀ G_N = Λ / (3 * H₀ ^ 2) := by
    rw [rhoVac_apply, rhoCrit_apply]; field_simp [hH₀.ne', hG.ne', hpi.ne']
  have h3 : rLambda Λ = (1 / √3) * (rhoVac Λ G_N / rhoCrit H₀ G_N) ^ (-(1 / 2 : ℝ)) * H₀⁻¹ := by
    rw [rLambda_apply, hratio, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_div hΛ.le, Real.sqrt_mul (by norm_num), Real.sqrt_sq hH₀.le]
    have hs3 : √3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsΛ : √Λ ≠ 0 := Real.sqrt_ne_zero'.mpr hΛ
    field_simp [hs3, hsΛ, hH₀.ne']
  exact ⟨h1, h2, h3⟩

/-- Kottler / Schwarzschild–(anti-)de Sitter lapse `e^{ν(r)} = 1 - 2 r_s / r - Λ r² / 3`
`(eq:9)`. -/
noncomputable def kottlerLapse (r_s Λ r : ℝ) : ℝ := 1 - 2 * r_s / r - Λ * r ^ 2 / 3
theorem kottlerLapse_def :
    kottlerLapse = fun r_s Λ r ↦ 1 - 2 * r_s / r - Λ * r ^ 2 / 3 := by rfl
@[simp, grind =] theorem kottlerLapse_apply (r_s Λ r : ℝ) :
    kottlerLapse r_s Λ r = 1 - 2 * r_s / r - Λ * r ^ 2 / 3 := by rfl

/-- Zero-`Λ` specialization of `kottlerLapse` matches `TauCeti.Manifold.schwarzschildLapse`. -/
theorem kottlerLapse_zero_eq_schwarzschildLapse (r_s r : ℝ) :
    kottlerLapse r_s 0 r = schwarzschildLapse r_s 0 r := by
  rw [kottlerLapse_apply, schwarzschildLapse_val]; ring

/-- Kottler / SdS diagonal metric bilinear form `(eq:8)` in coordinates `(t, r, θ, φ)` with
signature `(-,+,+,+)`. -/
noncomputable def kottlerBilin (r_s Λ r θ : ℝ) : LinearMap.BilinForm ℝ Vec4 :=
  diagBilin4 (-kottlerLapse r_s Λ r) (kottlerLapse r_s Λ r)⁻¹
    (r ^ 2) (r ^ 2 * Real.sin θ ^ 2)
theorem kottlerBilin_def :
    kottlerBilin = fun r_s Λ r θ ↦
      diagBilin4 (-kottlerLapse r_s Λ r) (kottlerLapse r_s Λ r)⁻¹
        (r ^ 2) (r ^ 2 * Real.sin θ ^ 2) := by rfl
@[simp, grind =] theorem kottlerBilin_apply (r_s Λ r θ : ℝ) (u v : Vec4) :
    kottlerBilin r_s Λ r θ u v =
      -(kottlerLapse r_s Λ r * (u 0 * v 0)) + (kottlerLapse r_s Λ r)⁻¹ * (u 1 * v 1) +
        r ^ 2 * (u 2 * v 2) + r ^ 2 * Real.sin θ ^ 2 * (u 3 * v 3) := by
  rw [kottlerBilin, diagBilin4_apply]; ring

/-- Newtonian limit potential `Φ(r) = -r_s / r - (r / r_Λ)² / 6` `(eq:11)`. -/
noncomputable def kottlerNewtonPot (r_s r_Λ r : ℝ) : ℝ := -r_s / r - (r / r_Λ) ^ 2 / 6
theorem kottlerNewtonPot_def :
    kottlerNewtonPot = fun r_s r_Λ r ↦ -r_s / r - (r / r_Λ) ^ 2 / 6 := by rfl
@[simp, grind =] theorem kottlerNewtonPot_apply (r_s r_Λ r : ℝ) :
    kottlerNewtonPot r_s r_Λ r = -r_s / r - (r / r_Λ) ^ 2 / 6 := by rfl

/-- Exact metric–potential identification `(eq:10)-(eq:11)`:
`-(1 + 2 Φ(r)) = -e^{ν(r)}` with `Λ = 1 / r_Λ²`. -/
theorem kottler_g00_eq_newtonPot (r_s r_Λ r : ℝ) :
    -(1 + 2 * kottlerNewtonPot r_s r_Λ r) = -kottlerLapse r_s (1 / r_Λ ^ 2) r := by
  rw [kottlerNewtonPot_apply, kottlerLapse_apply]; ring

/-- Repaired Kottler geodesic effective potential `(eq:65)` (with `-r_s L² / r³`). -/
noncomputable def kottlerUeff (r_s r_Λ L r : ℝ) : ℝ :=
  -r_s / r - (r / r_Λ) ^ 2 / 6 + L ^ 2 / (2 * r ^ 2) - r_s * L ^ 2 / r ^ 3
theorem kottlerUeff_def :
    kottlerUeff = fun r_s r_Λ L r ↦
      -r_s / r - (r / r_Λ) ^ 2 / 6 + L ^ 2 / (2 * r ^ 2) - r_s * L ^ 2 / r ^ 3 := by rfl
@[simp, grind =] theorem kottlerUeff_apply (r_s r_Λ L r : ℝ) :
    kottlerUeff r_s r_Λ L r =
      -r_s / r - (r / r_Λ) ^ 2 / 6 + L ^ 2 / (2 * r ^ 2) - r_s * L ^ 2 / r ^ 3 := by rfl

/-- Printed Kottler effective potential `(eq:65)` (`L2201`) with extraneous factor `1/2` on the
`1/r³` term. -/
noncomputable def kottlerUeff_paper (r_s r_Λ L r : ℝ) : ℝ :=
  -r_s / r - (r / r_Λ) ^ 2 / 6 + L ^ 2 / (2 * r ^ 2) - r_s * L ^ 2 / (2 * r ^ 3)
theorem kottlerUeff_paper_def :
    kottlerUeff_paper = fun r_s r_Λ L r ↦
      -r_s / r - (r / r_Λ) ^ 2 / 6 + L ^ 2 / (2 * r ^ 2) - r_s * L ^ 2 / (2 * r ^ 3) := by rfl
@[simp, grind =] theorem kottlerUeff_paper_apply (r_s r_Λ L r : ℝ) :
    kottlerUeff_paper r_s r_Λ L r =
      -r_s / r - (r / r_Λ) ^ 2 / 6 + L ^ 2 / (2 * r ^ 2) - r_s * L ^ 2 / (2 * r ^ 3) := by rfl

/-- Repaired Kottler geodesic radial equation `(eq:63)-(eq:65)`: from `g(u, u) = -1` on the
equatorial plane `θ = π/2` with `ℰ = e^ν u 0` and `L = r² u 3`, we obtain
`(u 1)² / 2 + kottlerUeff r_s r_Λ L r = (ℰ² + L² / (3 r_Λ²) - 1) / 2`. -/
theorem kottler_radial_eq_repaired {r_s r_Λ r ℰ L : ℝ} {u : Vec4} (hr : r ≠ 0) (hrΛ : r_Λ ≠ 0)
    (heν : kottlerLapse r_s (1 / r_Λ ^ 2) r ≠ 0) (heq : u 2 = 0)
    (hE : ℰ = kottlerLapse r_s (1 / r_Λ ^ 2) r * u 0) (hL : L = r ^ 2 * u 3)
    (hgeo : kottlerBilin r_s (1 / r_Λ ^ 2) r (π / 2) u u = -1) :
    u 1 ^ 2 / 2 + kottlerUeff r_s r_Λ L r = (ℰ ^ 2 + L ^ 2 / (3 * r_Λ ^ 2) - 1) / 2 := by
  rw [kottlerBilin_apply, Real.sin_pi_div_two, one_pow, mul_one, heq] at hgeo
  have hu0 : u 0 = ℰ / kottlerLapse r_s (1 / r_Λ ^ 2) r := by
    rw [eq_div_iff heν]; linarith
  have hu3 : u 3 = L / r ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 hr)]; linarith
  rw [hu0, hu3] at hgeo
  have hmul : -ℰ ^ 2 + u 1 ^ 2 + kottlerLapse r_s (1 / r_Λ ^ 2) r * (L ^ 2 / r ^ 2) =
      -kottlerLapse r_s (1 / r_Λ ^ 2) r := by
    have := congrArg (kottlerLapse r_s (1 / r_Λ ^ 2) r * ·) hgeo
    field_simp [heν, hr] at this ⊢; linarith
  rw [kottlerLapse_apply] at hmul
  rw [kottlerUeff_apply]
  field_simp [hr, hrΛ] at hmul ⊢; linarith

/-- Erratum `(eq:65)` (`L2201`): `kottlerUeff_paper` differs from the exact geodesic effective
potential `kottlerUeff` by `r_s L² / (2 r³)`, which is nonzero whenever `r_s ≠ 0`, `L ≠ 0`,
`r ≠ 0`, so `(eq:63)` fails with `kottlerUeff_paper` on every non-radial massive Kottler
geodesic. -/
theorem erratum_kottler_Ueff_half_factor {r_s r_Λ L r : ℝ} (hrs : r_s ≠ 0) (hL : L ≠ 0)
    (hr : r ≠ 0) :
    kottlerUeff_paper r_s r_Λ L r - kottlerUeff r_s r_Λ L r = r_s * L ^ 2 / (2 * r ^ 3) ∧
    kottlerUeff_paper r_s r_Λ L r ≠ kottlerUeff r_s r_Λ L r := by
  have hdiff : kottlerUeff_paper r_s r_Λ L r - kottlerUeff r_s r_Λ L r =
      r_s * L ^ 2 / (2 * r ^ 3) := by
    rw [kottlerUeff_paper_apply, kottlerUeff_apply]; ring
  refine ⟨hdiff, ?_⟩
  intro heq
  rw [heq, sub_self] at hdiff
  have hne : r_s * L ^ 2 / (2 * r ^ 3) ≠ 0 :=
    div_ne_zero (mul_ne_zero hrs (pow_ne_zero 2 hL))
      (mul_ne_zero two_ne_zero (pow_ne_zero 3 hr))
  exact hne hdiff.symm

/-- Weak-field boundary evaluations `(2208)`: `|Φ(√6 r_Λ)| = 1 + r_s / (√6 r_Λ)` and
`|Φ(r_s)| = 1 + (r_s / (√6 r_Λ))²` (both `> 1` for `r_s > 0`, `r_Λ > 0`). -/
theorem kottlerNewtonPot_weakField_bounds {r_s r_Λ : ℝ} (hrs : 0 < r_s) (hrΛ : 0 < r_Λ) :
    |kottlerNewtonPot r_s r_Λ (√6 * r_Λ)| = 1 + r_s / (√6 * r_Λ) ∧
    |kottlerNewtonPot r_s r_Λ r_s| = 1 + (r_s / (√6 * r_Λ)) ^ 2 := by
  have hs6 : 0 < √6 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : kottlerNewtonPot r_s r_Λ (√6 * r_Λ) = -(1 + r_s / (√6 * r_Λ)) := by
    rw [kottlerNewtonPot_apply, mul_div_cancel_right₀ _ hrΛ.ne', Real.sq_sqrt (by norm_num)]; ring
  have h2 : kottlerNewtonPot r_s r_Λ r_s = -(1 + (r_s / (√6 * r_Λ)) ^ 2) := by
    rw [kottlerNewtonPot_apply, div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp [hrs.ne', hrΛ.ne']; ring
  rw [h1, h2, abs_neg, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  exact ⟨rfl, rfl⟩

/-- Non-relativistic SdS effective potential `(eq:65x)`. -/
noncomputable def kottlerVeffNR (r_s r_Λ ℓ r : ℝ) : ℝ :=
  -r_s / r - r ^ 2 / (6 * r_Λ ^ 2) + ℓ ^ 2 / (2 * r ^ 2)
theorem kottlerVeffNR_def :
    kottlerVeffNR = fun r_s r_Λ ℓ r ↦ -r_s / r - r ^ 2 / (6 * r_Λ ^ 2) + ℓ ^ 2 / (2 * r ^ 2) := by
  rfl
@[simp, grind =] theorem kottlerVeffNR_apply (r_s r_Λ ℓ r : ℝ) :
    kottlerVeffNR r_s r_Λ ℓ r = -r_s / r - r ^ 2 / (6 * r_Λ ^ 2) + ℓ ^ 2 / (2 * r ^ 2) := by rfl

/-- Critical maximum `(2227)` for `ℓ = 0`: `kottlerNewtonPot r_s r_Λ` attains its unique global
maximum on `(0, ∞)` at `r_max = (3 r_s r_Λ²)^(1/3)` with value `-(3 r_s) / (2 r_max)`. -/
theorem kottlerNewtonPot_max {r_s r_Λ : ℝ} (hrs : 0 < r_s) (hrΛ : 0 < r_Λ) :
    let r_max := (3 * r_s * r_Λ ^ 2) ^ (1 / 3 : ℝ)
    (∀ r ≠ 0, HasDerivAt (kottlerNewtonPot r_s r_Λ) (r_s / r ^ 2 - r / (3 * r_Λ ^ 2)) r) ∧
    StrictMonoOn (kottlerNewtonPot r_s r_Λ) (Ioc 0 r_max) ∧
    StrictAntiOn (kottlerNewtonPot r_s r_Λ) (Ici r_max) ∧
    (∀ r > 0, r ≠ r_max → kottlerNewtonPot r_s r_Λ r < kottlerNewtonPot r_s r_Λ r_max) ∧
    kottlerNewtonPot r_s r_Λ r_max = -(3 * r_s) / (2 * r_max) := by
  intro r_max
  have hrm_pos : 0 < r_max := Real.rpow_pos_of_pos (by positivity) _
  have hrm_cube : r_max ^ 3 = 3 * r_s * r_Λ ^ 2 := by
    dsimp [r_max]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hderiv : ∀ r ≠ 0, HasDerivAt (kottlerNewtonPot r_s r_Λ)
      (r_s / r ^ 2 - r / (3 * r_Λ ^ 2)) r := fun r hr ↦ by
    have h1 : HasDerivAt (fun x ↦ -r_s / x) (r_s / r ^ 2) r := by
      refine (((hasDerivAt_id' r).inv hr).const_mul (-r_s) |>.congr_of_eventuallyEq
        (.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
      field_simp [hr]
    have h2 : HasDerivAt (fun x ↦ (x / r_Λ) ^ 2 / 6) (r / (3 * r_Λ ^ 2)) r := by
      refine ((((hasDerivAt_id' r).div_const r_Λ).fun_pow 2).div_const 6).congr_deriv ?_
      have hne : r_Λ ≠ 0 := hrΛ.ne'
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hne]; ring
    exact (h1.sub h2).congr_of_eventuallyEq
      (.of_forall fun x ↦ (kottlerNewtonPot_apply r_s r_Λ x).symm)
  have hcont_pos : ContinuousOn (kottlerNewtonPot r_s r_Λ) (Ioi 0) :=
    fun r hr ↦ (hderiv r (ne_of_gt hr)).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (kottlerNewtonPot r_s r_Λ) (Ioc 0 r_max) :=
    strictMonoOn_of_deriv_pos (convex_Ioc 0 r_max)
      (hcont_pos.mono fun x hx ↦ hx.1) fun x hx ↦ by
        rw [interior_Ioc] at hx
        rw [(hderiv x (ne_of_gt hx.1)).deriv]
        have hcube : x ^ 3 < r_max ^ 3 := pow_lt_pow_left₀ hx.2 hx.1.le (by norm_num)
        rw [hrm_cube] at hcube
        have hnum : 0 < 3 * r_s * r_Λ ^ 2 - x ^ 3 := sub_pos.mpr hcube
        rw [show r_s / x ^ 2 - x / (3 * r_Λ ^ 2) =
          (3 * r_s * r_Λ ^ 2 - x ^ 3) / (3 * r_Λ ^ 2 * x ^ 2) by
            field_simp [hrΛ.ne', hx.1.ne']]
        exact div_pos hnum (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hrΛ))
          (sq_pos_of_pos hx.1))
  have hanti : StrictAntiOn (kottlerNewtonPot r_s r_Λ) (Ici r_max) :=
    strictAntiOn_of_deriv_neg (convex_Ici r_max)
      (hcont_pos.mono fun x hx ↦ lt_of_lt_of_le hrm_pos hx) fun x hx ↦ by
        rw [interior_Ici] at hx
        have hx0 : 0 < x := lt_trans hrm_pos hx
        rw [(hderiv x (ne_of_gt hx0)).deriv]
        have hcube : r_max ^ 3 < x ^ 3 := pow_lt_pow_left₀ hx hrm_pos.le (by norm_num)
        rw [hrm_cube] at hcube
        have hnum : 3 * r_s * r_Λ ^ 2 - x ^ 3 < 0 := sub_neg.mpr hcube
        rw [show r_s / x ^ 2 - x / (3 * r_Λ ^ 2) =
          (3 * r_s * r_Λ ^ 2 - x ^ 3) / (3 * r_Λ ^ 2 * x ^ 2) by
            field_simp [hrΛ.ne', hx0.ne']]
        exact div_neg_of_neg_of_pos hnum (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hrΛ))
          (sq_pos_of_pos hx0))
  have hmax : ∀ r > 0, r ≠ r_max →
      kottlerNewtonPot r_s r_Λ r < kottlerNewtonPot r_s r_Λ r_max := fun r hr hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨hr, hlt.le⟩ ⟨hrm_pos, le_rfl⟩ hlt
    · exact hanti le_rfl hgt.le hgt
  have hval : kottlerNewtonPot r_s r_Λ r_max = -(3 * r_s) / (2 * r_max) := by
    rw [kottlerNewtonPot_apply]
    field_simp [hrm_pos.ne', hrΛ.ne']
    nlinarith [hrm_cube]
  exact ⟨hderiv, hmono, hanti, hmax, hval⟩

/-- Schwarzschild–anti-de Sitter (`Λ ↦ -Λ_pos`) Newtonian potential (`L2252-2259`). -/
noncomputable def sadsNewtonPot (r_s Λ_pos r : ℝ) : ℝ := -r_s / r + Λ_pos * r ^ 2 / 6
theorem sadsNewtonPot_def :
    sadsNewtonPot = fun r_s Λ_pos r ↦ -r_s / r + Λ_pos * r ^ 2 / 6 := by rfl
@[simp, grind =] theorem sadsNewtonPot_apply (r_s Λ_pos r : ℝ) :
    sadsNewtonPot r_s Λ_pos r = -r_s / r + Λ_pos * r ^ 2 / 6 := by rfl

/-- Confining property of the SAdS potential (`L2252-2259`): for `r_s > 0`, `Λ_pos > 0`,
`sadsNewtonPot r_s Λ_pos` is strictly increasing on `(0, ∞)` and tends to `+∞` as `r → +∞`. -/
theorem sadsNewtonPot_strictMono_and_tendsto {r_s Λ_pos : ℝ} (hrs : 0 < r_s) (hΛ : 0 < Λ_pos) :
    StrictMonoOn (sadsNewtonPot r_s Λ_pos) (Ioi 0) ∧
    Tendsto (sadsNewtonPot r_s Λ_pos) atTop atTop := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    rw [sadsNewtonPot_apply, sadsNewtonPot_apply]
    have h1 : -r_s / x < -r_s / y := by
      have : r_s / y < r_s / x := div_lt_div_of_pos_left hrs hx hxy
      rw [neg_div, neg_div]; linarith
    have h2 : Λ_pos * x ^ 2 / 6 < Λ_pos * y ^ 2 / 6 := by
      have hsq : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx.le (by norm_num)
      nlinarith
    linarith
  · have h1 : Tendsto (fun r : ℝ ↦ -r_s / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun r : ℝ ↦ Λ_pos * r ^ 2 / 6) atTop atTop := by
      have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num)
      have hrew : (fun r : ℝ ↦ Λ_pos * r ^ 2 / 6) = fun r ↦ (Λ_pos / 6) * r ^ 2 := by
        ext r; ring
      rw [hrew]
      exact hsq.const_mul_atTop (by positivity)
    have heq : sadsNewtonPot r_s Λ_pos = fun r ↦ -r_s / r + Λ_pos * r ^ 2 / 6 := by
      ext r; exact sadsNewtonPot_apply r_s Λ_pos r
    rw [heq]; exact h1.add_atTop h2

end
end Papers.arxiv_2305_04229

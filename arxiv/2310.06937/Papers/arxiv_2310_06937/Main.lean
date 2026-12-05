module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Calin Iulian Martin, "Liouville-type results for time-dependent stratified water flows over
variable bottom in the \beta-plane approximation", arXiv:2310.06937 (Physics of Fluids, 2023,
DOI 10.1063/5.0156126), https://arxiv.org/abs/2310.06937. Original paper copyright (c) 2023
Calin Iulian Martin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2310_06937.Vorticity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pressure Hydrostaticity, Main Liouville Theorem, Remark 2.3, and Witnesses

This module completes the formalization of Theorem 2.1 and Remark 2.3 of arXiv:2310.06937,
together with intended-domain non-vacuity witnesses and the compiled counterexample for the
pressure-gauge discrepancy documented in `README.md#formalization-notes`.

1. **Single-layer pressure integration and boundedness rigidity**: When a $\beta$-plane Euler
   layer has spatially constant velocity `(u₀(t), 0, w₀(t))`, integrating the Euler momentum
   equations determines the pressure up to an arbitrary spatial integration constant `C(t)`:
   $$P(x, y, z, t) = C(t) - \rho \Bigl[(2\omega w_0(t) + u_0'(t)) x
     + (\beta u_0(t) + \omega^2) \frac{y^2}{2}
     + (g + w_0'(t) - 2\omega u_0(t) - \omega^2 R) z\Bigr].$$
   Spatial boundedness of `P` on a horizontally unbounded finite-depth layer forces
   $u_0(t) = -\omega R / 2$, $w_0(t) = 0$, and $P(x, y, z, t) = C(t) - \rho g z$ (hydrostatic
   pressure up to the time-dependent gauge constant $C(t)$).
2. **Two-layer Liouville theorem (Theorem 2.1)**:
   * *Part 1 (iff)*: `theorem_main_part1_iff` — for a bounded-velocity two-layer $\beta$-plane
     flow over finite-depth layers, both layers have constant vorticity if and only if
     $(u, v, w) = (u_0(t), 0, w_0(t))$ and $(\tilde u, \tilde v, \tilde w) =
     (\tilde u_0(t), 0, \tilde w_0(t))$.
   * *Part 2 (bounded pressure + $y$-dependent bed)*: `theorem_main_velocity_and_pressure` — if
     $b(x, y) = b_0(y)$ and both pressures $P, \tilde P$ are spatially bounded, then
     $u = \tilde u = -\omega R / 2$, $v = w = \tilde v = \tilde w = 0$, and there exist
     time-dependent gauge constants $C(t), \tilde C(t)$ such that
     $P(x, y, z, t) = C(t) - \rho g z$ and $\tilde P(x, y, z, t) = \tilde C(t) - \tilde\rho g z$.
   * *Part 3 (interface and free surface)*: `theorem_main_interface_and_freeSurface` — if
     moreover $\rho \neq \tilde\rho$, then the interface is spatially flat and constant in time,
     $\eta(x, y, t) = \eta_0$ (with $\eta_0 = (C(t) - \tilde C(t)) / ((\rho - \tilde\rho) g)$),
     and the free surface satisfies
     $$\tilde\eta(x, y, t) = \frac{\tilde C(t) - p(x + \frac{\omega R}{2} t, y)}{\tilde\rho g}$$
     and solves the traveling-wave transport equation
     $\tilde\eta_t - \frac{\omega R}{2} \tilde\eta_x = 0$ (which further forces $\tilde C(t)$ and
     hence $C(t)$ to be constant in time whenever $p$ is differentiable!).
     Under the normalized pressure gauge $C(t) = \tilde C(t) = 0$ (`theorem_main_normalized_gauge`),
     this recovers $\eta \equiv 0$ and $\tilde\eta(x, y, t) = -p(x + \frac{\omega R}{2} t, y) /
     (\tilde\rho g)$ verbatim.
3. **Remark 2.3 (non-existence for $x$-dependent bounded bed)**:
   `remark_x_dep_no_bounded_pressure_solution` — if $b(x, y)$ is bounded and $b_x(x_0, y_0) \neq 0$
   at some point, then no constant-vorticity solution with bounded velocity and bounded lower
   pressure exists.
4. **Intended-domain non-vacuity witness**: `exists_nontrivial_twoLayerBetaPlaneFlow` constructs
   a genuine non-flat $y$-dependent bottom $b(x, y) = -2 + \frac{1}{2} \sin y$, flat interface
   $\eta \equiv 0$, non-trivial traveling free surface
   $\tilde\eta(x, y, t) = 2 + \frac{1}{2} \cos(x + \frac{\omega R}{2} t) \cos y$, distinct
   densities $\rho = 2, \tilde\rho = 1$, and normalized hydrostatic pressures satisfying every
   hypothesis of Theorem 2.1 simultaneously.
5. **Compiled counterexample to the literal unnormalized statement of Theorem 2.1**:
   `erratum_pressure_gauge_counterexample` exhibits a bounded two-layer solution satisfying every
   stated hypothesis of Theorem 2.1 with shifted pressure gauges $C = 2, \tilde C = 1$
   (hence $\eta \equiv 1 / ((\rho - \tilde\rho) g) \neq 0$ and
   $\tilde\eta = (1 - p(x + \frac{\omega R}{2} t, y)) / (\tilde\rho g) \neq -p / (\tilde\rho g)$).

## Main declarations

* `Papers.arxiv_2310_06937.IsBetaPlaneEulerLayer.pressure_formula_of_spatial_const`
* `Papers.arxiv_2310_06937.IsBetaPlaneEulerLayer.velocity_rigid_and_hydrostatic_of_bounded_pressure`
* `Papers.arxiv_2310_06937.theorem_main_part1_iff`
* `Papers.arxiv_2310_06937.theorem_main_velocity_and_pressure`
* `Papers.arxiv_2310_06937.theorem_main_interface_and_freeSurface`
* `Papers.arxiv_2310_06937.theorem_main_normalized_gauge`
* `Papers.arxiv_2310_06937.remark_x_dep_no_bounded_pressure_solution`
* `Papers.arxiv_2310_06937.exists_nontrivial_twoLayerBetaPlaneFlow`
* `Papers.arxiv_2310_06937.erratum_pressure_gauge_counterexample`

## Source correspondence

* `Liouville_interface_betaplane_archiv_version.tex`:
  * Theorem 2.1 (lines 253–383): `theorem_main_part1_iff`,
    `theorem_main_velocity_and_pressure`, `theorem_main_interface_and_freeSurface`,
    `theorem_main_normalized_gauge`, `erratum_pressure_gauge_counterexample`.
  * Remark 2.3 (lines 385–387): `remark_x_dep_no_bounded_pressure_solution`.

See `README.md#formalization-notes` for full details on the pressure-gauge integration
constants `C(t)` and `C̃(t)` in Theorem 2.1 (refuted by
`erratum_pressure_gauge_counterexample` and repaired in
`theorem_main_interface_and_freeSurface` and `theorem_main_normalized_gauge`).
-/

@[expose] public section

noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Set Filter

namespace Papers.«arxiv_2310_06937»

/-! ### Section 1: Single-layer pressure integration and rigidity -/

section PressureRigidity

/-- If a quadratic polynomial `A * x + B * (y^2 / 2) + D * z + C` is bounded on
`layerOpen hLow hHigh` admitting a bounded vertical section `z(x, y)`, then `A = 0` and
`B = 0`. -/
theorem quad_coeffs_xy_eq_zero_of_bounded_on_layer {hLow hHigh : ℝ → ℝ → ℝ}
    (hsec : ∃ Mz : ℝ, ∀ x y : ℝ, ∃ z : ℝ, hLow x y < z ∧ z < hHigh x y ∧ |z| ≤ Mz)
    {A B D C : ℝ}
    (hbdd : ∃ M : ℝ, ∀ p ∈ layerOpen hLow hHigh,
      |A * p 0 + B * (p 1 ^ 2 / 2) + D * p 2 + C| ≤ M) :
    A = 0 ∧ B = 0 := by
  obtain ⟨Mz, hMz⟩ := hsec
  obtain ⟨M, hM⟩ := hbdd
  have hA : A = 0 := by
    by_contra hA_ne
    set x := (|M| + |D| * |Mz| + |C| + 1) / |A|
    obtain ⟨z, hz1, hz2, hzb⟩ := hMz x 0
    have hmem : mkVec3 x 0 z ∈ layerOpen hLow hHigh := ⟨hz1, hz2⟩
    have hbound := hM (mkVec3 x 0 z) hmem
    simp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, mul_zero, add_zero] at hbound
    have hAx : |A * x| = |M| + |D| * |Mz| + |C| + 1 := by
      rw [abs_mul, abs_of_pos (div_pos (by positivity) (abs_pos.mpr hA_ne))]
      field_simp [abs_ne_zero.mpr hA_ne]
    have hDz : |D * z| ≤ |D| * |Mz| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hzb.trans (le_abs_self Mz)) (abs_nonneg D)
    have htri : |A * x| ≤ |A * x + D * z + C| + |D * z| + |C| := by
      have h1 := abs_add_le (A * x + D * z + C) (-(D * z + C))
      have h2 : A * x + D * z + C + -(D * z + C) = A * x := by ring
      rw [h2, abs_neg] at h1
      exact h1.trans (by linarith [abs_add_le (D * z) C])
    linarith [le_abs_self M]
  have hB : B = 0 := by
    by_contra hB_ne
    set R := 2 * (|M| + |D| * |Mz| + |C| + 1) / |B| + 1
    have hR_pos : 0 < R := by positivity
    set y := Real.sqrt R
    have hy_sq : y ^ 2 = R := Real.sq_sqrt hR_pos.le
    obtain ⟨z, hz1, hz2, hzb⟩ := hMz 0 y
    have hmem : mkVec3 0 y z ∈ layerOpen hLow hHigh := ⟨hz1, hz2⟩
    have hbound := hM (mkVec3 0 y z) hmem
    simp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two, mul_zero, zero_add] at hbound
    have hBy : |B * (y ^ 2 / 2)| = |M| + |D| * |Mz| + |C| + 1 + |B| / 2 := by
      rw [hy_sq, abs_mul, abs_div, abs_of_pos hR_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp only [R]
      have hBpos : |B| ≠ 0 := abs_ne_zero.mpr hB_ne
      field_simp [hBpos]
    have hDz : |D * z| ≤ |D| * |Mz| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hzb.trans (le_abs_self Mz)) (abs_nonneg D)
    have htri : |B * (y ^ 2 / 2)| ≤ |B * (y ^ 2 / 2) + D * z + C| + |D * z| + |C| := by
      have h1 := abs_add_le (B * (y ^ 2 / 2) + D * z + C) (-(D * z + C))
      have h2 : B * (y ^ 2 / 2) + D * z + C + -(D * z + C) = B * (y ^ 2 / 2) := by ring
      rw [h2, abs_neg] at h1
      exact h1.trans (by linarith [abs_add_le (D * z) C])
    have hBabs : 0 < |B| := abs_pos.mpr hB_ne
    linarith [le_abs_self M]
  exact ⟨hA, hB⟩

/-- Explicit pressure integration for a single $\beta$-plane Euler layer whose velocity is
spatially constant `(u₀(t), 0, w₀(t))`: for every `t`, there exists a constant `C_t` such that
`P(x, y, z, t) = C_t - ρ * ((2 ω w₀(t) + u₀'(t)) x + (β u₀(t) + ω²) (y² / 2) +
  (g + w₀'(t) - 2 ω u₀(t) - ω² R) z)` on `U t`. -/
theorem IsBetaPlaneEulerLayer.pressure_formula_of_spatial_const
    {c : Params} {ρ : ℝ} {hLow hHigh : ℝ → ℝ → ℝ → ℝ}
    {u v w P : Vec3 → ℝ → ℝ} {u₀ w₀ : ℝ → ℝ}
    (hLowCont : ∀ t, Continuous (fun q : ℝ × ℝ ↦ hLow q.1 q.2 t))
    (hHighCont : ∀ t, Continuous (fun q : ℝ × ℝ ↦ hHigh q.1 q.2 t))
    (hLowContT : ∀ x y, Continuous (fun t ↦ hLow x y t))
    (hHighContT : ∀ x y, Continuous (fun t ↦ hHigh x y t))
    (hsep : ∀ x y t, hLow x y t < hHigh x y t)
    (hl : IsBetaPlaneEulerLayer c ρ (fun t ↦ layerOpen (fun x y ↦ hLow x y t)
      (fun x y ↦ hHigh x y t)) u v w P)
    (hvel : ∀ t, ∀ p ∈ layerOpen (fun x y ↦ hLow x y t) (fun x y ↦ hHigh x y t),
      u p t = u₀ t ∧ v p t = 0 ∧ w p t = w₀ t) :
    ∀ t, ∃ C_t : ℝ, ∀ p ∈ layerOpen (fun x y ↦ hLow x y t) (fun x y ↦ hHigh x y t),
      P p t = C_t - ρ * ((2 * c.omega * w₀ t + deriv u₀ t) * p 0 +
        (c.beta * u₀ t + c.omega ^ 2) * (p 1 ^ 2 / 2) +
        (c.gravity + deriv w₀ t - 2 * c.omega * u₀ t - c.omega ^ 2 * c.radius) * p 2) := by
  intro t
  set S := layerOpen (fun x y ↦ hLow x y t) (fun x y ↦ hHigh x y t)
  have hS : IsOpen S := isOpen_layerOpen (hLowCont t) (hHighCont t)
  have hconn : IsConnected S := isConnected_layerOpen (hLowCont t) (hHighCont t)
    (fun x y ↦ hsep x y t)
  have hopen_t : ∀ p ∈ S, ∀ᶠ s in 𝓝 t,
      p ∈ layerOpen (fun x y ↦ hLow x y s) (fun x y ↦ hHigh x y s) := by
    intro p ⟨hp1, hp2⟩
    have h1 : ∀ᶠ s in 𝓝 t, hLow (p 0) (p 1) s < p 2 :=
      (hLowContT (p 0) (p 1)).continuousAt.eventually (gt_mem_nhds hp1)
    have h2 : ∀ᶠ s in 𝓝 t, p 2 < hHigh (p 0) (p 1) s :=
      (hHighContT (p 0) (p 1)).continuousAt.eventually (lt_mem_nhds hp2)
    filter_upwards [h1, h2] with s hs1 hs2
    exact ⟨hs1, hs2⟩
  set A := 2 * c.omega * w₀ t + deriv u₀ t
  set B := c.beta * u₀ t + c.omega ^ 2
  set D := c.gravity + deriv w₀ t - 2 * c.omega * u₀ t - c.omega ^ 2 * c.radius
  set Q : Vec3 → ℝ := fun p ↦ P p t + ρ * (A * p 0 + B * (p 1 ^ 2 / 2) + D * p 2)
  have hp_proj : ∀ j : Fin 3, Differentiable ℝ (fun p : Vec3 ↦ p j) := fun j ↦
    (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).differentiable
  have hy2_diff : Differentiable ℝ (fun p : Vec3 ↦ p 1 ^ 2 / 2) := by
    have h1 : Differentiable ℝ (fun p : Vec3 ↦ (1 / 2 : ℝ) * (p 1 * p 1)) :=
      ((hp_proj 1).fun_mul (hp_proj 1)).const_mul (1 / 2)
    convert h1 using 1
    ext p
    ring
  have hpoly_diff : Differentiable ℝ (fun p : Vec3 ↦ A * p 0 + B * (p 1 ^ 2 / 2) + D * p 2) :=
    (((hp_proj 0).const_mul A).fun_add (hy2_diff.const_mul B)).fun_add ((hp_proj 2).const_mul D)
  have hQ_diff : DifferentiableOn ℝ Q S :=
    ((hl.contDiff_P t).differentiableOn (by norm_num)).add
      (hpoly_diff.const_mul ρ).differentiableOn
  have hρ_ne : ρ ≠ 0 := hl.hρ.ne'
  have hP_pd : ∀ p ∈ S,
      pderiv 0 (fun q ↦ P q t) p = -(ρ * A) ∧
      pderiv 1 (fun q ↦ P q t) p = -(ρ * (B * p 1)) ∧
      pderiv 2 (fun q ↦ P q t) p = -(ρ * D) := by
    intro p hp
    have hnhds := hS.mem_nhds hp
    have hevu : (fun q ↦ u q t) =ᶠ[𝓝 p] fun _ ↦ u₀ t :=
      Filter.eventually_of_mem hnhds fun q hq ↦ (hvel t q hq).1
    have hevv : (fun q ↦ v q t) =ᶠ[𝓝 p] fun _ ↦ 0 :=
      Filter.eventually_of_mem hnhds fun q hq ↦ (hvel t q hq).2.1
    have hevw : (fun q ↦ w q t) =ᶠ[𝓝 p] fun _ ↦ w₀ t :=
      Filter.eventually_of_mem hnhds fun q hq ↦ (hvel t q hq).2.2
    have hpu : ∀ i : Fin 3, pderiv i (fun q ↦ u q t) p = 0 := fun i ↦ by
      rw [pderiv_congr_nhds i hevu, pderiv_const]
    have hpv : ∀ i : Fin 3, pderiv i (fun q ↦ v q t) p = 0 := fun i ↦ by
      rw [pderiv_congr_nhds i hevv, pderiv_const]
    have hpw : ∀ i : Fin 3, pderiv i (fun q ↦ w q t) p = 0 := fun i ↦ by
      rw [pderiv_congr_nhds i hevw, pderiv_const]
    have ht_u : tderiv u p t = deriv u₀ t := by
      rw [tderiv_def]
      have hev : (fun s ↦ u p s) =ᶠ[𝓝 t] u₀ :=
        (hopen_t p hp).mono fun s hs ↦ (hvel s p hs).1
      exact hev.deriv_eq
    have ht_v : tderiv v p t = 0 := by
      rw [tderiv_def]
      have hev : (fun s ↦ v p s) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        (hopen_t p hp).mono fun s hs ↦ (hvel s p hs).2.1
      rw [hev.deriv_eq, deriv_const]
    have ht_w : tderiv w p t = deriv w₀ t := by
      rw [tderiv_def]
      have hev : (fun s ↦ w p s) =ᶠ[𝓝 t] w₀ :=
        (hopen_t p hp).mono fun s hs ↦ (hvel s p hs).2.2
      exact hev.deriv_eq
    have hex := hl.euler_x t p hp
    have hey := hl.euler_y t p hp
    have hez := hl.euler_z t p hp
    have hvp := hvel t p hp
    change tderiv u p t + u p t * pderiv 0 (fun q ↦ u q t) p + v p t * pderiv 1 (fun q ↦ u q t) p +
        w p t * pderiv 2 (fun q ↦ u q t) p + 2 * c.omega * w p t - c.beta * p 1 * v p t =
        -(pderiv 0 (fun q ↦ P q t) p / ρ) at hex
    change tderiv v p t + u p t * pderiv 0 (fun q ↦ v q t) p + v p t * pderiv 1 (fun q ↦ v q t) p +
        w p t * pderiv 2 (fun q ↦ v q t) p + c.beta * p 1 * u p t + c.omega ^ 2 * p 1 =
        -(pderiv 1 (fun q ↦ P q t) p / ρ) at hey
    change tderiv w p t + u p t * pderiv 0 (fun q ↦ w q t) p + v p t * pderiv 1 (fun q ↦ w q t) p +
        w p t * pderiv 2 (fun q ↦ w q t) p - 2 * c.omega * u p t - c.omega ^ 2 * c.radius =
        -(pderiv 2 (fun q ↦ P q t) p / ρ) - c.gravity at hez
    rw [ht_u, hvp.1, hvp.2.1, hvp.2.2, hpu 0, hpu 1, hpu 2] at hex
    rw [ht_v, hvp.1, hvp.2.1, hvp.2.2, hpv 0, hpv 1, hpv 2] at hey
    rw [ht_w, hvp.1, hvp.2.1, hvp.2.2, hpw 0, hpw 1, hpw 2] at hez
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hρ_ne] at hex
      dsimp only [A]; linarith
    · field_simp [hρ_ne] at hey
      dsimp only [B]; linarith
    · field_simp [hρ_ne] at hez
      dsimp only [D]; linarith
  have hQ_pd : ∀ i : Fin 3, ∀ p ∈ S, pderiv i Q p = 0 := by
    intro i p hp
    have hPd : DifferentiableAt ℝ (fun q ↦ P q t) p :=
      ((hl.contDiff_P t).differentiableOn (by norm_num) p hp).differentiableAt (hS.mem_nhds hp)
    dsimp only [Q]
    rw [pderiv_add i hPd (hpoly_diff.const_mul ρ |>.differentiableAt),
      pderiv_const_mul i ρ (hpoly_diff p)]
    have hy2 : DifferentiableAt ℝ (fun q : Vec3 ↦ q 1 ^ 2 / 2) p := hy2_diff p
    have hpy2 : pderiv i (fun q : Vec3 ↦ q 1 ^ 2 / 2) p =
        p 1 * (if (1 : Fin 3) = i then 1 else 0) := by
      have heq : (fun q : Vec3 ↦ q 1 ^ 2 / 2) = fun q : Vec3 ↦ (1 / 2 : ℝ) * (q 1 * q 1) := by
        ext q; ring
      rw [heq, pderiv_const_mul i (1 / 2) ((hp_proj 1 p).fun_mul (hp_proj 1 p)),
        pderiv_mul i (hp_proj 1 p) (hp_proj 1 p), pderiv_coord i 1 p]
      ring
    rw [pderiv_const_mul_add_three i A B D (hp_proj 0 p) hy2 (hp_proj 2 p),
      pderiv_coord i 0 p, hpy2, pderiv_coord i 2 p]
    obtain ⟨hP0, hP1, hP2⟩ := hP_pd p hp
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · simp only [Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, hP0]; ring
    · simp only [Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero, hP1]; ring
    · simp only [Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_add, hP2]; ring
  obtain ⟨p₀, hp₀⟩ := hconn.nonempty
  refine ⟨Q p₀, fun p hp ↦ ?_⟩
  have hQp : Q p = Q p₀ := eq_of_pderiv_eq_zero_on_connected hS hconn hQ_diff
    (hQ_pd 0) (hQ_pd 1) (hQ_pd 2) hp hp₀
  dsimp only [Q] at *
  linarith

/-- **Single-layer velocity rigidity and hydrostatic pressure**:
If a classical $\beta$-plane Euler layer has spatially constant velocity `(u₀(t), 0, w₀(t))` and
spatially bounded pressure `P` on a horizontally unbounded finite-depth layer `U(t)`, then:
1. `u₀(t) = -ω R / 2` for all `t`,
2. `w₀(t) = 0` for all `t`, and
3. there exists a time-dependent gauge function `C : ℝ → ℝ` such that
   `P(x, y, z, t) = C(t) - ρ g z` for all `t` and all `(x, y, z) ∈ U(t)`. -/
theorem IsBetaPlaneEulerLayer.velocity_rigid_and_hydrostatic_of_bounded_pressure
    {c : Params} {ρ : ℝ} {hLow hHigh : ℝ → ℝ → ℝ → ℝ}
    {u v w P : Vec3 → ℝ → ℝ} {u₀ w₀ : ℝ → ℝ}
    (hLowCont : ∀ t, Continuous (fun q : ℝ × ℝ ↦ hLow q.1 q.2 t))
    (hHighCont : ∀ t, Continuous (fun q : ℝ × ℝ ↦ hHigh q.1 q.2 t))
    (hLowContT : ∀ x y, Continuous (fun t ↦ hLow x y t))
    (hHighContT : ∀ x y, Continuous (fun t ↦ hHigh x y t))
    (hsep : ∀ x y t, hLow x y t < hHigh x y t)
    (hsec : ∀ t, ∃ Mz : ℝ, ∀ x y : ℝ, ∃ z : ℝ, hLow x y t < z ∧ z < hHigh x y t ∧ |z| ≤ Mz)
    (hl : IsBetaPlaneEulerLayer c ρ (fun t ↦ layerOpen (fun x y ↦ hLow x y t)
      (fun x y ↦ hHigh x y t)) u v w P)
    (hvel : ∀ t, ∀ p ∈ layerOpen (fun x y ↦ hLow x y t) (fun x y ↦ hHigh x y t),
      u p t = u₀ t ∧ v p t = 0 ∧ w p t = w₀ t)
    (hP_bdd : IsSpatiallyBoundedOn (fun t ↦ layerOpen (fun x y ↦ hLow x y t)
      (fun x y ↦ hHigh x y t)) P) :
    (∀ t, u₀ t = -(c.omega * c.radius / 2)) ∧
    (∀ t, w₀ t = 0) ∧
    (∃ C : ℝ → ℝ, ∀ t, ∀ p ∈ layerOpen (fun x y ↦ hLow x y t) (fun x y ↦ hHigh x y t),
      P p t = C t - ρ * c.gravity * p 2) := by
  have hPform := hl.pressure_formula_of_spatial_const hLowCont hHighCont hLowContT hHighContT
    hsep hvel
  have hρ_ne : ρ ≠ 0 := hl.hρ.ne'
  have hu0 : ∀ t, u₀ t = -(c.omega * c.radius / 2) := by
    intro t
    obtain ⟨C_t, hCt⟩ := hPform t
    obtain ⟨M, hM⟩ := hP_bdd t
    have hcoeff := quad_coeffs_xy_eq_zero_of_bounded_on_layer (hsec t) (by
      refine ⟨M, fun p hp ↦ ?_⟩
      have h1 : (-(ρ * (2 * c.omega * w₀ t + deriv u₀ t))) * p 0 +
          (-(ρ * (c.beta * u₀ t + c.omega ^ 2))) * (p 1 ^ 2 / 2) +
          (-(ρ * (c.gravity + deriv w₀ t - 2 * c.omega * u₀ t - c.omega ^ 2 * c.radius))) * p 2 +
          C_t = P p t := by
        rw [hCt p hp]; ring
      rw [h1]
      exact hM p hp)
    have hB0 : c.beta * u₀ t + c.omega ^ 2 = 0 := by
      have h := hcoeff.2
      have h2 : ρ * (c.beta * u₀ t + c.omega ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left hρ_ne
    have hu_eq : u₀ t = -(c.omega ^ 2) / c.beta := by
      have hβ : c.beta ≠ 0 := c.beta_pos.ne'
      field_simp [hβ]
      linarith
    rw [hu_eq, c.neg_omega_sq_div_beta]
  have hw0 : ∀ t, w₀ t = 0 := by
    intro t
    obtain ⟨C_t, hCt⟩ := hPform t
    obtain ⟨M, hM⟩ := hP_bdd t
    have hcoeff := quad_coeffs_xy_eq_zero_of_bounded_on_layer (hsec t) (by
      refine ⟨M, fun p hp ↦ ?_⟩
      have h1 : (-(ρ * (2 * c.omega * w₀ t + deriv u₀ t))) * p 0 +
          (-(ρ * (c.beta * u₀ t + c.omega ^ 2))) * (p 1 ^ 2 / 2) +
          (-(ρ * (c.gravity + deriv w₀ t - 2 * c.omega * u₀ t - c.omega ^ 2 * c.radius))) * p 2 +
          C_t = P p t := by
        rw [hCt p hp]; ring
      rw [h1]
      exact hM p hp)
    have hA0 : 2 * c.omega * w₀ t + deriv u₀ t = 0 := by
      have h := hcoeff.1
      have h2 : ρ * (2 * c.omega * w₀ t + deriv u₀ t) = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left hρ_ne
    have hdu0 : deriv u₀ t = 0 := by
      have hfun : u₀ = fun _ ↦ -(c.omega * c.radius / 2) := funext hu0
      rw [hfun, deriv_const]
    rw [hdu0, add_zero] at hA0
    exact (mul_eq_zero.mp hA0).resolve_left (mul_ne_zero two_ne_zero c.hOmega.ne')
  have hP_hyd : ∀ t, ∃ C_t : ℝ, ∀ p ∈ layerOpen (fun x y ↦ hLow x y t) (fun x y ↦ hHigh x y t),
      P p t = C_t - ρ * c.gravity * p 2 := by
    intro t
    obtain ⟨C_t, hCt⟩ := hPform t
    refine ⟨C_t, fun p hp ↦ ?_⟩
    have hdu0 : deriv u₀ t = 0 := by
      rw [show u₀ = fun _ ↦ -(c.omega * c.radius / 2) from funext hu0, deriv_const]
    have hdw0 : deriv w₀ t = 0 := by
      rw [show w₀ = fun _ ↦ (0 : ℝ) from funext hw0, deriv_const]
    rw [hCt p hp, hu0 t, hw0 t, hdu0, hdw0]
    have h1 := c.beta_mul_drift_add_omega_sq
    have h2 := c.coriolis_centripetal_cancel
    linear_combination -(ρ * (p 1 ^ 2 / 2)) * h1 + (ρ * p 2) * h2
  exact ⟨hu0, hw0, ⟨fun t ↦ (hP_hyd t).choose, fun t p hp ↦ (hP_hyd t).choose_spec p hp⟩⟩

end PressureRigidity

/-! ### Section 2: Main Liouville Theorem (Theorem `\label{main}`) -/

section MainTheorem

/-- **Theorem `\label{main}`, Part 1 (equivalence for bounded-velocity two-layer flows)**:
For a two-layer stratified $\beta$-plane water flow with spatially bounded velocities `(u, v, w)`
and `(ũ, ṽ, w̃)`, the flow has constant vorticity in both layers if and only if `u, w, ũ, w̃`
depend only on time `t` and `v = ṽ = 0` throughout their respective domains. -/
theorem theorem_main_part1_iff {c : Params} {ρ ρTilde : ℝ}
    {b : ℝ → ℝ → ℝ} {η ηTilde : ℝ → ℝ → ℝ → ℝ} {pSurf : ℝ → ℝ → ℝ}
    {u v w P uTilde vTilde wTilde PTilde : Vec3 → ℝ → ℝ}
    (hflow : IsTwoLayerBetaPlaneFlow c ρ ρTilde b η ηTilde pSurf
      u v w P uTilde vTilde wTilde PTilde)
    (hu_bdd : IsSpatiallyBoundedOn (lowerInterior b η) u)
    (hv_bdd : IsSpatiallyBoundedOn (lowerInterior b η) v)
    (hw_bdd : IsSpatiallyBoundedOn (lowerInterior b η) w)
    (huT_bdd : IsSpatiallyBoundedOn (upperInterior η ηTilde) uTilde)
    (hvT_bdd : IsSpatiallyBoundedOn (upperInterior η ηTilde) vTilde)
    (hwT_bdd : IsSpatiallyBoundedOn (upperInterior η ηTilde) wTilde) :
    (HasConstantVorticity (lowerInterior b η) u v w ∧
      HasConstantVorticity (upperInterior η ηTilde) uTilde vTilde wTilde) ↔
    ((∃ u₀ w₀ : ℝ → ℝ, ∀ t, ∀ p ∈ lowerDomain b η t, u p t = u₀ t ∧ v p t = 0 ∧ w p t = w₀ t) ∧
      (∃ uT₀ wT₀ : ℝ → ℝ, ∀ t, ∀ p ∈ upperDomain η ηTilde t,
        uTilde p t = uT₀ t ∧ vTilde p t = 0 ∧ wTilde p t = wT₀ t)) := by
  constructor
  · rintro ⟨hvort_low, hvort_up⟩
    obtain ⟨u₀, w₀, hlow_open⟩ := hflow.lowerEuler.velocity_spatial_const_and_v_eq_zero
      (hLow := fun x y _ ↦ b x y) (hHigh := η)
      (fun _ ↦ hflow.cont_b) hflow.cont_η (fun _ _ ↦ continuous_const) hflow.cont_η_t
      hflow.lt_b_η hvort_low hu_bdd hv_bdd hw_bdd
    obtain ⟨uT₀, wT₀, hup_open⟩ := hflow.upperEuler.velocity_spatial_const_and_v_eq_zero
      (hLow := η) (hHigh := ηTilde)
      hflow.cont_η hflow.cont_ηTilde hflow.cont_η_t hflow.cont_ηTilde_t
      hflow.lt_η_ηTilde hvort_up huT_bdd hvT_bdd hwT_bdd
    refine ⟨⟨u₀, w₀, fun t p hp ↦ ⟨?_, ?_, ?_⟩⟩, ⟨uT₀, wT₀, fun t p hp ↦ ⟨?_, ?_, ?_⟩⟩⟩
    · exact eq_const_on_layerClosed_of_layerOpen (fun x y ↦ hflow.lt_b_η x y t)
        (hflow.cont_lower_u t) (fun q hq ↦ (hlow_open t q hq).1) p hp
    · exact eq_const_on_layerClosed_of_layerOpen (fun x y ↦ hflow.lt_b_η x y t)
        (hflow.cont_lower_v t) (fun q hq ↦ (hlow_open t q hq).2.1) p hp
    · exact eq_const_on_layerClosed_of_layerOpen (fun x y ↦ hflow.lt_b_η x y t)
        (hflow.cont_lower_w t) (fun q hq ↦ (hlow_open t q hq).2.2) p hp
    · exact eq_const_on_layerClosed_of_layerOpen (fun x y ↦ hflow.lt_η_ηTilde x y t)
        (hflow.cont_upper_u t) (fun q hq ↦ (hup_open t q hq).1) p hp
    · exact eq_const_on_layerClosed_of_layerOpen (fun x y ↦ hflow.lt_η_ηTilde x y t)
        (hflow.cont_upper_v t) (fun q hq ↦ (hup_open t q hq).2.1) p hp
    · exact eq_const_on_layerClosed_of_layerOpen (fun x y ↦ hflow.lt_η_ηTilde x y t)
        (hflow.cont_upper_w t) (fun q hq ↦ (hup_open t q hq).2.2) p hp
  · rintro ⟨⟨u₀, w₀, hlow⟩, ⟨uT₀, wT₀, hup⟩⟩
    refine ⟨?_, ?_⟩
    · exact hasConstantVorticity_of_spatial_const (fun t ↦ hflow.lowerEuler.isOpen_dom t)
        (u₀ := u₀) (v₀ := fun _ ↦ 0) (w₀ := w₀)
        (fun t p hp ↦ hlow t p (layerOpen_subset_layerClosed _ _ hp))
    · exact hasConstantVorticity_of_spatial_const (fun t ↦ hflow.upperEuler.isOpen_dom t)
        (u₀ := uT₀) (v₀ := fun _ ↦ 0) (w₀ := wT₀)
        (fun t p hp ↦ hup t p (layerOpen_subset_layerClosed _ _ hp))

/-- **Theorem `\label{main}`, Part 2 (velocity rigidity and hydrostatic pressure)**:
If, in addition to the hypotheses of Part 1, the layers admit bounded vertical sections (`hsec_low`,
`hsec_up`), the bottom defining function `b` depends only on `y` (`∃ b₀, ∀ x y, b x y = b₀ y`),
and both pressures `P` and `P̃` are spatially bounded, then `u = ũ = -ω R / 2` and
`v = w = ṽ = w̃ = 0` throughout both closed layers, and the pressures are hydrostatic up to
time-independent constants `C₀, C̃₀ ∈ ℝ`:
`P(x, y, z, t) = C₀ - ρ g z` in `D_η(t)` and `P̃(x, y, z, t) = C̃₀ - ρ̃ g z` in `D_{η, η̃}(t)`. -/
theorem theorem_main_velocity_and_pressure {c : Params} {ρ ρTilde : ℝ}
    {b : ℝ → ℝ → ℝ} {η ηTilde : ℝ → ℝ → ℝ → ℝ} {pSurf : ℝ → ℝ → ℝ}
    {u v w P uTilde vTilde wTilde PTilde : Vec3 → ℝ → ℝ}
    (hflow : IsTwoLayerBetaPlaneFlow c ρ ρTilde b η ηTilde pSurf
      u v w P uTilde vTilde wTilde PTilde)
    (hsec_low : ∀ t, ∃ Mz : ℝ, ∀ x y : ℝ, ∃ z : ℝ, b x y < z ∧ z < η x y t ∧ |z| ≤ Mz)
    (hsec_up : ∀ t, ∃ Mz : ℝ, ∀ x y : ℝ, ∃ z : ℝ, η x y t < z ∧ z < ηTilde x y t ∧ |z| ≤ Mz)
    (hvort_low : HasConstantVorticity (lowerInterior b η) u v w)
    (hvort_up : HasConstantVorticity (upperInterior η ηTilde) uTilde vTilde wTilde)
    (hu_bdd : IsSpatiallyBoundedOn (lowerInterior b η) u)
    (hv_bdd : IsSpatiallyBoundedOn (lowerInterior b η) v)
    (hw_bdd : IsSpatiallyBoundedOn (lowerInterior b η) w)
    (huT_bdd : IsSpatiallyBoundedOn (upperInterior η ηTilde) uTilde)
    (hvT_bdd : IsSpatiallyBoundedOn (upperInterior η ηTilde) vTilde)
    (hwT_bdd : IsSpatiallyBoundedOn (upperInterior η ηTilde) wTilde)
    (hb_y : ∃ b₀ : ℝ → ℝ, ∀ x y, b x y = b₀ y)
    (hP_bdd : IsSpatiallyBoundedOn (lowerInterior b η) P)
    (hPT_bdd : IsSpatiallyBoundedOn (upperInterior η ηTilde) PTilde) :
    (∀ t, ∀ p ∈ lowerDomain b η t,
      u p t = -(c.omega * c.radius / 2) ∧ v p t = 0 ∧ w p t = 0) ∧
    (∀ t, ∀ p ∈ upperDomain η ηTilde t,
      uTilde p t = -(c.omega * c.radius / 2) ∧ vTilde p t = 0 ∧ wTilde p t = 0) ∧
    (∃ C₀ CT₀ : ℝ,
      (∀ t, ∀ p ∈ lowerDomain b η t, P p t = C₀ - ρ * c.gravity * p 2) ∧
      (∀ t, ∀ p ∈ upperDomain η ηTilde t, PTilde p t = CT₀ - ρTilde * c.gravity * p 2)) := by
  obtain ⟨⟨u₀, w₀, hlow_cl⟩, ⟨uT₀, wT₀, hup_cl⟩⟩ :=
    (theorem_main_part1_iff hflow hu_bdd hv_bdd hw_bdd huT_bdd hvT_bdd hwT_bdd).mp
      ⟨hvort_low, hvort_up⟩
  have hlow_open : ∀ t, ∀ p ∈ lowerInterior b η t, u p t = u₀ t ∧ v p t = 0 ∧ w p t = w₀ t :=
    fun t p hp ↦ hlow_cl t p (layerOpen_subset_layerClosed _ _ hp)
  have hup_open : ∀ t, ∀ p ∈ upperInterior η ηTilde t,
      uTilde p t = uT₀ t ∧ vTilde p t = 0 ∧ wTilde p t = wT₀ t :=
    fun t p hp ↦ hup_cl t p (layerOpen_subset_layerClosed _ _ hp)
  obtain ⟨b₀, hb₀⟩ := hb_y
  have hw0_bed : ∀ t, w₀ t = 0 := fun t ↦ by
    have hbed := hflow.kinBed 0 0 t
    have hmem : mkVec3 0 0 (b 0 0) ∈ lowerDomain b η t :=
      ⟨le_refl _, (hflow.lt_b_η 0 0 t).le⟩
    have hvals := hlow_cl t _ hmem
    have hbx : hderivX b 0 0 = 0 := by
      rw [hderivX_def, show (fun x' ↦ b x' 0) = fun _ ↦ b₀ 0 from funext fun x' ↦ hb₀ x' 0,
        deriv_const]
    rw [hvals.1, hvals.2.1, hvals.2.2, hbx] at hbed
    linarith
  obtain ⟨hu0_eq, _, ⟨C, hP_open⟩⟩ :=
    hflow.lowerEuler.velocity_rigid_and_hydrostatic_of_bounded_pressure
      (hLow := fun x y _ ↦ b x y) (hHigh := η)
      (fun _ ↦ hflow.cont_b) hflow.cont_η (fun _ _ ↦ continuous_const) hflow.cont_η_t
      hflow.lt_b_η hsec_low hlow_open hP_bdd
  obtain ⟨huT0_eq, hwT0_eq, ⟨CTilde, hPT_open⟩⟩ :=
    hflow.upperEuler.velocity_rigid_and_hydrostatic_of_bounded_pressure
      (hLow := η) (hHigh := ηTilde)
      hflow.cont_η hflow.cont_ηTilde hflow.cont_η_t hflow.cont_ηTilde_t
      hflow.lt_η_ηTilde hsec_up hup_open hPT_bdd
  have hP_cl : ∀ t, ∀ p ∈ lowerDomain b η t, P p t = C t - ρ * c.gravity * p 2 := by
    intro t p hp
    have hp2 : Continuous (fun q : Vec3 ↦ q 2) :=
      (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous
    have hdiff_cont : ContinuousOn (fun q : Vec3 ↦ P q t - (C t - ρ * c.gravity * q 2))
        (lowerDomain b η t) :=
      (hflow.cont_lower_P t).sub (continuous_const.sub (continuous_const.mul hp2)).continuousOn
    have h0 := eq_const_on_layerClosed_of_layerOpen (fun x y ↦ hflow.lt_b_η x y t) hdiff_cont
      (val := 0) (fun q hq ↦ sub_eq_zero.mpr (hP_open t q hq)) p hp
    exact sub_eq_zero.mp h0
  have hPT_cl : ∀ t, ∀ p ∈ upperDomain η ηTilde t,
      PTilde p t = CTilde t - ρTilde * c.gravity * p 2 := by
    intro t p hp
    have hp2 : Continuous (fun q : Vec3 ↦ q 2) :=
      (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous
    have hdiff_cont : ContinuousOn
        (fun q : Vec3 ↦ PTilde q t - (CTilde t - ρTilde * c.gravity * q 2))
        (upperDomain η ηTilde t) :=
      (hflow.cont_upper_P t).sub (continuous_const.sub (continuous_const.mul hp2)).continuousOn
    have h0 := eq_const_on_layerClosed_of_layerOpen (fun x y ↦ hflow.lt_η_ηTilde x y t) hdiff_cont
      (val := 0) (fun q hq ↦ sub_eq_zero.mpr (hPT_open t q hq)) p hp
    exact sub_eq_zero.mp h0
  have hlow_vel : ∀ t, ∀ p ∈ lowerDomain b η t,
      u p t = -(c.omega * c.radius / 2) ∧ v p t = 0 ∧ w p t = 0 := fun t p hp ↦ by
    obtain ⟨h1, h2, h3⟩ := hlow_cl t p hp
    exact ⟨h1.trans (hu0_eq t), h2, h3.trans (hw0_bed t)⟩
  have hup_vel : ∀ t, ∀ p ∈ upperDomain η ηTilde t,
      uTilde p t = -(c.omega * c.radius / 2) ∧ vTilde p t = 0 ∧ wTilde p t = 0 := fun t p hp ↦ by
    obtain ⟨h1, h2, h3⟩ := hup_cl t p hp
    exact ⟨h1.trans (huT0_eq t), h2, h3.trans (hwT0_eq t)⟩
  have hρT_g_ne : ρTilde * c.gravity ≠ 0 :=
    mul_ne_zero hflow.upperEuler.hρ.ne' c.hGravity.ne'
  have hCT_eq : ∀ x y t, CTilde t =
      ρTilde * c.gravity * ηTilde x y t + pSurf (x + c.omega * c.radius / 2 * t) y := by
    intro x y t
    have hdyn := hflow.dynBC x y t
    have hmem_up : mkVec3 x y (ηTilde x y t) ∈ upperDomain η ηTilde t :=
      ⟨(hflow.lt_η_ηTilde x y t).le, le_refl _⟩
    have h2 := hPT_cl t _ hmem_up
    simp only [mkVec3_apply_two] at h2
    rw [h2] at hdyn
    linarith
  have hCT_diff : Differentiable ℝ CTilde := by
    have hfun : CTilde = fun t ↦ ρTilde * c.gravity * ηTilde 0 0 t +
        pSurf (0 + c.omega * c.radius / 2 * t) 0 := funext fun t ↦ hCT_eq 0 0 t
    rw [hfun]
    have hp1 : Differentiable ℝ (fun t : ℝ ↦ (0 + c.omega * c.radius / 2 * t, (0 : ℝ))) :=
      (differentiable_const 0 |>.add (differentiable_id.const_mul _)).prodMk
        (differentiable_const 0)
    exact ((hflow.diff_ηTilde_t 0 0).const_mul (ρTilde * c.gravity)).add
      (hflow.diff_pSurf.comp hp1)
  have hCT_deriv : ∀ t, deriv CTilde t = 0 := fun t ↦ by
    set X := c.omega * c.radius / 2 * t
    have hp_fderiv : HasFDerivAt (fun q : ℝ × ℝ ↦ pSurf q.1 q.2)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ pSurf q.1 q.2) (X, 0)) (X, 0) :=
      (hflow.diff_pSurf (X, 0)).hasFDerivAt
    have hX_t : HasDerivAt (fun s : ℝ ↦ (c.omega * c.radius / 2 * s, (0 : ℝ)))
        (c.omega * c.radius / 2, (0 : ℝ)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ c.omega * c.radius / 2 * s)
          (c.omega * c.radius / 2) t := by
        simpa using (hasDerivAt_id t).const_mul (c.omega * c.radius / 2)
      exact h1.prodMk (hasDerivAt_const t (0 : ℝ))
    have hp_t : HasDerivAt (fun s : ℝ ↦ pSurf (c.omega * c.radius / 2 * s) 0)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ pSurf q.1 q.2) (X, 0) (c.omega * c.radius / 2, 0)) t := by
      simpa [Function.comp_def] using hp_fderiv.comp_hasDerivAt t hX_t
    have hCT_t : HasDerivAt CTilde (ρTilde * c.gravity * sderivT ηTilde 0 0 t +
        fderiv ℝ (fun q : ℝ × ℝ ↦ pSurf q.1 q.2) (X, 0) (c.omega * c.radius / 2, 0)) t := by
      have h1 := ((hflow.diff_ηTilde_t 0 0 t).hasDerivAt.const_mul (ρTilde * c.gravity)).add hp_t
      rw [sderivT_def]
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
      simpa using hCT_eq 0 0 s
    have hp_x0 : HasDerivAt (fun x : ℝ ↦ (x, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) X :=
      (hasDerivAt_id X).prodMk (hasDerivAt_const X (0 : ℝ))
    have hp_x1 : HasDerivAt (fun x : ℝ ↦ pSurf x 0)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ pSurf q.1 q.2) (X, 0) (1, 0)) X := by
      simpa [Function.comp_def] using hp_fderiv.comp_hasDerivAt X hp_x0
    have hp_x : HasDerivAt (fun x : ℝ ↦ pSurf (x + X) 0)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ pSurf q.1 q.2) (X, 0) (1, 0)) 0 := by
      have hX_x : HasDerivAt (fun x : ℝ ↦ x + X) 1 0 := (hasDerivAt_id 0).add_const X
      have hp_x1' : HasDerivAt (fun x : ℝ ↦ pSurf x 0)
          (fderiv ℝ (fun q : ℝ × ℝ ↦ pSurf q.1 q.2) (X, 0) (1, 0)) (0 + X) := by
        simpa using hp_x1
      simpa [Function.comp_def, mul_one] using hp_x1'.comp 0 hX_x
    have hηT_x : HasDerivAt (fun x : ℝ ↦ ηTilde x 0 t)
        (-(fderiv ℝ (fun q : ℝ × ℝ ↦ pSurf q.1 q.2) (X, 0) (1, 0)) / (ρTilde * c.gravity)) 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) (CTilde t)).sub hp_x).div_const (ρTilde * c.gravity)
      simp only [zero_sub] at h1
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      have heq := hCT_eq x 0 t
      simp only [Pi.sub_apply, X]
      rw [eq_div_iff hρT_g_ne]
      linarith
    have hsx : sderivX ηTilde 0 0 t =
        -(fderiv ℝ (fun q : ℝ × ℝ ↦ pSurf q.1 q.2) (X, 0) (1, 0)) / (ρTilde * c.gravity) := by
      rw [sderivX_def, hηT_x.deriv]
    have hp_smul : fderiv ℝ (fun q : ℝ × ℝ ↦ pSurf q.1 q.2) (X, 0) (c.omega * c.radius / 2, 0) =
        c.omega * c.radius / 2 *
          fderiv ℝ (fun q : ℝ × ℝ ↦ pSurf q.1 q.2) (X, 0) (1, 0) := by
      have hpair : (c.omega * c.radius / 2, (0 : ℝ)) =
          (c.omega * c.radius / 2) • ((1 : ℝ), (0 : ℝ)) := by
        ext <;> simp
      rw [hpair, map_smul, smul_eq_mul]
    have hfs := hflow.kinFS 0 0 t
    have hmem_up : mkVec3 0 0 (ηTilde 0 0 t) ∈ upperDomain η ηTilde t :=
      ⟨(hflow.lt_η_ηTilde 0 0 t).le, le_refl _⟩
    have hv := hup_vel t _ hmem_up
    rw [hv.1, hv.2.1, hv.2.2] at hfs
    have hkin : sderivT ηTilde 0 0 t - c.omega * c.radius / 2 * sderivX ηTilde 0 0 t = 0 := by
      linarith
    rw [hsx] at hkin
    have hmul := congrArg (fun z ↦ (ρTilde * c.gravity) * z) hkin
    rw [mul_zero] at hmul
    have hmul' : ρTilde * c.gravity * sderivT ηTilde 0 0 t +
        c.omega * c.radius / 2 * fderiv ℝ (fun q : ℝ × ℝ ↦ pSurf q.1 q.2) (X, 0) (1, 0) = 0 := by
      rw [mul_sub, neg_div, mul_neg, mul_neg, sub_neg_eq_add,
        mul_left_comm (ρTilde * c.gravity), mul_div_cancel₀ _ hρT_g_ne] at hmul
      exact hmul
    rw [hCT_t.deriv, hp_smul, hmul']
  have hCT_const : ∀ t, CTilde t = CTilde 0 := fun t ↦
    is_const_of_deriv_eq_zero hCT_diff hCT_deriv t 0
  have hC_const : ∀ t, C t = C 0 := fun t ↦ by
    have hbal : ∀ x y s, C s - ρ * c.gravity * η x y s = CTilde s - ρTilde * c.gravity * η x y s :=
      fun x y s ↦ by
        have hb := hflow.balInt x y s
        have h1 := hP_cl s (mkVec3 x y (η x y s)) ⟨(hflow.lt_b_η x y s).le, le_refl _⟩
        have h2 := hPT_cl s (mkVec3 x y (η x y s)) ⟨le_refl _, (hflow.lt_η_ηTilde x y s).le⟩
        simp only [mkVec3_apply_two] at h1 h2
        rw [h1, h2] at hb
        exact hb
    by_cases hρ_eq : ρ = ρTilde
    · have ht := hbal 0 0 t
      have h0 := hbal 0 0 0
      rw [hρ_eq] at ht h0
      linarith [hCT_const t]
    · have hρ_diff_ne : (ρ - ρTilde) * c.gravity ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hρ_eq) c.hGravity.ne'
      have hη_eq : ∀ x y s, η x y s = (C s - CTilde s) / ((ρ - ρTilde) * c.gravity) :=
        fun x y s ↦ by
          have hb := hbal x y s
          rw [eq_div_iff hρ_diff_ne]
          linarith
      have hη_t0 : ∀ s, deriv (fun r ↦ η 0 0 r) s = 0 := fun s ↦ by
        have hki := hflow.kinInt.2 0 0 s
        have hmem_low : mkVec3 0 0 (η 0 0 s) ∈ lowerDomain b η s :=
          ⟨(hflow.lt_b_η 0 0 s).le, le_refl _⟩
        have hv := hlow_vel s _ hmem_low
        have hηx : sderivX η 0 0 s = 0 := by
          rw [sderivX_def, show (fun x' ↦ η x' 0 s) =
              fun _ ↦ (C s - CTilde s) / ((ρ - ρTilde) * c.gravity) from
                funext fun x' ↦ hη_eq x' 0 s,
            deriv_const]
        rw [hv.1, hv.2.1, hv.2.2, hηx] at hki
        rw [sderivT_def] at hki
        linarith
      have hη_const_t : η 0 0 t = η 0 0 0 :=
        is_const_of_deriv_eq_zero (hflow.diff_η_t 0 0) hη_t0 t 0
      have ht := hbal 0 0 t
      have h0 := hbal 0 0 0
      rw [hη_const_t, hCT_const t] at ht
      linarith
  refine ⟨hlow_vel, hup_vel, C 0, CTilde 0, ?_, ?_⟩
  · intro t p hp
    rw [hP_cl t p hp, hC_const t]
  · intro t p hp
    rw [hPT_cl t p hp, hCT_const t]

/-- **Theorem `\label{main}`, Part 3 (repaired sharp interface and free-surface characterization)**:
Under the hypotheses of Part 2 together with distinct densities `ρ ≠ ρ̃`, the interface `η` is
horizontally flat and constant in time (`∃ η₀ : ℝ, ∀ x y t, η x y t = η₀`, with
`η₀ = (C₀ - C̃₀) / ((ρ - ρ̃) g)`), and the free surface satisfies
`η̃(x, y, t) = (C̃₀ - p(x + (ω R / 2) t, y)) / (ρ̃ g)` and solves the kinematic traveling-wave
equation `η̃_t - (ω R / 2) η̃_x = 0`. -/
theorem theorem_main_interface_and_freeSurface {c : Params} {ρ ρTilde : ℝ}
    {b : ℝ → ℝ → ℝ} {η ηTilde : ℝ → ℝ → ℝ → ℝ} {pSurf : ℝ → ℝ → ℝ}
    {u v w P uTilde vTilde wTilde PTilde : Vec3 → ℝ → ℝ}
    (hflow : IsTwoLayerBetaPlaneFlow c ρ ρTilde b η ηTilde pSurf
      u v w P uTilde vTilde wTilde PTilde)
    (hsec_low : ∀ t, ∃ Mz : ℝ, ∀ x y : ℝ, ∃ z : ℝ, b x y < z ∧ z < η x y t ∧ |z| ≤ Mz)
    (hsec_up : ∀ t, ∃ Mz : ℝ, ∀ x y : ℝ, ∃ z : ℝ, η x y t < z ∧ z < ηTilde x y t ∧ |z| ≤ Mz)
    (hvort_low : HasConstantVorticity (lowerInterior b η) u v w)
    (hvort_up : HasConstantVorticity (upperInterior η ηTilde) uTilde vTilde wTilde)
    (hu_bdd : IsSpatiallyBoundedOn (lowerInterior b η) u)
    (hv_bdd : IsSpatiallyBoundedOn (lowerInterior b η) v)
    (hw_bdd : IsSpatiallyBoundedOn (lowerInterior b η) w)
    (huT_bdd : IsSpatiallyBoundedOn (upperInterior η ηTilde) uTilde)
    (hvT_bdd : IsSpatiallyBoundedOn (upperInterior η ηTilde) vTilde)
    (hwT_bdd : IsSpatiallyBoundedOn (upperInterior η ηTilde) wTilde)
    (hb_y : ∃ b₀ : ℝ → ℝ, ∀ x y, b x y = b₀ y)
    (hP_bdd : IsSpatiallyBoundedOn (lowerInterior b η) P)
    (hPT_bdd : IsSpatiallyBoundedOn (upperInterior η ηTilde) PTilde)
    (hρ_ne : ρ ≠ ρTilde) :
    ∃ η₀ C₀ CT₀ : ℝ,
      (∀ x y t, η x y t = η₀) ∧
      (∀ t, ∀ p ∈ lowerDomain b η t, P p t = C₀ - ρ * c.gravity * p 2) ∧
      (∀ t, ∀ p ∈ upperDomain η ηTilde t, PTilde p t = CT₀ - ρTilde * c.gravity * p 2) ∧
      η₀ = (C₀ - CT₀) / ((ρ - ρTilde) * c.gravity) ∧
      (∀ x y t, ηTilde x y t = (CT₀ - pSurf (x + c.omega * c.radius / 2 * t) y) /
        (ρTilde * c.gravity)) ∧
      (∀ x y t, sderivT ηTilde x y t - c.omega * c.radius / 2 * sderivX ηTilde x y t = 0) := by
  obtain ⟨_, hup_vel, C₀, CT₀, hP_cl, hPT_cl⟩ :=
    theorem_main_velocity_and_pressure hflow hsec_low hsec_up
      hvort_low hvort_up hu_bdd hv_bdd hw_bdd huT_bdd hvT_bdd hwT_bdd hb_y hP_bdd hPT_bdd
  have hρ_diff_ne : (ρ - ρTilde) * c.gravity ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hρ_ne) c.hGravity.ne'
  have hρT_g_ne : ρTilde * c.gravity ≠ 0 :=
    mul_ne_zero hflow.upperEuler.hρ.ne' c.hGravity.ne'
  have hη_eq : ∀ x y t, η x y t = (C₀ - CT₀) / ((ρ - ρTilde) * c.gravity) := by
    intro x y t
    have hbal := hflow.balInt x y t
    have hmem_low : mkVec3 x y (η x y t) ∈ lowerDomain b η t :=
      ⟨(hflow.lt_b_η x y t).le, le_refl _⟩
    have hmem_up : mkVec3 x y (η x y t) ∈ upperDomain η ηTilde t :=
      ⟨le_refl _, (hflow.lt_η_ηTilde x y t).le⟩
    have h1 := hP_cl t _ hmem_low
    have h2 := hPT_cl t _ hmem_up
    simp only [mkVec3_apply_two] at h1 h2
    rw [h1, h2] at hbal
    rw [eq_div_iff hρ_diff_ne]
    linarith
  have hηTilde_eq : ∀ x y t, ηTilde x y t =
      (CT₀ - pSurf (x + c.omega * c.radius / 2 * t) y) / (ρTilde * c.gravity) := by
    intro x y t
    have hdyn := hflow.dynBC x y t
    have hmem_up : mkVec3 x y (ηTilde x y t) ∈ upperDomain η ηTilde t :=
      ⟨(hflow.lt_η_ηTilde x y t).le, le_refl _⟩
    have h2 := hPT_cl t _ hmem_up
    simp only [mkVec3_apply_two] at h2
    rw [h2] at hdyn
    rw [eq_div_iff hρT_g_ne]
    linarith
  have hkin_fs : ∀ x y t,
      sderivT ηTilde x y t - c.omega * c.radius / 2 * sderivX ηTilde x y t = 0 := by
    intro x y t
    have hfs := hflow.kinFS x y t
    have hmem_up : mkVec3 x y (ηTilde x y t) ∈ upperDomain η ηTilde t :=
      ⟨(hflow.lt_η_ηTilde x y t).le, le_refl _⟩
    have hv := hup_vel t _ hmem_up
    rw [hv.1, hv.2.1, hv.2.2] at hfs
    linarith
  exact ⟨(C₀ - CT₀) / ((ρ - ρTilde) * c.gravity), C₀, CT₀,
    hη_eq, hP_cl, hPT_cl, rfl, hηTilde_eq, hkin_fs⟩

/-- **Theorem `\label{main}`, normalized pressure-gauge specialization**:
Under the zero-reference pressure gauge normalization `P(x, y, z, t) = -ρ g z` and
`P̃(x, y, z, t) = -ρ̃ g z` (fixed at any single spacetime point in each layer, so `C₀ = C̃₀ = 0`,
matching the normalization in the proof of Theorem `\label{main}`), one obtains the exact formulas
stated in Theorem `\label{main}`:
`η(x, y, t) = 0` and `η̃(x, y, t) = -p(x + (ω R / 2) t, y) / (ρ̃ g)`. -/
theorem theorem_main_normalized_gauge {c : Params} {ρ ρTilde : ℝ}
    {b : ℝ → ℝ → ℝ} {η ηTilde : ℝ → ℝ → ℝ → ℝ} {pSurf : ℝ → ℝ → ℝ}
    {u v w P uTilde vTilde wTilde PTilde : Vec3 → ℝ → ℝ}
    (hflow : IsTwoLayerBetaPlaneFlow c ρ ρTilde b η ηTilde pSurf
      u v w P uTilde vTilde wTilde PTilde)
    (hsec_low : ∀ t, ∃ Mz : ℝ, ∀ x y : ℝ, ∃ z : ℝ, b x y < z ∧ z < η x y t ∧ |z| ≤ Mz)
    (hsec_up : ∀ t, ∃ Mz : ℝ, ∀ x y : ℝ, ∃ z : ℝ, η x y t < z ∧ z < ηTilde x y t ∧ |z| ≤ Mz)
    (hvort_low : HasConstantVorticity (lowerInterior b η) u v w)
    (hvort_up : HasConstantVorticity (upperInterior η ηTilde) uTilde vTilde wTilde)
    (hu_bdd : IsSpatiallyBoundedOn (lowerInterior b η) u)
    (hv_bdd : IsSpatiallyBoundedOn (lowerInterior b η) v)
    (hw_bdd : IsSpatiallyBoundedOn (lowerInterior b η) w)
    (huT_bdd : IsSpatiallyBoundedOn (upperInterior η ηTilde) uTilde)
    (hvT_bdd : IsSpatiallyBoundedOn (upperInterior η ηTilde) vTilde)
    (hwT_bdd : IsSpatiallyBoundedOn (upperInterior η ηTilde) wTilde)
    (hb_y : ∃ b₀ : ℝ → ℝ, ∀ x y, b x y = b₀ y)
    (hP_bdd : IsSpatiallyBoundedOn (lowerInterior b η) P)
    (hPT_bdd : IsSpatiallyBoundedOn (upperInterior η ηTilde) PTilde)
    (hρ_ne : ρ ≠ ρTilde)
    (hP_gauge : ∃ t, ∃ p ∈ lowerDomain b η t, P p t = -(ρ * c.gravity * p 2))
    (hPT_gauge : ∃ t, ∃ p ∈ upperDomain η ηTilde t, PTilde p t = -(ρTilde * c.gravity * p 2)) :
    (∀ x y t, η x y t = 0) ∧
    (∀ x y t, ηTilde x y t = -(pSurf (x + c.omega * c.radius / 2 * t) y) /
      (ρTilde * c.gravity)) := by
  obtain ⟨η₀, C₀, CT₀, hη_const, hP_cl, hPT_cl, hη₀_eq, hηTilde_eq, _⟩ :=
    theorem_main_interface_and_freeSurface hflow hsec_low hsec_up
      hvort_low hvort_up hu_bdd hv_bdd hw_bdd huT_bdd hvT_bdd hwT_bdd hb_y hP_bdd hPT_bdd hρ_ne
  have hC0 : C₀ = 0 := by
    obtain ⟨t, p, hp, hgp⟩ := hP_gauge
    have h1 := hP_cl t p hp
    linarith
  have hCT0 : CT₀ = 0 := by
    obtain ⟨t, p, hp, hgp⟩ := hPT_gauge
    have h1 := hPT_cl t p hp
    linarith
  refine ⟨fun x y t ↦ ?_, fun x y t ↦ ?_⟩
  · rw [hη_const x y t, hη₀_eq, hC0, hCT0, sub_self, zero_div]
  · rw [hηTilde_eq x y t, hCT0, zero_sub]

end MainTheorem

/-! ### Section 3: Non-existence for $x$-dependent bounded bottom (Remark `\label{x_dep}`) -/

section RemarkXDep

/-- **Remark `\label{x_dep}`**:
If the bottom boundary `b(x, y)` is bounded, differentiable in `x`, and has nonzero longitudinal
slope `b_x(x₀, y₀) ≠ 0` at some point `(x₀, y₀)`, then no constant-vorticity solution of the
lower-layer $\beta$-plane Euler equations satisfying the kinematic bed condition
`w = u b_x + v b_y` can have both bounded velocity `(u, v, w)` and bounded pressure `P`. -/
theorem remark_x_dep_no_bounded_pressure_solution {c : Params} {ρ : ℝ}
    {b : ℝ → ℝ → ℝ} {η : ℝ → ℝ → ℝ → ℝ} {u v w P : Vec3 → ℝ → ℝ}
    (hb_cont : Continuous (fun q : ℝ × ℝ ↦ b q.1 q.2))
    (hη_cont : ∀ t, Continuous (fun q : ℝ × ℝ ↦ η q.1 q.2 t))
    (hη_contT : ∀ x y, Continuous (fun t ↦ η x y t))
    (hsep : ∀ x y t, b x y < η x y t)
    (hsec : ∀ t, ∃ Mz : ℝ, ∀ x y : ℝ, ∃ z : ℝ, b x y < z ∧ z < η x y t ∧ |z| ≤ Mz)
    (hcont_u : ∀ t, ContinuousOn (fun p ↦ u p t) (lowerDomain b η t))
    (hcont_v : ∀ t, ContinuousOn (fun p ↦ v p t) (lowerDomain b η t))
    (hcont_w : ∀ t, ContinuousOn (fun p ↦ w p t) (lowerDomain b η t))
    (hl : IsBetaPlaneEulerLayer c ρ (lowerInterior b η) u v w P)
    (hkinBed : IsKinematicBed b u v w)
    (hvort : HasConstantVorticity (lowerInterior b η) u v w)
    (hu_bdd : IsSpatiallyBoundedOn (lowerInterior b η) u)
    (hv_bdd : IsSpatiallyBoundedOn (lowerInterior b η) v)
    (hw_bdd : IsSpatiallyBoundedOn (lowerInterior b η) w)
    (hb_bdd : ∃ Mb : ℝ, ∀ x y, |b x y| ≤ Mb)
    (hb_diffX : ∀ y, Differentiable ℝ (fun x ↦ b x y))
    (hb_x_ne : ∃ x₀ y₀ : ℝ, hderivX b x₀ y₀ ≠ 0) :
    ¬ IsSpatiallyBoundedOn (lowerInterior b η) P := by
  intro hP_bdd
  obtain ⟨u₀, w₀, hlow_open⟩ := hl.velocity_spatial_const_and_v_eq_zero
    (hLow := fun x y _ ↦ b x y) (hHigh := η)
    (fun _ ↦ hb_cont) hη_cont (fun _ _ ↦ continuous_const) hη_contT
    hsep hvort hu_bdd hv_bdd hw_bdd
  have hlow_cl : ∀ t, ∀ p ∈ lowerDomain b η t, u p t = u₀ t ∧ v p t = 0 ∧ w p t = w₀ t :=
    fun t p hp ↦ ⟨
      eq_const_on_layerClosed_of_layerOpen (fun x y ↦ hsep x y t) (hcont_u t)
        (fun q hq ↦ (hlow_open t q hq).1) p hp,
      eq_const_on_layerClosed_of_layerOpen (fun x y ↦ hsep x y t) (hcont_v t)
        (fun q hq ↦ (hlow_open t q hq).2.1) p hp,
      eq_const_on_layerClosed_of_layerOpen (fun x y ↦ hsep x y t) (hcont_w t)
        (fun q hq ↦ (hlow_open t q hq).2.2) p hp⟩
  have hu0_zero : ∀ t, u₀ t = 0 := by
    intro t
    by_contra hu_ne
    obtain ⟨x₀, y₀, hbx_ne⟩ := hb_x_ne
    obtain ⟨Mb, hMb⟩ := hb_bdd
    have hderiv_const : ∀ x : ℝ, deriv (fun x' ↦ b x' y₀) x = w₀ t / u₀ t := fun x ↦ by
      have hbed := hkinBed x y₀ t
      have hmem : mkVec3 x y₀ (b x y₀) ∈ lowerDomain b η t :=
        ⟨le_refl _, (hsep x y₀ t).le⟩
      have hv := hlow_cl t _ hmem
      rw [hv.1, hv.2.1, hv.2.2, zero_mul, add_zero, hderivX_def] at hbed
      field_simp [hu_ne]
      linarith
    set s := w₀ t / u₀ t
    have haff : ∀ x : ℝ, b x y₀ = b 0 y₀ + s * x := fun x ↦ by
      have hg : Differentiable ℝ (fun x' ↦ b x' y₀ - s * x') :=
        (hb_diffX y₀).sub (differentiable_id.const_mul s)
      have hgd : ∀ x' : ℝ, deriv (fun r ↦ b r y₀ - s * r) x' = 0 := fun x' ↦ by
        have h1 := ((hb_diffX y₀ x').hasDerivAt.fun_sub
          ((hasDerivAt_id' x').const_mul s)).deriv
        rw [h1, mul_one, hderiv_const x', sub_self]
      have hconst := is_const_of_deriv_eq_zero hg hgd x 0
      simp only [mul_zero, sub_zero] at hconst
      linarith
    have hs0 : s = 0 := by
      by_contra hs_ne
      set x := (2 * |Mb| + 1) / |s|
      have hb1 := (hMb x y₀).trans (le_abs_self Mb)
      have hb0 := (hMb 0 y₀).trans (le_abs_self Mb)
      have hsx : |s * x| = 2 * |Mb| + 1 := by
        rw [abs_mul, abs_of_pos (div_pos (by positivity) (abs_pos.mpr hs_ne))]
        field_simp [abs_ne_zero.mpr hs_ne]
      have htri : |s * x| ≤ |b x y₀| + |b 0 y₀| := by
        have heq : s * x = b x y₀ + -(b 0 y₀) := by linarith [haff x]
        rw [heq]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
      linarith
    apply hbx_ne
    rw [hderivX_def, hderiv_const x₀]
    exact hs0
  obtain ⟨hu0_drift, _, _⟩ := hl.velocity_rigid_and_hydrostatic_of_bounded_pressure
    (hLow := fun x y _ ↦ b x y) (hHigh := η)
    (fun _ ↦ hb_cont) hη_cont (fun _ _ ↦ continuous_const) hη_contT
    hsep hsec hlow_open hP_bdd
  have h1 := hu0_zero 0
  have h2 := hu0_drift 0
  have hpos : 0 < c.omega * c.radius / 2 := div_pos (mul_pos c.hOmega c.hRadius) two_pos
  linarith

end RemarkXDep

/-! ### Section 4: Intended-domain non-vacuity witness and pressure-gauge counterexample -/

section WitnessesAndErratum

/-- Explicit constructive family of genuine two-layer stratified equatorial $\beta$-plane water
flows with non-flat $y$-dependent bottom `b(x, y) = -2 + (1 / 2) sin y`, constant interface
`η(x, y, t) = η₀`, non-trivial traveling free surface
`η̃(x, y, t) = η₀ + 2 + (1 / 2) cos(x + (ω R / 2) t) cos y`, constant zonal velocity
`u = ũ = -ω R / 2`, `v = w = ṽ = w̃ = 0`, and shifted hydrostatic pressures
`P = C₀ - ρ g z`, `P̃ = C̃₀ - ρ̃ g z` where `C₀ - C̃₀ = (ρ - ρ̃) g η₀`. -/
theorem exists_explicit_twoLayerBetaPlaneFlow (c : Params) (ρ ρTilde C₀ CT₀ : ℝ)
    (hρ : 0 < ρ) (hρT : 0 < ρTilde) (hρ_ne : ρ ≠ ρTilde)
    (hsep_const : -1 < (C₀ - CT₀) / ((ρ - ρTilde) * c.gravity)) :
    let η₀ := (C₀ - CT₀) / ((ρ - ρTilde) * c.gravity)
    let b : ℝ → ℝ → ℝ := fun _ y ↦ -2 + (1 / 2) * Real.sin y
    let η : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ η₀
    let ηTilde : ℝ → ℝ → ℝ → ℝ := fun x y t ↦
      η₀ + 2 + (1 / 2) * Real.cos (x + c.omega * c.radius / 2 * t) * Real.cos y
    let pSurf : ℝ → ℝ → ℝ := fun X Y ↦
      CT₀ - ρTilde * c.gravity * (η₀ + 2 + (1 / 2) * Real.cos X * Real.cos Y)
    let u : Vec3 → ℝ → ℝ := fun _ _ ↦ -(c.omega * c.radius / 2)
    let v : Vec3 → ℝ → ℝ := fun _ _ ↦ 0
    let w : Vec3 → ℝ → ℝ := fun _ _ ↦ 0
    let P : Vec3 → ℝ → ℝ := fun p _ ↦ C₀ - ρ * c.gravity * p 2
    let PTilde : Vec3 → ℝ → ℝ := fun p _ ↦ CT₀ - ρTilde * c.gravity * p 2
    IsTwoLayerBetaPlaneFlow c ρ ρTilde b η ηTilde pSurf u v w P u v w PTilde ∧
    HasConstantVorticity (lowerInterior b η) u v w ∧
    HasConstantVorticity (upperInterior η ηTilde) u v w ∧
    IsSpatiallyBoundedOn (lowerInterior b η) u ∧
    IsSpatiallyBoundedOn (lowerInterior b η) v ∧
    IsSpatiallyBoundedOn (lowerInterior b η) w ∧
    IsSpatiallyBoundedOn (upperInterior η ηTilde) u ∧
    IsSpatiallyBoundedOn (upperInterior η ηTilde) v ∧
    IsSpatiallyBoundedOn (upperInterior η ηTilde) w ∧
    IsSpatiallyBoundedOn (lowerInterior b η) P ∧
    IsSpatiallyBoundedOn (upperInterior η ηTilde) PTilde ∧
    (∃ b₀ : ℝ → ℝ, ∀ x y, b x y = b₀ y) ∧
    (∀ t, ∃ Mz : ℝ, ∀ x y : ℝ, ∃ z : ℝ, b x y < z ∧ z < η x y t ∧ |z| ≤ Mz) ∧
    (∀ t, ∃ Mz : ℝ, ∀ x y : ℝ, ∃ z : ℝ, η x y t < z ∧ z < ηTilde x y t ∧ |z| ≤ Mz) := by
  intro η₀ b η ηTilde pSurf u v w P PTilde
  have hlt_b_η : ∀ x y t, b x y < η x y t := fun x y t ↦ by
    dsimp only [b, η]
    have hsin := Real.sin_le_one y
    linarith
  have hlt_η_ηT : ∀ x y t, η x y t < ηTilde x y t := fun x y t ↦ by
    dsimp only [η, ηTilde]
    have hc1 := Real.abs_cos_le_one (x + c.omega * c.radius / 2 * t)
    have hc2 := Real.abs_cos_le_one y
    have hprod : |Real.cos (x + c.omega * c.radius / 2 * t) * Real.cos y| ≤ 1 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (Real.cos (x + c.omega * c.radius / 2 * t)), abs_nonneg (Real.cos y)]
    linarith [(abs_le.mp hprod).1]
  have hcont_b : Continuous (fun q : ℝ × ℝ ↦ b q.1 q.2) :=
    continuous_const.add (continuous_const.mul (Real.continuous_sin.comp continuous_snd))
  have hcont_η : ∀ t, Continuous (fun q : ℝ × ℝ ↦ η q.1 q.2 t) := fun _ ↦ continuous_const
  have hcont_ηT : ∀ t, Continuous (fun q : ℝ × ℝ ↦ ηTilde q.1 q.2 t) := fun t ↦
    continuous_const.add
      ((continuous_const.mul
        (Real.continuous_cos.comp (continuous_fst.add continuous_const))).mul
        (Real.continuous_cos.comp continuous_snd))
  have hEuler : ∀ (rho K : ℝ) (hrho : 0 < rho) (U : ℝ → Set Vec3) (hU : ∀ t, IsOpen (U t)),
      IsBetaPlaneEulerLayer c rho U u v w (fun p _ ↦ K - rho * c.gravity * p 2) := by
    intro rho K hrho U hU
    have hP_cd : ContDiff ℝ 2 (fun p : Vec3 ↦ K - rho * c.gravity * p 2) :=
      contDiff_const.sub (contDiff_const.mul
        (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff)
    have hP_pd : ∀ (i : Fin 3) (p : Vec3),
        pderiv i (fun q : Vec3 ↦ K - rho * c.gravity * q 2) p =
          -(rho * c.gravity * (if (2 : Fin 3) = i then 1 else 0)) := fun i p ↦ by
      have hp2 : DifferentiableAt ℝ (fun q : Vec3 ↦ q 2) p :=
        (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiableAt
      rw [pderiv_sub i (differentiableAt_const K) (hp2.const_mul (rho * c.gravity)),
        pderiv_const, zero_sub, pderiv_const_mul i (rho * c.gravity) hp2, pderiv_coord i 2 p]
    refine {
      hρ := hrho
      isOpen_dom := hU
      contDiff_u := fun _ ↦ contDiffOn_const
      contDiff_v := fun _ ↦ contDiffOn_const
      contDiff_w := fun _ ↦ contDiffOn_const
      contDiff_P := fun _ ↦ hP_cd.contDiffOn
      diff_ut := fun t ↦ (differentiableOn_const (0 : ℝ)).congr fun p _ ↦ by
        rw [tderiv_def]; exact deriv_const t _
      diff_vt := fun t ↦ (differentiableOn_const (0 : ℝ)).congr fun p _ ↦ by
        rw [tderiv_def]; exact deriv_const t _
      diff_wt := fun t ↦ (differentiableOn_const (0 : ℝ)).congr fun p _ ↦ by
        rw [tderiv_def]; exact deriv_const t _
      diff_t_u := fun _ _ _ ↦ differentiableAt_const _
      diff_t_v := fun _ _ _ ↦ differentiableAt_const _
      diff_t_w := fun _ _ _ ↦ differentiableAt_const _
      comm_tu := fun t p _ i ↦ by
        have h1 : (fun q : Vec3 ↦ tderiv u q t) = fun _ ↦ (0 : ℝ) :=
          funext fun q ↦ by rw [tderiv_def]; exact deriv_const t _
        have h2 : (fun s : ℝ ↦ pderiv i (fun q : Vec3 ↦ u q s) p) = fun _ ↦ (0 : ℝ) :=
          funext fun s ↦ pderiv_const i _ p
        rw [h1, h2, pderiv_zero, deriv_const]
      comm_tv := fun t p _ i ↦ by
        have h1 : (fun q : Vec3 ↦ tderiv v q t) = fun _ ↦ (0 : ℝ) :=
          funext fun q ↦ by rw [tderiv_def]; exact deriv_const t _
        have h2 : (fun s : ℝ ↦ pderiv i (fun q : Vec3 ↦ v q s) p) = fun _ ↦ (0 : ℝ) :=
          funext fun s ↦ pderiv_const i _ p
        rw [h1, h2, pderiv_zero, deriv_const]
      comm_tw := fun t p _ i ↦ by
        have h1 : (fun q : Vec3 ↦ tderiv w q t) = fun _ ↦ (0 : ℝ) :=
          funext fun q ↦ by rw [tderiv_def]; exact deriv_const t _
        have h2 : (fun s : ℝ ↦ pderiv i (fun q : Vec3 ↦ w q s) p) = fun _ ↦ (0 : ℝ) :=
          funext fun s ↦ pderiv_const i _ p
        rw [h1, h2, pderiv_zero, deriv_const]
      euler_x := fun t p _ ↦ by
        simp only [u, v, w, tderiv_def, deriv_const, pderiv_const, hP_pd 0 p, Fin.reduceEq,
          ↓reduceIte, mul_zero, neg_zero, zero_div, add_zero, sub_zero]
      euler_y := fun t p _ ↦ by
        simp only [u, v, w, tderiv_def, deriv_const, pderiv_const, hP_pd 1 p, Fin.reduceEq,
          ↓reduceIte, mul_zero, neg_zero, zero_div, add_zero, zero_add]
        linear_combination p 1 * c.beta_mul_drift_add_omega_sq
      euler_z := fun t p _ ↦ by
        have hne : rho ≠ 0 := hrho.ne'
        simp only [u, v, w, tderiv_def, deriv_const, pderiv_const, hP_pd 2 p, ↓reduceIte,
          mul_one, mul_zero, add_zero]
        field_simp [hne]
        linear_combination -rho * c.coriolis_centripetal_cancel
      incomp := fun t p _ ↦ by
        simp only [div3_apply, u, v, w, pderiv_const, add_zero]
    }
  have hdiff_b : Differentiable ℝ (fun q : ℝ × ℝ ↦ b q.1 q.2) :=
    (differentiable_const (-2 : ℝ)).add
      ((Real.differentiable_sin.comp differentiable_snd).const_mul (1 / 2))
  have hdiff_pSurf : Differentiable ℝ (fun q : ℝ × ℝ ↦ pSurf q.1 q.2) :=
    (differentiable_const CT₀).sub
      (((differentiable_const (η₀ + 2)).add
        (((Real.differentiable_cos.comp differentiable_fst).const_mul (1 / 2)).mul
          (Real.differentiable_cos.comp differentiable_snd))).const_mul (ρTilde * c.gravity))
  have hflow : IsTwoLayerBetaPlaneFlow c ρ ρTilde b η ηTilde pSurf u v w P u v w PTilde := {
    diff_b := hdiff_b
    diff_pSurf := hdiff_pSurf
    cont_η := hcont_η
    cont_ηTilde := hcont_ηT
    diff_η_t := fun _ _ ↦ differentiable_const _
    diff_η_x := fun _ _ ↦ differentiable_const _
    diff_η_y := fun _ _ ↦ differentiable_const _
    diff_ηTilde_t := fun x y ↦
      (differentiable_const (η₀ + 2)).add
        ((((Real.differentiable_cos.comp
          ((differentiable_const x).add (differentiable_id.const_mul _))).const_mul (1 / 2)).mul
          (differentiable_const (Real.cos y))))
    diff_ηTilde_x := fun y t ↦
      (differentiable_const (η₀ + 2)).add
        ((((Real.differentiable_cos.comp
          (differentiable_id.add (differentiable_const _))).const_mul (1 / 2)).mul
          (differentiable_const (Real.cos y))))
    diff_ηTilde_y := fun x t ↦
      (differentiable_const (η₀ + 2)).add
        ((differentiable_const ((1 / 2) * Real.cos (x + c.omega * c.radius / 2 * t))).mul
          Real.differentiable_cos)
    lt_b_η := hlt_b_η
    lt_η_ηTilde := hlt_η_ηT
    cont_lower_u := fun _ ↦ continuousOn_const
    cont_lower_v := fun _ ↦ continuousOn_const
    cont_lower_w := fun _ ↦ continuousOn_const
    cont_lower_P := fun _ ↦
      have hp2 : Continuous (fun q : Vec3 ↦ q 2) :=
        (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous
      (continuous_const.sub (continuous_const.mul hp2)).continuousOn
    cont_upper_u := fun _ ↦ continuousOn_const
    cont_upper_v := fun _ ↦ continuousOn_const
    cont_upper_w := fun _ ↦ continuousOn_const
    cont_upper_P := fun _ ↦
      have hp2 : Continuous (fun q : Vec3 ↦ q 2) :=
        (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous
      (continuous_const.sub (continuous_const.mul hp2)).continuousOn
    lowerEuler := hEuler ρ C₀ hρ (lowerInterior b η)
      (fun t ↦ isOpen_layerOpen hcont_b (hcont_η t))
    upperEuler := hEuler ρTilde CT₀ hρT (upperInterior η ηTilde)
      (fun t ↦ isOpen_layerOpen (hcont_η t) (hcont_ηT t))
    kinFS := fun x y t ↦ by
      rw [sderivT_def, sderivX_def, sderivY_def]
      dsimp only [u, v, w, ηTilde]
      have hargT : HasDerivAt (fun t' ↦ x + c.omega * c.radius / 2 * t')
          (c.omega * c.radius / 2) t := by
        simpa using ((hasDerivAt_id t).const_mul (c.omega * c.radius / 2)).const_add x
      have hargX : HasDerivAt (fun x' ↦ x' + c.omega * c.radius / 2 * t) 1 x :=
        (hasDerivAt_id x).add_const _
      have hdT : HasDerivAt (fun t' ↦ η₀ + 2 +
          (1 / 2) * Real.cos (x + c.omega * c.radius / 2 * t') * Real.cos y)
          (((1 / 2) * (-Real.sin (x + c.omega * c.radius / 2 * t) *
            (c.omega * c.radius / 2))) * Real.cos y) t := by
        have hc := ((Real.hasDerivAt_cos _).comp t hargT).const_mul (1 / 2)
        exact (hc.mul_const (Real.cos y)).const_add (η₀ + 2)
      have hdX : HasDerivAt (fun x' ↦ η₀ + 2 +
          (1 / 2) * Real.cos (x' + c.omega * c.radius / 2 * t) * Real.cos y)
          (((1 / 2) * (-Real.sin (x + c.omega * c.radius / 2 * t) * 1)) * Real.cos y) x := by
        have hc := ((Real.hasDerivAt_cos _).comp x hargX).const_mul (1 / 2)
        exact (hc.mul_const (Real.cos y)).const_add (η₀ + 2)
      rw [hdT.deriv, hdX.deriv]
      ring
    kinInt := ⟨fun x y t ↦ by
        rw [sderivT_def, sderivX_def, sderivY_def]
        simp only [u, v, w, η, deriv_const, mul_zero, add_zero],
      fun x y t ↦ by
        rw [sderivT_def, sderivX_def, sderivY_def]
        simp only [u, v, w, η, deriv_const, mul_zero, add_zero]⟩
    kinBed := fun x y t ↦ by
      have hbx : hderivX b x y = 0 := by rw [hderivX_def]; exact deriv_const x _
      simp only [u, v, w, hbx, mul_zero, zero_mul, add_zero]
    balInt := fun x y t ↦ by
      simp only [P, PTilde, mkVec3_apply_two, η, η₀]
      have hg : c.gravity ≠ 0 := c.hGravity.ne'
      have hd : ρ - ρTilde ≠ 0 := sub_ne_zero.mpr hρ_ne
      field_simp [hd, hg]
      ring
    dynBC := fun x y t ↦ by
      simp only [PTilde, mkVec3_apply_two, ηTilde, pSurf]
  }
  have hb_bdd : ∃ M₁ : ℝ, ∀ x y, |b x y| ≤ M₁ := ⟨5 / 2, fun x y ↦ by
    dsimp only [b]
    have h1 := abs_add_le (-2 : ℝ) ((1 / 2) * Real.sin y)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith [Real.abs_sin_le_one y]⟩
  have hη_bdd : ∀ t, ∃ M₂ : ℝ, ∀ x y, |η x y t| ≤ M₂ := fun _ ↦ ⟨|η₀|, fun _ _ ↦ le_refl _⟩
  have hηT_bdd : ∀ t, ∃ M₃ : ℝ, ∀ x y, |ηTilde x y t| ≤ M₃ := fun t ↦ ⟨|η₀| + 5 / 2, fun x y ↦ by
    dsimp only [ηTilde]
    have hprod : |Real.cos (x + c.omega * c.radius / 2 * t) * Real.cos y| ≤ 1 := by
      rw [abs_mul]
      nlinarith [Real.abs_cos_le_one (x + c.omega * c.radius / 2 * t), Real.abs_cos_le_one y,
        abs_nonneg (Real.cos (x + c.omega * c.radius / 2 * t)), abs_nonneg (Real.cos y)]
    have h1 := abs_add_le (η₀ + 2)
      ((1 / 2) * Real.cos (x + c.omega * c.radius / 2 * t) * Real.cos y)
    have h2 := abs_add_le η₀ 2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    have h3 : |(1 / 2) * Real.cos (x + c.omega * c.radius / 2 * t) * Real.cos y| ≤ 1 / 2 := by
      rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    linarith⟩
  have hP_bdd : IsSpatiallyBoundedOn (lowerInterior b η) P := fun t ↦ by
    obtain ⟨M₁, hM₁⟩ := hb_bdd
    refine ⟨|C₀| + ρ * c.gravity * (|M₁| + |η₀|), fun p ⟨hp1, hp2⟩ ↦ ?_⟩
    dsimp only [P]
    have hz : |p 2| ≤ |M₁| + |η₀| := by
      rw [abs_le]
      have h1 := abs_le.mp ((hM₁ (p 0) (p 1)).trans (le_abs_self M₁))
      have h2 := le_abs_self η₀
      have h2' := neg_abs_le η₀
      dsimp only [η] at hp2
      constructor <;> linarith
    have htri := abs_sub C₀ (ρ * c.gravity * p 2)
    rw [abs_mul, abs_of_pos (mul_pos hρ c.hGravity)] at htri
    have hmul := mul_le_mul_of_nonneg_left hz (mul_pos hρ c.hGravity).le
    linarith
  have hPT_bdd : IsSpatiallyBoundedOn (upperInterior η ηTilde) PTilde := fun t ↦ by
    obtain ⟨M₃, hM₃⟩ := hηT_bdd t
    refine ⟨|CT₀| + ρTilde * c.gravity * (|η₀| + |M₃|), fun p ⟨hp1, hp2⟩ ↦ ?_⟩
    dsimp only [PTilde]
    have hz : |p 2| ≤ |η₀| + |M₃| := by
      rw [abs_le]
      have h1 := le_abs_self η₀
      have h1' := neg_abs_le η₀
      have h2 := abs_le.mp ((hM₃ (p 0) (p 1)).trans (le_abs_self M₃))
      dsimp only [η] at hp1
      constructor <;> linarith
    have htri := abs_sub CT₀ (ρTilde * c.gravity * p 2)
    rw [abs_mul, abs_of_pos (mul_pos hρT c.hGravity)] at htri
    have hmul := mul_le_mul_of_nonneg_left hz (mul_pos hρT c.hGravity).le
    linarith
  refine ⟨hflow,
    hasConstantVorticity_of_spatial_const (fun t ↦ hflow.lowerEuler.isOpen_dom t)
      (u₀ := fun _ ↦ -(c.omega * c.radius / 2)) (v₀ := fun _ ↦ 0) (w₀ := fun _ ↦ 0)
      (fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩),
    hasConstantVorticity_of_spatial_const (fun t ↦ hflow.upperEuler.isOpen_dom t)
      (u₀ := fun _ ↦ -(c.omega * c.radius / 2)) (v₀ := fun _ ↦ 0) (w₀ := fun _ ↦ 0)
      (fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩),
    fun _ ↦ ⟨|-(c.omega * c.radius / 2)|, fun _ _ ↦ le_refl _⟩,
    fun _ ↦ ⟨0, fun _ _ ↦ by simp [v]⟩,
    fun _ ↦ ⟨0, fun _ _ ↦ by simp [w]⟩,
    fun _ ↦ ⟨|-(c.omega * c.radius / 2)|, fun _ _ ↦ le_refl _⟩,
    fun _ ↦ ⟨0, fun _ _ ↦ by simp [v]⟩,
    fun _ ↦ ⟨0, fun _ _ ↦ by simp [w]⟩,
    hP_bdd, hPT_bdd,
    ⟨fun y ↦ -2 + (1 / 2) * Real.sin y, fun _ _ ↦ rfl⟩,
    fun t ↦ exists_bounded_section_of_bounded_bounds (fun x y ↦ hlt_b_η x y t) hb_bdd (hη_bdd t),
    fun t ↦ exists_bounded_section_of_bounded_bounds (fun x y ↦ hlt_η_ηT x y t)
      (hη_bdd t) (hηT_bdd t)⟩

/-- **Intended-domain non-vacuity witness for Theorem `\label{main}`**:
For any physical parameters `c : Params`, there exists a genuine two-layer stratified
equatorial $\beta$-plane flow with non-flat $y$-varying bottom (`b(x, y) = -2 + (1 / 2) sin y`),
distinct densities `ρ = 2 > 1 = ρ̃`, non-constant traveling free surface
`η̃(x, y, t) = 2 + (1 / 2) cos(x + (ω R / 2) t) cos y`, and normalized hydrostatic pressures
satisfying all hypotheses of `theorem_main_part1_iff`, `theorem_main_velocity_and_pressure`,
`theorem_main_interface_and_freeSurface`, and `theorem_main_normalized_gauge` jointly. -/
theorem exists_nontrivial_twoLayerBetaPlaneFlow (c : Params) :
    ∃ (b : ℝ → ℝ → ℝ) (η ηTilde : ℝ → ℝ → ℝ → ℝ) (pSurf : ℝ → ℝ → ℝ)
      (u v w P uTilde vTilde wTilde PTilde : Vec3 → ℝ → ℝ),
      IsTwoLayerBetaPlaneFlow c 2 1 b η ηTilde pSurf u v w P uTilde vTilde wTilde PTilde ∧
      HasConstantVorticity (lowerInterior b η) u v w ∧
      HasConstantVorticity (upperInterior η ηTilde) uTilde vTilde wTilde ∧
      IsSpatiallyBoundedOn (lowerInterior b η) P ∧
      IsSpatiallyBoundedOn (upperInterior η ηTilde) PTilde ∧
      (∀ t, ∃ Mz : ℝ, ∀ x y : ℝ, ∃ z : ℝ, b x y < z ∧ z < η x y t ∧ |z| ≤ Mz) ∧
      (∀ t, ∃ Mz : ℝ, ∀ x y : ℝ, ∃ z : ℝ, η x y t < z ∧ z < ηTilde x y t ∧ |z| ≤ Mz) ∧
      (b 0 0 ≠ b 0 (Real.pi / 2)) ∧
      (ηTilde 0 0 0 ≠ ηTilde Real.pi 0 0) := by
  have h0 : -1 < ((0 : ℝ) - 0) / (((2 : ℝ) - 1) * c.gravity) := by simp
  have hex := exists_explicit_twoLayerBetaPlaneFlow c 2 1 0 0 (by norm_num) (by norm_num)
    (by norm_num) h0
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, hex.1, hex.2.1, hex.2.2.1,
    hex.2.2.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2.2.2.1,
    hex.2.2.2.2.2.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_, ?_⟩
  · simp [Real.sin_zero, Real.sin_pi_div_two]
  · simp only [Real.cos_zero, Real.cos_pi, mul_zero, add_zero, mul_one, ne_eq]
    norm_num

/-- **Compiled counterexample for the pressure integration constants in Theorem 2.1**:
For any physical parameters `c : Params`, taking `ρ = 2`, `ρ̃ = 1`, `C₀ = 2`, `C̃₀ = 1` produces a
genuine two-layer stratified $\beta$-plane flow satisfying every stated hypothesis of Theorem 2.1
(all Euler equations, incompressibility, constant vorticity, bounded velocity and bounded
pressures, $y$-only bottom `b(x, y) = -2 + (1 / 2) sin y`, distinct densities `ρ ≠ ρ̃`,
finite-depth bounded vertical sections, and all kinematic and dynamic boundary conditions), yet
* `η(0, 0, 0) = 1 / g ≠ 0`, refuting the literal claim `η(x, y, t) = 0`, and
* `η̃(0, 0, 0) ≠ -p(0, 0) / (ρ̃ g)`, refuting the literal claim
  `η̃(x, y, t) = -p(x + (ω R / 2) t, y) / (ρ̃ g)`. -/
theorem erratum_pressure_gauge_counterexample (c : Params) :
    ∃ (b : ℝ → ℝ → ℝ) (η ηTilde : ℝ → ℝ → ℝ → ℝ) (pSurf : ℝ → ℝ → ℝ)
      (u v w P uTilde vTilde wTilde PTilde : Vec3 → ℝ → ℝ),
      IsTwoLayerBetaPlaneFlow c 2 1 b η ηTilde pSurf u v w P uTilde vTilde wTilde PTilde ∧
      HasConstantVorticity (lowerInterior b η) u v w ∧
      HasConstantVorticity (upperInterior η ηTilde) uTilde vTilde wTilde ∧
      IsSpatiallyBoundedOn (lowerInterior b η) u ∧
      IsSpatiallyBoundedOn (lowerInterior b η) v ∧
      IsSpatiallyBoundedOn (lowerInterior b η) w ∧
      IsSpatiallyBoundedOn (upperInterior η ηTilde) uTilde ∧
      IsSpatiallyBoundedOn (upperInterior η ηTilde) vTilde ∧
      IsSpatiallyBoundedOn (upperInterior η ηTilde) wTilde ∧
      IsSpatiallyBoundedOn (lowerInterior b η) P ∧
      IsSpatiallyBoundedOn (upperInterior η ηTilde) PTilde ∧
      (∃ b₀ : ℝ → ℝ, ∀ x y, b x y = b₀ y) ∧
      (∀ t, ∃ Mz : ℝ, ∀ x y : ℝ, ∃ z : ℝ, b x y < z ∧ z < η x y t ∧ |z| ≤ Mz) ∧
      (∀ t, ∃ Mz : ℝ, ∀ x y : ℝ, ∃ z : ℝ, η x y t < z ∧ z < ηTilde x y t ∧ |z| ≤ Mz) ∧
      (η 0 0 0 ≠ 0) ∧
      (ηTilde 0 0 0 ≠ -(pSurf 0 0) / (1 * c.gravity)) := by
  have hpos : 0 < ((2 : ℝ) - 1) / (((2 : ℝ) - 1) * c.gravity) := by
    have hg := c.hGravity
    positivity
  have hsep : -1 < ((2 : ℝ) - 1) / (((2 : ℝ) - 1) * c.gravity) := by linarith
  have hex := exists_explicit_twoLayerBetaPlaneFlow c 2 1 2 1 (by norm_num) (by norm_num)
    (by norm_num) hsep
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, hex.1, hex.2.1, hex.2.2.1,
    hex.2.2.2.1, hex.2.2.2.2.1, hex.2.2.2.2.2.1,
    hex.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2.1,
    hex.2.2.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2.2.2.1,
    hex.2.2.2.2.2.2.2.2.2.2.2.1,
    hex.2.2.2.2.2.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_, ?_⟩
  · exact hpos.ne'
  · intro heq
    have hg : c.gravity ≠ 0 := c.hGravity.ne'
    simp only [Real.cos_zero, mul_zero, add_zero, mul_one, one_mul] at heq
    field_simp [hg] at heq
    linarith

end WitnessesAndErratum

end Papers.«arxiv_2310_06937»

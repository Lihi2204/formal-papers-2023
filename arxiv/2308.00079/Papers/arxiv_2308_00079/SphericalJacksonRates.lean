module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Kenis, Emanuel Laude, Panagiotis
   Patrinos, "Convex relaxations for large-scale graphically structured nonconvex problems with
   spherical constraints: An optimal transport approach", arXiv:2308.00079,
   https://arxiv.org/abs/2308.00079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00079.SphericalJackson
public import Papers.arxiv_2308_00079.Defs

import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Spherical Jackson Kernel Moment Bounds and Uniform Approximation Rates

This file proves the quantitative approximation rates for the constructive spherical Jackson
operator `sphereJacksonOp` defined in `Papers.arxiv_2308_00079.SphericalJackson`, following
the classical Newman–Shapiro (1964) / Ragozin (1970) 1D kernel-moment analysis used in Section 3.3
of Kenis, Laude, and Patrinos (2023), *Convex relaxations for large-scale graphically structured
nonconvex problems with spherical constraints: An optimal transport approach* (`arXiv:2308.00079`):

* `sphereJacksonKernel_first_moment_le`: first-moment bound `O(1/n)` for the spherical Jackson
  kernel `κ_{m,n}` on `S^m` (`m ≥ 1`).
* `geodesic_subdivision_oscillation_le`: geodesic subdivision oscillation inequality
  `|φ(x) - φ(y)| ≤ (1 + n d_g(x, y)) ω(1/n)` along great-circle arcs on `S^m` (`m ≥ 1`).
* `sphereJacksonOp_uniform_bound`: uniform approximation bound `‖K_n φ - φ‖_∞ ≤ C ω(1/n)` for
  continuous functions with geodesic modulus of continuity `ω` on `S^m` (`m ≥ 1`).
* `sphereJacksonOp_uniform_bound_lipschitz`: `O(L/n)` uniform approximation rate for
  `L`-Lipschitz functions on `S^m` (`m ≥ 1`).
* `isPolyOfDegreeLe_one_unitSphere_zero`: every function on `S^0 = {-1, 1}` is a degree-`1`
  polynomial.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators RealInnerProductSpace Topology Manifold
open MeasureTheory Set Filter Polynomial

namespace Papers.arxiv_2308_00079

/-! ### 1D polar reduction and Dirichlet–Jackson kernel moment bounds -/

private def jacksonIntegrand (m k : ℕ) (θ : ℝ) : ℝ :=
  ((dirichletPoly k).eval (Real.cos θ)) ^ (2 * (m + 1)) * Real.sin θ ^ (m - 1)

private lemma continuous_jacksonIntegrand (m k : ℕ) : Continuous (jacksonIntegrand m k) :=
  (((dirichletPoly k).continuous.comp Real.continuous_cos).pow _).mul (Real.continuous_sin.pow _)

private lemma jacksonIntegrand_nonneg {m k : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    0 ≤ jacksonIntegrand m k θ := by
  unfold jacksonIntegrand
  refine mul_nonneg ?_ (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi) _)
  rw [pow_mul']; exact sq_nonneg _

private lemma uniformSphere_integral_comp_sphereDist {m : ℕ} (hm : 1 ≤ m)
    (x : UnitSphere m) (g : ℝ → ℝ) :
    ∫ y : UnitSphere m, g (TauCeti.sphereDist x y)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) =
    (TauCeti.roundSphereVolume (m - 1) / TauCeti.roundSphereVolume m) *
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (m - 1) * g θ := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have : Fact (Module.finrank ℝ E = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hmeas : TauCeti.Probability.uniformSphereMeasure E =
      (ENNReal.ofReal (TauCeti.roundSphereVolume m))⁻¹ •
        TauCeti.riemannianVolume (𝓡 m) (UnitSphere m) := by
    rw [TauCeti.Probability.uniformSphereMeasure_def,
      ← TauCeti.riemannianVolume_sphere_eq_toSphere (E := E) (n := m),
      TauCeti.riemannianVolume_sphere_univ (E := E) (n := m)]
  have hsymm : (fun y : UnitSphere m ↦ g (TauCeti.sphereDist x y)) =
      fun y : UnitSphere m ↦ g (TauCeti.sphereDist y x) :=
    funext fun y ↦ by rw [TauCeti.sphereDist_symm]
  rw [hsymm, hmeas, integral_smul_measure,
    TauCeti.integral_comp_sphereDist_riemannianVolume (E := E) (n := m) hm x g]
  have htoReal : ((ENNReal.ofReal (TauCeti.roundSphereVolume m))⁻¹).toReal =
      (TauCeti.roundSphereVolume m)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos m).le]
  have hIoo : ∫ θ in Ioo (0 : ℝ) Real.pi, Real.sin θ ^ (m - 1) * g θ =
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (m - 1) * g θ := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  simp only [smul_eq_mul, htoReal, hIoo]
  ring

private lemma first_moment_eq_ratio {m n : ℕ} (hm : 1 ≤ m) (x : UnitSphere m) :
    let k := n / (2 * (m + 1)) + 1
    (∫ y : UnitSphere m,
      TauCeti.sphereDist x y *
        (sphereJacksonKernel m n).eval
          ⟪(x : EuclideanSpace ℝ (Fin (m + 1))), (y : EuclideanSpace ℝ (Fin (m + 1)))⟫
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))) =
    (∫ θ in (0 : ℝ)..Real.pi, θ * jacksonIntegrand m k θ) /
      (∫ θ in (0 : ℝ)..Real.pi, jacksonIntegrand m k θ) := by
  intro k
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let μ := TauCeti.Probability.uniformSphereMeasure E
  set α : ℝ := TauCeti.roundSphereVolume (m - 1) / TauCeti.roundSphereVolume m
  have hα_pos : 0 < α :=
    div_pos (TauCeti.roundSphereVolume_pos (m - 1)) (TauCeti.roundSphereVolume_pos m)
  have hnum : ∫ y : UnitSphere m,
      TauCeti.sphereDist x y * (rawJacksonPoly m n).eval ⟪(x : E), (y : E)⟫ ∂μ =
      α * ∫ θ in (0 : ℝ)..Real.pi, θ * jacksonIntegrand m k θ := by
    have hfun : (fun y : UnitSphere m ↦
        TauCeti.sphereDist x y * (rawJacksonPoly m n).eval ⟪(x : E), (y : E)⟫) =
        fun y : UnitSphere m ↦
          TauCeti.sphereDist x y *
            (rawJacksonPoly m n).eval (Real.cos (TauCeti.sphereDist x y)) :=
      funext fun y ↦ by rw [TauCeti.cos_sphereDist]
    rw [hfun, uniformSphere_integral_comp_sphereDist hm x
      (fun θ ↦ θ * (rawJacksonPoly m n).eval (Real.cos θ))]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [rawJacksonPoly_def, Polynomial.eval_pow, jacksonIntegrand, k]; ring
  have hden : jacksonNormConst m n = α * ∫ θ in (0 : ℝ)..Real.pi, jacksonIntegrand m k θ := by
    rw [← integral_rawJacksonPoly_eq_jacksonNormConst m n x]
    have hfun : (fun y : UnitSphere m ↦ (rawJacksonPoly m n).eval ⟪(x : E), (y : E)⟫) =
        fun y : UnitSphere m ↦ (rawJacksonPoly m n).eval (Real.cos (TauCeti.sphereDist x y)) :=
      funext fun y ↦ by rw [TauCeti.cos_sphereDist]
    rw [hfun, uniformSphere_integral_comp_sphereDist hm x
      (fun θ ↦ (rawJacksonPoly m n).eval (Real.cos θ))]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [rawJacksonPoly_def, Polynomial.eval_pow, jacksonIntegrand, k]; ring
  have hstep : (∫ y : UnitSphere m,
      TauCeti.sphereDist x y * (sphereJacksonKernel m n).eval ⟪(x : E), (y : E)⟫ ∂μ) =
      (jacksonNormConst m n)⁻¹ *
        ∫ y : UnitSphere m,
          TauCeti.sphereDist x y * (rawJacksonPoly m n).eval ⟪(x : E), (y : E)⟫ ∂μ := by
    rw [← integral_const_mul]
    congr 1; ext y
    simp only [sphereJacksonKernel_def, Polynomial.eval_smul, smul_eq_mul]; ring
  rw [hstep, hnum, hden]
  have hden_ne : (∫ θ in (0 : ℝ)..Real.pi, jacksonIntegrand m k θ) ≠ 0 := by
    intro h0
    have hpos := jacksonNormConst_pos m n
    rw [hden, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  field_simp [hα_pos.ne', hden_ne]

private def jacksonDenConst (m : ℕ) : ℝ :=
  (Real.pi / 4) * (2 / Real.pi) ^ (2 * (m + 1)) * (1 / 2 : ℝ) ^ (m - 1)

private lemma jacksonDenConst_pos (m : ℕ) : 0 < jacksonDenConst m := by
  unfold jacksonDenConst; positivity

private lemma dirichletPoly_eval_cos_lower {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hlo : Real.pi / (4 * (k : ℝ)) ≤ θ) (hhi : θ ≤ Real.pi / (2 * (k : ℝ))) :
    (2 / Real.pi) * (k : ℝ) ≤ (dirichletPoly k).eval (Real.cos θ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) hlo
  have hθ_le_half_pi : θ ≤ Real.pi / 2 :=
    hhi.trans (by
      calc Real.pi / (2 * (k : ℝ)) ≤ Real.pi / (2 * 1) :=
            div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
        _ = Real.pi / 2 := by ring)
  have hsin_half_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have harg_le : ((k : ℝ) - 1 / 2) * θ ≤ Real.pi / 2 := by
    calc ((k : ℝ) - 1 / 2) * θ ≤ (k : ℝ) * θ := by nlinarith
      _ ≤ (k : ℝ) * (Real.pi / (2 * (k : ℝ))) := mul_le_mul_of_nonneg_left hhi hk_pos.le
      _ = Real.pi / 2 := by field_simp [hk_pos.ne']
  have hprod : (2 / Real.pi) * (k : ℝ) * Real.sin (θ / 2) ≤
      (dirichletPoly k).eval (Real.cos θ) * Real.sin (θ / 2) := by
    rw [dirichletPoly_eval_cos_mul_sin hk θ]
    calc (2 / Real.pi) * (k : ℝ) * Real.sin (θ / 2)
        ≤ (2 / Real.pi) * (k : ℝ) * (θ / 2) :=
          mul_le_mul_of_nonneg_left (Real.sin_le (by linarith)) (by positivity)
      _ = 2 / Real.pi * ((k : ℝ) / 2 * θ) := by ring
      _ ≤ 2 / Real.pi * (((k : ℝ) - 1 / 2) * θ) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ Real.sin (((k : ℝ) - 1 / 2) * θ) :=
          Real.mul_le_sin (mul_nonneg (by linarith) hθ_pos.le) harg_le
  exact le_of_mul_le_mul_right hprod hsin_half_pos

private lemma jackson_den_lower {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    jacksonDenConst m * (k : ℝ) ^ (m + 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi, jacksonIntegrand m k θ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set a : ℝ := Real.pi / (4 * (k : ℝ))
  set b : ℝ := Real.pi / (2 * (k : ℝ))
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hb_le_half_pi : b ≤ Real.pi / 2 := by
    calc b ≤ Real.pi / (2 * 1) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
      _ = Real.pi / 2 := by ring
  have hb_le_pi : b ≤ Real.pi := by linarith [Real.pi_pos]
  have hint : ∀ u v : ℝ, IntervalIntegrable (jacksonIntegrand m k) volume u v :=
    fun u v ↦ (continuous_jacksonIntegrand m k).intervalIntegrable u v
  have hsub : ∫ θ in a..b, jacksonIntegrand m k θ ≤
      ∫ θ in (0 : ℝ)..Real.pi, jacksonIntegrand m k θ := by
    have hsp1 := (intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a Real.pi)).symm
    have hsp2 := (intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b Real.pi)).symm
    have hnn1 : 0 ≤ ∫ θ in (0 : ℝ)..a, jacksonIntegrand m k θ :=
      intervalIntegral.integral_nonneg ha_pos.le fun θ hθ ↦
        jacksonIntegrand_nonneg hθ.1 (hθ.2.trans (hab.trans hb_le_pi))
    have hnn2 : 0 ≤ ∫ θ in b..Real.pi, jacksonIntegrand m k θ :=
      intervalIntegral.integral_nonneg hb_le_pi fun θ hθ ↦
        jacksonIntegrand_nonneg (ha_pos.le.trans (hab.trans hθ.1)) hθ.2
    linarith
  set M : ℝ := ((2 / Real.pi) * (k : ℝ)) ^ (2 * (m + 1)) * (1 / (2 * (k : ℝ))) ^ (m - 1)
  have hM_le : ∫ θ in a..b, M ≤ ∫ θ in a..b, jacksonIntegrand m k θ := by
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const (hint a b) fun θ hθ ↦ ?_
    have hD := dirichletPoly_eval_cos_lower hk hθ.1 hθ.2
    have hsin : 1 / (2 * (k : ℝ)) ≤ Real.sin θ := by
      have h1 := Real.mul_le_sin (ha_pos.le.trans hθ.1) (hθ.2.trans hb_le_half_pi)
      have h2 : 1 / (2 * (k : ℝ)) = 2 / Real.pi * a := by
        simp only [a]; field_simp [Real.pi_pos.ne', hk_pos.ne']; ring
      rw [h2]; exact (mul_le_mul_of_nonneg_left hθ.1 (by positivity)).trans h1
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hD _)
      (pow_le_pow_left₀ (by positivity) hsin _) (by positivity)
      (pow_nonneg ((by positivity : (0 : ℝ) ≤ (2 / Real.pi) * (k : ℝ)).trans hD) _)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hM_le
  have heq : (b - a) * M = jacksonDenConst m * (k : ℝ) ^ (m + 2) := by
    have hba : b - a = (Real.pi / 4) * (k : ℝ)⁻¹ := by
      simp only [a, b]; field_simp [hk_pos.ne']; ring
    have hpow_k : (k : ℝ) ^ (2 * (m + 1)) = (k : ℝ) ^ (m + 2) * (k : ℝ) ^ (m - 1) * (k : ℝ) := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    have hinv : (1 / (2 * (k : ℝ))) ^ (m - 1) = (1 / 2 : ℝ) ^ (m - 1) * ((k : ℝ)⁻¹) ^ (m - 1) := by
      rw [← mul_pow]; congr 1; ring
    have hc1 : (k : ℝ) * (k : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hk_pos.ne'
    have hc2 : (k : ℝ) ^ (m - 1) * ((k : ℝ)⁻¹) ^ (m - 1) = 1 := by rw [← mul_pow, hc1, one_pow]
    simp only [M, jacksonDenConst, hba, mul_pow, hinv, hpow_k]
    linear_combination
      (Real.pi / 4 * (2 / Real.pi) ^ (2 * (m + 1)) * (1 / 2 : ℝ) ^ (m - 1) * (k : ℝ) ^ (m + 2)) *
        ((k : ℝ) ^ (m - 1) * ((k : ℝ)⁻¹) ^ (m - 1) * hc1 + hc2)
  exact (heq ▸ hM_le).trans hsub

private lemma integral_inv_pow_le {m : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ θ in a..b, (θ ^ (m + 2))⁻¹ ≤ ((m + 1 : ℝ) * a ^ (m + 1))⁻¹ := by
  let F : ℝ → ℝ := fun θ ↦ -((m + 1 : ℝ)⁻¹ * (θ ^ (m + 1))⁻¹)
  have hderiv : ∀ θ ∈ Set.uIcc a b, HasDerivAt F ((θ ^ (m + 2))⁻¹) θ := by
    intro θ hθ
    have hθ_pos : 0 < θ := lt_of_lt_of_le ha ((Set.uIcc_of_le hab ▸ hθ).1)
    have hθ_ne : θ ≠ 0 := hθ_pos.ne'
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * θ ^ m) θ := by
      simpa using hasDerivAt_pow (m + 1) θ
    have hmul : HasDerivAt F
        (-((m + 1 : ℝ)⁻¹ * (-(((m + 1 : ℕ) : ℝ) * θ ^ m) / (θ ^ (m + 1)) ^ 2))) θ :=
      ((hpow.inv (pow_ne_zero (m + 1) hθ_ne)).const_mul ((m + 1 : ℝ)⁻¹)).neg
    have hval : -((m + 1 : ℝ)⁻¹ * (-(((m + 1 : ℕ) : ℝ) * θ ^ m) / (θ ^ (m + 1)) ^ 2)) =
        (θ ^ (m + 2))⁻¹ := by
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hpow_eq : (θ ^ (m + 1)) ^ 2 = θ ^ m * θ ^ (m + 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hcast, hpow_eq]
      field_simp [hm1, hθ_ne, pow_ne_zero m hθ_ne, pow_ne_zero (m + 2) hθ_ne]
    rwa [hval] at hmul
  have hcont : ContinuousOn (fun θ : ℝ ↦ (θ ^ (m + 2))⁻¹) (Set.uIcc a b) :=
    ContinuousOn.inv₀ (continuousOn_id.pow _) fun θ hθ ↦
      pow_ne_zero _ (lt_of_lt_of_le ha ((Set.uIcc_of_le hab ▸ hθ).1)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [F, sub_neg_eq_add]
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hnn : 0 ≤ (m + 1 : ℝ)⁻¹ * (b ^ (m + 1))⁻¹ := by positivity
  rw [mul_inv]; linarith

private lemma jackson_tail_upper {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∫ θ in (Real.pi / (k : ℝ))..Real.pi, θ * jacksonIntegrand m k θ ≤
      (Real.pi ^ (m + 1) / (m + 1 : ℝ)) * (k : ℝ) ^ (m + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set c : ℝ := Real.pi / (k : ℝ)
  have hc_pos : 0 < c := by positivity
  have hc_le : c ≤ Real.pi := div_le_self Real.pi_pos.le hk1
  have hcont_rhs : IntervalIntegrable
      (fun θ ↦ Real.pi ^ (2 * (m + 1)) * (θ ^ (m + 2))⁻¹) volume c Real.pi :=
    (continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.pow _) fun θ hθ ↦
      pow_ne_zero _ (lt_of_lt_of_le hc_pos ((Set.uIcc_of_le hc_le ▸ hθ).1)).ne')).intervalIntegrable
  have hpt : ∀ θ ∈ Set.Icc c Real.pi,
      θ * jacksonIntegrand m k θ ≤ Real.pi ^ (2 * (m + 1)) * (θ ^ (m + 2))⁻¹ := by
    intro θ hθ
    have hθ_pos : 0 < θ := lt_of_lt_of_le hc_pos hθ.1
    have hsin_half : θ / Real.pi ≤ Real.sin (θ / 2) := by
      have h := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith [hθ.2] : θ / 2 ≤ Real.pi / 2)
      calc θ / Real.pi = 2 / Real.pi * (θ / 2) := by ring
        _ ≤ Real.sin (θ / 2) := h
    have hsin_half_pos : 0 < Real.sin (θ / 2) := lt_of_lt_of_le (by positivity) hsin_half
    have hD_abs : |(dirichletPoly k).eval (Real.cos θ)| ≤ Real.pi / θ := by
      have h1 : |(dirichletPoly k).eval (Real.cos θ)| * (θ / Real.pi) ≤ 1 := by
        calc |(dirichletPoly k).eval (Real.cos θ)| * (θ / Real.pi)
            ≤ |(dirichletPoly k).eval (Real.cos θ)| * Real.sin (θ / 2) :=
              mul_le_mul_of_nonneg_left hsin_half (abs_nonneg _)
          _ = |(dirichletPoly k).eval (Real.cos θ) * Real.sin (θ / 2)| := by
              rw [abs_mul, abs_of_pos hsin_half_pos]
          _ = |Real.sin (((k : ℝ) - 1 / 2) * θ)| := by rw [dirichletPoly_eval_cos_mul_sin hk θ]
          _ ≤ 1 := Real.abs_sin_le_one _
      calc |(dirichletPoly k).eval (Real.cos θ)|
          ≤ 1 / (θ / Real.pi) := (le_div_iff₀ (by positivity)).mpr h1
        _ = Real.pi / θ := by field_simp [hθ_pos.ne', Real.pi_pos.ne']
    have hD_pow : ((dirichletPoly k).eval (Real.cos θ)) ^ (2 * (m + 1)) ≤
        (Real.pi / θ) ^ (2 * (m + 1)) := by
      rw [pow_mul, ← sq_abs, ← pow_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) hD_abs _
    have hsin_le : Real.sin θ ^ (m - 1) ≤ θ ^ (m - 1) :=
      pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hθ_pos.le hθ.2)
        (Real.sin_le hθ_pos.le) _
    have hmul_le : θ * jacksonIntegrand m k θ ≤
        θ * ((Real.pi / θ) ^ (2 * (m + 1)) * θ ^ (m - 1)) := by
      unfold jacksonIntegrand
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hD_pow hsin_le
          (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ_pos.le hθ.2) _) (by positivity))
        hθ_pos.le
    refine hmul_le.trans_eq ?_
    rw [div_pow]
    have hpow_θ : θ ^ (2 * (m + 1)) = θ ^ (m + 2) * θ ^ (m - 1) * θ := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [hpow_θ]
    field_simp [hθ_pos.ne', pow_ne_zero (m + 2) hθ_pos.ne', pow_ne_zero (m - 1) hθ_pos.ne']
  calc ∫ θ in c..Real.pi, θ * jacksonIntegrand m k θ
      ≤ ∫ θ in c..Real.pi, Real.pi ^ (2 * (m + 1)) * (θ ^ (m + 2))⁻¹ :=
        intervalIntegral.integral_mono_on hc_le
          ((continuous_id.mul (continuous_jacksonIntegrand m k)).intervalIntegrable c Real.pi)
          hcont_rhs hpt
    _ = Real.pi ^ (2 * (m + 1)) * ∫ θ in c..Real.pi, (θ ^ (m + 2))⁻¹ :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ Real.pi ^ (2 * (m + 1)) * ((m + 1 : ℝ) * c ^ (m + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left (integral_inv_pow_le hc_pos hc_le) (by positivity)
    _ = (Real.pi ^ (m + 1) / (m + 1 : ℝ)) * (k : ℝ) ^ (m + 1) := by
        simp only [c, div_pow]
        have hpi2 : Real.pi ^ (2 * (m + 1)) = Real.pi ^ (m + 1) * Real.pi ^ (m + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpi2]
        have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hm1, Real.pi_pos.ne', hk_pos.ne',
          pow_ne_zero (m + 1) Real.pi_pos.ne', pow_ne_zero (m + 1) hk_pos.ne']

/-- First-moment bound for the spherical Jackson kernel on `S^m` (`m ≥ 1`): there exists a
constant `C = C(m) > 0` such that `∫_{S^m} d_g(x, y) κ_{m,n}(⟪x, y⟫) dμ(y) ≤ C / n` for all
`n ≥ 1` and `x ∈ S^m`. -/
theorem sphereJacksonKernel_first_moment_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ x : UnitSphere m,
      ∫ y : UnitSphere m,
        TauCeti.sphereDist x y *
          (sphereJacksonKernel m n).eval
            ⟪(x : EuclideanSpace ℝ (Fin (m + 1))), (y : EuclideanSpace ℝ (Fin (m + 1)))⟫
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) ≤
        C / (n : ℝ) := by
  set A : ℝ := Real.pi + Real.pi ^ (m + 1) / ((m + 1 : ℝ) * jacksonDenConst m)
  have hA_pos : 0 < A := by have := jacksonDenConst_pos m; positivity
  refine ⟨(2 * (m + 1) : ℝ) * A, by positivity, fun n hn x ↦ ?_⟩
  rw [first_moment_eq_ratio hm x]
  set k : ℕ := n / (2 * (m + 1)) + 1
  have hk : 1 ≤ k := Nat.le_add_left 1 _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hden_lo := jackson_den_lower hm hk
  have hden_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, jacksonIntegrand m k θ :=
    lt_of_lt_of_le (mul_pos (jacksonDenConst_pos m) (pow_pos hk_pos _)) hden_lo
  set c : ℝ := Real.pi / (k : ℝ)
  have hc_pos : 0 < c := by positivity
  have hc_le : c ≤ Real.pi := div_le_self Real.pi_pos.le (by exact_mod_cast hk)
  have hnum_split : (∫ θ in (0 : ℝ)..Real.pi, θ * jacksonIntegrand m k θ) =
      (∫ θ in (0 : ℝ)..c, θ * jacksonIntegrand m k θ) +
        (∫ θ in c..Real.pi, θ * jacksonIntegrand m k θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_id.mul (continuous_jacksonIntegrand m k)).intervalIntegrable 0 c)
      ((continuous_id.mul (continuous_jacksonIntegrand m k)).intervalIntegrable c Real.pi)).symm
  have hhead : ∫ θ in (0 : ℝ)..c, θ * jacksonIntegrand m k θ ≤
      c * ∫ θ in (0 : ℝ)..Real.pi, jacksonIntegrand m k θ := by
    have h1 : ∫ θ in (0 : ℝ)..c, θ * jacksonIntegrand m k θ ≤
        ∫ θ in (0 : ℝ)..c, c * jacksonIntegrand m k θ :=
      intervalIntegral.integral_mono_on hc_pos.le
        ((continuous_id.mul (continuous_jacksonIntegrand m k)).intervalIntegrable 0 c)
        ((continuous_const.mul (continuous_jacksonIntegrand m k)).intervalIntegrable 0 c)
        fun θ hθ ↦ mul_le_mul_of_nonneg_right hθ.2
          (jacksonIntegrand_nonneg hθ.1 (hθ.2.trans hc_le))
    have h2 : ∫ θ in (0 : ℝ)..c, jacksonIntegrand m k θ ≤
        ∫ θ in (0 : ℝ)..Real.pi, jacksonIntegrand m k θ := by
      have hsp := (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_jacksonIntegrand m k).intervalIntegrable (μ := volume) 0 c)
        ((continuous_jacksonIntegrand m k).intervalIntegrable (μ := volume) c Real.pi)).symm
      have hnn : 0 ≤ ∫ θ in c..Real.pi, jacksonIntegrand m k θ :=
        intervalIntegral.integral_nonneg hc_le fun θ hθ ↦
          jacksonIntegrand_nonneg (hc_pos.le.trans hθ.1) hθ.2
      linarith
    rw [intervalIntegral.integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hc_pos.le)
  have htail_div : (∫ θ in c..Real.pi, θ * jacksonIntegrand m k θ) /
      (∫ θ in (0 : ℝ)..Real.pi, jacksonIntegrand m k θ) ≤
      (Real.pi ^ (m + 1) / ((m + 1 : ℝ) * jacksonDenConst m)) / (k : ℝ) := by
    calc (∫ θ in c..Real.pi, θ * jacksonIntegrand m k θ) /
            (∫ θ in (0 : ℝ)..Real.pi, jacksonIntegrand m k θ)
        ≤ ((Real.pi ^ (m + 1) / (m + 1 : ℝ)) * (k : ℝ) ^ (m + 1)) /
            (jacksonDenConst m * (k : ℝ) ^ (m + 2)) :=
          div_le_div₀ (by positivity) (jackson_tail_upper hm hk)
            (mul_pos (jacksonDenConst_pos m) (pow_pos hk_pos _)) hden_lo
      _ = (Real.pi ^ (m + 1) / ((m + 1 : ℝ) * jacksonDenConst m)) / (k : ℝ) := by
          rw [pow_succ (k : ℝ) (m + 1)]
          have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hm1, (jacksonDenConst_pos m).ne', hk_pos.ne',
            pow_ne_zero (m + 1) hk_pos.ne']
  have hratio_k : (∫ θ in (0 : ℝ)..Real.pi, θ * jacksonIntegrand m k θ) /
      (∫ θ in (0 : ℝ)..Real.pi, jacksonIntegrand m k θ) ≤ A / (k : ℝ) := by
    rw [hnum_split, add_div]
    have hhead_div : (∫ θ in (0 : ℝ)..c, θ * jacksonIntegrand m k θ) /
        (∫ θ in (0 : ℝ)..Real.pi, jacksonIntegrand m k θ) ≤ Real.pi / (k : ℝ) := by
      calc (∫ θ in (0 : ℝ)..c, θ * jacksonIntegrand m k θ) /
              (∫ θ in (0 : ℝ)..Real.pi, jacksonIntegrand m k θ)
          ≤ (c * ∫ θ in (0 : ℝ)..Real.pi, jacksonIntegrand m k θ) /
              (∫ θ in (0 : ℝ)..Real.pi, jacksonIntegrand m k θ) :=
            div_le_div_of_nonneg_right hhead hden_pos.le
        _ = Real.pi / (k : ℝ) := mul_div_cancel_right₀ _ hden_pos.ne'
    have hAdiv : A / (k : ℝ) = Real.pi / (k : ℝ) +
        (Real.pi ^ (m + 1) / ((m + 1 : ℝ) * jacksonDenConst m)) / (k : ℝ) := by
      simp only [A, add_div]
    linarith
  have hnk : (n : ℝ) ≤ (2 * (m + 1) : ℝ) * (k : ℝ) := by
    have hnat : n ≤ 2 * (m + 1) * k := by
      have hd : 0 < 2 * (m + 1) := by omega
      have hdiv := Nat.div_add_mod n (2 * (m + 1))
      have hmod := Nat.mod_lt n hd
      dsimp only [k]; rw [Nat.mul_add, mul_one]; omega
    exact_mod_cast hnat
  calc (∫ θ in (0 : ℝ)..Real.pi, θ * jacksonIntegrand m k θ) /
          (∫ θ in (0 : ℝ)..Real.pi, jacksonIntegrand m k θ)
      ≤ A / (k : ℝ) := hratio_k
    _ ≤ (2 * (m + 1) : ℝ) * A / (n : ℝ) := by
        rw [div_le_div_iff₀ hk_pos hn_pos]; nlinarith

/-! ### Geodesic subdivision and uniform approximation rates -/

private lemma exists_geodesic_unit_dir {m : ℕ} (hm : 1 ≤ m) (x y : UnitSphere m) :
    ∃ u : EuclideanSpace ℝ (Fin (m + 1)),
      ‖u‖ = 1 ∧
      ⟪(x : EuclideanSpace ℝ (Fin (m + 1))), u⟫ = 0 ∧
      (y : EuclideanSpace ℝ (Fin (m + 1))) =
        Real.cos (TauCeti.sphereDist x y) • (x : EuclideanSpace ℝ (Fin (m + 1))) +
          Real.sin (TauCeti.sphereDist x y) • u := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  set θ := TauCeti.sphereDist x y
  by_cases hxy : x = y
  · rcases hxy with rfl
    obtain ⟨u, hu, hxu⟩ := exists_unit_orthogonal hm x
    exact ⟨u, hu, hxu, by simp [θ, TauCeti.sphereDist_self]⟩
  · by_cases hneg : y = -x
    · obtain ⟨u, hu, hxu⟩ := exists_unit_orthogonal hm x
      have hθpi : θ = Real.pi := by simp [θ, hneg, TauCeti.sphereDist_neg_self]
      exact ⟨u, hu, hxu, by simp [hneg, hθpi]⟩
    · have hθ_pos : 0 < θ := TauCeti.sphereDist_pos_iff.mpr hxy
      have hθ_lt : θ < Real.pi := TauCeti.sphereDist_lt_pi_iff.mpr fun h ↦ hneg (by simp [h])
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      let v : E := (y : E) - Real.cos θ • (x : E)
      have hxy_in : ⟪(x : E), (y : E)⟫ = Real.cos θ := (TauCeti.cos_sphereDist x y).symm
      have hyx_in : ⟪(y : E), (x : E)⟫ = Real.cos θ := by rw [real_inner_comm, hxy_in]
      have hxx : ⟪(x : E), (x : E)⟫ = 1 := inner_self_coe_unitSphere x
      have hyy : ⟪(y : E), (y : E)⟫ = 1 := inner_self_coe_unitSphere y
      have hxv : ⟪(x : E), v⟫ = 0 := by
        simp only [v, inner_sub_right, inner_smul_right, hxx, hxy_in]; ring
      have hv_norm_sq : ‖v‖ ^ 2 = Real.sin θ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [v, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hxx, hyy, hxy_in, hyx_in]
        nlinarith [Real.sin_sq_add_cos_sq θ]
      have hv_norm : ‖v‖ = Real.sin θ :=
        (sq_eq_sq₀ (norm_nonneg v) hsin_pos.le).mp hv_norm_sq
      refine ⟨(Real.sin θ)⁻¹ • v, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin_pos), hv_norm,
          inv_mul_cancel₀ hsin_pos.ne']
      · rw [inner_smul_right, hxv, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul]; simp [v]

/-- Geodesic subdivision oscillation inequality on `S^m` (`m ≥ 1`): if `φ` has geodesic modulus
of continuity `ω`, then `|φ(x) - φ(y)| ≤ (1 + n d_g(x, y)) ω(1/n)` for all `n ≥ 1` and
`x, y ∈ S^m`. -/
theorem geodesic_subdivision_oscillation_le {m : ℕ} (hm : 1 ≤ m)
    {ω : ℝ → ℝ} {φ : C(UnitSphere m, ℝ)}
    (hφ : HasModulusOfContinuity (sphereGeodesicDist m) ω φ)
    {n : ℕ} (hn : 1 ≤ n) (x y : UnitSphere m) :
    |φ x - φ y| ≤ (1 + (n : ℝ) * sphereGeodesicDist m (x, y)) * ω (1 / (n : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨hmono, _, hω0, hmod⟩ := hasModulusOfContinuity_iff.mp hφ
  obtain ⟨u, hu, hxu, hy_eq⟩ := exists_geodesic_unit_dir hm x y
  set θ := TauCeti.sphereDist x y
  have hθ_nn : 0 ≤ θ := TauCeti.sphereDist_nonneg x y
  have hθ_le_pi : θ ≤ Real.pi := TauCeti.sphereDist_le_pi x y
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hω_nn : 0 ≤ ω (1 / (n : ℝ)) := by
    rw [← hω0]
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by positivity)) (by positivity)
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hux : ⟪u, (x : E)⟫ = 0 := by rw [real_inner_comm, hxu]
  have hγ_norm : ∀ t : ℝ, ‖Real.cos t • (x : E) + Real.sin t • u‖ = 1 := fun t ↦ by
    have hsq : ‖Real.cos t • (x : E) + Real.sin t • u‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, inner_self_coe_unitSphere, huu, hxu, hux]
      nlinarith [Real.sin_sq_add_cos_sq t]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  let γ : ℝ → UnitSphere m := fun t ↦
    ⟨Real.cos t • (x : E) + Real.sin t • u, by simp [hγ_norm t]⟩
  have hγ_inner : ∀ s t : ℝ, ⟪(γ s : E), (γ t : E)⟫ = Real.cos (t - s) := fun s t ↦ by
    simp only [γ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, inner_self_coe_unitSphere, huu, hxu, hux, Real.cos_sub]; ring
  set N : ℕ := Nat.floor ((n : ℝ) * θ) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_pos _)
  have hN_ge : (n : ℝ) * θ ≤ (N : ℝ) := by
    simp only [N, Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one _).le
  have hN_le : (N : ℝ) ≤ 1 + (n : ℝ) * θ := by
    have hfl := Nat.floor_le (mul_nonneg hn_pos.le hθ_nn)
    simp only [N, Nat.cast_add, Nat.cast_one]; linarith
  have hstep_le : θ / (N : ℝ) ≤ 1 / (n : ℝ) := by
    rw [div_le_div_iff₀ hN_pos hn_pos]; linarith
  have hstep_le_pi : θ / (N : ℝ) ≤ Real.pi :=
    (div_le_self hθ_nn (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _)))).trans hθ_le_pi
  let z : ℕ → UnitSphere m := fun j ↦ γ ((j : ℝ) * (θ / (N : ℝ)))
  have hz_step : ∀ j : ℕ, |φ (z j) - φ (z (j + 1))| ≤ ω (1 / (n : ℝ)) := fun j ↦ by
    have hdist : TauCeti.sphereDist (z j) (z (j + 1)) = θ / (N : ℝ) := by
      rw [TauCeti.sphereDist_def, hγ_inner]
      have hdiff : ((j + 1 : ℕ) : ℝ) * (θ / (N : ℝ)) - (j : ℝ) * (θ / (N : ℝ)) =
          θ / (N : ℝ) := by push_cast; ring
      rw [hdiff, Real.arccos_cos (div_nonneg hθ_nn hN_pos.le) hstep_le_pi]
    calc |φ (z j) - φ (z (j + 1))|
        ≤ ω (TauCeti.sphereDist (z j) (z (j + 1))) := hmod (z j) (z (j + 1))
      _ = ω (θ / (N : ℝ)) := by rw [hdist]
      _ ≤ ω (1 / (n : ℝ)) :=
          hmono (Set.mem_Ici.mpr (div_nonneg hθ_nn hN_pos.le))
            (Set.mem_Ici.mpr (by positivity)) hstep_le
  have htele : ∀ k : ℕ, |φ (z 0) - φ (z k)| ≤ (k : ℝ) * ω (1 / (n : ℝ)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      calc |φ (z 0) - φ (z (k + 1))|
          = |(φ (z 0) - φ (z k)) + (φ (z k) - φ (z (k + 1)))| := by ring_nf
        _ ≤ |φ (z 0) - φ (z k)| + |φ (z k) - φ (z (k + 1))| := abs_add_le _ _
        _ ≤ (k : ℝ) * ω (1 / (n : ℝ)) + ω (1 / (n : ℝ)) := add_le_add ih (hz_step k)
        _ = ((k + 1 : ℕ) : ℝ) * ω (1 / (n : ℝ)) := by push_cast; ring
  have hz0 : z 0 = x := Subtype.ext (by simp [z, γ])
  have hzN : z N = y := Subtype.ext (by
    simp only [z, γ]; rw [mul_div_cancel₀ _ hN_pos.ne', ← hy_eq])
  have hfinal := htele N
  rw [hz0, hzN] at hfinal
  exact hfinal.trans (mul_le_mul_of_nonneg_right hN_le hω_nn)

/-- Uniform Jackson approximation bound on `S^m` (`m ≥ 1`): there exists a constant `C = C(m) > 0`
such that for every `n ≥ 1`, every continuous `φ : C(S^m, ℝ)` with geodesic modulus of continuity
`ω`, and every `x ∈ S^m`, `|K_n φ(x) - φ(x)| ≤ C ω(1/n)`. -/
theorem sphereJacksonOp_uniform_bound {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ (ω : ℝ → ℝ) (φ : C(UnitSphere m, ℝ)),
        HasModulusOfContinuity (sphereGeodesicDist m) ω φ →
        ∀ x : UnitSphere m,
          |sphereJacksonOp m n φ x - φ x| ≤ C * ω (1 / (n : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := sphereJacksonKernel_first_moment_le hm
  refine ⟨1 + C₁, by linarith, fun n hn ω φ hφ x ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let K : UnitSphere m → ℝ := fun y ↦ (sphereJacksonKernel m n).eval ⟪(x : E), (y : E)⟫
  have hK_cont : Continuous K :=
    (sphereJacksonKernel m n).continuous.comp (continuous_const.inner continuous_subtype_val)
  have hK_nn : ∀ y, 0 ≤ K y := fun y ↦ sphereJacksonKernel_nonneg m n _
  have hK_int : Integrable K μ :=
    hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hK_one : ∫ y : UnitSphere m, K y ∂μ = 1 := sphereJacksonKernel_integral_eq_one m n x
  have hdiff : sphereJacksonOp m n φ x - φ x = ∫ y : UnitSphere m, (φ y - φ x) * K y ∂μ := by
    rw [sphereJacksonOp_apply]
    have h1 : Integrable (fun y : UnitSphere m ↦ φ y * K y) μ :=
      (φ.continuous.mul hK_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun y : UnitSphere m ↦ φ x * K y) μ := hK_int.const_mul (φ x)
    have hφx : φ x = ∫ y : UnitSphere m, φ x * K y ∂μ := by rw [integral_const_mul, hK_one, mul_one]
    conv_lhs => rw [hφx]
    rw [← integral_sub h1 h2]; congr 1; ext y; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  obtain ⟨hmono, _, hω0, _⟩ := hasModulusOfContinuity_iff.mp hφ
  have hω_nn : 0 ≤ ω (1 / (n : ℝ)) := by
    rw [← hω0]
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by positivity)) (by positivity)
  have hint_abs : Integrable (fun y : UnitSphere m ↦ |φ y - φ x| * K y) μ :=
    ((φ.continuous.sub continuous_const).abs.mul hK_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_dK : Integrable (fun y : UnitSphere m ↦ TauCeti.sphereDist x y * K y) μ :=
    ((TauCeti.continuous_sphereDist.comp (continuous_const.prodMk continuous_id)).mul
      hK_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun y : UnitSphere m ↦
      ω (1 / (n : ℝ)) * (K y + (n : ℝ) * (TauCeti.sphereDist x y * K y))) μ :=
    (hK_int.add (hint_dK.const_mul (n : ℝ))).const_mul (ω (1 / (n : ℝ)))
  calc |sphereJacksonOp m n φ x - φ x|
      = |∫ y : UnitSphere m, (φ y - φ x) * K y ∂μ| := by rw [hdiff]
    _ ≤ ∫ y : UnitSphere m, |(φ y - φ x) * K y| ∂μ := abs_integral_le_integral_abs
    _ = ∫ y : UnitSphere m, |φ y - φ x| * K y ∂μ := by
        congr 1; ext y; rw [abs_mul, abs_of_nonneg (hK_nn y)]
    _ ≤ ∫ y : UnitSphere m,
          ω (1 / (n : ℝ)) * (K y + (n : ℝ) * (TauCeti.sphereDist x y * K y)) ∂μ := by
        refine integral_mono hint_abs hint_rhs fun y ↦ ?_
        have hosc := geodesic_subdivision_oscillation_le hm hφ hn x y
        rw [abs_sub_comm] at hosc
        calc |φ y - φ x| * K y
            ≤ ((1 + (n : ℝ) * TauCeti.sphereDist x y) * ω (1 / (n : ℝ))) * K y :=
              mul_le_mul_of_nonneg_right hosc (hK_nn y)
          _ = ω (1 / (n : ℝ)) * (K y + (n : ℝ) * (TauCeti.sphereDist x y * K y)) := by ring
    _ = ω (1 / (n : ℝ)) *
          ((∫ y : UnitSphere m, K y ∂μ) +
            (n : ℝ) * ∫ y : UnitSphere m, TauCeti.sphereDist x y * K y ∂μ) := by
        rw [integral_const_mul, integral_add hK_int (hint_dK.const_mul (n : ℝ)), integral_const_mul]
    _ ≤ ω (1 / (n : ℝ)) * (1 + (n : ℝ) * (C₁ / (n : ℝ))) := by
        rw [hK_one]
        refine mul_le_mul_of_nonneg_left ?_ hω_nn
        linarith [mul_le_mul_of_nonneg_left (hC₁ n hn x) hn_pos.le]
    _ = (1 + C₁) * ω (1 / (n : ℝ)) := by rw [mul_div_cancel₀ _ hn_pos.ne']; ring

/-- Uniform `O(L / n)` Jackson approximation bound for `L`-Lipschitz functions on `S^m`
(`m ≥ 1`). -/
theorem sphereJacksonOp_uniform_bound_lipschitz {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ {L : ℝ}, 0 ≤ L → ∀ (φ : C(UnitSphere m, ℝ)),
        IsLipschitzWithConst (sphereGeodesicDist m) L φ →
        ∀ x : UnitSphere m,
          |sphereJacksonOp m n φ x - φ x| ≤ C * L / (n : ℝ) := by
  obtain ⟨C, hC_pos, hbound⟩ := sphereJacksonOp_uniform_bound hm
  refine ⟨C, hC_pos, fun n hn L hL φ hφ x ↦ ?_⟩
  let ω : ℝ → ℝ := fun t ↦ L * t
  have hmod : HasModulusOfContinuity (sphereGeodesicDist m) ω φ := by
    rw [hasModulusOfContinuity_iff]
    exact ⟨fun a _ b _ hab ↦ mul_le_mul_of_nonneg_left hab hL,
      (continuous_const.mul continuous_id).continuousAt, mul_zero L,
      isLipschitzWithConst_iff.mp hφ⟩
  calc |sphereJacksonOp m n φ x - φ x|
      ≤ C * (L * (1 / (n : ℝ))) := hbound n hn ω φ hmod x
    _ = C * L / (n : ℝ) := by ring

/-- Every continuous function on the `0`-sphere `S^0 = {-1, 1} ⊆ ℝ` is the restriction of a
polynomial of degree at most `1`. -/
theorem isPolyOfDegreeLe_one_unitSphere_zero (φ : C(UnitSphere 0, ℝ)) :
    IsPolyOfDegreeLe 1 φ := by
  let E := EuclideanSpace ℝ (Fin 1)
  let ePlus : UnitSphere 0 := ⟨EuclideanSpace.single 0 (1 : ℝ), by simp [PiLp.norm_single]⟩
  let eMinus : UnitSphere 0 := ⟨EuclideanSpace.single 0 (-1 : ℝ), by simp [PiLp.norm_single]⟩
  let a : ℝ := (φ ePlus + φ eMinus) / 2
  let b : ℝ := (φ ePlus - φ eMinus) / 2
  let p : MvPolynomial (Fin 1) ℝ := MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0
  rw [isPolyOfDegreeLe_iff]
  refine ⟨p, ?_, fun x ↦ ?_⟩
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  · have hsq : ((x : E) 0) ^ 2 = 1 := by
      have h1 : ‖(x : E)‖ ^ 2 = 1 := by rw [norm_coe_unitSphere x, one_pow]
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one] at h1
      simp only [RCLike.inner_apply, conj_trivial] at h1
      nlinarith
    rcases sq_eq_one_iff.mp hsq with hx1 | hxm1
    · have hxeq : x = ePlus := by
        apply Subtype.ext; ext i; fin_cases i; simpa [ePlus] using hx1
      subst hxeq
      simp only [p, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, a, b, ePlus]
      simp [EuclideanSpace.single]
      ring
    · have hxeq : x = eMinus := by
        apply Subtype.ext; ext i; fin_cases i; simpa [eMinus] using hxm1
      subst hxeq
      simp only [p, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, a, b, eMinus]
      simp [EuclideanSpace.single]
      ring

end Papers.arxiv_2308_00079

end

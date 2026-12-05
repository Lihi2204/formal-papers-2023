module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Te Ba, Chao Zheng, "Combinatorial curvature
   flows for generalized hyperbolic circle packings", arXiv:2309.08901,
   https://arxiv.org/abs/2309.08901. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08901.ThreeCircleGeometry
public import Papers.arxiv_2309_08901.SingleTriangleCalculus
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Triangle Geometry, Asymptotics, and Variational Potential for Generalized Packings

This module completes the single-triangle foundation for Te Ba and Chao Zheng, *Combinatorial
curvature flows for generalized hyperbolic circle packings* (`arXiv:2309.08901v1`), proved under
standard Lean axioms. Importing `Papers.arxiv_2309_08901.SingleTriangle` exports the full
Minkowski $(2,1)$ / $\mathbb{H}^2$ three-circle geometry (`ThreeCircleGeometry`), the unified
integral and three-regime calculus (`SingleTriangleCalculus`), the geometric chord/arc-length
bridge on `ThreeCircleConfig`, the ray asymptotics of $L^{jk}(t v)$, and the strictly convex
single-triangle variational potential $\Phi_\triangle$.

## Main declarations

- `Papers.arxiv_2309_08901.ThreeCircleConfig.neg_minkowskiInner_tangencyPoint`,
  `Papers.arxiv_2309_08901.ThreeCircleConfig.tangencyChord_gt_one`,
  `Papers.arxiv_2309_08901.ThreeCircleConfig.tangencyChord_eq_one`,
  `Papers.arxiv_2309_08901.ThreeCircleConfig.tangencyChord_lt_one`: geometric bridge between the
  tangency points of `ThreeCircleConfig` in $\mathbb{H}^2 \subset \mathbb{R}^{2,1}$ and the
  intrinsic arc-length functional `triArcLenCurv` across all three curvature regimes.
- `Papers.arxiv_2309_08901.tendsto_sum_mul_triGeodCurv_ray`: ray limit
  $\lim_{t \to +\infty} \sum_{i=0}^2 v_i L_i^{jk}(t v) = \pi \max_i \max(v_i, 0)$.
- `Papers.arxiv_2309_08901.triPotential`,
  `Papers.arxiv_2309_08901.contDiff_triPotential`,
  `Papers.arxiv_2309_08901.hasFDerivAt_triPotential`,
  `Papers.arxiv_2309_08901.triJacobian_quadForm_pos`,
  `Papers.arxiv_2309_08901.strictConvexOn_triPotential`: smooth strictly convex single-triangle
  potential $\Phi_\triangle$ with $\nabla \Phi_\triangle = L^{jk}$ and positive-definite Hessian.

## Source correspondence

Read against `paper_0915.tex`:
- Section 1.2 and Section 2 (Lemma 2.1): three-circle configuration $\Omega_{ijk}$, arc lengths
  $l_i^{jk}$, geodesic curvatures $L_i^{jk}$, and positive-definite Jacobian decomposition.
- Section 1.2 (`\label{Thm: existence}`, proving Theorem 1.2 of Ba–Hu–Sun `arXiv:2307.13572`)
  and Section 3: single-triangle variational potential and ray asymptotics of $L^{jk}(t v)$.

## Formalization Notes

None in the single-triangle section.
-/

@[expose] public section

open Filter MeasureTheory Real Set TauCeti.Hyperboloid
open scoped Topology Interval ContDiff

namespace Papers.arxiv_2309_08901

/-! ### Geometric chord-to-arc-length bridge on `ThreeCircleConfig` in $\mathbb{H}^2$ -/

/-- For any mutually externally tangent three-circle configuration `cfg : ThreeCircleConfig k` in
$\mathbb{H}^2 \subset \mathbb{R}^{2,1}$ and distinct indices $i, j, m \in \mathrm{Fin}\, 3$, the
Minkowski inner product of the two tangency points on `cfg.circle i` equals
$1 + \frac{2}{(k_i + k_j)(k_i + k_m)}$. -/
theorem ThreeCircleConfig.neg_minkowskiInner_tangencyPoint {k : Fin 3 → ℝ}
    (cfg : ThreeCircleConfig k) {i j m : Fin 3} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
    -minkowskiInner (tangencyPoint (cfg.circle i) (cfg.circle j))
        (tangencyPoint (cfg.circle i) (cfg.circle m)) =
      1 + 2 / ((k i + k j) * (k i + k m)) := by
  have hk_i : 0 < k i := cfg.curv_eq i ▸ (cfg.circle i).curv_pos
  have hk_j : 0 < k j := cfg.curv_eq j ▸ (cfg.circle j).curv_pos
  have hk_m : 0 < k m := cfg.curv_eq m ▸ (cfg.circle m).curv_pos
  have h_ij_ne : k i + k j ≠ 0 := (add_pos hk_i hk_j).ne'
  have h_im_ne : k i + k m ≠ 0 := (add_pos hk_i hk_m).ne'
  rw [tangencyPoint_def, tangencyPoint_def, minkowskiInner_smul_left, minkowskiInner_smul_right,
    minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right,
    (cfg.circle i).norm_covec, (cfg.pairwise_tangent i m him).1,
    (cfg.pairwise_tangent j i hij.symm).1, (cfg.pairwise_tangent j m hjm).1]
  simp only [cfg.curv_eq]
  field_simp
  ring

/-- Ordinary-circle chordal bridge ($k_i > 1$): the hyperbolic chord between the two tangency
points on `cfg.circle i` matches the circular arc of hyperbolic radius $\mathrm{arccoth}(k_i)$ and
intrinsic arc length `triArcLenCurv (k i) (k j) (k m)`. -/
theorem ThreeCircleConfig.tangencyChord_gt_one {k : Fin 3 → ℝ} (cfg : ThreeCircleConfig k)
    {i j m : Fin 3} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) (hki : 1 < k i) :
    -minkowskiInner (tangencyPoint (cfg.circle i) (cfg.circle j))
        (tangencyPoint (cfg.circle i) (cfg.circle m)) =
      1 + 2 * Real.sinh (arccoth (k i)) ^ 2 *
        Real.sin (Real.sqrt (k i ^ 2 - 1) * triArcLenCurv (k i) (k j) (k m) / 2) ^ 2 := by
  have hk_i : 0 < k i := zero_lt_one.trans hki
  have hk_j : 0 < k j := cfg.curv_eq j ▸ (cfg.circle j).curv_pos
  have hk_m : 0 < k m := cfg.curv_eq m ▸ (cfg.circle m).curv_pos
  rw [cfg.neg_minkowskiInner_tangencyPoint hij him hjm, sinh_arccoth hki]
  have hL := triGeodCurvOfCurv_gt_one hki hk_j hk_m
  rw [triGeodCurvOfCurv_def] at hL
  have hsq_pos : 0 < k i ^ 2 - 1 := by nlinarith
  have hsqrt_ne : Real.sqrt (k i ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  have hki_ne : k i ≠ 0 := hk_i.ne'
  have hangle : Real.sqrt (k i ^ 2 - 1) * triArcLenCurv (k i) (k j) (k m) / 2 =
      Real.arcsin (Real.sqrt ((k i ^ 2 - 1) / ((k i + k j) * (k i + k m)))) := by
    have hmul : k i * triArcLenCurv (k i) (k j) (k m) * Real.sqrt (k i ^ 2 - 1) =
        2 * k i * Real.arcsin (Real.sqrt ((k i ^ 2 - 1) / ((k i + k j) * (k i + k m)))) := by
      rw [hL]; field_simp
    calc Real.sqrt (k i ^ 2 - 1) * triArcLenCurv (k i) (k j) (k m) / 2
        = (k i * triArcLenCurv (k i) (k j) (k m) * Real.sqrt (k i ^ 2 - 1)) / (2 * k i) := by
          field_simp
      _ = (2 * k i * Real.arcsin (Real.sqrt ((k i ^ 2 - 1) / ((k i + k j) * (k i + k m))))) /
            (2 * k i) := by rw [hmul]
      _ = Real.arcsin (Real.sqrt ((k i ^ 2 - 1) / ((k i + k j) * (k i + k m)))) := by
          field_simp
  have hle1 : Real.sqrt ((k i ^ 2 - 1) / ((k i + k j) * (k i + k m))) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact (div_le_one (by positivity)).mpr (by nlinarith)
  have hge_neg1 : -1 ≤ Real.sqrt ((k i ^ 2 - 1) / ((k i + k j) * (k i + k m))) :=
    le_trans (by norm_num) (Real.sqrt_nonneg _)
  rw [hangle, Real.sin_arcsin hge_neg1 hle1, Real.sq_sqrt (by positivity), div_pow, one_pow,
    Real.sq_sqrt hsq_pos.le]
  have hden_ne : (k i + k j) * (k i + k m) ≠ 0 := by positivity
  have hsq_ne : k i ^ 2 - 1 ≠ 0 := hsq_pos.ne'
  field_simp

/-- Horocycle chordal bridge ($k_i = 1$): the hyperbolic chord between the two tangency points on
the horocycle `cfg.circle i` equals $1 + \frac{1}{2} (l_i^{jm})^2$. -/
theorem ThreeCircleConfig.tangencyChord_eq_one {k : Fin 3 → ℝ} (cfg : ThreeCircleConfig k)
    {i j m : Fin 3} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) (hki : k i = 1) :
    -minkowskiInner (tangencyPoint (cfg.circle i) (cfg.circle j))
        (tangencyPoint (cfg.circle i) (cfg.circle m)) =
      1 + triArcLenCurv (k i) (k j) (k m) ^ 2 / 2 := by
  have hk_j : 0 < k j := cfg.curv_eq j ▸ (cfg.circle j).curv_pos
  have hk_m : 0 < k m := cfg.curv_eq m ▸ (cfg.circle m).curv_pos
  rw [cfg.neg_minkowskiInner_tangencyPoint hij him hjm, hki]
  have hL := triGeodCurvOfCurv_eq_one hk_j hk_m
  rw [triGeodCurvOfCurv_def, one_mul] at hL
  rw [hL, div_pow, Real.sq_sqrt (by positivity)]
  have hden_ne : (1 + k j) * (1 + k m) ≠ 0 := by positivity
  field_simp

/-- Hypercycle chordal bridge ($0 < k_i < 1$): the hyperbolic chord between the two tangency
points on the hypercycle `cfg.circle i` at signed distance $\mathrm{artanh}(k_i)$ from its base
geodesic matches the hypercyclic arc of length `triArcLenCurv (k i) (k j) (k m)`. -/
theorem ThreeCircleConfig.tangencyChord_lt_one {k : Fin 3 → ℝ} (cfg : ThreeCircleConfig k)
    {i j m : Fin 3} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) (hki : k i < 1) :
    -minkowskiInner (tangencyPoint (cfg.circle i) (cfg.circle j))
        (tangencyPoint (cfg.circle i) (cfg.circle m)) =
      1 + 2 * Real.cosh (Real.artanh (k i)) ^ 2 *
        Real.sinh (Real.sqrt (1 - k i ^ 2) * triArcLenCurv (k i) (k j) (k m) / 2) ^ 2 := by
  have hk_i : 0 < k i := cfg.curv_eq i ▸ (cfg.circle i).curv_pos
  have hk_j : 0 < k j := cfg.curv_eq j ▸ (cfg.circle j).curv_pos
  have hk_m : 0 < k m := cfg.curv_eq m ▸ (cfg.circle m).curv_pos
  rw [cfg.neg_minkowskiInner_tangencyPoint hij him hjm,
    Real.cosh_artanh ⟨by linarith, hki⟩]
  have hL := triGeodCurvOfCurv_lt_one hk_i hki hk_j hk_m
  rw [triGeodCurvOfCurv_def] at hL
  have hsq_pos : 0 < 1 - k i ^ 2 := by nlinarith
  have hsqrt_ne : Real.sqrt (1 - k i ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  have hki_ne : k i ≠ 0 := hk_i.ne'
  have harg : Real.sqrt (1 - k i ^ 2) * triArcLenCurv (k i) (k j) (k m) / 2 =
      Real.arsinh (Real.sqrt ((1 - k i ^ 2) / ((k i + k j) * (k i + k m)))) := by
    have hmul : k i * triArcLenCurv (k i) (k j) (k m) * Real.sqrt (1 - k i ^ 2) =
        2 * k i * Real.arsinh (Real.sqrt ((1 - k i ^ 2) / ((k i + k j) * (k i + k m)))) := by
      rw [hL]; field_simp
    calc Real.sqrt (1 - k i ^ 2) * triArcLenCurv (k i) (k j) (k m) / 2
        = (k i * triArcLenCurv (k i) (k j) (k m) * Real.sqrt (1 - k i ^ 2)) / (2 * k i) := by
          field_simp
      _ = (2 * k i * Real.arsinh (Real.sqrt ((1 - k i ^ 2) / ((k i + k j) * (k i + k m))))) /
            (2 * k i) := by rw [hmul]
      _ = Real.arsinh (Real.sqrt ((1 - k i ^ 2) / ((k i + k j) * (k i + k m)))) := by
          field_simp
  rw [harg, Real.sinh_arsinh, Real.sq_sqrt (by positivity), div_pow, one_pow,
    Real.sq_sqrt hsq_pos.le]
  have hden_ne : (k i + k j) * (k i + k m) ≠ 0 := by positivity
  have hsq_ne : 1 - k i ^ 2 ≠ 0 := hsq_pos.ne'
  field_simp

/-! ### Ray asymptotics as $t \to +\infty$ -/

private lemma arsinh_le_log_two_mul_add_two {x : ℝ} (hx : 0 ≤ x) :
    Real.arsinh x ≤ Real.log (2 * x + 2) := by
  rw [Real.arsinh]
  apply Real.log_le_log (by positivity)
  have hsq : Real.sqrt (1 + x ^ 2) ≤ x + 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, by nlinarith⟩
  linarith

private lemma tendsto_mul_triGeodCurv_ray_nonpos (v : Fin 3 → ℝ) {i : Fin 3} (hvi : v i ≤ 0) :
    Tendsto (fun t : ℝ ↦ v i * triGeodCurv (t • v) i) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hvi with h0 | hneg
  · simp [h0]
  · have h_tend : Tendsto (fun t : ℝ ↦ triGeodCurv (t • v) i) atTop (𝓝 0) := by
      have hev : ∀ᶠ t : ℝ in atTop,
          0 ≤ triGeodCurv (t • v) i ∧
            triGeodCurv (t • v) i ≤
              4 * Real.exp (t * v i) * (Real.log 4 + (-v i) * t) := by
        filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_gt_atTop (Real.log 2 / (-v i))]
          with t _ ht2
        refine ⟨(triGeodCurv_pos _ _).le, ?_⟩
        have htv_neg : t * v i < -Real.log 2 := by
          have hv_pos : 0 < -v i := neg_pos.mpr hneg
          have h1 : Real.log 2 < t * (-v i) := (div_lt_iff₀ hv_pos).mp ht2
          linarith
        have hlt_half : Real.exp (t * v i) < 1 / 2 := by
          have hlt := Real.exp_lt_exp.mpr htv_neg
          rwa [Real.exp_neg, Real.exp_log (by norm_num), inv_eq_one_div] at hlt
        have hlt1 : Real.exp (t * v i) < 1 := lt_trans hlt_half (by norm_num)
        let k₀ := Real.exp (t * v i)
        let k₁ := Real.exp (t * v (DiscreteConformal.triNext i))
        let k₂ := Real.exp (t * v (DiscreteConformal.triPrev i))
        have hk₀ : 0 < k₀ := Real.exp_pos _
        have hk₁ : 0 < k₁ := Real.exp_pos _
        have hk₂ : 0 < k₂ := Real.exp_pos _
        have hL_eq : triGeodCurv (t • v) i =
            2 * k₀ / Real.sqrt (1 - k₀ ^ 2) *
              Real.arsinh (Real.sqrt ((1 - k₀ ^ 2) / ((k₀ + k₁) * (k₀ + k₂)))) := by
          simpa [triGeodCurv_def, k₀, k₁, k₂, Pi.smul_apply, smul_eq_mul] using
            triGeodCurvOfCurv_lt_one hk₀ hlt1 hk₁ hk₂
        rw [hL_eq]
        have h1_sub : 1 / 4 ≤ 1 - k₀ ^ 2 := by nlinarith [hk₀, hlt_half]
        have hsqrt_lb : 1 / 2 ≤ Real.sqrt (1 - k₀ ^ 2) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Real.sqrt_le_sqrt (by norm_num; linarith)
        have hpref_le : 2 * k₀ / Real.sqrt (1 - k₀ ^ 2) ≤ 4 * k₀ := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [hk₀, hsqrt_lb]
        have harg_le : Real.sqrt ((1 - k₀ ^ 2) / ((k₀ + k₁) * (k₀ + k₂))) ≤ k₀⁻¹ := by
          have hsq_le : (1 - k₀ ^ 2) / ((k₀ + k₁) * (k₀ + k₂)) ≤ (k₀⁻¹) ^ 2 := by
            have hden : k₀ ^ 2 ≤ (k₀ + k₁) * (k₀ + k₂) := by nlinarith [hk₁, hk₂]
            calc (1 - k₀ ^ 2) / ((k₀ + k₁) * (k₀ + k₂))
                ≤ 1 / k₀ ^ 2 := div_le_div₀ (by norm_num) (by nlinarith)
                  (sq_pos_of_pos hk₀) hden
              _ = (k₀⁻¹) ^ 2 := by rw [one_div, inv_pow]
          calc Real.sqrt ((1 - k₀ ^ 2) / ((k₀ + k₁) * (k₀ + k₂)))
              ≤ Real.sqrt ((k₀⁻¹) ^ 2) := Real.sqrt_le_sqrt hsq_le
            _ = k₀⁻¹ := Real.sqrt_sq (inv_pos.mpr hk₀).le
        have harsinh_le : Real.arsinh (Real.sqrt ((1 - k₀ ^ 2) / ((k₀ + k₁) * (k₀ + k₂)))) ≤
            Real.log 4 + (-v i) * t := by
          have hmono := Real.arsinh_le_arsinh.mpr harg_le
          have h2 : Real.arsinh k₀⁻¹ ≤ Real.log (2 * k₀⁻¹ + 2) :=
            arsinh_le_log_two_mul_add_two (inv_pos.mpr hk₀).le
          have h3 : Real.log (2 * k₀⁻¹ + 2) ≤ Real.log (4 * k₀⁻¹) := by
            apply Real.log_le_log (by positivity)
            have hk0_inv : 2 < k₀⁻¹ := by
              rw [lt_inv_comm₀ zero_lt_two hk₀]
              linarith
            linarith
          have h4 : Real.log (4 * k₀⁻¹) = Real.log 4 + (-v i) * t := by
            rw [Real.log_mul (by norm_num) (inv_pos.mpr hk₀).ne', Real.log_inv]
            simp only [k₀, Real.log_exp]
            ring
          linarith
        have harsinh_nonneg : 0 ≤
            Real.arsinh (Real.sqrt ((1 - k₀ ^ 2) / ((k₀ + k₁) * (k₀ + k₂)))) :=
          Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _)
        exact mul_le_mul hpref_le harsinh_le harsinh_nonneg (by positivity)
      have h_rhs : Tendsto (fun t : ℝ ↦ 4 * Real.exp (t * v i) * (Real.log 4 + (-v i) * t))
          atTop (𝓝 0) := by
        have hc : 0 < -v i := neg_pos.mpr hneg
        have ht1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop hc)
        have h_t_exp : Tendsto (fun t : ℝ ↦ t * Real.exp (t * v i)) atTop (𝓝 0) := by
          have h_eq : (fun t : ℝ ↦ t * Real.exp (t * v i)) =
              fun t ↦ (-v i)⁻¹ * (((-v i) * t) ^ 1 * Real.exp (-((-v i) * t))) := by
            ext t
            have hne : -v i ≠ 0 := hc.ne'
            have hneg_t : -((-v i) * t) = t * v i := by ring
            rw [hneg_t, pow_one]
            calc t * Real.exp (t * v i)
                = 1 * t * Real.exp (t * v i) := by ring
              _ = ((-v i)⁻¹ * (-v i)) * t * Real.exp (t * v i) := by rw [inv_mul_cancel₀ hne]
              _ = (-v i)⁻¹ * (-v i * t * Real.exp (t * v i)) := by ring
          rw [h_eq]
          simpa using ht1.const_mul (-v i)⁻¹
        have h_exp : Tendsto (fun t : ℝ ↦ Real.exp (t * v i)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)
        have h_comb : (fun t : ℝ ↦ 4 * Real.exp (t * v i) * (Real.log 4 + (-v i) * t)) =
            fun t ↦ (4 * Real.log 4) * Real.exp (t * v i) +
              (4 * (-v i)) * (t * Real.exp (t * v i)) := by
          ext t; ring
        rw [h_comb]
        simpa using (h_exp.const_mul (4 * Real.log 4)).add (h_t_exp.const_mul (4 * (-v i)))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs
        (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
    simpa using h_tend.const_mul (v i)

private lemma tendsto_triGeodCurv_ray_lt_max {v : Fin 3 → ℝ} {M : ℝ}
    (hM_ex : ∃ j, v j = M) {i : Fin 3} (hvi : v i < M) :
    Tendsto (fun t : ℝ ↦ triGeodCurv (t • v) i) atTop (𝓝 0) := by
  rcases hM_ex with ⟨j₀, hj₀⟩
  have hij : i ≠ j₀ := fun h ↦ by subst h; linarith
  have hev : ∀ᶠ t : ℝ in atTop,
      0 ≤ triGeodCurv (t • v) i ∧
        triGeodCurv (t • v) i ≤ 2 * Real.exp (t * (v i - M) / 2) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
    refine ⟨(triGeodCurv_pos _ _).le, ?_⟩
    let k_i := Real.exp (t * v i)
    let k_n := Real.exp (t * v (DiscreteConformal.triNext i))
    let k_p := Real.exp (t * v (DiscreteConformal.triPrev i))
    have hj_or : j₀ = DiscreteConformal.triNext i ∨ j₀ = DiscreteConformal.triPrev i := by
      revert hij; fin_cases i <;> fin_cases j₀ <;> decide
    have hsum_ge : Real.exp (t * M) ≤ k_n + k_p := by
      rcases hj_or with rfl | rfl
      · exact le_add_of_le_of_nonneg (le_of_eq (by dsimp only [k_n]; rw [hj₀]))
          (Real.exp_pos _).le
      · exact le_add_of_nonneg_of_le (Real.exp_pos _).le
          (le_of_eq (by dsimp only [k_p]; rw [hj₀]))
    have hpoly_lb : ∀ s ∈ Icc (0 : ℝ) 1,
        Real.exp (t * (v i + M)) ≤ triPoly k_i k_n k_p s := by
      intro s hs
      rw [triPoly_eq]
      have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hnonneg : 0 ≤ (1 - s ^ 2) * k_i ^ 2 + k_n * k_p + s ^ 2 := by positivity
      have hprod : Real.exp (t * (v i + M)) ≤ k_i * (k_n + k_p) := by
        calc Real.exp (t * (v i + M)) = Real.exp (t * v i) * Real.exp (t * M) := by
              rw [mul_add, Real.exp_add]
          _ ≤ k_i * (k_n + k_p) := mul_le_mul_of_nonneg_left hsum_ge (Real.exp_pos _).le
      linarith
    have h_int_ub : ∀ s ∈ Icc (0 : ℝ) 1,
        triIntegrand i (t • v) s ≤ 2 * Real.exp (t * (v i - M) / 2) := by
      intro s hs
      have hk_eq : (t • v) i = t * v i := by simp
      have hn_eq : (t • v) (DiscreteConformal.triNext i) =
          t * v (DiscreteConformal.triNext i) := by simp
      have hp_eq : (t • v) (DiscreteConformal.triPrev i) =
          t * v (DiscreteConformal.triPrev i) := by simp
      change 2 * Real.exp ((t • v) i) /
          Real.sqrt (triPoly (Real.exp ((t • v) i))
            (Real.exp ((t • v) (DiscreteConformal.triNext i)))
            (Real.exp ((t • v) (DiscreteConformal.triPrev i))) s) ≤ _
      rw [hk_eq, hn_eq, hp_eq]
      have hsqrt_lb : Real.exp (t * (v i + M) / 2) ≤ Real.sqrt (triPoly k_i k_n k_p s) := by
        have hsq : Real.exp (t * (v i + M) / 2) ^ 2 = Real.exp (t * (v i + M)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [← Real.sqrt_sq (Real.exp_pos _).le, hsq]
        exact Real.sqrt_le_sqrt (hpoly_lb s hs)
      have hdiv_eq : 2 * k_i / Real.exp (t * (v i + M) / 2) =
          2 * Real.exp (t * (v i - M) / 2) := by
        dsimp only [k_i]
        rw [mul_div_assoc, ← Real.exp_sub]
        congr 2; ring
      calc 2 * k_i / Real.sqrt (triPoly k_i k_n k_p s)
          ≤ 2 * k_i / Real.exp (t * (v i + M) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hsqrt_lb
        _ = 2 * Real.exp (t * (v i - M) / 2) := hdiv_eq
    have hint : IntervalIntegrable (triIntegrand i (t • v)) volume 0 1 := by
      have hpoly : Continuous (fun s ↦ triPoly k_i k_n k_p s) := by
        simp_rw [triPoly_eq]; fun_prop
      have hcont : ContinuousOn (triIntegrand i (t • v)) (Icc 0 1) := by
        refine continuousOn_const.div hpoly.continuousOn.sqrt fun s hs ↦ ?_
        exact (Real.sqrt_pos.mpr (triPoly_pos (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
          hs)).ne'
      exact hcont.intervalIntegrable_of_Icc zero_le_one
    rw [triGeodCurv_eq_integral]
    calc ∫ s in (0 : ℝ)..1, triIntegrand i (t • v) s
        ≤ ∫ _ in (0 : ℝ)..1, (2 * Real.exp (t * (v i - M) / 2) : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const h_int_ub
      _ = 2 * Real.exp (t * (v i - M) / 2) := by simp
  have hneg : (v i - M) / 2 < 0 := by linarith
  have h_rhs : Tendsto (fun t : ℝ ↦ 2 * Real.exp (t * (v i - M) / 2)) atTop (𝓝 0) := by
    have h_eq : (fun t : ℝ ↦ 2 * Real.exp (t * (v i - M) / 2)) =
        fun t ↦ 2 * Real.exp (t * ((v i - M) / 2)) := by
      ext t; congr 2; ring
    rw [h_eq]
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)).const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

private lemma tendsto_triGeodCurv_ray_max {v : Fin 3 → ℝ} {M : ℝ} (hM_pos : 0 < M)
    (hM_le : ∀ i, v i ≤ M) {i : Fin 3} (hvi : v i = M) :
    Tendsto (fun t : ℝ ↦ triGeodCurv (t • v) i) atTop
      (𝓝 (Real.pi / (Finset.univ.filter (fun j : Fin 3 ↦ v j = M)).card)) := by
  let S := Finset.univ.filter (fun j : Fin 3 ↦ v j = M)
  have h_ratio : ∀ j : Fin 3,
      Tendsto (fun t : ℝ ↦ Real.exp (t * (v j - M))) atTop
        (𝓝 (if v j = M then (1 : ℝ) else 0)) := by
    intro j
    by_cases hj : v j = M
    · simp [hj]
    · have hneg : v j - M < 0 := sub_neg.mpr (lt_of_le_of_ne (hM_le j) hj)
      simp only [hj, ↓reduceIte]
      exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)
  have hev : ∀ᶠ t : ℝ in atTop,
      triGeodCurv (t • v) i =
        2 * Real.exp (t * M) / Real.sqrt (Real.exp (t * M) ^ 2 - 1) *
          Real.arcsin (Real.sqrt ((Real.exp (t * M) ^ 2 - 1) /
            ((Real.exp (t * M) + Real.exp (t * v (DiscreteConformal.triNext i))) *
              (Real.exp (t * M) + Real.exp (t * v (DiscreteConformal.triPrev i)))))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have htm : 0 < t * M := mul_pos ht hM_pos
    have hk_gt : 1 < Real.exp (t * M) := Real.one_lt_exp_iff.mpr htm
    simpa [triGeodCurv_def, Pi.smul_apply, smul_eq_mul, hvi] using
      triGeodCurvOfCurv_gt_one hk_gt (Real.exp_pos _) (Real.exp_pos _)
  rw [tendsto_congr' hev]
  have h_inv_sq : Tendsto (fun t : ℝ ↦ (Real.exp (t * M) ^ 2)⁻¹) atTop (𝓝 0) :=
    Tendsto.inv_tendsto_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hM_pos)))
  have h_one_sub : Tendsto (fun t : ℝ ↦ 1 - (Real.exp (t * M) ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h_inv_sq
  have h_pref : Tendsto (fun t : ℝ ↦ 2 / Real.sqrt (1 - (Real.exp (t * M) ^ 2)⁻¹)) atTop (𝓝 2) := by
    have hsqrt := h_one_sub.sqrt
    rw [Real.sqrt_one] at hsqrt
    have hdiv : Tendsto (fun t : ℝ ↦ (2 : ℝ) / Real.sqrt (1 - (Real.exp (t * M) ^ 2)⁻¹))
        atTop (𝓝 (2 / 1)) :=
      tendsto_const_nhds.div hsqrt one_ne_zero
    simpa only [div_one] using hdiv
  have h_pref_eq : ∀ᶠ t : ℝ in atTop,
      2 * Real.exp (t * M) / Real.sqrt (Real.exp (t * M) ^ 2 - 1) =
        2 / Real.sqrt (1 - (Real.exp (t * M) ^ 2)⁻¹) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    have he_pos : 0 < Real.exp (t * M) := Real.exp_pos _
    have hsub : Real.exp (t * M) ^ 2 - 1 =
        Real.exp (t * M) ^ 2 * (1 - (Real.exp (t * M) ^ 2)⁻¹) := by field_simp
    rw [hsub, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq he_pos.le]
    field_simp
  have h_pref' : Tendsto
      (fun t : ℝ ↦ 2 * Real.exp (t * M) / Real.sqrt (Real.exp (t * M) ^ 2 - 1)) atTop (𝓝 2) :=
    h_pref.congr' (EventuallyEq.symm h_pref_eq)
  let c₁ : ℝ := if v (DiscreteConformal.triNext i) = M then 2 else 1
  let c₂ : ℝ := if v (DiscreteConformal.triPrev i) = M then 2 else 1
  have hc₁ : c₁ ≠ 0 := by dsimp [c₁]; split_ifs <;> norm_num
  have hc₂ : c₂ ≠ 0 := by dsimp [c₂]; split_ifs <;> norm_num
  have hc_prod : c₁ * c₂ ≠ 0 := mul_ne_zero hc₁ hc₂
  have h_den1 : Tendsto
      (fun t : ℝ ↦ 1 + Real.exp (t * (v (DiscreteConformal.triNext i) - M))) atTop (𝓝 c₁) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (h_ratio (DiscreteConformal.triNext i))
    dsimp [c₁]
    split_ifs with h
    · have h1' : Tendsto (fun t : ℝ ↦ 1 + Real.exp (t * (v (DiscreteConformal.triNext i) - M)))
          atTop (𝓝 (1 + 1)) := by
        simpa only [h, ↓reduceIte] using h1
      rwa [show (1 + 1 : ℝ) = 2 by norm_num] at h1'
    · simpa only [h, ↓reduceIte, add_zero] using h1
  have h_den2 : Tendsto
      (fun t : ℝ ↦ 1 + Real.exp (t * (v (DiscreteConformal.triPrev i) - M))) atTop (𝓝 c₂) := by
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).add (h_ratio (DiscreteConformal.triPrev i))
    dsimp [c₂]
    split_ifs with h
    · have h2' : Tendsto (fun t : ℝ ↦ 1 + Real.exp (t * (v (DiscreteConformal.triPrev i) - M)))
          atTop (𝓝 (1 + 1)) := by
        simpa only [h, ↓reduceIte] using h2
      rwa [show (1 + 1 : ℝ) = 2 by norm_num] at h2'
    · simpa only [h, ↓reduceIte, add_zero] using h2
  have h_arg : Tendsto (fun t : ℝ ↦
      (Real.exp (t * M) ^ 2 - 1) /
        ((Real.exp (t * M) + Real.exp (t * v (DiscreteConformal.triNext i))) *
          (Real.exp (t * M) + Real.exp (t * v (DiscreteConformal.triPrev i)))))
      atTop (𝓝 (1 / (c₁ * c₂))) := by
    have h_eq : ∀ᶠ t : ℝ in atTop,
        (Real.exp (t * M) ^ 2 - 1) /
          ((Real.exp (t * M) + Real.exp (t * v (DiscreteConformal.triNext i))) *
            (Real.exp (t * M) + Real.exp (t * v (DiscreteConformal.triPrev i)))) =
          (1 - (Real.exp (t * M) ^ 2)⁻¹) /
            ((1 + Real.exp (t * (v (DiscreteConformal.triNext i) - M))) *
              (1 + Real.exp (t * (v (DiscreteConformal.triPrev i) - M)))) := by
      filter_upwards with t
      have he_ne : Real.exp (t * M) ≠ 0 := (Real.exp_pos _).ne'
      have hexp1 : Real.exp (t * (v (DiscreteConformal.triNext i) - M)) =
          Real.exp (t * v (DiscreteConformal.triNext i)) / Real.exp (t * M) := by
        rw [mul_sub, Real.exp_sub]
      have hexp2 : Real.exp (t * (v (DiscreteConformal.triPrev i) - M)) =
          Real.exp (t * v (DiscreteConformal.triPrev i)) / Real.exp (t * M) := by
        rw [mul_sub, Real.exp_sub]
      rw [hexp1, hexp2]
      field_simp
    rw [tendsto_congr' h_eq]
    exact h_one_sub.div (h_den1.mul h_den2) hc_prod
  have h_asin : Tendsto (fun t : ℝ ↦
      Real.arcsin (Real.sqrt ((Real.exp (t * M) ^ 2 - 1) /
        ((Real.exp (t * M) + Real.exp (t * v (DiscreteConformal.triNext i))) *
          (Real.exp (t * M) + Real.exp (t * v (DiscreteConformal.triPrev i)))))))
      atTop (𝓝 (Real.arcsin (Real.sqrt (1 / (c₁ * c₂))))) :=
    (Real.continuous_arcsin.tendsto _).comp h_arg.sqrt
  have h_mul := h_pref'.mul h_asin
  have h_card : 2 * Real.arcsin (Real.sqrt (1 / (c₁ * c₂))) = Real.pi / S.card := by
    have hcard_cases : S = {i} ∨ (∃ j, j ≠ i ∧ S = {i, j}) ∨ S = Finset.univ := by
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩
      let j := DiscreteConformal.triNext i
      let m := DiscreteConformal.triPrev i
      have hji : j ≠ i := DiscreteConformal.triNext_ne_self i
      have hmi : m ≠ i := DiscreteConformal.triPrev_ne_self i
      have huniv : ∀ x : Fin 3, x = i ∨ x = j ∨ x = m := fun x ↦ by
        revert x; fin_cases i <;> decide
      by_cases hj : j ∈ S <;> by_cases hm : m ∈ S
      · right; right
        ext x; simp only [Finset.mem_univ, iff_true]
        rcases huniv x with rfl | rfl | rfl <;> assumption
      · right; left
        refine ⟨j, hji, ?_⟩
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          rcases huniv x with rfl | rfl | rfl
          · left; rfl
          · right; rfl
          · exact absurd hx hm
        · rintro (rfl | rfl) <;> assumption
      · right; left
        refine ⟨m, hmi, ?_⟩
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          rcases huniv x with rfl | rfl | rfl
          · left; rfl
          · exact absurd hx hj
          · right; rfl
        · rintro (rfl | rfl) <;> assumption
      · left
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          rcases huniv x with rfl | rfl | rfl
          · rfl
          · exact absurd hx hj
          · exact absurd hx hm
        · rintro rfl; exact hiS
    have hasin_inv_sqrt2 : Real.arcsin (Real.sqrt (1 / 2 : ℝ)) = Real.pi / 4 := by
      have hsq : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
        have h2sq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 / 2), h2sq, Real.sqrt_div (by norm_num),
          Real.sqrt_one]
      rw [hsq, ← Real.sin_pi_div_four, Real.arcsin_sin] <;> linarith [Real.pi_pos]
    rcases hcard_cases with hS1 | ⟨j, hji, hS2⟩ | hS3
    · have hn : v (DiscreteConformal.triNext i) ≠ M := fun h ↦ by
        have hmem : DiscreteConformal.triNext i ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hS1, Finset.mem_singleton] at hmem
        exact DiscreteConformal.triNext_ne_self i hmem
      have hp : v (DiscreteConformal.triPrev i) ≠ M := fun h ↦ by
        have hmem : DiscreteConformal.triPrev i ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hS1, Finset.mem_singleton] at hmem
        exact DiscreteConformal.triPrev_ne_self i hmem
      have hcard1 : S.card = 1 := by rw [hS1]; simp
      simp only [c₁, c₂, hn, hp, ↓reduceIte, mul_one, div_one, Real.sqrt_one, Real.arcsin_one,
        hcard1, Nat.cast_one]
      ring
    · have hj_or : j = DiscreteConformal.triNext i ∨ j = DiscreteConformal.triPrev i := by
        revert hji; fin_cases i <;> fin_cases j <;> decide
      have hjS : j ∈ S := by rw [hS2]; simp
      have hj_eq : v j = M := (Finset.mem_filter.mp hjS).2
      have hcard2 : S.card = 2 := by rw [hS2, Finset.card_pair hji.symm]
      rcases hj_or with rfl | rfl
      · have hp : v (DiscreteConformal.triPrev i) ≠ M := fun h ↦ by
          have hmem : DiscreteConformal.triPrev i ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [hS2, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · exact DiscreteConformal.triPrev_ne_self i h1
          · exact (DiscreteConformal.triNext_ne_triPrev i).symm h2
        simp only [c₁, c₂, hj_eq, hp, ↓reduceIte, mul_one, one_div]
        rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, hasin_inv_sqrt2, hcard2]
        norm_num; ring
      · have hn : v (DiscreteConformal.triNext i) ≠ M := fun h ↦ by
          have hmem : DiscreteConformal.triNext i ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [hS2, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · exact DiscreteConformal.triNext_ne_self i h1
          · exact DiscreteConformal.triNext_ne_triPrev i h2
        simp only [c₁, c₂, hn, hj_eq, ↓reduceIte, one_mul, one_div]
        rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, hasin_inv_sqrt2, hcard2]
        norm_num; ring
    · have hnS : DiscreteConformal.triNext i ∈ S := by rw [hS3]; exact Finset.mem_univ _
      have hpS : DiscreteConformal.triPrev i ∈ S := by rw [hS3]; exact Finset.mem_univ _
      have hn : v (DiscreteConformal.triNext i) = M := (Finset.mem_filter.mp hnS).2
      have hp : v (DiscreteConformal.triPrev i) = M := (Finset.mem_filter.mp hpS).2
      have hcard3 : S.card = 3 := by rw [hS3]; simp
      have h14 : Real.sqrt (1 / (2 * 2 : ℝ)) = 1 / 2 := by
        have h : (1 / (2 * 2 : ℝ)) = (1 / 2) ^ 2 := by norm_num
        rw [h, Real.sqrt_sq (by norm_num)]
      have hasin_half : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
        rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
      simp only [c₁, c₂, hn, hp, ↓reduceIte, h14, hasin_half, hcard3, Nat.cast_ofNat]
      ring
  rwa [h_card] at h_mul

/-- **Ray asymptotics of $L^{jk}(t v)$:** for any vector $v \in \mathbb{R}^3$,
$\lim_{t \to +\infty} \sum_{i=0}^2 v_i L_i^{jk}(t v) = \pi \max_i \max(v_i, 0)$. -/
theorem tendsto_sum_mul_triGeodCurv_ray (v : Fin 3 → ℝ) :
    Tendsto (fun t : ℝ ↦ ∑ i : Fin 3, v i * triGeodCurv (t • v) i) atTop
      (𝓝 (Real.pi * Finset.sup' Finset.univ Finset.univ_nonempty
        (fun i : Fin 3 ↦ max (v i) 0))) := by
  let M : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty (fun i : Fin 3 ↦ max (v i) 0)
  change Tendsto (fun t : ℝ ↦ ∑ i : Fin 3, v i * triGeodCurv (t • v) i) atTop (𝓝 (Real.pi * M))
  have hM_nonneg : 0 ≤ M :=
    le_trans (le_max_right _ _)
      (Finset.le_sup' (fun i : Fin 3 ↦ max (v i) 0) (Finset.mem_univ 0))
  by_cases hM_zero : M = 0
  · have hv_le : ∀ i : Fin 3, v i ≤ 0 := fun i ↦ by
      have hi : max (v i) 0 ≤ M :=
        Finset.le_sup' (fun j : Fin 3 ↦ max (v j) 0) (Finset.mem_univ i)
      linarith [le_max_left (v i) 0]
    rw [hM_zero, mul_zero]
    have hsum : (fun t : ℝ ↦ ∑ i : Fin 3, v i * triGeodCurv (t • v) i) =
        fun t : ℝ ↦ v 0 * triGeodCurv (t • v) 0 + v 1 * triGeodCurv (t • v) 1 +
          v 2 * triGeodCurv (t • v) 2 := funext fun t ↦ Fin.sum_univ_three _
    rw [hsum]
    simpa using ((tendsto_mul_triGeodCurv_ray_nonpos v (hv_le 0)).add
      (tendsto_mul_triGeodCurv_ray_nonpos v (hv_le 1))).add
      (tendsto_mul_triGeodCurv_ray_nonpos v (hv_le 2))
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM_zero)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin 3 ↦ max (v i) 0)
    have hv_i₀ : v i₀ = M := by
      have hmax : max (v i₀) 0 = M := hi₀.symm
      have hlt0 : 0 < max (v i₀) 0 := hmax ▸ hM_pos
      have hpos : 0 < v i₀ := by
        rcases le_or_gt (v i₀) 0 with hle | hgt
        · rw [max_eq_right hle] at hlt0; exact absurd hlt0 (lt_irrefl 0)
        · exact hgt
      rwa [max_eq_left hpos.le] at hmax
    have hM_le : ∀ i : Fin 3, v i ≤ M := fun i ↦
      le_trans (le_max_left _ _)
        (Finset.le_sup' (fun j : Fin 3 ↦ max (v j) 0) (Finset.mem_univ i))
    let S := Finset.univ.filter (fun i : Fin 3 ↦ v i = M)
    have h_term : ∀ i : Fin 3,
        Tendsto (fun t : ℝ ↦ v i * triGeodCurv (t • v) i) atTop
          (𝓝 (if v i = M then Real.pi * M / S.card else 0)) := by
      intro i
      by_cases hi : v i = M
      · simp only [hi, ↓reduceIte]
        have hlim := (tendsto_triGeodCurv_ray_max hM_pos hM_le hi).const_mul M
        have heq : M * (Real.pi / S.card) = Real.pi * M / S.card := by ring
        rwa [heq] at hlim
      · simp only [hi, ↓reduceIte]
        have hlt : v i < M := lt_of_le_of_ne (hM_le i) hi
        have hlim := (tendsto_triGeodCurv_ray_lt_max ⟨i₀, hv_i₀⟩ hlt).const_mul (v i)
        simpa using hlim
    have hS_pos : (S.card : ℝ) ≠ 0 := by
      have hiS : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hv_i₀⟩
      exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i₀, hiS⟩).ne'
    have h_sum_lim :
        (∑ i : Fin 3, if v i = M then Real.pi * M / S.card else 0) = Real.pi * M := by
      rw [← Finset.sum_filter (p := fun i ↦ v i = M)]
      simp only [Finset.sum_const, nsmul_eq_mul]
      change (S.card : ℝ) * (Real.pi * M / S.card) = Real.pi * M
      field_simp
    rw [← h_sum_lim, Fin.sum_univ_three]
    simp_rw [Fin.sum_univ_three]
    exact ((h_term 0).add (h_term 1)).add (h_term 2)

/-! ### Single-triangle variational potential `triPotential` -/

/-- Single-triangle variational potential $\Phi_\triangle(K) = \int_0^1 \sum_{i=0}^2 K_i \,
L_i^{jk}(\tau K) \, d\tau$, whose gradient at $K$ is $L^{jk}(K)$. -/
noncomputable def triPotential (K : Fin 3 → ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, ∑ i : Fin 3, K i * triGeodCurv (τ • K) i

/-- Definitional unfolding of `triPotential`. -/
lemma triPotential_def (K : Fin 3 → ℝ) :
    triPotential K = ∫ τ in (0 : ℝ)..1, ∑ i : Fin 3, K i * triGeodCurv (τ • K) i := rfl

/-- Normalization `triPotential 0 = 0`. -/
@[simp]
theorem triPotential_zero : triPotential 0 = 0 := by
  simp [triPotential_def]

/-- Permutation invariance of `triPotential`. -/
@[simp, grind =]
theorem triPotential_perm (σ : Equiv.Perm (Fin 3)) (K : Fin 3 → ℝ) :
    triPotential (K ∘ σ) = triPotential K := by
  simp only [triPotential_def]
  congr 1; ext τ
  have hsmul : τ • (K ∘ σ) = (τ • K) ∘ σ := by ext m; simp
  simp only [hsmul, Function.comp_apply, triGeodCurv_perm]
  exact Equiv.sum_comp σ (fun i ↦ K i * triGeodCurv (τ • K) i)

private lemma contDiff_triPotential_integrand :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin 3 → ℝ) × ℝ ↦ ∑ i : Fin 3, p.1 i * triGeodCurv (p.2 • p.1) i) := by
  refine ContDiff.sum fun i _ ↦ ?_
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 3 → ℝ) × ℝ ↦ triGeodCurv (p.2 • p.1) i) :=
    (contDiff_triGeodCurv i).comp (contDiff_snd.smul contDiff_fst)
  exact h1.mul h2

/-- Smoothness ($C^\infty$) of `triPotential` on $\mathbb{R}^3$. -/
theorem contDiff_triPotential : ContDiff ℝ (⊤ : ℕ∞) triPotential :=
  ContDiff.parametric_intervalIntegral contDiff_triPotential_integrand

private lemma hasFDerivAt_triPotential_slice (K : Fin 3 → ℝ) (τ : ℝ) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, x i * triGeodCurv (τ • x) i)
      (∑ j : Fin 3,
        (triGeodCurv (τ • K) j + τ * ∑ i : Fin 3, K i * triPartialGeodCurv (τ • K) i j) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) K := by
  let proj : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hterm : ∀ i : Fin 3,
      HasFDerivAt (fun x : Fin 3 → ℝ ↦ x i * triGeodCurv (τ • x) i)
        (triGeodCurv (τ • K) i • proj i +
          K i • ((∑ j : Fin 3, triPartialGeodCurv (τ • K) i j • proj j).comp
            (τ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)))) K := by
    intro i
    have hx_i : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x i) (proj i) K := (proj i).hasFDerivAt
    have hsmul : HasFDerivAt (fun x : Fin 3 → ℝ ↦ τ • x)
        (τ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) K :=
      (hasFDerivAt_id K).const_smul τ
    have hL : HasFDerivAt (fun x : Fin 3 → ℝ ↦ triGeodCurv (τ • x) i)
        ((∑ j : Fin 3, triPartialGeodCurv (τ • K) i j • proj j).comp
          (τ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))) K :=
      (hasFDerivAt_triGeodCurv (τ • K) i).comp K hsmul
    have hmul := hx_i.mul hL
    change HasFDerivAt (fun x ↦ x i * triGeodCurv (τ • x) i) _ K at hmul
    rwa [add_comm] at hmul
  have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
    (A := fun i (x : Fin 3 → ℝ) ↦ x i * triGeodCurv (τ • x) i)
    (A' := fun i ↦ triGeodCurv (τ • K) i • proj i +
      K i • ((∑ j : Fin 3, triPartialGeodCurv (τ • K) i j • proj j).comp
        (τ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)))) fun i _ ↦ hterm i
  have hsum_fn : (∑ i : Fin 3, fun x : Fin 3 → ℝ ↦ x i * triGeodCurv (τ • x) i) =
      fun x ↦ ∑ i : Fin 3, x i * triGeodCurv (τ • x) i := by
    ext x; simp
  rw [hsum_fn] at hsum
  have hclm_eq :
      (∑ i : Fin 3,
        (triGeodCurv (τ • K) i • proj i +
          K i • ((∑ j : Fin 3, triPartialGeodCurv (τ • K) i j • proj j).comp
            (τ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))))) =
      ∑ j : Fin 3,
        (triGeodCurv (τ • K) j + τ * ∑ i : Fin 3, K i * triPartialGeodCurv (τ • K) i j) •
          proj j := by
    ext v
    simp only [Fin.sum_univ_three, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
      proj]
    ring
  rwa [hclm_eq] at hsum

private lemma hasDerivAt_tau_mul_triGeodCurv (K : Fin 3 → ℝ) (j : Fin 3) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * triGeodCurv (t • K) j)
      (triGeodCurv (τ • K) j + τ * ∑ i : Fin 3, K i * triPartialGeodCurv (τ • K) j i) τ := by
  let proj : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hline : HasDerivAt (fun t : ℝ ↦ t • K) K τ := by
    simpa using (hasDerivAt_id τ).smul_const K
  have hL : HasDerivAt (fun t : ℝ ↦ triGeodCurv (t • K) j)
      ((∑ i : Fin 3, triPartialGeodCurv (τ • K) j i • proj i) K) τ := by
    have hfd := hasFDerivAt_triGeodCurv (τ • K) j
    exact hfd.comp_hasDerivAt τ hline
  have hL' : HasDerivAt (fun t : ℝ ↦ triGeodCurv (t • K) j)
      (∑ i : Fin 3, K i * triPartialGeodCurv (τ • K) j i) τ := by
    convert hL using 1
    simp [proj, ContinuousLinearMap.proj_apply, mul_comm]
  have hmul := (hasDerivAt_id τ).mul hL'
  change HasDerivAt (fun t : ℝ ↦ t * triGeodCurv (t • K) j) _ τ at hmul
  convert hmul using 1
  simp only [id_eq]; ring

private lemma continuous_triPartialGeodCurv_ray (K : Fin 3 → ℝ) (i j : Fin 3) :
    Continuous (fun τ : ℝ ↦ triPartialGeodCurv (τ • K) i j) := by
  have hfd : Continuous (fun x : Fin 3 → ℝ ↦ fderiv ℝ (fun K' ↦ triGeodCurv K' i) x) :=
    (contDiff_triGeodCurv i).continuous_fderiv (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.comp hfd).comp
    (continuous_id.smul continuous_const)

/-- Exact gradient formula $\nabla \Phi_\triangle(K) = L^{jk}(K)$: by Poincaré's lemma using
symmetry $\frac{\partial L_i^{jk}}{\partial K_j} = \frac{\partial L_j^{ik}}{\partial K_i}$,
$\mathrm{HasFDerivAt}\ \mathrm{triPotential}\ (\sum_{i=0}^2 L_i^{jk}(K)\, \mathrm{proj}_i)\ K$. -/
theorem hasFDerivAt_triPotential (K : Fin 3 → ℝ) :
    HasFDerivAt triPotential
      (∑ i : Fin 3, triGeodCurv K i • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 3 ↦ ℝ) i) K := by
  let proj : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  let g : (Fin 3 → ℝ) → ℝ → ℝ := fun x τ ↦ ∑ i : Fin 3, x i * triGeodCurv (τ • x) i
  have hg_diff : ContDiffOn ℝ 1 g.uncurry (univ ×ˢ [[(0 : ℝ), 1]]) :=
    (contDiff_triPotential_integrand.of_le (by simp)).contDiffOn
  have hF := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    Filter.univ_mem hg_diff (x₀ := K)
  let c : ℝ → Fin 3 → ℝ := fun τ j ↦
    triGeodCurv (τ • K) j + τ * ∑ i : Fin 3, K i * triPartialGeodCurv (τ • K) i j
  have h_deriv_g : ∀ τ : ℝ, fderiv ℝ (fun x ↦ g x τ) K = ∑ j : Fin 3, c τ j • proj j :=
    fun τ ↦ (hasFDerivAt_triPotential_slice K τ).fderiv
  have hcont_c : ∀ j : Fin 3, Continuous (fun τ : ℝ ↦ c τ j) := fun j ↦ by
    have hsum_c : Continuous (fun τ : ℝ ↦ ∑ i : Fin 3, K i * triPartialGeodCurv (τ • K) i j) := by
      simp_rw [Fin.sum_univ_three]
      exact ((continuous_const.mul (continuous_triPartialGeodCurv_ray K 0 j)).add
        (continuous_const.mul (continuous_triPartialGeodCurv_ray K 1 j))).add
        (continuous_const.mul (continuous_triPartialGeodCurv_ray K 2 j))
    exact ((contDiff_triGeodCurv j).continuous.comp (continuous_id.smul continuous_const)).add
      (continuous_id.mul hsum_c)
  have hcont_fd : ContinuousOn (fun τ ↦ fderiv ℝ (fun x ↦ g x τ) K) [[(0 : ℝ), 1]] := by
    have h_eq : (fun τ ↦ fderiv ℝ (fun x ↦ g x τ) K) = fun τ ↦ ∑ j : Fin 3, c τ j • proj j :=
      funext h_deriv_g
    rw [h_eq]
    simp_rw [Fin.sum_univ_three]
    exact ((((hcont_c 0).smul continuous_const).add ((hcont_c 1).smul continuous_const)).add
      ((hcont_c 2).smul continuous_const)).continuousOn
  have h_fderiv_eq : (∫ τ in (0 : ℝ)..1, fderiv ℝ (fun x ↦ g x τ) K) =
      ∑ j : Fin 3, triGeodCurv K j • proj j := by
    ext v
    let eval_v : ((Fin 3 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    change eval_v (∫ τ in (0 : ℝ)..1, fderiv ℝ (fun x ↦ g x τ) K) =
      (∑ j : Fin 3, triGeodCurv K j • proj j) v
    rw [← eval_v.intervalIntegral_comp_comm hcont_fd.intervalIntegrable]
    have h_eval_fn : (fun τ ↦ eval_v (fderiv ℝ (fun x ↦ g x τ) K)) =
        fun τ ↦ ∑ j : Fin 3, c τ j * proj j v := by
      ext τ
      rw [h_deriv_g τ]
      simp [eval_v, smul_eq_mul]
    rw [h_eval_fn]
    simp_rw [Fin.sum_univ_three]
    have hcont_j : ∀ j : Fin 3, IntervalIntegrable (fun τ ↦ c τ j * proj j v) volume 0 1 :=
      fun j ↦ ((hcont_c j).mul continuous_const).continuousOn.intervalIntegrable
    rw [intervalIntegral.integral_add ((hcont_j 0).add (hcont_j 1)) (hcont_j 2),
      intervalIntegral.integral_add (hcont_j 0) (hcont_j 1)]
    have h_int_j : ∀ j : Fin 3,
        ∫ τ in (0 : ℝ)..1, c τ j * proj j v = triGeodCurv K j * proj j v := by
      intro j
      rw [intervalIntegral.integral_mul_const]
      have hc_eq : (fun τ : ℝ ↦ c τ j) =
          fun τ ↦ triGeodCurv (τ • K) j + τ * ∑ i : Fin 3, K i * triPartialGeodCurv (τ • K) j i :=
        funext fun τ ↦ by
          dsimp [c]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [triPartialGeodCurv_symm]
      rw [hc_eq]
      have hint_d : IntervalIntegrable (fun τ ↦
          triGeodCurv (τ • K) j + τ * ∑ i : Fin 3, K i * triPartialGeodCurv (τ • K) j i)
          volume 0 1 := by
        rw [← hc_eq]; exact (hcont_c j).continuousOn.intervalIntegrable
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ hasDerivAt_tau_mul_triGeodCurv K j τ) hint_d
      simp only [one_smul, zero_smul, zero_mul, sub_zero, one_mul] at hFTC
      rw [hFTC]
    rw [h_int_j 0, h_int_j 1, h_int_j 2]
    simp [proj]
  have hfn : (fun x ↦ ∫ τ in (0 : ℝ)..1, g x τ) = triPotential := rfl
  rw [hfn, h_fderiv_eq] at hF
  exact hF

/-! ### Positive definiteness of the single-triangle Jacobian and strict convexity -/

/-- Exact sum-of-squares decomposition of the single-triangle Jacobian quadratic form:
$\sum_{i, j} v_i \frac{\partial L_i^{jk}}{\partial K_j} v_j =
\sum_i \left(-\frac{\partial \mathrm{Area}}{\partial K_i}\right) v_i^2 +
\sum_{i < j} \left(-\frac{\partial L_i^{jk}}{\partial K_j}\right) (v_i - v_j)^2$. -/
theorem triJacobian_quadForm_eq (K v : Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, v i * triPartialGeodCurv K i j * v j) =
      (∑ i : Fin 3, (-triPartialArea K i) * v i ^ 2) +
        ((-triPartialGeodCurv K 0 1) * (v 0 - v 1) ^ 2 +
          (-triPartialGeodCurv K 1 2) * (v 1 - v 2) ^ 2 +
          (-triPartialGeodCurv K 2 0) * (v 2 - v 0) ^ 2) := by
  have ha0 := triPartialArea_eq_neg_sum K 0
  have ha1 := triPartialArea_eq_neg_sum K 1
  have ha2 := triPartialArea_eq_neg_sum K 2
  rw [Fin.sum_univ_three] at ha0 ha1 ha2
  have hs01 := triPartialGeodCurv_symm K 1 0
  have hs02 := triPartialGeodCurv_symm K 2 0
  have hs12 := triPartialGeodCurv_symm K 2 1
  simp only [Fin.sum_univ_three]
  rw [ha0, ha1, ha2, hs01, hs02, hs12]
  ring

/-- Positive definiteness of the single-triangle Jacobian $\frac{\partial L^{jk}}{\partial K}$:
for every $K \in \mathbb{R}^3$ and nonzero $v \in \mathbb{R}^3$,
$0 < \sum_{i, j} v_i \frac{\partial L_i^{jk}}{\partial K_j}(K) v_j$. -/
theorem triJacobian_quadForm_pos (K : Fin 3 → ℝ) {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < ∑ i : Fin 3, ∑ j : Fin 3, v i * triPartialGeodCurv K i j * v j := by
  rw [triJacobian_quadForm_eq]
  have h_ex : ∃ i : Fin 3, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  rcases h_ex with ⟨i₀, hi₀⟩
  have hdiag_pos : 0 < ∑ i : Fin 3, (-triPartialArea K i) * v i ^ 2 := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonneg (neg_pos.mpr (triPartialArea_neg K i)).le (sq_nonneg _)
    · exact mul_pos (neg_pos.mpr (triPartialArea_neg K i₀)) (sq_pos_of_ne_zero hi₀)
  have hoff01 : 0 ≤ (-triPartialGeodCurv K 0 1) * (v 0 - v 1) ^ 2 :=
    mul_nonneg (neg_pos.mpr (triPartialGeodCurv_offDiag_neg K (by decide))).le (sq_nonneg _)
  have hoff12 : 0 ≤ (-triPartialGeodCurv K 1 2) * (v 1 - v 2) ^ 2 :=
    mul_nonneg (neg_pos.mpr (triPartialGeodCurv_offDiag_neg K (by decide))).le (sq_nonneg _)
  have hoff20 : 0 ≤ (-triPartialGeodCurv K 2 0) * (v 2 - v 0) ^ 2 :=
    mul_nonneg (neg_pos.mpr (triPartialGeodCurv_offDiag_neg K (by decide))).le (sq_nonneg _)
  linarith

/-- Strict convexity of the single-triangle variational potential `triPotential` on
$\mathbb{R}^3$. -/
theorem strictConvexOn_triPotential : StrictConvexOn ℝ univ triPotential := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  let d : Fin 3 → ℝ := y - x
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hxy.symm
  let φ : ℝ → ℝ := fun t ↦ triPotential (x + t • d)
  let φ' : ℝ → ℝ := fun t ↦ ∑ i : Fin 3, d i * triGeodCurv (x + t • d) i
  let line : ℝ → Fin 3 → ℝ := fun s ↦ x + s • d
  have hline : ∀ t : ℝ, HasDerivAt line d t := fun t ↦ by
    simpa [line] using ((hasDerivAt_id t).smul_const d).const_add x
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hcomp := HasFDerivAt.comp_hasDerivAt (f := line) t
      (hasFDerivAt_triPotential (line t)) (hline t)
    change HasDerivAt φ _ t at hcomp
    refine hcomp.congr_deriv ?_
    simp [φ', line, ContinuousLinearMap.proj_apply, mul_comm]
  have hφ'_deriv : ∀ t : ℝ,
      HasDerivAt φ' (∑ i : Fin 3, ∑ j : Fin 3, d i * triPartialGeodCurv (x + t • d) i j * d j)
        t := by
    intro t
    have hterm : ∀ i : Fin 3,
        HasDerivAt (fun s : ℝ ↦ d i * triGeodCurv (x + s • d) i)
          (∑ j : Fin 3, d i * triPartialGeodCurv (x + t • d) i j * d j) t := by
      intro i
      have hLi := HasFDerivAt.comp_hasDerivAt (f := line) t
        (hasFDerivAt_triGeodCurv (line t) i) (hline t)
      change HasDerivAt (fun s : ℝ ↦ triGeodCurv (x + s • d) i) _ t at hLi
      refine (hLi.const_mul (d i)).congr_deriv ?_
      simp only [line, Finset.mul_sum, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3))) fun i _ ↦ hterm i
    have hsum_fn : (∑ i : Fin 3, fun s : ℝ ↦ d i * triGeodCurv (x + s • d) i) = φ' := by
      ext s; simp [φ']
    rwa [hsum_fn] at hsum
  have hderiv_eq : deriv φ = φ' := funext fun t ↦ (hφ_deriv t).deriv
  have hφ'_mono : StrictMono (deriv φ) := by
    rw [hderiv_eq]
    refine strictMono_of_deriv_pos fun t ↦ ?_
    rw [(hφ'_deriv t).deriv]
    exact triJacobian_quadForm_pos (x + t • d) hd_ne
  have hφ_cont : Continuous φ :=
    contDiff_triPotential.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hφ_sc : StrictConvexOn ℝ univ φ :=
    hφ'_mono.strictConvexOn_univ_of_deriv hφ_cont
  have hineq := hφ_sc.2 trivial trivial zero_ne_one ha hb hab
  have hcomb : x + (a • (0 : ℝ) + b • (1 : ℝ)) • d = a • x + b • y := by
    ext i
    simp only [d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_zero, zero_add,
      mul_one]
    linear_combination -x i * hab
  have h0 : φ 0 = triPotential x := by simp [φ]
  have h1 : φ 1 = triPotential y := by simp [φ, d]
  change φ (a • (0 : ℝ) + b • (1 : ℝ)) < a • φ 0 + b • φ 1 at hineq
  simpa only [φ, hcomb, h0, h1] using hineq

end Papers.arxiv_2309_08901

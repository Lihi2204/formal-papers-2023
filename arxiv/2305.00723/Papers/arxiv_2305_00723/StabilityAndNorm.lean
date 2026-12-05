module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, James Jackaman, Davide
   Murari, Brynjulf Owren, "Predictions Based on Pixel Data: Insights from PDEs and Finite
   Differences", arXiv:2305.00723, https://arxiv.org/abs/2305.00723. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00723.PeriodicFEMDefs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stability and Norm Preservation for Continuous and Discrete Flows

This module formalizes Section 5 of Celledoni, Jackaman, Murari, and Owren,
*Predictions Based on Pixel Data: Insights from PDEs and Finite Differences* (`arXiv:2305.00723`):

1. **Continuous `L²([0, 1]²)` conservation for divergence-free periodic advection** (Section 5.2,
   lines 404–408): `advection_l2_norm_conserved` and a concrete doubly periodic advection
   witness (`exists_advection_l2_witness`).
2. **Orthogonal sphere-tangent projection and continuous Frobenius norm invariance** (Section 5.2,
   , lines 412–419): matrix-trace projection
   (`sphereTangentProj_eq_trace`), orthogonality (`inner_sphereTangentProj_self`), norm-squared
   curve derivative (`hasDerivAt_norm_sq_curve`), zero norm derivative along projected fields
   (`hasDerivAt_norm_sq_tangent_flow`), Frobenius norm invariance (`tangent_flow_preserves_norm`),
   and nonzero trajectory witness (`exists_nonzero_tangent_flow_witness`).
3. **Lagrange-multiplier norm-preserving Euler integrator** (Section 5.2,
   `\eqref{eq:projectionMethod}`, lines 421–433; Section 6, line 442): multiplier roots
   (`lagrange_multiplier_roots`), consistency at `δt = 0` (`lagrangeEulerStep_zero_dt`), `+`-root
   recovery (`lagrange_multiplier_pos_root_eq`), discrete norm conservation
   (`norm_lagrangeEulerStep_eq`), `k`-substep preservation
   (`norm_substepIntegrate_lagrangeEulerStep_eq`), and witness (`exists_lagrangeEulerStep_witness`).

## Main declarations

- Section 5.2 continuous advection: `advection_l2_norm_conserved`, `exists_advection_l2_witness`.
- Section 5.2 tangent flow: `sphereTangentProj_eq_trace`, `inner_sphereTangentProj_self`,
  `hasDerivAt_norm_sq_curve`, `hasDerivAt_norm_sq_tangent_flow`, `tangent_flow_preserves_norm`,
  `exists_nonzero_tangent_flow_witness`.
- Section 5.2 Lagrange Euler: `lagrange_multiplier_roots`, `lagrangeEulerStep_zero_dt`,
  `lagrange_multiplier_pos_root_eq`, `norm_lagrangeEulerStep_eq`,
  `norm_substepIntegrate_lagrangeEulerStep_eq`, `exists_lagrangeEulerStep_witness`.

## Source correspondence

From `main.tex` (`arXiv:2305.00723`):

- Section 5.2 (lines 404–408): `advection_l2_norm_conserved`, `exists_advection_l2_witness`.
- Section 5.2 (, lines 412–419):
  `sphereTangentProj_eq_trace`, `inner_sphereTangentProj_self`, `hasDerivAt_norm_sq_curve`,
  `hasDerivAt_norm_sq_tangent_flow`, `tangent_flow_preserves_norm`,
  `exists_nonzero_tangent_flow_witness`.
- Section 5.2 (`\eqref{eq:projectionMethod}`, lines 421–433) and Section 6 (line 442):
  `lagrange_multiplier_roots`, `lagrangeEulerStep_zero_dt`, `lagrange_multiplier_pos_root_eq`,
  `norm_lagrangeEulerStep_eq`, `norm_substepIntegrate_lagrangeEulerStep_eq`,
  `exists_lagrangeEulerStep_witness`.

## Formalization Notes

None in Section 5.
-/

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

public section

namespace Papers.arxiv_2305_00723

/-! ### Section 5.2: Continuous `L²([0, 1]²)` Conservation for Periodic Advection -/

/-- For a `C¹` doubly periodic solution `u(t, x, y)` of the divergence-free linear advection
equation `∂_t u = b₁ ∂_x u + b₂ ∂_y u` (`∂_x b₁ + ∂_y b₂ = 0`) on `Ω = [0, 1]²`, the spatial
`L²` energy `(1 / 2) ∫₀¹ ∫₀¹ u(t, x, y)² dy dx` has zero time derivative and is conserved for all
`t : ℝ`. -/
theorem advection_l2_norm_conserved
    (u ut ux uy : ℝ → ℝ × ℝ → ℝ) (b₁ b₂ db₁x db₂y : ℝ × ℝ → ℝ)
    (hu_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2))
    (hut_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ ut p.1 p.2))
    (hux_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ ux p.1 p.2))
    (huy_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ uy p.1 p.2))
    (hb₁_cont : Continuous b₁) (hb₂_cont : Continuous b₂)
    (hdb₁x_cont : Continuous db₁x) (hdb₂y_cont : Continuous db₂y)
    (hut : ∀ t x y, HasDerivAt (fun s ↦ u s (x, y)) (ut t (x, y)) t)
    (hux : ∀ t x y, HasDerivAt (fun s ↦ u t (s, y)) (ux t (x, y)) x)
    (huy : ∀ t x y, HasDerivAt (fun s ↦ u t (x, s)) (uy t (x, y)) y)
    (hb₁x : ∀ x y, HasDerivAt (fun s ↦ b₁ (s, y)) (db₁x (x, y)) x)
    (hb₂y : ∀ x y, HasDerivAt (fun s ↦ b₂ (x, s)) (db₂y (x, y)) y)
    (hper_uX : ∀ t x y, u t (x + 1, y) = u t (x, y))
    (hper_uY : ∀ t x y, u t (x, y + 1) = u t (x, y))
    (hper_b₁ : ∀ x y, b₁ (x + 1, y) = b₁ (x, y))
    (hper_b₂ : ∀ x y, b₂ (x, y + 1) = b₂ (x, y))
    (hpde : ∀ t x y, ut t (x, y) = b₁ (x, y) * ux t (x, y) + b₂ (x, y) * uy t (x, y))
    (hdiv : ∀ x y, db₁x (x, y) + db₂y (x, y) = 0)
    (t : ℝ) :
    (1 / 2 : ℝ) * squareIntegral (fun x y ↦ (u t (x, y)) ^ 2) =
      (1 / 2 : ℝ) * squareIntegral (fun x y ↦ (u 0 (x, y)) ^ 2) := by
  let E : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * squareIntegral (fun x y ↦ (u s (x, y)) ^ 2)
  have hderiv : ∀ s : ℝ, HasDerivAt E 0 s := by
    intro s₀
    have hflux_zero : squareIntegral (fun x y ↦ u s₀ (x, y) * ut s₀ (x, y)) = 0 := by
      let fx : ℝ → ℝ → ℝ := fun x y ↦
        db₁x (x, y) * ((u s₀ (x, y)) ^ 2 / 2) + b₁ (x, y) * (u s₀ (x, y) * ux s₀ (x, y))
      let fy : ℝ → ℝ → ℝ := fun x y ↦
        db₂y (x, y) * ((u s₀ (x, y)) ^ 2 / 2) + b₂ (x, y) * (u s₀ (x, y) * uy s₀ (x, y))
      have hsplit_pt (x y : ℝ) : u s₀ (x, y) * ut s₀ (x, y) = fx x y + fy x y := by
        dsimp only [fx, fy]
        rw [hpde s₀ x y]
        have hd := hdiv x y
        calc
          u s₀ (x, y) * (b₁ (x, y) * ux s₀ (x, y) + b₂ (x, y) * uy s₀ (x, y))
            = (db₁x (x, y) + db₂y (x, y)) * ((u s₀ (x, y)) ^ 2 / 2) +
                b₁ (x, y) * (u s₀ (x, y) * ux s₀ (x, y)) +
                b₂ (x, y) * (u s₀ (x, y) * uy s₀ (x, y)) := by
              rw [hd]
              ring
          _ = (db₁x (x, y) * ((u s₀ (x, y)) ^ 2 / 2) +
                  b₁ (x, y) * (u s₀ (x, y) * ux s₀ (x, y))) +
                (db₂y (x, y) * ((u s₀ (x, y)) ^ 2 / 2) +
                  b₂ (x, y) * (u s₀ (x, y) * uy s₀ (x, y))) := by
              ring
      have hcont_fx : Continuous (Function.uncurry fx) := by
        have hu2 : Continuous (fun p : ℝ × ℝ ↦ u s₀ p) :=
          hu_cont.comp (continuous_const.prodMk continuous_id)
        have hux2 : Continuous (fun p : ℝ × ℝ ↦ ux s₀ p) :=
          hux_cont.comp (continuous_const.prodMk continuous_id)
        exact (hdb₁x_cont.mul ((hu2.pow 2).div_const 2)).add (hb₁_cont.mul (hu2.mul hux2))
      have hcont_fy : Continuous (Function.uncurry fy) := by
        have hu2 : Continuous (fun p : ℝ × ℝ ↦ u s₀ p) :=
          hu_cont.comp (continuous_const.prodMk continuous_id)
        have huy2 : Continuous (fun p : ℝ × ℝ ↦ uy s₀ p) :=
          huy_cont.comp (continuous_const.prodMk continuous_id)
        exact (hdb₂y_cont.mul ((hu2.pow 2).div_const 2)).add (hb₂_cont.mul (hu2.mul huy2))
      have hintX (y : ℝ) : (∫ x in (0 : ℝ)..1, fx x y) = 0 := by
        have hdx :
            ∀ x ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun r ↦ b₁ (r, y) * ((u s₀ (r, y)) ^ 2 / 2)) (fx x y) x := by
          intro x _
          have hsq : HasDerivAt (fun r ↦ (u s₀ (r, y)) ^ 2 / 2) (u s₀ (x, y) * ux s₀ (x, y)) x := by
            convert HasDerivAt.div_const (HasDerivAt.mul (hux s₀ x y) (hux s₀ x y)) (2 : ℝ) using 1
            · ext r
              simp [sq]
            · ring
          exact (hb₁x x y).mul hsq
        have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hdx
          ((hcont_fx.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)
        rw [hint_eq]
        have hb1 : b₁ (1, y) = b₁ (0, y) := by simpa using hper_b₁ 0 y
        have hu1 : u s₀ (1, y) = u s₀ (0, y) := by simpa using hper_uX s₀ 0 y
        rw [hb1, hu1, sub_self]
      have hintY (x : ℝ) : (∫ y in (0 : ℝ)..1, fy x y) = 0 := by
        have hdy :
            ∀ y ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun r ↦ b₂ (x, r) * ((u s₀ (x, r)) ^ 2 / 2)) (fy x y) y := by
          intro y _
          have hsq : HasDerivAt (fun r ↦ (u s₀ (x, r)) ^ 2 / 2) (u s₀ (x, y) * uy s₀ (x, y)) y := by
            convert HasDerivAt.div_const (HasDerivAt.mul (huy s₀ x y) (huy s₀ x y)) (2 : ℝ) using 1
            · ext r
              simp [sq]
            · ring
          exact (hb₂y x y).mul hsq
        have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hdy
          ((hcont_fy.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
        rw [hint_eq]
        have hb2 : b₂ (x, 1) = b₂ (x, 0) := by simpa using hper_b₂ x 0
        have hu2 : u s₀ (x, 1) = u s₀ (x, 0) := by simpa using hper_uY s₀ x 0
        rw [hb2, hu2, sub_self]
      have hsum_fx : squareIntegral fx = 0 := by
        rw [squareIntegral_def, intervalIntegral.integral_of_le zero_le_one]
        have hswap :
            (∫ x in Set.Ioc (0 : ℝ) 1, ∫ y in (0 : ℝ)..1, fx x y) =
              ∫ y in Set.Ioc (0 : ℝ) 1, ∫ x in (0 : ℝ)..1, fx x y := by
          simp only [intervalIntegral.integral_of_le zero_le_one]
          have hint_prod :
              MeasureTheory.Integrable (Function.uncurry fx)
                ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
                  (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
            rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
            exact (hcont_fx.continuousOn.integrableOn_compact
              (isCompact_Icc.prod isCompact_Icc)).mono_set
              (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
          exact MeasureTheory.integral_integral_swap hint_prod
        rw [hswap]
        simp [hintX]
      have hsum_fy : squareIntegral fy = 0 := by
        rw [squareIntegral_def]
        simp [hintY]
      have hsq_add : squareIntegral (fun x y ↦ u s₀ (x, y) * ut s₀ (x, y)) =
          squareIntegral fx + squareIntegral fy := by
        simp only [squareIntegral_def, hsplit_pt]
        have hinner (x : ℝ) :
            (∫ y in (0 : ℝ)..1, fx x y + fy x y) =
              (∫ y in (0 : ℝ)..1, fx x y) + ∫ y in (0 : ℝ)..1, fy x y :=
          intervalIntegral.integral_add
            ((hcont_fx.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
            ((hcont_fy.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
        simp_rw [hinner]
        exact intervalIntegral.integral_add
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            hcont_fx 0 1).intervalIntegrable 0 1)
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            hcont_fy 0 1).intervalIntegrable 0 1)
      rw [hsq_add, hsum_fx, hsum_fy, add_zero]
    let K : Set (ℝ × ℝ × ℝ) :=
      Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    have hK_compact : IsCompact K :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hcont_prod : Continuous (fun p : ℝ × ℝ × ℝ ↦ ‖2 * (u p.1 p.2 * ut p.1 p.2)‖) :=
      (continuous_const.mul (hu_cont.mul hut_cont)).norm
    rcases hK_compact.bddAbove_image hcont_prod.continuousOn with ⟨C, hC⟩
    have hbound :
        ∀ r ∈ Metric.ball s₀ 1, ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
          ‖2 * (u r (x, y) * ut r (x, y))‖ ≤ C := by
      intro r hr x hx y hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
      have hmem : (r, (x, y)) ∈ K :=
        ⟨⟨by linarith, by linarith⟩, ⟨le_of_lt hx.1, hx.2⟩, ⟨le_of_lt hy.1, hy.2⟩⟩
      exact hC ⟨(r, (x, y)), hmem, rfl⟩
    have hdiff_inner (r : ℝ) (hr : r ∈ Metric.ball s₀ 1)
        (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
        HasDerivAt (fun q ↦ ∫ y in Set.Ioc (0 : ℝ) 1, (u q (x, y)) ^ 2)
          (∫ y in Set.Ioc (0 : ℝ) 1, 2 * (u r (x, y) * ut r (x, y))) r := by
      have hint_r :
          MeasureTheory.IntegrableOn (fun y ↦ (u r (x, y)) ^ 2) (Set.Ioc (0 : ℝ) 1) := by
        have hcont_r : Continuous (fun y ↦ (u r (x, y)) ^ 2) :=
          ((hu_cont.comp (continuous_const.prodMk
            (continuous_const.prodMk continuous_id)))).pow 2
        exact hcont_r.integrableOn_Ioc
      have hd :=
        hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
          (F := fun q y ↦ (u q (x, y)) ^ 2)
          (F' := fun q y ↦ 2 * (u q (x, y) * ut q (x, y)))
          (s := Metric.ball s₀ 1)
          (x₀ := r)
          (bound := fun _ ↦ C)
          (IsOpen.mem_nhds Metric.isOpen_ball hr)
          (Filter.Eventually.of_forall fun q ↦
            ((hu_cont.comp (continuous_const.prodMk
              (continuous_const.prodMk continuous_id))).pow 2).aestronglyMeasurable)
          hint_r
          (((continuous_const.mul ((hu_cont.comp (continuous_const.prodMk
            (continuous_const.prodMk continuous_id))).mul (hut_cont.comp (continuous_const.prodMk
            (continuous_const.prodMk continuous_id)))))).aestronglyMeasurable)
          (by
            refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr ?_
            exact Filter.Eventually.of_forall fun y hy q hq ↦ hbound q hq x hx y hy)
          (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (Filter.Eventually.of_forall fun y q _ ↦ by
            convert HasDerivAt.mul (hut q x y) (hut q x y) using 1
            · ext s
              simp [sq]
            · ring)
      exact hd.2
    have hdiff_outer :
        HasDerivAt (fun q ↦ squareIntegral (fun x y ↦ (u q (x, y)) ^ 2))
          (squareIntegral (fun x y ↦ 2 * (u s₀ (x, y) * ut s₀ (x, y)))) s₀ := by
      simp only [squareIntegral_def, intervalIntegral.integral_of_le zero_le_one]
      have hcont_g (q : ℝ) : Continuous (fun x ↦ ∫ y in Set.Ioc (0 : ℝ) 1, (u q (x, y)) ^ 2) := by
        have h2 : Continuous (fun p : ℝ × ℝ ↦ (u q p) ^ 2) :=
          (hu_cont.comp (continuous_const.prodMk continuous_id)).pow 2
        simpa only [← intervalIntegral.integral_of_le zero_le_one] using
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 0 1
      have hcont_g' (q : ℝ) :
          Continuous (fun x ↦ ∫ y in Set.Ioc (0 : ℝ) 1, 2 * (u q (x, y) * ut q (x, y))) := by
        have h2 : Continuous (fun p : ℝ × ℝ ↦ 2 * (u q p * ut q p)) :=
          continuous_const.mul ((hu_cont.comp (continuous_const.prodMk continuous_id)).mul
            (hut_cont.comp (continuous_const.prodMk continuous_id)))
        simpa only [← intervalIntegral.integral_of_le zero_le_one] using
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 0 1
      have hd :=
        hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
          (F := fun q x ↦ ∫ y in Set.Ioc (0 : ℝ) 1, (u q (x, y)) ^ 2)
          (F' := fun q x ↦ ∫ y in Set.Ioc (0 : ℝ) 1, 2 * (u q (x, y) * ut q (x, y)))
          (s := Metric.ball s₀ 1)
          (x₀ := s₀)
          (bound := fun _ ↦ C)
          (Metric.ball_mem_nhds s₀ zero_lt_one)
          (Filter.Eventually.of_forall fun q ↦ (hcont_g q).aestronglyMeasurable)
          ((hcont_g s₀).integrableOn_Ioc)
          ((hcont_g' s₀).aestronglyMeasurable)
          (by
            refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr ?_
            refine Filter.Eventually.of_forall fun x hx q hq ↦ ?_
            have hle :=
              MeasureTheory.norm_setIntegral_le_of_norm_le_const
                (hs := (measure_Ioc_lt_top : MeasureTheory.volume (Set.Ioc (0 : ℝ) 1) < ⊤))
                (fun y hy ↦ hbound q hq x hx y hy)
            exact hle.trans (by simp [MeasureTheory.measureReal_def, Real.volume_Ioc]))
          (MeasureTheory.integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne))
          (by
            refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr ?_
            exact Filter.Eventually.of_forall fun x hx r hr ↦ hdiff_inner r hr x hx)
      exact hd.2
    have htwo :
        squareIntegral (fun x y ↦ 2 * (u s₀ (x, y) * ut s₀ (x, y))) =
          2 * squareIntegral (fun x y ↦ u s₀ (x, y) * ut s₀ (x, y)) := by
      simp only [squareIntegral_def, intervalIntegral.integral_const_mul]
    have hE_deriv :
        HasDerivAt E
          ((1 / 2 : ℝ) * (2 * squareIntegral (fun x y ↦ u s₀ (x, y) * ut s₀ (x, y)))) s₀ := by
      simpa only [E, htwo] using hdiff_outer.const_mul (1 / 2 : ℝ)
    convert hE_deriv using 1
    rw [hflux_zero]
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ ↦ hderiv s) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  exact sub_eq_zero.mp hint.symm

/-- Non-vacuity witness for `advection_l2_norm_conserved` on the non-constant doubly periodic
traveling wave `u(t, x, y) = sin(2π(x + t)) cos(2π y) + 1` advected by `b = (1, 0)`. -/
theorem exists_advection_l2_witness :
    ∃ (u ut ux uy : ℝ → ℝ × ℝ → ℝ) (b₁ b₂ : ℝ × ℝ → ℝ),
      (∀ t x y, HasDerivAt (fun s ↦ u s (x, y)) (ut t (x, y)) t) ∧
      (∀ t x y, HasDerivAt (fun s ↦ u t (s, y)) (ux t (x, y)) x) ∧
      (∀ t x y, HasDerivAt (fun s ↦ u t (x, s)) (uy t (x, y)) y) ∧
      (∀ t x y, ut t (x, y) = b₁ (x, y) * ux t (x, y) + b₂ (x, y) * uy t (x, y)) ∧
      (∀ t x y, u t (x + 1, y) = u t (x, y)) ∧
      (∀ t x y, u t (x, y + 1) = u t (x, y)) ∧
      u 0 (1 / 4, 0) ≠ u 0 (0, 0) ∧
      ∀ t : ℝ,
        squareIntegral (fun x y ↦ (u t (x, y)) ^ 2) =
          squareIntegral (fun x y ↦ (u 0 (x, y)) ^ 2) := by
  let u : ℝ → ℝ × ℝ → ℝ :=
    fun t p ↦ Real.sin (2 * Real.pi * (p.1 + t)) * Real.cos (2 * Real.pi * p.2) + 1
  let ut : ℝ → ℝ × ℝ → ℝ :=
    fun t p ↦ 2 * Real.pi * Real.cos (2 * Real.pi * (p.1 + t)) * Real.cos (2 * Real.pi * p.2)
  let ux : ℝ → ℝ × ℝ → ℝ :=
    fun t p ↦ 2 * Real.pi * Real.cos (2 * Real.pi * (p.1 + t)) * Real.cos (2 * Real.pi * p.2)
  let uy : ℝ → ℝ × ℝ → ℝ :=
    fun t p ↦ -(2 * Real.pi * Real.sin (2 * Real.pi * (p.1 + t)) * Real.sin (2 * Real.pi * p.2))
  let b₁ : ℝ × ℝ → ℝ := fun _ ↦ 1
  let b₂ : ℝ × ℝ → ℝ := fun _ ↦ 0
  let db₁x : ℝ × ℝ → ℝ := fun _ ↦ 0
  let db₂y : ℝ × ℝ → ℝ := fun _ ↦ 0
  have hu_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.sin (2 * Real.pi * (p.2.1 + p.1))) :=
      Real.continuous_sin.comp
        (continuous_const.mul (continuous_snd.fst.add continuous_fst))
    have h2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.cos (2 * Real.pi * p.2.2)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_snd.snd)
    exact (h1.mul h2).add continuous_const
  have hut_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ ut p.1 p.2) := by
    have h1 :
        Continuous (fun p : ℝ × ℝ × ℝ ↦ 2 * Real.pi * Real.cos (2 * Real.pi * (p.2.1 + p.1))) :=
      continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul (continuous_snd.fst.add continuous_fst)))
    have h2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.cos (2 * Real.pi * p.2.2)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_snd.snd)
    exact h1.mul h2
  have hux_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ ux p.1 p.2) := hut_cont
  have huy_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ uy p.1 p.2) := by
    have h1 :
        Continuous (fun p : ℝ × ℝ × ℝ ↦ 2 * Real.pi * Real.sin (2 * Real.pi * (p.2.1 + p.1))) :=
      continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul (continuous_snd.fst.add continuous_fst)))
    have h2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.sin (2 * Real.pi * p.2.2)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_snd.snd)
    exact (h1.mul h2).neg
  have hut : ∀ t x y, HasDerivAt (fun s ↦ u s (x, y)) (ut t (x, y)) t := by
    intro t x y
    have hlin : HasDerivAt (fun s ↦ 2 * Real.pi * (x + s)) (2 * Real.pi * (0 + 1)) t :=
      ((hasDerivAt_const t x).add (hasDerivAt_id t)).const_mul (2 * Real.pi)
    convert (hlin.sin.mul_const (Real.cos (2 * Real.pi * y))).add_const 1 using 1
    ring
  have hux : ∀ t x y, HasDerivAt (fun s ↦ u t (s, y)) (ux t (x, y)) x := by
    intro t x y
    have hlin : HasDerivAt (fun s ↦ 2 * Real.pi * (s + t)) (2 * Real.pi * (1 + 0)) x :=
      ((hasDerivAt_id x).add (hasDerivAt_const x t)).const_mul (2 * Real.pi)
    convert (hlin.sin.mul_const (Real.cos (2 * Real.pi * y))).add_const 1 using 1
    ring
  have huy : ∀ t x y, HasDerivAt (fun s ↦ u t (x, s)) (uy t (x, y)) y := by
    intro t x y
    have hlin : HasDerivAt (fun s ↦ 2 * Real.pi * s) (2 * Real.pi * 1) y :=
      (hasDerivAt_id y).const_mul (2 * Real.pi)
    convert (hlin.cos.const_mul (Real.sin (2 * Real.pi * (x + t)))).add_const 1 using 1
    ring
  have hpde : ∀ t x y, ut t (x, y) = b₁ (x, y) * ux t (x, y) + b₂ (x, y) * uy t (x, y) := by
    intro t x y
    dsimp only [ut, ux, uy, b₁, b₂]
    ring
  have hper_uX : ∀ t x y, u t (x + 1, y) = u t (x, y) := by
    intro t x y
    dsimp only [u]
    have harg : 2 * Real.pi * (x + 1 + t) = 2 * Real.pi * (x + t) + 2 * Real.pi := by ring
    rw [harg, Real.sin_add_two_pi]
  have hper_uY : ∀ t x y, u t (x, y + 1) = u t (x, y) := by
    intro t x y
    dsimp only [u]
    have harg : 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi := by ring
    rw [harg, Real.cos_add_two_pi]
  refine ⟨u, ut, ux, uy, b₁, b₂, hut, hux, huy, hpde, hper_uX, hper_uY, ?_, fun t ↦ ?_⟩
  · dsimp only [u]
    have h1 : 2 * Real.pi * ((1 / 4 : ℝ) + 0) = Real.pi / 2 := by ring
    have h2 : 2 * Real.pi * (0 : ℝ) = 0 := by ring
    have h3 : 2 * Real.pi * ((0 : ℝ) + 0) = 0 := by ring
    rw [h1, h2, h3, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
    norm_num
  · have hcon :=
      advection_l2_norm_conserved u ut ux uy b₁ b₂ db₁x db₂y
        hu_cont hut_cont hux_cont huy_cont
        continuous_const continuous_const continuous_const continuous_const
        hut hux huy
        (fun x y ↦ hasDerivAt_const x (1 : ℝ))
        (fun x y ↦ hasDerivAt_const y (0 : ℝ))
        hper_uX hper_uY (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        hpde (fun _ _ ↦ by dsimp only [db₁x, db₂y]; ring) t
    linarith

/-! ### Section 5.2: Orthogonal Tangent Projection and Lagrange-Multiplier Euler Method -/

/-- Literal matrix-trace formula (, line 413):
`sphereTangentProj G U = G U - ((Uᵀ * G U).trace / (Uᵀ * U).trace) • U`. -/
theorem sphereTangentProj_eq_trace {p : ℕ}
    (G : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    sphereTangentProj G U = G U - ((Uᵀ * G U).trace / (Uᵀ * U).trace) • U := by
  rw [sphereTangentProj_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial U]

/-- For every nonzero matrix `U : Matrix (Fin p) (Fin p) ℝ`, `sphereTangentProj G U` is
Frobenius-orthogonal to `U`. -/
theorem inner_sphereTangentProj_self {p : ℕ}
    (G : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    {U : Matrix (Fin p) (Fin p) ℝ} (hU : U ≠ 0) :
    ⟪U, sphereTangentProj G U⟫_ℝ = 0 := by
  rw [sphereTangentProj_def, Matrix.frobenius_real_inner_eq_sum_mul]
  have hnorm_ne : ‖U‖ ≠ 0 := norm_ne_zero_iff.mpr hU
  have hUU : ⟪U, U⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 hnorm_ne
  have hpt (i j : Fin p) :
      U i j * (G U - (⟪U, G U⟫_ℝ / ⟪U, U⟫_ℝ) • U) i j =
      U i j * G U i j - (⟪U, G U⟫_ℝ / ⟪U, U⟫_ℝ) * (U i j * U i j) := by
    change U i j * (G U i j - (⟪U, G U⟫_ℝ / ⟪U, U⟫_ℝ) * U i j) = _
    ring
  have hsum :
      (∑ i : Fin p, ∑ j : Fin p,
        U i j * (G U - (⟪U, G U⟫_ℝ / ⟪U, U⟫_ℝ) • U) i j) =
      ⟪U, G U⟫_ℝ - (⟪U, G U⟫_ℝ / ⟪U, U⟫_ℝ) * ⟪U, U⟫_ℝ := by
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Matrix.frobenius_real_inner_eq_sum_mul]
  rw [hsum, div_mul_cancel₀ _ hUU, sub_self]

/-- Derivative of the squared Frobenius norm along any differentiable matrix curve `γ`:
`(d/dt) ‖γ(t)‖² = 2 ⟨γ(t), γ'(t)⟩_F`. -/
theorem hasDerivAt_norm_sq_curve {p : ℕ}
    {γ γ' : ℝ → Matrix (Fin p) (Fin p) ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (γ' t) t) :
    HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) (2 * ⟪γ t, γ' t⟫_ℝ) t := by
  have heq : (fun s ↦ ‖γ s‖ ^ 2) = fun s ↦ ∑ i : Fin p, ∑ j : Fin p, (γ s i j) ^ 2 := by
    ext s
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]
  have hcomp (i j : Fin p) : HasDerivAt (fun s ↦ γ s i j) (γ' t i j) t := by
    have h1 := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt t hγ
    exact (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp_hasDerivAt t h1
  have hsum :
      HasDerivAt (fun s ↦ ∑ i : Fin p, ∑ j : Fin p, (γ s i j) ^ 2)
        (∑ i : Fin p, ∑ j : Fin p, 2 * (γ t i j * γ' t i j)) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    convert HasDerivAt.mul (hcomp i j) (hcomp i j) using 1
    · ext s
      simp [sq]
    · ring
  convert hsum using 1
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]

/-- Along any trajectory `γ` of the tangent-projected vector field `sphereTangentProj G`,
whenever `γ(t) ≠ 0`, the squared Frobenius norm has zero time derivative (`line 417`). -/
theorem hasDerivAt_norm_sq_tangent_flow {p : ℕ}
    (G : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    {γ : ℝ → Matrix (Fin p) (Fin p) ℝ} {t : ℝ}
    (hode : HasDerivAt γ (sphereTangentProj G (γ t)) t)
    (hne : γ t ≠ 0) :
    HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) 0 t := by
  have h := hasDerivAt_norm_sq_curve (γ' := fun s ↦ sphereTangentProj G (γ s)) hode
  rw [inner_sphereTangentProj_self G hne, mul_zero] at h
  exact h

/-- Exact Frobenius norm invariance (`line 419`): every trajectory `γ` of `sphereTangentProj G`
on `[0, T]` with `γ(0) ≠ 0` satisfies `‖γ(t)‖ = ‖γ(0)‖` for all `t ∈ [0, T]`. -/
theorem tangent_flow_preserves_norm {p : ℕ}
    (G : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    {γ : ℝ → Matrix (Fin p) (Fin p) ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hinit : γ 0 ≠ 0)
    (hode : ∀ t ∈ Set.Icc 0 T, HasDerivAt γ (sphereTangentProj G (γ t)) t) :
    ∀ t ∈ Set.Icc 0 T, ‖γ t‖ = ‖γ 0‖ := by
  have hcont_γ : ContinuousOn γ (Set.Icc 0 T) :=
    fun t ht ↦ (hode t ht).continuousAt.continuousWithinAt
  have hcont_sq : ContinuousOn (fun t ↦ ‖γ t‖ ^ 2) (Set.Icc 0 T) :=
    (continuous_norm.pow 2).comp_continuousOn hcont_γ
  let S : Set ℝ := {t ∈ Set.Icc 0 T | ‖γ t‖ ^ 2 = ‖γ 0‖ ^ 2}
  have hS_closed : IsClosed S :=
    hcont_sq.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hS_ball :
      ∀ t₀ ∈ S, ∃ δ > 0, Set.Icc 0 T ∩ Metric.ball t₀ δ ⊆ S := by
    rintro t₀ ⟨ht₀, hsq₀⟩
    have hnorm₀ : 0 < ‖γ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hinit)
    have hpos₀ : 0 < ‖γ t₀‖ ^ 2 := by
      rw [hsq₀]
      exact hnorm₀
    have hcont_at : ContinuousWithinAt (fun t ↦ ‖γ t‖ ^ 2) (Set.Icc 0 T) t₀ :=
      hcont_sq t₀ ht₀
    have hev : ∀ᶠ t in nhdsWithin t₀ (Set.Icc 0 T), 0 < ‖γ t‖ ^ 2 :=
      hcont_at.eventually (Ioi_mem_nhds hpos₀)
    rw [eventually_nhdsWithin_iff] at hev
    rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    let I : Set ℝ := Set.Icc 0 T ∩ Metric.ball t₀ δ
    have hseg : Set.uIcc t₀ t ⊆ I := by
      intro s hs
      rw [Set.mem_uIcc] at hs
      have ht_ball := ht.2
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht_ball
      rcases hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
      · refine ⟨⟨le_trans ht₀.1 hs1, le_trans hs2 ht.1.2⟩, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht_ball.1], by linarith [ht_ball.2]⟩
      · refine ⟨⟨le_trans ht.1.1 hs1, le_trans hs2 ht₀.2⟩, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht_ball.1], by linarith [ht_ball.2]⟩
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₀) (b := t)
      (fun s hs ↦ by
        rcases hseg hs with ⟨hsIcc, hsball⟩
        have hpos_s : 0 < ‖γ s‖ ^ 2 := hball hsball hsIcc
        have hne_s : γ s ≠ 0 := by
          intro hzero
          simp [hzero] at hpos_s
        exact hasDerivAt_norm_sq_tangent_flow G (hode s hsIcc) hne_s)
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hint
    exact ⟨ht.1, (sub_eq_zero.mp hint.symm).trans hsq₀⟩
  let A : Set ℝ := {a ∈ Set.Icc 0 T | Set.Icc 0 a ⊆ S}
  have h0A : (0 : ℝ) ∈ A := by
    refine ⟨⟨le_rfl, hT⟩, fun x hx ↦ ?_⟩
    have hx0 : x = 0 := le_antisymm hx.2 hx.1
    subst hx0
    exact ⟨⟨le_rfl, hT⟩, rfl⟩
  have hA_bdd : BddAbove A := ⟨T, fun a ha ↦ ha.1.2⟩
  let s₀ : ℝ := sSup A
  have hs₀_Icc : s₀ ∈ Set.Icc 0 T :=
    ⟨le_csSup hA_bdd h0A, csSup_le ⟨0, h0A⟩ fun a ha ↦ ha.1.2⟩
  have hIco_sub : Set.Ico 0 s₀ ⊆ S := by
    intro x hx
    rcases exists_lt_of_lt_csSup ⟨0, h0A⟩ hx.2 with ⟨a, haA, hxa⟩
    exact haA.2 ⟨hx.1, le_of_lt hxa⟩
  have hs₀_mem : s₀ ∈ S := by
    rcases eq_or_lt_of_le hs₀_Icc.1 with h0eq | hs₀_pos
    · rw [← h0eq]
      exact ⟨⟨le_rfl, hT⟩, rfl⟩
    · have hs₀_cl : s₀ ∈ closure S := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        let x := max 0 (s₀ - ε / 2)
        have hx_mem : x ∈ Set.Ico 0 s₀ :=
          ⟨le_max_left _ _, max_lt hs₀_pos (by linarith)⟩
        refine ⟨x, hIco_sub hx_mem, ?_⟩
        rw [Real.dist_eq, abs_lt]
        have hx1 : s₀ - ε / 2 ≤ x := le_max_right _ _
        have hx2 : x < s₀ := hx_mem.2
        exact ⟨by linarith, by linarith⟩
      exact hS_closed.closure_subset_iff.mpr (fun _ h ↦ h) hs₀_cl
  have hs₀_eq_T : s₀ = T := by
    by_contra hne
    have hs₀_lt : s₀ < T := lt_of_le_of_ne hs₀_Icc.2 hne
    rcases hS_ball s₀ hs₀_mem with ⟨δ, hδ, hball⟩
    let t₁ := min T (s₀ + δ / 2)
    have ht₁_gt : s₀ < t₁ := lt_min hs₀_lt (by linarith)
    have ht₁_A : t₁ ∈ A := by
      refine ⟨⟨le_trans hs₀_Icc.1 (le_of_lt ht₁_gt), min_le_left _ _⟩, fun x hx ↦ ?_⟩
      rcases le_or_gt x s₀ with hle | hgt
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hs₀_mem
        · exact hIco_sub ⟨hx.1, hlt⟩
      · refine hball ⟨⟨hx.1, le_trans hx.2 (min_le_left _ _)⟩, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hx_le : x ≤ s₀ + δ / 2 := le_trans hx.2 (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩
    exact not_lt_of_ge (le_csSup hA_bdd ht₁_A) ht₁_gt
  have hT_A : ∀ x ∈ Set.Icc 0 T, x ∈ S := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact hs₀_eq_T ▸ hs₀_mem
    · exact hIco_sub ⟨hx.1, hs₀_eq_T ▸ hlt⟩
  intro t ht
  have hsq : ‖γ t‖ ^ 2 = ‖γ 0‖ ^ 2 := (hT_A t ht).2
  nlinarith [norm_nonneg (γ t), norm_nonneg (γ 0)]

/-- Non-vacuity witness for `tangent_flow_preserves_norm`: circular matrix trajectory
`γ(t) = [[cos t, -sin t], [0, 0]]` solving `γ'(t) = sphereTangentProj G (γ t)` with
`G(U) = [[U₀₁, -U₀₀], [0, 0]]` on `[0, 1]`. -/
theorem exists_nonzero_tangent_flow_witness :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (γ : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      γ 0 ≠ 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (sphereTangentProj G (γ t)) t) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ = ‖γ 0‖ := by
  let E₀₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let E₀₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let γ : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ Matrix.of fun i j ↦ if i = 0 then if j = 0 then Real.cos t else -Real.sin t else 0
  let G : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun U ↦ Matrix.of fun i j ↦ if i = 0 then if j = 0 then U 0 1 else -U 0 0 else 0
  have hγ_eq : γ = fun t ↦ Real.cos t • E₀₀ - Real.sin t • E₀₁ := by
    ext t i j
    fin_cases i <;> fin_cases j <;> simp [γ, E₀₀, E₀₁]
  have hinit : γ 0 ≠ 0 := by
    intro h0
    have h00 : γ 0 0 0 = 0 := congrFun (congrFun h0 0) 0
    simp [γ] at h00
  have hode : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (sphereTangentProj G (γ t)) t := by
    intro t _
    have hinner : ⟪γ t, G (γ t)⟫_ℝ = 0 := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [γ, G]
      ring
    have hproj : sphereTangentProj G (γ t) = G (γ t) := by
      rw [sphereTangentProj_def, hinner, zero_div, zero_smul, sub_zero]
    have hderiv_raw : HasDerivAt γ ((-Real.sin t) • E₀₀ - Real.cos t • E₀₁) t := by
      rw [hγ_eq]
      exact (Real.hasDerivAt_cos t).smul_const E₀₀ |>.sub ((Real.hasDerivAt_sin t).smul_const E₀₁)
    have hG_eq : (-Real.sin t) • E₀₀ - Real.cos t • E₀₁ = G (γ t) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [γ, G, E₀₀, E₀₁]
    rw [hproj, ← hG_eq]
    exact hderiv_raw
  exact ⟨G, γ, hinit, hode, tangent_flow_preserves_norm G zero_le_one hinit hode⟩

/-- Quadratic multiplier equation `\eqref{eq:projectionMethod}` (line 428): for `U_tilde ≠ 0`,
`‖(1 + λ) • U_tilde‖² = ‖U‖²` holds iff `λ = -1 + ‖U‖ / ‖U_tilde‖` or
`λ = -1 - ‖U‖ / ‖U_tilde‖`. -/
theorem lagrange_multiplier_roots {p : ℕ}
    (U U_tilde : Matrix (Fin p) (Fin p) ℝ) (hUt : U_tilde ≠ 0) (lam : ℝ) :
    ‖(1 + lam) • U_tilde‖ ^ 2 = ‖U‖ ^ 2 ↔
      lam = -1 + ‖U‖ / ‖U_tilde‖ ∨ lam = -1 - ‖U‖ / ‖U_tilde‖ := by
  have hUt_pos : 0 < ‖U_tilde‖ := norm_pos_iff.mpr hUt
  have hUt_ne : ‖U_tilde‖ ≠ 0 := ne_of_gt hUt_pos
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  constructor
  · intro h
    have h1 : ((1 + lam) * ‖U_tilde‖) ^ 2 = ‖U‖ ^ 2 := by
      calc
        ((1 + lam) * ‖U_tilde‖) ^ 2 = (1 + lam) ^ 2 * ‖U_tilde‖ ^ 2 := by ring
        _ = ‖U‖ ^ 2 := h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with hpos | hneg
    · left
      have hdiv : 1 + lam = ‖U‖ / ‖U_tilde‖ := (eq_div_iff hUt_ne).mpr hpos
      linarith
    · right
      have hdiv : 1 + lam = -‖U‖ / ‖U_tilde‖ := (eq_div_iff hUt_ne).mpr hneg
      have hnd : -‖U‖ / ‖U_tilde‖ = -(‖U‖ / ‖U_tilde‖) := neg_div ‖U_tilde‖ ‖U‖
      linarith
  · rintro (rfl | rfl)
    · have h1 : 1 + (-1 + ‖U‖ / ‖U_tilde‖) = ‖U‖ / ‖U_tilde‖ := by ring
      rw [h1, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hUt_ne)]
    · have h1 : 1 + (-1 - ‖U‖ / ‖U_tilde‖) = -(‖U‖ / ‖U_tilde‖) := by ring
      rw [h1, neg_sq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hUt_ne)]

/-- Consistency at `δt = 0` (`line 430`): for `U ≠ 0`, `lagrangeEulerStep 0 F U = U`. -/
theorem lagrangeEulerStep_zero_dt {p : ℕ}
    (F : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    {U : Matrix (Fin p) (Fin p) ℝ} (hU : U ≠ 0) :
    lagrangeEulerStep 0 F U = U := by
  rw [lagrangeEulerStep_def]
  simp [div_self (norm_ne_zero_iff.mpr hU)]

/-- Exact discrete Frobenius norm preservation (`\eqref{eq:projectionMethod}`, line 432):
whenever `U + δt • F U ≠ 0`, `‖lagrangeEulerStep δt F U‖ = ‖U‖`. -/
theorem norm_lagrangeEulerStep_eq {p : ℕ} (δt : ℝ)
    (F : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) (hUt : U + δt • F U ≠ 0) :
    ‖lagrangeEulerStep δt F U‖ = ‖U‖ := by
  rw [lagrangeEulerStep_def, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hUt)]

/-- Physical `+` root `λ = -1 + ‖U‖ / ‖U + δt • F U‖` of `\eqref{eq:projectionMethod}`
(lines 428–433): scaling `U_tilde = U + δt • F U` by `1 + λ` equals `lagrangeEulerStep δt F U`. -/
theorem lagrange_multiplier_pos_root_eq {p : ℕ} (δt : ℝ)
    (F : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    let U_tilde := U + δt • F U
    let lam := -1 + ‖U‖ / ‖U_tilde‖
    (1 + lam) • U_tilde = lagrangeEulerStep δt F U := by
  dsimp only
  have hlam : 1 + (-1 + ‖U‖ / ‖U + δt • F U‖) = ‖U‖ / ‖U + δt • F U‖ := by ring
  rw [hlam, lagrangeEulerStep_def]

/-- `k` substeps `substepIntegrate k (lagrangeEulerStep (δt / k) F) U` (Section 6, line 442 and
Section 5.2) preserve `‖·‖` whenever every intermediate Euler step is nonzero. -/
theorem norm_substepIntegrate_lagrangeEulerStep_eq {p : ℕ} (k : ℕ) (δt : ℝ)
    (F : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ)
    (hstep : ∀ m < k,
      (lagrangeEulerStep (δt / (k : ℝ)) F)^[m] U +
        (δt / (k : ℝ)) • F ((lagrangeEulerStep (δt / (k : ℝ)) F)^[m] U) ≠ 0) :
    ‖substepIntegrate k (lagrangeEulerStep (δt / (k : ℝ)) F) U‖ = ‖U‖ := by
  rw [substepIntegrate_apply]
  suffices h : ∀ n ≤ k, ‖(lagrangeEulerStep (δt / (k : ℝ)) F)^[n] U‖ = ‖U‖ from h k le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',
      norm_lagrangeEulerStep_eq (δt / (k : ℝ)) F _ (hstep m (Nat.lt_of_succ_le hn))]
    exact ih (Nat.le_of_succ_le hn)

/-- Non-vacuity witness for `norm_lagrangeEulerStep_eq` using `δt = 1` and `F U = -(1 / 2) • U`:
`δt ≠ 0`, `U ≠ 0`, `F U ≠ 0`, `U + δt • F U ≠ 0`, `‖U + δt • F U‖ ≠ ‖U‖`, and
`‖lagrangeEulerStep δt F U‖ = ‖U‖`. -/
theorem exists_lagrangeEulerStep_witness :
    ∃ (δt : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (U : Matrix (Fin 2) (Fin 2) ℝ),
      δt ≠ 0 ∧ U ≠ 0 ∧ F U ≠ 0 ∧ U + δt • F U ≠ 0 ∧
      ‖U + δt • F U‖ ≠ ‖U‖ ∧ ‖lagrangeEulerStep δt F U‖ = ‖U‖ := by
  let δt : ℝ := 1
  let F : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun V ↦ (-(1 / 2 : ℝ)) • V
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hU : U ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [U] at h00
  have hFU : F U ≠ 0 := smul_ne_zero (by norm_num) hU
  have hUt_eq : U + δt • F U = (1 / 2 : ℝ) • U := by
    ext i j
    simp only [δt, F, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hUt : U + δt • F U ≠ 0 := by rw [hUt_eq]; exact smul_ne_zero (by norm_num) hU
  have hdiff : ‖U + δt • F U‖ ≠ ‖U‖ := by
    rw [hUt_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [norm_pos_iff.mpr hU]
  exact ⟨δt, F, U, one_ne_zero, hU, hFU, hUt, hdiff, norm_lagrangeEulerStep_eq δt F U hUt⟩

end Papers.arxiv_2305_00723

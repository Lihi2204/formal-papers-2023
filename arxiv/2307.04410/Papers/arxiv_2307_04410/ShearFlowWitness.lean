module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C. Berselli, Stefanos Georgiadis,
   "Three results on the Energy conservation for the 3D Euler equations", arXiv:2307.04410,
   https://arxiv.org/abs/2307.04410, DOI: https://doi.org/10.1007/s00030-024-00924-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04410.InviscidLimit

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Decaying Shear Flow Non-Vacuity Witnesses for the 3D Inviscid Limit

Constructs concrete non-degenerate Leray–Hopf weak solutions
$v^\nu(t, x) = e^{-\nu t}(0, \sin(x_0), 0)$ (`shearFlowDecay ν`) on $\mathbb{T}^3$ with common
initial datum $v_0 = \mathrm{shearVec3} \in H \cap B^\beta_{q,\infty}(\mathbb{T}^3) \cap
W^{1,q}(\mathbb{T}^3)$ and strictly positive kinetic energy, proving non-vacuity of both parts
of Theorem 3 (`inviscid_limit_besov_family` and `inviscid_limit_sobolev_family`).

## Source correspondence

* Section 1 (`main.tex`, lines 218–238):
  * Spatial regularity of $v_0$: `memTorusBesov_shearVec3`, `memTorusW1p_shearVec3`.
  * Leray–Hopf Navier–Stokes witness: `isLerayHopfWeakSolution_shearFlowDecay`.
  * Uniform space-time Besov and Sobolev bounds: `memSpaceTimeBesov_shearFlowDecay`,
    `memSpaceTimeW1p_shearFlowDecay`.
  * Theorem 3 non-vacuity witnesses: `inviscid_limit_besov_shearFlowDecay`,
    `inviscid_limit_sobolev_shearFlowDecay`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04410

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Differential and Energy Identities for `shearVec3` -/

private lemma shearFlowDecay_eq_fun (ν t : ℝ) :
    shearFlowDecay ν t = fun z ↦ Real.exp (-ν * t) • shearVec3 z :=
  funext (shearFlowDecay_apply ν t)

private lemma uncurry_shearFlowDecay_eq (ν : ℝ) :
    Function.uncurry (shearFlowDecay ν) =
      fun p : ℝ × Torus3 ↦ Real.exp (-ν * p.1) • shearVec3 p.2 :=
  funext fun p ↦ shearFlowDecay_apply ν p.1 p.2

private lemma shearVec3_norm_sq_pos : 0 < ∫ z, ‖shearVec3 z‖ ^ 2 ∂μT := by
  have hsh_sm := (isSmoothDivFree_iff.1 isSmoothDivFree_shearVec3).1
  have hvec2 (r : ℝ) : ‖(WithLp.toLp 2 ![0, r, 0] : Vec3)‖ = |r| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  rw [integral_μT_real]
  refine mul_pos (pow_pos Real.two_pi_pos 3) ?_
  have h1 : ‖shearVec3 (toTorus3 (EuclideanSpace.single 0 (Real.pi / 2)))‖ ^ 2 ≠ 0 := by
    rw [← periodicLift_apply shearVec3 _, periodicLift_shearVec3, hvec2]; simp
  exact (hsh_sm.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (.of_compactSpace _) (fun _ ↦ sq_nonneg _) h1

private lemma torusSpatialGrad_shearVec3_lift (x : Vec3) (i j : Fin 3) :
    torusSpatialGrad shearVec3 (toTorus3 x) (i, j) =
      if i = 1 ∧ j = 0 then Real.cos (x 0) else 0 := by
  rw [torusSpatialGrad_apply, torusPartialDeriv_periodicLift]
  have hcoord : periodicLift (fun w ↦ shearVec3 w i) =
      fun y : Vec3 ↦ (WithLp.toLp 2 ![0, Real.sin (y 0), 0] : Vec3) i := by
    ext y; rw [periodicLift_apply, ← periodicLift_apply shearVec3 y, periodicLift_shearVec3]
  rw [hcoord]
  by_cases hi : i = 1
  · subst hi
    have hf : (fun y : Vec3 ↦ (WithLp.toLp 2 ![0, Real.sin (y 0), 0] : Vec3) 1) =
        Real.sin ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) := rfl
    have hfd : HasFDerivAt (Real.sin ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)))
        (Real.cos (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
      (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    rw [hf, hfd.fderiv]
    fin_cases j <;> simp
  · have hzero : (fun y : Vec3 ↦ (WithLp.toLp 2 ![0, Real.sin (y 0), 0] : Vec3) i) = 0 := by
      ext y; fin_cases i <;> [simp; exact absurd rfl hi; simp]
    rw [hzero]; simp [hi]

private lemma norm_sq_torusSpatialGrad_shearVec3_eq_shift (z : Torus3) :
    ‖torusSpatialGrad shearVec3 z‖ ^ 2 =
      ‖shearVec3 (z + toTorus3 (EuclideanSpace.single 0 (Real.pi / 2)))‖ ^ 2 := by
  obtain ⟨x, rfl⟩ : ∃ x : Vec3, toTorus3 x = z := ⟨principalLift z, toTorus3_principalLift z⟩
  rw [← map_add, ← periodicLift_apply shearVec3 _, periodicLift_shearVec3,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [torusSpatialGrad_shearVec3_lift]
  have hpi : ((x + EuclideanSpace.single (0 : Fin 3) (Real.pi / 2)) 0) = x 0 + Real.pi / 2 := by
    simp
  rw [hpi, Real.sin_add_pi_div_two]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma integral_norm_sq_torusSpatialGrad_shearVec3 :
    ∫ z, ‖torusSpatialGrad shearVec3 z‖ ^ 2 ∂μT = ∫ z, ‖shearVec3 z‖ ^ 2 ∂μT := by
  simp_rw [norm_sq_torusSpatialGrad_shearVec3_eq_shift]
  exact integral_add_right_eq_self (fun z ↦ ‖shearVec3 z‖ ^ 2)
    (toTorus3 (EuclideanSpace.single 0 (Real.pi / 2)))

private lemma torusMatDiv_torusSpatialGrad_shearVec3 (z : Torus3) :
    torusMatDiv (torusSpatialGrad shearVec3) z = - shearVec3 z := by
  obtain ⟨x, rfl⟩ : ∃ x : Vec3, toTorus3 x = z := ⟨principalLift z, toTorus3_principalLift z⟩
  ext i
  rw [torusMatDiv_apply, PiLp.neg_apply, ← periodicLift_apply shearVec3 x, periodicLift_shearVec3]
  have hterm (j : Fin 3) :
      torusPartialDeriv j (fun w ↦ torusSpatialGrad shearVec3 w (i, j)) (toTorus3 x) =
        if i = 1 ∧ j = 0 then - Real.sin (x 0) else 0 := by
    rw [torusPartialDeriv_periodicLift]
    have hl : periodicLift (fun w ↦ torusSpatialGrad shearVec3 w (i, j)) =
        fun y : Vec3 ↦ if i = 1 ∧ j = 0 then Real.cos (y 0) else 0 := by
      ext y; rw [periodicLift_apply]; exact torusSpatialGrad_shearVec3_lift y i j
    rw [hl]
    by_cases hij : i = 1 ∧ j = 0
    · rcases hij with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have hfd : HasFDerivAt (Real.cos ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)))
          ((- Real.sin (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
        (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
      change fderiv ℝ (Real.cos ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) x
          (EuclideanSpace.single 0 1) = _
      rw [hfd.fderiv]; simp
    · simp only [hij, ↓reduceIte]; simp
  simp_rw [hterm]
  fin_cases i <;> simp

private lemma torusMatDiv_outerVec3_shearVec3 (z : Torus3) :
    torusMatDiv (fun w ↦ outerVec3 (shearVec3 w) (shearVec3 w)) z = 0 := by
  obtain ⟨x, rfl⟩ : ∃ x : Vec3, toTorus3 x = z := ⟨principalLift z, toTorus3_principalLift z⟩
  ext i
  rw [torusMatDiv_apply, PiLp.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [torusPartialDeriv_periodicLift,
    show periodicLift (fun w ↦ outerVec3 (shearVec3 w) (shearVec3 w) (i, j)) =
      fun y : Vec3 ↦ periodicLift shearVec3 y i * periodicLift shearVec3 y j from
        funext fun _ ↦ by simp [periodicLift_apply]]
  simp_rw [periodicLift_shearVec3]
  by_cases hij : i = 1 ∧ j = 1
  · rcases hij with ⟨rfl, rfl⟩
    have hs : HasFDerivAt (Real.sin ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)))
        ((Real.cos (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
      (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    have hfd : HasFDerivAt (fun y : Vec3 ↦ Real.sin (y 0) * Real.sin (y 0)) _ x := hs.mul hs
    change fderiv ℝ (fun y : Vec3 ↦ Real.sin (y 0) * Real.sin (y 0)) x
        (EuclideanSpace.single 1 1) = 0
    rw [hfd.fderiv]; simp
  · fin_cases i <;> fin_cases j <;> (try exact absurd ⟨rfl, rfl⟩ hij) <;> simp

private lemma torusSpatialGrad_smul_smooth {c : ℝ} {u : Torus3 → Vec3} (hu : IsSmoothTorus u)
    (z : Torus3) :
    torusSpatialGrad (fun w ↦ c • u w) z = c • torusSpatialGrad u z := by
  ext ⟨i, j⟩
  rw [PiLp.smul_apply, smul_eq_mul, torusSpatialGrad_apply, torusSpatialGrad_apply,
    torusPartialDeriv_def, torusPartialDeriv_def]
  have hd : DifferentiableAt ℝ (fun h : Vec3 ↦ u (z + toTorus3 h) i) 0 := by
    have hl : (fun h : Vec3 ↦ u (z + toTorus3 h) i) =
        fun h : Vec3 ↦ periodicLift (fun w ↦ u w i) (principalLift z + h) := by
      ext h; simp [periodicLift_apply, map_add, toTorus3_principalLift]
    rw [hl]
    exact ((isSmoothTorus_iff.1 (hu.coord i)).differentiable (by simp)).differentiableAt.comp 0
      ((differentiableAt_const _).add differentiableAt_id)
  change fderiv ℝ (fun h : Vec3 ↦ c * u (z + toTorus3 h) i) 0 (EuclideanSpace.single j 1) = _
  rw [show (fun h : Vec3 ↦ c * u (z + toTorus3 h) i) =
      c • fun h : Vec3 ↦ u (z + toTorus3 h) i from rfl,
    (hd.hasFDerivAt.const_smul c).fderiv, smul_apply, smul_eq_mul]

private lemma isSmoothDivFree_smul_shearVec3 (c : ℝ) :
    IsSmoothDivFree (fun z ↦ c • shearVec3 z) := by
  have hsh := isSmoothDivFree_shearVec3
  obtain ⟨hsh_sm, hsh_div⟩ := isSmoothDivFree_iff.1 hsh
  refine isSmoothDivFree_iff.2 ⟨hsh_sm.smul c, fun z ↦ ?_⟩
  rw [torusDiv_def]
  have hpart (i : Fin 3) :
      torusPartialDeriv i (fun w ↦ (c • shearVec3 w) i) z =
        c * torusPartialDeriv i (fun w ↦ shearVec3 w i) z := by
    have hgrad := torusSpatialGrad_smul_smooth (c := c) hsh_sm z
    have he := congrArg (fun M : Mat3 ↦ M (i, i)) hgrad
    simpa [torusSpatialGrad_apply, PiLp.smul_apply, smul_eq_mul] using he
  simp_rw [hpart, ← Finset.mul_sum, ← torusDiv_def, hsh_div z, mul_zero]

/-! ### 2. Spatial Besov and Sobolev Regularity of `shearVec3` -/

/-- `shearVec3` lies in $B^\beta_{q,\infty}(\mathbb{T}^3)$ for every $q \in [1, \infty]$ and
$\beta \in [0, 1]$. -/
theorem memTorusBesov_shearVec3 {q : ℝ≥0∞} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    MemTorusBesov q β shearVec3 := by
  have hsh_sm := (isSmoothDivFree_iff.1 isSmoothDivFree_shearVec3).1
  have hvec2 (r : ℝ) : ‖(WithLp.toLp 2 ![0, r, 0] : Vec3)‖ = |r| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hsin_lip (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ Real.differentiable_sin.differentiableAt)
      (fun z _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        rw [(Real.hasDerivAt_sin z).hasFDerivAt.fderiv]
        simpa [Real.norm_eq_abs, abs_mul] using
          mul_le_of_le_one_right (abs_nonneg v) (Real.abs_cos_le_one z)) trivial trivial
  have hsh_norm (z : Torus3) : ‖shearVec3 z‖ ≤ 1 := by
    rw [← toTorus3_principalLift z, ← periodicLift_apply shearVec3 (principalLift z),
      periodicLift_shearVec3, hvec2]
    exact Real.abs_sin_le_one _
  let C0 : ℝ := 2 * μT.real Set.univ ^ q.toReal⁻¹
  refine memTorusBesov_iff.2 ⟨hsh_sm.memLp q, C0, hasBesovBound_iff.2
    ⟨mul_nonneg zero_le_two (Real.rpow_nonneg MeasureTheory.measureReal_nonneg _), fun y ↦ ?_⟩⟩
  have hpw (z : Torus3) : ‖shearVec3 (z + toTorus3 y) - shearVec3 z‖ ≤ 2 * ‖y‖ ^ β := by
    by_cases hy1 : ‖y‖ ≤ 1
    · have hx : ‖shearVec3 (z + toTorus3 y) - shearVec3 z‖ ≤ ‖y‖ := by
        let x := principalLift z
        rw [show z + toTorus3 y = toTorus3 (x + y) by rw [map_add, toTorus3_principalLift],
          show z = toTorus3 x from (toTorus3_principalLift z).symm,
          ← periodicLift_apply shearVec3 (x + y), ← periodicLift_apply shearVec3 x,
          periodicLift_shearVec3, periodicLift_shearVec3,
          show (WithLp.toLp 2 ![0, Real.sin ((x + y) 0), 0] : Vec3) -
              WithLp.toLp 2 ![0, Real.sin (x 0), 0] =
              WithLp.toLp 2 ![0, Real.sin (x 0 + y 0) - Real.sin (x 0), 0] by
            ext i; fin_cases i <;> simp, hvec2]
        exact (hsin_lip _ _).trans (by
          rw [show (x 0 + y 0) - x 0 = y 0 by ring]; exact PiLp.norm_apply_le y 0)
      have hyβ : ‖y‖ ≤ ‖y‖ ^ β := by
        rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
        · rw [← hy0]; exact Real.rpow_nonneg le_rfl _
        · conv_lhs => rw [← Real.rpow_one ‖y‖]
          exact Real.rpow_le_rpow_of_exponent_ge hy_pos hy1 hβ1
      exact hx.trans (hyβ.trans (le_mul_of_one_le_left
        (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num)))
    · push Not at hy1
      have h1y : 1 ≤ ‖y‖ ^ β := Real.one_le_rpow hy1.le hβ0
      exact (norm_sub_le _ _).trans ((add_le_add (hsh_norm _) (hsh_norm _)).trans (by linarith))
  refine (eLpNorm_le_of_ae_bound ((hsh_sm.continuous.comp
    (continuous_id.add continuous_const)).aestronglyMeasurable.sub
    hsh_sm.continuous.aestronglyMeasurable) (Eventually.of_forall hpw)).trans_eq ?_
  dsimp only [C0]
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · simp [MeasureTheory.measureReal_def, mul_comm]
  · rw [μT_univ, μT_real_univ, ENNReal.ofReal_rpow_of_pos (pow_pos Real.two_pi_pos 3),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_pos Real.two_pi_pos 3).le _)]
    congr 1; ring

/-- `shearVec3` lies in $W^{1,q}(\mathbb{T}^3)$ for every $q \in [1, \infty]$. -/
theorem memTorusW1p_shearVec3 {q : ℝ≥0∞} : MemTorusW1p q shearVec3 :=
  have hsh_sm := (isSmoothDivFree_iff.1 isSmoothDivFree_shearVec3).1
  memTorusW1p_iff.2 ⟨hsh_sm.memLp q, torusSpatialGrad shearVec3,
    hsh_sm.hasTorusWeakGrad, hsh_sm.spatialGrad.memLp q⟩

/-! ### 3. Exact Decaying Shear Leray–Hopf Witness -/

private lemma continuous_prod_torus_of_continuous_lift' {F : Type*} [TopologicalSpace F]
    {f : ℝ → Torus3 → F} (hf : Continuous fun p : ℝ × Vec3 ↦ f p.1 (toTorus3 p.2)) :
    Continuous fun p : ℝ × Torus3 ↦ f p.1 p.2 := by
  rw [continuous_iff_continuousAt]; intro ⟨t₀, z₀⟩
  have hp0 : principalLift (0 : Torus3) = 0 := by
    rw [← principalLift_toTorus3_of_norm_lt_pi (y := 0) (by simpa using Real.pi_pos), map_zero]
  have harg : ContinuousAt
      (fun p : ℝ × Torus3 ↦ (p.1, principalLift z₀ + principalLift (p.2 - z₀))) (t₀, z₀) := by
    refine continuousAt_fst.prodMk (continuousAt_const.add (Metric.continuousAt_iff.2 fun η hη ↦
      ⟨η / (2 * Real.pi * Real.sqrt 3 + 1), div_pos hη (by positivity), fun p hp ↦ ?_⟩))
    rw [sub_self, hp0, dist_zero_right]
    have hd : ‖p.2 - z₀‖ < η / (2 * Real.pi * Real.sqrt 3 + 1) := by
      simpa [Prod.dist_eq, dist_eq_norm] using (max_lt_iff.1 (Metric.mem_ball.1 hp)).2
    calc ‖principalLift (p.2 - z₀)‖ ≤ (2 * Real.pi * Real.sqrt 3 + 1) * ‖p.2 - z₀‖ :=
          (norm_principalLift_le _).trans (by gcongr; linarith)
      _ < _ := (mul_lt_mul_of_pos_left hd (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity))
  exact ((hf.continuousAt (x := (t₀, principalLift z₀))).comp_of_eq harg (by simp [hp0])).congr
    (Eventually.of_forall fun p ↦ by simp [map_add, toTorus3_principalLift])

/-- For every `0 < T` and `0 ≤ ν`, `shearFlowDecay ν` is a Leray–Hopf weak solution of the 3D
space-periodic Navier–Stokes equations with initial datum `shearVec3`. -/
theorem isLerayHopfWeakSolution_shearFlowDecay {T ν : ℝ} (hT : 0 < T) (hν : 0 ≤ ν) :
    IsLerayHopfWeakSolution T ν shearVec3 (shearFlowDecay ν) := by
  have hsh_df := isSmoothDivFree_shearVec3
  have hsh_sm := (isSmoothDivFree_iff.1 hsh_df).1
  let G : ℝ → Torus3 → Mat3 := fun t z ↦ Real.exp (-ν * t) • torusSpatialGrad shearVec3 z
  have hG_sm (t : ℝ) : IsSmoothTorus (G t) := hsh_sm.spatialGrad.smul (Real.exp (-ν * t))
  have hG_eq (t : ℝ) : G t = torusSpatialGrad (shearFlowDecay ν t) := by
    rw [shearFlowDecay_eq_fun ν t]; ext z p
    dsimp only [G]
    rw [torusSpatialGrad_smul_smooth hsh_sm z]
  have hv_cont : Continuous (Function.uncurry (shearFlowDecay ν)) := by
    rw [uncurry_shearFlowDecay_eq]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).smul
      (hsh_sm.continuous.comp continuous_snd)
  have hG_cont : Continuous (Function.uncurry G) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).smul
      (hsh_sm.spatialGrad.continuous.comp continuous_snd)
  have hE₀ : ∫ z, ‖shearVec3 z‖ ^ 2 ∂μT = ∫ z, ‖torusSpatialGrad shearVec3 z‖ ^ 2 ∂μT :=
    integral_norm_sq_torusSpatialGrad_shearVec3.symm
  have hv_sq (t : ℝ) :
      ∫ z, ‖shearFlowDecay ν t z‖ ^ 2 ∂μT =
        Real.exp (-2 * ν * t) * ∫ z, ‖shearVec3 z‖ ^ 2 ∂μT := by
    have hpt (z : Torus3) :
        ‖shearFlowDecay ν t z‖ ^ 2 = Real.exp (-2 * ν * t) * ‖shearVec3 z‖ ^ 2 := by
      rw [shearFlowDecay_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, sq,
        ← Real.exp_add, show (-ν * t) + (-ν * t) = -2 * ν * t by ring]
    simp_rw [hpt, integral_const_mul]
  have hG_sq (t : ℝ) :
      ∫ z, ‖G t z‖ ^ 2 ∂μT = Real.exp (-2 * ν * t) * ∫ z, ‖shearVec3 z‖ ^ 2 ∂μT := by
    have hpt (z : Torus3) :
        ‖G t z‖ ^ 2 = Real.exp (-2 * ν * t) * ‖torusSpatialGrad shearVec3 z‖ ^ 2 := by
      dsimp only [G]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, sq, ← Real.exp_add,
        show (-ν * t) + (-ν * t) = -2 * ν * t by ring]
    simp_rw [hpt, integral_const_mul, hE₀]
  have hG_int : IntegrableOn (fun t ↦ ∫ z, ‖G t z‖ ^ 2 ∂μT) (Set.Ioo 0 T) volume := by
    simp_rw [hG_sq]
    exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul_const
      _).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hbd_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      MemDivFreeH (shearFlowDecay ν t) ∧ ∫ z, ‖shearFlowDecay ν t z‖ ^ 2 ∂μT ≤
        ∫ z, ‖shearVec3 z‖ ^ 2 ∂μT := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [shearFlowDecay_eq_fun ν t]
    refine ⟨(isSmoothDivFree_smul_shearVec3 (Real.exp (-ν * t))).memDivFreeH, ?_⟩
    rw [← shearFlowDecay_eq_fun ν t, hv_sq]
    exact mul_le_of_le_one_left (integral_nonneg fun _ ↦ sq_nonneg _)
      (Real.exp_le_one_iff.2 (by nlinarith [ht.1]))
  have hweak : ∀ φ : ℝ → Torus3 → Vec3, IsTestFieldT T φ →
      ∫ t in Set.Ioo 0 T, ∫ z,
        (⟪shearFlowDecay ν t z, deriv (fun s ↦ φ s z) t⟫_ℝ -
          ν * ⟪G t z, torusSpatialGrad (φ t) z⟫_ℝ +
          ⟪outerVec3 (shearFlowDecay ν t z) (shearFlowDecay ν t z),
            torusSpatialGrad (φ t) z⟫_ℝ) ∂μT =
        - ∫ z, ⟪shearVec3 z, φ 0 z⟫_ℝ ∂μT := by
    intro φ hφ
    obtain ⟨hφ_sm, ⟨T', hT'T, hφ_zero⟩, -⟩ := isTestFieldT_iff.1 hφ
    have hderiv_lift (t : ℝ) (x : Vec3) : deriv (fun s ↦ φ s (toTorus3 x)) t =
        fderiv ℝ (fun q : ℝ × Vec3 ↦ φ q.1 (toTorus3 q.2)) (t, x) (1, 0) :=
      (((hφ_sm.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
        (show HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : Vec3)) t from
          (hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
    have hd_cont : Continuous (fun p : ℝ × Torus3 ↦ deriv (fun s ↦ φ s p.2) p.1) := by
      refine continuous_prod_torus_of_continuous_lift' (f := fun t z ↦ deriv (fun s ↦ φ s z) t) ?_
      simp_rw [hderiv_lift]
      exact (ContinuousLinearMap.apply ℝ Vec3 (1, 0)).continuous.comp
        (hφ_sm.continuous_fderiv (by simp))
    have hφ_cont : Continuous (fun p : ℝ × Torus3 ↦ φ p.1 p.2) :=
      continuous_prod_torus_of_continuous_lift' (f := φ) hφ_sm.continuous
    have hout_sm : IsSmoothTorus (fun z ↦ outerVec3 (shearVec3 z) (shearVec3 z)) := by
      rw [isSmoothTorus_iff, show periodicLift (fun z ↦ outerVec3 (shearVec3 z) (shearVec3 z)) =
        fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
          periodicLift (fun w ↦ shearVec3 w p.1) x * periodicLift (fun w ↦ shearVec3 w p.2) x by
            ext x ⟨i, j⟩; simp [periodicLift_apply]]
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 × Fin 3 ↦ ℝ)).symm.contDiff.comp
        (contDiff_pi.2 fun p ↦
          (isSmoothTorus_iff.1 (hsh_sm.coord p.1)).mul (isSmoothTorus_iff.1 (hsh_sm.coord p.2)))
    have hφt_sm (t : ℝ) : IsSmoothTorus (φ t) := by
      rw [isSmoothTorus_iff, show periodicLift (φ t) =
        fun x ↦ (fun p : ℝ × Vec3 ↦ φ p.1 (toTorus3 p.2)) (t, x) from
          funext fun x ↦ periodicLift_apply _ _]
      exact hφ_sm.comp (contDiff_const.prodMk contDiff_id)
    have htime_eq (t : ℝ) :
        ∫ z, (⟪shearFlowDecay ν t z, deriv (fun s ↦ φ s z) t⟫_ℝ -
            ν * ⟪G t z, torusSpatialGrad (φ t) z⟫_ℝ +
            ⟪outerVec3 (shearFlowDecay ν t z) (shearFlowDecay ν t z),
              torusSpatialGrad (φ t) z⟫_ℝ) ∂μT =
          ∫ z, ⟪shearVec3 z, Real.exp (-ν * t) • deriv (fun s ↦ φ s z) t -
            (ν * Real.exp (-ν * t)) • φ t z⟫_ℝ ∂μT := by
      have hi1 : Integrable (fun z ↦ ⟪shearFlowDecay ν t z, deriv (fun s ↦ φ s z) t⟫_ℝ) μT :=
        ((hv_cont.comp (continuous_const.prodMk continuous_id)).inner
          (hd_cont.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hi2 : Integrable (fun z ↦ ν * ⟪G t z, torusSpatialGrad (φ t) z⟫_ℝ) μT :=
        (((hG_sm t).continuous.inner (hφt_sm t).spatialGrad.continuous).const_mul ν
          ).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hi3 : Integrable (fun z ↦
          ⟪outerVec3 (shearFlowDecay ν t z) (shearFlowDecay ν t z),
            torusSpatialGrad (φ t) z⟫_ℝ) μT :=
        (((hout_sm.smul (Real.exp (-ν * t) ^ 2)).continuous.inner
          (hφt_sm t).spatialGrad.continuous).congr (fun z ↦ by
            simp [shearFlowDecay_apply, outerVec3_smul_left, outerVec3_smul_right,
              smul_smul, sq])).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hconv0 : ∫ z, ⟪outerVec3 (shearFlowDecay ν t z) (shearFlowDecay ν t z),
          torusSpatialGrad (φ t) z⟫_ℝ ∂μT = 0 := by
        have hout_pt (z : Torus3) :
            ⟪outerVec3 (shearFlowDecay ν t z) (shearFlowDecay ν t z),
              torusSpatialGrad (φ t) z⟫_ℝ =
            Real.exp (-ν * t) ^ 2 *
              ⟪outerVec3 (shearVec3 z) (shearVec3 z), torusSpatialGrad (φ t) z⟫_ℝ := by
          rw [shearFlowDecay_apply, outerVec3_smul_left, outerVec3_smul_right, smul_smul, sq,
            real_inner_smul_left]
        simp_rw [hout_pt, integral_const_mul]
        rw [integral_inner_torusSpatialGrad_eq_neg_torusMatDiv hout_sm (hφt_sm t)]
        simp_rw [torusMatDiv_outerVec3_shearVec3, inner_zero_left, integral_zero, neg_zero,
          mul_zero]
      have hvisc : ν * ∫ z, ⟪G t z, torusSpatialGrad (φ t) z⟫_ℝ ∂μT =
          ∫ z, (ν * Real.exp (-ν * t)) * ⟪shearVec3 z, φ t z⟫_ℝ ∂μT := by
        rw [integral_inner_torusSpatialGrad_eq_neg_torusMatDiv (hG_sm t) (hφt_sm t)]
        have hG_div (z : Torus3) : torusMatDiv (G t) z = - (Real.exp (-ν * t) • shearVec3 z) := by
          ext i
          rw [torusMatDiv_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
          have hcomp (j : Fin 3) :
              torusPartialDeriv j (fun w ↦ G t w (i, j)) z =
                Real.exp (-ν * t) *
                  torusPartialDeriv j (fun w ↦ torusSpatialGrad shearVec3 w (i, j)) z := by
            have hd : DifferentiableAt ℝ (fun h : Vec3 ↦
                torusSpatialGrad shearVec3 (z + toTorus3 h) (i, j)) 0 := by
              have hl : (fun h : Vec3 ↦ torusSpatialGrad shearVec3 (z + toTorus3 h) (i, j)) =
                  fun h : Vec3 ↦ periodicLift (fun w ↦ torusSpatialGrad shearVec3 w (i, j))
                    (principalLift z + h) := by
                ext h; simp [periodicLift_apply, map_add, toTorus3_principalLift]
              rw [hl]
              exact ((isSmoothTorus_iff.1 (hsh_sm.spatialGrad.comp_clm
                (EuclideanSpace.proj (𝕜 := ℝ) (i, j)))).differentiable
                (by simp)).differentiableAt.comp
                0 ((differentiableAt_const _).add differentiableAt_id)
            rw [torusPartialDeriv_def, torusPartialDeriv_def]
            change fderiv ℝ (fun h : Vec3 ↦
                Real.exp (-ν * t) * torusSpatialGrad shearVec3 (z + toTorus3 h) (i, j)) 0
                (EuclideanSpace.single j 1) = _
            rw [show (fun h : Vec3 ↦
                Real.exp (-ν * t) * torusSpatialGrad shearVec3 (z + toTorus3 h) (i, j)) =
                Real.exp (-ν * t) •
                  (fun h : Vec3 ↦ torusSpatialGrad shearVec3 (z + toTorus3 h) (i, j)) from rfl,
              (hd.hasFDerivAt.const_smul (Real.exp (-ν * t))).fderiv, smul_apply, smul_eq_mul]
          simp_rw [hcomp, ← Finset.mul_sum, ← torusMatDiv_apply,
            torusMatDiv_torusSpatialGrad_shearVec3 z, PiLp.neg_apply]
          ring
        simp_rw [hG_div, inner_neg_left, integral_neg, neg_neg, real_inner_smul_left,
          integral_const_mul]
        ring
      have hi1' : Integrable (fun z ↦
          Real.exp (-ν * t) * ⟪shearVec3 z, deriv (fun s ↦ φ s z) t⟫_ℝ) μT :=
        hi1.congr (Eventually.of_forall fun z ↦ by
          dsimp only; rw [shearFlowDecay_apply, real_inner_smul_left])
      have hi1_eq : ∫ z, ⟪shearFlowDecay ν t z, deriv (fun s ↦ φ s z) t⟫_ℝ ∂μT =
          ∫ z, Real.exp (-ν * t) * ⟪shearVec3 z, deriv (fun s ↦ φ s z) t⟫_ℝ ∂μT :=
        integral_congr_ae (Eventually.of_forall fun z ↦ by
          dsimp only; rw [shearFlowDecay_apply, real_inner_smul_left])
      have hi2' : Integrable (fun z ↦ (ν * Real.exp (-ν * t)) * ⟪shearVec3 z, φ t z⟫_ℝ) μT :=
        (((hsh_sm.continuous.inner (hφ_cont.comp (continuous_const.prodMk continuous_id))
          ).const_mul (ν * Real.exp (-ν * t)))).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hi12 : Integrable (fun z ↦ ⟪shearFlowDecay ν t z, deriv (fun s ↦ φ s z) t⟫_ℝ -
          ν * ⟪G t z, torusSpatialGrad (φ t) z⟫_ℝ) μT := hi1.sub hi2
      have hci : ∫ z, ν * ⟪G t z, torusSpatialGrad (φ t) z⟫_ℝ ∂μT =
          ν * ∫ z, ⟪G t z, torusSpatialGrad (φ t) z⟫_ℝ ∂μT :=
        integral_const_mul ν (fun z ↦ ⟪G t z, torusSpatialGrad (φ t) z⟫_ℝ)
      rw [integral_add hi12 hi3, hconv0, add_zero, integral_sub hi1 hi2, hi1_eq, hci, hvisc,
        ← integral_sub hi1' hi2']
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    simp_rw [htime_eq]
    let integrand (p : ℝ × Torus3) : ℝ := ⟪shearVec3 p.2,
      Real.exp (-ν * p.1) • deriv (fun s ↦ φ s p.2) p.1 - (ν * Real.exp (-ν * p.1)) • φ p.1 p.2⟫_ℝ
    have hint_prod : Integrable integrand ((volume.restrict (Set.Ioo 0 T)).prod μT) := by
      have hcont : Continuous integrand :=
        (hsh_sm.continuous.comp continuous_snd).inner (𝕜 := ℝ)
          (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).smul hd_cont).sub
            ((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_fst))).smul hφ_cont))
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
        hcont.continuousOn
      have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
        isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
      exact (integrable_const M).mono' hcont.aestronglyMeasurable
        ((MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem measurableSet_Ioo)).mono fun p hp ↦
            hM p ⟨Set.Ioo_subset_Icc_self hp, Set.mem_univ _⟩)
    rw [integral_integral_swap hint_prod]
    have hftc (z : Torus3) :
        ∫ t in Set.Ioo 0 T, integrand (t, z) = - ⟪shearVec3 z, φ 0 z⟫_ℝ := by
      have hφz : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s ↦ φ s z) := by
        rw [show (fun s ↦ φ s z) = fun s ↦ (fun q : ℝ × Vec3 ↦ φ q.1 (toTorus3 q.2))
          (s, principalLift z) from funext fun s ↦ by simp [toTorus3_principalLift]]
        exact hφ_sm.comp (contDiff_id.prodMk contDiff_const)
      let g : ℝ → Vec3 := fun s ↦ Real.exp (-ν * s) • φ s z
      have hg_deriv (s : ℝ) : HasDerivAt g
          (Real.exp (-ν * s) • deriv (fun r ↦ φ r z) s -
            (ν * Real.exp (-ν * s)) • φ s z) s := by
        have he : HasDerivAt (fun r ↦ Real.exp (-ν * r)) (-ν * Real.exp (-ν * s)) s :=
          (((Real.hasDerivAt_exp (-ν * s)).comp s
            ((hasDerivAt_id s).const_mul (-ν))).congr_deriv (by ring))
        have hφd : HasDerivAt (fun r ↦ φ r z) (deriv (fun r ↦ φ r z) s) s :=
          (hφz.differentiable (by simp) s).hasDerivAt
        refine (he.smul hφd).congr_deriv ?_
        rw [sub_eq_add_neg]; module
      have hint_iv : IntervalIntegrable (fun s ↦
          Real.exp (-ν * s) • deriv (fun r ↦ φ r z) s - (ν * Real.exp (-ν * s)) • φ s z)
          volume 0 T :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
          (hφz.continuous_deriv (by simp))).sub
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).smul
            (hφz.continuous))).intervalIntegrable 0 T
      let Lz : Vec3 →L[ℝ] ℝ := innerSL ℝ (shearVec3 z)
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
      change (∫ s in (0 : ℝ)..T, Lz (Real.exp (-ν * s) • deriv (fun r ↦ φ r z) s -
          (ν * Real.exp (-ν * s)) • φ s z)) = - ⟪shearVec3 z, φ 0 z⟫_ℝ
      rw [Lz.intervalIntegral_comp_comm hint_iv,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s) hint_iv]
      have hgT : g T = 0 := by simp [g, hφ_zero T hT'T.le z]
      have hg0 : g 0 = φ 0 z := by simp [g]
      rw [hgT, hg0, zero_sub, map_neg]; rfl
    simp_rw [show ∀ (y : Torus3) (x : ℝ), ⟪shearVec3 y,
        Real.exp (-ν * x) • deriv (fun s ↦ φ s y) x -
          (ν * Real.exp (-ν * x)) • φ x y⟫_ℝ = integrand (x, y) from fun _ _ ↦ rfl,
      hftc, integral_neg]
  have hen_ineq : ∀ t ∈ Set.Icc 0 T, MemDivFreeH (shearFlowDecay ν t) ∧
      (1 / 2 : ℝ) * (∫ z, ‖shearFlowDecay ν t z‖ ^ 2 ∂μT) +
          ν * ∫ τ in Set.Ioo 0 t, (∫ z, ‖G τ z‖ ^ 2 ∂μT) ≤
        (1 / 2 : ℝ) * (∫ z, ‖shearVec3 z‖ ^ 2 ∂μT) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [shearFlowDecay_eq_fun ν t]
      exact (isSmoothDivFree_smul_shearVec3 (Real.exp (-ν * t))).memDivFreeH
    · rw [hv_sq]
      simp_rw [hG_sq]
      rcases eq_or_lt_of_le hν with rfl | hν_pos
      · simp
      · have hint_exp : IntervalIntegrable (fun τ ↦ Real.exp (-2 * ν * τ)) volume 0 t :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
        have hd (τ : ℝ) : HasDerivAt (fun s ↦ -(1 / (2 * ν)) * Real.exp (-2 * ν * s))
            (Real.exp (-2 * ν * τ)) τ := by
          have he : HasDerivAt (fun s ↦ Real.exp (-2 * ν * s))
              (-2 * ν * Real.exp (-2 * ν * τ)) τ :=
            ((Real.hasDerivAt_exp (-2 * ν * τ)).comp τ
              ((hasDerivAt_id τ).const_mul (-2 * ν))).congr_deriv (by ring)
          refine (he.const_mul (-(1 / (2 * ν)))).congr_deriv ?_
          field_simp [hν_pos.ne']
        have h_ftc : ∫ τ in Set.Ioo 0 t, Real.exp (-2 * ν * τ) =
            (1 - Real.exp (-2 * ν * t)) / (2 * ν) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ) hint_exp]
          simp only [mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
          field_simp [hν_pos.ne']; ring
        rw [integral_mul_const, h_ftc]
        have hcancel : ν * ((1 - Real.exp (-2 * ν * t)) / (2 * ν) * ∫ z, ‖shearVec3 z‖ ^ 2 ∂μT) =
            (1 / 2 : ℝ) * (1 - Real.exp (-2 * ν * t)) * ∫ z, ‖shearVec3 z‖ ^ 2 ∂μT := by
          field_simp [hν_pos.ne']
        linarith
  have hinit : Tendsto (fun t ↦ ∫ z, ‖shearFlowDecay ν t z - shearVec3 z‖ ^ 2 ∂μT)
      (𝓝[>] 0) (𝓝 0) := by
    have hpt (t : ℝ) (z : Torus3) :
        ‖shearFlowDecay ν t z - shearVec3 z‖ ^ 2 =
          (Real.exp (-ν * t) - 1) ^ 2 * ‖shearVec3 z‖ ^ 2 := by
      rw [shearFlowDecay_apply, show Real.exp (-ν * t) • shearVec3 z - shearVec3 z =
          (Real.exp (-ν * t) - 1) • shearVec3 z by rw [sub_smul, one_smul],
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp_rw [hpt, integral_const_mul]
    have ht0 : ContinuousAt
        (fun t : ℝ ↦ (Real.exp (-ν * t) - 1) ^ 2 * ∫ z, ‖shearVec3 z‖ ^ 2 ∂μT) 0 :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const).pow
        2).continuousAt.mul continuousAt_const
    simpa using ht0.tendsto.mono_left nhdsWithin_le_nhds
  refine isLerayHopfWeakSolution_iff.2 ⟨hsh_df.memDivFreeH, hv_cont.aestronglyMeasurable,
    ⟨∫ z, ‖shearVec3 z‖ ^ 2 ∂μT, hbd_ae⟩, ⟨G, hG_cont.aestronglyMeasurable,
      ae_of_all _ fun t ↦ ⟨?_, (hG_sm t).memLp 2⟩, hG_int, hweak, hen_ineq⟩, hinit⟩
  rw [hG_eq t, shearFlowDecay_eq_fun ν t]
  exact (hsh_sm.smul (Real.exp (-ν * t))).hasTorusWeakGrad

/-! ### 4. Uniform-in-Viscosity Regularity and Non-Vacuity for Theorem 3 -/

private lemma eLpNorm_smul_le_of_nonneg_le_one {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {q : ℝ≥0∞} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (f : Torus3 → F) :
    eLpNorm (fun z ↦ c • f z) q μT ≤ eLpNorm f q μT := by
  calc eLpNorm (fun z ↦ c • f z) q μT
      = eLpNorm (c • f) q μT := rfl
    _ = ‖c‖ₑ * eLpNorm f q μT := eLpNorm_const_smul c f q μT
    _ ≤ 1 * eLpNorm f q μT := mul_le_mul_of_nonneg_right
        (by rw [Real.eNorm_of_nonneg hc0]; exact ENNReal.ofReal_le_one.2 hc1) bot_le
    _ = eLpNorm f q μT := one_mul _

private lemma torusBesovNorm_smul_le {q : ℝ≥0∞} {β c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {u : Torus3 → Vec3} (hu : MemTorusBesov q β u) :
    MemTorusBesov q β (fun z ↦ c • u z) ∧
      torusBesovNorm q β (fun z ↦ c • u z) ≤ torusBesovNorm q β u := by
  have hu_sm : MemLp (fun z ↦ c • u z) q μT := (memTorusBesov_iff.1 hu).1.const_smul c
  have hhas : HasBesovBound q β (fun z ↦ c • u z) (besovSeminorm q β u) := by
    refine hasBesovBound_iff.2 ⟨besovSeminorm_nonneg q β u, fun y ↦ ?_⟩
    have hsub : (fun z ↦ c • u (z + toTorus3 y) - c • u z) =
        fun z ↦ c • (u (z + toTorus3 y) - u z) := funext fun z ↦ (smul_sub _ _ _).symm
    rw [hsub]
    exact (eLpNorm_smul_le_of_nonneg_le_one hc0 hc1 _).trans
      ((hasBesovBound_iff.1 hu.hasBesovBound).2 y)
  have hmem : MemTorusBesov q β (fun z ↦ c • u z) :=
    memTorusBesov_iff.2 ⟨hu_sm, besovSeminorm q β u, hhas⟩
  have hlp_le : (eLpNorm (fun z ↦ c • u z) q μT).toReal ≤ (eLpNorm u q μT).toReal :=
    ENNReal.toReal_mono (memTorusBesov_iff.1 hu).1.eLpNorm_lt_top.ne
      (eLpNorm_smul_le_of_nonneg_le_one hc0 hc1 _)
  have hsem_le : besovSeminorm q β (fun z ↦ c • u z) ≤ besovSeminorm q β u := by
    rw [besovSeminorm_def]
    exact csInf_le ⟨0, fun _ h ↦ (hasBesovBound_iff.1 h).1⟩ hhas
  rw [torusBesovNorm_def, torusBesovNorm_def]
  exact ⟨hmem, add_le_add hlp_le hsem_le⟩

private lemma torusW1pNorm_smul_smooth_le {q : ℝ≥0∞} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {u : Torus3 → Vec3} (hu : IsSmoothTorus u) :
    MemTorusW1p q (fun z ↦ c • u z) ∧ torusW1pNorm q (fun z ↦ c • u z) ≤ torusW1pNorm q u := by
  have hu_sm := hu.smul c
  have hmem : MemTorusW1p q (fun z ↦ c • u z) :=
    memTorusW1p_iff.2 ⟨hu_sm.memLp q, torusSpatialGrad (fun z ↦ c • u z),
      hu_sm.hasTorusWeakGrad, hu_sm.spatialGrad.memLp q⟩
  have h1 : (eLpNorm (fun z ↦ c • u z) q μT).toReal ≤ (eLpNorm u q μT).toReal :=
    ENNReal.toReal_mono (hu.memLp q).eLpNorm_lt_top.ne (eLpNorm_smul_le_of_nonneg_le_one hc0 hc1 _)
  have h2 : (eLpNorm (torusWeakGrad (fun z ↦ c • u z)) q μT).toReal ≤
      (eLpNorm (torusWeakGrad u) q μT).toReal := by
    have hae1 : torusWeakGrad (fun z ↦ c • u z) =ᵐ[μT] fun z ↦ c • torusSpatialGrad u z :=
      (torusWeakGrad_ae_eq hu_sm.hasTorusWeakGrad).trans
        (Eventually.of_forall fun z ↦ torusSpatialGrad_smul_smooth hu z)
    have hae2 : torusWeakGrad u =ᵐ[μT] torusSpatialGrad u := torusWeakGrad_ae_eq hu.hasTorusWeakGrad
    rw [eLpNorm_congr_ae hae1, eLpNorm_congr_ae hae2]
    exact ENNReal.toReal_mono (hu.spatialGrad.memLp q).eLpNorm_lt_top.ne
      (eLpNorm_smul_le_of_nonneg_le_one hc0 hc1 _)
  rw [torusW1pNorm_def, torusW1pNorm_def]
  exact ⟨hmem, add_le_add h1 h2⟩

/-- Uniform-in-viscosity $L^p(0, T; B^\beta_{q,\infty}(\mathbb{T}^3))$ membership and norm bound
for `shearFlowDecay ν` (`0 ≤ ν`, `0 < T`, `1 ≤ p`, `1 ≤ q < ∞`, `0 ≤ β ≤ 1`). -/
theorem memSpaceTimeBesov_shearFlowDecay {T ν : ℝ} (hT : 0 < T) (hν : 0 ≤ ν)
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    MemSpaceTimeBesov T p q β (shearFlowDecay ν) ∧
      spaceTimeBesovNorm T p q β (shearFlowDecay ν) ≤
        T ^ p.toReal⁻¹ * torusBesovNorm q β shearVec3 := by
  have hsh_sm := (isSmoothDivFree_iff.1 isSmoothDivFree_shearVec3).1
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hsh_bes : MemTorusBesov q β shearVec3 := memTorusBesov_shearVec3 hβ0 hβ1
  let B0 : ℝ := torusBesovNorm q β shearVec3
  have hB0 : 0 ≤ B0 := torusBesovNorm_nonneg q β shearVec3
  have h_ae : ∀ᵐ t ∂μI, MemTorusBesov q β (shearFlowDecay ν t) ∧
      torusBesovNorm q β (shearFlowDecay ν t) ≤ B0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h0 : 0 ≤ Real.exp (-ν * t) := Real.exp_nonneg _
    have h1 : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    rw [shearFlowDecay_eq_fun ν t]
    exact torusBesovNorm_smul_le h0 h1 hsh_bes
  have hv_meas : AEStronglyMeasurable (Function.uncurry (shearFlowDecay ν)) (μI.prod μT) := by
    rw [uncurry_shearFlowDecay_eq]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).smul
      (hsh_sm.continuous.comp continuous_snd)).aestronglyMeasurable
  have hbn_meas : AEStronglyMeasurable (fun t ↦ torusBesovNorm q β (shearFlowDecay ν t)) μI :=
    aestronglyMeasurable_torusBesovNorm hq1 hq_top β hv_meas
  have hbn_lp : MemLp (fun t ↦ torusBesovNorm q β (shearFlowDecay ν t)) p μI :=
    (memLp_const B0).mono hbn_meas (h_ae.mono fun _ h ↦ by
      rw [Real.norm_of_nonneg (torusBesovNorm_nonneg _ _ _), Real.norm_of_nonneg hB0]; exact h.2)
  have hμI_ne0 : μI ≠ 0 := by
    intro hzero
    have h0 : μI Set.univ = 0 := by simp [hzero]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero] at h0
    exact (ENNReal.ofReal_pos.2 hT).ne' h0
  have hnorm_le : spaceTimeBesovNorm T p q β (shearFlowDecay ν) ≤ T ^ p.toReal⁻¹ * B0 := by
    rw [spaceTimeBesovNorm_def]
    have hle : eLpNorm (fun t ↦ torusBesovNorm q β (shearFlowDecay ν t)) p μI ≤
        eLpNorm (fun _ : ℝ ↦ B0) p μI :=
      eLpNorm_mono_ae hbn_meas (h_ae.mono fun _ ht ↦ by
        rw [Real.norm_of_nonneg (torusBesovNorm_nonneg _ _ _), Real.norm_of_nonneg hB0]; exact ht.2)
    have hconst : eLpNorm (fun _ : ℝ ↦ B0) p μI = ENNReal.ofReal (T ^ p.toReal⁻¹ * B0) := by
      rw [eLpNorm_const B0 (zero_lt_one.trans_le hp1).ne' hμI_ne0]
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul
        (Real.rpow_nonneg hT.le _), mul_comm, Real.eNorm_of_nonneg hB0,
        ENNReal.ofReal_rpow_of_pos hT, one_div]
    have h1 := ENNReal.toReal_mono (hconst ▸ ENNReal.ofReal_ne_top) (hle.trans_eq hconst)
    rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hT.le _) hB0)] at h1
  exact ⟨memSpaceTimeBesov_iff.2 ⟨hv_meas, h_ae.mono fun _ h ↦ h.1, hbn_lp⟩, hnorm_le⟩

/-- Uniform-in-viscosity $L^r(0, T; W^{1,q}(\mathbb{T}^3))$ membership and norm bound
for `shearFlowDecay ν` (`0 ≤ ν`, `0 < T`, `1 ≤ r`). -/
theorem memSpaceTimeW1p_shearFlowDecay {T ν : ℝ} (hT : 0 < T) (hν : 0 ≤ ν)
    {r q : ℝ≥0∞} (hr1 : 1 ≤ r) :
    MemSpaceTimeW1p T r q (shearFlowDecay ν) ∧
      spaceTimeW1pNorm T r q (shearFlowDecay ν) ≤ T ^ r.toReal⁻¹ * torusW1pNorm q shearVec3 := by
  have hsh_sm := (isSmoothDivFree_iff.1 isSmoothDivFree_shearVec3).1
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let B0 : ℝ := torusW1pNorm q shearVec3
  have hB0 : 0 ≤ B0 := torusW1pNorm_nonneg q shearVec3
  have h_ae : ∀ᵐ t ∂μI, MemTorusW1p q (shearFlowDecay ν t) ∧
      torusW1pNorm q (shearFlowDecay ν t) ≤ B0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h0 : 0 ≤ Real.exp (-ν * t) := Real.exp_nonneg _
    have h1 : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    rw [shearFlowDecay_eq_fun ν t]
    exact torusW1pNorm_smul_smooth_le h0 h1 hsh_sm
  have hv_meas : AEStronglyMeasurable (Function.uncurry (shearFlowDecay ν)) (μI.prod μT) := by
    rw [uncurry_shearFlowDecay_eq]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).smul
      (hsh_sm.continuous.comp continuous_snd)).aestronglyMeasurable
  have hwn_eq : ∀ᵐ t ∂μI,
      torusW1pNorm q (shearFlowDecay ν t) = Real.exp (-ν * t) * torusW1pNorm q shearVec3 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
    have hc0 : 0 ≤ Real.exp (-ν * t) := Real.exp_nonneg _
    have h1 : eLpNorm (shearFlowDecay ν t) q μT = ENNReal.ofReal (Real.exp (-ν * t)) *
        eLpNorm shearVec3 q μT := by
      rw [shearFlowDecay_eq_fun ν t]
      change eLpNorm (Real.exp (-ν * t) • shearVec3) q μT = _
      rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hc0]
    have h2 : eLpNorm (torusWeakGrad (shearFlowDecay ν t)) q μT =
        ENNReal.ofReal (Real.exp (-ν * t)) * eLpNorm (torusWeakGrad shearVec3) q μT := by
      have hae1 : torusWeakGrad (shearFlowDecay ν t) =ᵐ[μT]
          fun z ↦ Real.exp (-ν * t) • torusSpatialGrad shearVec3 z := by
        rw [shearFlowDecay_eq_fun ν t]
        exact (torusWeakGrad_ae_eq (hsh_sm.smul _).hasTorusWeakGrad).trans
          (Eventually.of_forall fun z ↦ torusSpatialGrad_smul_smooth hsh_sm z)
      have hae2 : torusWeakGrad shearVec3 =ᵐ[μT] torusSpatialGrad shearVec3 :=
        torusWeakGrad_ae_eq hsh_sm.hasTorusWeakGrad
      rw [eLpNorm_congr_ae hae1, eLpNorm_congr_ae hae2]
      change eLpNorm (Real.exp (-ν * t) • torusSpatialGrad shearVec3) q μT = _
      rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hc0]
    rw [torusW1pNorm_def, torusW1pNorm_def, h1, h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc0]
    ring
  have hwn_meas : AEStronglyMeasurable (fun t ↦ torusW1pNorm q (shearFlowDecay ν t)) μI :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul_const
      B0).aestronglyMeasurable.congr (hwn_eq.mono fun _ ht ↦ ht.symm)
  have hwn_lp : MemLp (fun t ↦ torusW1pNorm q (shearFlowDecay ν t)) r μI :=
    (memLp_const B0).mono hwn_meas (h_ae.mono fun _ h ↦ by
      rw [Real.norm_of_nonneg (torusW1pNorm_nonneg _ _), Real.norm_of_nonneg hB0]; exact h.2)
  have hμI_ne0 : μI ≠ 0 := by
    intro hzero
    have h0 : μI Set.univ = 0 := by simp [hzero]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero] at h0
    exact (ENNReal.ofReal_pos.2 hT).ne' h0
  have hnorm_le : spaceTimeW1pNorm T r q (shearFlowDecay ν) ≤ T ^ r.toReal⁻¹ * B0 := by
    rw [spaceTimeW1pNorm_def]
    have hle : eLpNorm (fun t ↦ torusW1pNorm q (shearFlowDecay ν t)) r μI ≤
        eLpNorm (fun _ : ℝ ↦ B0) r μI :=
      eLpNorm_mono_ae hwn_meas (h_ae.mono fun _ ht ↦ by
        rw [Real.norm_of_nonneg (torusW1pNorm_nonneg _ _), Real.norm_of_nonneg hB0]; exact ht.2)
    have hconst : eLpNorm (fun _ : ℝ ↦ B0) r μI = ENNReal.ofReal (T ^ r.toReal⁻¹ * B0) := by
      rw [eLpNorm_const B0 (zero_lt_one.trans_le hr1).ne' hμI_ne0]
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul
        (Real.rpow_nonneg hT.le _), mul_comm, Real.eNorm_of_nonneg hB0,
        ENNReal.ofReal_rpow_of_pos hT, one_div]
    have h1 := ENNReal.toReal_mono (hconst ▸ ENNReal.ofReal_ne_top) (hle.trans_eq hconst)
    rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hT.le _) hB0)] at h1
  exact ⟨memSpaceTimeW1p_iff.2 ⟨hv_meas, h_ae.mono fun _ h ↦ h.1, hwn_lp⟩, hnorm_le⟩

/-- Non-vacuity witness for Theorem 3 (`thm:3`, Besov case) on `shearFlowDecay` with nontrivial
initial datum `shearVec3 ∈ H ∩ B^β_{2/(1-α), ∞}`. -/
theorem inviscid_limit_besov_shearFlowDecay {T α β : ℝ} (hT : 0 < T) (hα13 : 1 / 3 < α)
    (hαβ : α < β) (hβ1 : β < 1) :
    MemDivFreeH shearVec3 ∧
    MemTorusBesov (ENNReal.ofReal (2 / (1 - α))) β shearVec3 ∧
    0 < ∫ z, ‖shearVec3 z‖ ^ 2 ∂μT ∧
    ∀ {νs : ℕ → ℝ}, (∀ n, νs n ∈ Set.Ioc (0 : ℝ) 1) → Tendsto νs atTop (𝓝 0) →
      ∃ (φ : ℕ → ℕ) (v_lim : ℝ → Torus3 → Vec3),
        StrictMono φ ∧
        AEStronglyMeasurable (Function.uncurry v_lim)
          ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
        Tendsto (fun m ↦ eLpNorm (fun p : ℝ × Torus3 ↦
            shearFlowDecay (νs (φ m)) p.1 p.2 - v_lim p.1 p.2) 2
            ((volume.restrict (Set.Ioo 0 T)).prod μT)) atTop (𝓝 0) ∧
        (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
          Tendsto (fun m ↦ eLpNorm (fun t ↦
            Real.sqrt (∫ z, ‖shearFlowDecay (νs (φ m)) t z - v_lim t z‖ ^ 2 ∂μT))
            p (volume.restrict (Set.Ioo 0 T))) atTop (𝓝 0)) ∧
        IsWeakEulerSolution T shearVec3 v_lim ∧
        ConservesKineticEnergy T shearVec3 v_lim ∧
        ∃ vtilde : ℝ → Torus3 → Vec3,
          vtilde 0 = shearVec3 ∧
          vtilde =ᵐ[volume.restrict (Set.Ioo 0 T)] v_lim ∧
          (∀ ψ : Torus3 → Vec3, IsSmoothDivFree ψ →
            ContinuousOn (fun t ↦ ∫ z, ⟪vtilde t z, ψ z⟫_ℝ ∂μT) (Set.Icc 0 T)) ∧
          ConservesKineticEnergyEverywhere T shearVec3 vtilde := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / α) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_of_lt (by rw [one_lt_div (by linarith)]; linarith))
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 / (1 - α)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ (by linarith)]; linarith)
  refine ⟨isSmoothDivFree_shearVec3.memDivFreeH,
    memTorusBesov_shearVec3 (by linarith) hβ1.le, shearVec3_norm_sq_pos, ?_⟩
  exact inviscid_limit_besov_family (v := shearFlowDecay) hT hα13 hαβ hβ1
    (B := T ^ (ENNReal.ofReal (1 / α)).toReal⁻¹ *
      torusBesovNorm (ENNReal.ofReal (2 / (1 - α))) β shearVec3)
    (fun ν hν ↦ isLerayHopfWeakSolution_shearFlowDecay hT hν.1.le)
    (fun ν hν ↦ (memSpaceTimeBesov_shearFlowDecay hT hν.1.le hp1
      hq1 ENNReal.ofReal_ne_top (by linarith) hβ1.le).1)
    (fun ν hν ↦ (memSpaceTimeBesov_shearFlowDecay hT hν.1.le hp1
      hq1 ENNReal.ofReal_ne_top (by linarith) hβ1.le).2)

/-- Non-vacuity witness for Theorem 3 (`thm:3`, Sobolev case) on `shearFlowDecay` with nontrivial
initial datum `shearVec3 ∈ H ∩ W^{1,q}`. -/
theorem inviscid_limit_sobolev_shearFlowDecay {T q r : ℝ} (hT : 0 < T) (hq : 2 < q)
    (hr : 5 * q / (5 * q - 6) < r) :
    MemDivFreeH shearVec3 ∧
    MemTorusW1p (ENNReal.ofReal q) shearVec3 ∧
    0 < ∫ z, ‖shearVec3 z‖ ^ 2 ∂μT ∧
    ∀ {νs : ℕ → ℝ}, (∀ n, νs n ∈ Set.Ioc (0 : ℝ) 1) → Tendsto νs atTop (𝓝 0) →
      ∃ (φ : ℕ → ℕ) (v_lim : ℝ → Torus3 → Vec3),
        StrictMono φ ∧
        AEStronglyMeasurable (Function.uncurry v_lim)
          ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
        Tendsto (fun m ↦ eLpNorm (fun p : ℝ × Torus3 ↦
            shearFlowDecay (νs (φ m)) p.1 p.2 - v_lim p.1 p.2) 2
            ((volume.restrict (Set.Ioo 0 T)).prod μT)) atTop (𝓝 0) ∧
        (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
          Tendsto (fun m ↦ eLpNorm (fun t ↦
            Real.sqrt (∫ z, ‖shearFlowDecay (νs (φ m)) t z - v_lim t z‖ ^ 2 ∂μT))
            p (volume.restrict (Set.Ioo 0 T))) atTop (𝓝 0)) ∧
        IsWeakEulerSolution T shearVec3 v_lim ∧
        ConservesKineticEnergy T shearVec3 v_lim ∧
        ∃ vtilde : ℝ → Torus3 → Vec3,
          vtilde 0 = shearVec3 ∧
          vtilde =ᵐ[volume.restrict (Set.Ioo 0 T)] v_lim ∧
          (∀ ψ : Torus3 → Vec3, IsSmoothDivFree ψ →
            ContinuousOn (fun t ↦ ∫ z, ⟪vtilde t z, ψ z⟫_ℝ ∂μT) (Set.Icc 0 T)) ∧
          ConservesKineticEnergyEverywhere T shearVec3 vtilde := by
  have hr1 : 1 < r := lt_of_le_of_lt (by rw [le_div_iff₀ (by linarith)]; linarith) hr
  have hr1_e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1.le
  refine ⟨isSmoothDivFree_shearVec3.memDivFreeH, memTorusW1p_shearVec3,
    shearVec3_norm_sq_pos, ?_⟩
  exact inviscid_limit_sobolev_family (v := shearFlowDecay) hT hq hr
    (B := T ^ (ENNReal.ofReal r).toReal⁻¹ * torusW1pNorm (ENNReal.ofReal q) shearVec3)
    (fun ν hν ↦ isLerayHopfWeakSolution_shearFlowDecay hT hν.1.le)
    (fun ν hν ↦ (memSpaceTimeW1p_shearFlowDecay hT hν.1.le hr1_e).1)
    (fun ν hν ↦ (memSpaceTimeW1p_shearFlowDecay hT hν.1.le hr1_e).2)

end Papers.arxiv_2307_04410

end

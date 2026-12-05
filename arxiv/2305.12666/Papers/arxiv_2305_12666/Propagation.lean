module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Li, Ryo Ikehata, "Fast energy decay
   for wave equation with a monotone potential and an effective damping", arXiv:2305.12666,
   https://arxiv.org/abs/2305.12666. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Li and Ryo Ikehata,
"Fast energy decay for wave equation with a monotone potential and an effective damping",
arXiv:2305.12666 (v1), https://arxiv.org/abs/2305.12666.
Original paper copyright (c) 2023 Xiaoyan Li and Ryo Ikehata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2305_12666/README.md.
-/

public import Papers.arxiv_2305_12666.WellPosedness

import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Distribution.TestFunction.Prod
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.Wkp.Density

/-!
# Uniqueness of Weak Solutions, Energy Monotonicity, and Finite Speed of Propagation

Uniqueness of distributional weak solutions to the 1D damped wave equation with potential `(1.1)`
via time integration in `H¹(ℝ)` and the du Bois-Reymond lemma, energy monotonicity `E(t) ≤ E(0)`,
compactly supported smooth classical approximation, and finite speed of propagation
`u(t, x) = 0` for `|x| > R + t` (`t ≥ 0`).

## Main declarations

* `Papers.arxiv_2305_12666.IsWeakDampedWaveSol.exists_h2_timeIntegral`: time integral
  `∫₀ᵗ u(s) ds` belongs to `H²(ℝ)` and satisfies the integrated wave identity.
* `Papers.arxiv_2305_12666.IsWeakDampedWaveSol.eq_dampedWaveSol`,
  `Papers.arxiv_2305_12666.existsUnique_isWeakDampedWaveSol`: uniqueness of weak solutions.
* `Papers.arxiv_2305_12666.IsWeakDampedWaveSol.dampedWaveEnergy_le_zero`: energy monotonicity
  `E(t) ≤ E(0)` for all `t ≥ 0`.
* `Papers.arxiv_2305_12666.exists_classicalOrbit_approx_of_hasInitialSupportInBall`: approximation
  of compactly supported initial data by classical `H²(ℝ) × H¹(ℝ)` orbits supported in
  `[-(R + ε), R + ε]`.
* `Papers.arxiv_2305_12666.IsWeakDampedWaveSol.eq_zero_of_lt_abs`,
  `Papers.arxiv_2305_12666.IsWeakDampedWaveSol.ae_h1ValueL_eq_zero_of_lt_abs`,
  `Papers.arxiv_2305_12666.IsWeakDampedWaveSol.ae_h1DerivL_eq_zero_of_lt_abs`,
  `Papers.arxiv_2305_12666.IsWeakDampedWaveSol.ae_waveTimeDeriv_eq_zero_of_lt_abs`: finite speed
  of propagation `u(t, x) = 0` for `|x| > R + t`.

## Source correspondence

* `main.tex` (`arXiv:2305.12666v1`, Sections 1–2):
  - Unique weak solution and finite speed of propagation in `\label{c21}`, and
    Section 2 (line 240).

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Convolution Distributions ENNReal Gradient
  InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2305_12666

open TauCeti

local instance instFactOneLeTwoProp : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma restrict_top_volume_prop :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private abbrev castTopL2Prop :
    Lp ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) →L[ℝ]
      Lp ℝ 2 (volume : Measure ℝ) :=
  (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
    restrict_top_volume_prop).toLinearIsometry.toContinuousLinearMap

private lemma testFunction_mem_L2_prop (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    MemLp (ψ : ℝ → ℝ) 2 (volume : Measure ℝ) := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    memLp_testFunction (mu := (volume : Measure ℝ)) 2 ψ

private lemma inner_testFunction_eq_integral_prop (f : Lp ℝ 2 (volume : Measure ℝ))
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ⟪f, (testFunction_mem_L2_prop ψ).toLp ψ⟫_ℝ = ∫ x : ℝ, f x * (ψ : ℝ → ℝ) x := by
  rw [L2.inner_def]
  exact integral_congr_ae ((testFunction_mem_L2_prop ψ).coeFn_toLp.mono fun x hx ↦ by
    simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm])

private def timeOpens : Opens ℝ := ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩

private def tensorTestFunc (η : 𝓓(timeOpens, ℝ)) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    𝓓(spacetimeHalfPlane, ℝ) :=
  TestFunction.prodSMulCLM ψ
    (fun ⟨t, x⟩ ⟨hx, ht⟩ ↦ by rw [coe_spacetimeHalfPlane]; exact ⟨hx, ht⟩) η

private lemma tensorTestFunc_apply (η : 𝓓(timeOpens, ℝ)) (ψ : 𝓓((⊤ : Opens ℝ), ℝ))
    (t x : ℝ) : (tensorTestFunc η ψ : ℝ × ℝ → ℝ) (t, x) = ψ x * η t :=
  TestFunction.prodSMulCLM_apply η (p := (t, x))

private lemma deriv_fst_tensorTestFunc (η : 𝓓(timeOpens, ℝ)) (ψ : 𝓓((⊤ : Opens ℝ), ℝ))
    (t x : ℝ) :
    deriv (fun s ↦ (tensorTestFunc η ψ : ℝ × ℝ → ℝ) (s, x)) t = ψ x * deriv η t := by
  have heq : (fun s ↦ (tensorTestFunc η ψ : ℝ × ℝ → ℝ) (s, x)) = fun s ↦ ψ x * η s :=
    funext fun s ↦ tensorTestFunc_apply η ψ s x
  rw [heq]
  exact (((η.contDiff.differentiable (by simp) t).hasDerivAt).const_mul (ψ x)).deriv

private lemma deriv_snd_tensorTestFunc (η : 𝓓(timeOpens, ℝ)) (ψ : 𝓓((⊤ : Opens ℝ), ℝ))
    (t x : ℝ) :
    deriv (fun y ↦ (tensorTestFunc η ψ : ℝ × ℝ → ℝ) (t, y)) x = deriv ψ x * η t := by
  have heq : (fun y ↦ (tensorTestFunc η ψ : ℝ × ℝ → ℝ) (t, y)) = fun y ↦ ψ y * η t :=
    funext fun y ↦ tensorTestFunc_apply η ψ t y
  rw [heq]
  exact (((ψ.contDiff.differentiable (by simp) x).hasDerivAt).mul_const (η t)).deriv

private def derivTestFuncR (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) : 𝓓((⊤ : Opens ℝ), ℝ) :=
  TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ

private lemma derivTestFuncR_apply (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    derivTestFuncR ψ x = deriv ψ x := by
  have hd := ψ.contDiff.differentiable (by simp) x
  rw [derivTestFuncR, TestFunction.lineDerivCLM_apply_of_le le_top, hd.lineDeriv_eq_fderiv,
    (hasDerivAt_iff_hasFDerivAt.mp hd.hasDerivAt).fderiv, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul]

private def timePrimitiveH1 (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) (r : ℝ) :
    W1p (volume : Measure ℝ) ⊤ 2 :=
  ∫ s in (0 : ℝ)..r, u s.toNNReal

private def integratedWaveRhs (V a : ℝ → ℝ) (hV : IsMonotonePotential V)
    {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    (u₀ : W1p (volume : Measure ℝ) ⊤ 2) (u₁ : Lp ℝ 2 (volume : Measure ℝ))
    (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) (r : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  waveTimeDeriv u r.toNNReal - u₁ +
    lpInftyMulL2 (potentialLpTop V hV) (h1ValueL (timePrimitiveH1 u r)) +
    lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (u r.toNNReal) - h1ValueL u₀)

private lemma tensor_slice_pairing {V a : ℝ → ℝ} (hV : IsMonotonePotential V)
    {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) (η : 𝓓(timeOpens, ℝ))
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (τ : ℝ) :
    (∫ x : ℝ,
      (-waveTimeDeriv u τ.toNNReal x *
          deriv (fun s ↦ (tensorTestFunc η ψ : ℝ × ℝ → ℝ) (s, x)) τ +
        h1DerivL (u τ.toNNReal) x *
          deriv (fun y ↦ (tensorTestFunc η ψ : ℝ × ℝ → ℝ) (τ, y)) x +
        V x * h1ValueL (u τ.toNNReal) x * (tensorTestFunc η ψ : ℝ × ℝ → ℝ) (τ, x) +
        a x * waveTimeDeriv u τ.toNNReal x * (tensorTestFunc η ψ : ℝ × ℝ → ℝ) (τ, x))) =
    -⟪waveTimeDeriv u τ.toNNReal, (testFunction_mem_L2_prop ψ).toLp ψ⟫_ℝ * deriv η τ +
      (⟪h1DerivL (u τ.toNNReal),
          (testFunction_mem_L2_prop (derivTestFuncR ψ)).toLp (derivTestFuncR ψ)⟫_ℝ +
        ⟪lpInftyMulL2 (potentialLpTop V hV) (h1ValueL (u τ.toNNReal)),
          (testFunction_mem_L2_prop ψ).toLp ψ⟫_ℝ +
        ⟪lpInftyMulL2 (dampingLpTop a ha) (waveTimeDeriv u τ.toNNReal),
          (testFunction_mem_L2_prop ψ).toLp ψ⟫_ℝ) * η τ := by
  let ut := waveTimeDeriv u
  let Ψ := (testFunction_mem_L2_prop ψ).toLp ψ
  let Ψx := (testFunction_mem_L2_prop (derivTestFuncR ψ)).toLp (derivTestFuncR ψ)
  have i1 : ∫ x : ℝ, (-(ut τ.toNNReal x) * (ψ x * deriv η τ)) =
      -⟪ut τ.toNNReal, Ψ⟫_ℝ * deriv η τ := by
    have heq : ∀ x : ℝ, (-(ut τ.toNNReal x) * (ψ x * deriv η τ)) =
        (-deriv η τ) * (ut τ.toNNReal x * ψ x) := fun x ↦ by ring
    simp_rw [heq]
    rw [integral_const_mul, ← inner_testFunction_eq_integral_prop (ut τ.toNNReal) ψ]; ring
  have i2 : ∫ x : ℝ, h1DerivL (u τ.toNNReal) x * (deriv ψ x * η τ) =
      ⟪h1DerivL (u τ.toNNReal), Ψx⟫_ℝ * η τ := by
    have heq : ∀ x : ℝ, h1DerivL (u τ.toNNReal) x * (deriv ψ x * η τ) =
        η τ * (h1DerivL (u τ.toNNReal) x * derivTestFuncR ψ x) := fun x ↦ by
      rw [derivTestFuncR_apply]; ring
    simp_rw [heq]
    rw [integral_const_mul,
      ← inner_testFunction_eq_integral_prop (h1DerivL (u τ.toNNReal)) (derivTestFuncR ψ)]; ring
  have i3 : ∫ x : ℝ, V x * h1ValueL (u τ.toNNReal) x * (ψ x * η τ) =
      ⟪lpInftyMulL2 (potentialLpTop V hV) (h1ValueL (u τ.toNNReal)), Ψ⟫_ℝ * η τ := by
    rw [inner_testFunction_eq_integral_prop, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (potentialLpTop V hV) (h1ValueL (u τ.toNNReal)),
      potentialLpTop_ae V hV] with x hx1 hx2
    rw [hx1, hx2]; ring
  have i4 : ∫ x : ℝ, a x * ut τ.toNNReal x * (ψ x * η τ) =
      ⟪lpInftyMulL2 (dampingLpTop a ha) (ut τ.toNNReal), Ψ⟫_ℝ * η τ := by
    rw [inner_testFunction_eq_integral_prop, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (dampingLpTop a ha) (ut τ.toNNReal),
      dampingLpTop_ae a ha] with x hx1 hx2
    rw [hx1, hx2]; ring
  have int1 : Integrable (fun x : ℝ ↦ (-(ut τ.toNNReal x) * (ψ x * deriv η τ))) :=
    (((Lp.memLp (ut τ.toNNReal)).integrable_mul (testFunction_mem_L2_prop ψ)).mul_const
      (-deriv η τ)).congr (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply]; ring)
  have int2 : Integrable (fun x : ℝ ↦ h1DerivL (u τ.toNNReal) x * (deriv ψ x * η τ)) :=
    (((Lp.memLp (h1DerivL (u τ.toNNReal))).integrable_mul
      (testFunction_mem_L2_prop (derivTestFuncR ψ))).mul_const (η τ)).congr
      (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply]; rw [derivTestFuncR_apply]; ring)
  have int3 : Integrable (fun x : ℝ ↦ V x * h1ValueL (u τ.toNNReal) x * (ψ x * η τ)) := by
    refine (((Lp.memLp (lpInftyMulL2 (potentialLpTop V hV)
      (h1ValueL (u τ.toNNReal)))).integrable_mul
      (testFunction_mem_L2_prop ψ)).mul_const (η τ)).congr ?_
    filter_upwards [lpInftyMulL2_ae (potentialLpTop V hV) (h1ValueL (u τ.toNNReal)),
      potentialLpTop_ae V hV] with x hx1 hx2
    rw [Pi.mul_apply, hx1, hx2]; ring
  have int4 : Integrable (fun x : ℝ ↦ a x * ut τ.toNNReal x * (ψ x * η τ)) := by
    refine (((Lp.memLp (lpInftyMulL2 (dampingLpTop a ha) (ut τ.toNNReal))).integrable_mul
      (testFunction_mem_L2_prop ψ)).mul_const (η τ)).congr ?_
    filter_upwards [lpInftyMulL2_ae (dampingLpTop a ha) (ut τ.toNNReal),
      dampingLpTop_ae a ha] with x hx1 hx2
    rw [Pi.mul_apply, hx1, hx2]; ring
  have hrew : (fun x : ℝ ↦
      -waveTimeDeriv u τ.toNNReal x *
          deriv (fun s ↦ (tensorTestFunc η ψ : ℝ × ℝ → ℝ) (s, x)) τ +
        h1DerivL (u τ.toNNReal) x *
          deriv (fun y ↦ (tensorTestFunc η ψ : ℝ × ℝ → ℝ) (τ, y)) x +
        V x * h1ValueL (u τ.toNNReal) x * (tensorTestFunc η ψ : ℝ × ℝ → ℝ) (τ, x) +
        a x * waveTimeDeriv u τ.toNNReal x * (tensorTestFunc η ψ : ℝ × ℝ → ℝ) (τ, x)) =
      fun x : ℝ ↦ (-(ut τ.toNNReal x) * (ψ x * deriv η τ)) +
        h1DerivL (u τ.toNNReal) x * (deriv ψ x * η τ) +
        V x * h1ValueL (u τ.toNNReal) x * (ψ x * η τ) +
        a x * ut τ.toNNReal x * (ψ x * η τ) := by
    ext x
    rw [tensorTestFunc_apply, deriv_fst_tensorTestFunc, deriv_snd_tensorTestFunc]
  have hs12 := integral_add (f := fun x : ℝ ↦ (-(ut τ.toNNReal x) * (ψ x * deriv η τ)))
    (g := fun x : ℝ ↦ h1DerivL (u τ.toNNReal) x * (deriv ψ x * η τ)) int1 int2
  have hs123 := integral_add
    (f := fun x : ℝ ↦ (-(ut τ.toNNReal x) * (ψ x * deriv η τ)) +
      h1DerivL (u τ.toNNReal) x * (deriv ψ x * η τ))
    (g := fun x : ℝ ↦ V x * h1ValueL (u τ.toNNReal) x * (ψ x * η τ)) (int1.add int2) int3
  have hs1234 := integral_add
    (f := fun x : ℝ ↦ (-(ut τ.toNNReal x) * (ψ x * deriv η τ)) +
      h1DerivL (u τ.toNNReal) x * (deriv ψ x * η τ) +
      V x * h1ValueL (u τ.toNNReal) x * (ψ x * η τ))
    (g := fun x : ℝ ↦ a x * ut τ.toNNReal x * (ψ x * η τ)) ((int1.add int2).add int3) int4
  rw [hrew, hs1234, hs123, hs12, i1, i2, i3, i4]
  dsimp only [ut, Ψ, Ψx]; ring

private lemma h2TimeIntegral_test_pairing {V a : ℝ → ℝ} (hV : IsMonotonePotential V)
    {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) (ψ : 𝓓((⊤ : Opens ℝ), ℝ))
    {r : ℝ} (hr : 0 ≤ r) :
    ⟪h1DerivL (timePrimitiveH1 u r),
      (testFunction_mem_L2_prop (derivTestFuncR ψ)).toLp (derivTestFuncR ψ)⟫_ℝ =
    -⟪integratedWaveRhs V a hV ha u₀ u₁ u r, (testFunction_mem_L2_prop ψ).toLp ψ⟫_ℝ := by
  let ut := waveTimeDeriv u
  let Ψ := (testFunction_mem_L2_prop ψ).toLp ψ
  let Ψx := (testFunction_mem_L2_prop (derivTestFuncR ψ)).toLp (derivTestFuncR ψ)
  have hcont_u : Continuous (fun s : ℝ ↦ u s.toNNReal) :=
    hu.continuous.comp continuous_real_toNNReal
  have hcont_ut : Continuous (fun s : ℝ ↦ ut s.toNNReal) :=
    hu.continuous_waveTimeDeriv.comp continuous_real_toNNReal
  let g : ℝ → ℝ := fun s ↦
    ⟪h1DerivL (u s.toNNReal), Ψx⟫_ℝ +
      ⟪lpInftyMulL2 (potentialLpTop V hV) (h1ValueL (u s.toNNReal)), Ψ⟫_ℝ +
      ⟪lpInftyMulL2 (dampingLpTop a ha) (ut s.toNNReal), Ψ⟫_ℝ
  have hg_cont : Continuous g :=
    (((Continuous.inner (𝕜 := ℝ) (h1DerivL.continuous.comp hcont_u) continuous_const).add
      (Continuous.inner (𝕜 := ℝ)
        ((lpInftyMulL2 (potentialLpTop V hV)).continuous.comp (h1ValueL.continuous.comp hcont_u))
        continuous_const)).add
      (Continuous.inner (𝕜 := ℝ)
        ((lpInftyMulL2 (dampingLpTop a ha)).continuous.comp hcont_ut) continuous_const))
  let G : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, g s
  have hG_deriv : ∀ τ : ℝ, HasDerivAt G (g τ) τ := fun τ ↦
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 τ) (hg_cont.stronglyMeasurableAtFilter volume (𝓝 τ))
      hg_cont.continuousAt
  have hG_eq : ∀ τ : ℝ, 0 ≤ τ →
      G τ = ⟪h1DerivL (timePrimitiveH1 u τ), Ψx⟫_ℝ +
        ⟪lpInftyMulL2 (potentialLpTop V hV) (h1ValueL (timePrimitiveH1 u τ)), Ψ⟫_ℝ +
        ⟪lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (u τ.toNNReal) - h1ValueL u₀), Ψ⟫_ℝ := by
    intro τ hτ
    have hftc_u : ∫ s in (0 : ℝ)..τ, ut s.toNNReal = h1ValueL (u τ.toNNReal) - h1ValueL u₀ := by
      have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (f := fun s : ℝ ↦ h1ValueL (u s.toNNReal)) (f' := fun s : ℝ ↦ ut s.toNNReal)
        (a := 0) (b := τ) ((h1ValueL.continuous.comp hcont_u).continuousOn)
        (fun s hs ↦ by
          rw [min_eq_left hτ] at hs
          have hd := hu.hasDerivWithinAt_waveTimeDeriv s.toNNReal
          rw [Real.coe_toNNReal s hs.1.le] at hd
          exact hd.mono fun z hz ↦ hs.1.le.trans (le_of_lt hz))
        (hcont_ut.intervalIntegrable 0 τ)
      simpa only [Real.toNNReal_zero, hu.apply_zero] using h
    have hi1 : ⟪h1DerivL (timePrimitiveH1 u τ), Ψx⟫_ℝ =
        ∫ s in (0 : ℝ)..τ, ⟪h1DerivL (u s.toNNReal), Ψx⟫_ℝ := by
      have hc1 : h1DerivL (∫ s in (0 : ℝ)..τ, u s.toNNReal) =
          ∫ s in (0 : ℝ)..τ, h1DerivL (u s.toNNReal) :=
        (h1DerivL.intervalIntegral_comp_comm (μ := volume) (hcont_u.intervalIntegrable 0 τ)).symm
      have hc2 : (innerSL ℝ Ψx) (∫ s in (0 : ℝ)..τ, h1DerivL (u s.toNNReal)) =
          ∫ s in (0 : ℝ)..τ, (innerSL ℝ Ψx) (h1DerivL (u s.toNNReal)) :=
        ((innerSL ℝ Ψx).intervalIntegral_comp_comm (μ := volume)
          ((h1DerivL.continuous.comp hcont_u).intervalIntegrable 0 τ)).symm
      rw [real_inner_comm]
      change (innerSL ℝ Ψx) (h1DerivL (timePrimitiveH1 u τ)) = _
      rw [timePrimitiveH1, hc1, hc2]
      exact intervalIntegral.integral_congr fun s _ ↦
        (innerSL_apply_apply ℝ _ _).trans (real_inner_comm _ _)
    have hi2 : ⟪lpInftyMulL2 (potentialLpTop V hV) (h1ValueL (timePrimitiveH1 u τ)), Ψ⟫_ℝ =
        ∫ s in (0 : ℝ)..τ, ⟪lpInftyMulL2 (potentialLpTop V hV) (h1ValueL (u s.toNNReal)), Ψ⟫_ℝ := by
      have hc1 : ((lpInftyMulL2 (potentialLpTop V hV)).comp h1ValueL)
          (∫ s in (0 : ℝ)..τ, u s.toNNReal) =
          ∫ s in (0 : ℝ)..τ,
            ((lpInftyMulL2 (potentialLpTop V hV)).comp h1ValueL) (u s.toNNReal) :=
        (((lpInftyMulL2 (potentialLpTop V hV)).comp h1ValueL).intervalIntegral_comp_comm
          (μ := volume) (hcont_u.intervalIntegrable 0 τ)).symm
      have hc2 : (innerSL ℝ Ψ) (∫ s in (0 : ℝ)..τ,
            ((lpInftyMulL2 (potentialLpTop V hV)).comp h1ValueL) (u s.toNNReal)) =
          ∫ s in (0 : ℝ)..τ, (innerSL ℝ Ψ)
            (((lpInftyMulL2 (potentialLpTop V hV)).comp h1ValueL) (u s.toNNReal)) :=
        ((innerSL ℝ Ψ).intervalIntegral_comp_comm (μ := volume)
          (((lpInftyMulL2 (potentialLpTop V hV)).comp h1ValueL).continuous.comp
            hcont_u |>.intervalIntegrable 0 τ)).symm
      rw [real_inner_comm]
      change (innerSL ℝ Ψ)
        (((lpInftyMulL2 (potentialLpTop V hV)).comp h1ValueL) (timePrimitiveH1 u τ)) = _
      rw [timePrimitiveH1, hc1, hc2]
      exact intervalIntegral.integral_congr fun s _ ↦
        (innerSL_apply_apply ℝ _ _).trans (real_inner_comm _ _)
    have hi3 : ⟪lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (u τ.toNNReal) - h1ValueL u₀), Ψ⟫_ℝ =
        ∫ s in (0 : ℝ)..τ, ⟪lpInftyMulL2 (dampingLpTop a ha) (ut s.toNNReal), Ψ⟫_ℝ := by
      have hc1 : (lpInftyMulL2 (dampingLpTop a ha)) (∫ s in (0 : ℝ)..τ, ut s.toNNReal) =
          ∫ s in (0 : ℝ)..τ, (lpInftyMulL2 (dampingLpTop a ha)) (ut s.toNNReal) :=
        ((lpInftyMulL2 (dampingLpTop a ha)).intervalIntegral_comp_comm (μ := volume)
          (hcont_ut.intervalIntegrable 0 τ)).symm
      have hc2 : (innerSL ℝ Ψ) (∫ s in (0 : ℝ)..τ,
            (lpInftyMulL2 (dampingLpTop a ha)) (ut s.toNNReal)) =
          ∫ s in (0 : ℝ)..τ, (innerSL ℝ Ψ)
            ((lpInftyMulL2 (dampingLpTop a ha)) (ut s.toNNReal)) :=
        ((innerSL ℝ Ψ).intervalIntegral_comp_comm (μ := volume)
          (((lpInftyMulL2 (dampingLpTop a ha)).continuous.comp hcont_ut).intervalIntegrable
            0 τ)).symm
      rw [real_inner_comm]
      change (innerSL ℝ Ψ)
        ((lpInftyMulL2 (dampingLpTop a ha)) (h1ValueL (u τ.toNNReal) - h1ValueL u₀)) = _
      rw [← hftc_u, hc1, hc2]
      exact intervalIntegral.integral_congr fun s _ ↦
        (innerSL_apply_apply ℝ _ _).trans (real_inner_comm _ _)
    have hadd1 := intervalIntegral.integral_add (μ := volume)
      (f := fun s ↦ ⟪h1DerivL (u s.toNNReal), Ψx⟫_ℝ)
      (g := fun s ↦ ⟪lpInftyMulL2 (potentialLpTop V hV) (h1ValueL (u s.toNNReal)), Ψ⟫_ℝ)
      ((Continuous.inner (𝕜 := ℝ) (h1DerivL.continuous.comp hcont_u)
        continuous_const).intervalIntegrable 0 τ)
      ((Continuous.inner (𝕜 := ℝ)
        ((lpInftyMulL2 (potentialLpTop V hV)).continuous.comp (h1ValueL.continuous.comp hcont_u))
        continuous_const).intervalIntegrable 0 τ)
    have hadd2 := intervalIntegral.integral_add (μ := volume)
      (f := fun s ↦ ⟪h1DerivL (u s.toNNReal), Ψx⟫_ℝ +
        ⟪lpInftyMulL2 (potentialLpTop V hV) (h1ValueL (u s.toNNReal)), Ψ⟫_ℝ)
      (g := fun s ↦ ⟪lpInftyMulL2 (dampingLpTop a ha) (ut s.toNNReal), Ψ⟫_ℝ)
      (((Continuous.inner (𝕜 := ℝ) (h1DerivL.continuous.comp hcont_u) continuous_const).add
        (Continuous.inner (𝕜 := ℝ)
          ((lpInftyMulL2 (potentialLpTop V hV)).continuous.comp
            (h1ValueL.continuous.comp hcont_u)) continuous_const)).intervalIntegrable 0 τ)
      ((Continuous.inner (𝕜 := ℝ)
        ((lpInftyMulL2 (dampingLpTop a ha)).continuous.comp hcont_ut)
        continuous_const).intervalIntegrable 0 τ)
    rw [hi1, hi2, hi3]; dsimp only [G, g]; linarith
  let H : ℝ → ℝ := fun τ ↦ -⟪ut τ.toNNReal, Ψ⟫_ℝ - G τ
  have hH_cont : Continuous H :=
    (Continuous.inner (𝕜 := ℝ) hcont_ut continuous_const).neg.sub
      (intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0)
  have hdb : ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → tsupport η ⊆ Set.Ioo (0 : ℝ) (r + 1) →
      ∫ τ : ℝ, deriv η τ • H τ = 0 := by
    intro η hη hη_supp
    have hdη_cont : Continuous (deriv η) := (contDiff_infty_iff_deriv.mp hη).2.continuous
    have hη_cpt : HasCompactSupport η :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((subset_tsupport η).trans (hη_supp.trans Ioo_subset_Icc_self))
    let ηD : 𝓓(timeOpens, ℝ) := ⟨η, hη, hη_cpt, hη_supp.trans Ioo_subset_Ioi_self⟩
    have hpde := hu.distributional_eq (tensorTestFunc ηD ψ)
    simp_rw [tensor_slice_pairing hV ha u ηD ψ] at hpde
    have hη0 : ∀ τ : ℝ, τ ∉ Set.Ioo (0 : ℝ) (r + 1) → η τ = 0 := fun τ hτ ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hτ (hη_supp h)
    have hdη0 : ∀ τ : ℝ, τ ∉ Set.Ioo (0 : ℝ) (r + 1) → deriv η τ = 0 := fun τ hτ ↦ by
      have hev : η =ᶠ[𝓝 τ] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hτ (hη_supp h)
      simpa using hev.deriv_eq
    have hftc_G : ∫ τ in (0 : ℝ)..(r + 1), (g τ * η τ + G τ * deriv η τ) =
        G (r + 1) * η (r + 1) - G 0 * η 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ (hG_deriv τ).mul ((hη.differentiable (by simp) τ).hasDerivAt))
        (((hg_cont.mul hη.continuous).add
          ((intervalIntegral.continuous_primitive
            (fun a b ↦ hg_cont.intervalIntegrable a b) 0).mul hdη_cont)).intervalIntegrable
              0 (r + 1))
    rw [hη0 (r + 1) (by simp), hη0 0 (by simp), mul_zero, mul_zero, sub_zero,
      intervalIntegral.integral_add (f := fun τ ↦ g τ * η τ) (g := fun τ ↦ G τ * deriv η τ)
        ((hg_cont.mul hη.continuous).intervalIntegrable 0 (r + 1))
        (((intervalIntegral.continuous_primitive
          (fun a b ↦ hg_cont.intervalIntegrable a b) 0).mul hdη_cont).intervalIntegrable 0 (r + 1)),
      add_eq_zero_iff_eq_neg] at hftc_G
    have hIoi_eq : ∫ τ in Set.Ioi (0 : ℝ), (-⟪ut τ.toNNReal, Ψ⟫_ℝ * deriv η τ + g τ * η τ) =
        ∫ τ in (0 : ℝ)..(r + 1), (-⟪ut τ.toNNReal, Ψ⟫_ℝ * deriv η τ + g τ * η τ) := by
      rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ r + 1)]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Ioc_subset_Ioi_self fun τ hτ ↦ ?_
      have hnot : τ ∉ Set.Ioo (0 : ℝ) (r + 1) := fun h ↦ hτ.2 ⟨h.1, h.2.le⟩
      simp [hη0 τ hnot, hdη0 τ hnot]
    have hpde1 : ∫ τ in Set.Ioi (0 : ℝ), (-⟪ut τ.toNNReal, Ψ⟫_ℝ * deriv η τ + g τ * η τ) = 0 := hpde
    rw [hIoi_eq, intervalIntegral.integral_add
        (f := fun τ ↦ -⟪ut τ.toNNReal, Ψ⟫_ℝ * deriv η τ) (g := fun τ ↦ g τ * η τ)
        (((Continuous.inner (𝕜 := ℝ) hcont_ut continuous_const).neg.mul
          hdη_cont).intervalIntegrable 0 (r + 1))
        ((hg_cont.mul hη.continuous).intervalIntegrable 0 (r + 1)), hftc_G,
      ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_add
        (f := fun τ ↦ -⟪ut τ.toNNReal, Ψ⟫_ℝ * deriv η τ) (g := fun τ ↦ -(G τ * deriv η τ))
        (((Continuous.inner (𝕜 := ℝ) hcont_ut continuous_const).neg.mul
          hdη_cont).intervalIntegrable 0 (r + 1))
        (((intervalIntegral.continuous_primitive
          (fun a b ↦ hg_cont.intervalIntegrable a b) 0).mul hdη_cont).neg.intervalIntegrable
            0 (r + 1))] at hpde1
    have hfull : ∫ τ : ℝ, deriv η τ • H τ =
        ∫ τ in (0 : ℝ)..(r + 1), (-⟪ut τ.toNNReal, Ψ⟫_ℝ * deriv η τ + -(G τ * deriv η τ)) := by
      rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ r + 1), ← setIntegral_univ]
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
        (subset_univ _) fun τ hτ ↦ ?_).trans
        (setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_)
      · have hnot : τ ∉ Set.Ioo (0 : ℝ) (r + 1) := fun h ↦ hτ.2 ⟨h.1, h.2.le⟩
        simp [hdη0 τ hnot]
      · simp only [smul_eq_mul, H]; ring
    rw [hfull, hpde1]
  obtain ⟨c, hc⟩ := hH_cont.continuousOn.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero hdb
  have ht_step : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  have hstep_lt : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) < 1 := fun n ↦ by
    rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hmem0 : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) (r + 1) := fun n ↦
    ⟨by positivity, by linarith [hstep_lt n]⟩
  have hmemr : ∀ n : ℕ, r + (1 : ℝ) / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) (r + 1) := fun n ↦
    ⟨by positivity, by linarith [hstep_lt n]⟩
  have hc_eq : c = H 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hc (hmem0 n)).symm)
      (hH_cont.continuousAt.tendsto.comp ht_step)
  have hr_lim : H r = c := by
    have ht1 : Tendsto (fun n : ℕ ↦ r + (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 r) := by
      simpa using tendsto_const_nhds.add ht_step
    exact tendsto_nhds_unique (hH_cont.continuousAt.tendsto.comp ht1)
      (tendsto_const_nhds.congr fun n ↦ (hc (hmemr n)).symm)
  have hHr : -⟪ut r.toNNReal, Ψ⟫_ℝ - G r = -⟪u₁, Ψ⟫_ℝ :=
    hr_lim.trans (hc_eq.trans (by simp [H, G, ut, hu.waveTimeDeriv_zero]))
  rw [hG_eq r hr] at hHr
  dsimp only [integratedWaveRhs]
  rw [inner_add_left, inner_add_left, inner_sub_left]; linarith

private lemma h2Mk_of_weak_second_deriv (u : W1p (volume : Measure ℝ) ⊤ 2)
    (f : Lp ℝ 2 (volume : Measure ℝ))
    (hf : ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
      ⟪h1DerivL u, (testFunction_mem_L2_prop (derivTestFuncR ψ)).toLp (derivTestFuncR ψ)⟫_ℝ =
        -⟪f, (testFunction_mem_L2_prop ψ).toLp ψ⟫_ℝ) :
    ∃ w₂ : Wkp (volume : Measure ℝ) ⊤ 2 2, h2ToH1L w₂ = u ∧ h2SecondDerivL w₂ = f := by
  let gTop : Lp ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
    (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_volume_prop).symm f
  have hgTop_coe : (gTop : ℝ → ℝ) =ᵐ[volume] (f : ℝ → ℝ) := by
    have h := coeFn_castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_volume_prop gTop
    rw [(castLpₗᵢ (𝕜 := ℝ) restrict_top_volume_prop).apply_symm_apply] at h
    exact Filter.EventuallyEq.symm (Eventually.of_forall h)
  have hgrad_coe : (W1p.gradient u : ℝ → ℝ) =ᵐ[volume] (h1DerivL u : ℝ → ℝ) := by
    have h : ∀ x : ℝ, (h1DerivL u : ℝ → ℝ) x = (W1p.gradient u : ℝ → ℝ) x := fun x ↦ by
      rw [h1DerivL_def, comp_apply, W1p.gradientL_apply]
      exact coeFn_castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_volume_prop (W1p.gradient u) x
    exact Filter.EventuallyEq.symm (Eventually.of_forall h)
  have hline1 : ∀ (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ),
      lineDeriv ℝ (ψ : ℝ → ℝ) x 1 = deriv ψ x := fun ψ x ↦ by
    have hd := ψ.contDiff.differentiable (by simp) x
    rw [hd.lineDeriv_eq_fderiv, (hasDerivAt_iff_hasFDerivAt.mp hd.hasDerivAt).fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hpair : ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
      ∫ x : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) x 1 • h1DerivL u x =
        -∫ x : ℝ, (ψ : ℝ → ℝ) x • f x := fun ψ ↦ by
    have h1 : ∫ x : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) x 1 • h1DerivL u x =
        ⟪h1DerivL u, (testFunction_mem_L2_prop (derivTestFuncR ψ)).toLp (derivTestFuncR ψ)⟫_ℝ := by
      rw [inner_testFunction_eq_integral_prop]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hline1 ψ x, derivTestFuncR_apply, smul_eq_mul, mul_comm]
    have h2 : ∫ x : ℝ, (ψ : ℝ → ℝ) x • f x = ⟪f, (testFunction_mem_L2_prop ψ).toLp ψ⟫_ℝ := by
      rw [inner_testFunction_eq_integral_prop]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [smul_eq_mul, mul_comm])
    rw [h1, h2, hf ψ]
  let v₁ : W1p (volume : Measure ℝ) ⊤ 2 :=
    W1p.mk (W1p.gradient u) gTop <| by
      rw [hasWeakFDerivOn_iff]
      intro v
      rw [hasWeakLineDerivOn_iff_testFunction]
      have hloc_u : LocallyIntegrable (h1DerivL u : ℝ → ℝ) volume :=
        (Lp.memLp (h1DerivL u)).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have hloc_g : LocallyIntegrable (W1p.gradient u : ℝ → ℝ) volume := fun x ↦
        let ⟨s, hs, hint⟩ := hloc_u x
        ⟨s, hs, hint.congr_fun_ae (hgrad_coe.symm.filter_mono ae_restrict_le)⟩
      have hloc_f : LocallyIntegrable (fun x : ℝ ↦ v * f x) volume := fun x ↦
        let ⟨s, hs, hint⟩ := (Lp.memLp f).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) x
        ⟨s, hs, hint.const_mul v⟩
      refine ⟨inferInstance, hloc_g.locallyIntegrableOn _,
        fun x hx ↦
          let ⟨s, hs, hint⟩ := hloc_f.locallyIntegrableOn _ x hx
          ⟨s, hs, hint.congr_fun_ae
            ((hgTop_coe.mono fun y hy ↦ by
              simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, hy]).filter_mono
              ae_restrict_le)⟩,
        fun ψ ↦ ?_⟩
      have hld : (fun x : ℝ ↦ lineDeriv ℝ (ψ : ℝ → ℝ) x v • W1p.gradient u x) =ᵐ[volume]
          fun x : ℝ ↦ v * (lineDeriv ℝ (ψ : ℝ → ℝ) x 1 • h1DerivL u x) := by
        filter_upwards [hgrad_coe] with x hx
        have hd := ψ.contDiff.differentiable (by simp) x
        have hlv : lineDeriv ℝ (ψ : ℝ → ℝ) x v = v * deriv ψ x := by
          rw [hd.lineDeriv_eq_fderiv, (hasDerivAt_iff_hasFDerivAt.mp hd.hasDerivAt).fderiv,
            ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
        rw [hlv, hline1 ψ x, hx, smul_eq_mul, smul_eq_mul]; ring
      have hrhs_ae : (fun x : ℝ ↦ (ψ : ℝ → ℝ) x • (innerSL ℝ (gTop x) v)) =ᵐ[volume]
          fun x : ℝ ↦ v * ((ψ : ℝ → ℝ) x • f x) := by
        filter_upwards [hgTop_coe] with x hx
        simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, hx, smul_eq_mul]; ring
      rw [integral_congr_ae hld, integral_const_mul, hpair ψ,
        integral_congr_ae hrhs_ae, integral_const_mul]; ring
  have hv₁_val : h1ValueL v₁ = h1DerivL u := by
    rw [h1ValueL_def, h1DerivL_def, comp_apply, comp_apply, W1p.valueL_apply, W1p.gradientL_apply]
    exact congrArg castTopL2Prop (W1p.value_mk _ _ _)
  have hv₁_grad : h1DerivL v₁ = f := by
    rw [h1DerivL_def, comp_apply, W1p.gradientL_apply, W1p.gradient_mk]
    exact (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume_prop).apply_symm_apply f
  refine ⟨h2MkOfH1Deriv u v₁ hv₁_val, h2ToH1L_h2MkOfH1Deriv u v₁ hv₁_val, ?_⟩
  rw [h2SecondDerivL_h2MkOfH1Deriv, hv₁_grad]

/-- For any weak solution `u` of `(1.1)`, the time integral `∫₀ᵗ u(s) ds ∈ H¹(ℝ)` lifts to
`H²(ℝ)` and satisfies `(∫₀ᵗ u(s) ds)_{xx} = u_t(t) - u₁ + V ∫₀ᵗ u(s) ds + a (u(t) - u₀)`. -/
theorem IsWeakDampedWaveSol.exists_h2_timeIntegral {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) (t : ℝ≥0) :
    ∃ w₂ : Wkp (volume : Measure ℝ) ⊤ 2 2,
      h2ToH1L w₂ = ∫ s in (0 : ℝ)..(t : ℝ), u s.toNNReal ∧
      h2SecondDerivL w₂ =
        waveTimeDeriv u t - u₁ +
          lpInftyMulL2 (potentialLpTop V hV)
            (h1ValueL (∫ s in (0 : ℝ)..(t : ℝ), u s.toNNReal)) +
          lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (u t) - h1ValueL u₀) := by
  obtain ⟨w₂, hw₂, hsec⟩ := h2Mk_of_weak_second_deriv (timePrimitiveH1 u (t : ℝ))
    (integratedWaveRhs V a hV ha u₀ u₁ u (t : ℝ))
    (fun ψ ↦ h2TimeIntegral_test_pairing hV ha hu ψ t.2)
  refine ⟨w₂, hw₂, ?_⟩
  simpa only [integratedWaveRhs, timePrimitiveH1, Real.toNNReal_coe] using hsec

private def weakPrimitiveState (u₀ : W1p (volume : Measure ℝ) ⊤ 2)
    (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) (r : ℝ) : WavePhaseSpace :=
  WithLp.toLp 2 (timePrimitiveH1 u r, h1ValueL (u r.toNNReal) - h1ValueL u₀)

private lemma weakPrimitiveState_hasDerivWithinAt {V a : ℝ → ℝ}
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivWithinAt (weakPrimitiveState u₀ u)
      (WithLp.toLp 2 (u r.toNNReal, waveTimeDeriv u r.toNNReal)) (Set.Ici 0) r := by
  have hcont_u : Continuous (fun s : ℝ ↦ u s.toNNReal) :=
    hu.continuous.comp continuous_real_toNNReal
  have hdW : HasDerivAt (timePrimitiveH1 u) (u r.toNNReal) r :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont_u.intervalIntegrable 0 r) (hcont_u.stronglyMeasurableAtFilter volume (𝓝 r))
      hcont_u.continuousAt
  have hdu : HasDerivWithinAt (fun s : ℝ ↦ h1ValueL (u s.toNNReal) - h1ValueL u₀)
      (waveTimeDeriv u r.toNNReal) (Set.Ici 0) r := by
    have hd := hu.hasDerivWithinAt_waveTimeDeriv r.toNNReal
    rw [Real.coe_toNNReal r hr] at hd; exact hd.sub_const _
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ
    (W1p (volume : Measure ℝ) ⊤ 2) (Lp ℝ 2 (volume : Measure ℝ))).symm.hasFDerivAt
    |>.comp_hasDerivWithinAt r (hdW.hasDerivWithinAt.prodMk hdu))

private lemma weak_timeIntegral_hasDerivWithinAt
    (S : Semigroups.StronglyContinuousSemigroup WavePhaseSpace) {V a : ℝ → ℝ}
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) {r : ℝ} (hr : 0 ≤ r) :
    let z₀ : WavePhaseSpace := WithLp.toLp 2 (u₀, u₁)
    HasDerivWithinAt
      (fun τ : ℝ ↦ weakPrimitiveState u₀ u τ - ∫ s in (0 : ℝ)..τ, S.realOperator s z₀)
      (WithLp.toLp 2 (u r.toNNReal, waveTimeDeriv u r.toNNReal) - S.realOperator r z₀)
      (Set.Ici 0) r := by
  intro z₀
  have hdI : HasDerivAt (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..τ, S.realOperator s z₀)
      (S.realOperator r z₀) r :=
    intervalIntegral.integral_hasDerivAt_right
      ((S.continuous_realOperator_apply z₀).intervalIntegrable 0 r)
      ((S.continuous_realOperator_apply z₀).stronglyMeasurableAtFilter volume (𝓝 r))
      (S.continuous_realOperator_apply z₀).continuousAt
  exact (weakPrimitiveState_hasDerivWithinAt hu hr).sub hdI.hasDerivWithinAt

private lemma weakPrimitiveState_mem_domain {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) {r : ℝ} (hr : 0 ≤ r) :
    weakPrimitiveState u₀ u r ∈ (dampedWaveSemigroup V a hV ha).generator.domain := by
  obtain ⟨w₂, hw₂, _⟩ := hu.exists_h2_timeIntegral hV ha r.toNNReal
  rw [Real.coe_toNNReal r hr] at hw₂
  rw [(dampedWaveSemigroup V a hV ha).generator_domain, domain_dampedWaveSemigroup_eq,
    mem_domain_waveBaseGenerator_iff]
  refine ⟨⟨w₂, hw₂⟩, ⟨u r.toNNReal - u₀, ?_⟩⟩
  change h1ValueL (u r.toNNReal - u₀) = h1ValueL (u r.toNNReal) - h1ValueL u₀
  exact map_sub h1ValueL _ _

private lemma generator_weakPrimitiveState {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) {r : ℝ} (hr : 0 ≤ r)
    (hz : weakPrimitiveState u₀ u r ∈ (dampedWaveSemigroup V a hV ha).generator.domain) :
    (dampedWaveSemigroup V a hV ha).generator ⟨weakPrimitiveState u₀ u r, hz⟩ =
      WithLp.toLp 2 (u r.toNNReal - u₀, waveTimeDeriv u r.toNNReal - u₁) := by
  obtain ⟨w₂, hw₂, hsec⟩ := hu.exists_h2_timeIntegral hV ha r.toNNReal
  rw [Real.coe_toNNReal r hr] at hw₂ hsec
  have hv₁ : h1ValueL (u r.toNNReal - u₀) = (weakPrimitiveState u₀ u r).snd :=
    map_sub h1ValueL _ _
  rw [generator_dampedWaveSemigroup_apply V a hV ha hw₂ hv₁, hsec, h2ValueL_apply, hw₂]
  simp only [map_sub]
  refine (WithLp.ext_iff 2).mpr (Prod.ext rfl ?_)
  change waveTimeDeriv u r.toNNReal - u₁ +
      lpInftyMulL2 (potentialLpTop V hV) (h1ValueL (timePrimitiveH1 u r)) +
      (lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (u r.toNNReal)) -
        lpInftyMulL2 (dampingLpTop a ha) (h1ValueL u₀)) -
      lpInftyMulL2 (potentialLpTop V hV) (h1ValueL (timePrimitiveH1 u r)) -
      (lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (u r.toNNReal)) -
        lpInftyMulL2 (dampingLpTop a ha) (h1ValueL u₀)) =
    waveTimeDeriv u r.toNNReal - u₁
  abel

private lemma weak_timeIntegral_isClassicalSolution {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) :
    let S := dampedWaveSemigroup V a hV ha
    let z₀ : WavePhaseSpace := WithLp.toLp 2 (u₀, u₁)
    Semigroups.IsClassicalSolution S.generator 0
      (fun r : ℝ ↦ weakPrimitiveState u₀ u r - ∫ s in (0 : ℝ)..r, S.realOperator s z₀) := by
  intro S z₀
  have hcont_u : Continuous (fun s : ℝ ↦ u s.toNNReal) :=
    hu.continuous.comp continuous_real_toNNReal
  have hcont_ut : Continuous (fun s : ℝ ↦ waveTimeDeriv u s.toNNReal) :=
    hu.continuous_waveTimeDeriv.comp continuous_real_toNNReal
  have hmild := S.isMildSolution_realOperator z₀
  rw [Semigroups.isClassicalSolution_iff]
  refine ⟨by simp [weakPrimitiveState, timePrimitiveH1, hu.apply_zero],
    fun r ↦ WithLp.toLp 2 (u r.toNNReal, waveTimeDeriv u r.toNNReal) - S.realOperator r z₀,
    (((WithLp.prodContinuousLinearEquiv 2 ℝ
      (W1p (volume : Measure ℝ) ⊤ 2) (Lp ℝ 2 (volume : Measure ℝ))).symm.continuous.comp
      (hcont_u.prodMk hcont_ut)).sub (S.continuous_realOperator_apply z₀)).continuousOn,
    fun r hr ↦ ?_⟩
  have hZ_mem : weakPrimitiveState u₀ u r ∈ S.generator.domain :=
    weakPrimitiveState_mem_domain hV ha hu hr
  have hI_mem : (∫ s in (0 : ℝ)..r, S.realOperator s z₀) ∈ S.generator.domain := by
    rw [intervalIntegral.integral_of_le hr]; exact hmild.integral_mem_domain hr
  refine ⟨S.generator.domain.sub_mem hZ_mem hI_mem,
    weak_timeIntegral_hasDerivWithinAt S hu hr, ?_⟩
  have hsub : (⟨weakPrimitiveState u₀ u r - ∫ s in (0 : ℝ)..r, S.realOperator s z₀,
        S.generator.domain.sub_mem hZ_mem hI_mem⟩ : S.generator.domain) =
        ⟨weakPrimitiveState u₀ u r, hZ_mem⟩ -
          ⟨∫ s in (0 : ℝ)..r, S.realOperator s z₀, hI_mem⟩ :=
    Subtype.ext rfl
  have hdom_eq : (⟨∫ s in (0 : ℝ)..r, S.realOperator s z₀, hI_mem⟩ : S.generator.domain) =
      ⟨∫ s in Set.Ioc 0 r, S.realOperator s z₀, hmild.integral_mem_domain hr⟩ :=
    Subtype.ext (intervalIntegral.integral_of_le hr)
  rw [hsub, S.generator.map_sub, generator_weakPrimitiveState hV ha hu hr hZ_mem,
    hdom_eq, hmild.map_integral_eq_sub hr]
  refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
  · simp only [z₀]
    exact (sub_sub_sub_cancel_right _ _ _).symm
  · simp only [z₀]
    exact (sub_sub_sub_cancel_right _ _ _).symm

/-- Uniqueness of distributional weak solutions to `(1.1)`: any weak solution `u` agrees on
`[0, ∞)` with the semigroup trajectory `dampedWaveSol V a hV ha u₀ u₁`. -/
theorem IsWeakDampedWaveSol.eq_dampedWaveSol {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) :
    u = dampedWaveSol V a hV ha u₀ u₁ := by
  let S := dampedWaveSemigroup V a hV ha
  let z₀ : WavePhaseSpace := WithLp.toLp 2 (u₀, u₁)
  let Y : ℝ → WavePhaseSpace := fun r ↦
    weakPrimitiveState u₀ u r - ∫ s in (0 : ℝ)..r, S.realOperator s z₀
  have hY_class : Semigroups.IsClassicalSolution S.generator 0 Y :=
    weak_timeIntegral_isClassicalSolution hV ha hu
  have hY_zero : ∀ r : ℝ, 0 ≤ r → Y r = 0 := fun r hr ↦
    (hY_class.eq_realOperator hr).trans (map_zero (S.realOperator r))
  funext t
  have hdY : HasDerivWithinAt Y 0 (Set.Ici 0) (t : ℝ) :=
    (hasDerivWithinAt_const (t : ℝ) (Set.Ici 0) (0 : WavePhaseSpace)).congr
      (fun r hr ↦ hY_zero r hr) (hY_zero (t : ℝ) t.2)
  have heq0 := (uniqueDiffOn_Ici 0 (t : ℝ) t.2).eq_deriv (Set.Ici 0)
    (weak_timeIntegral_hasDerivWithinAt S hu t.2) hdY
  have hfst := congrArg WithLp.fst (sub_eq_zero.mp heq0)
  dsimp only [S] at hfst
  rw [Semigroups.StronglyContinuousSemigroup.realOperator_coe] at hfst
  simpa only [Real.toNNReal_coe, WithLp.toLp_fst, dampedWaveSol_def] using hfst

/-- Existence and uniqueness of distributional weak solutions to the Cauchy problem `(1.1)` under
`(A.1)` and `(A.2)`. -/
theorem existsUnique_isWeakDampedWaveSol {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    (u₀ : W1p (volume : Measure ℝ) ⊤ 2) (u₁ : Lp ℝ 2 (volume : Measure ℝ)) :
    ∃! u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2, IsWeakDampedWaveSol V a u₀ u₁ u :=
  ⟨dampedWaveSol V a hV ha u₀ u₁, isWeakDampedWaveSol_dampedWaveSol V a hV ha u₀ u₁,
    fun _ hu ↦ hu.eq_dampedWaveSol hV ha⟩

end Papers.arxiv_2305_12666

end

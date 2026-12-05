module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2304_02345.ReducedLemma

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Positive Semi-Definiteness of `Q` on Localized Antipodal Functions (Theorem 2)

Complete formalization of Theorem 2 (`\label{thm main}`, lines 88–93) of Lars Becker,
*Sharp Fourier extension for functions with localized support on the circle* (`arXiv:2304.02345`),
together with the extension to `V_ε ⊕ ⟨1⟩` (`\label{thm main}` remark, line 93) and an explicit
non-trivial smooth-bump witness in `V_{1/20}` demonstrating joint non-vacuity of the theorem
hypotheses.

## Main declarations

- `Papers.arxiv_2304_02345.subspaceVeps`:
  the real linear subspace `V_ε` of real-valued, antipodal, `ε`-localized functions in
  `L²((0, 2π]³)`.
- `Papers.arxiv_2304_02345.sesquilinearB_self_re_nonneg_of_localized3`:
  `0 ≤ (sesquilinearB f f).re` for every `ε ≤ 1 / 20` and every antipodal `ε`-localized function
  `f ∈ L²((0, 2π]³)`.
- `Papers.arxiv_2304_02345.main_theorem_one_twentieth`:
  Theorem 2: for `ε = 1 / 20`, every `f ∈ V_{1/20}` satisfies
  `0 ≤ quadraticQ f`.
- `Papers.arxiv_2304_02345.main_theorem_of_le`:
  generalized Theorem 2 for any `ε ≤ 1 / 20`: every `f ∈ V_ε` satisfies `0 ≤ quadraticQ f`.
- `Papers.arxiv_2304_02345.quadraticQ_add_const` and
  `Papers.arxiv_2304_02345.main_theorem_add_const`:
  invariance `Q(f + c 1) = Q(f)` and positive semi-definiteness of `Q` on `V_ε ⊕ ⟨1⟩`
  (`arXiv:2304.02345`, Section 1, line 93).
- `Papers.arxiv_2304_02345.nonempty_nontrivial_subspaceVeps`:
  explicit non-zero witness `f₀ ∈ subspaceVeps (1 / 20)` establishing joint non-vacuity.

## Source correspondence

In `main.tex`:
- Section 1, definition of `V_ε` (lines 83–86): `subspaceVeps`.
- Section 1, Theorem `\label{thm main}` (lines 88–91) and Section 3 (lines 160–316):
  `sesquilinearB_self_re_nonneg_of_localized3`, `main_theorem_one_twentieth`, `main_theorem_of_le`.
- Section 1, `V_ε ⊕ ⟨1⟩` remark (line 93): `quadraticQ_add_const`, `main_theorem_add_const`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2304_02345

/-! ### 1. Measurable, Antipodal, Localized Representative in `L²((0, 2π]³)` -/

private noncomputable def piBasisVec (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Function.update (0 : Fin 3 → ℝ) i Real.pi)

private lemma projH_piBasisVec_mem_latticeLambda (i : Fin 3) :
    projH (piBasisVec i) ∈ latticeLambda := by
  fin_cases i
  · refine ⟨1, 0, ?_⟩
    ext j; fin_cases j
    · simp [piBasisVec, projH_def, diagVec3_apply, latticeV1_apply_zero]; ring
    · simp [piBasisVec, projH_def, diagVec3_apply, latticeV1_apply_one]
    · simp [piBasisVec, projH_def, diagVec3_apply, latticeV1_apply_two]
  · refine ⟨0, 1, ?_⟩
    ext j; fin_cases j
    · simp [piBasisVec, projH_def, diagVec3_apply, latticeV2_apply_zero]
    · simp [piBasisVec, projH_def, diagVec3_apply, latticeV2_apply_one]; ring
    · simp [piBasisVec, projH_def, diagVec3_apply, latticeV2_apply_two]
  · refine ⟨-1, -1, ?_⟩
    ext j; fin_cases j <;>
      (simp [piBasisVec, projH_def, diagVec3_apply, latticeV1_apply_zero,
        latticeV1_apply_one, latticeV1_apply_two, latticeV2_apply_zero,
        latticeV2_apply_one, latticeV2_apply_two]; ring)

private lemma periodicCylinder_mem_iff_add_pi {ε : ℝ} (θ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    WithLp.toLp 2 (Function.update θ.ofLp i (θ.ofLp i + Real.pi)) ∈ periodicCylinder ε ↔
      θ ∈ periodicCylinder ε := by
  have heq : WithLp.toLp 2 (Function.update θ.ofLp i (θ.ofLp i + Real.pi)) = θ + piBasisVec i := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [piBasisVec]
    · simp [piBasisVec, hji]
  rw [heq, mem_periodicCylinder_iff_projH, mem_periodicCylinder_iff_projH, projH_add]
  have hp := projH_piBasisVec_mem_latticeLambda i
  refine ⟨fun ⟨v, hv, hlt⟩ ↦ ?_, fun ⟨w, hw, hlt⟩ ↦ ?_⟩
  · refine ⟨v - projH (piBasisVec i), add_mem_latticeLambda hv (neg_mem_latticeLambda hp), ?_⟩
    convert hlt using 2; abel
  · refine ⟨w + projH (piBasisVec i), add_mem_latticeLambda hw hp, ?_⟩
    convert hlt using 2; abel

private lemma continuous_projH : Continuous projH := by
  have hdef : projH = fun θ : EuclideanSpace ℝ (Fin 3) ↦
      θ - (((EuclideanSpace.proj 0 θ + EuclideanSpace.proj 1 θ +
        EuclideanSpace.proj 2 θ) / 3) • diagVec3) := funext projH_def
  rw [hdef]
  exact continuous_id.sub
    (((((EuclideanSpace.proj 0).continuous.add (EuclideanSpace.proj 1).continuous).add
      (EuclideanSpace.proj 2).continuous).div_const 3).smul continuous_const)

private lemma isOpen_periodicCylinder (ε : ℝ) : IsOpen (periodicCylinder ε) := by
  have heq : periodicCylinder ε =
      ⋃ v ∈ latticeLambda,
        (fun θ : EuclideanSpace ℝ (Fin 3) ↦ projH θ - v) ⁻¹' Metric.ball 0 ε := by
    ext θ
    simp only [mem_periodicCylinder_iff_projH, mem_iUnion, mem_preimage, Metric.mem_ball,
      dist_zero_right, exists_prop]
  rw [heq]
  refine isOpen_biUnion fun v _ ↦ ?_
  exact Metric.isOpen_ball.preimage (continuous_projH.sub continuous_const)

private lemma measurableSet_periodicCylinder (ε : ℝ) : MeasurableSet (periodicCylinder ε) :=
  (isOpen_periodicCylinder ε).measurableSet

private lemma isTwoPiPeriodic3_add_int {u : (Fin 3 → ℝ) → ℂ} (hu : IsTwoPiPeriodic3 u)
    (θ : Fin 3 → ℝ) (m : Fin 3 → ℤ) :
    u (fun i ↦ θ i + (m i : ℝ) * (2 * Real.pi)) = u θ := by
  have step : ∀ (g : Fin 3 → ℝ) (i : Fin 3) (n : ℤ),
      u (Function.update g i (g i + (n : ℝ) * (2 * Real.pi))) = u g := by
    intro g i n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hupd : Function.update g i (g i + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) =
          Function.update (Function.update g i (g i + (k : ℝ) * (2 * Real.pi))) i
            (Function.update g i (g i + (k : ℝ) * (2 * Real.pi)) i + 2 * Real.pi) := by
        rw [Function.update_self, Function.update_idem]; congr 1; push_cast; ring
      rw [hupd, hu]; exact_mod_cast ih
    | pred k ih =>
      have hupd : Function.update g i (g i + ((-k : ℤ) : ℝ) * (2 * Real.pi)) =
          Function.update (Function.update g i (g i + ((-k - 1 : ℤ) : ℝ) * (2 * Real.pi))) i
            (Function.update g i (g i + ((-k - 1 : ℤ) : ℝ) * (2 * Real.pi)) i + 2 * Real.pi) := by
        rw [Function.update_self, Function.update_idem]; congr 1; push_cast; ring
      have hsub := hu (Function.update g i (g i + ((-k - 1 : ℤ) : ℝ) * (2 * Real.pi))) i
      rw [← hupd, ih] at hsub
      exact hsub.symm
  have h0 : (fun i ↦ θ i + (m i : ℝ) * (2 * Real.pi)) =
      let θ₀ := Function.update θ 0 (θ 0 + (m 0 : ℝ) * (2 * Real.pi))
      let θ₁ := Function.update θ₀ 1 (θ₀ 1 + (m 1 : ℝ) * (2 * Real.pi))
      Function.update θ₁ 2 (θ₁ 2 + (m 2 : ℝ) * (2 * Real.pi)) := by
    ext i; fin_cases i <;> simp
  rw [h0, step, step, step]

private lemma ae_eq_volume_of_ae_eq_cube2Pi3 {u v : (Fin 3 → ℝ) → ℂ}
    (hu_per : IsTwoPiPeriodic3 u) (hv_per : IsTwoPiPeriodic3 v)
    (hae : u =ᵐ[volume.restrict cube2Pi3] v) :
    u =ᵐ[volume] v := by
  rw [Filter.EventuallyEq, ae_iff]
  have hcover : (univ : Set (Fin 3 → ℝ)) =
      ⋃ k : Fin 3 → ℤ,
        (fun θ : Fin 3 → ℝ ↦ fun i ↦ θ i + (k i : ℝ) * (2 * Real.pi)) '' cube2Pi3 := by
    ext θ
    simp only [mem_univ, mem_iUnion, mem_image, true_iff]
    have h2pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    have hk : ∀ i : Fin 3, ∃ m : ℤ, ∃ y ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
        y + (m : ℝ) * (2 * Real.pi) = θ i := by
      intro i
      let y : ℝ := (AddCircle.equivIoc (2 * Real.pi) 0 (θ i : AddCircle (2 * Real.pi)) : ℝ)
      have hy_mem : y ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) := by
        simpa using (AddCircle.equivIoc (2 * Real.pi) 0 (θ i : AddCircle (2 * Real.pi))).2
      have hq : (y : AddCircle (2 * Real.pi)) = (θ i : AddCircle (2 * Real.pi)) :=
        AddCircle.coe_equivIoc (y := (θ i : AddCircle (2 * Real.pi)))
      rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at hq
      rcases hq with ⟨m, hm⟩
      rw [zsmul_eq_mul] at hm
      exact ⟨-m, y, hy_mem, by push_cast; linarith⟩
    choose k y hy_mem hy_eq using hk
    exact ⟨k, y, fun i _ ↦ hy_mem i, funext hy_eq⟩
  have hnull_k : ∀ k : Fin 3 → ℤ,
      volume (((fun θ : Fin 3 → ℝ ↦ fun i ↦ θ i + (k i : ℝ) * (2 * Real.pi)) '' cube2Pi3) ∩
        {θ | u θ ≠ v θ}) = 0 := by
    intro k
    let τ : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
      MeasurableEquiv.addRight (fun i ↦ -(k i : ℝ) * (2 * Real.pi))
    have hmp : MeasurePreserving τ volume volume :=
      measurePreserving_add_right volume (fun i ↦ -(k i : ℝ) * (2 * Real.pi))
    have himg : (fun θ : Fin 3 → ℝ ↦ fun i ↦ θ i + (k i : ℝ) * (2 * Real.pi)) '' cube2Pi3 =
        τ ⁻¹' cube2Pi3 := by
      ext θ
      simp only [mem_image, mem_preimage, τ, MeasurableEquiv.coe_addRight]
      refine ⟨fun ⟨y, hy, hyθ⟩ ↦ ?_,
        fun h ↦ ⟨fun i ↦ θ i + -(k i : ℝ) * (2 * Real.pi), h, ?_⟩⟩
      · convert hy using 1; ext i; have := congr_fun hyθ i; rw [Pi.add_apply]; linarith
      · ext i; ring
    have hpre : τ ⁻¹' {θ | u θ ≠ v θ} = {θ | u θ ≠ v θ} := by
      ext θ
      simp only [mem_preimage, mem_ofPred_eq, τ, MeasurableEquiv.coe_addRight, ne_eq]
      have hper_u := isTwoPiPeriodic3_add_int hu_per θ (fun i ↦ -k i)
      have hper_v := isTwoPiPeriodic3_add_int hv_per θ (fun i ↦ -k i)
      simp only [Int.cast_neg] at hper_u hper_v
      change ¬u (fun i ↦ θ i + -(k i : ℝ) * (2 * Real.pi)) =
        v (fun i ↦ θ i + -(k i : ℝ) * (2 * Real.pi)) ↔ ¬u θ = v θ
      rw [hper_u, hper_v]
    have hset : τ ⁻¹' ({θ | u θ ≠ v θ} ∩ cube2Pi3) = {θ | u θ ≠ v θ} ∩ τ ⁻¹' cube2Pi3 := by
      rw [preimage_inter, hpre]
    rw [himg, inter_comm, ← hset, hmp.measure_preimage_emb τ.measurableEmbedding,
      ← Measure.restrict_apply' measurableSet_cube2Pi3]
    exact ae_iff.mp hae
  rw [show {θ | u θ ≠ v θ} =
      ⋃ k : Fin 3 → ℤ,
        ((fun θ : Fin 3 → ℝ ↦ fun i ↦ θ i + (k i : ℝ) * (2 * Real.pi)) '' cube2Pi3) ∩
          {θ | u θ ≠ v θ} by rw [← iUnion_inter, ← hcover, univ_inter]]
  exact measure_iUnion_null hnull_k

private lemma ae_eq_shift_pi_of_antipodal {f : (Fin 3 → ℝ) → ℂ} (hf_anti : IsAntipodal3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (s : Fin 3 → Bool) :
    (fun θ : Fin 3 → ℝ ↦
      extPeriod (hf_L2.toLp f) (fun i ↦ θ i + if s i then Real.pi else 0)) =ᵐ[
      volume.restrict cube2Pi3] f := by
  have hae0 : extPeriod (hf_L2.toLp f) =ᵐ[volume.restrict cube2Pi3] f := by
    filter_upwards [ae_restrict_mem measurableSet_cube2Pi3, MemLp.coeFn_toLp hf_L2] with θ hθ h1
    rw [extPeriod_eq_on_cube2Pi3 _ hθ, h1]
  have hae_all : extPeriod (hf_L2.toLp f) =ᵐ[volume] f :=
    ae_eq_volume_of_ae_eq_cube2Pi3 (isTwoPiPeriodic3_extPeriod _) hf_anti.isTwoPiPeriodic3 hae0
  let shiftVec : Fin 3 → ℝ := fun i ↦ if s i then Real.pi else 0
  have hmp_s : MeasurePreserving (fun θ : Fin 3 → ℝ ↦ θ + shiftVec) volume volume :=
    measurePreserving_add_right volume shiftVec
  have hae_s : (fun θ : Fin 3 → ℝ ↦ extPeriod (hf_L2.toLp f) (θ + shiftVec)) =ᵐ[volume]
      fun θ ↦ f (θ + shiftVec) :=
    hmp_s.quasiMeasurePreserving.ae hae_all
  filter_upwards [ae_restrict_of_ae hae_s] with θ hθ
  have hanti_s : f (θ + shiftVec) = f θ := by
    have h0 : θ + shiftVec =
        let θ₀ := Function.update θ 0 (θ 0 + if s 0 then Real.pi else 0)
        let θ₁ := Function.update θ₀ 1 (θ₀ 1 + if s 1 then Real.pi else 0)
        Function.update θ₁ 2 (θ₁ 2 + if s 2 then Real.pi else 0) := by
      ext i; fin_cases i <;> simp [shiftVec]
    rw [h0]
    have step : ∀ (g : Fin 3 → ℝ) (i : Fin 3) (b : Bool),
        f (Function.update g i (g i + if b then Real.pi else 0)) = f g := by
      intro g i b
      cases b
      · simp
      · simpa using hf_anti g i
    rw [step, step, step]
  exact hθ.trans hanti_s

private lemma exists_measurable_rep_of_isLocalized3 {ε : ℝ} {f : (Fin 3 → ℝ) → ℂ}
    (hf_anti : IsAntipodal3 f) (hf_loc : IsLocalized3 ε f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) :
    ∃ g : (Fin 3 → ℝ) → ℂ,
      Measurable g ∧ IsTwoPiPeriodic3 g ∧ IsAntipodal3 g ∧ IsLocalized3 ε g ∧
      MemLp g 2 (volume.restrict cube2Pi3) ∧
      g =ᵐ[volume.restrict cube2Pi3] f := by
  classical
  let g₀ : (Fin 3 → ℝ) → ℂ := extPeriod (hf_L2.toLp f)
  let g_anti : (Fin 3 → ℝ) → ℂ := fun θ ↦
    (1 / 8 : ℂ) * ∑ s : Fin 3 → Bool, g₀ (fun i ↦ θ i + if s i then Real.pi else 0)
  let g : (Fin 3 → ℝ) → ℂ := fun θ ↦
    if (WithLp.toLp 2 θ : EuclideanSpace ℝ (Fin 3)) ∈ periodicCylinder ε then g_anti θ else 0
  have hg₀_m : Measurable g₀ := measurable_extPeriod _
  have hg₀_per : IsTwoPiPeriodic3 g₀ := isTwoPiPeriodic3_extPeriod _
  have hg_anti_m : Measurable g_anti := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun s _ ↦ ?_)
    exact hg₀_m.comp (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add measurable_const)
  have hg_anti_per : IsTwoPiPeriodic3 g_anti := by
    intro θ i
    dsimp only [g_anti]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hupd : (fun j ↦ Function.update θ i (θ i + 2 * Real.pi) j +
          if s j then Real.pi else 0) =
        Function.update (fun j ↦ θ j + if s j then Real.pi else 0) i
          ((fun j ↦ θ j + if s j then Real.pi else 0) i + 2 * Real.pi) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp; ring
      · simp [hji]
    rw [hupd, hg₀_per]
  have hg_anti_anti : IsAntipodal3 g_anti := by
    intro θ i
    dsimp only [g_anti]
    congr 1
    let boolNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
    let flip : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
      Equiv.piCongrRight fun j ↦ if j = i then boolNot else Equiv.refl Bool
    refine Fintype.sum_equiv flip _ _ fun s ↦ ?_
    have hterm : g₀ (fun j ↦ Function.update θ i (θ i + Real.pi) j +
          if s j then Real.pi else 0) =
        g₀ (fun j ↦ θ j + if flip s j then Real.pi else 0) := by
      cases hs : s i
      · have heq : (fun j ↦ Function.update θ i (θ i + Real.pi) j +
              if s j then Real.pi else 0) =
            fun j ↦ θ j + if flip s j then Real.pi else 0 := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [flip, boolNot, hs]
          · simp [flip, hji]
        rw [heq]
      · have hupd : (fun j ↦ Function.update θ i (θ i + Real.pi) j +
              if s j then Real.pi else 0) =
            Function.update (fun j ↦ θ j + if flip s j then Real.pi else 0) i
              ((fun j ↦ θ j + if flip s j then Real.pi else 0) i + 2 * Real.pi) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [flip, boolNot, hs]; ring
          · simp [flip, hji]
        rw [hupd, hg₀_per]
    exact hterm
  have hg_m : Measurable g := by
    have hcyl_m : MeasurableSet
        {θ : Fin 3 → ℝ | (WithLp.toLp 2 θ : EuclideanSpace ℝ (Fin 3)) ∈ periodicCylinder ε} :=
      (measurableSet_periodicCylinder ε).preimage (WithLp.measurable_toLp 2 (Fin 3 → ℝ))
    exact hg_anti_m.ite hcyl_m measurable_const
  have hg_anti : IsAntipodal3 g := by
    intro θ i
    dsimp only [g]
    have hcyl_iff :
        (WithLp.toLp 2 (Function.update θ i (θ i + Real.pi)) : EuclideanSpace ℝ (Fin 3)) ∈
          periodicCylinder ε ↔
        (WithLp.toLp 2 θ : EuclideanSpace ℝ (Fin 3)) ∈ periodicCylinder ε :=
      periodicCylinder_mem_iff_add_pi (WithLp.toLp 2 θ) i
    by_cases hmem : (WithLp.toLp 2 θ : EuclideanSpace ℝ (Fin 3)) ∈ periodicCylinder ε
    · simp [hmem, hcyl_iff.mpr hmem, hg_anti_anti θ i]
    · simp [hmem, show ¬((WithLp.toLp 2 (Function.update θ i (θ i + Real.pi)) :
        EuclideanSpace ℝ (Fin 3)) ∈ periodicCylinder ε) from fun h ↦ hmem (hcyl_iff.mp h)]
  have hg_per : IsTwoPiPeriodic3 g := hg_anti.isTwoPiPeriodic3
  have hg_loc : IsLocalized3 ε g := by
    intro θ hnot
    dsimp only [g]
    have hnot' : (WithLp.toLp 2 θ.ofLp : EuclideanSpace ℝ (Fin 3)) ∉ periodicCylinder ε := by
      simpa using hnot
    simp [hnot']
  have hg_ae : g =ᵐ[volume.restrict cube2Pi3] f := by
    have hall_s : ∀ s : Fin 3 → Bool,
        (fun θ : Fin 3 → ℝ ↦ g₀ (fun i ↦ θ i + if s i then Real.pi else 0)) =ᵐ[
          volume.restrict cube2Pi3] f :=
      fun s ↦ ae_eq_shift_pi_of_antipodal hf_anti hf_L2 s
    have hae_anti : g_anti =ᵐ[volume.restrict cube2Pi3] f := by
      have hfin := ae_ball_iff (Set.to_countable (Set.univ : Set (Fin 3 → Bool))) |>.mpr
        fun s _ ↦ hall_s s
      filter_upwards [hfin] with θ hθ
      dsimp only [g_anti]
      have hsum : ∑ s : Fin 3 → Bool, g₀ (fun i ↦ θ i + if s i then Real.pi else 0) =
          ∑ _ : Fin 3 → Bool, f θ :=
        Finset.sum_congr rfl fun s _ ↦ hθ s (Set.mem_univ s)
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      ring
    filter_upwards [hae_anti] with θ hθ
    dsimp only [g]
    by_cases hmem : (WithLp.toLp 2 θ : EuclideanSpace ℝ (Fin 3)) ∈ periodicCylinder ε
    · simp [hmem, hθ]
    · simp [hmem, hf_loc (WithLp.toLp 2 θ) hmem]
  have hg_L2 : MemLp g 2 (volume.restrict cube2Pi3) :=
    hf_L2.ae_eq hg_ae.symm
  exact ⟨g, hg_m, hg_per, hg_anti, hg_loc, hg_L2, hg_ae⟩

/-! ### 2. Positive Semi-Definiteness of `B` and `Q` on `V_ε` (Theorem 2) -/

/-- Orthogonal decomposition + modewise reduced lemma (`arXiv:2304.02345`, Sections 3.1–3.3 and
Theorem 2 `\label{thm main}`): for every `ε ≤ 1 / 20`, every antipodal `ε`-localized function
`f ∈ L²((0, 2π]³)` satisfies `0 ≤ (sesquilinearB f f).re`. -/
theorem sesquilinearB_self_re_nonneg_of_localized3 {ε : ℝ} (hε : ε ≤ 1 / 20)
    {f : (Fin 3 → ℝ) → ℂ} (hf_anti : IsAntipodal3 f) (hf_loc : IsLocalized3 ε f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) :
    0 ≤ (sesquilinearB f f).re := by
  obtain ⟨g, hg_m, hg_per, hg_anti, hg_loc, hg_L2, hg_ae⟩ :=
    exists_measurable_rep_of_isLocalized3 hf_anti hf_loc hf_L2
  have hB_eq_g : sesquilinearB f f = sesquilinearB g g := by
    rw [sesquilinearB_eq_toLp hf_L2 hf_L2, sesquilinearB_eq_toLp hg_L2 hg_L2,
      (MemLp.toLp_eq_toLp_iff hf_L2 hg_L2).mpr hg_ae.symm]
  rw [hB_eq_g]
  refine sesquilinear_self_re_nonneg_of_even_localizedHomogMode
    sesquilinearB sesquilinearBLp continuous_sesquilinearBLp
    (fun hu hv ↦ sesquilinearB_eq_toLp hu hv)
    (fun t {u v} hu_per hv_per hu_L2 hv_L2 ↦ ?_)
    sesquilinearB_add_left sesquilinearB_smul_left
    sesquilinearB_add_right sesquilinearB_smul_right
    (fun d _ h hh_mode hh_L2 ↦ ?_)
    hg_per hg_anti hg_loc hg_L2
  · let u' : (Fin 3 → ℝ) → ℂ := extPeriod (hu_L2.toLp u)
    let v' : (Fin 3 → ℝ) → ℂ := extPeriod (hv_L2.toLp v)
    have hu'_ae : u' =ᵐ[volume.restrict cube2Pi3] u := by
      filter_upwards [ae_restrict_mem measurableSet_cube2Pi3, MemLp.coeFn_toLp hu_L2] with θ hθ h1
      dsimp only [u']
      rw [extPeriod_eq_on_cube2Pi3 _ hθ, h1]
    have hv'_ae : v' =ᵐ[volume.restrict cube2Pi3] v := by
      filter_upwards [ae_restrict_mem measurableSet_cube2Pi3, MemLp.coeFn_toLp hv_L2] with θ hθ h1
      dsimp only [v']
      rw [extPeriod_eq_on_cube2Pi3 _ hθ, h1]
    have hmp_t : MeasurePreserving (fun θ : Fin 3 → ℝ ↦ fun i ↦ θ i + t) volume volume :=
      measurePreserving_add_right volume (fun _ : Fin 3 ↦ t)
    have hu'_shift_ae : diagShift t u' =ᵐ[volume.restrict cube2Pi3] diagShift t u :=
      ae_restrict_of_ae (hmp_t.quasiMeasurePreserving.ae
        (ae_eq_volume_of_ae_eq_cube2Pi3 (isTwoPiPeriodic3_extPeriod _) hu_per hu'_ae))
    have hv'_shift_ae : diagShift t v' =ᵐ[volume.restrict cube2Pi3] diagShift t v :=
      ae_restrict_of_ae (hmp_t.quasiMeasurePreserving.ae
        (ae_eq_volume_of_ae_eq_cube2Pi3 (isTwoPiPeriodic3_extPeriod _) hv_per hv'_ae))
    have hu'_s_L2 : MemLp (diagShift t u') 2 (volume.restrict cube2Pi3) :=
      memLp_diagShift_cube2Pi3 (isTwoPiPeriodic3_extPeriod _) (memLp_extPeriod _) t
    have hv'_s_L2 : MemLp (diagShift t v') 2 (volume.restrict cube2Pi3) :=
      memLp_diagShift_cube2Pi3 (isTwoPiPeriodic3_extPeriod _) (memLp_extPeriod _) t
    have hu_s_L2 := memLp_diagShift_cube2Pi3 hu_per hu_L2 t
    have hv_s_L2 := memLp_diagShift_cube2Pi3 hv_per hv_L2 t
    have h1 : sesquilinearB (diagShift t u) (diagShift t v) =
        sesquilinearB (diagShift t u') (diagShift t v') := by
      rw [sesquilinearB_eq_toLp hu_s_L2 hv_s_L2, sesquilinearB_eq_toLp hu'_s_L2 hv'_s_L2,
        (MemLp.toLp_eq_toLp_iff hu_s_L2 hu'_s_L2).mpr hu'_shift_ae.symm,
        (MemLp.toLp_eq_toLp_iff hv_s_L2 hv'_s_L2).mpr hv'_shift_ae.symm]
    have h2 : sesquilinearB u' v' = sesquilinearB u v := by
      rw [sesquilinearB_eq_toLp (memLp_extPeriod _) (memLp_extPeriod _),
        sesquilinearB_eq_toLp hu_L2 hv_L2,
        (MemLp.toLp_eq_toLp_iff (memLp_extPeriod _) hu_L2).mpr hu'_ae,
        (MemLp.toLp_eq_toLp_iff (memLp_extPeriod _) hv_L2).mpr hv'_ae]
    rw [h1, sesquilinearB_diagShift t (measurable_extPeriod _) (isTwoPiPeriodic3_extPeriod _)
      (memLp_extPeriod _) (measurable_extPeriod _) (isTwoPiPeriodic3_extPeriod _)
      (memLp_extPeriod _), h2]
  · obtain ⟨h', hh'_m, _, hh'_anti, hh'_loc, hh'_L2, hh'_ae⟩ :=
      exists_measurable_rep_of_isLocalized3 hh_mode.2.1 hh_mode.2.2.1 hh_L2
    have hproj_mode := modeProj_isLocalizedHomogMode hh'_anti.isTwoPiPeriodic3 hh'_anti hh'_loc d
    have hproj_L2 := memLp_modeProj_cube2Pi3 hh'_anti.isTwoPiPeriodic3 hh'_L2 d
    have hproj_m : Measurable (modeProj d h') := by
      have hjoint : Measurable (fun p : (Fin 3 → ℝ) × ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (p.2 : ℂ)) *
            h' (fun i ↦ p.1 i + 2 * Real.pi * p.2)) := by
        refine (Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_snd))).mul ?_
        exact hh'_m.comp (measurable_pi_iff.mpr fun i ↦
          (measurable_pi_apply i).comp measurable_fst |>.add
            (measurable_const.mul measurable_snd))
      have heq : modeProj d h' = fun θ : Fin 3 → ℝ ↦
          ∫ t in Set.Ioc (0 : ℝ) 1,
            Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (t : ℂ)) *
              h' (fun i ↦ θ i + 2 * Real.pi * t) := by
        ext θ
        rw [modeProj_apply, intervalIntegral.integral_of_le zero_le_one]
      rw [heq]
      exact hjoint.stronglyMeasurable.integral_prod_right'.measurable
    -- Since `h` is homogeneous of degree `d`, `modeProj d h' =ᵐ[volume.restrict cube2Pi3] h`
    have hproj_ae : modeProj d h' =ᵐ[volume.restrict cube2Pi3] h := by
      have h_all_h : h' =ᵐ[volume] h :=
        ae_eq_volume_of_ae_eq_cube2Pi3 hh'_anti.isTwoPiPeriodic3 hh_mode.1 hh'_ae
      let μC := volume.restrict cube2Pi3
      let μI := volume.restrict (Set.Ioc (0 : ℝ) 1)
      have : SigmaFinite μC := inferInstance
      have : SigmaFinite μI := inferInstance
      let Δ : (Fin 3 → ℝ) × ℝ → ℝ≥0∞ := fun p ↦
        ‖h' (fun i ↦ p.1 i + 2 * Real.pi * p.2) - h (fun i ↦ p.1 i + 2 * Real.pi * p.2)‖ₑ
      have hm_Δ : AEMeasurable Δ (μC.prod μI) := by
        have h1 : Measurable (fun p : (Fin 3 → ℝ) × ℝ ↦ h' (fun i ↦ p.1 i + 2 * Real.pi * p.2)) :=
          hh'_m.comp (measurable_pi_iff.mpr fun i ↦
            (measurable_pi_apply i).comp measurable_fst |>.add
              (measurable_const.mul measurable_snd))
        have h2 : AEMeasurable (fun p : (Fin 3 → ℝ) × ℝ ↦ h (fun i ↦ p.1 i + 2 * Real.pi * p.2))
            (μC.prod μI) := by
          have heq_hom : (fun p : (Fin 3 → ℝ) × ℝ ↦ h (fun i ↦ p.1 i + 2 * Real.pi * p.2)) =
              fun p ↦ Complex.exp ((d : ℂ) * (2 * Real.pi * p.2 : ℝ) * Complex.I) * h p.1 := by
            ext ⟨θ, t⟩
            exact hh_mode.2.2.2 (2 * Real.pi * t) θ
          rw [heq_hom]
          refine (Complex.continuous_exp.measurable.comp
            ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
              (measurable_const.mul measurable_snd))).mul measurable_const)).aemeasurable.mul ?_
          exact hh_L2.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        exact (h1.aemeasurable.sub h2).eNorm
      have hdouble_zero : ∫⁻ p : (Fin 3 → ℝ) × ℝ, Δ p ∂(μC.prod μI) = 0 := by
        rw [lintegral_prod_symm Δ hm_Δ]
        have hm_outer : AEMeasurable (fun t ↦ ∫⁻ θ : Fin 3 → ℝ, Δ (θ, t) ∂μC) μI :=
          hm_Δ.prod_swap.lintegral_prod_right'
        refine (lintegral_eq_zero_iff' hm_outer).mpr ?_
        filter_upwards with t
        have hmp_t : MeasurePreserving
            (fun θ : Fin 3 → ℝ ↦ fun i ↦ θ i + 2 * Real.pi * t) volume volume :=
          measurePreserving_add_right volume (fun _ : Fin 3 ↦ 2 * Real.pi * t)
        have hae_t : (fun θ : Fin 3 → ℝ ↦ h' (fun i ↦ θ i + 2 * Real.pi * t)) =ᵐ[μC]
            fun θ : Fin 3 → ℝ ↦ h (fun i ↦ θ i + 2 * Real.pi * t) :=
          ae_restrict_of_ae (hmp_t.quasiMeasurePreserving.ae h_all_h)
        have hm1 : AEMeasurable (fun θ : Fin 3 → ℝ ↦ h' (fun i ↦ θ i + 2 * Real.pi * t)) μC :=
          (hh'_m.comp (measurable_pi_iff.mpr fun i ↦
            (measurable_pi_apply i).add measurable_const)).aemeasurable
        have hm_inner : AEMeasurable (fun θ : Fin 3 → ℝ ↦ Δ (θ, t)) μC :=
          (hm1.sub (hm1.congr hae_t)).eNorm
        have hae_inner : (fun θ : Fin 3 → ℝ ↦ Δ (θ, t)) =ᵐ[μC] 0 := by
          filter_upwards [hae_t] with θ hθ
          simp [Δ, hθ]
        exact (lintegral_eq_zero_iff' hm_inner).mpr hae_inner
      have hae_prod : Δ =ᵐ[μC.prod μI] 0 :=
        (lintegral_eq_zero_iff' hm_Δ).mp hdouble_zero
      filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with θ hθ_t
      have hmode_h : modeProj d h θ = h θ := by
        rw [modeProj_apply]
        have heq_int : (fun t : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (d : ℂ) * (t : ℂ))) *
              h (fun i ↦ θ i + 2 * Real.pi * t)) = fun _ ↦ h θ := by
          ext t
          have hsh : h (fun i ↦ θ i + 2 * Real.pi * t) =
              Complex.exp ((d : ℂ) * (2 * Real.pi * t : ℝ) * Complex.I) * h θ :=
            hh_mode.2.2.2 (2 * Real.pi * t) θ
          rw [hsh, ← mul_assoc, ← Complex.exp_add]
          have hexp0 : -(2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) * (t : ℂ)) +
              (d : ℂ) * ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I = 0 := by
            push_cast; ring
          rw [hexp0, Complex.exp_zero, one_mul]
        simp [heq_int]
      rw [← hmode_h, modeProj_apply, modeProj_apply, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_ae measurableSet_Ioc
        (((ae_restrict_iff' measurableSet_Ioc).mp hθ_t).mono fun t ht htI ↦ ?_)
      have h0 : Δ (θ, t) = 0 := ht htI
      simp only [Δ, eNorm_eq_zero, sub_eq_zero] at h0
      rw [h0]
    have hB_h : sesquilinearB h h = sesquilinearB (modeProj d h') (modeProj d h') := by
      rw [sesquilinearB_eq_toLp hh_L2 hh_L2, sesquilinearB_eq_toLp hproj_L2 hproj_L2,
        (MemLp.toLp_eq_toLp_iff hh_L2 hproj_L2).mpr hproj_ae.symm]
    rw [hB_h]
    exact reduced_lemma_of_isHomogMode hε hproj_m hproj_L2 hproj_mode

/-! ### 3. The Subspace `V_ε`, Theorem 2, and `V_ε ⊕ ⟨1⟩` -/

/-- The real vector space `V_ε` of real-valued, antipodal, `ε`-localized functions in
`L²((S¹)³)` (`arXiv:2304.02345`, Section 1, lines 83–86). -/
noncomputable def subspaceVeps (ε : ℝ) : Submodule ℝ ((Fin 3 → ℝ) → ℂ) where
  carrier := {f | (∀ θ, (f θ).im = 0) ∧ IsAntipodal3 f ∧ IsLocalized3 ε f ∧
    MemLp f 2 (volume.restrict cube2Pi3)}
  zero_mem' := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, MemLp.zero⟩
  add_mem' {f g} hf hg :=
    ⟨fun θ ↦ by simp [hf.1 θ, hg.1 θ],
     fun θ i ↦ by simp [hf.2.1 θ i, hg.2.1 θ i],
     fun θ hnot ↦ by simp [hf.2.2.1 θ hnot, hg.2.2.1 θ hnot],
     hf.2.2.2.add hg.2.2.2⟩
  smul_mem' c {f} hf :=
    ⟨fun θ ↦ by simp [hf.1 θ],
     fun θ i ↦ by simp [hf.2.1 θ i],
     fun θ hnot ↦ by simp [hf.2.2.1 θ hnot],
     hf.2.2.2.const_smul (c : ℂ)⟩

/-- **Theorem 2** (`\label{thm main}`, `arXiv:2304.02345`, lines 88–91):
Let `ε = 1 / 20`. Then for all `f ∈ V_ε`, it holds that `Q(f) ≥ 0`. -/
theorem main_theorem_one_twentieth {f : (Fin 3 → ℝ) → ℂ} (hf : f ∈ subspaceVeps (1 / 20)) :
    0 ≤ quadraticQ f := by
  rw [quadraticQ_def]
  exact sesquilinearB_self_re_nonneg_of_localized3 le_rfl hf.2.1 hf.2.2.1 hf.2.2.2

/-- Generalized Theorem 2 for any localization radius `ε ≤ 1 / 20`: for all `f ∈ V_ε`,
`Q(f) ≥ 0`. -/
theorem main_theorem_of_le {ε : ℝ} (hε : ε ≤ 1 / 20) {f : (Fin 3 → ℝ) → ℂ}
    (hf : f ∈ subspaceVeps ε) :
    0 ≤ quadraticQ f := by
  rw [quadraticQ_def]
  exact sesquilinearB_self_re_nonneg_of_localized3 hε hf.2.1 hf.2.2.1 hf.2.2.2

/-- Constant functions lie in the radical of `Q`: `Q(f + c 1) = Q(f)` for every `f` and every
constant `c : ℂ` (`arXiv:2304.02345`, Section 1, line 93). -/
theorem quadraticQ_add_const (f : (Fin 3 → ℝ) → ℂ) (c : ℂ) :
    quadraticQ (f + fun _ ↦ c) = quadraticQ f := by
  rw [quadraticQ_def, quadraticQ_def,
    sesquilinearB_add_left, sesquilinearB_add_right, sesquilinearB_add_right,
    sesquilinearB_const_left, sesquilinearB_const_right, sesquilinearB_const_right]
  simp

/-- Extension of Theorem 2 to `V_ε ⊕ ⟨1⟩` (`arXiv:2304.02345`, Section 1, line 93): for any
`ε ≤ 1 / 20`, every `f ∈ V_ε` and every real scalar `c : ℝ` satisfy `Q(f + c 1) ≥ 0`. -/
theorem main_theorem_add_const {ε : ℝ} (hε : ε ≤ 1 / 20) {f : (Fin 3 → ℝ) → ℂ}
    (hf : f ∈ subspaceVeps ε) (c : ℝ) :
    0 ≤ quadraticQ (f + fun _ ↦ (c : ℂ)) := by
  rw [quadraticQ_add_const]
  exact main_theorem_of_le hε hf

/-! ### 4. Joint Non-Vacuity Witness in `V_{1/20}` -/

private noncomputable def bump1D (δ : ℝ) (t : ℝ) : ℝ :=
  max 0 (Real.cos t ^ 2 - Real.cos δ ^ 2)

private lemma bump1D_add_pi (δ t : ℝ) : bump1D δ (t + Real.pi) = bump1D δ t := by
  simp [bump1D, Real.cos_add_pi]

private lemma bump1D_continuous (δ : ℝ) : Continuous (bump1D δ) :=
  continuous_const.max ((Real.continuous_cos.pow 2).sub continuous_const)

private lemma two_le_pi : (2 : ℝ) ≤ Real.pi := by
  have h1 := Real.sin_pi_div_two
  have h2 := Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)
  linarith

private lemma exists_int_pi_dist_lt_of_bump1D_ne_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : bump1D δ t ≠ 0) :
    ∃ k : ℤ, |t - (k : ℝ) * Real.pi| < 2 * δ := by
  have hpos : 0 < Real.cos t ^ 2 - Real.cos δ ^ 2 := by
    by_contra! hle
    have h0 : bump1D δ t = 0 := max_eq_left hle
    exact ht h0
  let m : ℤ := ⌊(t + Real.pi / 2) / Real.pi⌋
  have hm_le : (m : ℝ) ≤ (t + Real.pi / 2) / Real.pi := Int.floor_le _
  have hm_lt : (t + Real.pi / 2) / Real.pi < (m : ℝ) + 1 := Int.lt_floor_add_one _
  let r : ℝ := t - (m : ℝ) * Real.pi
  have hr_lo : -(Real.pi / 2) ≤ r := by
    have h1 := (le_div_iff₀ Real.pi_pos).mp hm_le
    dsimp only [r]; linarith
  have hr_hi : r < Real.pi / 2 := by
    have h1 := (div_lt_iff₀ Real.pi_pos).mp hm_lt
    dsimp only [r]; linarith
  have hcos_r : Real.cos t ^ 2 = Real.cos r ^ 2 := by
    have ht_eq : t = r + (m : ℝ) * Real.pi := by dsimp only [r]; ring
    rw [ht_eq, Real.cos_add_int_mul_pi, mul_pow, ← zpow_natCast ((-1 : ℝ) ^ m) 2,
      ← zpow_mul, mul_comm m _, zpow_mul, zpow_natCast]
    norm_num
  have hsin_lt : |Real.sin r| < Real.sin δ := by
    have hsin_sq : Real.sin r ^ 2 < Real.sin δ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq r, Real.sin_sq_add_cos_sq δ]
    have hsin_d_pos : 0 < Real.sin δ :=
      Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [two_le_pi])
    nlinarith [abs_nonneg (Real.sin r), sq_abs (Real.sin r)]
  refine ⟨m, ?_⟩
  have h1 : (2 / Real.pi) * |r| ≤ Real.sin |r| := by
    have hr_abs_le : |r| ≤ Real.pi / 2 := abs_le.mpr ⟨hr_lo, hr_hi.le⟩
    exact Real.mul_le_sin (abs_nonneg r) hr_abs_le
  have h2 : Real.sin |r| = |Real.sin r| := by
    rcases le_total 0 r with hr0 | hr0
    · rw [abs_of_nonneg hr0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr0 (by linarith))]
    · rw [abs_of_nonpos hr0, Real.sin_neg, abs_of_nonpos
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le hr0 (by linarith))]
  have h3 : Real.sin δ ≤ δ := Real.sin_le hδ0.le
  have h4 : (2 / Real.pi) * |r| < δ := by linarith
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hdiv : |r| < (Real.pi / 2) * δ := by
    have hmul := mul_lt_mul_of_pos_left h4 Real.pi_pos
    have heq : Real.pi * ((2 / Real.pi) * |r|) = 2 * |r| := by
      field_simp [Real.pi_ne_zero]
    linarith
  change |r| < 2 * δ
  nlinarith [abs_nonneg r]

/-- Joint non-vacuity witness for Theorem 2 (`main_theorem_one_twentieth`): there exists a
non-zero function `f₀ ∈ subspaceVeps (1 / 20)` (and `0 ≤ quadraticQ f₀`). -/
theorem nonempty_nontrivial_subspaceVeps :
    ∃ f₀ ∈ subspaceVeps (1 / 20), f₀ ≠ 0 ∧ 0 ≤ quadraticQ f₀ := by
  let δ : ℝ := (Real.sqrt (3 / 8) * (1 / 20)) / 4
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    have hsq : Real.sqrt (3 / 8) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    dsimp only [δ]; linarith
  let f₀ : (Fin 3 → ℝ) → ℂ := fun θ ↦
    ((bump1D δ (θ 0) * bump1D δ (θ 1) * bump1D δ (θ 2) : ℝ) : ℂ)
  have hf₀_mem : f₀ ∈ subspaceVeps (1 / 20) := by
    refine ⟨fun _ ↦ Complex.ofReal_im _, ?_, ?_, ?_⟩
    · intro θ i
      dsimp only [f₀]
      fin_cases i <;> simp [bump1D_add_pi]
    · intro θ hnot
      dsimp only [f₀]
      by_contra hne
      have hreal_ne : bump1D δ (θ 0) * bump1D δ (θ 1) * bump1D δ (θ 2) ≠ 0 := by
        intro hz
        apply hne
        simp [hz]
      have h0 : bump1D δ (θ 0) ≠ 0 := fun hz ↦ hreal_ne (by simp [hz])
      have h1 : bump1D δ (θ 1) ≠ 0 := fun hz ↦ hreal_ne (by simp [hz])
      have h2 : bump1D δ (θ 2) ≠ 0 := fun hz ↦ hreal_ne (by simp [hz])
      have hcoord : ∀ i : Fin 3, ∃ k : ℤ,
          |θ i - (k : ℝ) * Real.pi| < Real.sqrt (3 / 8) * (1 / 20) := by
        intro i
        have hi : bump1D δ (θ i) ≠ 0 := by fin_cases i <;> assumption
        obtain ⟨k, hk⟩ := exists_int_pi_dist_lt_of_bump1D_ne_zero hδ0 hδ1 hi
        have hsq0 : 0 ≤ Real.sqrt (3 / 8) := Real.sqrt_nonneg _
        exact ⟨k, by dsimp only [δ] at hk; linarith⟩
      exact hnot (mem_periodicCylinder_of_coord_nhds (by norm_num) hcoord)
    · have hcont : Continuous f₀ :=
        Complex.continuous_ofReal.comp
          (((bump1D_continuous δ).comp (continuous_apply 0) |>.mul
            ((bump1D_continuous δ).comp (continuous_apply 1))).mul
            ((bump1D_continuous δ).comp (continuous_apply 2)))
      have hfin : Fact (volume cube2Pi3 < ⊤) := ⟨by
        rw [cube2Pi3_def, volume_pi_pi]
        exact ENNReal.prod_lt_top fun _ _ ↦ by
          rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top⟩
      have hbnd : ∀ θ : Fin 3 → ℝ, ‖f₀ θ‖ ≤ 1 := by
        intro θ
        have hb1 : ∀ x : ℝ, 0 ≤ bump1D δ x ∧ bump1D δ x ≤ 1 := fun x ↦ by
          refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
          have hcos1 : Real.cos x ^ 2 ≤ 1 := by
            nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)]
          have hcos2 : 0 ≤ Real.cos δ ^ 2 := sq_nonneg _
          linarith
        dsimp only [f₀]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (mul_nonneg (hb1 _).1 (hb1 _).1) (hb1 _).1)]
        calc
          bump1D δ (θ 0) * bump1D δ (θ 1) * bump1D δ (θ 2)
            ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (hb1 _).2 (hb1 _).2 (hb1 _).1 zero_le_one)
              (hb1 _).2 (hb1 _).1 (by positivity)
          _ = 1 := by norm_num
      exact MemLp.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbnd)
  refine ⟨f₀, hf₀_mem, ?_, main_theorem_one_twentieth hf₀_mem⟩
  intro hzero
  have hval := congr_fun hzero 0
  simp only [f₀, Pi.zero_apply, bump1D, Real.cos_zero, one_pow, Complex.ofReal_eq_zero] at hval
  have hcos_lt : Real.cos δ ^ 2 < 1 := by
    have hpos_sin : 0 < Real.sin δ :=
      Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [two_le_pi])
    nlinarith [Real.sin_sq_add_cos_sq δ]
  have hpos_b : 0 < max 0 (1 - Real.cos δ ^ 2) := lt_max_of_lt_right (by linarith)
  exact (mul_pos (mul_pos hpos_b hpos_b) hpos_b).ne' hval

end Papers.arxiv_2304_02345

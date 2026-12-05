module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgia Bellomonte, Camillo Trapani,
   "Topological aspects of quasi *-algebras with sufficiently many *-representations",
   arXiv:2304.05725, https://arxiv.org/abs/2304.05725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05725.LpFormTopologies

/-!
# Section 6, Example 6.4 (Part III): `C(K)` Companions and `τ_𝔉` (`L^{p/2}` Topology)

This module continues Example 6.4 (`ex_ellepi`, `main.tex:956-964`) of Bellomonte and Trapani,
*Topological aspects of quasi \*-algebras with sufficiently many \*-representations*
(`arXiv:2304.05725`):
- Part (c) (`lpHalfSeminorm`, `pLowerVal_ball_le_halfNorm`,
  `pLowerVal_unitBall_eq_halfNorm_of_nonneg`, `quarter_halfNorm_le_pLowerVal_unitBall`,
  `pLowerVal_unitBall_lt_halfNorm_of_signChange`, `tauFormLowerTopology_eq_lpHalfTopology_Lp`,
  `main.tex:964`): `τ_𝔉` coincides with the `L^{p/2}(K, m)` norm topology, and `p_{B₁}` is
  strictly smaller than `‖·‖_{p/2}` on sign-changing elements.
- Parts (a)–(c) companions for `(L^p(K, m), C(K))` (`isBoundedFormSet_PA_CK_iff`,
  `tauFormUpperTopology_eq_normTopology_CK`, `tauFormStarTopology_eq_normTopology_CK`,
  `tauFormStarTopology_eq_tauFormUpperTopology_CK`, `pLowerVal_CK_eq_Linfty`,
  `tauFormLowerTopology_eq_lpHalfTopology_CK`, `main.tex:956-964`).

Part (d) (`A^ℳ_b = L^∞(K, m)`) and the Banach quasi GA\*-algebra conclusions for both
`(L^p(K, m), L^∞(K, m))` and `(L^p(K, m), C(K))` are formalized in `LpGAStar.lean`.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_05725

open MeasureTheory
open scoped ComplexOrder Topology Uniformity NNReal ENNReal

/-! ## Part (c): `τ_𝔉` Coincides with the `L^{p/2}(K, m)` Norm Topology -/

/-- The `L^{p/2}(K, m)` seminorm (in fact norm) on `L^p(K, m)` for compact `K` and `p ≥ 2`
(`main.tex:964`). -/
noncomputable def lpHalfSeminorm {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    Seminorm ℂ (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) where
  toFun f := (eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal
  map_zero' := by
    rw [eLpNorm_congr_ae (Lp.coeFn_zero ℂ (ENNReal.ofReal p) (volume.restrict K)),
      eLpNorm_zero, ENNReal.toReal_zero]
  add_le' f g := by
    let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
    have hf : MemLp (f : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K) :=
      (Lp.memLp f).mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
    have hg : MemLp (g : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K) :=
      (Lp.memLp g).mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
    have htri := eLpNorm_add_le (μ := volume.restrict K) (f := (f : ℝ → ℂ)) (g := (g : ℝ → ℂ))
      (one_le_ofReal_half_of_two_le hp)
    rw [eLpNorm_congr_ae (Lp.coeFn_add f g)]
    calc
      (eLpNorm ((f : ℝ → ℂ) + (g : ℝ → ℂ)) (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal
          ≤ (eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K) +
              eLpNorm (g : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal :=
            ENNReal.toReal_mono
              (ENNReal.add_ne_top.mpr ⟨(memLp_iff.mp hf).ne, (memLp_iff.mp hg).ne⟩) htri
      _ = (eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal +
            (eLpNorm (g : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal :=
            ENNReal.toReal_add (memLp_iff.mp hf).ne (memLp_iff.mp hg).ne
  neg' f := by
    rw [eLpNorm_congr_ae (Lp.coeFn_neg f), eLpNorm_neg]
  smul' c f := by
    rw [eLpNorm_congr_ae (Lp.coeFn_smul c f), eLpNorm_const_smul, ENNReal.toReal_mul,
      ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg c)]

@[simp]
theorem lpHalfSeminorm_apply {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    (f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) :
    lpHalfSeminorm hK hp f =
      (eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal := by
  rfl

/-- The singleton seminorm family `{‖·‖_{p/2}}` generating the `L^{p/2}(K, m)` topology on
`L^p(K, m)`. -/
noncomputable def lpHalfSeminormFamily {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    SeminormFamily ℂ (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) Unit :=
  fun _ ↦ lpHalfSeminorm hK hp

@[simp]
theorem lpHalfSeminormFamily_apply {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    (i : Unit) : lpHalfSeminormFamily hK hp i = lpHalfSeminorm hK hp := by
  rfl

/-- The `L^{p/2}(K, m)` norm topology on `L^p(K, m)` (`main.tex:964`). -/
@[instance_reducible] noncomputable def lpHalfTopology {K : Set ℝ} (hK : IsCompact K)
    {p : ℝ} (hp : 2 ≤ p) :
    TopologicalSpace (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) :=
  (lpHalfSeminormFamily hK hp).moduleFilterBasis.topology

theorem withSeminorms_lpHalfTopology {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    @WithSeminorms ℂ (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) Unit _ _ _
      (lpHalfSeminormFamily hK hp) (lpHalfTopology hK hp) :=
  @WithSeminorms.mk ℂ _ Unit _ _ _ (lpHalfSeminormFamily hK hp) (lpHalfTopology hK hp) rfl

/-- Upper bound: `p_{B_R}(f) ≤ R * ‖f‖_{p/2}` for all `f ∈ L^p(K, m)`. -/
theorem pLowerVal_ball_le_halfNorm {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    {R : ℝ} (hR : 0 ≤ R) (f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    pLowerVal (A₀ := LinftySubmodule K p) (lpWeightBall hK hp R) f ≤
      R * lpHalfSeminorm hK hp f := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  let _ : ENNReal.HolderTriple (ENNReal.ofReal (p / 2)) (lpConjExp p) 1 :=
    holderTriple_half_conj_one hp
  refine pLowerVal_le (mul_nonneg hR (apply_nonneg (lpHalfSeminorm hK hp) f)) ?_
  intro φ hφ
  rcases (mem_lpWeightBall_iff hK hp).mp hφ with ⟨w, hw, _, hwR, rfl⟩
  rw [qunit_Linfty_eq, weightedForm_apply]
  have hae : (fun x ↦ f x * star ((lpOne hK p : ℝ → ℂ) x) * (w x : ℂ)) =ᵐ[volume.restrict K]
      fun x ↦ f x * (w x : ℂ) := by
    filter_upwards [coeFn_lpOne hK p] with x hx
    rw [hx, star_one, mul_one]
  rw [integral_congr_ae hae]
  have hf_half : MemLp (f : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K) :=
    (Lp.memLp f).mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
  have hwC : MemLp (fun x ↦ (w x : ℂ)) (lpConjExp p) (volume.restrict K) :=
    memLp_ofReal_complex hw
  have hint : Integrable (fun x ↦ f x * (w x : ℂ)) (volume.restrict K) :=
    memLp_one_iff_integrable.mp (hf_half.fun_mul hwC)
  have heLp : eLpNorm (fun x ↦ f x * (w x : ℂ)) 1 (volume.restrict K) ≤
      eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K) *
        eLpNorm w (lpConjExp p) (volume.restrict K) := by
    have h1 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := ENNReal.ofReal (p / 2))
      (q := lpConjExp p) (r := 1) (μ := volume.restrict K)
      (fun a b : ℂ ↦ a * b) 1 continuous_mul
      hf_half.aestronglyMeasurable hwC.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simp)
    have hw_enorm : eLpNorm (fun x ↦ (w x : ℂ)) (lpConjExp p) (volume.restrict K) =
        eLpNorm w (lpConjExp p) (volume.restrict K) :=
      eLpNorm_congr_norm_ae hwC.aestronglyMeasurable hw.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by simp)
    simpa only [hw_enorm, ENNReal.coe_one, one_mul] using h1
  have hlt : eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K) *
      eLpNorm w (lpConjExp p) (volume.restrict K) < ∞ :=
    ENNReal.mul_lt_top (memLp_iff.mp hf_half) (memLp_iff.mp hw)
  have htoReal : (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal ≤ R :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hwR).trans_eq (ENNReal.toReal_ofReal hR)
  calc
    ‖∫ x, f x * (w x : ℂ) ∂(volume.restrict K)‖
        ≤ ∫ x, ‖f x * (w x : ℂ)‖ ∂(volume.restrict K) := norm_integral_le_integral_norm _
    _ = (∫⁻ x, ‖f x * (w x : ℂ)‖ₑ ∂(volume.restrict K)).toReal :=
          integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable
    _ = (eLpNorm (fun x ↦ f x * (w x : ℂ)) 1 (volume.restrict K)).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
    _ ≤ (eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K) *
          eLpNorm w (lpConjExp p) (volume.restrict K)).toReal :=
          ENNReal.toReal_mono hlt.ne heLp
    _ = lpHalfSeminorm hK hp f * (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal :=
          ENNReal.toReal_mul
    _ ≤ lpHalfSeminorm hK hp f * R :=
          mul_le_mul_of_nonneg_left htoReal (apply_nonneg (lpHalfSeminorm hK hp) f)
    _ = R * lpHalfSeminorm hK hp f := mul_comm _ _

/-- Helper: given a non-negative function `g ∈ L^{p/2}(K, m)`, there exists a non-negative weight
`w ∈ L^s(K, m)` with `‖w‖_s ≤ 1` achieving `∫ g * w = ‖g‖_{p/2}`. -/
private lemma exists_dual_weight_half {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    {g : ℝ → ℝ} (hg_mem : MemLp g (ENNReal.ofReal (p / 2)) (volume.restrict K))
    (hg_nn : ∀ᵐ x ∂(volume.restrict K), 0 ≤ g x) :
    ∃ (w : ℝ → ℝ), MemLp w (lpConjExp p) (volume.restrict K) ∧
      (∀ x, 0 ≤ w x) ∧ eLpNorm w (lpConjExp p) (volume.restrict K) ≤ ENNReal.ofReal 1 ∧
      ∫ x, g x * w x ∂(volume.restrict K) =
        (eLpNorm g (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal := by
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
  set N := (eLpNorm g (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal
  by_cases hN0 : N = 0
  · refine ⟨0, MemLp.zero, fun _ ↦ le_rfl, by simp, ?_⟩
    simp [hN0]
  · have hN_pos : 0 < N := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hN0)
    by_cases h2 : p = 2
    · subst h2
      have hw_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (lpConjExp 2) (volume.restrict K) := by
        rw [lpConjExp_two]; exact memLp_const (1 : ℝ)
      have hw1 : eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) (lpConjExp 2) (volume.restrict K) ≤
          ENNReal.ofReal 1 := by
        rw [lpConjExp_two, eLpNorm_exponent_top aestronglyMeasurable_const]
        exact eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun _ ↦ by simp)
      refine ⟨fun _ ↦ 1, hw_mem, fun _ ↦ zero_le_one, hw1, ?_⟩
      have hg1 : Integrable g (volume.restrict K) := by
        have h1 : ENNReal.ofReal ((2 : ℝ) / 2) = 1 := by norm_num
        rw [h1] at hg_mem
        exact memLp_one_iff_integrable.mp hg_mem
      have h1 : ENNReal.ofReal ((2 : ℝ) / 2) = 1 := by norm_num
      simp only [mul_one]
      dsimp only [N]
      rw [h1, eLpNorm_one_eq_lintegral_eNorm hg1.aestronglyMeasurable,
        ← ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nn),
        ofReal_integral_eq_lintegral_ofReal hg1 hg_nn]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [hg_nn] with x hx
      exact (Real.eNorm_eq_ofReal hx).symm
    · have hlt : 2 < p := lt_of_le_of_ne hp (Ne.symm h2)
      let s : ℝ := p / (p - 2)
      have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
      have hp2_pos : 0 < p / 2 := by linarith
      have hexp_pos : 0 < p / 2 - 1 := by linarith
      let w : ℝ → ℝ := fun x ↦ (max (g x) 0) ^ (p / 2 - 1) / N ^ (p / 2 - 1)
      have hw_aesm : AEStronglyMeasurable w (volume.restrict K) := by
        have hcont : Continuous (fun y : ℝ ↦ y ^ (p / 2 - 1) / N ^ (p / 2 - 1)) :=
          (continuous_id.rpow_const fun _ ↦ Or.inr hexp_pos.le).div_const _
        exact hcont.comp_aestronglyMeasurable
          (hg_mem.aestronglyMeasurable.sup aestronglyMeasurable_const)
      have hw_nn : ∀ x, 0 ≤ w x := fun x ↦
        div_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (Real.rpow_nonneg hN_pos.le _)
      have hg_int_eq :
          ∫⁻ x, ‖g x‖ₑ ^ (p / 2) ∂(volume.restrict K) = ENNReal.ofReal (N ^ (p / 2)) := by
        have hlt_top := memLp_iff.mp hg_mem
        have hN_def : N = (∫⁻ x, ‖g x‖ₑ ^ (p / 2) ∂(volume.restrict K)).toReal ^ (1 / (p / 2)) := by
          dsimp [N]
          rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp2_pos).ne' ENNReal.ofReal_ne_top
            hg_mem.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
            ENNReal.toReal_ofReal hp2_pos.le, ENNReal.toReal_rpow]
        have hint_lt : ∫⁻ x, ‖g x‖ₑ ^ (p / 2) ∂(volume.restrict K) < ∞ := by
          rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp2_pos).ne' ENNReal.ofReal_ne_top
            hg_mem.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
            ENNReal.toReal_ofReal hp2_pos.le] at hlt_top
          by_contra htop
          rw [not_lt, top_le_iff] at htop
          rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt_top
          exact lt_irrefl _ hlt_top
        rw [hN_def, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp2_pos.ne',
          Real.rpow_one, ENNReal.ofReal_toReal hint_lt.ne]
      have hw_eLp : eLpNorm w (lpConjExp p) (volume.restrict K) = 1 := by
        rw [lpConjExp_of_gt_two hlt,
          eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hs_pos).ne' ENNReal.ofReal_ne_top hw_aesm,
          eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hs_pos.le]
        have hpt : (fun x ↦ ‖w x‖ₑ ^ s) =ᵐ[volume.restrict K]
            fun x ↦ ENNReal.ofReal (N ^ (p / 2))⁻¹ * ‖g x‖ₑ ^ (p / 2) := by
          filter_upwards [hg_nn] with x hx
          rw [Real.eNorm_eq_ofReal (hw_nn x),
            ENNReal.ofReal_rpow_of_nonneg (hw_nn x) hs_pos.le]
          dsimp [w]
          rw [max_eq_left hx, Real.div_rpow (Real.rpow_nonneg hx _)
            (Real.rpow_nonneg hN_pos.le _) s,
            ← Real.rpow_mul hx, ← Real.rpow_mul hN_pos.le,
            show (p / 2 - 1) * s = p / 2 by dsimp [s]; field_simp [show p - 2 ≠ 0 by linarith],
            div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg hx hp2_pos.le, ← Real.eNorm_eq_ofReal hx]
        rw [lintegral_congr_ae hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hg_int_eq,
          ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ (Real.rpow_pos_of_pos hN_pos (p / 2)).ne', ENNReal.ofReal_one,
          ENNReal.one_rpow]
      have hw_mem : MemLp w (lpConjExp p) (volume.restrict K) :=
        memLp_iff.mpr (by rw [hw_eLp]; exact ENNReal.one_lt_top)
      refine ⟨w, hw_mem, hw_nn, by rw [hw_eLp, ENNReal.ofReal_one], ?_⟩
      let _ : ENNReal.HolderTriple (ENNReal.ofReal (p / 2)) (lpConjExp p) 1 :=
        holderTriple_half_conj_one hp
      have hint : Integrable (fun x ↦ g x * w x) (volume.restrict K) :=
        memLp_one_iff_integrable.mp (hg_mem.fun_mul hw_mem)
      have hprod_nn : ∀ᵐ x ∂(volume.restrict K), 0 ≤ g x * w x := by
        filter_upwards [hg_nn] with x hx; exact mul_nonneg hx (hw_nn x)
      rw [← ENNReal.toReal_ofReal (integral_nonneg_of_ae hprod_nn),
        ofReal_integral_eq_lintegral_ofReal hint hprod_nn]
      have hpt : (fun x ↦ ENNReal.ofReal (g x * w x)) =ᵐ[volume.restrict K]
          fun x ↦ ENNReal.ofReal (N ^ (p / 2 - 1))⁻¹ * ‖g x‖ₑ ^ (p / 2) := by
        filter_upwards [hg_nn] with x hx
        have hr : g x * w x = (N ^ (p / 2 - 1))⁻¹ * g x ^ (p / 2) := by
          dsimp [w]
          rw [max_eq_left hx, mul_div_assoc', div_eq_inv_mul,
            ← Real.rpow_one_add' hx (by linarith)]
          congr 2; ring
        rw [hr, ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg hx hp2_pos.le, ← Real.eNorm_eq_ofReal hx]
      rw [lintegral_congr_ae hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hg_int_eq,
        ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity),
        ← div_eq_inv_mul, ← Real.rpow_sub hN_pos, show p / 2 - (p / 2 - 1) = 1 by ring,
        Real.rpow_one]

/-- Example 6.4(c) (`main.tex:964`): on a.e. non-negative real `f ∈ L^p(K, m)`,
`p_{B₁}(f) = ‖f‖_{p/2}` holds with exact equality. -/
theorem pLowerVal_unitBall_eq_halfNorm_of_nonneg {K : Set ℝ} (hK : IsCompact K) {p : ℝ}
    (hp : 2 ≤ p) (f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
    (hf_nn : ∀ᵐ x ∂(volume.restrict K), (f x).im = 0 ∧ 0 ≤ (f x).re) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    pLowerVal (A₀ := LinftySubmodule K p) (lpWeightBall hK hp 1) f = lpHalfSeminorm hK hp f := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  have hM_QA : PA (A₀ := LinftySubmodule K p) ⊆ QA (A₀ := LinftySubmodule K p) := fun _ h ↦ h.1
  have hB_bdd := isBoundedFormSet_lpWeightBall hK hp zero_le_one
  apply le_antisymm
  · simpa only [one_mul] using pLowerVal_ball_le_halfNorm hK hp zero_le_one f
  · have hg_mem : MemLp (fun x ↦ (f x).re) (ENNReal.ofReal (p / 2)) (volume.restrict K) :=
      ((Lp.memLp f).mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))).re
    have hg_nn : ∀ᵐ x ∂(volume.restrict K), 0 ≤ (f x).re := hf_nn.mono fun _ h ↦ h.2
    obtain ⟨w, hw, hw_nn, hw1, hint⟩ := exists_dual_weight_half hK hp hg_mem hg_nn
    have hmem : weightedForm hp hw ∈ lpWeightBall hK hp 1 :=
      (mem_lpWeightBall_iff hK hp).mpr ⟨w, hw, Filter.Eventually.of_forall hw_nn, hw1, rfl⟩
    have heq_norm :
        (eLpNorm (fun x ↦ (f x).re) (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal =
          lpHalfSeminorm hK hp f := by
      rw [lpHalfSeminorm_apply]
      congr 1
      refine eLpNorm_congr_norm_ae hg_mem.aestronglyMeasurable (Lp.aestronglyMeasurable f) ?_
      filter_upwards [hf_nn] with x ⟨him, _⟩
      have hfx : f x = ((f x).re : ℂ) := Complex.ext rfl (by simp [him])
      conv_rhs => rw [hfx]
      rw [Complex.norm_real]
    have hval : ‖weightedForm hp hw f (qunit _ (LinftySubmodule K p) : _)‖ =
        lpHalfSeminorm hK hp f := by
      rw [qunit_Linfty_eq, weightedForm_apply]
      have hae : (fun x ↦ f x * star ((lpOne hK p : ℝ → ℂ) x) * (w x : ℂ)) =ᵐ[volume.restrict K]
          fun x ↦ (((f x).re * w x : ℝ) : ℂ) := by
        filter_upwards [coeFn_lpOne hK p, hf_nn] with x h1 ⟨him, _⟩
        have hfx : f x = ((f x).re : ℂ) := Complex.ext rfl (by simp [him])
        rw [h1, star_one, mul_one, Complex.ofReal_mul]
        conv_lhs => rw [hfx]
      rw [integral_congr_ae hae,
        show (∫ x, (((f x).re * w x : ℝ) : ℂ) ∂(volume.restrict K)) =
          ((∫ x, (f x).re * w x ∂(volume.restrict K) : ℝ) : ℂ) from integral_ofReal,
        Complex.norm_real, Real.norm_eq_abs, hint,
        heq_norm, abs_of_nonneg (apply_nonneg (lpHalfSeminorm hK hp) f)]
    calc
      lpHalfSeminorm hK hp f
          = ‖weightedForm hp hw f (qunit _ (LinftySubmodule K p) : _)‖ := hval.symm
      _ ≤ pLowerVal (A₀ := LinftySubmodule K p) (lpWeightBall hK hp 1) f :=
          le_pLowerVal hM_QA hB_bdd hmem f

/-- Example 6.4(c) (`main.tex:964`): for every complex `f ∈ L^p(K, m)`,
`(1 / 4) * ‖f‖_{p/2} ≤ p_{B₁}(f)`, so `p_{B₁}` is an equivalent norm to `‖·‖_{p/2}`. -/
theorem quarter_halfNorm_le_pLowerVal_unitBall {K : Set ℝ} (hK : IsCompact K) {p : ℝ}
    (hp : 2 ≤ p) (f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    (1 / 4 : ℝ) * lpHalfSeminorm hK hp f ≤
      pLowerVal (A₀ := LinftySubmodule K p) (lpWeightBall hK hp 1) f := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  have hM_QA : PA (A₀ := LinftySubmodule K p) ⊆ QA (A₀ := LinftySubmodule K p) := fun _ h ↦ h.1
  have hB_bdd := isBoundedFormSet_lpWeightBall hK hp zero_le_one
  have hf_half : MemLp (f : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K) :=
    (Lp.memLp f).mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
  have hpart : ∀ (c : ℂ), ‖c‖ = 1 →
      (eLpNorm (fun x ↦ max ((c * f x).re) 0) (ENNReal.ofReal (p / 2))
        (volume.restrict K)).toReal ≤
      pLowerVal (A₀ := LinftySubmodule K p) (lpWeightBall hK hp 1) f := by
    intro c hc
    let g : ℝ → ℝ := fun x ↦ max ((c * f x).re) 0
    have hg_mem : MemLp g (ENNReal.ofReal (p / 2)) (volume.restrict K) :=
      ((hf_half.const_mul c).re).sup (memLp_const 0)
    obtain ⟨w, hw, hw_nn, hw1, hint⟩ :=
      exists_dual_weight_half hK hp hg_mem (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
    let E : Set ℝ := {x | 0 ≤ (c * f x).re}
    have hE_null : NullMeasurableSet E (volume.restrict K) :=
      aestronglyMeasurable_const.nullMeasurableSet_le (hf_half.const_mul c).re.aestronglyMeasurable
    obtain ⟨E₀, _, hE₀_meas, hE₀_ae⟩ := hE_null.exists_measurable_subset_ae_eq
    let wE : ℝ → ℝ := E₀.indicator w
    have hwE_aesm : AEStronglyMeasurable wE (volume.restrict K) :=
      hw.aestronglyMeasurable.indicator hE₀_meas
    have hwE_le : ∀ x, ‖wE x‖ ≤ ‖w x‖ := fun x ↦ by
      dsimp [wE]; by_cases hx : x ∈ E₀ <;> simp [hx]
    have hwE_eLp : eLpNorm wE (lpConjExp p) (volume.restrict K) ≤ ENNReal.ofReal 1 :=
      (eLpNorm_mono hwE_aesm hwE_le).trans hw1
    have hwE_mem : MemLp wE (lpConjExp p) (volume.restrict K) :=
      memLp_iff.mpr (lt_of_le_of_lt hwE_eLp ENNReal.ofReal_lt_top)
    have hwE_nn : ∀ x, 0 ≤ wE x := fun x ↦ by
      dsimp [wE]; by_cases hx : x ∈ E₀ <;> simp [hx, hw_nn x]
    have hmem : weightedForm hp hwE_mem ∈ lpWeightBall hK hp 1 :=
      (mem_lpWeightBall_iff hK hp).mpr
        ⟨wE, hwE_mem, Filter.Eventually.of_forall hwE_nn, hwE_eLp, rfl⟩
    have hpt : (fun x ↦ g x * w x) =ᵐ[volume.restrict K] fun x ↦ (c * f x).re * wE x := by
      filter_upwards [hE₀_ae] with x hx_eq
      dsimp only [g, wE]
      have hiff : x ∈ E₀ ↔ 0 ≤ (c * f x).re := by
        simpa [E] using hx_eq
      by_cases hx : x ∈ E₀
      · rw [Set.indicator_of_mem hx, max_eq_left (hiff.mp hx)]
      · have hle : (c * f x).re ≤ 0 := le_of_not_ge (mt hiff.mpr hx)
        rw [Set.indicator_of_notMem hx, max_eq_right hle, mul_zero, zero_mul]
    let _ : ENNReal.HolderTriple (ENNReal.ofReal (p / 2)) (lpConjExp p) 1 :=
      holderTriple_half_conj_one hp
    have hint_cfw : Integrable (fun x ↦ c * f x * (wE x : ℂ)) (volume.restrict K) :=
      memLp_one_iff_integrable.mp ((hf_half.const_mul c).fun_mul (memLp_ofReal_complex hwE_mem))
    have hval_ge : (eLpNorm g (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal ≤
        ‖weightedForm hp hwE_mem f (qunit _ (LinftySubmodule K p) : _)‖ := by
      rw [← hint, qunit_Linfty_eq, weightedForm_apply]
      have hae : (fun x ↦ f x * star ((lpOne hK p : ℝ → ℂ) x) * (wE x : ℂ)) =ᵐ[volume.restrict K]
          fun x ↦ f x * (wE x : ℂ) := by
        filter_upwards [coeFn_lpOne hK p] with x hx; rw [hx, star_one, mul_one]
      rw [integral_congr_ae hae]
      have hmul : ‖∫ x, f x * (wE x : ℂ) ∂(volume.restrict K)‖ =
          ‖∫ x, c * f x * (wE x : ℂ) ∂(volume.restrict K)‖ := by
        have h1 : (fun x ↦ c * f x * (wE x : ℂ)) = fun x ↦ c * (f x * (wE x : ℂ)) := by
          ext x; ring
        rw [h1, integral_const_mul, norm_mul, hc, one_mul]
      rw [hmul]
      calc
        ∫ x, g x * w x ∂(volume.restrict K)
            = ∫ x, (c * f x * (wE x : ℂ)).re ∂(volume.restrict K) := by
              refine integral_congr_ae ?_
              filter_upwards [hpt] with x hx
              rw [hx, mul_comm (c * f x) (wE x : ℂ), Complex.re_ofReal_mul, mul_comm]
        _ = (∫ x, c * f x * (wE x : ℂ) ∂(volume.restrict K)).re := by
              simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_cfw
        _ ≤ ‖∫ x, c * f x * (wE x : ℂ) ∂(volume.restrict K)‖ := Complex.re_le_norm _
    exact hval_ge.trans (le_pLowerVal hM_QA hB_bdd hmem f)
  have h1 := hpart 1 (by simp)
  have h2 := hpart (-1) (by simp)
  have h3 := hpart (-Complex.I) (by simp)
  have h4 := hpart Complex.I (by simp)
  let g₁ : ℝ → ℝ := fun x ↦ max (((1 : ℂ) * f x).re) 0
  let g₂ : ℝ → ℝ := fun x ↦ max (((-1 : ℂ) * f x).re) 0
  let g₃ : ℝ → ℝ := fun x ↦ max (((-Complex.I) * f x).re) 0
  let g₄ : ℝ → ℝ := fun x ↦ max ((Complex.I * f x).re) 0
  have hmem_g : ∀ c : ℂ, MemLp (fun x ↦ max ((c * f x).re) 0) (ENNReal.ofReal (p / 2))
      (volume.restrict K) := fun c ↦ ((hf_half.const_mul c).re).sup (memLp_const 0)
  have hpt_le : ∀ x, ‖f x‖ ≤ ‖g₁ x + g₂ x + g₃ x + g₄ x‖ := fun x ↦ by
    have hre : |(f x).re| = g₁ x + g₂ x := by
      dsimp [g₁, g₂]; simp only [one_mul, neg_mul, Complex.neg_re]
      rcases le_total 0 (f x).re with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]
    have him : |(f x).im| = g₃ x + g₄ x := by
      dsimp [g₃, g₄]; simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
      rcases le_total 0 (f x).im with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]
    have hnn : 0 ≤ g₁ x + g₂ x + g₃ x + g₄ x := by
      have : 0 ≤ g₁ x := le_max_right _ _
      have : 0 ≤ g₂ x := le_max_right _ _
      have : 0 ≤ g₃ x := le_max_right _ _
      have : 0 ≤ g₄ x := le_max_right _ _
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hbound := Complex.norm_le_abs_re_add_abs_im (f x)
    linarith
  have hsum_le : lpHalfSeminorm hK hp f ≤
      (eLpNorm g₁ (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal +
      (eLpNorm g₂ (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal +
      (eLpNorm g₃ (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal +
      (eLpNorm g₄ (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal := by
    have hm1 := hmem_g 1
    have hm2 := hmem_g (-1)
    have hm3 := hmem_g (-Complex.I)
    have hm4 := hmem_g Complex.I
    have hp12 := one_le_ofReal_half_of_two_le hp
    have hle1 : eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K) ≤
        eLpNorm (g₁ + g₂ + g₃ + g₄) (ENNReal.ofReal (p / 2)) (volume.restrict K) :=
      eLpNorm_mono (Lp.aestronglyMeasurable f) hpt_le
    have hle2 : eLpNorm (g₁ + g₂ + g₃ + g₄) (ENNReal.ofReal (p / 2)) (volume.restrict K) ≤
        eLpNorm g₁ (ENNReal.ofReal (p / 2)) (volume.restrict K) +
        eLpNorm g₂ (ENNReal.ofReal (p / 2)) (volume.restrict K) +
        eLpNorm g₃ (ENNReal.ofReal (p / 2)) (volume.restrict K) +
        eLpNorm g₄ (ENNReal.ofReal (p / 2)) (volume.restrict K) := by
      calc
        eLpNorm (g₁ + g₂ + g₃ + g₄) (ENNReal.ofReal (p / 2)) (volume.restrict K)
            ≤ eLpNorm (g₁ + g₂ + g₃) (ENNReal.ofReal (p / 2)) (volume.restrict K) +
              eLpNorm g₄ (ENNReal.ofReal (p / 2)) (volume.restrict K) :=
              eLpNorm_add_le hp12
        _ ≤ eLpNorm (g₁ + g₂) (ENNReal.ofReal (p / 2)) (volume.restrict K) +
              eLpNorm g₃ (ENNReal.ofReal (p / 2)) (volume.restrict K) +
              eLpNorm g₄ (ENNReal.ofReal (p / 2)) (volume.restrict K) := by
              gcongr
              exact eLpNorm_add_le hp12
        _ ≤ eLpNorm g₁ (ENNReal.ofReal (p / 2)) (volume.restrict K) +
              eLpNorm g₂ (ENNReal.ofReal (p / 2)) (volume.restrict K) +
              eLpNorm g₃ (ENNReal.ofReal (p / 2)) (volume.restrict K) +
              eLpNorm g₄ (ENNReal.ofReal (p / 2)) (volume.restrict K) := by
              gcongr
              exact eLpNorm_add_le hp12
    have hne1 := (memLp_iff.mp hm1).ne
    have hne2 := (memLp_iff.mp hm2).ne
    have hne3 := (memLp_iff.mp hm3).ne
    have hne4 := (memLp_iff.mp hm4).ne
    have hne12 := ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩
    have hne123 := ENNReal.add_ne_top.mpr ⟨hne12, hne3⟩
    have hne_sum := ENNReal.add_ne_top.mpr ⟨hne123, hne4⟩
    calc
      lpHalfSeminorm hK hp f
          ≤ (eLpNorm g₁ (ENNReal.ofReal (p / 2)) (volume.restrict K) +
              eLpNorm g₂ (ENNReal.ofReal (p / 2)) (volume.restrict K) +
              eLpNorm g₃ (ENNReal.ofReal (p / 2)) (volume.restrict K) +
              eLpNorm g₄ (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal :=
            ENNReal.toReal_mono hne_sum (hle1.trans hle2)
      _ = (eLpNorm g₁ (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal +
          (eLpNorm g₂ (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal +
          (eLpNorm g₃ (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal +
          (eLpNorm g₄ (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal := by
            rw [ENNReal.toReal_add hne123 hne4, ENNReal.toReal_add hne12 hne3,
              ENNReal.toReal_add hne1 hne2]
  linarith

/-- Example 6.4(c) (`main.tex:964`): `τ_𝔉` coincides with the `L^{p/2}(K, m)` norm topology. -/
theorem tauFormLowerTopology_eq_lpHalfTopology_Lp {K : Set ℝ} (hK : IsCompact K)
    {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    let M := PA (A₀ := LinftySubmodule K p)
    let hM : M ⊆ QA (A₀ := LinftySubmodule K p) := fun _ h ↦ h.1
    tauFormLowerTopology (A₀ := LinftySubmodule K p) M hM = lpHalfTopology hK hp := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  let M := PA (A₀ := LinftySubmodule K p)
  have hM : M ⊆ QA (A₀ := LinftySubmodule K p) := fun _ h ↦ h.1
  apply le_antisymm
  · refine continuous_id_iff_le.mp (WithSeminorms.continuous_of_isBounded
      (withSeminorms_tauFormLower M hM) (withSeminorms_lpHalfTopology hK hp)
      (LinearMap.id : _ →ₗ[ℂ] _) fun _ ↦ ?_)
    let B₁ : BoundedFormSets M :=
      ⟨lpWeightBall hK hp 1, isBoundedFormSet_lpWeightBall hK hp zero_le_one⟩
    refine ⟨{B₁}, 4, fun a ↦ ?_⟩
    simp only [Finset.sup_singleton, Seminorm.comp_apply, LinearMap.id_apply,
      lpHalfSeminormFamily_apply, smul_apply, NNReal.smul_def, smul_eq_mul,
      tauFormLowerSeminorms_apply, pLowerSeminorm_apply]
    have hq := quarter_halfNorm_le_pLowerVal_unitBall hK hp a
    push_cast
    linarith
  · refine continuous_id_iff_le.mp (WithSeminorms.continuous_of_isBounded
      (withSeminorms_lpHalfTopology hK hp) (withSeminorms_tauFormLower M hM)
      (LinearMap.id : _ →ₗ[ℂ] _) fun F ↦ ?_)
    obtain ⟨R, hR, hsub⟩ := (isBoundedFormSet_PA_iff hK hp).mp F.2
    refine ⟨{()}, ⟨R, hR⟩, fun a ↦ ?_⟩
    simp only [Finset.sup_singleton, Seminorm.comp_apply, LinearMap.id_apply,
      lpHalfSeminormFamily_apply, tauFormLowerSeminorms_apply, pLowerSeminorm_apply]
    have hle : pLowerVal (A₀ := LinftySubmodule K p) F.1 a ≤
        pLowerVal (A₀ := LinftySubmodule K p) (lpWeightBall hK hp R) a := by
      refine pLowerVal_le (pLowerVal_nonneg _ _) fun φ hφ ↦
        le_pLowerVal hM (isBoundedFormSet_lpWeightBall hK hp hR) (hsub hφ) a
    exact hle.trans (pLowerVal_ball_le_halfNorm hK hp hR a)

/-- Example 6.4(c) (`main.tex:964`): on `K = [0, 1]` and `p ≥ 2`, exact equality
`p_{B₁}(f) = ‖f‖_{p/2}` fails for sign-changing `f ∈ L^p(K, m)`: the sign-changing step function
`f = 1_{[0, 1/2]} - 1_{(1/2, 1]}` satisfies `‖f‖_{p/2} = 1` while
`p_{B₁}(f) ≤ (1 / 2) ^ (2 / p) < 1` (and for `w ≡ 1`, `φ_w(f, 1) = 0`), showing that `p_{B₁}` is
strictly an equivalent norm to `‖·‖_{p/2}` rather than identically equal to it. -/
theorem pLowerVal_unitBall_lt_halfNorm_of_signChange {p : ℝ} (hp : 2 ≤ p) :
    let K : Set ℝ := Set.Icc (0 : ℝ) 1
    let hK : IsCompact K := isCompact_Icc
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    ∃ f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K),
      ((f : ℝ → ℂ) =ᵐ[volume.restrict K] fun x ↦
        (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) x -
          (Set.Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) x) ∧
      lpHalfSeminorm hK hp f = 1 ∧
      pLowerVal (A₀ := LinftySubmodule K p) (lpWeightBall hK hp 1) f <
        lpHalfSeminorm hK hp f := by
  let K : Set ℝ := Set.Icc (0 : ℝ) 1
  let hK : IsCompact K := isCompact_Icc
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  let fRaw : ℝ → ℂ := fun x ↦ if x ≤ 1 / 2 then (1 : ℂ) else -1
  have hf_meas : Measurable fRaw :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hf_mem : MemLp fRaw (ENNReal.ofReal p) (volume.restrict K) := by
    refine MemLp.of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [fRaw]
    split_ifs <;> simp
  let f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K) := hf_mem.toLp fRaw
  have hf_ae_ind : (f : ℝ → ℂ) =ᵐ[volume.restrict K] fun x ↦
      (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) x -
        (Set.Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) x := by
    filter_upwards [hf_mem.coeFn_toLp, ae_restrict_mem hK.measurableSet] with x hx hxK
    rw [hx]
    dsimp only [fRaw]
    by_cases hle : x ≤ 1 / 2
    · have h1 : x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hxK.1, hle⟩
      have h2 : x ∉ Set.Ioc (1 / 2 : ℝ) 1 := fun h ↦ not_lt_of_ge hle h.1
      simp only [hle, ↓reduceIte, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, sub_zero]
    · have hgt : 1 / 2 < x := lt_of_not_ge hle
      have h1 : x ∉ Set.Icc (0 : ℝ) (1 / 2) := fun h ↦ hle h.2
      have h2 : x ∈ Set.Ioc (1 / 2 : ℝ) 1 := ⟨hgt, hxK.2⟩
      simp only [hle, ↓reduceIte, Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_sub]
  have hp2_pos : 0 < p / 2 := by linarith
  have h_half : lpHalfSeminorm hK hp f = 1 := by
    rw [lpHalfSeminorm_apply]
    have heq1 : eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K) =
        eLpNorm (fun _ : ℝ ↦ (1 : ℂ)) (ENNReal.ofReal (p / 2)) (volume.restrict K) := by
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable f) aestronglyMeasurable_const ?_
      filter_upwards [hf_mem.coeFn_toLp] with x hx
      rw [hx]; dsimp only [fRaw]; split_ifs <;> simp
    rw [heq1, eLpNorm_const' (1 : ℂ) (ENNReal.ofReal_pos.mpr hp2_pos).ne' ENNReal.ofReal_ne_top]
    have hμ : (volume.restrict K) Set.univ = 1 := by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
        sub_zero, ENNReal.ofReal_one]
    simp [hμ]
  have h_lower_le : pLowerVal (A₀ := LinftySubmodule K p) (lpWeightBall hK hp 1) f ≤
      (1 / 2 : ℝ) ^ (2 / p) := by
    refine pLowerVal_le (Real.rpow_nonneg (by norm_num) _) fun φ hφ ↦ ?_
    rcases (mem_lpWeightBall_iff hK hp).mp hφ with ⟨w, hw, hw_nn, hw1, rfl⟩
    rw [qunit_Linfty_eq, weightedForm_apply]
    let S₁ : Set ℝ := Set.Iic (1 / 2 : ℝ)
    have hae : (fun x ↦ f x * star ((lpOne hK p : ℝ → ℂ) x) * (w x : ℂ)) =ᵐ[volume.restrict K]
        fun x ↦ (((S₁.indicator w x - S₁ᶜ.indicator w x : ℝ) : ℂ)) := by
      filter_upwards [hf_mem.coeFn_toLp, coeFn_lpOne hK p] with x hfx h1
      rw [hfx, h1, star_one, mul_one]
      dsimp only [fRaw]
      by_cases hx : x ≤ 1 / 2
      · have hxS : x ∈ S₁ := hx
        have hxNc : x ∉ S₁ᶜ := Set.notMem_compl_iff.mpr hxS
        simp only [hx, ↓reduceIte, one_mul, Set.indicator_of_mem hxS,
          Set.indicator_of_notMem hxNc, sub_zero]
      · have hxN : x ∉ S₁ := hx
        have hxS : x ∈ S₁ᶜ := hx
        simp only [hx, ↓reduceIte, neg_one_mul, Set.indicator_of_notMem hxN,
          Set.indicator_of_mem hxS, zero_sub, Complex.ofReal_neg]
    rw [integral_congr_ae hae,
      show (∫ x, (((S₁.indicator w x - S₁ᶜ.indicator w x : ℝ) : ℂ)) ∂(volume.restrict K)) =
        ((∫ x, (S₁.indicator w x - S₁ᶜ.indicator w x) ∂(volume.restrict K) : ℝ) : ℂ)
        from integral_ofReal,
      Complex.norm_real, Real.norm_eq_abs]
    have hw_int : Integrable w (volume.restrict K) :=
      memLp_one_iff_integrable.mp (hw.mono_exponent (one_le_lpConjExp hp))
    have hw_S₁ : Integrable (S₁.indicator w) (volume.restrict K) :=
      hw_int.indicator measurableSet_Iic
    have hw_S₂ : Integrable (S₁ᶜ.indicator w) (volume.restrict K) :=
      hw_int.indicator measurableSet_Iic.compl
    rw [integral_sub hw_S₁ hw_S₂]
    have hI₁_nn : 0 ≤ ∫ x, S₁.indicator w x ∂(volume.restrict K) :=
      integral_nonneg_of_ae (hw_nn.mono fun x hx ↦ Set.indicator_nonneg (fun _ _ ↦ hx) x)
    have hI₂_nn : 0 ≤ ∫ x, S₁ᶜ.indicator w x ∂(volume.restrict K) :=
      integral_nonneg_of_ae (hw_nn.mono fun x hx ↦ Set.indicator_nonneg (fun _ _ ↦ hx) x)
    have hbound_half : ∀ E : Set ℝ, MeasurableSet E →
        (volume.restrict K) E = ENNReal.ofReal (1 / 2) →
        ∫ x, E.indicator w x ∂(volume.restrict K) ≤ (1 / 2 : ℝ) ^ (2 / p) := by
      intro E hE hEK
      let u : ℝ → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
      have hu_meas : AEStronglyMeasurable u (volume.restrict K) :=
        aestronglyMeasurable_const.indicator hE
      have hprod_eq : E.indicator w = fun x ↦ u x * w x := by
        ext x; dsimp only [u]; by_cases hx : x ∈ E <;> simp [hx]
      have hu_eLp : eLpNorm u (ENNReal.ofReal (p / 2)) (volume.restrict K) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 / p)) := by
        dsimp only [u]
        rw [eLpNorm_indicator_const hE.nullMeasurableSet (ENNReal.ofReal_pos.mpr hp2_pos).ne'
          ENNReal.ofReal_ne_top, hEK]
        simp only [Real.eNorm_eq_ofReal zero_le_one, ENNReal.ofReal_one, one_mul,
          ENNReal.toReal_ofReal hp2_pos.le, one_div_div]
        rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by positivity)]
      let _ : ENNReal.HolderTriple (ENNReal.ofReal (p / 2)) (lpConjExp p) 1 :=
        holderTriple_half_conj_one hp
      have hholder := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := ENNReal.ofReal (p / 2))
        (q := lpConjExp p) (r := 1) (μ := volume.restrict K)
        (fun a b : ℝ ↦ a * b) 1 continuous_mul hu_meas hw.aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ by simp)
      simp only [ENNReal.coe_one, one_mul, ← hprod_eq] at hholder
      have hint_Ew : Integrable (E.indicator w) (volume.restrict K) := hw_int.indicator hE
      have he_nn : ∀ᵐ x ∂(volume.restrict K), 0 ≤ E.indicator w x :=
        hw_nn.mono fun x hx ↦ Set.indicator_nonneg (fun _ _ ↦ hx) x
      have hint_eq : ENNReal.ofReal (∫ x, E.indicator w x ∂(volume.restrict K)) =
          eLpNorm (E.indicator w) 1 (volume.restrict K) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_Ew he_nn,
          eLpNorm_one_eq_lintegral_eNorm hint_Ew.aestronglyMeasurable]
        refine lintegral_congr_ae (he_nn.mono fun x hx ↦ ?_)
        exact (Real.eNorm_eq_ofReal hx).symm
      have hle_enn : ENNReal.ofReal (∫ x, E.indicator w x ∂(volume.restrict K)) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 / p)) := by
        calc
          ENNReal.ofReal (∫ x, E.indicator w x ∂(volume.restrict K))
              = eLpNorm (E.indicator w) 1 (volume.restrict K) := hint_eq
          _ ≤ eLpNorm u (ENNReal.ofReal (p / 2)) (volume.restrict K) *
                eLpNorm w (lpConjExp p) (volume.restrict K) := hholder
          _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 / p)) * ENNReal.ofReal 1 := by
                rw [hu_eLp]; gcongr
          _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 / p)) := by simp
      exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (by norm_num) _)).mp hle_enn
    have hKS₁ : (volume.restrict K) S₁ = ENNReal.ofReal (1 / 2) := by
      rw [Measure.restrict_apply measurableSet_Iic]
      have hinter : S₁ ∩ K = Set.Icc (0 : ℝ) (1 / 2) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, S₁, K]
        exact ⟨fun ⟨hx1, hx2, _⟩ ↦ ⟨hx2, hx1⟩, fun ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1, by linarith⟩⟩
      rw [hinter, Real.volume_Icc, sub_zero]
    have hKS₂ : (volume.restrict K) S₁ᶜ = ENNReal.ofReal (1 / 2) := by
      rw [Measure.restrict_apply measurableSet_Iic.compl]
      have hinter : S₁ᶜ ∩ K = Set.Ioc (1 / 2 : ℝ) 1 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Iic, not_le,
          Set.mem_Icc, Set.mem_Ioc, S₁, K]
        exact ⟨fun ⟨hx1, _, hx2⟩ ↦ ⟨hx1, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨hx1, by linarith, hx2⟩⟩
      rw [hinter, Real.volume_Ioc]
      norm_num
    have hI₁_le := hbound_half S₁ measurableSet_Iic hKS₁
    have hI₂_le := hbound_half S₁ᶜ measurableSet_Iic.compl hKS₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlt_one : (1 / 2 : ℝ) ^ (2 / p) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  exact ⟨f, hf_ae_ind, h_half, h_lower_le.trans_lt (hlt_one.trans_eq h_half.symm)⟩

/-! ### Companions for `(L^p(K, m), C(K))` (`main.tex:956-964`) -/

private lemma pa_subset_qa {A : Type*} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A]
    [StarModule ℂ A] {A₀ : Submodule ℂ A} [QuasiStarAlgebra A A₀] [TopologicalSpace A] :
    PA (A₀ := A₀) ⊆ QA (A₀ := A₀) :=
  fun _ h ↦ h.1

private lemma topology_eq_of_boundedFormSets_eq
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    {M₁ M₂ : Set (SesquilinearForm A)} (hM : M₁ = M₂)
    {τ₁ τ₂ : TopologicalSpace A}
    {p₁ : SeminormFamily ℂ A (BoundedFormSets M₁)}
    {p₂ : SeminormFamily ℂ A (BoundedFormSets M₂)}
    (hp₁ : @WithSeminorms ℂ A (BoundedFormSets M₁) _ _ _ p₁ τ₁)
    (hp₂ : @WithSeminorms ℂ A (BoundedFormSets M₂) _ _ _ p₂ τ₂)
    (hval : ∀ (F : Set (SesquilinearForm A))
      (hF₁ : F ∈ BoundedFormSets M₁) (hF₂ : F ∈ BoundedFormSets M₂) (a : A),
      p₁ ⟨F, hF₁⟩ a = p₂ ⟨F, hF₂⟩ a) :
    τ₁ = τ₂ := by
  apply le_antisymm
  · refine continuous_id_iff_le.mp (WithSeminorms.continuous_of_isBounded hp₁ hp₂
      (LinearMap.id : A →ₗ[ℂ] A) fun F ↦ ?_)
    have hF₁ : F.1 ∈ BoundedFormSets M₁ := by rw [hM]; exact F.2
    refine ⟨{⟨F.1, hF₁⟩}, 1, fun a ↦ ?_⟩
    simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.id_apply]
    exact (hval F.1 hF₁ F.2 a).ge
  · refine continuous_id_iff_le.mp (WithSeminorms.continuous_of_isBounded hp₂ hp₁
      (LinearMap.id : A →ₗ[ℂ] A) fun F ↦ ?_)
    have hF₂ : F.1 ∈ BoundedFormSets M₂ := by rw [← hM]; exact F.2
    refine ⟨{⟨F.1, hF₂⟩}, 1, fun a ↦ ?_⟩
    simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.id_apply]
    exact (hval F.1 F.2 hF₂ a).le

/-- Example 6.4(a) (`main.tex:956, 961`) for `(L^p(K, m), C(K))`: a subset `ℱ ⊆ ℳ` is bounded
if and only if it is contained in an `L^s(K, m)` ball centered at `0`. -/
theorem isBoundedFormSet_PA_CK_iff {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    {F : Set (SesquilinearForm (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)))} :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    IsBoundedFormSet (PA (A₀ := CKSubmodule K p)) F ↔
      ∃ R : ℝ, 0 ≤ R ∧ F ⊆ lpWeightBall hK hp R := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  dsimp only
  rw [PA_CK_eq_PA_Linfty hK hp]
  exact isBoundedFormSet_PA_iff hK hp

/-- Example 6.4(b) (`main.tex:956, 962-963`) for `(L^p(K, m), C(K))`: `τ^𝔉` coincides with
the `L^p(K, m)` norm topology. -/
theorem tauFormUpperTopology_eq_normTopology_CK {K : Set ℝ} (hK : IsCompact K)
    {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    let M := PA (A₀ := CKSubmodule K p)
    let hM : M ⊆ QA (A₀ := CKSubmodule K p) := fun _ h ↦ h.1
    tauFormUpperTopology (A₀ := CKSubmodule K p) M hM =
      (inferInstance : TopologicalSpace (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p; let _ := unitalQuasiStarAlgebra_Linfty hK p
  have htop := topology_eq_of_boundedFormSets_eq (PA_CK_eq_PA_Linfty hK hp)
    (withSeminorms_tauFormUpper (A₀ := CKSubmodule K p) (PA (A₀ := CKSubmodule K p)) pa_subset_qa)
    (withSeminorms_tauFormUpper (A₀ := LinftySubmodule K p)
      (PA (A₀ := LinftySubmodule K p)) pa_subset_qa)
    fun F _ _ a ↦ by simp only [tauFormUpperSeminorms_apply, pUpperSeminorm_apply]
  exact htop.trans (tauFormUpperTopology_eq_normTopology_Lp hK hp)

/-- Example 6.4(b) (`main.tex:956, 962-963`) for `(L^p(K, m), C(K))`: `τ^𝔉_*` coincides with
the `L^p(K, m)` norm topology. -/
theorem tauFormStarTopology_eq_normTopology_CK {K : Set ℝ} (hK : IsCompact K)
    {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    let M := PA (A₀ := CKSubmodule K p)
    let hM : M ⊆ QA (A₀ := CKSubmodule K p) := fun _ h ↦ h.1
    tauFormStarTopology (A₀ := CKSubmodule K p) M hM =
      (inferInstance : TopologicalSpace (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p; let _ := unitalQuasiStarAlgebra_Linfty hK p
  have htop := topology_eq_of_boundedFormSets_eq (PA_CK_eq_PA_Linfty hK hp)
    (withSeminorms_tauFormStar (A₀ := CKSubmodule K p) (PA (A₀ := CKSubmodule K p)) pa_subset_qa)
    (withSeminorms_tauFormStar (A₀ := LinftySubmodule K p)
      (PA (A₀ := LinftySubmodule K p)) pa_subset_qa)
    fun F _ _ a ↦ by simp only [tauFormStarSeminorms_apply, pStarSeminorm_apply]
  exact htop.trans (tauFormStarTopology_eq_normTopology_Lp hK hp)

/-- Example 6.4(b) (`main.tex:956, 962`) for `(L^p(K, m), C(K))`: `τ^𝔉_* = τ^𝔉`. -/
theorem tauFormStarTopology_eq_tauFormUpperTopology_CK {K : Set ℝ} (hK : IsCompact K)
    {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    let M := PA (A₀ := CKSubmodule K p)
    let hM : M ⊆ QA (A₀ := CKSubmodule K p) := fun _ h ↦ h.1
    tauFormStarTopology (A₀ := CKSubmodule K p) M hM =
      tauFormUpperTopology (A₀ := CKSubmodule K p) M hM := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p
  exact (tauFormStarTopology_eq_normTopology_CK hK hp).trans
    (tauFormUpperTopology_eq_normTopology_CK hK hp).symm

/-- The canonical additive uniformity of `τ^𝔉_*` on `(L^p(K, m), C(K))` coincides with the
`L^p(K, m)` metric uniformity. -/
theorem tauFormStarUniformSpace_eq_normUniformSpace_CK {K : Set ℝ} (hK : IsCompact K)
    {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    let M := PA (A₀ := CKSubmodule K p)
    let hM : M ⊆ QA (A₀ := CKSubmodule K p) := fun _ h ↦ h.1
    tauFormStarUniformSpace (A₀ := CKSubmodule K p) M hM =
      (inferInstance : UniformSpace (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p
  let M := PA (A₀ := CKSubmodule K p)
  have hM : M ⊆ QA (A₀ := CKSubmodule K p) := fun _ h ↦ h.1
  dsimp only
  rw [← IsUniformAddGroup.rightUniformSpace_eq
    (G := Lp ℂ (ENNReal.ofReal p) (volume.restrict K))]
  apply UniformSpace.ext
  rw [uniformity_tauFormStarUniformSpace M hM, tauFormStarTopology_eq_normTopology_CK hK hp]
  simpa [sub_eq_add_neg] using
    (uniformity_eq_comap_nhds_zero' (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))).symm

/-- For any form set `ℱ` and `f ∈ L^p(K, m)`, `p_ℱ(f)` coincides for `(L^p(K, m), C(K))` and
`(L^p(K, m), L^∞(K, m))` because both share the unit `1`. -/
theorem pLowerVal_CK_eq_Linfty {K : Set ℝ} (hK : IsCompact K) (p : ℝ)
    (F : Set (SesquilinearForm (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))))
    (f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) :
    let _ := unitalQuasiStarAlgebra_CK hK p
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    pLowerVal (A₀ := CKSubmodule K p) F f = pLowerVal (A₀ := LinftySubmodule K p) F f := by
  let _ := unitalQuasiStarAlgebra_CK hK p
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  dsimp only
  rw [pLowerVal_def, pLowerVal_def]
  refine congrArg sSup (Set.image_congr fun φ _ ↦ ?_)
  rw [qunit_CK_eq hK p, qunit_Linfty_eq hK p]

/-- Example 6.4(c) (`main.tex:956, 964`) for `(L^p(K, m), C(K))`: on a.e. non-negative real
`f ∈ L^p(K, m)`, `p_{B₁}(f) = ‖f‖_{p/2}` holds with exact equality. -/
theorem pLowerVal_unitBall_eq_halfNorm_of_nonneg_CK {K : Set ℝ} (hK : IsCompact K) {p : ℝ}
    (hp : 2 ≤ p) (f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
    (hf_nn : ∀ᵐ x ∂(volume.restrict K), (f x).im = 0 ∧ 0 ≤ (f x).re) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    pLowerVal (A₀ := CKSubmodule K p) (lpWeightBall hK hp 1) f = lpHalfSeminorm hK hp f := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  dsimp only
  rw [pLowerVal_CK_eq_Linfty]
  exact pLowerVal_unitBall_eq_halfNorm_of_nonneg hK hp f hf_nn

/-- Example 6.4(c) (`main.tex:956, 964`) for `(L^p(K, m), C(K))`: for every complex
`f ∈ L^p(K, m)`, `(1 / 4) * ‖f‖_{p/2} ≤ p_{B₁}(f)`. -/
theorem quarter_halfNorm_le_pLowerVal_unitBall_CK {K : Set ℝ} (hK : IsCompact K) {p : ℝ}
    (hp : 2 ≤ p) (f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    (1 / 4 : ℝ) * lpHalfSeminorm hK hp f ≤
      pLowerVal (A₀ := CKSubmodule K p) (lpWeightBall hK hp 1) f := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  dsimp only
  rw [pLowerVal_CK_eq_Linfty]
  exact quarter_halfNorm_le_pLowerVal_unitBall hK hp f

/-- Example 6.4(c) (`main.tex:956, 964`) for `(L^p(K, m), C(K))`: `τ_𝔉` coincides with the
`L^{p/2}(K, m)` norm topology. -/
theorem tauFormLowerTopology_eq_lpHalfTopology_CK {K : Set ℝ} (hK : IsCompact K)
    {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    let M := PA (A₀ := CKSubmodule K p)
    let hM : M ⊆ QA (A₀ := CKSubmodule K p) := fun _ h ↦ h.1
    tauFormLowerTopology (A₀ := CKSubmodule K p) M hM = lpHalfTopology hK hp := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p; let _ := unitalQuasiStarAlgebra_Linfty hK p
  have htop := topology_eq_of_boundedFormSets_eq (PA_CK_eq_PA_Linfty hK hp)
    (withSeminorms_tauFormLower (A₀ := CKSubmodule K p) (PA (A₀ := CKSubmodule K p)) pa_subset_qa)
    (withSeminorms_tauFormLower (A₀ := LinftySubmodule K p)
      (PA (A₀ := LinftySubmodule K p)) pa_subset_qa)
    fun F _ _ a ↦ by
      simp only [tauFormLowerSeminorms_apply, pLowerSeminorm_apply]
      exact pLowerVal_CK_eq_Linfty hK p F a
  exact htop.trans (tauFormLowerTopology_eq_lpHalfTopology_Lp hK hp)

end Papers.arxiv_2304_05725

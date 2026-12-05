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

public import Papers.arxiv_2304_05725.LpLocFormTopologies

/-!
# Section 6, Example 6.5 (Part III): Quasi GA\*-Algebra `(L^p_loc(ℝ, m), C_b(ℝ))`

This module completes Example 6.5 (`main.tex:970-975`) of Bellomonte and Trapani,
*Topological aspects of quasi \*-algebras with sufficiently many \*-representations*
(`arXiv:2304.05725`), for `(L^p_loc(ℝ, m), C_b(ℝ))`, continuing `LpLocFormTopologies.lean`:
- Coincidence of `τ^𝔉_*` with `τ_p` (`tauFormStarTopology_Cb_eq_lpLocTopology`,
  `tauFormStarUniformSpace_Cb_eq_lpLocUniformSpace`).
- Identification `A^ℳ_b = L^∞(ℝ, m)` and `‖f‖^ℳ_b = ‖f‖_∞` (`bdds_PA_Cb_eq`,
  `mBoundNorm_PA_Cb_eq_eLpNorm_top`).
- Strong well-behavedness (`isSufficient_PA_Cb`, `conditionC_PA_Cb`,
  `isStronglyWellBehaved_PA_Cb`), locally convex quasi GA\*-algebra structure
  (`isLocallyConvexQuasiGAStarAlgebra_LpLoc_Cb`), C\*-algebra operations on `A^ℳ_b`
  (`thm_6_6_c_Cb_*`), and an unconditional non-vacuity witness
  (`isLocallyConvexQuasiGAStarAlgebra_LpLoc_nonvacuous`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_05725

open MeasureTheory
open scoped ComplexOrder Topology Uniformity NNReal ENNReal BoundedContinuousFunction

private def compactIntervalLoc (n : ℕ) : Set ℝ := Set.Icc (-(n : ℝ)) (n : ℝ)

private lemma isCompact_compactIntervalLoc (n : ℕ) : IsCompact (compactIntervalLoc n) :=
  isCompact_Icc

private lemma exists_subset_compactIntervalLoc {K : Set ℝ} (hK : IsCompact K) :
    ∃ n : ℕ, K ⊆ compactIntervalLoc n := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hK.isBounded
  obtain ⟨n, hn⟩ := exists_nat_ge (max R 0)
  refine ⟨n, fun x hx ↦ ?_⟩
  have hdist : dist x 0 ≤ R := hR hx
  rw [Real.dist_eq, sub_zero, abs_le] at hdist
  have hRn : R ≤ (n : ℝ) := (le_max_left R 0).trans hn
  exact ⟨by linarith, by linarith⟩

private noncomputable def extendContinuousFromIntervalLoc (N : ℕ)
    (h : C(compactIntervalLoc N, ℂ)) : ℝ →ᵇ ℂ :=
  let clamp : C(ℝ, compactIntervalLoc N) :=
    ⟨fun x ↦ ⟨max (-(N : ℝ)) (min x (N : ℝ)),
      ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) N]) (min_le_right _ _)⟩⟩,
      Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _⟩
  let _ : CompactSpace (compactIntervalLoc N) := isCompact_iff_compactSpace.mp isCompact_Icc
  (BoundedContinuousFunction.mkOfCompact (α := compactIntervalLoc N) h).compContinuous clamp

private lemma extendContinuousFromIntervalLoc_eq (N : ℕ) (h : C(compactIntervalLoc N, ℂ))
    {x : ℝ} (hx : x ∈ compactIntervalLoc N) :
    extendContinuousFromIntervalLoc N h x = h ⟨x, hx⟩ := by
  dsimp [extendContinuousFromIntervalLoc]
  congr 1
  apply Subtype.ext
  change max (-(N : ℝ)) (min x (N : ℝ)) = x
  rw [min_eq_left hx.2, max_eq_right hx.1]

private noncomputable def ofBoundedContinuousLoc (p : ℝ) (g : ℝ →ᵇ ℂ) : LpLoc p where
  toAEEqFun := AEEqFun.mk g g.continuous.aestronglyMeasurable
  memLp_compact K hK := by
    let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
    obtain ⟨C, hC⟩ := g.bounded
    have hinf : MemLp (g : ℝ → ℂ) ∞ (volume.restrict K) := by
      refine MemLp.of_bound g.continuous.aestronglyMeasurable (‖g 0‖ + C)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      have h1 := hC x 0
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (g x) (g 0)
      linarith
    exact (hinf.mono_exponent le_top).ae_eq
      (Filter.EventuallyEq.symm
        (ae_restrict_of_ae (AEEqFun.coeFn_mk (μ := volume) g g.continuous.aestronglyMeasurable)))

private lemma ofBoundedContinuousLoc_mem_Cb (p : ℝ) (g : ℝ →ᵇ ℂ) :
    ofBoundedContinuousLoc p g ∈ CbSubmodule p :=
  mem_CbSubmodule_iff.mpr
    ⟨g, AEEqFun.coeFn_mk (μ := volume) g g.continuous.aestronglyMeasurable⟩

/-! ## Topology & Uniformity Coincidence `τ^𝔉_* = τ_p` for `(L^p_loc(ℝ, m), C_b(ℝ))` -/

/-- Example 6.5 (`main.tex:970-973`) for `(L^p_loc(ℝ, m), C_b(ℝ))`: `τ^𝔉_*` coincides with the
projective-limit topology `τ_p` on `L^p_loc(ℝ, m)`. -/
theorem tauFormStarTopology_Cb_eq_lpLocTopology {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_Cb p
    let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
    let M := PA (A₀ := CbSubmodule p)
    let hM : M ⊆ QA (A₀ := CbSubmodule p) := fun _ h ↦ h.1
    tauFormStarTopology (A₀ := CbSubmodule p) M hM =
      lpLocTopology ((one_le_two (α := ℝ)).trans hp) := by
  let _ := unitalQuasiStarAlgebra_Cb p
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
  let M₁ := PA (A₀ := CbSubmodule p)
  have hM₁ : M₁ ⊆ QA (A₀ := CbSubmodule p) := fun _ h ↦ h.1
  let M₂ := PA (A₀ := LinftyLocSubmodule p)
  have hM₂ : M₂ ⊆ QA (A₀ := LinftyLocSubmodule p) := fun _ h ↦ h.1
  have hM_eq : M₁ = M₂ := PA_Cb_eq_PA_LinftyLoc hp
  have htop : tauFormStarTopology (A₀ := CbSubmodule p) M₁ hM₁ =
      tauFormStarTopology (A₀ := LinftyLocSubmodule p) M₂ hM₂ := by
    apply le_antisymm
    · refine continuous_id_iff_le.mp (WithSeminorms.continuous_of_isBounded
        (withSeminorms_tauFormStar (A₀ := CbSubmodule p) M₁ hM₁)
        (withSeminorms_tauFormStar (A₀ := LinftyLocSubmodule p) M₂ hM₂)
        (LinearMap.id : LpLoc p →ₗ[ℂ] LpLoc p) fun F ↦ ?_)
      let S : Set (SesquilinearForm (LpLoc p)) := F.1
      have hF₁ : S ∈ BoundedFormSets M₁ := by rw [hM_eq]; exact F.2
      refine ⟨{⟨S, hF₁⟩}, 1, fun a ↦ ?_⟩
      simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.id_apply,
        tauFormStarSeminorms_apply, pStarSeminorm_apply]
      exact le_rfl
    · refine continuous_id_iff_le.mp (WithSeminorms.continuous_of_isBounded
        (withSeminorms_tauFormStar (A₀ := LinftyLocSubmodule p) M₂ hM₂)
        (withSeminorms_tauFormStar (A₀ := CbSubmodule p) M₁ hM₁)
        (LinearMap.id : LpLoc p →ₗ[ℂ] LpLoc p) fun F ↦ ?_)
      let S : Set (SesquilinearForm (LpLoc p)) := F.1
      have hF₂ : S ∈ BoundedFormSets M₂ := by rw [← hM_eq]; exact F.2
      refine ⟨{⟨S, hF₂⟩}, 1, fun a ↦ ?_⟩
      simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.id_apply,
        tauFormStarSeminorms_apply, pStarSeminorm_apply]
      exact le_rfl
  exact htop.trans (tauFormStarTopology_eq_lpLocTopology hp)

/-- Canonical additive uniformity coincidence `τ^𝔉_* = τ_p` on `(L^p_loc(ℝ, m), C_b(ℝ))`
(`main.tex:970-973`). -/
theorem tauFormStarUniformSpace_Cb_eq_lpLocUniformSpace {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_Cb p
    let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
    let M := PA (A₀ := CbSubmodule p)
    let hM : M ⊆ QA (A₀ := CbSubmodule p) := fun _ h ↦ h.1
    tauFormStarUniformSpace (A₀ := CbSubmodule p) M hM =
      lpLocUniformSpace ((one_le_two (α := ℝ)).trans hp) := by
  let _ := unitalQuasiStarAlgebra_Cb p
  let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
  let M := PA (A₀ := CbSubmodule p)
  have hM : M ⊆ QA (A₀ := CbSubmodule p) := fun _ h ↦ h.1
  dsimp only
  apply UniformSpace.ext
  rw [uniformity_tauFormStarUniformSpace M hM, tauFormStarTopology_Cb_eq_lpLocTopology hp,
    uniformity_lpLocUniformSpace ((one_le_two (α := ℝ)).trans hp)]

/-! ## `ℳ`-Bounded Elements `A^ℳ_b = L^∞(ℝ, m)` for `(L^p_loc(ℝ, m), C_b(ℝ))` -/

/-- For any `f ∈ L^p_loc(ℝ, m)` and `γ : ℝ`, the `ℳ`-boundedness inequality holds on
`(L^p_loc(ℝ, m), C_b(ℝ))` if and only if it holds on `(L^p_loc(ℝ, m), L^∞(ℝ, m))`, by clamping
`C([-N, N])` functions into `C_b(ℝ)` and using `L^p([-N, N])`-density of `C([-N, N])` together
with continuity of `weightedForm hp hwKN`. -/
private lemma forall_PA_Cb_bound_iff_LinftyLoc {p : ℝ} (hp : 2 ≤ p) (f : LpLoc p) (γ : ℝ) :
    (let _ := unitalQuasiStarAlgebra_Cb p
     let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
     ∀ φ ∈ PA (A₀ := CbSubmodule p), ∀ x y : CbSubmodule p,
       ‖φ (qrmul (A₀ := CbSubmodule p) f x) y.1‖ ≤
         γ * Real.sqrt (φ x.1 x.1).re * Real.sqrt (φ y.1 y.1).re) ↔
    (let _ := unitalQuasiStarAlgebra_LinftyLoc p
     let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
     ∀ φ ∈ PA (A₀ := LinftyLocSubmodule p), ∀ x y : LinftyLocSubmodule p,
       ‖φ (qrmul (A₀ := LinftyLocSubmodule p) f x) y.1‖ ≤
         γ * Real.sqrt (φ x.1 x.1).re * Real.sqrt (φ y.1 y.1).re) := by
  let _ := unitalQuasiStarAlgebra_Cb p
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
  dsimp only
  constructor
  · intro hbd φ hφ
    have hφCb : φ ∈ PA (A₀ := CbSubmodule p) := by
      rw [PA_Cb_eq_PA_LinftyLoc hp]; exact hφ
    obtain ⟨K, w, hK, _, hw_nn, hw_supp, hw_mem, hform⟩ := (mem_PA_LinftyLoc_iff hp).mp hφ
    obtain ⟨N, hKN_sub⟩ := exists_subset_compactIntervalLoc hK
    let KN := compactIntervalLoc N
    have hKN : IsCompact KN := isCompact_compactIntervalLoc N
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hKN p
    have hwKN : MemLp w (lpConjExp p) (volume.restrict KN) :=
      hw_mem.mono_measure Measure.restrict_le_self
    let φN := weightedForm hp hwKN
    have hw_suppKN : ∀ᵐ x ∂volume, x ∉ KN → w x = 0 :=
      hw_supp.mono fun x hx hnot ↦ hx fun hmem ↦ hnot (hKN_sub hmem)
    have hpull : ∀ a b : LpLoc p, φ a b = φN (lpLocRestrict hKN a) (lpLocRestrict hKN b) := by
      intro a b
      rw [hform a b, weightedForm_apply, ← integral_indicator hKN.measurableSet]
      refine integral_congr_ae (ae_of_ae_restrict_of_ae_restrict_compl KN ?_ ?_)
      · filter_upwards [coeFn_lpLocRestrict hKN a, coeFn_lpLocRestrict hKN b,
          ae_restrict_mem hKN.measurableSet] with t ha hb ht
        rw [Set.indicator_of_mem ht, ha, hb]
      · filter_upwards [ae_restrict_of_ae hw_suppKN, ae_restrict_mem hKN.measurableSet.compl]
          with t hs ht
        rw [Set.indicator_of_notMem ht, hs ht, Complex.ofReal_zero, mul_zero]
    have hφN_PA : φN ∈ PA (A₀ := LinftySubmodule KN p) :=
      weightedForm_mem_PA_Linfty hKN hp (ae_restrict_of_ae hw_nn) hwKN
    obtain ⟨⟨M, hM0, hMbd⟩, hcontL, hcontR⟩ := continuous_form_of_mem_PA hφN_PA.2
    have hcont_sqrt : Continuous (fun u : Lp ℂ (ENNReal.ofReal p) (volume.restrict KN) ↦
        Real.sqrt (φN u u).re) := by
      rw [Metric.continuous_iff]
      intro u₀ ε hε
      refine ⟨ε / (Real.sqrt M + 1), by positivity, fun u hu ↦ ?_⟩
      let ps := formSeminorm (A₀ := LinftySubmodule KN p) φN hφN_PA.1
      have hps_le : ∀ v, ps v ≤ Real.sqrt M * ‖v‖ := fun v ↦ by
        rw [formSeminorm_apply (A₀ := LinftySubmodule KN p)]
        have hre : (φN v v).re ≤ M * ‖v‖ ^ 2 :=
          (Complex.re_le_norm _).trans ((hMbd v v).trans_eq (by ring))
        calc
          Real.sqrt (φN v v).re ≤ Real.sqrt (M * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hre
          _ = Real.sqrt M * ‖v‖ := by rw [Real.sqrt_mul hM0, Real.sqrt_sq (norm_nonneg v)]
      have hsub1 : ps u - ps u₀ ≤ ps (u - u₀) := by
        have htri := map_add_le_add ps (u - u₀) u₀
        rw [sub_add_cancel] at htri
        linarith
      have hsub2 : ps u₀ - ps u ≤ ps (u - u₀) := by
        have htri := map_add_le_add ps (u₀ - u) u
        rw [sub_add_cancel, show u₀ - u = -(u - u₀) by abel, map_neg_eq_map] at htri
        linarith
      have hdist : dist (Real.sqrt (φN u u).re) (Real.sqrt (φN u₀ u₀).re) ≤ ps (u - u₀) := by
        rw [Real.dist_eq, abs_le]
        have hpu : ps u = Real.sqrt (φN u u).re :=
          formSeminorm_apply (A₀ := LinftySubmodule KN p) φN hφN_PA.1 u
        have hpu₀ : ps u₀ = Real.sqrt (φN u₀ u₀).re :=
          formSeminorm_apply (A₀ := LinftySubmodule KN p) φN hφN_PA.1 u₀
        exact ⟨by linarith, by linarith⟩
      calc
        dist (Real.sqrt (φN u u).re) (Real.sqrt (φN u₀ u₀).re) ≤ ps (u - u₀) := hdist
        _ ≤ Real.sqrt M * ‖u - u₀‖ := hps_le (u - u₀)
        _ ≤ (Real.sqrt M + 1) * dist u u₀ := by
              rw [dist_eq_norm]; nlinarith [norm_nonneg (u - u₀)]
        _ < (Real.sqrt M + 1) * (ε / (Real.sqrt M + 1)) :=
              mul_lt_mul_of_pos_left hu (by positivity)
        _ = ε := by field_simp [show Real.sqrt M + 1 ≠ 0 by positivity]
    have hlift : ∀ c : Lp ℂ (ENNReal.ofReal p) (volume.restrict KN),
        c ∈ CKSubmodule KN p →
        ∃ cCb : CbSubmodule p, lpLocRestrict hKN cCb.1 = c := by
      intro c hc
      obtain ⟨hfun, hcont, hc_ae⟩ := (mem_CKSubmodule_iff (K := KN) (p := p)).mp hc
      let hC : C(compactIntervalLoc N, ℂ) := ⟨fun t ↦ hfun t.1, hcont.domRestrict⟩
      let g : ℝ →ᵇ ℂ := extendContinuousFromIntervalLoc N hC
      let cCb : CbSubmodule p :=
        ⟨ofBoundedContinuousLoc p g, ofBoundedContinuousLoc_mem_Cb p g⟩
      refine ⟨cCb, ?_⟩
      apply Lp.ext
      have hc_cb_ae : (cCb.1.toAEEqFun : ℝ → ℂ) =ᵐ[volume] g :=
        AEEqFun.coeFn_mk (μ := volume) g g.continuous.aestronglyMeasurable
      filter_upwards [coeFn_lpLocRestrict hKN cCb.1, ae_restrict_of_ae hc_cb_ae,
        hc_ae, ae_restrict_mem hKN.measurableSet] with t h1 h2 h3 ht
      rw [h1, h2, h3, extendContinuousFromIntervalLoc_eq N hC ht]
      rfl
    have hdense := dense_CKSubmodule hKN ((one_le_two (α := ℝ)).trans hp)
    have hstepA : ∀ (x : CbSubmodule p) (y : LinftyLocSubmodule p),
        ‖φ (qrmul (A₀ := CbSubmodule p) f x) y.1‖ ≤
          γ * Real.sqrt (φ x.1 x.1).re * Real.sqrt (φ y.1 y.1).re := by
      intro x y
      let u := lpLocRestrict hKN (qrmul (A₀ := CbSubmodule p) f x)
      have hclosure : ∀ b : Lp ℂ (ENNReal.ofReal p) (volume.restrict KN),
          ‖φN u b‖ ≤ γ * Real.sqrt (φ x.1 x.1).re * Real.sqrt (φN b b).re := by
        intro b
        refine closure_minimal (s := (CKSubmodule KN p : Set _))
          (t := {b | ‖φN u b‖ ≤ γ * Real.sqrt (φ x.1 x.1).re * Real.sqrt (φN b b).re})
          (fun c hc ↦ ?_)
          (isClosed_le (hcontR u).norm (continuous_const.mul hcont_sqrt))
          (hdense b)
        obtain ⟨cCb, hcCb⟩ := hlift c hc
        have h1 := hbd φ hφCb x cCb
        change ‖φN u c‖ ≤ γ * Real.sqrt (φ x.1 x.1).re * Real.sqrt (φN c c).re
        rwa [hpull (qrmul (A₀ := CbSubmodule p) f x) cCb.1, hpull cCb.1 cCb.1, hcCb] at h1
      have hby := hclosure (lpLocRestrict hKN y.1)
      dsimp only [u] at hby
      rwa [← hpull (qrmul (A₀ := CbSubmodule p) f x) y.1, ← hpull y.1 y.1] at hby
    intro x y
    let z := qrmul (A₀ := LinftyLocSubmodule p) (star f) y
    have hstepB : ∀ a : Lp ℂ (ENNReal.ofReal p) (volume.restrict KN),
        ‖φN a (lpLocRestrict hKN z)‖ ≤
          γ * Real.sqrt (φN a a).re * Real.sqrt (φ y.1 y.1).re := by
      intro a
      refine closure_minimal (s := (CKSubmodule KN p : Set _))
        (t := {a | ‖φN a (lpLocRestrict hKN z)‖ ≤
          γ * Real.sqrt (φN a a).re * Real.sqrt (φ y.1 y.1).re})
        (fun c hc ↦ ?_)
        (isClosed_le (hcontL (lpLocRestrict hKN z)).norm
          ((continuous_const.mul hcont_sqrt).mul continuous_const))
        (hdense a)
      obtain ⟨cCb, hcCb⟩ := hlift c hc
      have hc_inf : cCb.1 ∈ LinftyLocSubmodule p := CbSubmodule_le_LinftyLocSubmodule p cCb.2
      have hq : qrmul (A₀ := LinftyLocSubmodule p) f ⟨cCb.1, hc_inf⟩ =
          qrmul (A₀ := CbSubmodule p) f cCb := by
        rw [qrmul_LinftyLoc_eq, qrmul_Cb_eq]
      have hinv : φ cCb.1 z = φ (qrmul (A₀ := CbSubmodule p) f cCb) y.1 := by
        rw [← hq]
        exact (hφ.1.2 f ⟨cCb.1, hc_inf⟩ y).symm
      have h1 := hstepA cCb y
      change ‖φN c (lpLocRestrict hKN z)‖ ≤
        γ * Real.sqrt (φN c c).re * Real.sqrt (φ y.1 y.1).re
      rwa [← hinv, hpull cCb.1 z, hpull cCb.1 cCb.1, hcCb] at h1
    have hinv_x : φ (qrmul (A₀ := LinftyLocSubmodule p) f x) y.1 = φ x.1 z := hφ.1.2 f x y
    rw [hinv_x, hpull x.1 z, hpull x.1 x.1]
    exact hstepB (lpLocRestrict hKN x.1)
  · intro hbd φ hφ x y
    have hφL : φ ∈ PA (A₀ := LinftyLocSubmodule p) := by
      rw [← PA_Cb_eq_PA_LinftyLoc hp]; exact hφ
    have hq : qrmul (A₀ := CbSubmodule p) f x =
        qrmul (A₀ := LinftyLocSubmodule p) f ⟨x.1, CbSubmodule_le_LinftyLocSubmodule p x.2⟩ := by
      rw [qrmul_Cb_eq, qrmul_LinftyLoc_eq]
    rw [hq]
    exact hbd φ hφL ⟨x.1, CbSubmodule_le_LinftyLocSubmodule p x.2⟩
      ⟨y.1, CbSubmodule_le_LinftyLocSubmodule p y.2⟩

/-- Example 6.5 (`main.tex:972`) for `(L^p_loc(ℝ, m), C_b(ℝ))`: the set `A^ℳ_b` of `ℳ`-bounded
elements for `ℳ = 𝒫_{C_b(ℝ)}(L^p_loc(ℝ, m))` coincides with `L^∞(ℝ, m)`. -/
theorem bdds_PA_Cb_eq {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_Cb p
    let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
    bdds (A₀ := CbSubmodule p) (PA (A₀ := CbSubmodule p)) =
      (LinftyLocSubmodule p : Set (LpLoc p)) := by
  let _ := unitalQuasiStarAlgebra_Cb p
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
  dsimp only
  have heq :
      bdds (A₀ := CbSubmodule p) (PA (A₀ := CbSubmodule p)) =
        bdds (A₀ := LinftyLocSubmodule p) (PA (A₀ := LinftyLocSubmodule p)) := by
    ext f
    simp only [mem_bdds_iff, isMBounded_iff]
    constructor <;> rintro ⟨γ, hγ, hbd⟩ <;> refine ⟨γ, hγ, ?_⟩
    · exact (forall_PA_Cb_bound_iff_LinftyLoc hp f γ).mp hbd
    · exact (forall_PA_Cb_bound_iff_LinftyLoc hp f γ).mpr hbd
  exact heq.trans (bdds_PA_LinftyLoc_eq hp)

/-- Example 6.5 (`main.tex:972`) for `(L^p_loc(ℝ, m), C_b(ℝ))`: for `f ∈ L^∞(ℝ, m)`,
`‖f‖^ℳ_b = ‖f‖_∞`. -/
theorem mBoundNorm_PA_Cb_eq_eLpNorm_top {p : ℝ} (hp : 2 ≤ p) {f : LpLoc p}
    (hf : MemLp (f.toAEEqFun : ℝ → ℂ) ∞ volume) :
    let _ := unitalQuasiStarAlgebra_Cb p
    let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
    mBoundNorm (A₀ := CbSubmodule p) (PA (A₀ := CbSubmodule p)) f =
      (eLpNorm (f.toAEEqFun : ℝ → ℂ) ∞ volume).toReal := by
  let _ := unitalQuasiStarAlgebra_Cb p
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
  dsimp only
  have heq :
      mBoundNorm (A₀ := CbSubmodule p) (PA (A₀ := CbSubmodule p)) f =
        mBoundNorm (A₀ := LinftyLocSubmodule p) (PA (A₀ := LinftyLocSubmodule p)) f := by
    rw [mBoundNorm_def, mBoundNorm_def]
    congr 1
    ext γ
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun _ ↦ forall_PA_Cb_bound_iff_LinftyLoc hp f γ
  exact heq.trans (mBoundNorm_PA_LinftyLoc_eq_eLpNorm_top hp hf)

/-! ## Conclusion: `(L^p_loc(ℝ, m), C_b(ℝ))` is a Locally Convex Quasi GA\*-Algebra -/

/-- `(wb1)`: `ℳ = 𝒫_{C_b(ℝ)}(L^p_loc(ℝ, m))` is sufficient (`main.tex:970-973`). -/
theorem isSufficient_PA_Cb {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_Cb p
    let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
    IsSufficient (A₀ := CbSubmodule p) (PA (A₀ := CbSubmodule p)) := by
  let _ := unitalQuasiStarAlgebra_Cb p
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
  refine ⟨isBalanced_PA
      (isLocallyConvexQuasiStarAlgebra_Cb ((one_le_two (α := ℝ)).trans hp)),
    fun f hf ↦ ?_⟩
  obtain ⟨φ, hφ, hpos⟩ := (isSufficient_PA_LinftyLoc hp).2 f hf
  exact ⟨φ, (PA_Cb_eq_PA_LinftyLoc hp).symm ▸ hφ, hpos⟩

/-- `(wb3)`: Condition `(C)` holds for `ℳ = 𝒫_{C_b(ℝ)}(L^p_loc(ℝ, m))` (`main.tex:970-973`). -/
theorem conditionC_PA_Cb {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_Cb p
    let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
    ConditionC (A₀ := CbSubmodule p) (PA (A₀ := CbSubmodule p)) := by
  let _ := unitalQuasiStarAlgebra_Cb p
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
  dsimp only
  intro a ha b hb
  rw [bdds_PA_Cb_eq hp] at ha hb
  obtain ⟨c, hc, _⟩ := conditionC_PA_LinftyLoc hp a
    ((bdds_PA_LinftyLoc_eq hp).symm ▸ ha) b ((bdds_PA_LinftyLoc_eq hp).symm ▸ hb)
  have hweak : IsWeakMul (A₀ := CbSubmodule p) (PA (A₀ := CbSubmodule p)) a b c := by
    intro φ hφ x y
    have hφL : φ ∈ PA (A₀ := LinftyLocSubmodule p) := PA_Cb_eq_PA_LinftyLoc hp ▸ hφ
    have h1 := hc φ hφL ⟨x.1, CbSubmodule_le_LinftyLocSubmodule p x.2⟩
      ⟨y.1, CbSubmodule_le_LinftyLocSubmodule p y.2⟩
    simpa only [qrmul_Cb_eq, qrmul_LinftyLoc_eq] using h1
  exact ⟨c, hweak, fun c' hc' ↦ isWeakMul_unique (isSufficient_PA_Cb hp) hc' hweak⟩

/-- Example 6.5 (`main.tex:972`): `ℳ = 𝒫_{C_b(ℝ)}(L^p_loc(ℝ, m))` is strongly well-behaved. -/
theorem isStronglyWellBehaved_PA_Cb {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_Cb p
    let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
    IsStronglyWellBehaved (A₀ := CbSubmodule p) (PA (A₀ := CbSubmodule p)) := by
  let _ := unitalQuasiStarAlgebra_Cb p
  let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
  refine
    { sufficient := isSufficient_PA_Cb hp
      subalgebra_mBounded := fun x ↦ by
        have hx : x.1 ∈ bdds (A₀ := CbSubmodule p) (PA (A₀ := CbSubmodule p)) := by
          rw [bdds_PA_Cb_eq hp]
          exact CbSubmodule_le_LinftyLocSubmodule p x.2
        exact mem_bdds_iff.mp hx
      conditionC := conditionC_PA_Cb hp
      complete := by
        rw [tauFormStarUniformSpace_Cb_eq_lpLocUniformSpace hp]
        exact completeSpace_lpLoc ((one_le_two (α := ℝ)).trans hp) }

/-- Example 6.5 (`main.tex:970-973`): `(L^p_loc(ℝ, m), C_b(ℝ))` is a locally convex quasi
GA\*-algebra with respect to `ℳ = 𝒫_{C_b(ℝ)}(L^p_loc(ℝ, m))`. -/
theorem isLocallyConvexQuasiGAStarAlgebra_LpLoc_Cb {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_Cb p
    let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
    @IsLocallyConvexQuasiGAStarAlgebra (LpLoc p) _ _ _ _ (CbSubmodule p) _
      (lpLocTopology ((one_le_two (α := ℝ)).trans hp)) := by
  let _ := unitalQuasiStarAlgebra_Cb p
  let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
  exact
    { locallyConvex := isLocallyConvexQuasiStarAlgebra_Cb ((one_le_two (α := ℝ)).trans hp)
      exists_wellBehaved := ⟨PA (A₀ := CbSubmodule p), isStronglyWellBehaved_PA_Cb hp,
        (tauFormStarTopology_Cb_eq_lpLocTopology hp).symm⟩ }

/-- Example 6.5 (`main.tex:970-973`): multiplication in the C\*-algebra `A^ℳ_b` of
`thm_6_6_c_cstarAlgebra` for `(L^p_loc(ℝ, m), C_b(ℝ))` coincides with pointwise `L^∞(ℝ, m)`
multiplication. -/
theorem thm_6_6_c_Cb_mul_eq {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_Cb p
    let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
    let _ := thm_6_6_c_cstarAlgebra (isStronglyWellBehaved_PA_Cb hp)
    ∀ a b : BoundedElem (A₀ := CbSubmodule p) (PA (A₀ := CbSubmodule p)),
      (a * b).val.1 =
        lpLocMul a.val.1
          (mem_LinftyLocSubmodule_iff.mp
            ((bdds_PA_Cb_eq hp).subset (mem_bddsSubmodule_iff.mp b.val.2))) := by
  let _ := unitalQuasiStarAlgebra_Cb p
  let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
  let hWBCb := isStronglyWellBehaved_PA_Cb hp
  let _ := thm_6_6_c_cstarAlgebra hWBCb
  dsimp only
  intro a b
  have ha_mem : a.val.1 ∈ LinftyLocSubmodule p :=
    (bdds_PA_Cb_eq hp).subset (mem_bddsSubmodule_iff.mp a.val.2)
  have hb_mem : b.val.1 ∈ LinftyLocSubmodule p :=
    (bdds_PA_Cb_eq hp).subset (mem_bddsSubmodule_iff.mp b.val.2)
  have hb_inf : MemLp (b.val.1.toAEEqFun : ℝ → ℂ) ∞ volume :=
    mem_LinftyLocSubmodule_iff.mp hb_mem
  have hweakL :
      let _ := unitalQuasiStarAlgebra_LinftyLoc p
      IsWeakMul (A₀ := LinftyLocSubmodule p) (PA (A₀ := LinftyLocSubmodule p))
        a.val.1 b.val.1 (lpLocMul a.val.1 hb_inf) := by
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    let a₀ : LinftyLocSubmodule p := ⟨a.val.1, ha_mem⟩
    let b₀ : LinftyLocSubmodule p := ⟨b.val.1, hb_mem⟩
    have h1 := isWeakMul_qlmul (A₀ := LinftyLocSubmodule p)
      (M := PA (A₀ := LinftyLocSubmodule p)) (fun _ h ↦ h.1) a₀ b.val.1
    have hq : qlmul a₀ b.val.1 = lpLocMul a.val.1 hb_inf := by
      rw [qlmul_LinftyLoc_eq]
      have hcomm := qlmul_coe_eq_qrmul a₀ b₀
      rwa [qlmul_LinftyLoc_eq, qrmul_LinftyLoc_eq] at hcomm
    rwa [hq] at h1
  have hweakCb : IsWeakMul (A₀ := CbSubmodule p) (PA (A₀ := CbSubmodule p))
      a.val.1 b.val.1 (lpLocMul a.val.1 hb_inf) := by
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    intro φ hφ x y
    have hφL : φ ∈ PA (A₀ := LinftyLocSubmodule p) := PA_Cb_eq_PA_LinftyLoc hp ▸ hφ
    have h1 := hweakL φ hφL ⟨x.1, CbSubmodule_le_LinftyLocSubmodule p x.2⟩
      ⟨y.1, CbSubmodule_le_LinftyLocSubmodule p y.2⟩
    simpa only [qrmul_Cb_eq, qrmul_LinftyLoc_eq] using h1
  have hW := isWeakMul_bddsWeakMul hWBCb.sufficient.1.1 hWBCb.conditionC a.val b.val
  rw [congrArg Subtype.val (thm_6_6_c_mul hWBCb a b)]
  exact isWeakMul_unique hWBCb.sufficient hW hweakCb

/-- Example 6.5 (`main.tex:970-973`): involution in the C\*-algebra `A^ℳ_b` of
`thm_6_6_c_cstarAlgebra` for `(L^p_loc(ℝ, m), C_b(ℝ))` is pointwise complex conjugation. -/
theorem thm_6_6_c_Cb_star_eq {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_Cb p
    let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
    let _ := thm_6_6_c_cstarAlgebra (isStronglyWellBehaved_PA_Cb hp)
    ∀ a : BoundedElem (A₀ := CbSubmodule p) (PA (A₀ := CbSubmodule p)),
      (star a).val.1 = star a.val.1 := by
  let _ := unitalQuasiStarAlgebra_Cb p
  let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
  let hWB := isStronglyWellBehaved_PA_Cb hp
  let _ := thm_6_6_c_cstarAlgebra hWB
  dsimp only
  intro a
  exact (congrArg Subtype.val (thm_6_6_c_star hWB a)).trans (coe_bddsStar _ a.val)

/-- Example 6.5 (`main.tex:970-973`): unit in the C\*-algebra `A^ℳ_b` of
`thm_6_6_c_cstarAlgebra` for `(L^p_loc(ℝ, m), C_b(ℝ))` is the constant function `1`. -/
theorem thm_6_6_c_Cb_one_eq {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_Cb p
    let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
    let _ := thm_6_6_c_cstarAlgebra (isStronglyWellBehaved_PA_Cb hp)
    (1 : BoundedElem (A₀ := CbSubmodule p) (PA (A₀ := CbSubmodule p))).val.1 =
      lpLocOne p := by
  let _ := unitalQuasiStarAlgebra_Cb p
  let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
  let hWB := isStronglyWellBehaved_PA_Cb hp
  let _ := thm_6_6_c_cstarAlgebra hWB
  dsimp only
  rw [congrArg Subtype.val (thm_6_6_c_one hWB), coe_bddsOne]
  let e : CbSubmodule p := qunit (LpLoc p) (CbSubmodule p)
  have he_inf := mem_LinftyLocSubmodule_iff.mp (CbSubmodule_le_LinftyLocSubmodule p e.2)
  have hmul : lpLocMul (lpLocOne p) he_inf = e.1 := by
    apply LpLoc.ext_ae
    filter_upwards [coeFn_lpLocMul (lpLocOne p) he_inf, coeFn_lpLocOne p] with x h1 h2
    rw [h1, h2, one_mul]
  change e.1 = lpLocOne p
  rw [← hmul, ← qrmul_Cb_eq p (lpLocOne p) e, qrmul_qunit]

/-- Example 6.5 (`main.tex:970-973`): norm in the C\*-algebra `A^ℳ_b` of
`thm_6_6_c_cstarAlgebra` for `(L^p_loc(ℝ, m), C_b(ℝ))` coincides with `‖·‖_∞`. -/
theorem thm_6_6_c_Cb_norm_eq {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_Cb p
    let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
    let _ := thm_6_6_c_cstarAlgebra (isStronglyWellBehaved_PA_Cb hp)
    ∀ a : BoundedElem (A₀ := CbSubmodule p) (PA (A₀ := CbSubmodule p)),
      ‖a‖ = (eLpNorm (a.val.1.toAEEqFun : ℝ → ℂ) ∞ volume).toReal := by
  let _ := unitalQuasiStarAlgebra_Cb p
  let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
  let hWB := isStronglyWellBehaved_PA_Cb hp
  let _ := thm_6_6_c_cstarAlgebra hWB
  dsimp only
  intro a
  rw [thm_6_6_c_norm hWB a, bddsNorm_coe]
  exact mBoundNorm_PA_Cb_eq_eLpNorm_top hp
    (mem_LinftyLocSubmodule_iff.mp
      ((bdds_PA_Cb_eq hp).subset (mem_bddsSubmodule_iff.mp a.val.2)))

/-- Unconditional non-vacuity witness for Example 6.5 (`main.tex:970-975`): for every `p ≥ 2`,
`L^p_loc(ℝ, m)`, `C_b(ℝ)`, and `L^∞(ℝ, m)` are nontrivial (witnessed by `lpLocOne p ≠ 0`), and
both `(L^p_loc(ℝ, m), C_b(ℝ))` and `(L^p_loc(ℝ, m), L^∞(ℝ, m))` are locally convex quasi
GA\*-algebras. -/
theorem isLocallyConvexQuasiGAStarAlgebra_LpLoc_nonvacuous {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_Cb p
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
    Nontrivial (LpLoc p) ∧
      Nontrivial (CbSubmodule p) ∧
      Nontrivial (LinftyLocSubmodule p) ∧
      IsLocallyConvexQuasiGAStarAlgebra (LpLoc p) (CbSubmodule p) ∧
      IsLocallyConvexQuasiGAStarAlgebra (LpLoc p) (LinftyLocSubmodule p) := by
  let K : Set ℝ := Set.Icc (0 : ℝ) 1
  let hK : IsCompact K := isCompact_Icc
  let _ := unitalQuasiStarAlgebra_Cb p
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology ((one_le_two (α := ℝ)).trans hp)
  have hres_one : lpLocRestrict hK (lpLocOne p) = lpOne hK p := by
    apply Lp.ext
    filter_upwards [coeFn_lpLocRestrict hK (lpLocOne p),
      ae_restrict_of_ae (coeFn_lpLocOne p), coeFn_lpOne hK p] with x h1 h2 h3
    rw [h1, h2, h3]
  have hne : lpLocOne p ≠ 0 := by
    intro hzero
    have h10 : lpOne hK p = 0 := by
      rw [← hres_one, hzero, lpLocRestrict_zero]
    have hae : ∀ᵐ x ∂(volume.restrict K), (1 : ℂ) = 0 := by
      filter_upwards [coeFn_lpOne hK p,
        Lp.coeFn_zero ℂ (ENNReal.ofReal p) (volume.restrict K)] with x h1 h2
      rw [← h1, h10, h2, Pi.zero_apply]
    have hμ0 : (volume.restrict K) Set.univ = 0 := by
      simpa [ae_iff] using hae
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one] at hμ0
    exact one_ne_zero hμ0
  refine ⟨⟨⟨lpLocOne p, 0, hne⟩⟩,
    ⟨⟨⟨lpLocOne p, lpLocOne_mem_Cb p⟩, 0, fun h ↦ hne (congrArg Subtype.val h)⟩⟩,
    ⟨⟨⟨lpLocOne p, lpLocOne_mem_LinftyLoc p⟩, 0, fun h ↦ hne (congrArg Subtype.val h)⟩⟩,
    isLocallyConvexQuasiGAStarAlgebra_LpLoc_Cb hp,
    isLocallyConvexQuasiGAStarAlgebra_LpLoc hp⟩

end Papers.arxiv_2304_05725

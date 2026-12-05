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

public import Papers.arxiv_2304_05725.LpLocExamples

/-!
# Section 6, Example 6.5 (Part II): Form Topologies and Quasi GA*-Algebra on `L^p_loc(ℝ, m)`

This module completes Example 6.5 (`main.tex:970-975`) of Bellomonte and Trapani,
*Topological aspects of quasi \*-algebras with sufficiently many \*-representations*
(`arXiv:2304.05725`), building on `LpLocExamples.lean`:
- **Sharp repair**: characterization of `ℳ = 𝒫_{C_b(ℝ)}(L^p_loc(ℝ, m)) =
  𝒫_{L^∞(ℝ, m)}(L^p_loc(ℝ, m))` by non-negative compactly supported weights `w ∈ L^s_c(ℝ, m)`
  (`mem_PA_Cb_iff`, `PA_Cb_eq_PA_LinftyLoc`, `mem_PA_LinftyLoc_iff`).
- **Bounded form sets & topology coincidence**: uniform compact support of bounded subsets of `ℳ`
  via a sliding-hump construction (`exists_uniform_support_of_isBoundedFormSet`), yielding
  `τ^𝔉_* = τ_p` (`tauFormStarTopology_eq_lpLocTopology`,
  `tauFormStarUniformSpace_eq_lpLocUniformSpace`).
- **Bounded elements & quasi GA\*-algebra**: identification of `ℳ`-bounded elements with
  `L^∞(ℝ, m)` (`bdds_PA_LinftyLoc_eq`, `mBoundNorm_PA_LinftyLoc_eq_eLpNorm_top`), strong
  well-behavedness (`isStronglyWellBehaved_PA_LinftyLoc`), and the locally convex quasi
  GA\*-algebra structure (`isLocallyConvexQuasiGAStarAlgebra_LpLoc`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_05725

open MeasureTheory
open scoped ComplexOrder Topology Uniformity NNReal ENNReal BoundedContinuousFunction

private def compactInterval (n : ℕ) : Set ℝ := Set.Icc (-(n : ℝ)) (n : ℝ)

private lemma isCompact_compactInterval (n : ℕ) : IsCompact (compactInterval n) := isCompact_Icc

private lemma exists_subset_compactInterval {K : Set ℝ} (hK : IsCompact K) :
    ∃ n : ℕ, K ⊆ compactInterval n := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hK.isBounded
  obtain ⟨n, hn⟩ := exists_nat_ge (max R 0)
  refine ⟨n, fun x hx ↦ ?_⟩
  have hdist : dist x 0 ≤ R := hR hx
  rw [Real.dist_eq, sub_zero, abs_le] at hdist
  have hRn : R ≤ (n : ℝ) := (le_max_left R 0).trans hn
  exact ⟨by linarith, by linarith⟩

private noncomputable def extendContinuousFromInterval (N : ℕ)
    (h : C(compactInterval N, ℂ)) : ℝ →ᵇ ℂ :=
  let clamp : C(ℝ, compactInterval N) :=
    ⟨fun x ↦ ⟨max (-(N : ℝ)) (min x (N : ℝ)),
      ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) N]) (min_le_right _ _)⟩⟩,
      Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _⟩
  let _ : CompactSpace (compactInterval N) := isCompact_iff_compactSpace.mp isCompact_Icc
  (BoundedContinuousFunction.mkOfCompact (α := compactInterval N) h).compContinuous clamp

private lemma extendContinuousFromInterval_eq (N : ℕ) (h : C(compactInterval N, ℂ))
    {x : ℝ} (hx : x ∈ compactInterval N) :
    extendContinuousFromInterval N h x = h ⟨x, hx⟩ := by
  dsimp [extendContinuousFromInterval]
  congr 1
  apply Subtype.ext
  change max (-(N : ℝ)) (min x (N : ℝ)) = x
  rw [min_eq_left hx.2, max_eq_right hx.1]

private noncomputable def ofBoundedContinuous (p : ℝ) (g : ℝ →ᵇ ℂ) : LpLoc p where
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

private lemma ofBoundedContinuous_mem_Cb (p : ℝ) (g : ℝ →ᵇ ℂ) :
    ofBoundedContinuous p g ∈ CbSubmodule p :=
  mem_CbSubmodule_iff.mpr
    ⟨g, AEEqFun.coeFn_mk (μ := volume) g g.continuous.aestronglyMeasurable⟩

private lemma one_le {p : ℝ} (hp : 2 ≤ p) : 1 ≤ p := by linarith

/-! ## Sharp Repair: Compactly Supported Weights `L^s_c(ℝ, m)` and Characterization of `ℳ` -/

/-- Weighted sesquilinear form on `L^p_loc(ℝ, m)` induced by a compactly supported weight
`w ∈ L^s_c(ℝ, m)` (`main.tex:972`, repaired). -/
noncomputable def weightedFormLoc {p : ℝ} (hp : 2 ≤ p) {w : ℝ → ℝ}
    (hw_mem : MemLp w (lpConjExp p) volume)
    (hw_supp : ∃ K : Set ℝ, IsCompact K ∧ ∀ᵐ x ∂volume, x ∉ K → w x = 0) :
    SesquilinearForm (LpLoc p) :=
  let K : Set ℝ := hw_supp.choose
  let hK : IsCompact K := hw_supp.choose_spec.1
  let hwK : MemLp w (lpConjExp p) (volume.restrict K) :=
    hw_mem.mono_measure Measure.restrict_le_self
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let φK := weightedForm hp hwK
  { toFun := fun f ↦
      { toFun := fun g ↦ φK (lpLocRestrict hK f) (lpLocRestrict hK g)
        map_add' := fun g₁ g₂ ↦ by rw [lpLocRestrict_add, map_add]
        map_smul' := fun c g ↦ by
          rw [lpLocRestrict_smul]
          exact (φK (lpLocRestrict hK f)).map_smulₛₗ c (lpLocRestrict hK g) }
    map_add' := fun f₁ f₂ ↦ by ext g; rw [lpLocRestrict_add, map_add, LinearMap.add_apply]; rfl
    map_smul' := fun c f ↦ by
      ext g; rw [lpLocRestrict_smul, map_smul, LinearMap.smul_apply]; rfl }

private lemma integral_mul_star_mul_weight_eq_weightedForm {p : ℝ} (hp : 2 ≤ p) {K : Set ℝ}
    (hK : IsCompact K) {w : ℝ → ℝ} (hw_mem : MemLp w (lpConjExp p) volume)
    (hw_supp : ∀ᵐ x ∂volume, x ∉ K → w x = 0) (f g : LpLoc p) :
    (∫ x, f.toAEEqFun x * star (g.toAEEqFun x) * (w x : ℂ) ∂volume) =
      weightedForm hp (hw_mem.mono_measure Measure.restrict_le_self)
        (lpLocRestrict hK f) (lpLocRestrict hK g) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  rw [weightedForm_apply, ← integral_indicator hK.measurableSet]
  refine integral_congr_ae (ae_of_ae_restrict_of_ae_restrict_compl K ?_ ?_)
  · filter_upwards [coeFn_lpLocRestrict hK f, coeFn_lpLocRestrict hK g,
      ae_restrict_mem hK.measurableSet] with x hf hg hx
    rw [Set.indicator_of_mem hx, hf, hg]
  · filter_upwards [ae_restrict_of_ae hw_supp, ae_restrict_mem hK.measurableSet.compl] with x hs hx
    rw [Set.indicator_of_notMem hx, hs hx, Complex.ofReal_zero, mul_zero]

theorem weightedFormLoc_apply {p : ℝ} (hp : 2 ≤ p) {w : ℝ → ℝ}
    (hw_mem : MemLp w (lpConjExp p) volume)
    (hw_supp : ∃ K : Set ℝ, IsCompact K ∧ ∀ᵐ x ∂volume, x ∉ K → w x = 0)
    (f g : LpLoc p) :
    weightedFormLoc hp hw_mem hw_supp f g =
      ∫ x, f.toAEEqFun x * star (g.toAEEqFun x) * (w x : ℂ) ∂volume := by
  let K : Set ℝ := hw_supp.choose
  have hK : IsCompact K := hw_supp.choose_spec.1
  have hsupp : ∀ᵐ x ∂volume, x ∉ K → w x = 0 := hw_supp.choose_spec.2
  have hdef : weightedFormLoc hp hw_mem hw_supp f g =
      weightedForm hp (hw_mem.mono_measure Measure.restrict_le_self)
        (lpLocRestrict hK f) (lpLocRestrict hK g) := rfl
  rw [hdef, integral_mul_star_mul_weight_eq_weightedForm hp hK hw_mem hsupp]

private lemma weightedFormLoc_eq_weightedForm {p : ℝ} (hp : 2 ≤ p) {K : Set ℝ} (hK : IsCompact K)
    {w : ℝ → ℝ} (hw_mem : MemLp w (lpConjExp p) volume)
    (hw_supp : ∀ᵐ x ∂volume, x ∉ K → w x = 0)
    (hw_ex : ∃ K' : Set ℝ, IsCompact K' ∧ ∀ᵐ x ∂volume, x ∉ K' → w x = 0) (f g : LpLoc p) :
    weightedFormLoc hp hw_mem hw_ex f g =
      weightedForm hp (hw_mem.mono_measure Measure.restrict_le_self)
        (lpLocRestrict hK f) (lpLocRestrict hK g) :=
  (weightedFormLoc_apply hp hw_mem hw_ex f g).trans
    (integral_mul_star_mul_weight_eq_weightedForm hp hK hw_mem hw_supp f g)

private noncomputable def extendWeight {K : Set ℝ} {w₀ : ℝ → ℝ}
    (hw₀_sm : AEStronglyMeasurable w₀ (volume.restrict K)) : ℝ → ℝ :=
  K.indicator (hw₀_sm.mk w₀)

private lemma extendWeight_nonneg {K : Set ℝ} (hK : IsCompact K) {w₀ : ℝ → ℝ}
    (hw₀_sm : AEStronglyMeasurable w₀ (volume.restrict K))
    (hw₀_nn : ∀ᵐ x ∂volume.restrict K, 0 ≤ w₀ x) :
    ∀ᵐ x ∂volume, 0 ≤ extendWeight hw₀_sm x := by
  refine ae_of_ae_restrict_of_ae_restrict_compl K ?_ ?_
  · filter_upwards [hw₀_nn, hw₀_sm.ae_eq_mk, ae_restrict_mem hK.measurableSet] with x hnn hmk hx
    dsimp only [extendWeight]; rw [Set.indicator_of_mem hx, ← hmk]; exact hnn
  · filter_upwards [ae_restrict_mem hK.measurableSet.compl] with x hx
    dsimp only [extendWeight]; rw [Set.indicator_of_notMem hx]

private lemma extendWeight_supp {K : Set ℝ} {w₀ : ℝ → ℝ}
    (hw₀_sm : AEStronglyMeasurable w₀ (volume.restrict K)) :
    ∀ᵐ x ∂volume, x ∉ K → extendWeight hw₀_sm x = 0 :=
  Filter.Eventually.of_forall fun _ hx ↦ Set.indicator_of_notMem hx _

private lemma extendWeight_eLpNorm {p : ℝ} {K : Set ℝ} (hK : IsCompact K) {w₀ : ℝ → ℝ}
    (hw₀_sm : AEStronglyMeasurable w₀ (volume.restrict K)) :
    eLpNorm (extendWeight hw₀_sm) (lpConjExp p) volume =
      eLpNorm w₀ (lpConjExp p) (volume.restrict K) := by
  rw [extendWeight, eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet,
    ← eLpNorm_congr_ae hw₀_sm.ae_eq_mk]

private lemma extendWeight_memLp {p : ℝ} {K : Set ℝ} (hK : IsCompact K) {w₀ : ℝ → ℝ}
    (hw₀ : MemLp w₀ (lpConjExp p) (volume.restrict K)) :
    MemLp (extendWeight hw₀.aestronglyMeasurable) (lpConjExp p) volume := by
  rw [memLp_iff, extendWeight_eLpNorm hK hw₀.aestronglyMeasurable]
  exact hw₀.eLpNorm_lt_top

private lemma weightedFormLoc_extendWeight_eq {p : ℝ} (hp : 2 ≤ p) {K : Set ℝ} (hK : IsCompact K)
    {w₀ : ℝ → ℝ} (hw₀ : MemLp w₀ (lpConjExp p) (volume.restrict K))
    (hw_mem : MemLp (extendWeight hw₀.aestronglyMeasurable) (lpConjExp p) volume)
    (hw_supp : ∀ᵐ x ∂volume, x ∉ K → extendWeight hw₀.aestronglyMeasurable x = 0)
    (f g : LpLoc p) :
    weightedFormLoc hp hw_mem ⟨K, hK, hw_supp⟩ f g =
      weightedForm hp hw₀ (lpLocRestrict hK f) (lpLocRestrict hK g) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  rw [weightedFormLoc_eq_weightedForm hp hK hw_mem hw_supp, weightedForm_apply,
    weightedForm_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hK.measurableSet, hw₀.aestronglyMeasurable.ae_eq_mk]
    with x hx hmk
  dsimp only [extendWeight]
  rw [Set.indicator_of_mem hx, hmk]

theorem weightedFormLoc_self_re {p : ℝ} (hp : 2 ≤ p) {w : ℝ → ℝ}
    (hw_mem : MemLp w (lpConjExp p) volume)
    (hw_supp : ∃ K : Set ℝ, IsCompact K ∧ ∀ᵐ x ∂volume, x ∉ K → w x = 0)
    (f : LpLoc p) :
    (weightedFormLoc hp hw_mem hw_supp f f).re =
      ∫ x, ‖f.toAEEqFun x‖ ^ 2 * w x ∂volume := by
  rw [weightedFormLoc_apply]
  have hpt : ∀ x, f.toAEEqFun x * star (f.toAEEqFun x) * (w x : ℂ) =
      ((‖f.toAEEqFun x‖ ^ 2 * w x : ℝ) : ℂ) := fun x ↦ by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  have heq : (∫ x, f.toAEEqFun x * star (f.toAEEqFun x) * (w x : ℂ) ∂volume) =
      ((∫ x, ‖f.toAEEqFun x‖ ^ 2 * w x ∂volume : ℝ) : ℂ) := by
    simp_rw [hpt]; exact integral_ofReal
  rw [heq, Complex.ofReal_re]

theorem weightedFormLoc_mem_PA_LinftyLoc {p : ℝ} (hp : 2 ≤ p) {w : ℝ → ℝ}
    (hw_nn : ∀ᵐ x ∂volume, 0 ≤ w x) (hw_mem : MemLp w (lpConjExp p) volume)
    (hw_supp : ∃ K : Set ℝ, IsCompact K ∧ ∀ᵐ x ∂volume, x ∉ K → w x = 0) :
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
    weightedFormLoc hp hw_mem hw_supp ∈ PA (A₀ := LinftyLocSubmodule p) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology (one_le hp)
  let K : Set ℝ := hw_supp.choose
  have hK : IsCompact K := hw_supp.choose_spec.1
  have hwK : MemLp w (lpConjExp p) (volume.restrict K) :=
    hw_mem.mono_measure Measure.restrict_le_self
  have hPA_K := weightedForm_mem_PA_Linfty hK hp (ae_restrict_of_ae hw_nn) hwK
  refine ⟨⟨fun f ↦ hPA_K.1.1 (lpLocRestrict hK f), fun f x y ↦ ?_⟩, ?_⟩
  · rw [weightedFormLoc_apply, weightedFormLoc_apply, qrmul_LinftyLoc_eq, qrmul_LinftyLoc_eq]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lpLocMul f (mem_LinftyLocSubmodule_iff.mp x.2),
      coeFn_lpLocMul (star f) (mem_LinftyLocSubmodule_iff.mp y.2),
      AEEqFun.coeFn_star f.toAEEqFun] with t h1 h2 h3
    rw [h1, h2, LpLoc.toAEEqFun_star, h3, Pi.star_apply, star_mul', star_star]; ring
  · let c : ℝ≥0 := ⟨Real.sqrt (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal,
      Real.sqrt_nonneg _⟩
    let q : Seminorm ℂ (LpLoc p) := c • lpLocSeminorm (one_le hp) ⟨K, hK⟩
    refine ⟨q, ?_, fun f g ↦ ?_⟩
    · have hfn : (q : LpLoc p → ℝ) = fun f ↦ (c : ℝ) * ‖lpLocRestrict hK f‖ := by
        ext f; simp [q, NNReal.smul_def, smul_eq_mul]
      rw [hfn]
      exact continuous_const.mul (continuous_norm.comp (continuous_lpLocRestrict hK (one_le hp)))
    · have hq_eq : ∀ u : LpLoc p, q u = (c : ℝ) * ‖lpLocRestrict hK u‖ := fun u ↦ by
        simp [q, NNReal.smul_def, smul_eq_mul]
      rw [hq_eq f, hq_eq g, weightedFormLoc_apply,
        integral_mul_star_mul_weight_eq_weightedForm hp hK hw_mem hw_supp.choose_spec.2,
        weightedForm_apply]
      have hbd := norm_integral_mul_star_mul_weight_le hp hwK (lpLocRestrict hK f)
        (lpLocRestrict hK g)
      have hc : (c : ℝ) * (c : ℝ) = (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal :=
        Real.mul_self_sqrt ENNReal.toReal_nonneg
      calc
        ‖∫ x in K, (lpLocRestrict hK f) x * star ((lpLocRestrict hK g) x) * (w x : ℂ)‖
            ≤ ‖lpLocRestrict hK f‖ * ‖lpLocRestrict hK g‖ *
                (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal := hbd
        _ = ((c : ℝ) * ‖lpLocRestrict hK f‖) * ((c : ℝ) * ‖lpLocRestrict hK g‖) := by
              rw [← hc]; ring

theorem weightedFormLoc_mem_PA_Cb {p : ℝ} (hp : 2 ≤ p) {w : ℝ → ℝ}
    (hw_nn : ∀ᵐ x ∂volume, 0 ≤ w x) (hw_mem : MemLp w (lpConjExp p) volume)
    (hw_supp : ∃ K : Set ℝ, IsCompact K ∧ ∀ᵐ x ∂volume, x ∉ K → w x = 0) :
    let _ := unitalQuasiStarAlgebra_Cb p
    let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
    weightedFormLoc hp hw_mem hw_supp ∈ PA (A₀ := CbSubmodule p) := by
  let _ := unitalQuasiStarAlgebra_Cb p
  let _ := lpLocTopology (one_le hp)
  have hL := weightedFormLoc_mem_PA_LinftyLoc hp hw_nn hw_mem hw_supp
  refine ⟨⟨hL.1.1, fun f x y ↦ ?_⟩, hL.2⟩
  have h1 := hL.1.2 f ⟨x.1, CbSubmodule_le_LinftyLocSubmodule p x.2⟩
    ⟨y.1, CbSubmodule_le_LinftyLocSubmodule p y.2⟩
  simpa only [qrmul_Cb_eq, qrmul_LinftyLoc_eq] using h1

/-- Helper: every jointly `τ_p`-continuous sesquilinear form on `L^p_loc(ℝ, m)` is bounded by
`C * ‖f|_{[-N, N]}‖_p * ‖g|_{[-N, N]}‖_p` for some `N : ℕ` and `C ≥ 0`. -/
private lemma exists_compact_bound_of_continuous_seminorm {p : ℝ} (hp : 1 ≤ p)
    {φ : SesquilinearForm (LpLoc p)}
    (hcont :
      let _ := lpLocTopology hp
      ∃ q : Seminorm ℂ (LpLoc p), Continuous q ∧ ∀ a b, ‖φ a b‖ ≤ q a * q b) :
    ∃ (N : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ a b : LpLoc p,
      ‖φ a b‖ ≤ M * lpLocSeminorm hp ⟨compactInterval N, isCompact_compactInterval N⟩ a *
        lpLocSeminorm hp ⟨compactInterval N, isCompact_compactInterval N⟩ b := by
  let _ := lpLocTopology hp
  have _ : IsTopologicalAddGroup (LpLoc p) := isTopologicalAddGroup_lpLoc hp
  have _ : ContinuousSMul ℂ (LpLoc p) := (withSeminorms_lpLocTopology hp).continuousSMul
  rcases hcont with ⟨q, hq_cont, hq_bd⟩
  have hmem : q.ball 0 1 ∈ 𝓝 (0 : LpLoc p) :=
    (Seminorm.continuous_iff zero_lt_one).mp hq_cont
  obtain ⟨⟨S, ε⟩, hε, hball⟩ :=
    ((withSeminorms_lpLocTopology hp).hasBasis_zero_ball).mem_iff.mp hmem
  let K₀ : Set ℝ := ⋃ K ∈ S, K.1
  have hK₀ : IsCompact K₀ := S.isCompact_biUnion fun K _ ↦ K.2
  obtain ⟨N, hKN⟩ := exists_subset_compactInterval hK₀
  let pN := lpLocSeminorm hp ⟨compactInterval N, isCompact_compactInterval N⟩
  have hS_le : ∀ a : LpLoc p, (S.sup (lpLocSeminorms hp)) a ≤ pN a := fun a ↦ by
    have hsup : S.sup (lpLocSeminorms hp) ≤ pN := by
      refine Finset.sup_le fun K hK b ↦ ?_
      rw [lpLocSeminorms_apply]
      have hKsub : K.1 ⊆ compactInterval N :=
        (Set.subset_biUnion_of_mem (u := fun L : {S : Set ℝ // IsCompact S} ↦ L.1) hK).trans hKN
      exact lpLocSeminorm_mono hp (K₂ := ⟨compactInterval N, isCompact_compactInterval N⟩) hKsub b
    exact hsup a
  have hq_le : ∀ a : LpLoc p, q a ≤ (2 / ε) * pN a := fun a ↦ by
    by_cases hp0 : pN a = 0
    · by_contra hgt
      rw [not_le] at hgt
      have hpos : 0 < q a := by rw [hp0, mul_zero] at hgt; exact hgt
      let c : ℂ := ((2 / q a : ℝ) : ℂ)
      have hc_mem : c • a ∈ (S.sup (lpLocSeminorms hp)).ball 0 ε := by
        rw [Seminorm.mem_ball_zero, map_smul_eq_mul]
        have h0 : (S.sup (lpLocSeminorms hp)) a = 0 :=
          le_antisymm ((hS_le a).trans_eq hp0) (apply_nonneg _ a)
        rw [h0, mul_zero]; exact hε
      have hlt1 : q (c • a) < 1 := by simpa [Seminorm.mem_ball_zero] using hball hc_mem
      rw [map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos two_pos hpos), div_mul_cancel₀ _ hpos.ne'] at hlt1
      linarith
    · have hpos : 0 < pN a := lt_of_le_of_ne (apply_nonneg pN a) (Ne.symm hp0)
      let c : ℂ := ((ε / (2 * pN a) : ℝ) : ℂ)
      have hc_pos : 0 < ε / (2 * pN a) := by positivity
      have hc_mem : c • a ∈ (S.sup (lpLocSeminorms hp)).ball 0 ε := by
        rw [Seminorm.mem_ball_zero, map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hc_pos]
        calc
          ε / (2 * pN a) * (S.sup (lpLocSeminorms hp)) a
              ≤ ε / (2 * pN a) * pN a := mul_le_mul_of_nonneg_left (hS_le a) hc_pos.le
          _ = ε / 2 := by field_simp [hpos.ne']
          _ < ε := half_lt_self hε
      have hlt1 : q (c • a) < 1 := by simpa [Seminorm.mem_ball_zero] using hball hc_mem
      rw [map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos] at hlt1
      have hmul := mul_lt_mul_of_pos_left hlt1 (show 0 < 2 * pN a / ε by positivity)
      have hcancel : (2 * pN a / ε) * (ε / (2 * pN a) * q a) = q a := by
        field_simp [hε.ne', hpos.ne']
      rw [hcancel, mul_one] at hmul
      linarith [show 2 * pN a / ε = (2 / ε) * pN a by ring]
  refine ⟨N, (2 / ε) ^ 2, sq_nonneg _, fun a b ↦ ?_⟩
  calc
    ‖φ a b‖ ≤ q a * q b := hq_bd a b
    _ ≤ ((2 / ε) * pN a) * ((2 / ε) * pN b) :=
          mul_le_mul (hq_le a) (hq_le b) (apply_nonneg q b) (by positivity)
    _ = (2 / ε) ^ 2 * pN a * pN b := by ring

/-- Characterization of `ℳ_loc = 𝒫_{C_b(ℝ)}(L^p_loc(ℝ, m))` by non-negative compactly supported
weights `w ∈ L^s_c(ℝ, m)` (`main.tex:972`, sharp repair). -/
theorem mem_PA_Cb_iff {p : ℝ} (hp : 2 ≤ p) {φ : SesquilinearForm (LpLoc p)} :
    let _ := unitalQuasiStarAlgebra_Cb p
    let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
    φ ∈ PA (A₀ := CbSubmodule p) ↔
      ∃ (K : Set ℝ) (w : ℝ → ℝ), IsCompact K ∧ AEStronglyMeasurable w volume ∧
        (∀ᵐ x ∂volume, 0 ≤ w x) ∧ (∀ᵐ x ∂volume, x ∉ K → w x = 0) ∧
        MemLp w (lpConjExp p) volume ∧
        ∀ f g : LpLoc p, φ f g = ∫ x, f.toAEEqFun x * star (g.toAEEqFun x) * (w x : ℂ) ∂volume := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Cb p
  let _ := lpLocTopology (one_le hp)
  constructor
  · intro hφ
    obtain ⟨N, M, hM0, hMbd⟩ := exists_compact_bound_of_continuous_seminorm (one_le hp) hφ.2
    let KN := compactInterval N
    have hKN : IsCompact KN := isCompact_compactInterval N
    have hfactor : ∀ a b : LpLoc p,
        φ a b = φ (lpLocExtend hKN (lpLocRestrict hKN a))
          (lpLocExtend hKN (lpLocRestrict hKN b)) := by
      intro a b
      have hx0 (x : LpLoc p) : lpLocSeminorm (one_le hp) ⟨KN, hKN⟩
          (x - lpLocExtend hKN (lpLocRestrict hKN x)) = 0 := by
        rw [lpLocSeminorm_apply, lpLocRestrict_sub, lpLocRestrict_lpLocExtend, sub_self, norm_zero]
      have h1 : φ (a - lpLocExtend hKN (lpLocRestrict hKN a)) b = 0 := by
        have hle := hMbd (a - lpLocExtend hKN (lpLocRestrict hKN a)) b
        rw [hx0 a, mul_zero, zero_mul] at hle
        exact norm_le_zero_iff.mp hle
      have h2 : φ (lpLocExtend hKN (lpLocRestrict hKN a))
          (b - lpLocExtend hKN (lpLocRestrict hKN b)) = 0 := by
        have hle := hMbd (lpLocExtend hKN (lpLocRestrict hKN a))
          (b - lpLocExtend hKN (lpLocRestrict hKN b))
        rw [hx0 b, mul_zero] at hle
        exact norm_le_zero_iff.mp hle
      have hsub1 : φ a b = φ (lpLocExtend hKN (lpLocRestrict hKN a)) b :=
        sub_eq_zero.mp (by simpa [map_sub, LinearMap.sub_apply] using h1)
      have hsub2 : φ (lpLocExtend hKN (lpLocRestrict hKN a)) b =
          φ (lpLocExtend hKN (lpLocRestrict hKN a)) (lpLocExtend hKN (lpLocRestrict hKN b)) :=
        sub_eq_zero.mp (by simpa [map_sub] using h2)
      exact hsub1.trans hsub2
    let φN : SesquilinearForm (Lp ℂ (ENNReal.ofReal p) (volume.restrict KN)) :=
      { toFun := fun u ↦
          { toFun := fun v ↦ φ (lpLocExtend hKN u) (lpLocExtend hKN v)
            map_add' := fun v₁ v₂ ↦ by rw [lpLocExtend_add, map_add]
            map_smul' := fun c v ↦ by
              rw [lpLocExtend_smul]
              exact (φ (lpLocExtend hKN u)).map_smulₛₗ c (lpLocExtend hKN v) }
        map_add' := fun u₁ u₂ ↦ by
          ext v; rw [lpLocExtend_add, map_add, LinearMap.add_apply]; rfl
        map_smul' := fun c u ↦ by
          ext v; rw [lpLocExtend_smul, map_smul, LinearMap.smul_apply]; rfl }
    have hφN_PA :
        let _ := unitalQuasiStarAlgebra_CK hKN p
        φN ∈ PA (A₀ := CKSubmodule KN p) := by
      let _ := unitalQuasiStarAlgebra_CK hKN p
      refine ⟨⟨fun u ↦ hφ.1.1 (lpLocExtend hKN u), fun u x y ↦ ?_⟩, ?_⟩
      · obtain ⟨hx_fun, hx_cont, hx_ae⟩ := (mem_CKSubmodule_iff (K := KN) (p := p)).mp x.2
        obtain ⟨hy_fun, hy_cont, hy_ae⟩ := (mem_CKSubmodule_iff (K := KN) (p := p)).mp y.2
        let hxC : C(compactInterval N, ℂ) := ⟨fun t ↦ hx_fun t.1, hx_cont.domRestrict⟩
        let hyC : C(compactInterval N, ℂ) := ⟨fun t ↦ hy_fun t.1, hy_cont.domRestrict⟩
        let gx : ℝ →ᵇ ℂ := extendContinuousFromInterval N hxC
        let gy : ℝ →ᵇ ℂ := extendContinuousFromInterval N hyC
        let ux : CbSubmodule p := ⟨ofBoundedContinuous p gx, ofBoundedContinuous_mem_Cb p gx⟩
        let uy : CbSubmodule p := ⟨ofBoundedContinuous p gy, ofBoundedContinuous_mem_Cb p gy⟩
        have hres_x : lpLocRestrict hKN ux.1 = x.1 := by
          apply Lp.ext
          have hux_ae : (ux.1.toAEEqFun : ℝ → ℂ) =ᵐ[volume] gx :=
            AEEqFun.coeFn_mk (μ := volume) gx gx.continuous.aestronglyMeasurable
          filter_upwards [coeFn_lpLocRestrict hKN ux.1, ae_restrict_of_ae hux_ae,
            hx_ae, ae_restrict_mem hKN.measurableSet] with t h1 h2 h3 ht
          rw [h1, h2, h3, extendContinuousFromInterval_eq N hxC ht]; rfl
        have hres_y : lpLocRestrict hKN uy.1 = y.1 := by
          apply Lp.ext
          have huy_ae : (uy.1.toAEEqFun : ℝ → ℂ) =ᵐ[volume] gy :=
            AEEqFun.coeFn_mk (μ := volume) gy gy.continuous.aestronglyMeasurable
          filter_upwards [coeFn_lpLocRestrict hKN uy.1, ae_restrict_of_ae huy_ae,
            hy_ae, ae_restrict_mem hKN.measurableSet] with t h1 h2 h3 ht
          rw [h1, h2, h3, extendContinuousFromInterval_eq N hyC ht]; rfl
        have hres_mul_x : lpLocRestrict hKN (qrmul (A₀ := CbSubmodule p) (lpLocExtend hKN u) ux) =
            qrmul (A₀ := CKSubmodule KN p) u x := by
          apply Lp.ext
          rw [qrmul_Cb_eq, qrmul_CK_eq]
          filter_upwards [coeFn_lpLocRestrict hKN _,
            ae_restrict_of_ae (coeFn_lpLocMul (lpLocExtend hKN u) _),
            ae_restrict_of_ae (coeFn_lpLocExtend hKN u),
            coeFn_lpLocRestrict hKN ux.1,
            coeFn_lpMul u (mem_LinftySubmodule_iff.mp (CKSubmodule_le_LinftySubmodule hKN p x.2)),
            ae_restrict_mem hKN.measurableSet] with t h1 h2 h3 h4 h5 ht
          rw [h1, h2, h3, Set.indicator_of_mem ht, ← h4, hres_x, h5]
        have hres_mul_y : lpLocRestrict hKN
            (qrmul (A₀ := CbSubmodule p) (star (lpLocExtend hKN u)) uy) =
            qrmul (A₀ := CKSubmodule KN p) (star u) y := by
          apply Lp.ext
          rw [qrmul_Cb_eq, qrmul_CK_eq]
          filter_upwards [coeFn_lpLocRestrict hKN _,
            ae_restrict_of_ae (coeFn_lpLocMul (star (lpLocExtend hKN u)) _),
            ae_restrict_of_ae (AEEqFun.coeFn_star (lpLocExtend hKN u).toAEEqFun),
            ae_restrict_of_ae (coeFn_lpLocExtend hKN u),
            coeFn_lpLocRestrict hKN uy.1,
            coeFn_lpMul (star u)
              (mem_LinftySubmodule_iff.mp (CKSubmodule_le_LinftySubmodule hKN p y.2)),
            coeFn_starLp u, ae_restrict_mem hKN.measurableSet] with t h1 h2 h3 h4 h5 h6 h7 ht
          rw [h1, h2, LpLoc.toAEEqFun_star, h3, Pi.star_apply, h4, Set.indicator_of_mem ht, ← h5,
            hres_y, h6, h7]
        have hinv := hφ.1.2 (lpLocExtend hKN u) ux uy
        change φ (lpLocExtend hKN (qrmul u x)) (lpLocExtend hKN y.1) =
          φ (lpLocExtend hKN x.1) (lpLocExtend hKN (qrmul (star u) y))
        rw [← hres_mul_x, ← hres_y, ← hfactor, hinv, hfactor, hres_x, hres_mul_y]
      · let c : ℝ≥0 := ⟨Real.sqrt M, Real.sqrt_nonneg _⟩
        let qN : Seminorm ℂ (Lp ℂ (ENNReal.ofReal p) (volume.restrict KN)) :=
          c • normSeminorm ℂ _
        refine ⟨qN, ?_, fun u v ↦ ?_⟩
        · have hfn : (qN : Lp ℂ (ENNReal.ofReal p) (volume.restrict KN) → ℝ) =
              fun u ↦ (c : ℝ) * ‖u‖ := rfl
          rw [hfn]; exact continuous_const.mul continuous_norm
        · have hbd := hMbd (lpLocExtend hKN u) (lpLocExtend hKN v)
          rw [lpLocSeminorm_apply, lpLocSeminorm_apply, lpLocRestrict_lpLocExtend,
            lpLocRestrict_lpLocExtend] at hbd
          have hc : (c : ℝ) * (c : ℝ) = M := Real.mul_self_sqrt hM0
          change ‖φ (lpLocExtend hKN u) (lpLocExtend hKN v)‖ ≤ ((c : ℝ) * ‖u‖) * ((c : ℝ) * ‖v‖)
          calc
            ‖φ (lpLocExtend hKN u) (lpLocExtend hKN v)‖ ≤ M * ‖u‖ * ‖v‖ := hbd
            _ = ((c : ℝ) * ‖u‖) * ((c : ℝ) * ‖v‖) := by rw [← hc]; ring
    obtain ⟨w₀, _, hw₀_nn, hw₀_mem, hformN⟩ := (mem_PA_CK_iff hKN hp).mp hφN_PA
    let w := extendWeight hw₀_mem.aestronglyMeasurable
    have hw_sm : StronglyMeasurable w :=
      hw₀_mem.aestronglyMeasurable.stronglyMeasurable_mk.indicator hKN.measurableSet
    have hw_nn := extendWeight_nonneg hKN hw₀_mem.aestronglyMeasurable hw₀_nn
    have hw_supp := extendWeight_supp hw₀_mem.aestronglyMeasurable
    have hw_mem := extendWeight_memLp hKN hw₀_mem
    refine ⟨KN, w, hKN, hw_sm.aestronglyMeasurable, hw_nn, hw_supp, hw_mem, fun f g ↦ ?_⟩
    rw [hfactor f g]
    change φN (lpLocRestrict hKN f) (lpLocRestrict hKN g) = _
    rw [hformN (lpLocRestrict hKN f) (lpLocRestrict hKN g),
      ← weightedFormLoc_apply hp hw_mem ⟨KN, hKN, hw_supp⟩,
      weightedFormLoc_extendWeight_eq hp hKN hw₀_mem hw_mem hw_supp, weightedForm_apply]
  · rintro ⟨K, w, hK, _, hw_nn, hw_supp, hw_mem, hform⟩
    have hsupp : ∃ K : Set ℝ, IsCompact K ∧ ∀ᵐ x ∂volume, x ∉ K → w x = 0 := ⟨K, hK, hw_supp⟩
    have hEq : φ = weightedFormLoc hp hw_mem hsupp := by
      ext f g; rw [hform f g, weightedFormLoc_apply]
    rw [hEq]
    exact weightedFormLoc_mem_PA_Cb hp hw_nn hw_mem hsupp

theorem PA_Cb_eq_PA_LinftyLoc {p : ℝ} (hp : 2 ≤ p) :
    let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
    @PA (LpLoc p) _ _ _ _ (CbSubmodule p) (unitalQuasiStarAlgebra_Cb p).toQuasiStarAlgebra _ =
      @PA (LpLoc p) _ _ _ _ (LinftyLocSubmodule p)
        (unitalQuasiStarAlgebra_LinftyLoc p).toQuasiStarAlgebra _ := by
  let _ := lpLocTopology (one_le hp)
  ext φ
  constructor
  · intro hφ
    obtain ⟨K, w, hK, _, hw_nn, hw_supp, hw_mem, hform⟩ := (mem_PA_Cb_iff hp).mp hφ
    have hsupp : ∃ K : Set ℝ, IsCompact K ∧ ∀ᵐ x ∂volume, x ∉ K → w x = 0 := ⟨K, hK, hw_supp⟩
    have hEq : φ = weightedFormLoc hp hw_mem hsupp := by
      ext f g; rw [hform f g, weightedFormLoc_apply]
    rw [hEq]
    exact weightedFormLoc_mem_PA_LinftyLoc hp hw_nn hw_mem hsupp
  · intro hφ
    let _ := unitalQuasiStarAlgebra_Cb p
    refine ⟨⟨hφ.1.1, fun f x y ↦ ?_⟩, hφ.2⟩
    have h1 := hφ.1.2 f ⟨x.1, CbSubmodule_le_LinftyLocSubmodule p x.2⟩
      ⟨y.1, CbSubmodule_le_LinftyLocSubmodule p y.2⟩
    simpa only [qrmul_Cb_eq, qrmul_LinftyLoc_eq] using h1

theorem mem_PA_LinftyLoc_iff {p : ℝ} (hp : 2 ≤ p) {φ : SesquilinearForm (LpLoc p)} :
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
    φ ∈ PA (A₀ := LinftyLocSubmodule p) ↔
      ∃ (K : Set ℝ) (w : ℝ → ℝ), IsCompact K ∧ AEStronglyMeasurable w volume ∧
        (∀ᵐ x ∂volume, 0 ≤ w x) ∧ (∀ᵐ x ∂volume, x ∉ K → w x = 0) ∧
        MemLp w (lpConjExp p) volume ∧
        ∀ f g : LpLoc p, φ f g = ∫ x, f.toAEEqFun x * star (g.toAEEqFun x) * (w x : ℂ) ∂volume := by
  let _ := lpLocTopology (one_le hp)
  dsimp only
  rw [← PA_Cb_eq_PA_LinftyLoc hp]
  exact mem_PA_Cb_iff hp

/-! ## Bounded Form Sets, Topology Coincidence `τ^𝔉_* = τ_p`, and `A^ℳ_b = L^∞(ℝ, m)` -/

/-- The unit ball of compactly supported weighted forms on `K`. -/
def lpLocWeightBall {p : ℝ} (hp : 2 ≤ p) {K : Set ℝ} (hK : IsCompact K) (R : ℝ) :
    Set (SesquilinearForm (LpLoc p)) :=
  {φ | ∃ (w : ℝ → ℝ) (hw_mem : MemLp w (lpConjExp p) volume)
    (hw_supp : ∀ᵐ x ∂volume, x ∉ K → w x = 0),
    (∀ᵐ x ∂volume, 0 ≤ w x) ∧ eLpNorm w (lpConjExp p) volume ≤ ENNReal.ofReal R ∧
    φ = weightedFormLoc hp hw_mem ⟨K, hK, hw_supp⟩}

theorem isBoundedFormSet_lpLocWeightBall {p : ℝ} (hp : 2 ≤ p) {K : Set ℝ} (hK : IsCompact K)
    {R : ℝ} (hR : 0 ≤ R) :
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
    IsBoundedFormSet (PA (A₀ := LinftyLocSubmodule p)) (lpLocWeightBall hp hK R) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology (one_le hp)
  refine ⟨?_, fun f ↦ ⟨R * (lpLocSeminorm (one_le hp) ⟨K, hK⟩ f) ^ 2, ?_⟩⟩
  · rintro φ ⟨w, hw_mem, hw_supp, hw_nn, _, rfl⟩
    exact weightedFormLoc_mem_PA_LinftyLoc hp hw_nn hw_mem ⟨K, hK, hw_supp⟩
  · rintro _ ⟨φ, ⟨w, hw_mem, hw_supp, hw_nn, hwR, rfl⟩, rfl⟩
    have hwK : MemLp w (lpConjExp p) (volume.restrict K) :=
      hw_mem.mono_measure Measure.restrict_le_self
    have hval : (weightedFormLoc hp hw_mem ⟨K, hK, hw_supp⟩ f f).re =
        (weightedForm hp hwK (lpLocRestrict hK f) (lpLocRestrict hK f)).re :=
      congrArg Complex.re (weightedFormLoc_eq_weightedForm hp hK hw_mem hw_supp _ f f)
    dsimp only
    rw [hval, lpLocSeminorm_apply]
    have hbd := norm_integral_mul_star_mul_weight_le hp hwK
      (lpLocRestrict hK f) (lpLocRestrict hK f)
    have htoR : (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal ≤ R := by
      have h1 : eLpNorm w (lpConjExp p) (volume.restrict K) ≤ ENNReal.ofReal R :=
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hwR
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal hR)
    calc
      (weightedForm hp hwK (lpLocRestrict hK f) (lpLocRestrict hK f)).re
          ≤ ‖weightedForm hp hwK (lpLocRestrict hK f) (lpLocRestrict hK f)‖ := Complex.re_le_norm _
      _ ≤ ‖lpLocRestrict hK f‖ * ‖lpLocRestrict hK f‖ *
            (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal := by
          simpa only [weightedForm_apply] using hbd
      _ ≤ ‖lpLocRestrict hK f‖ * ‖lpLocRestrict hK f‖ * R :=
            mul_le_mul_of_nonneg_left htoR (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = R * ‖lpLocRestrict hK f‖ ^ 2 := by ring

/-- Sliding-hump lemma: every bounded subset `ℱ` of `ℳ_loc` has weights uniformly supported in
some compact interval `[-N, N]`. -/
private lemma exists_uniform_support_of_isBoundedFormSet {p : ℝ} (hp : 2 ≤ p)
    {F : Set (SesquilinearForm (LpLoc p))}
    (hF :
      let _ := unitalQuasiStarAlgebra_LinftyLoc p
      let _ := lpLocTopology (one_le hp)
      IsBoundedFormSet (PA (A₀ := LinftyLocSubmodule p)) F) :
    ∃ N : ℕ, ∀ φ ∈ F, ∃ (w : ℝ → ℝ) (hw_mem : MemLp w (lpConjExp p) volume)
      (hw_supp : ∀ᵐ x ∂volume, x ∉ compactInterval N → w x = 0),
      (∀ᵐ x ∂volume, 0 ≤ w x) ∧
      φ = weightedFormLoc hp hw_mem ⟨compactInterval N, isCompact_compactInterval N, hw_supp⟩ := by
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology (one_le hp)
  have hrep : ∀ φ ∈ F, ∃ (M : ℕ) (w : ℝ → ℝ) (hw_mem : MemLp w (lpConjExp p) volume),
      (∀ᵐ x ∂volume, 0 ≤ w x) ∧ (∀ᵐ x ∂volume, x ∉ compactInterval M → w x = 0) ∧
      ∀ f g : LpLoc p, φ f g = ∫ x, f.toAEEqFun x * star (g.toAEEqFun x) * (w x : ℂ) ∂volume := by
    intro φ hφ
    obtain ⟨K, w, hK, _, hw_nn, hw_supp, hw_mem, hform⟩ := (mem_PA_LinftyLoc_iff hp).mp (hF.1 hφ)
    obtain ⟨M, hKM⟩ := exists_subset_compactInterval hK
    exact ⟨M, w, hw_mem, hw_nn, hw_supp.mono fun x hx hnot ↦ hx fun hK' ↦ hnot (hKM hK'), hform⟩
  by_contra hno
  push Not at hno
  have hstep : ∀ R : ℕ, ∃ (R' : ℕ) (φ : SesquilinearForm (LpLoc p)) (w : ℝ → ℝ),
      R < R' ∧ φ ∈ F ∧ MemLp w (lpConjExp p) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ w x) ∧ (∀ᵐ x ∂volume, x ∉ compactInterval R' → w x = 0) ∧
      (∀ f g : LpLoc p, φ f g = ∫ x, f.toAEEqFun x * star (g.toAEEqFun x) * (w x : ℂ) ∂volume) ∧
      0 < ∫ x in (compactInterval R)ᶜ ∩ compactInterval R', w x ∂volume := by
    intro R
    have hnotR := hno R
    have hex_bad : ∃ φ ∈ F, ¬ (∃ (w : ℝ → ℝ) (hw_mem : MemLp w (lpConjExp p) volume)
        (hw_supp : ∀ᵐ x ∂volume, x ∉ compactInterval R → w x = 0),
        (∀ᵐ x ∂volume, 0 ≤ w x) ∧
        φ = weightedFormLoc hp hw_mem
          ⟨compactInterval R, isCompact_compactInterval R, hw_supp⟩) := by
      by_contra hall
      push Not at hall
      obtain ⟨φ, hφF, hbad⟩ := hnotR
      obtain ⟨w, hw_mem, hw_supp, hw_nn, hEq⟩ := hall φ hφF
      exact hbad w hw_mem hw_supp hw_nn hEq
    obtain ⟨φ, hφF, hbad⟩ := hex_bad
    obtain ⟨M, w, hw_mem, hw_nn, hw_suppM, hform⟩ := hrep φ hφF
    let R' : ℕ := max (R + 1) M
    have hRR' : R < R' := lt_of_lt_of_le (Nat.lt_succ_self R) (le_max_left _ _)
    have hMR' : compactInterval M ⊆ compactInterval R' := fun x hx ↦
      ⟨by linarith [hx.1, Nat.cast_le (α := ℝ).mpr (le_max_right (R + 1) M)],
        by linarith [hx.2, Nat.cast_le (α := ℝ).mpr (le_max_right (R + 1) M)]⟩
    have hw_suppR' : ∀ᵐ x ∂volume, x ∉ compactInterval R' → w x = 0 :=
      hw_suppM.mono fun x hx hnot ↦ hx fun hM ↦ hnot (hMR' hM)
    refine ⟨R', φ, w, hRR', hφF, hw_mem, hw_nn, hw_suppR', hform, ?_⟩
    let A : Set ℝ := (compactInterval R)ᶜ ∩ compactInterval R'
    have hA_meas : MeasurableSet A :=
      (isCompact_compactInterval R).measurableSet.compl.inter
        (isCompact_compactInterval R').measurableSet
    have hw_intA : IntegrableOn w A volume := by
      let _ : IsFiniteMeasure (volume.restrict (compactInterval R')) :=
        isFiniteMeasure_restrict_compact (isCompact_compactInterval R')
      have hw1 : IntegrableOn w (compactInterval R') volume :=
        memLp_one_iff_integrable.mp
          ((hw_mem.mono_measure Measure.restrict_le_self).mono_exponent (one_le_lpConjExp hp))
      exact hw1.mono_set Set.inter_subset_right
    have hnnA : 0 ≤ ∫ x in A, w x ∂volume :=
      integral_nonneg_of_ae (ae_restrict_of_ae hw_nn)
    by_contra hle0
    have hzero : ∫ x in A, w x ∂volume = 0 := le_antisymm (not_lt.mp hle0) hnnA
    have haeA : w =ᵐ[volume.restrict A] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hw_nn) hw_intA).mp hzero
    have hw_suppR : ∀ᵐ x ∂volume, x ∉ compactInterval R → w x = 0 := by
      have h1 : ∀ᵐ x ∂volume, x ∈ A → w x = 0 := (ae_restrict_iff' hA_meas).mp haeA
      filter_upwards [h1, hw_suppR'] with x hxA hxR' hxnotR
      by_cases hxR'mem : x ∈ compactInterval R'
      · exact hxA ⟨hxnotR, hxR'mem⟩
      · exact hxR' hxR'mem
    apply hbad
    refine ⟨w, hw_mem, hw_suppR, hw_nn, ?_⟩
    ext f g; rw [hform f g, weightedFormLoc_apply]
  choose nextR nextPhi nextW hlt hmemF hmemW hnnW hsuppW hformW hposW using hstep
  let rad : ℕ → ℕ := Nat.rec 0 (fun _ r ↦ nextR r)
  have hrad_strict : StrictMono rad := strictMono_nat_of_lt_succ fun k ↦ hlt (rad k)
  let ann : ℕ → Set ℝ := fun k ↦ (compactInterval (rad k))ᶜ ∩ compactInterval (rad (k + 1))
  have hann_meas : ∀ k, MeasurableSet (ann k) := fun k ↦
    (isCompact_compactInterval _).measurableSet.compl.inter
      (isCompact_compactInterval _).measurableSet
  have hann_disj : Pairwise fun i j ↦ Disjoint (ann i) (ann j) := by
    intro i j hij
    wlog hlt_ij : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt hlt_ij) hij.symm)).symm
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ hxj.1 ?_
    have hle : rad (i + 1) ≤ rad j := hrad_strict.monotone (Nat.succ_le_of_lt hlt_ij)
    exact ⟨by linarith [hxi.2.1, Nat.cast_le (α := ℝ).mpr hle],
      by linarith [hxi.2.2, Nat.cast_le (α := ℝ).mpr hle]⟩
  let I : ℕ → ℝ := fun k ↦ ∫ x in ann k, nextW (rad k) x ∂volume
  have hI_pos : ∀ k, 0 < I k := fun k ↦ hposW (rad k)
  let c : ℕ → ℝ := fun k ↦ Real.sqrt (((k : ℝ) + 1) / I k)
  let Ffun : ℝ → ℂ := fun x ↦ ∑' k : ℕ, (ann k).indicator (fun _ ↦ (c k : ℂ)) x
  have hFfun_eq : ∀ k : ℕ, ∀ x ∈ ann k, Ffun x = (c k : ℂ) := by
    intro k x hx
    dsimp only [Ffun]
    rw [tsum_eq_single k]
    · exact Set.indicator_of_mem hx _
    · intro j hjk
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (hann_disj hjk.symm) hx) _
  have hFfun_sm : StronglyMeasurable Ffun := by
    have hpart : ∀ k : ℕ, StronglyMeasurable ((ann k).indicator (fun _ : ℝ ↦ (c k : ℂ))) :=
      fun k ↦ stronglyMeasurable_const.indicator (hann_meas k)
    refine stronglyMeasurable_of_tendsto Filter.atTop
      (fun N ↦ Finset.stronglyMeasurable_sum (Finset.range N) fun k _ ↦ hpart k) ?_
    rw [tendsto_pi_nhds]
    intro x
    by_cases hex : ∃ k, x ∈ ann k
    · rcases hex with ⟨k, hxk⟩
      refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN ↦ ?_
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · rw [Set.indicator_of_mem hxk, hFfun_eq k x hxk]
      · intro j _ hjk
        exact Set.indicator_of_notMem (Set.disjoint_left.mp (hann_disj hjk.symm) hxk) _
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · push Not at hex
      have h0 : Ffun x = 0 := by
        dsimp only [Ffun]
        simp_rw [Set.indicator_of_notMem (hex _), tsum_zero]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ ?_
      rw [h0, Finset.sum_apply, Finset.sum_eq_zero]
      intro k _; exact Set.indicator_of_notMem (hex k) _
  have hFfun_loc : ∀ K : Set ℝ, IsCompact K →
      MemLp Ffun (ENNReal.ofReal p) (volume.restrict K) := by
    intro K hK
    let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
    obtain ⟨M, hKM⟩ := exists_subset_compactInterval hK
    have hrad_ge : M ≤ rad M := hrad_strict.id_le M
    have hbdd : ∃ C : ℝ, ∀ x ∈ K, ‖Ffun x‖ ≤ C := by
      refine ⟨∑ k ∈ Finset.range M, |c k|, fun x hx ↦ ?_⟩
      by_cases hex : ∃ k, x ∈ ann k
      · rcases hex with ⟨k, hxk⟩
        have hkM : k < M := by
          by_contra hge
          have hle : M ≤ rad k := hrad_ge.trans (hrad_strict.monotone (le_of_not_gt hge))
          have hmemK := hKM hx
          exact hxk.1 ⟨by linarith [hmemK.1, Nat.cast_le (α := ℝ).mpr hle],
            by linarith [hmemK.2, Nat.cast_le (α := ℝ).mpr hle]⟩
        rw [hFfun_eq k x hxk, Complex.norm_real, Real.norm_eq_abs]
        exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j)) (Finset.mem_range.mpr hkM)
      · push Not at hex
        have h0 : Ffun x = 0 := by
          dsimp only [Ffun]
          simp_rw [Set.indicator_of_notMem (hex _), tsum_zero]
        rw [h0, norm_zero]
        exact Finset.sum_nonneg fun j _ ↦ abs_nonneg (c j)
    rcases hbdd with ⟨C, hC⟩
    have hinf : MemLp Ffun ∞ (volume.restrict K) :=
      MemLp.of_bound hFfun_sm.aestronglyMeasurable C
        ((ae_restrict_mem hK.measurableSet).mono fun x hx ↦ hC x hx)
    exact hinf.mono_exponent le_top
  let f : LpLoc p := ⟨AEEqFun.mk Ffun hFfun_sm.aestronglyMeasurable, fun K hK ↦
    (hFfun_loc K hK).ae_eq
      (Filter.EventuallyEq.symm
      (ae_restrict_of_ae (AEEqFun.coeFn_mk (μ := volume) Ffun hFfun_sm.aestronglyMeasurable)))⟩
  obtain ⟨C, hC⟩ := hF.2 f
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hleC : ((nextPhi (rad k)) f f).re ≤ C := hC ⟨nextPhi (rad k), hmemF (rad k), rfl⟩
  have hge_k : (k : ℝ) + 1 ≤ ((nextPhi (rad k)) f f).re := by
    have hEq : ((nextPhi (rad k)) f f).re =
        ∫ x, ‖Ffun x‖ ^ 2 * nextW (rad k) x ∂volume := by
      have hw_re := weightedFormLoc_self_re hp (hmemW (rad k))
        ⟨compactInterval (rad (k + 1)), isCompact_compactInterval _, hsuppW (rad k)⟩ f
      have hphi_eq : nextPhi (rad k) = weightedFormLoc hp (hmemW (rad k))
          ⟨compactInterval (rad (k + 1)), isCompact_compactInterval _, hsuppW (rad k)⟩ := by
        ext a b; rw [hformW (rad k) a b, weightedFormLoc_apply]
      rw [hphi_eq, hw_re]
      refine integral_congr_ae ?_
      filter_upwards [AEEqFun.coeFn_mk (μ := volume) Ffun hFfun_sm.aestronglyMeasurable] with x hx
      rw [hx]
    rw [hEq]
    have hint_all : Integrable (fun x ↦ ‖Ffun x‖ ^ 2 * nextW (rad k) x) volume := by
      let KN := compactInterval (rad (k + 1))
      have hKN := isCompact_compactInterval (rad (k + 1))
      have hmemKN := hmemW (rad k) |>.mono_measure (Measure.restrict_le_self (s := KN))
      have h1 := (integrable_mul_star_mul_weight hp hmemKN
        (lpLocRestrict hKN f) (lpLocRestrict hKN f)).norm
      have hint_ind : Integrable (KN.indicator fun x ↦ ‖Ffun x‖ ^ 2 * nextW (rad k) x) volume := by
        rw [integrable_indicator_iff hKN.measurableSet]
        refine h1.congr ?_
        filter_upwards [coeFn_lpLocRestrict hKN f,
          ae_restrict_of_ae (AEEqFun.coeFn_mk (μ := volume) Ffun hFfun_sm.aestronglyMeasurable),
          ae_restrict_of_ae (hnnW (rad k))] with x h1 h2 hnn
        rw [h1, h2, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hnn, sq]
      refine hint_ind.congr ?_
      refine ae_of_ae_restrict_of_ae_restrict_compl KN ?_ ?_
      · filter_upwards [ae_restrict_mem hKN.measurableSet] with x hx
        rw [Set.indicator_of_mem hx]
      · filter_upwards [ae_restrict_of_ae (hsuppW (rad k)),
          ae_restrict_mem hKN.measurableSet.compl] with x hs hx
        rw [Set.indicator_of_notMem hx, hs hx, mul_zero]
    have hlow : ∀ᵐ x ∂volume,
        (ann k).indicator (fun t ↦ (((k : ℝ) + 1) / I k) * nextW (rad k) t) x ≤
          ‖Ffun x‖ ^ 2 * nextW (rad k) x := by
      filter_upwards [hnnW (rad k)] with x hnn
      by_cases hx : x ∈ ann k
      · rw [Set.indicator_of_mem hx, hFfun_eq k x hx, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, Real.sq_sqrt (div_nonneg (by positivity) (hI_pos k).le)]
      · rw [Set.indicator_of_notMem hx]
        exact mul_nonneg (sq_nonneg _) hnn
    have hint_ann : Integrable ((ann k).indicator
        (fun t ↦ (((k : ℝ) + 1) / I k) * nextW (rad k) t)) volume := by
      rw [integrable_indicator_iff (hann_meas k)]
      let _ : IsFiniteMeasure (volume.restrict (compactInterval (rad (k + 1)))) :=
        isFiniteMeasure_restrict_compact (isCompact_compactInterval _)
      have hw1 : IntegrableOn (nextW (rad k)) (compactInterval (rad (k + 1))) volume :=
        memLp_one_iff_integrable.mp
          (((hmemW (rad k)).mono_measure Measure.restrict_le_self).mono_exponent
            (one_le_lpConjExp hp))
      exact (hw1.mono_set Set.inter_subset_right).const_mul _
    calc
      (k : ℝ) + 1 = (((k : ℝ) + 1) / I k) * I k := by field_simp [(hI_pos k).ne']
      _ = ∫ x, (ann k).indicator (fun t ↦ (((k : ℝ) + 1) / I k) * nextW (rad k) t) x ∂volume := by
            rw [integral_indicator (hann_meas k), integral_const_mul]
      _ ≤ ∫ x, ‖Ffun x‖ ^ 2 * nextW (rad k) x ∂volume :=
            integral_mono_ae hint_ann hint_all hlow
  linarith

theorem pStarVal_eq_pUpperVal_of_subset_PA_LpLoc {p : ℝ} (hp : 2 ≤ p)
    {F : Set (SesquilinearForm (LpLoc p))}
    (hFM :
      let _ := unitalQuasiStarAlgebra_LinftyLoc p
      let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
      F ⊆ PA (A₀ := LinftyLocSubmodule p)) (f : LpLoc p) :
    pStarVal F f = pUpperVal F f := by
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology (one_le hp)
  rw [pStarVal_def]
  have hstar_eq : pUpperVal F (star f) = pUpperVal F f := by
    rw [pUpperVal_def, pUpperVal_def]
    congr 1; ext r; constructor <;> rintro ⟨φ, hφ, rfl⟩ <;> refine ⟨φ, hφ, ?_⟩
    all_goals
      obtain ⟨_, w, _, _, _, _, _, hform⟩ := (mem_PA_LinftyLoc_iff hp).mp (hFM hφ)
      have hsame : φ (star f) (star f) = φ f f := by
        rw [hform, hform]
        refine integral_congr_ae ?_
        filter_upwards [AEEqFun.coeFn_star f.toAEEqFun] with x hx
        rw [LpLoc.toAEEqFun_star, hx, Pi.star_apply, star_star]; ring
      dsimp only; rw [hsame]
  rw [hstar_eq, max_self]

/-- Example 6.5 (`main.tex:970-973`): `τ^𝔉_*` coincides with the projective-limit topology `τ_p`
on `L^p_loc(ℝ, m)`. -/
theorem tauFormStarTopology_eq_lpLocTopology {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
    let M := PA (A₀ := LinftyLocSubmodule p)
    let hM : M ⊆ QA (A₀ := LinftyLocSubmodule p) := fun _ h ↦ h.1
    tauFormStarTopology (A₀ := LinftyLocSubmodule p) M hM =
      lpLocTopology (by linarith : (1 : ℝ) ≤ p) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology (one_le hp)
  let M := PA (A₀ := LinftyLocSubmodule p)
  have hM : M ⊆ QA (A₀ := LinftyLocSubmodule p) := fun _ h ↦ h.1
  apply le_antisymm
  · refine continuous_id_iff_le.mp (WithSeminorms.continuous_of_isBounded
      (withSeminorms_tauFormStar M hM) (withSeminorms_lpLocTopology (one_le hp))
      (LinearMap.id : LpLoc p →ₗ[ℂ] LpLoc p) fun K ↦ ?_)
    let B : BoundedFormSets M :=
      ⟨lpLocWeightBall hp K.2 1, isBoundedFormSet_lpLocWeightBall hp K.2 zero_le_one⟩
    refine ⟨{B}, 1, fun f ↦ ?_⟩
    simp only [Finset.sup_singleton, Seminorm.comp_apply, LinearMap.id_apply,
      lpLocSeminorms_apply, one_smul, tauFormStarSeminorms_apply, pStarSeminorm_apply]
    rw [pStarVal_eq_pUpperVal_of_subset_PA_LpLoc hp B.2.1 f, lpLocSeminorm_apply,
      ← pUpperVal_unitBall_eq_norm K.2 hp (lpLocRestrict K.2 f)]
    refine pUpperVal_le (pUpperVal_nonneg _ _) ?_
    intro φK hφK
    rcases (mem_lpWeightBall_iff K.2 hp).mp hφK with ⟨w₀, hw₀, hw₀_nn, hw₀1, rfl⟩
    let w := extendWeight hw₀.aestronglyMeasurable
    have hw_nn := extendWeight_nonneg K.2 hw₀.aestronglyMeasurable hw₀_nn
    have hw_supp := extendWeight_supp hw₀.aestronglyMeasurable
    have hw_eLp : eLpNorm w (lpConjExp p) volume ≤ ENNReal.ofReal 1 := by
      rw [extendWeight_eLpNorm K.2 hw₀.aestronglyMeasurable]
      exact hw₀1
    have hw_mem := extendWeight_memLp K.2 hw₀
    have hmemB : weightedFormLoc hp hw_mem ⟨K.1, K.2, hw_supp⟩ ∈ B.1 :=
      ⟨w, hw_mem, hw_supp, hw_nn, hw_eLp, rfl⟩
    rw [← congrArg Complex.re (weightedFormLoc_extendWeight_eq hp K.2 hw₀ hw_mem hw_supp f f)]
    exact le_pUpperVal B.2 hmemB f
  · refine continuous_id_iff_le.mp (WithSeminorms.continuous_of_isBounded
      (withSeminorms_lpLocTopology (one_le hp)) (withSeminorms_tauFormStar M hM)
      (LinearMap.id : LpLoc p →ₗ[ℂ] LpLoc p) fun F ↦ ?_)
    obtain ⟨N, hFN⟩ := exists_uniform_support_of_isBoundedFormSet hp F.2
    let KN := compactInterval N
    have hKN := isCompact_compactInterval N
    let FN : Set (SesquilinearForm (Lp ℂ (ENNReal.ofReal p) (volume.restrict KN))) :=
      {ψ | ∃ (w : ℝ → ℝ) (hw_mem : MemLp w (lpConjExp p) volume)
        (hw_supp : ∀ᵐ x ∂volume, x ∉ KN → w x = 0),
        (∀ᵐ x ∂volume, 0 ≤ w x) ∧
        weightedFormLoc hp hw_mem ⟨KN, hKN, hw_supp⟩ ∈ F.1 ∧
        ψ = weightedForm hp (hw_mem.mono_measure Measure.restrict_le_self)}
    have hFN_bdd :
        let _ := unitalQuasiStarAlgebra_Linfty hKN p
        IsBoundedFormSet (PA (A₀ := LinftySubmodule KN p)) FN := by
      let _ := unitalQuasiStarAlgebra_Linfty hKN p
      refine ⟨?_, fun u ↦ ?_⟩
      · rintro _ ⟨w, hw_mem, _, hw_nn, _, rfl⟩
        exact weightedForm_mem_PA_Linfty hKN hp (ae_restrict_of_ae hw_nn) _
      · obtain ⟨C, hC⟩ := F.2.2 (lpLocExtend hKN u)
        refine ⟨C, ?_⟩
        rintro _ ⟨ψ, ⟨w, hw_mem, hw_supp, _, hmemF, rfl⟩, rfl⟩
        have hval : (weightedForm hp (hw_mem.mono_measure Measure.restrict_le_self) u u).re =
            (weightedFormLoc hp hw_mem ⟨KN, hKN, hw_supp⟩ (lpLocExtend hKN u)
              (lpLocExtend hKN u)).re := by
          rw [weightedFormLoc_eq_weightedForm hp hKN hw_mem hw_supp, lpLocRestrict_lpLocExtend]
        dsimp only; rw [hval]
        exact hC ⟨_, hmemF, rfl⟩
    obtain ⟨R, hR, hFN_sub⟩ := (isBoundedFormSet_PA_iff hKN hp).mp hFN_bdd
    let cR : ℝ≥0 := ⟨Real.sqrt R, Real.sqrt_nonneg _⟩
    refine ⟨{⟨KN, hKN⟩}, cR, fun f ↦ ?_⟩
    simp only [Finset.sup_singleton, Seminorm.comp_apply, LinearMap.id_apply,
      lpLocSeminorms_apply, tauFormStarSeminorms_apply, pStarSeminorm_apply]
    change pStarVal F.1 f ≤ (cR : ℝ) * lpLocSeminorm (one_le hp) ⟨KN, hKN⟩ f
    rw [pStarVal_eq_pUpperVal_of_subset_PA_LpLoc hp F.2.1 f]
    refine pUpperVal_le (mul_nonneg (Real.sqrt_nonneg R) (apply_nonneg _ f)) fun φ hφ ↦ ?_
    obtain ⟨w, hw_mem, hw_supp, hw_nn, rfl⟩ := hFN φ hφ
    have hψ_mem : weightedForm hp (hw_mem.mono_measure Measure.restrict_le_self) ∈ FN :=
      ⟨w, hw_mem, hw_supp, hw_nn, hφ, rfl⟩
    rcases (mem_lpWeightBall_iff hKN hp).mp (hFN_sub hψ_mem) with ⟨w', hw', _, hw'R, hEqψ⟩
    have hval : (weightedFormLoc hp hw_mem ⟨KN, hKN, hw_supp⟩ f f).re =
        (weightedForm hp hw' (lpLocRestrict hKN f) (lpLocRestrict hKN f)).re := by
      rw [← hEqψ, weightedFormLoc_eq_weightedForm hp hKN hw_mem hw_supp]
    rw [hval, lpLocSeminorm_apply]
    have hbd := norm_integral_mul_star_mul_weight_le hp hw' (lpLocRestrict hKN f)
      (lpLocRestrict hKN f)
    have htoR : (eLpNorm w' (lpConjExp p) (volume.restrict KN)).toReal ≤ R :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hw'R).trans_eq (ENNReal.toReal_ofReal hR)
    have hre : (weightedForm hp hw' (lpLocRestrict hKN f) (lpLocRestrict hKN f)).re ≤
        R * ‖lpLocRestrict hKN f‖ ^ 2 := by
      calc
        (weightedForm hp hw' (lpLocRestrict hKN f) (lpLocRestrict hKN f)).re
            ≤ ‖weightedForm hp hw' (lpLocRestrict hKN f) (lpLocRestrict hKN f)‖ :=
              Complex.re_le_norm _
        _ ≤ ‖lpLocRestrict hKN f‖ * ‖lpLocRestrict hKN f‖ *
              (eLpNorm w' (lpConjExp p) (volume.restrict KN)).toReal := by
              simpa only [weightedForm_apply] using hbd
        _ ≤ ‖lpLocRestrict hKN f‖ * ‖lpLocRestrict hKN f‖ * R :=
              mul_le_mul_of_nonneg_left htoR (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = R * ‖lpLocRestrict hKN f‖ ^ 2 := by ring
    calc
      Real.sqrt (weightedForm hp hw' (lpLocRestrict hKN f) (lpLocRestrict hKN f)).re
          ≤ Real.sqrt (R * ‖lpLocRestrict hKN f‖ ^ 2) := Real.sqrt_le_sqrt hre
      _ = (cR : ℝ) * ‖lpLocRestrict hKN f‖ := by
            change Real.sqrt (R * ‖lpLocRestrict hKN f‖ ^ 2) = Real.sqrt R * ‖lpLocRestrict hKN f‖
            rw [Real.sqrt_mul hR, Real.sqrt_sq (norm_nonneg _)]

theorem tauFormStarUniformSpace_eq_lpLocUniformSpace {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
    let M := PA (A₀ := LinftyLocSubmodule p)
    let hM : M ⊆ QA (A₀ := LinftyLocSubmodule p) := fun _ h ↦ h.1
    tauFormStarUniformSpace (A₀ := LinftyLocSubmodule p) M hM =
      lpLocUniformSpace (by linarith : (1 : ℝ) ≤ p) := by
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology (one_le hp)
  let M := PA (A₀ := LinftyLocSubmodule p)
  have hM : M ⊆ QA (A₀ := LinftyLocSubmodule p) := fun _ h ↦ h.1
  dsimp only
  apply UniformSpace.ext
  rw [uniformity_tauFormStarUniformSpace M hM, tauFormStarTopology_eq_lpLocTopology hp,
    uniformity_lpLocUniformSpace (one_le hp)]

/-- Core bound for `f ∈ L^∞(ℝ, m)` in Example 6.5 (`main.tex:972`). -/
private lemma weightedFormLoc_qrmul_bound_of_mem_Linfty {p : ℝ} (hp : 2 ≤ p) {f : LpLoc p}
    (hf : MemLp (f.toAEEqFun : ℝ → ℂ) ∞ volume)
    {φ : SesquilinearForm (LpLoc p)}
    (hφ :
      let _ := unitalQuasiStarAlgebra_LinftyLoc p
      let _ := lpLocTopology (one_le hp)
      φ ∈ PA (A₀ := LinftyLocSubmodule p))
    (x y : LinftyLocSubmodule p) :
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    ‖φ (qrmul (A₀ := LinftyLocSubmodule p) f x) y.1‖ ≤
      (eLpNorm (f.toAEEqFun : ℝ → ℂ) ∞ volume).toReal *
        Real.sqrt (φ x.1 x.1).re * Real.sqrt (φ y.1 y.1).re := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology (one_le hp)
  rcases (mem_PA_LinftyLoc_iff hp).mp hφ with ⟨K, w, hK, _, hw_nn, hw_supp, hw_mem, hform⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  have hwK : MemLp w (lpConjExp p) (volume.restrict K) :=
    hw_mem.mono_measure Measure.restrict_le_self
  have hφK_mem : weightedForm hp hwK ∈ PA (A₀ := LinftySubmodule K p) :=
    weightedForm_mem_PA_Linfty hK hp (ae_restrict_of_ae hw_nn) hwK
  have hfK : MemLp (lpLocRestrict hK f : ℝ → ℂ) ∞ (volume.restrict K) :=
    (hf.mono_measure Measure.restrict_le_self).ae_eq (coeFn_lpLocRestrict hK f).symm
  have hxK : lpLocRestrict hK x.1 ∈ LinftySubmodule K p :=
    mem_LinftySubmodule_iff.mpr
      (((mem_LinftyLocSubmodule_iff.mp x.2).mono_measure Measure.restrict_le_self).ae_eq
        (coeFn_lpLocRestrict hK x.1).symm)
  have hyK : lpLocRestrict hK y.1 ∈ LinftySubmodule K p :=
    mem_LinftySubmodule_iff.mpr
      (((mem_LinftyLocSubmodule_iff.mp y.2).mono_measure Measure.restrict_le_self).ae_eq
        (coeFn_lpLocRestrict hK y.1).symm)
  have hbdK := mBoundNorm_PA_eq_eLpNorm_top hK hp hfK
  have hf_bdds : lpLocRestrict hK f ∈ bdds (A₀ := LinftySubmodule K p)
      (PA (A₀ := LinftySubmodule K p)) := by
    rw [bdds_PA_eq_Linfty hK hp]; exact mem_LinftySubmodule_iff.mpr hfK
  have hstep := norm_form_qrmul_le_mBoundNorm (A₀ := LinftySubmodule K p)
    (M := PA (A₀ := LinftySubmodule K p))
    (mem_bdds_iff.mp hf_bdds) hφK_mem ⟨lpLocRestrict hK x.1, hxK⟩ ⟨lpLocRestrict hK y.1, hyK⟩
  rw [hbdK] at hstep
  have hpull : ∀ a b : LpLoc p,
      φ a b = weightedForm hp hwK (lpLocRestrict hK a) (lpLocRestrict hK b) := fun a b ↦
    (hform a b).trans (integral_mul_star_mul_weight_eq_weightedForm hp hK hw_mem hw_supp a b)
  have hres_mul : lpLocRestrict hK (qrmul (A₀ := LinftyLocSubmodule p) f x) =
      qrmul (A₀ := LinftySubmodule K p) (lpLocRestrict hK f) ⟨lpLocRestrict hK x.1, hxK⟩ := by
    apply Lp.ext
    rw [qrmul_LinftyLoc_eq, qrmul_Linfty_eq]
    filter_upwards [coeFn_lpLocRestrict hK _, ae_restrict_of_ae (coeFn_lpLocMul f _),
      coeFn_lpMul (lpLocRestrict hK f) _, coeFn_lpLocRestrict hK f,
      coeFn_lpLocRestrict hK x.1] with t h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
  have hnorm_le : (eLpNorm (lpLocRestrict hK f : ℝ → ℂ) ∞ (volume.restrict K)).toReal ≤
      (eLpNorm (f.toAEEqFun : ℝ → ℂ) ∞ volume).toReal := by
    rw [eLpNorm_congr_ae (coeFn_lpLocRestrict hK f)]
    exact ENNReal.toReal_mono (memLp_iff.mp hf).ne (eLpNorm_mono_measure _ Measure.restrict_le_self)
  dsimp only
  rw [hpull (qrmul (A₀ := LinftyLocSubmodule p) f x) y.1, hpull x.1 x.1, hpull y.1 y.1, hres_mul]
  calc
    ‖weightedForm hp hwK (qrmul (lpLocRestrict hK f) ⟨lpLocRestrict hK x.1, hxK⟩)
        (lpLocRestrict hK y.1)‖
        ≤ (eLpNorm (lpLocRestrict hK f : ℝ → ℂ) ∞ (volume.restrict K)).toReal *
            Real.sqrt (weightedForm hp hwK (lpLocRestrict hK x.1) (lpLocRestrict hK x.1)).re *
            Real.sqrt (weightedForm hp hwK
              (lpLocRestrict hK y.1) (lpLocRestrict hK y.1)).re := hstep
    _ ≤ (eLpNorm (f.toAEEqFun : ℝ → ℂ) ∞ volume).toReal *
          Real.sqrt (weightedForm hp hwK (lpLocRestrict hK x.1) (lpLocRestrict hK x.1)).re *
          Real.sqrt (weightedForm hp hwK (lpLocRestrict hK y.1) (lpLocRestrict hK y.1)).re := by
          gcongr

private lemma lpLocExtend_mem_LinftyLoc {K : Set ℝ} (hK : IsCompact K) {p : ℝ}
    {x : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)}
    (hx : x ∈ LinftySubmodule K p) :
    lpLocExtend hK x ∈ LinftyLocSubmodule p := by
  rw [mem_LinftyLocSubmodule_iff]
  have hx' := mem_LinftySubmodule_iff.mp hx
  have hind : MemLp (K.indicator (x : ℝ → ℂ)) ∞ volume := by
    rw [memLp_iff, eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet]
    exact hx'.eLpNorm_lt_top
  exact hind.ae_eq (Filter.EventuallyEq.symm (coeFn_lpLocExtend hK x))

/-- Converse bound for Example 6.5: if `f ∈ L^p_loc(ℝ, m)` satisfies the `ℳ`-bound inequality with
constant `γ ≥ 0`, then `eLpNorm f ∞ volume ≤ ENNReal.ofReal γ`. -/
private lemma eLpNorm_top_le_of_mBound_LpLoc {p : ℝ} (hp : 2 ≤ p) {f : LpLoc p} {γ : ℝ}
    (hγ : 0 ≤ γ)
    (hbd :
      let _ := unitalQuasiStarAlgebra_LinftyLoc p
      let _ := lpLocTopology (one_le hp)
      ∀ φ ∈ PA (A₀ := LinftyLocSubmodule p), ∀ x y : LinftyLocSubmodule p,
        ‖φ (qrmul (A₀ := LinftyLocSubmodule p) f x) y.1‖ ≤
          γ * Real.sqrt (φ x.1 x.1).re * Real.sqrt (φ y.1 y.1).re) :
    eLpNorm (f.toAEEqFun : ℝ → ℂ) ∞ volume ≤ ENNReal.ofReal γ := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology (one_le hp)
  rw [eLpNorm_exponent_top f.toAEEqFun.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  have hon_N : ∀ N : ℕ, ∀ᵐ t ∂volume.restrict (compactInterval N),
      ‖f.toAEEqFun t‖ₑ ≤ ENNReal.ofReal γ := by
    intro N
    let KN := compactInterval N
    have hKN := isCompact_compactInterval N
    let _ := unitalQuasiStarAlgebra_Linfty hKN p
    have hbdN : ∀ φK ∈ PA (A₀ := LinftySubmodule KN p), ∀ x y : LinftySubmodule KN p,
        ‖φK (qrmul (A₀ := LinftySubmodule KN p) (lpLocRestrict hKN f) x) y.1‖ ≤
          γ * Real.sqrt (φK x.1 x.1).re * Real.sqrt (φK y.1 y.1).re := by
      intro φK hφK x y
      obtain ⟨w₀, _, hw₀_nn, hw₀_mem, hformK⟩ := (mem_PA_Linfty_iff hKN hp).mp hφK
      have hw_nn := extendWeight_nonneg hKN hw₀_mem.aestronglyMeasurable hw₀_nn
      have hw_supp := extendWeight_supp hw₀_mem.aestronglyMeasurable
      have hw_mem := extendWeight_memLp hKN hw₀_mem
      have hφ_mem := weightedFormLoc_mem_PA_LinftyLoc hp hw_nn hw_mem ⟨KN, hKN, hw_supp⟩
      have hx_inf := lpLocExtend_mem_LinftyLoc hKN x.2
      have hy_inf := lpLocExtend_mem_LinftyLoc hKN y.2
      have hstep := hbd (weightedFormLoc hp hw_mem ⟨KN, hKN, hw_supp⟩) hφ_mem
        ⟨lpLocExtend hKN x.1, hx_inf⟩ ⟨lpLocExtend hKN y.1, hy_inf⟩
      have hmatch : ∀ (a b : LpLoc p),
          weightedFormLoc hp hw_mem ⟨KN, hKN, hw_supp⟩ a b =
            φK (lpLocRestrict hKN a) (lpLocRestrict hKN b) := fun a b ↦ by
        rw [weightedFormLoc_extendWeight_eq hp hKN hw₀_mem hw_mem hw_supp, weightedForm_apply,
          hformK]
      have hres_mul : lpLocRestrict hKN
          (qrmul (A₀ := LinftyLocSubmodule p) f ⟨lpLocExtend hKN x.1, hx_inf⟩) =
          qrmul (A₀ := LinftySubmodule KN p) (lpLocRestrict hKN f) x := by
        apply Lp.ext
        rw [qrmul_LinftyLoc_eq, qrmul_Linfty_eq]
        filter_upwards [coeFn_lpLocRestrict hKN _, ae_restrict_of_ae (coeFn_lpLocMul f _),
          ae_restrict_of_ae (coeFn_lpLocExtend hKN x.1), coeFn_lpLocRestrict hKN f,
          coeFn_lpMul (lpLocRestrict hKN f) _, ae_restrict_mem hKN.measurableSet]
          with t h1 h2 h3 h4 h5 ht
        rw [h1, h2, h3, Set.indicator_of_mem ht, ← h4, h5]
      rw [hmatch, hmatch, hmatch, lpLocRestrict_lpLocExtend, lpLocRestrict_lpLocExtend,
        hres_mul] at hstep
      exact hstep
    have hbdd_N : lpLocRestrict hKN f ∈ bdds (A₀ := LinftySubmodule KN p)
        (PA (A₀ := LinftySubmodule KN p)) := by
      rw [mem_bdds_iff]
      refine ⟨γ + 1, by linarith, fun φK hφK x y ↦ ?_⟩
      have h1 := hbdN φK hφK x y
      have hnn : 0 ≤ Real.sqrt (φK x.1 x.1).re * Real.sqrt (φK y.1 y.1).re :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    have hfKN_inf : MemLp (lpLocRestrict hKN f : ℝ → ℂ) ∞ (volume.restrict KN) := by
      rw [bdds_PA_eq_Linfty hKN hp] at hbdd_N
      exact mem_LinftySubmodule_iff.mp hbdd_N
    have hmle : mBoundNorm (A₀ := LinftySubmodule KN p) (PA (A₀ := LinftySubmodule KN p))
        (lpLocRestrict hKN f) ≤ γ := by
      rw [mBoundNorm_def]
      exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hγ, hbdN⟩
    rw [mBoundNorm_PA_eq_eLpNorm_top hKN hp hfKN_inf] at hmle
    have heLp_le :
        eLpNorm (lpLocRestrict hKN f : ℝ → ℂ) ∞ (volume.restrict KN) ≤ ENNReal.ofReal γ := by
      rw [← ENNReal.ofReal_toReal (memLp_iff.mp hfKN_inf).ne]
      exact ENNReal.ofReal_le_ofReal hmle
    have hae := ae_le_eLpNormEssSup (f := (lpLocRestrict hKN f : ℝ → ℂ)) (μ := volume.restrict KN)
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _)] at hae
    filter_upwards [hae, coeFn_lpLocRestrict hKN f] with t ht hres
    rw [← hres]
    exact ht.trans heLp_le
  have hall : ∀ᵐ t ∂volume, ∀ N : ℕ, t ∈ compactInterval N →
      ‖f.toAEEqFun t‖ₑ ≤ ENNReal.ofReal γ := by
    rw [ae_all_iff]
    intro N
    exact (ae_restrict_iff' (isCompact_compactInterval N).measurableSet).mp (hon_N N)
  filter_upwards [hall] with t ht
  exact ht (Nat.ceil |t|) (abs_le.mp (Nat.le_ceil |t|))

/-- Example 6.5 (`main.tex:972`): the set `A^ℳ_b` of `ℳ`-bounded elements of `L^p_loc(ℝ, m)`
coincides with `L^∞(ℝ, m)`. -/
theorem bdds_PA_LinftyLoc_eq {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
    bdds (A₀ := LinftyLocSubmodule p) (PA (A₀ := LinftyLocSubmodule p)) =
      (LinftyLocSubmodule p : Set (LpLoc p)) := by
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology (one_le hp)
  ext f
  simp only [mem_bdds_iff, SetLike.mem_coe, mem_LinftyLocSubmodule_iff]
  constructor
  · rintro ⟨γ, hγ, hbd⟩
    exact memLp_iff.mpr (lt_of_le_of_lt (eLpNorm_top_le_of_mBound_LpLoc hp hγ.le hbd)
      ENNReal.ofReal_lt_top)
  · intro hf
    set C := (eLpNorm (f.toAEEqFun : ℝ → ℂ) ∞ volume).toReal
    have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
    refine ⟨C + 1, by linarith, fun φ hφ x y ↦ ?_⟩
    have h1 := weightedFormLoc_qrmul_bound_of_mem_Linfty hp hf hφ x y
    have hnn : 0 ≤ Real.sqrt (φ x.1 x.1).re * Real.sqrt (φ y.1 y.1).re :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith

/-- Example 6.5 (`main.tex:972`): for `f ∈ L^∞(ℝ, m)`, `‖f‖^ℳ_b = ‖f‖_∞`. -/
theorem mBoundNorm_PA_LinftyLoc_eq_eLpNorm_top {p : ℝ} (hp : 2 ≤ p) {f : LpLoc p}
    (hf : MemLp (f.toAEEqFun : ℝ → ℂ) ∞ volume) :
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
    mBoundNorm (A₀ := LinftyLocSubmodule p) (PA (A₀ := LinftyLocSubmodule p)) f =
      (eLpNorm (f.toAEEqFun : ℝ → ℂ) ∞ volume).toReal := by
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology (one_le hp)
  dsimp only
  rw [mBoundNorm_def]
  set S : Set ℝ := {γ : ℝ | 0 ≤ γ ∧ ∀ φ ∈ PA (A₀ := LinftyLocSubmodule p),
    ∀ x y : LinftyLocSubmodule p,
      ‖φ (qrmul (A₀ := LinftyLocSubmodule p) f x) y.1‖ ≤
        γ * Real.sqrt (φ x.1 x.1).re * Real.sqrt (φ y.1 y.1).re}
  have hmem : (eLpNorm (f.toAEEqFun : ℝ → ℂ) ∞ volume).toReal ∈ S :=
    ⟨ENNReal.toReal_nonneg, fun φ hφ x y ↦ weightedFormLoc_qrmul_bound_of_mem_Linfty hp hf hφ x y⟩
  have hlb : ∀ γ ∈ S, (eLpNorm (f.toAEEqFun : ℝ → ℂ) ∞ volume).toReal ≤ γ := by
    rintro γ ⟨hγ, hbd⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNorm_top_le_of_mBound_LpLoc hp hγ hbd)).trans_eq (ENNReal.toReal_ofReal hγ)
  exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

/-! ## Conclusion: `(L^p_loc(ℝ, m), L^∞(ℝ, m))` is a Locally Convex Quasi GA\*-Algebra -/

/-- `(wb1)`: `ℳ_loc` is sufficient on `(L^p_loc(ℝ, m), L^∞(ℝ, m))`. -/
theorem isSufficient_PA_LinftyLoc {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
    IsSufficient (A₀ := LinftyLocSubmodule p) (PA (A₀ := LinftyLocSubmodule p)) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology (one_le hp)
  refine ⟨isBalanced_PA (isLocallyConvexQuasiStarAlgebra_LinftyLoc (one_le hp)), fun f hf ↦ ?_⟩
  have hexN : ∃ N : ℕ, lpLocRestrict (isCompact_compactInterval N) f ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hf
    apply LpLoc.ext_ae
    have hN_ae : ∀ N : ℕ, ∀ᵐ x ∂volume, x ∈ compactInterval N → f.toAEEqFun x = 0 := by
      intro N
      refine (ae_restrict_iff' (isCompact_compactInterval N).measurableSet).mp ?_
      filter_upwards [coeFn_lpLocRestrict (isCompact_compactInterval N) f,
        Lp.coeFn_zero ℂ (ENNReal.ofReal p) (volume.restrict (compactInterval N))] with x h1 h2
      rw [← h1, hall N, h2, Pi.zero_apply]
    have hAll : ∀ᵐ x ∂volume, ∀ N : ℕ, x ∈ compactInterval N → f.toAEEqFun x = 0 :=
      ae_all_iff.mpr hN_ae
    filter_upwards [hAll, AEEqFun.coeFn_zero (α := ℝ) (β := ℂ) (μ := volume)] with x hx hz
    rw [LpLoc.toAEEqFun_zero, hz, Pi.zero_apply]
    exact hx (Nat.ceil |x|) (abs_le.mp (Nat.le_ceil |x|))
  rcases hexN with ⟨N, hNne⟩
  let KN := compactInterval N
  have hKN := isCompact_compactInterval N
  let w : ℝ → ℝ := KN.indicator (fun _ ↦ (1 : ℝ))
  have hw_nn : ∀ᵐ x ∂volume, 0 ≤ w x :=
    Filter.Eventually.of_forall fun x ↦ by dsimp only [w]; by_cases h : x ∈ KN <;> simp [h]
  have hw_supp : ∀ᵐ x ∂volume, x ∉ KN → w x = 0 :=
    Filter.Eventually.of_forall fun x hx ↦ Set.indicator_of_notMem hx _
  have hw_mem : MemLp w (lpConjExp p) volume := by
    let _ : IsFiniteMeasure (volume.restrict KN) := isFiniteMeasure_restrict_compact hKN
    rw [memLp_iff, eLpNorm_indicator_eq_eLpNorm_restrict hKN.measurableSet.nullMeasurableSet]
    exact (memLp_const (1 : ℝ)).eLpNorm_lt_top
  refine ⟨weightedFormLoc hp hw_mem ⟨KN, hKN, hw_supp⟩,
    weightedFormLoc_mem_PA_LinftyLoc hp hw_nn hw_mem ⟨KN, hKN, hw_supp⟩, ?_⟩
  have hval : (weightedFormLoc hp hw_mem ⟨KN, hKN, hw_supp⟩ f f).re =
      ∫ x in KN, ‖(lpLocRestrict hKN f) x‖ ^ 2 := by
    rw [weightedFormLoc_eq_weightedForm hp hKN hw_mem hw_supp, weightedForm_self_re]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hKN.measurableSet] with x hx
    dsimp only [w]; rw [Set.indicator_of_mem hx, mul_one]
  rw [hval]
  by_contra hle
  rw [not_lt] at hle
  have hzero : ∫ x in KN, ‖(lpLocRestrict hKN f) x‖ ^ 2 = 0 :=
    le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)
  let _ : IsFiniteMeasure (volume.restrict KN) := isFiniteMeasure_restrict_compact hKN
  have hint : Integrable (fun x ↦ ‖(lpLocRestrict hKN f) x‖ ^ 2) (volume.restrict KN) := by
    simpa [mul_one, sq] using
      (integrable_mul_star_mul_weight hp (memLp_const (1 : ℝ)) (lpLocRestrict hKN f)
        (lpLocRestrict hKN f)).norm
  have hae0 : (fun x ↦ ‖(lpLocRestrict hKN f) x‖ ^ 2) =ᵐ[volume.restrict KN] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hzero
  apply hNne
  apply Lp.ext
  filter_upwards [hae0, Lp.coeFn_zero ℂ (ENNReal.ofReal p) (volume.restrict KN)] with x hx hz
  rw [hz, Pi.zero_apply]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- `(wb3)`: Condition `(C)` holds for `ℳ_loc` on `(L^p_loc(ℝ, m), L^∞(ℝ, m))`. -/
theorem conditionC_PA_LinftyLoc {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
    ConditionC (A₀ := LinftyLocSubmodule p) (PA (A₀ := LinftyLocSubmodule p)) := by
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology (one_le hp)
  dsimp only
  intro a ha b hb
  rw [bdds_PA_LinftyLoc_eq hp] at ha hb
  have hb_inf := mem_LinftyLocSubmodule_iff.mp hb
  let c := lpLocMul a hb_inf
  have hweak : IsWeakMul (A₀ := LinftyLocSubmodule p) (PA (A₀ := LinftyLocSubmodule p)) a b c := by
    intro φ hφ x y
    rcases (mem_PA_LinftyLoc_iff hp).mp hφ with ⟨_, w, _, _, _, _, _, hform⟩
    rw [qrmul_LinftyLoc_eq, qrmul_LinftyLoc_eq, qrmul_LinftyLoc_eq, hform, hform]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lpLocMul b (mem_LinftyLocSubmodule_iff.mp x.2),
      coeFn_lpLocMul (star a) (mem_LinftyLocSubmodule_iff.mp y.2),
      AEEqFun.coeFn_star a.toAEEqFun,
      coeFn_lpLocMul c (mem_LinftyLocSubmodule_iff.mp x.2), coeFn_lpLocMul a hb_inf]
      with t h1 h2 h3 h4 h5
    rw [h1, h2, LpLoc.toAEEqFun_star, h3, Pi.star_apply, h4, h5, star_mul, star_star]
    ring
  exact ⟨c, hweak, fun c' hc' ↦ isWeakMul_unique (isSufficient_PA_LinftyLoc hp) hc' hweak⟩

/-- The natural topology `τ_p` on `L^p_loc(ℝ, m)` is the projective (initial) limit of the Banach
topologies of `L^p(K, m)` along the restriction maps `f ↦ f|_K` (`main.tex:970`, Erratum 4). -/
theorem lpLocTopology_eq_iInf_induced {p : ℝ} (hp : 1 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
    lpLocTopology hp =
      ⨅ K : {S : Set ℝ // IsCompact S},
        TopologicalSpace.induced (lpLocRestrict (p := p) K.2) inferInstance := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
  apply le_antisymm
  · refine le_iInf fun K ↦ ?_
    rw [← continuous_iff_le_induced]
    exact continuous_lpLocRestrict K.2 hp
  · intro U hU
    have hU' : ∀ f ∈ U, U ∈ @nhds (LpLoc p) (lpLocTopology hp) f :=
      (@isOpen_iff_mem_nhds (LpLoc p) (lpLocTopology hp) U).mp hU
    have hbasis (f₀ : LpLoc p) :=
      let _ : TopologicalSpace (LpLoc p) := lpLocTopology hp
      (withSeminorms_lpLocTopology hp).hasBasis_ball (x := f₀)
    let tProj : TopologicalSpace (LpLoc p) :=
      ⨅ K : {S : Set ℝ // IsCompact S},
        TopologicalSpace.induced (lpLocRestrict (p := p) K.2) inferInstance
    rw [isOpen_iff_mem_nhds]
    intro f₀ hf₀
    let _ : TopologicalSpace (LpLoc p) := tProj
    rcases (hbasis f₀).mem_iff.mp (hU' f₀ hf₀) with
      ⟨⟨s, r⟩, hr, hsub⟩
    let V : Set (LpLoc p) :=
      ⋂ K ∈ s, (lpLocRestrict (p := p) K.2) ⁻¹' Metric.ball (lpLocRestrict (p := p) K.2 f₀) r
    have hV_open : IsOpen V :=
      isOpen_biInter_finset fun K _ ↦
        Metric.isOpen_ball.preimage (continuous_iff_le_induced.mpr (iInf_le _ K))
    have hf₀V : f₀ ∈ V :=
      Set.mem_iInter₂.mpr fun K _ ↦ Metric.mem_ball_self hr
    refine Filter.mem_of_superset (hV_open.mem_nhds hf₀V) fun f hf ↦ hsub ?_
    rw [Seminorm.mem_ball]
    refine Seminorm.finset_sup_apply_lt hr fun K hKs ↦ ?_
    have hK := Set.mem_iInter₂.mp hf K hKs
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, ← lpLocRestrict_sub] at hK
    simpa [lpLocSeminorms_apply, lpLocSeminorm_apply] using hK

/-- Erratum witness for Example 6.5 (`main.tex:970`, `arXiv:2304.05725`): the projective-limit
topology `τ_p` (`lpLocTopology_eq_iInf_induced`) differs from the inductive-limit (coinduced)
topology from `L^p(K, m)`: `{lpLocOne p}` is open in the inductive-limit topology, yet
`((1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • lpLocOne p → lpLocOne p` in `τ_p`. -/
theorem erratum_ex_6_5_inductive_limit_counterexample {p : ℝ} (hp : 1 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
    (⨆ K : {S : Set ℝ // IsCompact S},
      TopologicalSpace.coinduced (lpLocExtend (p := p) K.2) inferInstance) ≠
    lpLocTopology hp := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
  dsimp only
  intro heq
  have hopen_ind :
      @IsOpen (LpLoc p)
        (⨆ K : {S : Set ℝ // IsCompact S},
          TopologicalSpace.coinduced (lpLocExtend (p := p) K.2) inferInstance)
        ({lpLocOne p} : Set (LpLoc p)) := by
    rw [isOpen_iSup_iff]
    intro K
    rw [isOpen_coinduced]
    have hempty : (lpLocExtend (p := p) K.2) ⁻¹' {lpLocOne p} = ∅ := by
      ext f
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hf
      obtain ⟨N, hKN⟩ := exists_subset_compactInterval K.2
      have hae : ∀ᵐ x ∂volume, K.1.indicator (f : ℝ → ℂ) x = (1 : ℂ) := by
        filter_upwards [coeFn_lpLocExtend K.2 f, coeFn_lpLocOne p] with x h1 h2
        rw [← h1, hf, h2]
      have hae_sub : ∀ᵐ x ∂volume.restrict (Set.Ioo (N : ℝ) ((N : ℝ) + 1)),
          (0 : ℂ) = 1 := by
        filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioo]
          with x hx hxIoo
        have hxK : x ∉ K.1 := fun hxK ↦ by linarith [(hKN hxK).2, hxIoo.1]
        rwa [Set.indicator_of_notMem hxK] at hx
      have hvol0 : volume (Set.Ioo (N : ℝ) ((N : ℝ) + 1)) = 0 := by
        simpa [Measure.restrict_apply MeasurableSet.univ, one_ne_zero] using ae_iff.mp hae_sub
      rw [Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one] at hvol0
      exact one_ne_zero hvol0
    rw [hempty]
    exact isOpen_empty
  have hopen_tau : @IsOpen (LpLoc p) (lpLocTopology hp) {lpLocOne p} := heq ▸ hopen_ind
  let _ := lpLocTopology hp
  have _ : ContinuousSMul ℂ (LpLoc p) := continuousSMul_lpLoc hp
  let c : ℕ → ℂ := fun n ↦ ((1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
  have hscal : Filter.Tendsto c Filter.atTop (𝓝 (1 : ℂ)) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    have hre : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n + 1 : ℕ) : ℝ)⁻¹)
        Filter.atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    change Filter.Tendsto (fun n : ℕ ↦ ((1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))
      Filter.atTop (𝓝 ((1 : ℝ) : ℂ))
    exact (Complex.continuous_ofReal.tendsto 1).comp hre
  have htend : Filter.Tendsto (fun n : ℕ ↦ c n • lpLocOne p) Filter.atTop (𝓝 (lpLocOne p)) := by
    simpa [one_smul] using hscal.smul (tendsto_const_nhds (x := lpLocOne p))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend (hopen_tau.mem_nhds rfl))
  have hn : c N • lpLocOne p = lpLocOne p := hN N le_rfl
  have hae : ∀ᵐ (_ : ℝ) ∂(volume : Measure ℝ), c N = 1 := by
    filter_upwards [AEEqFun.coeFn_smul (c N) (lpLocOne p).toAEEqFun, coeFn_lpLocOne p]
      with x hsm h1
    have hEq : (c N • (lpLocOne p).toAEEqFun) x = (lpLocOne p).toAEEqFun x := by
      rw [← LpLoc.toAEEqFun_smul, hn]
    rw [hEq, h1, Pi.smul_apply, smul_eq_mul, h1, mul_one] at hsm
    exact hsm.symm
  have hne : c N ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    rw [Complex.ofReal_re, Complex.one_re] at hr
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  simp [ae_iff, hne] at hae

/-- Example 6.5 (`main.tex:972`): `ℳ_loc` is strongly well-behaved. -/
theorem isStronglyWellBehaved_PA_LinftyLoc {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
    IsStronglyWellBehaved (A₀ := LinftyLocSubmodule p) (PA (A₀ := LinftyLocSubmodule p)) := by
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology (one_le hp)
  refine
    { sufficient := isSufficient_PA_LinftyLoc hp
      subalgebra_mBounded := fun x ↦ by
        have hx : x.1 ∈ bdds (A₀ := LinftyLocSubmodule p) (PA (A₀ := LinftyLocSubmodule p)) := by
          rw [bdds_PA_LinftyLoc_eq hp]; exact x.2
        exact mem_bdds_iff.mp hx
      conditionC := conditionC_PA_LinftyLoc hp
      complete := by
        rw [tauFormStarUniformSpace_eq_lpLocUniformSpace hp]
        exact completeSpace_lpLoc (one_le hp) }

/-- Example 6.5 (`main.tex:973`): `(L^p_loc(ℝ, m), L^∞(ℝ, m))` is a locally convex quasi
GA\*-algebra with respect to `ℳ = 𝒫_{L^∞(ℝ, m)}(L^p_loc(ℝ, m))`. -/
theorem isLocallyConvexQuasiGAStarAlgebra_LpLoc {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
    @IsLocallyConvexQuasiGAStarAlgebra (LpLoc p) _ _ _ _ (LinftyLocSubmodule p) _
      (lpLocTopology (by linarith : (1 : ℝ) ≤ p)) := by
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology (one_le hp)
  exact
    { locallyConvex := isLocallyConvexQuasiStarAlgebra_LinftyLoc (one_le hp)
      exists_wellBehaved := ⟨PA (A₀ := LinftyLocSubmodule p), isStronglyWellBehaved_PA_LinftyLoc hp,
        (tauFormStarTopology_eq_lpLocTopology hp).symm⟩ }

/-- Example 6.5 (`main.tex:972-973`): multiplication in the C\*-algebra `A^ℳ_b` of
`thm_6_6_c_cstarAlgebra` for `(L^p_loc(ℝ, m), L^∞(ℝ, m))` coincides with pointwise `L^∞(ℝ, m)`
multiplication. -/
theorem thm_6_6_c_LinftyLoc_mul_eq {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
    let _ := thm_6_6_c_cstarAlgebra (isStronglyWellBehaved_PA_LinftyLoc hp)
    ∀ a b : BoundedElem (A₀ := LinftyLocSubmodule p) (PA (A₀ := LinftyLocSubmodule p)),
      (a * b).val.1 =
        lpLocMul a.val.1
          (mem_LinftyLocSubmodule_iff.mp
            ((bdds_PA_LinftyLoc_eq hp).subset (mem_bddsSubmodule_iff.mp b.val.2))) := by
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology (one_le hp)
  let hWB := isStronglyWellBehaved_PA_LinftyLoc hp
  let _ := thm_6_6_c_cstarAlgebra hWB
  dsimp only
  intro a b
  have ha_mem : a.val.1 ∈ LinftyLocSubmodule p :=
    (bdds_PA_LinftyLoc_eq hp).subset (mem_bddsSubmodule_iff.mp a.val.2)
  have hb_mem : b.val.1 ∈ LinftyLocSubmodule p :=
    (bdds_PA_LinftyLoc_eq hp).subset (mem_bddsSubmodule_iff.mp b.val.2)
  have hb_inf : MemLp (b.val.1.toAEEqFun : ℝ → ℂ) ∞ volume := mem_LinftyLocSubmodule_iff.mp hb_mem
  let a₀ : LinftyLocSubmodule p := ⟨a.val.1, ha_mem⟩
  let b₀ : LinftyLocSubmodule p := ⟨b.val.1, hb_mem⟩
  have hweak : IsWeakMul (A₀ := LinftyLocSubmodule p) (PA (A₀ := LinftyLocSubmodule p))
      a.val.1 b.val.1 (lpLocMul a.val.1 hb_inf) := by
    have h1 := isWeakMul_qlmul (A₀ := LinftyLocSubmodule p)
      (M := PA (A₀ := LinftyLocSubmodule p)) (fun _ h ↦ h.1) a₀ b.val.1
    have hq : qlmul a₀ b.val.1 = lpLocMul a.val.1 hb_inf := by
      rw [qlmul_LinftyLoc_eq]
      have hcomm := qlmul_coe_eq_qrmul a₀ b₀
      rwa [qlmul_LinftyLoc_eq, qrmul_LinftyLoc_eq] at hcomm
    rwa [hq] at h1
  have hW := isWeakMul_bddsWeakMul hWB.sufficient.1.1 hWB.conditionC a.val b.val
  rw [congrArg Subtype.val (thm_6_6_c_mul hWB a b)]
  exact isWeakMul_unique hWB.sufficient hW hweak

/-- Example 6.5 (`main.tex:972-973`): involution in the C\*-algebra `A^ℳ_b` of
`thm_6_6_c_cstarAlgebra` for `(L^p_loc(ℝ, m), L^∞(ℝ, m))` is pointwise complex conjugation. -/
theorem thm_6_6_c_LinftyLoc_star_eq {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
    let _ := thm_6_6_c_cstarAlgebra (isStronglyWellBehaved_PA_LinftyLoc hp)
    ∀ a : BoundedElem (A₀ := LinftyLocSubmodule p) (PA (A₀ := LinftyLocSubmodule p)),
      (star a).val.1 = star a.val.1 := by
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology (one_le hp)
  let hWB := isStronglyWellBehaved_PA_LinftyLoc hp
  let _ := thm_6_6_c_cstarAlgebra hWB
  dsimp only
  intro a
  exact (congrArg Subtype.val (thm_6_6_c_star hWB a)).trans (coe_bddsStar _ a.val)

/-- Example 6.5 (`main.tex:972-973`): unit in the C\*-algebra `A^ℳ_b` of
`thm_6_6_c_cstarAlgebra` for `(L^p_loc(ℝ, m), L^∞(ℝ, m))` is the constant function `1`. -/
theorem thm_6_6_c_LinftyLoc_one_eq {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
    let _ := thm_6_6_c_cstarAlgebra (isStronglyWellBehaved_PA_LinftyLoc hp)
    (1 : BoundedElem (A₀ := LinftyLocSubmodule p) (PA (A₀ := LinftyLocSubmodule p))).val.1 =
      lpLocOne p := by
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology (one_le hp)
  let hWB := isStronglyWellBehaved_PA_LinftyLoc hp
  let _ := thm_6_6_c_cstarAlgebra hWB
  dsimp only
  rw [congrArg Subtype.val (thm_6_6_c_one hWB), coe_bddsOne]
  let e : LinftyLocSubmodule p := qunit (LpLoc p) (LinftyLocSubmodule p)
  have hmul : lpLocMul (lpLocOne p) (mem_LinftyLocSubmodule_iff.mp e.2) = e.1 := by
    apply LpLoc.ext_ae
    filter_upwards [coeFn_lpLocMul (lpLocOne p) (mem_LinftyLocSubmodule_iff.mp e.2),
      coeFn_lpLocOne p] with x h1 h2
    rw [h1, h2, one_mul]
  change e.1 = lpLocOne p
  rw [← hmul, ← qrmul_LinftyLoc_eq p (lpLocOne p) e, qrmul_qunit]

/-- Example 6.5 (`main.tex:972-973`): norm in the C\*-algebra `A^ℳ_b` of
`thm_6_6_c_cstarAlgebra` for `(L^p_loc(ℝ, m), L^∞(ℝ, m))` coincides with `‖·‖_∞`. -/
theorem thm_6_6_c_LinftyLoc_norm_eq {p : ℝ} (hp : 2 ≤ p) :
    let _ := unitalQuasiStarAlgebra_LinftyLoc p
    let _ := lpLocTopology (by linarith : (1 : ℝ) ≤ p)
    let _ := thm_6_6_c_cstarAlgebra (isStronglyWellBehaved_PA_LinftyLoc hp)
    ∀ a : BoundedElem (A₀ := LinftyLocSubmodule p) (PA (A₀ := LinftyLocSubmodule p)),
      ‖a‖ = (eLpNorm (a.val.1.toAEEqFun : ℝ → ℂ) ∞ volume).toReal := by
  let _ := unitalQuasiStarAlgebra_LinftyLoc p
  let _ := lpLocTopology (one_le hp)
  let hWB := isStronglyWellBehaved_PA_LinftyLoc hp
  let _ := thm_6_6_c_cstarAlgebra hWB
  dsimp only
  intro a
  rw [thm_6_6_c_norm hWB a, bddsNorm_coe]
  exact mBoundNorm_PA_LinftyLoc_eq_eLpNorm_top hp
    (mem_LinftyLocSubmodule_iff.mp
      ((bdds_PA_LinftyLoc_eq hp).subset (mem_bddsSubmodule_iff.mp a.val.2)))

end Papers.arxiv_2304_05725

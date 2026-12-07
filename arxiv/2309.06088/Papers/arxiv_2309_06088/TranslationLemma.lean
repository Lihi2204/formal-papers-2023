module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Szilárd Gy. Révész, "Kahane's upper density and syndetic sets in LCA groups",
arXiv:2309.06088 (v2), https://arxiv.org/abs/2309.06088v2. Original paper copyright (c) 2023
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Group.Measure
public import Papers.arxiv_2309_06088.Defs

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Translate Lower-Bound Lemma on Locally Compact Abelian Groups

This module formalizes the translate lower-bound lemma (`Lemma 1`, `l:translationlemma`,
Section 5 of Szilárd Gy. Révész, "Kahane's upper density and syndetic sets in LCA groups",
`arXiv:2309.06088v2`): for every locally compact Abelian Hausdorff group $G$, every Borel
measurable subset $W \subseteq G$ with compact closure $\overline{W}$, every nonnegative uniformly
locally bounded Borel measure $\nu$ on $G$, and every $\gamma < \overline{D}(\nu)$, there exists
$x \in G$ such that $\nu(x +ᵥ W) \ge \gamma \mu(W)$.

## Main declarations

- `Papers.arxiv_2309_06088.IsUniformlyLocallyBounded`
- `Papers.arxiv_2309_06088.exists_vadd_measure_ge_of_lt_auud`
-/

public section

namespace Papers.arxiv_2309_06088

open Filter Set MeasureTheory
open scoped ENNReal NNReal Pointwise Topology

/-! ### Translate Lower-Bound Lemma (`Lemma 1`, `l:translationlemma`) -/

section TranslationLemma

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]

/-- A Borel measure $\nu$ on a topological additive group $G$ is uniformly locally bounded if for
every compact set $K \subseteq G$ there exists a finite constant $C \in \mathbb{R}_{\ge 0}$ such
that $\nu(x +ᵥ K) \le C$ for all $x \in G$. -/
@[expose] def IsUniformlyLocallyBounded (ν : Measure G) : Prop :=
  ∀ K : Set G, IsCompact K → ∃ C : ℝ≥0, ∀ x : G, ν (x +ᵥ K) ≤ C

/-- Definitional unfolding of `IsUniformlyLocallyBounded`. -/
lemma isUniformlyLocallyBounded_def (ν : Measure G) :
    IsUniformlyLocallyBounded ν =
      (∀ K : Set G, IsCompact K → ∃ C : ℝ≥0, ∀ x : G, ν (x +ᵥ K) ≤ C) :=
  rfl

/-- Characterization of `IsUniformlyLocallyBounded`. -/
@[simp, grind =]
lemma isUniformlyLocallyBounded_iff {ν : Measure G} :
    IsUniformlyLocallyBounded ν ↔
      ∀ K : Set G, IsCompact K → ∃ C : ℝ≥0, ∀ x : G, ν (x +ᵥ K) ≤ C :=
  Iff.rfl

/-- **Translate lower-bound lemma** (`Lemma 1`, `l:translationlemma`): let $W \subseteq G$ be a
Borel measurable subset of a locally compact Abelian Hausdorff group $G$ with compact closure
$\overline{W}$, and let $\nu$ be a nonnegative uniformly locally bounded Borel measure on $G$. If
$\gamma < \overline{D}(\nu)$, then there exists $x \in G$ such that
$\nu(x +ᵥ W) \ge \gamma \mu(W)$. -/
theorem exists_vadd_measure_ge_of_lt_auud [IsTopologicalAddGroup G] [LocallyCompactSpace G]
    [T2Space G] [BorelSpace G] {μ ν : Measure G} [μ.IsAddHaarMeasure]
    (hν : IsUniformlyLocallyBounded ν) {W : Set G} (hWm : MeasurableSet W)
    (hWc : IsCompact (closure W)) {γ : ℝ≥0∞} (hγ : γ < auud μ ν) :
    ∃ x : G, γ * μ W ≤ ν (x +ᵥ W) := by
  by_cases hγ0 : γ = 0
  · exact ⟨0, by simp [hγ0]⟩
  by_cases hμW0 : μ W = 0
  · exact ⟨0, by simp [hμW0]⟩
  have hWne : W.Nonempty := by
    by_contra hWempty
    rw [not_nonempty_iff_eq_empty] at hWempty
    exact hμW0 (hWempty ▸ measure_empty)
  have hγ_lt_top : γ < ⊤ := hγ.trans_le le_top
  have hμW_lt_top : μ W < ⊤ := (measure_mono subset_closure).trans_lt hWc.measure_lt_top
  have hν_fin : IsFiniteMeasureOnCompacts ν :=
    ⟨fun K hK ↦ by
      obtain ⟨C, hC⟩ := hν K hK
      simpa using (hC 0).trans_lt ENNReal.coe_lt_top⟩
  by_contra hall
  push Not at hall
  obtain ⟨K', hK'_comp, hK'_nhds⟩ := exists_compact_mem_nhds (0 : G)
  let K₀ : Set G := K' ∩ (-K')
  have hK₀_comp : IsCompact K₀ := hK'_comp.inter hK'_comp.neg
  have hK'_neg_nhds : -K' ∈ 𝓝 (0 : G) :=
    continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hK'_nhds)
  have hK₀_nhds : K₀ ∈ 𝓝 (0 : G) := Filter.inter_mem hK'_nhds hK'_neg_nhds
  have h0K₀ : (0 : G) ∈ K₀ := mem_of_mem_nhds hK₀_nhds
  have hK₀_symm : -K₀ = K₀ := by
    ext x
    simp [K₀, and_comm]
  let C : Set G := -closure W + K₀
  have hC_comp : IsCompact C := hWc.neg.add hK₀_comp
  have hC_ne : C.Nonempty := hWne.closure.neg.add ⟨0, h0K₀⟩
  have hle_auud : auud μ ν ≤ γ := by
    refine auud_le_of_isCompact_nonempty hC_comp hC_ne fun V hV ↦ ?_
    let U : Set G := C + V
    have hU_pre : IsPrecompactOpen U := hV.add_isCompact_left hC_comp hC_ne
    have hU_pos : 0 < μ U := hU_pre.measure_pos
    have hU_lt_top : μ U < ⊤ := hU_pre.measure_lt_top
    have hνV_lt_top : ν V < ⊤ :=
      (measure_mono subset_closure).trans_lt hV.isCompact_closure.measure_lt_top
    have hsub_bound : ∀ {K : Set G} (f : G → ℝ),
        Continuous f → HasCompactSupport f → K = f ⁻¹' {1} → K ⊆ W →
        ν V * μ K ≤ γ * μ W * μ U := by
      intro K f hf_cont hf_supp hK_eq hKW
      have hK_comp : IsCompact K :=
        hK_eq ▸ hf_supp.isCompact_preimage hf_cont isClosed_singleton (by simp)
      have hK_lt_top : μ K < ⊤ := hK_comp.measure_lt_top
      obtain ⟨gV, hgV_one, -, hgV_supp, hgV_Icc⟩ :=
        exists_continuous_one_zero_of_isCompact hV.isCompact_closure isClosed_empty
          (disjoint_empty _)
      have hsubU : closure V - closure W ⊆ U := by
        rintro _ ⟨v', hv', w, hw, rfl⟩
        have hnhds : (fun y : G ↦ y - v') ⁻¹' K₀ ∈ 𝓝 v' :=
          (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
            (by simpa using hK₀_nhds)
        obtain ⟨v, hv_mem, hvV⟩ := mem_closure_iff_nhds.mp hv' _ hnhds
        have hv'_sub : v' - v ∈ K₀ := by
          have : -(v - v') ∈ -K₀ := Set.neg_mem_neg.mpr hv_mem
          simpa [hK₀_symm, neg_sub] using this
        refine ⟨-w + (v' - v), ⟨-w, Set.neg_mem_neg.mpr hw, v' - v, hv'_sub, rfl⟩,
          v, hvV, ?_⟩
        abel_nf
      have hcomp_VW : IsCompact (closure V - closure W) := by
        rw [sub_eq_add_neg]
        exact hV.isCompact_closure.add hWc.neg
      obtain ⟨gU, hgU_one, hgU_zero, hgU_supp, hgU_Icc⟩ :=
        exists_continuous_one_zero_of_isCompact hcomp_VW hU_pre.isOpen.isClosed_compl
          (disjoint_compl_right_iff_subset.mpr hsubU)
      obtain ⟨u, -, u_mem, u_lim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ) < 1)
      let v : ℕ → ℝ → ℝ := fun n r ↦ (thickenedIndicator (u_mem n).1 ({1} : Set ℝ) r : ℝ)
      have hv_cont : ∀ n, Continuous (v n) := fun n ↦
        NNReal.continuous_coe.comp (BoundedContinuousFunction.continuous _)
      have hv_nonneg : ∀ n r, 0 ≤ v n r := fun _ _ ↦ NNReal.coe_nonneg _
      have hv_le_one : ∀ n r, v n r ≤ 1 := fun n r ↦ by
        exact_mod_cast thickenedIndicator_le_one (u_mem n).1 ({1} : Set ℝ) r
      have hv_ind_le : ∀ n z, K.indicator (fun _ ↦ (1 : ℝ)) z ≤ v n (f z) := by
        intro n z
        by_cases hz : z ∈ K
        · have hfz : f z = 1 := by simpa [hK_eq] using hz
          have h1 : v n 1 = 1 := by
            have h := thickenedIndicator_one_of_mem_closure (u_mem n).1 ({1} : Set ℝ)
              (subset_closure (by simp : (1 : ℝ) ∈ ({1} : Set ℝ)))
            exact congrArg ((↑) : ℝ≥0 → ℝ) h
          simp [hz, hfz, h1]
        · simp [hz, hv_nonneg]
      have hv_tendsto : ∀ z, Tendsto (fun n ↦ v n (f z)) atTop
          (𝓝 (K.indicator (fun _ ↦ (1 : ℝ)) z)) := by
        intro z
        have T := tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure
          (fun n ↦ (u_mem n).1) u_lim ({1} : Set ℝ)) (f z)
        simp only [closure_singleton] at T
        have T' : Tendsto (fun n ↦ v n (f z)) atTop
            (𝓝 ((Set.indicator ({1} : Set ℝ) (fun _ ↦ (1 : ℝ≥0)) (f z) : ℝ≥0) : ℝ)) :=
          NNReal.tendsto_coe.2 T
        convert T' using 1
        by_cases hz : z ∈ K
        · have hfz : f z = 1 := by simpa [hK_eq] using hz
          simp [hz, hfz]
        · have hfz : f z ≠ 1 := by simpa [hK_eq] using hz
          simp [hz, hfz]
      let F : ℕ → G → G → ℝ := fun n x y ↦ gU x * (gV y * v n (f (y - x)))
      have hF_swap : ∀ n, ∫ x, ∫ y, F n x y ∂ν ∂μ = ∫ y, ∫ x, F n x y ∂μ ∂ν := by
        intro n
        refine integral_integral_swap_of_hasCompactSupport ?_ ?_
        · exact (gU.continuous.comp continuous_fst).mul
            ((gV.continuous.comp continuous_snd).mul
              ((hv_cont n).comp (hf_cont.comp (continuous_snd.sub continuous_fst))))
        · refine HasCompactSupport.intro' (hgU_supp.prod hgV_supp)
            ((isClosed_tsupport gU).prod (isClosed_tsupport gV)) ?_
          rintro ⟨x, y⟩ hxy
          by_cases hx : x ∈ tsupport gU
          · have hy : y ∉ tsupport gV := fun hy' ↦ hxy ⟨hx, hy'⟩
            simp [F, image_eq_zero_of_notMem_tsupport hy]
          · simp [F, image_eq_zero_of_notMem_tsupport hx]
      have hrhs_ge : ∀ n, ν.real V * μ.real K ≤ ∫ y, ∫ x, F n x y ∂μ ∂ν := by
        intro n
        have hinner_ge : ∀ y ∈ V, μ.real K ≤ ∫ x, gU x * v n (f (y - x)) ∂μ := by
          intro y hyV
          have hfn_cont : Continuous (fun x : G ↦ gU x * v n (f (y - x))) :=
            gU.continuous.mul ((hv_cont n).comp (hf_cont.comp (continuous_const.sub continuous_id)))
          have hfn_supp : HasCompactSupport (fun x : G ↦ gU x * v n (f (y - x))) :=
            hgU_supp.mul_right
          have hfn_int : Integrable (fun x : G ↦ gU x * v n (f (y - x))) μ :=
            hfn_cont.integrable_of_hasCompactSupport hfn_supp
          have hset_meas : MeasurableSet (y +ᵥ (-K)) :=
            (hK_comp.neg.vadd y).isClosed.measurableSet
          have hset_eq : ∫ x in y +ᵥ (-K), gU x * v n (f (y - x)) ∂μ = μ.real K := by
            have hcongr : EqOn (fun x : G ↦ gU x * v n (f (y - x))) (fun _ ↦ (1 : ℝ))
                (y +ᵥ (-K)) := by
              rintro x ⟨z, hz, rfl⟩
              have hk : -z ∈ K := Set.mem_neg.mp hz
              have hx_mem : y +ᵥ z ∈ closure V - closure W := by
                refine ⟨y, subset_closure hyV, -z, subset_closure (hKW hk), ?_⟩
                simp [vadd_eq_add, sub_eq_add_neg]
              have hx1 : gU (y +ᵥ z) = 1 := hgU_one hx_mem
              have hsub_mem : y - (y +ᵥ z) ∈ K := by
                simpa [vadd_eq_add] using hk
              have hx2 : v n (f (y - (y +ᵥ z))) = 1 :=
                le_antisymm (hv_le_one n _)
                  (by have h := hv_ind_le n (y - (y +ᵥ z)); rwa [indicator_of_mem hsub_mem] at h)
              dsimp only
              rw [hx1, hx2, mul_one]
            rw [setIntegral_congr_fun hset_meas hcongr, setIntegral_const, smul_eq_mul, mul_one]
            simp only [Measure.real, measure_vadd]
            have hμ_neg : μ (-K) = μ K := by
              let μ₀ : Measure G := Measure.addHaar
              let c : ℝ≥0 := Measure.addHaarScalarFactor μ μ₀
              have hK_cl : IsCompact (closure K) := by
                rw [hK_comp.isClosed.closure_eq]
                exact hK_comp
              have hnegK_cl : IsCompact (closure (-K)) := by
                rw [hK_comp.neg.isClosed.closure_eq]
                exact hK_comp.neg
              rw [show μ (-K) = c • μ₀ (-K) from
                  Measure.measure_isAddInvariant_eq_smul_of_isCompact_closure μ μ₀ hnegK_cl,
                show μ K = c • μ₀ K from
                  Measure.measure_isAddInvariant_eq_smul_of_isCompact_closure μ μ₀ hK_cl,
                μ₀.measure_neg]
            rw [hμ_neg]
          calc
            μ.real K = ∫ x in y +ᵥ (-K), gU x * v n (f (y - x)) ∂μ := hset_eq.symm
            _ ≤ ∫ x, gU x * v n (f (y - x)) ∂μ :=
              setIntegral_le_integral hfn_int
                (Eventually.of_forall fun x ↦ mul_nonneg (hgU_Icc x).1 (hv_nonneg n _))
        have houter_cont : Continuous (fun y : G ↦ gV y * ∫ x, gU x * v n (f (y - x)) ∂μ) := by
          have hcont_int : Continuous (fun y : G ↦ ∫ x, gU x * v n (f (y - x)) ∂μ) := by
            rw [continuousOn_univ.symm]
            refine continuousOn_integral_of_compact_support hgU_supp ?_ ?_
            · exact ((gU.continuous.comp continuous_snd).mul
                ((hv_cont n).comp (hf_cont.comp
                  (continuous_fst.sub continuous_snd)))).continuousOn
            · intro y x _ hx
              contrapose! hx
              exact subset_tsupport _ (left_ne_zero_of_mul hx)
          exact gV.continuous.mul hcont_int
        have houter_int : Integrable (fun y : G ↦ gV y * ∫ x, gU x * v n (f (y - x)) ∂μ) ν :=
          houter_cont.integrable_of_hasCompactSupport hgV_supp.mul_right
        have houter_nonneg : ∀ y : G, 0 ≤ gV y * ∫ x, gU x * v n (f (y - x)) ∂μ := fun y ↦
          mul_nonneg (hgV_Icc y).1
            (integral_nonneg fun x ↦ mul_nonneg (hgU_Icc x).1 (hv_nonneg n _))
        have hconst_int : IntegrableOn (fun _ : G ↦ μ.real K) V ν :=
          integrableOn_const (hs := hνV_lt_top.ne) (C := μ.real K)
        have hset_le : ν.real V * μ.real K ≤
            ∫ y in V, gV y * ∫ x, gU x * v n (f (y - x)) ∂μ ∂ν := by
          have heq : ν.real V * μ.real K = ∫ _ in V, μ.real K ∂ν := by
            rw [setIntegral_const, smul_eq_mul]
          rw [heq]
          refine setIntegral_mono_on hconst_int houter_int.integrableOn hV.measurableSet ?_
          intro y hyV
          have hgVy : gV y = 1 := hgV_one (subset_closure hyV)
          rw [hgVy, one_mul]
          exact hinner_ge y hyV
        calc
          ν.real V * μ.real K ≤ ∫ y in V, gV y * ∫ x, gU x * v n (f (y - x)) ∂μ ∂ν := hset_le
          _ ≤ ∫ y, gV y * ∫ x, gU x * v n (f (y - x)) ∂μ ∂ν :=
            setIntegral_le_integral houter_int (Eventually.of_forall houter_nonneg)
          _ = ∫ y, ∫ x, F n x y ∂μ ∂ν := by
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            simp only [F]
            rw [← integral_const_mul]
            congr 1 with x
            ring
      have htsuppV_int : Integrable ((tsupport gV).indicator (fun _ ↦ (1 : ℝ))) ν :=
        IntegrableOn.integrable_indicator
          (by simpa using (hgV_supp.measure_lt_top (μ := ν)))
          (isClosed_tsupport gV).measurableSet
      have htsuppV_val : ∫ y, (tsupport gV).indicator (fun _ ↦ (1 : ℝ)) y ∂ν =
          ν.real (tsupport gV) := by
        rw [integral_indicator (isClosed_tsupport gV).measurableSet,
          setIntegral_const, smul_eq_mul, mul_one]
      have hmul_tsuppV : ∀ {φ : G → ℝ}, (∀ y, |φ y| ≤ 1) →
          ∀ y, ‖gV y * φ y‖ ≤ (tsupport gV).indicator (fun _ ↦ (1 : ℝ)) y := by
        intro φ hφ y
        by_cases hy : y ∈ tsupport gV
        · simp only [hy, indicator_of_mem, Real.norm_eq_abs, abs_mul]
          have h1 : |gV y| ≤ 1 := abs_le.mpr ⟨by linarith [(hgV_Icc y).1], (hgV_Icc y).2⟩
          exact (mul_le_mul h1 (hφ y) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        · simp [hy, image_eq_zero_of_notMem_tsupport hy]
      have h_in_int : ∀ x : G,
          Integrable (fun y ↦ gV y * K.indicator (fun _ ↦ (1 : ℝ)) (y - x)) ν := by
        intro x
        have hmeas : AEStronglyMeasurable
            (fun y ↦ gV y * K.indicator (fun _ ↦ (1 : ℝ)) (y - x)) ν :=
          aestronglyMeasurable_of_tendsto_ae atTop
            (fun n ↦ (gV.continuous.mul
              ((hv_cont n).comp (hf_cont.comp
                (continuous_id.sub continuous_const)))).aestronglyMeasurable)
            (Eventually.of_forall fun y ↦ tendsto_const_nhds.mul (hv_tendsto (y - x)))
        refine htsuppV_int.mono' hmeas (Eventually.of_forall (hmul_tsuppV fun y ↦ ?_))
        by_cases hyx : y - x ∈ K <;> simp [hyx]
      let L_in : G → ℝ := fun x ↦ ∫ y, gV y * K.indicator (fun _ ↦ (1 : ℝ)) (y - x) ∂ν
      have hlhs_inner_tendsto : ∀ x : G,
          Tendsto (fun n ↦ ∫ y, gV y * v n (f (y - x)) ∂ν) atTop (𝓝 (L_in x)) := by
        intro x
        refine tendsto_integral_of_dominated_convergence
          (bound := (tsupport gV).indicator (fun _ ↦ (1 : ℝ))) ?_ htsuppV_int ?_ ?_
        · intro n
          exact (gV.continuous.mul ((hv_cont n).comp
            (hf_cont.comp (continuous_id.sub continuous_const)))).aestronglyMeasurable
        · refine fun n ↦ Eventually.of_forall (hmul_tsuppV fun y ↦ ?_)
          exact abs_le.mpr ⟨by linarith [hv_nonneg n (f (y - x))], hv_le_one n (f (y - x))⟩
        · filter_upwards with y
          exact tendsto_const_nhds.mul (hv_tendsto (y - x))
      have hlhs_inner_bound : ∀ x : G, 0 ≤ L_in x ∧ L_in x ≤ (γ * μ W).toReal := by
        intro x
        have hK_vadd_meas : MeasurableSet (x +ᵥ K) := (hK_comp.vadd x).isClosed.measurableSet
        have hν_xK_lt_top : ν (x +ᵥ K) < ⊤ :=
          lt_trans ((measure_mono (vadd_set_mono hKW)).trans_lt (hall x))
            (ENNReal.mul_lt_top hγ_lt_top hμW_lt_top)
        have h_xK_int : Integrable ((x +ᵥ K).indicator (fun _ ↦ (1 : ℝ))) ν :=
          IntegrableOn.integrable_indicator (by simpa using hν_xK_lt_top) hK_vadd_meas
        refine ⟨integral_nonneg fun y ↦
            mul_nonneg (hgV_Icc y).1 (indicator_nonneg (fun _ _ ↦ zero_le_one) _), ?_⟩
        have hle_ind : ∀ y : G,
            gV y * K.indicator (fun _ ↦ (1 : ℝ)) (y - x) ≤
              (x +ᵥ K).indicator (fun _ ↦ (1 : ℝ)) y := by
          intro y
          by_cases hy : y ∈ x +ᵥ K
          · have hyx : y - x ∈ K := by
              simpa [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_neg_add] using hy
            simp [hy, hyx, (hgV_Icc y).2]
          · have hyx : y - x ∉ K := by
              simpa [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_neg_add] using hy
            simp [hy, hyx]
        calc
          L_in x ≤ ∫ y, (x +ᵥ K).indicator (fun _ ↦ (1 : ℝ)) y ∂ν :=
            integral_mono (h_in_int x) h_xK_int hle_ind
          _ = ν.real (x +ᵥ K) := by
            rw [integral_indicator hK_vadd_meas, setIntegral_const, smul_eq_mul, mul_one]
          _ ≤ (γ * μ W).toReal := by
            refine ENNReal.toReal_mono (ENNReal.mul_ne_top hγ_lt_top.ne hμW_lt_top.ne) ?_
            exact (measure_mono (vadd_set_mono hKW)).trans (hall x).le
      have htsuppU_int : Integrable ((tsupport gU).indicator (fun _ ↦ ν.real (tsupport gV))) μ :=
        IntegrableOn.integrable_indicator
          (integrableOn_const (hs := hgU_supp.measure_lt_top.ne))
          (isClosed_tsupport gU).measurableSet
      have hcont_in : ∀ n, Continuous (fun x : G ↦ ∫ y, gV y * v n (f (y - x)) ∂ν) := by
        intro n
        rw [continuousOn_univ.symm]
        refine continuousOn_integral_of_compact_support hgV_supp ?_ ?_
        · exact ((gV.continuous.comp continuous_snd).mul
            ((hv_cont n).comp (hf_cont.comp
              (continuous_snd.sub continuous_fst)))).continuousOn
        · intro x y _ hy
          contrapose! hy
          exact subset_tsupport _ (left_ne_zero_of_mul hy)
      have hlhs_tendsto :
          Tendsto (fun n ↦ ∫ x, ∫ y, F n x y ∂ν ∂μ) atTop
            (𝓝 (∫ x, gU x * L_in x ∂μ)) := by
        have heq_n : ∀ n, (fun x ↦ ∫ y, F n x y ∂ν) =
            (fun x ↦ gU x * ∫ y, gV y * v n (f (y - x)) ∂ν) := by
          intro n; ext x; simp [F, integral_const_mul]
        simp_rw [heq_n]
        refine tendsto_integral_of_dominated_convergence
          (bound := (tsupport gU).indicator (fun _ ↦ ν.real (tsupport gV))) ?_ htsuppU_int ?_ ?_
        · intro n; exact (gU.continuous.mul (hcont_in n)).aestronglyMeasurable
        · refine fun n ↦ Eventually.of_forall fun x ↦ ?_
          by_cases hx : x ∈ tsupport gU
          · simp only [hx, indicator_of_mem, Real.norm_eq_abs, abs_mul]
            have h1 : |gU x| ≤ 1 := abs_le.mpr ⟨by linarith [(hgU_Icc x).1], (hgU_Icc x).2⟩
            have h2_int : Integrable (fun y : G ↦ gV y * v n (f (y - x))) ν :=
              (gV.continuous.mul ((hv_cont n).comp
                (hf_cont.comp
                  (continuous_id.sub continuous_const)))).integrable_of_hasCompactSupport
                hgV_supp.mul_right
            have h2_le : |∫ y, gV y * v n (f (y - x)) ∂ν| ≤ ν.real (tsupport gV) := by
              calc
                |∫ y, gV y * v n (f (y - x)) ∂ν|
                  = ‖∫ y, gV y * v n (f (y - x)) ∂ν‖ := (Real.norm_eq_abs _).symm
                _ ≤ ∫ y, ‖gV y * v n (f (y - x))‖ ∂ν := norm_integral_le_integral_norm _
                _ ≤ ∫ y, (tsupport gV).indicator (fun _ ↦ (1 : ℝ)) y ∂ν :=
                  integral_mono h2_int.norm htsuppV_int (hmul_tsuppV fun y ↦
                    abs_le.mpr ⟨by linarith [hv_nonneg n (f (y - x))], hv_le_one n (f (y - x))⟩)
                _ = ν.real (tsupport gV) := htsuppV_val
            exact (mul_le_mul h1 h2_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          · simp [hx, image_eq_zero_of_notMem_tsupport hx]
        · filter_upwards with x
          exact tendsto_const_nhds.mul (hlhs_inner_tendsto x)
      have hlhs_le : ∫ x, gU x * L_in x ∂μ ≤ (γ * μ W).toReal * μ.real U := by
        have hlim_meas : AEStronglyMeasurable (fun x ↦ gU x * L_in x) μ :=
          aestronglyMeasurable_of_tendsto_ae atTop
            (fun n ↦ (gU.continuous.mul (hcont_in n)).aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ tendsto_const_nhds.mul (hlhs_inner_tendsto x))
        have hlim_int : Integrable (fun x ↦ gU x * L_in x) μ := by
          refine htsuppU_int.mono' hlim_meas (Eventually.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ tsupport gU
          · simp only [hx, indicator_of_mem, Real.norm_eq_abs, abs_mul]
            have h1 : |gU x| ≤ 1 := abs_le.mpr ⟨by linarith [(hgU_Icc x).1], (hgU_Icc x).2⟩
            have h2 : |L_in x| ≤ ν.real (tsupport gV) := by
              rw [abs_of_nonneg (hlhs_inner_bound x).1, ← htsuppV_val]
              refine integral_mono (h_in_int x) htsuppV_int fun y ↦
                (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
                  (hmul_tsuppV (φ := fun z ↦ K.indicator (fun _ ↦ (1 : ℝ)) (z - x))
                    (fun z ↦ by by_cases hz : z - x ∈ K <;> simp [hz]) y))
            exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          · simp [hx, image_eq_zero_of_notMem_tsupport hx]
        have hU_ind_int : Integrable (U.indicator (fun _ ↦ (γ * μ W).toReal)) μ :=
          IntegrableOn.integrable_indicator
            (integrableOn_const (hs := hU_lt_top.ne)) hU_pre.measurableSet
        calc
          ∫ x, gU x * L_in x ∂μ
            ≤ ∫ x, U.indicator (fun _ ↦ (γ * μ W).toReal) x ∂μ := by
              refine integral_mono hlim_int hU_ind_int fun x ↦ ?_
              by_cases hx : x ∈ U
              · simp only [hx, indicator_of_mem]
                exact (mul_le_mul (hgU_Icc x).2 (hlhs_inner_bound x).2
                  (hlhs_inner_bound x).1 zero_le_one).trans_eq (one_mul _)
              · simp [hx, hgU_zero hx]
          _ = (γ * μ W).toReal * μ.real U := by
            rw [integral_indicator hU_pre.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
      have hreal_le : ν.real V * μ.real K ≤ (γ * μ W).toReal * μ.real U := by
        have hfreq : ∀ n, ν.real V * μ.real K ≤ ∫ x, ∫ y, F n x y ∂ν ∂μ := fun n ↦
          (hF_swap n).symm ▸ hrhs_ge n
        exact (ge_of_tendsto hlhs_tendsto (Eventually.of_forall hfreq)).trans hlhs_le
      have hofReal := ENNReal.ofReal_le_ofReal hreal_le
      rw [Measure.real, Measure.real, Measure.real,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hνV_lt_top.ne,
        ENNReal.ofReal_toReal hK_lt_top.ne,
        ENNReal.ofReal_toReal (ENNReal.mul_ne_top hγ_lt_top.ne hμW_lt_top.ne),
        ENNReal.ofReal_toReal hU_lt_top.ne] at hofReal
      exact hofReal
    have hνV_le : ν V ≤ γ * μ U := by
      by_cases hνV0 : ν V = 0
      · simp [hνV0]
      have hmul_le : ∀ r : ℝ≥0∞, r < μ W → ν V * r ≤ γ * μ W * μ U := by
        intro r hr
        let μ₀ : Measure G := Measure.addHaar
        let c : ℝ≥0 := Measure.addHaarScalarFactor μ μ₀
        have hμW_eq : μ W = (c : ℝ≥0∞) * μ₀ W := by
          simpa [c, ENNReal.smul_def] using
            Measure.measure_isAddInvariant_eq_smul_of_isCompact_closure μ μ₀ hWc
        have hc_ne0 : (c : ℝ≥0∞) ≠ 0 := fun hc0 ↦ by
          rw [hμW_eq, hc0, zero_mul] at hμW0
          exact hμW0 rfl
        have hc_netop : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
        have hμ₀W_netop : μ₀ W ≠ ⊤ := by
          intro htop
          rw [hμW_eq, htop, ENNReal.mul_top hc_ne0] at hμW_lt_top
          exact hμW_lt_top.false
        have hr_div : r / (c : ℝ≥0∞) < μ₀ W := by
          rw [ENNReal.div_lt_iff (Or.inl hc_ne0) (Or.inl hc_netop), mul_comm, ← hμW_eq]
          exact hr
        obtain ⟨K, hKW, ⟨f, hf_cont, hf_supp, hK_eq⟩, hμ₀K_gt⟩ :=
          Measure.innerRegularWRT_preimage_one_hasCompactSupport_measure_ne_top_of_addGroup
            ⟨hWm, hμ₀W_netop⟩ (r / (c : ℝ≥0∞)) hr_div
        have hK_cl : IsCompact (closure K) := by
          have hK_comp : IsCompact K :=
            hK_eq ▸ hf_supp.isCompact_preimage hf_cont isClosed_singleton (by simp)
          rw [hK_comp.isClosed.closure_eq]
          exact hK_comp
        have hμK_eq : μ K = (c : ℝ≥0∞) * μ₀ K := by
          simpa [c, ENNReal.smul_def] using
            Measure.measure_isAddInvariant_eq_smul_of_isCompact_closure μ μ₀ hK_cl
        have hr_lt_μK : r < μ K := by
          rw [hμK_eq]
          calc
            r = (c : ℝ≥0∞) * (r / (c : ℝ≥0∞)) := by
              rw [mul_comm, ENNReal.div_mul_cancel hc_ne0 hc_netop]
            _ < (c : ℝ≥0∞) * μ₀ K := by
              simpa [mul_comm] using ENNReal.mul_lt_mul_left hc_ne0 hc_netop hμ₀K_gt
        exact (mul_le_mul_right hr_lt_μK.le (ν V)).trans (hsub_bound f hf_cont hf_supp hK_eq hKW)
      by_contra hgt
      push Not at hgt
      have hdiv_lt : (γ * μ W * μ U) / ν V < μ W := by
        rw [ENNReal.div_lt_iff (Or.inl hνV0) (Or.inl hνV_lt_top.ne)]
        have hmul_lt : (γ * μ U) * μ W < ν V * μ W := by
          simpa [mul_comm] using ENNReal.mul_lt_mul_right hμW0 hμW_lt_top.ne hgt
        simpa [mul_assoc, mul_comm, mul_left_comm] using hmul_lt
      obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hdiv_lt
      have hr_mul_le := hmul_le r hr_lt
      have hr_mul_gt : γ * μ W * μ U < ν V * r := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using
          (ENNReal.div_lt_iff (Or.inl hνV0) (Or.inl hνV_lt_top.ne)).mp hr_gt
      exact (hr_mul_le.trans_lt hr_mul_gt).false
    rw [ENNReal.div_le_iff_le_mul (Or.inl hU_pos.ne') (Or.inl hU_lt_top.ne)]
    exact hνV_le
  exact (hγ.trans_le hle_auud).false

end TranslationLemma

end Papers.arxiv_2309_06088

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

public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Papers.arxiv_2304_05725.LpExamples

/-!
# Section 6, Example 6.4 (Part II): Radon–Nikodym Characterization, Bounded Sets, and `τ^𝔉_*`

This module continues Example 6.4 (`ex_ellepi`, `main.tex:956-963`) of Bellomonte and Trapani,
*Topological aspects of quasi \*-algebras with sufficiently many \*-representations*
(`arXiv:2304.05725`):
- Radon–Nikodym + Hölder + monotone-convergence characterization `mem_PA_CK_iff` /
  `mem_PA_Linfty_iff` of `ℳ = 𝒫_{C(K)}(L^p(K, m)) = 𝒫_{L^∞(K, m)}(L^p(K, m))` for `p ≥ 2` by
  non-negative weights `w ∈ L^s(K, m)` (`s = p / (p - 2)`, `s = ∞` when `p = 2`), and a.e.
  uniqueness `weight_ae_eq_of_weightedForm_eq`.
- Part (a) (`isBoundedFormSet_PA_iff`, `main.tex:961`): bounded subsets of `ℳ` are precisely the
  subsets contained in `L^s(K, m)` balls centered at `0` (via `banach_steinhaus`).
- Part (b) (`pUpperVal_unitBall_eq_norm`, `tauFormStarTopology_eq_normTopology_Lp`,
  `tauFormStarUniformSpace_eq_normUniformSpace_Lp`, `main.tex:962-963`): `τ^𝔉 = τ^𝔉_*` coincides
  with the `L^p(K, m)` norm topology and metric uniformity.

Part (c) and the `C(K)` companions for parts (a)–(c) are proved in `LpBoundedElements.lean`;
part (d) and the Banach quasi GA\*-algebra conclusions are proved in `LpGAStar.lean`.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_05725

open MeasureTheory
open scoped ComplexOrder Topology Uniformity NNReal ENNReal

/-! ## Radon–Nikodym Characterization of `ℳ = 𝒫_{C(K)}(L^p(K, m))` -/

/-- Radon–Nikodym representation of every `φ ∈ 𝒫_{C(K)}(L^p(K, m))` by a non-negative weight
`w ∈ L^s(K, m)` (`main.tex:956-957`). -/
theorem exists_weight_of_mem_PA_CK {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    {φ : SesquilinearForm (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))}
    (hφ :
      let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
      let _ := unitalQuasiStarAlgebra_CK hK p
      φ ∈ PA (A₀ := CKSubmodule K p)) :
    ∃ (w : ℝ → ℝ) (hw : MemLp w (lpConjExp p) (volume.restrict K)),
      Measurable w ∧ (∀ x, 0 ≤ w x) ∧ φ = weightedForm hp hw := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  have hφL : φ ∈ PA (A₀ := LinftySubmodule K p) := by
    rw [← PA_CK_eq_PA_Linfty hK hp]; exact hφ
  obtain ⟨⟨M, hM0, hMbd⟩, hcontL, hcontR⟩ := continuous_form_of_mem_PA hφL.2
  let ind : ∀ (E : Set ℝ), MeasurableSet E → Lp ℂ (ENNReal.ofReal p) (volume.restrict K) :=
    fun E hE ↦ indicatorConstLp (ENNReal.ofReal p) hE (measure_ne_top _ _) (1 : ℂ)
  have hind_inf : ∀ (E : Set ℝ) (hE : MeasurableSet E),
      ind E hE ∈ LinftySubmodule K p := fun E hE ↦ by
    rw [mem_LinftySubmodule_iff, memLp_iff, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine eLpNormEssSup_lt_top_of_ae_bound (C := 1) ?_
    filter_upwards [indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hE)
      (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with x hx
    rw [hx]; by_cases hxE : x ∈ E <;> simp [hxE]
  have hind_star : ∀ (E : Set ℝ) (hE : MeasurableSet E),
      star (ind E hE) = ind E hE := fun E hE ↦ by
    apply Lp.ext
    filter_upwards [coeFn_starLp (ind E hE), indicatorConstLp_coeFn (p := ENNReal.ofReal p)
      (hs := hE) (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with x h1 h2
    rw [h1, h2]; by_cases hxE : x ∈ E <;> simp [hxE]
  have hind_mul : ∀ (E F : Set ℝ) (hE : MeasurableSet E) (hF : MeasurableSet F),
      lpMul (ind E hE) (mem_LinftySubmodule_iff.mp (hind_inf F hF)) =
        ind (E ∩ F) (hE.inter hF) := fun E F hE hF ↦ by
    apply Lp.ext
    filter_upwards [coeFn_lpMul (ind E hE) (mem_LinftySubmodule_iff.mp (hind_inf F hF)),
      indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hE) (hμs := measure_ne_top _ _)
        (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hF) (hμs := measure_ne_top _ _)
        (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hE.inter hF)
        (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    by_cases hxE : x ∈ E <;> by_cases hxF : x ∈ F <;> simp [hxE, hxF]
  have hind_inter : ∀ (E F : Set ℝ) (hE : MeasurableSet E) (hF : MeasurableSet F),
      φ (ind E hE) (ind F hF) =
        φ (ind (E ∩ F) (hE.inter hF)) (ind (E ∩ F) (hE.inter hF)) := by
    intro E F hE hF
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    have h1 : φ (ind E hE) (ind F hF) = φ (ind E hE) (ind (E ∩ F) (hE.inter hF)) := by
      have hself : lpMul (ind E hE) (mem_LinftySubmodule_iff.mp (hind_inf E hE)) =
          ind E hE := by
        simpa [Set.inter_self] using hind_mul E E hE hE
      have hinv := hφL.1.2 (ind E hE) ⟨ind E hE, hind_inf E hE⟩ ⟨ind F hF, hind_inf F hF⟩
      rw [qrmul_Linfty_eq, qrmul_Linfty_eq, hself, hind_star, hind_mul] at hinv
      exact hinv
    have h2 : φ (ind (E ∩ F) (hE.inter hF)) (ind E hE) =
        φ (ind (E ∩ F) (hE.inter hF)) (ind (E ∩ F) (hE.inter hF)) := by
      have hself : lpMul (ind (E ∩ F) (hE.inter hF))
          (mem_LinftySubmodule_iff.mp (hind_inf (E ∩ F) (hE.inter hF))) =
          ind (E ∩ F) (hE.inter hF) := by
        simpa [Set.inter_self] using hind_mul (E ∩ F) (E ∩ F) (hE.inter hF) (hE.inter hF)
      have hinv := hφL.1.2 (ind (E ∩ F) (hE.inter hF))
        ⟨ind (E ∩ F) (hE.inter hF), hind_inf (E ∩ F) (hE.inter hF)⟩ ⟨ind E hE, hind_inf E hE⟩
      rw [qrmul_Linfty_eq, qrmul_Linfty_eq, hself, hind_star, hind_mul] at hinv
      have hinter : E ∩ F ∩ E = E ∩ F := by ext x; simp
      simpa [hinter] using hinv
    rw [h1, QA_conj_symm hφL.1, h2, ← QA_conj_symm hφL.1]
  have hind_disj : ∀ {E F : Set ℝ} (hE : MeasurableSet E) (hF : MeasurableSet F),
      Disjoint E F → φ (ind E hE) (ind F hF) = 0 := by
    intro E F hE hF hdisj
    rw [hind_inter E F hE hF]
    have h0 : ind (E ∩ F) (hE.inter hF) = 0 := by
      simp only [ind, Set.disjoint_iff_inter_eq_empty.mp hdisj, indicatorConstLp_empty]
    rw [h0, map_zero]
  have hind_finset_sum : ∀ (f : ℕ → Set ℝ) (hf : ∀ i, MeasurableSet (f i))
      (hdisj : Pairwise (Function.onFun Disjoint f)) (n : ℕ),
      ind (⋃ i < n, f i) (MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hf i) =
        ∑ i ∈ Finset.range n, ind (f i) (hf i) := by
    intro f hf hdisj n
    induction n with
    | zero =>
      simp [ind, indicatorConstLp_empty]
    | succ n ih =>
      have hset : (⋃ i < n + 1, f i) = (⋃ i < n, f i) ∪ f n := by
        ext x; simp only [Set.mem_iUnion, Set.mem_union, Nat.lt_succ_iff, le_iff_lt_or_eq]
        constructor
        · rintro ⟨i, hi | rfl, hxi⟩
          · exact Or.inl ⟨i, hi, hxi⟩
          · exact Or.inr hxi
        · rintro (⟨i, hi, hxi⟩ | hxn)
          · exact ⟨i, Or.inl hi, hxi⟩
          · exact ⟨n, Or.inr rfl, hxn⟩
      have hdisj' : Disjoint (⋃ i < n, f i) (f n) := by
        rw [Set.disjoint_iUnion_left]
        intro i; rw [Set.disjoint_iUnion_left]; intro hi
        exact hdisj (Nat.ne_of_lt hi)
      rw [Finset.sum_range_succ, ← ih]
      have hU := indicatorConstLp_disjoint_union (p := ENNReal.ofReal p)
        (μ := volume.restrict K)
        (MeasurableSet.biUnion (Set.to_countable _) fun i (_ : i < n) ↦ hf i) (hf n)
        (measure_ne_top _ _) (measure_ne_top _ _) hdisj' (1 : ℂ)
      have hcong : ind (⋃ i < n + 1, f i)
          (MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hf i) =
          ind ((⋃ i < n, f i) ∪ f n)
          ((MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hf i).union (hf n)) := by
        simp only [ind, hset]
      exact hcong.trans hU
  let ν : Measure ℝ := Measure.ofMeasurable
    (fun E hE ↦ ENNReal.ofReal (φ (ind E hE) (ind E hE)).re)
    (by simp [ind, indicatorConstLp_empty])
    (fun f hf hdisj ↦ by
      have hpart : ∀ n : ℕ,
          (φ (ind (⋃ i < n, f i) (MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hf i))
             (ind (⋃ i < n, f i)
               (MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hf i))).re =
            ∑ i ∈ Finset.range n, (φ (ind (f i) (hf i)) (ind (f i) (hf i))).re := by
        intro n
        rw [hind_finset_sum f hf hdisj n, map_sum (φ _)]
        have hdiag : ∀ j ∈ Finset.range n,
            φ (∑ i ∈ Finset.range n, ind (f i) (hf i)) (ind (f j) (hf j)) =
              φ (ind (f j) (hf j)) (ind (f j) (hf j)) := fun j hj ↦ by
          rw [map_sum φ, LinearMap.sum_apply, Finset.sum_eq_single j]
          · intro i _ hij; exact hind_disj (hf i) (hf j) (hdisj hij)
          · intro hnj; exact absurd hj hnj
        rw [Finset.sum_congr rfl hdiag, Complex.re_sum]
      have htend_Lp : Filter.Tendsto
          (fun n ↦ ind (⋃ i < n, f i)
            (MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hf i))
          Filter.atTop (𝓝 (ind (⋃ i, f i) (MeasurableSet.iUnion hf))) := by
        rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
        have hdiff : ∀ n : ℕ,
            eLpNorm ((ind (⋃ i < n, f i)
              (MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hf i) : ℝ → ℂ) -
              (ind (⋃ i, f i) (MeasurableSet.iUnion hf) : ℝ → ℂ))
              (ENNReal.ofReal p) (volume.restrict K) =
              ((volume.restrict K) (⋃ i ≥ n, f i)) ^ (1 / p) := by
          intro n
          have htail : MeasurableSet (⋃ i ≥ n, f i) :=
            MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hf i
          have hae : ((ind (⋃ i < n, f i)
              (MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hf i) : ℝ → ℂ) -
              (ind (⋃ i, f i) (MeasurableSet.iUnion hf) : ℝ → ℂ)) =ᵐ[volume.restrict K]
              (⋃ i ≥ n, f i).indicator (fun _ ↦ (-1 : ℂ)) := by
            filter_upwards [indicatorConstLp_coeFn (p := ENNReal.ofReal p)
              (hs := MeasurableSet.biUnion (Set.to_countable _) fun i (_ : i < n) ↦ hf i)
              (hμs := measure_ne_top _ _) (c := (1 : ℂ)),
              indicatorConstLp_coeFn (p := ENNReal.ofReal p)
              (hs := MeasurableSet.iUnion hf) (hμs := measure_ne_top _ _) (c := (1 : ℂ))]
              with x h1 h2
            rw [Pi.sub_apply, h1, h2]
            by_cases hlt : ∃ i < n, x ∈ f i
            · rcases hlt with ⟨i, hi, hxi⟩
              have hmemlt : x ∈ ⋃ j < n, f j := Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩
              have hun : x ∈ ⋃ j, f j := Set.mem_iUnion.mpr ⟨i, hxi⟩
              have hnot : x ∉ ⋃ j ≥ n, f j := by
                simp only [Set.mem_iUnion, not_exists]
                intro j hj hxj
                exact Set.disjoint_left.mp
                  (hdisj (Nat.ne_of_lt (lt_of_lt_of_le hi hj))) hxi hxj
              simp [hmemlt, hun, hnot]
            · by_cases hun : ∃ i, x ∈ f i
              · rcases hun with ⟨i, hxi⟩
                have hge : n ≤ i := le_of_not_gt fun hi ↦ hlt ⟨i, hi, hxi⟩
                have hnotlt : x ∉ ⋃ j < n, f j := by simpa using hlt
                have hmemge : x ∈ ⋃ j ≥ n, f j := Set.mem_iUnion₂.mpr ⟨i, hge, hxi⟩
                simp [hnotlt, Set.mem_iUnion.mpr ⟨i, hxi⟩, hmemge]
              · have hnotlt : x ∉ ⋃ j < n, f j := by simpa using hlt
                have hnotun : x ∉ ⋃ j, f j := by simpa using hun
                have hnotge : x ∉ ⋃ j ≥ n, f j := by
                  simp only [Set.mem_iUnion, not_exists]; intro j _ hxj; exact hun ⟨j, hxj⟩
                simp [hnotlt, hnotun, hnotge]
          rw [eLpNorm_congr_ae hae, eLpNorm_indicator_const htail.nullMeasurableSet
            (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top]
          simp [ENNReal.toReal_ofReal (show 0 ≤ p by linarith)]
        simp_rw [hdiff]
        have htail_zero : Filter.Tendsto (fun n : ℕ ↦ (volume.restrict K) (⋃ i ≥ n, f i))
            Filter.atTop (𝓝 0) := by
          have hempty : (⋂ n : ℕ, ⋃ i ≥ n, f i) = ∅ := by
            ext x; simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false,
              not_forall, not_exists]
            by_cases hx : ∃ i, x ∈ f i
            · rcases hx with ⟨i, hxi⟩
              refine ⟨i + 1, fun j hj hxj ↦
                Set.disjoint_left.mp (hdisj (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
                  hj))) hxi hxj⟩
            · exact ⟨0, fun j _ hxj ↦ hx ⟨j, hxj⟩⟩
          rw [← measure_empty (μ := volume.restrict K), ← hempty]
          refine tendsto_measure_iInter_atTop (fun n ↦
            (MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hf i).nullMeasurableSet)
            (fun m n hmn x hx ↦ by
              simp only [Set.mem_iUnion] at hx ⊢
              rcases hx with ⟨i, hi, hxi⟩; exact ⟨i, hmn.trans hi, hxi⟩)
            ⟨0, measure_ne_top _ _⟩
        have hpow := (ENNReal.continuous_rpow_const (y := 1 / p)).continuousAt.tendsto.comp
          htail_zero
        have hzero_pow : (0 : ℝ≥0∞) ^ (1 / p) = 0 :=
          ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 1 / p by positivity)
        simpa only [Function.comp_def, hzero_pow] using hpow
      have hcont_diag : Continuous (fun a : Lp ℂ (ENNReal.ofReal p) (volume.restrict K) ↦
          ENNReal.ofReal (φ a a).re) := by
        refine ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp ?_)
        rw [Metric.continuous_iff]
        intro a₀ ε hε
        let B := M * (2 * ‖a₀‖ + 1) + 1
        refine ⟨min 1 (ε / B), lt_min zero_lt_one (by positivity), fun a ha ↦ ?_⟩
        have ha1 : ‖a - a₀‖ < 1 := by
          rw [← dist_eq_norm]; exact lt_of_lt_of_le ha (min_le_left _ _)
        have ha2 : ‖a - a₀‖ < ε / B := by
          rw [← dist_eq_norm]; exact lt_of_lt_of_le ha (min_le_right _ _)
        have hnorm_a : ‖a‖ ≤ ‖a₀‖ + 1 := by
          have := norm_sub_norm_le a a₀; linarith
        have hsplit : φ a a - φ a₀ a₀ = φ (a - a₀) a + φ a₀ (a - a₀) := by
          simp [map_sub, LinearMap.sub_apply]
        rw [dist_eq_norm, hsplit]
        calc
          ‖φ (a - a₀) a + φ a₀ (a - a₀)‖ ≤ ‖φ (a - a₀) a‖ + ‖φ a₀ (a - a₀)‖ := norm_add_le _ _
          _ ≤ M * ‖a - a₀‖ * ‖a‖ + M * ‖a₀‖ * ‖a - a₀‖ := add_le_add (hMbd _ _) (hMbd _ _)
          _ ≤ M * (2 * ‖a₀‖ + 1) * ‖a - a₀‖ := by
                have hmul : M * ‖a - a₀‖ * ‖a‖ ≤ M * ‖a - a₀‖ * (‖a₀‖ + 1) :=
                  mul_le_mul_of_nonneg_left hnorm_a (mul_nonneg hM0 (norm_nonneg _))
                linarith
          _ ≤ B * ‖a - a₀‖ := by dsimp [B]; nlinarith [norm_nonneg (a - a₀)]
          _ < B * (ε / B) := mul_lt_mul_of_pos_left ha2 (by positivity)
          _ = ε := by field_simp [show B ≠ 0 by positivity]
      have htend_val : Filter.Tendsto
          (fun n ↦ ∑ i ∈ Finset.range n,
            ENNReal.ofReal (φ (ind (f i) (hf i)) (ind (f i) (hf i))).re)
          Filter.atTop
          (𝓝 (ENNReal.ofReal (φ (ind (⋃ i, f i) (MeasurableSet.iUnion hf))
            (ind (⋃ i, f i) (MeasurableSet.iUnion hf))).re)) := by
        have hcomp := (hcont_diag.continuousAt.tendsto).comp htend_Lp
        refine hcomp.congr fun n ↦ ?_
        dsimp only [Function.comp_apply]
        rw [hpart n, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ QA_apply_self_re_nonneg hφL.1 _]
      exact tendsto_nhds_unique htend_val (ENNReal.tendsto_nat_tsum _) )
  have hν_apply : ∀ (E : Set ℝ) (hE : MeasurableSet E),
      ν E = ENNReal.ofReal (φ (ind E hE) (ind E hE)).re := fun E hE ↦
    Measure.ofMeasurable_apply E hE
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by rw [hν_apply Set.univ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  have hν_ac : ν ≪ volume.restrict K := by
    rw [Measure.AbsolutelyContinuous]
    intro s hs
    obtain ⟨t, hst, ht_meas, ht0⟩ := exists_measurable_superset_of_null hs
    refine le_antisymm ((measure_mono hst).trans ?_) bot_le
    rw [hν_apply t ht_meas]
    have ht_ind : ind t ht_meas = 0 := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := ht_meas)
        (hμs := measure_ne_top _ _) (c := (1 : ℂ)),
        Lp.coeFn_zero ℂ (ENNReal.ofReal p) (volume.restrict K),
        show ∀ᵐ x ∂(volume.restrict K), x ∉ t from by rw [ae_iff]; simpa using ht0]
        with x h1 h2 h3
      rw [h1, h2, Pi.zero_apply, Set.indicator_of_notMem h3]
    simp [ht_ind]
  let w_enn : ℝ → ℝ≥0∞ := ν.rnDeriv (volume.restrict K)
  have hw_enn_meas : Measurable w_enn := Measure.measurable_rnDeriv ν (volume.restrict K)
  have hwd : (volume.restrict K).withDensity w_enn = ν :=
    Measure.withDensity_rnDeriv_eq ν (volume.restrict K) hν_ac
  have hw_enn_lt_top : ∀ᵐ x ∂(volume.restrict K), w_enn x < ∞ := by
    refine ae_lt_top hw_enn_meas ?_
    have := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) hwd
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    rw [this]; exact measure_ne_top ν Set.univ
  have hlintegral_bound : ∀ u : ℝ → ℝ≥0∞, Measurable u → (∃ R : ℝ≥0, ∀ x, u x ≤ R) →
      ∫⁻ x, u x * w_enn x ∂(volume.restrict K) ≤
        ENNReal.ofReal M * eLpNorm u (ENNReal.ofReal (p / 2)) (volume.restrict K) := by
    have hsimple : ∀ s : SimpleFunc ℝ ℝ≥0∞, (∀ x, s x < ∞) →
        ∫⁻ x, s x * w_enn x ∂(volume.restrict K) ≤
          ENNReal.ofReal M *
            eLpNorm (s : ℝ → ℝ≥0∞) (ENNReal.ofReal (p / 2)) (volume.restrict K) := by
      intro s hs_fin
      let f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K) :=
        ∑ c ∈ s.range, ((Real.sqrt c.toReal : ℝ) : ℂ) •
          ind (s ⁻¹' {c}) (s.measurableSet_fiber c)
      have hf_form : ENNReal.ofReal (φ f f).re = ∫⁻ x, s x * w_enn x ∂(volume.restrict K) := by
        have hdiag : (φ f f).re =
            ∑ c ∈ s.range, c.toReal * (φ (ind (s ⁻¹' {c}) (s.measurableSet_fiber c))
              (ind (s ⁻¹' {c}) (s.measurableSet_fiber c))).re := by
          have h1 : ∀ d ∈ s.range,
              φ f (((Real.sqrt d.toReal : ℝ) : ℂ) • ind (s ⁻¹' {d}) (s.measurableSet_fiber d)) =
                (d.toReal : ℂ) * φ (ind (s ⁻¹' {d}) (s.measurableSet_fiber d))
                  (ind (s ⁻¹' {d}) (s.measurableSet_fiber d)) := fun d hd ↦ by
            dsimp only [f]
            rw [sesquilinear_smul_right, map_sum φ, LinearMap.sum_apply, Finset.sum_eq_single d]
            · rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
                Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
                Real.mul_self_sqrt ENNReal.toReal_nonneg]
            · intro c _ hcd
              rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
              have hdisj : Disjoint (s ⁻¹' {c}) (s ⁻¹' {d}) :=
                Set.disjoint_left.mpr fun x hxc hxd ↦ hcd (hxc.symm.trans hxd)
              rw [hind_disj (s.measurableSet_fiber c) (s.measurableSet_fiber d) hdisj, mul_zero]
            · intro hnd; exact absurd hd hnd
          have hff : φ f f =
              ∑ d ∈ s.range, (d.toReal : ℂ) * φ (ind (s ⁻¹' {d}) (s.measurableSet_fiber d))
                (ind (s ⁻¹' {d}) (s.measurableSet_fiber d)) := by
            calc
              φ f f = ∑ d ∈ s.range,
                  φ f (((Real.sqrt d.toReal : ℝ) : ℂ) •
                    ind (s ⁻¹' {d}) (s.measurableSet_fiber d)) := by
                conv_lhs => rhs; dsimp only [f]
                exact map_sum (φ f) _ _
              _ = ∑ d ∈ s.range, (d.toReal : ℂ) * φ (ind (s ⁻¹' {d}) (s.measurableSet_fiber d))
                    (ind (s ⁻¹' {d}) (s.measurableSet_fiber d)) := Finset.sum_congr rfl h1
          rw [hff, Complex.re_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Complex.re_ofReal_mul]
        rw [hdiag, ENNReal.ofReal_sum_of_nonneg fun c _ ↦
          mul_nonneg ENNReal.toReal_nonneg (QA_apply_self_re_nonneg hφL.1 _)]
        have hsum_s : ∀ x, s x * w_enn x =
            ∑ c ∈ s.range, (s ⁻¹' {c}).indicator (fun y ↦ c * w_enn y) x := fun x ↦ by
          rw [Finset.sum_eq_single (s x)]
          · simp
          · intro d _ hdx; rw [Set.indicator_of_notMem (by simp [Ne.symm hdx])]
          · intro hns; exact absurd (s.mem_range_self x) hns
        simp_rw [hsum_s]
        have hlint_sum : ∀ (t : Finset ℝ≥0∞),
            ∫⁻ x, ∑ c ∈ t, (s ⁻¹' {c}).indicator (fun y ↦ c * w_enn y) x ∂(volume.restrict K) =
              ∑ c ∈ t, ∫⁻ x, (s ⁻¹' {c}).indicator (fun y ↦ c * w_enn y) x
                ∂(volume.restrict K) := by
          intro t; classical
          induction t using Finset.induction_on with
          | empty => simp
          | @insert a t ha ih =>
            simp_rw [Finset.sum_insert ha]
            have hmeas_a : Measurable (fun x ↦ (s ⁻¹' {a}).indicator (fun y ↦ a * w_enn y) x) :=
              (measurable_const.mul hw_enn_meas).indicator (s.measurableSet_fiber a)
            rw [lintegral_add_left hmeas_a, ih]
        rw [hlint_sum s.range]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hc_lt : c < ∞ := by
          rcases s.mem_range.mp hc with ⟨x, rfl⟩; exact hs_fin x
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc_lt.ne,
          ← hν_apply (s ⁻¹' {c}) (s.measurableSet_fiber c), ← hwd,
          withDensity_apply _ (s.measurableSet_fiber c),
          lintegral_indicator (s.measurableSet_fiber c), lintegral_const_mul _ hw_enn_meas]
      have hf_norm : ENNReal.ofReal (‖f‖ ^ 2) =
          eLpNorm (s : ℝ → ℝ≥0∞) (ENNReal.ofReal (p / 2)) (volume.restrict K) := by
        have hfae : ∀ᵐ x ∂(volume.restrict K), ‖f x‖ₑ ^ (2 : ℝ) = s x := by
          have hfin : (f : ℝ → ℂ) =ᵐ[volume.restrict K] fun x ↦
              ∑ c ∈ s.range,
                (s ⁻¹' {c}).indicator (fun _ ↦ ((Real.sqrt c.toReal : ℝ) : ℂ)) x := by
            have hsum_ae : ∀ (t : Finset ℝ≥0∞)
                (g : ℝ≥0∞ → Lp ℂ (ENNReal.ofReal p) (volume.restrict K)),
                ((∑ c ∈ t, g c : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) : ℝ → ℂ)
                  =ᵐ[volume.restrict K] ∑ c ∈ t, (g c : ℝ → ℂ) := by
              intro t g
              induction t using Finset.cons_induction with
              | empty => simpa using Lp.coeFn_zero ℂ (ENNReal.ofReal p) (volume.restrict K)
              | cons a t ha ih =>
                simp only [Finset.sum_cons]
                filter_upwards [Lp.coeFn_add (g a) (∑ c ∈ t, g c), ih] with x h1 h2
                rw [h1, Pi.add_apply, h2, Pi.add_apply]
            have hterm : ∀ c ∈ s.range,
                ((((Real.sqrt c.toReal : ℝ) : ℂ) •
                  ind (s ⁻¹' {c}) (s.measurableSet_fiber c) :
                  Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) : ℝ → ℂ) =ᵐ[volume.restrict K]
                (s ⁻¹' {c}).indicator (fun _ ↦ ((Real.sqrt c.toReal : ℝ) : ℂ)) := fun c _ ↦ by
              filter_upwards [Lp.coeFn_smul ((Real.sqrt c.toReal : ℝ) : ℂ)
                (ind (s ⁻¹' {c}) (s.measurableSet_fiber c)),
                indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := s.measurableSet_fiber c)
                  (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with x h1 h2
              rw [h1, Pi.smul_apply, h2, smul_eq_mul]
              by_cases hx : x ∈ s ⁻¹' {c} <;> simp [hx]
            filter_upwards [hsum_ae s.range _, (ae_ball_iff s.range.countable_toSet).mpr hterm]
              with x hx hall
            rw [hx, Finset.sum_apply]
            exact Finset.sum_congr rfl fun c hc ↦ hall c hc
          filter_upwards [hfin] with x hx
          rw [hx, Finset.sum_eq_single (s x)]
          · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.indicator_of_mem]
            rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.sqrt_nonneg _),
              ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
              Real.rpow_two, Real.sq_sqrt ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (hs_fin x).ne]
          · intro d _ hdx; rw [Set.indicator_of_notMem (by simp [Ne.symm hdx])]
          · intro hns; exact absurd (s.mem_range_self x) hns
        have hp0 : 0 < p := by linarith
        have hp2 : 0 < p / 2 := by linarith
        rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),
          eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
            (Lp.aestronglyMeasurable f),
          eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp0.le,
          eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp2).ne' ENNReal.ofReal_ne_top
            s.measurable.aestronglyMeasurable,
          eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp2.le]
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_eq_div, Nat.cast_ofNat,
          show (2 : ℝ) / p = 1 / (p / 2) by ring]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hfae] with x hx
        change (‖f x‖ₑ ^ p) = (s x) ^ (p / 2)
        rw [← hx, ← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]
      calc
        ∫⁻ x, s x * w_enn x ∂(volume.restrict K) = ENNReal.ofReal (φ f f).re := hf_form.symm
        _ ≤ ENNReal.ofReal (M * ‖f‖ ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc
            (φ f f).re ≤ ‖φ f f‖ := Complex.re_le_norm _
            _ ≤ M * ‖f‖ * ‖f‖ := hMbd f f
            _ = M * ‖f‖ ^ 2 := by ring
        _ = ENNReal.ofReal M * ENNReal.ofReal (‖f‖ ^ 2) := ENNReal.ofReal_mul hM0
        _ = ENNReal.ofReal M *
            eLpNorm (s : ℝ → ℝ≥0∞) (ENNReal.ofReal (p / 2)) (volume.restrict K) := by
          rw [hf_norm]
    intro u hu _
    have hmon : Monotone (fun n : ℕ ↦ fun x ↦ SimpleFunc.eapprox u n x * w_enn x) :=
      fun m n hmn x ↦ by dsimp only; gcongr; exact SimpleFunc.monotone_eapprox u hmn x
    have hmeas_n : ∀ n : ℕ, Measurable (fun x ↦ SimpleFunc.eapprox u n x * w_enn x) := fun n ↦
      (SimpleFunc.eapprox u n).measurable.mul hw_enn_meas
    have hsup : ∫⁻ x, u x * w_enn x ∂(volume.restrict K) =
        ⨆ n : ℕ, ∫⁻ x, SimpleFunc.eapprox u n x * w_enn x ∂(volume.restrict K) := by
      rw [← lintegral_iSup hmeas_n hmon]
      refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.iSup_mul, ← iSup_apply, SimpleFunc.iSup_coe_eapprox hu]
    rw [hsup]
    refine iSup_le fun n ↦ (hsimple (SimpleFunc.eapprox u n)
      (SimpleFunc.eapprox_lt_top u n)).trans ?_
    gcongr
    refine eLpNorm_mono_eNorm (SimpleFunc.eapprox u n).measurable.aestronglyMeasurable fun x ↦ ?_
    change SimpleFunc.eapprox u n x ≤ u x
    have hux : u x = ⨆ k, SimpleFunc.eapprox u k x := by
      rw [← iSup_apply, SimpleFunc.iSup_coe_eapprox hu]
    rw [hux]
    exact le_iSup (fun k ↦ SimpleFunc.eapprox u k x) n
  let w : ℝ → ℝ := fun x ↦ (w_enn x).toReal
  have hw_meas : Measurable w := hw_enn_meas.ennreal_toReal
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ ENNReal.toReal_nonneg
  have hw_enorm : ∀ᵐ x ∂(volume.restrict K), ‖w x‖ₑ = w_enn x := by
    filter_upwards [hw_enn_lt_top] with x hx
    rw [Real.eNorm_eq_ofReal (hw_nn x), ENNReal.ofReal_toReal hx.ne]
  have hw_eLp : eLpNorm w (lpConjExp p) (volume.restrict K) ≤ ENNReal.ofReal M := by
    have heq : eLpNorm w (lpConjExp p) (volume.restrict K) =
        eLpNorm w_enn (lpConjExp p) (volume.restrict K) :=
      eLpNorm_congr_eNorm_ae hw_meas.aestronglyMeasurable hw_enn_meas.aestronglyMeasurable
        (by filter_upwards [hw_enorm] with x hx; exact hx)
    rw [heq]
    exact eLpNorm_le_of_lintegral_mul_le hK hp hw_enn_meas hM0 hlintegral_bound
  have hw_mem : MemLp w (lpConjExp p) (volume.restrict K) :=
    memLp_iff.mpr (lt_of_le_of_lt hw_eLp ENNReal.ofReal_lt_top)
  refine ⟨w, hw_mem, hw_meas, hw_nn, ?_⟩
  let ψ := weightedForm hp hw_mem
  have hψ_PA := weightedForm_mem_PA_Linfty hK hp (Filter.Eventually.of_forall hw_nn) hw_mem
  obtain ⟨_, hψL, hψR⟩ := continuous_form_of_mem_PA hψ_PA.2
  have hind_eq : ∀ (c₁ c₂ : ℂ) {E F : Set ℝ} (hE : MeasurableSet E) (hF : MeasurableSet F),
      φ (indicatorConstLp (ENNReal.ofReal p) hE (measure_ne_top _ _) c₁)
        (indicatorConstLp (ENNReal.ofReal p) hF (measure_ne_top _ _) c₂) =
      ψ (indicatorConstLp (ENNReal.ofReal p) hE (measure_ne_top _ _) c₁)
        (indicatorConstLp (ENNReal.ofReal p) hF (measure_ne_top _ _) c₂) := by
    intro c₁ c₂ E F hE hF
    have hsmul : ∀ (c : ℂ) (S : Set ℝ) (hS : MeasurableSet S),
        indicatorConstLp (ENNReal.ofReal p) hS (measure_ne_top _ _) c = c • ind S hS := by
      intro c S hS
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hS)
        (hμs := measure_ne_top _ _) (c := c),
        Lp.coeFn_smul c (ind S hS),
        indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hS)
        (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
      by_cases hx : x ∈ S <;> simp [hx]
    rw [hsmul c₁ E hE, hsmul c₂ F hF, sesquilinear_smul_right, sesquilinear_smul_right,
      map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply]
    congr 2
    rw [hind_inter E F hE hF, QA_apply_self_eq_re hφL.1, weightedForm_apply]
    have hpsi : (∫ x, (ind E hE) x * star ((ind F hF) x) * (w x : ℂ) ∂(volume.restrict K)) =
        ((∫ x in E ∩ F, w x ∂(volume.restrict K) : ℝ) : ℂ) := by
      have hae : (fun x ↦ (ind E hE) x * star ((ind F hF) x) * (w x : ℂ)) =ᵐ[volume.restrict K]
          fun x ↦ (((E ∩ F).indicator w x : ℝ) : ℂ) := by
        filter_upwards [indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hE)
          (hμs := measure_ne_top _ _) (c := (1 : ℂ)),
          indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hF)
          (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with x h1 h2
        rw [h1, h2]
        by_cases hxE : x ∈ E <;> by_cases hxF : x ∈ F <;> simp [hxE, hxF]
      rw [integral_congr_ae hae,
        show (∫ x, (((E ∩ F).indicator w x : ℝ) : ℂ) ∂(volume.restrict K)) =
          ((∫ x, (E ∩ F).indicator w x ∂(volume.restrict K) : ℝ) : ℂ) from integral_ofReal,
        integral_indicator (hE.inter hF)]
    rw [hpsi]
    congr 1
    have hν_EF := hν_apply (E ∩ F) (hE.inter hF)
    rw [← hwd, withDensity_apply _ (hE.inter hF)] at hν_EF
    have hl : ∫⁻ x in E ∩ F, w_enn x ∂(volume.restrict K) =
        ENNReal.ofReal (∫ x in E ∩ F, w x ∂(volume.restrict K)) := by
      have hw_int : IntegrableOn w (E ∩ F) (volume.restrict K) := by
        have h1 : Integrable w (volume.restrict K) :=
          memLp_one_iff_integrable.mp (hw_mem.mono_exponent (one_le_lpConjExp hp))
        exact h1.integrableOn
      rw [ofReal_integral_eq_lintegral_ofReal hw_int (Filter.Eventually.of_forall hw_nn)]
      refine setLIntegral_congr_fun_ae (hE.inter hF) ?_
      filter_upwards [hw_enn_lt_top] with x hx _
      rw [ENNReal.ofReal_toReal hx.ne]
    rw [hl] at hν_EF
    exact (ENNReal.ofReal_eq_ofReal_iff (QA_apply_self_re_nonneg hφL.1 _)
      (setIntegral_nonneg (hE.inter hF) fun x _ ↦ hw_nn x)).mp hν_EF.symm
  ext f g
  refine Lp.induction (E := ℂ) (p := ENNReal.ofReal p) (μ := volume.restrict K)
    ENNReal.ofReal_ne_top (fun f ↦ φ f g = ψ f g) ?_ ?_ ?_ f
  · intro c₁ E hE _
    refine Lp.induction (E := ℂ) (p := ENNReal.ofReal p) (μ := volume.restrict K)
      ENNReal.ofReal_ne_top
      (fun g ↦ φ (indicatorConstLp (ENNReal.ofReal p) hE (measure_ne_top _ _) c₁) g =
        ψ (indicatorConstLp (ENNReal.ofReal p) hE (measure_ne_top _ _) c₁) g)
      ?_ ?_ ?_ g
    · intro c₂ F hF _
      exact hind_eq c₁ c₂ hE hF
    · intro g₁ g₂ _ _ _ h1 h2
      simp only [map_add, h1, h2]
    · exact isClosed_eq (hcontR _) (hψR _)
  · intro f₁ f₂ _ _ _ h1 h2
    simp only [map_add, LinearMap.add_apply, h1, h2]
  · exact isClosed_eq (hcontL g) (hψL g)

/-- Example 6.4 (`main.tex:956-957`): full characterization of `ℳ = 𝒫_{C(K)}(L^p(K, m))` by
non-negative weights `w ∈ L^s(K, m)` with `s = p / (p - 2)` (`s = ∞` when `p = 2`). -/
theorem mem_PA_CK_iff {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    {φ : SesquilinearForm (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))} :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    φ ∈ PA (A₀ := CKSubmodule K p) ↔
      ∃ w : ℝ → ℝ, AEStronglyMeasurable w (volume.restrict K) ∧
        (∀ᵐ x ∂(volume.restrict K), 0 ≤ w x) ∧
        MemLp w (lpConjExp p) (volume.restrict K) ∧
        ∀ f g : Lp ℂ (ENNReal.ofReal p) (volume.restrict K),
          φ f g = ∫ x, f x * star (g x) * (w x : ℂ) ∂(volume.restrict K) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p
  constructor
  · intro hφ
    obtain ⟨w, hw, hw_meas, hw_nn, rfl⟩ := exists_weight_of_mem_PA_CK hK hp hφ
    exact ⟨w, hw_meas.aestronglyMeasurable, Filter.Eventually.of_forall hw_nn, hw,
      fun f g ↦ weightedForm_apply hp hw f g⟩
  · rintro ⟨w, _, hw_nn, hw, heq⟩
    have hφeq : φ = weightedForm hp hw := by ext f g; rw [weightedForm_apply]; exact heq f g
    rw [hφeq]
    exact weightedForm_mem_PA_CK hK hp hw_nn hw

/-- Equivalent characterization of `𝒫_{L^∞(K, m)}(L^p(K, m))` by non-negative `L^s(K, m)`
weights. -/
theorem mem_PA_Linfty_iff {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    {φ : SesquilinearForm (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))} :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    φ ∈ PA (A₀ := LinftySubmodule K p) ↔
      ∃ w : ℝ → ℝ, AEStronglyMeasurable w (volume.restrict K) ∧
        (∀ᵐ x ∂(volume.restrict K), 0 ≤ w x) ∧
        MemLp w (lpConjExp p) (volume.restrict K) ∧
        ∀ f g : Lp ℂ (ENNReal.ofReal p) (volume.restrict K),
          φ f g = ∫ x, f x * star (g x) * (w x : ℂ) ∂(volume.restrict K) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  dsimp only
  rw [← PA_CK_eq_PA_Linfty hK hp]
  exact mem_PA_CK_iff hK hp

/-- Uniqueness (a.e.) of the representing weight `w ∈ L^s(K, m)` for a weighted ips-form. -/
theorem weight_ae_eq_of_weightedForm_eq {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    {w₁ w₂ : ℝ → ℝ}
    (hw₁ : MemLp w₁ (lpConjExp p) (volume.restrict K))
    (hw₂ : MemLp w₂ (lpConjExp p) (volume.restrict K))
    (heq : weightedForm hp hw₁ = weightedForm hp hw₂) :
    w₁ =ᵐ[volume.restrict K] w₂ := by
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
  have h1 : Integrable w₁ (volume.restrict K) :=
    memLp_one_iff_integrable.mp (hw₁.mono_exponent (one_le_lpConjExp hp))
  have h2 : Integrable w₂ (volume.restrict K) :=
    memLp_one_iff_integrable.mp (hw₂.mono_exponent (one_le_lpConjExp hp))
  have hset : ∀ E : Set ℝ, MeasurableSet E →
      ∫ x in E, (w₁ x - w₂ x) ∂(volume.restrict K) = 0 := by
    intro E hE
    let f := indicatorConstLp (μ := volume.restrict K) (ENNReal.ofReal p) hE
      (measure_ne_top _ _) (1 : ℂ)
    have hval := congrArg (fun ψ : SesquilinearForm _ ↦ (ψ f f).re) heq
    simp only [weightedForm_apply] at hval
    have hfi : ∀ w : ℝ → ℝ, Integrable w (volume.restrict K) →
        (∫ x, f x * star (f x) * (w x : ℂ) ∂(volume.restrict K)).re =
          ∫ x in E, w x ∂(volume.restrict K) := fun w _ ↦ by
      have hae : (fun x ↦ f x * star (f x) * (w x : ℂ)) =ᵐ[volume.restrict K]
          fun x ↦ ((E.indicator w x : ℝ) : ℂ) := by
        filter_upwards [indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hE)
          (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with x hx
        rw [hx]; by_cases hxE : x ∈ E <;> simp [hxE]
      rw [integral_congr_ae hae,
        show (∫ x, ((E.indicator w x : ℝ) : ℂ) ∂(volume.restrict K)) =
          ((∫ x, E.indicator w x ∂(volume.restrict K) : ℝ) : ℂ) from integral_ofReal,
        Complex.ofReal_re, integral_indicator hE]
    rw [hfi w₁ h1, hfi w₂ h2] at hval
    rw [integral_sub h1.integrableOn h2.integrableOn, hval, sub_self]
  have hpos_zero : ∀ g : ℝ → ℝ, Integrable g (volume.restrict K) →
      (∀ E : Set ℝ, MeasurableSet E → ∫ x in E, g x ∂(volume.restrict K) = 0) →
      ∀ᵐ x ∂(volume.restrict K), g x ≤ 0 := fun g hg h0 ↦ by
    let E := {x | 0 < g x}
    have hE_null : NullMeasurableSet E (volume.restrict K) :=
      aestronglyMeasurable_const.nullMeasurableSet_lt hg.aestronglyMeasurable
    obtain ⟨E₀, hE₀_sub, hE₀_meas, hE₀_ae⟩ := hE_null.exists_measurable_subset_ae_eq
    have hnn : ∀ᵐ x ∂(volume.restrict K).restrict E₀, 0 ≤ g x := by
      filter_upwards [ae_restrict_mem hE₀_meas] with x hx
      exact le_of_lt (hE₀_sub hx)
    have hae0 : g =ᵐ[(volume.restrict K).restrict E₀] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hg.integrableOn).mp (h0 E₀ hE₀_meas)
    have hμE₀ : (volume.restrict K) E₀ = 0 := by
      have : ∀ᵐ x ∂(volume.restrict K), x ∉ E₀ := by
        rw [Filter.EventuallyEq, ae_restrict_iff' hE₀_meas] at hae0
        filter_upwards [hae0] with x hx hxE₀
        exact (ne_of_gt (hE₀_sub hxE₀)) (hx hxE₀)
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using this
    have hμE : (volume.restrict K) E = 0 := (measure_congr hE₀_ae.symm).trans hμE₀
    rw [ae_iff]
    simpa only [not_le] using hμE
  have hle1 := hpos_zero (fun x ↦ w₁ x - w₂ x) (h1.sub h2) hset
  have hle2 := hpos_zero (fun x ↦ w₂ x - w₁ x) (h2.sub h1) fun E hE ↦ by
    have : (fun x ↦ w₂ x - w₁ x) = fun x ↦ -(w₁ x - w₂ x) := by ext x; ring
    rw [this, integral_neg, hset E hE, neg_zero]
  filter_upwards [hle1, hle2] with x hx1 hx2
  linarith

/-! ## Part (a): Bounded Subsets of `ℳ` via Banach–Steinhaus -/

/-- The ball of radius `R` of weighted ips-forms in `L^s(K, m)` (`main.tex:961`). -/
def lpWeightBall {K : Set ℝ} (_hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) (R : ℝ) :
    Set (SesquilinearForm (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))) :=
  {φ | ∃ (w : ℝ → ℝ) (hw : MemLp w (lpConjExp p) (volume.restrict K)),
    (∀ᵐ x ∂(volume.restrict K), 0 ≤ w x) ∧
    eLpNorm w (lpConjExp p) (volume.restrict K) ≤ ENNReal.ofReal R ∧
    φ = weightedForm hp hw}

@[simp]
theorem mem_lpWeightBall_iff {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) {R : ℝ}
    {φ : SesquilinearForm (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))} :
    φ ∈ lpWeightBall hK hp R ↔
      ∃ (w : ℝ → ℝ) (hw : MemLp w (lpConjExp p) (volume.restrict K)),
        (∀ᵐ x ∂(volume.restrict K), 0 ≤ w x) ∧
        eLpNorm w (lpConjExp p) (volume.restrict K) ≤ ENNReal.ofReal R ∧
        φ = weightedForm hp hw := by
  rfl

theorem lpWeightBall_subset_PA_Linfty {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    (R : ℝ) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    lpWeightBall hK hp R ⊆ PA (A₀ := LinftySubmodule K p) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  dsimp only
  rintro φ ⟨w, hw, hw_nn, _, rfl⟩
  exact weightedForm_mem_PA_Linfty hK hp hw_nn hw

theorem isBoundedFormSet_lpWeightBall {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    {R : ℝ} (hR : 0 ≤ R) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    IsBoundedFormSet (PA (A₀ := LinftySubmodule K p)) (lpWeightBall hK hp R) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  refine ⟨lpWeightBall_subset_PA_Linfty hK hp R, fun f ↦ ⟨R * ‖f‖ ^ 2, ?_⟩⟩
  rintro _ ⟨φ, ⟨w, hw, _, hwR, rfl⟩, rfl⟩
  have hle := norm_integral_mul_star_mul_weight_le hp hw f f
  rw [← weightedForm_apply hp hw f f] at hle
  have htoReal : (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal ≤ R := by
    calc
      (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal
          ≤ (ENNReal.ofReal R).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hwR
      _ = R := ENNReal.toReal_ofReal hR
  calc
    (weightedForm hp hw f f).re ≤ ‖weightedForm hp hw f f‖ := Complex.re_le_norm _
    _ ≤ ‖f‖ * ‖f‖ * (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal := hle
    _ = (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal * ‖f‖ ^ 2 := by ring
    _ ≤ R * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right htoReal (sq_nonneg _)

/-- Helper: given a continuous `L^{p/2}` functional induced by a weight `w ∈ L^s`, its operator
norm controls `eLpNorm w s`. -/
private noncomputable def weightFunctional {K : Set ℝ} {p : ℝ} (hp : 2 ≤ p)
    {w : ℝ → ℝ} (hw : MemLp w (lpConjExp p) (volume.restrict K)) :
    let _ : Fact (1 ≤ ENNReal.ofReal (p / 2)) := ⟨one_le_ofReal_half_of_two_le hp⟩
    Lp ℂ (ENNReal.ofReal (p / 2)) (volume.restrict K) →L[ℂ] ℂ :=
  let _ : Fact (1 ≤ ENNReal.ofReal (p / 2)) := ⟨one_le_ofReal_half_of_two_le hp⟩
  let _ : ENNReal.HolderTriple (ENNReal.ofReal (p / 2)) (lpConjExp p) 1 :=
    holderTriple_half_conj_one hp
  have hwC : MemLp (fun x ↦ (w x : ℂ)) (lpConjExp p) (volume.restrict K) :=
    memLp_ofReal_complex hw
  have hint : ∀ u : Lp ℂ (ENNReal.ofReal (p / 2)) (volume.restrict K),
      Integrable (fun x ↦ u x * (w x : ℂ)) (volume.restrict K) := fun u ↦
    memLp_one_iff_integrable.mp ((Lp.memLp u).fun_mul hwC)
  have hbound : ∀ u : Lp ℂ (ENNReal.ofReal (p / 2)) (volume.restrict K),
      ‖∫ x, u x * (w x : ℂ) ∂(volume.restrict K)‖ ≤
        (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal * ‖u‖ := fun u ↦ by
    have heLp : eLpNorm (fun x ↦ u x * (w x : ℂ)) 1 (volume.restrict K) ≤
        eLpNorm (u : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K) *
          eLpNorm w (lpConjExp p) (volume.restrict K) := by
      have hle := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := ENNReal.ofReal (p / 2))
        (q := lpConjExp p) (r := 1)
        (fun (a : ℂ) (b : ℝ) ↦ a * (b : ℂ)) 1
        (continuous_mul.comp
          (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)))
        (Lp.aestronglyMeasurable u) hw.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by simp)
      simpa using hle
    have hlt : eLpNorm (u : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K) *
        eLpNorm w (lpConjExp p) (volume.restrict K) < ∞ :=
      ENNReal.mul_lt_top (Lp.eLpNorm_lt_top u) (memLp_iff.mp hw)
    calc
      ‖∫ x, u x * (w x : ℂ) ∂(volume.restrict K)‖
          ≤ ∫ x, ‖u x * (w x : ℂ)‖ ∂(volume.restrict K) := norm_integral_le_integral_norm _
      _ = (∫⁻ x, ‖u x * (w x : ℂ)‖ₑ ∂(volume.restrict K)).toReal :=
            integral_norm_eq_lintegral_eNorm (hint u).aestronglyMeasurable
      _ = (eLpNorm (fun x ↦ u x * (w x : ℂ)) 1 (volume.restrict K)).toReal := by
            rw [eLpNorm_one_eq_lintegral_eNorm (hint u).aestronglyMeasurable]
      _ ≤ (eLpNorm (u : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K) *
            eLpNorm w (lpConjExp p) (volume.restrict K)).toReal :=
            ENNReal.toReal_mono hlt.ne heLp
      _ = (eLpNorm (u : ℝ → ℂ) (ENNReal.ofReal (p / 2)) (volume.restrict K)).toReal *
            (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal := ENNReal.toReal_mul
      _ = (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal * ‖u‖ := by
            rw [Lp.norm_def, mul_comm]
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x, u x * (w x : ℂ) ∂(volume.restrict K)
      map_add' := fun u₁ u₂ ↦ by
        have hae : (fun x ↦ (u₁ + u₂ : Lp ℂ _ _) x * (w x : ℂ)) =ᵐ[volume.restrict K]
            fun x ↦ u₁ x * (w x : ℂ) + u₂ x * (w x : ℂ) := by
          filter_upwards [Lp.coeFn_add u₁ u₂] with x hx
          rw [hx, Pi.add_apply, add_mul]
        rw [integral_congr_ae hae, integral_add (hint u₁) (hint u₂)]
      map_smul' := fun c u ↦ by
        have hae : (fun x ↦ (c • u : Lp ℂ _ _) x * (w x : ℂ)) =ᵐ[volume.restrict K]
            fun x ↦ c • (u x * (w x : ℂ)) := by
          filter_upwards [Lp.coeFn_smul c u] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
        rw [integral_congr_ae hae, integral_smul, RingHom.id_apply] }
    (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal
    hbound

private lemma weightFunctional_apply {K : Set ℝ} {p : ℝ} (hp : 2 ≤ p)
    {w : ℝ → ℝ} (hw : MemLp w (lpConjExp p) (volume.restrict K))
    (u : Lp ℂ (ENNReal.ofReal (p / 2)) (volume.restrict K)) :
    let _ : Fact (1 ≤ ENNReal.ofReal (p / 2)) := ⟨one_le_ofReal_half_of_two_le hp⟩
    weightFunctional hp hw u = ∫ x, u x * (w x : ℂ) ∂(volume.restrict K) :=
  rfl

/-- Example 6.4(a) (`main.tex:961`): a subset `ℱ ⊆ ℳ` is bounded (`IsBoundedFormSet`) if and only
if it is contained in an `L^s(K, m)` ball centered at `0`. -/
theorem isBoundedFormSet_PA_iff {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    {F : Set (SesquilinearForm (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)))} :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    IsBoundedFormSet (PA (A₀ := LinftySubmodule K p)) F ↔
      ∃ R : ℝ, 0 ≤ R ∧ F ⊆ lpWeightBall hK hp R := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ : Fact (1 ≤ ENNReal.ofReal (p / 2)) := ⟨one_le_ofReal_half_of_two_le hp⟩
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  let _ : ENNReal.HolderTriple (ENNReal.ofReal (p / 2)) (lpConjExp p) 1 :=
    holderTriple_half_conj_one hp
  constructor
  · intro hF
    have hchoose : ∀ φ : F, ∃ (w : ℝ → ℝ) (hw : MemLp w (lpConjExp p) (volume.restrict K)),
        Measurable w ∧ (∀ x, 0 ≤ w x) ∧ φ.1 = weightedForm hp hw := fun φ ↦ by
      have hφCK :
          let _ := unitalQuasiStarAlgebra_CK hK p
          φ.1 ∈ PA (A₀ := CKSubmodule K p) := by
        dsimp only; rw [PA_CK_eq_PA_Linfty hK hp]; exact hF.1 φ.2
      exact exists_weight_of_mem_PA_CK hK hp hφCK
    choose w hw hw_meas hw_nn hφ_eq using hchoose
    let T : F → Lp ℂ (ENNReal.ofReal (p / 2)) (volume.restrict K) →L[ℂ] ℂ :=
      fun φ ↦ weightFunctional hp (hw φ)
    have hpt_bd : ∀ u : Lp ℂ (ENNReal.ofReal (p / 2)) (volume.restrict K),
        ∃ C : ℝ, ∀ φ : F, ‖T φ u‖ ≤ C := by
      intro u
      have hu_mem : MemLp (fun x ↦ ((Real.sqrt ‖u x‖ : ℝ) : ℂ)) (ENNReal.ofReal p)
          (volume.restrict K) := by
        have haesm : AEStronglyMeasurable (fun x ↦ ((Real.sqrt ‖u x‖ : ℝ) : ℂ))
            (volume.restrict K) :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable
            (Real.continuous_sqrt.comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable u).norm)
        refine memLp_iff.mpr ?_
        have hp0 : 0 < p := by linarith
        have hp2 : 0 < p / 2 := by linarith
        rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top haesm,
          eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp0.le]
        have heq_int : ∫⁻ x, ‖((Real.sqrt ‖u x‖ : ℝ) : ℂ)‖ₑ ^ p ∂(volume.restrict K) =
            ∫⁻ x, ‖u x‖ₑ ^ (p / 2) ∂(volume.restrict K) := by
          refine lintegral_congr fun x ↦ ?_
          rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp0.le,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp2.le]
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _)]
          congr 1; ring
        rw [heq_int]
        have hu_lt := Lp.eLpNorm_lt_top u
        rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp2).ne' ENNReal.ofReal_ne_top
          (Lp.aestronglyMeasurable u), eLpNorm'_eq_lintegral_eNorm,
          ENNReal.toReal_ofReal hp2.le] at hu_lt
        have hlt_int : ∫⁻ x, ‖u x‖ₑ ^ (p / 2) ∂(volume.restrict K) < ∞ := by
          by_contra htop
          rw [not_lt, top_le_iff] at htop
          rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hu_lt
          exact lt_irrefl _ hu_lt
        exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt_int.ne
      let f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K) := hu_mem.toLp _
      obtain ⟨C, hC⟩ := hF.2 f
      refine ⟨C, fun φ ↦ ?_⟩
      have hT_le : ‖T φ u‖ ≤ (φ.1 f f).re := by
        rw [weightFunctional_apply, hφ_eq φ, weightedForm_self_re]
        have hf_norm : (fun x ↦ ‖f x‖ ^ 2 * w φ x) =ᵐ[volume.restrict K]
            fun x ↦ ‖u x‖ * w φ x := by
          filter_upwards [hu_mem.coeFn_toLp] with x hx
          rw [hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (norm_nonneg _)]
        rw [integral_congr_ae hf_norm]
        calc
          ‖∫ x, u x * (w φ x : ℂ) ∂(volume.restrict K)‖
              ≤ ∫ x, ‖u x * (w φ x : ℂ)‖ ∂(volume.restrict K) := norm_integral_le_integral_norm _
          _ = ∫ x, ‖u x‖ * w φ x ∂(volume.restrict K) := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
              dsimp only
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn φ x)]
      exact hT_le.trans (hC ⟨φ.1, φ.2, rfl⟩)
    obtain ⟨R₀, hR₀⟩ := banach_steinhaus hpt_bd
    let R := max R₀ 0
    refine ⟨R, le_max_right _ _, fun φ hφF ↦ ?_⟩
    let φ' : F := ⟨φ, hφF⟩
    refine ⟨w φ', hw φ', Filter.Eventually.of_forall (hw_nn φ'), ?_, hφ_eq φ'⟩
    have hw_enorm : ∀ x, ‖w φ' x‖ₑ = ENNReal.ofReal (w φ' x) := fun x ↦
      Real.eNorm_eq_ofReal (hw_nn φ' x)
    have hweq : eLpNorm (w φ') (lpConjExp p) (volume.restrict K) =
        eLpNorm (fun x ↦ ENNReal.ofReal (w φ' x)) (lpConjExp p) (volume.restrict K) :=
      eLpNorm_congr_eNorm_ae (hw_meas φ').aestronglyMeasurable
        (ENNReal.continuous_ofReal.measurable.comp (hw_meas φ')).aestronglyMeasurable
        (Filter.Eventually.of_forall hw_enorm)
    rw [hweq]
    refine eLpNorm_le_of_lintegral_mul_le hK hp
      (ENNReal.continuous_ofReal.measurable.comp (hw_meas φ')) (le_max_right _ _) ?_
    intro u hu ⟨B, hB⟩
    have hu_lt : ∀ x, u x < ∞ := fun x ↦ lt_of_le_of_lt (hB x) ENNReal.coe_lt_top
    have hu_toReal_le : ∀ x, (u x).toReal ≤ (B : ℝ) := fun x ↦
      (ENNReal.toReal_mono ENNReal.coe_ne_top (hB x)).trans_eq (ENNReal.coe_toReal B)
    have hu_real_mem : MemLp (fun x ↦ (u x).toReal) (ENNReal.ofReal (p / 2)) (volume.restrict K) :=
      MemLp.of_bound hu.ennreal_toReal.aestronglyMeasurable (B : ℝ)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]; exact hu_toReal_le x)
    have hu_mem : MemLp (fun x ↦ ((u x).toReal : ℂ)) (ENNReal.ofReal (p / 2))
        (volume.restrict K) := memLp_ofReal_complex hu_real_mem
    let uL : Lp ℂ (ENNReal.ofReal (p / 2)) (volume.restrict K) := hu_mem.toLp _
    have huL_norm : ENNReal.ofReal ‖uL‖ =
        eLpNorm u (ENNReal.ofReal (p / 2)) (volume.restrict K) := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top uL)]
      refine eLpNorm_congr_eNorm_ae (Lp.aestronglyMeasurable uL) hu.aestronglyMeasurable ?_
      filter_upwards [hu_mem.coeFn_toLp] with x hx
      rw [hx]
      change ‖((u x).toReal : ℂ)‖ₑ = u x
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hu_lt x).ne]
    have hprod_int : Integrable (fun x ↦ (u x).toReal * w φ' x) (volume.restrict K) :=
      memLp_one_iff_integrable.mp (hu_real_mem.fun_mul (hw φ'))
    have hlint_eq : ∫⁻ x, u x * ENNReal.ofReal (w φ' x) ∂(volume.restrict K) =
        ENNReal.ofReal (∫ x, (u x).toReal * w φ' x ∂(volume.restrict K)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hprod_int
        (Filter.Eventually.of_forall fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hw_nn φ' x))]
      refine lintegral_congr fun x ↦ ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hu_lt x).ne]
    have hT_eq : T φ' uL = ((∫ x, (u x).toReal * w φ' x ∂(volume.restrict K) : ℝ) : ℂ) := by
      rw [weightFunctional_apply]
      have hae : (fun x ↦ uL x * (w φ' x : ℂ)) =ᵐ[volume.restrict K]
          fun x ↦ (((u x).toReal * w φ' x : ℝ) : ℂ) := by
        filter_upwards [hu_mem.coeFn_toLp] with x hx
        rw [hx, Complex.ofReal_mul]
      rw [integral_congr_ae hae]
      exact integral_ofReal
    have hval_le : ∫ x, (u x).toReal * w φ' x ∂(volume.restrict K) ≤ R * ‖uL‖ := by
      calc
        ∫ x, (u x).toReal * w φ' x ∂(volume.restrict K)
            = (T φ' uL).re := by rw [hT_eq, Complex.ofReal_re]
        _ ≤ ‖T φ' uL‖ := Complex.re_le_norm _
        _ ≤ ‖T φ'‖ * ‖uL‖ := ContinuousLinearMap.le_opNorm (T φ') uL
        _ ≤ R * ‖uL‖ :=
            mul_le_mul_of_nonneg_right ((hR₀ φ').trans (le_max_left _ _)) (norm_nonneg uL)
    change ∫⁻ x, u x * ENNReal.ofReal (w φ' x) ∂(volume.restrict K) ≤ _
    rw [hlint_eq, ← huL_norm, ← ENNReal.ofReal_mul (le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal hval_le
  · rintro ⟨R, hR, hsub⟩
    exact isBoundedFormSet_subset hsub (isBoundedFormSet_lpWeightBall hK hp hR)

/-! ## Part (b): `τ^𝔉 = τ^𝔉_*` Coincides with the `L^p(K, m)` Norm Topology -/

/-- Example 6.4(b) (`main.tex:962-963`): on the unit `L^s` weight ball `B₁`, `p^{B₁}(f) = ‖f‖_p`. -/
theorem pUpperVal_unitBall_eq_norm {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    (f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    pUpperVal (lpWeightBall hK hp 1) f = ‖f‖ := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  have hB_bdd : IsBoundedFormSet (PA (A₀ := LinftySubmodule K p)) (lpWeightBall hK hp 1) :=
    isBoundedFormSet_lpWeightBall hK hp zero_le_one
  apply le_antisymm
  · refine pUpperVal_le (norm_nonneg f) ?_
    rintro φ ⟨w, hw, _, hw1, rfl⟩
    have hle := norm_integral_mul_star_mul_weight_le hp hw f f
    rw [← weightedForm_apply hp hw f f] at hle
    have htoReal : (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hw1
    have hre : (weightedForm hp hw f f).re ≤ ‖f‖ ^ 2 := by
      calc
        (weightedForm hp hw f f).re ≤ ‖weightedForm hp hw f f‖ := Complex.re_le_norm _
        _ ≤ ‖f‖ * ‖f‖ * (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal := hle
        _ ≤ ‖f‖ * ‖f‖ * 1 := by nlinarith [norm_nonneg f]
        _ = ‖f‖ ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hre).trans_eq (Real.sqrt_sq (norm_nonneg f))
  · by_cases hf0 : f = 0
    · subst hf0; rw [norm_zero]; exact pUpperVal_nonneg _ _
    · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      by_cases h2 : p = 2
      · subst h2
        have hw_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (lpConjExp 2) (volume.restrict K) := by
          rw [lpConjExp_two]; exact memLp_const (1 : ℝ)
        have hw_norm : eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) (lpConjExp 2) (volume.restrict K) ≤
            ENNReal.ofReal 1 := by
          rw [lpConjExp_two, eLpNorm_exponent_top aestronglyMeasurable_const]
          exact eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun _ ↦ by simp)
        have hmem : weightedForm (le_refl 2) hw_mem ∈ lpWeightBall hK (le_refl 2) 1 :=
          ⟨fun _ ↦ 1, hw_mem, Filter.Eventually.of_forall fun _ ↦ zero_le_one, hw_norm, rfl⟩
        have hval : (weightedForm (le_refl 2) hw_mem f f).re = ‖f‖ ^ 2 := by
          rw [weightedForm_self_re]
          simp only [mul_one]
          have hsq : ∫ x, ‖f x‖ ^ 2 ∂(volume.restrict K) =
              (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂(volume.restrict K)).toReal := by
            have hint : Integrable (fun x ↦ ‖f x‖ ^ 2) (volume.restrict K) :=
              (integrable_mul_star_mul_weight (le_refl 2) hw_mem f f).norm.congr
                (Filter.Eventually.of_forall fun x ↦ by simp [sq])
            rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
              ofReal_integral_eq_lintegral_ofReal hint
                (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
            congr 1; refine lintegral_congr fun x ↦ ?_
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
              Real.rpow_two]
          rw [hsq, Lp.norm_def,
            eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable f),
            eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal (by norm_num),
            ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
        calc
          ‖f‖ = Real.sqrt (‖f‖ ^ 2) := (Real.sqrt_sq hf_pos.le).symm
          _ = Real.sqrt (weightedForm (le_refl 2) hw_mem f f).re := by rw [hval]
          _ ≤ pUpperVal (lpWeightBall hK (le_refl 2) 1) f := le_pUpperVal hB_bdd hmem f
      · have hlt : 2 < p := lt_of_le_of_ne hp (Ne.symm h2)
        let s : ℝ := p / (p - 2)
        have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
        have hp_pos : 0 < p := by linarith
        have hpm2_pos : 0 < p - 2 := by linarith
        let w : ℝ → ℝ := fun x ↦ ‖f x‖ ^ (p - 2) / ‖f‖ ^ (p - 2)
        have hw_aesm : AEStronglyMeasurable w (volume.restrict K) :=
          ((continuous_id.rpow_const (fun _ ↦ Or.inr hpm2_pos.le)).div_const
            (‖f‖ ^ (p - 2))).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).norm
        have hw_nn : ∀ x, 0 ≤ w x := fun x ↦
          div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hf_pos.le _)
        have hf_int_eq : (∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.restrict K)) = ENNReal.ofReal (‖f‖ ^ p) := by
          have hnorm := Lp.norm_def f
          rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
            (Lp.aestronglyMeasurable f), eLpNorm'_eq_lintegral_eNorm,
            ENNReal.toReal_ofReal hp_pos.le] at hnorm
          have hlt_top := Lp.eLpNorm_lt_top f
          rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
            (Lp.aestronglyMeasurable f), eLpNorm'_eq_lintegral_eNorm,
            ENNReal.toReal_ofReal hp_pos.le] at hlt_top
          rw [hnorm, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
            ENNReal.ofReal_toReal hlt_top.ne, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
        have hw_eLp : eLpNorm w (lpConjExp p) (volume.restrict K) = 1 := by
          rw [lpConjExp_of_gt_two hlt,
            eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hs_pos).ne' ENNReal.ofReal_ne_top hw_aesm,
            eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hs_pos.le]
          have hpt : ∀ x, ‖w x‖ₑ ^ s =
              ENNReal.ofReal (‖f‖ ^ p)⁻¹ * ‖f x‖ₑ ^ p := fun x ↦ by
            rw [Real.eNorm_eq_ofReal (hw_nn x),
              ENNReal.ofReal_rpow_of_nonneg (hw_nn x) hs_pos.le,
              Real.div_rpow (Real.rpow_nonneg (norm_nonneg _) _)
                (Real.rpow_nonneg hf_pos.le _) s,
              ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hf_pos.le,
              show (p - 2) * s = p by dsimp [s]; field_simp [hpm2_pos.ne'],
              div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
          simp_rw [hpt]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hf_int_eq,
            ← ENNReal.ofReal_mul (by positivity),
            inv_mul_cancel₀ (Real.rpow_pos_of_pos hf_pos p).ne', ENNReal.ofReal_one,
            ENNReal.one_rpow]
        have hw_mem : MemLp w (lpConjExp p) (volume.restrict K) :=
          memLp_iff.mpr (by rw [hw_eLp]; exact ENNReal.one_lt_top)
        have hmem : weightedForm hp hw_mem ∈ lpWeightBall hK hp 1 :=
          ⟨w, hw_mem, Filter.Eventually.of_forall hw_nn, by rw [hw_eLp, ENNReal.ofReal_one], rfl⟩
        have hval : (weightedForm hp hw_mem f f).re = ‖f‖ ^ 2 := by
          rw [weightedForm_self_re]
          have hint : Integrable (fun x ↦ ‖f x‖ ^ 2 * w x) (volume.restrict K) := by
            have := (integrable_mul_star_mul_weight hp hw_mem f f).norm
            refine this.congr (Filter.Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (hw_nn x), sq]
          have hnn : ∀ x, 0 ≤ ‖f x‖ ^ 2 * w x := fun x ↦ mul_nonneg (sq_nonneg _) (hw_nn x)
          have htoReal : ∫ x, ‖f x‖ ^ 2 * w x ∂(volume.restrict K) =
              (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 * w x) ∂(volume.restrict K)).toReal := by
            rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
              ENNReal.toReal_ofReal (integral_nonneg hnn)]
          rw [htoReal]
          have hpt : ∀ x, ENNReal.ofReal (‖f x‖ ^ 2 * w x) =
              ENNReal.ofReal (‖f‖ ^ (p - 2))⁻¹ * ‖f x‖ₑ ^ p := fun x ↦ by
            have hr : ‖f x‖ ^ 2 * w x = (‖f‖ ^ (p - 2))⁻¹ * ‖f x‖ ^ p := by
              dsimp [w]
              rw [mul_div_assoc', div_eq_inv_mul, ← Real.rpow_two ‖f x‖,
                ← Real.rpow_add' (norm_nonneg _) (by linarith)]
              congr 2; ring
            rw [hr, ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
          simp_rw [hpt]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hf_int_eq,
            ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
          rw [← div_eq_inv_mul, ← Real.rpow_sub hf_pos, show p - (p - 2) = 2 by ring, Real.rpow_two]
        calc
          ‖f‖ = Real.sqrt (‖f‖ ^ 2) := (Real.sqrt_sq hf_pos.le).symm
          _ = Real.sqrt (weightedForm hp hw_mem f f).re := by rw [hval]
          _ ≤ pUpperVal (lpWeightBall hK hp 1) f := le_pUpperVal hB_bdd hmem f

/-- Every weighted ips-form is invariant under `star` on the diagonal, hence `p^ℱ_* = p^ℱ` on
every subset `ℱ ⊆ ℳ`. -/
theorem pStarVal_eq_pUpperVal_of_subset_PA {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    {F : Set (SesquilinearForm (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)))}
    (hF :
      let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
      let _ := unitalQuasiStarAlgebra_Linfty hK p
      F ⊆ PA (A₀ := LinftySubmodule K p))
    (f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) :
    pStarVal F f = pUpperVal F f := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  have hstar_eq : pUpperVal F (star f) = pUpperVal F f := by
    rw [pUpperVal_def, pUpperVal_def]
    congr 1; ext r
    constructor <;> rintro ⟨φ, hφ, rfl⟩ <;> refine ⟨φ, hφ, ?_⟩
    · rcases (mem_PA_Linfty_iff hK hp).mp (hF hφ) with ⟨w, _, _, _, hform⟩
      dsimp only
      congr 2
      rw [hform (star f) (star f), hform f f]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_starLp f] with x hx
      rw [hx, star_star, mul_comm (star (f x))]
    · rcases (mem_PA_Linfty_iff hK hp).mp (hF hφ) with ⟨w, _, _, _, hform⟩
      dsimp only
      congr 2
      rw [hform f f, hform (star f) (star f)]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_starLp f] with x hx
      rw [hx, star_star, mul_comm (star (f x))]
  rw [pStarVal_def, hstar_eq, max_self]

/-- Example 6.4(b) (`main.tex:962`): `τ^𝔉_* = τ^𝔉` on `(L^p(K, m), L^∞(K, m))`. -/
theorem tauFormStarTopology_eq_tauFormUpperTopology_Lp {K : Set ℝ} (hK : IsCompact K)
    {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    let M := PA (A₀ := LinftySubmodule K p)
    let hM : M ⊆ QA (A₀ := LinftySubmodule K p) := fun _ h ↦ h.1
    tauFormStarTopology (A₀ := LinftySubmodule K p) M hM =
      tauFormUpperTopology (A₀ := LinftySubmodule K p) M hM := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  let M := PA (A₀ := LinftySubmodule K p)
  have hM : M ⊆ QA (A₀ := LinftySubmodule K p) := fun _ h ↦ h.1
  apply le_antisymm (tauFormStarTopology_le_tauFormUpperTopology M hM)
  refine continuous_id_iff_le.mp (WithSeminorms.continuous_of_isBounded
    (withSeminorms_tauFormUpper M hM) (withSeminorms_tauFormStar M hM)
    (LinearMap.id : _ →ₗ[ℂ] _) fun F ↦ ⟨{F}, 1, fun a ↦ ?_⟩)
  simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.id_apply,
    tauFormUpperSeminorms_apply, tauFormStarSeminorms_apply, pUpperSeminorm_apply,
    pStarSeminorm_apply]
  rw [pStarVal_eq_pUpperVal_of_subset_PA hK hp F.2.1]

/-- Example 6.4(b) (`main.tex:962-963`): `τ^𝔉` coincides with the `L^p(K, m)` norm topology. -/
theorem tauFormUpperTopology_eq_normTopology_Lp {K : Set ℝ} (hK : IsCompact K)
    {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    let M := PA (A₀ := LinftySubmodule K p)
    let hM : M ⊆ QA (A₀ := LinftySubmodule K p) := fun _ h ↦ h.1
    tauFormUpperTopology (A₀ := LinftySubmodule K p) M hM =
      (inferInstance : TopologicalSpace (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  let M := PA (A₀ := LinftySubmodule K p)
  have hM : M ⊆ QA (A₀ := LinftySubmodule K p) := fun _ h ↦ h.1
  have hnorm : WithSeminorms (fun _ : Unit ↦
      normSeminorm ℂ (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))) :=
    norm_withSeminorms ℂ (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
  apply le_antisymm
  · refine continuous_id_iff_le.mp (WithSeminorms.continuous_of_isBounded
      (withSeminorms_tauFormUpper M hM) hnorm (LinearMap.id : _ →ₗ[ℂ] _) fun _ ↦ ?_)
    let B₁ : BoundedFormSets M :=
      ⟨lpWeightBall hK hp 1, isBoundedFormSet_lpWeightBall hK hp zero_le_one⟩
    refine ⟨{B₁}, 1, fun a ↦ ?_⟩
    simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.id_apply,
      coe_normSeminorm, tauFormUpperSeminorms_apply, pUpperSeminorm_apply]
    exact (pUpperVal_unitBall_eq_norm hK hp a).ge
  · refine continuous_id_iff_le.mp (WithSeminorms.continuous_of_isBounded
      hnorm (withSeminorms_tauFormUpper M hM) (LinearMap.id : _ →ₗ[ℂ] _) fun F ↦ ?_)
    obtain ⟨R, hR, hsub⟩ := (isBoundedFormSet_PA_iff hK hp).mp F.2
    refine ⟨{()}, ⟨Real.sqrt R, Real.sqrt_nonneg R⟩, fun a ↦ ?_⟩
    simp only [Finset.sup_singleton, Seminorm.comp_apply, LinearMap.id_apply,
      tauFormUpperSeminorms_apply, pUpperSeminorm_apply]
    change pUpperVal F.1 a ≤ Real.sqrt R * ‖a‖
    refine pUpperVal_le (by positivity) fun φ hφ ↦ ?_
    rcases hsub hφ with ⟨w, hw, _, hwR, rfl⟩
    have hle := norm_integral_mul_star_mul_weight_le hp hw a a
    rw [← weightedForm_apply hp hw a a] at hle
    have htoReal : (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal ≤ R :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hwR).trans_eq (ENNReal.toReal_ofReal hR)
    have hre : (weightedForm hp hw a a).re ≤ R * ‖a‖ ^ 2 := by
      calc
        (weightedForm hp hw a a).re ≤ ‖weightedForm hp hw a a‖ := Complex.re_le_norm _
        _ ≤ ‖a‖ * ‖a‖ * (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal := hle
        _ = (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal * ‖a‖ ^ 2 := by ring
        _ ≤ R * ‖a‖ ^ 2 := mul_le_mul_of_nonneg_right htoReal (sq_nonneg _)
    calc
      Real.sqrt (weightedForm hp hw a a).re ≤ Real.sqrt (R * ‖a‖ ^ 2) := Real.sqrt_le_sqrt hre
      _ = Real.sqrt R * ‖a‖ := by rw [Real.sqrt_mul hR, Real.sqrt_sq (norm_nonneg a)]

/-- Example 6.4(b) (`main.tex:962-963`): `τ^𝔉_*` coincides with the `L^p(K, m)` norm topology. -/
theorem tauFormStarTopology_eq_normTopology_Lp {K : Set ℝ} (hK : IsCompact K)
    {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    let M := PA (A₀ := LinftySubmodule K p)
    let hM : M ⊆ QA (A₀ := LinftySubmodule K p) := fun _ h ↦ h.1
    tauFormStarTopology (A₀ := LinftySubmodule K p) M hM =
      (inferInstance : TopologicalSpace (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  exact (tauFormStarTopology_eq_tauFormUpperTopology_Lp hK hp).trans
    (tauFormUpperTopology_eq_normTopology_Lp hK hp)

/-- The canonical additive uniformity of `τ^𝔉_*` coincides with the `L^p(K, m)` metric
uniformity. -/
theorem tauFormStarUniformSpace_eq_normUniformSpace_Lp {K : Set ℝ} (hK : IsCompact K)
    {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    let M := PA (A₀ := LinftySubmodule K p)
    let hM : M ⊆ QA (A₀ := LinftySubmodule K p) := fun _ h ↦ h.1
    tauFormStarUniformSpace (A₀ := LinftySubmodule K p) M hM =
      (inferInstance : UniformSpace (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  let M := PA (A₀ := LinftySubmodule K p)
  have hM : M ⊆ QA (A₀ := LinftySubmodule K p) := fun _ h ↦ h.1
  dsimp only
  rw [← IsUniformAddGroup.rightUniformSpace_eq
    (G := Lp ℂ (ENNReal.ofReal p) (volume.restrict K))]
  apply UniformSpace.ext
  rw [uniformity_tauFormStarUniformSpace M hM, tauFormStarTopology_eq_normTopology_Lp hK hp]
  simpa [sub_eq_add_neg] using
    (uniformity_eq_comap_nhds_zero' (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))).symm

end Papers.arxiv_2304_05725

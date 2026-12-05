module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Henry W. J. Reeve,
   Timothy I. Cannings, Richard J. Samworth, "Isotonic subgroup selection", arXiv:2305.04852
   (v1), https://arxiv.org/abs/2305.04852. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2305_04852.MeijerGoemanDefs

/-!
# Worst-Case Law `P_{q, M}` and DAG Bottleneck Analysis for the Meijer–Goeman Procedure

This module formalizes the first half of Appendix C.2 of Müller, Reeve, Cannings, and Samworth
(`arXiv:2305.04852v1`), proved under standard Lean axioms:

1. Support, monotonicity, superlevel-set geometry, and membership of the worst-case distribution
   `P_{q, M}` (`mgLaw`) in `classMon d σ ∩ classReg d τ γ lam θ`
   (`lemma_negativeMG_distribution`, Lemma 26).
2. The deterministic DAG budget-bottleneck lemma (`lemma_negativeMG_problematic_setup`, Lemma 31)
   showing that at most `α / 2^(q - 1)` α-budget enters the continuous box `A`, together with both
   the direct disjointness consequence for the all-parent variant (`ω = 0`,
   `lemma_negativeMG_problematic_setup_allParent`), the upper-set containment form valid for both
   `ω = 0` and `ω = 1` (`lemma_negativeMG_problematic_setup_subset_upper`), and an explicit
   5-point counterexample to literal set disjointness when `ω = 1`
   (`not_disjoint_rMG_anyParent_counterexample`).

## Main declarations

* `Papers.«arxiv-2305.04852».support_mgMarginal`,
  `Papers.«arxiv-2305.04852».monotone_mgRegFun`,
  `Papers.«arxiv-2305.04852».superLevelSet_mgRegFun`,
  `Papers.«arxiv-2305.04852».superLevelSet_add_mgRegFun`,
  `Papers.«arxiv-2305.04852».lemma_negativeMG_distribution`:
  support of `mgMarginal`, superlevel sets of `mgRegFun`, and Lemma 26.
* `Papers.«arxiv-2305.04852».exists_mgLastAtomIdx`,
  `Papers.«arxiv-2305.04852».lemma_negativeMG_problematic_setup`,
  `Papers.«arxiv-2305.04852».lemma_negativeMG_problematic_setup_allParent`,
  `Papers.«arxiv-2305.04852».lemma_negativeMG_problematic_setup_subset_upper`,
  `Papers.«arxiv-2305.04852».not_disjoint_rMG_anyParent_counterexample`:
  deterministic bottleneck Lemma 31 and the `ω = 0` vs. `ω = 1` ancestor distinction.
-/

public section

namespace Papers.arxiv_2305_04852

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Appendix C.2 Regression Function, Law `P_{q, M}`, and Lemma 26 -/

private lemma mg_closedBall_inter_mgBoxA {d : ℕ} {x : Fin d → ℝ} {r : ℝ} (hr0 : 0 ≤ r) :
    Metric.closedBall x r ∩ mgBoxA d =
      Set.pi Set.univ (fun l : Fin d ↦
        Set.Icc (max (x l - r) (mgOriginA d l)) (min (x l + r) (mgOriginA d l + 1 / 2))) := by
  ext y
  rw [Set.mem_inter_iff, ← supClosedBall_def, mem_supClosedBall_iff hr0, mem_mgBoxA_iff]
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left, max_le_iff,
    le_min_iff, abs_sub_le_iff]
  exact ⟨fun ⟨h1, h2⟩ l ↦
      ⟨⟨by linarith [(h1 l).2], (h2 l).1⟩, ⟨by linarith [(h1 l).1], (h2 l).2⟩⟩,
    fun h ↦ ⟨fun l ↦ ⟨by linarith [(h l).2.1], by linarith [(h l).1.1]⟩,
      fun l ↦ ⟨(h l).1.2, (h l).2.2⟩⟩⟩

private lemma mg_closedBall_inter_mgBoxA_len {d : ℕ} {x : Fin d → ℝ} (hxA : x ∈ mgBoxA d)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (l : Fin d) :
    r / 2 ≤ min (x l + r) (mgOriginA d l + 1 / 2) - max (x l - r) (mgOriginA d l) := by
  obtain ⟨hlo, hhi⟩ := mem_mgBoxA_iff.mp hxA l
  rcases le_total (x l + r) (mgOriginA d l + 1 / 2) with hmin | hmin <;>
    rcases le_total (x l - r) (mgOriginA d l) with hmax | hmax <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hmin, hmax] <;> linarith

lemma support_mgMarginal {d q : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q) :
    (mgMarginal d q).support = mgBoxA d ∪ Set.range (mgGridAtom d q) := by
  have hclosed : IsClosed (mgBoxA d ∪ Set.range (mgGridAtom d q)) :=
    (isClosed_mgBoxA d).union (Set.finite_range (mgGridAtom d q)).isClosed
  refine Set.Subset.antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed hclosed ?_
    rw [mem_ae_iff, mgMarginal_apply_of_subset_compl_atoms hd hq hclosed.measurableSet.compl
      (fun j hj ↦ hj (Or.inr ⟨j, rfl⟩))]
    have hemp : (mgBoxA d ∪ Set.range (mgGridAtom d q))ᶜ ∩ mgBoxA d = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union,
        Set.mem_empty_iff_false, iff_false, not_and]; exact fun hc hx ↦ hc (Or.inl hx)
    rw [hemp, measure_empty]
  · intro x hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    rcases hx with hxA | ⟨j, rfl⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      let r : ℝ := min (ε / 2) (1 / 2)
      have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
      have hr2_pos : 0 < r / 2 := by positivity
      have hsub_U : Metric.closedBall x r ⊆ U :=
        (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith))).trans hball
      have hlen := mg_closedBall_inter_mgBoxA_len hxA hr_pos.le
        ((min_le_right _ _).trans (by norm_num))
      have hvol_pos : 0 < (volume : Measure (Fin d → ℝ)) (Metric.closedBall x r ∩ mgBoxA d) := by
        rw [mg_closedBall_inter_mgBoxA hr_pos.le,
          mg_volume_pi_Icc (fun l ↦ max (x l - r) (mgOriginA d l))
            (fun l ↦ min (x l + r) (mgOriginA d l + 1 / 2))
            (fun l ↦ sub_nonneg.mp (hr2_pos.le.trans (hlen l)))]
        exact ENNReal.ofReal_pos.mpr (Finset.prod_pos fun l _ ↦ hr2_pos.trans_le (hlen l))
      have hle_meas : (volume : Measure (Fin d → ℝ)) (Metric.closedBall x r ∩ mgBoxA d) ≤
          mgMarginal d q (Metric.closedBall x r) := by
        rw [mgMarginal_of_valid hd hq, add_apply,
          Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
        exact le_add_self
      exact (hvol_pos.trans_le hle_meas).trans_le (measure_mono hsub_U)
    · have hpos_real : 0 < (mgMarginal d q).real {mgGridAtom d q j} := by
        rw [mgMarginal_real_singleton_atom hd hq j]
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        exact div_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))) (by positivity)
      have hpos_meas : 0 < mgMarginal d q {mgGridAtom d q j} := by
        by_contra h0
        simp [Measure.real, nonpos_iff_eq_zero.mp (not_lt.mp h0)] at hpos_real
      exact hpos_meas.trans_le (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))

lemma monotone_mgRegFun {d : ℕ} (hd : 1 ≤ d) (τ : ℝ) {γ lam M : ℝ}
    (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hM : 0 ≤ M) :
    Monotone (mgRegFun d τ γ lam M) := by
  intro x₀ x₁ hx₀₁
  by_cases hx₀ : mgOriginA d ≤ x₀
  · have hx₁ : mgOriginA d ≤ x₁ := hx₀.trans hx₀₁
    rw [mgRegFun_of_le hd τ γ lam M hx₀, mgRegFun_of_le hd τ γ lam M hx₁]
    refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.le_inf' _ _ fun l _ ↦ ?_) hlam) τ
    exact (Finset.inf'_le _ (Finset.mem_univ l)).trans
      (Real.rpow_le_rpow (sub_nonneg.mpr (hx₀ l)) (sub_le_sub_right (hx₀₁ l) _) hγ)
  · rw [mgRegFun_of_not_le d τ γ lam M hx₀]
    by_cases hx₁ : mgOriginA d ≤ x₁
    · rw [mgRegFun_of_le hd τ γ lam M hx₁]
      have hnn : 0 ≤ Finset.univ.inf' (mg_fin_univ_nonempty hd)
          (fun l : Fin d ↦ (x₁ l - mgOriginA d l) ^ γ) :=
        Finset.le_inf' _ _ fun l _ ↦ Real.rpow_nonneg (sub_nonneg.mpr (hx₁ l)) γ
      nlinarith
    · rw [mgRegFun_of_not_le d τ γ lam M hx₁]

lemma superLevelSet_mgRegFun {d : ℕ} (hd : 1 ≤ d) (τ : ℝ) {γ lam M : ℝ}
    (hlam : 0 ≤ lam) (hM : 0 < M) :
    superLevelSet τ (mgRegFun d τ γ lam M) = {x : Fin d → ℝ | mgOriginA d ≤ x} := by
  ext x; rw [mem_superLevelSet_iff, Set.mem_ofPred_eq]
  by_cases hx : mgOriginA d ≤ x
  · rw [mgRegFun_of_le hd τ γ lam M hx]
    have hnn : 0 ≤ Finset.univ.inf' (mg_fin_univ_nonempty hd)
        (fun l : Fin d ↦ (x l - mgOriginA d l) ^ γ) :=
      Finset.le_inf' _ _ fun l _ ↦ Real.rpow_nonneg (sub_nonneg.mpr (hx l)) γ
    exact ⟨fun _ ↦ hx, fun _ ↦ by nlinarith⟩
  · rw [mgRegFun_of_not_le d τ γ lam M hx]
    exact ⟨fun _ ↦ False.elim (by linarith), fun h ↦ False.elim (hx h)⟩

lemma superLevelSet_add_mgRegFun {d : ℕ} (hd : 1 ≤ d) (τ : ℝ) {γ lam M s : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hM : 0 < M) (hs : 0 ≤ s) :
    superLevelSet (τ + lam * s ^ γ) (mgRegFun d τ γ lam M) =
      {x : Fin d → ℝ | ∀ l : Fin d, mgOriginA d l + s ≤ x l} := by
  have hs_nn : 0 ≤ s ^ γ := Real.rpow_nonneg hs γ
  ext x; rw [mem_superLevelSet_iff, Set.mem_ofPred_eq]
  by_cases hx : mgOriginA d ≤ x
  · rw [mgRegFun_of_le hd τ γ lam M hx]
    refine ⟨fun hle l ↦ ?_, fun hall ↦ ?_⟩
    · have hinf : s ^ γ ≤ Finset.univ.inf' (mg_fin_univ_nonempty hd)
          (fun l' : Fin d ↦ (x l' - mgOriginA d l') ^ γ) := by nlinarith
      have hl := hinf.trans (Finset.inf'_le _ (Finset.mem_univ l))
      by_contra hlt; push Not at hlt
      exact hl.not_gt (Real.rpow_lt_rpow (sub_nonneg.mpr (hx l)) (by linarith) hγ)
    · have hinf : s ^ γ ≤ Finset.univ.inf' (mg_fin_univ_nonempty hd)
          (fun l' : Fin d ↦ (x l' - mgOriginA d l') ^ γ) :=
        Finset.le_inf' _ _ fun l _ ↦ Real.rpow_le_rpow hs (by linarith [hall l]) hγ.le
      nlinarith
  · rw [mgRegFun_of_not_le d τ γ lam M hx]
    exact ⟨fun _ ↦ False.elim (by nlinarith),
      fun hall ↦ False.elim (hx fun l ↦ by linarith [hall l])⟩

/-- Membership of `mgLaw d q σ τ γ lam M` in `classMon d σ ∩ classReg d τ γ lam θ`
(`\label{lemma:negativeMG_distribution}`, `ISS.tex` lines 2449–2461). -/
theorem lemma_negativeMG_distribution {d q : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q) (τ : ℝ)
    {σ γ lam M θ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hlam : 0 < lam) (hM : 0 < M)
    (hθ : (2 : ℝ) ^ d ≤ θ) :
    mgLaw d q σ τ γ lam M ∈ classMon d σ ∩ classReg d τ γ lam θ := by
  let _ := hσ
  have hd1 : 1 ≤ d := by omega
  have hprob := isJointProbLaw_mgLaw d q σ τ γ lam M
  refine ⟨mem_classMon_iff.mpr ⟨hprob, ?_, ?_⟩, mem_classReg_iff.mpr ⟨hprob, ?_, ?_⟩⟩
  · rw [mgLaw_regFun]; exact monotone_mgRegFun hd1 τ hγ.le hlam.le hM.le
  · intro x; rw [mgLaw_regFun, mgLaw_cond_apply]
    set v : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
    let μx := mgRegFun d τ γ lam M x
    have hlaw : HasLaw (fun y : ℝ ↦ y - μx) (gaussianReal 0 v) (gaussianReal μx v) := by
      simpa [sub_self] using
        (gaussianReal_sub_const (X := id) (μ := μx) (v := v) ⟨measurable_id.aemeasurable, by simp⟩
          μx)
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [← mgf_pos_iff, mgf_gaussianReal hlaw t]; exact Real.exp_pos _
    · rw [mgf_gaussianReal hlaw t]
      exact Real.exp_le_exp.mpr (by dsimp [v]; ring_nf; exact le_refl _)
  · have hsup_inter : superLevelSet τ (mgLaw d q σ τ γ lam M).regFun ∩
        (mgLaw d q σ τ γ lam M).marginal.support = mgBoxA d := by
      rw [mgLaw_regFun, superLevelSet_mgRegFun hd1 τ hlam.le hM, mgLaw_marginal,
        support_mgMarginal hd hq]
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_range]
      refine ⟨?_, fun hxA ↦ ⟨mgOriginA_le_of_mem_mgBoxA hxA, Or.inl hxA⟩⟩
      rintro ⟨hle, hxA | ⟨j, rfl⟩⟩
      · exact hxA
      · exfalso
        have h1 : (1 / 2 : ℝ) ≤ mgGridAtom d q j ⟨1, by omega⟩ := by simpa using hle ⟨1, by omega⟩
        linarith [mgGridAtom_coord_one_le_neg_half hd j]
    rw [hsup_inter]
    intro x hxA r ⟨hr0, hr1⟩
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have h1_le_θ : 1 ≤ θ := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hθ
    constructor
    · have hlen_lo := mg_closedBall_inter_mgBoxA_len hxA hr0.le hr1
      have hvol_lo : (r / 2) ^ d ≤
          (volume : Measure (Fin d → ℝ)).real (Metric.closedBall x r ∩ mgBoxA d) := by
        have hr2_nn : 0 ≤ r / 2 := by positivity
        rw [Measure.real, mg_closedBall_inter_mgBoxA hr0.le,
          mg_volume_pi_Icc (fun l ↦ max (x l - r) (mgOriginA d l))
            (fun l ↦ min (x l + r) (mgOriginA d l + 1 / 2))
            (fun l ↦ sub_nonneg.mp (hr2_nn.trans (hlen_lo l))),
          ENNReal.toReal_ofReal (Finset.prod_nonneg fun l _ ↦ hr2_nn.trans (hlen_lo l))]
        exact (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] :
            (r / 2) ^ d = ∏ _l : Fin d, (r / 2)).trans_le
          (Finset.prod_le_prod₀ (fun _ _ ↦ hr2_nn) (fun l _ ↦ hlen_lo l))
      have hμ_ge : (volume : Measure (Fin d → ℝ)).real (Metric.closedBall x r ∩ mgBoxA d) ≤
          (mgMarginal d q).real (Metric.closedBall x r) := by
        rw [← mgMarginal_real_of_subset_mgBoxA hd hq
          (Metric.isClosed_closedBall.measurableSet.inter (measurableSet_mgBoxA d))
          Set.inter_subset_right]
        exact measureReal_mono Set.inter_subset_left
      have hθ_inv : θ⁻¹ * r ^ d ≤ (r / 2) ^ d := by
        rw [div_pow r 2 d, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ h2d_pos hθ) (pow_nonneg hr0.le d)
      rw [mgLaw_marginal]; exact hθ_inv.trans (hvol_lo.trans hμ_ge)
    · rw [mgLaw_marginal]
      rcases eq_or_lt_of_le hr1 with rfl | hr_lt1
      · refine ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans ?_
        exact (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2 * 1)).trans
          (le_mul_of_one_le_left (by positivity) h1_le_θ)
      · have hdisj : ∀ j : Fin 2 × Fin q, mgGridAtom d q j ∉ Metric.closedBall x r := fun j hj ↦ by
          rw [← supClosedBall_def, mem_supClosedBall_iff hr0.le] at hj
          have hj1 := abs_le.mp (hj ⟨1, by omega⟩)
          have hx1 : (1 / 2 : ℝ) ≤ x ⟨1, by omega⟩ := by
            simpa using (mem_mgBoxA_iff.mp hxA ⟨1, by omega⟩).1
          linarith [mgGridAtom_coord_one_le_neg_half hd j]
        have hball_box : Metric.closedBall x r =
            Set.pi Set.univ (fun l : Fin d ↦ Set.Icc (x l - r) (x l + r)) := by
          ext y; rw [← supClosedBall_def, mem_supClosedBall_iff hr0.le]
          simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left, abs_sub_le_iff]
          exact forall_congr' fun l ↦
            ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
              fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
        have hvol_ball : (volume : Measure (Fin d → ℝ)) (Metric.closedBall x r) =
            ENNReal.ofReal ((2 * r) ^ d) := by
          rw [hball_box, mg_volume_pi_Icc _ _ fun _ ↦ by linarith]
          have hsub : ∀ l : Fin d, x l + r - (x l - r) = 2 * r := fun _ ↦ by ring
          simp_rw [hsub]; simp
        have hle_enn : mgMarginal d q (Metric.closedBall x r) ≤ ENNReal.ofReal ((2 * r) ^ d) := by
          rw [mgMarginal_apply_of_subset_compl_atoms hd hq
            Metric.isClosed_closedBall.measurableSet hdisj, ← hvol_ball]
          exact measure_mono Set.inter_subset_left
        have hle_real : (mgMarginal d q).real (Metric.closedBall x r) ≤ (2 * r) ^ d := by
          rw [Measure.real]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
        exact hle_real.trans (le_mul_of_one_le_left (by positivity) h1_le_θ)
  · intro x hx r hr
    have hx_le : mgOriginA d ≤ x := by
      have hs := hx.1; rwa [mgLaw_regFun, superLevelSet_mgRegFun hd1 τ hlam.le hM] at hs
    refine ⟨fun l ↦ x l + r, ?_, ?_⟩
    · rw [← supClosedBall_def, mem_supClosedBall_iff hr.1.le]
      intro l; simp [abs_of_pos hr.1]
    · rw [mgLaw_regFun, superLevelSet_add_mgRegFun hd1 τ hγ hlam hM hr.1.le, Set.mem_ofPred_eq]
      exact fun l ↦ by linarith [hx_le l]

/-! ### Section 2: Deterministic Bottleneck Lemma 31 (`lemma:negativeMG_problematic_setup`) -/

private lemma mg_covLexLt_grid_grid_iff {d q m : ℕ} (hd : 2 ≤ d)
    {X : Fin m → (Fin d → ℝ)} {a b : Fin m} {j₁ j₂ : Fin 2 × Fin q}
    (ha : X a = mgGridAtom d q j₁) (hb : X b = mgGridAtom d q j₂) :
    covLexLt X a b ↔ (j₁.1 ≤ j₂.1 ∧ j₁.2 ≤ j₂.2 ∧ j₁ ≠ j₂) ∨ (j₁ = j₂ ∧ a < b) := by
  rw [covLexLt_def, ha, hb, mgGridAtom_le_mgGridAtom_iff hd]
  have hinj : mgGridAtom d q j₁ = mgGridAtom d q j₂ ↔ j₁ = j₂ :=
    ⟨fun h ↦ mgGridAtom_injective hd h, fun h ↦ by subst h; rfl⟩
  rw [hinj]; tauto

private lemma mg_covLexLt_grid_box_iff {d q m : ℕ} (hd : 2 ≤ d)
    {X : Fin m → (Fin d → ℝ)} {a b : Fin m} {j : Fin 2 × Fin q}
    (ha : X a = mgGridAtom d q j) (hb : X b ∈ mgBoxA d) :
    covLexLt X a b ↔ j.1 = 0 := by
  rw [covLexLt_def, ha, mgGridAtom_le_of_mem_mgBoxA_iff hd j hb]
  have hne : mgGridAtom d q j ≠ X b := fun h ↦ mgGridAtom_notMem_mgBoxA hd j (h ▸ hb)
  simp [hne]

private lemma mg_not_covLexLt_box_grid {d q m : ℕ} (hd : 2 ≤ d)
    {X : Fin m → (Fin d → ℝ)} {a b : Fin m} {j : Fin 2 × Fin q}
    (ha : X a ∈ mgBoxA d) (hb : X b = mgGridAtom d q j) :
    ¬covLexLt X a b := fun h ↦
  not_le_mgGridAtom_of_mem_mgBoxA hd j ha (hb ▸ covLexLt_le h)

lemma exists_mgGridAtom_of_notMem_mgBoxA {d q m : ℕ} {X : Fin m → (Fin d → ℝ)}
    {z : Fin m} (hsupp : ∀ i : Fin m, X i ∈ mgBoxA d ∪ Set.range (mgGridAtom d q))
    (hz : X z ∉ mgBoxA d) : ∃ jz : Fin 2 × Fin q, X z = mgGridAtom d q jz := by
  rcases hsupp z with hzA | ⟨jz, hjz⟩
  · exact False.elim (hz hzA)
  · exact ⟨jz, hjz.symm⟩

private lemma mg_exists_gridAtom_of_covLexLt_grid {d q m : ℕ} (hd : 2 ≤ d)
    {X : Fin m → (Fin d → ℝ)} {z w : Fin m} {jw : Fin 2 × Fin q}
    (hsupp : ∀ i : Fin m, X i ∈ mgBoxA d ∪ Set.range (mgGridAtom d q))
    (hw : X w = mgGridAtom d q jw) (hcov : covLexLt X z w) :
    ∃ jz : Fin 2 × Fin q, X z = mgGridAtom d q jz :=
  exists_mgGridAtom_of_notMem_mgBoxA hsupp fun hzA ↦ mg_not_covLexLt_box_grid hd hzA hw hcov

/-- Existence of last occurrence indices `i^*_0, i^*_1` of `z_{(0, q)}` and `z_{(1, q)}` in `[m]`.
-/
lemma exists_mgLastAtomIdx {d q m : ℕ} (hq : 1 ≤ q) {X : Fin m → (Fin d → ℝ)}
    (hocc : ∀ j : Fin 2 × Fin q, ∃ i : Fin m, X i = mgGridAtom d q j) :
    ∃ i_star : Fin 2 → Fin m,
      (∀ c : Fin 2, X (i_star c) = mgGridAtom d q (c, ⟨q - 1, by omega⟩)) ∧
      (∀ (c : Fin 2) (i : Fin m),
        X i = mgGridAtom d q (c, ⟨q - 1, by omega⟩) → i ≤ i_star c) := by
  classical
  let q_last : Fin q := ⟨q - 1, by omega⟩
  have hne : ∀ c : Fin 2,
      (Finset.univ.filter fun i : Fin m ↦ X i = mgGridAtom d q (c, q_last)).Nonempty := fun c ↦ by
    obtain ⟨i, hi⟩ := hocc (c, q_last)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  refine ⟨fun c ↦ (Finset.univ.filter fun i : Fin m ↦ X i = mgGridAtom d q (c, q_last)).max'
      (hne c),
    fun c ↦ (Finset.mem_filter.mp (Finset.max'_mem _ (hne c))).2,
    fun c i hi ↦ Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩

/-- Deterministic bottleneck property of `rMG` on the Appendix C.2 induced DAG
(`\label{lemma:negativeMG_problematic_setup}`, `ISS.tex:2669-2691`), covering both `ω = 0`
(where every rejected index in `A` directly satisfies `p j ≤ α / 2^(q - 1)`) and `ω = 1`
(where every rejected index in `A` dominates some `u` in `A` with `p u ≤ α / 2^(q - 1)`). -/
theorem lemma_negativeMG_problematic_setup {d q m : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    {X : Fin m → (Fin d → ℝ)}
    (hsupp : ∀ i : Fin m, X i ∈ mgBoxA d ∪ Set.range (mgGridAtom d q))
    (hocc : ∀ j : Fin 2 × Fin q, ∃ i : Fin m, X i = mgGridAtom d q j)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {p v : Fin m → ℝ}
    (hp0 : ∀ i : Fin m, 0 < p i) (hv : ∀ i : Fin m, 0 < v i)
    {i_star : Fin 2 → Fin m}
    (hi_eq : ∀ c : Fin 2, X (i_star c) = mgGridAtom d q (c, ⟨q - 1, by omega⟩))
    (hi_max : ∀ (c : Fin 2) (i : Fin m),
      X i = mgGridAtom d q (c, ⟨q - 1, by omega⟩) → i ≤ i_star c)
    (hp_star : ∀ c : Fin 2, α < p (i_star c)) (ω : Fin 2) :
    ∀ j ∈ rMG ω α v (inducedWeightedDAG X) p,
      X j ∈ mgBoxA d ∧
        if ω = 0 then p j ≤ α / (2 : ℝ) ^ (q - 1)
        else ∃ u : Fin m, X u ∈ mgBoxA d ∧ p u ≤ α / (2 : ℝ) ^ (q - 1) ∧ X u ≤ X j := by
  classical
  let G := inducedWeightedDAG X
  have hG : IsDAG G :=
    ((isPolyforestWeightedDAG_def G).mp (isPolyforestWeightedDAG_inducedWeightedDAG X)).1
  let I_A : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ X i ∈ mgBoxA d
  let I_grid : Fin 2 × Fin q → Finset (Fin m) :=
    fun j ↦ Finset.univ.filter fun i : Fin m ↦ X i = mgGridAtom d q j
  have hI_grid_ne : ∀ j : Fin 2 × Fin q, (I_grid j).Nonempty := fun j ↦ by
    obtain ⟨i, hi⟩ := hocc j; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let lo : Fin 2 × Fin q → Fin m := fun j ↦ (I_grid j).min' (hI_grid_ne j)
  let hi : Fin 2 × Fin q → Fin m := fun j ↦ (I_grid j).max' (hI_grid_ne j)
  have hlo_eq : ∀ j, X (lo j) = mgGridAtom d q j :=
    fun j ↦ (Finset.mem_filter.mp (Finset.min'_mem _ (hI_grid_ne j))).2
  have hhi_eq : ∀ j, X (hi j) = mgGridAtom d q j :=
    fun j ↦ (Finset.mem_filter.mp (Finset.max'_mem _ (hI_grid_ne j))).2
  have hlo_le : ∀ {j : Fin 2 × Fin q} {u : Fin m}, X u = mgGridAtom d q j → lo j ≤ u :=
    fun {j u} hu ↦ Finset.min'_le _ u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
  have hle_hi : ∀ {j : Fin 2 × Fin q} {u : Fin m}, X u = mgGridAtom d q j → u ≤ hi j :=
    fun {j u} hu ↦ Finset.le_max' _ u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
  have hi_q_eq : hi (0, ⟨q - 1, by omega⟩) = i_star 0 :=
    le_antisymm (hi_max 0 _ (hhi_eq _)) (hle_hi (hi_eq 0))
  let i_L : Fin m := lo (0, ⟨0, by omega⟩)
  have hcov_from_iL : ∀ w : Fin m, w ≠ i_L → covLexLt X i_L w := by
    intro w hw_ne
    rcases hsupp w with hwA | ⟨j, hjw⟩
    · exact (mg_covLexLt_grid_box_iff hd (hlo_eq _) hwA).mpr rfl
    · rw [mg_covLexLt_grid_grid_iff hd (hlo_eq _) hjw.symm]
      by_cases hj0 : j = (0, ⟨0, by omega⟩)
      · subst hj0; exact Or.inr ⟨rfl, lt_of_le_of_ne (hlo_le hjw.symm) hw_ne.symm⟩
      · exact Or.inl ⟨Fin.zero_le _, Fin.le_iff_val_le_val.mpr (Nat.zero_le _), Ne.symm hj0⟩
  have hcov_edge : ∀ {a b : Fin m}, (a, b) ∈ G.edges → covLexLt X b a :=
    fun h ↦ (mem_inducedEdges_iff.mp (by simpa [G] using h)).1
  have hanc_iff : ∀ a b : Fin m, a ∈ G.ancestors b ↔ covLexLt X b a := fun a b ↦ by
    rw [inducedWeightedDAG_ancestors, ancestors_inducedDAG_iff_covLexLt]
  have hiL_leaf : i_L ∈ G.leaves := by
    rw [WeightedDigraph.mem_leaves_iff, Finset.eq_empty_iff_forall_notMem]; intro c hc
    have hcov := hcov_edge (WeightedDigraph.mem_children_iff.mp hc)
    by_cases hci : c = i_L
    · subst hci; exact covLexLt_irrefl X i_L hcov
    · exact covLexLt_irrefl X i_L (covLexLt_trans (hcov_from_iL c hci) hcov)
  have hG_leaves : G.leaves = {i_L} := by
    ext w; simp only [WeightedDigraph.mem_leaves_iff, Finset.mem_singleton]
    refine ⟨fun hch ↦ ?_, fun h ↦ h ▸ WeightedDigraph.mem_leaves_iff.mp hiL_leaf⟩
    by_contra hw_ne
    obtain ⟨k, hk⟩ := WeightedDigraph.mem_ancestors_iff_exists_step.mp
      ((hanc_iff w i_L).mpr (hcov_from_iL w hw_ne))
    have hch_ne : ∀ (k : ℕ) (w : Fin m), w ∈ G.ancestorsStep k i_L →
        (G.children w).Nonempty := by
      intro k; induction k with
      | zero =>
        intro w hk
        simp only [WeightedDigraph.ancestorsStep_zero, WeightedDigraph.mem_parents_iff] at hk
        exact ⟨i_L, WeightedDigraph.mem_children_iff.mpr hk⟩
      | succ k _ =>
        intro w hk; rw [WeightedDigraph.ancestorsStep_succ] at hk
        obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hk
        exact ⟨c, WeightedDigraph.mem_children_iff.mpr (WeightedDigraph.mem_parents_iff.mp hc)⟩
    have hne := hch_ne k w hk; rw [hch] at hne; exact Finset.not_nonempty_empty hne
  -- (A) `mgInFlow` is constant on each grid block `I_grid j` when `R ⊆ I_A`.
  have hblock_const : ∀ (R : Finset (Fin m)), (∀ i ∈ R, X i ∈ mgBoxA d) →
      ∀ (j : Fin 2 × Fin q) (u : Fin m), X u = mgGridAtom d q j →
        mgInFlow ω α v G R u = mgInFlow ω α v G R (lo j) := by
    intro R hRA j
    suffices ∀ (k : ℕ) (u : Fin m), u.val = k → X u = mgGridAtom d q j →
        mgInFlow ω α v G R u = mgInFlow ω α v G R (lo j) from fun u hu ↦ this u.val u rfl hu
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u huk hu
      by_cases hulo : u = lo j
      · subst hulo; rfl
      · have hlo_lt_u : lo j < u := lt_of_le_of_ne (hlo_le hu) (Ne.symm hulo)
        let S_pred := (I_grid j).filter fun z : Fin m ↦ z < u
        have hS_ne : S_pred.Nonempty := ⟨lo j, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_eq j⟩, hlo_lt_u⟩⟩
        let c₀ := S_pred.max' hS_ne
        have hc₀_mem := Finset.mem_filter.mp (Finset.max'_mem S_pred hS_ne)
        have hc₀_eq : X c₀ = mgGridAtom d q j := (Finset.mem_filter.mp hc₀_mem.1).2
        have hc₀_lt : c₀ < u := hc₀_mem.2
        have hno_between : ∀ z : Fin m, X z = mgGridAtom d q j → c₀ < z → u ≤ z := by
          intro z hz hcz; by_contra hlt; push Not at hlt
          exact (Finset.le_max' S_pred z (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, hlt⟩)).not_gt hcz
        have hcov_c₀_u : covLexLt X c₀ u :=
          (mg_covLexLt_grid_grid_iff hd hc₀_eq hu).mpr (Or.inr ⟨rfl, hc₀_lt⟩)
        have hu_ch : G.children u = {c₀} := by
          ext c; simp only [WeightedDigraph.mem_children_iff, Finset.mem_singleton, G,
            inducedWeightedDAG_edges, mem_inducedEdges_iff]
          constructor
          · rintro ⟨hcov, hnoc⟩
            obtain ⟨jc, hjc⟩ := mg_exists_gridAtom_of_covLexLt_grid hd hsupp hu hcov
            by_cases hjcj : jc = j
            · subst hjcj
              have hcu : c < u := by
                rcases (mg_covLexLt_grid_grid_iff hd hjc hu).mp hcov with ⟨_, _, hne⟩ | ⟨_, hlt⟩
                · exact False.elim (hne rfl)
                · exact hlt
              by_contra hne_c₀
              have hlt_c₀ : c < c₀ := lt_of_le_of_ne (Finset.le_max' S_pred c
                (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjc⟩, hcu⟩))
                hne_c₀
              exact hnoc c₀ ⟨(mg_covLexLt_grid_grid_iff hd hjc hc₀_eq).mpr (Or.inr ⟨rfl, hlt_c₀⟩),
                hcov_c₀_u⟩
            · rcases (mg_covLexLt_grid_grid_iff hd hjc hu).mp hcov with ⟨h1, h2, hne⟩ | ⟨heq, _⟩
              · exact False.elim (hnoc (lo j)
                  ⟨(mg_covLexLt_grid_grid_iff hd hjc (hlo_eq j)).mpr (Or.inl ⟨h1, h2, hne⟩),
                   (mg_covLexLt_grid_grid_iff hd (hlo_eq j) hu).mpr (Or.inr ⟨rfl, hlo_lt_u⟩)⟩)
              · exact False.elim (hjcj heq)
          · rintro rfl; refine ⟨hcov_c₀_u, fun z ⟨hc₀z, hzu⟩ ↦ ?_⟩
            obtain ⟨jz, hjz⟩ := mg_exists_gridAtom_of_covLexLt_grid hd hsupp hu hzu
            rcases (mg_covLexLt_grid_grid_iff hd hc₀_eq hjz).mp hc₀z with ⟨h1, h2, hne⟩ | ⟨rfl, hcz⟩
            · rcases (mg_covLexLt_grid_grid_iff hd hjz hu).mp hzu with ⟨h1', h2', hne'⟩ | ⟨rfl, _⟩
              · exact hne' (Prod.ext (le_antisymm h1' h1) (le_antisymm h2' h2))
              · exact hne rfl
            · rcases (mg_covLexLt_grid_grid_iff hd hjz hu).mp hzu with ⟨_, _, hne'⟩ | ⟨_, hzu'⟩
              · exact hne' rfl
              · exact (hno_between z hjz hcz).not_gt hzu'
        have hc₀_par : G.parents c₀ = {u} := by
          ext p; simp only [WeightedDigraph.mem_parents_iff, Finset.mem_singleton, G,
            inducedWeightedDAG_edges, mem_inducedEdges_iff]
          constructor
          · rintro ⟨hcov, hnop⟩
            by_cases hpA : X p ∈ mgBoxA d
            · exact False.elim (hnop u ⟨hcov_c₀_u, (mg_covLexLt_grid_box_iff hd hu hpA).mpr
                ((mg_covLexLt_grid_box_iff hd hc₀_eq hpA).mp hcov)⟩)
            · obtain ⟨jp, hjp⟩ := exists_mgGridAtom_of_notMem_mgBoxA hsupp hpA
              rcases (mg_covLexLt_grid_grid_iff hd hc₀_eq hjp).mp hcov with
                ⟨h1, h2, hne⟩ | ⟨rfl, hc₀p⟩
              · exact False.elim (hnop u
                  ⟨hcov_c₀_u, (mg_covLexLt_grid_grid_iff hd hu hjp).mpr (Or.inl ⟨h1, h2, hne⟩)⟩)
              · by_contra hne_u
                exact hnop u ⟨hcov_c₀_u, (mg_covLexLt_grid_grid_iff hd hu hjp).mpr
                  (Or.inr ⟨rfl, lt_of_le_of_ne (hno_between p hjp hc₀p) (Ne.symm hne_u)⟩)⟩
          · rintro rfl
            have hmem := WeightedDigraph.mem_children_iff.mp
              (hu_ch.symm ▸ Finset.mem_singleton_self c₀)
            rw [show G.edges = inducedEdges X from inducedWeightedDAG_edges X] at hmem
            exact mem_inducedEdges_iff.mp hmem
        have hu_not_R : u ∉ R := fun huR ↦ mgGridAtom_notMem_mgBoxA hd j (hu ▸ hRA u huR)
        have hu_not_L : u ∉ G.leaves := by
          rw [hG_leaves, Finset.mem_singleton]; intro heq
          exact hulo (heq.trans (congrArg lo (mgGridAtom_injective hd
            ((hlo_eq (0, ⟨0, by omega⟩)).symm.trans ((congrArg X heq.symm).trans hu)))))
        have hpar_sdiff : G.parents c₀ \ R = {u} := by
          rw [hc₀_par]; ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hu_not_R⟩⟩
        rw [mgInFlow_eq ω α v hG R u, hu_ch, Finset.sum_singleton, mgLeafBudget_def,
          mgEdgeShare_def, hpar_sdiff, hc₀_par]
        simp only [hu_not_L, Finset.mem_sdiff, false_and, ↓reduceIte, hu_not_R, zero_add,
          Finset.card_singleton, Nat.cast_one, div_one, ite_self, one_mul]
        exact ih c₀.val (huk ▸ hc₀_lt) c₀ rfl hc₀_eq
  -- (B) Induction across `r : Fin q` showing `mgInFlow ω α v G R (lo (0, r)) = α / 2 ^ r.val`.
  have hflow_chain : ∀ (R : Finset (Fin m)), (∀ i ∈ R, X i ∈ mgBoxA d) →
      ∀ (r : Fin q), mgInFlow ω α v G R (lo (0, r)) = α / (2 : ℝ) ^ r.val := by
    intro R hRA
    suffices ∀ (k : ℕ) (hk : k < q),
        mgInFlow ω α v G R (lo (0, ⟨k, hk⟩)) = α / (2 : ℝ) ^ k from fun r ↦ this r.val r.isLt
    intro k; induction k with
    | zero =>
      intro hk
      have hiL_not_R : i_L ∉ R := fun h ↦ mgGridAtom_notMem_mgBoxA hd _ (hlo_eq _ ▸ hRA i_L h)
      have hSL : G.leaves \ R = {i_L} := by
        rw [hG_leaves]; ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hiL_not_R⟩⟩
      have hch_empty : G.children i_L = ∅ :=
        WeightedDigraph.mem_leaves_iff.mp (hG_leaves ▸ Finset.mem_singleton_self i_L)
      change mgInFlow ω α v G R i_L = α / (2 : ℝ) ^ 0
      rw [mgInFlow_eq ω α v hG R i_L, mgLeafBudget_def, hSL, hch_empty]
      simp only [Finset.mem_singleton_self, ↓reduceIte, Finset.sum_singleton, hiL_not_R,
        Finset.sum_empty, add_zero, pow_zero, div_one]
      exact mul_div_cancel_right₀ α (hv i_L).ne'
    | succ k ih =>
      intro hk
      let r0 : Fin q := ⟨k, by omega⟩
      let r1 : Fin q := ⟨k + 1, hk⟩
      have hr0_lt_r1 : r0 < r1 := Fin.lt_def.mpr (Nat.lt_succ_self k)
      have hcov_r0_r1 : covLexLt X (hi (0, r0)) (lo (0, r1)) :=
        (mg_covLexLt_grid_grid_iff hd (hhi_eq (0, r0)) (hlo_eq (0, r1))).mpr
          (Or.inl ⟨le_rfl, hr0_lt_r1.le, fun h ↦ hr0_lt_r1.ne (congrArg Prod.snd h)⟩)
      have hcov_r0_1r0 : covLexLt X (hi (0, r0)) (lo (1, r0)) :=
        (mg_covLexLt_grid_grid_iff hd (hhi_eq (0, r0)) (hlo_eq (1, r0))).mpr
          (Or.inl ⟨Fin.zero_le 1, le_rfl, fun h ↦ zero_ne_one (congrArg Prod.fst h)⟩)
      have hch_lo : G.children (lo (0, r1)) = {hi (0, r0)} := by
        ext c; simp only [WeightedDigraph.mem_children_iff, Finset.mem_singleton, G,
          inducedWeightedDAG_edges, mem_inducedEdges_iff]
        constructor
        · rintro ⟨hcov, hnoc⟩
          obtain ⟨jc, hjc⟩ := mg_exists_gridAtom_of_covLexLt_grid hd hsupp (hlo_eq (0, r1)) hcov
          rcases (mg_covLexLt_grid_grid_iff hd hjc (hlo_eq (0, r1))).mp hcov with
            ⟨hc0, hcr, hne⟩ | ⟨rfl, hlt⟩
          · have hjc1 : jc.1 = 0 := by
              have h0 := Fin.le_iff_val_le_val.mp hc0; dsimp only at h0; exact Fin.ext (by omega)
            have hjc2 : jc.2 ≤ r0 := by
              have hne2 : jc.2.val ≠ r1.val := fun h ↦ hne (Prod.ext hjc1 (Fin.ext h))
              have hle2 := Fin.le_iff_val_le_val.mp hcr
              exact Fin.le_iff_val_le_val.mpr (by dsimp [r0, r1] at *; omega)
            by_contra hc_ne
            have hcov_c_hi : covLexLt X c (hi (0, r0)) := by
              rw [mg_covLexLt_grid_grid_iff hd hjc (hhi_eq (0, r0))]
              by_cases hjc2_eq : jc.2 = r0
              · have hjeq : jc = (0, r0) := Prod.ext hjc1 hjc2_eq
                subst hjeq; exact Or.inr ⟨rfl, lt_of_le_of_ne (hle_hi hjc) hc_ne⟩
              · exact Or.inl ⟨by simp [hjc1], hjc2, fun h ↦ hjc2_eq (congrArg Prod.snd h)⟩
            exact hnoc (hi (0, r0)) ⟨hcov_c_hi, hcov_r0_r1⟩
          · exact False.elim ((hlo_le hjc).not_gt hlt)
        · rintro rfl; refine ⟨hcov_r0_r1, fun z ⟨hhiz, hzlo⟩ ↦ ?_⟩
          obtain ⟨jz, hjz⟩ := mg_exists_gridAtom_of_covLexLt_grid hd hsupp (hlo_eq (0, r1)) hzlo
          have hjz1 : jz.1 = 0 := by
            rcases (mg_covLexLt_grid_grid_iff hd hjz (hlo_eq (0, r1))).mp hzlo with
              ⟨h1, _, _⟩ | ⟨rfl, _⟩
            · have h0 := Fin.le_iff_val_le_val.mp h1; dsimp only at h0; exact Fin.ext (by omega)
            · rfl
          rcases (mg_covLexLt_grid_grid_iff hd (hhi_eq (0, r0)) hjz).mp hhiz with
            ⟨_, hr0z, hne1⟩ | ⟨rfl, hlt1⟩
          · rcases (mg_covLexLt_grid_grid_iff hd hjz (hlo_eq (0, r1))).mp hzlo with
              ⟨_, hzr1, hne2⟩ | ⟨rfl, hlt2⟩
            · have h1 := Fin.le_iff_val_le_val.mp hr0z; have h2 := Fin.le_iff_val_le_val.mp hzr1
              dsimp [r0, r1] at h1 h2
              rcases (by omega : jz.2.val = k ∨ jz.2.val = k + 1) with hk0 | hk1
              · exact hne1 (Prod.ext hjz1.symm (Fin.ext hk0.symm))
              · exact hne2 (Prod.ext hjz1 (Fin.ext hk1))
            · exact (hlo_le hjz).not_gt hlt2
          · exact (hle_hi hjz).not_gt hlt1
      have hpar_hi : G.parents (hi (0, r0)) = {lo (0, r1), lo (1, r0)} := by
        ext p; simp only [WeightedDigraph.mem_parents_iff, Finset.mem_insert,
          Finset.mem_singleton, G, inducedWeightedDAG_edges, mem_inducedEdges_iff]
        constructor
        · rintro ⟨hcov, hnop⟩
          by_cases hpA : X p ∈ mgBoxA d
          · exact False.elim (hnop (lo (0, r1))
              ⟨hcov_r0_r1, (mg_covLexLt_grid_box_iff hd (hlo_eq (0, r1)) hpA).mpr rfl⟩)
          · obtain ⟨⟨jp1, jp2⟩, hjp⟩ := exists_mgGridAtom_of_notMem_mgBoxA hsupp hpA
            rcases (mg_covLexLt_grid_grid_iff hd (hhi_eq (0, r0)) hjp).mp hcov with
              ⟨_, hr0p, hne⟩ | ⟨heq, hlt⟩
            · dsimp only at hr0p hne; fin_cases jp1
              · left
                have hr1p : r1 ≤ jp2 := by
                  have hne2 : r0.val ≠ jp2.val := fun h ↦ hne (Prod.ext rfl (Fin.ext h))
                  have hle2 := Fin.le_iff_val_le_val.mp hr0p
                  exact Fin.le_iff_val_le_val.mpr (by dsimp [r0, r1] at *; omega)
                by_contra hne_lo; refine hnop (lo (0, r1)) ⟨hcov_r0_r1, ?_⟩
                rw [mg_covLexLt_grid_grid_iff hd (hlo_eq (0, r1)) hjp]
                by_cases hr1_eq : r1 = jp2
                · subst hr1_eq; exact Or.inr ⟨rfl, lt_of_le_of_ne (hlo_le hjp) (Ne.symm hne_lo)⟩
                · exact Or.inl ⟨le_rfl, hr1p, fun h ↦ hr1_eq (congrArg Prod.snd h)⟩
              · right; by_contra hne_lo; refine hnop (lo (1, r0)) ⟨hcov_r0_1r0, ?_⟩
                rw [mg_covLexLt_grid_grid_iff hd (hlo_eq (1, r0)) hjp]
                by_cases hr0_eq : r0 = jp2
                · subst hr0_eq; exact Or.inr ⟨rfl, lt_of_le_of_ne (hlo_le hjp) (Ne.symm hne_lo)⟩
                · exact Or.inl ⟨le_rfl, hr0p, fun h ↦ hr0_eq (congrArg Prod.snd h)⟩
            · cases heq; exact False.elim ((hle_hi hjp).not_gt hlt)
        · rintro (rfl | rfl)
          · have hmem := WeightedDigraph.mem_children_iff.mp
              (hch_lo.symm ▸ Finset.mem_singleton_self _)
            rw [show G.edges = inducedEdges X from inducedWeightedDAG_edges X] at hmem
            exact mem_inducedEdges_iff.mp hmem
          · refine ⟨hcov_r0_1r0, fun z ⟨hhiz, hzlo⟩ ↦ ?_⟩
            obtain ⟨⟨jz1, jz2⟩, hjz⟩ :=
              mg_exists_gridAtom_of_covLexLt_grid hd hsupp (hlo_eq (1, r0)) hzlo
            rcases (mg_covLexLt_grid_grid_iff hd (hhi_eq (0, r0)) hjz).mp hhiz with
              ⟨_, hr0z, hne1⟩ | ⟨heq1, hlt1⟩
            · rcases (mg_covLexLt_grid_grid_iff hd hjz (hlo_eq (1, r0))).mp hzlo with
                ⟨_, hzr0, hne2⟩ | ⟨heq2, hlt2⟩
              · dsimp only at hr0z hzr0 hne1 hne2
                have hrz : jz2 = r0 := le_antisymm hzr0 hr0z
                subst hrz; fin_cases jz1
                · exact hne1 rfl
                · exact hne2 rfl
              · cases heq2; exact (hlo_le hjz).not_gt hlt2
            · cases heq1; exact (hle_hi hjz).not_gt hlt1
      have hne_los : lo (0, r1) ≠ lo (1, r0) := fun h ↦ by
        have h0 := congrArg (fun idx ↦ X idx ⟨0, by omega⟩) h
        rw [hlo_eq, hlo_eq] at h0; simp at h0
      have hpar_sdiff : G.parents (hi (0, r0)) \ R = {lo (0, r1), lo (1, r0)} := by
        rw [hpar_hi]; ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        rcases h with rfl | rfl <;>
          exact fun hm ↦ mgGridAtom_notMem_mgBoxA hd _ (hlo_eq _ ▸ hRA _ hm)
      have hlo_not_R : lo (0, r1) ∉ R :=
        fun hm ↦ mgGridAtom_notMem_mgBoxA hd _ (hlo_eq _ ▸ hRA _ hm)
      have hlo_not_L : lo (0, r1) ∉ G.leaves := by
        rw [hG_leaves, Finset.mem_singleton]; intro heq
        have h0 := congrArg (fun idx ↦ X idx ⟨1, by omega⟩) heq
        rw [hlo_eq, hlo_eq] at h0; simp only [mgGridAtom_apply, one_ne_zero, ↓reduceIte, r1] at h0
        have hq_pos : (0 : ℝ) < 2 * (q : ℝ) := by
          have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
          positivity
        have hnum := (div_left_inj₀ hq_pos.ne').mp (sub_left_inj.mp h0)
        push_cast at hnum; linarith
      rw [mgInFlow_eq ω α v hG R (lo (0, r1)), mgLeafBudget_def, hch_lo, Finset.sum_singleton,
        mgEdgeShare_def, hpar_sdiff, hpar_hi, Finset.card_pair hne_los]
      simp only [hlo_not_L, Finset.mem_sdiff, false_and, ↓reduceIte, hlo_not_R, zero_add]
      rw [hblock_const R hRA (0, r0) (hi (0, r0)) (hhi_eq (0, r0)), ih (by omega), pow_succ]
      split_ifs <;> ring
  -- (C) Total budget entering `I_A` when `∀ i ∈ R, X i ∈ mgBoxA d` is at most `α / 2^(q - 1)`.
  have hsum_IA_le : ∀ (R : Finset (Fin m)), (∀ i ∈ R, X i ∈ mgBoxA d) →
      ∑ i ∈ I_A, mgBudget ω α v G R i ≤ α / (2 : ℝ) ^ (q - 1) := by
    intro R hRA
    let i_q := i_star 0
    have hiq_eq : X i_q = mgGridAtom d q (0, ⟨q - 1, by omega⟩) := hi_eq 0
    have hiq_inflow : mgInFlow ω α v G R i_q = α / (2 : ℝ) ^ (q - 1) := by
      rw [show i_q = hi (0, ⟨q - 1, by omega⟩) from hi_q_eq.symm,
        hblock_const R hRA _ _ (hhi_eq _), hflow_chain R hRA _]
    have hR_sub_IA : R ⊆ I_A := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hRA i hi⟩
    let passOut : Fin m → ℝ := fun u ↦
      if u ∈ R then 0 else ∑ _p ∈ G.parents u \ R, mgEdgeShare ω G R u * mgInFlow ω α v G R u
    have hbudget_add_pass : ∀ u : Fin m,
        mgBudget ω α v G R u + passOut u ≤ mgInFlow ω α v G R u := by
      intro u; have hin_nn := mgInFlow_nonneg ω hα.1.le hv G R u
      rw [mgBudget_eq_postFlow ω α v hG R u]; dsimp only [passOut]
      by_cases huR : u ∈ R
      · simp only [huR, ↓reduceIte, add_zero]
        split_ifs with hSP hω
        · exact hin_nn
        · have hpar_pos : (0 : ℝ) < ((G.parents u).card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr ⟨hSP.choose, (Finset.mem_sdiff.mp hSP.choose_spec).1⟩
          have hcard_le : ((G.parents u ∩ R).card : ℝ) ≤ ((G.parents u).card : ℝ) := by
            exact_mod_cast Finset.card_le_card Finset.inter_subset_left
          exact (mul_le_mul_of_nonneg_right hcard_le (div_nonneg hin_nn hpar_pos.le)).trans_eq
            (mul_div_cancel₀ _ hpar_pos.ne')
        · exact le_rfl
      · simp only [huR, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mgEdgeShare_def]
        by_cases hSP : (G.parents u \ R).Nonempty
        · have hSP_pos : (0 : ℝ) < ((G.parents u \ R).card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr hSP
          have hpar_pos : (0 : ℝ) < ((G.parents u).card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr ⟨hSP.choose, (Finset.mem_sdiff.mp hSP.choose_spec).1⟩
          have hcard_part : ((G.parents u ∩ R).card : ℝ) + ((G.parents u \ R).card : ℝ) =
              ((G.parents u).card : ℝ) := by
            exact_mod_cast Finset.card_inter_add_card_sdiff (G.parents u) R
          simp only [hSP, ↓reduceIte]; split_ifs with hω
          · simp only [zero_add, one_div]; exact (mul_inv_cancel_left₀ hSP_pos.ne' _).le
          · calc ((G.parents u ∩ R).card : ℝ) * (mgInFlow ω α v G R u / ((G.parents u).card : ℝ)) +
                  ((G.parents u \ R).card : ℝ) *
                    (1 / ((G.parents u).card : ℝ) * mgInFlow ω α v G R u)
                = (((G.parents u ∩ R).card : ℝ) + ((G.parents u \ R).card : ℝ)) *
                    (mgInFlow ω α v G R u / ((G.parents u).card : ℝ)) := by ring
              _ ≤ mgInFlow ω α v G R u := by rw [hcard_part, mul_div_cancel₀ _ hpar_pos.ne']
        · simp [hSP, Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hSP)]
    have hIA_not_L : ∀ u ∈ I_A, u ∉ G.leaves := by
      intro u hu huL; rw [hG_leaves, Finset.mem_singleton] at huL; subst huL
      exact mgGridAtom_notMem_mgBoxA hd _ (hlo_eq _ ▸ (Finset.mem_filter.mp hu).2)
    have hIA_ch_sub : ∀ p ∈ I_A, G.children p ⊆ insert i_q I_A := by
      intro p hp c hc; rw [Finset.mem_insert]
      by_cases hcA : X c ∈ mgBoxA d
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcA⟩)
      · left; have hpA : X p ∈ mgBoxA d := (Finset.mem_filter.mp hp).2
        have hcov_cp := hcov_edge (WeightedDigraph.mem_children_iff.mp hc)
        obtain ⟨jc, hjc⟩ := exists_mgGridAtom_of_notMem_mgBoxA hsupp hcA
        have hjc0 : jc.1 = 0 := (mg_covLexLt_grid_box_iff hd hjc hpA).mp hcov_cp
        by_contra hne_iq
        have hcov_c_iq : covLexLt X c i_q := by
          rw [mg_covLexLt_grid_grid_iff hd hjc hiq_eq]
          by_cases hjc2 : jc.2 = ⟨q - 1, by omega⟩
          · have hjeq : jc = (0, ⟨q - 1, by omega⟩) := Prod.ext hjc0 hjc2
            exact Or.inr ⟨hjeq, lt_of_le_of_ne (hi_max 0 c (hjeq ▸ hjc)) hne_iq⟩
          · exact Or.inl ⟨by simp [hjc0],
              Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt jc.2.isLt),
              fun h ↦ hjc2 (congrArg Prod.snd h)⟩
        exact (mem_inducedEdges_iff.mp (by simpa [G] using
          WeightedDigraph.mem_children_iff.mp hc)).2 i_q
          ⟨hcov_c_iq, (mg_covLexLt_grid_box_iff hd hiq_eq hpA).mpr rfl⟩
    have hIA_par_sub : ∀ u ∈ I_A, G.parents u \ R ⊆ I_A \ R := by
      intro u hu p hp
      have hcov := hcov_edge (WeightedDigraph.mem_parents_iff.mp (Finset.mem_sdiff.mp hp).1)
      have hpA : X p ∈ mgBoxA d := by
        rcases hsupp p with hpA | ⟨jp, hjp⟩
        · exact hpA
        · exact False.elim (mg_not_covLexLt_box_grid hd (Finset.mem_filter.mp hu).2 hjp.symm hcov)
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpA⟩, (Finset.mem_sdiff.mp hp).2⟩
    have hswap_eq : ∑ u ∈ I_A, passOut u =
        ∑ p ∈ I_A \ R, ∑ c ∈ G.children p ∩ I_A, mgEdgeShare ω G R c * mgInFlow ω α v G R c := by
      rw [← Finset.sum_sdiff hR_sub_IA (f := passOut),
        Finset.sum_eq_zero (s := R) (fun u hu ↦ by simp [passOut, hu]), add_zero]
      have hlhs : ∑ u ∈ I_A \ R, passOut u = ∑ u ∈ I_A \ R, ∑ p ∈ I_A \ R,
          if u ∈ G.children p then mgEdgeShare ω G R u * mgInFlow ω α v G R u else 0 :=
        Finset.sum_congr rfl fun u hu ↦ by
          simp only [passOut, (Finset.mem_sdiff.mp hu).2, ↓reduceIte]
          rw [← Finset.sum_subset (hIA_par_sub u (Finset.mem_sdiff.mp hu).1)]
          · refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hm : p ∈ G.parents u \ R ↔ u ∈ G.children p := by
              rw [Finset.mem_sdiff, WeightedDigraph.mem_parents_iff,
                WeightedDigraph.mem_children_iff]
              exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (Finset.mem_sdiff.mp hp).2⟩⟩
            simp_rw [← hm]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hp h).symm
          · exact fun p hp hnot ↦ ite_eq_right fun hch ↦ hnot (Finset.mem_sdiff.mpr
              ⟨WeightedDigraph.mem_parents_iff.mpr (WeightedDigraph.mem_children_iff.mp hch),
               (Finset.mem_sdiff.mp hp).2⟩)
      rw [hlhs, Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_filter]; refine Finset.sum_subset (fun c hc ↦ ?_) (fun c hc hnot ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter] at hc ⊢
        exact ⟨hc.2, hc.1.1⟩
      · simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter] at hc hnot
        have hcR : c ∈ R := by by_contra hcR'; exact hnot ⟨⟨hc.2, hcR'⟩, hc.1⟩
        rw [mgInFlow_eq ω α v hG R c, mgLeafBudget_def]; simp [hIA_not_L c hc.2, hcR]
    have hinflow_IA_sum : ∑ p ∈ I_A, mgInFlow ω α v G R p =
        ∑ p ∈ I_A \ R, ∑ c ∈ G.children p, mgEdgeShare ω G R c * mgInFlow ω α v G R c := by
      rw [← Finset.sum_sdiff hR_sub_IA (f := mgInFlow ω α v G R),
        Finset.sum_eq_zero (s := R) (fun p hp ↦ by
          rw [mgInFlow_eq ω α v hG R p, mgLeafBudget_def]; simp [hIA_not_L p (hR_sub_IA hp), hp]),
        add_zero]
      exact Finset.sum_congr rfl fun p hp ↦ by
        rw [mgInFlow_eq ω α v hG R p, mgLeafBudget_def]
        simp [hIA_not_L p (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2]
    have hch_split : ∀ p ∈ I_A \ R,
        (∑ c ∈ G.children p, mgEdgeShare ω G R c * mgInFlow ω α v G R c) -
        (∑ c ∈ G.children p ∩ I_A, mgEdgeShare ω G R c * mgInFlow ω α v G R c) ≤
        if p ∈ G.parents i_q then mgEdgeShare ω G R i_q * mgInFlow ω α v G R i_q else 0 := by
      intro p hp
      have hsub_sdiff : G.children p \ (G.children p ∩ I_A) ⊆ {i_q} := fun c hc ↦ by
        rw [Finset.mem_sdiff, Finset.mem_inter] at hc
        rcases Finset.mem_insert.mp (hIA_ch_sub p (Finset.mem_sdiff.mp hp).1 hc.1) with rfl | hcIA
        · exact Finset.mem_singleton_self _
        · exact False.elim (hc.2 ⟨hc.1, hcIA⟩)
      rw [← Finset.sum_sdiff (Finset.inter_subset_left : G.children p ∩ I_A ⊆ G.children p),
        add_sub_cancel_right]
      by_cases hpiq : p ∈ G.parents i_q
      · have hiq_mem : i_q ∈ G.children p \ (G.children p ∩ I_A) :=
          Finset.mem_sdiff.mpr ⟨WeightedDigraph.mem_children_iff.mpr
            (WeightedDigraph.mem_parents_iff.mp hpiq),
            fun h ↦ mgGridAtom_notMem_mgBoxA hd _
              (hiq_eq ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).2)⟩
        simp only [hpiq, ↓reduceIte,
          Finset.Subset.antisymm hsub_sdiff (Finset.singleton_subset_iff.mpr hiq_mem),
          Finset.sum_singleton, le_rfl]
      · have hemp : G.children p \ (G.children p ∩ I_A) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ hpiq (by
            obtain rfl := Finset.mem_singleton.mp (hsub_sdiff hc)
            exact WeightedDigraph.mem_parents_iff.mpr
              (WeightedDigraph.mem_children_iff.mp (Finset.mem_sdiff.mp hc).1))
        simp [hpiq, hemp]
    have hsum_step1 : ∑ u ∈ I_A, mgBudget ω α v G R u ≤
        ∑ p ∈ G.parents i_q \ R, mgEdgeShare ω G R i_q * mgInFlow ω α v G R i_q := by
      have h1 := Finset.sum_le_sum (s := I_A) fun u _ ↦ hbudget_add_pass u
      rw [Finset.sum_add_distrib, hinflow_IA_sum, hswap_eq] at h1
      have h2 := Finset.sum_le_sum hch_split; rw [Finset.sum_sub_distrib] at h2
      have h3 : (∑ p ∈ I_A \ R,
            if p ∈ G.parents i_q then mgEdgeShare ω G R i_q * mgInFlow ω α v G R i_q else 0) ≤
          ∑ p ∈ G.parents i_q \ R, mgEdgeShare ω G R i_q * mgInFlow ω α v G R i_q := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun p _ _ ↦ ?_)
        · rw [Finset.mem_filter, Finset.mem_sdiff] at hp; exact Finset.mem_sdiff.mpr ⟨hp.2, hp.1.2⟩
        · have hsh : 0 ≤ mgEdgeShare ω G R i_q := by rw [mgEdgeShare_def]; split_ifs <;> positivity
          exact mul_nonneg hsh (mgInFlow_nonneg ω hα.1.le hv G R i_q)
      exact (le_sub_iff_add_le.mpr h1).trans (h2.trans h3)
    have hshare_iq_le :
        ∑ _p ∈ G.parents i_q \ R, mgEdgeShare ω G R i_q * mgInFlow ω α v G R i_q ≤
          mgInFlow ω α v G R i_q := by
      rw [Finset.sum_const, nsmul_eq_mul, mgEdgeShare_def]
      have hin_nn := mgInFlow_nonneg ω hα.1.le hv G R i_q
      by_cases hSP : (G.parents i_q \ R).Nonempty
      · have hSP_pos : (0 : ℝ) < ((G.parents i_q \ R).card : ℝ) :=
          by exact_mod_cast Finset.card_pos.mpr hSP
        split_ifs with hω
        · rw [one_div, mul_inv_cancel_left₀ hSP_pos.ne']
        · have hpar_pos : (0 : ℝ) < ((G.parents i_q).card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr ⟨hSP.choose, (Finset.mem_sdiff.mp hSP.choose_spec).1⟩
          have hcard_le : ((G.parents i_q \ R).card : ℝ) ≤ ((G.parents i_q).card : ℝ) := by
            exact_mod_cast Finset.card_le_card Finset.sdiff_subset
          exact (mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq
            (by rw [one_div, mul_inv_cancel_left₀ hpar_pos.ne'])
      · simp [Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hSP), hin_nn]
    exact hsum_step1.trans (hshare_iq_le.trans_eq hiq_inflow)
  -- (D) Outer induction on `ℓ : ℕ` for `R_ℓ := (mgOuterStep ω α v G p)^[ℓ] ∅`.
  let Good : Fin m → Prop := fun j ↦
    X j ∈ mgBoxA d ∧
      if ω = 0 then p j ≤ α / (2 : ℝ) ^ (q - 1)
      else ∃ u : Fin m, X u ∈ mgBoxA d ∧ p u ≤ α / (2 : ℝ) ^ (q - 1) ∧ X u ≤ X j
  have hcov_grid_star : ∀ {i : Fin m} {ji : Fin 2 × Fin q},
      X i = mgGridAtom d q ji → (∀ c : Fin 2, i ≠ i_star c) →
      covLexLt X i (i_star ji.1) := fun {i ji} hji hnot_star ↦ by
    rw [mg_covLexLt_grid_grid_iff hd hji (hi_eq ji.1)]
    by_cases hji2 : ji.2 = ⟨q - 1, by omega⟩
    · have hjeq : ji = (ji.1, ⟨q - 1, by omega⟩) := Prod.ext rfl hji2
      exact Or.inr ⟨hjeq, lt_of_le_of_ne (hi_max ji.1 i (hjeq ▸ hji)) (hnot_star ji.1)⟩
    · exact Or.inl ⟨le_rfl, Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt ji.2.isLt),
        fun h ↦ hji2 (congrArg Prod.snd h)⟩
  have houter : ∀ ℓ : ℕ, ∀ j ∈ (mgOuterStep ω α v G p)^[ℓ] ∅, Good j := by
    intro ℓ; induction ℓ with
    | zero => intro j hj; simp at hj
    | succ ℓ ih =>
      let R := (mgOuterStep ω α v G p)^[ℓ] ∅
      have hRA : ∀ i ∈ R, X i ∈ mgBoxA d := fun i hi ↦ (ih i hi).1
      rw [Function.iterate_succ_apply', mgOuterStep_eq_union]; intro j hj
      rcases Finset.mem_union.mp hj with hjR | hjN
      · exact ih j hjR
      · let N₀ := Finset.univ.filter fun i : Fin m ↦ p i ≤ mgBudget ω α v G R i
        have hN₀_good : ∀ i ∈ N₀, X i ∈ mgBoxA d ∧ p i ≤ α / (2 : ℝ) ^ (q - 1) := by
          intro i hiN₀
          have hpi : p i ≤ mgBudget ω α v G R i := (Finset.mem_filter.mp hiN₀).2
          have hiA : X i ∈ mgBoxA d := by
            rcases hsupp i with hiA | ⟨ji, hji⟩
            · exact hiA
            · exfalso
              have hnot_star : ∀ c : Fin 2, i ≠ i_star c := fun c hc ↦ by
                subst hc
                have hle_α := (Finset.single_le_sum (fun z _ ↦ mgBudget_nonneg ω hα.1.le hv G R z)
                  (Finset.mem_univ (i_star c))).trans (sum_mgBudget_le ω hα.1.le hv G R)
                linarith [hp_star c]
              have hpar_nonempty : (G.parents i).Nonempty := by
                rcases WeightedDigraph.mem_ancestors_iff_parent_or_exists.mp
                  ((hanc_iff (i_star ji.1) i).mpr (hcov_grid_star hji.symm hnot_star)) with
                  hp_dir | ⟨u, hu_par, _⟩
                · exact ⟨i_star ji.1, hp_dir⟩
                · exact ⟨u, hu_par⟩
              have hpar_Ac : ∀ p_node ∈ G.parents i, X p_node ∉ mgBoxA d := by
                intro p_node hp_par hpA
                have hcov := hcov_edge (WeightedDigraph.mem_parents_iff.mp hp_par)
                have hji0 : ji.1 = 0 := (mg_covLexLt_grid_box_iff hd hji.symm hpA).mp hcov
                have hcov_iq : covLexLt X i (i_star 0) :=
                  hji0 ▸ hcov_grid_star hji.symm hnot_star
                exact (mem_inducedEdges_iff.mp (by simpa [G] using
                  WeightedDigraph.mem_parents_iff.mp hp_par)).2 (i_star 0)
                  ⟨hcov_iq, (mg_covLexLt_grid_box_iff hd (hi_eq 0) hpA).mpr rfl⟩
              have hRP_empty : G.parents i ∩ R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
                fun z hz ↦ hpar_Ac z (Finset.mem_inter.mp hz).1 (hRA z (Finset.mem_inter.mp hz).2)
              have hSP_eq : G.parents i \ R = G.parents i := by
                ext z; simp only [Finset.mem_sdiff]
                exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hzR ↦ hpar_Ac z h (hRA z hzR)⟩⟩
              have hb_zero : mgBudget ω α v G R i = 0 := by
                rw [mgBudget_eq_postFlow ω α v hG R i]; dsimp only
                rw [hRP_empty, hSP_eq, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hpar_nonempty)]
                split_ifs <;> simp
              linarith [hp0 i]
          exact ⟨hiA, hpi.trans ((Finset.single_le_sum
            (fun z _ ↦ mgBudget_nonneg ω hα.1.le hv G R z)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiA⟩)).trans (hsum_IA_le R hRA))⟩
        fin_cases ω
        · obtain ⟨hjA, hjp⟩ := hN₀_good j hjN; exact ⟨hjA, by simp [hjp]⟩
        · change j ∈ N₀ ∪ N₀.biUnion G.ancestors at hjN
          rcases Finset.mem_union.mp hjN with hj0 | hj_anc
          · obtain ⟨hjA, hjp⟩ := hN₀_good j hj0
            exact ⟨hjA, by simp only; exact ⟨j, hjA, hjp, le_rfl⟩⟩
          · obtain ⟨u, hu0, hju⟩ := Finset.mem_biUnion.mp hj_anc
            obtain ⟨huA, hup⟩ := hN₀_good u hu0
            have hcov_uj := (hanc_iff j u).mp hju
            have hjA : X j ∈ mgBoxA d := by
              rcases hsupp j with hjA | ⟨jj, hjj⟩
              · exact hjA
              · exact False.elim (mg_not_covLexLt_box_grid hd huA hjj.symm hcov_uj)
            exact ⟨hjA, by simp only; exact ⟨u, huA, hup, covLexLt_le hcov_uj⟩⟩
  rw [rMG_def]; exact houter m

/-- Exact disjointness form of Lemma 31 (`\label{lemma:negativeMG_problematic_setup}`) for the
all-parent Meijer–Goeman variant (`ω = 0`). -/
theorem lemma_negativeMG_problematic_setup_allParent {d q m : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    {X : Fin m → (Fin d → ℝ)}
    (hsupp : ∀ i : Fin m, X i ∈ mgBoxA d ∪ Set.range (mgGridAtom d q))
    (hocc : ∀ j : Fin 2 × Fin q, ∃ i : Fin m, X i = mgGridAtom d q j)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {p v : Fin m → ℝ}
    (hp0 : ∀ i : Fin m, 0 < p i) (hv : ∀ i : Fin m, 0 < v i)
    {i_star : Fin 2 → Fin m}
    (hi_eq : ∀ c : Fin 2, X (i_star c) = mgGridAtom d q (c, ⟨q - 1, by omega⟩))
    (hi_max : ∀ (c : Fin 2) (i : Fin m),
      X i = mgGridAtom d q (c, ⟨q - 1, by omega⟩) → i ≤ i_star c)
    (hp_star : ∀ c : Fin 2, α < p (i_star c)) :
    Disjoint (↑(rMG 0 α v (inducedWeightedDAG X) p) : Set (Fin m))
      {i : Fin m | α / (2 : ℝ) ^ (q - 1) < p i ∧ X i ∈ mgBoxA d} := by
  rw [Set.disjoint_left]; intro j hjR hjF
  have hjG := lemma_negativeMG_problematic_setup hd hq hsupp hocc hα hp0 hv hi_eq hi_max hp_star
    0 j hjR
  exact hjF.1.not_ge (by simpa using hjG.2)

/-- Upper-set containment corollary of Lemma 31 for BOTH variants `ω ∈ Fin 2`: whenever every
sample point `X i ∈ A \ U₀` has `p i > α / 2^(q - 1)` for an upper set `U₀`, all covariates
selected by `rMG ω α v (inducedWeightedDAG X) p` lie in `U₀`. -/
theorem lemma_negativeMG_problematic_setup_subset_upper {d q m : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    {X : Fin m → (Fin d → ℝ)}
    (hsupp : ∀ i : Fin m, X i ∈ mgBoxA d ∪ Set.range (mgGridAtom d q))
    (hocc : ∀ j : Fin 2 × Fin q, ∃ i : Fin m, X i = mgGridAtom d q j)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {p v : Fin m → ℝ}
    (hp0 : ∀ i : Fin m, 0 < p i) (hv : ∀ i : Fin m, 0 < v i)
    {i_star : Fin 2 → Fin m}
    (hi_eq : ∀ c : Fin 2, X (i_star c) = mgGridAtom d q (c, ⟨q - 1, by omega⟩))
    (hi_max : ∀ (c : Fin 2) (i : Fin m),
      X i = mgGridAtom d q (c, ⟨q - 1, by omega⟩) → i ≤ i_star c)
    (hp_star : ∀ c : Fin 2, α < p (i_star c)) (ω : Fin 2)
    {U₀ : Set (Fin d → ℝ)} (hU₀ : IsUpperSet U₀)
    (hpU₀ : ∀ i : Fin m, X i ∈ mgBoxA d → X i ∉ U₀ → α / (2 : ℝ) ^ (q - 1) < p i) :
    ∀ j ∈ rMG ω α v (inducedWeightedDAG X) p, X j ∈ U₀ := by
  intro j hjR
  obtain ⟨hjA, hprop⟩ := lemma_negativeMG_problematic_setup hd hq hsupp hocc hα hp0 hv
    hi_eq hi_max hp_star ω j hjR
  fin_cases ω
  · simp only at hprop; by_contra hjU; exact (hpU₀ j hjA hjU).not_ge hprop
  · simp only at hprop; obtain ⟨u, huA, hpu, hux⟩ := hprop
    exact hU₀ hux (by by_contra huU'; exact (hpU₀ u huA huU').not_ge hpu)

/-- Explicit counterexample showing why the stronger direct disjointness statement fails for the
any-parent variant (`ω = 1`): when an ancestor `3 ∈ A` has small `p 3` after sibling `2` is
rejected at step 1, `rMG 1` rejects `3` at step 2 and pulls in its ancestor `4 ∈ A` even though
`p 4 = 1 > α`. -/
theorem not_disjoint_rMG_anyParent_counterexample :
    ∃ (X : Fin 5 → (Fin 2 → ℝ)) (p v : Fin 5 → ℝ),
      (∀ i : Fin 5, X i ∈ mgBoxA 2 ∪ Set.range (mgGridAtom 2 1)) ∧
      (∀ j : Fin 2 × Fin 1, ∃ i : Fin 5, X i = mgGridAtom 2 1 j) ∧
      (∀ i : Fin 5, 0 < p i) ∧ (∀ i : Fin 5, 0 < v i) ∧
      ∃ j ∈ rMG 1 (1 / 2) v (inducedWeightedDAG X) p,
        (1 / 2 : ℝ) / (2 : ℝ) ^ (1 - 1) < p j ∧ X j ∈ mgBoxA 2 := by
  classical
  let X : Fin 5 → (Fin 2 → ℝ) :=
    ![![0, -1 / 2], ![1, -1 / 2], ![1 / 2, 1 / 2], ![0, 1 / 2], ![0, 1]]
  let p : Fin 5 → ℝ := ![1, 1, 1 / 16, 1 / 16, 1]
  let v : Fin 5 → ℝ := fun _ ↦ 1
  let G := inducedWeightedDAG X
  have hG : IsDAG G :=
    ((isPolyforestWeightedDAG_def G).mp (isPolyforestWeightedDAG_inducedWeightedDAG X)).1
  have hlt_vec : ∀ a b : Fin 5, X a 0 ≤ X b 0 → X a 1 ≤ X b 1 →
      (X a 0 < X b 0 ∨ X a 1 < X b 1) → covLexLt X a b := fun a b h0 h1 hlt ↦
    (covLexLt_def _ _ _).mpr (Or.inl ⟨fun k ↦ by fin_cases k <;> assumption, fun heq ↦ by
      have e0 := congrFun heq 0; have e1 := congrFun heq 1; rcases hlt with h | h <;> linarith⟩)
  have hcov_iff : ∀ a b : Fin 5, covLexLt X a b ↔
      (a = 0 ∧ b ≠ 0) ∨ (a = 3 ∧ (b = 2 ∨ b = 4)) := by
    intro a b; constructor
    · intro h; rw [covLexLt_def] at h; rcases h with ⟨hle, hne⟩ | ⟨heq, hlt⟩
      · have h0 := hle 0; have h1 := hle 1
        fin_cases a <;> fin_cases b <;> simp [X] at h0 h1 hne ⊢ <;> norm_num at *
      · have h0 := congrFun heq 0; have h1 := congrFun heq 1
        fin_cases a <;> fin_cases b <;> simp [X, Fin.lt_def] at h0 h1 hlt ⊢
    · rintro (⟨rfl, hb⟩ | ⟨rfl, rfl | rfl⟩)
      · fin_cases b
        · exact absurd rfl hb
        · exact hlt_vec 0 1 (by simp [X]) (by simp [X]) (by simp [X])
        · exact hlt_vec 0 2 (by simp [X]) (by simp [X]; norm_num) (by simp [X])
        · exact hlt_vec 0 3 (by simp [X]) (by simp [X]; norm_num) (by simp [X]; norm_num)
        · exact hlt_vec 0 4 (by simp [X]) (by simp [X]; norm_num) (by simp [X]; norm_num)
      · exact hlt_vec 3 2 (by simp [X]) (by simp [X]) (by simp [X])
      · exact hlt_vec 3 4 (by simp [X]) (by simp [X]; norm_num) (by simp [X]; norm_num)
  have hedges : ∀ a b : Fin 5,
      (a, b) ∈ G.edges ↔ (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 4 ∧ b = 3) := by
    intro a b; simp only [G, inducedWeightedDAG_edges, mem_inducedEdges_iff, hcov_iff]
    refine ⟨fun ⟨hba, hno⟩ ↦ ?_, ?_⟩
    · have h0 := hno 0; have h1 := hno 1; have h2 := hno 2; have h3 := hno 3; have h4 := hno 4
      fin_cases a <;> fin_cases b <;> simp at hba h0 h1 h2 h3 h4 ⊢
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        refine ⟨by simp, fun z hz ↦ ?_⟩ <;> fin_cases z <;> simp at hz
  have hL : G.leaves = {0} := by
    ext w; rw [WeightedDigraph.mem_leaves_iff, Finset.eq_empty_iff_forall_notMem]
    fin_cases w <;> simp [WeightedDigraph.mem_children_iff, hedges]
  have hch : ∀ w : Fin 5, G.children w =
      match w with | 0 => ∅ | 1 => {0} | 2 => {3} | 3 => {0} | 4 => {3} := fun w ↦ by
    ext z; rw [WeightedDigraph.mem_children_iff, hedges]; fin_cases w <;> fin_cases z <;> simp
  have hpar : ∀ w : Fin 5, G.parents w =
      match w with | 0 => {1, 3} | 1 => ∅ | 2 => ∅ | 3 => {2, 4} | 4 => ∅ := fun w ↦ by
    ext z; rw [WeightedDigraph.mem_parents_iff, hedges]; fin_cases w <;> fin_cases z <;> simp
  have hpair13 : ({1, 3} : Finset (Fin 5)).card = 2 := Finset.card_pair (by decide)
  have hpair24 : ({2, 4} : Finset (Fin 5)).card = 2 := Finset.card_pair (by decide)
  have hstep1_eq : mgOuterStep 1 (1 / 2) v G p ∅ = {2} := by
    have hin0 : mgInFlow 1 (1 / 2) v G ∅ 0 = 1 / 2 := by
      rw [mgInFlow_eq 1 (1 / 2) v hG ∅ 0, mgLeafBudget_def, hL, hch 0]; simp [v]
    have hin3 : mgInFlow 1 (1 / 2) v G ∅ 3 = 1 / 4 := by
      rw [mgInFlow_eq 1 (1 / 2) v hG ∅ 3, mgLeafBudget_def, hL, hch 3, Finset.sum_singleton,
        mgEdgeShare_def, hpar 0, hin0]; simp [hpair13]; norm_num
    have hb2 : mgBudget 1 (1 / 2) v G ∅ 2 = 1 / 8 := by
      rw [mgBudget_eq_postFlow 1 (1 / 2) v hG ∅ 2, hpar 2, mgInFlow_eq 1 (1 / 2) v hG ∅ 2,
        mgLeafBudget_def, hL, hch 2, Finset.sum_singleton, mgEdgeShare_def, hpar 3, hin3]
      simp [hpair24]; norm_num
    have hu_only2 : ∀ u : Fin 5, p u ≤ mgBudget 1 (1 / 2) v G ∅ u → u = 2 := fun u hu ↦ by
      rcases (by fin_cases u <;> simp : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with
        rfl | rfl | rfl | rfl | rfl
      · rw [mgBudget_eq_postFlow 1 (1 / 2) v hG ∅ 0, hpar 0] at hu; simp [p] at hu; norm_num at hu
      · rw [mgBudget_eq_postFlow 1 (1 / 2) v hG ∅ 1, hpar 1, mgInFlow_eq 1 (1 / 2) v hG ∅ 1,
          mgLeafBudget_def, hL, hch 1, Finset.sum_singleton, mgEdgeShare_def, hpar 0, hin0] at hu
        simp [hpair13, p] at hu; norm_num at hu
      · rfl
      · rw [mgBudget_eq_postFlow 1 (1 / 2) v hG ∅ 3, hpar 3] at hu; simp [p] at hu; norm_num at hu
      · rw [mgBudget_eq_postFlow 1 (1 / 2) v hG ∅ 4, hpar 4, mgInFlow_eq 1 (1 / 2) v hG ∅ 4,
          mgLeafBudget_def, hL, hch 4, Finset.sum_singleton, mgEdgeShare_def, hpar 3, hin3] at hu
        simp [hpair24, p] at hu; norm_num at hu
    ext w; rw [mgOuterStep_eq_union]
    simp only [Finset.mem_union, Finset.notMem_empty, false_or, Finset.mem_singleton, ↓reduceIte,
      Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun h ↦ Or.inl (h ▸ by rw [hb2]; norm_num [p])⟩
    rintro (h1 | ⟨u, hu, hanc⟩)
    · exact hu_only2 w h1
    · obtain rfl := hu_only2 u hu
      rw [inducedWeightedDAG_ancestors, ancestors_inducedDAG_iff_covLexLt] at hanc
      have h0 := covLexLt_le hanc 0; have h1 := covLexLt_le hanc 1
      rcases (by fin_cases w <;> simp : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4) with
        rfl | rfl | rfl | rfl | rfl
      · simp [X] at h0; norm_num at h0
      · simp [X] at h1; norm_num at h1
      · rfl
      · simp [X] at h0; norm_num at h0
      · simp [X] at h0; norm_num at h0
  have hb3_step2 : (1 / 16 : ℝ) ≤ mgBudget 1 (1 / 2) v G {2} 3 := by
    have hin0 : mgInFlow 1 (1 / 2) v G {2} 0 = 1 / 2 := by
      rw [mgInFlow_eq 1 (1 / 2) v hG {2} 0, mgLeafBudget_def, hL, hch 0,
        show ({0} : Finset (Fin 5)) \ {2} = {0} by decide]; simp [v]
    have hs0 : G.parents 0 \ {2} = {1, 3} := by rw [hpar 0]; ext z; fin_cases z <;> decide
    have hin3 : mgInFlow 1 (1 / 2) v G {2} 3 = 1 / 4 := by
      rw [mgInFlow_eq 1 (1 / 2) v hG {2} 3, mgLeafBudget_def, hL, hch 3, Finset.sum_singleton,
        mgEdgeShare_def, hs0, hpar 0, hin0]; simp [hpair13]; norm_num
    have hs3 : G.parents 3 \ {2} = {4} := by rw [hpar 3]; ext z; fin_cases z <;> decide
    have hr3 : G.parents 3 ∩ {2} = {2} := by rw [hpar 3]; ext z; fin_cases z <;> decide
    rw [mgBudget_eq_postFlow 1 (1 / 2) v hG {2} 3, hs3, hr3, hpar 3, hin3]; simp [hpair24]; norm_num
  have h4_mem_step2 : (4 : Fin 5) ∈ (mgOuterStep 1 (1 / 2) v G p)^[2] ∅ := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hstep1_eq, mgOuterStep_eq_union]
    simp only [Finset.mem_union, ↓reduceIte, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inr (Or.inr ⟨3, by simpa [p] using hb3_step2,
      WeightedDigraph.mem_ancestors_iff_parent_or_exists.mpr
        (Or.inl (WeightedDigraph.mem_parents_iff.mpr ((hedges 4 3).mpr (by simp))))⟩)
  have hvec2 : ∀ (u w : Fin 2 → ℝ), u 0 = w 0 → u 1 = w 1 → u = w := fun u w h0 h1 ↦ by
    ext k; fin_cases k <;> assumption
  have hbox2 : ∀ (u : Fin 2 → ℝ), 0 ≤ u 0 → u 0 ≤ 1 / 2 → 1 / 2 ≤ u 1 → u 1 ≤ 1 →
      u ∈ mgBoxA 2 := fun u a b c d ↦ mem_mgBoxA_iff.mpr fun k ↦ by
    fin_cases k <;> simp [mgOriginA_apply] <;> constructor <;> linarith
  refine ⟨X, p, v, fun i ↦ ?_, fun ⟨c, r⟩ ↦ ?_, fun i ↦ by fin_cases i <;> simp [p],
      fun _ ↦ by simp [v], (4 : Fin 5), ?_, by simp [p]; norm_num,
      hbox2 _ (by simp [X]) (by simp [X]) (by simp [X]; norm_num) (by simp [X])⟩
  · fin_cases i
    · exact Or.inr ⟨(0, 0), hvec2 _ _ (by simp [X, mgGridAtom_apply])
        (by simp [X, mgGridAtom_apply]; norm_num)⟩
    · exact Or.inr ⟨(1, 0), hvec2 _ _ (by simp [X, mgGridAtom_apply])
        (by simp [X, mgGridAtom_apply]; norm_num)⟩
    · exact Or.inl (hbox2 _ (by simp [X]) (by simp [X]) (by simp [X]) (by simp [X]; norm_num))
    · exact Or.inl (hbox2 _ (by simp [X]) (by simp [X]) (by simp [X]) (by simp [X]; norm_num))
    · exact Or.inl (hbox2 _ (by simp [X]) (by simp [X]) (by simp [X]; norm_num) (by simp [X]))
  · fin_cases c <;> fin_cases r
    · exact ⟨0, hvec2 _ _ (by simp [X, mgGridAtom_apply]) (by simp [X, mgGridAtom_apply]; norm_num)⟩
    · exact ⟨1, hvec2 _ _ (by simp [X, mgGridAtom_apply]) (by simp [X, mgGridAtom_apply]; norm_num)⟩
  · rw [rMG_def]
    have hstep : ∀ k : ℕ, (mgOuterStep 1 (1 / 2) v G p)^[2] ∅ ⊆
        (mgOuterStep 1 (1 / 2) v G p)^[k + 2] ∅ := fun k ↦ by
      induction k with
      | zero => exact Finset.Subset.rfl
      | succ k ih =>
        rw [Nat.succ_add, Function.iterate_succ_apply' (mgOuterStep 1 (1 / 2) v G p) (k + 2) ∅]
        exact ih.trans (subset_mgOuterStep 1 (1 / 2) v G p _)
    exact hstep 3 h4_mem_step2


end Papers.arxiv_2305_04852

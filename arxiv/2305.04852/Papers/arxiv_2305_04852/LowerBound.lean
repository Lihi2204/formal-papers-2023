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

public import Papers.arxiv_2305_04852.AntichainLowerBound

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Varying-Marginal Regularity Analysis and Main Minimax Regret Lower Bound

This module completes Section 3.3 and Appendix A.3 of Müller, Reeve, Cannings, and Samworth
(`arXiv:2305.04852v1`), analyzing the varying-marginal antichain family `varyingMarginalLaw`
(Lemma 15, establishing both a boundary counterexample for `\theta \in (1, 2)` and regularity on
`classMon d σ ∩ classReg d τ γ lam θ` for `\theta \ge 4^d`) and combining the nonparametric and
parametric lower bounds from `Papers.«arxiv-2305.04852».AntichainLowerBound` to prove Theorem 11
(`forall_exists_minimax_lower_bound`, `minimax_lower_bound_explicit`, `minimax_lower_bound`,
`thm_lowerBound`) unconditionally for all `\theta > 1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04852».varyingMarginalSet`, `Papers.«arxiv-2305.04852».varyingMarginal`,
  `Papers.«arxiv-2305.04852».varyingMarginalLaw`:
  shifted-cell support `J_S`, restricted Lebesgue marginal `\mu_S`, and varying-marginal Gaussian
  antichain law `P_S`.
* `Papers.«arxiv-2305.04852».not_varyingMarginalLaw_mem_classReg_of_lt_two`,
  `Papers.«arxiv-2305.04852».not_varyingMarginalLaw_mem_classReg`,
  `Papers.«arxiv-2305.04852».varyingMarginalLaw_mem_classMon_inter_classReg`:
  boundary counterexample at `d = q = 2`, `\theta \in (1, 2)` and repaired Lemma 15 membership for
  `\theta \ge 4^d`.
* `Papers.«arxiv-2305.04852».lowerBoundConst`,
  `Papers.«arxiv-2305.04852».forall_exists_minimax_lower_bound`,
  `Papers.«arxiv-2305.04852».minimax_lower_bound_explicit`,
  `Papers.«arxiv-2305.04852».minimax_lower_bound`,
  `Papers.«arxiv-2305.04852».thm_lowerBound`:
  explicit constant `c(d, \gamma) \in (0, 1)` and main combined minimax regret lower bound
  (Theorem 11).

## Source correspondence

* Section 3.3 (`ISS.tex` lines 690–724) and Appendix A.3 (`ISS.tex` lines 1690–1790):
  - Lemma 15 (`\label{lemma:varyingMarginal_properties}`,
    `not_varyingMarginalLaw_mem_classReg_of_lt_two`,
    `varyingMarginalLaw_mem_classMon_inter_classReg`).
  - Theorem 11 (`\label{thm:lowerBound}`, `forall_exists_minimax_lower_bound`,
    `minimax_lower_bound`, `thm_lowerBound`).

## Formalization notes

* In Lemma 15 (`\label{lemma:varyingMarginal_properties}`, `ISS.tex` line 1732 of
  `arXiv:2305.04852v1`), at `d = q = 2`, `W = {(0, 1), (1, 0)}`, `S = \emptyset`, the boundary
  point `x_0 = (1, 1)` lies in `\mathcal{X}_\tau(\eta_\emptyset) \cap \mathrm{supp}(\mu_\emptyset)`
  with `\mu_\emptyset(\bar{B}(x_0, 1)) = 1/2 < \theta^{-1}` for `\theta \in (1, 2)`
  (`not_varyingMarginalLaw_mem_classReg_of_lt_two`); regularity holds for `\theta \ge 4^d`
  (`varyingMarginalLaw_mem_classMon_inter_classReg`), while Proposition 16 and Theorem 11 hold
  unconditionally for all `\theta > 1` via uniform-marginal Assouad coupling.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_04852

noncomputable section


/-! ### Section 1: Varying-Marginal Antichain Laws, Boundary Counterexample, and Repair -/

/-- Borel support set `J_S` for the varying-marginal hypercube construction (`ISS.tex` l. 1693). -/
def varyingMarginalSet (d q : ℕ) (W S : Finset (Fin d → Fin q)) : Set (Fin d → ℝ) :=
  (unitCube d \ ⋃ j ∈ W \ S, gridCell d q j) ∪
    ⋃ j ∈ W \ S, (fun x : Fin d → ℝ ↦ x - 1) '' gridCell d q j

lemma varyingMarginalSet_def (d q : ℕ) (W S : Finset (Fin d → Fin q)) :
    varyingMarginalSet d q W S = (unitCube d \ ⋃ j ∈ W \ S, gridCell d q j) ∪
      ⋃ j ∈ W \ S, (fun x : Fin d → ℝ ↦ x - 1) '' gridCell d q j := by rfl

private lemma volume_pi_Ico_const {d : ℕ} (a : Fin d → ℝ) {len : ℝ} (hlen : 0 ≤ len) :
    (volume : Measure (Fin d → ℝ)) (Set.pi Set.univ fun l ↦ Set.Ico (a l) (a l + len)) =
      ENNReal.ofReal (len ^ d) := by
  rw [volume_pi, Measure.pi_pi]; simp only [Real.volume_Ico, add_sub_cancel_left, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hlen]

private lemma volume_pi_Icc_const {d : ℕ} (a : Fin d → ℝ) {len : ℝ} (hlen : 0 ≤ len) :
    (volume : Measure (Fin d → ℝ)) (Set.pi Set.univ fun l ↦ Set.Icc (a l) (a l + len)) =
      ENNReal.ofReal (len ^ d) := by
  rw [volume_pi, Measure.pi_pi]; simp only [Real.volume_Icc, add_sub_cancel_left, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hlen]

private lemma image_sub_one_gridCell_eq (d q : ℕ) (j : Fin d → Fin q) :
    (fun x : Fin d → ℝ ↦ x - 1) '' gridCell d q j = Set.pi Set.univ fun l : Fin d ↦
      Set.Ico ((j l : ℝ) / (q : ℝ) - 1) (((j l : ℝ) + 1) / (q : ℝ) - 1) := by
  ext y; simp only [Set.mem_image, mem_gridCell_iff, Set.mem_pi, Set.mem_univ, Set.mem_Ico,
    forall_true_left]
  exact ⟨fun ⟨x, hx, hxy⟩ l ↦ by
      subst hxy; simp only [Pi.sub_apply, Pi.one_apply]
      exact ⟨by linarith [(hx l).1], by linarith [(hx l).2]⟩,
    fun hy ↦ ⟨y + 1, fun l ↦ by
      simp only [Pi.add_apply, Pi.one_apply]
      exact ⟨by linarith [(hy l).1], by linarith [(hy l).2]⟩, by ext l; simp⟩⟩

lemma measurableSet_varyingMarginalSet (d q : ℕ) (W S : Finset (Fin d → Fin q)) :
    MeasurableSet (varyingMarginalSet d q W S) := by
  rw [varyingMarginalSet_def]; refine ((measurableSet_unitCube d).diff
    ((W \ S).measurableSet_biUnion fun j _ ↦ measurableSet_gridCell d q j)).union
    ((W \ S).measurableSet_biUnion fun j _ ↦ ?_)
  rw [image_sub_one_gridCell_eq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

lemma volume_varyingMarginalSet {d q : ℕ} (hd : 1 ≤ d) (W S : Finset (Fin d → Fin q)) :
    (volume : Measure (Fin d → ℝ)) (varyingMarginalSet d q W S) = 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hemp : W \ S = ∅ :=
      Finset.eq_empty_of_forall_notMem fun j _ ↦ Fin.elim0 (j ⟨0, by omega⟩)
    simp [varyingMarginalSet_def, hemp, volume_unitCube]
  · let U := ⋃ j ∈ W \ S, gridCell d q j
    let V := ⋃ j ∈ W \ S, (fun x : Fin d → ℝ ↦ x - 1) '' gridCell d q j
    have hV_m : MeasurableSet V := (W \ S).measurableSet_biUnion fun j _ ↦ by
      rw [image_sub_one_gridCell_eq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
    have hdisj_UV : Disjoint (unitCube d \ U) V := Set.disjoint_left.mpr fun x hxU hxV ↦ by
      obtain ⟨j, _, hxj⟩ := Set.mem_iUnion₂.mp hxV; rw [image_sub_one_gridCell_eq] at hxj
      let l₀ : Fin d := ⟨0, by omega⟩; have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hj1 : ((j l₀ : ℝ) + 1) / (q : ℝ) ≤ 1 :=
        (div_le_one hq_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (j l₀).isLt)
      linarith [(Set.mem_pi.mp hxj l₀ (Set.mem_univ l₀)).2, (mem_unitCube_iff.mp hxU.1 l₀).1]
    have hvol_eq : (volume : Measure (Fin d → ℝ)) V = (volume : Measure (Fin d → ℝ)) U := by
      have hdisj_V : ((W \ S : Finset _) : Set _).PairwiseDisjoint
          (fun j ↦ (fun x : Fin d → ℝ ↦ x - 1) '' gridCell d q j) :=
        fun j₁ _ j₂ _ hne ↦ Set.disjoint_left.mpr fun y ⟨x₁, hx₁, he₁⟩ ⟨x₂, hx₂, he₂⟩ ↦
          Set.disjoint_left.mp (pairwiseDisjoint_gridCell d q hne) hx₁
            (by convert hx₂ using 1; ext l; have := congrFun (he₁.trans he₂.symm) l
                simp at this; linarith)
      rw [measure_biUnion_finset hdisj_V (fun j _ ↦ by
            rw [image_sub_one_gridCell_eq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico),
        measure_biUnion_finset (fun _ _ _ _ hne ↦ pairwiseDisjoint_gridCell d q hne)
          (fun j _ ↦ measurableSet_gridCell d q j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [image_sub_one_gridCell_eq, volume_gridCell hq j,
        show (fun l : Fin d ↦ Set.Ico ((j l : ℝ) / (q : ℝ) - 1) (((j l : ℝ) + 1) / (q : ℝ) - 1)) =
          fun l ↦ Set.Ico ((j l : ℝ) / (q : ℝ) - 1) (((j l : ℝ) / (q : ℝ) - 1) + 1 / (q : ℝ)) from
            funext fun l ↦ by congr 1; ring, volume_pi_Ico_const _ (by positivity), one_div_pow]
    rw [varyingMarginalSet_def, measure_union hdisj_UV hV_m, hvol_eq,
      ← measure_union disjoint_sdiff_self_left
        ((W \ S).measurableSet_biUnion fun j _ ↦ measurableSet_gridCell d q j),
      sdiff_union_of_subset (Set.iUnion₂_subset fun j _ ↦ gridCell_subset_unitCube d q j),
      volume_unitCube]

/-- Covariate marginal `\mu_S = \mathrm{Leb}|_{J_S}` restricting Lebesgue measure on `Fin d → ℝ`. -/
def varyingMarginal (d q : ℕ) (W S : Finset (Fin d → Fin q)) : Measure (Fin d → ℝ) :=
  (volume : Measure (Fin d → ℝ)).restrict (varyingMarginalSet d q W S)

lemma varyingMarginal_def (d q : ℕ) (W S : Finset (Fin d → Fin q)) : varyingMarginal d q W S =
    (volume : Measure (Fin d → ℝ)).restrict (varyingMarginalSet d q W S) := by rfl

/-- For every `d \ge 1`, `varyingMarginal d q W S` is a Borel probability measure on `Fin d → ℝ`. -/
theorem isProbabilityMeasure_varyingMarginal {d q : ℕ} (hd : 1 ≤ d)
    (W S : Finset (Fin d → Fin q)) : IsProbabilityMeasure (varyingMarginal d q W S) :=
  ⟨by rw [varyingMarginal_def, Measure.restrict_apply_univ, volume_varyingMarginalSet hd]⟩

/-- Varying-marginal antichain law `P_S` with marginal `varyingMarginal d q W S`. -/
def varyingMarginalLaw (d q : ℕ) (σ τ γ lam : ℝ)
    (W S : Finset (Fin d → Fin q)) : CovariateResponseLaw d where
  marginal := varyingMarginal d q W S
  cond := gaussianKernel (antichainRegFun τ γ lam W S) σ

lemma varyingMarginalLaw_def (d q : ℕ) (σ τ γ lam : ℝ) (W S : Finset (Fin d → Fin q)) :
    varyingMarginalLaw d q σ τ γ lam W S =
      ⟨varyingMarginal d q W S, gaussianKernel (antichainRegFun τ γ lam W S) σ⟩ := by rfl

@[simp] lemma varyingMarginalLaw_marginal (d q : ℕ) (σ τ γ lam : ℝ) (W S : Finset (Fin d → Fin q)) :
    (varyingMarginalLaw d q σ τ γ lam W S).marginal = varyingMarginal d q W S := by rfl

@[simp] lemma varyingMarginalLaw_cond_apply (d q : ℕ) (σ τ γ lam : ℝ)
    (W S : Finset (Fin d → Fin q)) (x : Fin d → ℝ) :
    (varyingMarginalLaw d q σ τ γ lam W S).cond x =
      gaussianReal (antichainRegFun τ γ lam W S x) (.mk (σ ^ 2) (sq_nonneg σ)) :=
  gaussianKernel_apply (measurable_antichainRegFun τ γ lam W S) σ x

@[simp] lemma varyingMarginalLaw_regFun (d q : ℕ) (σ τ γ lam : ℝ) (W S : Finset (Fin d → Fin q)) :
    (varyingMarginalLaw d q σ τ γ lam W S).regFun = antichainRegFun τ γ lam W S := by
  ext x
  rw [CovariateResponseLaw.regFun_def, varyingMarginalLaw_cond_apply, integral_id_gaussianReal]

lemma isJointProbLaw_varyingMarginalLaw {d q : ℕ} (hd : 1 ≤ d) (σ τ γ lam : ℝ)
    (W S : Finset (Fin d → Fin q)) : IsJointProbLaw (varyingMarginalLaw d q σ τ γ lam W S) :=
  (isJointProbLaw_def _).mpr
    ⟨by rw [varyingMarginalLaw_marginal]; exact isProbabilityMeasure_varyingMarginal hd W S,
      by rw [varyingMarginalLaw_def]; infer_instance⟩

/-- The off-diagonal pair `{![0, 1], ![1, 0]}` in `Fin 2 → Fin 2` is a discrete antichain. -/
lemma isAntichain_counterexample_fin2 :
    IsAntichain (· ≤ ·) (({![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) : Set (Fin 2 → Fin 2)) := by
  intro a ha b hb hab hle
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hab rfl
  · have h1 := hle 1; simp at h1
  · have h0 := hle 0; simp at h0
  · exact hab rfl

/-- Boundary counterexample to unrestricted `\theta > 1` regularity of `varyingMarginalLaw` at
`d = q = 2`, `W = {![0, 1], ![1, 0]}`, `S = ∅`, and `\theta \in (1, 2)`. -/
theorem not_varyingMarginalLaw_mem_classReg_of_lt_two
    (σ τ γ : ℝ) {lam θ : ℝ} (hlam : 0 < lam) (hθ : θ ∈ Set.Ioo (1 : ℝ) 2) :
    varyingMarginalLaw 2 2 σ τ γ lam {![0, 1], ![1, 0]} ∅ ∉ classReg 2 τ γ lam θ := by
  intro hmem; let j₀₁ : Fin 2 → Fin 2 := ![0, 1]; let j₁₀ : Fin 2 → Fin 2 := ![1, 0]
  let W : Finset (Fin 2 → Fin 2) := {j₀₁, j₁₀}
  have hW : IsAntichain (· ≤ ·) (W : Set (Fin 2 → Fin 2)) := isAntichain_counterexample_fin2
  let P := varyingMarginalLaw 2 2 σ τ γ lam W ∅; let x₀ : Fin 2 → ℝ := ![1, 1]
  have hx₀_sup : x₀ ∈ superLevelSet τ P.regFun := by
    rw [varyingMarginalLaw_regFun,
      superLevelSet_antichainRegFun (by norm_num) hlam hW (Finset.empty_subset W)]
    refine Or.inr (mem_upperGridRegion_iff.mpr ⟨j₀₁, by simp [W], ?_, ![0, 1 / 2], ?_, ?_⟩)
    · intro hx; have h0 := (mem_gridCell_iff.mp hx 0).2; norm_num [x₀, j₀₁] at h0
    · rw [mem_gridCell_iff]; intro l; fin_cases l <;> norm_num [j₀₁]
    · intro l; fin_cases l <;> norm_num [x₀]
  have hx₀_supp : x₀ ∈ P.marginal.support := by
    rw [varyingMarginalLaw_marginal, Measure.mem_support_iff_forall]
    intro G hG; obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hG
    let δ : ℝ := min (ε / 2) (1 / 2); have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    let B : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (1 - δ) ((1 - δ) + δ)
    have hB_sub_G : B ⊆ G := fun y hy ↦ hball <| (Metric.mem_ball.trans (dist_pi_lt_iff hε)).mpr
      fun l ↦ by
        have hyl := Set.mem_pi.mp hy l (Set.mem_univ l)
        have hx₀l : x₀ l = 1 := by fin_cases l <;> rfl
        rw [hx₀l, Real.dist_eq, abs_of_nonpos (by linarith [hyl.2])]
        linarith [hyl.1, min_le_left (ε / 2) (1 / 2)]
    have hB_sub_J : B ⊆ varyingMarginalSet 2 2 W ∅ := fun y hy ↦ by
      refine Or.inl ⟨mem_unitCube_iff.mpr fun l ↦ ?_, fun hyU ↦ ?_⟩
      · have hyl := Set.mem_pi.mp hy l (Set.mem_univ l)
        exact ⟨by linarith [hyl.1, min_le_right (ε / 2) (1 / 2)], by linarith [hyl.2]⟩
      · obtain ⟨j, hjW, hyj⟩ := Set.mem_iUnion₂.mp hyU
        simp only [Finset.sdiff_empty, W, Finset.mem_insert, Finset.mem_singleton] at hjW
        rcases hjW with rfl | rfl
        · have h0 := (mem_gridCell_iff.mp hyj 0).2; norm_num [j₀₁] at h0
          linarith [(Set.mem_pi.mp hy 0 (Set.mem_univ 0)).1, min_le_right (ε / 2) (1 / 2)]
        · have h1 := (mem_gridCell_iff.mp hyj 1).2; norm_num [j₁₀] at h1
          linarith [(Set.mem_pi.mp hy 1 (Set.mem_univ 1)).1, min_le_right (ε / 2) (1 / 2)]
    have hpos_B : 0 < varyingMarginal 2 2 W ∅ B := by
      rw [varyingMarginal_def,
        Measure.restrict_apply (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
        Set.inter_eq_left.mpr hB_sub_J, volume_pi_Icc_const _ hδ_pos.le, ENNReal.ofReal_pos]
      exact pow_pos hδ_pos 2
    exact hpos_B.trans_le (measure_mono hB_sub_G)
  have hball_inter : Metric.closedBall x₀ 1 ∩ varyingMarginalSet 2 2 W ∅ =
      unitCube 2 \ (gridCell 2 2 j₀₁ ∪ gridCell 2 2 j₁₀) := by
    ext y; have hball_iff : y ∈ Metric.closedBall x₀ 1 ↔ ∀ l : Fin 2, 0 ≤ y l ∧ y l ≤ 2 := by
      rw [← supClosedBall_def, mem_supClosedBall_iff zero_le_one]
      refine ⟨fun h l ↦ ?_, fun h l ↦ ?_⟩ <;> (have hx₀l : x₀ l = 1 := by fin_cases l <;> rfl)
      · have hl := abs_le.mp (h l); rw [hx₀l] at hl; exact ⟨by linarith, by linarith⟩
      · rw [hx₀l, abs_le]; exact ⟨by linarith [(h l).1], by linarith [(h l).2]⟩
    rw [Set.mem_inter_iff, hball_iff, varyingMarginalSet_def, Set.mem_union,
      show (⋃ j ∈ W \ ∅, gridCell 2 2 j) = gridCell 2 2 j₀₁ ∪ gridCell 2 2 j₁₀ by ext z; simp [W]]
    refine ⟨?_, fun hy ↦ ⟨fun l ↦ ⟨(mem_unitCube_iff.mp hy.1 l).1,
      by linarith [(mem_unitCube_iff.mp hy.1 l).2]⟩, Or.inl hy⟩⟩
    rintro ⟨h02, hy1 | hy2⟩
    · exact hy1
    · obtain ⟨j, _, hyj⟩ := Set.mem_iUnion₂.mp hy2; rw [image_sub_one_gridCell_eq] at hyj
      have hj0 : ((j 0 : ℝ) + 1) / 2 ≤ 1 :=
        (div_le_one two_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (j 0).isLt)
      linarith [(Set.mem_pi.mp hyj 0 (Set.mem_univ 0)).2, (h02 0).1]
  have hmass_half : P.marginal.real (Metric.closedBall x₀ 1) = 1 / 2 := by
    have hj_ne : j₀₁ ≠ j₁₀ := fun h ↦ by have := congrFun h 0; simp [j₀₁, j₁₀] at this
    have hvol_u : (volume : Measure (Fin 2 → ℝ)) (gridCell 2 2 j₀₁ ∪ gridCell 2 2 j₁₀) =
        ENNReal.ofReal (1 / 2) := by
      rw [measure_union (pairwiseDisjoint_gridCell 2 2 hj_ne) (measurableSet_gridCell 2 2 j₁₀),
        volume_gridCell (by norm_num) j₀₁, volume_gridCell (by norm_num) j₁₀,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [varyingMarginalLaw_marginal, varyingMarginal_def, Measure.real,
      Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, hball_inter,
      measure_sdiff (Set.union_subset (gridCell_subset_unitCube 2 2 j₀₁)
          (gridCell_subset_unitCube 2 2 j₁₀))
        ((measurableSet_gridCell 2 2 j₀₁).union (measurableSet_gridCell 2 2 j₁₀)).nullMeasurableSet
        (by rw [hvol_u]; exact ENNReal.ofReal_ne_top),
      volume_unitCube 2, hvol_u, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have hlo := ((mem_classReg_iff.mp hmem).2.1 x₀ ⟨hx₀_sup, hx₀_supp⟩ 1 ⟨zero_lt_one, le_rfl⟩).1
  rw [hmass_half, one_pow, mul_one] at hlo; have hθ_pos : 0 < θ := zero_lt_one.trans hθ.1
  have hmul := mul_le_mul_of_nonneg_left hlo hθ_pos.le
  rw [mul_inv_cancel₀ hθ_pos.ne'] at hmul; linarith [hθ.2]

/-- Concrete numerical instance of the varying-marginal counterexample at `\theta = 3 / 2 > 1`. -/
theorem not_varyingMarginalLaw_mem_classReg :
    varyingMarginalLaw 2 2 1 0 1 1 {![0, 1], ![1, 0]} ∅ ∉ classReg 2 0 1 1 (3 / 2) :=
  not_varyingMarginalLaw_mem_classReg_of_lt_two 1 0 1 zero_lt_one ⟨by norm_num, by norm_num⟩

private lemma exists_closedGridCell_of_mem_superLevelSet_inter_support_varyingMarginal
    {d q : ℕ} {τ γ lam : ℝ} {W S : Finset (Fin d → Fin q)} (hq : 1 ≤ q) (hlam : 0 < lam)
    (hW : IsAntichain (· ≤ ·) (W : Set (Fin d → Fin q))) (hSW : S ⊆ W) {x₀ : Fin d → ℝ}
    (hx₀ : x₀ ∈ superLevelSet τ (antichainRegFun τ γ lam W S) ∩
      (varyingMarginal d q W S).support) :
    ∃ j₀ : Fin d → Fin q, j₀ ∉ W \ S ∧
      ∀ l : Fin d, (j₀ l : ℝ) / (q : ℝ) ≤ x₀ l ∧ x₀ l ≤ ((j₀ l : ℝ) + 1) / (q : ℝ) := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let closedCell : (Fin d → Fin q) → Set (Fin d → ℝ) := fun j ↦
    Set.pi Set.univ fun l : Fin d ↦ Set.Icc ((j l : ℝ) / (q : ℝ)) (((j l : ℝ) + 1) / (q : ℝ))
  let Good : Finset (Fin d → Fin q) := Finset.univ \ (W \ S)
  let C : Set (Fin d → ℝ) :=
    (⋃ j ∈ Good, closedCell j) ∪ Set.pi Set.univ fun _ : Fin d ↦ Set.Iic (0 : ℝ)
  have hC_closed : IsClosed C :=
    (Good.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_set_pi fun _ _ ↦ isClosed_Icc).union
      (isClosed_set_pi fun _ _ ↦ isClosed_Iic)
  have hC_ae : x₀ ∈ C := by
    refine Measure.support_subset_of_isClosed hC_closed ?_ hx₀.2
    rw [mem_ae_iff, varyingMarginal_def, Measure.restrict_apply hC_closed.measurableSet.compl]
    let IcoCube : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1
    have hsub_null : Cᶜ ∩ varyingMarginalSet d q W S ⊆ unitCube d \ IcoCube := by
      rintro x ⟨hxC, hxJ | hxShift⟩
      · refine ⟨hxJ.1, fun hxIco ↦ hxC (Or.inl ?_)⟩
        dsimp [IcoCube] at hxIco; rw [← iUnion_gridCell_eq_pi_Ico hq] at hxIco
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxIco
        exact Set.mem_biUnion (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ j, fun hjWS ↦ hxJ.2 (Set.mem_biUnion hjWS hxj)⟩) fun l _ ↦
          ⟨(mem_gridCell_iff.mp hxj l).1, (mem_gridCell_iff.mp hxj l).2.le⟩
      · exfalso; refine hxC (Or.inr fun l _ ↦ ?_)
        obtain ⟨j, _, hxj⟩ := Set.mem_iUnion₂.mp hxShift; rw [image_sub_one_gridCell_eq] at hxj
        have hj1 : ((j l : ℝ) + 1) / (q : ℝ) ≤ 1 :=
          (div_le_one hq_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (j l).isLt)
        rw [Set.mem_Iic]; linarith [(Set.mem_pi.mp hxj l (Set.mem_univ l)).2]
    have hvol_ico : (volume : Measure (Fin d → ℝ)) IcoCube = 1 := by
      rw [volume_pi, Measure.pi_pi]; simp [Real.volume_Ico]
    refine measure_mono_null hsub_null ((measure_sdiff
      (by rw [unitCube_def]; exact Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet
      (by rw [hvol_ico]; exact ENNReal.one_ne_top)).trans ?_)
    rw [volume_unitCube d, hvol_ico, tsub_self]
  rcases hC_ae with hxGood | hxNeg
  · obtain ⟨j₀, hj₀G, hx₀j₀⟩ := Set.mem_iUnion₂.mp hxGood
    exact ⟨j₀, (Finset.mem_sdiff.mp hj₀G).2, fun l ↦ Set.mem_pi.mp hx₀j₀ l (Set.mem_univ l)⟩
  · have hx₀_nn : ∀ l : Fin d, 0 ≤ x₀ l := by
      have hsup := hx₀.1; rw [superLevelSet_antichainRegFun hq hlam hW hSW] at hsup
      rcases hsup with hxS | hxU
      · obtain ⟨k, _, hxk⟩ := Set.mem_iUnion₂.mp hxS
        exact fun l ↦ le_trans (by positivity) (mem_gridCell_iff.mp hxk l).1
      · obtain ⟨k, _, _, x', hx', hx'x₀⟩ := mem_upperGridRegion_iff.mp hxU
        exact fun l ↦ (le_trans (by positivity) (mem_gridCell_iff.mp hx' l).1).trans (hx'x₀ l)
    have hx₀_zero : x₀ = 0 := funext fun l ↦
      le_antisymm (Set.mem_pi.mp hxNeg l (Set.mem_univ l)) (hx₀_nn l)
    let z₀ : Fin d → Fin q := fun _ ↦ ⟨0, hq⟩
    refine ⟨z₀, fun hzWS ↦ ?_, fun l ↦ by rw [hx₀_zero]; simp [z₀, hq_pos.le]⟩
    obtain ⟨hzW, hzS⟩ := Finset.mem_sdiff.mp hzWS; have hsup := hx₀.1
    rw [hx₀_zero, mem_superLevelSet_iff, antichainRegFun_of_mem_gridCell_of_notMem hW hzW hzS
      (mem_gridCell_iff.mpr fun l ↦ by simp [z₀, hq_pos])] at hsup
    linarith [div_pos hlam (Real.rpow_pos_of_pos hq_pos γ)]

/-- Repaired Lemma 15 (`ISS.tex` l. 1732): for `\theta \ge 4^d`, `varyingMarginalLaw` belongs to
`classMon d σ ∩ classReg d τ γ lam θ`. -/
theorem varyingMarginalLaw_mem_classMon_inter_classReg {d q : ℕ} (σ τ : ℝ) {γ lam θ : ℝ}
    {W S : Finset (Fin d → Fin q)} (hd : 1 ≤ d) (hq : 1 ≤ q) (hγ : 0 < γ) (hlam : 0 < lam)
    (hθ : (4 : ℝ) ^ d ≤ θ) (hW : IsAntichain (· ≤ ·) (W : Set (Fin d → Fin q))) (hSW : S ⊆ W) :
    varyingMarginalLaw d q σ τ γ lam W S ∈ classMon d σ ∩ classReg d τ γ lam θ := by
  classical
  have hθ_gt_one : 1 < θ := lt_of_lt_of_le (one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) (by omega)) hθ
  have hbase := antichainLaw_mem_classMon_inter_classReg σ τ hd hq hγ hlam hθ_gt_one hW hSW
  have hprob := isJointProbLaw_varyingMarginalLaw hd σ τ γ lam W S
  refine ⟨mem_classMon_iff.mpr ⟨hprob, ?_, ?_⟩, mem_classReg_iff.mpr ⟨hprob, ?_, ?_⟩⟩
  · simpa [varyingMarginalLaw_regFun, antichainLaw_regFun] using (mem_classMon_iff.mp hbase.1).2.1
  · intro x; simpa [varyingMarginalLaw_regFun, varyingMarginalLaw_cond_apply, antichainLaw_regFun,
      antichainLaw_cond_apply] using (mem_classMon_iff.mp hbase.1).2.2 x
  · intro x₀ hx₀ r hr; have hr_pos : 0 < r := hr.1
    rw [varyingMarginalLaw_regFun] at hx₀; rw [varyingMarginalLaw_marginal] at hx₀ ⊢
    obtain ⟨j₀, hj₀_not, hx₀j₀⟩ :=
      exists_closedGridCell_of_mem_superLevelSet_inter_support_varyingMarginal hq hlam hW hSW hx₀
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hx₀_cube : x₀ ∈ unitCube d := mem_unitCube_iff.mpr fun l ↦
      ⟨le_trans (by positivity) (hx₀j₀ l).1, (hx₀j₀ l).2.trans
        ((div_le_one hq_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (j₀ l).isLt))⟩
    have hball_eq : ∀ ρ > 0, Metric.closedBall x₀ ρ =
        Set.pi Set.univ fun l : Fin d ↦ Set.Icc (x₀ l - ρ) (x₀ l + ρ) := fun ρ hρ ↦ by
      ext y; rw [← supClosedBall_def, mem_supClosedBall_iff hρ.le]
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left, abs_sub_le_iff]
      exact ⟨fun h l ↦ ⟨by linarith [(h l).2], by linarith [(h l).1]⟩,
        fun h l ↦ ⟨by linarith [(h l).2], by linarith [(h l).1]⟩⟩
    let _ := isProbabilityMeasure_varyingMarginal hd W S
    refine ⟨?_, ?_⟩
    · have hsmall : ∀ ρ ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)),
          ρ ^ d ≤ (varyingMarginal d q W S).real (Metric.closedBall x₀ ρ) := fun ρ hρ ↦ by
        let c : Fin d → ℝ := fun l ↦ max (x₀ l - ρ) ((j₀ l : ℝ) / (q : ℝ))
        let Box : Set (Fin d → ℝ) := Set.pi Set.univ fun l : Fin d ↦ Set.Ico (c l) (c l + ρ)
        have hBox_sub : Box ⊆ Metric.closedBall x₀ ρ ∩ varyingMarginalSet d q W S := fun y hy ↦ by
          have hyl := fun l ↦ Set.mem_pi.mp hy l (Set.mem_univ l)
          have hy_cell : y ∈ gridCell d q j₀ := mem_gridCell_iff.mpr fun l ↦ by
            refine ⟨le_trans (le_max_right _ _) (hyl l).1, (hyl l).2.trans_le ?_⟩
            have hadd : ((j₀ l : ℝ) + 1) / (q : ℝ) = (j₀ l : ℝ) / (q : ℝ) + 1 / (q : ℝ) := by ring
            rcases max_choice (x₀ l - ρ) ((j₀ l : ℝ) / (q : ℝ)) with hmax | hmax <;>
              (dsimp [c]; rw [hmax]; linarith [(hx₀j₀ l).2, hρ.2])
          refine ⟨?_, Or.inl ⟨gridCell_subset_unitCube d q j₀ hy_cell, fun hyU ↦ ?_⟩⟩
          · rw [hball_eq ρ hρ.1]; refine fun l _ ↦ ⟨le_trans (le_max_left _ _) (hyl l).1, ?_⟩
            have hc_le : c l ≤ x₀ l := max_le (by linarith [hρ.1]) (hx₀j₀ l).1
            linarith [hc_le, (hyl l).2]
          · obtain ⟨k, hkWS, hyk⟩ := Set.mem_iUnion₂.mp hyU
            exact Set.disjoint_left.mp
              (pairwiseDisjoint_gridCell d q (fun h : k = j₀ ↦ hj₀_not (h ▸ hkWS))) hyk hy_cell
        have hBox_vol : (varyingMarginal d q W S).real Box = ρ ^ d := by
          rw [varyingMarginal_def, Measure.real,
            Measure.restrict_apply (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico),
            Set.inter_eq_left.mpr (hBox_sub.trans Set.inter_subset_right),
            volume_pi_Ico_const c hρ.1.le, ENNReal.toReal_ofReal (pow_nonneg hρ.1.le d)]
        exact hBox_vol.symm.trans_le (measureReal_mono (hBox_sub.trans Set.inter_subset_left))
      refine ((mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hθ)
        (pow_nonneg hr.1.le d)).trans_eq (by rw [← inv_pow, ← mul_pow, inv_mul_eq_div])).trans ?_
      rcases le_or_gt r (1 / (q : ℝ)) with hr1 | hr1
      · exact (pow_le_pow_left₀ (by positivity) (by linarith [hr.1]) d).trans (hsmall r ⟨hr.1, hr1⟩)
      · rcases le_or_gt r (4 / (q : ℝ)) with hr4 | hr4
        · exact ((pow_le_pow_left₀ (by positivity)
            (by rw [div_le_div_iff₀ (by norm_num) hq_pos]; rw [le_div_iff₀ hq_pos] at hr4; linarith)
            d).trans (hsmall (1 / (q : ℝ)) ⟨by positivity, le_rfl⟩)).trans
            (measureReal_mono (Metric.closedBall_subset_closedBall hr1.le))
        · have hrq_gt4 : 4 < r * (q : ℝ) := by rwa [div_lt_iff₀ hq_pos] at hr4
          have hfl_ge4 : 4 ≤ ⌊r * (q : ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast hrq_gt4.le)
          let s : ℕ := ⌊r * (q : ℝ)⌋₊ - 1; have hs_pos : 0 < s := by omega
          have hfl_eq : (⌊r * (q : ℝ)⌋₊ : ℝ) = (s : ℝ) + 1 := by
            exact_mod_cast (show ⌊r * (q : ℝ)⌋₊ = s + 1 by omega)
          have hs_r_bound : r / 2 ≤ (s : ℝ) / (q : ℝ) := by
            rw [div_le_div_iff₀ two_pos hq_pos]
            linarith [show (2 : ℝ) ≤ (s : ℝ) by exact_mod_cast (by omega : 2 ≤ s),
              Nat.lt_floor_add_one (r * (q : ℝ))]
          let L : Fin d → ℝ := fun l ↦ max (x₀ l - r) 0
          let R : Fin d → ℝ := fun l ↦ min (x₀ l + r) 1
          have hLR : ∀ l : Fin d, 0 ≤ L l ∧ R l ≤ 1 ∧ r ≤ R l - L l := fun l ↦ by
            obtain ⟨hx0, hx1⟩ := mem_unitCube_iff.mp hx₀_cube l
            refine ⟨le_max_right _ _, min_le_right _ _, ?_⟩
            rcases le_total (x₀ l + r) 1 with h1 | h1 <;>
              rcases le_total (x₀ l - r) 0 with h2 | h2 <;>
              simp only [L, R, min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2] <;>
              linarith [hr.1, hr.2]
          let m : Fin d → ℕ := fun l ↦ ⌈L l * (q : ℝ)⌉₊
          have hm_lt : ∀ (l : Fin d) (i : Fin s),
              ((m l + i.val : ℕ) : ℝ) + 1 ≤ R l * (q : ℝ) ∧ m l + i.val < q := fun l i ↦ by
            have hm_ub := Nat.ceil_lt_add_one (mul_nonneg (hLR l).1 hq_pos.le)
            have hi_le : (i.val : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
            have hs_ub : (s : ℝ) + 1 ≤ r * (q : ℝ) := by
              linarith [Nat.floor_le (by positivity : 0 ≤ r * (q : ℝ))]
            have hsum_lt : ((m l + i.val : ℕ) : ℝ) + 1 ≤ R l * (q : ℝ) := by
              push_cast; linarith [mul_le_mul_of_nonneg_right
                (by linarith [(hLR l).2.2] : L l + r ≤ R l) hq_pos.le]
            refine ⟨hsum_lt, ?_⟩; dsimp [m] at hsum_lt; push_cast at hsum_lt
            have hlt_q : ((m l + i.val + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
              dsimp [m]; push_cast; linarith [mul_le_mul_of_nonneg_right (hLR l).2.1 hq_pos.le]
            have hnat : m l + i.val + 1 ≤ q := by exact_mod_cast hlt_q
            omega
          let emb : (Fin d → Fin s) → (Fin d → Fin q) :=
            fun v l ↦ ⟨m l + (v l).val, (hm_lt l (v l)).2⟩
          have hemb_inj : Function.Injective emb := fun v₁ v₂ heq ↦ funext fun l ↦
            Fin.ext (Nat.add_left_cancel (congrArg Fin.val (congrFun heq l)))
          let BadSub := (Finset.univ : Finset (Fin d → Fin s)).filter fun v ↦ emb v ∈ W \ S
          let GoodSub := (Finset.univ : Finset (Fin d → Fin s)).filter fun v ↦ emb v ∉ W \ S
          have hBad_le : BadSub.card ≤ s ^ (d - 1) := by
            let l₀ : Fin d := ⟨0, by omega⟩
            let proj : (Fin d → Fin s) → ({l : Fin d // l ≠ l₀} → Fin s) := fun v u ↦ v u.1
            have hinj_proj : Set.InjOn proj BadSub := fun v₁ hv₁ v₂ hv₂ hp ↦ by
              have hw₁ : emb v₁ ∈ W := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv₁).2).1
              have hw₂ : emb v₂ ∈ W := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv₂).2).1
              have heq_ne : ∀ l : Fin d, l ≠ l₀ → v₁ l = v₂ l := fun l hl ↦ congrFun hp ⟨l, hl⟩
              rcases le_total (v₁ l₀) (v₂ l₀) with hle0 | hle0
              · have hv_le : emb v₁ ≤ emb v₂ := fun l ↦ Fin.le_iff_val_le_val.mpr <|
                  (em (l = l₀)).elim (fun hl ↦ hl ▸ Nat.add_le_add_left hle0 _)
                    (fun hl ↦ by simp [emb, heq_ne l hl])
                by_contra hne; exact hW hw₁ hw₂ (fun h ↦ hne (hemb_inj h)) hv_le
              · have hv_le : emb v₂ ≤ emb v₁ := fun l ↦ Fin.le_iff_val_le_val.mpr <|
                  (em (l = l₀)).elim (fun hl ↦ hl ▸ Nat.add_le_add_left hle0 _)
                    (fun hl ↦ by simp [emb, heq_ne l hl])
                by_contra hne; exact hW hw₂ hw₁ (fun h ↦ hne (hemb_inj h).symm) hv_le
            refine (Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _)
              hinj_proj).trans_eq ?_
            rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
            have hc := Fintype.card_subtype_compl (fun l : Fin d ↦ l = l₀)
            have huniq : Fintype.card {l : Fin d // l = l₀} = 1 := @Fintype.card_unique _
              ({ default := ⟨l₀, rfl⟩, uniq := fun ⟨_, hl⟩ ↦ Subtype.ext hl } :
                Unique {l : Fin d // l = l₀}) _
            rw [Fintype.card_fin, huniq] at hc; rw [hc, Fintype.card_fin s]
          have hGood_ge : (s : ℝ) ^ d / 2 ≤ (GoodSub.card : ℝ) := by
            have hsum_c : BadSub.card + GoodSub.card = s ^ d := by
              rw [show GoodSub = Finset.univ \ BadSub by ext v; simp [GoodSub, BadSub], add_comm,
                Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _),
                Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin d, Fintype.card_fin s]
            have h2s : 2 * s ^ (d - 1) ≤ s ^ d := by
              rw [show s ^ d = s ^ (d - 1) * s by rw [← pow_succ, Nat.sub_add_cancel hd], mul_comm]
              exact Nat.mul_le_mul_left _ (show 2 ≤ s by omega)
            linarith [show (s : ℝ) ^ d ≤ 2 * (GoodSub.card : ℝ) by
              exact_mod_cast (show s ^ d ≤ 2 * GoodSub.card by omega)]
          have hsub_union : (⋃ v ∈ GoodSub, gridCell d q (emb v)) ⊆
              Metric.closedBall x₀ r ∩ varyingMarginalSet d q W S := fun y hy ↦ by
            obtain ⟨v, hvG, hyv⟩ := Set.mem_iUnion₂.mp hy
            have hv_not : emb v ∉ W \ S := (Finset.mem_filter.mp hvG).2
            refine ⟨?_, Or.inl ⟨gridCell_subset_unitCube d q (emb v) hyv, fun hyU ↦ ?_⟩⟩
            · rw [hball_eq r hr.1]; intro l _; have hyl := mem_gridCell_iff.mp hyv l
              have hm_le_emb : (m l : ℝ) ≤ ((emb v l : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_add_right (m l) (v l).val
              exact ⟨((le_max_left (x₀ l - r) 0).trans
                  (((le_div_iff₀ hq_pos).mpr (Nat.le_ceil (L l * (q : ℝ)))).trans
                    (div_le_div_of_nonneg_right hm_le_emb hq_pos.le))).trans hyl.1,
                hyl.2.le.trans (((div_le_iff₀ hq_pos).mpr (hm_lt l (v l)).1).trans
                  (min_le_left (x₀ l + r) 1))⟩
            · obtain ⟨k, hkWS, hyk⟩ := Set.mem_iUnion₂.mp hyU
              exact Set.disjoint_left.mp (pairwiseDisjoint_gridCell d q
                (fun h : k = emb v ↦ hv_not (h ▸ hkWS))) hyk hyv
          have hmeas_G : (varyingMarginal d q W S).real (⋃ v ∈ GoodSub, gridCell d q (emb v)) =
              (GoodSub.card : ℝ) * (1 / (q : ℝ) ^ d) := by
            rw [measureReal_biUnion_finset
                (fun _ _ _ _ hne ↦ pairwiseDisjoint_gridCell d q (fun h ↦ hne (hemb_inj h)))
                fun v _ ↦ measurableSet_gridCell d q (emb v),
              Finset.sum_congr rfl fun v hvG ↦ by
                rw [varyingMarginal_def, Measure.real,
                  Measure.restrict_apply (measurableSet_gridCell d q (emb v)),
                  Set.inter_eq_left.mpr (fun y hy ↦ (hsub_union (Set.mem_biUnion hvG hy)).2),
                  ← Measure.real, volume_real_gridCell hq (emb v)],
              Finset.sum_const, nsmul_eq_mul]
          have hhalf_pow : (1 / 2 : ℝ) ^ d ≤ 1 / 2 :=
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd).trans_eq (pow_one _)
          calc (r / 4) ^ d = (1 / 2 : ℝ) ^ d * (r / 2) ^ d := by rw [← mul_pow]; ring
            _ ≤ (1 / 2 : ℝ) * ((s : ℝ) / (q : ℝ)) ^ d :=
                (mul_le_mul_of_nonneg_right hhalf_pow (pow_nonneg (by positivity) d)).trans
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs_r_bound d)
                    (by norm_num))
            _ ≤ (GoodSub.card : ℝ) * (1 / (q : ℝ) ^ d) :=
                (by rw [div_pow]; ring : (1 / 2 : ℝ) * ((s : ℝ) / (q : ℝ)) ^ d =
                  ((s : ℝ) ^ d / 2) * (1 / (q : ℝ) ^ d)).trans_le
                  (mul_le_mul_of_nonneg_right hGood_ge (by positivity))
            _ ≤ _ := hmeas_G.symm.trans_le
                (measureReal_mono (hsub_union.trans Set.inter_subset_left))
    · have hvol_ball : (volume : Measure (Fin d → ℝ)) (Metric.closedBall x₀ r) =
          ENNReal.ofReal ((2 * r) ^ d) := by
        rw [hball_eq r hr.1, show (fun l : Fin d ↦ Set.Icc (x₀ l - r) (x₀ l + r)) =
            fun l ↦ Set.Icc (x₀ l - r) ((x₀ l - r) + 2 * r) from funext fun l ↦ by congr 1; ring,
          volume_pi_Icc_const _ (by positivity)]
      have hle_vol : (varyingMarginal d q W S) (Metric.closedBall x₀ r) ≤
          ENNReal.ofReal ((2 * r) ^ d) := by
        rw [varyingMarginal_def, Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
        exact (measure_mono Set.inter_subset_left).trans_eq hvol_ball
      exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_vol).trans_eq
        (ENNReal.toReal_ofReal (pow_nonneg (by positivity) d))).trans
        (le_mul_of_one_le_left (pow_nonneg (by positivity) d) hθ_gt_one.le)
  · intro x₀ hx₀ r hr; rw [varyingMarginalLaw_regFun, varyingMarginalLaw_marginal] at hx₀
    obtain ⟨j₀, _, hx₀j₀⟩ :=
      exists_closedGridCell_of_mem_superLevelSet_inter_support_varyingMarginal hq hlam hW hSW hx₀
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hx₀_cube : x₀ ∈ (antichainLaw d q σ τ γ lam W S).marginal.support := by
      rw [antichainLaw_marginal, support_unitCubeUnif]
      exact mem_unitCube_iff.mpr fun l ↦ ⟨le_trans (by positivity) (hx₀j₀ l).1,
        (hx₀j₀ l).2.trans
          ((div_le_one hq_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (j₀ l).isLt))⟩
    simpa [varyingMarginalLaw_regFun, antichainLaw_regFun] using
      (mem_classReg_iff.mp hbase.2).2.2 x₀
        ⟨by simpa [antichainLaw_regFun] using hx₀.1, hx₀_cube⟩ r hr

/-! ### Section 2: Combined Main Minimax Regret Lower Bound -/

/-- Explicit `(d, \gamma)`-dependent constant `c(d, \gamma)` in the combined minimax lower bound. -/
def lowerBoundConst (d : ℕ) (γ : ℝ) : ℝ :=
  1 / (1408 * (d : ℝ) * (32 : ℝ) ^ (1 / (d : ℝ)) * (13 : ℝ) ^ (1 / (2 * γ + (d : ℝ))))

lemma lowerBoundConst_def (d : ℕ) (γ : ℝ) : lowerBoundConst d γ =
    1 / (1408 * (d : ℝ) * (32 : ℝ) ^ (1 / (d : ℝ)) * (13 : ℝ) ^ (1 / (2 * γ + (d : ℝ)))) := by rfl

/-- For every `d \ge 1` and `\gamma > 0`, `lowerBoundConst d γ` lies strictly in `(0, 1)`. -/
theorem lowerBoundConst_mem_Ioo {d : ℕ} {γ : ℝ} (hd : 1 ≤ d) (hγ : 0 < γ) :
    lowerBoundConst d γ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ 1408 * (d : ℝ))
    (Real.one_le_rpow (by norm_num) (by positivity) : 1 ≤ (32 : ℝ) ^ (1 / (d : ℝ)))
  have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ 1408 * (d : ℝ) * (32 : ℝ) ^ (1 / (d : ℝ)))
    (Real.one_le_rpow (by norm_num) (by positivity) : 1 ≤ (13 : ℝ) ^ (1 / (2 * γ + (d : ℝ))))
  rw [lowerBoundConst_def]; exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- Explicit-constant combined minimax regret lower bound in quantifier form (`\forall \hat{A}`,
`\exists P`, `ISS.tex` Theorem 11). -/
theorem forall_exists_minimax_lower_bound {d n : ℕ} {α σ γ lam θ : ℝ} (τ : ℝ)
    (hd : 1 ≤ d) (hσ : 0 < σ) (hγ : 0 < γ) (hlam : 0 < lam) (hθ : 1 < θ)
    (hn : 1 ≤ n) (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    let Fam := classMon d σ ∩ classReg d τ γ lam θ
    ∀ Â ∈ typeIControlSets n τ α Fam, ∃ P ∈ Fam,
      lowerBoundConst d γ *
        min 1 ((σ ^ 2 / ((n : ℝ) * lam ^ 2) * logPlus (1 / (5 * α))) ^ (1 / (2 * γ + (d : ℝ))) +
          1 / (n : ℝ) ^ (1 / (d : ℝ))) ≤
        ∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ Â 𝒟) ∂(P.sampleMeasure n) := by
  classical
  intro Fam Â hÂ_mem; have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlp_pos : 0 < logPlus (1 / (5 * α)) := logPlus_pos _
  have hexp_pos : 0 < 2 * γ + (d : ℝ) := by positivity
  let e : ℝ := 1 / (2 * γ + (d : ℝ)); have he_pos : 0 < e := by dsimp [e]; positivity
  let Y : ℝ := σ ^ 2 / lam ^ 2 * logPlus (1 / (5 * α))
  have hY_pos : 0 < Y := by dsimp [Y]; positivity
  let R_np : ℝ := (σ ^ 2 / ((n : ℝ) * lam ^ 2) * logPlus (1 / (5 * α))) ^ e
  let R_par : ℝ := 1 / (n : ℝ) ^ (1 / (d : ℝ))
  have hR_np_pos : 0 < R_np := by dsimp [R_np]; positivity
  have hR_par_pos : 0 < R_par := by dsimp [R_par]; positivity
  have hc_pos : 0 < lowerBoundConst d γ := (lowerBoundConst_mem_Ioo hd hγ).1
  obtain ⟨P₁, hP₁_mem, hP₁_lb⟩ :=
    exists_prop_lowerBoundParametric τ hd hσ hγ hlam hθ hn hα Â hÂ_mem
  have h32_split : (32 : ℝ) ^ (1 / (d : ℝ)) = (4 : ℝ) ^ (1 / (d : ℝ)) * (8 : ℝ) ^ (1 / (d : ℝ)) :=
    by rw [show (32 : ℝ) = 4 * 8 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  have h8_ge1 : 1 ≤ (8 : ℝ) ^ (1 / (d : ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  have h4_ge1 : 1 ≤ (4 : ℝ) ^ (1 / (d : ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  have h13_ge1 : 1 ≤ (13 : ℝ) ^ e := Real.one_le_rpow (by norm_num) he_pos.le
  have hc_le_par : lowerBoundConst d γ ≤ 1 / (704 * (d : ℝ) * (4 : ℝ) ^ (1 / (d : ℝ))) := by
    rw [lowerBoundConst_def, h32_split, one_div_le_one_div (by positivity) (by positivity)]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 704 * (d : ℝ) * (4 : ℝ) ^ (1 / (d : ℝ)))
      (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le h8_ge1 h13_ge1))]
  let N_thresh : ℝ := (8 * (2 : ℝ) ^ d) ^ ((2 * γ + (d : ℝ)) / (2 * γ)) *
    (13 * lam ^ 2 / (σ ^ 2 * logPlus (1 / (5 * α)))) ^ ((d : ℝ) / (2 * γ))
  rcases lt_or_ge (n : ℝ) N_thresh with hn_lt | hn_ge
  · refine ⟨P₁, hP₁_mem, le_trans ?_ hP₁_lb⟩
    let p : ℝ := 2 * γ / ((d : ℝ) * (2 * γ + (d : ℝ)))
    have hp_pos : 0 < p := by dsimp [p]; positivity
    have hn_p := Real.rpow_le_rpow hn_pos.le hn_lt.le hp_pos.le; dsimp only [N_thresh] at hn_p
    rw [show 13 * lam ^ 2 / (σ ^ 2 * logPlus (1 / (5 * α))) = 13 / Y by
          dsimp [Y]; field_simp [hlam.ne', hσ.ne', hlp_pos.ne'],
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        show (2 * γ + (d : ℝ)) / (2 * γ) * p = 1 / (d : ℝ) by
          dsimp [p]; field_simp [hγ.ne', hd_pos.ne', hexp_pos.ne'],
        show (d : ℝ) / (2 * γ) * p = e by
          dsimp [p, e]; field_simp [hγ.ne', hd_pos.ne', hexp_pos.ne'],
        Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (2 : ℝ) d,
        ← Real.rpow_mul two_pos.le, mul_one_div_cancel hd_pos.ne', Real.rpow_one,
        Real.div_rpow (by norm_num) hY_pos.le] at hn_p
    have hn_e_eq : (n : ℝ) ^ p * R_par = 1 / (n : ℝ) ^ e := by
      dsimp [R_par]
      rw [← show p + e = 1 / (d : ℝ) by dsimp [p, e]; field_simp [hd_pos.ne', hexp_pos.ne'],
        Real.rpow_add hn_pos]
      field_simp [(Real.rpow_pos_of_pos hn_pos p).ne', (Real.rpow_pos_of_pos hn_pos e).ne']
    have hRnp_le : R_np ≤ 2 * (8 : ℝ) ^ (1 / (d : ℝ)) * (13 : ℝ) ^ e * R_par := by
      have hRnp_eq : R_np = Y ^ e * (1 / (n : ℝ) ^ e) := by
        dsimp [R_np, Y]
        rw [show σ ^ 2 / ((n : ℝ) * lam ^ 2) * logPlus (1 / (5 * α)) =
            (σ ^ 2 / lam ^ 2 * logPlus (1 / (5 * α))) * (1 / (n : ℝ)) by ring,
          Real.mul_rpow hY_pos.le (by positivity), one_div, Real.inv_rpow hn_pos.le, ← one_div]
      have hmul := mul_le_mul_of_nonneg_left hn_p
        (mul_nonneg (Real.rpow_nonneg hY_pos.le e) hR_par_pos.le)
      linarith [show (Y ^ e * R_par) * (n : ℝ) ^ p = R_np by
          rw [mul_assoc, mul_comm R_par, hn_e_eq, ← hRnp_eq],
        show (Y ^ e * R_par) * ((8 : ℝ) ^ (1 / (d : ℝ)) * 2 * ((13 : ℝ) ^ e / Y ^ e)) =
          2 * (8 : ℝ) ^ (1 / (d : ℝ)) * (13 : ℝ) ^ e * R_par by
            field_simp [(Real.rpow_pos_of_pos hY_pos e).ne']]
    have hc_Rnp : lowerBoundConst d γ * R_np ≤
        (1 / (704 * (d : ℝ) * (4 : ℝ) ^ (1 / (d : ℝ)))) * R_par := by
      refine (mul_le_mul_of_nonneg_left hRnp_le hc_pos.le).trans_eq ?_
      rw [lowerBoundConst_def, h32_split]
      field_simp [hd_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _).ne',
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) _).ne',
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 13) e).ne']; ring
    calc lowerBoundConst d γ * min 1 (R_np + R_par)
        ≤ lowerBoundConst d γ * R_np + lowerBoundConst d γ * R_par := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hc_pos.le
      _ ≤ (1 / (704 * (d : ℝ) * (4 : ℝ) ^ (1 / (d : ℝ)))) * R_par +
            (1 / (704 * (d : ℝ) * (4 : ℝ) ^ (1 / (d : ℝ)))) * R_par :=
          add_le_add hc_Rnp (mul_le_mul_of_nonneg_right hc_le_par hR_par_pos.le)
      _ = (1 / (352 * (d : ℝ) * (4 : ℝ) ^ (1 / (d : ℝ)))) * R_par := by ring
  · obtain ⟨P₂, hP₂_mem, hP₂_all⟩ :=
      exists_prop_lowerBound_alpha_multivariate τ hd hα hσ hγ hlam hθ hn hn_ge
    let Reg : CovariateResponseLaw d → ℝ := fun P ↦
      ∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ Â 𝒟) ∂(P.sampleMeasure n)
    refine ⟨if Reg P₁ ≤ Reg P₂ then P₂ else P₁, by split_ifs <;> assumption, ?_⟩
    have hmax_le : max ((1 / (40 * (d : ℝ))) *
          (min (σ ^ 2 / (13 * (n : ℝ) * lam ^ 2) * logPlus (1 / (5 * α))) 1) ^ e)
          ((1 / (352 * (d : ℝ) * (4 : ℝ) ^ (1 / (d : ℝ)))) * R_par) ≤
        Reg (if Reg P₁ ≤ Reg P₂ then P₂ else P₁) := by
      split_ifs with h12
      · exact max_le (hP₂_all Â hÂ_mem) (hP₁_lb.trans h12)
      · exact max_le ((hP₂_all Â hÂ_mem).trans (not_le.mp h12).le) hP₁_lb
    refine le_trans ?_ hmax_le
    rcases le_or_gt 1 (σ ^ 2 / (13 * (n : ℝ) * lam ^ 2) * logPlus (1 / (5 * α))) with hge1 | hlt1
    · rw [min_eq_right hge1, Real.one_rpow, mul_one]; refine le_max_of_le_left ?_
      refine ((mul_le_of_le_one_right hc_pos.le (min_le_left _ _)).trans hc_le_par).trans ?_
      rw [one_div_le_one_div (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h4_ge1 (by positivity : 0 ≤ 704 * (d : ℝ))]
    · rw [min_eq_left hlt1.le, show (σ ^ 2 / (13 * (n : ℝ) * lam ^ 2) * logPlus (1 / (5 * α))) ^ e =
          R_np / (13 : ℝ) ^ e by
        dsimp [R_np]; rw [show σ ^ 2 / (13 * (n : ℝ) * lam ^ 2) * logPlus (1 / (5 * α)) =
            (σ ^ 2 / ((n : ℝ) * lam ^ 2) * logPlus (1 / (5 * α))) / 13 by ring,
          Real.div_rpow (by positivity) (by norm_num)]]
      have hc_le_np : lowerBoundConst d γ ≤ 1 / (80 * (d : ℝ) * (13 : ℝ) ^ e) := by
        rw [lowerBoundConst_def, one_div_le_one_div (by positivity) (by positivity)]
        have h32 : 1 ≤ (32 : ℝ) ^ (1 / (d : ℝ)) :=
          h32_split ▸ one_le_mul_of_one_le_of_one_le h4_ge1 h8_ge1
        nlinarith [mul_nonneg (by positivity : 0 ≤ 80 * (d : ℝ) * (13 : ℝ) ^ e)
          (sub_nonneg.mpr h32)]
      calc lowerBoundConst d γ * min 1 (R_np + R_par)
          ≤ lowerBoundConst d γ * R_np + lowerBoundConst d γ * R_par := by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hc_pos.le
        _ ≤ (1 / (80 * (d : ℝ) * (13 : ℝ) ^ e)) * R_np +
              (1 / (704 * (d : ℝ) * (4 : ℝ) ^ (1 / (d : ℝ)))) * R_par :=
            add_le_add (mul_le_mul_of_nonneg_right hc_le_np hR_np_pos.le)
              (mul_le_mul_of_nonneg_right hc_le_par hR_par_pos.le)
        _ = ((1 / (40 * (d : ℝ))) * (R_np / (13 : ℝ) ^ e) +
              (1 / (352 * (d : ℝ) * (4 : ℝ) ^ (1 / (d : ℝ)))) * R_par) / 2 := by ring
        _ ≤ _ := by
            linarith [le_max_left ((1 / (40 * (d : ℝ))) * (R_np / (13 : ℝ) ^ e))
                ((1 / (352 * (d : ℝ) * (4 : ℝ) ^ (1 / (d : ℝ)))) * R_par),
              le_max_right ((1 / (40 * (d : ℝ))) * (R_np / (13 : ℝ) ^ e))
                ((1 / (352 * (d : ℝ) * (4 : ℝ) ^ (1 / (d : ℝ)))) * R_par)]

/-- Subtype-indexed combined minimax regret lower bound with explicit `lowerBoundConst d γ`. -/
theorem minimax_lower_bound_explicit {d n : ℕ} {α σ γ lam θ : ℝ} (τ : ℝ)
    (hd : 1 ≤ d) (hσ : 0 < σ) (hγ : 0 < γ) (hlam : 0 < lam) (hθ : 1 < θ)
    (hn : 1 ≤ n) (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    let Fam := classMon d σ ∩ classReg d τ γ lam θ
    lowerBoundConst d γ *
      min 1 ((σ ^ 2 / ((n : ℝ) * lam ^ 2) * logPlus (1 / (5 * α))) ^ (1 / (2 * γ + (d : ℝ))) +
        1 / (n : ℝ) ^ (1 / (d : ℝ))) ≤
      ⨅ (Â : ↑(typeIControlSets n τ α Fam)), ⨆ (P : ↑Fam),
        ∫ 𝒟, P.1.marginal.real (superLevelSet τ P.1.regFun \ Â.1 𝒟) ∂(P.1.sampleMeasure n) := by
  intro Fam; have hFam_prob : ∀ P ∈ Fam, IsJointProbLaw P := fun P hP ↦ (mem_classMon_iff.mp hP.1).1
  let _ : Nonempty ↑(typeIControlSets n τ α Fam) := nonempty_typeIControlSets τ hα.1.le hFam_prob
  refine le_ciInf fun Â ↦ ?_
  obtain ⟨P₀, hP₀_mem, hP₀_lb⟩ :=
    forall_exists_minimax_lower_bound τ hd hσ hγ hlam hθ hn hα Â.1 Â.2
  exact hP₀_lb.trans (le_ciSup (bddAbove_expectedRegret_fam τ hFam_prob Â.1) ⟨P₀, hP₀_mem⟩)

/-- Combined minimax regret lower bound over `classMon d σ ∩ classReg d τ γ lam θ` (`ISS.tex`
Theorem 11). -/
theorem minimax_lower_bound {d : ℕ} {γ : ℝ} (hd : 1 ≤ d) (hγ : 0 < γ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ (τ : ℝ) {σ lam θ : ℝ},
      0 < σ → 0 < lam → 1 < θ → ∀ {n : ℕ}, 1 ≤ n → ∀ {α : ℝ}, α ∈ Set.Ioc (0 : ℝ) (1 / 4) →
        let Fam := classMon d σ ∩ classReg d τ γ lam θ
        c * min 1 ((σ ^ 2 / ((n : ℝ) * lam ^ 2) * logPlus (1 / (5 * α))) ^
            (1 / (2 * γ + (d : ℝ))) + 1 / (n : ℝ) ^ (1 / (d : ℝ))) ≤
          ⨅ (Â : ↑(typeIControlSets n τ α Fam)), ⨆ (P : ↑Fam),
            ∫ 𝒟, P.1.marginal.real (superLevelSet τ P.1.regFun \ Â.1 𝒟) ∂(P.1.sampleMeasure n) :=
  ⟨lowerBoundConst d γ, lowerBoundConst_mem_Ioo hd hγ,
    fun τ _ _ _ hσ hlam hθ _ hn _ hα ↦ minimax_lower_bound_explicit τ hd hσ hγ hlam hθ hn hα⟩

/-- Main minimax regret lower bound (`ISS.tex` Theorem 11) pairing subtype-indexed minimax and
explicit `\forall \hat{A}, \exists P` forms with `c = lowerBoundConst d γ \in (0, 1)`. -/
theorem thm_lowerBound {d : ℕ} (τ : ℝ) {σ γ lam θ : ℝ}
    (hd : 1 ≤ d) (hσ : 0 < σ) (hγ : 0 < γ) (hlam : 0 < lam) (hθ : 1 < θ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, c = lowerBoundConst d γ ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {α : ℝ}, α ∈ Set.Ioc (0 : ℝ) (1 / 4) →
        let Fam := classMon d σ ∩ classReg d τ γ lam θ
        (c * min 1 ((σ ^ 2 / ((n : ℝ) * lam ^ 2) * logPlus (1 / (5 * α))) ^
            (1 / (2 * γ + (d : ℝ))) + 1 / (n : ℝ) ^ (1 / (d : ℝ))) ≤
          ⨅ (Â : ↑(typeIControlSets n τ α Fam)), ⨆ (P : ↑Fam),
            ∫ 𝒟, P.1.marginal.real (superLevelSet τ P.1.regFun \ Â.1 𝒟) ∂(P.1.sampleMeasure n)) ∧
        (∀ Â ∈ typeIControlSets n τ α Fam, ∃ P ∈ Fam,
          c * min 1 ((σ ^ 2 / ((n : ℝ) * lam ^ 2) * logPlus (1 / (5 * α))) ^
              (1 / (2 * γ + (d : ℝ))) + 1 / (n : ℝ) ^ (1 / (d : ℝ))) ≤
            ∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ Â 𝒟) ∂(P.sampleMeasure n)) :=
  ⟨lowerBoundConst d γ, lowerBoundConst_mem_Ioo hd hγ, rfl,
    fun {_} hn {_} hα ↦ ⟨minimax_lower_bound_explicit τ hd hσ hγ hlam hθ hn hα,
      forall_exists_minimax_lower_bound τ hd hσ hγ hlam hθ hn hα⟩⟩

end

end Papers.arxiv_2305_04852

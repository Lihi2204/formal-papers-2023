module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Dessel, François Glineur,
"Optimal inexactness schedules for Tunable Oracle based Methods", arXiv:2309.07787 (v1),
https://arxiv.org/abs/2309.07787v1. Original paper copyright (c) 2023 Guillaume Van Dessel,
François Glineur, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2309_07787.MasterProblem

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence, Convex Relaxation, Uniqueness, and KKT Sufficiency for Accuracy Schedules

Compactness of the accuracy-controlled feasible set, existence and global uniqueness of optimal
schedules, boundary-schedule exclusions, convex budget relaxation, and Karush–Kuhn–Tucker
optimality sufficiency under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_07787.isCompact_accuracyFeasibleSet`,
  `Papers.arxiv_2309_07787.exists_isOptimalAccuracySchedule`: compactness and existence of global
  minimizers.
* `Papers.arxiv_2309_07787.const_lower_not_mem_accuracyFeasibleSet`,
  `Papers.arxiv_2309_07787.const_upper_not_mem_accuracyFeasibleSet`,
  `Papers.arxiv_2309_07787.not_isOptimalAccuracySchedule_const_upper`: boundary exclusions.
* `Papers.arxiv_2309_07787.accuracyRelaxedSet`,
  `Papers.arxiv_2309_07787.convex_accuracyRelaxedSet`,
  `Papers.arxiv_2309_07787.isMinOn_accuracyRelaxedSet_iff`,
  `Papers.arxiv_2309_07787.existsUnique_isOptimalAccuracySchedule`: convex relaxation and global
  uniqueness.
* `Papers.arxiv_2309_07787.IsMasterKKTPoint`,
  `Papers.arxiv_2309_07787.isOptimalAccuracySchedule_of_isMasterKKTPoint`: Karush–Kuhn–Tucker
  system and convex sufficiency.

## Source correspondence

* Section 3.2.1 & Appendix A.2–A.3 (`TOM.tex`, lines 402–421, 815–881, `arXiv:2309.07787v1`):
  `\label{general_theorem}`,
  `\label{uniqueness_explanation}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_07787

/-! ### 1. Existence, Boundary Exclusions, Convex Relaxation, and Uniqueness -/

private lemma sum_pos_of_coordLt {N : ℕ} {v : Fin N → ℝ} (hN : 0 < N) (hv : CoordLt 0 v) :
    0 < ∑ k, v k :=
  Finset.sum_pos (fun k _ ↦ hv.pos k) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))

private lemma continuousOn_oracleBudget_pi {N : ℕ} {b : Fin N → ℝ} {h : ℝ → ℝ} {l u : ℝ}
    (hcont : ContinuousOn h (Set.Icc l u)) :
    ContinuousOn (oracleBudget b h) (Set.pi Set.univ fun _ ↦ Set.Icc l u) := by
  rw [oracleBudget_def]
  have hterm : ∀ k : Fin N, ContinuousOn (fun δ : Fin N → ℝ ↦ b k * h (δ k))
      (Set.pi Set.univ fun _ ↦ Set.Icc l u) := fun k ↦
    continuousOn_const.mul (hcont.comp ((continuous_apply k).continuousOn)
      fun δ hδ ↦ hδ k (Set.mem_univ k))
  suffices ∀ s : Finset (Fin N), ContinuousOn (fun δ : Fin N → ℝ ↦ ∑ k ∈ s, b k * h (δ k))
      (Set.pi Set.univ fun _ ↦ Set.Icc l u) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert k s hk ih =>
    rw [show (fun δ : Fin N → ℝ ↦ ∑ j ∈ insert k s, b j * h (δ j)) =
      fun δ ↦ b k * h (δ k) + ∑ j ∈ s, b j * h (δ j) from funext fun _ ↦ Finset.sum_insert hk]
    exact (hterm k).add ih

/-- Compactness of `accuracyFeasibleSet` under `IsTunableOracleCost`. -/
theorem isCompact_accuracyFeasibleSet {N : ℕ} {b : Fin N → ℝ} {h : ℝ → ℝ} {δBar m M : ℝ}
    (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar))) :
    IsCompact (accuracyFeasibleSet b h δBar m M) := by
  set box : Set (Fin N → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (m * δBar) (M * δBar)
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont := continuousOn_oracleBudget_pi (b := b) (isTunableOracleCost_iff.mp hB).2.2.1
  rw [show accuracyFeasibleSet b h δBar m M = box ∩ oracleBudget b h ⁻¹'
      {oracleBudget b h (fun _ ↦ δBar)} by rw [accuracyFeasibleSet_def]; exact Set.ext fun _ ↦
        ⟨fun hδ ↦ ⟨fun k _ ↦ hδ.1 k, hδ.2⟩, fun hδ ↦ ⟨fun k ↦ hδ.1 k (Set.mem_univ k), hδ.2⟩⟩]
  exact hbox.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed hbox.isClosed isClosed_singleton) Set.inter_subset_left

/-- Existence of a globally optimal schedule on `accuracyFeasibleSet`. -/
theorem exists_isOptimalAccuracySchedule {N : ℕ} (a : Fin N → ℝ) {b : Fin N → ℝ} {h : ℝ → ℝ}
    {δBar m M : ℝ} (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar)))
    (hδBar : 0 ≤ δBar) (hm : m ≤ 1) (hM : 1 ≤ M) :
    ∃ δStar ∈ accuracyFeasibleSet b h δBar m M,
      IsOptimalAccuracySchedule a b h δBar m M δStar := by
  have hcont : ContinuousOn (linearInexactImpact a) (accuracyFeasibleSet b h δBar m M) := by
    rw [show linearInexactImpact a = oracleBudget a id from funext fun _ ↦ by simp]
    exact (continuousOn_oracleBudget_pi (l := m * δBar) (u := M * δBar) continuousOn_id).mono
      fun δ hδ k _ ↦ (mem_accuracyFeasibleSet_iff.mp hδ).1 k
  obtain ⟨δStar, hfeas, hmin⟩ := (isCompact_accuracyFeasibleSet hB).exists_isMinOn
    ⟨fun _ ↦ δBar, const_mem_accuracyFeasibleSet b h hδBar hm hM⟩ hcont
  exact ⟨δStar, hfeas, isOptimalAccuracySchedule_iff.mpr hmin⟩

private lemma budget_const_lt_lower {N : ℕ} {b : Fin N → ℝ} {h : ℝ → ℝ} {δBar m M : ℝ}
    (hN : 0 < N) (hδBar : 0 < δBar) (hm : m < 1) (hM : 1 ≤ M)
    (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar))) :
    oracleBudget b h (fun _ ↦ δBar) < oracleBudget b h (fun _ ↦ m * δBar) := by
  rcases isTunableOracleCost_iff.mp hB with ⟨hb, _, _, hanti, _, _, _⟩
  rw [oracleBudget_const, oracleBudget_const]
  exact mul_lt_mul_of_pos_left (hanti ⟨le_rfl, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
    (by nlinarith)) (sum_pos_of_coordLt hN hb)

/-- Infeasibility of the constant lower-cutoff schedule $m \bar{\delta}$. -/
theorem const_lower_not_mem_accuracyFeasibleSet {N : ℕ} {b : Fin N → ℝ} {h : ℝ → ℝ} {δBar m M : ℝ}
    (hN : 0 < N) (hδBar : 0 < δBar) (hm : m < 1) (hM : 1 ≤ M)
    (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar))) :
    (fun _ ↦ m * δBar) ∉ accuracyFeasibleSet b h δBar m M := fun hmem ↦
  (budget_const_lt_lower hN hδBar hm hM hB).ne' (mem_accuracyFeasibleSet_iff.mp hmem).2

/-- Infeasibility of the constant upper-cutoff schedule $M \bar{\delta}$. -/
theorem const_upper_not_mem_accuracyFeasibleSet {N : ℕ} {b : Fin N → ℝ} {h : ℝ → ℝ} {δBar m M : ℝ}
    (hN : 0 < N) (hδBar : 0 < δBar) (hm : m ≤ 1) (hM : 1 < M)
    (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar))) :
    (fun _ ↦ M * δBar) ∉ accuracyFeasibleSet b h δBar m M := by
  rcases isTunableOracleCost_iff.mp hB with ⟨hb, _, _, hanti, _, _, _⟩
  intro hmem; have hbud := (mem_accuracyFeasibleSet_iff.mp hmem).2
  rw [oracleBudget_const, oracleBudget_const] at hbud
  exact (mul_lt_mul_of_pos_left (hanti ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, le_rfl⟩
    (by nlinarith)) (sum_pos_of_coordLt hN hb)).ne hbud

/-- Strict suboptimality of the constant upper-cutoff schedule $M \bar{\delta}$. -/
theorem not_isOptimalAccuracySchedule_const_upper {N : ℕ} {a : Fin N → ℝ} (b : Fin N → ℝ)
    (h : ℝ → ℝ) {δBar m M : ℝ} (hN : 0 < N) (hδBar : 0 < δBar) (hm : m ≤ 1) (hM : 1 < M)
    (ha : CoordLt 0 a) :
    linearInexactImpact a (fun _ ↦ δBar) < linearInexactImpact a (fun _ ↦ M * δBar) ∧
      ¬ IsOptimalAccuracySchedule a b h δBar m M (fun _ ↦ M * δBar) := by
  have hlt : linearInexactImpact a (fun _ ↦ δBar) < linearInexactImpact a (fun _ ↦ M * δBar) := by
    rw [linearInexactImpact_const, linearInexactImpact_const]
    exact mul_lt_mul_of_pos_left (by nlinarith) (sum_pos_of_coordLt hN ha)
  exact ⟨hlt, fun hopt ↦ (isMinOn_iff.mp (isOptimalAccuracySchedule_iff.mp hopt) _
    (const_mem_accuracyFeasibleSet b h hδBar.le hm hM.le)).not_gt hlt⟩

/-- Convex budget-relaxed feasible set $\{\delta \in [m \bar{\delta}, M \bar{\delta}]^N \mid
\mathcal{B}(\delta) \le \mathcal{B}(\bar{\delta})\}$. -/
def accuracyRelaxedSet {N : ℕ} (b : Fin N → ℝ) (h : ℝ → ℝ) (δBar m M : ℝ) : Set (Fin N → ℝ) :=
  {δ | (∀ k, δ k ∈ Set.Icc (m * δBar) (M * δBar)) ∧
    oracleBudget b h δ ≤ oracleBudget b h (fun _ ↦ δBar)}

theorem accuracyRelaxedSet_def {N : ℕ} (b : Fin N → ℝ) (h : ℝ → ℝ) (δBar m M : ℝ) :
    accuracyRelaxedSet b h δBar m M = {δ | (∀ k, δ k ∈ Set.Icc (m * δBar) (M * δBar)) ∧
      oracleBudget b h δ ≤ oracleBudget b h (fun _ ↦ δBar)} := by rfl

@[simp, grind =]
theorem mem_accuracyRelaxedSet_iff {N : ℕ} {b : Fin N → ℝ} {h : ℝ → ℝ}
    {δBar m M : ℝ} {δ : Fin N → ℝ} : δ ∈ accuracyRelaxedSet b h δBar m M ↔
      (∀ k, δ k ∈ Set.Icc (m * δBar) (M * δBar)) ∧
        oracleBudget b h δ ≤ oracleBudget b h (fun _ ↦ δBar) := by rfl

/-- Convexity of `accuracyRelaxedSet` under `IsTunableOracleCost`. -/
theorem convex_accuracyRelaxedSet {N : ℕ} {b : Fin N → ℝ} {h : ℝ → ℝ} {δBar m M : ℝ}
    (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar))) :
    Convex ℝ (accuracyRelaxedSet b h δBar m M) := by
  have hb := (isTunableOracleCost_iff.mp hB).1; intro δ₁ hδ₁ δ₂ hδ₂ α β hα hβ hsum
  rcases mem_accuracyRelaxedSet_iff.mp hδ₁ with ⟨hb₁, hbud₁⟩
  rcases mem_accuracyRelaxedSet_iff.mp hδ₂ with ⟨hb₂, hbud₂⟩
  refine mem_accuracyRelaxedSet_iff.mpr ⟨fun k ↦ (convex_Icc _ _) (hb₁ k) (hb₂ k) hα hβ hsum, ?_⟩
  have hle : oracleBudget b h (α • δ₁ + β • δ₂) ≤
      α * oracleBudget b h δ₁ + β * oracleBudget b h δ₂ := by
    simp only [oracleBudget_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ by
      simpa [smul_eq_mul, mul_add, mul_left_comm] using
        mul_le_mul_of_nonneg_left (hB.convexOn_Icc.2 (hb₁ k) (hb₂ k) hα hβ hsum) (hb.le k)
  have h1 : α * oracleBudget b h (fun _ ↦ δBar) + β * oracleBudget b h (fun _ ↦ δBar) =
      oracleBudget b h (fun _ ↦ δBar) := by rw [← add_mul, hsum, one_mul]
  linarith [mul_le_mul_of_nonneg_left hbud₁ hα, mul_le_mul_of_nonneg_left hbud₂ hβ]

/-- Any box-feasible schedule with strictly slack budget can be strictly improved in objective on
`accuracyFeasibleSet` by interpolating toward the lower constant schedule $m \bar{\delta}$. -/
theorem exists_feasible_strict_lt_of_budget_lt {N : ℕ} {a b : Fin N → ℝ} {h : ℝ → ℝ}
    {δBar m M : ℝ} {δ : Fin N → ℝ} (ha : CoordLt 0 a)
    (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar)))
    (hbud_low : oracleBudget b h (fun _ ↦ δBar) < oracleBudget b h (fun _ ↦ m * δBar))
    (hbox : ∀ k, δ k ∈ Set.Icc (m * δBar) (M * δBar))
    (hbud : oracleBudget b h δ < oracleBudget b h (fun _ ↦ δBar)) :
    ∃ δ' ∈ accuracyFeasibleSet b h δBar m M,
      linearInexactImpact a δ' < linearInexactImpact a δ := by
  set γ : ℝ → Fin N → ℝ := fun s k ↦ (1 - s) * (m * δBar) + s * δ k
  have hγ_box : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ k, γ s k ∈ Set.Icc (m * δBar) (M * δBar) :=
    fun s hs k ↦ (convex_Icc _ _) ⟨le_rfl, (hbox k).1.trans (hbox k).2⟩ (hbox k)
      (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hγ0 : γ 0 = fun _ ↦ m * δBar := funext fun _ ↦ by simp [γ]
  have hγ1 : γ 1 = δ := funext fun _ ↦ by simp [γ]
  have hf_cont : ContinuousOn (fun s ↦ oracleBudget b h (γ s)) (Set.Icc 0 1) :=
    (continuousOn_oracleBudget_pi (isTunableOracleCost_iff.mp hB).2.2.1).comp
      (continuous_pi fun _ ↦ ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).continuousOn fun s hs k _ ↦ hγ_box s hs k
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := intermediate_value_Icc' zero_le_one hf_cont
    (show oracleBudget b h (fun _ ↦ δBar) ∈ Set.Icc (oracleBudget b h (γ 1))
      (oracleBudget b h (γ 0)) from ⟨by rw [hγ1]; exact hbud.le, by rw [hγ0]; exact hbud_low.le⟩)
  have hs₀_lt : s₀ < 1 := lt_of_le_of_ne hs₀.2 fun h1 ↦ by
    subst h1; dsimp at hs₀_eq; rw [hγ1] at hs₀_eq; linarith
  have ⟨k₀, hk₀⟩ : ∃ k₀, m * δBar < δ k₀ := by
    by_contra! hall; linarith [show oracleBudget b h δ = oracleBudget b h (fun _ ↦ m * δBar) from
      congr_arg _ (funext fun k ↦ le_antisymm (hall k) (hbox k).1)]
  refine ⟨γ s₀, mem_accuracyFeasibleSet_iff.mpr ⟨hγ_box s₀ hs₀, hs₀_eq⟩, ?_⟩
  rw [linearInexactImpact_apply, linearInexactImpact_apply]
  exact Finset.sum_lt_sum
    (fun k _ ↦ mul_le_mul_of_nonneg_left (by dsimp [γ]; nlinarith [(hbox k).1, hs₀_lt]) (ha.le k))
    ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left (by dsimp [γ]; nlinarith) (ha.pos k₀)⟩

/-- Equivalence between global minimizers on `accuracyRelaxedSet` and `accuracyFeasibleSet`. -/
theorem isMinOn_accuracyRelaxedSet_iff {N : ℕ} {a b : Fin N → ℝ} {h : ℝ → ℝ} {δBar m M : ℝ}
    {δStar : Fin N → ℝ} (hN : 0 < N) (hδBar : 0 < δBar) (hm : m < 1) (hM : 1 ≤ M)
    (ha : CoordLt 0 a) (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar))) :
    (δStar ∈ accuracyRelaxedSet b h δBar m M ∧
        IsMinOn (linearInexactImpact a) (accuracyRelaxedSet b h δBar m M) δStar) ↔
      (δStar ∈ accuracyFeasibleSet b h δBar m M ∧
        IsOptimalAccuracySchedule a b h δBar m M δStar) := by
  have hsub : accuracyFeasibleSet b h δBar m M ⊆ accuracyRelaxedSet b h δBar m M :=
    fun _ hδ ↦ ⟨(mem_accuracyFeasibleSet_iff.mp hδ).1, (mem_accuracyFeasibleSet_iff.mp hδ).2.le⟩
  have hlow := budget_const_lt_lower hN hδBar hm hM hB
  refine ⟨fun ⟨hmem, hmin⟩ ↦ ?_, fun ⟨hfeas, hopt⟩ ↦ ⟨hsub hfeas, isMinOn_iff.mpr fun δ hδ ↦ ?_⟩⟩
  · rcases mem_accuracyRelaxedSet_iff.mp hmem with ⟨hbox, hbud_le⟩
    refine ⟨mem_accuracyFeasibleSet_iff.mpr ⟨hbox, le_antisymm hbud_le (by
      by_contra! hlt
      obtain ⟨δ', hf, hlt'⟩ := exists_feasible_strict_lt_of_budget_lt ha hB hlow hbox hlt
      exact (isMinOn_iff.mp hmin δ' (hsub hf)).not_gt hlt')⟩,
      isOptimalAccuracySchedule_iff.mpr (hmin.of_subset hsub)⟩
  · rcases mem_accuracyRelaxedSet_iff.mp hδ with ⟨hbox, hbud_le⟩
    rcases lt_or_eq_of_le hbud_le with hlt | heq
    · obtain ⟨δ', hf, hlt'⟩ := exists_feasible_strict_lt_of_budget_lt ha hB hlow hbox hlt
      exact (isMinOn_iff.mp (isOptimalAccuracySchedule_iff.mp hopt) δ' hf).trans hlt'.le
    · exact isMinOn_iff.mp (isOptimalAccuracySchedule_iff.mp hopt) δ
        (mem_accuracyFeasibleSet_iff.mpr ⟨hbox, heq⟩)

/-- Global uniqueness of optimal schedules for the accuracy-controlled master problem. -/
theorem existsUnique_isOptimalAccuracySchedule {N : ℕ} {a b : Fin N → ℝ} {h : ℝ → ℝ}
    {δBar m M : ℝ} (hN : 0 < N) (hδBar : 0 < δBar) (hm : m < 1) (hM : 1 < M)
    (ha : CoordLt 0 a) (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar))) :
    ∃! δStar, δStar ∈ accuracyFeasibleSet b h δBar m M ∧
      IsOptimalAccuracySchedule a b h δBar m M δStar := by
  obtain ⟨δStar, hfeas, hopt⟩ := exists_isOptimalAccuracySchedule a hB hδBar.le hm.le hM.le
  refine ⟨δStar, ⟨hfeas, hopt⟩, fun δ₁ ⟨hfeas₁, hopt₁⟩ ↦ ?_⟩
  by_contra hne; rcases Function.ne_iff.mp hne with ⟨k₀, hk₀_ne⟩
  have hb := (isTunableOracleCost_iff.mp hB).1; have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  rcases mem_accuracyFeasibleSet_iff.mp hfeas₁ with ⟨hbox₁, hbud₁⟩
  rcases mem_accuracyFeasibleSet_iff.mp hfeas with ⟨hbox₂, hbud₂⟩
  set δMid : Fin N → ℝ := (1 / 2 : ℝ) • δ₁ + (1 / 2 : ℝ) • δStar
  have hMid_box : ∀ k, δMid k ∈ Set.Icc (m * δBar) (M * δBar) := fun k ↦ by
    dsimp [δMid]; exact (convex_Icc _ _) (hbox₁ k) (hbox₂ k) hhalf.le hhalf.le (by norm_num)
  have hMid_bud : oracleBudget b h δMid < oracleBudget b h (fun _ ↦ δBar) := by
    rw [show oracleBudget b h (fun _ ↦ δBar) = (1 / 2 : ℝ) * oracleBudget b h δ₁ +
        (1 / 2 : ℝ) * oracleBudget b h δStar by linarith, oracleBudget_apply, oracleBudget_apply,
      oracleBudget_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · have hk := hB.convexOn_Icc.2 (hbox₁ k) (hbox₂ k) hhalf.le hhalf.le (by norm_num)
      simpa [δMid, smul_eq_mul, mul_add, mul_left_comm] using
        mul_le_mul_of_nonneg_left hk (hb.le k)
    · have hk := hB.strictConvexOn_Icc.2 (hbox₁ k₀) (hbox₂ k₀) hk₀_ne hhalf hhalf (by norm_num)
      simpa [δMid, smul_eq_mul, mul_add, mul_left_comm] using
        mul_lt_mul_of_pos_left hk (hb.pos k₀)
  obtain ⟨δ', hδ'_feas, hδ'_lt⟩ := exists_feasible_strict_lt_of_budget_lt ha hB
    (budget_const_lt_lower hN hδBar hm hM.le hB) hMid_box hMid_bud
  have hMid_imp : linearInexactImpact a δMid =
      (1 / 2 : ℝ) * linearInexactImpact a δ₁ + (1 / 2 : ℝ) * linearInexactImpact a δStar := by
    dsimp [δMid]; rw [linearInexactImpact_add_right, linearInexactImpact_smul_right,
      linearInexactImpact_smul_right]
  linarith [isMinOn_iff.mp (isOptimalAccuracySchedule_iff.mp hopt₁) δ' hδ'_feas,
    isMinOn_iff.mp (isOptimalAccuracySchedule_iff.mp hopt) δ' hδ'_feas]

/-! ### 2. KKT Conditions and Convex Sufficiency -/

/-- Karush–Kuhn–Tucker conditions for the accuracy-controlled master problem. -/
def IsMasterKKTPoint {N : ℕ} (a b : Fin N → ℝ) (h : ℝ → ℝ) (δBar m M : ℝ)
    (δStar : Fin N → ℝ) (lamTilde : ℝ) (μMinus μPlus : Fin N → ℝ) : Prop :=
  (∀ k, a k + lamTilde * b k * deriv h (δStar k) = μMinus k - μPlus k) ∧
    δStar ∈ accuracyFeasibleSet b h δBar m M ∧ (0 ≤ μMinus ∧ 0 ≤ μPlus) ∧
    (∀ k, (m * δBar - δStar k) * μMinus k = 0) ∧ (∀ k, (δStar k - M * δBar) * μPlus k = 0)

theorem isMasterKKTPoint_def {N : ℕ} (a b : Fin N → ℝ) (h : ℝ → ℝ) (δBar m M : ℝ)
    (δStar : Fin N → ℝ) (lamTilde : ℝ) (μMinus μPlus : Fin N → ℝ) :
    IsMasterKKTPoint a b h δBar m M δStar lamTilde μMinus μPlus =
      ((∀ k, a k + lamTilde * b k * deriv h (δStar k) = μMinus k - μPlus k) ∧
        δStar ∈ accuracyFeasibleSet b h δBar m M ∧ (0 ≤ μMinus ∧ 0 ≤ μPlus) ∧
        (∀ k, (m * δBar - δStar k) * μMinus k = 0) ∧
        (∀ k, (δStar k - M * δBar) * μPlus k = 0)) := by rfl

@[simp, grind =]
theorem isMasterKKTPoint_iff {N : ℕ} {a b : Fin N → ℝ} {h : ℝ → ℝ} {δBar m M : ℝ}
    {δStar : Fin N → ℝ} {lamTilde : ℝ} {μMinus μPlus : Fin N → ℝ} :
    IsMasterKKTPoint a b h δBar m M δStar lamTilde μMinus μPlus ↔
      (∀ k, a k + lamTilde * b k * deriv h (δStar k) = μMinus k - μPlus k) ∧
        δStar ∈ accuracyFeasibleSet b h δBar m M ∧ (0 ≤ μMinus ∧ 0 ≤ μPlus) ∧
        (∀ k, (m * δBar - δStar k) * μMinus k = 0) ∧
        (∀ k, (δStar k - M * δBar) * μPlus k = 0) := by rfl

private lemma convexOn_deriv_mul_sub_le {h : ℝ → ℝ} {l u x y : ℝ}
    (hconv : ConvexOn ℝ (Set.Icc l u) h) (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u)
    (hdiff : DifferentiableAt ℝ h x) : deriv h x * (y - x) ≤ h y - h x := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hs := hconv.deriv_le_slope hx hy hxy hdiff
    rw [slope_def_field] at hs; exact (le_div_iff₀ (sub_pos.mpr hxy)).mp hs
  · simp
  · have hs := hconv.slope_le_deriv hy hx hyx hdiff
    rw [slope_def_field] at hs; linarith [(div_le_iff₀ (sub_pos.mpr hyx)).mp hs]

/-- Convex KKT sufficiency for global optimality on `accuracyFeasibleSet`. -/
theorem isOptimalAccuracySchedule_of_isMasterKKTPoint {N : ℕ} {a b : Fin N → ℝ} {h : ℝ → ℝ}
    {δBar m M : ℝ} {δStar : Fin N → ℝ} {lamTilde : ℝ} {μMinus μPlus : Fin N → ℝ}
    (hb : 0 ≤ b) (hconv : ConvexOn ℝ (Set.Icc (m * δBar) (M * δBar)) h)
    (hdiff : ∀ x ∈ Set.Icc (m * δBar) (M * δBar), DifferentiableAt ℝ h x) (hlam : 0 ≤ lamTilde)
    (hkkt : IsMasterKKTPoint a b h δBar m M δStar lamTilde μMinus μPlus) :
    IsOptimalAccuracySchedule a b h δBar m M δStar := by
  rcases isMasterKKTPoint_iff.mp hkkt with ⟨hstat, hfeasStar, ⟨hμm_nn, hμp_nn⟩, hcm, hcp⟩
  rcases mem_accuracyFeasibleSet_iff.mp hfeasStar with ⟨hboxStar, hbudStar⟩
  refine isOptimalAccuracySchedule_iff.mpr (isMinOn_iff.mpr fun δ hfeas ↦ ?_)
  rcases mem_accuracyFeasibleSet_iff.mp hfeas with ⟨hbox, hbud⟩
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    show lamTilde * (b k * h (δStar k) - b k * h (δ k)) ≤ a k * (δ k - δStar k) from by
      have hmul := mul_le_mul_of_nonneg_left
        (convexOn_deriv_mul_sub_le hconv (hboxStar k) (hbox k) (hdiff _ (hboxStar k)))
        (mul_nonneg hlam (hb k))
      linarith [hcm k, mul_nonneg (hμm_nn k) (sub_nonneg.mpr (hbox k).1),
        hcp k, mul_nonneg (hμp_nn k) (sub_nonneg.mpr (hbox k).2),
        show a k * (δ k - δStar k) = (μMinus k - μPlus k - lamTilde * b k * deriv h (δStar k)) *
          (δ k - δStar k) by rw [← hstat k]; ring]
  have hbud_zero : ∑ k : Fin N, lamTilde * (b k * h (δStar k) - b k * h (δ k)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← oracleBudget_apply, ← oracleBudget_apply,
      hbudStar, hbud, sub_self, mul_zero]
  have himp_sub : (∑ k : Fin N, a k * (δ k - δStar k)) =
      linearInexactImpact a δ - linearInexactImpact a δStar := by
    simp [linearInexactImpact_apply, mul_sub, Finset.sum_sub_distrib]
  linarith

end Papers.arxiv_2309_07787

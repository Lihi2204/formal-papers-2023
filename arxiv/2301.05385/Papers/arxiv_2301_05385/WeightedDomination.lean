module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Weighted Domination
   and Colouring in Random Graphs", arXiv:2301.05385, https://arxiv.org/abs/2301.05385. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2301_05385.WeightedDominationDefs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Probability.Independence.Integration

/-!
# Weighted Domination: Prefix Identity, Mutual Independence, and Variance

This module formalizes the main theorems of Section 2 (`\section{Weighted Domination}`,
`\label{sec_misc}`) of Ghurumuruhan Ganesan, *Weighted Domination and Colouring in Random Graphs*
(`arXiv:2301.05385v1`), under standard Lean axioms:

- `measureReal_weightedDomPrefix_lt` (`\label{homo_b}`): inductive prefix identity
  $\mathbb{P}((\bigcap_{j \le r} A_{v_j}) \cap \{S_{v_r} < x\}) = F(x)^{c(v_r)} /
  \prod_{j \le r} c(v_j)$ under weak nestedness (`IsWeaklyNestedDom`).
- `weightedDomSetEvent_measureReal_eq_and_le` (`\label{prop1}`, `\label{mut_ind}`):
  $\mathbb{P}(E_{\mathrm{dom}}) = \prod_{l=1}^k c(v_l)^{-1} \le p_{\mathrm{dom}}$ under weak
  nestedness.
- `iIndepSet_weightedDomVertexEvent_iff` (`\label{prop1}`, `\label{mut_ind}`): under weak
  nestedness, $\{A_{v_l}\}_{l=1}^k$ are mutually independent iff
  $\mathcal{D}(v_l) \subsetneq \mathcal{D}(v_{l+1})$ for all $1 \le l \le k - 1$.
- `integral_weightedDomCount_eq`, `variance_weightedDomCount_le_of_pairwiseWeaklyNested`, and
  `variance_weightedDomCount_le_of_stronglyNested`: $\mathbb{E}[R_{\mathrm{tot}}] =
  \sum_{l=1}^k d(v_l)^{-1}$ and $\mathrm{Var}(R_{\mathrm{tot}}) \le \mathbb{E}[R_{\mathrm{tot}}]$
  under pairwise weak nestedness (and hence under weak and strong nestedness).

## Main declarations

- `measureReal_weightedDomPrefix_lt`
- `weightedDomSetEvent_measureReal_eq_and_le`
- `iIndepSet_weightedDomVertexEvent_iff`
- `integral_weightedDomCount_eq`
- `variance_weightedDomCount_le_of_pairwiseWeaklyNested`
- `variance_weightedDomCount_le_of_stronglyNested`

## Source correspondence

Corresponds to Theorem 1 (`\label{prop1}`, `\label{mut_ind}`) and its inductive prefix identity
(`\label{homo_b}`, lines 230–342) of `main.tex`.
-/

namespace Papers.arxiv_2301_05385

open scoped ENNReal MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory Set Finset

public section

/-! ### 1. Inductive Prefix Probability (`\label{homo_b}`) -/

private def prefixFinset {k : ℕ} (r : ℕ) (hr : r < k) : Finset (Fin k) :=
  Finset.univ.filter (· ≤ ⟨r, hr⟩)

private def prefixDomEvent {V Ω : Type*} {k : ℕ} (S : V → Ω → ℝ) (D : V → Finset V)
    (v : Fin k → V) (r : ℕ) (hr : r < k) : Set Ω :=
  ⋂ j ∈ prefixFinset r hr, weightedDomVertexEvent S D (v j)

private lemma weightedDomVertexEvent_ae_eq_mk_finset {V Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {S : V → Ω → ℝ} (hS_meas : ∀ u, AEMeasurable (S u) P) {k : ℕ}
    (D : V → Finset V) (v : Fin k → V) (s : Finset (Fin k)) :
    ∀ᵐ ω ∂P, ∀ j ∈ s,
      (ω ∈ weightedDomVertexEvent S D (v j)) ↔
        (ω ∈ weightedDomVertexEvent (fun u ↦ (hS_meas u).mk (S u)) D (v j)) := by
  classical
  exact (Filter.eventually_all_finset s).mpr fun j _ ↦ by
    filter_upwards [weightedDomVertexEvent_ae_eq_mk hS_meas D (v j)] with ω hω
    exact hω

private lemma prefixDomEvent_le_last {V Ω : Type*} [DecidableEq V] {k : ℕ}
    {S : V → Ω → ℝ} {D : V → Finset V} {v : Fin k → V} (hv : IsWeaklyNestedDom D v) :
    ∀ (r : ℕ) (hr : r < k) {ω : Ω}, ω ∈ prefixDomEvent S D v r hr →
      ∀ u ∈ insert (v ⟨r, hr⟩) (cumulDomNeighborhood D v ⟨r, hr⟩),
        S u ω ≤ S (v ⟨r, hr⟩) ω
  | 0, hk, ω, hω, u, hu => by
    rw [cumulDomNeighborhood_zero D v hk, Finset.mem_insert] at hu
    rcases hu with rfl | huD
    · exact le_rfl
    · have hA0 : ω ∈ weightedDomVertexEvent S D (v ⟨0, hk⟩) :=
        Set.mem_iInter₂.mp hω ⟨0, hk⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
      exact le_of_lt (hA0 u huD)
  | m + 1, hm1, ω, hω, u, hu => by
    have hm : m < k := Nat.lt_of_succ_lt hm1
    have hω_m : ω ∈ prefixDomEvent S D v m hm := by
      refine Set.mem_iInter₂.mpr fun j hj ↦ Set.mem_iInter₂.mp hω j ?_
      simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.le_iff_val_le_val] at hj ⊢
      exact Nat.le_succ_of_le hj
    have hA_m1 : ω ∈ weightedDomVertexEvent S D (v ⟨m + 1, hm1⟩) :=
      Set.mem_iInter₂.mp hω ⟨m + 1, hm1⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
    rw [cumulDomNeighborhood_succ D v m hm1, Finset.mem_insert, Finset.mem_union] at hu
    rcases hu with rfl | huC | huD
    · exact le_rfl
    · have hle_m := prefixDomEvent_le_last hv m hm hω_m u (Finset.mem_insert_of_mem huC)
      have hvm_mem : v ⟨m, hm⟩ ∈ D (v ⟨m + 1, hm1⟩) := (Finset.mem_sdiff.mp (hv.2 m hm1)).1
      exact le_of_lt (lt_of_le_of_lt hle_m (hA_m1 _ hvm_mem))
    · exact le_of_lt (hA_m1 u huD)

private lemma measureReal_prefixDomEvent_lt_succ {V Ω : Type*} [DecidableEq V]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hν0 : ν (Set.Iic 0) = 0)
    {S : V → Ω → ℝ} (hS_indep : iIndepFun S P) (hS_meas : ∀ u, Measurable (S u))
    (hS_dist : ∀ u, Measure.map (S u) P = ν)
    {k : ℕ} {D : V → Finset V} {v : Fin k → V} (hv : IsWeaklyNestedDom D v)
    (m : ℕ) (hm1 : m + 1 < k)
    (ih : ∀ {y : ℝ}, 0 < y →
      P.real (prefixDomEvent S D v m (Nat.lt_of_succ_lt hm1) ∩
          {ω | S (v ⟨m, Nat.lt_of_succ_lt hm1⟩) ω < y}) =
        (ProbabilityTheory.cdf ν y) ^ cumulDomDegree D v ⟨m, Nat.lt_of_succ_lt hm1⟩ /
          ∏ j ∈ prefixFinset m (Nat.lt_of_succ_lt hm1), (cumulDomDegree D v j : ℝ))
    {x : ℝ} (hx : 0 < x) :
    P.real (prefixDomEvent S D v (m + 1) hm1 ∩ {ω | S (v ⟨m + 1, hm1⟩) ω < x}) =
      (ProbabilityTheory.cdf ν x) ^ cumulDomDegree D v ⟨m + 1, hm1⟩ /
        ∏ j ∈ prefixFinset (m + 1) hm1, (cumulDomDegree D v j : ℝ) := by
  have hm : m < k := Nat.lt_of_succ_lt hm1
  let r₀ : Fin k := ⟨m, hm⟩
  let r₁ : Fin k := ⟨m + 1, hm1⟩
  let I₀ : Finset V := insert (v r₀) (cumulDomNeighborhood D v r₀)
  let E₁ : Finset V := D (v r₁) \ I₀
  have hI₀_sub_C₁ : I₀ ⊆ cumulDomNeighborhood D v r₁ := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huC
    · exact subset_cumulDomNeighborhood D v le_rfl (Finset.mem_sdiff.mp (hv.2 m hm1)).1
    · exact cumulDomNeighborhood_mono D v (Fin.le_iff_val_le_val.mpr (Nat.le_succ m)) huC
  have hE₁_sub_C₁ : E₁ ⊆ cumulDomNeighborhood D v r₁ :=
    Finset.Subset.trans Finset.sdiff_subset (subset_cumulDomNeighborhood D v le_rfl)
  have hwI₀ : v r₁ ∉ I₀ := fun h ↦ hv.notMem_cumulDomNeighborhood r₁ (hI₀_sub_C₁ h)
  have hwE₁ : v r₁ ∉ E₁ := fun h ↦ hv.notMem_cumulDomNeighborhood r₁ (hE₁_sub_C₁ h)
  have hC₁_eq : cumulDomNeighborhood D v r₁ = I₀ ∪ E₁ := by
    apply Finset.Subset.antisymm _ (Finset.union_subset hI₀_sub_C₁ hE₁_sub_C₁)
    intro u hu
    change u ∈ cumulDomNeighborhood D v ⟨m + 1, hm1⟩ at hu
    rw [cumulDomNeighborhood_succ D v m hm1, Finset.mem_union] at hu
    rcases hu with huC | huD
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem huC)
    · by_cases huI₀ : u ∈ I₀
      · exact Finset.mem_union_left _ huI₀
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huD, huI₀⟩)
  have hdeg_C₁ : cumulDomDegree D v r₁ = cumulDomDegree D v r₀ + E₁.card + 1 := by
    rw [cumulDomDegree_def, hC₁_eq, Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.card_insert_of_notMem (hv.notMem_cumulDomNeighborhood r₀), cumulDomDegree_def]
    dsimp only [E₁]
    omega
  have hpref_succ : prefixFinset (m + 1) hm1 = insert r₁ (prefixFinset m hm) := by
    ext j
    simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Fin.ext_iff, Fin.le_iff_val_le_val, r₁]
    omega
  have hr₁_notMem : r₁ ∉ prefixFinset m hm := by
    simp [prefixFinset, Fin.le_iff_val_le_val, r₁]
  have hj_mem : ∀ j ∈ prefixFinset m hm, v j ∈ I₀ := fun j hj ↦
    hv.mem_insert_cumulDomNeighborhood_of_le (Finset.mem_filter.mp hj).2
  have hju_mem : ∀ j ∈ prefixFinset m hm, ∀ u ∈ D (v j), u ∈ I₀ := fun j hj u hu ↦
    Finset.mem_insert_of_mem (subset_cumulDomNeighborhood D v (Finset.mem_filter.mp hj).2 hu)
  let M₀ : Set (I₀ → ℝ) :=
    {ξ | ∀ (j : Fin k) (hj : j ∈ prefixFinset m hm) (u : V) (hu : u ∈ D (v j)),
      ξ ⟨u, hju_mem j hj u hu⟩ < ξ ⟨v j, hj_mem j hj⟩}
  have hM₀ : MeasurableSet M₀ := by
    have heq : M₀ = ⋂ (j : prefixFinset m hm) (u : D (v j.1)),
        {ξ : I₀ → ℝ | ξ ⟨u.1, hju_mem j.1 j.2 u.1 u.2⟩ < ξ ⟨v j.1, hj_mem j.1 j.2⟩} := by
      ext ξ; simp [M₀]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun u ↦
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  let M : Set (((I₀ → ℝ) × (E₁ → ℝ)) × ℝ) :=
    {p | p.1.1 ∈ M₀ ∧ p.1.1 ⟨v r₀, Finset.mem_insert_self _ _⟩ < p.2 ∧
      (∀ u : E₁, p.1.2 u < p.2) ∧ p.2 < x}
  have hM : MeasurableSet M := by
    have h1 : MeasurableSet {p : ((I₀ → ℝ) × (E₁ → ℝ)) × ℝ | p.1.1 ∈ M₀} :=
      (measurable_fst.comp measurable_fst) hM₀
    have h2 : MeasurableSet {p : ((I₀ → ℝ) × (E₁ → ℝ)) × ℝ |
        p.1.1 ⟨v r₀, Finset.mem_insert_self _ _⟩ < p.2} :=
      measurableSet_lt ((measurable_pi_apply _).comp (measurable_fst.comp measurable_fst))
        measurable_snd
    have h3 : MeasurableSet {p : ((I₀ → ℝ) × (E₁ → ℝ)) × ℝ | ∀ u : E₁, p.1.2 u < p.2} := by
      have heq : {p : ((I₀ → ℝ) × (E₁ → ℝ)) × ℝ | ∀ u : E₁, p.1.2 u < p.2} =
          ⋂ u : E₁, {p : ((I₀ → ℝ) × (E₁ → ℝ)) × ℝ | p.1.2 u < p.2} := by ext p; simp
      rw [heq]
      exact MeasurableSet.iInter fun u ↦
        measurableSet_lt ((measurable_pi_apply u).comp (measurable_snd.comp measurable_fst))
          measurable_snd
    exact h1.inter (h2.inter (h3.inter
      (measurableSet_lt measurable_snd (measurable_const (a := x)))))
  have hstep_eq : prefixDomEvent S D v (m + 1) hm1 ∩ {ω | S (v r₁) ω < x} =
      {ω | (((fun u : I₀ ↦ S u ω), (fun u : E₁ ↦ S u ω)), S (v r₁) ω) ∈ M} := by
    ext ω
    simp only [prefixDomEvent, hpref_succ, Set.mem_iInter₂, Finset.mem_insert,
      forall_eq_or_imp, Set.mem_inter_iff, Set.mem_ofPred_eq,
      mem_weightedDomVertexEvent_iff, M, M₀]
    constructor
    · rintro ⟨⟨hA₁, hpref_m⟩, hlt_x⟩
      have hvm : v r₀ ∈ D (v r₁) := (Finset.mem_sdiff.mp (hv.2 m hm1)).1
      exact ⟨fun j hj u hu ↦ hpref_m j hj u hu, hA₁ _ hvm,
        fun u ↦ hA₁ u.1 (Finset.mem_sdiff.mp u.2).1, hlt_x⟩
    · rintro ⟨hpref_m, hlt_r₀, hlt_E₁, hlt_x⟩
      refine ⟨⟨fun u huD ↦ ?_, hpref_m⟩, hlt_x⟩
      by_cases huI₀ : u ∈ I₀
      · exact lt_of_le_of_lt (prefixDomEvent_le_last hv m hm
          (Set.mem_iInter₂.mpr hpref_m) u huI₀) hlt_r₀
      · exact hlt_E₁ ⟨u, Finset.mem_sdiff.mpr ⟨huD, huI₀⟩⟩
  have hind_I₀_E₁ : IndepFun (fun ω (u : I₀) ↦ S u ω) (fun ω (u : E₁) ↦ S u ω) P :=
    hS_indep.indepFun_finset I₀ E₁ Finset.disjoint_sdiff hS_meas
  let denom₀ : ℝ := ∏ j ∈ prefixFinset m hm, (cumulDomDegree D v j : ℝ)
  have hae_pos : ∀ᵐ y ∂ν, 0 < y := by
    rw [ae_iff]
    simpa only [not_lt, Set.Iic_def] using hν0
  have hy_ae_eval : ∀ᵐ y ∂ν,
      P.real {ω | (((fun u : I₀ ↦ S u ω), (fun u : E₁ ↦ S u ω)), y) ∈ M} =
      (Set.Ioo 0 x).indicator
        (fun t ↦ (ProbabilityTheory.cdf ν t) ^ (cumulDomDegree D v r₁ - 1) / denom₀) y := by
    filter_upwards [hae_pos] with y hy0
    by_cases hyx : y < x
    · let A₀ : Set Ω := (fun ω (u : I₀) ↦ S u ω) ⁻¹'
        (M₀ ∩ {ξ : I₀ → ℝ | ξ ⟨v r₀, Finset.mem_insert_self _ _⟩ < y})
      let B₁ : Set Ω := (fun ω (u : E₁) ↦ S u ω) ⁻¹'
        {ξ : E₁ → ℝ | ∀ u : E₁, ξ u < y}
      have hA₀_meas : MeasurableSet[(MeasurableSpace.pi).comap (fun ω (u : I₀) ↦ S u ω)] A₀ :=
        ⟨_, hM₀.inter (measurableSet_lt (measurable_pi_apply _) measurable_const), rfl⟩
      have hB₁_meas : MeasurableSet[(MeasurableSpace.pi).comap (fun ω (u : E₁) ↦ S u ω)] B₁ := by
        refine ⟨_, ?_, rfl⟩
        have heq : {ξ : E₁ → ℝ | ∀ u : E₁, ξ u < y} = ⋂ u : E₁, {ξ : E₁ → ℝ | ξ u < y} := by
          ext ξ; simp
        rw [heq]
        exact MeasurableSet.iInter fun u ↦ measurableSet_lt (measurable_pi_apply u) measurable_const
      have hset_y : {ω | (((fun u : I₀ ↦ S u ω), (fun u : E₁ ↦ S u ω)), y) ∈ M} = A₀ ∩ B₁ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, M, M₀, A₀, B₁, hyx,
          and_true]
        tauto
      have hA₀_eq : A₀ = prefixDomEvent S D v m hm ∩ {ω | S (v r₀) ω < y} := by
        ext ω; simp [A₀, M₀, prefixDomEvent]
      have hB₁_eq : B₁ = {ω | ∀ u ∈ E₁, S u ω < y} := by ext ω; simp [B₁]
      have hsub1 : cumulDomDegree D v r₁ - 1 = cumulDomDegree D v r₀ + E₁.card :=
        Nat.sub_eq_of_eq_add hdeg_C₁
      rw [hset_y, Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hy0, hyx⟩), Measure.real,
        hind_I₀_E₁.meas_inter hA₀_meas hB₁_meas, ENNReal.toReal_mul, ← Measure.real,
        ← Measure.real, hA₀_eq, hB₁_eq, ih hy0,
        measureReal_forall_mem_lt hS_indep hS_meas hS_dist, hsub1, pow_add, div_mul_eq_mul_div]
    · have hset_y : {ω | (((fun u : I₀ ↦ S u ω), (fun u : E₁ ↦ S u ω)), y) ∈ M} = ∅ := by
        ext ω; simp [M, hyx]
      rw [hset_y, Set.indicator_of_notMem (fun h ↦ hyx (Set.mem_Ioo.mp h).2), measureReal_empty]
  have hdis : P.real (prefixDomEvent S D v (m + 1) hm1 ∩ {ω | S (v r₁) ω < x}) =
      ∫ y, P.real {ω | (((fun u : I₀ ↦ S u ω), (fun u : E₁ ↦ S u ω)), y) ∈ M} ∂ν := by
    rw [hstep_eq]
    exact measureReal_prod_two_blocks_mem hS_indep hS_meas hS_dist hwI₀ hwE₁ hM
  calc
    P.real (prefixDomEvent S D v (m + 1) hm1 ∩ {ω | S (v r₁) ω < x})
      = ∫ y, (Set.Ioo 0 x).indicator
          (fun t ↦ (ProbabilityTheory.cdf ν t) ^ (cumulDomDegree D v r₁ - 1) / denom₀) y ∂ν := by
        rw [hdis]; exact integral_congr_ae hy_ae_eval
    _ = ∫ y in Set.Ioo 0 x,
          (ProbabilityTheory.cdf ν y) ^ (cumulDomDegree D v r₁ - 1) / denom₀ ∂ν :=
        integral_indicator measurableSet_Ioo
    _ = (∫ y in Set.Ioo 0 x,
          (ProbabilityTheory.cdf ν y) ^ (cumulDomDegree D v r₁ - 1) ∂ν) / denom₀ :=
        integral_div denom₀ _
    _ = ((ProbabilityTheory.cdf ν x) ^ cumulDomDegree D v r₁ /
          (cumulDomDegree D v r₁ : ℝ)) / denom₀ := by
        rw [integral_Ioo_cdf_pow ν hν0 (cumulDomDegree_pos D v r₁) hx]
    _ = (ProbabilityTheory.cdf ν x) ^ cumulDomDegree D v r₁ /
          ∏ j ∈ prefixFinset (m + 1) hm1, (cumulDomDegree D v j : ℝ) := by
        rw [div_div, hpref_succ, Finset.prod_insert hr₁_notMem, mul_comm]

private lemma measureReal_prefixDomEvent_lt_of_meas {V Ω : Type*} [DecidableEq V]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hν0 : ν (Set.Iic 0) = 0)
    {S : V → Ω → ℝ} (hS_indep : iIndepFun S P) (hS_meas : ∀ u, Measurable (S u))
    (hS_dist : ∀ u, Measure.map (S u) P = ν)
    {k : ℕ} {D : V → Finset V} {v : Fin k → V} (hv : IsWeaklyNestedDom D v) :
    ∀ (r : ℕ) (hr : r < k) {x : ℝ}, 0 < x →
      P.real (prefixDomEvent S D v r hr ∩ {ω | S (v ⟨r, hr⟩) ω < x}) =
        (ProbabilityTheory.cdf ν x) ^ cumulDomDegree D v ⟨r, hr⟩ /
          ∏ j ∈ prefixFinset r hr, (cumulDomDegree D v j : ℝ)
  | 0, hk, x, hx => by
    have hpref0 : prefixFinset 0 hk = {⟨0, hk⟩} := by
      ext j
      simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff, Fin.le_iff_val_le_val, nonpos_iff_eq_zero]
    have hev0 : prefixDomEvent S D v 0 hk ∩ {ω | S (v ⟨0, hk⟩) ω < x} =
        {ω | (∀ u ∈ D (v ⟨0, hk⟩), S u ω < S (v ⟨0, hk⟩) ω) ∧ S (v ⟨0, hk⟩) ω < x} := by
      ext ω; simp [prefixDomEvent, hpref0]
    rw [hev0, measureReal_forall_lt_and_lt_of_meas hν0 hS_indep hS_meas hS_dist
      (hv.notMem_domNeighborhood ⟨0, hk⟩) hx, hpref0, Finset.prod_singleton,
      cumulDomDegree_zero D v hk, weightedDomDegree_def]
    simp [Nat.add_comm]
  | m + 1, hm1, _, hx =>
    measureReal_prefixDomEvent_lt_succ hν0 hS_indep hS_meas hS_dist hv m hm1
      (measureReal_prefixDomEvent_lt_of_meas hν0 hS_indep hS_meas hS_dist hv m
        (Nat.lt_of_succ_lt hm1)) hx

/-- Inductive prefix identity (`\label{homo_b}`): under weak nestedness, for any `r < k` and
`x > 0`, `P ((⋂_{j ≤ r} A_{v_j}) ∩ {S_{v_r} < x}) = F(x)^{c(v_r)} / ∏_{j ≤ r} c(v_j)`. -/
theorem measureReal_weightedDomPrefix_lt {V Ω : Type*} [DecidableEq V]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hν0 : ν (Set.Iic 0) = 0)
    {S : V → Ω → ℝ} (hS_indep : iIndepFun S P) (hS_meas : ∀ u, AEMeasurable (S u) P)
    (hS_dist : ∀ u, Measure.map (S u) P = ν)
    {k : ℕ} {D : V → Finset V} {v : Fin k → V} (hv : IsWeaklyNestedDom D v)
    {r : ℕ} (hr : r < k) {x : ℝ} (hx : 0 < x) :
    P.real ((⋂ j ∈ Finset.univ.filter (· ≤ (⟨r, hr⟩ : Fin k)),
        weightedDomVertexEvent S D (v j)) ∩ {ω | S (v ⟨r, hr⟩) ω < x}) =
      (ProbabilityTheory.cdf ν x) ^ cumulDomDegree D v ⟨r, hr⟩ /
        ∏ j ∈ Finset.univ.filter (· ≤ (⟨r, hr⟩ : Fin k)), (cumulDomDegree D v j : ℝ) := by
  let S' : V → Ω → ℝ := fun u ↦ (hS_meas u).mk (S u)
  have hS'_meas : ∀ u, Measurable (S' u) := fun u ↦ (hS_meas u).measurable_mk
  have hS'_ae : ∀ u, S u =ᵐ[P] S' u := fun u ↦ (hS_meas u).ae_eq_mk
  have hae : (prefixDomEvent S D v r hr ∩ {ω | S (v ⟨r, hr⟩) ω < x} : Set Ω) =ᵐ[P]
      (prefixDomEvent S' D v r hr ∩ {ω | S' (v ⟨r, hr⟩) ω < x}) := by
    filter_upwards [weightedDomVertexEvent_ae_eq_mk_finset hS_meas D v (prefixFinset r hr),
      hS'_ae (v ⟨r, hr⟩)] with ω hω hr_eq
    simp only [prefixDomEvent, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ (hω j hj).mp (h1 j hj), hr_eq ▸ h2⟩,
           fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ (hω j hj).mpr (h1 j hj), hr_eq.symm ▸ h2⟩⟩
  change P.real (prefixDomEvent S D v r hr ∩ {ω | S (v ⟨r, hr⟩) ω < x}) = _
  rw [measureReal_congr hae]
  exact measureReal_prefixDomEvent_lt_of_meas hν0 (hS_indep.congr hS'_ae) hS'_meas
    (fun u ↦ by rw [Measure.map_congr (hS'_ae u).symm, hS_dist u]) hv r hr hx

/-! ### 2. Theorem 1: Domination Probability, Mutual Independence, and Variance -/

private lemma isWeaklyNestedDom_pair {V : Type*} [DecidableEq V] {D : V → Finset V}
    {u w : V} (huw : u ∈ D w \ D u) (hwu : w ∉ D u ∪ D w) :
    IsWeaklyNestedDom D ![u, w] := by
  refine ⟨fun _ ↦ ?_, fun m hm ↦ ?_⟩
  · have hm1 : (⟨2 - 1, Nat.sub_lt (by decide) Nat.zero_lt_one⟩ : Fin 2) = 1 := rfl
    rw [hm1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mem_cumulDomNeighborhood_iff,
      Finset.mem_union] at hwu ⊢
    rintro ⟨a, _, ha⟩
    fin_cases a
    · exact hwu (Or.inl ha)
    · exact hwu (Or.inr ha)
  · have hm0 : m = 0 := by omega
    subst hm0
    rw [cumulDomNeighborhood_zero D ![u, w] (by decide)]
    simpa using huw

/-- Theorem 1 (`\label{prop1}`, `\label{mut_ind}`), part 1: under weak nestedness,
`P(E_dom) = ∏_{l=1}^k c(v_l)^{-1} ≤ p_dom`. -/
theorem weightedDomSetEvent_measureReal_eq_and_le {V Ω : Type*} [DecidableEq V]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hν0 : ν (Set.Iic 0) = 0)
    {S : V → Ω → ℝ} (hS_indep : iIndepFun S P) (hS_meas : ∀ u, AEMeasurable (S u) P)
    (hS_dist : ∀ u, Measure.map (S u) P = ν)
    {k : ℕ} {D : V → Finset V} {v : Fin k → V} (hv : IsWeaklyNestedDom D v) :
    P.real (weightedDomSetEvent S D v) =
      ∏ l : Fin k, ((cumulDomDegree D v l : ℝ))⁻¹ ∧
    P.real (weightedDomSetEvent S D v) ≤ weightedDomIndepProb D v := by
  have : IsProbabilityMeasure P := hS_indep.isProbabilityMeasure
  have heq : P.real (weightedDomSetEvent S D v) =
      ∏ l : Fin k, ((cumulDomDegree D v l : ℝ))⁻¹ := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have huniv : weightedDomSetEvent S D v = Set.univ := by ext ω; simp
      rw [huniv, probReal_univ, Finset.univ_eq_empty, Finset.prod_empty]
    · let r₀ : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
      have hpref_univ : Finset.univ.filter (· ≤ r₀) = Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          Fin.le_iff_val_le_val, r₀]
        omega
      have hset_eq : weightedDomSetEvent S D v =
          ⋂ j ∈ Finset.univ.filter (· ≤ r₀), weightedDomVertexEvent S D (v j) := by
        rw [hpref_univ]; ext ω; simp
      have ht1 := tendsto_measureReal_event_and_lt_nat
        (P := P) (weightedDomSetEvent S D v) (S (v r₀))
      let denom : ℝ := ∏ j : Fin k, (cumulDomDegree D v j : ℝ)
      have ht2 : Filter.Tendsto
          (fun n : ℕ ↦ (ProbabilityTheory.cdf ν ((n : ℝ) + 1)) ^ cumulDomDegree D v r₀ / denom)
          Filter.atTop (nhds (1 / denom)) := by
        have hnat : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
        have hcdf := (ProbabilityTheory.tendsto_cdf_atTop ν).comp hnat
        simpa [Function.comp_def] using (hcdf.pow (cumulDomDegree D v r₀)).div_const denom
      have heq_seq : (fun n : ℕ ↦
          P.real (weightedDomSetEvent S D v ∩ {ω | S (v r₀) ω < (n : ℝ) + 1})) =
          fun n : ℕ ↦
            (ProbabilityTheory.cdf ν ((n : ℝ) + 1)) ^ cumulDomDegree D v r₀ / denom := by
        ext n
        rw [hset_eq, measureReal_weightedDomPrefix_lt hν0 hS_indep hS_meas hS_dist hv
          (Nat.sub_lt hk Nat.zero_lt_one) (by positivity), hpref_univ]
      rw [heq_seq] at ht1
      rw [tendsto_nhds_unique ht1 ht2, one_div]
      simp only [denom, Finset.prod_inv_distrib]
  refine ⟨heq, ?_⟩
  rw [heq, weightedDomIndepProb_def]
  refine Finset.prod_le_prod₀ (fun l _ ↦ by positivity) (fun l _ ↦ ?_)
  exact inv_anti₀ (Nat.cast_pos.mpr (weightedDomDegree_pos D (v l)))
    (Nat.cast_le.mpr (weightedDomDegree_le_cumulDomDegree D v l))

private lemma measurableSet_generateFrom_singleton_iff {Ω : Type*} (E B : Set Ω) :
    MeasurableSet[MeasurableSpace.generateFrom {E}] B ↔
      B = ∅ ∨ B = E ∨ B = Eᶜ ∨ B = Set.univ := by
  constructor
  · intro hB
    let m₀ : MeasurableSpace Ω :=
      { MeasurableSet' := fun s ↦ s = ∅ ∨ s = E ∨ s = Eᶜ ∨ s = Set.univ
        measurableSet_empty := Or.inl rfl
        measurableSet_compl := by
          rintro s (rfl | rfl | rfl | rfl)
          · exact Or.inr (Or.inr (Or.inr Set.compl_empty))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl (compl_compl E))
          · exact Or.inl Set.compl_univ
        measurableSet_iUnion := by
          intro f hf
          by_cases huniv : ∃ n, f n = Set.univ
          · obtain ⟨n, hn⟩ := huniv
            exact Or.inr (Or.inr (Or.inr (Set.eq_univ_of_forall fun ω ↦
              Set.mem_iUnion.mpr ⟨n, hn ▸ Set.mem_univ ω⟩)))
          push Not at huniv
          by_cases hboth : (∃ n, f n = E) ∧ (∃ m, f m = Eᶜ)
          · obtain ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ := hboth
            refine Or.inr (Or.inr (Or.inr (Set.eq_univ_of_forall fun ω ↦ ?_)))
            by_cases hω : ω ∈ E
            · exact Set.mem_iUnion.mpr ⟨n, hn ▸ hω⟩
            · exact Set.mem_iUnion.mpr ⟨m, hm ▸ hω⟩
          by_cases hE : ∃ n, f n = E
          · obtain ⟨n, hn⟩ := hE
            have hnoEc : ∀ m, f m ≠ Eᶜ := fun m hm ↦ hboth ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
            refine Or.inr (Or.inl (Set.Subset.antisymm ?_ fun ω hω ↦
              Set.mem_iUnion.mpr ⟨n, hn ▸ hω⟩))
            intro ω hω
            obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hω
            rcases hf m with h0 | h1 | h2 | h3
            · rw [h0] at hm; exact False.elim hm
            · rwa [h1] at hm
            · exact absurd h2 (hnoEc m)
            · exact absurd h3 (huniv m)
          push Not at hE
          by_cases hEc : ∃ n, f n = Eᶜ
          · obtain ⟨n, hn⟩ := hEc
            refine Or.inr (Or.inr (Or.inl (Set.Subset.antisymm ?_ fun ω hω ↦
              Set.mem_iUnion.mpr ⟨n, hn ▸ hω⟩)))
            intro ω hω
            obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hω
            rcases hf m with h0 | h1 | h2 | h3
            · rw [h0] at hm; exact False.elim hm
            · exact absurd h1 (hE m)
            · rwa [h2] at hm
            · exact absurd h3 (huniv m)
          push Not at hEc
          refine Or.inl (Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_)
          obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hω
          rcases hf m with h0 | h1 | h2 | h3
          · rw [h0] at hm; exact hm
          · exact hE m h1
          · exact hEc m h2
          · exact huniv m h3 }
    exact (MeasurableSpace.generateFrom_le fun s hs ↦ by
      rw [Set.mem_singleton_iff.mp hs]; exact Or.inr (Or.inl rfl)) B hB
  · rintro (rfl | rfl | rfl | rfl)
    · exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom _)
    · exact MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)
    · exact (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton E)).compl
    · exact @MeasurableSet.univ _ (MeasurableSpace.generateFrom _)

private lemma iIndepSet_of_measureReal_biInter {ι Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hprod : ∀ s : Finset ι, P.real (⋂ i ∈ s, A i) = ∏ i ∈ s, P.real (A i)) :
    ProbabilityTheory.iIndepSet A P := by
  classical
  have : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  rw [ProbabilityTheory.iIndepSet_iff]
  intro s f hf
  have hcases : ∀ i ∈ s, f i = ∅ ∨ f i = A i ∨ f i = (A i)ᶜ ∨ f i = Set.univ :=
    fun i hi ↦ (measurableSet_generateFrom_singleton_iff (A i) (f i)).mp (hf i hi)
  by_cases hemp : ∃ i ∈ s, f i = ∅
  · obtain ⟨i₀, hi₀s, hi₀⟩ := hemp
    have hinter_emp : (⋂ i ∈ s, f i) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦ by
        have := Set.mem_iInter₂.mp hω i₀ hi₀s; rwa [hi₀] at this
    rw [hinter_emp, measure_empty, Finset.prod_eq_zero hi₀s (by rw [hi₀, measure_empty])]
  push Not at hemp
  let t : Finset ι := s.filter (fun i ↦ f i ≠ Set.univ)
  have hinter_t : (⋂ i ∈ s, f i) = ⋂ i ∈ t, f i := by
    ext ω
    simp only [t, Set.mem_iInter, Finset.mem_filter]
    refine ⟨fun h i hi ↦ h i hi.1, fun h i his ↦ ?_⟩
    by_cases hu : f i = Set.univ
    · rw [hu]; exact Set.mem_univ ω
    · exact h i ⟨his, hu⟩
  have hprod_t : (∏ i ∈ s, P (f i)) = ∏ i ∈ t, P (f i) := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ s) fun i his hit ↦ ?_
    simp only [t, Finset.mem_filter, his, true_and, not_not] at hit
    rw [hit, measure_univ]
  rw [hinter_t, hprod_t]
  have ht_cases : ∀ i ∈ t, f i = A i ∨ f i = (A i)ᶜ := by
    intro i hit
    rcases hcases i (Finset.mem_filter.mp hit).1 with h0 | h1 | h2 | h3
    · exact absurd h0 (hemp i (Finset.mem_filter.mp hit).1).ne_empty
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd h3 (Finset.mem_filter.mp hit).2
  suffices hreal : ∀ (n : ℕ) (t : Finset ι) (f : ι → Set Ω),
      (∀ i ∈ t, f i = A i ∨ f i = (A i)ᶜ) →
      (t.filter (fun i ↦ f i = (A i)ᶜ)).card = n →
      P.real (⋂ i ∈ t, f i) = ∏ i ∈ t, P.real (f i) by
    have h1 := hreal (t.filter (fun i ↦ f i = (A i)ᶜ)).card t f ht_cases rfl
    simp only [Measure.real] at h1
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (⋂ i ∈ t, f i)), h1,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
    exact Finset.prod_congr rfl fun i _ ↦ ENNReal.ofReal_toReal (measure_ne_top P (f i))
  intro n
  induction n with
  | zero =>
    intro t f ht_cases hcard
    have hallA : ∀ i ∈ t, f i = A i := by
      intro i hit
      rcases ht_cases i hit with h1 | h2
      · exact h1
      · exfalso
        have hmem : i ∈ t.filter (fun i ↦ f i = (A i)ᶜ) := Finset.mem_filter.mpr ⟨hit, h2⟩
        have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
    rw [Set.iInter₂_congr hallA, hprod]
    exact Finset.prod_congr rfl fun i hit ↦ by rw [hallA i hit]
  | succ m ih =>
    intro t f ht_cases hcard
    have hpos : 0 < (t.filter (fun i ↦ f i = (A i)ᶜ)).card := by omega
    obtain ⟨i₀, hi₀f⟩ := Finset.card_pos.mp hpos
    have hi₀t : i₀ ∈ t := (Finset.mem_filter.mp hi₀f).1
    have hfi₀ : f i₀ = (A i₀)ᶜ := (Finset.mem_filter.mp hi₀f).2
    let t' : Finset ι := t.erase i₀
    let f₂ : ι → Set Ω := Function.update f i₀ (A i₀)
    have hf₂_cases : ∀ i ∈ t, f₂ i = A i ∨ f₂ i = (A i)ᶜ := by
      intro i hit
      dsimp only [f₂]
      by_cases hi : i = i₀
      · subst hi; exact Or.inl (Function.update_self _ _ _)
      · rw [Function.update_of_ne hi]; exact ht_cases i hit
    have hfilter_t' : t'.filter (fun i ↦ f i = (A i)ᶜ) =
        (t.filter (fun i ↦ f i = (A i)ᶜ)).erase i₀ := by
      ext i; simp only [t', Finset.mem_filter, Finset.mem_erase]; tauto
    have hfilter_f₂ : t.filter (fun i ↦ f₂ i = (A i)ᶜ) =
        (t.filter (fun i ↦ f i = (A i)ᶜ)).erase i₀ := by
      have hne_i₀ : f₂ i₀ ≠ (A i₀)ᶜ := by
        dsimp only [f₂]
        rw [Function.update_self]
        intro hfc
        have hm : Classical.arbitrary Ω ∈ A i₀ ↔ Classical.arbitrary Ω ∈ (A i₀)ᶜ :=
          iff_of_eq (congrArg (Classical.arbitrary Ω ∈ ·) hfc)
        by_cases ha : Classical.arbitrary Ω ∈ A i₀
        · exact hm.mp ha ha
        · exact ha (hm.mpr ha)
      ext i; simp only [f₂, Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨hit, hfc⟩ ↦ ?_, fun ⟨hne, hit, hfc⟩ ↦ ⟨hit, by rwa [Function.update_of_ne hne]⟩⟩
      have hne : i ≠ i₀ := fun h ↦ hne_i₀ (h ▸ hfc)
      rw [Function.update_of_ne hne] at hfc
      exact ⟨hne, hit, hfc⟩
    have hcard_t' : (t'.filter (fun i ↦ f i = (A i)ᶜ)).card = m := by
      rw [hfilter_t', Finset.card_erase_of_mem hi₀f, hcard]; omega
    have hcard_f₂ : (t.filter (fun i ↦ f₂ i = (A i)ᶜ)).card = m := by
      rw [hfilter_f₂, Finset.card_erase_of_mem hi₀f, hcard]; omega
    have hinter_split1 : (⋂ i ∈ t, f i) = (⋂ i ∈ t', f i) \ A i₀ := by
      ext ω; simp only [t', Set.mem_iInter, Finset.mem_erase, Set.mem_sdiff]
      refine ⟨fun h ↦ ⟨fun i hi ↦ h i hi.2, by have := h i₀ hi₀t; rwa [hfi₀] at this⟩,
        fun ⟨h1, h2⟩ i hit ↦ ?_⟩
      by_cases hi : i = i₀
      · subst hi; rw [hfi₀]; exact h2
      · exact h1 i ⟨hi, hit⟩
    have hinter_split2 : (⋂ i ∈ t, f₂ i) = (⋂ i ∈ t', f i) ∩ A i₀ := by
      ext ω; simp only [t', f₂, Set.mem_iInter, Finset.mem_erase, Set.mem_inter_iff]
      refine ⟨fun h ↦ ⟨fun i hi ↦ by have := h i hi.2; rwa [Function.update_of_ne hi.1] at this,
          by have := h i₀ hi₀t; rwa [Function.update_self] at this⟩,
        fun ⟨h1, h2⟩ i hit ↦ ?_⟩
      by_cases hi : i = i₀
      · subst hi; rw [Function.update_self]; exact h2
      · rw [Function.update_of_ne hi]; exact h1 i ⟨hi, hit⟩
    have hadd_real : P.real ((⋂ i ∈ t', f i) ∩ A i₀) + P.real ((⋂ i ∈ t', f i) \ A i₀) =
        P.real (⋂ i ∈ t', f i) := by
      have h1 := congrArg ENNReal.toReal
        (measure_inter_add_sdiff (⋂ i ∈ t', f i) (hA i₀) (μ := P))
      rwa [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at h1
    rw [← hinter_split2, ← hinter_split1, ih t f₂ hf₂_cases hcard_f₂,
      ih t' f (fun i hi ↦ ht_cases i (Finset.mem_of_mem_erase hi)) hcard_t'] at hadd_real
    have hprod_f₂ : (∏ i ∈ t, P.real (f₂ i)) = P.real (A i₀) * ∏ i ∈ t', P.real (f i) := by
      rw [← Finset.mul_prod_erase t _ hi₀t]; simp only [f₂, Function.update_self]
      exact congrArg (P.real (A i₀) * ·)
        (Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
    have hprod_f : (∏ i ∈ t, P.real (f i)) = P.real ((A i₀)ᶜ) * ∏ i ∈ t', P.real (f i) := by
      rw [← Finset.mul_prod_erase t _ hi₀t, hfi₀]
    have hcompl : P.real ((A i₀)ᶜ) = 1 - P.real (A i₀) := by
      rw [Measure.real, measure_compl (hA i₀) (measure_ne_top P _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one, ← Measure.real]
    rw [hprod_f, hcompl, sub_mul, one_mul]; linarith

/-- Theorem 1 (`\label{prop1}`, `\label{mut_ind}`), part 2: under weak nestedness, the vertex
domination events `{A_{v_l}}_{l=1}^k` are mutually independent if and only if the domination
neighborhoods are strictly nested (`D(v_l) ⊂ D(v_{l+1})` for all `1 ≤ l ≤ k - 1`). -/
theorem iIndepSet_weightedDomVertexEvent_iff {V Ω : Type*} [DecidableEq V]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hν0 : ν (Set.Iic 0) = 0)
    {S : V → Ω → ℝ} (hS_indep : iIndepFun S P) (hS_meas : ∀ u, AEMeasurable (S u) P)
    (hS_dist : ∀ u, Measure.map (S u) P = ν)
    {k : ℕ} {D : V → Finset V} {v : Fin k → V} (hv : IsWeaklyNestedDom D v) :
    ProbabilityTheory.iIndepSet (fun l : Fin k ↦ weightedDomVertexEvent S D (v l)) P ↔
      IsStronglyNestedDom D v := by
  have : IsProbabilityMeasure P := hS_indep.isProbabilityMeasure
  let S' : V → Ω → ℝ := fun u ↦ (hS_meas u).mk (S u)
  have hS'_meas : ∀ u, Measurable (S' u) := fun u ↦ (hS_meas u).measurable_mk
  have hS'_ae : ∀ u, S u =ᵐ[P] S' u := fun u ↦ (hS_meas u).ae_eq_mk
  have hS'_indep : iIndepFun S' P := hS_indep.congr hS'_ae
  have hS'_dist : ∀ u, Measure.map (S' u) P = ν := fun u ↦ by
    rw [Measure.map_congr (hS'_ae u).symm, hS_dist u]
  have hA_ae := fun l ↦ weightedDomVertexEvent_ae_eq_mk hS_meas D (v l)
  constructor
  · intro hindep l hl
    let i₁ : Fin k := ⟨l, Nat.lt_of_succ_lt hl⟩
    let i₂ : Fin k := ⟨l + 1, hl⟩
    let w : Fin 2 → V := ![v i₁, v i₂]
    have hw_weak : IsWeaklyNestedDom D w := by
      refine isWeaklyNestedDom_pair
        (Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp (hv.2 l hl)).1, hv.notMem_domNeighborhood i₁⟩) ?_
      simp only [Finset.mem_union, not_or]
      exact ⟨fun h ↦ hv.notMem_cumulDomNeighborhood i₂
          (subset_cumulDomNeighborhood D v (Fin.le_iff_val_le_val.mpr (Nat.le_succ l)) h),
        hv.notMem_domNeighborhood i₂⟩
    have hset_w : weightedDomSetEvent S D w =
        weightedDomVertexEvent S D (v i₁) ∩ weightedDomVertexEvent S D (v i₂) := by
      ext ω; simp [w, Fin.forall_fin_two]
    have hmeas_w := (weightedDomSetEvent_measureReal_eq_and_le hν0 hS_indep hS_meas hS_dist
      hw_weak).1
    rw [hset_w, Fin.prod_univ_two] at hmeas_w
    have hind_pair : P.real (weightedDomVertexEvent S D (v i₁) ∩
        weightedDomVertexEvent S D (v i₂)) =
        P.real (weightedDomVertexEvent S D (v i₁)) *
          P.real (weightedDomVertexEvent S D (v i₂)) := by
      have hi12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
      have hiset := (ProbabilityTheory.iIndepSet_iff _ P).mp hindep {i₁, i₂}
        (f := fun i ↦ weightedDomVertexEvent S D (v i))
        (fun i _ ↦ MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _))
      have hbi : (⋂ i ∈ ({i₁, i₂} : Finset (Fin k)), weightedDomVertexEvent S D (v i)) =
          weightedDomVertexEvent S D (v i₁) ∩ weightedDomVertexEvent S D (v i₂) := by
        ext ω; simp
      rw [hbi, Finset.prod_pair hi12] at hiset
      have hreal := congrArg ENNReal.toReal hiset
      rwa [ENNReal.toReal_mul] at hreal
    rw [hind_pair,
      measureReal_weightedDomVertexEvent hν0 hS_indep hS_meas hS_dist
        (hv.notMem_domNeighborhood i₁),
      measureReal_weightedDomVertexEvent hν0 hS_indep hS_meas hS_dist
        (hv.notMem_domNeighborhood i₂)]
      at hmeas_w
    have hc0 : cumulDomDegree D w 0 = weightedDomDegree D (v i₁) := by
      change cumulDomDegree D w ⟨0, by decide⟩ = weightedDomDegree D (v i₁)
      rw [cumulDomDegree_zero D w (by decide)]; rfl
    rw [hc0] at hmeas_w
    have hd1_ne : ((weightedDomDegree D (v i₁) : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (weightedDomDegree_pos D (v i₁))))
    have hdeg_eq : weightedDomDegree D (v i₂) = cumulDomDegree D w 1 :=
      Nat.cast_injective (inv_injective (mul_left_cancel₀ hd1_ne hmeas_w))
    have hc1_union : cumulDomNeighborhood D w 1 = D (v i₁) ∪ D (v i₂) := by
      ext u
      simp only [w, mem_cumulDomNeighborhood_iff, Finset.mem_union]
      refine ⟨fun ⟨j, _, hu⟩ ↦ by fin_cases j <;> simp_all, ?_⟩
      rintro (hu | hu)
      · exact ⟨0, by decide, hu⟩
      · exact ⟨1, le_rfl, hu⟩
    have hcard_eq : (D (v i₁) ∪ D (v i₂)).card = (D (v i₂)).card := by
      have h1 : 1 + (D (v i₂)).card = 1 + (D (v i₁) ∪ D (v i₂)).card := by
        rw [weightedDomDegree_def, cumulDomDegree_def, hc1_union] at hdeg_eq
        exact hdeg_eq
      omega
    have hsub : D (v i₁) ⊆ D (v i₂) := by
      have hunion_eq : D (v i₂) = D (v i₁) ∪ D (v i₂) :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      rw [hunion_eq]; exact Finset.subset_union_left
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
    have hmem : v i₁ ∈ D (v i₂) := (Finset.mem_sdiff.mp (hv.2 l hl)).1
    rw [← heq] at hmem
    exact hv.notMem_domNeighborhood i₁ hmem
  · intro hstrong
    suffices hind' : ProbabilityTheory.iIndepSet
        (fun l : Fin k ↦ weightedDomVertexEvent S' D (v l)) P by
      rw [ProbabilityTheory.iIndepSet_iff] at hind' ⊢
      intro s f hf
      have hcongr : ∀ i ∈ s, ∃ g : Set Ω,
          MeasurableSet[MeasurableSpace.generateFrom
            {weightedDomVertexEvent S' D (v i)}] g ∧ f i =ᵐ[P] g := by
        intro i hi
        rcases (measurableSet_generateFrom_singleton_iff _ (f i)).mp (hf i hi) with
          h0 | h1 | h2 | h3
        · exact ⟨∅, @MeasurableSet.empty _ (MeasurableSpace.generateFrom _), by rw [h0]⟩
        · exact ⟨weightedDomVertexEvent S' D (v i),
            MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _),
            by rw [h1]; exact hA_ae i⟩
        · exact ⟨(weightedDomVertexEvent S' D (v i))ᶜ,
            (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl,
            by rw [h2]; exact (hA_ae i).compl⟩
        · exact ⟨Set.univ, @MeasurableSet.univ _ (MeasurableSpace.generateFrom _), by rw [h3]⟩
      choose g hg_meas hg_ae using hcongr
      let g' : Fin k → Set Ω := fun i ↦ if hi : i ∈ s then g i hi else Set.univ
      have hall_fg : ∀ᵐ ω ∂P, ∀ i ∈ s, (ω ∈ f i) ↔ (ω ∈ g' i) :=
        (Filter.eventually_all_finset s).mpr fun i hi ↦ by
          filter_upwards [hg_ae i hi] with ω hω
          simp only [g', hi, dite_true]
          exact hω
      have hinter_ae : (⋂ i ∈ s, f i) =ᵐ[P] (⋂ i ∈ s, g' i) := by
        filter_upwards [hall_fg] with ω hω
        simp only [Set.mem_iInter]
        exact ⟨fun h i hi ↦ (hω i hi).mp (h i hi), fun h i hi ↦ (hω i hi).mpr (h i hi)⟩
      have hind_eq := hind' s (f := g')
        (fun i hi ↦ by simp only [g', hi, dite_true]; exact hg_meas i hi)
      rw [measure_congr hinter_ae, hind_eq]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp only [g', hi, dite_true]; exact measure_congr (hg_ae i hi).symm
    refine iIndepSet_of_measureReal_biInter
      (fun l ↦ measurableSet_weightedDomVertexEvent hS'_meas D (v l)) fun s ↦ ?_
    let m : ℕ := s.card
    let e : Fin m ≃o s := s.orderIsoOfFin rfl
    let w : Fin m → V := fun a ↦ v (e a).1
    have hlt_idx : ∀ (a : ℕ) (ha : a + 1 < m),
        (e ⟨a, Nat.lt_of_succ_lt ha⟩).1 < (e ⟨a + 1, ha⟩).1 := fun a ha ↦
      Subtype.coe_lt_coe.mpr (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a)))
    have hstep_le : ∀ (a : ℕ) (ha : a + 1 < m),
        (⟨(e ⟨a, Nat.lt_of_succ_lt ha⟩).1.val + 1,
          lt_of_le_of_lt (hlt_idx a ha) (e ⟨a + 1, ha⟩).1.isLt⟩ : Fin k) ≤
            (e ⟨a + 1, ha⟩).1 := fun a ha ↦
      Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (hlt_idx a ha))
    have hw_weak : IsWeaklyNestedDom D w := by
      refine ⟨fun hm ↦ ?_, fun a ha ↦ ?_⟩
      · let last : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
        refine fun hmem ↦ hv.notMem_cumulDomNeighborhood (e last).1 ?_
        obtain ⟨b, hba, hub⟩ := (mem_cumulDomNeighborhood_iff D w last _).mp hmem
        exact (mem_cumulDomNeighborhood_iff D v (e last).1 _).mpr
          ⟨(e b).1, Subtype.coe_le_coe.mpr (e.monotone hba), hub⟩
      · let a₀ : Fin m := ⟨a, Nat.lt_of_succ_lt ha⟩
        have hmem_succ := (Finset.mem_sdiff.mp
          (hv.2 (e a₀).1.val (lt_of_le_of_lt (hlt_idx a ha) (e ⟨a + 1, ha⟩).1.isLt))).1
        refine Finset.mem_sdiff.mpr ⟨hstrong.subset_of_le (hstep_le a ha) hmem_succ, fun hmem ↦ ?_⟩
        obtain ⟨b, hba, hub⟩ := (mem_cumulDomNeighborhood_iff D w a₀ _).mp hmem
        exact hv.notMem_cumulDomNeighborhood (e a₀).1
          ((mem_cumulDomNeighborhood_iff D v (e a₀).1 _).mpr
            ⟨(e b).1, Subtype.coe_le_coe.mpr (e.monotone hba), hub⟩)
    have hw_strong : IsStronglyNestedDom D w := fun a ha ↦
      Finset.ssubset_of_ssubset_of_subset
        (hstrong (e ⟨a, Nat.lt_of_succ_lt ha⟩).1.val
          (lt_of_le_of_lt (hlt_idx a ha) (e ⟨a + 1, ha⟩).1.isLt))
        (hstrong.subset_of_le (hstep_le a ha))
    have hbi_eq : (⋂ i ∈ s, weightedDomVertexEvent S' D (v i)) =
        weightedDomSetEvent S' D w := by
      ext ω
      simp only [Set.mem_iInter, mem_weightedDomSetEvent_iff, w]
      exact ⟨fun h a ↦ h (e a).1 (e a).2, fun h i hi ↦ by simpa using h (e.symm ⟨i, hi⟩)⟩
    rw [hbi_eq, (weightedDomSetEvent_measureReal_eq_and_le hν0 hS'_indep
      (fun u ↦ (hS'_meas u).aemeasurable) hS'_dist hw_weak).1]
    have h1 : (∏ a : Fin m, ((cumulDomDegree D w a : ℝ))⁻¹) =
        ∏ a : Fin m, ((weightedDomDegree D (v (e a).1) : ℝ))⁻¹ :=
      Finset.prod_congr rfl fun a _ ↦ by rw [hw_strong.cumulDomDegree_eq a]
    rw [h1]
    refine Finset.prod_bij (fun a _ ↦ (e a).1) (fun a _ ↦ (e a).2)
      (fun a₁ _ a₂ _ h ↦ e.injective (Subtype.ext h))
      (fun i hi ↦ ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
      (fun a _ ↦ ?_)
    rw [measureReal_weightedDomVertexEvent hν0 hS'_indep
      (fun u ↦ (hS'_meas u).aemeasurable) hS'_dist (hv.notMem_domNeighborhood (e a).1)]

private lemma weightedDomCount_ae_eq {V Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {S : V → Ω → ℝ} (hS_meas : ∀ u, AEMeasurable (S u) P) {k : ℕ}
    (D : V → Finset V) (v : Fin k → V) :
    weightedDomCount S D v =ᵐ[P]
      weightedDomCount (fun u ↦ (hS_meas u).mk (S u)) D v := by
  filter_upwards [weightedDomVertexEvent_ae_eq_mk_finset hS_meas D v Finset.univ] with ω hω
  simp only [weightedDomCount_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : ω ∈ weightedDomVertexEvent S D (v l)
  · rw [Set.indicator_of_mem hl, Set.indicator_of_mem ((hω l (Finset.mem_univ l)).mp hl)]
  · rw [Set.indicator_of_notMem hl,
      Set.indicator_of_notMem (mt (hω l (Finset.mem_univ l)).mpr hl)]

private lemma integrable_and_integral_finset_sum {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hint_a := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨hint_a.add hint_s, by rw [integral_add hint_a hint_s, heq_s]⟩

/-- Expectation of the total weighted domination count:
`E[R_tot] = ∑_{l=1}^k d(v_l)^{-1}`. -/
theorem integral_weightedDomCount_eq {V Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hν0 : ν (Set.Iic 0) = 0)
    {S : V → Ω → ℝ} (hS_indep : iIndepFun S P) (hS_meas : ∀ u, AEMeasurable (S u) P)
    (hS_dist : ∀ u, Measure.map (S u) P = ν)
    {k : ℕ} {D : V → Finset V} {v : Fin k → V} (hv : ∀ l : Fin k, v l ∉ D (v l)) :
    ∫ ω, weightedDomCount S D v ω ∂P =
      ∑ l : Fin k, ((weightedDomDegree D (v l) : ℝ))⁻¹ := by
  have : IsProbabilityMeasure P := hS_indep.isProbabilityMeasure
  let S' : V → Ω → ℝ := fun u ↦ (hS_meas u).mk (S u)
  have hS'_meas : ∀ u, Measurable (S' u) := fun u ↦ (hS_meas u).measurable_mk
  have hS'_ae : ∀ u, S u =ᵐ[P] S' u := fun u ↦ (hS_meas u).ae_eq_mk
  rw [integral_congr_ae (weightedDomCount_ae_eq hS_meas D v)]
  simp only [weightedDomCount_def]
  rw [(integrable_and_integral_finset_sum Finset.univ fun l _ ↦
    (integrable_const (1 : ℝ)).indicator
      (measurableSet_weightedDomVertexEvent hS'_meas D (v l))).2]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change ∫ ω, (weightedDomVertexEvent S' D (v l)).indicator 1 ω ∂P = _
  rw [integral_indicator_one (measurableSet_weightedDomVertexEvent hS'_meas D (v l)),
    measureReal_weightedDomVertexEvent hν0 (hS_indep.congr hS'_ae)
      (fun u ↦ (hS'_meas u).aemeasurable)
      (fun u ↦ by rw [Measure.map_congr (hS'_ae u).symm, hS_dist u]) (hv l)]

private lemma memLp_two_indicator_of_measurableSet {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) :
    MemLp (E.indicator (1 : Ω → ℝ)) 2 P :=
  MemLp.of_bound ((aestronglyMeasurable_const).indicator hE) 1
    (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ E <;> simp [hω])

private lemma covariance_indicator_one_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {E F : Set Ω}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    cov[E.indicator 1, F.indicator 1; P] = P.real (E ∩ F) - P.real E * P.real F := by
  rw [ProbabilityTheory.covariance_eq_sub
    (memLp_two_indicator_of_measurableSet (P := P) hE)
    (memLp_two_indicator_of_measurableSet (P := P) hF)]
  have hmul : E.indicator 1 * F.indicator 1 = (E ∩ F).indicator (1 : Ω → ℝ) := by
    ext ω; by_cases h1 : ω ∈ E <;> by_cases h2 : ω ∈ F <;> simp [h1, h2]
  rw [hmul, integral_indicator_one (hE.inter hF), integral_indicator_one hE,
    integral_indicator_one hF]

/-- Corrected variance inequality for Theorem 1 (`\label{prop1}`): under pairwise weak
nestedness `v_i ∈ D(v_j) \ D(v_i)` for `i < j`, `Var(R_tot) ≤ E[R_tot]`. -/
theorem variance_weightedDomCount_le_of_pairwiseWeaklyNested {V Ω : Type*} [DecidableEq V]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hν0 : ν (Set.Iic 0) = 0)
    {S : V → Ω → ℝ} (hS_indep : iIndepFun S P) (hS_meas : ∀ u, AEMeasurable (S u) P)
    (hS_dist : ∀ u, Measure.map (S u) P = ν)
    {k : ℕ} {D : V → Finset V} {v : Fin k → V} (hpw : IsPairwiseWeaklyNestedDom D v) :
    ProbabilityTheory.variance (weightedDomCount S D v) P ≤
      ∫ ω, weightedDomCount S D v ω ∂P := by
  have : IsProbabilityMeasure P := hS_indep.isProbabilityMeasure
  let S' : V → Ω → ℝ := fun u ↦ (hS_meas u).mk (S u)
  have hS'_meas : ∀ u, Measurable (S' u) := fun u ↦ (hS_meas u).measurable_mk
  have hS'_ae : ∀ u, S u =ᵐ[P] S' u := fun u ↦ (hS_meas u).ae_eq_mk
  have hS'_indep : iIndepFun S' P := hS_indep.congr hS'_ae
  have hS'_dist : ∀ u, Measure.map (S' u) P = ν := fun u ↦ by
    rw [Measure.map_congr (hS'_ae u).symm, hS_dist u]
  rw [ProbabilityTheory.variance_congr (weightedDomCount_ae_eq hS_meas D v),
    integral_congr_ae (weightedDomCount_ae_eq hS_meas D v)]
  let X : Fin k → Ω → ℝ :=
    fun l ↦ (weightedDomVertexEvent S' D (v l)).indicator 1
  have hX_meas : ∀ l : Fin k, MeasurableSet (weightedDomVertexEvent S' D (v l)) :=
    fun l ↦ measurableSet_weightedDomVertexEvent hS'_meas D (v l)
  have hX_memLp : ∀ l : Fin k, MemLp (X l) 2 P :=
    fun l ↦ memLp_two_indicator_of_measurableSet (hX_meas l)
  change ProbabilityTheory.variance (fun ω ↦ ∑ l : Fin k, X l ω) P ≤
    ∫ ω, ∑ l : Fin k, X l ω ∂P
  rw [ProbabilityTheory.variance_fun_sum hX_memLp,
    (integrable_and_integral_finset_sum Finset.univ fun l _ ↦
      (hX_memLp l).integrable one_le_two).2]
  have hpair_le : ∀ i j : Fin k, i < j →
      P.real (weightedDomVertexEvent S' D (v i) ∩ weightedDomVertexEvent S' D (v j)) ≤
        P.real (weightedDomVertexEvent S' D (v i)) *
          P.real (weightedDomVertexEvent S' D (v j)) := by
    intro i j hij
    by_cases hvj : v j ∈ D (v i) ∪ D (v j)
    · have hemp : weightedDomVertexEvent S' D (v i) ∩ weightedDomVertexEvent S' D (v j) = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, mem_weightedDomVertexEvent_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hAi hAj
        rcases Finset.mem_union.mp hvj with hvji | hvjj
        · exact lt_asymm (hAi (v j) hvji)
            (hAj (v i) (Finset.mem_sdiff.mp (hpw i j hij)).1)
        · exact lt_irrefl _ (hAj (v j) hvjj)
      rw [hemp, measureReal_empty]
      exact mul_nonneg measureReal_nonneg measureReal_nonneg
    · let w : Fin 2 → V := ![v i, v j]
      have hset_w : weightedDomSetEvent S' D w =
          weightedDomVertexEvent S' D (v i) ∩ weightedDomVertexEvent S' D (v j) := by
        ext ω; simp [w, Fin.forall_fin_two]
      have hle_w := (weightedDomSetEvent_measureReal_eq_and_le hν0 hS'_indep
        (fun u ↦ (hS'_meas u).aemeasurable) hS'_dist
        (isWeaklyNestedDom_pair (hpw i j hij) hvj)).2
      rw [hset_w, weightedDomIndepProb_def, Fin.prod_univ_two] at hle_w
      rw [measureReal_weightedDomVertexEvent hν0 hS'_indep
            (fun u ↦ (hS'_meas u).aemeasurable) hS'_dist (Finset.mem_sdiff.mp (hpw i j hij)).2,
          measureReal_weightedDomVertexEvent hν0 hS'_indep
            (fun u ↦ (hS'_meas u).aemeasurable) hS'_dist
            (fun h ↦ hvj (Finset.mem_union_right _ h))]
      simpa [w] using hle_w
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), integral_indicator_one (hX_meas l)]
  have hdiag : cov[X l, X l; P] ≤ P.real (weightedDomVertexEvent S' D (v l)) := by
    rw [covariance_indicator_one_eq (hX_meas l) (hX_meas l), Set.inter_self]
    nlinarith [sq_nonneg (P.real (weightedDomVertexEvent S' D (v l)))]
  have hoff : ∑ m ∈ Finset.univ.erase l, cov[X l, X m; P] ≤ 0 := by
    refine Finset.sum_nonpos fun m hm ↦ ?_
    rw [covariance_indicator_one_eq (hX_meas l) (hX_meas m)]
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hm) with hml | hlm
    · rw [Set.inter_comm, mul_comm]; linarith [hpair_le m l hml]
    · linarith [hpair_le l m hlm]
  linarith

/-- Variance inequality under strong nestedness: under weak and strong nestedness,
`Var(R_tot) ≤ E[R_tot]`. -/
theorem variance_weightedDomCount_le_of_stronglyNested {V Ω : Type*} [DecidableEq V]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hν0 : ν (Set.Iic 0) = 0)
    {S : V → Ω → ℝ} (hS_indep : iIndepFun S P) (hS_meas : ∀ u, AEMeasurable (S u) P)
    (hS_dist : ∀ u, Measure.map (S u) P = ν)
    {k : ℕ} {D : V → Finset V} {v : Fin k → V}
    (hw : IsWeaklyNestedDom D v) (hs : IsStronglyNestedDom D v) :
    ProbabilityTheory.variance (weightedDomCount S D v) P ≤
      ∫ ω, weightedDomCount S D v ω ∂P :=
  variance_weightedDomCount_le_of_pairwiseWeaklyNested hν0 hS_indep hS_meas hS_dist
    (hs.isPairwiseWeaklyNestedDom hw)

end

end Papers.arxiv_2301_05385

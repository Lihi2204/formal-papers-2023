module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Sellier, "Parameterized
   Matroid-Constrained Maximum Coverage", arXiv:2308.06520, https://arxiv.org/abs/2308.06520.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2308_06520.Defs
public import Papers.arxiv_2308_06520.DensityBalanced
public import Papers.arxiv_2308_06520.KernelRatio

import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Random Sampling in DBSes and Concrete Laminar Matroid Examples

This module formalizes Appendix A (`sec:random-seq`, `main.tex:576-670`) and the concrete
laminar-matroid examples from François Sellier's paper *Parameterized Matroid-Constrained Maximum
Coverage* (`arXiv:2308.06520`):

1. **Proposition `prop:random-seq` (`exists_dbs_sequential_sampling`, `main.tex:581-634`)**:
   inductive sequential random sampling of a `k`-element independent set in a `ρ`-DBS using
   `exists_dbs_contract` (`prop:dbs-contraction`) and the Perron–Frobenius stationary distribution
   of a row-stochastic matrix (`Matrix.exists_vecMul_eq_self_of_mem_rowStochastic`).
2. **Figure 1 Laminar Matroid (`laminarMatroid`, `laminarMatroid_isDBS`, `main.tex:98-135`)**:
   the rank-2 laminar matroid on `2ρ` elements whose full ground set is a `ρ`-DBS for every `ρ ≥ 2`.
3. **Appendix Table 1 & Matrix (3) (`appendixContractedSet`, `appendixTransitionMatrix`,
   `appendixStationaryDist`, `main.tex:636-670`)**: verified contracted `4`-DBSes of rank `1`,
   row-stochastic transition matrix `T`, and stationary distribution
   `p = (1/12, 1/4, 0, 0, 0, 1/6, 1/4, 1/4)`.
4. **Non-Degenerate Joint Witness** (`thm_ratio_union_nondegenerate_witness`) verifying joint
   non-vacuity of the main theorem `maxWeightIndep_union_contains_approx` on `laminarMatroid 2`.
-/

public section

namespace Papers.arxiv_2308_06520

open scoped ENNReal Matroid

section SequentialSampling

variable {α : Type*}

private lemma pmf_toOuterMeasure_eq_zero_of_disjoint {β : Type*} (ν : PMF β) {E : Set β}
    (hdisj : Disjoint E ν.support) :
    ν.toOuterMeasure E = 0 := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_eq_zero_iff.mpr fun x ↦ ?_
  by_cases hx : x ∈ E
  · have hnot : x ∉ ν.support := Set.disjoint_left.mp hdisj hx
    have h0 : ν x = 0 := by simpa [PMF.mem_support_iff] using hnot
    simp [Set.indicator, hx, h0]
  · simp [Set.indicator, hx]

private lemma pmf_toOuterMeasure_eq_one_of_support_subset {β : Type*} (ν : PMF β) {E : Set β}
    (hsub : ν.support ⊆ E) :
    ν.toOuterMeasure E = 1 := by
  rw [PMF.toOuterMeasure_apply]
  have heq : ∀ x, E.indicator ν x = ν x := fun x ↦ by
    by_cases hx : x ∈ ν.support
    · simp [Set.indicator, hsub hx]
    · have h0 : ν x = 0 := by simpa [PMF.mem_support_iff] using hx
      by_cases hE : x ∈ E <;> simp [Set.indicator, hE, h0]
  simp_rw [heq]
  exact ν.tsum_coe

private lemma pmf_toOuterMeasure_congr_support {β : Type*} (ν : PMF β) {E₁ E₂ : Set β}
    (h : ∀ x ∈ ν.support, x ∈ E₁ ↔ x ∈ E₂) :
    ν.toOuterMeasure E₁ = ν.toOuterMeasure E₂ := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ ν.support
  · by_cases h1 : x ∈ E₁
    · simp [Set.indicator, h1, (h x hx).mp h1]
    · simp [Set.indicator, h1, mt (h x hx).mpr h1]
  · have h0 : ν x = 0 := by simpa [PMF.mem_support_iff] using hx
    by_cases h1 : x ∈ E₁ <;> by_cases h2 : x ∈ E₂ <;> simp [Set.indicator, h1, h2, h0]

private lemma exists_dbs_sequential_sampling_aux {ρ : ℕ} (hρ : 0 < ρ) :
    ∀ k : ℕ, 1 ≤ k →
      ∀ (M : Matroid α) [M.Finite] {V' : Set α}, IsDBS M ρ V' → M.rk V' = k →
      ∃ ν : PMF (Finset α),
        (∀ S ∈ ν.support, (S : Set α) ⊆ V' ∧ M.Indep (S : Set α) ∧ S.card = k) ∧
        (∀ v ∈ V', (ν.toOuterMeasure {S | v ∈ S}).toReal = 1 / (ρ : ℝ)) ∧
        (∀ v ∈ V', ∀ v' ∈ V', v ≠ v' →
          (ν.toOuterMeasure {S | v ∈ S ∧ v' ∈ S}).toReal ≤ 2 / (ρ : ℝ) ^ 2) := by
  intro k
  induction k with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ M _ V' hV' hrk
    classical
    have hV'fin : V'.Finite := hV'.finite
    let Vfin : Finset α := hV'fin.toFinset
    have hVfin_coe : (Vfin : Set α) = V' := hV'fin.coe_toFinset
    have hVfin_card : Vfin.card = ρ * (m + 1) := by
      rw [← Set.ncard_coe_finset, hVfin_coe, hV'.ncard_eq hρ, hrk]
    have hρposR : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
    cases m with
    | zero =>
      -- Base case: k = 1 (`main.tex:592`). Choose a singleton uniformly at random from V'.
      have hVfin_ne : Vfin.Nonempty := Finset.card_pos.mp (by omega)
      let ν : PMF (Finset α) :=
        (Cslib.Probability.PMF.uniformOfFinset Vfin hVfin_ne).map fun v ↦ ({v} : Finset α)
      refine ⟨ν, ?_, ?_, ?_⟩
      · intro S hS
        rw [PMF.support_map] at hS
        obtain ⟨v, hvsupp, rfl⟩ := hS
        have hvVfin : v ∈ Vfin :=
          (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff hVfin_ne v).mp hvsupp
        have hvV' : v ∈ V' := hVfin_coe ▸ Finset.mem_coe.mpr hvVfin
        refine ⟨by simpa using Set.singleton_subset_iff.mpr hvV',
          by simpa using (hV'.isNonloop hvV').indep, Finset.card_singleton v⟩
      · intro v hv
        have hvVfin : v ∈ Vfin := Finset.mem_coe.mp (hVfin_coe.symm ▸ hv)
        rw [show ν.toOuterMeasure {S | v ∈ S} =
            (Cslib.Probability.PMF.uniformOfFinset Vfin hVfin_ne).toOuterMeasure
              ((fun x ↦ ({x} : Finset α)) ⁻¹' {S | v ∈ S}) from PMF.toOuterMeasure_map_apply _ _ _]
        rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
        have hfilt :
            Vfin.filter (fun x ↦ x ∈ (fun y ↦ ({y} : Finset α)) ⁻¹' {S | v ∈ S}) = {v} := by
          ext x
          simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ hvVfin, h.symm⟩⟩
        rw [hfilt, Finset.card_singleton, hVfin_card]
        simp
      · intro v _ v' _ hne
        have hdisj : Disjoint {S : Finset α | v ∈ S ∧ v' ∈ S} ν.support := by
          rw [Set.disjoint_left]
          intro S ⟨hvS, hv'S⟩ hSsupp
          rw [PMF.support_map] at hSsupp
          obtain ⟨x, _, rfl⟩ := hSsupp
          exact hne ((Finset.mem_singleton.mp hvS).trans (Finset.mem_singleton.mp hv'S).symm)
        rw [pmf_toOuterMeasure_eq_zero_of_disjoint ν hdisj, ENNReal.toReal_zero]
        positivity
    | succ k' =>
      -- Inductive step: k = k' + 2 ≥ 2 (`main.tex:594-633`).
      have hVfin_ne : Vfin.Nonempty := Finset.card_pos.mp (by rw [hVfin_card]; positivity)
      have : Nonempty Vfin := hVfin_ne.to_subtype
      -- Step 1: For each x : Vfin, contract {x.1}, extract a contracted ρ-DBS V'_x of rank k' + 1,
      -- and apply the induction hypothesis.
      have hex_sub : ∀ x : Vfin,
          ∃ (Vx : Set α) (νx : PMF (Finset α)),
            Vx ⊆ V' \ {x.1} ∧
            Vx.Finite ∧
            Vx.ncard = ρ * (k' + 1) ∧
            (∀ S ∈ νx.support,
              (S : Set α) ⊆ Vx ∧ (M ／ ({x.1} : Set α)).Indep (S : Set α) ∧ S.card = k' + 1) ∧
            (∀ v ∈ Vx, (νx.toOuterMeasure {S | v ∈ S}).toReal = 1 / (ρ : ℝ)) ∧
            (∀ v ∈ Vx, ∀ v' ∈ Vx, v ≠ v' →
              (νx.toOuterMeasure {S | v ∈ S ∧ v' ∈ S}).toReal ≤ 2 / (ρ : ℝ) ^ 2) := by
        intro x
        have hxV' : x.1 ∈ V' := hVfin_coe ▸ Finset.mem_coe.mpr x.2
        have hx_nl : M.IsNonloop x.1 := hV'.isNonloop hxV'
        have hxr1 : M.rk {x.1} = 1 := by
          rw [hx_nl.indep.rk_eq_ncard, Set.ncard_singleton]
        have hnot_sub : ¬ V' ⊆ M.closure {x.1} := by
          intro hsub
          have hle : M.rk V' ≤ M.rk {x.1} := by
            calc M.rk V' ≤ M.rk (M.closure {x.1}) := M.rk_mono hsub
              _ = M.rk {x.1} := M.rk_closure_eq _
          omega
        obtain ⟨Vx, hVx_sub, hVx_dbs, hVx_rk⟩ := exists_dbs_contract M hρ hV' hnot_sub
        have : (M ／ ({x.1} : Set α)).Finite :=
          ⟨M.ground_finite.subset (M.contract_ground_subset_ground _)⟩
        have hVx_rk_val : (M ／ ({x.1} : Set α)).rk Vx = k' + 1 := by
          rw [hVx_rk, rk_contract_sdiff M (Set.singleton_subset_iff.mpr hxV'), hrk, hxr1]
          omega
        obtain ⟨νx, hνx_supp, hνx_marg, hνx_pair⟩ :=
          ih (by omega) (M ／ ({x.1} : Set α)) hVx_dbs hVx_rk_val
        refine ⟨Vx, νx, fun z hz ↦ ⟨hVx_sub hz, (hVx_dbs.subset_ground hz).2⟩, hVx_dbs.finite, ?_,
          hνx_supp, hνx_marg, hνx_pair⟩
        rw [hVx_dbs.ncard_eq hρ, hVx_rk_val]
      choose Vx νx hVx_sub hVx_fin hVx_card hνx_supp hνx_marg hνx_pair using hex_sub
      -- Step 2: Build the row-stochastic transition matrix T (`main.tex:612-621`).
      let T : Matrix Vfin Vfin ℝ := fun i j ↦ if j.1 ∉ Vx i then 1 / (ρ : ℝ) else 0
      have hT_stoch : T ∈ Matrix.rowStochastic ℝ Vfin := by
        rw [Matrix.mem_rowStochastic_iff_sum]
        refine ⟨fun i j ↦ by simp only [T]; split_ifs <;> positivity, fun i ↦ ?_⟩
        simp only [T, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul]
        have hnot_card : (Finset.univ.filter fun j : Vfin ↦ j.1 ∉ Vx i).card = ρ := by
          have hin_card : (Finset.univ.filter fun j : Vfin ↦ j.1 ∈ Vx i).card = ρ * (k' + 1) := by
            have hbi : (Finset.univ.filter fun j : Vfin ↦ j.1 ∈ Vx i).card =
                (hVx_fin i).toFinset.card := by
              refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
              · intro j hj
                exact (hVx_fin i).mem_toFinset.mpr (Finset.mem_filter.mp hj).2
              · intro j₁ _ j₂ _ heq
                exact Subtype.ext heq
              · intro v hv
                have hvVx : v ∈ Vx i := (hVx_fin i).mem_toFinset.mp hv
                have hvVfin : v ∈ Vfin :=
                  Finset.mem_coe.mp (hVfin_coe.symm ▸ (hVx_sub i hvVx).1)
                exact ⟨⟨v, hvVfin⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvVx⟩, rfl⟩
            rw [hbi, ← Set.ncard_coe_finset, (hVx_fin i).coe_toFinset, hVx_card i]
          have hcomp :
              (Finset.univ.filter fun j : Vfin ↦ j.1 ∈ Vx i).card +
                (Finset.univ.filter fun j : Vfin ↦ j.1 ∉ Vx i).card =
              (Finset.univ : Finset Vfin).card := by
            have := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset Vfin))
              (p := fun j : Vfin ↦ j.1 ∈ Vx i) (f := fun _ ↦ (1 : ℕ))
            simpa using this
          have huniv_card : (Finset.univ : Finset Vfin).card = ρ * (k' + 2) := by
            rw [Finset.card_univ, Fintype.card_coe, hVfin_card]
          rw [huniv_card, hin_card] at hcomp
          have : ρ * (k' + 2) = ρ * (k' + 1) + ρ := by ring
          omega
        rw [hnot_card]
        field_simp [hρposR.ne']
      -- Step 3: Stationary distribution p with p ᵥ* T = p (`eq:syst-pi`, `main.tex:609-622`).
      obtain ⟨p, hp_nonneg, hp_sum, hp_stat⟩ :=
        Matrix.exists_vecMul_eq_self_of_mem_rowStochastic hT_stoch
      have hp_eq : ∀ j : Vfin,
          p j = (1 / (ρ : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i : Vfin ↦ j.1 ∉ Vx i), p i := by
        intro j
        have hj := congrFun hp_stat j
        simp only [Matrix.vecMul, dotProduct, T] at hj
        rw [← hj]
        have h1 : ∑ i : Vfin, p i * (if j.1 ∉ Vx i then 1 / (ρ : ℝ) else 0) =
            ∑ i : Vfin, if j.1 ∉ Vx i then p i * (1 / (ρ : ℝ)) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        rw [h1, ← Finset.sum_filter, ← Finset.sum_mul, mul_comm]
      -- Step 4: Construct the PMF π on Vfin and sequential sampling PMF ν (`main.tex:598-599`).
      have htsum_p : ∑ i : Vfin, ENNReal.ofReal (p i) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp_nonneg i), hp_sum, ENNReal.ofReal_one]
      let π : PMF Vfin := PMF.ofFintype (fun i ↦ ENNReal.ofReal (p i)) htsum_p
      let ν : PMF (Finset α) := π.bind fun i ↦ (νx i).map (insert i.1)
      have hπ_toReal : ∀ i : Vfin, (π i).toReal = p i := fun i ↦ by
        simp [π, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp_nonneg i)]
      refine ⟨ν, ?_, ?_, ?_⟩
      · -- Support: S ⊆ V', M.Indep S, S.card = k' + 2.
        intro S hS
        rw [PMF.support_bind] at hS
        obtain ⟨i, _, hSmap⟩ := Set.mem_iUnion₂.mp hS
        rw [PMF.support_map] at hSmap
        obtain ⟨Si, hSi_supp, rfl⟩ := hSmap
        obtain ⟨hSi_sub, hSi_ind, hSi_card⟩ := hνx_supp i Si hSi_supp
        have hiV' : i.1 ∈ V' := hVfin_coe ▸ Finset.mem_coe.mpr i.2
        have hSi_sub_V' : (Si : Set α) ⊆ V' := hSi_sub.trans fun x hx ↦ (hVx_sub i hx).1
        have hi_not : i.1 ∉ Si := fun hmem ↦ (hVx_sub i (hSi_sub hmem)).2 rfl
        have hS_sub : ((insert i.1 Si : Finset α) : Set α) ⊆ V' := by
          rw [Finset.coe_insert]
          exact Set.insert_subset hiV' hSi_sub_V'
        have hS_ind : M.Indep ((insert i.1 Si : Finset α) : Set α) := by
          have hi_ind : M.Indep ({i.1} : Set α) := (hV'.isNonloop hiV').indep
          have hunion := (hi_ind.contract_indep_iff.mp hSi_ind).2
          have heq : (Si : Set α) ∪ {i.1} = ((insert i.1 Si : Finset α) : Set α) := by
            rw [Finset.coe_insert, Set.union_singleton]
          rwa [heq] at hunion
        have hS_card : (insert i.1 Si).card = k' + 2 := by
          rw [Finset.card_insert_of_notMem hi_not, hSi_card]
        exact ⟨hS_sub, hS_ind, hS_card⟩
      · -- Property (i): P[v ∈ S] = 1 / ρ (`main.tex:600-623`).
        intro v hv
        have hvVfin : v ∈ Vfin := Finset.mem_coe.mp (hVfin_coe.symm ▸ hv)
        let j : Vfin := ⟨v, hvVfin⟩
        rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
        have hterm : ∀ i : Vfin,
            (π i).toReal * (((νx i).map (insert i.1)).toOuterMeasure {S | v ∈ S}).toReal =
              (if i = j then p j else 0) +
                (if v ∈ Vx i then p i * (1 / (ρ : ℝ)) else 0) := by
          intro i
          rw [hπ_toReal i, PMF.toOuterMeasure_map_apply]
          by_cases hij : i = j
          · rw [hij]
            have hnot_in : v ∉ Vx j := fun h ↦ (hVx_sub j h).2 rfl
            have hsub_all : (νx j).support ⊆ (insert j.1) ⁻¹' {S | v ∈ S} := fun S _ ↦ by
              change v ∈ insert v S
              exact Finset.mem_insert_self v S
            rw [pmf_toOuterMeasure_eq_one_of_support_subset (νx j) hsub_all, ENNReal.toReal_one]
            simp [hnot_in]
          · have hne : v ≠ i.1 := fun h ↦ hij (Subtype.ext h.symm)
            have hcongr : (νx i).toOuterMeasure ((insert i.1) ⁻¹' {S | v ∈ S}) =
                (νx i).toOuterMeasure {S | v ∈ S} := by
              refine pmf_toOuterMeasure_congr_support (νx i) fun S _ ↦ ?_
              simp [hne]
            rw [hcongr]
            by_cases hvx : v ∈ Vx i
            · rw [hνx_marg i v hvx]
              simp [hij, hvx]
            · have hdisj : Disjoint {S : Finset α | v ∈ S} (νx i).support := by
                rw [Set.disjoint_left]
                intro S hvS hSsupp
                exact hvx ((hνx_supp i S hSsupp).1 hvS)
              rw [pmf_toOuterMeasure_eq_zero_of_disjoint (νx i) hdisj, ENNReal.toReal_zero]
              simp [hij, hvx]
        simp_rw [hterm, Finset.sum_add_distrib]
        have hsum1 : ∑ i : Vfin, (if i = j then p j else 0) = p j := by simp
        have hsum2 : ∑ i : Vfin, (if v ∈ Vx i then p i * (1 / (ρ : ℝ)) else 0) =
            (1 / (ρ : ℝ)) * (1 - ∑ i ∈ Finset.univ.filter (fun i : Vfin ↦ v ∉ Vx i), p i) := by
          have hcompl :
              (∑ i ∈ Finset.univ.filter (fun i : Vfin ↦ v ∈ Vx i), p i) +
                (∑ i ∈ Finset.univ.filter (fun i : Vfin ↦ v ∉ Vx i), p i) = 1 := by
            rw [Finset.sum_filter_add_sum_filter_not, hp_sum]
          rw [← Finset.sum_filter, ← Finset.sum_mul, mul_comm]
          congr 1
          linarith
        rw [hsum1, hsum2]
        have hjp := hp_eq j
        change p j = (1 / (ρ : ℝ)) * ∑ i ∈ Finset.univ.filter (fun i : Vfin ↦ v ∉ Vx i), p i at hjp
        linarith
      · -- Property (ii): P[v ∈ S ∧ v' ∈ S] ≤ 2 / ρ^2 (`main.tex:624-633`).
        intro v hv v' hv' hne
        have hvVfin : v ∈ Vfin := Finset.mem_coe.mp (hVfin_coe.symm ▸ hv)
        have hv'Vfin : v' ∈ Vfin := Finset.mem_coe.mp (hVfin_coe.symm ▸ hv')
        let a : Vfin := ⟨v, hvVfin⟩
        let b : Vfin := ⟨v', hv'Vfin⟩
        have hab : a ≠ b := fun h ↦ hne (congrArg Subtype.val h)
        rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
        have hterm_le : ∀ l : Vfin,
            (π l).toReal *
              (((νx l).map (insert l.1)).toOuterMeasure {S | v ∈ S ∧ v' ∈ S}).toReal ≤
            (if l = a then p a * (1 / (ρ : ℝ)) else 0) +
              (if l = b then p b * (1 / (ρ : ℝ)) else 0) +
              (if v ∈ Vx l ∧ v' ∈ Vx l then p l * (2 / (ρ : ℝ) ^ 2) else 0) := by
          intro l
          rw [hπ_toReal l, PMF.toOuterMeasure_map_apply]
          by_cases hla : l = a
          · rw [hla]
            have hv_not : v ∉ Vx a := fun h ↦ (hVx_sub a h).2 rfl
            have hcongr : (νx a).toOuterMeasure ((insert a.1) ⁻¹' {S | v ∈ S ∧ v' ∈ S}) =
                (νx a).toOuterMeasure {S | v' ∈ S} := by
              refine pmf_toOuterMeasure_congr_support (νx a) fun S _ ↦ ?_
              simp [a, hne.symm]
            rw [hcongr]
            have hprob : ((νx a).toOuterMeasure {S | v' ∈ S}).toReal ≤ 1 / (ρ : ℝ) := by
              by_cases hv'x : v' ∈ Vx a
              · exact (hνx_marg a v' hv'x).le
              · have hdisj : Disjoint {S : Finset α | v' ∈ S} (νx a).support := by
                  rw [Set.disjoint_left]
                  intro S hv'S hSsupp
                  exact hv'x ((hνx_supp a S hSsupp).1 hv'S)
                rw [pmf_toOuterMeasure_eq_zero_of_disjoint (νx a) hdisj, ENNReal.toReal_zero]
                positivity
            simp only [↓reduceIte, hab, hv_not, false_and, add_zero]
            exact mul_le_mul_of_nonneg_left hprob (hp_nonneg a)
          · by_cases hlb : l = b
            · rw [hlb]
              have hv'_not : v' ∉ Vx b := fun h ↦ (hVx_sub b h).2 rfl
              have hcongr : (νx b).toOuterMeasure ((insert b.1) ⁻¹' {S | v ∈ S ∧ v' ∈ S}) =
                  (νx b).toOuterMeasure {S | v ∈ S} := by
                refine pmf_toOuterMeasure_congr_support (νx b) fun S _ ↦ ?_
                simp [b, hne]
              rw [hcongr]
              have hprob : ((νx b).toOuterMeasure {S | v ∈ S}).toReal ≤ 1 / (ρ : ℝ) := by
                by_cases hvx : v ∈ Vx b
                · exact (hνx_marg b v hvx).le
                · have hdisj : Disjoint {S : Finset α | v ∈ S} (νx b).support := by
                    rw [Set.disjoint_left]
                    intro S hvS hSsupp
                    exact hvx ((hνx_supp b S hSsupp).1 hvS)
                  rw [pmf_toOuterMeasure_eq_zero_of_disjoint (νx b) hdisj, ENNReal.toReal_zero]
                  positivity
              simp only [hab.symm, ↓reduceIte, hv'_not, and_false, zero_add, add_zero]
              exact mul_le_mul_of_nonneg_left hprob (hp_nonneg b)
            · have hnev : v ≠ l.1 := fun h ↦ hla (Subtype.ext h.symm)
              have hnev' : v' ≠ l.1 := fun h ↦ hlb (Subtype.ext h.symm)
              have hcongr : (νx l).toOuterMeasure ((insert l.1) ⁻¹' {S | v ∈ S ∧ v' ∈ S}) =
                  (νx l).toOuterMeasure {S | v ∈ S ∧ v' ∈ S} := by
                refine pmf_toOuterMeasure_congr_support (νx l) fun S _ ↦ ?_
                simp [hnev, hnev']
              rw [hcongr]
              simp only [hla, hlb, ↓reduceIte, zero_add]
              by_cases hboth : v ∈ Vx l ∧ v' ∈ Vx l
              · simp only [hboth]
                exact mul_le_mul_of_nonneg_left (hνx_pair l v hboth.1 v' hboth.2 hne) (hp_nonneg l)
              · simp only [hboth, ↓reduceIte]
                have hdisj : Disjoint {S : Finset α | v ∈ S ∧ v' ∈ S} (νx l).support := by
                  rw [Set.disjoint_left]
                  intro S ⟨hvS, hv'S⟩ hSsupp
                  exact hboth ⟨(hνx_supp l S hSsupp).1 hvS, (hνx_supp l S hSsupp).1 hv'S⟩
                rw [pmf_toOuterMeasure_eq_zero_of_disjoint (νx l) hdisj, ENNReal.toReal_zero,
                  mul_zero]
        have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset Vfin)) fun l _ ↦ hterm_le l
        simp_rw [Finset.sum_add_distrib] at hsum_le
        have hs1 : ∑ l : Vfin, (if l = a then p a * (1 / (ρ : ℝ)) else 0) = p a * (1 / (ρ : ℝ)) :=
          by simp
        have hs2 : ∑ l : Vfin, (if l = b then p b * (1 / (ρ : ℝ)) else 0) = p b * (1 / (ρ : ℝ)) :=
          by simp
        have hs3 : ∑ l : Vfin, (if v ∈ Vx l ∧ v' ∈ Vx l then p l * (2 / (ρ : ℝ) ^ 2) else 0) =
            (2 / (ρ : ℝ) ^ 2) *
              ∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v ∈ Vx l ∧ v' ∈ Vx l), p l := by
          rw [← Finset.sum_filter, ← Finset.sum_mul, mul_comm]
        rw [hs1, hs2, hs3] at hsum_le
        have hpa := hp_eq a
        have hpb := hp_eq b
        change p a = (1 / (ρ : ℝ)) * ∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v ∉ Vx l), p l at hpa
        change p b = (1 / (ρ : ℝ)) * ∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v' ∉ Vx l), p l at hpb
        have hboth_le1 :
            ∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v ∈ Vx l ∧ v' ∈ Vx l), p l ≤
              ∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v ∈ Vx l), p l :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun l hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.1⟩)
            fun l _ _ ↦ hp_nonneg l
        have hboth_le2 :
            ∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v ∈ Vx l ∧ v' ∈ Vx l), p l ≤
              ∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v' ∈ Vx l), p l :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun l hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.2⟩)
            fun l _ _ ↦ hp_nonneg l
        have htot_a :
            (∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v ∈ Vx l), p l) +
              (∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v ∉ Vx l), p l) = 1 := by
          rw [Finset.sum_filter_add_sum_filter_not, hp_sum]
        have htot_b :
            (∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v' ∈ Vx l), p l) +
              (∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v' ∉ Vx l), p l) = 1 := by
          rw [Finset.sum_filter_add_sum_filter_not, hp_sum]
        have hfinal :
            p a * (1 / (ρ : ℝ)) + p b * (1 / (ρ : ℝ)) +
              (2 / (ρ : ℝ) ^ 2) *
                ∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v ∈ Vx l ∧ v' ∈ Vx l), p l ≤
            2 / (ρ : ℝ) ^ 2 := by
          rw [hpa, hpb]
          have hinv2 : (0 : ℝ) ≤ 1 / (ρ : ℝ) ^ 2 := by positivity
          have hrew :
              (1 / (ρ : ℝ) * ∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v ∉ Vx l), p l) *
                  (1 / (ρ : ℝ)) +
                (1 / (ρ : ℝ) * ∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v' ∉ Vx l), p l) *
                  (1 / (ρ : ℝ)) +
                2 / (ρ : ℝ) ^ 2 *
                  ∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v ∈ Vx l ∧ v' ∈ Vx l), p l =
              (1 / (ρ : ℝ) ^ 2) *
                ((∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v ∉ Vx l), p l) +
                  (∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v' ∉ Vx l), p l) +
                  2 * ∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v ∈ Vx l ∧ v' ∈ Vx l), p l) := by
            ring
          rw [hrew]
          have hsum_bound :
              (∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v ∉ Vx l), p l) +
                (∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v' ∉ Vx l), p l) +
                2 * ∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v ∈ Vx l ∧ v' ∈ Vx l), p l ≤ 2 := by
            linarith
          calc (1 / (ρ : ℝ) ^ 2) *
                ((∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v ∉ Vx l), p l) +
                  (∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v' ∉ Vx l), p l) +
                  2 * ∑ l ∈ Finset.univ.filter (fun l : Vfin ↦ v ∈ Vx l ∧ v' ∈ Vx l), p l)
              ≤ (1 / (ρ : ℝ) ^ 2) * 2 := mul_le_mul_of_nonneg_left hsum_bound hinv2
            _ = 2 / (ρ : ℝ) ^ 2 := by ring
        exact hsum_le.trans hfinal

/-- **Proposition (`prop:random-seq`, `main.tex:581-634`, Sequential Random Sampling in DBSes)**:
for any finite matroid `M`, positive integer `ρ`, and `ρ`-DBS `V' ⊆ M.E` of rank `k = M.rk V'`,
there exists a probability distribution `ν` (constructed sequentially via induction on `k`,
`prop:dbs-contraction`, and stationary distributions of row-stochastic matrices) over `k`-element
independent subsets `S ⊆ V'` satisfying:
- `(i)` for every `v ∈ V'`, `P[v ∈ S] = 1 / ρ`;
- `(ii)` for all distinct `v, v' ∈ V'`, `P[v ∈ S ∧ v' ∈ S] ≤ 2 * P[v ∈ S] * P[v' ∈ S] = 2 / ρ^2`.
-/
theorem exists_dbs_sequential_sampling (M : Matroid α) [M.Finite]
    {ρ : ℕ} (hρ : 0 < ρ) {V' : Set α} (hV' : IsDBS M ρ V') :
    ∃ ν : PMF (Finset α),
      (∀ S ∈ ν.support, (S : Set α) ⊆ V' ∧ M.Indep (S : Set α) ∧ S.card = M.rk V') ∧
      (∀ v ∈ V', (ν.toOuterMeasure {S | v ∈ S}).toReal = 1 / (ρ : ℝ)) ∧
      (∀ v ∈ V', ∀ v' ∈ V', v ≠ v' →
        (ν.toOuterMeasure {S | v ∈ S ∧ v' ∈ S}).toReal ≤
          2 * (ν.toOuterMeasure {S | v ∈ S}).toReal * (ν.toOuterMeasure {S | v' ∈ S}).toReal ∧
        2 * (ν.toOuterMeasure {S | v ∈ S}).toReal * (ν.toOuterMeasure {S | v' ∈ S}).toReal =
          2 / (ρ : ℝ) ^ 2) := by
  obtain ⟨ν, hsupp, hmarg, hpair⟩ :=
    exists_dbs_sequential_sampling_aux hρ (M.rk V') (hV'.rk_pos hρ) M hV' rfl
  refine ⟨ν, hsupp, hmarg, fun v hv v' hv' hne ↦ ?_⟩
  have hprod : 2 * (ν.toOuterMeasure {S | v ∈ S}).toReal *
      (ν.toOuterMeasure {S | v' ∈ S}).toReal = 2 / (ρ : ℝ) ^ 2 := by
    rw [hmarg v hv, hmarg v' hv']
    ring
  exact ⟨hprod ▸ hpair v hv v' hv' hne, hprod⟩

end SequentialSampling

section LaminarExample

/-- The three laminar subtrees of Figure 1 (`fig:laminar-matroid`, `main.tex:98-135`) on
`Fin (2 * ρ)`: block `0` is `{v_1, v_2}` (`0, 1`), block `1` is `{v_3, ..., v_{ρ+1}}`
(`2, ..., ρ`), and block `2` is `{v_{ρ+2}, ..., v_{2ρ}}` (`ρ + 1, ..., 2ρ - 1`). -/
def laminarBlock (ρ : ℕ) (i : Fin (2 * ρ)) : Fin 3 :=
  if i.1 < 2 then 0 else if i.1 < ρ + 1 then 1 else 2

/-- The laminar matroid of Figure 1 (`fig:laminar-matroid`, `main.tex:98-135`) on `Fin (2 * ρ)`:
a set `I` is independent iff `|I| ≤ 2` and `I` contains at most one element from each of the three
subtrees (`Set.InjOn (laminarBlock ρ) I`). -/
def laminarMatroid (ρ : ℕ) : Matroid (Fin (2 * ρ)) :=
  (IndepMatroid.ofFinite
    (E := (Set.univ : Set (Fin (2 * ρ))))
    Set.finite_univ
    (fun I ↦ I.ncard ≤ 2 ∧ Set.InjOn (laminarBlock ρ) I)
    ⟨by simp, Set.injOn_empty _⟩
    (fun I J ⟨hJcard, hJinj⟩ hIJ ↦
      ⟨(Set.ncard_le_ncard hIJ J.toFinite).trans hJcard, hJinj.mono hIJ⟩)
    (fun I J ⟨hIcard, hIinj⟩ ⟨hJcard, hJinj⟩ hlt ↦ by
      have hIfin : I.Finite := I.toFinite
      have hJfin : J.Finite := J.toFinite
      have hIlt2 : I.ncard < 2 := by omega
      by_cases hI0 : I.ncard = 0
      · have hIemp : I = ∅ := (Set.ncard_eq_zero hIfin).mp hI0
        subst hIemp
        simp only [Set.ncard_empty] at hlt
        obtain ⟨e, heJ⟩ := Set.nonempty_of_ncard_ne_zero (s := J) (by omega)
        exact ⟨e, heJ, Set.notMem_empty e, by simp, by simp [Set.injOn_singleton]⟩
      · have hI1 : I.ncard = 1 := by omega
        have hJ2 : J.ncard = 2 := by omega
        obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp hI1
        obtain ⟨y₁, y₂, hne, rfl⟩ := Set.ncard_eq_two.mp hJ2
        have hblk_ne : laminarBlock ρ y₁ ≠ laminarBlock ρ y₂ := fun h ↦
          hne (hJinj (Set.mem_insert y₁ {y₂}) (Set.mem_insert_of_mem y₁ rfl) h)
        by_cases h1 : laminarBlock ρ y₁ ≠ laminarBlock ρ x
        · have hy1x : y₁ ≠ x := fun h ↦ h1 (congrArg _ h)
          refine ⟨y₁, Set.mem_insert y₁ {y₂}, by simp [hy1x], ?_, ?_⟩
          · rw [Set.ncard_pair hy1x]
          · intro a ha b hb hab
            rcases Set.mem_insert_iff.mp ha with rfl | rfl <;>
              rcases Set.mem_insert_iff.mp hb with rfl | rfl
            · rfl
            · exact absurd hab h1
            · exact absurd hab.symm h1
            · rfl
        · push Not at h1
          have h2 : laminarBlock ρ y₂ ≠ laminarBlock ρ x := by rw [← h1]; exact hblk_ne.symm
          have hy2x : y₂ ≠ x := fun h ↦ h2 (congrArg _ h)
          refine ⟨y₂, Set.mem_insert_of_mem y₁ rfl, by simp [hy2x], ?_, ?_⟩
          · rw [Set.ncard_pair hy2x]
          · intro a ha b hb hab
            rcases Set.mem_insert_iff.mp ha with rfl | rfl <;>
              rcases Set.mem_insert_iff.mp hb with rfl | rfl
            · rfl
            · exact absurd hab h2
            · exact absurd hab.symm h2
            · rfl)
    (fun _ _ ↦ Set.subset_univ _)).matroid

/-- The ground set of `laminarMatroid ρ` is `Set.univ`. -/
@[simp]
theorem laminarMatroid_ground (ρ : ℕ) : (laminarMatroid ρ).E = Set.univ := by
  rfl

/-- Characterization of independent sets in `laminarMatroid ρ`. -/
theorem laminarMatroid_indep_iff (ρ : ℕ) {I : Set (Fin (2 * ρ))} :
    (laminarMatroid ρ).Indep I ↔ I.ncard ≤ 2 ∧ Set.InjOn (laminarBlock ρ) I := by
  exact IndepMatroid.matroid_indep_iff

/-- For every `ρ ≥ 2`, `laminarMatroid ρ` has rank `2`. -/
theorem laminarMatroid_rank {ρ : ℕ} (hρ : 2 ≤ ρ) : (laminarMatroid ρ).rank = 2 := by
  have hle : (laminarMatroid ρ).rank ≤ 2 := by
    obtain ⟨B, hB⟩ := (laminarMatroid ρ).exists_isBase
    rw [← hB.ncard_eq_rank]
    exact ((laminarMatroid_indep_iff ρ).mp hB.indep).1
  have hge : 2 ≤ (laminarMatroid ρ).rank := by
    let v0 : Fin (2 * ρ) := ⟨0, by omega⟩
    let v2 : Fin (2 * ρ) := ⟨2, by omega⟩
    have hne : v0 ≠ v2 := by intro h; have := congrArg Fin.val h; simp [v0, v2] at this
    have hblk : laminarBlock ρ v0 ≠ laminarBlock ρ v2 := by
      simp only [laminarBlock, v0, v2]
      have h2lt : 2 < ρ + 1 := by omega
      simp [h2lt]
    have hind : (laminarMatroid ρ).Indep ({v0, v2} : Set (Fin (2 * ρ))) := by
      rw [laminarMatroid_indep_iff]
      refine ⟨by rw [Set.ncard_pair hne], ?_⟩
      intro a ha b hb hab
      rcases Set.mem_insert_iff.mp ha with rfl | rfl <;>
        rcases Set.mem_insert_iff.mp hb with rfl | rfl
      · rfl
      · exact absurd hab hblk
      · exact absurd hab.symm hblk
      · rfl
    calc 2 = ({v0, v2} : Set (Fin (2 * ρ))).ncard := (Set.ncard_pair hne).symm
      _ = (laminarMatroid ρ).rk {v0, v2} := hind.rk_eq_ncard.symm
      _ ≤ (laminarMatroid ρ).rank := (laminarMatroid ρ).rk_le_rank _
  omega

/-- **Figure 1 Verification (`fig:laminar-matroid`, `main.tex:133`)**: for every `ρ ≥ 2`, the full
ground set `Set.univ` of `laminarMatroid ρ` is a `ρ`-DBS of rank `2`. -/
theorem laminarMatroid_isDBS {ρ : ℕ} (hρ : 2 ≤ ρ) :
    IsDBS (laminarMatroid ρ) ρ Set.univ := by
  rw [isDBS_iff]
  have hrk_univ : (laminarMatroid ρ).rk Set.univ = 2 := by
    rw [← laminarMatroid_ground ρ, Matroid.rk_ground, laminarMatroid_rank hρ]
  have hdens_univ : density (laminarMatroid ρ) Set.univ = (ρ : ℝ≥0∞) := by
    rw [density_eq_natCast_iff Set.finite_univ (by omega)]
    refine ⟨⟨⟨0, by omega⟩, Set.mem_univ _⟩, by omega, ?_⟩
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, hrk_univ]
    ring
  refine ⟨Set.Subset.refl _, hdens_univ, fun U _ ↦ ?_⟩
  rw [density_le_natCast_iff U.toFinite ρ]
  by_cases hU : U = ∅
  · subst hU; simp
  · obtain ⟨x, hxU⟩ := Set.nonempty_iff_ne_empty.mpr hU
    by_cases htwo : ∃ y ∈ U, laminarBlock ρ y ≠ laminarBlock ρ x
    · obtain ⟨y, hyU, hblk⟩ := htwo
      have hxy : y ≠ x := fun h ↦ hblk (congrArg _ h)
      have hind : (laminarMatroid ρ).Indep ({x, y} : Set (Fin (2 * ρ))) := by
        rw [laminarMatroid_indep_iff]
        refine ⟨by rw [Set.ncard_pair hxy.symm], ?_⟩
        intro a ha b hb hab
        rcases Set.mem_insert_iff.mp ha with rfl | rfl <;>
          rcases Set.mem_insert_iff.mp hb with rfl | rfl
        · rfl
        · exact absurd hab hblk.symm
        · exact absurd hab hblk
        · rfl
      have hrk2 : 2 ≤ (laminarMatroid ρ).rk U := by
        calc 2 = ({x, y} : Set (Fin (2 * ρ))).ncard := (Set.ncard_pair hxy.symm).symm
          _ = (laminarMatroid ρ).rk {x, y} := hind.rk_eq_ncard.symm
          _ ≤ (laminarMatroid ρ).rk U :=
              (laminarMatroid ρ).rk_mono (Set.pair_subset hxU hyU)
      calc U.ncard ≤ (Set.univ : Set (Fin (2 * ρ))).ncard :=
            Set.ncard_le_ncard (Set.subset_univ U) Set.finite_univ
        _ = 2 * ρ := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        _ = ρ * 2 := Nat.mul_comm 2 ρ
        _ ≤ ρ * (laminarMatroid ρ).rk U := Nat.mul_le_mul_left ρ hrk2
    · push Not at htwo
      have hind1 : (laminarMatroid ρ).Indep ({x} : Set (Fin (2 * ρ))) := by
        rw [laminarMatroid_indep_iff]
        exact ⟨by simp, Set.injOn_singleton _ _⟩
      have hrk1 : 1 ≤ (laminarMatroid ρ).rk U := by
        calc 1 = ({x} : Set (Fin (2 * ρ))).ncard := (Set.ncard_singleton x).symm
          _ = (laminarMatroid ρ).rk {x} := hind1.rk_eq_ncard.symm
          _ ≤ (laminarMatroid ρ).rk U :=
              (laminarMatroid ρ).rk_mono (Set.singleton_subset_iff.mpr hxU)
      have hUle : U.ncard ≤ ρ := by
        have hsub : U ⊆ {z : Fin (2 * ρ) | laminarBlock ρ z = laminarBlock ρ x} :=
          fun z hz ↦ htwo z hz
        have hle_fin : U.ncard ≤
            (Finset.univ.filter
              fun z : Fin (2 * ρ) ↦ laminarBlock ρ z = laminarBlock ρ x).card := by
          rw [← Set.ncard_coe_finset]
          refine Set.ncard_le_ncard (fun z hz ↦ ?_) (Finset.finite_toSet _)
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub hz⟩)
        refine hle_fin.trans ?_
        have hblk_card : ∀ b : Fin 3,
            (Finset.univ.filter fun z : Fin (2 * ρ) ↦ laminarBlock ρ z = b).card ≤ ρ := by
          intro b
          fin_cases b
          · have hsub0 : (Finset.univ.filter fun z : Fin (2 * ρ) ↦ laminarBlock ρ z = 0) ⊆
                Finset.univ.filter fun z : Fin (2 * ρ) ↦ z.1 < 2 := by
              intro z hz
              have h0 := (Finset.mem_filter.mp hz).2
              simp only [laminarBlock] at h0
              by_cases hlt : z.1 < 2
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
              · simp only [hlt, ↓reduceIte] at h0
                split_ifs at h0 <;> simp at h0
            have h2 : (Finset.univ.filter fun z : Fin (2 * ρ) ↦ z.1 < 2).card ≤ 2 := by
              have hinj : (Finset.univ.filter fun z : Fin (2 * ρ) ↦ z.1 < 2).card ≤
                  (Finset.range 2).card :=
                Finset.card_le_card_of_injOn Fin.val
                  (fun z hz ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hz).2)
                  (fun _ _ _ _ h ↦ Fin.ext h)
              simpa using hinj
            exact ((Finset.card_le_card hsub0).trans h2).trans hρ
          · have hsub1 : (Finset.univ.filter fun z : Fin (2 * ρ) ↦ laminarBlock ρ z = 1) ⊆
                Finset.univ.filter fun z : Fin (2 * ρ) ↦ 2 ≤ z.1 ∧ z.1 < ρ + 1 := by
              intro z hz
              have h1 := (Finset.mem_filter.mp hz).2
              simp only [laminarBlock] at h1
              by_cases hlt : z.1 < 2
              · simp [hlt] at h1
              · simp only [hlt, ↓reduceIte] at h1
                by_cases hlt2 : z.1 < ρ + 1
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hlt2⟩
                · simp [hlt2] at h1
            have hle1 : (Finset.univ.filter fun z : Fin (2 * ρ) ↦ 2 ≤ z.1 ∧ z.1 < ρ + 1).card ≤
                (Finset.Ico 2 (ρ + 1)).card :=
              Finset.card_le_card_of_injOn Fin.val
                (fun z hz ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hz).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
            simp only [Nat.card_Ico] at hle1
            exact ((Finset.card_le_card hsub1).trans hle1).trans (by omega)
          · have hsub2 : (Finset.univ.filter fun z : Fin (2 * ρ) ↦ laminarBlock ρ z = 2) ⊆
                Finset.univ.filter fun z : Fin (2 * ρ) ↦ ρ + 1 ≤ z.1 := by
              intro z hz
              have h2 := (Finset.mem_filter.mp hz).2
              simp only [laminarBlock] at h2
              by_cases hlt : z.1 < 2
              · simp [hlt] at h2
              · simp only [hlt, ↓reduceIte] at h2
                by_cases hlt2 : z.1 < ρ + 1
                · simp [hlt2] at h2
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            have hle2 : (Finset.univ.filter fun z : Fin (2 * ρ) ↦ ρ + 1 ≤ z.1).card ≤
                (Finset.Ico (ρ + 1) (2 * ρ)).card :=
              Finset.card_le_card_of_injOn Fin.val
                (fun z hz ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hz).2, z.2⟩)
                (fun _ _ _ _ h ↦ Fin.ext h)
            simp only [Nat.card_Ico] at hle2
            exact ((Finset.card_le_card hsub2).trans hle2).trans (by omega)
        exact hblk_card (laminarBlock ρ x)
      calc U.ncard ≤ ρ := hUle
        _ = ρ * 1 := (Nat.mul_one ρ).symm
        _ ≤ ρ * (laminarMatroid ρ).rk U := Nat.mul_le_mul_left ρ hrk1

/-- The contracted `4`-DBS sets `V'_i` from Appendix Table 1 (`tab:example`, `main.tex:640-653`),
0-indexed on `Fin 8` (corresponding to `v_1, ..., v_8`). -/
def appendixContractedSet (i : Fin 8) : Finset (Fin 8) :=
  if i.1 < 2 then {2, 3, 4, 5}
  else if i.1 < 5 then {0, 1, 5, 6}
  else {0, 2, 3, 4}

/-- Matrix `T` from Appendix equation (3) (`eq:matrix-example`, `main.tex:655-667`). -/
noncomputable def appendixTransitionMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  ![![1 / 4, 1 / 4, 0, 0, 0, 0, 1 / 4, 1 / 4],
    ![1 / 4, 1 / 4, 0, 0, 0, 0, 1 / 4, 1 / 4],
    ![0, 0, 1 / 4, 1 / 4, 1 / 4, 0, 0, 1 / 4],
    ![0, 0, 1 / 4, 1 / 4, 1 / 4, 0, 0, 1 / 4],
    ![0, 0, 1 / 4, 1 / 4, 1 / 4, 0, 0, 1 / 4],
    ![0, 1 / 4, 0, 0, 0, 1 / 4, 1 / 4, 1 / 4],
    ![0, 1 / 4, 0, 0, 0, 1 / 4, 1 / 4, 1 / 4],
    ![0, 1 / 4, 0, 0, 0, 1 / 4, 1 / 4, 1 / 4]]

/-- The stationary probability vector `p` from Appendix Table 1 (`tab:example`, `main.tex:643-650`).
-/
noncomputable def appendixStationaryDist : Fin 8 → ℝ :=
  ![1 / 12, 1 / 4, 0, 0, 0, 1 / 6, 1 / 4, 1 / 4]

/-- Appendix Matrix (3) agrees entrywise with the formula `T_{i,j} = 1/4` if `v_j ∉ V'_i` else `0`
(`main.tex:613-620`, `main.tex:655-667`). -/
theorem appendixTransitionMatrix_eq (i j : Fin 8) :
    appendixTransitionMatrix i j = if j ∉ appendixContractedSet i then (1 / 4 : ℝ) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [appendixTransitionMatrix, appendixContractedSet]

/-- Each set `V'_i` in Appendix Table 1 (`main.tex:636-653`) is a `4`-DBS of rank `1` in
`(laminarMatroid 4) ／ {i}`. -/
theorem appendixContractedSet_isDBS (i : Fin 8) :
    IsDBS ((laminarMatroid 4) ／ ({i} : Set (Fin 8))) 4 (appendixContractedSet i : Set (Fin 8)) ∧
      ((laminarMatroid 4) ／ ({i} : Set (Fin 8))).rk
        (appendixContractedSet i : Set (Fin 8)) = 1 := by
  have hi_not : i ∉ appendixContractedSet i := by
    fin_cases i <;> decide
  have hcard4 : (appendixContractedSet i).card = 4 := by
    fin_cases i <;> decide
  have hblk_ne : ∀ j ∈ appendixContractedSet i, laminarBlock 4 j ≠ laminarBlock 4 i := by
    intro j hj
    fin_cases i <;> fin_cases j <;> simp_all [appendixContractedSet, laminarBlock]
  have hi_ind : (laminarMatroid 4).Indep ({i} : Set (Fin 8)) := by
    rw [laminarMatroid_indep_iff]; exact ⟨by simp, Set.injOn_singleton _ _⟩
  have hsingle_ind : ∀ j ∈ appendixContractedSet i,
      ((laminarMatroid 4) ／ ({i} : Set (Fin 8))).Indep ({j} : Set (Fin 8)) := by
    intro j hj
    rw [hi_ind.contract_indep_iff]
    have hji : j ≠ i := fun h ↦ hi_not (h ▸ hj)
    refine ⟨Set.disjoint_singleton.mpr hji, ?_⟩
    rw [laminarMatroid_indep_iff]
    have hpair : ({j} : Set (Fin 8)) ∪ {i} = {j, i} := Set.singleton_union
    rw [hpair, Set.ncard_pair hji]
    have hne_ji : laminarBlock 4 j ≠ laminarBlock 4 i := hblk_ne j hj
    refine ⟨le_rfl, ?_⟩
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with ha' | ha' <;>
      rcases Set.mem_insert_iff.mp hb with hb' | hb'
    · rw [ha', hb']
    · rw [ha', hb'] at hab; exact absurd hab hne_ji
    · rw [ha', hb'] at hab; exact absurd hab.symm hne_ji
    · rw [ha', hb']
  have hrk_le1 : ∀ U : Set (Fin 8), ((laminarMatroid 4) ／ ({i} : Set (Fin 8))).rk U ≤ 1 := by
    intro U
    have hadd := (laminarMatroid 4).contract_rk_add_rk_eq ({i} : Set (Fin 8)) U
    have hle2 : (laminarMatroid 4).rk (U ∪ {i}) ≤ 2 := by
      calc (laminarMatroid 4).rk (U ∪ {i}) ≤ (laminarMatroid 4).rank :=
            (laminarMatroid 4).rk_le_rank _
        _ = 2 := laminarMatroid_rank (by omega)
    have hri1 : (laminarMatroid 4).rk {i} = 1 := by
      rw [hi_ind.rk_eq_ncard, Set.ncard_singleton]
    omega
  have hrk_V' :
      ((laminarMatroid 4) ／ ({i} : Set (Fin 8))).rk
        (appendixContractedSet i : Set (Fin 8)) = 1 := by
    obtain ⟨j, hj⟩ : (appendixContractedSet i).Nonempty := Finset.card_pos.mp (by omega)
    have hge1 : 1 ≤ ((laminarMatroid 4) ／ ({i} : Set (Fin 8))).rk
        (appendixContractedSet i : Set (Fin 8)) := by
      calc 1 = ({j} : Set (Fin 8)).ncard := (Set.ncard_singleton j).symm
        _ = ((laminarMatroid 4) ／ ({i} : Set (Fin 8))).rk {j} :=
            (hsingle_ind j hj).rk_eq_ncard.symm
        _ ≤ ((laminarMatroid 4) ／ ({i} : Set (Fin 8))).rk (appendixContractedSet i : Set (Fin 8)) :=
            ((laminarMatroid 4) ／ ({i} : Set (Fin 8))).rk_mono
              (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hj))
    exact le_antisymm (hrk_le1 _) hge1
  refine ⟨?_, hrk_V'⟩
  rw [isDBS_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [Matroid.contract_ground, laminarMatroid_ground]
    refine ⟨Set.mem_univ j, fun heq ↦ ?_⟩
    have hj' : j ∈ appendixContractedSet i := Finset.mem_coe.mp hj
    have heq' : j = i := Set.mem_singleton_iff.mp heq
    exact hi_not (heq' ▸ hj')
  · rw [density_eq_natCast_iff (Finset.finite_toSet _) (by omega)]
    refine ⟨Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega)), by omega, ?_⟩
    rw [Set.ncard_coe_finset, hcard4, hrk_V']
  · intro U hU
    rw [density_le_natCast_iff U.toFinite 4]
    by_cases hU0 : U = ∅
    · subst hU0; simp
    · obtain ⟨j, hjU⟩ := Set.nonempty_iff_ne_empty.mpr hU0
      have hjV' : j ∈ appendixContractedSet i := Finset.mem_coe.mp (hU hjU)
      have hge1 : 1 ≤ ((laminarMatroid 4) ／ ({i} : Set (Fin 8))).rk U := by
        calc 1 = ({j} : Set (Fin 8)).ncard := (Set.ncard_singleton j).symm
          _ = ((laminarMatroid 4) ／ ({i} : Set (Fin 8))).rk {j} :=
              (hsingle_ind j hjV').rk_eq_ncard.symm
          _ ≤ ((laminarMatroid 4) ／ ({i} : Set (Fin 8))).rk U :=
              ((laminarMatroid 4) ／ ({i} : Set (Fin 8))).rk_mono (Set.singleton_subset_iff.mpr hjU)
      have hUle4 : U.ncard ≤ 4 := by
        calc U.ncard ≤ (appendixContractedSet i : Set (Fin 8)).ncard :=
              Set.ncard_le_ncard hU (Finset.finite_toSet _)
          _ = 4 := by rw [Set.ncard_coe_finset, hcard4]
      omega

/-- Appendix Matrix (3) is row-stochastic (`main.tex:621`, `main.tex:655-667`). -/
theorem appendixTransitionMatrix_mem_rowStochastic :
    appendixTransitionMatrix ∈ Matrix.rowStochastic ℝ (Fin 8) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [appendixTransitionMatrix]
  · fin_cases i <;> simp [appendixTransitionMatrix, Fin.sum_univ_eight] <;> norm_num

/-- Appendix Table 1's vector `p = (1/12, 1/4, 0, 0, 0, 1/6, 1/4, 1/4)` is a stationary
probability distribution of Matrix (3) (`p ᵥ* T = p`, `main.tex:636-667`). -/
theorem appendixStationaryDist_spec :
    (∀ i, 0 ≤ appendixStationaryDist i) ∧
      ∑ i, appendixStationaryDist i = 1 ∧
      Matrix.vecMul appendixStationaryDist appendixTransitionMatrix = appendixStationaryDist := by
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> simp [appendixStationaryDist]
  · simp [appendixStationaryDist, Fin.sum_univ_eight]
    norm_num
  · ext j
    fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, appendixStationaryDist, appendixTransitionMatrix,
        Fin.sum_univ_eight] <;>
      norm_num

/-- Non-degenerate joint-hypothesis witness for Theorem 1 (`maxWeightIndep_union_contains_approx`):
on `M = laminarMatroid 2` (`Fin 4`, rank `2`), `ρ = 2`, and the 4-cycle coverage system
`cover i = {i, i + 1}` with unit weights (`μ = 2`), `V' = Finset.univ` is a maximum-weight
independent set of `2M` (`|V'| = 4`), every hypothesis of `maxWeightIndep_union_contains_approx`
holds simultaneously, and `V'` contains an independent set `S = {0, 2}` covering all `4` elements
(achieving ratio `1 ≥ 1 - (2 - 1) / 2 = 1 / 2` with `coverageVal = 4 > 0`). -/
theorem thm_ratio_union_nondegenerate_witness :
    let M : Matroid (Fin 4) := laminarMatroid 2
    let cover : Fin 4 → Finset (Fin 4) := fun i ↦ {i, i + 1}
    let w : Fin 4 → ℝ := fun _ ↦ 1
    (∀ u, 0 ≤ w u) ∧
      HasBoundedFrequency M.ground_finite.toFinset cover 2 ∧
      IsMaxWeightIndep (matroidUnionPow M 2) (weightedDegree cover w) Finset.univ ∧
      ∃ S ⊆ (Finset.univ : Finset (Fin 4)),
        IsApproxCoverageSol M cover w (1 - ((2 : ℝ) - 1) / (2 : ℝ)) S ∧
        0 < coverageVal cover w S := by
  intro M cover w
  have hw : ∀ u, 0 ≤ w u := fun _ ↦ zero_le_one
  have hfreq : HasBoundedFrequency M.ground_finite.toFinset cover 2 := by
    rw [hasBoundedFrequency_iff]
    intro u
    have hsub : (M.ground_finite.toFinset.filter fun v ↦ u ∈ cover v) ⊆ {u, u - 1} := by
      intro v hv
      have hmem : u ∈ ({v, v + 1} : Finset (Fin 4)) := (Finset.mem_filter.mp hv).2
      rcases Finset.mem_insert.mp hmem with rfl | hv1
      · exact Finset.mem_insert_self u _
      · have heq : u = v + 1 := Finset.mem_singleton.mp hv1
        have hv_eq : v = u - 1 := eq_sub_of_add_eq heq.symm
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hv_eq)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have huniv_ind : (matroidUnionPow M 2).Indep ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [matroidUnionPow_indep_iff]
    refine ⟨![{0, 2}, {1, 3}], fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [laminarMatroid_indep_iff]
        refine ⟨by rw [Set.ncard_pair (by decide)], ?_⟩
        intro a ha b hb hab
        rcases Set.mem_insert_iff.mp ha with rfl | rfl <;>
          rcases Set.mem_insert_iff.mp hb with rfl | rfl <;>
          simp_all [laminarBlock]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [laminarMatroid_indep_iff]
        refine ⟨by rw [Set.ncard_pair (by decide)], ?_⟩
        intro a ha b hb hab
        rcases Set.mem_insert_iff.mp ha with rfl | rfl <;>
          rcases Set.mem_insert_iff.mp hb with rfl | rfl <;>
          simp_all [laminarBlock]
    · ext x
      simp only [Finset.coe_univ, Set.mem_univ, Set.mem_iUnion, true_iff]
      fin_cases x
      · exact ⟨0, Set.mem_insert 0 _⟩
      · exact ⟨1, Set.mem_insert 1 _⟩
      · exact ⟨0, Set.mem_insert_of_mem 0 rfl⟩
      · exact ⟨1, Set.mem_insert_of_mem 1 rfl⟩
  have hV' : IsMaxWeightIndep (matroidUnionPow M 2) (weightedDegree cover w) Finset.univ := by
    rw [isMaxWeightIndep_iff]
    exact ⟨huniv_ind, fun I _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      fun v _ _ ↦ weightedDegree_nonneg cover hw v⟩
  refine ⟨hw, hfreq, hV', ?_⟩
  obtain ⟨S, hSsub, hSapprox⟩ :=
    maxWeightIndep_union_contains_approx M cover hw (by omega) hfreq hV'
  refine ⟨S, hSsub, hSapprox, ?_⟩
  have hO0 : M.Indep (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [laminarMatroid_indep_iff]
    exact ⟨by simp, by simp [Set.injOn_singleton]⟩
  have hSge := (isApproxCoverageSol_iff.mp hSapprox).2 {0} hO0
  have hcov0 : coverageVal cover w {0} = 2 := by
    rw [coverageVal_eq_sum]
    simp [cover, w]
  linarith

end LaminarExample

end Papers.arxiv_2308_06520

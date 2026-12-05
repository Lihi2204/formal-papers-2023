module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, "Local weighted topological
   pressure", arXiv:2307.08021, https://arxiv.org/abs/2307.08021, DOI:
   https://doi.org/10.1063/5.0195440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.CoverFactorInvariance
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.RomagnoliCoverEntropy
public import Papers.arxiv_2307_08021.LowerBoundPrep

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.BirkhoffSum.Basic

/-!
# Lower Bound of the Variational Principle for Local Weighted Topological Pressure

Formalization of the main lower-bound theorems of Section 3 of Fangzhou Cai, *Local weighted
topological pressure*, `arXiv:2307.08021` (J. Math. Phys. 2024), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_08021.exists_openCover_localWeightedPressure_ge`: lower bound for local
  weighted topological pressure on the topological support of an invariant measure (Theorem 3.3).
- `Papers.arxiv_2307_08021.exists_delta_openCoverMeasureEntropy_sub_lt_of_symmDiff_tds`,
  `Papers.arxiv_2307_08021.exists_openCover_localWeightedPressure_ge_and_romagnoliEntropy_close`:
  symmetric-difference continuity of open-cover measure entropy and strengthened open-cover
  approximation with open-cover entropy matching (Remark 3.4).
- `Papers.arxiv_2307_08021.measure_entropy_add_integral_le_weightedPressure`,
  `Papers.arxiv_2307_08021.iSup_measure_entropy_add_integral_le_weightedPressure`: lower bound
  half of the variational principle for weighted topological pressure (Corollary 3.5).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.08021`):
- Lines 343–428 (Theorem 3.3):
  `exists_openCover_localWeightedPressure_ge`.
- Lines 429–438 (Remark 3.4, citing Huang–Maass–Romagnoli–Ye Lemma 9):
  `exists_delta_openCoverMeasureEntropy_sub_lt_of_symmDiff_tds`,
  `exists_openCover_localWeightedPressure_ge_and_romagnoliEntropy_close`.
- Lines 440–452 (Corollary 3.5):
  `measure_entropy_add_integral_le_weightedPressure`,
  `iSup_measure_entropy_add_integral_le_weightedPressure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_08021

open Dynamics Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal symmDiff Topology

private lemma card_sub_fin_le (m : ℕ) (i : Fin (m + 1)) :
    Fintype.card {j : Fin (m + 1) // i ≤ j} ≤ m + 1 := by
  simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun j : Fin (m + 1) ↦ i ≤ j)

private lemma card_tail_word_le_prod {m : ℕ} (d : Fin (m + 1) → ℕ) (i : Fin (m + 1)) :
    Fintype.card ((j : {j : Fin (m + 1) // i ≤ j}) → Fin (d j.1 + 1)) ≤
      ∏ j : Fin (m + 1), (d j + 1) := by
  rw [Fintype.card_pi]; simp only [Fintype.card_fin]
  calc ∏ j : {j : Fin (m + 1) // i ≤ j}, (d j.1 + 1)
      = ∏ j ∈ Finset.univ.filter (i ≤ ·), (d j + 1) :=
        (Finset.prod_subtype (Finset.univ.filter (i ≤ ·))
          (fun _ ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
          (fun j ↦ d j + 1)).symm
    _ ≤ ∏ j ∈ Finset.univ, (d j + 1) :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
          fun j _ _ ↦ Nat.le_add_left 1 (d j)

private lemma tailPartitionJoin_padPartition {m : ℕ} {X : Fin (m + 1) → Type*}
    (τ : ∀ i, X 0 → X i) {d : Fin (m + 1) → ℕ} {α : ∀ i, Fin (d i) → Set (X i)}
    (hα_disj : ∀ i, Pairwise (Disjoint on α i)) (hα_cov : ∀ i, (⋃ r, α i r) = Set.univ)
    (i : Fin (m + 1)) :
    tailPartitionJoin τ (fun j ↦ padPartition (α j))
      (fun j ↦ padPartition_pairwiseDisjoint (hα_disj j))
      (fun j ↦ padPartition_iUnion (hα_cov j)) i =
    tailPartitionJoin τ α hα_disj hα_cov i := by
  rw [tailPartitionJoin_def, tailPartitionJoin_def]
  congr 1; ext j
  rw [towerPullbackPartition_def, towerPullbackPartition_def, indexedMeasurePartition_def,
    indexedMeasurePartition_def, indexedFinpartition_padPartition]

/-! ### Theorem 3.3: Local Weighted Pressure Lower Bound -/

private lemma card_atoms_intersecting_local_atom_le {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i}
    (hTower : IsFactorTower T τ) {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    {d : Fin (m + 1) → ℕ} (U : ∀ i, Fin (d i + 1) → Set (X i))
    (hU_disj : ∀ i, Pairwise (Disjoint on fun r : Fin (d i) ↦ U i r.succ))
    {l : ℕ} {E B₁ : Set (X 0)}
    (hE : E ∈ weightedCoverJoin (T 0) τ a (fun i ↦ Set.range (U i)) l)
    {y₀ : X 0} (hy₀ : y₀ ∈ E ∩ B₁)
    {M : ℕ} (hM : ∀ i, d i ≤ M) {δ ε' : ℝ} (hε' : 0 < ε')
    (hδM : 2 * δ * Real.log ((M : ℝ) + 1) ≤ ε')
    {badCard : Fin (m + 1) → ℕ}
    (hbad_eq : ∀ i, badCard i =
      ((Finset.univ : Finset (Fin (weightedHorizon a i l))).filter
        (fun s ↦ @ite _ ((T i)^[s.1] (τ i y₀) ∈ U i 0)
          (Classical.propDecidable _) true false)).card)
    (hy₀_bad : ∀ i : Fin (m + 1), (badCard i : ℝ) ≤ 2 * δ * (weightedHorizon a i l : ℝ))
    {S_atoms : Finset (Set (X 0))}
    (hS_sub : ∀ C ∈ S_atoms, C ∈ (Finpartition.weightedDynJoin (T 0) a
      (towerPullbackPartition τ (fun i ↦ inducedCoverPartition (U i))
        (fun i ↦ inducedCoverPartition_pairwiseDisjoint (hU_disj i))
        (fun i ↦ inducedCoverPartition_iUnion (U i))) l).parts ∧ (C ∩ E ∩ B₁).Nonempty) :
    (S_atoms.card : ℝ) ≤
      Real.exp ((l : ℝ) * ε' * (∑ i : Fin (m + 1), weightPrefixSum a i) +
        ((m + 1 : ℕ) : ℝ) * ε') := by
  classical
  let B : ∀ i, Fin (d i + 1) → Set (X i) := fun i ↦ inducedCoverPartition (U i)
  let P_B : Fin (m + 1) → Finpartition (Set.univ : Set (X 0)) :=
    towerPullbackPartition τ B (fun i ↦ inducedCoverPartition_pairwiseDisjoint (hU_disj i))
      (fun i ↦ inducedCoverPartition_iUnion (U i))
  let W_l := Finpartition.weightedDynJoin (T 0) a P_B l
  obtain ⟨V, hV, rfl⟩ := mem_weightedCoverJoin_iff.mp hE
  have hr_ex : ∀ (i : Fin (m + 1)) (s : Fin (weightedHorizon a i l)),
      ∃ r : Fin (d i + 1),
        (⋂ j : Fin (m + 1), V j) ⊆ (T 0)^[s.1] ⁻¹' (τ i ⁻¹' U i r) := fun i s ↦ by
    have hVi := hV i
    rcases Nat.eq_zero_or_pos (weightedHorizon a i l) with hH0 | hHpos
    · exact absurd s.2 (by omega)
    · obtain ⟨h, hH⟩ := Nat.exists_eq_succ_of_ne_zero hHpos.ne'
      rw [hH, mem_dynSetCover_succ_iff] at hVi
      obtain ⟨A_seq, hA_seq, hVi_eq⟩ := hVi
      let s' : Fin (h + 1) := ⟨s.1, by omega⟩
      obtain ⟨W_s, hW_s, hA_eq⟩ := hA_seq s'
      obtain ⟨r, hr_eq⟩ := hW_s
      refine ⟨r, (Set.iInter_subset V i).trans ?_⟩
      dsimp only at hA_eq
      rw [hVi_eq, hr_eq, hA_eq]
      exact Set.iInter_subset (fun k : Fin (h + 1) ↦ (T 0)^[k.1] ⁻¹' A_seq k) s'
  choose r_E hr_E using hr_ex
  let BadIdx : ∀ i : Fin (m + 1), Finset (Fin (weightedHorizon a i l)) :=
    fun i ↦ Finset.univ.filter fun s ↦ (T i)^[s.1] (τ i y₀) ∈ U i 0
  let Code := ∀ (i : Fin (m + 1)) (_ : BadIdx i), Fin (d i + 1)
  have hB_disj : ∀ i, Pairwise (Disjoint on B i) :=
    fun i ↦ inducedCoverPartition_pairwiseDisjoint (hU_disj i)
  have hcell_ex : ∀ (i : Fin (m + 1)) (w : X i), ∃ q : Fin (d i + 1), w ∈ B i q := fun i w ↦ by
    have hmem : w ∈ ⋃ q, B i q := by rw [inducedCoverPartition_iUnion (U i)]; trivial
    exact Set.mem_iUnion.mp hmem
  choose cellOf hcellOf using hcell_ex
  let encode : Set (X 0) → Code := fun C i b ↦
    if h : (C ∩ (⋂ j : Fin (m + 1), V j) ∩ B₁).Nonempty then
      cellOf i ((T i)^[b.1.1] (τ i h.some))
    else 0
  have hinj : Set.InjOn encode (S_atoms : Set (Set (X 0))) := by
    intro C₁ hC₁ C₂ hC₂ henc
    obtain ⟨hC₁_part, hne₁⟩ := hS_sub C₁ (Finset.mem_coe.mp hC₁)
    obtain ⟨hC₂_part, hne₂⟩ := hS_sub C₂ (Finset.mem_coe.mp hC₂)
    let z₁ : X 0 := hne₁.some
    let z₂ : X 0 := hne₂.some
    have hz₁_mem := hne₁.some_mem
    have hz₂_mem := hne₂.some_mem
    have hsame_B : ∀ (i : Fin (m + 1)) (s : Fin (weightedHorizon a i l)) (q : Fin (d i + 1)),
        (T i)^[s.1] (τ i z₁) ∈ B i q ↔ (T i)^[s.1] (τ i z₂) ∈ B i q := by
      intro i s q
      by_cases hs : s ∈ BadIdx i
      · have heq_q := congrFun (congrFun henc i) ⟨s, hs⟩
        have henc₁ : encode C₁ i ⟨s, hs⟩ = cellOf i ((T i)^[s.1] (τ i z₁)) := by
          simp [encode, hne₁, z₁]
        have henc₂ : encode C₂ i ⟨s, hs⟩ = cellOf i ((T i)^[s.1] (τ i z₂)) := by
          simp [encode, hne₂, z₂]
        rw [henc₁, henc₂] at heq_q
        have hq₁ := hcellOf i ((T i)^[s.1] (τ i z₁))
        have hq₂ := hcellOf i ((T i)^[s.1] (τ i z₂))
        rw [heq_q] at hq₁
        exact ⟨fun hq ↦ (by_contra fun hne ↦ Set.disjoint_left.mp (hB_disj i hne) hq hq₁ :
            q = cellOf i ((T i)^[s.1] (τ i z₂))) ▸ hq₂,
          fun hq ↦ (by_contra fun hne ↦ Set.disjoint_left.mp (hB_disj i hne) hq hq₂ :
            q = cellOf i ((T i)^[s.1] (τ i z₂))) ▸ hq₁⟩
      · have hy₀_notU₀ : (T i)^[s.1] (τ i y₀) ∉ U i 0 := by
          simpa only [BadIdx, Finset.mem_filter, Finset.mem_univ, true_and] using hs
        have hmem_r : ∀ z, z ∈ ⋂ j : Fin (m + 1), V j → (T i)^[s.1] (τ i z) ∈ U i (r_E i s) := by
          intro z hz
          have h1 : (T 0)^[s.1] z ∈ τ i ⁻¹' U i (r_E i s) := hr_E i s hz
          simp only [Set.mem_preimage] at h1
          rwa [← ((hTower.semiconj_tau i).iterate_right s.1 z)]
        have hr_ne0 : r_E i s ≠ 0 := fun h0 ↦ hy₀_notU₀ (h0 ▸ hmem_r y₀ hy₀.1)
        obtain ⟨u, hu⟩ : ∃ u : Fin (d i), r_E i s = u.succ := by
          rcases Fin.eq_zero_or_eq_succ (r_E i s) with h0 | ⟨u, hu⟩
          · exact absurd h0 hr_ne0
          · exact ⟨u, hu⟩
        have hz₁_in : (T i)^[s.1] (τ i z₁) ∈ U i u.succ := hu ▸ hmem_r z₁ hz₁_mem.1.2
        have hz₂_in : (T i)^[s.1] (τ i z₂) ∈ U i u.succ := hu ▸ hmem_r z₂ hz₂_mem.1.2
        have honly_u : ∀ (z : X 0), (T i)^[s.1] (τ i z) ∈ U i u.succ →
            ∀ q : Fin (d i + 1), (T i)^[s.1] (τ i z) ∈ B i q ↔ q = u.succ := by
          intro z hz q
          refine Fin.cases ?_ (fun v ↦ ?_) q
          · simp only [B, inducedCoverPartition_zero, Set.mem_compl_iff, Set.mem_iUnion]
            exact ⟨fun hnot ↦ False.elim (hnot ⟨u, hz⟩), fun h ↦ absurd h.symm (Fin.succ_ne_zero u)⟩
          · simp only [B, inducedCoverPartition_succ, Fin.succ_inj]
            exact ⟨fun hzv ↦ by_contra fun hvu ↦ Set.disjoint_left.mp (hU_disj i hvu) hzv hz,
              fun hq ↦ hq ▸ hz⟩
        rw [honly_u z₁ hz₁_in q, honly_u z₂ hz₂_in q]
    have hz₁_in_C₂ : z₁ ∈ C₂ := by
      refine (mem_finsetInf_iff_of_forall_mem_parts (fun i _ D hD ↦ ?_) hC₂_part).mpr hz₂_mem.1.1
      refine mem_dynamicalRefinement_iff_of_forall_mem_parts (fun s hs A hA ↦ ?_) hD
      rw [towerPullbackPartition_def, indexedMeasurePartition_def,
        Finpartition.mem_parts_preimage_iff] at hA
      obtain ⟨_, A₀, hA₀, rfl⟩ := hA
      obtain ⟨_, q, rfl⟩ := mem_parts_indexedFinpartition_iff.mp hA₀
      simp only [Set.mem_preimage]
      rw [(hTower.semiconj_tau i).iterate_right s z₁, (hTower.semiconj_tau i).iterate_right s z₂]
      exact hsame_B i ⟨s, by rwa [weightedHorizon_apply]⟩ q
    exact by_contra fun hC_ne ↦
      Set.disjoint_left.mp (W_l.disjoint hC₁_part hC₂_part hC_ne) hz₁_mem.1.1 hz₁_in_C₂
  have hcard_le : S_atoms.card ≤ Fintype.card Code :=
    Finset.card_le_card_of_injOn encode (fun _ _ ↦ Finset.mem_univ _) hinj
  have hcode_card : (Fintype.card Code : ℝ) =
      ∏ i : Fin (m + 1), ((d i + 1 : ℕ) : ℝ) ^ (BadIdx i).card := by
    simp only [Code, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hBadIdx_le : ∀ i : Fin (m + 1),
      ((BadIdx i).card : ℝ) ≤ 2 * δ * (weightedHorizon a i l : ℝ) := fun i ↦ by
    have heq : (BadIdx i).card = badCard i := by
      rw [hbad_eq i]; congr 1; ext s; simp [BadIdx]
    exact heq ▸ hy₀_bad i
  have hprod_le : ∏ i : Fin (m + 1), ((d i + 1 : ℕ) : ℝ) ^ (BadIdx i).card ≤
      Real.exp ((l : ℝ) * ε' * (∑ i : Fin (m + 1), weightPrefixSum a i) +
        ((m + 1 : ℕ) : ℝ) * ε') := by
    have hterm : ∀ i : Fin (m + 1),
        ((d i + 1 : ℕ) : ℝ) ^ (BadIdx i).card ≤
          Real.exp ((l : ℝ) * ε' * weightPrefixSum a i + ε') := fun i ↦ by
      have hbase_pos : 0 < ((M : ℝ) + 1) := by positivity
      have hpow1 : ((d i + 1 : ℕ) : ℝ) ^ (BadIdx i).card ≤ ((M : ℝ) + 1) ^ (BadIdx i).card :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.succ_le_succ (hM i)) _
      have hpow2 : ((M : ℝ) + 1) ^ (BadIdx i).card =
          Real.exp (((BadIdx i).card : ℝ) * Real.log ((M : ℝ) + 1)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]
      have hceil_le : (weightedHorizon a i l : ℝ) ≤ weightPrefixSum a i * (l : ℝ) + 1 := by
        rw [weightedHorizon_def]
        exact (Nat.ceil_lt_add_one
          (mul_nonneg (ha.weightPrefixSum_pos i).le (Nat.cast_nonneg l))).le
      have hlog_nonneg : 0 ≤ Real.log ((M : ℝ) + 1) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])
      have hexp_i : ((BadIdx i).card : ℝ) * Real.log ((M : ℝ) + 1) ≤
          (l : ℝ) * ε' * weightPrefixSum a i + ε' := by
        have h1 := hBadIdx_le i
        have h2 := mul_le_mul_of_nonneg_right h1 hlog_nonneg
        have h3 := mul_le_mul_of_nonneg_right hδM (Nat.cast_nonneg (weightedHorizon a i l))
        have h4 := mul_le_mul_of_nonneg_left hceil_le hε'.le
        nlinarith
      exact hpow1.trans (hpow2.trans_le (Real.exp_le_exp.mpr hexp_i))
    have hprod_aux : ∀ s : Finset (Fin (m + 1)),
        ∏ i ∈ s, (((d i + 1 : ℕ) : ℝ) ^ (BadIdx i).card) ≤
          ∏ i ∈ s, Real.exp ((l : ℝ) * ε' * weightPrefixSum a i + ε') := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a' s' ha' ih =>
        rw [Finset.prod_insert ha', Finset.prod_insert ha']
        exact mul_le_mul (hterm a') ih
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _)
          (Real.exp_pos _).le
    refine (hprod_aux Finset.univ).trans_eq ?_
    rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ((Nat.cast_le.mpr hcard_le).trans_eq hcode_card).trans hprod_le

private lemma exists_nat_measureReal_gt {Ω : Type*} [MeasurableSpace Ω]
    (θ : Measure Ω) [IsProbabilityMeasure θ] {E : ℕ → Set Ω}
    (hE_meas : ∀ n, MeasurableSet (E n)) (hE_mono : Monotone E)
    (hE_ae : ∀ᵐ x ∂θ, x ∈ ⋃ n : ℕ, E n) {c : ℝ} (hc : c < 1) :
    ∃ N : ℕ, 1 ≤ N ∧ c < θ.real (E N) := by
  have huniv : θ (⋃ n : ℕ, E n) = 1 := by
    have h0 : θ (⋃ n : ℕ, E n)ᶜ = 0 := ae_iff.mp hE_ae
    have hsum := measure_add_measure_compl (MeasurableSet.iUnion hE_meas) (μ := θ)
    rw [h0, add_zero, measure_univ] at hsum; exact hsum
  have htend : Tendsto (fun n : ℕ ↦ θ.real (E n)) atTop (𝓝 1) := by
    have ht1 := tendsto_measure_iUnion_atTop (μ := θ) hE_mono
    rw [huniv] at ht1
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually (Ioi_mem_nhds hc))
  exact ⟨N₀ + 1, Nat.le_add_left 1 N₀,
    lt_of_lt_of_le (hN₀ N₀ le_rfl) (measureReal_mono (hE_mono (Nat.le_succ N₀)))⟩

private lemma ergodic_localWeightedPressure_ge {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) (f : C(X 0, ℝ))
    (θ : Measure (X 0)) [IsProbabilityMeasure θ] (hθ_erg : Ergodic (T 0) θ)
    {d : Fin (m + 1) → ℕ} (U : ∀ i, Fin (d i + 1) → Set (X i))
    (hU_open : ∀ i r, IsOpen (U i r))
    (hU_disj : ∀ i, Pairwise (Disjoint on fun r : Fin (d i) ↦ U i r.succ))
    {δ ε' : ℝ} (hδ : 0 < δ) (hε' : 0 < ε')
    {M : ℕ} (hM : ∀ i, d i ≤ M) (hδM : 2 * δ * Real.log ((M : ℝ) + 1) ≤ ε')
    (hθ_U0 : ∀ i, θ (τ i ⁻¹' U i 0) < ENNReal.ofReal δ) :
    let B_part : Fin (m + 1) → Finpartition (Set.univ : Set (X 0)) :=
      towerPullbackPartition τ (fun i ↦ inducedCoverPartition (U i))
        (fun i ↦ inducedCoverPartition_pairwiseDisjoint (hU_disj i))
        (fun i ↦ inducedCoverPartition_iUnion (U i))
    ((∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T 0) θ
        (Finpartition.tailJoin B_part i) -
      (∑ i : Fin (m + 1), weightPrefixSum a i) * ε' - 2 * ε' +
      ∫ x, f x ∂θ : ℝ) : EReal) ≤
      localWeightedPressure (T 0) τ a (fun i ↦ Set.range (U i)) θ.support f := by
  classical
  intro B_part
  let β : ∀ i, Fin (d i + 1) → Set (X i) := fun i ↦ inducedCoverPartition (U i)
  have hβ_meas : ∀ i q, MeasurableSet (β i q) :=
    fun i q ↦ inducedCoverPartition_measurableSet (hU_open i) q
  have hB_meas : ∀ i, ∀ A ∈ (B_part i).parts, MeasurableSet A := fun i _ hA ↦
    measurableSet_of_mem_towerPullbackPartition (fun j ↦ (hTower.continuous_tau j).measurable)
      hβ_meas (fun j ↦ inducedCoverPartition_pairwiseDisjoint (hU_disj j))
      (fun j ↦ inducedCoverPartition_iUnion (U j)) i hA
  have hsupp_meas : MeasurableSet θ.support := (Measure.isClosed_support (μ := θ)).measurableSet
  -- Step 2a: Birkhoff frequency bound for `U i 0` on `B₁ ⊆ θ.support` with `θ.real B₁ > 5 / 6`
  let E1 : ℕ → Set (X 0) := fun K ↦
    θ.support ∩ {y : X 0 | ∀ (i : Fin (m + 1)) (l : ℕ), K ≤ l →
      (((Finset.range (weightedHorizon a i l)).filter
        (fun s ↦ (T i)^[s] (τ i y) ∈ U i 0)).card : ℝ) ≤
        2 * δ * (weightedHorizon a i l : ℝ)}
  have hE1_meas : ∀ K, MeasurableSet (E1 K) := fun K ↦ by
    have heq : {y : X 0 | ∀ (i : Fin (m + 1)) (l : ℕ), K ≤ l →
        (((Finset.range (weightedHorizon a i l)).filter
          (fun s ↦ (T i)^[s] (τ i y) ∈ U i 0)).card : ℝ) ≤
          2 * δ * (weightedHorizon a i l : ℝ)} =
        ⋂ (i : Fin (m + 1)) (l : ℕ) (_ : K ≤ l),
          {y : X 0 | (((Finset.range (weightedHorizon a i l)).filter
            (fun s ↦ (T i)^[s] (τ i y) ∈ U i 0)).card : ℝ) ≤
              2 * δ * (weightedHorizon a i l : ℝ)} := by ext y; simp
    rw [show E1 K = θ.support ∩ _ from rfl, heq]
    refine hsupp_meas.inter (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_le ?_ measurable_const)
    have hcard_eq : (fun y : X 0 ↦ (((Finset.range (weightedHorizon a i l)).filter
        (fun s ↦ (T i)^[s] (τ i y) ∈ U i 0)).card : ℝ)) =
        fun y ↦ ∑ s ∈ Finset.range (weightedHorizon a i l),
          (τ i ⁻¹' U i 0).indicator (1 : X 0 → ℝ) ((T 0)^[s] y) := by
      ext y
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hsem := (hTower.semiconj_tau i).iterate_right s y
      change ((if (T i)^[s] (τ i y) ∈ U i 0 then (1 : ℕ) else 0 : ℕ) : ℝ) =
        (τ i ⁻¹' U i 0).indicator (1 : X 0 → ℝ) ((T 0)^[s] y)
      rw [← hsem]
      by_cases hs : τ i ((T 0)^[s] y) ∈ U i 0
      · simp [hs]
      · simp [hs]
    rw [hcard_eq]
    exact Finset.measurable_sum _ fun s _ ↦
      (measurable_one.indicator ((hTower.continuous_tau i).measurable
        (hU_open i 0).measurableSet)).comp ((hTower.continuous_map 0).iterate s).measurable
  have hE1_mono : Monotone E1 := fun _ _ hK _ hy ↦ ⟨hy.1, fun i l hl ↦ hy.2 i l (hK.trans hl)⟩
  have hE1_ae : ∀ᵐ y ∂θ, y ∈ ⋃ K : ℕ, E1 K := by
    have hall_i := ae_all_iff.mpr fun i : Fin (m + 1) ↦
      hθ_erg.ae_tendsto_birkhoffAverage_indicator_prob
        ((hTower.continuous_tau i).measurable (hU_open i 0).measurableSet)
    have hsupp_ae : ∀ᵐ y ∂θ, y ∈ θ.support := by
      rw [ae_iff]; exact Measure.measure_compl_support (μ := θ)
    filter_upwards [hall_i, hsupp_ae] with y hy_tend hy_supp
    have hex_i : ∀ i : Fin (m + 1), ∃ K_i : ℕ, ∀ l ≥ K_i,
        (((Finset.range (weightedHorizon a i l)).filter
          (fun s ↦ (T i)^[s] (τ i y) ∈ U i 0)).card : ℝ) ≤
          2 * δ * (weightedHorizon a i l : ℝ) := fun i ↦ by
      have hreal_lt : θ.real (τ i ⁻¹' U i 0) < 2 * δ := by
        have hlt : θ.real (τ i ⁻¹' U i 0) < δ := ENNReal.toReal_lt_of_lt_ofReal (hθ_U0 i)
        linarith
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hy_tend i).eventually (Iio_mem_nhds hreal_lt))
      have hwi_pos := ha.weightPrefixSum_pos i
      obtain ⟨K_i, hKi⟩ := exists_nat_gt ((N₀ : ℝ) / weightPrefixSum a i)
      refine ⟨K_i, fun l hl ↦ ?_⟩
      have hH_ge : N₀ ≤ weightedHorizon a i l := by
        rw [weightedHorizon_def]
        have h1 : (N₀ : ℝ) ≤ weightPrefixSum a i * (K_i : ℝ) :=
          ((div_lt_iff₀' hwi_pos).mp hKi).le
        have h2 : weightPrefixSum a i * (K_i : ℝ) ≤ weightPrefixSum a i * (l : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) hwi_pos.le
        exact Nat.cast_le.mp ((h1.trans h2).trans (Nat.le_ceil _))
      have havg_lt := hN₀ (weightedHorizon a i l) hH_ge
      have hsum_eq : birkhoffSum (T 0) ((τ i ⁻¹' U i 0).indicator (1 : X 0 → ℝ))
          (weightedHorizon a i l) y =
          (((Finset.range (weightedHorizon a i l)).filter
            (fun s ↦ (T i)^[s] (τ i y) ∈ U i 0)).card : ℝ) := by
        dsimp only [birkhoffSum]
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hsem := (hTower.semiconj_tau i).iterate_right s y
        change (τ i ⁻¹' U i 0).indicator (1 : X 0 → ℝ) ((T 0)^[s] y) =
          ((if (T i)^[s] (τ i y) ∈ U i 0 then (1 : ℕ) else 0 : ℕ) : ℝ)
        rw [← hsem]
        by_cases hs : τ i ((T 0)^[s] y) ∈ U i 0
        · simp [hs]
        · simp [hs]
      rcases eq_or_ne (weightedHorizon a i l) 0 with hH0 | hH_ne
      · simp [hH0]
      · have hH_pos : (0 : ℝ) < weightedHorizon a i l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH_ne)
        have hmul := mul_le_mul_of_nonneg_left havg_lt.le hH_pos.le
        rw [mul_birkhoffAverage_eq_birkhoffSum (T 0) _ hH_pos.ne' y, hsum_eq, mul_comm] at hmul
        exact hmul
    choose K_i hK_i using hex_i
    exact Set.mem_iUnion.mpr ⟨Finset.univ.sup K_i, hy_supp,
      fun i l hl ↦ hK_i i l ((Finset.le_sup (Finset.mem_univ i)).trans hl)⟩
  obtain ⟨N₁, hN₁_pos, hB₁_gt⟩ :=
    exists_nat_measureReal_gt θ hE1_meas hE1_mono hE1_ae (by norm_num : (5 / 6 : ℝ) < 1)
  let B₁ : Set (X 0) := E1 N₁
  -- Step 2b: Weighted Shannon–McMillan–Breiman atom bound on `B₂ ⊆ θ.support`
  let H_θ : ℝ := ∑ i : Fin (m + 1),
    a i * dynamicalPartitionEntropy (T 0) θ (Finpartition.tailJoin B_part i)
  let E2 : ℕ → Set (X 0) := fun K ↦
    θ.support ∩ {y : X 0 | ∀ l : ℕ, K ≤ l →
      (l : ℝ) * (H_θ - ε') ≤ infoFun θ (Finpartition.weightedDynJoin (T 0) a B_part l) y}
  have hE2_meas : ∀ K, MeasurableSet (E2 K) := fun K ↦ by
    have heq : {y : X 0 | ∀ l : ℕ, K ≤ l →
        (l : ℝ) * (H_θ - ε') ≤ infoFun θ (Finpartition.weightedDynJoin (T 0) a B_part l) y} =
        ⋂ (l : ℕ) (_ : K ≤ l),
          {y : X 0 | (l : ℝ) * (H_θ - ε') ≤
            infoFun θ (Finpartition.weightedDynJoin (T 0) a B_part l) y} := by ext y; simp
    rw [show E2 K = θ.support ∩ _ from rfl, heq]
    refine hsupp_meas.inter (MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le measurable_const (Finset.measurable_sum _ fun C hC ↦
        measurable_const.indicator (Finpartition.measurableSet_of_mem_weightedDynJoin
          (hTower.continuous_map 0).measurable a hB_meas l hC)))
  have hE2_mono : Monotone E2 := fun _ _ hK _ hy ↦ ⟨hy.1, fun l hl ↦ hy.2 l (hK.trans hl)⟩
  have hE2_ae : ∀ᵐ y ∂θ, y ∈ ⋃ K : ℕ, E2 K := by
    have hsmb := ergodic_ae_tendsto_infoFun_weightedDynJoin hθ_erg ha hB_meas
    have hsupp_ae : ∀ᵐ y ∂θ, y ∈ θ.support := by
      rw [ae_iff]; exact Measure.measure_compl_support (μ := θ)
    filter_upwards [hsmb, hsupp_ae] with y hy_tend hy_supp
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      (hy_tend.eventually (Ioi_mem_nhds (sub_lt_self H_θ hε')))
    refine Set.mem_iUnion.mpr ⟨K₀ + 1, hy_supp, fun l hl ↦ ?_⟩
    have hlt : H_θ - ε' ≤
        infoFun θ (Finpartition.weightedDynJoin (T 0) a B_part l) y / (l : ℝ) := by
      simpa only [one_div, inv_mul_eq_div] using (hK₀ l (Nat.le_of_succ_le hl)).le
    exact (le_div_iff₀' (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos K₀) hl))).mp hlt
  obtain ⟨N₂, hN₂_pos, hB₂_gt⟩ :=
    exists_nat_measureReal_gt θ hE2_meas hE2_mono hE2_ae (by norm_num : (5 / 6 : ℝ) < 1)
  let B₂ : Set (X 0) := E2 N₂
  -- Step 2c: Birkhoff ergodic average bound for `f` on `B₃ ⊆ θ.support`
  let E3 : ℕ → Set (X 0) := fun K ↦
    θ.support ∩ {y : X 0 | ∀ l : ℕ, K ≤ l →
      (l : ℝ) * (∫ x, f x ∂θ - ε') ≤
        (1 / a 0) * birkhoffSum (T 0) f ⌈a 0 * (l : ℝ)⌉₊ y}
  have hE3_meas : ∀ K, MeasurableSet (E3 K) := fun K ↦ by
    have hsum_meas : ∀ n : ℕ, Measurable (birkhoffSum (T 0) f n) := fun n ↦ by
      induction n with
      | zero => rw [birkhoffSum_zero]; exact measurable_zero
      | succ n ih =>
        rw [birkhoffSum_succ]
        exact ih.add (f.continuous.measurable.comp ((hTower.continuous_map 0).iterate n).measurable)
    have heq : {y : X 0 | ∀ l : ℕ, K ≤ l →
        (l : ℝ) * (∫ x, f x ∂θ - ε') ≤
          (1 / a 0) * birkhoffSum (T 0) f ⌈a 0 * (l : ℝ)⌉₊ y} =
        ⋂ (l : ℕ) (_ : K ≤ l),
          {y : X 0 | (l : ℝ) * (∫ x, f x ∂θ - ε') ≤
            (1 / a 0) * birkhoffSum (T 0) f ⌈a 0 * (l : ℝ)⌉₊ y} := by ext y; simp
    rw [show E3 K = θ.support ∩ _ from rfl, heq]
    exact hsupp_meas.inter (MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le measurable_const (measurable_const.mul (hsum_meas _)))
  have hE3_mono : Monotone E3 := fun _ _ hK _ hy ↦ ⟨hy.1, fun l hl ↦ hy.2 l (hK.trans hl)⟩
  have hE3_ae : ∀ᵐ y ∂θ, y ∈ ⋃ K : ℕ, E3 K := by
    have hbirk := hθ_erg.ae_tendsto_birkhoffAverage_integral
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
    have hsupp_ae : ∀ᵐ y ∂θ, y ∈ θ.support := by
      rw [ae_iff]; exact Measure.measure_compl_support (μ := θ)
    filter_upwards [hbirk, hsupp_ae] with y hy_tend hy_supp
    have ha₀_pos : 0 < a 0 := (isValidWeights_iff.mp ha).1
    have hceil_tend : Tendsto (fun l : ℕ ↦ ⌈a 0 * (l : ℝ)⌉₊) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro M₀
      obtain ⟨L₀, hL₀⟩ := exists_nat_gt ((M₀ : ℝ) / a 0)
      refine ⟨L₀ + 1, fun l hl ↦ ?_⟩
      have h1 : (M₀ : ℝ) ≤ a 0 * (L₀ : ℝ) := ((div_lt_iff₀' ha₀_pos).mp hL₀).le
      have h2 : a 0 * (L₀ : ℝ) ≤ a 0 * (l : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_succ_le hl)) ha₀_pos.le
      exact Nat.cast_le.mp ((h1.trans h2).trans (Nat.le_ceil _))
    have hratio_tend : Tendsto (fun l : ℕ ↦ (⌈a 0 * (l : ℝ)⌉₊ : ℝ) / (a 0 * (l : ℝ)))
        atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun l : ℕ ↦ (1 : ℝ) + (a 0 * (l : ℝ))⁻¹) atTop (𝓝 1) by
          simpa using tendsto_const_nhds.add
            ((tendsto_natCast_atTop_atTop.const_mul_atTop ha₀_pos).inv_tendsto_atTop)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with l hl
        have hl_pos : 0 < a 0 * (l : ℝ) :=
          mul_pos ha₀_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hl))
        exact (one_le_div hl_pos).mpr (Nat.le_ceil _)
      · filter_upwards [eventually_ge_atTop 1] with l hl
        have hl_pos : 0 < a 0 * (l : ℝ) :=
          mul_pos ha₀_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hl))
        rw [div_le_iff₀ hl_pos, add_mul, one_mul, inv_mul_cancel₀ hl_pos.ne']
        exact (Nat.ceil_lt_add_one hl_pos.le).le
    have hprod_tend := hratio_tend.mul (hy_tend.comp hceil_tend)
    rw [one_mul] at hprod_tend
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      (hprod_tend.eventually (Ioi_mem_nhds (sub_lt_self (∫ x, f x ∂θ) hε')))
    refine Set.mem_iUnion.mpr ⟨K₀ + 1, hy_supp, fun l hl ↦ ?_⟩
    have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos K₀) hl)
    have hceil_pos : (0 : ℝ) < ⌈a 0 * (l : ℝ)⌉₊ :=
      lt_of_lt_of_le (mul_pos ha₀_pos hl_pos) (Nat.le_ceil _)
    have hgt := hK₀ l (Nat.le_of_succ_le hl)
    dsimp only [Function.comp] at hgt
    have hba_eq : birkhoffAverage ℝ (T 0) f ⌈a 0 * (l : ℝ)⌉₊ y =
        ((⌈a 0 * (l : ℝ)⌉₊ : ℝ))⁻¹ * birkhoffSum (T 0) f ⌈a 0 * (l : ℝ)⌉₊ y := by
      rw [← inv_mul_eq_iff_eq_mul₀ (inv_ne_zero hceil_pos.ne'), inv_inv]
      exact mul_birkhoffAverage_eq_birkhoffSum (T 0) f hceil_pos.ne' y
    rw [hba_eq] at hgt
    have hrew : ((⌈a 0 * (l : ℝ)⌉₊ : ℝ) / (a 0 * (l : ℝ))) *
        ((⌈a 0 * (l : ℝ)⌉₊ : ℝ)⁻¹ * birkhoffSum (T 0) f ⌈a 0 * (l : ℝ)⌉₊ y) =
        ((1 / a 0) * birkhoffSum (T 0) f ⌈a 0 * (l : ℝ)⌉₊ y) / (l : ℝ) := by
      field_simp [ha₀_pos.ne', hl_pos.ne', hceil_pos.ne']
    rw [hrew] at hgt
    exact (le_div_iff₀' hl_pos).mp hgt.le
  obtain ⟨N₃, hN₃_pos, hB₃_gt⟩ :=
    exists_nat_measureReal_gt θ hE3_meas hE3_mono hE3_ae (by norm_num : (5 / 6 : ℝ) < 1)
  let B₃ : Set (X 0) := E3 N₃
  -- Step 2d: Intersect `B = B₁ ∩ B₂ ∩ B₃` and evaluate the Carathéodory–Pesin premeasure
  let N : ℕ := max N₁ (max N₂ N₃)
  have hN_pos : 1 ≤ N := hN₁_pos.trans (le_max_left _ _)
  let B : Set (X 0) := B₁ ∩ B₂ ∩ B₃
  have hB_meas_set : MeasurableSet B := ((hE1_meas N₁).inter (hE2_meas N₂)).inter (hE3_meas N₃)
  have hB_sub_supp : B ⊆ θ.support := fun _ hy ↦ hy.1.1.1
  have hB_gt_half : (1 / 2 : ℝ) < θ.real B := by
    have h1c := probReal_compl_eq_one_sub (μ := θ) (hE1_meas N₁)
    have h2c := probReal_compl_eq_one_sub (μ := θ) (hE2_meas N₂)
    have h3c := probReal_compl_eq_one_sub (μ := θ) (hE3_meas N₃)
    have hBc : Bᶜ = B₁ᶜ ∪ B₂ᶜ ∪ B₃ᶜ := by dsimp only [B]; rw [Set.compl_inter, Set.compl_inter]
    have hBc_lt : θ.real Bᶜ < 1 / 2 := by
      rw [hBc]
      have := measureReal_union_le (μ := θ) (B₁ᶜ ∪ B₂ᶜ) B₃ᶜ
      have := measureReal_union_le (μ := θ) B₁ᶜ B₂ᶜ
      linarith
    have := probReal_compl_eq_one_sub (μ := θ) hB_meas_set; linarith
  let L_bound : ℝ := H_θ - (∑ i : Fin (m + 1), weightPrefixSum a i) * ε' - 2 * ε' + ∫ x, f x ∂θ
  rw [localWeightedPressure_def]; refine le_sInf ?_
  rintro _ ⟨s, rfl, hs_zero⟩
  rw [EReal.coe_le_coe_iff]; by_contra hs_lt; push Not at hs_lt
  have hpre_ge : ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) * ε')) ≤
      localWeightedPressurePremeasure (T 0) τ a (fun i ↦ Set.range (U i)) θ.support s N f := by
    rw [localWeightedPressurePremeasure_def]; refine le_iInf₂ fun c hc ↦ ?_
    rw [isLocalCoverSubcover_iff] at hc
    by_cases hsum_top : (∑' j : ℕ, Option.elim (c j) 0
        (fun p ↦ weightedTermCost (T 0) (a 0) s f p.1 p.2)) = ⊤
    · rw [hsum_top]; exact le_top
    have hsum_lt_top := lt_top_iff_ne_top.mpr hsum_top
    have ha₀_pos : 0 < a 0 := (isValidWeights_iff.mp ha).1
    have hterm_ge_B : ∀ (j l : ℕ) (A : Set (X 0)), c j = some (l, A) → (A ∩ B).Nonempty →
        ENNReal.ofReal (Real.exp (-s * (l : ℝ) + (l : ℝ) * (∫ x, f x ∂θ - ε'))) ≤
          Option.elim (c j) 0 (fun p ↦ weightedTermCost (T 0) (a 0) s f p.1 p.2) := by
      intro j l A hcj ⟨y, hyA, hyB⟩
      rw [hcj, Option.elim, weightedTermCost_apply]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hy_birk := hyB.2.2 l
        ((le_max_right N₂ N₃).trans ((le_max_right N₁ _).trans (hc.1 j l A hcj).1))
      have hbdd : BddAbove ((birkhoffSum (T 0) f ⌈a 0 * (l : ℝ)⌉₊) '' A) := by
        obtain ⟨x₀, _, hx₀⟩ :=
          isCompact_univ.exists_isMaxOn ⟨y, Set.mem_univ y⟩ f.continuous.continuousOn
        refine ⟨(⌈a 0 * (l : ℝ)⌉₊ : ℝ) * f x₀, ?_⟩
        rintro _ ⟨x, _, rfl⟩
        have hsum_le : birkhoffSum (T 0) f ⌈a 0 * (l : ℝ)⌉₊ x ≤
            ⌈a 0 * (l : ℝ)⌉₊ • (f x₀ : ℝ) :=
          birkhoffSum_le_nsmul_of_forall_le fun _ _ ↦ hx₀ (Set.mem_univ _)
        simpa [nsmul_eq_mul] using hsum_le
      have hle_sSup := le_csSup hbdd (Set.mem_image_of_mem _ hyA)
      have ha₀_nonneg : 0 ≤ 1 / a 0 := one_div_nonneg.mpr ha₀_pos.le
      nlinarith
    let P_l : ℕ → ℕ → Prop := fun l j ↦ ∃ A, c j = some (l, A) ∧ (A ∩ B).Nonempty
    have hfin_l : ∀ l : ℕ, {j : ℕ | P_l l j}.Finite := fun l ↦ by
      by_contra hinf
      let const_l : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-s * (l : ℝ) + (l : ℝ) * (∫ x, f x ∂θ - ε')))
      have hconst_pos : 0 < const_l := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
      have hall_nat : ∀ K : ℕ, (K : ℝ≥0∞) * const_l ≤
          ∑' j : ℕ, Option.elim (c j) 0 (fun p ↦ weightedTermCost (T 0) (a 0) s f p.1 p.2) := by
        intro K
        obtain ⟨sK, hsK_sub, hsK_card⟩ := Set.Infinite.exists_subset_card_eq hinf K
        have hsum_sK : (K : ℝ≥0∞) * const_l ≤ ∑ j ∈ sK,
            Option.elim (c j) 0 (fun p ↦ weightedTermCost (T 0) (a 0) s f p.1 p.2) := by
          calc (K : ℝ≥0∞) * const_l = ∑ _ ∈ sK, const_l := by
                rw [Finset.sum_const, hsK_card, nsmul_eq_mul]
            _ ≤ ∑ j ∈ sK, Option.elim (c j) 0 (fun p ↦ weightedTermCost (T 0) (a 0) s f p.1 p.2) :=
                Finset.sum_le_sum fun j hj ↦ by
                  have hPj : P_l l j := hsK_sub (Finset.mem_coe.mpr hj)
                  exact hterm_ge_B j l hPj.choose hPj.choose_spec.1 hPj.choose_spec.2
        exact hsum_sK.trans (sum_le_tsum sK)
      have heq_top : ∑' j : ℕ, Option.elim (c j) 0
          (fun p ↦ weightedTermCost (T 0) (a 0) s f p.1 p.2) = ⊤ := by
        refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
        have hc_ne : const_l ≠ ⊤ := ENNReal.ofReal_ne_top
        have hc_pos_r : 0 < const_l.toReal := ENNReal.toReal_pos hconst_pos.ne' hc_ne
        obtain ⟨N_r, hNr⟩ := exists_nat_gt ((r : ℝ) / const_l.toReal)
        have h1 : (r : ℝ) ≤ (N_r : ℝ) * const_l.toReal :=
          ((div_lt_iff₀' hc_pos_r).mp hNr).le.trans_eq (mul_comm _ _)
        have h2 := ENNReal.ofReal_le_ofReal h1
        rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hc_ne] at h2
        exact h2.trans (hall_nat N_r)
      exact hsum_top heq_top
    let Γ : ℕ → Finset ℕ := fun l ↦ (hfin_l l).toFinset
    have hΓ_mem : ∀ l j, j ∈ Γ l ↔ ∃ A, c j = some (l, A) ∧ (A ∩ B).Nonempty :=
      fun l j ↦ by simp [Γ, P_l]
    have hΓ_disj : Pairwise (Disjoint on Γ) := fun _ _ hne ↦ Finset.disjoint_left.mpr fun j h₁ h₂ ↦
      hne (Prod.mk.inj (Option.some.inj ((hΓ_mem _ j).mp h₁ |>.choose_spec.1.symm.trans
        ((hΓ_mem _ j).mp h₂).choose_spec.1))).1
    let Y : ℕ → Set (X 0) := fun l ↦ ⋃ j ∈ Γ l, Option.elim (c j) ∅ Prod.snd
    have hB_cov_Y : B ⊆ ⋃ k : ℕ, Y (N + k) := fun y hy ↦ by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hc.2 (hB_sub_supp hy))
      cases hcj : c j with
      | none => rw [hcj, Option.elim] at hj; exact False.elim hj
      | some p =>
        rw [hcj, Option.elim] at hj
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hc.1 j p.1 p.2 hcj).1
        have hp_eq : c j = some (N + k, p.2) := by rw [hcj, ← hk]
        exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr
          ⟨j, (hΓ_mem (N + k) j).mpr ⟨p.2, hp_eq, ⟨y, hj, hy⟩⟩, by rw [hcj]; exact hj⟩⟩
    have hB_tsum : ENNReal.ofReal (θ.real B) ≤
        ∑' k : ℕ, ENNReal.ofReal (θ.real (Y (N + k) ∩ B)) := by
      have h1 : θ B ≤ ∑' k : ℕ, θ (Y (N + k) ∩ B) :=
        (measure_mono fun y hy ↦ by
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hB_cov_Y hy)
          exact Set.mem_iUnion.mpr ⟨k, hk, hy⟩).trans (measure_iUnion_le _)
      simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top θ _)] using h1
    have hlevel_bound : ∀ k : ℕ,
        ENNReal.ofReal (θ.real (Y (N + k) ∩ B) * Real.exp (-((m + 1 : ℕ) : ℝ) * ε')) ≤
          ∑ j ∈ Γ (N + k), Option.elim (c j) 0
            (fun p ↦ weightedTermCost (T 0) (a 0) s f p.1 p.2) := fun k ↦ by
      set l : ℕ := N + k
      have hl_ge_N₁ : N₁ ≤ l := (le_max_left _ _).trans (Nat.le_add_right N k)
      have hl_ge_N₂ : N₂ ≤ l :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_add_right N k)
      let W_l := Finpartition.weightedDynJoin (T 0) a B_part l
      let L_l : Finset (Set (X 0)) := W_l.parts.filter fun C ↦ (C ∩ Y l ∩ B).Nonempty
      have hYL_cov : Y l ∩ B ⊆ ⋃ C ∈ L_l, C := fun y ⟨hyY, hyB⟩ ↦ by
        have hsup : (⋃ C ∈ W_l.parts, C) = Set.univ := by
          simpa [Finset.sup_id_set_eq_sUnion] using W_l.sup_parts
        obtain ⟨C, hC, hyC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ y)
        exact Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, ⟨y, ⟨hyC, hyY⟩, hyB⟩⟩, hyC⟩
      have hYB_le_L : θ.real (Y l ∩ B) ≤
          (L_l.card : ℝ) * Real.exp (-(l : ℝ) * H_θ + (l : ℝ) * ε') := by
        have h1 : θ.real (Y l ∩ B) ≤ ∑ C ∈ L_l, θ.real C := by
          refine (measureReal_mono hYL_cov (measure_ne_top θ _)).trans ?_
          simp only [Measure.real_def]
          rw [← ENNReal.toReal_sum (fun C _ ↦ measure_ne_top θ C)]
          exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun C _ ↦ measure_ne_top θ C)
            (measure_biUnion_finset_le L_l id)
        have h2 : ∀ C ∈ L_l, θ.real C ≤ Real.exp (-(l : ℝ) * H_θ + (l : ℝ) * ε') := fun C hC ↦ by
          obtain ⟨hC_part, ⟨y, ⟨hyC, _⟩, hyB⟩⟩ := Finset.mem_filter.mp hC
          by_cases hC0 : θ.real C = 0
          · rw [hC0]; exact Real.exp_nonneg _
          · have hinfo_ge := hyB.1.2.2 l hl_ge_N₂
            rw [infoFun_apply_of_mem θ hC_part hyC] at hinfo_ge
            exact (Real.log_le_iff_le_exp (lt_of_le_of_ne measureReal_nonneg (Ne.symm hC0))).mp
              (by linarith)
        exact h1.trans ((Finset.sum_le_sum h2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
      have hL_le_Γ : (L_l.card : ℝ) ≤ (Γ l).card *
          Real.exp ((l : ℝ) * ε' * (∑ i : Fin (m + 1), weightPrefixSum a i) +
            ((m + 1 : ℕ) : ℝ) * ε') := by
        let cellChoice : ℕ → Set (X 0) := fun j ↦
          if h : ∃ A, c j = some (l, A) ∧ (A ∩ B).Nonempty then
            (hc.1 j l h.choose h.choose_spec.1).2.2.2.choose else ∅
        have hcellChoice_eq : ∀ {j}, ∀ hjP : ∃ A, c j = some (l, A) ∧ (A ∩ B).Nonempty,
            cellChoice j = (hc.1 j l hjP.choose hjP.choose_spec.1).2.2.2.choose := fun hjP ↦ by
          simp [cellChoice, hjP]
        have hsub_biUnion : L_l ⊆ (Γ l).biUnion fun j ↦
            W_l.parts.filter fun C ↦ (C ∩ cellChoice j ∩ B₁).Nonempty := by
          intro C hC
          obtain ⟨hC_part, ⟨y, ⟨hyC, hyY⟩, hyB⟩⟩ := Finset.mem_filter.mp hC
          obtain ⟨j, hjΓ, hyj⟩ := Set.mem_iUnion₂.mp hyY
          have hjP := (hΓ_mem l j).mp hjΓ
          refine Finset.mem_biUnion.mpr ⟨j, hjΓ, Finset.mem_filter.mpr ⟨hC_part, ?_⟩⟩
          rw [hcellChoice_eq hjP]
          have hy_A : y ∈ hjP.choose := by rw [hjP.choose_spec.1, Option.elim] at hyj; exact hyj
          exact ⟨y, ⟨hyC, (hc.1 j l hjP.choose hjP.choose_spec.1).2.2.2.choose_spec.2 hy_A⟩,
            hyB.1.1⟩
        have hcard_cast : (L_l.card : ℝ) ≤ ∑ j ∈ Γ l,
            ((W_l.parts.filter fun C ↦ (C ∩ cellChoice j ∩ B₁).Nonempty).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub_biUnion).trans Finset.card_biUnion_le
        refine hcard_cast.trans ((Finset.sum_le_sum fun j hjΓ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul]))
        have hjP := (hΓ_mem l j).mp hjΓ
        rw [hcellChoice_eq hjP]
        obtain ⟨y₀, hy₀A, hy₀B⟩ := hjP.choose_spec.2
        have hspec := (hc.1 j l hjP.choose hjP.choose_spec.1).2.2.2.choose_spec
        refine card_atoms_intersecting_local_atom_le hTower ha U hU_disj hspec.1
          ⟨hspec.2 hy₀A, hy₀B.1.1⟩ hM hε' hδM
          (badCard := fun i ↦ ((Finset.range (weightedHorizon a i l)).filter
            (fun s ↦ (T i)^[s] (τ i y₀) ∈ U i 0)).card)
          (fun i ↦ Finset.card_bij (fun s hs ↦ ⟨s, Finset.mem_range.mp (Finset.mem_filter.mp hs).1⟩)
            (fun s hs ↦ by
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hs ⊢
              simp [hs.2])
            (fun _ _ _ _ h ↦ congrArg Fin.val h)
            (fun s hs ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
              exact ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr s.2, by simpa using hs⟩,
                Fin.ext rfl⟩))
          (fun i ↦ hy₀B.1.1.2 i l hl_ge_N₁)
          (fun C hC ↦ Finset.mem_filter.mp hC)
      have hreal_prod : θ.real (Y l ∩ B) * Real.exp (-((m + 1 : ℕ) : ℝ) * ε') ≤
          ((Γ l).card : ℝ) * Real.exp (-s * (l : ℝ) + (l : ℝ) * (∫ x, f x ∂θ - ε')) := by
        have h1 := mul_le_mul_of_nonneg_right hYB_le_L
          (Real.exp_pos (-((m + 1 : ℕ) : ℝ) * ε')).le
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hL_le_Γ (Real.exp_pos (-(l : ℝ) * H_θ + (l : ℝ) * ε')).le)
          (Real.exp_pos (-((m + 1 : ℕ) : ℝ) * ε')).le
        have hstep1 : θ.real (Y l ∩ B) * Real.exp (-((m + 1 : ℕ) : ℝ) * ε') ≤
            ((Γ l).card : ℝ) * (Real.exp ((l : ℝ) * ε' * (∑ i, weightPrefixSum a i) +
              ((m + 1 : ℕ) : ℝ) * ε') * Real.exp (-(l : ℝ) * H_θ + (l : ℝ) * ε') *
              Real.exp (-((m + 1 : ℕ) : ℝ) * ε')) := by
          linarith [show ((Γ l).card : ℝ) *
            Real.exp ((l : ℝ) * ε' * (∑ i, weightPrefixSum a i) + ((m + 1 : ℕ) : ℝ) * ε') *
            Real.exp (-(l : ℝ) * H_θ + (l : ℝ) * ε') * Real.exp (-((m + 1 : ℕ) : ℝ) * ε') =
            ((Γ l).card : ℝ) * (Real.exp ((l : ℝ) * ε' * (∑ i, weightPrefixSum a i) +
              ((m + 1 : ℕ) : ℝ) * ε') * Real.exp (-(l : ℝ) * H_θ + (l : ℝ) * ε') *
              Real.exp (-((m + 1 : ℕ) : ℝ) * ε')) by ring]
        refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hs_diff : 0 ≤ (L_bound - s) * (l : ℝ) :=
          mul_nonneg (sub_nonneg.mpr hs_lt.le) (Nat.cast_nonneg l)
        dsimp only [L_bound] at hs_diff
        have h1' : ((l : ℝ) * ε' * (∑ i, weightPrefixSum a i) + ((m + 1 : ℕ) : ℝ) * ε') +
            (-(l : ℝ) * H_θ + (l : ℝ) * ε') + (-((m + 1 : ℕ) : ℝ) * ε') =
            ((∑ i, weightPrefixSum a i) * ε' + ε' - H_θ) * (l : ℝ) := by ring
        have h2' : -s * (l : ℝ) + (l : ℝ) * (∫ x, f x ∂θ - ε') =
            (-s + ∫ x, f x ∂θ - ε') * (l : ℝ) := by ring
        have h3' : 0 ≤ ε' * (l : ℝ) := mul_nonneg hε'.le (Nat.cast_nonneg l)
        linarith
      refine (ENNReal.ofReal_le_ofReal hreal_prod).trans ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
        ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hjΓ ↦
        hterm_ge_B j l ((hΓ_mem l j).mp hjΓ).choose ((hΓ_mem l j).mp hjΓ).choose_spec.1
          ((hΓ_mem l j).mp hjΓ).choose_spec.2
    have hdisj_k : Pairwise (Disjoint on fun k : ℕ ↦ Γ (N + k)) :=
      fun _ _ hne ↦ hΓ_disj fun h ↦ hne (Nat.add_left_cancel h)
    have htsum_Γ : (∑' k : ℕ, ∑ j ∈ Γ (N + k), Option.elim (c j) 0
        (fun p ↦ weightedTermCost (T 0) (a 0) s f p.1 p.2)) ≤
        ∑' j : ℕ, Option.elim (c j) 0 (fun p ↦ weightedTermCost (T 0) (a 0) s f p.1 p.2) := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun S ↦ ?_
      rw [← Finset.sum_biUnion (fun _ _ _ _ hne ↦ hdisj_k hne)]
      exact sum_le_tsum _
    have htsum_B : ENNReal.ofReal (θ.real B * Real.exp (-((m + 1 : ℕ) : ℝ) * ε')) ≤
        ∑' k : ℕ, ENNReal.ofReal (θ.real (Y (N + k) ∩ B) * Real.exp (-((m + 1 : ℕ) : ℝ) * ε')) := by
      simp only [ENNReal.ofReal_mul measureReal_nonneg, ENNReal.tsum_mul_right]
      exact mul_le_mul_of_nonneg_right hB_tsum zero_le
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB_gt_half.le
      (Real.exp_pos _).le)).trans (htsum_B.trans ((tsum_le_tsum hlevel_bound).trans htsum_Γ))
  have hmeas_pos : 0 < localWeightedPressureMeasure (T 0) τ a
      (fun i ↦ Set.range (U i)) θ.support s f := by
    rw [localWeightedPressureMeasure_def]
    exact (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (Real.exp_pos _))).trans_le
      (hpre_ge.trans ((localWeightedPressurePremeasure_mono_horizon (T 0) τ a
        (fun i ↦ Set.range (U i)) θ.support s (Nat.le_add_right N 1) f).trans
        (le_iSup (fun K ↦ localWeightedPressurePremeasure (T 0) τ a (fun i ↦ Set.range (U i))
          θ.support s (K + 1) f) N)))
  exact hmeas_pos.ne' hs_zero

/-- **Theorem 3.3 (Lower bound for local weighted topological pressure)**: for any factor tower
`(X, T, τ)`, valid weights `a`, continuous potential `f : C(X 0, ℝ)`, `T 0`-invariant Borel
probability measure `μ`, finite measurable partitions `α i : Fin (d i) → Set (X i)` of `X i`,
and `ε > 0`, there exist indexed open covers `U i : Fin (d i + 1) → Set (X i)` with
`μ.map (τ i) (U i 0) < ENNReal.ofReal ε` and `μ.map (τ i) (α i r ∆ U i r.succ) < ENNReal.ofReal ε`
such that
$$\sum_{i=0}^{m} a_i h_\mu\Big(T_0, \bigvee_{j=i}^{m} \tau_j^{-1}\alpha_j\Big) + \int f\,d\mu
- \varepsilon \le P^{\mathbf{a}}(T_0, \mathrm{supp}\,\mu, \{\mathcal{U}_i\}_{i=0}^m, f).$$ -/
theorem exists_openCover_localWeightedPressure_ge {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) (f : C(X 0, ℝ))
    (μ : Measure (X 0)) [IsProbabilityMeasure μ] (hμ : MeasurePreserving (T 0) μ μ)
    {d : Fin (m + 1) → ℕ} (α : ∀ i, Fin (d i) → Set (X i))
    (hα_meas : ∀ i r, MeasurableSet (α i r))
    (hα_disj : ∀ i, Pairwise (Disjoint on α i))
    (hα_cov : ∀ i, (⋃ r, α i r) = Set.univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : ∀ i, Fin (d i + 1) → Set (X i),
      (∀ i r, IsOpen (U i r)) ∧
      (∀ i, (⋃ r, U i r) = Set.univ) ∧
      (∀ i, Pairwise (Disjoint on fun r : Fin (d i) ↦ U i r.succ)) ∧
      (∀ i, (μ.map (τ i)) (U i 0) < ENNReal.ofReal ε) ∧
      (∀ i (r : Fin (d i)), (μ.map (τ i)) (α i r ∆ U i r.succ) < ENNReal.ofReal ε) ∧
      ((∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T 0) μ
          (tailPartitionJoin τ α hα_disj hα_cov i) +
        ∫ x, f x ∂μ - ε : ℝ) : EReal) ≤
        localWeightedPressure (T 0) τ a (fun i ↦ Set.range (U i)) μ.support f := by
  classical
  have ha_nn : ∀ i, 0 ≤ a i := (isValidWeights_iff.mp ha).2
  let M : ℕ := Finset.univ.sup d
  have hM : ∀ i, d i ≤ M := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  let k_real : ℝ := ((m + 1 : ℕ) : ℝ)
  have hk_pos : 0 < k_real := Nat.cast_pos.mpr (Nat.succ_pos m)
  let W_sum : ℝ := ∑ i : Fin (m + 1), weightPrefixSum a i
  have hW_pos : 0 < W_sum :=
    Finset.sum_pos (fun i _ ↦ ha.weightPrefixSum_pos i) Finset.univ_nonempty
  let ε' : ℝ := ε / (4 * (W_sum + 1))
  have hε' : 0 < ε' := div_pos hε (by positivity)
  let ε_ent : ℝ := ε / (4 * (∑ i : Fin (m + 1), a i + 1))
  have hε_ent : 0 < ε_ent := div_pos hε (mul_pos (by norm_num)
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ ha_nn i) zero_lt_one))
  let WType := fun i : Fin (m + 1) ↦ (j : {j : Fin (m + 1) // i ≤ j}) → Fin (d j.1 + 1)
  have hW_pos_card : ∀ i, 1 ≤ Fintype.card (WType i) := fun _ ↦ Fintype.card_pos_iff.mpr ⟨fun _ ↦ 0⟩
  choose δ₁_i hδ₁_i_pos hcond_δ₁_i using fun i : Fin (m + 1) ↦
    exists_delta_condPartitionEntropy_lt_of_symmDiff (hW_pos_card i) hε_ent
  let δ₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ₁_i
  have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ₁_i_pos i
  let N_max : ℕ := ∏ j : Fin (m + 1), (d j + 1)
  let TopBnd : ℝ := (∑ i : Fin (m + 1), a i * Real.log ((N_max : ℝ) + 1)) + ‖f‖ + 1
  let B_bound : ℝ := max (|TopBnd| + 1) 1
  have hB_pos : 0 < B_bound := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := (1 / 2 : ℝ) * min
    (min (ε / (8 * k_real * (B_bound + ε / 4))) (ε' / (2 * (Real.log ((M : ℝ) + 1) + 1))))
    (min (δ₁ / (2 * k_real * ((M : ℝ) + 1))) (min (Real.sqrt (ε / ((M : ℝ) + 1))) 1))
  have hlogM_nn : 0 ≤ Real.log ((M : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have hδ_pos : 0 < δ := by
    have h1 : 0 < ε / (8 * k_real * (B_bound + ε / 4)) := div_pos hε (by positivity)
    have h2 : 0 < ε' / (2 * (Real.log ((M : ℝ) + 1) + 1)) := div_pos hε' (by positivity)
    have h3 : 0 < δ₁ / (2 * k_real * ((M : ℝ) + 1)) := div_pos hδ₁_pos (by positivity)
    have h4 : 0 < Real.sqrt (ε / ((M : ℝ) + 1)) := Real.sqrt_pos.mpr (div_pos hε (by positivity))
    positivity
  have hδ_le_one : δ ≤ 1 := by
    have hle : δ ≤ (1 / 2 : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num)
    linarith
  have hδ_sq_lt_ε : δ ^ 2 < ε := by
    have hpos_r : 0 < Real.sqrt (ε / ((M : ℝ) + 1)) :=
      Real.sqrt_pos.mpr (div_pos hε (by positivity))
    have hle1 : δ ≤ (1 / 2 : ℝ) * Real.sqrt (ε / ((M : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))) (by norm_num)
    have hlt2 : δ < Real.sqrt (ε / ((M : ℝ) + 1)) := by linarith
    have hsq : δ ^ 2 < ε / ((M : ℝ) + 1) :=
      (pow_lt_pow_left₀ hlt2 hδ_pos.le (by norm_num : 2 ≠ 0)).trans_eq
        (Real.sq_sqrt (div_nonneg hε.le (by positivity)))
    exact hsq.trans_le (div_le_self hε.le (by linarith [Nat.cast_nonneg (α := ℝ) M]))
  have hμ_i : ∀ i : Fin (m + 1), IsProbabilityMeasure (μ.map (τ i)) := fun i ↦
    ⟨by rw [Measure.map_apply (hTower.continuous_tau i).measurable .univ, Set.preimage_univ,
      measure_univ]⟩
  choose U hU_open hU_cov hU₀_lt hU_symm hU_disj using fun i : Fin (m + 1) ↦
    @exists_openCover_approx_partition _ _ _ _ _ (μ.map (τ i)) (hμ_i i) _ _
      (hα_meas i) (hα_disj i) (hα_cov i) _ (sq_pos_of_pos hδ_pos)
  let β : ∀ i, Fin (d i + 1) → Set (X i) := fun i ↦ inducedCoverPartition (U i)
  have hβ_meas : ∀ i q, MeasurableSet (β i q) :=
    fun i q ↦ inducedCoverPartition_measurableSet (hU_open i) q
  have hβ_disj : ∀ i, Pairwise (Disjoint on β i) :=
    fun i ↦ inducedCoverPartition_pairwiseDisjoint (hU_disj i)
  have hβ_cov : ∀ i, (⋃ q, β i q) = Set.univ := fun i ↦ inducedCoverPartition_iUnion (U i)
  let α_pad : ∀ i, Fin (d i + 1) → Set (X i) := fun i ↦ padPartition (α i)
  have hα_pad_meas : ∀ i q, MeasurableSet (α_pad i q) :=
    fun i q ↦ padPartition_measurableSet (hα_meas i) q
  have hα_pad_disj : ∀ i, Pairwise (Disjoint on α_pad i) :=
    fun i ↦ padPartition_pairwiseDisjoint (hα_disj i)
  have hα_pad_cov : ∀ i, (⋃ q, α_pad i q) = Set.univ := fun i ↦ padPartition_iUnion (hα_cov i)
  have hent_close : ∀ i : Fin (m + 1),
      |dynamicalPartitionEntropy (T 0) μ (tailPartitionJoin τ α hα_disj hα_cov i) -
        dynamicalPartitionEntropy (T 0) μ (tailPartitionJoin τ β hβ_disj hβ_cov i)| < ε_ent :=
    fun i ↦ by
      let e : Fin (Fintype.card (WType i)) ≃ WType i := (Fintype.equivFin (WType i)).symm
      let Tα : Fin (Fintype.card (WType i)) → Set (X 0) := fun u ↦ tailCell τ α_pad i (e u)
      let Tβ : Fin (Fintype.card (WType i)) → Set (X 0) := fun u ↦ tailCell τ β i (e u)
      have hTα_meas : ∀ u, MeasurableSet (Tα u) := fun u ↦
        tailCell_measurableSet (fun j ↦ (hTower.continuous_tau j).measurable) hα_pad_meas i (e u)
      have hTβ_meas : ∀ u, MeasurableSet (Tβ u) := fun u ↦
        tailCell_measurableSet (fun j ↦ (hTower.continuous_tau j).measurable) hβ_meas i (e u)
      have hTα_disj : Pairwise (Disjoint on Tα) := tailCell_comp_pairwiseDisjoint τ hα_pad_disj i e
      have hTβ_disj : Pairwise (Disjoint on Tβ) := tailCell_comp_pairwiseDisjoint τ hβ_disj i e
      have hTα_cov : (⋃ u, Tα u) = Set.univ :=
        (e.surjective.iUnion_comp (tailCell τ α_pad i)).trans (tailCell_iUnion τ hα_pad_cov i)
      have hTβ_cov : (⋃ u, Tβ u) = Set.univ :=
        (e.surjective.iUnion_comp (tailCell τ β i)).trans (tailCell_iUnion τ hβ_cov i)
      have hsum_symm : ∑ u : Fin (Fintype.card (WType i)), μ.real (Tα u ∆ Tβ u) < δ₁_i i := by
        rw [e.sum_comp fun w ↦ μ.real (tailCell τ α_pad i w ∆ tailCell τ β i w)]
        have h1 := sum_symmDiff_tailCell_le (μ := μ)
          (fun j ↦ (hTower.continuous_tau j).measurable) hα_pad_meas hβ_meas
          hα_pad_disj hβ_disj hα_pad_cov hβ_cov i
        have h2 : ∑ j : {j : Fin (m + 1) // i ≤ j}, ∑ r : Fin (d j.1 + 1),
            (μ.map (τ j.1)).real (α_pad j.1 r ∆ β j.1 r) ≤ k_real * (((M : ℝ) + 1) * δ) := by
          have hj_le : ∀ j : {j : Fin (m + 1) // i ≤ j},
              ∑ r : Fin (d j.1 + 1), (μ.map (τ j.1)).real (α_pad j.1 r ∆ β j.1 r) ≤
                ((M : ℝ) + 1) * δ := fun j ↦
            (@sum_symmDiff_padPartition_inducedCoverPartition_lt _ _
              (μ.map (τ j.1)) (hμ_i j.1) _ (α j.1) (U j.1) (hU_cov j.1) _ hδ_pos hδ_le_one
              (hU₀_lt j.1) (hU_symm j.1)).le.trans (mul_le_mul_of_nonneg_right
                (by exact_mod_cast Nat.succ_le_succ (hM j.1)) hδ_pos.le)
          refine (Finset.sum_le_sum fun j _ ↦ hj_le j).trans ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_sub_fin_le m i)) (by positivity)
        have hδ_le_δ₁ : δ ≤ (1 / 2 : ℝ) * (δ₁ / (2 * k_real * ((M : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
        have hkm_pos : 0 < 2 * k_real * ((M : ℝ) + 1) := by positivity
        have hmul_le : 2 * (k_real * (((M : ℝ) + 1) * δ)) ≤ (1 / 2 : ℝ) * δ₁ := by
          have := mul_le_mul_of_nonneg_left hδ_le_δ₁ hkm_pos.le
          have hcancel : 2 * k_real * ((M : ℝ) + 1) *
              ((1 / 2 : ℝ) * (δ₁ / (2 * k_real * ((M : ℝ) + 1)))) = (1 / 2 : ℝ) * δ₁ := by
            field_simp [hkm_pos.ne']
          linarith
        have hδ₁_le : δ₁ ≤ δ₁_i i := Finset.inf'_le _ (Finset.mem_univ i)
        linarith
      have hcond := (hcond_δ₁_i i μ hTα_meas hTβ_meas hTα_disj hTβ_disj hTα_cov hTβ_cov
        hsum_symm).2.2 hμ
      have heq_α : indexedFinpartition Tα hTα_disj hTα_cov =
          tailPartitionJoin τ α hα_disj hα_cov i :=
        (indexedFinpartition_reindexed_tailCell_eq_tailJoin τ hα_pad_disj hα_pad_cov i e).trans
          (tailPartitionJoin_padPartition τ hα_disj hα_cov i)
      have heq_β : indexedFinpartition Tβ hTβ_disj hTβ_cov =
          tailPartitionJoin τ β hβ_disj hβ_cov i :=
        indexedFinpartition_reindexed_tailCell_eq_tailJoin τ hβ_disj hβ_cov i e
      rwa [heq_α, heq_β] at hcond
  have hsum_ent_diff : ∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T 0) μ
      (tailPartitionJoin τ α hα_disj hα_cov i) - ε / 4 <
      ∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T 0) μ
        (tailPartitionJoin τ β hβ_disj hβ_cov i) := by
    have hle : ∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T 0) μ
        (tailPartitionJoin τ α hα_disj hα_cov i) -
        ∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T 0) μ
          (tailPartitionJoin τ β hβ_disj hβ_cov i) ≤ (∑ i : Fin (m + 1), a i) * ε_ent := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (abs_lt.mp (hent_close i)).2.le (ha_nn i)
    have hlt_quarter : (∑ i : Fin (m + 1), a i) * ε_ent < ε / 4 := by
      dsimp only [ε_ent]
      have hsum_nonneg : 0 ≤ ∑ i : Fin (m + 1), a i := Finset.sum_nonneg fun i _ ↦ ha_nn i
      rw [mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hδ_small : ((m + 1 : ℕ) : ℝ) * δ <
      (ε / 4) / (TopBnd -
        (∑ i : Fin (m + 1),
          a i * dynamicalPartitionEntropy (T 0) μ (tailPartitionJoin τ β hβ_disj hβ_cov i) +
          ∫ x, f x ∂μ) + ε / 4) := by
    let I_μ : ℝ := ∑ i : Fin (m + 1),
      a i * dynamicalPartitionEntropy (T 0) μ (tailPartitionJoin τ β hβ_disj hβ_cov i) + ∫ x, f x ∂μ
    have hf_norm : |∫ x, f x ∂μ| ≤ ‖f‖ := by
      have hnorm := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := ‖f‖)
        (Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
      rwa [probReal_univ, mul_one] at hnorm
    have hcard_le_Nmax : ∀ i : Fin (m + 1),
        (tailPartitionJoin τ β hβ_disj hβ_cov i).parts.card ≤ N_max := fun i ↦ by
      rw [← indexedFinpartition_tailCell_eq_tailJoin τ hβ_disj hβ_cov i, parts_indexedFinpartition]
      exact (Finset.card_le_card (Finset.erase_subset _ _)).trans
        (Finset.card_image_le.trans (by simpa [N_max] using card_tail_word_le_prod d i))
    have hC_i : ∀ i : Fin (m + 1),
        dynamicalPartitionEntropy (T 0) μ (tailPartitionJoin τ β hβ_disj hβ_cov i) ≤
          Real.log ((N_max : ℝ) + 1) := fun i ↦ by
      have hQ_meas : ∀ A ∈ (tailPartitionJoin τ β hβ_disj hβ_cov i).parts, MeasurableSet A :=
        fun _ hA ↦ measurableSet_of_mem_tailPartitionJoin
          (fun j ↦ (hTower.continuous_tau j).measurable) hβ_meas hβ_disj hβ_cov i hA
      have hcard_pos : (0 : ℝ) < (tailPartitionJoin τ β hβ_disj hβ_cov i).parts.card := by
        obtain ⟨x⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure μ
        have hsup : (⋃ A ∈ (tailPartitionJoin τ β hβ_disj hβ_cov i).parts, A) = Set.univ := by
          simpa [Finset.sup_id_set_eq_sUnion] using
            (tailPartitionJoin τ β hβ_disj hβ_cov i).sup_parts
        obtain ⟨A, hA, _⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨A, hA⟩)
      exact (hμ.dynamicalPartitionEntropy_le_partitionEntropy hQ_meas).trans
        ((partitionEntropy_le_log_card (μ := μ) hQ_meas).trans
          (Real.log_le_log hcard_pos (by exact_mod_cast Nat.le_succ_of_le (hcard_le_Nmax i))))
    have hI_le : I_μ ≤ TopBnd := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_left (hC_i i) (ha_nn i)
      have := (le_abs_self _).trans hf_norm
      dsimp only [I_μ, TopBnd]; linarith
    have hI_ge : -TopBnd ≤ I_μ := by
      have : 0 ≤ ∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T 0) μ
          (tailPartitionJoin τ β hβ_disj hβ_cov i) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i) (dynamicalPartitionEntropy_nonneg _ _)
      have : 0 ≤ ∑ i : Fin (m + 1), a i * Real.log ((N_max : ℝ) + 1) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i)
          (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N_max]))
      have := neg_le_of_abs_le hf_norm
      dsimp only [I_μ, TopBnd]; linarith
    have hdenom_pos : 0 < TopBnd - I_μ + ε / 4 := by linarith
    have hdenom_le : TopBnd - I_μ + ε / 4 ≤ 2 * (B_bound + ε / 4) := by
      have : |TopBnd| + 1 ≤ B_bound := le_max_left _ _
      have : TopBnd ≤ |TopBnd| := le_abs_self TopBnd
      linarith
    have hδ_le_1 : δ ≤ (1 / 2 : ℝ) * (ε / (8 * k_real * (B_bound + ε / 4))) :=
      mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    have hkd_lt : k_real * δ < (ε / 4) / (2 * (B_bound + ε / 4)) := by
      have h1 : k_real * δ ≤ (1 / 2 : ℝ) * (ε / (8 * (B_bound + ε / 4))) := by
        have := mul_le_mul_of_nonneg_left hδ_le_1 hk_pos.le
        have hcancel : k_real * ((1 / 2 : ℝ) * (ε / (8 * k_real * (B_bound + ε / 4)))) =
            (1 / 2 : ℝ) * (ε / (8 * (B_bound + ε / 4))) := by field_simp [hk_pos.ne']
        rwa [hcancel] at this
      have h2 : (ε / 4) / (2 * (B_bound + ε / 4)) = ε / (8 * (B_bound + ε / 4)) := by
        field_simp; norm_num
      have hpos_rhs : 0 < ε / (8 * (B_bound + ε / 4)) := by positivity
      linarith
    exact hkd_lt.trans_le (div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le)
  obtain ⟨θ, _, hθ_erg, hθ_supp, hθ_U0, hθ_hi⟩ := exists_ergodicComponent_good
    hTower ha f μ hμ β hβ_meas hβ_disj hβ_cov U hU_open (half_pos (half_pos hε)) hδ_pos
    (fun i ↦ (hU₀_lt i).trans_eq (by rw [sq, ENNReal.ofReal_mul hδ_pos.le]))
    (by simpa only [show ε / 2 / 2 = ε / 4 by ring] using hδ_small)
  have hδM : 2 * δ * Real.log ((M : ℝ) + 1) ≤ ε' := by
    have hδ_le_2 : δ ≤ (1 / 2 : ℝ) * (ε' / (2 * (Real.log ((M : ℝ) + 1) + 1))) :=
      mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    have h1 : 2 * δ * Real.log ((M : ℝ) + 1) ≤
        ε' * (Real.log ((M : ℝ) + 1) / (Real.log ((M : ℝ) + 1) + 1)) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_le_2 zero_le_two) hlogM_nn
      have hcancel : 2 * ((1 / 2 : ℝ) * (ε' / (2 * (Real.log ((M : ℝ) + 1) + 1)))) *
          Real.log ((M : ℝ) + 1) =
          (1 / 2 : ℝ) * (ε' * (Real.log ((M : ℝ) + 1) / (Real.log ((M : ℝ) + 1) + 1))) := by
        field_simp
      rw [hcancel] at this
      have : 0 ≤ ε' * (Real.log ((M : ℝ) + 1) / (Real.log ((M : ℝ) + 1) + 1)) := by positivity
      linarith
    exact h1.trans (mul_le_of_le_one_right hε'.le ((div_le_one (by linarith)).mpr (by linarith)))
  have herg_ge := ergodic_localWeightedPressure_ge hTower ha f θ hθ_erg U hU_open hU_disj
    hδ_pos hε' hM hδM hθ_U0
  have hsupp_mono := localWeightedPressure_mono_subset (T 0) τ a (fun i ↦ Set.range (U i))
    hθ_supp f
  have hε'_sum : W_sum * ε' + 2 * ε' ≤ ε / 2 := by
    dsimp only [ε']
    have h1 : W_sum * (ε / (4 * (W_sum + 1))) + 2 * (ε / (4 * (W_sum + 1))) =
        ε * ((W_sum + 2) / (4 * (W_sum + 1))) := by ring
    rw [h1]
    have hfrac : (W_sum + 2) / (4 * (W_sum + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [mul_le_mul_of_nonneg_left hfrac hε.le]
  have hU_ε : ∀ i, (μ.map (τ i)) (U i 0) < ENNReal.ofReal ε := fun i ↦
    (hU₀_lt i).trans ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hδ_sq_lt_ε)
  have hU_symm_ε : ∀ i (r : Fin (d i)),
      (μ.map (τ i)) (α i r ∆ U i r.succ) < ENNReal.ofReal ε := fun i r ↦
    (hU_symm i r).trans ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hδ_sq_lt_ε)
  refine ⟨U, hU_open, hU_cov, hU_disj, hU_ε, hU_symm_ε, ?_⟩
  refine le_trans ?_ (herg_ge.trans hsupp_mono)
  rw [EReal.coe_le_coe_iff]
  dsimp only [β, W_sum] at hsum_ent_diff hθ_hi hε'_sum ⊢
  simp only [tailPartitionJoin_def] at hsum_ent_diff hθ_hi ⊢
  linarith

/-! ### Remark 3.4: Open-Cover Entropy Continuity and Strengthened Approximation -/

/-- **Remark 3.4 (Huang–Maass–Romagnoli–Ye Lemma 9 for TDS)**: for every `M ≥ 1` and `ε > 0`,
there exists `δ > 0` depending only on `M` and `ε` such that for any topological dynamical
system `(X, T)`, any `T`-invariant Borel probability measure `μ`, and any two `M`-indexed
Borel measurable covers `U, V : Fin M → Set X` of `Set.univ` with
`∑ r : Fin M, μ.real (U r ∆ V r) < δ`,
`|openCoverMeasureEntropy T μ (Set.range U) - openCoverMeasureEntropy T μ (Set.range V)| < ε`. -/
theorem exists_delta_openCoverMeasureEntropy_sub_lt_of_symmDiff_tds {M : ℕ} (hM : 1 ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X]
      [MeasurableSpace X] [BorelSpace X] {T : X → X}, Continuous T →
      ∀ (μ : Measure X) [IsProbabilityMeasure μ], MeasurePreserving T μ μ →
      ∀ {U V : Fin M → Set X},
      (∀ r, MeasurableSet (U r)) → (∀ r, MeasurableSet (V r)) →
      (⋃ r, U r) = Set.univ → (⋃ r, V r) = Set.univ →
      ∑ r : Fin M, μ.real (U r ∆ V r) < δ →
        |openCoverMeasureEntropy T μ (Set.range U) -
          openCoverMeasureEntropy T μ (Set.range V)| < ε := by
  obtain ⟨δ, hδ, hcont⟩ := exists_delta_openCoverMeasureEntropy_sub_lt_of_symmDiff hM hε
  exact ⟨δ, hδ, fun _ μ _ hT U V hU_meas hV_meas hU_cov hV_cov hUV ↦
    hcont μ hT hU_meas hV_meas hU_cov hV_cov hUV⟩

/-- **Remark 3.4 (Strengthened Theorem 3.3 with open-cover entropy matching)**: in Theorem 3.3,
the open covers `U i : Fin (d i + 1) → Set (X i)` can additionally be chosen so that both
the individual open-cover measure entropies $h^+_{\tau_i\mu}(T_i, \mathcal{U}_i)$ and the
weighted tail-cover sum $\sum_{i=0}^m a_i h^+_\mu(T_0, \bigvee_{j \ge i} \tau_j^{-1}
\mathcal{U}_j)$ are within `ε` of the corresponding partition entropies (and hence
Romagnoli's upper cover entropies $h_{\tau_i\mu}(T_i, \mathcal{U}_i)$ and
$\sum_{i=0}^m a_i h_\mu(T_0, \bigvee_{j \ge i} \tau_j^{-1}\mathcal{U}_j)$ are bounded above by
the corresponding partition entropies plus `ε`). -/
theorem exists_openCover_localWeightedPressure_ge_and_romagnoliEntropy_close {m : ℕ}
    {X : Fin (m + 1) → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) (f : C(X 0, ℝ))
    (μ : Measure (X 0)) [IsProbabilityMeasure μ] (hμ : MeasurePreserving (T 0) μ μ)
    {d : Fin (m + 1) → ℕ} (α : ∀ i, Fin (d i) → Set (X i))
    (hα_meas : ∀ i r, MeasurableSet (α i r))
    (hα_disj : ∀ i, Pairwise (Disjoint on α i))
    (hα_cov : ∀ i, (⋃ r, α i r) = Set.univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : ∀ i, Fin (d i + 1) → Set (X i),
      (∀ i r, IsOpen (U i r)) ∧
      (∀ i, (⋃ r, U i r) = Set.univ) ∧
      (∀ i, Pairwise (Disjoint on fun r : Fin (d i) ↦ U i r.succ)) ∧
      (∀ i, (μ.map (τ i)) (U i 0) < ENNReal.ofReal ε) ∧
      (∀ i (r : Fin (d i)), (μ.map (τ i)) (α i r ∆ U i r.succ) < ENNReal.ofReal ε) ∧
      ((∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T 0) μ
          (tailPartitionJoin τ α hα_disj hα_cov i) +
        ∫ x, f x ∂μ - ε : ℝ) : EReal) ≤
        localWeightedPressure (T 0) τ a (fun i ↦ Set.range (U i)) μ.support f ∧
      (∀ i : Fin (m + 1),
        |openCoverMeasureEntropy (T i) (μ.map (τ i)) (Set.range (U i)) -
          dynamicalPartitionEntropy (T i) (μ.map (τ i))
            (indexedMeasurePartition (α i) (hα_disj i) (hα_cov i))| < ε) ∧
      |(∑ i : Fin (m + 1), a i * openCoverMeasureEntropy (T 0) μ
          (tailCoverJoin τ (fun j ↦ Set.range (U j)) i)) -
        (∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T 0) μ
          (tailPartitionJoin τ α hα_disj hα_cov i))| < ε ∧
      (∀ i : Fin (m + 1),
        romagnoliOpenCoverEntropy (T i) (μ.map (τ i)) (Set.range (U i)) <
          dynamicalPartitionEntropy (T i) (μ.map (τ i))
            (indexedMeasurePartition (α i) (hα_disj i) (hα_cov i)) + ε) ∧
      (∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) μ
          (tailCoverJoin τ (fun j ↦ Set.range (U j)) i)) <
        (∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T 0) μ
          (tailPartitionJoin τ α hα_disj hα_cov i)) + ε := by
  classical
  have ha_nn : ∀ i, 0 ≤ a i := (isValidWeights_iff.mp ha).2
  let M : ℕ := Finset.univ.sup d
  have hM : ∀ i, d i ≤ M := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  let k_real : ℝ := ((m + 1 : ℕ) : ℝ)
  have hk_pos : 0 < k_real := Nat.cast_pos.mpr (Nat.succ_pos m)
  let ε_ent : ℝ := ε / (2 * (∑ i : Fin (m + 1), a i + 1))
  have hε_ent : 0 < ε_ent := div_pos hε (mul_pos (by norm_num)
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ ha_nn i) zero_lt_one))
  choose δ_ind hδ_ind_pos hcont_ind using fun i : Fin (m + 1) ↦
    exists_delta_openCoverMeasureEntropy_sub_lt_of_symmDiff (Nat.succ_pos (d i)) hε
  let WType := fun i : Fin (m + 1) ↦ (j : {j : Fin (m + 1) // i ≤ j}) → Fin (d j.1 + 1)
  have hW_pos_card : ∀ i, 1 ≤ Fintype.card (WType i) := fun _ ↦ Fintype.card_pos_iff.mpr ⟨fun _ ↦ 0⟩
  choose δ_tail hδ_tail_pos hcont_tail using fun i : Fin (m + 1) ↦
    exists_delta_openCoverMeasureEntropy_sub_lt_of_symmDiff (hW_pos_card i) hε_ent
  let δ_ind_min : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_ind
  have hδ_ind_min_pos : 0 < δ_ind_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_ind_pos i
  let δ_tail_min : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_tail
  have hδ_tail_min_pos : 0 < δ_tail_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_tail_pos i
  let N_max : ℕ := ∏ j : Fin (m + 1), (d j + 1)
  let W_scale : ℝ := ((N_max + 2 : ℕ) : ℝ) * k_real * ((M : ℝ) + 1)
  have hW_scale_pos : 0 < W_scale := by positivity
  let ε₀ : ℝ := (1 / 2 : ℝ) * min ε
    (min (δ_ind_min / ((M : ℝ) + 1)) (δ_tail_min / W_scale))
  have hε₀_pos : 0 < ε₀ := by
    have h1 : 0 < δ_ind_min / ((M : ℝ) + 1) := div_pos hδ_ind_min_pos (by positivity)
    have h2 : 0 < δ_tail_min / W_scale := div_pos hδ_tail_min_pos hW_scale_pos
    positivity
  have hε₀_lt_ε : ε₀ < ε := by
    have hle : ε₀ ≤ (1 / 2 : ℝ) * ε :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    linarith
  obtain ⟨U, hU_open, hU_cov, hU_disj, hU₀_lt, hU_symm, hpress_ge⟩ :=
    exists_openCover_localWeightedPressure_ge hTower ha f μ hμ α hα_meas hα_disj hα_cov hε₀_pos
  have hμ_i : ∀ i : Fin (m + 1), IsProbabilityMeasure (μ.map (τ i)) := fun i ↦
    ⟨by rw [Measure.map_apply (hTower.continuous_tau i).measurable .univ, Set.preimage_univ,
      measure_univ]⟩
  have hTi_mp := measurePreserving_factor_map hTower hμ
  let α_pad : ∀ i, Fin (d i + 1) → Set (X i) := fun i ↦ padPartition (α i)
  have hα_pad_meas : ∀ i q, MeasurableSet (α_pad i q) :=
    fun i q ↦ padPartition_measurableSet (hα_meas i) q
  have hα_pad_disj : ∀ i, Pairwise (Disjoint on α_pad i) :=
    fun i ↦ padPartition_pairwiseDisjoint (hα_disj i)
  have hα_pad_cov : ∀ i, (⋃ q, α_pad i q) = Set.univ := fun i ↦ padPartition_iUnion (hα_cov i)
  have hsymm_i : ∀ i : Fin (m + 1),
      ∑ r : Fin (d i + 1), (μ.map (τ i)).real (α_pad i r ∆ U i r) ≤ ((M : ℝ) + 1) * ε₀ := by
    intro i; rw [Fin.sum_univ_succ]
    have h0 : (μ.map (τ i)).real (α_pad i 0 ∆ U i 0) ≤ ε₀ := by
      have heq : α_pad i 0 ∆ U i 0 = U i 0 := by simp [α_pad]
      rw [heq]; exact (ENNReal.toReal_lt_of_lt_ofReal (hU₀_lt i)).le
    have hsucc : ∑ r : Fin (d i), (μ.map (τ i)).real (α_pad i r.succ ∆ U i r.succ) ≤
        (d i : ℝ) * ε₀ := by
      simp only [α_pad, padPartition_succ]
      exact (Finset.sum_le_sum fun r _ ↦
        (ENNReal.toReal_lt_of_lt_ofReal (hU_symm i r)).le).trans_eq (by simp)
    have hd_le : ((d i + 1 : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (hM i)
    have hsum_le : (μ.map (τ i)).real (α_pad i 0 ∆ U i 0) +
        ∑ r : Fin (d i), (μ.map (τ i)).real (α_pad i r.succ ∆ U i r.succ) ≤
        ((d i + 1 : ℕ) : ℝ) * ε₀ := by push_cast; linarith
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hd_le hε₀_pos.le)
  have hclose_i : ∀ i : Fin (m + 1),
      |openCoverMeasureEntropy (T i) (μ.map (τ i)) (Set.range (U i)) -
        dynamicalPartitionEntropy (T i) (μ.map (τ i))
          (indexedMeasurePartition (α i) (hα_disj i) (hα_cov i))| < ε := by
    intro i
    have hlt_δ : ∑ r : Fin (d i + 1), (μ.map (τ i)).real (α_pad i r ∆ U i r) < δ_ind i := by
      have h1 : ε₀ ≤ (1 / 2 : ℝ) * (δ_ind_min / ((M : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
      have hM_pos : 0 < (M : ℝ) + 1 := by positivity
      have h2 : ((M : ℝ) + 1) * ε₀ ≤ (1 / 2 : ℝ) * δ_ind_min := by
        have := mul_le_mul_of_nonneg_left h1 hM_pos.le
        have hcancel : ((M : ℝ) + 1) * ((1 / 2 : ℝ) * (δ_ind_min / ((M : ℝ) + 1))) =
            (1 / 2 : ℝ) * δ_ind_min := by field_simp [hM_pos.ne']
        linarith
      have h3 : δ_ind_min ≤ δ_ind i := Finset.inf'_le _ (Finset.mem_univ i)
      linarith [hsymm_i i, hδ_ind_pos i]
    have hc := hcont_ind i (μ.map (τ i)) (hTi_mp i)
      (hα_pad_meas i) (fun r ↦ (hU_open i r).measurableSet) (hα_pad_cov i) (hU_cov i) hlt_δ
    have heq_α : openCoverMeasureEntropy (T i) (μ.map (τ i)) (Set.range (α_pad i)) =
        dynamicalPartitionEntropy (T i) (μ.map (τ i))
          (indexedMeasurePartition (α i) (hα_disj i) (hα_cov i)) := by
      rw [openCoverMeasureEntropy_range_indexedPartition (hTi_mp i)
        (hα_pad_meas i) (hα_pad_disj i) (hα_pad_cov i),
        indexedMeasurePartition_def, indexedFinpartition_padPartition]
    rwa [heq_α, abs_sub_comm] at hc
  have hclose_tail_i : ∀ i : Fin (m + 1),
      |openCoverMeasureEntropy (T 0) μ (tailCoverJoin τ (fun j ↦ Set.range (U j)) i) -
        dynamicalPartitionEntropy (T 0) μ (tailPartitionJoin τ α hα_disj hα_cov i)| < ε_ent := by
    intro i
    let e : Fin (Fintype.card (WType i)) ≃ WType i := (Fintype.equivFin (WType i)).symm
    let Tα : Fin (Fintype.card (WType i)) → Set (X 0) := fun u ↦ tailCell τ α_pad i (e u)
    let TU : Fin (Fintype.card (WType i)) → Set (X 0) := fun u ↦ tailCell τ U i (e u)
    have hTα_meas : ∀ u, MeasurableSet (Tα u) := fun u ↦
      tailCell_measurableSet (fun j ↦ (hTower.continuous_tau j).measurable) hα_pad_meas i (e u)
    have hTU_meas : ∀ u, MeasurableSet (TU u) := fun u ↦
      tailCell_measurableSet (fun j ↦ (hTower.continuous_tau j).measurable)
        (fun j r ↦ (hU_open j r).measurableSet) i (e u)
    have hTα_disj : Pairwise (Disjoint on Tα) := tailCell_comp_pairwiseDisjoint τ hα_pad_disj i e
    have hTα_cov : (⋃ u, Tα u) = Set.univ :=
      (e.surjective.iUnion_comp (tailCell τ α_pad i)).trans (tailCell_iUnion τ hα_pad_cov i)
    have hTU_cov : (⋃ u, TU u) = Set.univ :=
      (e.surjective.iUnion_comp (tailCell τ U i)).trans (tailCell_iUnion τ hU_cov i)
    have hlt_δ : ∑ u : Fin (Fintype.card (WType i)), μ.real (Tα u ∆ TU u) < δ_tail i := by
      rw [e.sum_comp fun w ↦ μ.real (tailCell τ α_pad i w ∆ tailCell τ U i w)]
      have h1 := sum_symmDiff_tailCell_cover_le (μ := μ)
        (fun j ↦ (hTower.continuous_tau j).measurable) hα_pad_meas
        (fun j r ↦ (hU_open j r).measurableSet) hα_pad_disj hU_disj hα_pad_cov i
      have hcard_sub_real : (Fintype.card {j : Fin (m + 1) // i ≤ j} : ℝ) ≤ k_real :=
        Nat.cast_le.mpr (card_sub_fin_le m i)
      have h2 : ∑ j : {j : Fin (m + 1) // i ≤ j}, ∑ r : Fin (d j.1 + 1),
          (μ.map (τ j.1)).real (α_pad j.1 r ∆ U j.1 r) ≤ k_real * (((M : ℝ) + 1) * ε₀) := by
        refine (Finset.sum_le_sum fun j _ ↦ hsymm_i j.1).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard_sub_real (by positivity)
      have h3 : ∑ j : {j : Fin (m + 1) // i ≤ j}, (μ.map (τ j.1)).real (U j.1 0) ≤
          k_real * (((M : ℝ) + 1) * ε₀) := by
        have h0_le : ∀ j : {j : Fin (m + 1) // i ≤ j},
            (μ.map (τ j.1)).real (U j.1 0) ≤ ((M : ℝ) + 1) * ε₀ := fun j ↦ by
          have h0 := (ENNReal.toReal_lt_of_lt_ofReal (hU₀_lt j.1)).le
          have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
          rw [Measure.real_def]
          nlinarith
        refine (Finset.sum_le_sum fun j _ ↦ h0_le j).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard_sub_real (by positivity)
      have hW_card_le : (Fintype.card (WType i) : ℝ) ≤ (N_max : ℝ) :=
        Nat.cast_le.mpr (card_tail_word_le_prod d i)
      have hε₀_le : ε₀ ≤ (1 / 2 : ℝ) * (δ_tail_min / W_scale) :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
      have hmul_le : W_scale * ε₀ ≤ (1 / 2 : ℝ) * δ_tail_min := by
        have := mul_le_mul_of_nonneg_left hε₀_le hW_scale_pos.le
        have hcancel : W_scale * ((1 / 2 : ℝ) * (δ_tail_min / W_scale)) =
            (1 / 2 : ℝ) * δ_tail_min := by field_simp [hW_scale_pos.ne']
        linarith
      have hcomb : 2 * (k_real * (((M : ℝ) + 1) * ε₀)) +
          (Fintype.card (WType i) : ℝ) * (k_real * (((M : ℝ) + 1) * ε₀)) ≤ W_scale * ε₀ := by
        have hnonneg : 0 ≤ k_real * (((M : ℝ) + 1) * ε₀) := by positivity
        have h1 : (Fintype.card (WType i) : ℝ) * (k_real * (((M : ℝ) + 1) * ε₀)) ≤
            (N_max : ℝ) * (k_real * (((M : ℝ) + 1) * ε₀)) :=
          mul_le_mul_of_nonneg_right hW_card_le hnonneg
        dsimp only [W_scale]; push_cast; linarith
      have hδ_le : δ_tail_min ≤ δ_tail i := Finset.inf'_le _ (Finset.mem_univ i)
      have hcard_nn : (0 : ℝ) ≤ Fintype.card ((j : {j : Fin (m + 1) // i ≤ j}) → Fin (d j.1 + 1)) :=
        Nat.cast_nonneg _
      nlinarith [hδ_tail_pos i]
    have hc := hcont_tail i μ hμ hTα_meas hTU_meas hTα_cov hTU_cov hlt_δ
    have hrange_TU : Set.range TU = tailCoverJoin τ (fun j ↦ Set.range (U j)) i := by
      rw [tailCoverJoin_range_eq_range_tailCell]
      exact e.surjective.range_comp (tailCell τ U i)
    have heq_Tα : openCoverMeasureEntropy (T 0) μ (Set.range Tα) =
        dynamicalPartitionEntropy (T 0) μ (tailPartitionJoin τ α hα_disj hα_cov i) := by
      rw [openCoverMeasureEntropy_range_indexedPartition hμ hTα_meas hTα_disj hTα_cov,
        indexedFinpartition_reindexed_tailCell_eq_tailJoin τ hα_pad_disj hα_pad_cov i e,
        tailPartitionJoin_padPartition]
    rwa [hrange_TU, heq_Tα, abs_sub_comm] at hc
  have hclose_tail_sum :
      |(∑ i : Fin (m + 1), a i * openCoverMeasureEntropy (T 0) μ
          (tailCoverJoin τ (fun j ↦ Set.range (U j)) i)) -
        (∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T 0) μ
          (tailPartitionJoin τ α hα_disj hα_cov i))| < ε := by
    have habs_le :
        |(∑ i : Fin (m + 1), a i * openCoverMeasureEntropy (T 0) μ
            (tailCoverJoin τ (fun j ↦ Set.range (U j)) i)) -
          (∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T 0) μ
            (tailPartitionJoin τ α hα_disj hα_cov i))| ≤
        (∑ i : Fin (m + 1), a i) * ε_ent := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (ha_nn i)]
      exact mul_le_mul_of_nonneg_left (hclose_tail_i i).le (ha_nn i)
    have hlt_half : (∑ i : Fin (m + 1), a i) * ε_ent < ε := by
      dsimp only [ε_ent]
      have hsum_nn : 0 ≤ ∑ i : Fin (m + 1), a i := Finset.sum_nonneg fun i _ ↦ ha_nn i
      rw [mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    exact habs_le.trans_lt hlt_half
  have hrom_i : ∀ i : Fin (m + 1),
      romagnoliOpenCoverEntropy (T i) (μ.map (τ i)) (Set.range (U i)) <
        dynamicalPartitionEntropy (T i) (μ.map (τ i))
          (indexedMeasurePartition (α i) (hα_disj i) (hα_cov i)) + ε := fun i ↦ by
    have hle := (hTi_mp i).romagnoliOpenCoverEntropy_le_openCoverMeasureEntropy
      (Set.finite_range (U i)) (by rintro _ ⟨r, rfl⟩; exact (hU_open i r).measurableSet)
      (by rw [isSetCover_iff, Set.sUnion_range]; exact (hU_cov i).symm.subset)
    linarith [(abs_lt.mp (hclose_i i)).2]
  have hrom_tail_sum :
      (∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) μ
          (tailCoverJoin τ (fun j ↦ Set.range (U j)) i)) <
        (∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T 0) μ
          (tailPartitionJoin τ α hα_disj hα_cov i)) + ε := by
    have hle : (∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) μ
          (tailCoverJoin τ (fun j ↦ Set.range (U j)) i)) ≤
        (∑ i : Fin (m + 1), a i * openCoverMeasureEntropy (T 0) μ
          (tailCoverJoin τ (fun j ↦ Set.range (U j)) i)) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (ha_nn i)
      rw [tailCoverJoin_range_eq_range_tailCell]
      exact hμ.romagnoliOpenCoverEntropy_le_openCoverMeasureEntropy
        (Set.finite_range (tailCell τ U i))
        (fun _ ⟨w, hw⟩ ↦ hw ▸ tailCell_measurableSet
          (fun j ↦ (hTower.continuous_tau j).measurable)
          (fun j r ↦ (hU_open j r).measurableSet) i w)
        (by rw [isSetCover_iff, Set.sUnion_range]; exact (tailCell_iUnion τ hU_cov i).symm.subset)
    linarith [(abs_lt.mp hclose_tail_sum).2]
  refine ⟨U, hU_open, hU_cov, hU_disj,
    fun i ↦ (hU₀_lt i).trans ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hε₀_lt_ε),
    fun i r ↦ (hU_symm i r).trans ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hε₀_lt_ε),
    ?_, hclose_i, hclose_tail_sum, hrom_i, hrom_tail_sum⟩
  refine le_trans ?_ hpress_ge
  rw [EReal.coe_le_coe_iff]; linarith

/-! ### Corollary 3.5: Lower Bound Half of the Weighted Variational Principle -/

/-- **Corollary 3.5 (Measure-theoretic variational inequality for weighted topological pressure)**:
for any factor tower `(X, T, τ)` of compact metric spaces, valid weight vector `a`, continuous
potential `f : C(X 0, ℝ)`, and `T 0`-invariant Borel probability measure `μ` on `X 0`,
$$\sum_{i=0}^{m} a_i h_{\tau_i\mu}(T_i) + \int f\,d\mu \le P^{\mathbf{a}}(T_0, X_0, f).$$ -/
theorem measure_entropy_add_integral_le_weightedPressure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) (f : C(X 0, ℝ))
    (μ : Measure (X 0)) [IsProbabilityMeasure μ] (hμ : MeasurePreserving (T 0) μ μ) :
    ∑ i : Fin (m + 1),
        ((ENNReal.ofReal (a i) * kolmogorovSinaiEntropy (T i) (μ.map (τ i)) : ℝ≥0∞) : EReal) +
      ((∫ x, f x ∂μ : ℝ) : EReal) ≤
      weightedPressure T τ a Set.univ f := by
  classical
  have ha_nn : ∀ i, 0 ≤ a i := (isValidWeights_iff.mp ha).2
  have hμ_i : ∀ i : Fin (m + 1), IsProbabilityMeasure (μ.map (τ i)) := fun i ↦
    ⟨by rw [Measure.map_apply (hTower.continuous_tau i).measurable .univ, Set.preimage_univ,
      measure_univ]⟩
  have hTi_mp := measurePreserving_factor_map hTower hμ
  have hpart_eps : ∀ (P : ∀ i : Fin (m + 1), Finpartition (Set.univ : Set (X i))),
      (∀ i, ∀ A ∈ (P i).parts, MeasurableSet A) →
      ∀ {ε : ℝ}, 0 < ε →
      ((∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T i) (μ.map (τ i)) (P i) +
          ∫ x, f x ∂μ - ε : ℝ) : EReal) ≤
        weightedPressure T τ a Set.univ f := by
    intro P hP ε hε
    let d : Fin (m + 1) → ℕ := fun i ↦ (P i).parts.card
    let e : ∀ i : Fin (m + 1), Fin (d i) ≃ (P i).parts := fun i ↦
      (Fintype.equivFinOfCardEq (Fintype.card_coe (P i).parts)).symm
    let α : ∀ i, Fin (d i) → Set (X i) := fun i r ↦ (e i r).1
    have hα_meas : ∀ i r, MeasurableSet (α i r) := fun i r ↦ hP i _ (e i r).2
    have hα_disj : ∀ i, Pairwise (Disjoint on α i) := fun i r₁ r₂ hne ↦
      (P i).disjoint (e i r₁).2 (e i r₂).2 fun h ↦ hne ((e i).injective (Subtype.ext h))
    have hα_cov : ∀ i, (⋃ r, α i r) = Set.univ := fun i ↦ Set.eq_univ_of_forall fun x ↦ by
      have hsup : (⋃ A ∈ (P i).parts, A) = Set.univ := by
        simpa [Finset.sup_id_set_eq_sUnion] using (P i).sup_parts
      obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨(e i).symm ⟨A, hA⟩, by simpa [α] using hxA⟩
    have hP_eq : ∀ i, indexedMeasurePartition (α i) (hα_disj i) (hα_cov i) = P i := fun i ↦ by
      ext A
      simp only [indexedMeasurePartition_def, mem_parts_indexedFinpartition_iff]
      refine ⟨fun ⟨_, r, hr⟩ ↦ hr ▸ (e i r).2,
        fun hA ↦ ⟨(P i).ne_bot hA, (e i).symm ⟨A, hA⟩, by simp [α]⟩⟩
    have hdyn_le : ∑ i : Fin (m + 1),
        a i * dynamicalPartitionEntropy (T i) (μ.map (τ i)) (P i) ≤
        ∑ i : Fin (m + 1),
          a i * dynamicalPartitionEntropy (T 0) μ (tailPartitionJoin τ α hα_disj hα_cov i) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (ha_nn i)
      have hτ_mp : MeasurePreserving (τ i) μ (μ.map (τ i)) :=
        ⟨(hTower.continuous_tau i).measurable, rfl⟩
      rw [(hTi_mp i).dynamicalPartitionEntropy_semiconj hτ_mp (hTower.semiconj_tau i) (hP i),
        ← hP_eq i]
      let Q_pre := (indexedMeasurePartition (α i) (hα_disj i) (hα_cov i)).preimage (τ i)
      have htail_le : tailPartitionJoin τ α hα_disj hα_cov i ≤ Q_pre := by
        dsimp only [Q_pre]
        rw [tailPartitionJoin_def, Finpartition.tailJoin_def, ← towerPullbackPartition_def]
        exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)
      have htail_meas : ∀ A ∈ (tailPartitionJoin τ α hα_disj hα_cov i).parts, MeasurableSet A := by
        rw [tailPartitionJoin_def, Finpartition.tailJoin_def]
        generalize Finset.univ.filter (i ≤ ·) = S
        induction S using Finset.induction with
        | empty =>
          intro A hA
          rw [Finset.inf_empty] at hA
          obtain rfl := Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hA)
          exact MeasurableSet.univ
        | @insert j S _ ih =>
          intro A hA
          rw [Finset.inf_insert, Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hA
          obtain ⟨_, ⟨B, C⟩, hBC, rfl⟩ := hA
          rw [Finset.mem_product] at hBC
          rw [towerPullbackPartition_def, indexedMeasurePartition_def,
            Finpartition.mem_parts_preimage_iff] at hBC
          obtain ⟨⟨_, D, hD, rfl⟩, hC⟩ := hBC
          exact ((hTower.continuous_tau j).measurable
            (measurableSet_of_mem_indexedFinpartition (hα_meas j) hD)).inter (ih C hC)
      rw [dynamicalPartitionEntropy_def, dynamicalPartitionEntropy_def]
      refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
      rintro _ ⟨n, hn, rfl⟩
      have hbdd : BddBelow ((fun k : ℕ ↦
          partitionEntropy μ (Q_pre.dynamicalRefinement (T 0) k) / (k : ℝ)) '' Set.Ici 1) :=
        ⟨0, by
          rintro _ ⟨k, _, rfl⟩
          exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg k)⟩
      refine (csInf_le hbdd ⟨n, hn, rfl⟩).trans
        (div_le_div_of_nonneg_right (partitionEntropy_anti
          (fun _ ↦ (tailPartitionJoin τ α hα_disj hα_cov i).measurableSet_of_mem_dynamicalRefinement
            htail_meas hμ.measurable n) ?_)
          (Nat.cast_nonneg n))
      clear hn
      induction n with
      | zero => simp [Finpartition.dynamicalRefinement_zero]
      | succ n ih =>
        rw [Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ]
        exact inf_le_inf htail_le (Finpartition.preimage_mono ih (T 0))
    obtain ⟨U, hU_open, hU_cov, _, _, _, hloc_ge⟩ :=
      exists_openCover_localWeightedPressure_ge hTower ha f μ hμ α hα_meas hα_disj hα_cov hε
    have hmono := localWeightedPressure_mono_subset (T 0) τ a (fun i ↦ Set.range (U i))
      (Set.subset_univ μ.support) f
    have hle_wp := localWeightedPressure_le_weightedPressure hTower a (𝒰 := fun i ↦ Set.range (U i))
      (by rintro i _ ⟨r, rfl⟩; exact hU_open i r)
      (fun i ↦ by rw [isSetCover_iff, Set.sUnion_range]; exact (hU_cov i).symm.subset)
      Set.univ f
    refine (EReal.coe_le_coe_iff.mpr ?_).trans (hloc_ge.trans (hmono.trans hle_wp))
    linarith
  have htriv_P : ∀ i : Fin (m + 1),
      ∀ A ∈ (⊤ : Finpartition (Set.univ : Set (X i))).parts, MeasurableSet A := fun i A hA ↦ by
    obtain rfl := Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hA)
    exact MeasurableSet.univ
  generalize hW : weightedPressure T τ a Set.univ f = W at hpart_eps ⊢
  induction W using EReal.rec with
  | bot =>
    have hbot := hpart_eps (fun _ ↦ ⊤) htriv_P zero_lt_one
    exact absurd hbot (not_le_of_gt (EReal.bot_lt_coe _))
  | top => exact le_top
  | coe r =>
    have hpart_le : ∀ (P : ∀ i : Fin (m + 1), Finpartition (Set.univ : Set (X i))),
        (∀ i, ∀ A ∈ (P i).parts, MeasurableSet A) →
        ∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T i) (μ.map (τ i)) (P i) +
          ∫ x, f x ∂μ ≤ r := by
      intro P hP
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := EReal.coe_le_coe_iff.mp (hpart_eps P hP hε)
      linarith
    have hW_ge_int : ∫ x, f x ∂μ ≤ r := by
      have h0 := hpart_le (fun _ ↦ ⊤) htriv_P
      simp only [dynamicalPartitionEntropy_top, mul_zero, Finset.sum_const_zero, zero_add] at h0
      exact h0
    rw [← coe_ennreal_finset_sum]
    have hsum_enn : ∑ i : Fin (m + 1), ENNReal.ofReal (a i) *
        kolmogorovSinaiEntropy (T i) (μ.map (τ i)) ≤
        ENNReal.ofReal (r - ∫ x, f x ∂μ) := by
      simp_rw [kolmogorovSinaiEntropy_def, ENNReal.mul_iSup]
      refine finset_sum_iSup₂_le_of_forall Finset.univ
        (P := fun i (P_i : Finpartition (Set.univ : Set (X i))) ↦
          ∀ A ∈ P_i.parts, MeasurableSet A)
        (fun i ↦ ⟨⊤, htriv_P i⟩)
        (fun i P_i _ ↦
          ENNReal.ofReal (a i) * ENNReal.ofReal (dynamicalPartitionEntropy (T i) (μ.map (τ i)) P_i))
        fun P hP ↦ ?_
      have hb := hpart_le P hP
      have hterm_eq : ∀ i : Fin (m + 1),
          ENNReal.ofReal (a i) *
              ENNReal.ofReal (dynamicalPartitionEntropy (T i) (μ.map (τ i)) (P i)) =
            ENNReal.ofReal (a i * dynamicalPartitionEntropy (T i) (μ.map (τ i)) (P i)) :=
        fun i ↦ (ENNReal.ofReal_mul (ha_nn i)).symm
      simp_rw [hterm_eq]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        mul_nonneg (ha_nn i) (dynamicalPartitionEntropy_nonneg _ _)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hr_sub_nn : 0 ≤ r - ∫ x, f x ∂μ := sub_nonneg.mpr hW_ge_int
    calc ((∑ i : Fin (m + 1), ENNReal.ofReal (a i) *
            kolmogorovSinaiEntropy (T i) (μ.map (τ i)) : ℝ≥0∞) : EReal) +
          ((∫ x, f x ∂μ : ℝ) : EReal)
        ≤ ((ENNReal.ofReal (r - ∫ x, f x ∂μ) : ℝ≥0∞) : EReal) +
            ((∫ x, f x ∂μ : ℝ) : EReal) :=
          add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hsum_enn) _
      _ = ((r - ∫ x, f x ∂μ : ℝ) : EReal) + ((∫ x, f x ∂μ : ℝ) : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hr_sub_nn]
      _ = (r : EReal) := by rw [← EReal.coe_add]; congr 1; ring

/-- **Corollary 3.5 (Supremum form of the lower variational inequality)**:
$$\sup_{\mu \in M(X_0, T_0)} \Bigl(\sum_{i=0}^{m} a_i h_{\tau_i\mu}(T_i) + \int f\,d\mu\Bigr)
  \le P^{\mathbf{a}}(T_0, X_0, f).$$ -/
theorem iSup_measure_entropy_add_integral_le_weightedPressure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) (f : C(X 0, ℝ)) :
    (⨆ (μ : Measure (X 0)) (_ : IsProbabilityMeasure μ) (_ : MeasurePreserving (T 0) μ μ),
      ∑ i : Fin (m + 1),
        ((ENNReal.ofReal (a i) * kolmogorovSinaiEntropy (T i) (μ.map (τ i)) : ℝ≥0∞) : EReal) +
      ((∫ x, f x ∂μ : ℝ) : EReal)) ≤
      weightedPressure T τ a Set.univ f :=
  iSup₂_le fun μ _ ↦ iSup_le fun hμ ↦
    measure_entropy_add_integral_le_weightedPressure hTower ha f μ hμ

end Papers.arxiv_2307_08021

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alice Contat, Nicolas Curien, Perrine Lacroix, Etienne Lasalle, and Vincent Rivoirard,
"Eve, Adam and the Preferential Attachment Tree", arXiv:2303.04752,
https://arxiv.org/abs/2303.04752 (also published in Probability Theory and Related Fields, 2024,
DOI: https://doi.org/10.1007/s00440-023-01253-1). Original paper copyright (c) 2023 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2303_04752.DegreeTails
public import Papers.arxiv_2303_04752.LimitLaws

/-!
# Uniform Upper Deviations for Renormalized Degrees (Lemma 3.2)

Formalization of Lemma 3.2 (`\label{lem:dev_degree}`, lines 455–594 of
`adam_BA.tex`) and the deterministic packet-size reduction on the
good degree event (`\label{sec:size}`, lines 598–633):

- `lem_dev_degree` (**Lemma 3.2**, `\label{lem:dev_degree}`): there exists `Cst > 0` such that
  for every `i ≥ 1` and every `A > 8`,
  `baMeasure.real {ω | ∃ n ≥ i, A / √i ≤ baRenormDegree ω i n} ≤ Cst * exp(-A^(2/3) / Cst)`.
- `baAlpha_le_two_sqrt`: elementary bound `α_n ≤ 2 √n` for all `n ≥ 2`.
- `measureReal_baDegreeGoodSet_compl_le`: union bound showing the good event
  `∀ i ≥ 1, ∀ n ≥ i, D_i(n) < (i / ε)^(3 η₁ / 2) / √i` fails with probability at most
  `(1 / 2) * ε^(1 - η)` for sufficiently small `ε > 0`.
- `packet_card_le_two_plus_two_sum_of_good`: on the good event, for every `n ≥ 1`,
  `|(baTheoremPacket ε (baTree ω n))| ≤ 2 + 2 * ∑_{2 ≤ b ≤ M} packetEdgeIndic ε η' b ω`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_04752

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped ENNReal NNReal Topology Function

/-! ### 1. First-hitting stopping decomposition and Lemma 3.2 (`\label{lem:dev_degree}`) -/

section Lemma32

private lemma cond_limit_degree_ge_eighth {i k m : ℕ} {A : ℝ}
    (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k) (hm1 : 1 ≤ m) (hmk : m < 2 * (k - 1))
    (hA : 8 < A) (hm_low : (A / Real.sqrt i) * (Real.sqrt Real.pi * baAlpha k) ≤ (m : ℝ))
    {E : Set BAHistory} (hE_fil : MeasurableSet[baFiltration (k - 1)] E)
    (hE_sub : E ⊆ {ω : BAHistory | baDegree ω i k = m}) :
    (1 / 8 : ℝ) * baMeasure.real E ≤
      baMeasure.real (E ∩ {ω : BAHistory | A / (4 * Real.sqrt i) ≤ baLimitDegree i ω}) := by
  by_cases hE0 : baMeasure.real E = 0
  · rw [hE0, mul_zero]
    exact measureReal_nonneg
  · have hpos : 0 < baMeasure.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hE0)
    have hlaw := cond_map_baLimitDegree_eq_of_subset hk hi1 hik hm1 hmk hE_fil hE_sub hpos
    let S : Set ℝ := {x : ℝ | A / (4 * Real.sqrt i) ≤ x}
    have hS_meas : MeasurableSet S := measurableSet_le measurable_const measurable_id
    have hE_meas : MeasurableSet E := baFiltration.le (k - 1) E hE_fil
    have hcond_eq : (baMeasure.restrict E)[| E] =
        (ENNReal.ofReal (baMeasure.real E))⁻¹ • (baMeasure.restrict E) := by
      rw [ProbabilityTheory.cond, Measure.restrict_apply_self, Measure.restrict_restrict hE_meas,
        Set.inter_self, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top baMeasure E)]
    have hev := congrArg (fun μ : Measure ℝ ↦ μ.real S) hlaw
    rw [map_measureReal_apply (measurable_baLimitDegree i) hS_meas,
      map_measureReal_apply (by fun_prop) hS_meas, hcond_eq] at hev
    simp only [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, Measure.restrict_apply' hE_meas] at hev
    rw [← measureReal_def, ← measureReal_def, ← measureReal_def] at hev
    have hpz := target_cond_limit_degree_paley_zygmund hk hi1 hik hm1 hmk hA hm_low
    have hpre_lhs : baLimitDegree i ⁻¹' S ∩ E =
        E ∩ {ω : BAHistory | A / (4 * Real.sqrt i) ≤ baLimitDegree i ω} := by
      ext ω; simp [S, and_comm]
    have hpre_rhs :
        (fun p : ℝ × ℝ ↦ (1 - p.1) * p.2) ⁻¹' S =
          {p : ℝ × ℝ | A / (4 * Real.sqrt i) ≤ (1 - p.1) * p.2} := rfl
    rw [hpre_lhs, hpre_rhs] at hev
    have hmul : (1 / 8 : ℝ) * baMeasure.real E ≤
        ((betaMeasure (2 * ((k : ℝ) - 1) - m) m).prod (ggMeasure (2 * (k : ℝ) - 1) 2)).real
            {p : ℝ × ℝ | A / (4 * Real.sqrt i) ≤ (1 - p.1) * p.2} * baMeasure.real E :=
      mul_le_mul_of_nonneg_right hpz hpos.le
    rw [← hev, ENNReal.toReal_ofReal hpos.le, mul_right_comm, inv_mul_cancel₀ hpos.ne',
      one_mul] at hmul
    exact hmul

private def devFirstHit (i : ℕ) (A : ℝ) (k : ℕ) : Set BAHistory :=
  if max i 2 ≤ k then
    {ω : BAHistory |
      A / Real.sqrt i ≤ baRenormDegree ω i k ∧
        ∀ l, max i 2 ≤ l → l < k → baRenormDegree ω i l < A / Real.sqrt i}
  else ∅

private lemma measurableSet_devFirstHit (i : ℕ) (A : ℝ) (k : ℕ) :
    MeasurableSet[baFiltration (k - 1)] (devFirstHit i A k) := by
  dsimp [devFirstHit]
  split_ifs with hk
  · have heq :
        {ω : BAHistory |
          A / Real.sqrt i ≤ baRenormDegree ω i k ∧
            ∀ l, max i 2 ≤ l → l < k → baRenormDegree ω i l < A / Real.sqrt i} =
        {ω : BAHistory | A / Real.sqrt i ≤ baRenormDegree ω i k} ∩
          ⋂ l ∈ Finset.Ico (max i 2) k,
            {ω : BAHistory | baRenormDegree ω i l < A / Real.sqrt i} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ico, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun l hl ↦ h2 l hl.1 hl.2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun l hl1 hl2 ↦ h2 l ⟨hl1, hl2⟩⟩⟩
    rw [heq]
    refine (measurableSet_le measurable_const
      (stronglyMeasurable_baRenormDegree i k (by omega)).measurable).inter
        (Finset.measurableSet_biInter (Finset.Ico (max i 2) k) fun l hl ↦ ?_)
    have hlb := Finset.mem_Ico.1 hl
    exact baFiltration.mono (by omega) _
      (measurableSet_lt (stronglyMeasurable_baRenormDegree i l (by omega)).measurable
        measurable_const)
  · exact @MeasurableSet.empty _ (baFiltration (k - 1))

private lemma pairwise_disjoint_devFirstHit (i : ℕ) (A : ℝ) :
    Pairwise (Disjoint on devFirstHit i A) := by
  intro k₁ k₂ hne
  dsimp [Function.onFun]
  rw [Set.disjoint_left]
  intro ω h1 h2
  dsimp [devFirstHit] at h1 h2
  split_ifs at h1 h2 with hk₁ hk₂
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_le_of_gt (h2.2 k₁ hk₁ hlt) h1.1
    · exact not_le_of_gt (h1.2 k₂ hk₂ hgt) h2.1
  · exact h2
  · exact h1
  · exact h1

private lemma exists_renorm_ge_eq_iUnion_devFirstHit {i : ℕ} (hi1 : 1 ≤ i) {A : ℝ} (hA : 0 < A) :
    {ω : BAHistory | ∃ n ≥ i, A / Real.sqrt i ≤ baRenormDegree ω i n} =
      ⋃ k : ℕ, devFirstHit i A k := by
  classical
  ext ω
  simp only [Set.mem_iUnion, devFirstHit, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hni, hnA⟩
    have hn2 : max i 2 ≤ n := by
      by_cases hn1 : n = 1
      · have hi_eq : i = 1 := by omega
        subst hi_eq hn1
        simp [baRenormDegree_def, baDegree_one_one] at hnA
        linarith
      · omega
    have hex : ∃ m, max i 2 ≤ m ∧ A / Real.sqrt i ≤ baRenormDegree ω i m := ⟨n, hn2, hnA⟩
    let k := Nat.find hex
    have hk := Nat.find_spec hex
    refine ⟨k, ?_⟩
    rw [ite_eq_left hk.1]
    refine ⟨hk.2, fun l hl1 hlk ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    exact Nat.find_min hex hlk ⟨hl1, hnot⟩
  · rintro ⟨k, hk⟩
    split_ifs at hk with hk2
    · exact ⟨k, le_trans (le_max_left i 2) hk2, hk.1⟩
    · exact hk.elim

private lemma devFirstHit_step_bound {i : ℕ} (hi1 : 1 ≤ i) {A : ℝ} (hA : 8 < A) (k : ℕ) :
    (1 / 8 : ℝ) * baMeasure.real (devFirstHit i A k) ≤
      baMeasure.real
        (devFirstHit i A k ∩ {ω : BAHistory | A / (4 * Real.sqrt i) ≤ baLimitDegree i ω}) := by
  by_cases hk : max i 2 ≤ k
  · have hk2 : 2 ≤ k := le_trans (le_max_right i 2) hk
    have hik : i ≤ k := le_trans (le_max_left i 2) hk
    let Mset : Finset ℕ := (Finset.Icc 1 (k - 1)).filter fun m ↦
      (A / Real.sqrt i) * (Real.sqrt Real.pi * baAlpha k) ≤ (m : ℝ)
    let Fkm : ℕ → Set BAHistory := fun m ↦ devFirstHit i A k ∩ {ω : BAHistory | baDegree ω i k = m}
    have hFkm_fil : ∀ m, MeasurableSet[baFiltration (k - 1)] (Fkm m) := fun m ↦
      (measurableSet_devFirstHit i A k).inter (by
        have heq : {ω : BAHistory | baDegree ω i k = m} =
            (fun ω ↦ (baDegree ω i k : ℝ)) ⁻¹' {(m : ℝ)} := by
          ext ω; simp [Nat.cast_inj]
        rw [heq]
        exact (stronglyMeasurable_baDegree i k (by omega)).measurable
          (measurableSet_singleton (m : ℝ)))
    have hFkm_meas : ∀ m, MeasurableSet (Fkm m) := fun m ↦ baFiltration.le (k - 1) _ (hFkm_fil m)
    have hpart : devFirstHit i A k = ⋃ m ∈ Mset, Fkm m := by
      ext ω
      simp only [Set.mem_iUnion, Fkm, Set.mem_inter_iff, Finset.mem_filter, Finset.mem_Icc,
        Set.mem_ofPred_eq, Mset]
      constructor
      · intro hF
        have hF' :
            A / Real.sqrt i ≤ baRenormDegree ω i k ∧
              ∀ l, max i 2 ≤ l → l < k → baRenormDegree ω i l < A / Real.sqrt i := by
          simpa [devFirstHit, hk] using hF
        have hba_pos : 0 < baAlpha k := baAlpha_pos k
        have hden : 0 < baAlpha k * Real.sqrt Real.pi :=
          mul_pos hba_pos (Real.sqrt_pos.2 Real.pi_pos)
        have hthr : (A / Real.sqrt i) * (Real.sqrt Real.pi * baAlpha k) ≤ (baDegree ω i k : ℝ) := by
          have h1 := hF'.1
          rw [baRenormDegree_def, le_div_iff₀ hden] at h1
          calc (A / Real.sqrt i) * (Real.sqrt Real.pi * baAlpha k)
            _ = (A / Real.sqrt i) * (baAlpha k * Real.sqrt Real.pi) := by ring
            _ ≤ (baDegree ω i k : ℝ) := h1
        have hm1 : 1 ≤ baDegree ω i k := by
          have hpos_m : (0 : ℝ) < (baDegree ω i k : ℝ) := lt_of_lt_of_le (by positivity) hthr
          exact Nat.cast_pos.1 hpos_m
        have hmk1 : baDegree ω i k ≤ k - 1 := baDegree_le ω hi1 (by omega)
        exact ⟨baDegree ω i k, ⟨⟨hm1, hmk1⟩, hthr⟩, hF, rfl⟩
      · rintro ⟨_, _, hF, _⟩
        exact hF
    have hdisj : (↑Mset : Set ℕ).PairwiseDisjoint Fkm := by
      intro m₁ _ m₂ _ hne
      dsimp [Function.onFun]
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hsum1 : baMeasure.real (devFirstHit i A k) = ∑ m ∈ Mset, baMeasure.real (Fkm m) := by
      rw [hpart]
      exact measureReal_biUnion_finset hdisj fun m _ ↦ hFkm_meas m
    let LimHit : Set BAHistory := {ω : BAHistory | A / (4 * Real.sqrt i) ≤ baLimitDegree i ω}
    have hLim_meas : MeasurableSet LimHit :=
      measurableSet_le measurable_const (measurable_baLimitDegree i)
    have hpart2 : devFirstHit i A k ∩ LimHit = ⋃ m ∈ Mset, (Fkm m ∩ LimHit) := by
      rw [hpart, Set.iUnion₂_inter]
    have hdisj2 : (↑Mset : Set ℕ).PairwiseDisjoint (fun m ↦ Fkm m ∩ LimHit) :=
      fun m₁ hm₁ m₂ hm₂ hne ↦
        (hdisj hm₁ hm₂ hne).mono Set.inter_subset_left Set.inter_subset_left
    have hsum2 :
        baMeasure.real (devFirstHit i A k ∩ LimHit) =
          ∑ m ∈ Mset, baMeasure.real (Fkm m ∩ LimHit) := by
      rw [hpart2]
      exact measureReal_biUnion_finset hdisj2 fun m _ ↦ (hFkm_meas m).inter hLim_meas
    rw [hsum1, hsum2, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm_mem := Finset.mem_filter.1 hm
    have hm_icc := Finset.mem_Icc.1 hm_mem.1
    exact cond_limit_degree_ge_eighth hk2 hi1 hik hm_icc.1 (by omega) hA hm_mem.2
      (hFkm_fil m) Set.inter_subset_right
  · have hemp : devFirstHit i A k = ∅ := by simp [devFirstHit, hk]
    rw [hemp, measureReal_empty, mul_zero]
    exact measureReal_nonneg

private lemma dev_stopping_bound {i : ℕ} (hi1 : 1 ≤ i) {A : ℝ} (hA : 8 < A) :
    (1 / 8 : ℝ) * baMeasure.real {ω : BAHistory | ∃ n ≥ i, A / Real.sqrt i ≤ baRenormDegree ω i n} ≤
      baMeasure.real {ω : BAHistory | (A / 4) / Real.sqrt i ≤ baLimitDegree i ω} := by
  let LimHit : Set BAHistory := {ω : BAHistory | A / (4 * Real.sqrt i) ≤ baLimitDegree i ω}
  have hLim_meas : MeasurableSet LimHit :=
    measurableSet_le measurable_const (measurable_baLimitDegree i)
  have hfin : ∀ N : ℕ,
      (1 / 8 : ℝ) * baMeasure.real (⋃ k ∈ Finset.range N, devFirstHit i A k) ≤
        baMeasure.real LimHit := by
    intro N
    have hsum1 : baMeasure.real (⋃ k ∈ Finset.range N, devFirstHit i A k) =
        ∑ k ∈ Finset.range N, baMeasure.real (devFirstHit i A k) :=
      measureReal_biUnion_finset
        ((pairwise_disjoint_devFirstHit i A).set_pairwise (↑(Finset.range N)))
        fun k _ ↦ baFiltration.le (k - 1) _ (measurableSet_devFirstHit i A k)
    have hdisj2 :
        (↑(Finset.range N) : Set ℕ).PairwiseDisjoint (fun k ↦ devFirstHit i A k ∩ LimHit) :=
      fun k₁ _ k₂ _ hne ↦
        ((pairwise_disjoint_devFirstHit i A) hne).mono Set.inter_subset_left Set.inter_subset_left
    have hsum2 :
        baMeasure.real (⋃ k ∈ Finset.range N, (devFirstHit i A k ∩ LimHit)) =
          ∑ k ∈ Finset.range N, baMeasure.real (devFirstHit i A k ∩ LimHit) :=
      measureReal_biUnion_finset hdisj2 fun k _ ↦
        (baFiltration.le (k - 1) _ (measurableSet_devFirstHit i A k)).inter hLim_meas
    calc (1 / 8 : ℝ) * baMeasure.real (⋃ k ∈ Finset.range N, devFirstHit i A k)
      _ = ∑ k ∈ Finset.range N, ((1 / 8 : ℝ) * baMeasure.real (devFirstHit i A k)) := by
          rw [hsum1, Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range N, baMeasure.real (devFirstHit i A k ∩ LimHit) :=
          Finset.sum_le_sum fun k _ ↦ devFirstHit_step_bound hi1 hA k
      _ = baMeasure.real (⋃ k ∈ Finset.range N, (devFirstHit i A k ∩ LimHit)) := hsum2.symm
      _ ≤ baMeasure.real LimHit :=
          measureReal_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)
  let s : ℕ → Set BAHistory := fun N ↦ ⋃ k ∈ Finset.range N, devFirstHit i A k
  have hs_mono : Monotone s := fun _ _ hab ↦
    Set.biUnion_subset_biUnion_left (Finset.range_mono hab)
  have hs_union : (⋃ N : ℕ, s N) = ⋃ k : ℕ, devFirstHit i A k := by
    ext ω
    simp only [s, Set.mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨N, k, _, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, h⟩⟩
  have htend : Tendsto (fun N ↦ (1 / 8 : ℝ) * baMeasure.real (s N)) atTop
      (nhds ((1 / 8 : ℝ) *
        baMeasure.real {ω : BAHistory | ∃ n ≥ i, A / Real.sqrt i ≤ baRenormDegree ω i n})) := by
    rw [exists_renorm_ge_eq_iUnion_devFirstHit hi1 (by linarith), ← hs_union]
    have h1 := (ENNReal.tendsto_toReal (measure_ne_top baMeasure _)).comp
      (tendsto_measure_iUnion_atTop hs_mono)
    exact h1.const_mul (1 / 8 : ℝ)
  have heq_set :
      {ω : BAHistory | (A / 4) / Real.sqrt i ≤ baLimitDegree i ω} = LimHit := by
    ext ω
    simp only [LimHit, Set.mem_ofPred_eq, div_div, mul_comm 4 (Real.sqrt i)]
  rw [heq_set]
  exact le_of_tendsto' htend hfin

/-- **Lemma 3.2 (`\label{lem:dev_degree}`)**: there exists `Cst > 0` such that for every `i ≥ 1`
and every `A > 8`,
`baMeasure.real {ω | ∃ n ≥ i, A / √i ≤ baRenormDegree ω i n} ≤ Cst * exp(-A^(2/3) / Cst)`. -/
theorem lem_dev_degree :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (i : ℕ) (A : ℝ), 1 ≤ i → 8 < A →
      baMeasure.real {ω : BAHistory | ∃ n ≥ i, A / Real.sqrt i ≤ baRenormDegree ω i n} ≤
        Cst * Real.exp (-(A ^ ((2 : ℝ) / 3) / Cst)) := by
  obtain ⟨C₀, hC₀, htail2⟩ := target_limit_degree_tail_le
  refine ⟨max 100 (8 * C₀), by positivity, fun i A hi1 hA ↦ ?_⟩
  let Cst : ℝ := max 100 (8 * C₀)
  have hCst100 : (100 : ℝ) ≤ Cst := le_max_left 100 (8 * C₀)
  have hCst8 : 8 * C₀ ≤ Cst := le_max_right 100 (8 * C₀)
  by_cases hA32 : A ≤ 32
  · have hrpow : A ^ ((2 : ℝ) / 3) ≤ 32 ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (by linarith) hA32 (by positivity)
    have h32 : (32 : ℝ) ^ ((2 : ℝ) / 3) ≤ 16 := by
      have h64 : (32 : ℝ) ^ ((2 : ℝ) / 3) ≤ ((4 : ℝ) ^ (3 : ℝ)) ^ ((2 : ℝ) / 3) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        norm_num
      rw [← Real.rpow_mul (by positivity)] at h64
      norm_num at h64
      exact h64
    have hexp_arg : -(16 / Cst) ≤ -(A ^ ((2 : ℝ) / 3) / Cst) := by
      refine neg_le_neg (div_le_div_of_nonneg_right ?_ (by positivity))
      linarith
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(A ^ ((2 : ℝ) / 3) / Cst)) := by
      have h1 : -(16 / Cst) + 1 ≤ Real.exp (-(16 / Cst)) := Real.add_one_le_exp _
      have h2 : 16 / Cst ≤ 16 / 100 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hCst100
      exact (by linarith : (1 / 2 : ℝ) ≤ -(16 / Cst) + 1).trans
        (h1.trans (Real.exp_le_exp.2 hexp_arg))
    calc baMeasure.real {ω : BAHistory | ∃ n ≥ i, A / Real.sqrt i ≤ baRenormDegree ω i n}
      _ ≤ 1 := measureReal_le_one
      _ ≤ 100 * (1 / 2 : ℝ) := by norm_num
      _ ≤ Cst * Real.exp (-(A ^ ((2 : ℝ) / 3) / Cst)) := by nlinarith
  · push Not at hA32
    have hA' : 8 < A / 4 := by linarith
    have hstop := dev_stopping_bound hi1 hA
    have hexp_cmp :
        Real.exp (-((A / 4) ^ ((2 : ℝ) / 3) / 4)) ≤ Real.exp (-(A ^ ((2 : ℝ) / 3) / Cst)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [Real.div_rpow (by linarith) (by positivity), div_div]
      have h4pow : (4 : ℝ) ^ ((2 : ℝ) / 3) * 4 ≤ 16 := by
        have h1 : (4 : ℝ) ^ ((2 : ℝ) / 3) ≤ (4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [Real.rpow_one] at h1
        linarith
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _)
        (by positivity) (by linarith)
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · have hS : MeasurableSet {x : ℝ | (A / 4) / Real.sqrt (1 : ℕ) ≤ x} :=
        measurableSet_le measurable_const measurable_id
      have hlaw1 := congrArg (fun μ : Measure ℝ ↦ μ.real {x : ℝ | (A / 4) / Real.sqrt (1 : ℕ) ≤ x})
        law_baLimitDegree_one_eq
      rw [map_measureReal_apply (measurable_baLimitDegree 1) hS,
        map_measureReal_apply (by fun_prop) hS] at hlaw1
      have htail1 := target_limit_degree_tail_le_one hA'
      have hpre1 : baLimitDegree 1 ⁻¹' {x : ℝ | (A / 4) / Real.sqrt (1 : ℕ) ≤ x} =
          {ω : BAHistory | (A / 4) / Real.sqrt (1 : ℕ) ≤ baLimitDegree 1 ω} := rfl
      have hpre2 : (fun p : ℝ × ℝ ↦ (1 - p.1) * p.2) ⁻¹'
          {x : ℝ | (A / 4) / Real.sqrt (1 : ℕ) ≤ x} =
          {p : ℝ × ℝ | (A / 4) / Real.sqrt (1 : ℕ) ≤ (1 - p.1) * p.2} := rfl
      rw [hpre1, hpre2] at hlaw1
      calc baMeasure.real {ω : BAHistory | ∃ n ≥ 1, A / Real.sqrt (1 : ℕ) ≤ baRenormDegree ω 1 n}
        _ ≤ 8 * baMeasure.real
              {ω : BAHistory | (A / 4) / Real.sqrt (1 : ℕ) ≤ baLimitDegree 1 ω} := by linarith
        _ ≤ 8 * (9 * Real.exp (-((A / 4) ^ ((2 : ℝ) / 3) / 4))) := by linarith
        _ ≤ 100 * Real.exp (-(A ^ ((2 : ℝ) / 3) / Cst)) := by
            nlinarith [Real.exp_pos (-((A / 4) ^ ((2 : ℝ) / 3) / 4))]
        _ ≤ Cst * Real.exp (-(A ^ ((2 : ℝ) / 3) / Cst)) :=
            mul_le_mul_of_nonneg_right hCst100 (Real.exp_nonneg _)
    · have hS : MeasurableSet {x : ℝ | (A / 4) / Real.sqrt i ≤ x} :=
        measurableSet_le measurable_const measurable_id
      have hlaw2 := congrArg (fun μ : Measure ℝ ↦ μ.real {x : ℝ | (A / 4) / Real.sqrt i ≤ x})
        (law_baLimitDegree_eq hi2)
      rw [map_measureReal_apply (measurable_baLimitDegree i) hS,
        map_measureReal_apply (by fun_prop) hS] at hlaw2
      have ht2 := htail2 i (A / 4) hi2 hA'
      have hpre1 : baLimitDegree i ⁻¹' {x : ℝ | (A / 4) / Real.sqrt i ≤ x} =
          {ω : BAHistory | (A / 4) / Real.sqrt i ≤ baLimitDegree i ω} := rfl
      have hpre2 : (fun p : ℝ × ℝ ↦ (1 - p.1) * p.2) ⁻¹'
          {x : ℝ | (A / 4) / Real.sqrt i ≤ x} =
          {p : ℝ × ℝ | (A / 4) / Real.sqrt i ≤ (1 - p.1) * p.2} := rfl
      rw [hpre1, hpre2] at hlaw2
      calc baMeasure.real {ω : BAHistory | ∃ n ≥ i, A / Real.sqrt i ≤ baRenormDegree ω i n}
        _ ≤ 8 * baMeasure.real {ω : BAHistory | (A / 4) / Real.sqrt i ≤ baLimitDegree i ω} := by
            linarith
        _ ≤ (8 * C₀) * Real.exp (-((A / 4) ^ ((2 : ℝ) / 3) / 4)) := by linarith
        _ ≤ Cst * Real.exp (-(A ^ ((2 : ℝ) / 3) / Cst)) :=
            mul_le_mul hCst8 hexp_cmp (Real.exp_nonneg _) (by positivity)

end Lemma32

/-! ### 2. Good degree event and deterministic packet-size reduction -/

section GoodDegreeEvent

/-- Elementary upper bound `α_n ≤ 2 √n` for all `n ≥ 2`. -/
theorem baAlpha_le_two_sqrt {n : ℕ} (hn : 2 ≤ n) : baAlpha n ≤ 2 * Real.sqrt n := by
  have hsq_le : ∀ m : ℕ, 2 ≤ m → (baAlpha m) ^ 2 ≤ 2 * (m : ℝ) - 3 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [baAlpha_two]
      norm_num
    | succ k hk ih =>
      rw [baAlpha_succ hk, mul_pow]
      have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk
      have hden_pos : 0 < 2 * (k : ℝ) - 3 := by linarith
      have hratio : (1 + 1 / (2 * ((k : ℝ) - 1))) ^ 2 ≤
          (2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 3) := by
        rw [le_div_iff₀ hden_pos]
        have hstep :
            (2 * (k : ℝ) - 1) - (1 + 1 / (2 * ((k : ℝ) - 1))) ^ 2 * (2 * (k : ℝ) - 3) =
              (2 * (k : ℝ) - 1) / (4 * ((k : ℝ) - 1) ^ 2) := by
          field_simp [(by linarith : (k : ℝ) - 1 ≠ 0)]
          ring
        have hpos_rhs : 0 ≤ (2 * (k : ℝ) - 1) / (4 * ((k : ℝ) - 1) ^ 2) :=
          div_nonneg (by linarith) (by positivity)
        linarith
      calc (1 + 1 / (2 * ((k : ℝ) - 1))) ^ 2 * (baAlpha k) ^ 2
        _ ≤ ((2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 3)) * (2 * (k : ℝ) - 3) :=
            mul_le_mul hratio ih (sq_nonneg _) (div_nonneg (by linarith) hden_pos.le)
        _ = 2 * ((k + 1 : ℕ) : ℝ) - 3 := by
            rw [div_mul_cancel₀ _ hden_pos.ne']
            push_cast
            ring
  have hsq4 : (baAlpha n) ^ 2 ≤ (2 * Real.sqrt n) ^ 2 := by
    have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
    calc (baAlpha n) ^ 2
      _ ≤ 2 * (n : ℝ) - 3 := hsq_le n hn
      _ ≤ 4 * (n : ℝ) := by linarith
      _ = (2 * Real.sqrt n) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          ring
  have h1 := Real.sqrt_le_sqrt hsq4
  rwa [Real.sqrt_sq (baAlpha_pos n).le,
    Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))] at h1

/-- The good degree event (`\label{sec:size}`, line 611): every vertex `i ≥ 1` satisfies
`D_i(n) < (i / ε)^(3 η₁ / 2) / √i` for all `n ≥ i`. -/
def baDegreeGoodSet (ε η₁ : ℝ) : Set BAHistory :=
  {ω : BAHistory |
    ∀ i ≥ 1, ∀ n ≥ i, baRenormDegree ω i n < (i / ε) ^ (3 * η₁ / 2) / Real.sqrt i}

lemma measurableSet_baDegreeGoodSet (ε η₁ : ℝ) : MeasurableSet (baDegreeGoodSet ε η₁) := by
  have heq :
      baDegreeGoodSet ε η₁ =
        ⋂ i : ℕ, ⋂ _ : 1 ≤ i, ⋂ n : ℕ, ⋂ _ : i ≤ n,
          {ω : BAHistory | baRenormDegree ω i n < (i / ε) ^ (3 * η₁ / 2) / Real.sqrt i} := by
    ext ω; simp [baDegreeGoodSet]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_baRenormDegree i n) measurable_const

private lemma sum_inv_sq_succ_le_two :
    ∀ N : ℕ, (∑ i ∈ Finset.range N, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
  intro N
  cases N with
  | zero => simp
  | succ m =>
    have htel : ∀ r : ℕ,
        (∑ j ∈ Finset.range (r + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) ≤
          2 - 1 / ((r + 1 : ℕ) : ℝ) := by
      intro r
      induction r with
      | zero => rw [Finset.sum_range_one]; norm_num
      | succ r ihr =>
        rw [Finset.sum_range_succ]
        have hr1 : (0 : ℝ) < (r + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos r)
        have hr2 : (0 : ℝ) < (r + 2 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos _)
        have hst : (1 : ℝ) / ((r + 2 : ℕ) : ℝ) ^ 2 ≤
            1 / ((r + 1 : ℕ) : ℝ) - 1 / ((r + 2 : ℕ) : ℝ) := by
          have hc : ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hc, div_sub_div _ _ hr1.ne' (by linarith),
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
    have hb := htel m
    have hinv_nn : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma summable_inv_sq_succ :
    Summable (fun i : ℕ ↦ (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) sum_inv_sq_succ_le_two

private lemma tsum_inv_sq_succ_le_two :
    (∑' i : ℕ, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) ≤ 2 :=
  summable_inv_sq_succ.tsum_le_of_sum_range_le sum_inv_sq_succ_le_two

private lemma baMeasure_real_iUnion_le {S : ℕ → Set BAHistory} {u : ℕ → ℝ}
    (hsum : Summable u) (hle : ∀ k : ℕ, baMeasure.real (S k) ≤ u k) :
    baMeasure.real (⋃ k : ℕ, S k) ≤ ∑' k : ℕ, u k := by
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ measureReal_nonneg.trans (hle k)
  have h_enn : ∀ k, baMeasure (S k) ≤ ENNReal.ofReal (u k) := fun k ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top baMeasure (S k))]
    exact ENNReal.ofReal_le_ofReal (hle k)
  have h_union : baMeasure (⋃ k, S k) ≤ ∑' k, ENNReal.ofReal (u k) :=
    (measure_iUnion_le S).trans (tsum_le_tsum h_enn)
  have h_toReal :
      (∑' k, ENNReal.ofReal (u k)).toReal = ∑' k, u k := by
    rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
    exact tsum_congr fun k ↦ ENNReal.toReal_ofReal (hu_nn k)
  rw [measureReal_def, ← h_toReal]
  exact ENNReal.toReal_mono
    (by rw [← ENNReal.ofReal_tsum_of_nonneg hu_nn hsum]; exact ENNReal.ofReal_ne_top) h_union

/-- Union bound via Lemma 3.2 showing `baMeasure.real (baDegreeGoodSet ε η₁)ᶜ ≤ (1 / 2) * ε^(1 - η)`
for sufficiently small `ε > 0`. -/
theorem measureReal_baDegreeGoodSet_compl_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 8) :
    ∃ ε₁ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      baMeasure.real (baDegreeGoodSet ε (η / 16))ᶜ ≤ (1 / 2 : ℝ) * ε ^ (1 - η) := by
  obtain ⟨Cst, hCst, hdev⟩ := lem_dev_degree
  let η₁ : ℝ := η / 16
  have hη₁ : 0 < η₁ := by dsimp [η₁]; linarith
  let N : ℕ := Nat.ceil (2 / η₁) + 2
  have hN_exp : (2 : ℝ) ≤ (N : ℝ) * η₁ := by
    have h1 : 2 / η₁ ≤ (N : ℝ) := by
      have hc : 2 / η₁ ≤ (Nat.ceil (2 / η₁) : ℝ) := Nat.le_ceil _
      dsimp [N]
      push_cast
      linarith
    exact (div_le_iff₀ hη₁).1 h1
  let K : ℝ := 2 * Cst * (N.factorial : ℝ) * Cst ^ N
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨min (min 1 ((1 / 9 : ℝ) ^ (2 / (3 * η₁)))) (1 / (2 * K)), by positivity,
    fun ε hε0 hε ↦ ?_⟩
  have hε1 : ε < 1 := lt_of_lt_of_le hε (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε8 : 8 < (1 / ε) ^ (3 * η₁ / 2) := by
    have hlt : ε < (1 / 9 : ℝ) ^ (2 / (3 * η₁)) :=
      lt_of_lt_of_le hε (le_trans (min_le_left _ _) (min_le_right _ _))
    have hexp1 : (2 / (3 * η₁)) * (3 * η₁ / 2) = 1 := by field_simp [hη₁.ne']
    have hε_pow_lt : ε ^ (3 * η₁ / 2) < 1 / 9 := by
      calc ε ^ (3 * η₁ / 2)
        _ < ((1 / 9 : ℝ) ^ (2 / (3 * η₁))) ^ (3 * η₁ / 2) :=
            Real.rpow_lt_rpow hε0.le hlt (by positivity)
        _ = (1 / 9 : ℝ) ^ ((2 / (3 * η₁)) * (3 * η₁ / 2)) :=
            (Real.rpow_mul (by positivity) _ _).symm
        _ = 1 / 9 := by rw [hexp1, Real.rpow_one]
    rw [one_div, Real.inv_rpow hε0.le,
      lt_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos hε0 _)]
    linarith
  have hεK : 2 * K * ε ≤ 1 := by
    have hlt : ε < 1 / (2 * K) := lt_of_lt_of_le hε (min_le_right _ _)
    exact (le_div_iff₀' (by positivity)).1 hlt.le
  let Bad : ℕ → Set BAHistory := fun k ↦
    {ω : BAHistory |
      ∃ n ≥ k + 1, (((k + 1 : ℕ) : ℝ) / ε) ^ (3 * η₁ / 2) / Real.sqrt (k + 1 : ℕ) ≤
        baRenormDegree ω (k + 1) n}
  have hterm : ∀ k : ℕ,
      baMeasure.real (Bad k) ≤
        Cst * (N.factorial : ℝ) * Cst ^ N * ε ^ 2 *
          ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    intro k
    have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos k)
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := Nat.one_le_cast.2 (Nat.succ_pos k)
    let A : ℝ := (((k + 1 : ℕ) : ℝ) / ε) ^ (3 * η₁ / 2)
    have hA_gt8 : 8 < A := by
      refine lt_of_lt_of_le hε8 ?_
      dsimp [A]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right hk1 hε0.le) (by positivity)
    have hdevk := hdev (k + 1) A (Nat.succ_pos k) hA_gt8
    have hA23 : A ^ ((2 : ℝ) / 3) = (((k + 1 : ℕ) : ℝ) / ε) ^ η₁ := by
      dsimp [A]
      rw [← Real.rpow_mul (by positivity)]
      congr 1
      ring
    let u : ℝ := (((k + 1 : ℕ) : ℝ) / ε) ^ η₁ / Cst
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hexp_bound : Real.exp (-u) ≤ (N.factorial : ℝ) / u ^ N := by
      have hsum_le := Real.sum_le_exp_of_nonneg hu_pos.le (N + 1)
      have htermN : u ^ N / (N.factorial : ℝ) ≤ Real.exp u :=
        (Finset.single_le_sum (fun m _ ↦ by positivity)
          (Finset.mem_range.2 (Nat.lt_succ_self N))).trans hsum_le
      rw [Real.exp_neg, ← one_div]
      rw [div_le_div_iff₀ (Real.exp_pos u) (pow_pos hu_pos N), one_mul]
      have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos N)
      have h1 := (div_le_iff₀ hfac_pos).1 htermN
      linarith [mul_comm (Real.exp u) (N.factorial : ℝ)]
    have huN_ge : ((k + 1 : ℕ) : ℝ) ^ 2 / (ε ^ 2 * Cst ^ N) ≤ u ^ N := by
      dsimp [u]
      rw [div_pow, ← Real.rpow_natCast ((((k + 1 : ℕ) : ℝ) / ε) ^ η₁) N,
        ← Real.rpow_mul (by positivity)]
      have hbase1 : 1 ≤ ((k + 1 : ℕ) : ℝ) / ε := by
        rw [one_le_div hε0]
        linarith
      have hrpow_ge : (((k + 1 : ℕ) : ℝ) / ε) ^ (2 : ℝ) ≤
          (((k + 1 : ℕ) : ℝ) / ε) ^ (η₁ * (N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith [mul_comm η₁ (N : ℝ)])
      rw [Real.rpow_two, div_pow] at hrpow_ge
      have hdiv := div_le_div_of_nonneg_right hrpow_ge (pow_nonneg hCst.le N)
      rwa [div_div] at hdiv
    have hfin_bound :
        Cst * Real.exp (-u) ≤
          Cst * (N.factorial : ℝ) * Cst ^ N * ε ^ 2 *
            ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      have h1 : (N.factorial : ℝ) / u ^ N ≤
          (N.factorial : ℝ) * Cst ^ N * ε ^ 2 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
        have hpos_den : 0 < ((k + 1 : ℕ) : ℝ) ^ 2 / (ε ^ 2 * Cst ^ N) := by positivity
        calc (N.factorial : ℝ) / u ^ N
          _ ≤ (N.factorial : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 / (ε ^ 2 * Cst ^ N)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos_den huN_ge
          _ = (N.factorial : ℝ) * Cst ^ N * ε ^ 2 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
              field_simp [hk_pos.ne', hε0.ne', hCst.ne']
      calc Cst * Real.exp (-u)
        _ ≤ Cst * ((N.factorial : ℝ) / u ^ N) := mul_le_mul_of_nonneg_left hexp_bound hCst.le
        _ ≤ Cst * ((N.factorial : ℝ) * Cst ^ N * ε ^ 2 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 hCst.le
        _ = Cst * (N.factorial : ℝ) * Cst ^ N * ε ^ 2 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
            ring
    have hdevk' : baMeasure.real (Bad k) ≤ Cst * Real.exp (-u) := by
      simpa only [Bad, A, hA23, u] using hdevk
    exact hdevk'.trans hfin_bound
  have hcompl_eq : (baDegreeGoodSet ε η₁)ᶜ = ⋃ k : ℕ, Bad k := by
    ext ω
    simp only [Set.mem_compl_iff, baDegreeGoodSet, not_forall, not_lt, Set.mem_iUnion, Bad,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi1, n, hni, hge⟩
      refine ⟨i - 1, n, ?_, ?_⟩
      · rwa [Nat.sub_add_cancel hi1]
      · rwa [Nat.sub_add_cancel hi1]
    · rintro ⟨k, n, hnk, hge⟩
      exact ⟨k + 1, Nat.succ_pos k, n, hnk, hge⟩
  have hsumm_rhs :
      Summable (fun k : ℕ ↦
        Cst * (N.factorial : ℝ) * Cst ^ N * ε ^ 2 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    summable_inv_sq_succ.mul_left _
  have hunion_le :
      baMeasure.real (⋃ k : ℕ, Bad k) ≤
        ∑' k : ℕ,
          Cst * (N.factorial : ℝ) * Cst ^ N * ε ^ 2 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    baMeasure_real_iUnion_le hsumm_rhs hterm
  have htsum_le :
      (∑' k : ℕ,
        Cst * (N.factorial : ℝ) * Cst ^ N * ε ^ 2 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)) ≤
        K * ε ^ 2 := by
    rw [tsum_mul_left]
    calc Cst * (N.factorial : ℝ) * Cst ^ N * ε ^ 2 *
          (∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)
      _ ≤ Cst * (N.factorial : ℝ) * Cst ^ N * ε ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left tsum_inv_sq_succ_le_two (by positivity)
      _ = K * ε ^ 2 := by dsimp [K]; ring
  have hε2_le : K * ε ^ 2 ≤ (1 / 2 : ℝ) * ε ^ (1 - η) := by
    have hpow_le : ε ≤ ε ^ (1 - η) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by linarith : 1 - η ≤ (1 : ℝ))
    have hKE : K * ε ≤ 1 / 2 := by linarith
    calc K * ε ^ 2 = (K * ε) * ε := by ring
      _ ≤ (1 / 2 : ℝ) * ε ^ (1 - η) := mul_le_mul hKE hpow_le hε0.le (by norm_num)
  rw [hcompl_eq]
  exact hunion_le.trans (htsum_le.trans hε2_le)

/-- Indicator of the edge-index condition `1 ≤ ω(b - 1) ∧ ω(b - 1) √b ≤ ε^(-1 - η')` at step `b`. -/
def packetEdgeIndic (ε η' : ℝ) (b : ℕ) (ω : BAHistory) : ℝ :=
  if 1 ≤ ω (b - 1) ∧ (ω (b - 1) : ℝ) * Real.sqrt b ≤ ε ^ (-1 - η') then 1 else 0

/-- Definitional unfolding of `packetEdgeIndic`. -/
theorem packetEdgeIndic_def (ε η' : ℝ) (b : ℕ) (ω : BAHistory) :
    packetEdgeIndic ε η' b ω =
      if 1 ≤ ω (b - 1) ∧ (ω (b - 1) : ℝ) * Real.sqrt b ≤ ε ^ (-1 - η') then 1 else 0 :=
  rfl

/-- Deterministic packet-cardinality bound on `baDegreeGoodSet ε η₁` (`\label{sec:size}`,
lines 616–633): for every `n ≥ 1`,
`|(baTheoremPacket ε (baTree ω n))| ≤ 2 + 2 * ∑ b ∈ Finset.Icc 2 M, packetEdgeIndic ε η' b ω`. -/
theorem packet_card_le_two_plus_two_sum_of_good {ε η₁ : ℝ} (hε0 : 0 < ε)
    (hη₁0 : 0 < η₁) (hη₁1 : η₁ < 1 / 128)
    {ω : BAHistory} (hgood : ω ∈ baDegreeGoodSet ε η₁) (hvalid : baHistoryValid ω)
    {n : ℕ} (hn : 1 ≤ n) :
    ((baTheoremPacket ε (baTree ω n)).card : ℝ) ≤
      2 + 2 * ∑ b ∈ Finset.Icc 2 (Nat.floor (ε ^ (-2 - 2 * ((15 * η₁ / 2) / (1 - 3 * η₁)))) + 1),
        packetEdgeIndic ε ((15 * η₁ / 2) / (1 - 3 * η₁)) b ω := by
  let η' : ℝ := (15 * η₁ / 2) / (1 - 3 * η₁)
  have hβ_pos : 0 < 1 - 3 * η₁ := by linarith
  have hη'0 : 0 < η' := by dsimp [η']; positivity
  let M : ℕ := Nat.floor (ε ^ (-2 - 2 * η')) + 1
  have hsum_nn :
      0 ≤ ∑ b ∈ Finset.Icc 2 M, packetEdgeIndic ε η' b ω :=
    Finset.sum_nonneg fun b _ ↦ by dsimp [packetEdgeIndic]; split_ifs <;> norm_num
  by_cases hn1 : n = 1
  · subst hn1
    have hcard1 : ((baTheoremPacket ε (baTree ω 1)).card : ℝ) ≤ 1 := by
      exact_mod_cast Finset.card_le_univ (baTheoremPacket ε (baTree ω 1))
    linarith
  · have hn2 : 2 ≤ n := by omega
    rw [baTheoremPacket_eq_baPacket_of_two_le ε (baTree ω n) (by simpa using hn2)]
    let GoodEdges : Finset ℕ := (Finset.Icc 2 M).filter fun b ↦
      1 ≤ ω (b - 1) ∧ (ω (b - 1) : ℝ) * Real.sqrt b ≤ ε ^ (-1 - η')
    have hsum_eq :
        (∑ b ∈ Finset.Icc 2 M, packetEdgeIndic ε η' b ω) = (GoodEdges.card : ℝ) := by
      dsimp [GoodEdges, packetEdgeIndic]
      rw [← Finset.sum_boole]
    let endpoints : Finset ℕ := GoodEdges.biUnion fun b ↦ {b - 1, ω (b - 1) - 1}
    have hend_card : endpoints.card ≤ 2 * GoodEdges.card := by
      calc endpoints.card
        _ ≤ ∑ b ∈ GoodEdges, ({b - 1, ω (b - 1) - 1} : Finset ℕ).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ GoodEdges, 2 := Finset.sum_le_sum fun b _ ↦ by
            exact (Finset.card_insert_le _ _).trans (by simp)
        _ = 2 * GoodEdges.card := by simp [mul_comm]
    have hα_pos : 0 < 1 / 2 - 3 * η₁ / 2 := by linarith
    have hsub_val : (baPacket ε (baTree ω n)).image Fin.val ⊆ endpoints := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨u, hu, rfl⟩
      rw [mem_baPacket_baTree_iff hvalid] at hu
      rcases hu with ⟨v, hadj, hdeg_ineq⟩
      have hab_cases :
          ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ n ∧ ω (b - 1) = a ∧
            u.1 ∈ ({b - 1, ω (b - 1) - 1} : Finset ℕ) ∧
            (ε < baRenormDegree ω a n * (baRenormDegree ω b n) ^ 2 ∨
             ε < baRenormDegree ω b n * (baRenormDegree ω a n) ^ 2) := by
        rw [baTree_def] at hadj
        rcases hadj with ⟨huv, hωv⟩ | ⟨hvu, hωu⟩
        · refine ⟨u.1 + 1, v.1 + 1, by omega, by omega, by omega, by simpa using hωv, ?_, ?_⟩
          · simp [hωv]
          · rcases hdeg_ineq with h1 | h2
            · exact Or.inr h1
            · exact Or.inl h2
        · refine ⟨v.1 + 1, u.1 + 1, by omega, by omega, by omega, by simpa using hωu, ?_, ?_⟩
          · simp
          · exact hdeg_ineq
      rcases hab_cases with ⟨a, b, ha1, hab, hbn, hωb, hu_mem, hdeg_ab⟩
      have ha_pos : (0 : ℝ) < a := Nat.cast_pos.2 ha1
      have hb_pos : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
      have ha_ge1 : (1 : ℝ) ≤ a := Nat.one_le_cast.2 ha1
      have hb_ge1 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (by omega)
      have hab_real : (a : ℝ) ≤ b := Nat.cast_le.2 hab.le
      have hDa_lt : baRenormDegree ω a n < ((a : ℝ) / ε) ^ (3 * η₁ / 2) / Real.sqrt a :=
        hgood a ha1 n (by omega)
      have hDb_lt : baRenormDegree ω b n < ((b : ℝ) / ε) ^ (3 * η₁ / 2) / Real.sqrt b :=
        hgood b (by omega) n (by omega)
      have hDa_nn : 0 ≤ baRenormDegree ω a n := baRenormDegree_nonneg ω a n
      have hDb_nn : 0 ≤ baRenormDegree ω b n := baRenormDegree_nonneg ω b n
      have hrewrite_bound : ∀ x : ℝ, 0 < x →
          (x / ε) ^ (3 * η₁ / 2) / Real.sqrt x =
            ε ^ (-(3 * η₁ / 2)) * x ^ (-(1 / 2 - 3 * η₁ / 2)) := by
        intro x hx
        rw [Real.div_rpow hx.le hε0.le, Real.sqrt_eq_rpow, div_div,
          div_eq_mul_inv, mul_inv, ← Real.rpow_neg hε0.le, ← Real.rpow_neg hx.le,
          mul_left_comm, ← Real.rpow_add hx]
        ring_nf
      have hDa_bound : baRenormDegree ω a n <
          ε ^ (-(3 * η₁ / 2)) * (a : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2)) := by
        rwa [hrewrite_bound a ha_pos] at hDa_lt
      have hDb_bound : baRenormDegree ω b n <
          ε ^ (-(3 * η₁ / 2)) * (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2)) := by
        rwa [hrewrite_bound b hb_pos] at hDb_lt
      have hmon_ab :
          (a : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2)) * (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2)) ≤
            (a : ℝ) ^ (-(1 - 3 * η₁)) := by
        have h1 : (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2)) ≤ (a : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2)) := by
          rw [Real.rpow_neg hb_pos.le, Real.rpow_neg ha_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos ha_pos _)
            (Real.rpow_le_rpow ha_pos.le hab_real hα_pos.le)
        calc (a : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2)) * (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))
          _ ≤ (a : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2)) * (a : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2)) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha_pos.le _)
          _ = (a : ℝ) ^ (-(1 - 3 * η₁)) := by
              rw [← Real.rpow_add ha_pos]
              congr 1
              ring
      have hprod_lt :
          ε < ε ^ (-(9 * η₁ / 2)) * ((a : ℝ) * Real.sqrt b) ^ (-(1 - 3 * η₁)) := by
        have hsq_a : (baRenormDegree ω a n) ^ 2 <
            (ε ^ (-(3 * η₁ / 2)) * (a : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) ^ 2 :=
          sq_lt_sq.2 (by rwa [abs_of_nonneg hDa_nn, abs_of_pos (by positivity)])
        have hsq_b : (baRenormDegree ω b n) ^ 2 <
            (ε ^ (-(3 * η₁ / 2)) * (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) ^ 2 :=
          sq_lt_sq.2 (by rwa [abs_of_nonneg hDb_nn, abs_of_pos (by positivity)])
        have hbase_id :
            ε ^ (-(3 * η₁ / 2)) * (a : ℝ) ^ (-(1 - 3 * η₁)) *
              ((ε ^ (-(3 * η₁ / 2))) ^ 2 * (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) =
              ε ^ (-(9 * η₁ / 2)) * ((a : ℝ) * Real.sqrt b) ^ (-(1 - 3 * η₁)) := by
          have heps3 : ε ^ (-(3 * η₁ / 2)) * (ε ^ (-(3 * η₁ / 2))) ^ 2 = ε ^ (-(9 * η₁ / 2)) := by
            rw [sq, ← mul_assoc, ← Real.rpow_add hε0, ← Real.rpow_add hε0]
            congr 1
            ring
          have hsqrtb :
              (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2)) = (Real.sqrt b) ^ (-(1 - 3 * η₁)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hb_pos.le]
            congr 1
            ring
          rw [Real.mul_rpow ha_pos.le (Real.sqrt_nonneg _), ← hsqrtb, ← heps3]
          ring
        rcases hdeg_ab with h1 | h2
        · have hmul1 : baRenormDegree ω a n * (baRenormDegree ω b n) ^ 2 <
              (ε ^ (-(3 * η₁ / 2)) * (a : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) *
                (ε ^ (-(3 * η₁ / 2)) * (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) ^ 2 :=
            mul_lt_mul'' hDa_bound hsq_b hDa_nn (sq_nonneg _)
          have hrew1 :
              (ε ^ (-(3 * η₁ / 2)) * (a : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) *
                (ε ^ (-(3 * η₁ / 2)) * (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) ^ 2 =
              ε ^ (-(3 * η₁ / 2)) *
                ((a : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2)) * (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) *
                ((ε ^ (-(3 * η₁ / 2))) ^ 2 * (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) := by ring
          rw [hrew1] at hmul1
          have hmul1' :
              ε ^ (-(3 * η₁ / 2)) *
                  ((a : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2)) * (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) *
                  ((ε ^ (-(3 * η₁ / 2))) ^ 2 * (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) ≤
                ε ^ (-(3 * η₁ / 2)) * (a : ℝ) ^ (-(1 - 3 * η₁)) *
                  ((ε ^ (-(3 * η₁ / 2))) ^ 2 * (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) := by
            gcongr
          linarith
        · have hmul2 : baRenormDegree ω b n * (baRenormDegree ω a n) ^ 2 <
              (ε ^ (-(3 * η₁ / 2)) * (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) *
                (ε ^ (-(3 * η₁ / 2)) * (a : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) ^ 2 :=
            mul_lt_mul'' hDb_bound hsq_a hDb_nn (sq_nonneg _)
          have hrew2 :
              (ε ^ (-(3 * η₁ / 2)) * (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) *
                (ε ^ (-(3 * η₁ / 2)) * (a : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) ^ 2 =
              ε ^ (-(3 * η₁ / 2)) * (a : ℝ) ^ (-(1 - 3 * η₁)) *
                ((ε ^ (-(3 * η₁ / 2))) ^ 2 * (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) := by
            have ha_sq : ((a : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) ^ 2 = (a : ℝ) ^ (-(1 - 3 * η₁)) := by
              rw [sq, ← Real.rpow_add ha_pos]
              congr 1
              ring
            calc (ε ^ (-(3 * η₁ / 2)) * (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) *
                  (ε ^ (-(3 * η₁ / 2)) * (a : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) ^ 2
              _ = ε ^ (-(3 * η₁ / 2)) * ((a : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) ^ 2 *
                    ((ε ^ (-(3 * η₁ / 2))) ^ 2 * (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) := by ring
              _ = ε ^ (-(3 * η₁ / 2)) * (a : ℝ) ^ (-(1 - 3 * η₁)) *
                    ((ε ^ (-(3 * η₁ / 2))) ^ 2 * (b : ℝ) ^ (-(1 / 2 - 3 * η₁ / 2))) := by rw [ha_sq]
          linarith
      have hab_sqrt_pos : 0 < (a : ℝ) * Real.sqrt b := by positivity
      have hpow_lt : ((a : ℝ) * Real.sqrt b) ^ (1 - 3 * η₁) < ε ^ (-1 - 9 * η₁ / 2) := by
        have hmul := mul_lt_mul_of_pos_right hprod_lt
          (mul_pos (Real.rpow_pos_of_pos hε0 (9 * η₁ / 2))
            (Real.rpow_pos_of_pos hab_sqrt_pos (1 - 3 * η₁)))
        have hlhs_simp :
            ε * (ε ^ (9 * η₁ / 2) * ((a : ℝ) * Real.sqrt b) ^ (1 - 3 * η₁)) =
              ε ^ (1 + 9 * η₁ / 2) * ((a : ℝ) * Real.sqrt b) ^ (1 - 3 * η₁) := by
          nth_rw 1 [← Real.rpow_one ε]
          rw [← mul_assoc, ← Real.rpow_add hε0]
        have hrhs_simp :
            ε ^ (-(9 * η₁ / 2)) * ((a : ℝ) * Real.sqrt b) ^ (-(1 - 3 * η₁)) *
              (ε ^ (9 * η₁ / 2) * ((a : ℝ) * Real.sqrt b) ^ (1 - 3 * η₁)) = 1 := by
          calc ε ^ (-(9 * η₁ / 2)) * ((a : ℝ) * Real.sqrt b) ^ (-(1 - 3 * η₁)) *
                (ε ^ (9 * η₁ / 2) * ((a : ℝ) * Real.sqrt b) ^ (1 - 3 * η₁))
            _ = (ε ^ (-(9 * η₁ / 2)) * ε ^ (9 * η₁ / 2)) *
                  (((a : ℝ) * Real.sqrt b) ^ (-(1 - 3 * η₁)) *
                    ((a : ℝ) * Real.sqrt b) ^ (1 - 3 * η₁)) := by ring
            _ = 1 := by
                rw [← Real.rpow_add hε0, ← Real.rpow_add hab_sqrt_pos, neg_add_cancel,
                  neg_add_cancel, Real.rpow_zero, Real.rpow_zero, mul_one]
        rw [hlhs_simp, hrhs_simp] at hmul
        have hmul2 := mul_lt_mul_of_pos_left hmul (Real.rpow_pos_of_pos hε0 (-1 - 9 * η₁ / 2))
        have hlhs2 :
            ε ^ (-1 - 9 * η₁ / 2) *
                (ε ^ (1 + 9 * η₁ / 2) * ((a : ℝ) * Real.sqrt b) ^ (1 - 3 * η₁)) =
              ((a : ℝ) * Real.sqrt b) ^ (1 - 3 * η₁) := by
          rw [← mul_assoc, ← Real.rpow_add hε0]
          have hexp0 : -1 - 9 * η₁ / 2 + (1 + 9 * η₁ / 2) = 0 := by ring
          rw [hexp0, Real.rpow_zero, one_mul]
        rw [hlhs2, mul_one] at hmul2
        exact hmul2
      have hab_le_eps : (a : ℝ) * Real.sqrt b ≤ ε ^ (-1 - η') := by
        have h1 : (((a : ℝ) * Real.sqrt b) ^ (1 - 3 * η₁)) ^ (1 - 3 * η₁)⁻¹ ≤
            (ε ^ (-1 - 9 * η₁ / 2)) ^ (1 - 3 * η₁)⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg hab_sqrt_pos.le _) hpow_lt.le (by positivity)
        rw [← Real.rpow_mul hab_sqrt_pos.le, mul_inv_cancel₀ hβ_pos.ne', Real.rpow_one,
          ← Real.rpow_mul hε0.le] at h1
        have hexp_eq : (-1 - 9 * η₁ / 2) * (1 - 3 * η₁)⁻¹ = -1 - η' := by
          dsimp [η']
          refine mul_right_cancel₀ hβ_pos.ne' ?_
          rw [mul_assoc, inv_mul_cancel₀ hβ_pos.ne', mul_one, sub_mul,
            div_mul_cancel₀ _ hβ_pos.ne']
          ring
        rwa [hexp_eq] at h1
      have hb_le_M : b ≤ M := by
        have hsq_b_le : Real.sqrt b ≤ ε ^ (-1 - η') := by
          calc Real.sqrt b = 1 * Real.sqrt b := (one_mul _).symm
            _ ≤ (a : ℝ) * Real.sqrt b :=
                mul_le_mul_of_nonneg_right ha_ge1 (Real.sqrt_nonneg _)
            _ ≤ ε ^ (-1 - η') := hab_le_eps
        have hb_real : (b : ℝ) ≤ ε ^ (-2 - 2 * η') := by
          have hsq := mul_self_le_mul_self (Real.sqrt_nonneg b) hsq_b_le
          rw [Real.mul_self_sqrt hb_pos.le, ← Real.rpow_add hε0] at hsq
          have hexp2 : -1 - η' + (-1 - η') = -2 - 2 * η' := by ring
          rwa [hexp2] at hsq
        have hfl := Nat.le_floor hb_real
        dsimp [M]; omega
      have hb_good : b ∈ GoodEdges := by
        simp only [GoodEdges, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, hb_le_M⟩, ?_, ?_⟩
        · rw [hωb]; exact ha1
        · rw [hωb]; exact hab_le_eps
      exact Finset.mem_biUnion.2 ⟨b, hb_good, hu_mem⟩
    have hcard_le : (baPacket ε (baTree ω n)).card ≤ 2 * GoodEdges.card := by
      have himg : ((baPacket ε (baTree ω n)).image Fin.val).card = (baPacket ε (baTree ω n)).card :=
        Finset.card_image_of_injective _ Fin.val_injective
      calc (baPacket ε (baTree ω n)).card
        _ = ((baPacket ε (baTree ω n)).image Fin.val).card := himg.symm
        _ ≤ endpoints.card := Finset.card_le_card hsub_val
        _ ≤ 2 * GoodEdges.card := hend_card
    have hcard_real : ((baPacket ε (baTree ω n)).card : ℝ) ≤ 2 * (GoodEdges.card : ℝ) := by
      exact_mod_cast hcard_le
    rw [hsum_eq]
    linarith

end GoodDegreeEvent

end Papers.arxiv_2303_04752

end

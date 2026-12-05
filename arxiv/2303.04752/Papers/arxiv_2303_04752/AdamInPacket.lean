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

public import Papers.arxiv_2303_04752.AdamEveLimits
public import Papers.arxiv_2303_04752.LimitLaws

/-!
# Adam Belongs to the $\varepsilon$-Packet with High Probability (Proposition 2)

Formalization of Section 2.2 (`\label{prop:adam_in_the_packet}`, lines 246–249 and 377–428 of
`adam_BA.tex`):

- `adamEveNotInPacketAt ε n ω`: the event `D_1(n) D_2(n)^2 ≤ ε ∧ D_2(n) D_1(n)^2 ≤ ε` that
  Adam (`1`) and Eve (`2`) do not validate each other in the `ε`-packet at time `n`.
- `firstHitBad ε k`: the first-passage event `θ = k` (`k ≥ 2`), measurable with respect to
  `baFiltration (k - 1)`.
- `measureReal_exists_adamEveNotInPacketAt_le`: stopping-time + shifted Ville maximal bound
  (`supermartingale_exists_ge_three_mul_le`) showing
  `(1 / 3) * baMeasure.real {ω | ∃ n ≥ 2, adamEveNotInPacketAt ε n ω} ≤
   baMeasure.real {ω | D_1 D_2^2 ≤ 27 ε ∧ D_2 D_1^2 ≤ 27 ε}`.
- `prop_adam_in_the_packet` (**Proposition 2**, `\label{prop:adam_in_the_packet}`): for every
  `η ∈ (0, 1)` and all sufficiently small `ε > 0`,
  `baMeasure.real {ω | ∀ n ≥ 1, (⟨0, _⟩ : Fin n) ∈ baTheoremPacket ε (baTree ω n)} ≥ 1 - ε^(1 - η)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_04752

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped ENNReal NNReal Topology Function

/-! ### 1. First-passage stopping event and Ville maximal bound -/

/-- Event at time `n` where neither `(1, 2)` nor `(2, 1)` satisfies the `ε`-packet degree
inequality: `D_1(n) * D_2(n)^2 ≤ ε ∧ D_2(n) * D_1(n)^2 ≤ ε`. -/
def adamEveNotInPacketAt (ε : ℝ) (n : ℕ) (ω : BAHistory) : Prop :=
  baRenormDegree ω 1 n * (baRenormDegree ω 2 n) ^ 2 ≤ ε ∧
    baRenormDegree ω 2 n * (baRenormDegree ω 1 n) ^ 2 ≤ ε

lemma measurableSet_adamEveNotInPacketAt (ε : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    MeasurableSet[baFiltration (n - 1)] {ω : BAHistory | adamEveNotInPacketAt ε n ω} := by
  have h1 := (stronglyMeasurable_baRenormDegree 1 n (by omega)).measurable
  have h2 := (stronglyMeasurable_baRenormDegree 2 n (by omega)).measurable
  have hm1 : Measurable[baFiltration (n - 1)]
      fun ω ↦ baRenormDegree ω 1 n * (baRenormDegree ω 2 n) ^ 2 :=
    h1.mul (h2.pow_const 2)
  have hm2 : Measurable[baFiltration (n - 1)]
      fun ω ↦ baRenormDegree ω 2 n * (baRenormDegree ω 1 n) ^ 2 :=
    h2.mul (h1.pow_const 2)
  exact (measurableSet_le hm1 measurable_const).inter (measurableSet_le hm2 measurable_const)

/-- If `ω` is a valid attachment history and `adamEveNotInPacketAt ε n ω` fails for all `n ≥ 2`,
then Adam (`vertex 1`, index `0`) belongs to `baTheoremPacket ε (baTree ω n)` for all `n ≥ 1`. -/
theorem adam_mem_baTheoremPacket_of_not_bad {ε : ℝ} {ω : BAHistory} (hvalid : baHistoryValid ω)
    (hnot : ∀ n ≥ 2, ¬ adamEveNotInPacketAt ε n ω) {n : ℕ} (hn : 1 ≤ n) :
    (⟨0, by omega⟩ : Fin n) ∈ baTheoremPacket ε (baTree ω n) := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [baTheoremPacket_one_eq_univ _ _ (by simp)]
    exact Finset.mem_univ _
  · have hn2 : 2 ≤ n := by omega
    rw [baTheoremPacket_eq_baPacket_of_two_le _ _ (by simpa using hn2),
      mem_baPacket_baTree_iff hvalid]
    refine ⟨⟨1, by omega⟩, ?_, ?_⟩
    · simp [hvalid.one_eq]
    · have hnb := hnot n hn2
      dsimp [adamEveNotInPacketAt] at hnb
      push Not at hnb
      by_cases h1 : ε < baRenormDegree ω 1 n * (baRenormDegree ω 2 n) ^ 2
      · exact Or.inr h1
      · push Not at h1
        exact Or.inl (hnb h1)

/-- First-passage event `θ = k` (`k ≥ 2`): `adamEveNotInPacketAt ε k ω` holds at `k` and fails at
all `2 ≤ m < k`. -/
def firstHitBad (ε : ℝ) (k : ℕ) : Set BAHistory :=
  if 2 ≤ k then
    {ω : BAHistory | adamEveNotInPacketAt ε k ω ∧
      ∀ m, 2 ≤ m → m < k → ¬ adamEveNotInPacketAt ε m ω}
  else ∅

lemma measurableSet_firstHitBad (ε : ℝ) (k : ℕ) :
    MeasurableSet[baFiltration (k - 1)] (firstHitBad ε k) := by
  dsimp [firstHitBad]
  split_ifs with hk
  · have heq :
        {ω : BAHistory | adamEveNotInPacketAt ε k ω ∧
          ∀ m, 2 ≤ m → m < k → ¬ adamEveNotInPacketAt ε m ω} =
        {ω : BAHistory | adamEveNotInPacketAt ε k ω} ∩
          ⋂ m ∈ Finset.Ico 2 k, {ω : BAHistory | adamEveNotInPacketAt ε m ω}ᶜ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ico, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun m hm ↦ h2 m hm.1 hm.2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun m hm1 hm2 ↦ h2 m ⟨hm1, hm2⟩⟩⟩
    rw [heq]
    refine (measurableSet_adamEveNotInPacketAt ε hk).inter
      (Finset.measurableSet_biInter (Finset.Ico 2 k) fun m hm ↦ ?_)
    have hm_bounds := Finset.mem_Ico.1 hm
    exact baFiltration.mono (by omega) _
      (measurableSet_adamEveNotInPacketAt ε hm_bounds.1).compl
  · exact @MeasurableSet.empty _ (baFiltration (k - 1))

lemma pairwise_disjoint_firstHitBad (ε : ℝ) : Pairwise (Disjoint on firstHitBad ε) := by
  intro k₁ k₂ hne
  dsimp [Function.onFun]
  rw [Set.disjoint_left]
  intro ω h1 h2
  dsimp [firstHitBad] at h1 h2
  split_ifs at h1 h2 with hk₁ hk₂
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2.2 k₁ hk₁ hlt h1.1
    · exact h1.2 k₂ hk₂ hgt h2.1
  · exact h2
  · exact h1
  · exact h1

lemma exists_bad_eq_iUnion_firstHitBad (ε : ℝ) :
    {ω : BAHistory | ∃ n ≥ 2, adamEveNotInPacketAt ε n ω} = ⋃ k : ℕ, firstHitBad ε k := by
  classical
  ext ω
  simp only [Set.mem_iUnion, firstHitBad, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn2, hbad⟩
    have hex : ∃ m, 2 ≤ m ∧ adamEveNotInPacketAt ε m ω := ⟨n, hn2, hbad⟩
    let k := Nat.find hex
    have hk := Nat.find_spec hex
    refine ⟨k, ?_⟩
    rw [ite_eq_left hk.1]
    exact ⟨hk.2, fun m hm2 hmk hbadm ↦ Nat.find_min hex hmk ⟨hm2, hbadm⟩⟩
  · rintro ⟨k, hk⟩
    split_ifs at hk with hk2
    · exact ⟨k, hk2, hk.1⟩
    · exact hk.elim

private lemma measurable_eval_baFiltration {j k : ℕ} (hjk : j ≤ k) :
    Measurable[baFiltration k] (fun ω : BAHistory ↦ ω j) := by
  rw [baFiltration_apply]
  have hcomp : (fun ω : BAHistory ↦ ω j) =
      (fun x : (i : ↥(Finset.Iic k)) → ℕ ↦ x ⟨j, Finset.mem_Iic.2 hjk⟩) ∘
        Preorder.frestrictLe k := rfl
  rw [hcomp]
  exact (measurable_pi_apply _).comp (comap_measurable _)

private def prefixValidEvent (k : ℕ) : Set BAHistory :=
  {ω : BAHistory | ω 0 = 0 ∧ ∀ j ∈ Finset.Icc 1 k, 1 ≤ ω j ∧ ω j ≤ j}

private lemma measurableSet_prefixValidEvent (k : ℕ) :
    MeasurableSet[baFiltration k] (prefixValidEvent k) := by
  have heq :
      prefixValidEvent k =
        {ω : BAHistory | ω 0 = 0} ∩
          ⋂ j ∈ Finset.Icc 1 k, {ω : BAHistory | 1 ≤ ω j ∧ ω j ≤ j} := by
    ext ω
    simp [prefixValidEvent]
  rw [heq]
  have hm0 : Measurable[baFiltration k] (fun ω : BAHistory ↦ ω 0) :=
    measurable_eval_baFiltration (Nat.zero_le k)
  refine (hm0 (measurableSet_singleton 0)).inter
    (Finset.measurableSet_biInter (Finset.Icc 1 k) fun j hj ↦ ?_)
  have hjk : j ≤ k := (Finset.mem_Icc.1 hj).2
  have hmj : Measurable[baFiltration k] (fun ω : BAHistory ↦ ω j) :=
    measurable_eval_baFiltration hjk
  exact (measurableSet_le measurable_const hmj).inter (measurableSet_le hmj measurable_const)

private lemma baDegree_pos_of_prefixValid {ω : BAHistory} {k i : ℕ} (hk : 2 ≤ k)
    (hpre : ω ∈ prefixValidEvent (k - 1))
    (hi1 : 1 ≤ i) (hik : i ≤ k) : 1 ≤ baDegree ω i k := by
  have h1_bounds := hpre.2 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
  have h1 : ω 1 = 1 := Nat.le_antisymm h1_bounds.2 h1_bounds.1
  rw [baDegree_of_le hi1 hik]
  by_cases hi : i = 1
  · subst hi
    simp only [↓reduceIte, zero_add]
    exact Finset.card_pos.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, hk⟩, h1⟩⟩
  · simp [hi]

private def villeEventE (ε : ℝ) (k : ℕ) : Set BAHistory :=
  firstHitBad ε k ∩ prefixValidEvent (k - 1)

private lemma measurableSet_villeEventE (ε : ℝ) (k : ℕ) :
    MeasurableSet[baFiltration (k - 1)] (villeEventE ε k) :=
  (measurableSet_firstHitBad ε k).inter (measurableSet_prefixValidEvent (k - 1))

private lemma villeEventE_ae_eq (ε : ℝ) (k : ℕ) :
    villeEventE ε k =ᵐ[baMeasure] firstHitBad ε k := by
  filter_upwards [ae_baHistoryValid] with ω hvalid
  exact ⟨fun h ↦ h.1, fun h ↦
    ⟨h, ⟨hvalid.zero_eq, fun j hj ↦ ⟨hvalid.pos (Finset.mem_Icc.1 hj).1,
      hvalid.le (Finset.mem_Icc.1 hj).1⟩⟩⟩⟩

private def villeJumpB (i k : ℕ) : Set BAHistory :=
  {ω : BAHistory | ∃ n ≥ k, 3 * baRenormDegree ω i k ≤ baRenormDegree ω i n}

private lemma measurableSet_villeJumpB (i k : ℕ) : MeasurableSet (villeJumpB i k) := by
  have heq : villeJumpB i k = ⋃ n : ℕ, ⋃ _ : k ≤ n,
      {ω : BAHistory | 3 * baRenormDegree ω i k ≤ baRenormDegree ω i n} := by
    ext ω; simp [villeJumpB]
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_le ((measurable_baRenormDegree i k).const_mul 3) (measurable_baRenormDegree i n)

private def villeGoodG (ε : ℝ) (k : ℕ) : Set BAHistory :=
  (villeEventE ε k \ (villeJumpB 1 k ∪ villeJumpB 2 k)) ∩
    {ω : BAHistory | ∀ i ≥ 1,
      Tendsto (fun n ↦ baRenormDegree ω i n) atTop (nhds (baLimitDegree i ω))}

private lemma measurableSet_villeGoodG (ε : ℝ) (k : ℕ) : MeasurableSet (villeGoodG ε k) := by
  have hlim_set :
      {ω : BAHistory | ∀ i ≥ 1,
        Tendsto (fun n ↦ baRenormDegree ω i n) atTop (nhds (baLimitDegree i ω))} =
      ⋂ i : ℕ, ⋂ _ : 1 ≤ i, ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n,
        {ω : BAHistory |
          |baRenormDegree ω i n - baLimitDegree i ω| ≤ 1 / ((m : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Metric.tendsto_atTop,
      Real.dist_eq]
    constructor
    · intro h i hi m
      obtain ⟨N, hN⟩ := h i hi (1 / ((m : ℝ) + 1)) (by positivity)
      exact ⟨N, fun n hn ↦ (hN n hn).le⟩
    · intro h i hi ε' hε'
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε')
      obtain ⟨N, hN⟩ := h i hi m
      refine ⟨N, fun n hn ↦ lt_of_le_of_lt (hN n hn) ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have hpos_m : 0 < (m : ℝ) + 1 := by positivity
      have hlt1 : 1 < ε' * ((m : ℝ) + 1) := by
        have h1 : 1 < (m : ℝ) * ε' := (div_lt_iff₀ hε').1 hm
        nlinarith
      linarith
  have hE_meas := baFiltration.le (k - 1) _ (measurableSet_villeEventE ε k)
  refine (hE_meas.diff
    ((measurableSet_villeJumpB 1 k).union (measurableSet_villeJumpB 2 k))).inter ?_
  rw [hlim_set]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_le
    ((measurable_baRenormDegree i n).sub (measurable_baLimitDegree i)).norm measurable_const

private lemma villeGoodG_step (ε : ℝ) (k : ℕ) :
    (1 / 3 : ℝ) * baMeasure.real (firstHitBad ε k) ≤ baMeasure.real (villeGoodG ε k) := by
  by_cases hk : 2 ≤ k
  · let c : ℝ := 1 / (baAlpha k * Real.sqrt Real.pi)
    have hc : 0 < c := by
      dsimp [c]
      exact one_div_pos.2 (mul_pos (baAlpha_pos k) (Real.sqrt_pos.2 Real.pi_pos))
    have hDc1 : ∀ ω ∈ villeEventE ε k, c ≤ baRenormDegree ω 1 ((k - 1) + 1) := by
      intro ω hω
      have hd1 := baDegree_pos_of_prefixValid hk hω.2 le_rfl (by omega)
      rw [Nat.sub_add_cancel (by omega)]
      dsimp [c, baRenormDegree_def]
      exact div_le_div_of_nonneg_right (Nat.one_le_cast.2 hd1)
        (mul_nonneg (baAlpha_pos k).le (Real.sqrt_nonneg _))
    have hDc2 : ∀ ω ∈ villeEventE ε k, c ≤ baRenormDegree ω 2 ((k - 1) + 1) := by
      intro ω hω
      have hd2 := baDegree_pos_of_prefixValid hk hω.2 (by omega) hk
      rw [Nat.sub_add_cancel (by omega)]
      dsimp [c, baRenormDegree_def]
      exact div_le_div_of_nonneg_right (Nat.one_le_cast.2 hd2)
        (mul_nonneg (baAlpha_pos k).le (Real.sqrt_nonneg _))
    have hm1 : Martingale (fun m ω ↦ baRenormDegree ω 1 ((k - 1) + m + 1))
        (shiftedFiltration baFiltration (k - 1)) baMeasure := by
      convert (martingale_baRenormDegree_shifted (k := k - 1) (by omega) le_rfl
        (by omega)) using 3 with m ω
      ring_nf
    have hm2 : Martingale (fun m ω ↦ baRenormDegree ω 2 ((k - 1) + m + 1))
        (shiftedFiltration baFiltration (k - 1)) baMeasure := by
      convert (martingale_baRenormDegree_shifted (i := 2) (k := k - 1) (by omega) (by omega)
        (by omega)) using 3 with m ω
      ring_nf
    have hv1 := supermartingale_exists_ge_three_mul_le
      (ℱ := baFiltration) (D := fun n ω ↦ baRenormDegree ω 1 (n + 1)) (k := k - 1)
      hm1.supermartingale
      (fun n _ ↦ Eventually.of_forall fun ω ↦ baRenormDegree_nonneg ω 1 (n + 1))
      (measurableSet_villeEventE ε k) hc hDc1
    have hv2 := supermartingale_exists_ge_three_mul_le
      (ℱ := baFiltration) (D := fun n ω ↦ baRenormDegree ω 2 (n + 1)) (k := k - 1)
      hm2.supermartingale
      (fun n _ ↦ Eventually.of_forall fun ω ↦ baRenormDegree_nonneg ω 2 (n + 1))
      (measurableSet_villeEventE ε k) hc hDc2
    have hsub1 :
        villeEventE ε k ∩ {ω | ∃ n ≥ k, 3 * baRenormDegree ω 1 k ≤ baRenormDegree ω 1 n} ⊆
          villeEventE ε k ∩
            {ω | ∃ n ≥ k - 1,
              3 * baRenormDegree ω 1 ((k - 1) + 1) ≤ baRenormDegree ω 1 (n + 1)} := by
      rintro ω ⟨hE, n, hnk, hle⟩
      refine ⟨hE, n - 1, by omega, ?_⟩
      rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
    have hsub2 :
        villeEventE ε k ∩ {ω | ∃ n ≥ k, 3 * baRenormDegree ω 2 k ≤ baRenormDegree ω 2 n} ⊆
          villeEventE ε k ∩
            {ω | ∃ n ≥ k - 1,
              3 * baRenormDegree ω 2 ((k - 1) + 1) ≤ baRenormDegree ω 2 (n + 1)} := by
      rintro ω ⟨hE, n, hnk, hle⟩
      refine ⟨hE, n - 1, by omega, ?_⟩
      rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
    have hdiff_ae :
        villeGoodG ε k =ᵐ[baMeasure] villeEventE ε k \ (villeJumpB 1 k ∪ villeJumpB 2 k) := by
      filter_upwards [ae_forall_tendsto_baLimitDegree] with ω hω
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩
    have hE_meas := baFiltration.le (k - 1) _ (measurableSet_villeEventE ε k)
    have hB_meas := (measurableSet_villeJumpB 1 k).union (measurableSet_villeJumpB 2 k)
    have hE_eq_diff :
        villeEventE ε k =
          (villeEventE ε k \ (villeJumpB 1 k ∪ villeJumpB 2 k)) ∪
            (villeEventE ε k ∩ (villeJumpB 1 k ∪ villeJumpB 2 k)) :=
      (Set.sdiff_union_inter _ _).symm
    have hdisj_diff :
        Disjoint (villeEventE ε k \ (villeJumpB 1 k ∪ villeJumpB 2 k))
          (villeEventE ε k ∩ (villeJumpB 1 k ∪ villeJumpB 2 k)) :=
      disjoint_sdiff_self_left.mono_right Set.inter_subset_right
    have hE_split :
        baMeasure.real (villeEventE ε k) ≤
          baMeasure.real (villeEventE ε k \ (villeJumpB 1 k ∪ villeJumpB 2 k)) +
            (baMeasure.real (villeEventE ε k ∩ villeJumpB 1 k) +
              baMeasure.real (villeEventE ε k ∩ villeJumpB 2 k)) := by
      have hu1 : baMeasure.real (villeEventE ε k) =
          baMeasure.real (villeEventE ε k \ (villeJumpB 1 k ∪ villeJumpB 2 k)) +
            baMeasure.real (villeEventE ε k ∩ (villeJumpB 1 k ∪ villeJumpB 2 k)) := by
        conv_lhs => rw [hE_eq_diff]
        exact measureReal_union hdisj_diff (hE_meas.inter hB_meas)
      have hu2 :
          baMeasure.real (villeEventE ε k ∩ (villeJumpB 1 k ∪ villeJumpB 2 k)) ≤
            baMeasure.real (villeEventE ε k ∩ villeJumpB 1 k) +
              baMeasure.real (villeEventE ε k ∩ villeJumpB 2 k) := by
        rw [Set.inter_union_distrib_left]
        exact measureReal_union_le _ _
      linarith
    have hb1 : baMeasure.real (villeEventE ε k ∩ villeJumpB 1 k) ≤
        (1 / 3 : ℝ) * baMeasure.real (villeEventE ε k) :=
      (measureReal_mono hsub1).trans hv1
    have hb2 : baMeasure.real (villeEventE ε k ∩ villeJumpB 2 k) ≤
        (1 / 3 : ℝ) * baMeasure.real (villeEventE ε k) :=
      (measureReal_mono hsub2).trans hv2
    rw [measureReal_congr hdiff_ae, ← measureReal_congr (villeEventE_ae_eq ε k)]
    linarith
  · have hemp : firstHitBad ε k = ∅ := by simp [firstHitBad, hk]
    rw [hemp, measureReal_empty, mul_zero]
    exact measureReal_nonneg

private lemma villeGoodG_subset (ε : ℝ) (k : ℕ) :
    villeGoodG ε k ⊆
      {ω : BAHistory |
        baLimitDegree 1 ω * (baLimitDegree 2 ω) ^ 2 ≤ 27 * ε ∧
        baLimitDegree 2 ω * (baLimitDegree 1 ω) ^ 2 ≤ 27 * ε} := by
  intro ω hω
  obtain ⟨⟨hEk, hnotB⟩, hlim⟩ := hω
  have hk : 2 ≤ k := by
    by_contra hlt
    simp [villeEventE, firstHitBad, hlt] at hEk
  have hbadk : adamEveNotInPacketAt ε k ω := by
    have h1 := hEk.1
    have h1' :
        adamEveNotInPacketAt ε k ω ∧
          ∀ m, 2 ≤ m → m < k → ¬ adamEveNotInPacketAt ε m ω := by
      simpa only [Set.mem_ofPred_eq, firstHitBad, ite_eq_left hk] using h1
    exact h1'.1
  have hnot1 : ∀ n ≥ k, baRenormDegree ω 1 n ≤ 3 * baRenormDegree ω 1 k := by
    intro n hnk
    by_contra hgt
    push Not at hgt
    exact hnotB (Or.inl ⟨n, hnk, hgt.le⟩)
  have hnot2 : ∀ n ≥ k, baRenormDegree ω 2 n ≤ 3 * baRenormDegree ω 2 k := by
    intro n hnk
    by_contra hgt
    push Not at hgt
    exact hnotB (Or.inr ⟨n, hnk, hgt.le⟩)
  have hL1 : baLimitDegree 1 ω ≤ 3 * baRenormDegree ω 1 k :=
    le_of_tendsto' ((hlim 1 le_rfl).comp (tendsto_add_atTop_nat k)) fun m ↦
      hnot1 (m + k) (Nat.le_add_left k m)
  have hL2 : baLimitDegree 2 ω ≤ 3 * baRenormDegree ω 2 k :=
    le_of_tendsto' ((hlim 2 (by omega)).comp (tendsto_add_atTop_nat k)) fun m ↦
      hnot2 (m + k) (Nat.le_add_left k m)
  have hL1_nn : 0 ≤ baLimitDegree 1 ω :=
    ge_of_tendsto' (hlim 1 le_rfl) fun n ↦ baRenormDegree_nonneg ω 1 n
  have hL2_nn : 0 ≤ baLimitDegree 2 ω :=
    ge_of_tendsto' (hlim 2 (by omega)) fun n ↦ baRenormDegree_nonneg ω 2 n
  have hD1_nn : 0 ≤ baRenormDegree ω 1 k := baRenormDegree_nonneg ω 1 k
  have hD2_nn : 0 ≤ baRenormDegree ω 2 k := baRenormDegree_nonneg ω 2 k
  refine ⟨?_, ?_⟩
  · calc baLimitDegree 1 ω * (baLimitDegree 2 ω) ^ 2
      _ ≤ (3 * baRenormDegree ω 1 k) * (3 * baRenormDegree ω 2 k) ^ 2 :=
          mul_le_mul hL1
            (sq_le_sq.2 (by rwa [abs_of_nonneg hL2_nn, abs_of_nonneg (by positivity)]))
            (sq_nonneg _) (by positivity)
      _ = 27 * (baRenormDegree ω 1 k * (baRenormDegree ω 2 k) ^ 2) := by ring
      _ ≤ 27 * ε := by linarith [hbadk.1]
  · calc baLimitDegree 2 ω * (baLimitDegree 1 ω) ^ 2
      _ ≤ (3 * baRenormDegree ω 2 k) * (3 * baRenormDegree ω 1 k) ^ 2 :=
          mul_le_mul hL2
            (sq_le_sq.2 (by rwa [abs_of_nonneg hL1_nn, abs_of_nonneg (by positivity)]))
            (sq_nonneg _) (by positivity)
      _ = 27 * (baRenormDegree ω 2 k * (baRenormDegree ω 1 k) ^ 2) := by ring
      _ ≤ 27 * ε := by linarith [hbadk.2]

/-- Stopped Ville maximal bound (lines 424–427):
`(1 / 3) * baMeasure.real {ω | ∃ n ≥ 2, adamEveNotInPacketAt ε n ω} ≤
 baMeasure.real {ω | baLimitDegree 1 ω * (baLimitDegree 2 ω)^2 ≤ 27 * ε ∧
 baLimitDegree 2 ω * (baLimitDegree 1 ω)^2 ≤ 27 * ε}`. -/
theorem measureReal_exists_adamEveNotInPacketAt_le {ε : ℝ} (hε : 0 < ε) :
    (1 / 3 : ℝ) * baMeasure.real {ω : BAHistory | ∃ n ≥ 2, adamEveNotInPacketAt ε n ω} ≤
      baMeasure.real
        {ω : BAHistory |
          baLimitDegree 1 ω * (baLimitDegree 2 ω) ^ 2 ≤ 27 * ε ∧
          baLimitDegree 2 ω * (baLimitDegree 1 ω) ^ 2 ≤ 27 * ε} := by
  let _ := hε
  have hG_disj : Pairwise (Disjoint on villeGoodG ε) := fun k₁ k₂ hne ↦
    Disjoint.mono (fun _ h ↦ h.1.1.1) (fun _ h ↦ h.1.1.1) (pairwise_disjoint_firstHitBad ε hne)
  have hfin_bound : ∀ N : ℕ,
      (1 / 3 : ℝ) * baMeasure.real (⋃ k ∈ Finset.range N, firstHitBad ε k) ≤
        baMeasure.real
          {ω : BAHistory |
            baLimitDegree 1 ω * (baLimitDegree 2 ω) ^ 2 ≤ 27 * ε ∧
            baLimitDegree 2 ω * (baLimitDegree 1 ω) ^ 2 ≤ 27 * ε} := by
    intro N
    have hsum1 : baMeasure.real (⋃ k ∈ Finset.range N, firstHitBad ε k) =
        ∑ k ∈ Finset.range N, baMeasure.real (firstHitBad ε k) :=
      measureReal_biUnion_finset
        ((pairwise_disjoint_firstHitBad ε).set_pairwise (↑(Finset.range N)))
        fun k _ ↦ baFiltration.le (k - 1) _ (measurableSet_firstHitBad ε k)
    have hsum2 : baMeasure.real (⋃ k ∈ Finset.range N, villeGoodG ε k) =
        ∑ k ∈ Finset.range N, baMeasure.real (villeGoodG ε k) :=
      measureReal_biUnion_finset (hG_disj.set_pairwise (↑(Finset.range N)))
        fun k _ ↦ measurableSet_villeGoodG ε k
    have hsubN : (⋃ k ∈ Finset.range N, villeGoodG ε k) ⊆
        {ω : BAHistory |
          baLimitDegree 1 ω * (baLimitDegree 2 ω) ^ 2 ≤ 27 * ε ∧
          baLimitDegree 2 ω * (baLimitDegree 1 ω) ^ 2 ≤ 27 * ε} :=
      Set.iUnion₂_subset fun k _ ↦ villeGoodG_subset ε k
    calc (1 / 3 : ℝ) * baMeasure.real (⋃ k ∈ Finset.range N, firstHitBad ε k)
      _ = ∑ k ∈ Finset.range N, ((1 / 3 : ℝ) * baMeasure.real (firstHitBad ε k)) := by
          rw [hsum1, Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range N, baMeasure.real (villeGoodG ε k) :=
          Finset.sum_le_sum fun k _ ↦ villeGoodG_step ε k
      _ = baMeasure.real (⋃ k ∈ Finset.range N, villeGoodG ε k) := hsum2.symm
      _ ≤ baMeasure.real
            {ω : BAHistory |
              baLimitDegree 1 ω * (baLimitDegree 2 ω) ^ 2 ≤ 27 * ε ∧
              baLimitDegree 2 ω * (baLimitDegree 1 ω) ^ 2 ≤ 27 * ε} := measureReal_mono hsubN
  let s : ℕ → Set BAHistory := fun N ↦ ⋃ k ∈ Finset.range N, firstHitBad ε k
  have hs_mono : Monotone s := fun _ _ hab ↦
    Set.biUnion_subset_biUnion_left (Finset.range_mono hab)
  have hs_union : (⋃ N : ℕ, s N) = ⋃ k : ℕ, firstHitBad ε k := by
    ext ω
    simp only [s, Set.mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨N, k, _, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, h⟩⟩
  have htend : Tendsto (fun N ↦ (1 / 3 : ℝ) * baMeasure.real (s N)) atTop
      (nhds ((1 / 3 : ℝ) *
        baMeasure.real {ω : BAHistory | ∃ n ≥ 2, adamEveNotInPacketAt ε n ω})) := by
    rw [exists_bad_eq_iUnion_firstHitBad ε, ← hs_union]
    have h1 := (ENNReal.tendsto_toReal (measure_ne_top baMeasure _)).comp
      (tendsto_measure_iUnion_atTop hs_mono)
    exact h1.const_mul (1 / 3 : ℝ)
  exact le_of_tendsto' htend hfin_bound

/-! ### 2. Proposition 2 (`\label{prop:adam_in_the_packet}`) -/

private lemma measurableSet_of_depends_on_prefix (k : ℕ) (S : Set BAHistory)
    (hdep : ∀ ω₁ ω₂ : BAHistory, (∀ j ≤ k, ω₁ j = ω₂ j) → (ω₁ ∈ S ↔ ω₂ ∈ S)) :
    MeasurableSet S := by
  let extPrefix : ((i : ↥(Finset.Iic k)) → ℕ) → BAHistory := fun x j ↦
    if hj : j ≤ k then x ⟨j, Finset.mem_Iic.2 hj⟩ else 0
  have heq : S = Preorder.frestrictLe k ⁻¹' {x | extPrefix x ∈ S} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    refine hdep ω (extPrefix (Preorder.frestrictLe k ω)) fun j hj ↦ ?_
    simp [extPrefix, hj, Preorder.frestrictLe_apply]
  rw [heq]
  exact (Preorder.measurable_frestrictLe k) (MeasurableSet.of_discrete)

private lemma measurableSet_adam_in_baTheoremPacket (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    MeasurableSet
      {ω : BAHistory | (⟨0, by omega⟩ : Fin n) ∈ baTheoremPacket ε (baTree ω n)} := by
  refine measurableSet_of_depends_on_prefix (n - 1) _ fun ω₁ ω₂ hagree ↦ ?_
  have htree : baTree ω₁ n = baTree ω₂ n := by
    ext u v
    simp only [baTree_def]
    rw [hagree v.1 (by omega), hagree u.1 (by omega)]
  simp [htree]

/-- **Proposition 2** (`\label{prop:adam_in_the_packet}`): for every `η ∈ (0, 1)` and all
sufficiently small `ε > 0`, Adam (`vertex 1`, index `0`) belongs to `baTheoremPacket ε (baTree ω n)`
for all `n ≥ 1` with probability at least `1 - ε^(1 - η)`. -/
theorem prop_adam_in_the_packet {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      1 - ε ^ (1 - η) ≤
        baMeasure.real
          {ω : BAHistory | ∀ n : ℕ, (hn : 1 ≤ n) →
            (⟨0, by omega⟩ : Fin n) ∈ baTheoremPacket ε (baTree ω n)} := by
  obtain ⟨δ₁, hδ₁, hlim⟩ :=
    target_adam_eve_not_in_limit_packet_le (η := η / 2) (by linarith) (by linarith)
  let C : ℝ := 3 * (27 : ℝ) ^ (1 - η / 2)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min (min 1 (δ₁ / 27)) ((1 / C) ^ (2 / η)), by positivity, fun ε hε0 hε ↦ ?_⟩
  have hε1 : ε < 1 := lt_of_lt_of_le hε (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε2 : 27 * ε < δ₁ := by
    have hlt : ε < δ₁ / 27 := lt_of_lt_of_le hε (le_trans (min_le_left _ _) (min_le_right _ _))
    linarith
  have hε3 : ε < (1 / C) ^ (2 / η) := lt_of_lt_of_le hε (min_le_right _ _)
  have hstop := measureReal_exists_adamEveNotInPacketAt_le hε0
  rw [baMeasure_adam_eve_not_in_limit_packet_eq (27 * ε)] at hstop
  have hlim_bound := hlim (27 * ε) (by positivity) hε2
  have hC_bound : C * ε ^ (η / 2) ≤ 1 := by
    have hpow : ε ^ (η / 2) ≤ ((1 / C) ^ (2 / η)) ^ (η / 2) :=
      Real.rpow_le_rpow hε0.le hε3.le (by positivity)
    rw [← Real.rpow_mul (by positivity)] at hpow
    have hexp1 : (2 / η) * (η / 2) = 1 := by field_simp [hη0.ne']
    rw [hexp1, Real.rpow_one] at hpow
    calc C * ε ^ (η / 2) ≤ C * (1 / C) := mul_le_mul_of_nonneg_left hpow hC.le
      _ = 1 := mul_one_div_cancel hC.ne'
  have hbad_bound :
      baMeasure.real {ω : BAHistory | ∃ n ≥ 2, adamEveNotInPacketAt ε n ω} ≤ ε ^ (1 - η) := by
    have h27 : (27 * ε) ^ (1 - η / 2) = (27 : ℝ) ^ (1 - η / 2) * ε ^ (1 - η / 2) :=
      Real.mul_rpow (by norm_num) hε0.le
    have hsplit_exp : ε ^ (1 - η / 2) = ε ^ (η / 2) * ε ^ (1 - η) := by
      rw [← Real.rpow_add hε0]
      congr 1
      ring
    calc baMeasure.real {ω : BAHistory | ∃ n ≥ 2, adamEveNotInPacketAt ε n ω}
      _ = 3 * ((1 / 3 : ℝ) *
            baMeasure.real {ω : BAHistory | ∃ n ≥ 2, adamEveNotInPacketAt ε n ω}) := by ring
      _ ≤ 3 * (27 * ε) ^ (1 - η / 2) := by linarith
      _ = (C * ε ^ (η / 2)) * ε ^ (1 - η) := by dsimp [C]; rw [h27, hsplit_exp]; ring
      _ ≤ 1 * ε ^ (1 - η) := mul_le_mul_of_nonneg_right hC_bound (Real.rpow_nonneg hε0.le _)
      _ = ε ^ (1 - η) := one_mul _
  let GoodAdam : Set BAHistory :=
    {ω : BAHistory | ∀ n : ℕ, (hn : 1 ≤ n) →
      (⟨0, by omega⟩ : Fin n) ∈ baTheoremPacket ε (baTree ω n)}
  have hGood_meas : MeasurableSet GoodAdam := by
    have heq : GoodAdam =
        ⋂ n : ℕ, ⋂ hn : 1 ≤ n,
          {ω : BAHistory | (⟨0, by omega⟩ : Fin n) ∈ baTheoremPacket ε (baTree ω n)} := by
      ext ω; simp [GoodAdam]
    rw [heq]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun hn ↦
      measurableSet_adam_in_baTheoremPacket ε hn
  have hcompl_sub :
      GoodAdamᶜ ⊆
        {ω : BAHistory | ∃ n ≥ 2, adamEveNotInPacketAt ε n ω} ∪
          {ω : BAHistory | ¬ baHistoryValid ω} := by
    intro ω hω
    by_cases hvalid : baHistoryValid ω
    · left
      by_contra hnot
      exact hω fun n hn ↦
        adam_mem_baTheoremPacket_of_not_bad hvalid (fun m hm2 hbad ↦ hnot ⟨m, hm2, hbad⟩) hn
    · exact Or.inr hvalid
  have hnull : baMeasure.real {ω : BAHistory | ¬ baHistoryValid ω} = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.1 ae_baHistoryValid
  have hcompl_le : baMeasure.real GoodAdamᶜ ≤ ε ^ (1 - η) := by
    calc baMeasure.real GoodAdamᶜ
      _ ≤ baMeasure.real
            ({ω : BAHistory | ∃ n ≥ 2, adamEveNotInPacketAt ε n ω} ∪
              {ω : BAHistory | ¬ baHistoryValid ω}) := measureReal_mono hcompl_sub
      _ ≤ baMeasure.real {ω : BAHistory | ∃ n ≥ 2, adamEveNotInPacketAt ε n ω} +
            baMeasure.real {ω : BAHistory | ¬ baHistoryValid ω} := measureReal_union_le _ _
      _ ≤ ε ^ (1 - η) + 0 := by linarith
      _ = ε ^ (1 - η) := add_zero _
  rw [measureReal_compl hGood_meas, probReal_univ] at hcompl_le
  linarith

end Papers.arxiv_2303_04752

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prathamesh Mayekar, Jonathan Scarlett,
   Vincent Y. F. Tan, "Communication-Constrained Bandits under Additive Gaussian Noise",
   arXiv:2304.12680 (v2), https://arxiv.org/abs/2304.12680. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12680.Defs

/-!
# Shifted-Start UCB Indices and Classical UCB Algorithm

This module defines shifted-start pull counts, empirical means, Upper Confidence Bound (UCB)
indices, deterministic UCB arm selection, the classical direct-feedback UCB scheme `ucbScheme`,
and the general Phase-2 UCB predicate `IsUCBFrom` from Section 2 of Mayekar, Scarlett, and Tan
(`arXiv:2304.12680v2`).

## Main declarations

* `Papers.«arxiv-2304.12680».pullCountFrom`, `Papers.«arxiv-2304.12680».empMeanFrom`,
  `Papers.«arxiv-2304.12680».ucbIndexFrom`: pull counts, empirical means, and UCB indices computed
  from a starting round `T₀` onward (specializing at `T₀ = 0` to `pullCount`, `empMean`, and
  `ucbIndex`).
* `Papers.«arxiv-2304.12680».ucbSelectArm`, `Papers.«arxiv-2304.12680».ucbAlgorithm`,
  `Papers.«arxiv-2304.12680».ucbScheme`, `Papers.«arxiv-2304.12680».IsUCBFrom`: deterministic UCB
  arm selection, the classical direct-feedback UCB scheme, and the general Phase-2 UCB predicate.
-/

@[expose] public section

namespace Papers.arxiv_2304_12680

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators

/-! ### Shifted-start UCB indices and classical UCB algorithm -/

section UCBDefinitions

/-- Number of times arm `k : Fin K` has been pulled in rounds `s : Fin T` with `T₀ ≤ s.val` and
`s < t` in transcript `tr : Transcript K T`. -/
def pullCountFrom {K T : ℕ} (T₀ : ℕ) (tr : Transcript K T) (t : Fin T) (k : Fin K) : ℕ :=
  (Finset.univ.filter fun s : Fin T ↦ T₀ ≤ s.val ∧ s < t ∧ (tr s).1 = k).card

theorem pullCountFrom_def {K T : ℕ} (T₀ : ℕ) (tr : Transcript K T) (t : Fin T) (k : Fin K) :
    pullCountFrom T₀ tr t k =
      (Finset.univ.filter fun s : Fin T ↦ T₀ ≤ s.val ∧ s < t ∧ (tr s).1 = k).card := rfl

/-- At `T₀ = 0`, `pullCountFrom 0` coincides with `pullCount`. -/
theorem pullCountFrom_zero {K T : ℕ} (tr : Transcript K T) (t : Fin T) (k : Fin K) :
    pullCountFrom 0 tr t k = pullCount tr t k := by
  rw [pullCountFrom_def, pullCount_def]
  simp only [Nat.zero_le, true_and]

/-- Empirical mean of decoded rewards `xhat : Fin T → ℝ` for arm `k` across rounds `s : Fin T` with
`T₀ ≤ s.val` and `s < t` (returning `0` when `pullCountFrom T₀ tr t k = 0`). -/
noncomputable def empMeanFrom {K T : ℕ} (T₀ : ℕ) (tr : Transcript K T) (xhat : Fin T → ℝ)
    (t : Fin T) (k : Fin K) : ℝ :=
  (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ T₀ ≤ s.val ∧ s < t ∧ (tr s).1 = k), xhat s) /
    (pullCountFrom T₀ tr t k : ℝ)

theorem empMeanFrom_def {K T : ℕ} (T₀ : ℕ) (tr : Transcript K T) (xhat : Fin T → ℝ)
    (t : Fin T) (k : Fin K) :
    empMeanFrom T₀ tr xhat t k =
      (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ T₀ ≤ s.val ∧ s < t ∧ (tr s).1 = k), xhat s) /
        (pullCountFrom T₀ tr t k : ℝ) := rfl

/-- At `T₀ = 0`, `empMeanFrom 0` coincides with `empMean`. -/
theorem empMeanFrom_zero {K T : ℕ} (tr : Transcript K T) (xhat : Fin T → ℝ)
    (t : Fin T) (k : Fin K) :
    empMeanFrom 0 tr xhat t k = empMean tr xhat t k := by
  rw [empMeanFrom_def, empMean_def, pullCountFrom_zero]
  simp only [Nat.zero_le, true_and]

/-- Upper confidence bound index $\mathrm{UCB}_k(t; \eta)$ computed from rounds `s ≥ T₀` strictly
before `t : Fin T` (`⊤ : EReal` when `pullCountFrom T₀ tr t k = 0`, and
`empMeanFrom T₀ tr xhat t k + √(4 * η * ln T / pullCountFrom T₀ tr t k)` otherwise). -/
noncomputable def ucbIndexFrom {K T : ℕ} (T₀ : ℕ) (tr : Transcript K T) (xhat : Fin T → ℝ)
    (η : ℝ) (t : Fin T) (k : Fin K) : EReal :=
  if pullCountFrom T₀ tr t k = 0 then ⊤
  else ((empMeanFrom T₀ tr xhat t k +
    Real.sqrt (4 * η * Real.log T / (pullCountFrom T₀ tr t k : ℝ)) : ℝ) : EReal)

theorem ucbIndexFrom_def {K T : ℕ} (T₀ : ℕ) (tr : Transcript K T) (xhat : Fin T → ℝ)
    (η : ℝ) (t : Fin T) (k : Fin K) :
    ucbIndexFrom T₀ tr xhat η t k =
      if pullCountFrom T₀ tr t k = 0 then ⊤
      else ((empMeanFrom T₀ tr xhat t k +
        Real.sqrt (4 * η * Real.log T / (pullCountFrom T₀ tr t k : ℝ)) : ℝ) : EReal) := rfl

/-- At `T₀ = 0`, `ucbIndexFrom 0` coincides with `ucbIndex`. -/
theorem ucbIndexFrom_zero {K T : ℕ} (tr : Transcript K T) (xhat : Fin T → ℝ)
    (η : ℝ) (t : Fin T) (k : Fin K) :
    ucbIndexFrom 0 tr xhat η t k = ucbIndex tr xhat η t k := by
  rw [ucbIndexFrom_def, ucbIndex_def, pullCountFrom_zero, empMeanFrom_zero]

/-- Extend a partial history `h : History K t.val` to a full transcript by padding rounds `≥ t`
with `(0, 0)`. -/
def extendHistory {K T : ℕ} [NeZero K] (t : Fin T) (h : History K t.val) :
    Transcript K T :=
  fun s ↦ if hs : s.val < t.val then h ⟨s.val, hs⟩ else (0, 0)

theorem extendHistory_def {K T : ℕ} [NeZero K] (t : Fin T) (h : History K t.val) :
    extendHistory t h = fun s ↦ if hs : s.val < t.val then h ⟨s.val, hs⟩ else (0, 0) := rfl

theorem extendHistory_of_lt {K T : ℕ} [NeZero K] (t : Fin T) (h : History K t.val)
    {s : Fin T} (hs : s.val < t.val) :
    extendHistory t h s = h ⟨s.val, hs⟩ :=
  dite_eq_left hs

theorem ucbIndexFrom_extendHistory_eq {K T : ℕ} [NeZero K] (T₀ : ℕ) (η : ℝ) (t : Fin T)
    (h : History K t.val) (tr : Transcript K T)
    (htr : ∀ (s : Fin T) (hs : s.val < t.val), tr s = h ⟨s.val, hs⟩) (k : Fin K) :
    ucbIndexFrom T₀ (extendHistory t h) (fun s ↦ (extendHistory t h s).2) η t k =
      ucbIndexFrom T₀ tr (fun s ↦ (tr s).2) η t k := by
  have hfilt : (Finset.univ.filter fun s : Fin T ↦
      T₀ ≤ s.val ∧ s < t ∧ (extendHistory t h s).1 = k) =
      (Finset.univ.filter fun s : Fin T ↦ T₀ ≤ s.val ∧ s < t ∧ (tr s).1 = k) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hs : s.val < t.val := h2
      rw [extendHistory_of_lt t h hs, ← htr s hs] at h3
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      have hs : s.val < t.val := h2
      refine ⟨h1, h2, ?_⟩
      rw [extendHistory_of_lt t h hs, ← htr s hs]
      exact h3
  have hcnt : pullCountFrom T₀ (extendHistory t h) t k = pullCountFrom T₀ tr t k := by
    simp [pullCountFrom, hfilt]
  have hmean : empMeanFrom T₀ (extendHistory t h) (fun s ↦ (extendHistory t h s).2) t k =
      empMeanFrom T₀ tr (fun s ↦ (tr s).2) t k := by
    simp only [empMeanFrom, hcnt]
    congr 1
    rw [hfilt]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hlt : s.val < t.val := (Finset.mem_filter.mp hs).2.2.1
    rw [extendHistory_of_lt t h hlt, ← htr s hlt]
  simp [ucbIndexFrom, hcnt, hmean]

private lemma measurable_ucbIndexFrom_extendHistory {K T : ℕ} [NeZero K]
    (T₀ : ℕ) (η : ℝ) (t : Fin T) (k : Fin K) :
    Measurable (fun h : History K t.val ↦
      ucbIndexFrom T₀ (extendHistory t h) (fun s ↦ (extendHistory t h s).2) η t k) := by
  classical
  let S : Finset (Fin T) := Finset.univ.filter fun s : Fin T ↦ T₀ ≤ s.val ∧ s < t
  have hcnt_eq : ∀ h : History K t.val,
      pullCountFrom T₀ (extendHistory t h) t k =
        ∑ s ∈ S, if (extendHistory t h s).1 = k then 1 else 0 := by
    intro h
    have hfilt : (Finset.univ.filter fun s : Fin T ↦
        T₀ ≤ s.val ∧ s < t ∧ (extendHistory t h s).1 = k) =
        S.filter (fun s ↦ (extendHistory t h s).1 = k) := by
      ext s; simp [S, and_assoc]
    rw [pullCountFrom, hfilt, Finset.card_filter]
  have hsum_eq : ∀ h : History K t.val,
      (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦
          T₀ ≤ s.val ∧ s < t ∧ (extendHistory t h s).1 = k), (extendHistory t h s).2) =
        ∑ s ∈ S, if (extendHistory t h s).1 = k then (extendHistory t h s).2 else 0 := by
    intro h
    rw [← Finset.sum_filter]
    congr 1
    ext s
    simp [S, and_assoc]
  have hmeas_ext : ∀ s : Fin T, Measurable (fun h : History K t.val ↦ extendHistory t h s) := by
    intro s
    dsimp [extendHistory]
    split_ifs with hs
    · exact measurable_pi_apply (⟨s.val, hs⟩ : Fin t.val)
    · exact measurable_const
  have hmeas_cnt : Measurable (fun h : History K t.val ↦
      pullCountFrom T₀ (extendHistory t h) t k) := by
    simp_rw [hcnt_eq]
    refine Finset.measurable_sum S fun s _ ↦ ?_
    exact Measurable.ite
      (measurableSet_eq_fun (measurable_fst.comp (hmeas_ext s)) measurable_const)
      measurable_const measurable_const
  have hmeas_sum : Measurable (fun h : History K t.val ↦
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦
        T₀ ≤ s.val ∧ s < t ∧ (extendHistory t h s).1 = k), (extendHistory t h s).2) := by
    simp_rw [hsum_eq]
    refine Finset.measurable_sum S fun s _ ↦ ?_
    exact Measurable.ite
      (measurableSet_eq_fun (measurable_fst.comp (hmeas_ext s)) measurable_const)
      (measurable_snd.comp (hmeas_ext s)) measurable_const
  have hmeas_mean : Measurable (fun h : History K t.val ↦
      empMeanFrom T₀ (extendHistory t h) (fun s ↦ (extendHistory t h s).2) t k) :=
    hmeas_sum.div (measurable_from_top.comp hmeas_cnt)
  have hmeas_bonus : Measurable (fun h : History K t.val ↦
      Real.sqrt (4 * η * Real.log T / (pullCountFrom T₀ (extendHistory t h) t k : ℝ))) :=
    (measurable_const.div (measurable_from_top.comp hmeas_cnt)).sqrt
  simp_rw [ucbIndexFrom]
  exact Measurable.ite
    (measurableSet_eq_fun hmeas_cnt measurable_const)
    measurable_const
    (measurable_coe_real_ereal.comp (hmeas_mean.add hmeas_bonus))

lemma ucb_maximizer_nonempty {K T : ℕ} [NeZero K] (T₀ : ℕ) (η : ℝ) (t : Fin T)
    (h : History K t.val) :
    (Finset.univ.filter fun k : Fin K ↦ ∀ j : Fin K,
      ucbIndexFrom T₀ (extendHistory t h) (fun s ↦ (extendHistory t h s).2) η t j ≤
      ucbIndexFrom T₀ (extendHistory t h) (fun s ↦ (extendHistory t h s).2) η t k).Nonempty := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin K ↦ ucbIndexFrom T₀ (extendHistory t h) (fun s ↦ (extendHistory t h s).2) η t k)
    Finset.univ_nonempty
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun j ↦ hk j (Finset.mem_univ j)⟩⟩

/-- Deterministic UCB arm selection at round `t : Fin T` given prefix history `h : History K t.val`,
breaking ties deterministically in favor of the smallest arm index maximizing `ucbIndexFrom`. -/
noncomputable def ucbSelectArm {K T : ℕ} [NeZero K] (T₀ : ℕ) (η : ℝ) (t : Fin T)
    (h : History K t.val) : Fin K :=
  (Finset.univ.filter fun k : Fin K ↦ ∀ j : Fin K,
    ucbIndexFrom T₀ (extendHistory t h) (fun s ↦ (extendHistory t h s).2) η t j ≤
    ucbIndexFrom T₀ (extendHistory t h) (fun s ↦ (extendHistory t h s).2) η t k).min'
    (ucb_maximizer_nonempty T₀ η t h)

theorem ucbSelectArm_def {K T : ℕ} [NeZero K] (T₀ : ℕ) (η : ℝ) (t : Fin T)
    (h : History K t.val) :
    ucbSelectArm T₀ η t h =
      (Finset.univ.filter fun k : Fin K ↦ ∀ j : Fin K,
        ucbIndexFrom T₀ (extendHistory t h) (fun s ↦ (extendHistory t h s).2) η t j ≤
        ucbIndexFrom T₀ (extendHistory t h) (fun s ↦ (extendHistory t h s).2) η t k).min'
        (ucb_maximizer_nonempty T₀ η t h) := rfl

/-- `ucbSelectArm T₀ η t h` maximizes `ucbIndexFrom` over all `k : Fin K`. -/
theorem ucbSelectArm_spec {K T : ℕ} [NeZero K] (T₀ : ℕ) (η : ℝ) (t : Fin T)
    (h : History K t.val) (k : Fin K) :
    ucbIndexFrom T₀ (extendHistory t h) (fun s ↦ (extendHistory t h s).2) η t k ≤
      ucbIndexFrom T₀ (extendHistory t h) (fun s ↦ (extendHistory t h s).2) η t
        (ucbSelectArm T₀ η t h) := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun a : Fin K ↦ ∀ j : Fin K,
      ucbIndexFrom T₀ (extendHistory t h) (fun s ↦ (extendHistory t h s).2) η t j ≤
      ucbIndexFrom T₀ (extendHistory t h) (fun s ↦ (extendHistory t h s).2) η t a)
    (ucb_maximizer_nonempty T₀ η t h)
  exact (Finset.mem_filter.mp hmem).2 k

/-- Measurability of `ucbSelectArm T₀ η t`. -/
theorem measurable_ucbSelectArm {K T : ℕ} [NeZero K] (T₀ : ℕ) (η : ℝ) (t : Fin T) :
    Measurable (ucbSelectArm (K := K) (T := T) T₀ η t) := by
  refine measurable_to_countable' fun k ↦ ?_
  let idx : Fin K → History K t.val → EReal := fun j h ↦
    ucbIndexFrom T₀ (extendHistory t h) (fun s ↦ (extendHistory t h s).2) η t j
  have hidx : ∀ j : Fin K, Measurable (idx j) := measurable_ucbIndexFrom_extendHistory T₀ η t
  have hset : (ucbSelectArm T₀ η t) ⁻¹' {k} =
      (⋂ j : Fin K, {h | idx j h ≤ idx k h}) ∩
        (⋂ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k' < k),
          (⋂ j : Fin K, {h | idx j h ≤ idx k' h})ᶜ) := by
    ext h
    let M : Finset (Fin K) := Finset.univ.filter fun a : Fin K ↦ ∀ j : Fin K, idx j h ≤ idx a h
    have hM_ne : M.Nonempty := ucb_maximizer_nonempty T₀ η t h
    have hsel : ucbSelectArm T₀ η t h = M.min' hM_ne := rfl
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      not_forall]
    constructor
    · intro heq
      have hmem : M.min' hM_ne ∈ M := Finset.min'_mem M hM_ne
      rw [← hsel, heq] at hmem
      refine ⟨(Finset.mem_filter.mp hmem).2, fun k' hk' ↦ ?_⟩
      by_contra hall
      push Not at hall
      have hmem' : k' ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ k', hall⟩
      have hle : M.min' hM_ne ≤ k' := Finset.min'_le M k' hmem'
      rw [← hsel, heq] at hle
      exact not_lt_of_ge hle hk'
    · rintro ⟨hmax, hmin⟩
      have hmem : k ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmax⟩
      rw [hsel]
      refine le_antisymm (Finset.min'_le M k hmem) ?_
      by_contra hlt
      push Not at hlt
      obtain ⟨j, hj⟩ := hmin (M.min' hM_ne) hlt
      exact hj ((Finset.mem_filter.mp (Finset.min'_mem M hM_ne)).2 j)
  rw [hset]
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun j ↦ measurableSet_le (hidx j) (hidx k))
    (Finset.measurableSet_biInter _ fun k' _ ↦ MeasurableSet.compl ?_)
  exact MeasurableSet.iInter fun j ↦ measurableSet_le (hidx j) (hidx k')

/-- Decode a partial history `h : History K t.val` using a round-indexed decoder `dec` on the
channel outputs `(h i).2`, padded with `0` for rounds `≥ t`. -/
def decodedHistoryRewards {K T : ℕ} (t : Fin T) (dec : Fin t.val → ℝ → ℝ)
    (h : History K t.val) (s : Fin T) : ℝ :=
  if hs : s.val < t.val then dec ⟨s.val, hs⟩ (h ⟨s.val, hs⟩).2 else 0

theorem decodedHistoryRewards_def {K T : ℕ} (t : Fin T) (dec : Fin t.val → ℝ → ℝ)
    (h : History K t.val) (s : Fin T) :
    decodedHistoryRewards t dec h s =
      if hs : s.val < t.val then dec ⟨s.val, hs⟩ (h ⟨s.val, hs⟩).2 else 0 := rfl

private lemma ucbIndexFrom_decodedHistoryRewards_eq {K T : ℕ} [NeZero K] (T₀ : ℕ) (η : ℝ)
    (t : Fin T) (dec : Fin t.val → ℝ → ℝ) (h : History K t.val)
    (tr : Transcript K T) (xhat : Fin T → ℝ)
    (htr : ∀ (s : Fin T) (hs : s.val < t.val), tr s = h ⟨s.val, hs⟩)
    (hxhat : ∀ (s : Fin T) (hs : s.val < t.val), xhat s = dec ⟨s.val, hs⟩ (h ⟨s.val, hs⟩).2)
    (k : Fin K) :
    ucbIndexFrom T₀ (extendHistory t h) (decodedHistoryRewards t dec h) η t k =
      ucbIndexFrom T₀ tr xhat η t k := by
  have hfilt : (Finset.univ.filter fun s : Fin T ↦
      T₀ ≤ s.val ∧ s < t ∧ (extendHistory t h s).1 = k) =
      (Finset.univ.filter fun s : Fin T ↦ T₀ ≤ s.val ∧ s < t ∧ (tr s).1 = k) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hs : s.val < t.val := h2
      rw [extendHistory_of_lt t h hs, ← htr s hs] at h3
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      have hs : s.val < t.val := h2
      refine ⟨h1, h2, ?_⟩
      rw [extendHistory_of_lt t h hs, ← htr s hs]
      exact h3
  have hcnt : pullCountFrom T₀ (extendHistory t h) t k = pullCountFrom T₀ tr t k := by
    simp [pullCountFrom, hfilt]
  have hmean : empMeanFrom T₀ (extendHistory t h) (decodedHistoryRewards t dec h) t k =
      empMeanFrom T₀ tr xhat t k := by
    simp only [empMeanFrom, hcnt]
    congr 1
    rw [hfilt]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hlt : s.val < t.val := (Finset.mem_filter.mp hs).2.2.1
    rw [decodedHistoryRewards, dite_eq_left hlt, ← hxhat s hlt]
  simp [ucbIndexFrom, hcnt, hmean]

private lemma measurable_ucbIndexFrom_decoded {K T : ℕ} [NeZero K]
    (T₀ : ℕ) (η : ℝ) (t : Fin T) (dec : Fin t.val → ℝ → ℝ)
    (hdec : ∀ i : Fin t.val, Measurable (dec i)) (k : Fin K) :
    Measurable (fun h : History K t.val ↦
      ucbIndexFrom T₀ (extendHistory t h) (decodedHistoryRewards t dec h) η t k) := by
  classical
  let S : Finset (Fin T) := Finset.univ.filter fun s : Fin T ↦ T₀ ≤ s.val ∧ s < t
  have hcnt_eq : ∀ h : History K t.val,
      pullCountFrom T₀ (extendHistory t h) t k =
        ∑ s ∈ S, if (extendHistory t h s).1 = k then 1 else 0 := by
    intro h
    have hfilt : (Finset.univ.filter fun s : Fin T ↦
        T₀ ≤ s.val ∧ s < t ∧ (extendHistory t h s).1 = k) =
        S.filter (fun s ↦ (extendHistory t h s).1 = k) := by
      ext s; simp [S, and_assoc]
    rw [pullCountFrom, hfilt, Finset.card_filter]
  have hsum_eq : ∀ h : History K t.val,
      (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦
          T₀ ≤ s.val ∧ s < t ∧ (extendHistory t h s).1 = k),
        decodedHistoryRewards t dec h s) =
        ∑ s ∈ S, if (extendHistory t h s).1 = k then decodedHistoryRewards t dec h s else 0 := by
    intro h
    rw [← Finset.sum_filter]
    congr 1
    ext s
    simp [S, and_assoc]
  have hmeas_ext : ∀ s : Fin T, Measurable (fun h : History K t.val ↦ extendHistory t h s) := by
    intro s
    dsimp [extendHistory]
    split_ifs with hs
    · exact measurable_pi_apply (⟨s.val, hs⟩ : Fin t.val)
    · exact measurable_const
  have hmeas_rew : ∀ s : Fin T,
      Measurable (fun h : History K t.val ↦ decodedHistoryRewards t dec h s) := by
    intro s
    dsimp [decodedHistoryRewards]
    split_ifs with hs
    · exact (hdec ⟨s.val, hs⟩).comp
        (measurable_snd.comp (measurable_pi_apply (⟨s.val, hs⟩ : Fin t.val)))
    · exact measurable_const
  have hmeas_cnt : Measurable (fun h : History K t.val ↦
      pullCountFrom T₀ (extendHistory t h) t k) := by
    simp_rw [hcnt_eq]
    refine Finset.measurable_sum S fun s _ ↦ ?_
    exact Measurable.ite
      (measurableSet_eq_fun (measurable_fst.comp (hmeas_ext s)) measurable_const)
      measurable_const measurable_const
  have hmeas_sum : Measurable (fun h : History K t.val ↦
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦
        T₀ ≤ s.val ∧ s < t ∧ (extendHistory t h s).1 = k), decodedHistoryRewards t dec h s) := by
    simp_rw [hsum_eq]
    refine Finset.measurable_sum S fun s _ ↦ ?_
    exact Measurable.ite
      (measurableSet_eq_fun (measurable_fst.comp (hmeas_ext s)) measurable_const)
      (hmeas_rew s) measurable_const
  have hmeas_mean : Measurable (fun h : History K t.val ↦
      empMeanFrom T₀ (extendHistory t h) (decodedHistoryRewards t dec h) t k) :=
    hmeas_sum.div (measurable_from_top.comp hmeas_cnt)
  have hmeas_bonus : Measurable (fun h : History K t.val ↦
      Real.sqrt (4 * η * Real.log T / (pullCountFrom T₀ (extendHistory t h) t k : ℝ))) :=
    (measurable_const.div (measurable_from_top.comp hmeas_cnt)).sqrt
  simp_rw [ucbIndexFrom]
  exact Measurable.ite
    (measurableSet_eq_fun hmeas_cnt measurable_const)
    measurable_const
    (measurable_coe_real_ereal.comp (hmeas_mean.add hmeas_bonus))

lemma ucb_decoded_maximizer_nonempty {K T : ℕ} [NeZero K] (T₀ : ℕ) (η : ℝ) (t : Fin T)
    (dec : Fin t.val → ℝ → ℝ) (h : History K t.val) :
    (Finset.univ.filter fun k : Fin K ↦ ∀ j : Fin K,
      ucbIndexFrom T₀ (extendHistory t h) (decodedHistoryRewards t dec h) η t j ≤
      ucbIndexFrom T₀ (extendHistory t h) (decodedHistoryRewards t dec h) η t k).Nonempty := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin K ↦ ucbIndexFrom T₀ (extendHistory t h) (decodedHistoryRewards t dec h) η t k)
    Finset.univ_nonempty
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun j ↦ hk j (Finset.mem_univ j)⟩⟩

/-- Deterministic UCB arm selection using decoded rewards `dec i (h i).2` from history `h`. -/
noncomputable def ucbSelectArmDecoded {K T : ℕ} [NeZero K] (T₀ : ℕ) (η : ℝ) (t : Fin T)
    (dec : Fin t.val → ℝ → ℝ) (h : History K t.val) : Fin K :=
  (Finset.univ.filter fun k : Fin K ↦ ∀ j : Fin K,
    ucbIndexFrom T₀ (extendHistory t h) (decodedHistoryRewards t dec h) η t j ≤
    ucbIndexFrom T₀ (extendHistory t h) (decodedHistoryRewards t dec h) η t k).min'
    (ucb_decoded_maximizer_nonempty T₀ η t dec h)

theorem ucbSelectArmDecoded_def {K T : ℕ} [NeZero K] (T₀ : ℕ) (η : ℝ) (t : Fin T)
    (dec : Fin t.val → ℝ → ℝ) (h : History K t.val) :
    ucbSelectArmDecoded T₀ η t dec h =
      (Finset.univ.filter fun k : Fin K ↦ ∀ j : Fin K,
        ucbIndexFrom T₀ (extendHistory t h) (decodedHistoryRewards t dec h) η t j ≤
        ucbIndexFrom T₀ (extendHistory t h) (decodedHistoryRewards t dec h) η t k).min'
        (ucb_decoded_maximizer_nonempty T₀ η t dec h) := rfl

/-- `ucbSelectArmDecoded` maximizes `ucbIndexFrom` over all `k : Fin K`. -/
theorem ucbSelectArmDecoded_spec {K T : ℕ} [NeZero K] (T₀ : ℕ) (η : ℝ) (t : Fin T)
    (dec : Fin t.val → ℝ → ℝ) (h : History K t.val) (k : Fin K) :
    ucbIndexFrom T₀ (extendHistory t h) (decodedHistoryRewards t dec h) η t k ≤
      ucbIndexFrom T₀ (extendHistory t h) (decodedHistoryRewards t dec h) η t
        (ucbSelectArmDecoded T₀ η t dec h) := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun a : Fin K ↦ ∀ j : Fin K,
      ucbIndexFrom T₀ (extendHistory t h) (decodedHistoryRewards t dec h) η t j ≤
      ucbIndexFrom T₀ (extendHistory t h) (decodedHistoryRewards t dec h) η t a)
    (ucb_decoded_maximizer_nonempty T₀ η t dec h)
  exact (Finset.mem_filter.mp hmem).2 k

/-- Measurability of `ucbSelectArmDecoded T₀ η t dec` when each `dec i` is measurable. -/
theorem measurable_ucbSelectArmDecoded {K T : ℕ} [NeZero K] (T₀ : ℕ) (η : ℝ) (t : Fin T)
    (dec : Fin t.val → ℝ → ℝ) (hdec : ∀ i : Fin t.val, Measurable (dec i)) :
    Measurable (ucbSelectArmDecoded (K := K) (T := T) T₀ η t dec) := by
  refine measurable_to_countable' fun k ↦ ?_
  let idx : Fin K → History K t.val → EReal := fun j h ↦
    ucbIndexFrom T₀ (extendHistory t h) (decodedHistoryRewards t dec h) η t j
  have hidx : ∀ j : Fin K, Measurable (idx j) :=
    measurable_ucbIndexFrom_decoded T₀ η t dec hdec
  have hset : (ucbSelectArmDecoded T₀ η t dec) ⁻¹' {k} =
      (⋂ j : Fin K, {h | idx j h ≤ idx k h}) ∩
        (⋂ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k' < k),
          (⋂ j : Fin K, {h | idx j h ≤ idx k' h})ᶜ) := by
    ext h
    let M : Finset (Fin K) := Finset.univ.filter fun a : Fin K ↦ ∀ j : Fin K, idx j h ≤ idx a h
    have hM_ne : M.Nonempty := ucb_decoded_maximizer_nonempty T₀ η t dec h
    have hsel : ucbSelectArmDecoded T₀ η t dec h = M.min' hM_ne := rfl
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      not_forall]
    constructor
    · intro heq
      have hmem : M.min' hM_ne ∈ M := Finset.min'_mem M hM_ne
      rw [← hsel, heq] at hmem
      refine ⟨(Finset.mem_filter.mp hmem).2, fun k' hk' ↦ ?_⟩
      by_contra hall
      push Not at hall
      have hmem' : k' ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ k', hall⟩
      have hle : M.min' hM_ne ≤ k' := Finset.min'_le M k' hmem'
      rw [← hsel, heq] at hle
      exact not_lt_of_ge hle hk'
    · rintro ⟨hmax, hmin⟩
      have hmem : k ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmax⟩
      rw [hsel]
      refine le_antisymm (Finset.min'_le M k hmem) ?_
      by_contra hlt
      push Not at hlt
      obtain ⟨j, hj⟩ := hmin (M.min' hM_ne) hlt
      exact hj ((Finset.mem_filter.mp (Finset.min'_mem M hM_ne)).2 j)
  rw [hset]
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun j ↦ measurableSet_le (hidx j) (hidx k))
    (Finset.measurableSet_biInter _ fun k' _ ↦ MeasurableSet.compl ?_)
  exact MeasurableSet.iInter fun j ↦ measurableSet_le (hidx j) (hidx k')

/-- Deterministic classical UCB bandit algorithm on `K` arms over `T` rounds with exploration
parameter `η`. -/
noncomputable def ucbAlgorithm {K T : ℕ} [NeZero K] (η : ℝ) : BanditAlgorithm Unit K Unit T where
  arm t _ h := ucbSelectArm 0 η t h
  sideInfo _ _ _ := ()
  decode _ _ _ y _ := y

theorem ucbAlgorithm_def {K T : ℕ} [NeZero K] (η : ℝ) :
    ucbAlgorithm (K := K) (T := T) η =
      { arm := fun t _ h ↦ ucbSelectArm 0 η t h
        sideInfo := fun _ _ _ ↦ ()
        decode := fun _ _ _ y _ ↦ y } := rfl

/-- Direct-feedback `ChannelScheme` running `ucbAlgorithm η` with identity encoding
`enc t x _ = x` and deterministic unit learner state `Measure.dirac ()`. -/
noncomputable def ucbScheme {K T : ℕ} [NeZero K] (η : ℝ) : ChannelScheme Unit K Unit T where
  μalg := Measure.dirac ()
  isProb_alg := inferInstance
  alg := ucbAlgorithm η
  enc _ x _ := x
  measurable_arm t := (measurable_ucbSelectArm 0 η t).comp measurable_snd
  measurable_sideInfo _ := measurable_const
  measurable_decode _ := measurable_fst.comp measurable_snd
  measurable_enc _ := measurable_fst

theorem ucbScheme_def {K T : ℕ} [NeZero K] (η : ℝ) :
    ucbScheme (K := K) (T := T) η =
      { μalg := Measure.dirac ()
        isProb_alg := inferInstance
        alg := ucbAlgorithm η
        enc := fun _ x _ ↦ x
        measurable_arm := fun t ↦ (measurable_ucbSelectArm 0 η t).comp measurable_snd
        measurable_sideInfo := fun _ ↦ measurable_const
        measurable_decode := fun _ ↦ measurable_fst.comp measurable_snd
        measurable_enc := fun _ ↦ measurable_fst } := rfl

/-- A `ChannelScheme` follows the UCB arm-selection rule from round `T₀` onward with exploration
parameter `η` if at every round `t : Fin T` with `T₀ ≤ t.val` and every sample `ω`, the chosen
arm `chosenArm sch.alg sch.enc t ω` maximizes `ucbIndexFrom T₀` computed from the transcript and
decoded rewards `decodedReward`. -/
def IsUCBFrom {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S] {K T : ℕ}
    (sch : ChannelScheme Ωalg K S T) (T₀ : ℕ) (η : ℝ) : Prop :=
  ∀ (t : Fin T), T₀ ≤ t.val → ∀ (ω : GameSampleSpace Ωalg K T) (k : Fin K),
    ucbIndexFrom T₀ (runTranscript sch.alg sch.enc ω)
      (fun s ↦ decodedReward sch.alg sch.enc s ω) η t k ≤
    ucbIndexFrom T₀ (runTranscript sch.alg sch.enc ω)
      (fun s ↦ decodedReward sch.alg sch.enc s ω) η t (chosenArm sch.alg sch.enc t ω)

theorem simulatePrefix_eq_of_le {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (ω : GameSampleSpace Ωalg K T) {n m : ℕ} (hnm : n ≤ m) (hm : m ≤ T) (i : Fin n) :
    simulatePrefix alg enc ω m hm ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnm⟩ =
      simulatePrefix alg enc ω n (Nat.le_trans hnm hm) i := by
  induction m with
  | zero =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnm
    subst hn0
    exact Fin.elim0 i
  | succ d ih =>
    rcases Nat.of_le_succ hnm with hnd | rfl
    · rw [simulatePrefix_succ]
      dsimp only
      rw [dite_eq_left (Nat.lt_of_lt_of_le i.isLt hnd)]
      exact ih hnd (Nat.le_of_succ_le hm)
    · rfl

/-- Any `ChannelScheme` whose round-`t` arm selection (`T₀ ≤ t`) equals `ucbSelectArmDecoded` for a
decoder matching `decodedReward` satisfies `IsUCBFrom sch T₀ η`. -/
theorem isUCBFrom_of_ucbSelectArmDecoded {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} [NeZero K] (sch : ChannelScheme Ωalg K S T)
    (T₀ : ℕ) (η : ℝ)
    (dec : (t : Fin T) → Ωalg → Fin t.val → ℝ → ℝ)
    (harm : ∀ (t : Fin T) (_ : T₀ ≤ t.val) (u : Ωalg) (h : History K t.val),
      sch.alg.arm t u h = ucbSelectArmDecoded T₀ η t (dec t u) h)
    (hdec : ∀ (t : Fin T) (_ : T₀ ≤ t.val) (ω : GameSampleSpace Ωalg K T)
      (s : Fin T) (hs : s.val < t.val),
      decodedReward sch.alg sch.enc s ω =
        dec t ω.1 ⟨s.val, hs⟩
          (simulatePrefix sch.alg sch.enc ω t.val t.isLt.le ⟨s.val, hs⟩).2) :
    IsUCBFrom sch T₀ η := by
  intro t ht ω k
  let h := simulatePrefix sch.alg sch.enc ω t.val t.isLt.le
  have harm_eq : chosenArm sch.alg sch.enc t ω = ucbSelectArmDecoded T₀ η t (dec t ω.1) h :=
    harm t ht ω.1 h
  rw [harm_eq,
    ← ucbIndexFrom_decodedHistoryRewards_eq T₀ η t (dec t ω.1) h
      (runTranscript sch.alg sch.enc ω) (fun s ↦ decodedReward sch.alg sch.enc s ω)
      (fun s hs ↦ simulatePrefix_eq_of_le sch.alg sch.enc ω t.isLt.le le_rfl ⟨s.val, hs⟩)
      (fun s hs ↦ hdec t ht ω s hs) k,
    ← ucbIndexFrom_decodedHistoryRewards_eq T₀ η t (dec t ω.1) h
      (runTranscript sch.alg sch.enc ω) (fun s ↦ decodedReward sch.alg sch.enc s ω)
      (fun s hs ↦ simulatePrefix_eq_of_le sch.alg sch.enc ω t.isLt.le le_rfl ⟨s.val, hs⟩)
      (fun s hs ↦ hdec t ht ω s hs) (ucbSelectArmDecoded T₀ η t (dec t ω.1) h)]
  exact ucbSelectArmDecoded_spec T₀ η t (dec t ω.1) h k

theorem runTranscript_eq_channelOutput {Ωalg S : Type*} {K T : ℕ}
    (alg : BanditAlgorithm Ωalg K S T) (enc : MemorylessEncoder S T)
    (ω : GameSampleSpace Ωalg K T) (s : Fin T) :
    runTranscript alg enc ω s = (chosenArm alg enc s ω, channelOutput alg enc s ω) := by
  have hp := simulatePrefix_eq_of_le alg enc ω (Nat.succ_le_of_lt s.isLt) le_rfl
    ⟨s.val, Nat.lt_succ_self s.val⟩
  rw [runTranscript_def]
  change simulatePrefix alg enc ω T le_rfl ⟨s.val, _⟩ = _
  rw [hp, simulatePrefix_succ]
  dsimp only
  rw [dite_eq_right (Nat.lt_irrefl s.val)]
  simp only [chosenArm_def, channelOutput_def, encodedSymbol_def, chosenSideInfo_def]

/-- The direct-feedback scheme `ucbScheme η` satisfies `IsUCBFrom (ucbScheme η) 0 η`. -/
theorem isUCBFrom_ucbScheme {K T : ℕ} [NeZero K] (η : ℝ) :
    IsUCBFrom (ucbScheme (K := K) (T := T) η) 0 η := by
  intro t _ ω k
  have hdec : (fun s : Fin T ↦
      decodedReward (ucbScheme (K := K) (T := T) η).alg
        (ucbScheme (K := K) (T := T) η).enc s ω) =
      fun s : Fin T ↦
        (runTranscript (ucbScheme (K := K) (T := T) η).alg
          (ucbScheme (K := K) (T := T) η).enc ω s).2 := by
    ext s
    rw [runTranscript_eq_channelOutput]
    rfl
  rw [hdec, ← ucbIndexFrom_extendHistory_eq 0 η t
    (simulatePrefix (ucbScheme (K := K) (T := T) η).alg
      (ucbScheme (K := K) (T := T) η).enc ω t.val t.isLt.le)
    (runTranscript (ucbScheme (K := K) (T := T) η).alg
      (ucbScheme (K := K) (T := T) η).enc ω)
    (fun s hs ↦ simulatePrefix_eq_of_le _ _ ω t.isLt.le le_rfl ⟨s.val, hs⟩) k,
    ← ucbIndexFrom_extendHistory_eq 0 η t
    (simulatePrefix (ucbScheme (K := K) (T := T) η).alg
      (ucbScheme (K := K) (T := T) η).enc ω t.val t.isLt.le)
    (runTranscript (ucbScheme (K := K) (T := T) η).alg
      (ucbScheme (K := K) (T := T) η).enc ω)
    (fun s hs ↦ simulatePrefix_eq_of_le _ _ ω t.isLt.le le_rfl ⟨s.val, hs⟩)
    (chosenArm (ucbScheme (K := K) (T := T) η).alg
      (ucbScheme (K := K) (T := T) η).enc t ω)]
  exact ucbSelectArm_spec 0 η t
    (simulatePrefix (ucbScheme (K := K) (T := T) η).alg
      (ucbScheme (K := K) (T := T) η).enc ω t.val t.isLt.le) k

end UCBDefinitions

end Papers.arxiv_2304_12680

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling-Hua Chang, Po-Ning Chen, Fady Alajaji,
   "On Decoder Ties for the Binary Symmetric Channel with Arbitrarily Distributed Input",
   arXiv:2303.08175 (v1), https://arxiv.org/abs/2303.08175v1, DOI:
   https://doi.org/10.3390/e25040668. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08175.AtomicPartition

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Fiber Cardinality and Mass Ratio Bounds (Proposition 9 and Appendix B)

This file formalizes the third-level fiber analysis of Chang, Chen, and Alajaji
(`arXiv:2303.08175v1`, Section III-D and Appendix B):

- **Appendix B witness construction**: For $u^n \in \mathcal{T}_{j|i}(k)$, flipping an
  appropriate bit of $u^n$ in $\mathscr{S}_{i,j}^{(\eta_k)}$ where $u^n$ agrees with
  $\mathbf{c}_i$ produces $v^n \in \mathcal{N}_{j|i}(u^n; k)$, and any $w^n$ matching
  $\mathcal{N}_{j|i}(u^n; k)$'s Hamming weights on $\mathscr{S}_{i,j}^{(\eta_k-1)}$,
  $\mathscr{S}_{i,j}^{(\eta_k)}$, and $(\mathscr{S}_{i,j}^{(\eta_k)})^{\mathrm{c}}$ has
  identical joint likelihoods $P_{X^n,Y^n}(\mathbf{c}_r, w^n) = P_{X^n,Y^n}(\mathbf{c}_r, v^n)$
  for all $r \in [M]$ (`\eqref{later}`).
- **Fiber cardinality bound (`\eqref{86}`, `\eqref{36}`, `\eqref{so_2}`)**:
  $$|\mathcal{T}_{j|i}(u^n; k)| \le n \cdot |\mathcal{N}_{j|i}(u^n; k)|.$$
- **Proposition 9 (`\ref{Proposition9}`, `\eqref{eq:exact}`)**:
  $$\sum_{y^n \in \mathcal{T}_{j|i}(u^n; k)} P_{X^n,Y^n}(\mathbf{c}_i, y^n) \le
    \frac{1-p}{p} n \sum_{w^n \in \mathcal{N}_{j|i}(u^n; k)} P_{X^n,Y^n}(\mathbf{c}_i, w^n).$$
-/

namespace Papers.arxiv_2303_08175

public section

/-! ### Bit-flipping witness and exact fiber characterization (Appendix B) -/

section AppendixB

private lemma jointProb_pos_of_mem_tieSet {n M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp_lt1 : p < 1)
    {c : Fin M → (Fin n → Bool)} {π : PMF (Fin M)} {i : Fin M} {y : Fin n → Bool}
    (hy : y ∈ tieSet p hp0.le hp_lt1.le c π i) :
    0 < jointProb p hp0.le hp_lt1.le c π i y := by
  obtain ⟨_, hmax_i⟩ := mem_tieSet_iff.mp hy
  have hsum_pos : (0 : ℝ) < ∑ r : Fin M, (π r).toReal := by
    rw [π.sum_toReal_eq_one]
    exact zero_lt_one
  obtain ⟨r₀, _, hr₀_pos⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun r _ ↦ ENNReal.toReal_nonneg)).mp hsum_pos
  have hj_r₀ : 0 < jointProb p hp0.le hp_lt1.le c π r₀ y := by
    rw [jointProb_eq_pow_mul_bscRatio_pow hp0 hp_lt1]
    have hq_pos : 0 < bscRatio p := bscRatio_pos hp0 hp_lt1
    positivity
  rcases eq_or_ne r₀ i with rfl | hr₀i
  · exact hj_r₀
  · exact lt_of_lt_of_le hj_r₀ (hmax_i r₀ hr₀i)

private lemma exists_mem_cumDiffCoords_eq_of_mem_tieBranchStage {n M : ℕ} {p : ℝ}
    {hp0 : 0 ≤ p} {hp1 : p ≤ 1} {c : Fin M → (Fin n → Bool)} {π : PMF (Fin M)}
    {i j : Fin M} (hij : i ≠ j) {k : ℕ} (hk : k < (diffCoords c i j).card)
    {u : Fin n → Bool} (hu : u ∈ tieBranchStage p hp0 hp1 c π i j k) :
    ∃ t₀ ∈ cumDiffCoords c i j (thresholdStage c i j k),
      u t₀ = c i t₀ ∧
      (t₀ ∈ cumDiffCoords c i j (thresholdStage c i j k - 1) ↔
        hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k - 1)) (c i) u <
          cumDiffCard c i j (thresholdStage c i j k - 1)) := by
  obtain ⟨_, _, heq⟩ := mem_tieBranchStage_iff.mp hu
  have hA_le : hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k - 1)) (c i) u ≤
      cumDiffCard c i j (thresholdStage c i j k - 1) :=
    hammingDistOn_le_card _ _ _
  by_cases hlt_A : hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k - 1)) (c i) u <
      cumDiffCard c i j (thresholdStage c i j k - 1)
  · have hex_A : ∃ t₀ ∈ cumDiffCoords c i j (thresholdStage c i j k - 1), u t₀ = c i t₀ := by
      by_contra hall
      push Not at hall
      have hfull : hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k - 1)) (c i) u =
          cumDiffCard c i j (thresholdStage c i j k - 1) :=
        hammingDistOn_eq_card_iff.mpr fun t ht ↦ (hall t ht).symm
      omega
    obtain ⟨t₀, ht₀_A, ht₀_eq⟩ := hex_A
    exact ⟨t₀, cumDiffCoords_mono c i j (Nat.sub_le _ _) ht₀_A, ht₀_eq, iff_of_true ht₀_A hlt_A⟩
  · have hlt_B : hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k)) (c i) u <
        (cumDiffCoords c i j (thresholdStage c i j k)).card := by
      rw [heq]
      exact lt_cumDiffCard_thresholdStage c hij hk
    have hex_B : ∃ t₀ ∈ cumDiffCoords c i j (thresholdStage c i j k), u t₀ = c i t₀ := by
      by_contra hall
      push Not at hall
      have hfull : hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k)) (c i) u =
          (cumDiffCoords c i j (thresholdStage c i j k)).card :=
        hammingDistOn_eq_card_iff.mpr fun t ht ↦ (hall t ht).symm
      omega
    obtain ⟨t₀, ht₀_B, ht₀_eq⟩ := hex_B
    have ht₀_notA : t₀ ∉ cumDiffCoords c i j (thresholdStage c i j k - 1) := by
      intro ht₀_A
      have hfull_A : hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k - 1)) (c i) u =
          cumDiffCard c i j (thresholdStage c i j k - 1) := by
        omega
      exact hammingDistOn_eq_card_iff.mp hfull_A t₀ ht₀_A ht₀_eq.symm
    exact ⟨t₀, ht₀_B, ht₀_eq, iff_of_false ht₀_notA hlt_A⟩

private lemma mem_atomicDiffCoords_of_mem_cumDiffCoords {n M : ℕ}
    (c : Fin M → (Fin n → Bool)) (i j : Fin M) {m : ℕ} {t : Fin n}
    (ht : t ∈ cumDiffCoords c i j m) :
    ∃ m₀ : ℕ, t ∈ atomicDiffCoords c i j m₀ := by
  induction m with
  | zero =>
    rw [cumDiffCoords_zero] at ht
    exact absurd ht (Finset.notMem_empty t)
  | succ m ih =>
    rw [cumDiffCoords_succ, Finset.mem_union] at ht
    rcases ht with htm | ht_atom
    · exact ih htm
    · exact ⟨m, ht_atom⟩

/-- Appendix B witness construction: for `0 < p < 1/2` and `u ∈ tieBranchStage ... i j k`,
flipping a coordinate `t₀ ∈ cumDiffCoords c i j (thresholdStage c i j k)` where `u t₀ = c i t₀`
(chosen inside `cumDiffCoords c i j (thresholdStage c i j k - 1)` when available) yields
`v ∈ noTieBranchFiber ... i j k u`. -/
theorem exists_mem_noTieBranchFiber {n M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) {i j : Fin M} (hij : i ≠ j)
    {k : ℕ} (hk : k < (diffCoords c i j).card)
    {u : Fin n → Bool} (hu : u ∈ tieBranchStage p hp0.le (by linarith) c π i j k) :
    ∃ v : Fin n → Bool, v ∈ noTieBranchFiber p hp0.le (by linarith) c π i j k u := by
  have hp_lt1 : p < 1 := by linarith
  have hp1 : p ≤ 1 := by linarith
  have hq_gt1 : 1 < bscRatio p := one_lt_bscRatio hp0 hp_half
  have hq_pos : 0 < bscRatio p := lt_trans zero_lt_one hq_gt1
  obtain ⟨hu_tb, hlow, heq⟩ := mem_tieBranchStage_iff.mp hu
  obtain ⟨hu_ts, hj_min, hd_lt, hmin_idx⟩ := mem_tieBranch_iff.mp hu_tb
  obtain ⟨_, hmax_i⟩ := mem_tieSet_iff.mp hu_ts
  have hiu_pos : 0 < jointProb p hp0.le hp1 c π i u :=
    jointProb_pos_of_mem_tieSet hp0 hp_lt1 hu_ts
  have hj_comp := (mem_competingTieIndices_iff.mp hj_min).2.1
  obtain ⟨t₀, ht₀_B, ht₀_eq, ht₀_A_iff⟩ :=
    exists_mem_cumDiffCoords_eq_of_mem_tieBranchStage hij hk hu
  have ht₀_diff : t₀ ∈ diffCoords c i j := cumDiffCoords_subset_diffCoords c i j _ ht₀_B
  obtain ⟨m₀, ht₀_atom⟩ := mem_atomicDiffCoords_of_mem_cumDiffCoords c i j ht₀_B
  let v : Fin n → Bool := Function.update u t₀ (!u t₀)
  have hpi : jointProb p hp0.le hp1 c π i u = jointProb p hp0.le hp1 c π i v * bscRatio p := by
    simpa [v] using (jointProb_update_flip_eq_mul_bscRatio hp0 hp_lt1 c π i u t₀ ht₀_eq).symm
  have hpj : jointProb p hp0.le hp1 c π j v = jointProb p hp0.le hp1 c π j u * bscRatio p := by
    have hne_j : u t₀ ≠ c j t₀ := by
      rw [ht₀_eq]
      exact mem_diffCoords_iff.mp ht₀_diff
    simpa [v] using jointProb_update_flip_ne hp0 hp_lt1 c π j u t₀ hne_j
  have h_iv_jv : jointProb p hp0.le hp1 c π i v * (bscRatio p) ^ 2 =
      jointProb p hp0.le hp1 c π j v := by
    calc
      jointProb p hp0.le hp1 c π i v * (bscRatio p) ^ 2
          = (jointProb p hp0.le hp1 c π i v * bscRatio p) * bscRatio p := by ring
      _ = jointProb p hp0.le hp1 c π j v := by rw [← hpi, hj_comp, ← hpj]
  have hpiv_pos : 0 < jointProb p hp0.le hp1 c π i v := by
    have hmul_pos : 0 < jointProb p hp0.le hp1 c π i v * bscRatio p := by
      rw [← hpi]
      exact hiu_pos
    exact pos_of_mul_pos_left hmul_pos hq_pos.le
  refine ⟨v, mem_noTieBranchFiber_iff.mpr ⟨mem_noTieBranchStage_iff.mpr
    ⟨mem_noTieBranch_iff.mpr ⟨?_, hij.symm, ?_, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · -- `v ∈ noTieErrSet`: `jointProb i v < max_{r ≠ i} jointProb r v` via `r = j`
    refine mem_noTieErrSet_iff.mpr ⟨j, hij.symm, ?_⟩
    have hq2_gt1 : 1 < (bscRatio p) ^ 2 := by nlinarith
    calc
      jointProb p hp0.le hp1 c π i v
          < jointProb p hp0.le hp1 c π i v * (bscRatio p) ^ 2 :=
            lt_mul_of_one_lt_right hpiv_pos hq2_gt1
      _ = jointProb p hp0.le hp1 c π j v := h_iv_jv
  · -- `jointProb i v * bscRatio p = jointProb j v * (bscRatio p)⁻¹`
    calc
      jointProb p hp0.le hp1 c π i v * bscRatio p
          = (jointProb p hp0.le hp1 c π i v * (bscRatio p) ^ 2) * (bscRatio p)⁻¹ := by
            field_simp [ne_of_gt hq_pos]
      _ = jointProb p hp0.le hp1 c π j v * (bscRatio p)⁻¹ := by rw [h_iv_jv]
  · -- `∀ r < j, r ≠ i → jointProb j v ≠ jointProb r v`
    intro r hr_lt hri heq_jr
    have heq_r : jointProb p hp0.le hp1 c π i v * (bscRatio p) ^ 2 =
        jointProb p hp0.le hp1 c π r v :=
      h_iv_jv.trans heq_jr
    rcases atomicDiffCoords_const_relative c i j r m₀ with hagree | hdisagree
    · have hcr : c r t₀ = c i t₀ := hagree t₀ ht₀_atom
      have hpr : jointProb p hp0.le hp1 c π r u = jointProb p hp0.le hp1 c π r v * bscRatio p := by
        simpa [v] using
          (jointProb_update_flip_eq_mul_bscRatio hp0 hp_lt1 c π r u t₀
            (ht₀_eq.trans hcr.symm)).symm
      have hstep : jointProb p hp0.le hp1 c π r u =
          jointProb p hp0.le hp1 c π i u * (bscRatio p) ^ 2 := by
        calc
          jointProb p hp0.le hp1 c π r u
              = jointProb p hp0.le hp1 c π r v * bscRatio p := hpr
          _ = (jointProb p hp0.le hp1 c π i v * (bscRatio p) ^ 2) * bscRatio p := by rw [← heq_r]
          _ = (jointProb p hp0.le hp1 c π i v * bscRatio p) * (bscRatio p) ^ 2 := by ring
          _ = jointProb p hp0.le hp1 c π i u * (bscRatio p) ^ 2 := by rw [← hpi]
      have hq2_gt1 : 1 < (bscRatio p) ^ 2 := by nlinarith
      have hru_gt : jointProb p hp0.le hp1 c π i u < jointProb p hp0.le hp1 c π r u := by
        rw [hstep]
        exact lt_mul_of_one_lt_right hiu_pos hq2_gt1
      exact not_lt_of_ge (hmax_i r hri) hru_gt
    · have hcr : c r t₀ ≠ c i t₀ := hdisagree t₀ ht₀_atom
      have hpr : jointProb p hp0.le hp1 c π r v = jointProb p hp0.le hp1 c π r u * bscRatio p := by
        simpa [v] using
          jointProb_update_flip_ne hp0 hp_lt1 c π r u t₀ (by rw [ht₀_eq]; exact hcr.symm)
      have hiu_eq_ru : jointProb p hp0.le hp1 c π i u = jointProb p hp0.le hp1 c π r u := by
        have hmul : jointProb p hp0.le hp1 c π i u * bscRatio p =
            jointProb p hp0.le hp1 c π r u * bscRatio p := by
          calc
            jointProb p hp0.le hp1 c π i u * bscRatio p
                = (jointProb p hp0.le hp1 c π i v * bscRatio p) * bscRatio p := by rw [← hpi]
            _ = jointProb p hp0.le hp1 c π i v * (bscRatio p) ^ 2 := by ring
            _ = jointProb p hp0.le hp1 c π r v := heq_r
            _ = jointProb p hp0.le hp1 c π r u * bscRatio p := hpr
        exact mul_right_cancel₀ (ne_of_gt hq_pos) hmul
      have hr_comp : r ∈ competingTieIndices p hp0.le hp1 c π i u :=
        mem_competingTieIndices_iff.mpr ⟨hri, hiu_eq_ru, hmax_i⟩
      have hr_lt_diff : hammingDistOn (diffCoords c i r) (c i) u < (diffCoords c i r).card := by
        by_contra hnot_lt
        have hge := not_lt.mp hnot_lt
        have hle := hammingDistOn_le_card (diffCoords c i r) (c i) u
        have heq_full := hammingDistOn_eq_card_iff.mp (le_antisymm hle hge) t₀
          (mem_diffCoords_iff.mpr hcr.symm)
        exact heq_full ht₀_eq.symm
      have hj_le_r : j ≤ r := hmin_idx r hr_comp hr_lt_diff
      exact not_le_of_gt hr_lt hj_le_r
  · -- `hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k - 1)) (c i) v = cumDiffCard ...`
    have hA_le : hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k - 1)) (c i) u ≤
        cumDiffCard c i j (thresholdStage c i j k - 1) :=
      hammingDistOn_le_card _ _ _
    by_cases ht₀_A : t₀ ∈ cumDiffCoords c i j (thresholdStage c i j k - 1)
    · have hlt_A := ht₀_A_iff.mp ht₀_A
      have hflip := hammingDistOn_update_flip_eq ht₀_A (c i) u ht₀_eq
      dsimp only [v]
      omega
    · have hnot_lt : ¬ hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k - 1)) (c i) u <
          cumDiffCard c i j (thresholdStage c i j k - 1) :=
        fun hlt ↦ ht₀_A (ht₀_A_iff.mpr hlt)
      have hnoflip := hammingDistOn_update_of_notMem ht₀_A (c i) u (!u t₀)
      dsimp only [v]
      omega
  · -- `hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k)) (c i) v = k + 1`
    have hflip := hammingDistOn_update_flip_eq ht₀_B (c i) u ht₀_eq
    dsimp only [v]
    omega
  · -- `hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k))ᶜ u v = 0`
    have ht₀_not_compl : t₀ ∉ (cumDiffCoords c i j (thresholdStage c i j k))ᶜ :=
      Finset.notMem_compl.mpr ht₀_B
    rw [hammingDistOn_update_of_notMem ht₀_not_compl u u (!u t₀)]
    exact hammingDistOn_eq_zero_iff.mpr fun _ _ ↦ rfl

/-- Appendix B likelihood invariance (`\eqref{later}`): any `w` satisfying the cardinality and
outside-agreement conditions of `noTieBranchFiber` has the exact same joint probability
`jointProb p hp0 hp1 c π r w = jointProb p hp0 hp1 c π r v` for every codeword index `r`. -/
theorem jointProb_eq_of_fiber_conditions {n M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp_lt1 : p < 1)
    {c : Fin M → (Fin n → Bool)} {π : PMF (Fin M)} {i j : Fin M} (hij : i ≠ j) {k : ℕ}
    {u v w : Fin n → Bool}
    (hvA : hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k - 1)) (c i) v =
      cumDiffCard c i j (thresholdStage c i j k - 1))
    (hvB : hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k)) (c i) v = k + 1)
    (hvc : hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k))ᶜ u v = 0)
    (hwA : hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k - 1)) (c i) w =
      cumDiffCard c i j (thresholdStage c i j k - 1))
    (hwB : hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k)) (c i) w = k + 1)
    (hwc : hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k))ᶜ u w = 0)
    (r : Fin M) :
    jointProb p hp0.le hp_lt1.le c π r w = jointProb p hp0.le hp_lt1.le c π r v := by
  suffices hdist : hammingDist (c r) w = hammingDist (c r) v by
    rw [jointProb_eq_pow_mul_bscRatio_pow hp0 hp_lt1 c π r w,
      jointProb_eq_pow_mul_bscRatio_pow hp0 hp_lt1 c π r v, hdist]
  let A := cumDiffCoords c i j (thresholdStage c i j k - 1)
  let B := cumDiffCoords c i j (thresholdStage c i j k)
  let D := B \ A
  have hAB : A ⊆ B := cumDiffCoords_mono c i j (Nat.sub_le _ _)
  have hB_w : hammingDistOn D (c r) w + hammingDistOn A (c r) w = hammingDistOn B (c r) w :=
    hammingDistOn_sdiff hAB (c r) w
  have hB_v : hammingDistOn D (c r) v + hammingDistOn A (c r) v = hammingDistOn B (c r) v :=
    hammingDistOn_sdiff hAB (c r) v
  have hA_eq : hammingDistOn A (c r) w = hammingDistOn A (c r) v := by
    rw [hammingDistOn_def, hammingDistOn_def]
    congr 1
    ext t
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro ht
    have hwt := hammingDistOn_eq_card_iff.mp hwA t ht
    have hvt := hammingDistOn_eq_card_iff.mp hvA t ht
    have hwv : w t = v t := by cases hc : c i t <;> cases hw : w t <;> cases hv : v t <;> simp_all
    rw [hwv]
  have hc_eq : hammingDistOn Bᶜ (c r) w = hammingDistOn Bᶜ (c r) v := by
    rw [hammingDistOn_def, hammingDistOn_def]
    congr 1
    ext t
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro ht
    have hwt := hammingDistOn_eq_zero_iff.mp hwc t ht
    have hvt := hammingDistOn_eq_zero_iff.mp hvc t ht
    rw [← hwt, ← hvt]
  have hD_w_i : hammingDistOn D (c i) w = hammingDistOn D (c i) v := by
    have h1 := hammingDistOn_sdiff hAB (c i) w
    have h2 := hammingDistOn_sdiff hAB (c i) v
    dsimp only [D, B, A] at h1 h2 ⊢
    omega
  have hD_eq : hammingDistOn D (c r) w = hammingDistOn D (c r) v := by
    have hD_atom : D = atomicDiffCoords c i j (thresholdStage c i j k - 1) := by
      have hm_ge1 := one_le_thresholdStage c i j k
      have hm_le := thresholdStage_le_two_pow c hij k
      have hm_eq : thresholdStage c i j k = (thresholdStage c i j k - 1) + 1 := by omega
      dsimp only [D, B, A]
      rw [hm_eq, cumDiffCoords_succ, Nat.add_sub_cancel, Finset.union_sdiff_cancel_left
        (disjoint_cumDiffCoords_atomicDiffCoords c hij (by omega))]
    rw [hD_atom] at hD_w_i ⊢
    rcases atomicDiffCoords_const_relative c i j r (thresholdStage c i j k - 1) with
      hagree | hdisagree
    · have hw_cr : hammingDistOn (atomicDiffCoords c i j (thresholdStage c i j k - 1)) (c r) w =
          hammingDistOn (atomicDiffCoords c i j (thresholdStage c i j k - 1)) (c i) w := by
        rw [hammingDistOn_def, hammingDistOn_def]
        congr 1
        ext t
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro ht
        rw [hagree t ht]
      have hv_cr : hammingDistOn (atomicDiffCoords c i j (thresholdStage c i j k - 1)) (c r) v =
          hammingDistOn (atomicDiffCoords c i j (thresholdStage c i j k - 1)) (c i) v := by
        rw [hammingDistOn_def, hammingDistOn_def]
        congr 1
        ext t
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro ht
        rw [hagree t ht]
      rw [hw_cr, hv_cr, hD_w_i]
    · have hw_cr : hammingDistOn (atomicDiffCoords c i j (thresholdStage c i j k - 1)) (c r) w +
          hammingDistOn (atomicDiffCoords c i j (thresholdStage c i j k - 1)) (c i) w =
          (atomicDiffCoords c i j (thresholdStage c i j k - 1)).card := by
        have hpart :=
          (atomicDiffCoords c i j (thresholdStage c i j k - 1)).card_filter_add_card_filter_not
            (fun t ↦ c r t ≠ w t)
        have hcompl : (atomicDiffCoords c i j (thresholdStage c i j k - 1)).filter
            (fun t ↦ ¬ c r t ≠ w t) =
            (atomicDiffCoords c i j (thresholdStage c i j k - 1)).filter (fun t ↦ c i t ≠ w t) := by
          ext t
          simp only [Finset.mem_filter, not_not, and_congr_right_iff]
          intro ht
          have hne := hdisagree t ht
          cases hcr : c r t <;> cases hci : c i t <;> cases hwt : w t <;> simp_all
        rw [hcompl] at hpart
        exact hpart
      have hv_cr : hammingDistOn (atomicDiffCoords c i j (thresholdStage c i j k - 1)) (c r) v +
          hammingDistOn (atomicDiffCoords c i j (thresholdStage c i j k - 1)) (c i) v =
          (atomicDiffCoords c i j (thresholdStage c i j k - 1)).card := by
        have hpart :=
          (atomicDiffCoords c i j (thresholdStage c i j k - 1)).card_filter_add_card_filter_not
            (fun t ↦ c r t ≠ v t)
        have hcompl : (atomicDiffCoords c i j (thresholdStage c i j k - 1)).filter
            (fun t ↦ ¬ c r t ≠ v t) =
            (atomicDiffCoords c i j (thresholdStage c i j k - 1)).filter (fun t ↦ c i t ≠ v t) := by
          ext t
          simp only [Finset.mem_filter, not_not, and_congr_right_iff]
          intro ht
          have hne := hdisagree t ht
          cases hcr : c r t <;> cases hci : c i t <;> cases hvt : v t <;> simp_all
        rw [hcompl] at hpart
        exact hpart
      omega
  rw [hammingDist_eq_add_hammingDistOn_compl B (c r) w,
    hammingDist_eq_add_hammingDistOn_compl B (c r) v,
    ← hB_w, ← hB_v, hA_eq, hD_eq, hc_eq]

/-- Exact characterization of `noTieBranchFiber` (`\eqref{p9-con2b_c2}`, `\eqref{p9-con2c_c2}`)
when `0 < p < 1/2`, `i ≠ j`, `k < (diffCoords c i j).card`, and `u ∈ tieBranchStage ... i j k`. -/
theorem mem_noTieBranchFiber_iff_agreement_and_weight {n M : ℕ} {p : ℝ} (hp0 : 0 < p)
    (hp_half : p < 1 / 2) (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M))
    {i j : Fin M} (hij : i ≠ j) {k : ℕ} (hk : k < (diffCoords c i j).card)
    {u : Fin n → Bool} (hu : u ∈ tieBranchStage p hp0.le (by linarith) c π i j k)
    (w : Fin n → Bool) :
    w ∈ noTieBranchFiber p hp0.le (by linarith) c π i j k u ↔
      hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k - 1)) (c i) w =
        cumDiffCard c i j (thresholdStage c i j k - 1) ∧
      hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k)) (c i) w = k + 1 ∧
      hammingDistOn (cumDiffCoords c i j (thresholdStage c i j k))ᶜ u w = 0 := by
  have hp_lt1 : p < 1 := by linarith
  have hp1 : p ≤ 1 := by linarith
  refine ⟨fun hw ↦ ?_, fun ⟨hwA, hwB, hwc⟩ ↦ ?_⟩
  · obtain ⟨hw_stage, hwc⟩ := mem_noTieBranchFiber_iff.mp hw
    obtain ⟨_, hwA, hwB⟩ := mem_noTieBranchStage_iff.mp hw_stage
    exact ⟨hwA, hwB, hwc⟩
  · obtain ⟨v, hv⟩ := exists_mem_noTieBranchFiber hp0 hp_half c π hij hk hu
    obtain ⟨hv_stage, hvc⟩ := mem_noTieBranchFiber_iff.mp hv
    obtain ⟨hv_nb, hvA, hvB⟩ := mem_noTieBranchStage_iff.mp hv_stage
    obtain ⟨hv_ne, _, hv_eqj, hv_ner⟩ := mem_noTieBranch_iff.mp hv_nb
    obtain ⟨s, hsi, hs_gt⟩ := mem_noTieErrSet_iff.mp hv_ne
    have hprob_eq : ∀ r : Fin M,
        jointProb p hp0.le hp1 c π r w = jointProb p hp0.le hp1 c π r v :=
      jointProb_eq_of_fiber_conditions hp0 hp_lt1 hij hvA hvB hvc hwA hwB hwc
    refine mem_noTieBranchFiber_iff.mpr ⟨mem_noTieBranchStage_iff.mpr
      ⟨mem_noTieBranch_iff.mpr ⟨mem_noTieErrSet_iff.mpr ⟨s, hsi, ?_⟩, hij.symm, ?_, ?_⟩,
        hwA, hwB⟩, hwc⟩
    · rw [hprob_eq i, hprob_eq s]
      exact hs_gt
    · rw [hprob_eq i, hprob_eq j]
      exact hv_eqj
    · intro r hr_lt hri
      rw [hprob_eq j, hprob_eq r]
      exact hv_ner r hr_lt hri

end AppendixB

/-! ### Combinatorial fiber cardinality bound (`\eqref{86}`, `\eqref{36}`, `\eqref{so_2}`) -/

section FiberCardinality

private def disagreeOn {n : ℕ} (S : Finset (Fin n)) (x w : Fin n → Bool) : Finset (Fin n) :=
  S.filter fun t ↦ x t ≠ w t

private lemma disagreeOn_subset {n : ℕ} (S : Finset (Fin n)) (x w : Fin n → Bool) :
    disagreeOn S x w ⊆ S :=
  Finset.filter_subset _ _

private lemma card_disagreeOn {n : ℕ} (S : Finset (Fin n)) (x w : Fin n → Bool) :
    (disagreeOn S x w).card = hammingDistOn S x w :=
  rfl

private def fiberWord {n : ℕ} (u ci : Fin n → Bool) (A D E : Finset (Fin n)) : Fin n → Bool :=
  fun t ↦ if t ∈ A then !ci t else if t ∈ D then (if t ∈ E then !ci t else ci t) else u t

private lemma disagreeOn_A_fiberWord {n : ℕ} (u ci : Fin n → Bool) (A D E : Finset (Fin n)) :
    disagreeOn A ci (fiberWord u ci A D E) = A :=
  Finset.filter_eq_self.mpr fun t ht ↦ by cases hci : ci t <;> simp [fiberWord, ht, hci]

private lemma disagreeOn_D_fiberWord {n : ℕ} (u ci : Fin n → Bool) {A D E : Finset (Fin n)}
    (hdisj : Disjoint A D) (hED : E ⊆ D) :
    disagreeOn D ci (fiberWord u ci A D E) = E := by
  ext t
  simp only [disagreeOn, Finset.mem_filter]
  refine ⟨fun ⟨htD, hne⟩ ↦ ?_, fun htE ↦ ?_⟩
  · have htA : t ∉ A := Finset.disjoint_right.mp hdisj htD
    by_cases htE : t ∈ E
    · exact htE
    · exfalso
      apply hne
      simp [fiberWord, htA, htD, htE]
  · have htD : t ∈ D := hED htE
    have htA : t ∉ A := Finset.disjoint_right.mp hdisj htD
    refine ⟨htD, ?_⟩
    cases hci : ci t <;> simp [fiberWord, htA, htD, htE, hci]

private lemma hammingDistOn_compl_fiberWord {n : ℕ} (u ci : Fin n → Bool) {A B : Finset (Fin n)}
    (hAB : A ⊆ B) (E : Finset (Fin n)) :
    hammingDistOn Bᶜ u (fiberWord u ci A (B \ A) E) = 0 := by
  refine hammingDistOn_eq_zero_iff.mpr fun t ht ↦ ?_
  have htB : t ∉ B := Finset.mem_compl.mp ht
  have htA : t ∉ A := fun h ↦ htB (hAB h)
  have htD : t ∉ B \ A := fun h ↦ htB (Finset.sdiff_subset h)
  simp [fiberWord, htA, htD]

private lemma card_powersetCard_sub_one {α : Type*} (s : Finset α) (hs : s.card ≠ 0) :
    (s.powersetCard (s.card - 1)).card = s.card := by
  rw [Finset.card_powersetCard]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hs
  simp [hm]

private lemma choose_mul_sub_eq_choose_succ_mul (N r : ℕ) (hr : r < N) :
    Nat.choose N r * (N - r) = Nat.choose N (r + 1) * (r + 1) := by
  induction N generalizing r with
  | zero => exact absurd hr (Nat.not_lt_zero r)
  | succ N ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.succ_sub_succ]
      have h1 := ih r (Nat.succ_lt_succ_iff.mp hr)
      by_cases hrN : r + 1 < N
      · have h2 := ih (r + 1) hrN
        have hsub : N - r = (N - (r + 1)) + 1 := by omega
        have hstep2 : Nat.choose N (r + 1) * (N - r) =
            Nat.choose N (r + 1 + 1) * (r + 1 + 1) + Nat.choose N (r + 1) := by
          rw [hsub, mul_add, mul_one, h2]
        calc
          (Nat.choose N r + Nat.choose N (r + 1)) * (N - r)
              = Nat.choose N r * (N - r) + Nat.choose N (r + 1) * (N - r) := add_mul _ _ _
          _ = Nat.choose N (r + 1) * (r + 1) +
                (Nat.choose N (r + 1 + 1) * (r + 1 + 1) + Nat.choose N (r + 1)) := by
                rw [h1, hstep2]
          _ = (Nat.choose N (r + 1) + Nat.choose N (r + 1 + 1)) * (r + 1 + 1) := by ring
      · have heq : r + 1 = N := by omega
        subst heq
        simp

/-- Lower bound on `(noTieBranchFiber ...).card` (`\eqref{36}`):
`Nat.choose ((cumDiffCoords c i j (thresholdStage c i j k) \
  cumDiffCoords c i j (thresholdStage c i j k - 1)).card)
  (k + 1 - cumDiffCard c i j (thresholdStage c i j k - 1)) ≤ (noTieBranchFiber ...).card`. -/
theorem choose_le_card_noTieBranchFiber {n M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) {i j : Fin M} (hij : i ≠ j)
    {k : ℕ} (hk : k < (diffCoords c i j).card)
    {u : Fin n → Bool} (hu : u ∈ tieBranchStage p hp0.le (by linarith) c π i j k) :
    Nat.choose
      ((cumDiffCoords c i j (thresholdStage c i j k) \
        cumDiffCoords c i j (thresholdStage c i j k - 1)).card)
      (k + 1 - cumDiffCard c i j (thresholdStage c i j k - 1)) ≤
      (noTieBranchFiber p hp0.le (by linarith) c π i j k u).card := by
  classical
  let A := cumDiffCoords c i j (thresholdStage c i j k - 1)
  let B := cumDiffCoords c i j (thresholdStage c i j k)
  let D := B \ A
  have hAB : A ⊆ B := cumDiffCoords_mono c i j (Nat.sub_le _ _)
  have hdisj : Disjoint A D := Finset.disjoint_sdiff
  have hpred_le : A.card ≤ k + 1 := cumDiffCard_thresholdStage_pred_le c hij hk
  rw [← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun E ↦ fiberWord u (c i) A D E) ?_ ?_
  · intro E hE
    dsimp only
    obtain ⟨hED, hEcard⟩ := Finset.mem_powersetCard.mp hE
    refine (mem_noTieBranchFiber_iff_agreement_and_weight hp0 hp_half c π hij hk hu _).mpr
      ⟨?_, ?_, ?_⟩
    · rw [← card_disagreeOn, disagreeOn_A_fiberWord]
      exact (cumDiffCard_def c i j _).symm
    · have hsdiff := hammingDistOn_sdiff hAB (c i) (fiberWord u (c i) A D E)
      change hammingDistOn D (c i) (fiberWord u (c i) A D E) +
        hammingDistOn A (c i) (fiberWord u (c i) A D E) =
        hammingDistOn B (c i) (fiberWord u (c i) A D E) at hsdiff
      rw [← hsdiff, ← card_disagreeOn, ← card_disagreeOn,
        disagreeOn_A_fiberWord, disagreeOn_D_fiberWord u (c i) hdisj hED, hEcard]
      change (k + 1 - A.card) + A.card = k + 1
      omega
    · exact hammingDistOn_compl_fiberWord u (c i) hAB E
  · intro E₁ hE₁ E₂ hE₂ heq
    dsimp only at heq
    have h1 := disagreeOn_D_fiberWord u (c i) hdisj (Finset.mem_powersetCard.mp hE₁).1
    have h2 := disagreeOn_D_fiberWord u (c i) hdisj (Finset.mem_powersetCard.mp hE₂).1
    rw [← h1, ← h2, heq]

/-- Upper bound on `(tieBranchFiber ...).card` (`\eqref{86}`):
`(tieBranchFiber ...).card ≤
  (if A.card = 0 then 0 else A.card * Nat.choose D.card (k + 1 - A.card)) +
  (if A.card ≤ k then Nat.choose D.card (k - A.card) else 0)`. -/
theorem card_tieBranchFiber_le {n M : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i j : Fin M) (k : ℕ)
    (u : Fin n → Bool) :
    (tieBranchFiber p hp0 hp1 c π i j k u).card ≤
      (if cumDiffCard c i j (thresholdStage c i j k - 1) = 0 then 0
       else cumDiffCard c i j (thresholdStage c i j k - 1) *
         Nat.choose
           ((cumDiffCoords c i j (thresholdStage c i j k) \
             cumDiffCoords c i j (thresholdStage c i j k - 1)).card)
           (k + 1 - cumDiffCard c i j (thresholdStage c i j k - 1))) +
      (if cumDiffCard c i j (thresholdStage c i j k - 1) ≤ k then
         Nat.choose
           ((cumDiffCoords c i j (thresholdStage c i j k) \
             cumDiffCoords c i j (thresholdStage c i j k - 1)).card)
           (k - cumDiffCard c i j (thresholdStage c i j k - 1))
       else 0) := by
  classical
  let A := cumDiffCoords c i j (thresholdStage c i j k - 1)
  let B := cumDiffCoords c i j (thresholdStage c i j k)
  let D := B \ A
  have hAB : A ⊆ B := cumDiffCoords_mono c i j (Nat.sub_le _ _)
  let P₁ : Finset (Finset (Fin n) × Finset (Fin n)) :=
    if A.card = 0 then ∅
    else A.powersetCard (A.card - 1) ×ˢ D.powersetCard (k + 1 - A.card)
  let P₂ : Finset (Finset (Fin n) × Finset (Fin n)) :=
    if A.card ≤ k then A.powersetCard A.card ×ˢ D.powersetCard (k - A.card)
    else ∅
  have hsub : tieBranchFiber p hp0 hp1 c π i j k u ⊆
      (P₁ ∪ P₂).biUnion fun pair ↦
        {fun t ↦ if t ∈ A then (if t ∈ pair.1 then !c i t else c i t)
                 else if t ∈ D then (if t ∈ pair.2 then !c i t else c i t)
                 else u t} := by
    intro y hy
    obtain ⟨hy_stage, hyc⟩ := mem_tieBranchFiber_iff.mp hy
    obtain ⟨_, hylow, hyeq⟩ := mem_tieBranchStage_iff.mp hy_stage
    have hyA_le : (disagreeOn A (c i) y).card ≤ A.card :=
      Finset.card_le_card (disagreeOn_subset A (c i) y)
    have hsplit : (disagreeOn D (c i) y).card + (disagreeOn A (c i) y).card = k := by
      rw [card_disagreeOn, card_disagreeOn, ← hyeq]
      exact hammingDistOn_sdiff hAB (c i) y
    have hylow' : A.card ≤ (disagreeOn A (c i) y).card + 1 := by
      rw [card_disagreeOn]
      exact hylow
    have hpair_mem : (disagreeOn A (c i) y, disagreeOn D (c i) y) ∈ P₁ ∪ P₂ := by
      rw [Finset.mem_union]
      by_cases hfull : (disagreeOn A (c i) y).card = A.card
      · right
        have hAle : A.card ≤ k := by omega
        dsimp only [P₂]
        rw [ite_eq_left hAle]
        simp only [Finset.mem_product, Finset.mem_powersetCard]
        exact ⟨⟨disagreeOn_subset A (c i) y, hfull⟩,
          ⟨disagreeOn_subset D (c i) y, by omega⟩⟩
      · left
        have hA_ne : A.card ≠ 0 := by omega
        dsimp only [P₁]
        rw [ite_eq_right hA_ne]
        simp only [Finset.mem_product, Finset.mem_powersetCard]
        exact ⟨⟨disagreeOn_subset A (c i) y, by omega⟩,
          ⟨disagreeOn_subset D (c i) y, by omega⟩⟩
    refine Finset.mem_biUnion.mpr
      ⟨(disagreeOn A (c i) y, disagreeOn D (c i) y), hpair_mem, Finset.mem_singleton.mpr ?_⟩
    ext t
    by_cases htA : t ∈ A
    · have ht1 : t ∈ disagreeOn A (c i) y ↔ c i t ≠ y t := by
        simp [disagreeOn, htA]
      by_cases hne : c i t ≠ y t
      · simp [htA, ht1.mpr hne, Bool.eq_not_of_ne hne.symm]
      · simp [htA, mt ht1.mp hne, not_ne_iff.mp hne]
    · by_cases htD : t ∈ D
      · have ht2 : t ∈ disagreeOn D (c i) y ↔ c i t ≠ y t := by
          simp [disagreeOn, htD]
        by_cases hne : c i t ≠ y t
        · simp [htA, htD, ht2.mpr hne, Bool.eq_not_of_ne hne.symm]
        · simp [htA, htD, mt ht2.mp hne, not_ne_iff.mp hne]
      · have htB : t ∉ B := by
          intro htB
          exact htD (Finset.mem_sdiff.mpr ⟨htB, htA⟩)
        have hyt := hammingDistOn_eq_zero_iff.mp hyc t (Finset.mem_compl.mpr htB)
        simp [htA, htD, hyt]
  have hcard_biUnion : (tieBranchFiber p hp0 hp1 c π i j k u).card ≤ P₁.card + P₂.card := by
    calc
      (tieBranchFiber p hp0 hp1 c π i j k u).card
          ≤ ((P₁ ∪ P₂).biUnion fun pair ↦
              {fun t ↦ if t ∈ A then (if t ∈ pair.1 then !c i t else c i t)
                       else if t ∈ D then (if t ∈ pair.2 then !c i t else c i t)
                       else u t}).card := Finset.card_le_card hsub
      _ ≤ ∑ pair ∈ P₁ ∪ P₂,
            ({fun t ↦ if t ∈ A then (if t ∈ pair.1 then !c i t else c i t)
                      else if t ∈ D then (if t ∈ pair.2 then !c i t else c i t)
                      else u t} : Finset (Fin n → Bool)).card :=
            Finset.card_biUnion_le
      _ = (P₁ ∪ P₂).card := by simp
      _ ≤ P₁.card + P₂.card := Finset.card_union_le P₁ P₂
  have hP₁ : P₁.card =
      if A.card = 0 then 0
      else A.card * Nat.choose D.card (k + 1 - A.card) := by
    dsimp only [P₁]
    by_cases hA0 : A.card = 0
    · rw [ite_eq_left hA0, ite_eq_left hA0, Finset.card_empty]
    · rw [ite_eq_right hA0, ite_eq_right hA0, Finset.card_product,
        card_powersetCard_sub_one A hA0, Finset.card_powersetCard]
  have hP₂ : P₂.card =
      if A.card ≤ k then Nat.choose D.card (k - A.card) else 0 := by
    dsimp only [P₂]
    by_cases hAle : A.card ≤ k
    · rw [ite_eq_left hAle, ite_eq_left hAle, Finset.card_product,
        Finset.card_powersetCard, Finset.card_powersetCard, Nat.choose_self, one_mul]
    · rw [ite_eq_right hAle, ite_eq_right hAle, Finset.card_empty]
  change (tieBranchFiber p hp0 hp1 c π i j k u).card ≤
    (if A.card = 0 then 0 else A.card * Nat.choose D.card (k + 1 - A.card)) +
      (if A.card ≤ k then Nat.choose D.card (k - A.card) else 0)
  omega

/-- Fiber cardinality ratio bound (`\eqref{so_2}`):
`(tieBranchFiber ...).card ≤ n * (noTieBranchFiber ...).card`. -/
theorem card_tieBranchFiber_le_n_mul_card_noTieBranchFiber {n M : ℕ} {p : ℝ} (hp0 : 0 < p)
    (hp_half : p < 1 / 2) (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M))
    {i j : Fin M} (hij : i ≠ j) {k : ℕ} (hk : k < (diffCoords c i j).card)
    {u : Fin n → Bool} (hu : u ∈ tieBranchStage p hp0.le (by linarith) c π i j k) :
    (tieBranchFiber p hp0.le (by linarith) c π i j k u).card ≤
      n * (noTieBranchFiber p hp0.le (by linarith) c π i j k u).card := by
  let A := cumDiffCoords c i j (thresholdStage c i j k - 1)
  let B := cumDiffCoords c i j (thresholdStage c i j k)
  let D := B \ A
  have hAB : A ⊆ B := cumDiffCoords_mono c i j (Nat.sub_le _ _)
  have hB_card : D.card + A.card = B.card := Finset.card_sdiff_add_card_eq_card hAB
  have hB_le_n : B.card ≤ n := by
    calc
      B.card ≤ (diffCoords c i j).card := cumDiffCard_le_card_diffCoords c i j _
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Finset.card_fin n
  have hlt_B : k < B.card := lt_cumDiffCard_thresholdStage c hij hk
  have hlow := choose_le_card_noTieBranchFiber hp0 hp_half c π hij hk hu
  have hup := card_tieBranchFiber_le hp0.le (by linarith) c π i j k u
  change (tieBranchFiber p hp0.le (by linarith) c π i j k u).card ≤
    (if A.card = 0 then 0 else A.card * Nat.choose D.card (k + 1 - A.card)) +
      (if A.card ≤ k then Nat.choose D.card (k - A.card) else 0) at hup
  change Nat.choose D.card (k + 1 - A.card) ≤
    (noTieBranchFiber p hp0.le (by linarith) c π i j k u).card at hlow
  have hterm1 : (if A.card = 0 then 0 else A.card * Nat.choose D.card (k + 1 - A.card)) ≤
      A.card * Nat.choose D.card (k + 1 - A.card) := by
    split_ifs <;> simp
  have hterm2 : (if A.card ≤ k then Nat.choose D.card (k - A.card) else 0) ≤
      D.card * Nat.choose D.card (k + 1 - A.card) := by
    split_ifs with hAle
    · set r := k - A.card
      have hr1 : k + 1 - A.card = r + 1 := by omega
      rw [hr1]
      have hr_lt_D : r < D.card := by omega
      have habsorb := choose_mul_sub_eq_choose_succ_mul D.card r hr_lt_D
      calc
        Nat.choose D.card r
            ≤ Nat.choose D.card r * (D.card - r) := Nat.le_mul_of_pos_right _ (by omega)
        _ = Nat.choose D.card (r + 1) * (r + 1) := habsorb
        _ ≤ Nat.choose D.card (r + 1) * D.card := Nat.mul_le_mul_left _ (by omega)
        _ = D.card * Nat.choose D.card (r + 1) := Nat.mul_comm _ _
    · exact Nat.zero_le _
  calc
    (tieBranchFiber p hp0.le (by linarith) c π i j k u).card
        ≤ (A.card + D.card) * Nat.choose D.card (k + 1 - A.card) := by
          have := add_le_add hterm1 hterm2
          linarith
    _ = B.card * Nat.choose D.card (k + 1 - A.card) := by rw [Nat.add_comm, hB_card]
    _ ≤ n * (noTieBranchFiber p hp0.le (by linarith) c π i j k u).card :=
          Nat.mul_le_mul hB_le_n hlow

end FiberCardinality

/-! ### Proposition 9 (`\ref{Proposition9}`, `\eqref{eq:exact}`) -/

section Proposition9

/-- Proposition 9 (`\ref{Proposition9}`, `\eqref{eq:exact}`): on each third-level fiber
`tieBranchFiber ... i j k u` for `u ∈ tieBranchStage ... i j k`, the joint probability mass of
`tieBranchFiber` is at most `(1 - p) / p * n` times that of `noTieBranchFiber`. -/
theorem tieBranchFiber_mass_le_bscRatio_mul_n_mul_noTieBranchFiber_mass {n M : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp_half : p < 1 / 2) (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M))
    {i j : Fin M} (hij : i ≠ j) {k : ℕ} (hk : k < (diffCoords c i j).card)
    {u : Fin n → Bool} (hu : u ∈ tieBranchStage p hp0.le (by linarith) c π i j k) :
    (∑ y ∈ tieBranchFiber p hp0.le (by linarith) c π i j k u,
        jointProb p hp0.le (by linarith) c π i y) ≤
      (bscRatio p * (n : ℝ)) *
        (∑ w ∈ noTieBranchFiber p hp0.le (by linarith) c π i j k u,
          jointProb p hp0.le (by linarith) c π i w) := by
  have hp_lt1 : p < 1 := by linarith
  have hp1 : p ≤ 1 := by linarith
  let B := cumDiffCoords c i j (thresholdStage c i j k)
  obtain ⟨_, _, huB⟩ := mem_tieBranchStage_iff.mp hu
  have h_tie_const : ∀ y ∈ tieBranchFiber p hp0.le hp1 c π i j k u,
      jointProb p hp0.le hp1 c π i y = jointProb p hp0.le hp1 c π i u := by
    intro y hy
    obtain ⟨hy_stage, hyc⟩ := mem_tieBranchFiber_iff.mp hy
    obtain ⟨_, _, hyB⟩ := mem_tieBranchStage_iff.mp hy_stage
    rw [jointProb_eq_pow_mul_bscRatio_pow hp0 hp_lt1 c π i y,
      jointProb_eq_pow_mul_bscRatio_pow hp0 hp_lt1 c π i u]
    congr 2
    rw [hammingDist_eq_add_hammingDistOn_compl B (c i) y,
      hammingDist_eq_add_hammingDistOn_compl B (c i) u]
    have hc_eq : hammingDistOn Bᶜ (c i) y = hammingDistOn Bᶜ (c i) u := by
      rw [hammingDistOn_def, hammingDistOn_def]
      congr 1
      ext t
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro ht
      rw [hammingDistOn_eq_zero_iff.mp hyc t ht]
    dsimp only [B] at hyB huB hc_eq ⊢
    omega
  have h_notie_const : ∀ w ∈ noTieBranchFiber p hp0.le hp1 c π i j k u,
      jointProb p hp0.le hp1 c π i u = jointProb p hp0.le hp1 c π i w * bscRatio p := by
    intro w hw
    obtain ⟨hw_stage, hwc⟩ := mem_noTieBranchFiber_iff.mp hw
    obtain ⟨_, _, hwB⟩ := mem_noTieBranchStage_iff.mp hw_stage
    rw [jointProb_eq_pow_mul_bscRatio_pow hp0 hp_lt1 c π i u,
      jointProb_eq_pow_mul_bscRatio_pow hp0 hp_lt1 c π i w]
    have hdist_w : hammingDist (c i) w = hammingDist (c i) u + 1 := by
      rw [hammingDist_eq_add_hammingDistOn_compl B (c i) w,
        hammingDist_eq_add_hammingDistOn_compl B (c i) u]
      have hc_eq : hammingDistOn Bᶜ (c i) w = hammingDistOn Bᶜ (c i) u := by
        rw [hammingDistOn_def, hammingDistOn_def]
        congr 1
        ext t
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro ht
        rw [hammingDistOn_eq_zero_iff.mp hwc t ht]
      dsimp only [B] at hwB huB hc_eq ⊢
      omega
    have hexp : n - hammingDist (c i) u = (n - (hammingDist (c i) u + 1)) + 1 := by
      have hle : hammingDist (c i) w ≤ n :=
        hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n)
      omega
    rw [hdist_w, hexp, pow_succ]
    ring
  rw [Finset.sum_congr rfl h_tie_const, Finset.sum_const, nsmul_eq_mul]
  have hsum_notie : (∑ w ∈ noTieBranchFiber p hp0.le hp1 c π i j k u,
      jointProb p hp0.le hp1 c π i w) * bscRatio p =
      ((noTieBranchFiber p hp0.le hp1 c π i j k u).card : ℝ) * jointProb p hp0.le hp1 c π i u := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun w hw ↦ (h_notie_const w hw).symm,
      Finset.sum_const, nsmul_eq_mul]
  have hcard_real : ((tieBranchFiber p hp0.le hp1 c π i j k u).card : ℝ) ≤
      (n : ℝ) * ((noTieBranchFiber p hp0.le hp1 c π i j k u).card : ℝ) := by
    exact_mod_cast card_tieBranchFiber_le_n_mul_card_noTieBranchFiber hp0 hp_half c π hij hk hu
  have hiu_nonneg : 0 ≤ jointProb p hp0.le hp1 c π i u :=
    jointProb_nonneg p hp0.le hp1 c π i u
  calc
    ((tieBranchFiber p hp0.le hp1 c π i j k u).card : ℝ) * jointProb p hp0.le hp1 c π i u
        ≤ ((n : ℝ) * ((noTieBranchFiber p hp0.le hp1 c π i j k u).card : ℝ)) *
            jointProb p hp0.le hp1 c π i u :=
          mul_le_mul_of_nonneg_right hcard_real hiu_nonneg
    _ = (n : ℝ) * (((noTieBranchFiber p hp0.le hp1 c π i j k u).card : ℝ) *
          jointProb p hp0.le hp1 c π i u) := by ring
    _ = (n : ℝ) * ((∑ w ∈ noTieBranchFiber p hp0.le hp1 c π i j k u,
          jointProb p hp0.le hp1 c π i w) * bscRatio p) := by rw [hsum_notie]
    _ = (bscRatio p * (n : ℝ)) *
          (∑ w ∈ noTieBranchFiber p hp0.le hp1 c π i j k u,
            jointProb p hp0.le hp1 c π i w) := by ring

end Proposition9

end

end Papers.arxiv_2303_08175

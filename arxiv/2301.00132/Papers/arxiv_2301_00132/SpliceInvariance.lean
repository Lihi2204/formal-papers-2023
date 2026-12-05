module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Mucciconi, Makiko Sasada, Tomohiro
   Sasamoto, Hayate Suda, "Relationships between two linearizations of the box-ball system:
   Kerov–Kirillov–Reshetikhin bijection and slot configuration", arXiv:2301.00132,
   https://arxiv.org/abs/2301.00132. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00132.SolitonSplicing

/-!
# Left-Neighbor Run Bounds and Carrier Splice Invariance

Establishes run-length bounds immediately left of the first soliton and proves invariance of
`carrierLoad`, `seatLoad`, `isSeat`, and `isRecord` under splicing out the first soliton.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 3. Left-Neighbor Run Length Bounds and Carrier Splice Invariance -/

/-- Evolution of finite-capacity `carrierLoad (m : ℕ∞)` across a contiguous ball run of length `d`
starting at `s ≥ 1`. -/
theorem carrierLoad_coe_run_true (m : ℕ) (η : BBSConfig) {s : ℕ} (hs : 1 ≤ s) :
    ∀ d, (∀ y ∈ Finset.Icc s (s + d - 1), η y = true) →
      carrierLoad (m : ℕ∞) η (s - 1 + d) = min m (carrierLoad (m : ℕ∞) η (s - 1) + d)
  | 0, _ => by have := carrierLoad_coe_le m η (s - 1); simp only [Nat.add_zero]; omega
  | d + 1, hall => by
    have ih := carrierLoad_coe_run_true m η hs d fun y hy ↦ hall y
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy).1, by have := (Finset.mem_Icc.mp hy).2; omega⟩)
    have hη_cur : η ((s - 1 + d) + 1) = true := by
      rw [show (s - 1 + d) + 1 = s + d by omega]
      exact hall (s + d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show s - 1 + (d + 1) = (s - 1 + d) + 1 by omega, carrierLoad_succ, hη_cur, ih]
    simp only [↓reduceIte, ENat.natCast_lt_natCast]; split_ifs <;> omega

/-- Evolution of finite-capacity `carrierLoad (m : ℕ∞)` across a contiguous empty-box run of
length `d` starting at `s ≥ 1`. -/
theorem carrierLoad_coe_run_false (m : ℕ) (η : BBSConfig) {s : ℕ} (hs : 1 ≤ s) :
    ∀ d, (∀ y ∈ Finset.Icc s (s + d - 1), η y = false) →
      carrierLoad (m : ℕ∞) η (s - 1 + d) = carrierLoad (m : ℕ∞) η (s - 1) - d
  | 0, _ => by simp
  | d + 1, hall => by
    have ih := carrierLoad_coe_run_false m η hs d fun y hy ↦ hall y
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy).1, by have := (Finset.mem_Icc.mp hy).2; omega⟩)
    have hη_cur : η ((s - 1 + d) + 1) = false := by
      rw [show (s - 1 + d) + 1 = s + d by omega]
      exact hall (s + d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show s - 1 + (d + 1) = (s - 1 + d) + 1 by omega, carrierLoad_succ, hη_cur, ih]
    simp only [Bool.false_eq_true, ↓reduceIte]; omega

private lemma left_run_of_firstSoliton {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) (ha : 1 < firstSolitonStart η h) :
    ∃ c, 1 ≤ c ∧ c ≤ firstSolitonStart η h - 1 ∧
      (c = 1 ∨ η (c - 1) = η (firstSolitonStart η h)) ∧
      (c = 1 ∧ η (firstSolitonStart η h) = true ∨
        c + firstSolitonSize η h < firstSolitonStart η h) ∧
      ∀ z ∈ Finset.Icc c (firstSolitonStart η h - 1), η z = !η (firstSolitonStart η h) := by
  obtain ⟨ha1, hk1, _, hbdry, h1, _⟩ := isConnectedSolitonRun_firstSoliton h hpos
  set a := firstSolitonStart η h
  have hprev : η (a - 1) = !η a := by
    rcases hbdry with h1a | hne
    · exact absurd h1a (by omega)
    · revert hne; cases η (a - 1) <;> cases η a <;> decide
  obtain ⟨c, hc1, hca, hcbdry, hc_run⟩ := exists_minimal_run_start η (by omega) (!η a) hprev
  have hcb' : c = 1 ∨ η (c - 1) = η a := hcbdry.imp id fun hne ↦ by
    revert hne; cases η (c - 1) <;> cases η a <;> decide
  refine ⟨c, hc1, hca, hcb', ?_, hc_run⟩
  by_cases hc_lead : c = 1 ∧ η a = true
  · exact Or.inl hc_lead
  · right; by_contra hle
    have hηc : η c = !η a := hc_run c (Finset.mem_Icc.mpr ⟨le_rfl, hca⟩)
    have hc_cand : IsConnectedSolitonRun η c (a - c) := by
      refine ⟨hc1, by omega, ?_, ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · rintro ⟨rfl, h1f⟩
        exact hc_lead ⟨rfl, by revert hηc; rw [h1f]; cases η a <;> decide⟩
      · rcases hcb' with rfl | hcprev
        · exact Or.inl rfl
        · right; rw [hcprev, hηc]; cases η a <;> simp
      · rw [Finset.mem_Icc] at hy; rw [hηc]; exact hc_run y (Finset.mem_Icc.mpr ⟨hy.1, by omega⟩)
      · rw [Finset.mem_Icc] at hy; rw [hηc, Bool.not_not]
        exact h1 y (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hmin := firstSolitonStart_le h hc_cand; omega

/-- Left-neighbor empty-box run bound before the leftmost connected soliton when
`η (firstSolitonStart η h) = true`. -/
theorem left_zero_run_of_firstSoliton_true {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) (hηa : η (firstSolitonStart η h) = true) :
    (∀ z, 1 ≤ z → z < firstSolitonStart η h → η z = false) ∨
      ∃ c, 1 ≤ c ∧ c + firstSolitonSize η h < firstSolitonStart η h ∧
        ∀ z ∈ Finset.Icc c (firstSolitonStart η h - 1), η z = false := by
  by_cases ha_gt : 1 < firstSolitonStart η h
  · obtain ⟨c, hc1, _, _, hlen, hc_run⟩ := left_run_of_firstSoliton h hpos ha_gt
    have hcf : ∀ z ∈ Finset.Icc c (firstSolitonStart η h - 1), η z = false := fun z hz ↦ by
      simpa [hηa] using hc_run z hz
    rcases hlen with ⟨rfl, _⟩ | hlt
    · exact Or.inl fun z hz1 hza ↦ hcf z (Finset.mem_Icc.mpr ⟨hz1, by omega⟩)
    · exact Or.inr ⟨c, hc1, hlt, hcf⟩
  · exact Or.inl fun z hz1 hza ↦ by omega

/-- Left-neighbor ball run bound before the leftmost connected soliton when
`η (firstSolitonStart η h) = false`. -/
theorem left_one_run_of_firstSoliton_false {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) (hηa : η (firstSolitonStart η h) = false) :
    1 < firstSolitonStart η h ∧
      ∃ c, 1 ≤ c ∧ c + firstSolitonSize η h < firstSolitonStart η h ∧
        ∀ z ∈ Finset.Icc c (firstSolitonStart η h - 1), η z = true := by
  obtain ⟨ha1, _, hguard, _⟩ := isConnectedSolitonRun_firstSoliton h hpos
  have ha_gt : 1 < firstSolitonStart η h := by
    by_contra hle; exact hguard ⟨by omega, (by omega : firstSolitonStart η h = 1) ▸ hηa⟩
  obtain ⟨c, hc1, _, _, hlen, hc_run⟩ := left_run_of_firstSoliton h hpos ha_gt
  rcases hlen with ⟨_, htrue⟩ | hlt
  · exact absurd (hηa.symm.trans htrue) Bool.false_ne_true
  · exact ⟨ha_gt, c, hc1, hlt, fun z hz ↦ by simpa [hηa] using hc_run z hz⟩

/-- Before a $1^{\otimes k} 0^{\otimes k}$ leftmost connected soliton, `W_k(a - 1) = 0`. -/
theorem carrierLoad_pred_firstSoliton_of_true {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) (hηa : η (firstSolitonStart η h) = true) :
    carrierLoad (firstSolitonSize η h : ℕ∞) η (firstSolitonStart η h - 1) = 0 := by
  have ha_pos := firstSolitonStart_one_le h hpos
  rcases left_zero_run_of_firstSoliton_true h hpos hηa with hall0 | ⟨c, hc1, _, hc0⟩
  · by_cases ha1 : firstSolitonStart η h = 1
    · simp [ha1]
    · simpa using carrierLoad_coe_run_false (firstSolitonSize η h) η (s := 1) le_rfl
        (firstSolitonStart η h - 1) fun y hy ↦
          hall0 y (Finset.mem_Icc.mp hy).1 (by have := (Finset.mem_Icc.mp hy).2; omega)
  · have hrun := carrierLoad_coe_run_false (firstSolitonSize η h) η hc1
      (firstSolitonStart η h - c) fun y hy ↦ hc0 y (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hy).1, by have := (Finset.mem_Icc.mp hy).2; omega⟩)
    rw [show c - 1 + (firstSolitonStart η h - c) = firstSolitonStart η h - 1 by omega] at hrun
    have := carrierLoad_coe_le (firstSolitonSize η h) η (c - 1); omega

theorem seatLoad_pred_firstSoliton_of_true {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) (hηa : η (firstSolitonStart η h) = true) {l : ℕ} (hl1 : 1 ≤ l)
    (hlk : l ≤ firstSolitonSize η h) : seatLoad l η (firstSolitonStart η h - 1) = 0 := by
  have hW := carrierLoad_pred_firstSoliton_of_true h hpos hηa
  rw [carrierLoad_coe_eq_sum_seatLoad, Finset.sum_eq_zero_iff] at hW
  exact hW l (Finset.mem_Icc.mpr ⟨hl1, hlk⟩)

/-- Before a $0^{\otimes k} 1^{\otimes k}$ leftmost connected soliton, `W_k(a - 1) = k`. -/
theorem carrierLoad_pred_firstSoliton_of_false {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) (hηa : η (firstSolitonStart η h) = false) :
    carrierLoad (firstSolitonSize η h : ℕ∞) η (firstSolitonStart η h - 1) =
      firstSolitonSize η h := by
  obtain ⟨_, c, hc1, _, hc1_run⟩ := left_one_run_of_firstSoliton_false h hpos hηa
  have hrun := carrierLoad_coe_run_true (firstSolitonSize η h) η hc1
    (firstSolitonStart η h - c) fun y hy ↦ hc1_run y (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hy).1, by have := (Finset.mem_Icc.mp hy).2; omega⟩)
  rw [show c - 1 + (firstSolitonStart η h - c) = firstSolitonStart η h - 1 by omega] at hrun; omega

theorem seatLoad_pred_firstSoliton_of_false {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) (hηa : η (firstSolitonStart η h) = false) {l : ℕ} (hl1 : 1 ≤ l)
    (hlk : l ≤ firstSolitonSize η h) : seatLoad l η (firstSolitonStart η h - 1) = 1 := by
  have hW := carrierLoad_pred_firstSoliton_of_false h hpos hηa
  rw [carrierLoad_coe_eq_sum_seatLoad] at hW
  by_contra hne; have := (seatLoad_eq_zero_or_one l η _).resolve_right hne
  have hlt : ∑ j ∈ Finset.Icc 1 (firstSolitonSize η h), seatLoad j η (firstSolitonStart η h - 1) <
      ∑ _j ∈ Finset.Icc 1 (firstSolitonSize η h), 1 :=
    Finset.sum_lt_sum (fun j _ ↦ seatLoad_le_one j η _)
      ⟨l, Finset.mem_Icc.mpr ⟨hl1, hlk⟩, by omega⟩
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_one] at hlt; omega

private lemma carrierLoad_coe_across_le {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) {m : ℕ} (hmk : m ≤ firstSolitonSize η h) :
    (∀ d ≤ firstSolitonSize η h,
      carrierLoad (m : ℕ∞) η (firstSolitonStart η h - 1 + d) =
        if η (firstSolitonStart η h) then min m d else m - d) ∧
    (∀ d ≤ firstSolitonSize η h,
      carrierLoad (m : ℕ∞) η (firstSolitonStart η h + firstSolitonSize η h - 1 + d) =
        if η (firstSolitonStart η h) then m - d else min m d) := by
  obtain ⟨ha1, hk1, _, _, h1, h2⟩ := isConnectedSolitonRun_firstSoliton h hpos
  set a := firstSolitonStart η h; set k := firstSolitonSize η h
  have hidx_mid : a - 1 + k = a + k - 1 := by omega
  cases hηa : η a with
  | true =>
    have hf1 : ∀ d ≤ k, carrierLoad (m : ℕ∞) η (a - 1 + d) =
        min m (carrierLoad (m : ℕ∞) η (a - 1) + d) := fun d hd ↦
      carrierLoad_coe_run_true m η ha1 d fun y hy ↦ by
        rw [← hηa]; exact h1 y (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy).1, by
          have := (Finset.mem_Icc.mp hy).2; omega⟩)
    have hf2 : ∀ d ≤ k, carrierLoad (m : ℕ∞) η (a + k - 1 + d) =
        carrierLoad (m : ℕ∞) η (a + k - 1) - d := fun d hd ↦
      carrierLoad_coe_run_false m η (by omega) d fun y hy ↦ by
        have ho := h2 y (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy).1, by
          have := (Finset.mem_Icc.mp hy).2; omega⟩); rwa [hηa] at ho
    have hWm0 : carrierLoad (m : ℕ∞) η (a - 1) = 0 := by
      have := carrierLoad_mono_cap (ENat.natCast_le_natCast.mpr hmk) η (a - 1)
      have hk0 : carrierLoad (k : ℕ∞) η (a - 1) = 0 :=
        carrierLoad_pred_firstSoliton_of_true h hpos hηa
      omega
    have hmid : carrierLoad (m : ℕ∞) η (a + k - 1) = m := by
      have := hf1 k le_rfl; rw [hidx_mid, hWm0] at this; omega
    exact ⟨fun d hd ↦ by rw [hf1 d hd, hWm0]; simp, fun d hd ↦ by rw [hf2 d hd, hmid]; simp⟩
  | false =>
    have hf1 : ∀ d ≤ k, carrierLoad (m : ℕ∞) η (a - 1 + d) =
        carrierLoad (m : ℕ∞) η (a - 1) - d := fun d hd ↦
      carrierLoad_coe_run_false m η ha1 d fun y hy ↦ by
        rw [← hηa]; exact h1 y (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy).1, by
          have := (Finset.mem_Icc.mp hy).2; omega⟩)
    have hf2 : ∀ d ≤ k, carrierLoad (m : ℕ∞) η (a + k - 1 + d) =
        min m (carrierLoad (m : ℕ∞) η (a + k - 1) + d) := fun d hd ↦
      carrierLoad_coe_run_true m η (by omega) d fun y hy ↦ by
        have ho := h2 y (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy).1, by
          have := (Finset.mem_Icc.mp hy).2; omega⟩); rwa [hηa] at ho
    have hWmk : carrierLoad (m : ℕ∞) η (a - 1) = m := by
      rw [carrierLoad_coe_eq_sum_seatLoad]
      calc ∑ j ∈ Finset.Icc 1 m, seatLoad j η (a - 1)
          = ∑ _j ∈ Finset.Icc 1 m, 1 := Finset.sum_congr rfl fun j hj ↦
            seatLoad_pred_firstSoliton_of_false h hpos hηa (Finset.mem_Icc.mp hj).1
              (by have := (Finset.mem_Icc.mp hj).2; omega)
        _ = m := by simp
    have hmid : carrierLoad (m : ℕ∞) η (a + k - 1) = 0 := by
      have := hf1 k le_rfl; rw [hidx_mid, hWmk] at this; omega
    exact ⟨fun d hd ↦ by rw [hf1 d hd, hWmk]; simp, fun d hd ↦ by rw [hf2 d hd, hmid]; simp⟩

/-- Seat polarities and levels inside the two halves of the leftmost connected soliton of `(η, h)`
for `1 ≤ l ≤ firstSolitonSize η h`. -/
theorem isSeat_inside_firstSoliton {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) {l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ firstSolitonSize η h) :
    (isSeat l (if η (firstSolitonStart η h) then .up else .down) η
        (firstSolitonStart η h + l - 1) = true) ∧
      (isSeat l (if η (firstSolitonStart η h) then .down else .up) η
        (firstSolitonStart η h + firstSolitonSize η h + l - 1) = true) := by
  have ha1 := firstSolitonStart_one_le h hpos
  obtain ⟨hl_1, hl_2⟩ := carrierLoad_coe_across_le h hpos hlk
  have hmk' : l - 1 ≤ firstSolitonSize η h := by omega
  obtain ⟨hlm_1, hlm_2⟩ := carrierLoad_coe_across_le h hpos hmk'
  have i1a : firstSolitonStart η h + l - 1 - 1 = firstSolitonStart η h - 1 + (l - 1) := by omega
  have i1b : firstSolitonStart η h + l - 1 = firstSolitonStart η h - 1 + l := by omega
  have i2a : firstSolitonStart η h + firstSolitonSize η h + l - 1 - 1 =
      firstSolitonStart η h + firstSolitonSize η h - 1 + (l - 1) := by omega
  have i2b : firstSolitonStart η h + firstSolitonSize η h + l - 1 =
      firstSolitonStart η h + firstSolitonSize η h - 1 + l := by omega
  cases hηa : η (firstSolitonStart η h)
  · simp only [hηa, Bool.false_eq_true, ↓reduceIte] at hl_1 hl_2 hlm_1 hlm_2 ⊢; constructor
    · rw [isSeat_down_eq_true_iff]; refine ⟨hl1, by omega, ?_, ?_⟩ <;> rw [seatLoad_of_pos hl1]
      · rw [i1a, hl_1 (l - 1) hmk', hlm_1 (l - 1) hmk']; omega
      · rw [i1b, hl_1 l hlk, hlm_1 l hlk]; omega
    · rw [isSeat_up_eq_true_iff]; refine ⟨hl1, by omega, ?_, ?_⟩ <;> rw [seatLoad_of_pos hl1]
      · rw [i2a, hl_2 (l - 1) hmk', hlm_2 (l - 1) hmk']; omega
      · rw [i2b, hl_2 l hlk, hlm_2 l hlk]; omega
  · simp only [hηa, ↓reduceIte] at hl_1 hl_2 hlm_1 hlm_2 ⊢; constructor
    · rw [isSeat_up_eq_true_iff]; refine ⟨hl1, by omega, ?_, ?_⟩ <;> rw [seatLoad_of_pos hl1]
      · rw [i1a, hl_1 (l - 1) hmk', hlm_1 (l - 1) hmk']; omega
      · rw [i1b, hl_1 l hlk, hlm_1 l hlk]; omega
    · rw [isSeat_down_eq_true_iff]; refine ⟨hl1, by omega, ?_, ?_⟩ <;> rw [seatLoad_of_pos hl1]
      · rw [i2a, hl_2 (l - 1) hmk', hlm_2 (l - 1) hmk']; omega
      · rw [i2b, hl_2 l hlk, hlm_2 l hlk]; omega

theorem isSeat_inside_firstSoliton_of_true {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) (hηa : η (firstSolitonStart η h) = true) {l : ℕ} (hl1 : 1 ≤ l)
    (hlk : l ≤ firstSolitonSize η h) :
    isSeat l .up η (firstSolitonStart η h + l - 1) = true ∧
      isSeat l .down η (firstSolitonStart η h + firstSolitonSize η h + l - 1) = true := by
  simpa [hηa] using isSeat_inside_firstSoliton h hpos hl1 hlk

theorem isSeat_inside_firstSoliton_of_false {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) (hηa : η (firstSolitonStart η h) = false) {l : ℕ} (hl1 : 1 ≤ l)
    (hlk : l ≤ firstSolitonSize η h) :
    isSeat l .down η (firstSolitonStart η h + l - 1) = true ∧
      isSeat l .up η (firstSolitonStart η h + firstSolitonSize η h + l - 1) = true := by
  simpa [hηa] using isSeat_inside_firstSoliton h hpos hl1 hlk

/-- Across `[a, a + 2 * k - 1]`, `W_ℓ(a + 2k - 1) = W_ℓ(a - 1)` for all `ℓ : ℕ∞`. -/
theorem carrierLoad_across_firstSoliton {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) (ℓ : ℕ∞) :
    carrierLoad ℓ η (firstSolitonStart η h + 2 * firstSolitonSize η h - 1) =
      carrierLoad ℓ η (firstSolitonStart η h - 1) := by
  obtain ⟨ha1, hk1, _, _, h1, h2⟩ := isConnectedSolitonRun_firstSoliton h hpos
  set a := firstSolitonStart η h; set k := firstSolitonSize η h
  have hcoe : ∀ m : ℕ, carrierLoad (m : ℕ∞) η (a + 2 * k - 1) = carrierLoad (m : ℕ∞) η (a - 1) :=
    fun m ↦ by
      by_cases hmk : m ≤ k
      · obtain ⟨_, h2c⟩ := carrierLoad_coe_across_le h hpos hmk
        rw [show a + 2 * k - 1 = a + k - 1 + k by omega, h2c k le_rfl]
        cases hηa : η a
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left hmk]
          rw [carrierLoad_coe_eq_sum_seatLoad, Finset.sum_congr rfl fun j hj ↦
            seatLoad_pred_firstSoliton_of_false h hpos hηa (Finset.mem_Icc.mp hj).1
              (by have := (Finset.mem_Icc.mp hj).2; omega)]
          simp
        · simp only [↓reduceIte, Nat.sub_eq_zero_of_le hmk]
          have := carrierLoad_mono_cap (ENat.natCast_le_natCast.mpr hmk) η (a - 1)
          have hk0 : carrierLoad (k : ℕ∞) η (a - 1) = 0 :=
            carrierLoad_pred_firstSoliton_of_true h hpos hηa
          omega
      · have hrun_eq : ∀ {v : Bool} (s d : ℕ), 1 ≤ s →
            (∀ y ∈ Finset.Icc s (s + d - 1), η y = v) →
            carrierLoad (m : ℕ∞) η (s - 1 + d) =
              if v then min m (carrierLoad (m : ℕ∞) η (s - 1) + d)
              else carrierLoad (m : ℕ∞) η (s - 1) - d := by
          intro v s d hs hall; cases v
          · exact carrierLoad_coe_run_false m η hs d hall
          · exact carrierLoad_coe_run_true m η hs d hall
        have hf1 := hrun_eq a k ha1 (fun y hy ↦ h1 y (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hy).1, by have := (Finset.mem_Icc.mp hy).2; omega⟩))
        have hf2 := hrun_eq (a + k) k (by omega) (fun y hy ↦ h2 y (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hy).1, by have := (Finset.mem_Icc.mp hy).2; omega⟩))
        rw [show a - 1 + k = a + k - 1 by omega] at hf1
        rw [show a + k - 1 + k = a + 2 * k - 1 by omega] at hf2
        cases hηa : η a <;> simp only [hηa, Bool.not_false, Bool.not_true, ↓reduceIte,
          Bool.false_eq_true] at hf1 hf2
        · have hm := carrierLoad_mono_cap
            (ENat.natCast_le_natCast.mpr (by omega : k ≤ m)) η (a - 1)
          rw [carrierLoad_pred_firstSoliton_of_false h hpos hηa] at hm
          have := carrierLoad_coe_le m η (a - 1); omega
        · have hWk0 := carrierLoad_pred_firstSoliton_of_true h hpos hηa
          have hwm_bd : carrierLoad (m : ℕ∞) η (a - 1) + k ≤ m := by
            rw [carrierLoad_coe_eq_sum_seatLoad]
            have hu : Finset.Icc 1 m = Finset.Icc 1 k ∪ Finset.Icc (k + 1) m := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            have hd : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) m) :=
              Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
            rw [hu, Finset.sum_union hd, ← carrierLoad_coe_eq_sum_seatLoad, hWk0, zero_add]
            have := Finset.sum_le_sum (s := Finset.Icc (k + 1) m) fun j _ ↦
              seatLoad_le_one j η (a - 1)
            simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at this; omega
          omega
  cases ℓ with
  | top =>
    let K := a + 2 * k
    rw [← carrierLoad_coe_eq_top_of_le (l := K) η (by omega),
      ← carrierLoad_coe_eq_top_of_le (l := K) η (by omega)]; exact hcoe K
  | coe m => exact hcoe m

theorem seatLoad_across_firstSoliton {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) (m : ℕ) :
    seatLoad m η (firstSolitonStart η h + 2 * firstSolitonSize η h - 1) =
      seatLoad m η (firstSolitonStart η h - 1) := by
  rw [seatLoad_def, seatLoad_def, carrierLoad_across_firstSoliton h hpos,
    carrierLoad_across_firstSoliton h hpos]

/-- Carrier invariance under splicing out the leftmost connected soliton `(a, k)`. -/
theorem carrierLoad_spliceOut_eq {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) (ℓ : ℕ∞) (z : ℕ) :
    carrierLoad ℓ (spliceOut η (firstSolitonStart η h) (2 * firstSolitonSize η h)) z =
      carrierLoad ℓ η (liftSite (firstSolitonStart η h) (2 * firstSolitonSize η h) z) := by
  have ha1 := firstSolitonStart_one_le h hpos; have hk1 := firstSolitonSize_one_le h hpos
  set a := firstSolitonStart η h; set k := firstSolitonSize η h
  by_cases hza : z < a
  · rw [liftSite_of_lt hza]
    exact carrierLoad_congr (fun y hy1 _ ↦ spliceOut_of_lt hy1 (by omega)) ℓ
  · obtain ⟨d, rfl⟩ : ∃ d, z = a + d := ⟨z - a, by omega⟩
    clear hza
    induction d with
    | zero =>
      simp only [Nat.add_zero]; obtain ⟨a₀, ha₀⟩ := Nat.exists_eq_add_of_le' ha1
      have hprev : carrierLoad ℓ (spliceOut η a (2 * k)) a₀ = carrierLoad ℓ η a₀ :=
        carrierLoad_congr (fun y hy1 _ ↦ spliceOut_of_lt hy1 (by omega)) ℓ
      have hacross := (show a - 1 = a₀ by omega) ▸ carrierLoad_across_firstSoliton h hpos ℓ
      have hl : liftSite a (2 * k) a = (a + 2 * k - 1) + 1 := by rw [liftSite_of_ge le_rfl]; omega
      have hη : spliceOut η a (2 * k) (a₀ + 1) = η ((a + 2 * k - 1) + 1) := by
        rw [← ha₀, spliceOut_of_ge ha1 le_rfl]; congr 1; omega
      have hstep0 : carrierLoad ℓ (spliceOut η a (2 * k)) (a₀ + 1) =
          carrierLoad ℓ η (liftSite a (2 * k) a) := by
        rw [carrierLoad_succ, hl, carrierLoad_succ, hη, hprev, hacross]
      exact ha₀.symm ▸ hstep0
    | succ d ih =>
      have hl : liftSite a (2 * k) ((a + d) + 1) = liftSite a (2 * k) (a + d) + 1 := by
        rw [liftSite_of_ge (by omega), liftSite_of_ge (by omega)]; omega
      have hη : spliceOut η a (2 * k) ((a + d) + 1) = η (liftSite a (2 * k) (a + d) + 1) := by
        rw [spliceOut_of_ge (by omega) (by omega), liftSite_of_ge (by omega)]; congr 1; omega
      rw [show a + (d + 1) = (a + d) + 1 by omega, hl, carrierLoad_succ, carrierLoad_succ, ih, hη]

/-- Seat-load invariance under splicing out the leftmost connected soliton `(a, k)`. -/
theorem seatLoad_spliceOut_eq {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) (m z : ℕ) :
    seatLoad m (spliceOut η (firstSolitonStart η h) (2 * firstSolitonSize η h)) z =
      seatLoad m η (liftSite (firstSolitonStart η h) (2 * firstSolitonSize η h) z) := by
  rw [seatLoad_def, seatLoad_def, carrierLoad_spliceOut_eq h hpos, carrierLoad_spliceOut_eq h hpos]

/-- `(m, σ)`-seat invariance under splicing out the leftmost connected soliton `(a, k)`. -/
theorem isSeat_spliceOut_eq {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) (m : ℕ) (σ : SeatPolarity) {z : ℕ} (hz : 1 ≤ z) :
    isSeat m σ (spliceOut η (firstSolitonStart η h) (2 * firstSolitonSize η h)) z =
      isSeat m σ η (liftSite (firstSolitonStart η h) (2 * firstSolitonSize η h) z) := by
  have hz_lift := one_le_liftSite (a := firstSolitonStart η h) (len := 2 * firstSolitonSize η h) hz
  have hprev :
      seatLoad m (spliceOut η (firstSolitonStart η h) (2 * firstSolitonSize η h)) (z - 1) =
        seatLoad m η (liftSite (firstSolitonStart η h) (2 * firstSolitonSize η h) z - 1) := by
    rw [seatLoad_spliceOut_eq h hpos m (z - 1)]
    by_cases hza : z < firstSolitonStart η h
    · rw [liftSite_of_lt (by omega), liftSite_of_lt hza]
    · by_cases hzeq : z = firstSolitonStart η h
      · rw [hzeq, liftSite_of_lt (by omega), liftSite_of_ge le_rfl,
          seatLoad_across_firstSoliton h hpos m]
      · rw [liftSite_of_ge (by omega), liftSite_of_ge (by omega)]; congr 1; omega
  rw [isSeat_def, isSeat_def]
  simp only [show z ≠ 0 by omega,
    show liftSite (firstSolitonStart η h) (2 * firstSolitonSize η h) z ≠ 0 by omega,
    or_false, hprev, seatLoad_spliceOut_eq h hpos m z]

/-- Record invariance under splicing out the leftmost connected soliton `(a, k)`. -/
theorem isRecord_spliceOut_eq {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) {z : ℕ} (hz : 1 ≤ z) :
    isRecord (spliceOut η (firstSolitonStart η h) (2 * firstSolitonSize η h)) z =
      isRecord η (liftSite (firstSolitonStart η h) (2 * firstSolitonSize η h) z) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hz
  let a := firstSolitonStart η h; let k := firstSolitonSize η h
  have hk1 := firstSolitonSize_one_le h hpos
  have hη_eq := spliceOut_eq_eta_liftSite (η := η) (a := a) (len := 2 * k) (y := y + 1) (by omega)
  have hc := carrierLoad_spliceOut_eq h hpos ⊤ y
  by_cases hya : y + 1 < a
  · rw [isRecord_succ, hη_eq, liftSite_of_lt hya, isRecord_succ, hc, liftSite_of_lt (by omega)]
  · by_cases hyeq : y + 1 = a
    · have hload : carrierLoad ⊤ (spliceOut η a (2 * k)) y = carrierLoad ⊤ η (a + 2 * k - 1) := by
        rw [hc, liftSite_of_lt (by omega), show y = a - 1 by omega]
        exact (carrierLoad_across_firstSoliton h hpos ⊤).symm
      rw [isRecord_succ, hη_eq, hyeq, liftSite_of_ge le_rfl,
        show a + 2 * k = (a + 2 * k - 1) + 1 by omega, isRecord_succ, hload]
    · rw [isRecord_succ, hη_eq, liftSite_of_ge (by omega),
        show y + 1 + 2 * k = (y + 2 * k) + 1 by omega, isRecord_succ, hc, liftSite_of_ge (by omega)]


end Papers.arxiv_2301_00132

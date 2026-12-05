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

public import Papers.arxiv_2301_00132.SlotEquivalence

/-!
# Soliton Counts, Matching Points, and Prefix Multiplicity Identities

Proves Proposition 5.1 (`exists_soliton_max_eq_iff_exists_matchingPoint`), prefix/global
soliton-multiplicity formulas, and sharpness counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 4. Soliton Counts and Matching Points -/

private lemma seatLoad_pred_firstSoliton_le_succ {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) {l : ℕ} (hl1 : 1 ≤ l) (hlr : l ≤ firstSolitonSize η h + 1) :
    seatLoad l η (firstSolitonStart η h - 1) = if η (firstSolitonStart η h) then 0 else 1 := by
  have ha_pos := firstSolitonStart_one_le h hpos
  let a := firstSolitonStart η h; let r := firstSolitonSize η h
  cases hηa : η a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_, c, hc1, hcr, hc_run⟩ := left_one_run_of_firstSoliton_false h hpos hηa
    have hW : carrierLoad ((r + 1 : ℕ) : ℕ∞) η (a - 1) = r + 1 := by
      have hrun := carrierLoad_coe_run_true (r + 1) η hc1 (a - c) fun z hz ↦
        hc_run z (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hz).1,
          by have := (Finset.mem_Icc.mp hz).2; omega⟩)
      rw [show c - 1 + (a - c) = a - 1 by omega] at hrun; omega
    rw [carrierLoad_coe_eq_sum_seatLoad] at hW
    by_contra hne
    have h0 := (seatLoad_eq_zero_or_one l η (a - 1)).resolve_right hne
    have hlt : ∑ j ∈ Finset.Icc 1 (r + 1), seatLoad j η (a - 1) <
        ∑ _j ∈ Finset.Icc 1 (r + 1), 1 :=
      Finset.sum_lt_sum (fun j _ ↦ seatLoad_le_one j η _)
        ⟨l, Finset.mem_Icc.mpr ⟨hl1, hlr⟩, by omega⟩
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_one] at hlt
    omega
  · simp only [↓reduceIte]
    have hW : carrierLoad ((r + 1 : ℕ) : ℕ∞) η (a - 1) = 0 := by
      rcases left_zero_run_of_firstSoliton_true h hpos hηa with hall0 | ⟨c, hc1, hcr, hc0⟩
      · by_cases ha1 : a = 1
        · simp [a, ha1]
        · simpa using carrierLoad_coe_run_false (r + 1) η (s := 1) le_rfl (a - 1) fun z hz ↦
            hall0 z (Finset.mem_Icc.mp hz).1 (by have := (Finset.mem_Icc.mp hz).2; omega)
      · have hrun := carrierLoad_coe_run_false (r + 1) η hc1 (a - c) fun z hz ↦
          hc0 z (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hz).1,
            by have := (Finset.mem_Icc.mp hz).2; omega⟩)
        rw [show c - 1 + (a - c) = a - 1 by omega] at hrun
        have := carrierLoad_coe_le (r + 1) η (c - 1); omega
    rw [carrierLoad_coe_eq_sum_seatLoad, Finset.sum_eq_zero_iff] at hW
    exact hW l (Finset.mem_Icc.mpr ⟨hl1, hlr⟩)

private lemma seatMult_up_eq_down_pred_firstSoliton {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ firstSolitonSize η h) :
    seatMult k .up η (firstSolitonStart η h - 1) =
      seatMult k .down η (firstSolitonStart η h - 1) := by
  have hbal := seatMult_up_sub_down_eq_seatLoad_sub hk η (firstSolitonStart η h - 1)
  rw [seatLoad_pred_firstSoliton_le_succ h hpos hk (by omega),
    seatLoad_pred_firstSoliton_le_succ h hpos (by omega) (by omega)] at hbal
  omega

private lemma isSeat_eq_decide_of_isSeat {m l y : ℕ} {σ τ : SeatPolarity} {η : BBSConfig}
    (hτ : isSeat l τ η y = true) :
    isSeat m σ η y = decide (m = l ∧ σ = τ) := by
  by_cases hmeq : m = l ∧ σ = τ
  · rcases hmeq with ⟨rfl, rfl⟩; simpa using hτ
  · simp only [decide_eq_false hmeq, Bool.eq_false_iff]
    intro hm; exact hmeq (isSeat_unique hm hτ)

private lemma seatCount_firstHalf_firstSoliton {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) {m : ℕ} (hm : 1 ≤ m) (σ : SeatPolarity) {d : ℕ}
    (hd : d ≤ firstSolitonSize η h) :
    seatCount m σ η (firstSolitonStart η h - 1 + d) =
      seatCount m σ η (firstSolitonStart η h - 1) +
        if m ≤ d ∧ σ = (if η (firstSolitonStart η h) then .up else .down) then 1 else 0 := by
  have ha1 := firstSolitonStart_one_le h hpos
  induction d with
  | zero => simp [show ¬ m ≤ 0 by omega]
  | succ d ih =>
    have hl := (isSeat_inside_firstSoliton h hpos (l := d + 1) (by omega) hd).1
    have his := isSeat_eq_decide_of_isSeat (m := m) (σ := σ) hl
    rw [show firstSolitonStart η h - 1 + (d + 1) = (firstSolitonStart η h - 1 + d) + 1 by omega,
      seatCount_succ, ih (by omega),
      show (firstSolitonStart η h - 1 + d) + 1 = firstSolitonStart η h + (d + 1) - 1 by omega,
      his]
    by_cases hσ : σ = (if η (firstSolitonStart η h) then .up else .down)
    · simp only [hσ, and_true]; by_cases hmd : m ≤ d
      · simp [hmd, show m ≤ d + 1 by omega, show m ≠ d + 1 by omega]
      · by_cases hme : m = d + 1
        · subst hme; simp [hmd]
        · simp [hmd, hme, show ¬ m ≤ d + 1 by omega]
    · simp [hσ]

private lemma seatCount_secondHalf_firstSoliton {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) {m : ℕ} (hm : 1 ≤ m) (σ : SeatPolarity) {d : ℕ}
    (hd : d ≤ firstSolitonSize η h) :
    seatCount m σ η (firstSolitonStart η h + firstSolitonSize η h - 1 + d) =
      seatCount m σ η (firstSolitonStart η h - 1) +
        (if m ≤ firstSolitonSize η h ∧
            σ = (if η (firstSolitonStart η h) then .up else .down) then 1 else 0) +
        (if m ≤ d ∧ σ = (if η (firstSolitonStart η h) then .down else .up) then 1 else 0) := by
  have ha1 := firstSolitonStart_one_le h hpos; have hr1 := firstSolitonSize_one_le h hpos
  induction d with
  | zero =>
    have h1 := seatCount_firstHalf_firstSoliton h hpos hm σ (le_refl (firstSolitonSize η h))
    rw [show firstSolitonStart η h - 1 + firstSolitonSize η h =
      firstSolitonStart η h + firstSolitonSize η h - 1 by omega] at h1
    simp [h1, show ¬ m ≤ 0 by omega]
  | succ d ih =>
    have hl := (isSeat_inside_firstSoliton h hpos (l := d + 1) (by omega) hd).2
    have his := isSeat_eq_decide_of_isSeat (m := m) (σ := σ) hl
    rw [show firstSolitonStart η h + firstSolitonSize η h - 1 + (d + 1) =
        (firstSolitonStart η h + firstSolitonSize η h - 1 + d) + 1 by omega,
      seatCount_succ, ih (by omega),
      show (firstSolitonStart η h + firstSolitonSize η h - 1 + d) + 1 =
        firstSolitonStart η h + firstSolitonSize η h + (d + 1) - 1 by omega, his]
    by_cases hσ : σ = (if η (firstSolitonStart η h) then .down else .up)
    · simp only [hσ, and_true]; by_cases hmd : m ≤ d
      · simp [hmd, show m ≤ d + 1 by omega, show m ≠ d + 1 by omega]
      · by_cases hme : m = d + 1
        · subst hme; simp [hmd]
        · simp [hmd, hme, show ¬ m ≤ d + 1 by omega]
    · simp [hσ]

private lemma seatCount_liftSite_spliceOut {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) {m : ℕ} (hm : 1 ≤ m) (σ : SeatPolarity) (z : ℕ) :
    seatCount m σ η (liftSite (firstSolitonStart η h) (2 * firstSolitonSize η h) z) =
      seatCount m σ (spliceOut η (firstSolitonStart η h) (2 * firstSolitonSize η h)) z +
        if firstSolitonStart η h ≤ z ∧ m ≤ firstSolitonSize η h then 1 else 0 := by
  have ha1 := firstSolitonStart_one_le h hpos; have hr1 := firstSolitonSize_one_le h hpos
  set a := firstSolitonStart η h; set r := firstSolitonSize η h
  by_cases hza : z < a
  · have hna : ¬ (a ≤ z ∧ m ≤ r) := by omega
    simp only [liftSite_of_lt hza, hna, ↓reduceIte, add_zero]
    rw [seatCount_def, seatCount_def]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Finset.mem_Icc] at hy
    rw [isSeat_spliceOut_eq h hpos m σ hy.1, liftSite_of_lt (by omega)]
  · obtain ⟨d, rfl⟩ : ∃ d, z = a + d := ⟨z - a, by omega⟩
    clear hza
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      have hpred : seatCount m σ η (a - 1) = seatCount m σ (spliceOut η a (2 * r)) (a - 1) := by
        rw [seatCount_def, seatCount_def]; refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [Finset.mem_Icc] at hy
        rw [isSeat_spliceOut_eq h hpos m σ hy.1, liftSite_of_lt (by omega)]
      have h2r : seatCount m σ η (a + r - 1 + r) =
          seatCount m σ η (a - 1) +
            (if m ≤ r ∧ σ = (if η a then .up else .down) then 1 else 0) +
            (if m ≤ r ∧ σ = (if η a then .down else .up) then 1 else 0) :=
        seatCount_secondHalf_firstSoliton h hpos hm σ (le_refl r)
      rw [show a + r - 1 + r = a + 2 * r - 1 by omega] at h2r
      have hpol_sum : (if m ≤ r ∧ σ = (if η a then .up else .down) then 1 else 0) +
          (if m ≤ r ∧ σ = (if η a then .down else .up) then 1 else 0) =
          if m ≤ r then 1 else 0 := by
        cases η a <;> cases σ <;> simp
      have hl : liftSite a (2 * r) a = (a + 2 * r - 1) + 1 := by rw [liftSite_of_ge le_rfl]; omega
      have hsp : isSeat m σ (spliceOut η a (2 * r)) a = isSeat m σ η (liftSite a (2 * r) a) :=
        isSeat_spliceOut_eq h hpos m σ ha1
      obtain ⟨a₀, ha₀⟩ := Nat.exists_eq_add_of_le' ha1
      have hsc' : seatCount m σ (spliceOut η a (2 * r)) a =
          seatCount m σ (spliceOut η a (2 * r)) (a - 1) +
            (isSeat m σ (spliceOut η a (2 * r)) a).toNat := by
        have hsc₀ := seatCount_succ m σ (spliceOut η a (2 * r)) a₀
        rw [← ha₀, show a₀ = a - 1 by omega] at hsc₀; exact hsc₀
      rw [hl, seatCount_succ, ← hl, ← hsp, h2r, hpred, hsc']
      simp only [le_refl, true_and]; omega
    | succ d ih =>
      have hl : liftSite a (2 * r) ((a + d) + 1) = liftSite a (2 * r) (a + d) + 1 := by
        rw [liftSite_of_ge (by omega), liftSite_of_ge (by omega)]; omega
      have hsp : isSeat m σ (spliceOut η a (2 * r)) ((a + d) + 1) =
          isSeat m σ η (liftSite a (2 * r) ((a + d) + 1)) :=
        isSeat_spliceOut_eq h hpos m σ (by omega)
      rw [show a + (d + 1) = (a + d) + 1 by omega, hl, seatCount_succ, ← hl, ← hsp,
        seatCount_succ, ih]
      have hcond : (a ≤ (a + d) + 1 ∧ m ≤ r) ↔ (a ≤ a + d ∧ m ≤ r) := by omega
      simp only [hcond]; omega

/-- Evolution of `seatMult k σ η` across `[a - 1, a + r - 1]`. -/
theorem seatMult_firstHalf_firstSoliton {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) {k : ℕ} (hk : 1 ≤ k) (σ : SeatPolarity) {d : ℕ}
    (hd : d ≤ firstSolitonSize η h) :
    seatMult k σ η (firstSolitonStart η h - 1 + d) =
      seatMult k σ η (firstSolitonStart η h - 1) +
        if d = k ∧ σ = (if η (firstSolitonStart η h) then .up else .down) then 1 else 0 := by
  have hant := seatCount_antitone hk (by omega : k ≤ k + 1) σ η (firstSolitonStart η h - 1)
  rw [seatMult_of_pos hk, seatMult_of_pos hk,
    seatCount_firstHalf_firstSoliton h hpos hk σ hd,
    seatCount_firstHalf_firstSoliton h hpos (by omega : 1 ≤ k + 1) σ hd]
  rcases eq_or_ne d k with rfl | hdk
  · cases η (firstSolitonStart η h) <;> cases σ <;>
      simp only [le_refl, show ¬ d + 1 ≤ d by omega, ↓reduceIte, and_true, and_false,
        reduceCtorEq] <;> omega
  · by_cases hkd : k ≤ d
    · have hkd1 : k + 1 ≤ d := by omega
      cases η (firstSolitonStart η h) <;> cases σ <;>
        simp only [hdk, hkd, hkd1, ↓reduceIte, and_true, and_false, reduceCtorEq] <;> omega
    · have hkd1 : ¬ k + 1 ≤ d := by omega
      cases η (firstSolitonStart η h) <;> cases σ <;>
        simp only [hdk, hkd, hkd1, ↓reduceIte, and_true, and_false, reduceCtorEq] <;> omega

/-- Evolution of `seatMult k σ η` across `[a + r - 1, a + 2r - 1]`. -/
theorem seatMult_secondHalf_firstSoliton {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) {k : ℕ} (hk : 1 ≤ k) (σ : SeatPolarity) {d : ℕ}
    (hd : d ≤ firstSolitonSize η h) :
    seatMult k σ η (firstSolitonStart η h + firstSolitonSize η h - 1 + d) =
      seatMult k σ η (firstSolitonStart η h - 1) +
        (if firstSolitonSize η h = k ∧
            σ = (if η (firstSolitonStart η h) then .up else .down) then 1 else 0) +
        (if d = k ∧ σ = (if η (firstSolitonStart η h) then .down else .up) then 1 else 0) := by
  have hant := seatCount_antitone hk (by omega : k ≤ k + 1) σ η (firstSolitonStart η h - 1)
  rw [seatMult_of_pos hk, seatMult_of_pos hk,
    seatCount_secondHalf_firstSoliton h hpos hk σ hd,
    seatCount_secondHalf_firstSoliton h hpos (by omega : 1 ≤ k + 1) σ hd]
  cases η (firstSolitonStart η h) <;> cases σ <;> simp only [↓reduceIte, and_true, and_false,
    reduceCtorEq] <;> split_ifs <;> omega

/-- Splice shift formula for `seatMult k σ` at lifted sites. -/
theorem seatMult_liftSite_spliceOut {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) {k : ℕ} (hk : 1 ≤ k) (σ : SeatPolarity) (z : ℕ) :
    seatMult k σ η (liftSite (firstSolitonStart η h) (2 * firstSolitonSize η h) z) =
      seatMult k σ (spliceOut η (firstSolitonStart η h) (2 * firstSolitonSize η h)) z +
        if firstSolitonStart η h ≤ z ∧ firstSolitonSize η h = k then 1 else 0 := by
  have hant := seatCount_antitone hk (by omega : k ≤ k + 1) σ
    (spliceOut η (firstSolitonStart η h) (2 * firstSolitonSize η h)) z
  rw [seatMult_of_pos hk, seatMult_of_pos hk,
    seatCount_liftSite_spliceOut h hpos hk σ z,
    seatCount_liftSite_spliceOut h hpos (by omega : 1 ≤ k + 1) σ z]
  split_ifs <;> omega

/-- When `firstSolitonSize η h ≠ k`, `min (seatMult k .up η y) (seatMult k .down η y)` is constant
on `[a - 1, a + 2r - 1]`. -/
theorem min_seatMult_on_firstSoliton_of_ne {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) {k y : ℕ} (hk : 1 ≤ k) (hne : firstSolitonSize η h ≠ k)
    (hy1 : firstSolitonStart η h - 1 ≤ y)
    (hy2 : y ≤ firstSolitonStart η h + 2 * firstSolitonSize η h - 1) :
    min (seatMult k .up η y) (seatMult k .down η y) =
      min (seatMult k .up η (firstSolitonStart η h - 1))
        (seatMult k .down η (firstSolitonStart η h - 1)) := by
  have ha1 := firstSolitonStart_one_le h hpos; have hr1 := firstSolitonSize_one_le h hpos
  let a := firstSolitonStart η h; let r := firstSolitonSize η h
  by_cases hy_half : y ≤ a + r - 1
  · obtain ⟨d, rfl⟩ : ∃ d, y = (a - 1) + d := ⟨y - (a - 1), by omega⟩
    have hd : d ≤ r := by omega
    rw [seatMult_firstHalf_firstSoliton h hpos hk .up hd,
      seatMult_firstHalf_firstSoliton h hpos hk .down hd]
    by_cases hdk : d = k
    · have hbal := seatMult_up_eq_down_pred_firstSoliton h hpos hk (by omega)
      subst hdk; cases η a <;> simp [hbal]
    · simp [hdk]
  · obtain ⟨d, rfl⟩ : ∃ d, y = (a + r - 1) + d := ⟨y - (a + r - 1), by omega⟩
    have hd : d ≤ r := by omega
    rw [seatMult_secondHalf_firstSoliton h hpos hk .up hd,
      seatMult_secondHalf_firstSoliton h hpos hk .down hd]
    simp only [hne, false_and, ↓reduceIte, add_zero]
    by_cases hdk : d = k
    · have hbal := seatMult_up_eq_down_pred_firstSoliton h hpos hk (by omega)
      subst hdk; cases η a <;> simp [hbal]
    · simp [hdk]

/-- When `firstSolitonSize η h = k`, `min (seatMult k .up η y) (seatMult k .down η y)` is constant
on `[a - 1, a + 2k - 2]` and jumps by `1` at `a + 2k - 1`. -/
theorem min_seatMult_on_firstSoliton_of_eq {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) {k y : ℕ} (hk : 1 ≤ k) (heq : firstSolitonSize η h = k)
    (hy1 : firstSolitonStart η h - 1 ≤ y)
    (hy2 : y ≤ firstSolitonStart η h + 2 * firstSolitonSize η h - 1) :
    min (seatMult k .up η y) (seatMult k .down η y) =
      min (seatMult k .up η (firstSolitonStart η h - 1))
        (seatMult k .down η (firstSolitonStart η h - 1)) +
        if y = firstSolitonStart η h + 2 * firstSolitonSize η h - 1 then 1 else 0 := by
  have ha1 := firstSolitonStart_one_le h hpos
  have hbal : seatMult k .up η (firstSolitonStart η h - 1) =
      seatMult k .down η (firstSolitonStart η h - 1) :=
    seatMult_up_eq_down_pred_firstSoliton h hpos hk (le_of_eq heq.symm)
  by_cases hy_half : y ≤ firstSolitonStart η h + firstSolitonSize η h - 1
  · obtain ⟨d, rfl⟩ : ∃ d, y = (firstSolitonStart η h - 1) + d :=
      ⟨y - (firstSolitonStart η h - 1), by omega⟩
    have hd : d ≤ firstSolitonSize η h := by omega
    have hne_end : (firstSolitonStart η h - 1) + d ≠
        firstSolitonStart η h + 2 * firstSolitonSize η h - 1 := by omega
    rw [seatMult_firstHalf_firstSoliton h hpos hk .up hd,
      seatMult_firstHalf_firstSoliton h hpos hk .down hd]
    simp only [hne_end, ↓reduceIte, add_zero]
    by_cases hdk : d = k <;> cases η (firstSolitonStart η h) <;>
      simp only [hdk, ↓reduceIte, Bool.false_eq_true, reduceCtorEq, and_false, and_true,
        add_zero] <;> omega
  · obtain ⟨d, rfl⟩ : ∃ d, y = (firstSolitonStart η h + firstSolitonSize η h - 1) + d :=
      ⟨y - (firstSolitonStart η h + firstSolitonSize η h - 1), by omega⟩
    have hd : d ≤ firstSolitonSize η h := by omega
    rw [seatMult_secondHalf_firstSoliton h hpos hk .up hd,
      seatMult_secondHalf_firstSoliton h hpos hk .down hd]
    have hend_iff : (firstSolitonStart η h + firstSolitonSize η h - 1) + d =
        firstSolitonStart η h + 2 * firstSolitonSize η h - 1 ↔ d = k := by omega
    simp only [hend_iff]; simp only [heq, true_and]
    by_cases hdk : d = k <;> cases η (firstSolitonStart η h) <;>
      simp only [hdk, ↓reduceIte, Bool.false_eq_true, reduceCtorEq, and_false, and_true,
        add_zero] <;> omega

/-- Exact prefix $k$-soliton count for arbitrary cutoff `x : ℕ`: the number of $k$-solitons in
`tsSolitons η h` inside `[1, x]` equals `min (seatMult k .up η x) (seatMult k .down η x)`. -/
theorem count_tsSolitons_le_eq_min_seatMult {η : BBSConfig} (h : η.HasFiniteBalls) {k : ℕ}
    (hk : 1 ≤ k) (x : ℕ) :
    ((tsSolitons η h).filter (fun γ ↦ decide (γ.size = k ∧ ∀ z ∈ γ.sites, z ≤ x))).length =
      min (seatMult k .up η x) (seatMult k .down η x) :=
  tsSolitons_induction (P := fun η₀ h₀ ↦ ∀ x : ℕ,
      ((tsSolitons η₀ h₀).filter (fun γ ↦ decide (γ.size = k ∧ ∀ z ∈ γ.sites, z ≤ x))).length =
        min (seatMult k .up η₀ x) (seatMult k .down η₀ x))
    (fun η₀ h₀ hz x ↦ by
      rw [tsSolitons_of_totalBalls_eq_zero h₀ hz, List.filter_nil, List.length_nil]
      have hall := (totalBalls_eq_zero_iff_forall_false h₀).mp hz
      have hsc : ∀ m, 1 ≤ m → seatCount m .up η₀ x = 0 := fun m _ ↦ by
        rw [seatCount_def]; refine Finset.sum_eq_zero fun y hy ↦ ?_
        cases hs : isSeat m .up η₀ y with
        | false => rfl
        | true =>
          exact absurd ((hall y (Finset.mem_Icc.mp hy).1).symm.trans (eta_eq_true_of_isSeat_up hs))
            Bool.false_ne_true
      rw [seatMult_of_pos hk .up, hsc k hk, hsc (k + 1) (by omega)]; simp)
    (fun η₀ h₀ hpos ih x ↦ by
      rw [tsSolitons_of_totalBalls_pos h₀ hpos, List.filter_cons, List.filter_map]
      have ha1 := firstSolitonStart_one_le h₀ hpos; have hr1 := firstSolitonSize_one_le h₀ hpos
      set a := firstSolitonStart η₀ h₀; set r := firstSolitonSize η₀ h₀
      have hhead_iff : ((Soliton.ofIcc a r ha1 hr1).size = k ∧
          ∀ z ∈ (Soliton.ofIcc a r ha1 hr1).sites, z ≤ x) ↔ r = k ∧ a + 2 * r - 1 ≤ x := by
        rw [Soliton.ofIcc_size, Soliton.ofIcc_sites]
        refine ⟨fun ⟨hsz, hall⟩ ↦
            ⟨hsz, hall (a + 2 * r - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)⟩,
          fun ⟨hsz, hle⟩ ↦ ⟨hsz, fun z hz ↦ le_trans (Finset.mem_Icc.mp hz).2 hle⟩⟩
      have hmult : ∀ σ z, seatMult k σ η₀ (liftSite a (2 * r) z) =
          seatMult k σ (spliceOut η₀ a (2 * r)) z + if a ≤ z ∧ r = k then 1 else 0 :=
        fun σ z ↦ seatMult_liftSite_spliceOut h₀ hpos hk σ z
      have hpred_eq : ∀ σ, seatMult k σ η₀ (a - 1) =
          seatMult k σ (spliceOut η₀ a (2 * r)) (a - 1) := fun σ ↦ by
        have hl := hmult σ (a - 1); have hnf : ¬ (a ≤ a - 1 ∧ r = k) := by omega
        rw [liftSite_of_lt (by omega : a - 1 < a)] at hl
        simp only [hnf, ↓reduceIte, add_zero] at hl; exact hl
      have hlift_fn : ∀ w, (∀ z' : ℕ, liftSite a (2 * r) z' ≤ x ↔ z' ≤ w) →
          ((fun γ ↦ decide (γ.size = k ∧ ∀ z ∈ γ.sites, z ≤ x)) ∘ Soliton.lift a (2 * r)) =
            fun γ' ↦ decide (γ'.size = k ∧ ∀ z' ∈ γ'.sites, z' ≤ w) := fun w hw ↦ by
        funext γ'; simp only [Function.comp_apply, Soliton.lift_size]
        congr 1; exact propext (and_congr_right fun _ ↦
          ⟨fun hall z' hz' ↦ (hw z').mp (hall _ (Soliton.mem_lift_sites.mpr ⟨z', hz', rfl⟩)),
            fun hall z hz ↦ by
              obtain ⟨z', hz', rfl⟩ := Soliton.mem_lift_sites.mp hz
              exact (hw z').mpr (hall z' hz')⟩)
      by_cases hxa : x < a
      · have hhead_f := decide_eq_false (show ¬ ((Soliton.ofIcc a r ha1 hr1).size = k ∧
          ∀ z ∈ (Soliton.ofIcc a r ha1 hr1).sites, z ≤ x) by rw [hhead_iff]; omega)
        have hfn := hlift_fn x fun z' ↦ by rw [liftSite_def]; split_ifs <;> omega
        have hmu := hmult .up x; have hmd := hmult .down x
        have hnf : ¬ (a ≤ x ∧ r = k) := by omega
        rw [liftSite_of_lt hxa] at hmu hmd; simp only [hnf, ↓reduceIte, add_zero] at hmu hmd
        rw [hhead_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.length_map, hfn, ih x, hmu, hmd]
      · by_cases hx_hi : x ≤ a + 2 * r - 1
        · have hfn := hlift_fn (a - 1) fun z' ↦ by rw [liftSite_def]; split_ifs <;> omega
          by_cases hrk : r = k
          · have hmin : min (seatMult k .up η₀ x) (seatMult k .down η₀ x) =
                min (seatMult k .up η₀ (a - 1)) (seatMult k .down η₀ (a - 1)) +
                  if x = a + 2 * r - 1 then 1 else 0 :=
              min_seatMult_on_firstSoliton_of_eq h₀ hpos hk hrk (by omega) hx_hi
            rw [hpred_eq .up, hpred_eq .down] at hmin
            by_cases hend : x = a + 2 * r - 1
            · have hhead_t := decide_eq_true (hhead_iff.mpr ⟨hrk, by omega⟩)
              rw [hhead_t]; simp only [↓reduceIte, List.length_cons, List.length_map]
              rw [hfn, ih (a - 1), hmin]; simp only [hend, ↓reduceIte]
            · have hhead_f := decide_eq_false (show ¬ ((Soliton.ofIcc a r ha1 hr1).size = k ∧
                ∀ z ∈ (Soliton.ofIcc a r ha1 hr1).sites, z ≤ x) by rw [hhead_iff]; omega)
              rw [hhead_f]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]
              rw [hfn, ih (a - 1), hmin]; simp only [hend, ↓reduceIte, add_zero]
          · have hhead_f := decide_eq_false (show ¬ ((Soliton.ofIcc a r ha1 hr1).size = k ∧
              ∀ z ∈ (Soliton.ofIcc a r ha1 hr1).sites, z ≤ x) by rw [hhead_iff]; omega)
            have hmin : min (seatMult k .up η₀ x) (seatMult k .down η₀ x) =
                min (seatMult k .up η₀ (a - 1)) (seatMult k .down η₀ (a - 1)) :=
              min_seatMult_on_firstSoliton_of_ne h₀ hpos hk hrk (by omega) hx_hi
            rw [hhead_f]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]
            rw [hfn, ih (a - 1), hmin, hpred_eq .up, hpred_eq .down]
        · let y := x - 2 * r
          have hy_ge : a ≤ y := by omega
          have hxy : liftSite a (2 * r) y = x := by rw [liftSite_of_ge hy_ge]; omega
          have hfn := hlift_fn y fun z' ↦ by
            rw [← hxy]; exact (strictMono_liftSite a (2 * r)).le_iff_le
          have hmu := hmult .up y; have hmd := hmult .down y; rw [hxy] at hmu hmd
          by_cases hrk : r = k
          · have hhead_t := decide_eq_true (hhead_iff.mpr ⟨hrk, by omega⟩)
            have hc : (a ≤ y ∧ r = k) ↔ True := iff_true_intro ⟨hy_ge, hrk⟩
            simp only [hc, ↓reduceIte] at hmu hmd
            rw [hhead_t]; simp only [↓reduceIte, List.length_cons, List.length_map]
            rw [hfn, ih y, hmu, hmd]; omega
          · have hhead_f := decide_eq_false (show ¬ ((Soliton.ofIcc a r ha1 hr1).size = k ∧
              ∀ z ∈ (Soliton.ofIcc a r ha1 hr1).sites, z ≤ x) by rw [hhead_iff]; omega)
            have hc : (a ≤ y ∧ r = k) ↔ False := iff_false_intro fun ⟨_, h⟩ ↦ hrk h
            simp only [hc, ↓reduceIte, add_zero] at hmu hmd
            rw [hhead_f]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]
            rw [hfn, ih y, hmu, hmd])
    η h x

/-- Characterization of matching-point occurrence up to site `x`. -/
theorem exists_matchingPoint_eq_coe_iff {k x : ℕ} {η : BBSConfig} :
    (∃ j ≥ 1, matchingPoint k j η = (x : ℕ∞)) ↔
      1 ≤ x ∧ min (seatMult k .up η (x - 1)) (seatMult k .down η (x - 1)) <
        min (seatMult k .up η x) (seatMult k .down η x) := by
  cases x with
  | zero =>
    refine ⟨fun ⟨j, hj, ht⟩ ↦ ?_, fun ⟨h1, _⟩ ↦ by omega⟩
    have hle := matchingPoint_le_coe_iff.mp (le_of_eq ht)
    simp only [seatMult_zero_pos] at hle; omega
  | succ y =>
    simp only [Nat.le_add_left, true_and, Nat.add_sub_cancel]
    constructor
    · rintro ⟨j, _, ht⟩
      have hcur := matchingPoint_le_coe_iff.mp (le_of_eq ht)
      have hprev : ¬ matchingPoint k j η ≤ (y : ℕ∞) := by rw [ht, ENat.natCast_le_natCast]; omega
      rw [matchingPoint_le_coe_iff] at hprev; omega
    · intro hlt
      set j := min (seatMult k .up η (y + 1)) (seatMult k .down η (y + 1))
      refine ⟨j, by omega, ?_⟩
      have hle : matchingPoint k j η ≤ ((y + 1 : ℕ) : ℕ∞) :=
        matchingPoint_le_coe_iff.mpr ⟨min_le_left _ _, min_le_right _ _⟩
      obtain ⟨z, hz⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hle (ENat.natCast_lt_top _)).ne
      rw [← hz]; rw [← hz, ENat.natCast_le_natCast] at hle
      have hnot : ¬ z ≤ y := fun hzy ↦ by
        have hy_le : matchingPoint k j η ≤ (y : ℕ∞) := by
          rw [← hz, ENat.natCast_le_natCast]; exact hzy
        have := matchingPoint_le_coe_iff.mp hy_le; omega
      exact congrArg Nat.cast (by omega : z = y + 1)

/-- Site `x` is the rightmost site of a $k$-soliton in `tsSolitons η h` (`1 ≤ k`) if and only if
$x = \tau_k(j)$ (`matchingPoint k j η = (x : ℕ∞)`) for some $j \ge 1$. -/
theorem exists_soliton_max_eq_iff_exists_matchingPoint {η : BBSConfig} (h : η.HasFiniteBalls)
    {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    (∃ γ ∈ tsSolitons η h, γ.size = k ∧ γ.sites.max' γ.sites_nonempty = x) ↔
      ∃ j ≥ 1, matchingPoint k j η = (x : ℕ∞) := by
  classical
  rw [exists_matchingPoint_eq_coe_iff]
  cases x with
  | zero =>
    refine ⟨fun ⟨γ, _, _, hmax⟩ ↦ ?_, fun ⟨h1, _⟩ ↦ by omega⟩
    have := γ.one_le_mem _ (Finset.max'_mem γ.sites γ.sites_nonempty); omega
  | succ y =>
    simp only [Nat.le_add_left, true_and, Nat.add_sub_cancel,
      ← count_tsSolitons_le_eq_min_seatMult h hk]
    let S (w : ℕ) := ((tsSolitons η h).filter
      (fun γ ↦ decide (γ.size = k ∧ ∀ z ∈ γ.sites, z ≤ w))).toFinset
    have hcard : ∀ w, ((tsSolitons η h).filter
        (fun γ ↦ decide (γ.size = k ∧ ∀ z ∈ γ.sites, z ≤ w))).length = (S w).card := fun w ↦
      (List.toFinset_card_of_nodup ((tsSolitons_nodup h).filter _)).symm
    rw [hcard y, hcard (y + 1)]
    have hsub : S y ⊆ S (y + 1) := fun γ hγ ↦ by
      simp only [S, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hγ ⊢
      exact ⟨hγ.1, hγ.2.1, fun z hz ↦ Nat.le_succ_of_le (hγ.2.2 z hz)⟩
    have hcard_lt : (S y).card < (S (y + 1)).card ↔ ∃ γ ∈ S (y + 1), γ ∉ S y :=
      ⟨fun hlt ↦ by
        by_contra hno; push Not at hno
        exact not_le_of_gt hlt (Finset.card_le_card hno),
       fun ⟨γ, h1, h0⟩ ↦ Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ h0 (heq ▸ h1)⟩)⟩
    rw [hcard_lt]
    refine ⟨fun ⟨γ, hγ, hsz, hmax⟩ ↦ ⟨γ, ?_, ?_⟩, fun ⟨γ, hγ1, hγ0⟩ ↦ ?_⟩
    · simp only [S, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨hγ, hsz, fun z hz ↦ hmax ▸ Finset.le_max' _ _ hz⟩
    · simp only [S, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, not_and]
      intro _ _ hall
      have := hall (y + 1) (hmax ▸ Finset.max'_mem _ _); omega
    · simp only [S, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hγ1 hγ0
      obtain ⟨hγ, hsz, hall1⟩ := hγ1
      have hle_max : γ.sites.max' γ.sites_nonempty ≤ y + 1 :=
        hall1 _ (Finset.max'_mem _ _)
      have hnot_le : ¬ γ.sites.max' γ.sites_nonempty ≤ y := fun hle ↦
        hγ0 ⟨hγ, hsz, fun z hz ↦ le_trans (Finset.le_max' _ _ hz) hle⟩
      exact ⟨γ, hγ, hsz, by omega⟩

/-- Prefix $k$-soliton identity at any record site: when `isRecord η x = true` and `k ≥ 1`, the
number of $k$-solitons in $[1, x]$ equals `seatMult k σ η x` for either polarity `σ`. -/
theorem count_tsSolitons_le_eq_seatMult_of_isRecord {η : BBSConfig} (h : η.HasFiniteBalls)
    {k x : ℕ} (hk : 1 ≤ k) (σ : SeatPolarity) (hrec : isRecord η x = true) :
    ((tsSolitons η h).filter (fun γ ↦ decide (γ.size = k ∧ ∀ z ∈ γ.sites, z ≤ x))).length =
      seatMult k σ η x := by
  have hbal : seatMult k .up η x = seatMult k .down η x := by
    rw [seatMult_of_pos hk .up, seatMult_of_pos hk .down,
      seatCount_up_eq_down_of_isRecord k hrec, seatCount_up_eq_down_of_isRecord (k + 1) hrec]
  rw [count_tsSolitons_le_eq_min_seatMult h hk x]
  cases σ <;> simp [hbal]

/-- Global $k$-soliton multiplicity formula: on $\Omega_{<\infty}$ for $k \ge 1$ and
$\sigma \in \{\uparrow, \downarrow\}$, the total number of $k$-solitons equals
`totalSeats k σ η h - totalSeats (k + 1) σ η h`. -/
theorem count_tsSolitons_eq_totalSeats_sub {η : BBSConfig} (h : η.HasFiniteBalls) {k : ℕ}
    (hk : 1 ≤ k) (σ : SeatPolarity) :
    ((tsSolitons η h).filter (fun γ ↦ decide (γ.size = k))).length =
      totalSeats k σ η h - totalSeats (k + 1) σ η h := by
  obtain ⟨X, hX⟩ := BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mp h
  let N := 2 * X + 1
  have hrec_gt : ∀ y, 2 * X < y → isRecord η y = true := fun y hy ↦ by
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ y)
    rw [isRecord_succ, hX (w + 1) (by omega),
      carrierLoad_eq_zero_of_forall_gt_eq_false ⊤ hX (by omega : 2 * X ≤ w)]
    rfl
  have hrecN : isRecord η N = true := hrec_gt N (by omega)
  have hall_le : ∀ γ ∈ tsSolitons η h, ∀ z ∈ γ.sites, z ≤ N := fun γ hγ z hz ↦ by
    by_contra hgt
    have hrec_z : isRecord η z = true := hrec_gt z (by omega)
    exact ((isRecord_eq_true_iff_forall_notMem_tsSolitons h (by omega)).mp hrec_z) γ hγ hz
  have hfilt : (tsSolitons η h).filter (fun γ ↦ decide (γ.size = k)) =
      (tsSolitons η h).filter (fun γ ↦ decide (γ.size = k ∧ ∀ z ∈ γ.sites, z ≤ N)) :=
    List.filter_congr fun γ hγ ↦ by
      simp only [decide_eq_decide, iff_self_and]; intro _; exact hall_le γ hγ
  have htot_eq : ∀ m, totalSeats m σ η h = seatCount m σ η N := fun m ↦ by
    rw [totalSeats_eq_ncard, seatCount_def]
    have hset : {x : ℕ | isSeat m σ η x = true} =
        ↑((Finset.Icc 1 N).filter (fun x ↦ isSeat m σ η x = true)) := by
      ext x; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun hs ↦ ⟨⟨by cases x with | zero => simp at hs | succ _ => omega, ?_⟩, hs⟩,
        fun ⟨_, hs⟩ ↦ hs⟩
      by_contra hgt
      exact Bool.false_ne_true
        ((not_isRecord_of_isSeat hs).symm.trans (hrec_gt x (by omega)))
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by cases isSeat m σ η x <;> simp
  rw [hfilt, count_tsSolitons_le_eq_seatMult_of_isRecord h hk σ hrecN,
    seatMult_of_pos hk, htot_eq k, htot_eq (k + 1)]


/-- Sharpness witness for the record hypothesis in `count_tsSolitons_le_eq_seatMult_of_isRecord`: on
`singleSolitonConfig 2` ($\eta = 11000\dots$), site `x = 2` is not a record (`isRecord = false`),
zero $2$-solitons lie inside `[1, 2]`, yet `seatMult 2 .up (singleSolitonConfig 2) 2 = 1`, whereas
at the record site `x = 5` both quantities agree and equal `1`. -/
theorem prefix_soliton_nonrecord_counterexample :
    isRecord (singleSolitonConfig 2) 2 = false ∧
      ((tsSolitons (singleSolitonConfig 2) (hasFiniteBalls_singleSolitonConfig 2)).filter
        (fun γ ↦ decide (γ.size = 2 ∧ ∀ z ∈ γ.sites, z ≤ 2))).length = 0 ∧
      seatMult 2 .up (singleSolitonConfig 2) 2 = 1 ∧
      isRecord (singleSolitonConfig 2) 5 = true ∧
      ((tsSolitons (singleSolitonConfig 2) (hasFiniteBalls_singleSolitonConfig 2)).filter
        (fun γ ↦ decide (γ.size = 2 ∧ ∀ z ∈ γ.sites, z ≤ 5))).length = 1 ∧
      seatMult 2 .up (singleSolitonConfig 2) 5 = 1 := by
  let h2 := hasFiniteBalls_singleSolitonConfig 2
  have hrec2 : isRecord (singleSolitonConfig 2) 2 = false := by decide
  have hrec5 : isRecord (singleSolitonConfig 2) 5 = true := by decide
  have hm2_up : seatMult 2 .up (singleSolitonConfig 2) 2 = 1 := by decide
  have hm2_dn : seatMult 2 .down (singleSolitonConfig 2) 2 = 0 := by decide
  have hm5_up : seatMult 2 .up (singleSolitonConfig 2) 5 = 1 := by decide
  have hlen2 : ((tsSolitons (singleSolitonConfig 2) h2).filter
      (fun γ ↦ decide (γ.size = 2 ∧ ∀ z ∈ γ.sites, z ≤ 2))).length = 0 := by
    rw [count_tsSolitons_le_eq_min_seatMult h2 (by omega) 2, hm2_up, hm2_dn]; rfl
  have hlen5 : ((tsSolitons (singleSolitonConfig 2) h2).filter
      (fun γ ↦ decide (γ.size = 2 ∧ ∀ z ∈ γ.sites, z ≤ 5))).length = 1 := by
    rw [count_tsSolitons_le_eq_seatMult_of_isRecord h2 (by omega) .up hrec5, hm5_up]
  exact ⟨hrec2, hlen2, hm2_up, hrec5, hlen5, hm5_up⟩

/-- Non-vacuity witnesses on `singleSolitonConfig 2` for infinite-capacity slot linearization,
`matchingPoint` vs soliton right endpoints, and $k$-slot characterization at `x = 2`. -/
theorem slotEquivalence_singleSoliton_witnesses :
    slotDecomp 2 (bbsStep ⊤ (singleSolitonConfig 2))
        ((hasFiniteBalls_singleSolitonConfig 2).bbsStep ⊤) 0 = 0 ∧
      slotDecomp 2 (bbsStep ⊤ (singleSolitonConfig 2))
        ((hasFiniteBalls_singleSolitonConfig 2).bbsStep ⊤) 2 = 1 ∧
      (∃ γ ∈ tsSolitons (singleSolitonConfig 2) (hasFiniteBalls_singleSolitonConfig 2),
        γ.size = 2 ∧ γ.sites.max' γ.sites_nonempty = 4) ∧
      ¬ (∃ γ ∈ tsSolitons (singleSolitonConfig 2) (hasFiniteBalls_singleSolitonConfig 2),
        γ.size = 2 ∧ γ.sites.max' γ.sites_nonempty = 2) ∧
      isSlot 1 (singleSolitonConfig 2) (hasFiniteBalls_singleSolitonConfig 2) 2 ∧
      ¬ isSlot 2 (singleSolitonConfig 2) (hasFiniteBalls_singleSolitonConfig 2) 2 := by
  let h2 := hasFiniteBalls_singleSolitonConfig 2
  have hsd0 := slot_empty_vs_singleSoliton_witnesses.2.2.2.2.2
  have hlin0 : slotDecomp 2 (bbsStep ⊤ (singleSolitonConfig 2)) (h2.bbsStep ⊤) 0 = 0 := by
    rw [slotDecomp_bbsStep_top h2 (by omega) 0]; simp
  have hlin2 : slotDecomp 2 (bbsStep ⊤ (singleSolitonConfig 2)) (h2.bbsStep ⊤) 2 = 1 := by
    rw [slotDecomp_bbsStep_top h2 (by omega) 2]; simpa using hsd0
  have hmax4 : ∃ γ ∈ tsSolitons (singleSolitonConfig 2) h2,
      γ.size = 2 ∧ γ.sites.max' γ.sites_nonempty = 4 := by
    rw [exists_soliton_max_eq_iff_exists_matchingPoint h2 (by omega) 4,
      exists_matchingPoint_eq_coe_iff]; decide
  have hmax2 : ¬ (∃ γ ∈ tsSolitons (singleSolitonConfig 2) h2,
      γ.size = 2 ∧ γ.sites.max' γ.sites_nonempty = 2) := by
    rw [exists_soliton_max_eq_iff_exists_matchingPoint h2 (by omega) 2,
      exists_matchingPoint_eq_coe_iff]; decide
  have hsl1 : isSlot 1 (singleSolitonConfig 2) h2 2 := by
    rw [isSlot_iff_carrierLoad_eq h2 1 (by omega)]; left; refine ⟨by decide, fun l hl ↦ ?_⟩
    obtain rfl : l = 1 := by rw [Finset.mem_Icc] at hl; omega
    decide
  have hsl2 : ¬ isSlot 2 (singleSolitonConfig 2) h2 2 := by
    rw [isSlot_iff_carrierLoad_eq h2 2 (by omega)]
    rintro (⟨_, hall⟩ | ⟨hη, _⟩)
    · exact absurd (hall 2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) (by decide)
    · revert hη; decide
  exact ⟨hlin0, hlin2, hmax4, hmax2, hsl1, hsl2⟩

end Papers.arxiv_2301_00132

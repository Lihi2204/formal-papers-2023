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

public import Mathlib.Algebra.Order.Field.Rat
public import Papers.arxiv_2301_00132.SeatLinearization
public import Papers.arxiv_2301_00132.SlotConfig

import Mathlib.Tactic.Ring

/-!
# Soliton Laminarity and Lemma 5.1

Proves soliton laminarity between consecutive $k$-slots, expresses sums of `slotDecomp` via
soliton counts, and establishes the parenthesized rational and integer identities of Lemma 5.1.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 1. Soliton Laminarity and Lemma 5.1 -/

/-- Master splice slot bound: if `1 < a := firstSolitonStart η h` and `slotVal η' h' (a - 1) < k`,
then `firstSolitonSize η h < k`. -/
theorem firstSolitonSize_lt_of_slotVal_pred_lt {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) {k : ℕ} (ha : 1 < firstSolitonStart η h)
    (hslot : slotVal (spliceOut η (firstSolitonStart η h) (2 * firstSolitonSize η h))
      (h.spliceOut (firstSolitonStart η h) (2 * firstSolitonSize η h))
      (firstSolitonStart η h - 1) < (k : ℕ∞)) :
    firstSolitonSize η h < k := by
  set a := firstSolitonStart η h; set r := firstSolitonSize η h
  set η' := spliceOut η a (2 * r); let h' := h.spliceOut a (2 * r)
  have hk1 : 1 ≤ k := by
    by_contra hk0; rw [show k = 0 by omega, ENat.natCast_zero] at hslot; exact not_lt_bot hslot
  have hpred_pos : 1 ≤ a - 1 := by omega
  have hrec_f : isRecord η' (a - 1) = false := by
    by_contra hne
    have ht := (isRecord_iff_slotVal_eq_top h' hpred_pos).mp (Bool.eq_true_of_not_eq_false hne)
    change slotVal η' h' (a - 1) = ⊤ at ht; rw [ht] at hslot; exact not_top_lt hslot
  rcases existsUnique_isSeat_or_isRecord η' hpred_pos with ⟨hrec_t, _⟩ | ⟨_, ⟨l, σ⟩, hseat, _⟩
  · exact absurd (hrec_f.symm.trans hrec_t) Bool.false_ne_true
  · dsimp only at hseat
    have hl1 : 1 ≤ l := by
      cases σ <;>
        [exact (isSeat_up_eq_true_iff.mp hseat).1; exact (isSeat_down_eq_true_iff.mp hseat).1]
    have hslot_eq : slotVal η' h' (a - 1) = ((l - 1 : ℕ) : ℕ∞) :=
      (isSeat_or_iff_slotVal_eq h' hl1 hpred_pos).mp
        (by cases σ <;> [exact Or.inl hseat; exact Or.inr hseat])
    have hlk : l ≤ k := by rw [hslot_eq, ENat.natCast_lt_natCast] at hslot; omega
    cases hηa : η a with
    | true =>
      rcases left_zero_run_of_firstSoliton_true h hpos hηa with hall0 | ⟨c, hc1, hcr, hc0⟩
      · exfalso
        have hW0 : carrierLoad ⊤ η' (a - 2) = 0 := by
          by_cases ha2 : a = 2
          · simp [ha2]
          · rw [← carrierLoad_coe_eq_top_of_le (l := a - 2) η' le_rfl]
            simpa using carrierLoad_coe_run_false (a - 2) η' (s := 1) le_rfl (a - 2) fun z hz ↦ by
              change spliceOut η a (2 * r) z = false
              rw [spliceOut_of_lt (Finset.mem_Icc.mp hz).1
                (by have := (Finset.mem_Icc.mp hz).2; omega)]
              exact hall0 z (Finset.mem_Icc.mp hz).1 (by have := (Finset.mem_Icc.mp hz).2; omega)
        have hrec_t : isRecord η' (a - 1) = true := by
          have hη'0 : η' (a - 1) = false := by
            change spliceOut η a (2 * r) (a - 1) = false
            rw [spliceOut_of_lt hpred_pos (by omega)]; exact hall0 (a - 1) hpred_pos (by omega)
          rw [show a - 1 = (a - 2) + 1 by omega, isRecord_succ,
            show (a - 2) + 1 = a - 1 by omega, hη'0, hW0]; rfl
        exact Bool.false_ne_true (hrec_f.symm.trans hrec_t)
      · change c + r < a at hcr
        have hη'0 : η' (a - 1) = false := by
          change spliceOut η a (2 * r) (a - 1) = false
          rw [spliceOut_of_lt hpred_pos (by omega)]
          exact hc0 (a - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        cases σ with
        | up => exact absurd (hη'0.symm.trans (eta_eq_true_of_isSeat_up hseat)) Bool.false_ne_true
        | down =>
          have hprev1 := (isSeat_down_eq_true_iff.mp hseat).2.2.1
          rw [show a - 1 - 1 = a - 2 by omega] at hprev1
          have hWpos : 1 ≤ carrierLoad (k : ℕ∞) η' (a - 2) := by
            rw [carrierLoad_coe_eq_sum_seatLoad]
            have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (seatLoad j η' (a - 2)))
              (Finset.mem_Icc.mpr ⟨hl1, hlk⟩); omega
          have hrun := carrierLoad_coe_run_false k η' hc1 (a - 1 - c) fun z hz ↦ by
            change spliceOut η a (2 * r) z = false
            rw [spliceOut_of_lt (by have := (Finset.mem_Icc.mp hz).1; omega)
              (by have := (Finset.mem_Icc.mp hz).2; omega)]
            exact hc0 z (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hz).1,
              by have := (Finset.mem_Icc.mp hz).2; omega⟩)
          rw [show c - 1 + (a - 1 - c) = a - 2 by omega] at hrun
          have := carrierLoad_coe_le k η' (c - 1); omega
    | false =>
      obtain ⟨_, c, hc1, hcr, hc1_run⟩ := left_one_run_of_firstSoliton_false h hpos hηa
      change c + r < a at hcr
      have hη'1 : η' (a - 1) = true := by
        change spliceOut η a (2 * r) (a - 1) = true
        rw [spliceOut_of_lt hpred_pos (by omega)]
        exact hc1_run (a - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      cases σ with
      | down =>
        exact absurd ((eta_eq_false_of_isSeat_down hseat).symm.trans hη'1) Bool.false_ne_true
      | up =>
        have hprev0 := (isSeat_up_eq_true_iff.mp hseat).2.2.1
        rw [show a - 1 - 1 = a - 2 by omega] at hprev0
        have hWlt : carrierLoad (k : ℕ∞) η' (a - 2) < k := by
          rw [carrierLoad_coe_eq_sum_seatLoad]
          calc ∑ j ∈ Finset.Icc 1 k, seatLoad j η' (a - 2)
              < ∑ _j ∈ Finset.Icc 1 k, 1 :=
                Finset.sum_lt_sum (fun j _ ↦ seatLoad_le_one j η' _)
                  ⟨l, Finset.mem_Icc.mpr ⟨hl1, hlk⟩, by omega⟩
            _ = k := by simp
        have hrun := carrierLoad_coe_run_true k η' hc1 (a - 1 - c) fun z hz ↦ by
          change spliceOut η a (2 * r) z = true
          rw [spliceOut_of_lt (by have := (Finset.mem_Icc.mp hz).1; omega)
            (by have := (Finset.mem_Icc.mp hz).2; omega)]
          exact hc1_run z (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hz).1,
            by have := (Finset.mem_Icc.mp hz).2; omega⟩)
        rw [show c - 1 + (a - 1 - c) = a - 2 by omega] at hrun; omega

private lemma min'_lift_eq (γ : Soliton) (a len : ℕ) :
    (γ.lift a len).sites.min' (γ.lift a len).sites_nonempty =
      liftSite a len (γ.sites.min' γ.sites_nonempty) := le_antisymm
  (Finset.min'_le _ _ (Soliton.mem_lift_sites.mpr ⟨_, Finset.min'_mem _ _, rfl⟩))
  (Finset.le_min' _ _ _ fun _ hz ↦ by
    obtain ⟨_, hy, rfl⟩ := Soliton.mem_lift_sites.mp hz
    exact (strictMono_liftSite a len).monotone (Finset.min'_le _ _ hy))

private lemma max'_lift_eq (γ : Soliton) (a len : ℕ) :
    (γ.lift a len).sites.max' (γ.lift a len).sites_nonempty =
      liftSite a len (γ.sites.max' γ.sites_nonempty) := le_antisymm
  (Finset.max'_le _ _ _ fun _ hz ↦ by
    obtain ⟨_, hy, rfl⟩ := Soliton.mem_lift_sites.mp hz
    exact (strictMono_liftSite a len).monotone (Finset.le_max' _ _ hy))
  (Finset.le_max' _ _ (Soliton.mem_lift_sites.mpr ⟨_, Finset.max'_mem _ _, rfl⟩))

/-- Internal slot bound for a $k$-soliton: for every `γ ∈ tsSolitons η h`, every site in
`[min γ, max γ]` has `slotVal η h x < γ.size`. -/
theorem slotVal_lt_of_mem_Icc_soliton {η : BBSConfig} (h : η.HasFiniteBalls) {γ : Soliton}
    (hγ : γ ∈ tsSolitons η h) {x : ℕ}
    (hx : x ∈ Finset.Icc (γ.sites.min' γ.sites_nonempty) (γ.sites.max' γ.sites_nonempty)) :
    slotVal η h x < (γ.size : ℕ∞) :=
  tsSolitons_induction (P := fun η₀ h₀ ↦ ∀ {γ : Soliton}, γ ∈ tsSolitons η₀ h₀ → ∀ {x : ℕ},
      x ∈ Finset.Icc (γ.sites.min' γ.sites_nonempty) (γ.sites.max' γ.sites_nonempty) →
        slotVal η₀ h₀ x < (γ.size : ℕ∞))
    (fun η₀ h₀ hz γ hγ ↦ by rw [tsSolitons_of_totalBalls_eq_zero h₀ hz] at hγ; simp at hγ)
    (fun η₀ h₀ hpos ih γ hγ x hx ↦ by
      rw [tsSolitons_of_totalBalls_pos h₀ hpos] at hγ
      let a := firstSolitonStart η₀ h₀; let r := firstSolitonSize η₀ h₀
      have ha1 := firstSolitonStart_one_le h₀ hpos; have hr1 := firstSolitonSize_one_le h₀ hpos
      have hγ₀ : Soliton.ofIcc a r ha1 hr1 ∈ tsSolitons η₀ h₀ := by
        rw [tsSolitons_of_totalBalls_pos h₀ hpos]; exact List.mem_cons_self
      rcases List.mem_cons.mp hγ with rfl | hγ_map
      · have hle1 : a ≤ (Soliton.ofIcc a r ha1 hr1).sites.min'
            (Soliton.ofIcc a r ha1 hr1).sites_nonempty :=
          Finset.le_min' _ _ _ fun z hz ↦ (Finset.mem_Icc.mp hz).1
        have hle2 : (Soliton.ofIcc a r ha1 hr1).sites.max'
            (Soliton.ofIcc a r ha1 hr1).sites_nonempty ≤ a + 2 * r - 1 :=
          Finset.max'_le _ _ _ fun z hz ↦ (Finset.mem_Icc.mp hz).2
        exact slotVal_lt_size_of_mem_tsSolitons hγ₀ (Finset.mem_Icc.mpr
          ⟨le_trans hle1 (Finset.mem_Icc.mp hx).1, le_trans (Finset.mem_Icc.mp hx).2 hle2⟩)
      · obtain ⟨γ', hγ', rfl⟩ := List.mem_map.mp hγ_map
        let u' := γ'.sites.min' γ'.sites_nonempty; let v' := γ'.sites.max' γ'.sites_nonempty
        rw [min'_lift_eq, max'_lift_eq, Finset.mem_Icc] at hx
        by_cases hx_in : x ∈ Finset.Icc a (a + 2 * r - 1)
        · have hu'_lt : u' < a := by
            by_contra hge
            have h1l := hx.1; have h2l := liftSite_of_ge (len := 2 * r) (not_lt.mp hge)
            rw [h2l] at h1l; have := (Finset.mem_Icc.mp hx_in).2; omega
          have hv'_ge : a ≤ v' := by
            by_contra hlt
            have h1l := hx.2; have h2l := liftSite_of_lt (len := 2 * r) (not_le.mp hlt)
            rw [h2l] at h1l; have := (Finset.mem_Icc.mp hx_in).1; omega
          have hu'1 := γ'.one_le_mem u' (Finset.min'_mem _ _)
          have hlt_r := firstSolitonSize_lt_of_slotVal_pred_lt h₀ hpos (by omega)
            (ih hγ' (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          have hsl := slotVal_lt_size_of_mem_tsSolitons hγ₀
            (by rw [Soliton.ofIcc_sites]; exact hx_in)
          rw [Soliton.ofIcc_size] at hsl; rw [Soliton.lift_size]
          exact lt_trans hsl (ENat.natCast_lt_natCast.mpr hlt_r)
        · have hu1 := one_le_liftSite (a := a) (len := 2 * r)
            (γ'.one_le_mem u' (Finset.min'_mem _ _))
          obtain ⟨y, hy1, rfl⟩ := exists_liftSite_eq_of_notMem_Icc ha1 (le_trans hu1 hx.1) hx_in
          rw [← slotVal_spliceOut_eq h₀ hpos hy1, Soliton.lift_size]
          exact ih hγ' (Finset.mem_Icc.mpr
            ⟨(strictMono_liftSite a (2 * r)).le_iff_le.mp hx.1,
              (strictMono_liftSite a (2 * r)).le_iff_le.mp hx.2⟩))
    η h hγ hx

/-- Every $k$-soliton `γ ∈ tsSolitons η h` lies inside a single $k$-slot interval: `slotCount` at
level `γ.size` is constant on `[min γ - 1, max γ]`. -/
theorem slotCount_eq_on_soliton {η : BBSConfig} (h : η.HasFiniteBalls) {γ : Soliton}
    (hγ : γ ∈ tsSolitons η h) {x : ℕ}
    (hx1 : γ.sites.min' γ.sites_nonempty - 1 ≤ x) (hx2 : x ≤ γ.sites.max' γ.sites_nonempty) :
    slotCount γ.size η h x = slotCount γ.size η h (γ.sites.min' γ.sites_nonempty - 1) := by
  let u := γ.sites.min' γ.sites_nonempty
  obtain ⟨d, rfl⟩ : ∃ d, x = (u - 1) + d := ⟨x - (u - 1), by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    have hu1 := γ.one_le_mem u (Finset.min'_mem _ _)
    have hlt := slotVal_lt_of_mem_Icc_soliton h hγ (x := (u - 1 + d) + 1)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show u - 1 + (d + 1) = (u - 1 + d) + 1 by omega, slotCount_succ,
      ih (by omega) (by omega)]
    simp [not_le_of_gt hlt]

/-- Every soliton `γ ∈ tsSolitons η h` belongs to a unique `γ.size`-slot interval
`[slotPos γ.size i, slotPos γ.size (i + 1))`. -/
theorem existsUnique_slot_of_mem_tsSolitons {η : BBSConfig} (h : η.HasFiniteBalls) {γ : Soliton}
    (hγ : γ ∈ tsSolitons η h) :
    ∃! i : ℕ, ∀ z ∈ γ.sites, slotPos γ.size i η h ≤ z ∧ z < slotPos γ.size (i + 1) η h := by
  let i₀ := slotCount γ.size η h (γ.sites.min' γ.sites_nonempty - 1)
  refine ⟨i₀, fun z hz ↦ ?_, fun i hi ↦ ?_⟩
  · rw [← slotCount_eq_iff_slotPos h]
    exact slotCount_eq_on_soliton h hγ (by have := Finset.min'_le _ _ hz; omega)
      (Finset.le_max' _ _ hz)
  · obtain ⟨z₀, hz₀⟩ := γ.sites_nonempty
    have h1 := (slotCount_eq_iff_slotPos (k := γ.size) (i := i) h).mpr (hi z₀ hz₀)
    have h2 := slotCount_eq_on_soliton h hγ (by have := Finset.min'_le _ _ hz₀; omega)
      (Finset.le_max' _ _ hz₀)
    omega

/-- Laminarity between consecutive coordinates of a larger soliton `γ` (`k < γ.size`). -/
theorem slotVal_lt_between_soliton_coords {η : BBSConfig} (h : η.HasFiniteBalls) {γ : Soliton}
    (hγ : γ ∈ tsSolitons η h) {k idx : ℕ} (hk1 : 1 ≤ k) (hkm : k < γ.size)
    (hidx_case : idx = k - 1 ∨ idx = γ.size + k - 1)
    (hidx1 : idx + 1 < γ.coords.length) {x : ℕ}
    (hux : γ.coords[idx] < x) (hxv : x < γ.coords[idx + 1]) :
    slotVal η h x < (k : ℕ∞) :=
  tsSolitons_induction (P := fun η₀ h₀ ↦
      ∀ {γ : Soliton}, γ ∈ tsSolitons η₀ h₀ → ∀ {idx : ℕ}, k < γ.size →
        (idx = k - 1 ∨ idx = γ.size + k - 1) → ∀ (hidx1 : idx + 1 < γ.coords.length) {x : ℕ},
          γ.coords[idx] < x → x < γ.coords[idx + 1] → slotVal η₀ h₀ x < (k : ℕ∞))
    (fun η₀ h₀ hz γ hγ ↦ by rw [tsSolitons_of_totalBalls_eq_zero h₀ hz] at hγ; simp at hγ)
    (fun η₀ h₀ hpos ih γ hγ idx hkm hidx_case hidx1 x hux hxv ↦ by
      rw [tsSolitons_of_totalBalls_pos h₀ hpos] at hγ
      let a := firstSolitonStart η₀ h₀; let r := firstSolitonSize η₀ h₀
      have ha1 := firstSolitonStart_one_le h₀ hpos; have hr1 := firstSolitonSize_one_le h₀ hpos
      have hγ₀ : Soliton.ofIcc a r ha1 hr1 ∈ tsSolitons η₀ h₀ := by
        rw [tsSolitons_of_totalBalls_pos h₀ hpos]; exact List.mem_cons_self
      rcases List.mem_cons.mp hγ with rfl | hγ_map
      · simp only [Soliton.coords_ofIcc, List.getElem_range'] at hux hxv; omega
      · obtain ⟨γ', hγ', rfl⟩ := List.mem_map.mp hγ_map
        rw [Soliton.lift_size] at hkm hidx_case
        have hidx1' : idx + 1 < γ'.coords.length := by
          rw [γ'.length_coords]; rw [Soliton.length_coords, Soliton.lift_size] at hidx1; exact hidx1
        have hidx' : idx < γ'.coords.length := by omega
        simp only [Soliton.coords_lift, List.getElem_map] at hux hxv
        by_cases hx_in : x ∈ Finset.Icc a (a + 2 * r - 1)
        · have hu'_lt : γ'.coords[idx] < a := by
            by_contra hge
            have h2l := liftSite_of_ge (len := 2 * r) (not_lt.mp hge); rw [h2l] at hux
            have := (Finset.mem_Icc.mp hx_in).2; omega
          have hv'_ge : a ≤ γ'.coords[idx + 1] := by
            by_contra hlt
            have h2l := liftSite_of_lt (len := 2 * r) (not_le.mp hlt); rw [h2l] at hxv
            have := (Finset.mem_Icc.mp hx_in).1; omega
          have hu'1 := γ'.one_le_mem _ (Soliton.mem_coords.mp (List.getElem_mem hidx'))
          have hslot_pred : slotVal (spliceOut η₀ a (2 * r)) (h₀.spliceOut a (2 * r)) (a - 1) <
              (k : ℕ∞) := by
            by_cases hpeq : a - 1 = γ'.coords[idx]
            · rw [hpeq, slotVal_coords_getElem hγ' hidx', ENat.natCast_lt_natCast]
              rcases hidx_case with rfl | rfl
              · rw [Nat.mod_eq_of_lt (by omega)]; omega
              · rw [show γ'.size + k - 1 = γ'.size + (k - 1) by omega, Nat.add_mod_left,
                  Nat.mod_eq_of_lt (by omega)]; omega
            · exact ih hγ' hkm hidx_case hidx1' (by omega) (by omega)
          have hlt_r := firstSolitonSize_lt_of_slotVal_pred_lt h₀ hpos (by omega) hslot_pred
          have hsl := slotVal_lt_size_of_mem_tsSolitons hγ₀
            (by rw [Soliton.ofIcc_sites]; exact hx_in)
          rw [Soliton.ofIcc_size] at hsl; exact lt_trans hsl (ENat.natCast_lt_natCast.mpr hlt_r)
        · have hu1 := one_le_liftSite (a := a) (len := 2 * r)
            (γ'.one_le_mem _ (Soliton.mem_coords.mp (List.getElem_mem hidx')))
          obtain ⟨y, hy1, rfl⟩ := exists_liftSite_eq_of_notMem_Icc ha1 (by omega) hx_in
          rw [← slotVal_spliceOut_eq h₀ hpos hy1]
          exact ih hγ' hkm hidx_case hidx1'
            ((strictMono_liftSite a (2 * r)).lt_iff_lt.mp hux)
            ((strictMono_liftSite a (2 * r)).lt_iff_lt.mp hxv))
    η h hγ hkm hidx_case hidx1 hux hxv

/-- Sum of `slotDecomp k η h i` over `0 ≤ i < I` equals the total number of $k$-solitons whenever
all $k$-solitons sit strictly left of `slotPos k I η h`. -/
theorem sum_slotDecomp_eq_count_solitons (k : ℕ) {η : BBSConfig} (h : η.HasFiniteBalls) {I : ℕ}
    (hI : ∀ γ ∈ tsSolitons η h, γ.size = k → ∀ z ∈ γ.sites, z < slotPos k I η h) :
    ∑ i ∈ Finset.range I, slotDecomp k η h i =
      ((tsSolitons η h).filter (fun γ ↦ decide (γ.size = k))).length := by
  classical
  let allK := ((tsSolitons η h).filter (fun γ ↦ decide (γ.size = k))).toFinset
  let part (i : ℕ) := ((tsSolitons η h).filter (fun γ ↦
    decide (γ.size = k ∧ ∀ z ∈ γ.sites, slotPos k i η h ≤ z ∧ z < slotPos k (i + 1) η h))).toFinset
  rw [← List.toFinset_card_of_nodup ((tsSolitons_nodup h).filter _)]
  calc ∑ i ∈ Finset.range I, slotDecomp k η h i
      = ∑ i ∈ Finset.range I, (part i).card :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [slotDecomp_def, List.toFinset_card_of_nodup ((tsSolitons_nodup h).filter _)]
    _ = ((Finset.range I).biUnion part).card := by
        refine (Finset.card_biUnion
          fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun γ hγi hγj ↦ ?_).symm
        simp only [part, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hγi hγj
        obtain ⟨_, _, huniq⟩ := existsUnique_slot_of_mem_tsSolitons h hγi.1
        exact hij ((huniq i (hγi.2.1.symm ▸ hγi.2.2)).trans
          (huniq j (hγj.2.1.symm ▸ hγj.2.2)).symm)
    _ = allK.card := by
        congr 1; ext γ
        simp only [Finset.mem_biUnion, Finset.mem_range, part, allK, List.mem_toFinset,
          List.mem_filter, decide_eq_true_eq]
        refine ⟨fun ⟨_, _, hγ, hsz, _⟩ ↦ ⟨hγ, hsz⟩, fun ⟨hγ, hsz⟩ ↦ ?_⟩
        obtain ⟨i, hi_spec, _⟩ := existsUnique_slot_of_mem_tsSolitons h hγ; rw [hsz] at hi_spec
        obtain ⟨z₀, hz₀⟩ := γ.sites_nonempty; have := hI γ hγ hsz z₀ hz₀
        refine ⟨i, ?_, hγ, hsz, hi_spec⟩; by_contra hge
        have := (slotPos_strictMono k h).monotone (not_lt.mp hge); have := (hi_spec z₀ hz₀).1; omega

private lemma soliton_idx_of_slotVal_eq {γ : Soliton} {k idx : ℕ} (hk : 1 ≤ k)
    (hidx : idx < γ.coords.length) (hmod : idx % γ.size = k - 1) :
    idx = k - 1 ∨ idx = γ.size + k - 1 := by
  have := γ.length_coords
  rcases lt_or_ge idx γ.size with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hmod; exact Or.inl hmod
  · rw [show idx = γ.size + (idx - γ.size) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)] at hmod; exact Or.inr (by omega)

private lemma isRecord_false_of_slotVal_coe {η : BBSConfig} (h : η.HasFiniteBalls) {y m : ℕ}
    (hy : 1 ≤ y) (hm : slotVal η h y = (m : ℕ∞)) : isRecord η y = false := by
  by_contra hne
  have ht := (isRecord_iff_slotVal_eq_top h hy).mp (Bool.eq_true_of_not_eq_false hne)
  rw [ht] at hm; exact ENat.top_ne_natCast m hm

private lemma card_slotVal_eq_pred_between_slotPos {η : BBSConfig} (h : η.HasFiniteBalls)
    {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    ((Finset.Icc (slotPos k i η h + 1) (slotPos k (i + 1) η h - 1)).filter
      (fun y ↦ slotVal η h y = ((k - 1 : ℕ) : ℕ∞))).card =
      2 * slotDecomp k η h i +
        if slotVal η h (slotPos k (i + 1) η h) = (k : ℕ∞) then 1 else 0 := by
  classical
  let L := slotPos k i η h; let R := slotPos k (i + 1) η h
  have hLR : L < R := slotPos_strictMono k h (Nat.lt_succ_self i)
  have hL_slot := slotVal_slotPos_ge k i h; have hR_slot := slotVal_slotPos_ge k (i + 1) h
  let A := (Finset.Icc (L + 1) (R - 1)).filter (fun y ↦ slotVal η h y = ((k - 1 : ℕ) : ℕ∞))
  let Sk := ((tsSolitons η h).filter (fun γ ↦
    decide (γ.size = k ∧ ∀ z ∈ γ.sites, L ≤ z ∧ z < R))).toFinset
  let P (γ : Soliton) := γ.sites.filter (fun y ↦ slotVal η h y = ((k - 1 : ℕ) : ℕ∞))
  have hP_card : ∀ γ ∈ Sk, (P γ).card = 2 := fun γ hγ ↦ by
    simp only [Sk, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hγ
    obtain ⟨hγ_mem, hsz, _⟩ := hγ
    have hc1 : k - 1 < γ.coords.length := by rw [γ.length_coords, hsz]; omega
    have hc2 : 2 * k - 1 < γ.coords.length := by rw [γ.length_coords, hsz]; omega
    have hlt12 : γ.coords[k - 1] < γ.coords[2 * k - 1] := by
      have hp := γ.pairwise_lt_coords; rw [List.pairwise_iff_getElem] at hp
      exact hp (k - 1) (2 * k - 1) hc1 hc2 (by omega)
    have hP_eq : P γ = {γ.coords[k - 1], γ.coords[2 * k - 1]} := by
      ext y; simp only [P, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hys, hyslot⟩ ↦ ?_, ?_⟩
      · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (Soliton.mem_coords.mpr hys)
        rw [slotVal_coords_getElem hγ_mem hidx, hsz, ENat.natCast_inj] at hyslot
        rcases soliton_idx_of_slotVal_eq hk hidx (hsz ▸ hyslot) with rfl | h2
        · exact Or.inl rfl
        · exact Or.inr (by congr 1; omega)
      · rintro (rfl | rfl)
        · exact ⟨Soliton.mem_coords.mp (List.getElem_mem hc1), by
            rw [slotVal_coords_getElem hγ_mem hc1, hsz, Nat.mod_eq_of_lt (by omega)]⟩
        · exact ⟨Soliton.mem_coords.mp (List.getElem_mem hc2), by
            rw [slotVal_coords_getElem hγ_mem hc2, hsz, show 2 * k - 1 = k + (k - 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]⟩
    rw [hP_eq, Finset.card_pair (by omega)]
  have hbi_sub : Sk.biUnion P ⊆ A := fun y hy ↦ by
    simp only [Finset.mem_biUnion, Sk, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      P, Finset.mem_filter] at hy
    obtain ⟨γ, ⟨_, _, hγ_rng⟩, hys, hyslot⟩ := hy; obtain ⟨hLy, hyR⟩ := hγ_rng y hys
    have hneL : y ≠ L := fun heq ↦ by
      have h1 : (k : ℕ∞) ≤ slotVal η h y := heq ▸ hL_slot
      rw [hyslot, ENat.natCast_le_natCast] at h1; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hyslot⟩
  have hbi_card : (Sk.biUnion P).card = 2 * slotDecomp k η h i := by
    rw [Finset.card_biUnion]
    · calc ∑ γ ∈ Sk, (P γ).card = ∑ _γ ∈ Sk, 2 := Finset.sum_congr rfl hP_card
        _ = 2 * Sk.card := by simp [Nat.mul_comm]
        _ = 2 * slotDecomp k η h i := by
            rw [List.toFinset_card_of_nodup ((tsSolitons_nodup h).filter _), slotDecomp_def]
    · intro γ₁ h₁ γ₂ h₂ hne; simp only [Sk] at h₁ h₂
      have h₁' := (List.mem_filter.mp (List.mem_toFinset.mp h₁)).1
      have h₂' := (List.mem_filter.mp (List.mem_toFinset.mp h₂)).1
      exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
          (Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
            hne (eq_of_mem_tsSolitons_of_mem_sites h₁' h₂' hx₁ hx₂)))
  let B := A \ Sk.biUnion P
  have hsplit : A.card = 2 * slotDecomp k η h i + B.card := by
    have hs := Finset.card_sdiff_add_card_eq_card hbi_sub
    have hs' : (A \ Sk.biUnion P).card + (Sk.biUnion P).card = A.card := hs
    rw [hbi_card] at hs'; exact (Nat.add_comm _ _).trans hs' |>.symm
  change A.card = 2 * slotDecomp k η h i + if slotVal η h R = (k : ℕ∞) then 1 else 0
  rw [hsplit]; congr 1
  have hB_char :
      ∀ y, y ∈ B ↔ y ∈ A ∧ ∃ γ ∈ tsSolitons η h, k < γ.size ∧ y ∈ γ.sites := fun y ↦ by
    simp only [B, Finset.mem_sdiff]; constructor
    · rintro ⟨hyA, hnotP⟩; refine ⟨hyA, ?_⟩
      obtain ⟨hy_rng, hy_slot⟩ := Finset.mem_filter.mp hyA; rw [Finset.mem_Icc] at hy_rng
      obtain ⟨γ, ⟨hγ, hyγ⟩, _⟩ := (isRecord_eq_false_iff_existsUnique_tsSolitons h (by omega)).mp
        (isRecord_false_of_slotVal_coe h (by omega) hy_slot)
      have hkm : k ≤ γ.size := by
        have := slotVal_lt_size_of_mem_tsSolitons hγ hyγ
        rw [hy_slot, ENat.natCast_lt_natCast] at this; omega
      rcases eq_or_lt_of_le hkm with hsz_eq | hsz_lt
      · exfalso
        have hcnt_y : slotCount k η h y = i :=
          (slotCount_eq_iff_slotPos (k := k) (i := i) h).mpr ⟨by omega, by omega⟩
        have hγ_rng : ∀ z ∈ γ.sites, L ≤ z ∧ z < R := fun z hz ↦ by
          rw [← slotCount_eq_iff_slotPos h, ← hcnt_y, hsz_eq]
          exact (slotCount_eq_on_soliton h hγ (by have := Finset.min'_le _ _ hz; omega)
            (Finset.le_max' _ _ hz)).trans (slotCount_eq_on_soliton h hγ
            (by have := Finset.min'_le _ _ hyγ; omega) (Finset.le_max' _ _ hyγ)).symm
        apply hnotP; simp only [Finset.mem_biUnion, Sk, List.mem_toFinset, List.mem_filter,
          decide_eq_true_eq, P, Finset.mem_filter]
        exact ⟨γ, ⟨hγ, hsz_eq.symm, hγ_rng⟩, hyγ, hy_slot⟩
      · exact ⟨γ, hγ, hsz_lt, hyγ⟩
    · rintro ⟨hyA, γ, hγ, hsz_lt, hyγ⟩; refine ⟨hyA, fun hmemP ↦ ?_⟩
      simp only [Finset.mem_biUnion, Sk, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
        P, Finset.mem_filter] at hmemP
      obtain ⟨γ', ⟨hγ', hsz_eq, _⟩, hyγ', _⟩ := hmemP
      have hγeq := eq_of_mem_tsSolitons_of_mem_sites hγ hγ' hyγ hyγ'; subst hγeq; omega
  have hB_next : ∀ y ∈ B, ∀ γ ∈ tsSolitons η h, y ∈ γ.sites →
      ∃ idx, (idx = k - 1 ∨ idx = γ.size + k - 1) ∧
        ∃ hidx1 : idx + 1 < γ.coords.length, γ.coords[idx] = y ∧ γ.coords[idx + 1] = R := by
    intro y hyB γ hγ hyγ
    obtain ⟨hyA, γ₂, hγ₂, hsz_lt, hyγ₂⟩ := (hB_char y).mp hyB
    have hγeq := eq_of_mem_tsSolitons_of_mem_sites hγ hγ₂ hyγ hyγ₂; subst hγeq
    obtain ⟨hy_rng, hy_slot⟩ := Finset.mem_filter.mp hyA; rw [Finset.mem_Icc] at hy_rng
    obtain ⟨idx, hidx, hy_eq⟩ := List.getElem_of_mem (Soliton.mem_coords.mpr hyγ)
    rw [← hy_eq, slotVal_coords_getElem hγ hidx, ENat.natCast_inj] at hy_slot
    have hcase := soliton_idx_of_slotVal_eq hk hidx hy_slot
    have hidx1 : idx + 1 < γ.coords.length := by
      have := γ.length_coords; rcases hcase with rfl | rfl <;> omega
    refine ⟨idx, hcase, hidx1, hy_eq, ?_⟩
    have hv_slot : slotVal η h γ.coords[idx + 1] = (k : ℕ∞) := by
      rw [slotVal_coords_getElem hγ hidx1]
      rcases hcase with rfl | rfl
      · rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hsz_lt]
      · rw [show γ.size + k - 1 + 1 = γ.size + k by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt hsz_lt]
    by_contra hv_ne
    rcases lt_trichotomy γ.coords[idx + 1] R with hlt_R | heq_R | hgt_R
    · have hp := γ.pairwise_lt_coords; rw [List.pairwise_iff_getElem] at hp
      have hlt_slot := slotVal_lt_of_gt_slotPos_of_lt_slotPos h
        (by have := hp idx (idx + 1) hidx hidx1 (by omega); omega) hlt_R
      rw [hv_slot] at hlt_slot; exact lt_irrefl _ hlt_slot
    · exact hv_ne heq_R
    · exact not_le_of_gt (slotVal_lt_between_soliton_coords h hγ hk hsz_lt hcase hidx1
        (by rw [hy_eq]; omega) hgt_R) hR_slot
  by_cases hR_eq : slotVal η h R = (k : ℕ∞)
  · simp only [hR_eq, ↓reduceIte]
    obtain ⟨γR, ⟨hγR, hR_mem⟩, _⟩ := (isRecord_eq_false_iff_existsUnique_tsSolitons h (by omega)).mp
      (isRecord_false_of_slotVal_coe h (by omega) hR_eq)
    obtain ⟨idxR, hidxR, hR_coord⟩ := List.getElem_of_mem (Soliton.mem_coords.mpr hR_mem)
    have hsz_R : k < γR.size := by
      have := slotVal_lt_size_of_mem_tsSolitons hγR hR_mem
      rwa [hR_eq, ENat.natCast_lt_natCast] at this
    have hidxR_case : idxR = k ∨ idxR = γR.size + k := by
      rw [← hR_coord, slotVal_coords_getElem hγR hidxR, ENat.natCast_inj] at hR_eq
      have := γR.length_coords
      rcases lt_or_ge idxR γR.size with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hR_eq; exact Or.inl hR_eq
      · rw [show idxR = γR.size + (idxR - γR.size) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] at hR_eq; exact Or.inr (by omega)
    have hpred_lt : idxR - 1 < γR.coords.length := by omega
    let uR := γR.coords[idxR - 1]
    have hB_single : B = {uR} := by
      ext y; rw [Finset.mem_singleton]; constructor
      · intro hyB; obtain ⟨_, γ, hγ, _, hyγ⟩ := (hB_char y).mp hyB
        obtain ⟨idx, _, hidx1, hy_c, hv_c⟩ := hB_next y hyB γ hγ hyγ
        have hγeq := eq_of_mem_tsSolitons_of_mem_sites hγ hγR
          (hv_c ▸ Soliton.mem_coords.mp (List.getElem_mem hidx1)) hR_mem
        subst hγeq
        have hinj : idx + 1 = idxR :=
          (γ.nodup_coords.getElem_inj_iff (hi := hidx1) (hj := hidxR)).mp (hv_c.trans hR_coord.symm)
        rw [← hy_c]; simp [uR, show idx = idxR - 1 by omega]
      · rintro rfl; rw [hB_char]
        have huR_slot : slotVal η h uR = ((k - 1 : ℕ) : ℕ∞) := by
          simp only [uR]; rw [slotVal_coords_getElem hγR hpred_lt]
          rcases hidxR_case with rfl | rfl
          · rw [Nat.mod_eq_of_lt (by omega)]
          · rw [show γR.size + k - 1 = γR.size + (k - 1) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
        have huR_lt_R : uR < R := by
          rw [← hR_coord]; have hp := γR.pairwise_lt_coords; rw [List.pairwise_iff_getElem] at hp
          exact hp (idxR - 1) idxR hpred_lt hidxR (by rcases hidxR_case with rfl | rfl <;> omega)
        have hL_lt_uR : L < uR := by
          by_contra hnot
          rcases eq_or_lt_of_le (not_lt.mp hnot) with hu_eq | hu_lt
          · have h1 : (k : ℕ∞) ≤ slotVal η h uR := hu_eq ▸ hL_slot
            rw [huR_slot, ENat.natCast_le_natCast] at h1; omega
          · have hcu : idxR - 1 = k - 1 ∨ idxR - 1 = γR.size + k - 1 := by
              rcases hidxR_case with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (by omega)]
            have h1u : (idxR - 1) + 1 < γR.coords.length := by
              rcases hidxR_case with rfl | rfl <;> omega
            have hcs : γR.coords[(idxR - 1) + 1] = R := by
              have hidx_eq : (idxR - 1) + 1 = idxR := by rcases hidxR_case with rfl | rfl <;> omega
              simpa [hidx_eq] using hR_coord
            exact not_le_of_gt (slotVal_lt_between_soliton_coords h hγR hk hsz_R hcu h1u
              hu_lt (by rw [hcs]; exact hLR)) hL_slot
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, huR_slot⟩,
          γR, hγR, hsz_R, Soliton.mem_coords.mp (List.getElem_mem hpred_lt)⟩
    rw [hB_single, Finset.card_singleton]
  · simp only [hR_eq, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hyB; obtain ⟨_, γ, hγ, hsz_lt, hyγ⟩ := (hB_char y).mp hyB
    obtain ⟨idx, hcase, hidx1, _, hv_c⟩ := hB_next y hyB γ hγ hyγ
    apply hR_eq; rw [← hv_c, slotVal_coords_getElem hγ hidx1]
    rcases hcase with rfl | rfl
    · rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hsz_lt]
    · rw [show γ.size + k - 1 + 1 = γ.size + k by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt hsz_lt]

/-- Exact integer difference formula for `2 * slotDecomp k η h i` (`1 ≤ k`). -/
theorem two_mul_slotDecomp_eq_sum {η : BBSConfig} (h : η.HasFiniteBalls) {k : ℕ} (hk : 1 ≤ k)
    (i : ℕ) :
    2 * (slotDecomp k η h i : ℤ) =
      ∑ y ∈ Finset.Icc (slotPos k i η h + 1) (slotPos k (i + 1) η h),
        ((if slotVal η h y = ((k - 1 : ℕ) : ℕ∞) then (1 : ℤ) else 0) -
          (if slotVal η h y = (k : ℕ∞) then (1 : ℤ) else 0)) := by
  have hcard := card_slotVal_eq_pred_between_slotPos h hk i
  let L := slotPos k i η h; let R := slotPos k (i + 1) η h
  have hLR : L < R := slotPos_strictMono k h (Nat.lt_succ_self i)
  have hR_ge : (k : ℕ∞) ≤ slotVal η h R := slotVal_slotPos_ge k (i + 1) h
  have hR_ne : slotVal η h R ≠ ((k - 1 : ℕ) : ℕ∞) := fun heq ↦ by
    rw [heq, ENat.natCast_le_natCast] at hR_ge; omega
  have hsplit : Finset.Icc (L + 1) R = Finset.Icc (L + 1) (R - 1) ∪ {R} := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  have hdisj : Disjoint (Finset.Icc (L + 1) (R - 1)) {R} := by
    rw [Finset.disjoint_right]; simp only [Finset.mem_singleton, forall_eq, Finset.mem_Icc]; omega
  change 2 * (slotDecomp k η h i : ℤ) = ∑ y ∈ Finset.Icc (L + 1) R, _
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
  have hinner : ∑ y ∈ Finset.Icc (L + 1) (R - 1),
      ((if slotVal η h y = ((k - 1 : ℕ) : ℕ∞) then (1 : ℤ) else 0) -
        (if slotVal η h y = (k : ℕ∞) then (1 : ℤ) else 0)) =
      (((Finset.Icc (L + 1) (R - 1)).filter
        (fun y ↦ slotVal η h y = ((k - 1 : ℕ) : ℕ∞))).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Finset.mem_Icc] at hy
    have hne_k : slotVal η h y ≠ (k : ℕ∞) := ne_of_lt (slotVal_lt_of_gt_slotPos_of_lt_slotPos h
      (by change L < y; omega) (by change y < R; omega))
    simp only [hne_k, ↓reduceIte, sub_zero]; split_ifs <;> rfl
  rw [hinner]; simp only [hR_ne, ↓reduceIte, zero_sub]
  change _ = ((((Finset.Icc (L + 1) (R - 1)).filter
    (fun y ↦ slotVal η h y = ((k - 1 : ℕ) : ℕ∞))).card : ℤ) + _)
  rw [hcard]; split_ifs <;> push_cast <;> omega

/-- Parenthesized rational half-sum formulas for $\tilde{\zeta}_k(i)$ (`1 ≤ k`). -/
theorem slotDecomp_rat_eq_half_sum {η : BBSConfig} (h : η.HasFiniteBalls) {k : ℕ} (hk : 1 ≤ k)
    (i : ℕ) :
    (slotDecomp k η h i : ℚ) = (1 / 2 : ℚ) *
        ((∑ y ∈ Finset.Icc (slotPos k i η h + 1) (slotPos k (i + 1) η h - 1),
            if slotVal η h y = ((k - 1 : ℕ) : ℕ∞) then (1 : ℚ) else 0) -
          (if slotVal η h (slotPos k (i + 1) η h) = (k : ℕ∞) then (1 : ℚ) else 0)) ∧
      (slotDecomp k η h i : ℚ) = (1 / 2 : ℚ) *
        ∑ y ∈ Finset.Icc (slotPos k i η h + 1) (slotPos k (i + 1) η h),
          ((if slotVal η h y = ((k - 1 : ℕ) : ℕ∞) then (1 : ℚ) else 0) -
            (if slotVal η h y = (k : ℕ∞) then (1 : ℚ) else 0)) := by
  have htwoQ : (2 : ℚ) * (slotDecomp k η h i : ℚ) =
      ∑ y ∈ Finset.Icc (slotPos k i η h + 1) (slotPos k (i + 1) η h),
        ((if slotVal η h y = ((k - 1 : ℕ) : ℕ∞) then (1 : ℚ) else 0) -
          (if slotVal η h y = (k : ℕ∞) then (1 : ℚ) else 0)) := by
    simpa [Int.cast_sum] using congrArg (Int.cast (R := ℚ)) (two_mul_slotDecomp_eq_sum h hk i)
  have hcardQ : (∑ y ∈ Finset.Icc (slotPos k i η h + 1) (slotPos k (i + 1) η h - 1),
      if slotVal η h y = ((k - 1 : ℕ) : ℕ∞) then (1 : ℚ) else 0) =
      (2 : ℚ) * (slotDecomp k η h i : ℚ) +
        (if slotVal η h (slotPos k (i + 1) η h) = (k : ℕ∞) then (1 : ℚ) else 0) := by
    have hsn : (((Finset.Icc (slotPos k i η h + 1) (slotPos k (i + 1) η h - 1)).filter
        (fun y ↦ slotVal η h y = ((k - 1 : ℕ) : ℕ∞))).card : ℚ) =
        ∑ y ∈ Finset.Icc (slotPos k i η h + 1) (slotPos k (i + 1) η h - 1),
          if slotVal η h y = ((k - 1 : ℕ) : ℕ∞) then (1 : ℚ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    rw [← hsn, card_slotVal_eq_pred_between_slotPos h hk i]
    by_cases hR : slotVal η h (slotPos k (i + 1) η h) = (k : ℕ∞) <;> simp [hR]
  exact ⟨by rw [hcardQ]; ring, by rw [← htwoQ]; ring⟩


end Papers.arxiv_2301_00132

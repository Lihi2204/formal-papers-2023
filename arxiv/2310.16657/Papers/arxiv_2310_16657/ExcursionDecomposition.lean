module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Xue Peng, Renming Song, Yuan
   Tan, "The asymptotic behavior of rarely visited edges of the simple random walk",
   arXiv:2310.16657 (v2), https://arxiv.org/abs/2310.16657. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16657.ExcursionLimits

/-!
# Trajectory Decomposition and Excursion Factorization for Edge Subsets

This module proves the pathwise excursion characterization of `k`-element subsets of rarely visited
edges on the positive half-axis and the independent block-product expectation bounds `(3.5)–(3.6)`
and `(3.10)–(3.12)` used in Lemma 3.1 of Ze-Chun Hu, Xue Peng, Renming Song, and Yuan Tan, *The
asymptotic behavior of rarely visited edges of the simple random walk* (`arXiv:2310.16657v2`).

## Main declarations

- `Papers.arxiv_2310_16657.rarelyVisitedEdgeSubsets_eq_pos_add_neg`: pathwise decomposition
  `α_k(n) = α⁺_k(n) + α⁻_k(n)` for `1 ≤ k` along unit-step trajectories.
- `Papers.arxiv_2310_16657.integral_posRarelyVisitedEdgeSubsets_le`: upper bound on
  `𝔼[α⁺_k(n)]` by `C * (∑_{y=1}^{n-1} ℙ(C₂(y))) ^ (k - 1)`.
- `Papers.arxiv_2310_16657.integral_posRarelyVisitedEdgeSubsets_ge`: lower bound on
  `𝔼[α⁺_k(n)]` by `C' * (∑_{y=1}^{M} ℙ(C₂(y))) ^ (k - 1)` when `(k - 1) * M ≤ n / 3`.

## Source correspondence

`Rarely-visited-edges_2026-1-19.tex` (`arXiv:2310.16657v2`):
- Section 3.1, Lemma 3.1 proof (lines 513–647, `\alpha_k(n) = \alpha^+_k(n) + \alpha^-_k(n)`):
  `rarelyVisitedEdgeSubsets_eq_pos_add_neg`, `integral_posRarelyVisitedEdgeSubsets_le`,
  `integral_posRarelyVisitedEdgeSubsets_ge`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2310_16657
/-! ### Unit-step trajectory decomposition of rarely visited edge subsets -/

section TrajectoryDecomposition

private lemma strictMono_fin_of_lt_succ {α : Type*} [Preorder α] {k : ℕ} {f : Fin k → α}
    (hstep : ∀ i : ℕ, (hi : i + 1 < k) → f ⟨i, Nat.lt_of_succ_lt hi⟩ < f ⟨i + 1, hi⟩) :
    StrictMono f := by
  have hle : ∀ d i : ℕ, (hid : i + d < k) →
      f ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i d) hid⟩ ≤ f ⟨i + d, hid⟩ := by
    intro d
    induction d with
    | zero => intro i _; exact le_rfl
    | succ d ih =>
      intro i hid
      exact (ih i (Nat.lt_of_succ_lt hid)).trans (le_of_lt (hstep (i + d) hid))
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hab)
  have hb_lt : (a.1 + 1) + d < k := by have := b.isLt; omega
  have ha1 : a.1 + 1 < k := Nat.lt_of_le_of_lt (Nat.le_add_right (a.1 + 1) d) hb_lt
  have h1 : f a < f ⟨a.1 + 1, ha1⟩ := by
    have heq : (⟨a.1, Nat.lt_of_succ_lt ha1⟩ : Fin k) = a := Fin.ext rfl
    conv_lhs => rw [← heq]
    exact hstep a.1 ha1
  have h2 : f ⟨a.1 + 1, ha1⟩ ≤ f ⟨(a.1 + 1) + d, hb_lt⟩ := hle d (a.1 + 1) hb_lt
  have h3 : (⟨(a.1 + 1) + d, hb_lt⟩ : Fin k) = b :=
    Fin.ext (by change (a.1 + 1) + d = b.1; omega)
  exact lt_of_lt_of_le h1 (h2.trans_eq (congrArg f h3))

private abbrev UnitStepTrajectory {Ω : Type*} (S : ℕ → Ω → ℤ) (ω : Ω) : Prop :=
  S 0 ω = 0 ∧ ∀ l : ℕ, S (l + 1) ω - S l ω = 1 ∨ S (l + 1) ω - S l ω = -1

private lemma unitStepTrajectory_neg {Ω : Type*} {S : ℕ → Ω → ℤ} {ω : Ω}
    (h : UnitStepTrajectory S ω) : UnitStepTrajectory (fun k ω' ↦ -S k ω') ω := by
  refine ⟨by simp [h.1], fun l ↦ ?_⟩
  dsimp only
  rcases h.2 l with h1 | h2 <;> [right; left] <;> omega

private lemma exists_upcross_of_le_of_ge {Ω : Type*} {S : ℕ → Ω → ℤ} {ω : Ω}
    (hstep : ∀ l : ℕ, S (l + 1) ω - S l ω = 1 ∨ S (l + 1) ω - S l ω = -1)
    {a b : ℕ} (hab : a < b) {z : ℤ} (ha : S a ω ≤ z) (hb : z + 1 ≤ S b ω) :
    ∃ m ∈ Finset.Ico a b, S m ω = z ∧ S (m + 1) ω = z + 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero =>
    simp only [add_zero] at hb ⊢
    have hs := hstep a
    exact ⟨a, mem_Ico.mpr ⟨le_rfl, by omega⟩, by omega, by omega⟩
  | succ d ih =>
    have heq : a + (d + 1) + 1 = (a + d + 1) + 1 := by omega
    rw [heq] at hb ⊢
    by_cases hmid : z + 1 ≤ S (a + d + 1) ω
    · obtain ⟨m, hm, h1, h2⟩ := ih (by omega) hmid
      rcases mem_Ico.mp hm with ⟨hma, hmb⟩
      exact ⟨m, mem_Ico.mpr ⟨hma, by omega⟩, h1, h2⟩
    · have hs := hstep (a + d + 1)
      exact ⟨a + d + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega, by omega⟩

private lemma exists_downcross_of_ge_of_le {Ω : Type*} {S : ℕ → Ω → ℤ} {ω : Ω}
    (hstep : ∀ l : ℕ, S (l + 1) ω - S l ω = 1 ∨ S (l + 1) ω - S l ω = -1)
    {a b : ℕ} (hab : a < b) {z : ℤ} (ha : z + 1 ≤ S a ω) (hb : S b ω ≤ z) :
    ∃ m ∈ Finset.Ico a b, S m ω = z + 1 ∧ S (m + 1) ω = z := by
  have hneg : ∀ l : ℕ, (-S (l + 1) ω) - (-S l ω) = 1 ∨ (-S (l + 1) ω) - (-S l ω) = -1 := fun l ↦ by
    rcases hstep l with h1 | h2 <;> [right; left] <;> omega
  obtain ⟨m, hm, h1, h2⟩ := exists_upcross_of_le_of_ge (S := fun k ω' ↦ -S k ω')
    hneg hab (z := -z - 1) (show -S a ω ≤ -z - 1 by omega) (show -z - 1 + 1 ≤ -S b ω by omega)
  exact ⟨m, hm, by omega, by omega⟩

private lemma edgeLocalTime_eq_one_of_profile {Ω : Type*} (S : ℕ → Ω → ℤ) (z : ℤ) (n : ℕ) (ω : Ω)
    {j : ℕ} (hjn : j < n) (hj0 : S j ω = z) (hj1 : S (j + 1) ω = z + 1)
    (hle : ∀ l ≤ j, S l ω ≤ z) (hge : ∀ l, j + 1 ≤ l → l ≤ n → z + 1 ≤ S l ω) :
    edgeLocalTime S z n ω = 1 := by
  rw [edgeLocalTime_eq_card_range, card_eq_one]
  refine ⟨j, ext fun m ↦ ?_⟩
  simp only [mem_filter, mem_range, mem_singleton]
  refine ⟨fun ⟨hmn, _⟩ ↦ ?_, fun hm ↦ hm ▸ ⟨hjn, Or.inl ⟨hj0, hj1⟩⟩⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hle m (by omega); have h2 := hle (m + 1) (by omega); omega
  · have h1 := hge m (by omega) (by omega); have h2 := hge (m + 1) (by omega) (by omega); omega

private lemma exists_pos_crossing_time {Ω : Type*} {S : ℕ → Ω → ℤ} {ω : Ω}
    (h : UnitStepTrajectory S ω) {z : ℤ} (hz : 0 ≤ z) {n : ℕ}
    (hL : edgeLocalTime S z n ω = 1) : ∃ j < n, S j ω = z ∧ S (j + 1) ω = z + 1 := by
  rw [edgeLocalTime_eq_card_range, card_eq_one] at hL
  rcases hL with ⟨m, hm_eq⟩
  have hmem_iff (u : ℕ) : u ∈ Finset.range n ∧
      ((S u ω = z ∧ S (u + 1) ω = z + 1) ∨ (S u ω = z + 1 ∧ S (u + 1) ω = z)) ↔ u = m := by
    rw [← Finset.mem_filter (p := fun j ↦
      (S j ω = z ∧ S (j + 1) ω = z + 1) ∨ (S j ω = z + 1 ∧ S (j + 1) ω = z)),
      hm_eq, Finset.mem_singleton]
  rcases (hmem_iff m).mpr rfl with ⟨hmn, ⟨hm1, hm2⟩ | ⟨hm1, _⟩⟩
  · exact ⟨m, mem_range.mp hmn, hm1, hm2⟩
  · have hm_ne : m ≠ 0 := by rintro rfl; rw [h.1] at hm1; omega
    obtain ⟨u, hu, hu1, hu2⟩ := exists_upcross_of_le_of_ge h.2 (Nat.pos_of_ne_zero hm_ne)
      (z := z) (by rw [h.1]; exact hz) (by omega)
    rcases mem_Ico.mp hu with ⟨_, hum⟩
    have hum_eq : u = m := (hmem_iff u).mp
      ⟨mem_range.mpr (Nat.lt_trans hum (mem_range.mp hmn)), Or.inl ⟨hu1, hu2⟩⟩
    omega

private lemma unitStep_crossing_profile_of_edgeLocalTime_one {Ω : Type*} {S : ℕ → Ω → ℤ} {ω : Ω}
    (h : UnitStepTrajectory S ω) {z : ℤ} {n j : ℕ}
    (hL : edgeLocalTime S z n ω = 1) (hjn : j < n) (hj : S j ω = z) (hj1 : S (j + 1) ω = z + 1) :
    (∀ l ≤ j, S l ω ≤ z) ∧ (∀ l, j + 1 ≤ l → l ≤ n → z + 1 ≤ S l ω) := by
  rw [edgeLocalTime_eq_card_range, card_eq_one] at hL
  rcases hL with ⟨u, hu_eq⟩
  have huniq : ∀ m < n,
      ((S m ω = z ∧ S (m + 1) ω = z + 1) ∨ (S m ω = z + 1 ∧ S (m + 1) ω = z)) →
        m = u := fun m hmn hm ↦
    mem_singleton.mp (hu_eq ▸ mem_filter.mpr ⟨mem_range.mpr hmn, hm⟩)
  have hju : j = u := huniq j hjn (Or.inl ⟨hj, hj1⟩)
  refine ⟨fun l hlj ↦ ?_, fun l hjl hln ↦ ?_⟩
  · by_contra hgt
    have hlt : l < j := by
      rcases lt_or_eq_of_le hlj with hlt | rfl
      · exact hlt
      · omega
    obtain ⟨m, hm, hm1, hm2⟩ :=
      exists_downcross_of_ge_of_le h.2 hlt (z := z) (by omega) (by omega)
    rcases mem_Ico.mp hm with ⟨_, hmj⟩
    have := huniq m (Nat.lt_trans hmj hjn) (Or.inr ⟨hm1, hm2⟩); omega
  · by_contra hlt
    have hlt' : j + 1 < l := by
      rcases lt_or_eq_of_le hjl with hlt' | rfl
      · exact hlt'
      · omega
    obtain ⟨m, hm, hm1, hm2⟩ :=
      exists_downcross_of_ge_of_le h.2 hlt' (z := z) (by omega) (by omega)
    rcases mem_Ico.mp hm with ⟨_, hml⟩
    have := huniq m (Nat.lt_of_lt_of_le hml hln) (Or.inr ⟨hm1, hm2⟩); omega

/-- Pathwise decomposition `α_k(n) = α⁺_k(n) + α⁻_k(n)` for `1 ≤ k` on unit-step paths. -/
theorem rarelyVisitedEdgeSubsets_eq_pos_add_neg {Ω : Type*} {S : ℕ → Ω → ℤ} {ω : Ω}
    (h : S 0 ω = 0 ∧ ∀ l : ℕ, S (l + 1) ω - S l ω = 1 ∨ S (l + 1) ω - S l ω = -1)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    rarelyVisitedEdgeSubsets S k n ω =
      posRarelyVisitedEdgeSubsets S k n ω + negRarelyVisitedEdgeSubsets S k n ω := by
  rw [rarelyVisitedEdgeSubsets_eq_choose, posRarelyVisitedEdgeSubsets_eq_choose,
    negRarelyVisitedEdgeSubsets_eq_choose,
    ← posRarelyVisitedEdgeCount_add_negRarelyVisitedEdgeCount]
  have hzero : posRarelyVisitedEdgeCount S n ω = 0 ∨ negRarelyVisitedEdgeCount S n ω = 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hpos, hneg⟩
    rw [posRarelyVisitedEdgeCount_def, card_ne_zero] at hpos
    rw [negRarelyVisitedEdgeCount_def, card_ne_zero] at hneg
    rcases hpos with ⟨z, hz⟩; rcases hneg with ⟨w, hw⟩
    rcases (mem_posRarelyVisitedEdges S z n ω).mp hz with ⟨hz0, hLz⟩
    rcases (mem_negRarelyVisitedEdges S w n ω).mp hw with ⟨hw0, hLw⟩
    obtain ⟨j₁, hj₁n, hj₁, hj₁'⟩ := exists_pos_crossing_time h hz0 hLz
    have hge₁ := (unitStep_crossing_profile_of_edgeLocalTime_one h hLz hj₁n hj₁ hj₁').2
    rw [show w - 1 = -(-w) - 1 by ring, ← edgeLocalTime_neg] at hLw
    have hneg := unitStepTrajectory_neg h
    obtain ⟨j₂, hj₂n, hj₂, hj₂'⟩ := exists_pos_crossing_time hneg (by omega : 0 ≤ -w) hLw
    have hge₂ := (unitStep_crossing_profile_of_edgeLocalTime_one hneg hLw hj₂n hj₂ hj₂').2
    have hSn1 := hge₁ n (by omega) le_rfl
    have hSn2 := hge₂ n (by omega) le_rfl
    omega
  rcases hzero with h0 | h0 <;> simp [h0, Nat.choose_eq_zero_of_lt (by omega : 0 < k)]

private lemma exists_interval_of_le {k n : ℕ} (hk : 2 ≤ k) (e : Fin k ↪o Fin n)
    {l m : ℕ} (hm : m < k) (hl0 : (e ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩).1 < l)
    (hlm : l ≤ (e ⟨m, hm⟩).1) :
    ∃ r : Fin (k - 1),
      (e ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le k 1)⟩).1 < l ∧
      l ≤ (e ⟨r.1 + 1, Nat.lt_pred_iff.mp r.isLt⟩).1 := by
  induction m with
  | zero => omega
  | succ m ihm =>
    by_cases hlm' : l ≤ (e ⟨m, Nat.lt_of_succ_lt hm⟩).1
    · exact ihm (Nat.lt_of_succ_lt hm) hlm'
    · have hm1 : m < k - 1 := Nat.lt_pred_iff.mpr hm
      exact ⟨⟨m, hm1⟩, by change (e ⟨m, Nat.lt_of_succ_lt hm⟩).1 < l; omega, hlm⟩

private def excursionChainEvent {Ω : Type*} (S : ℕ → Ω → ℤ) {k n : ℕ} (hk : 2 ≤ k)
    (e : Fin k ↪o Fin n) : Set Ω :=
  eventD1 S (e ⟨0, by omega⟩).1 ∩
    (⋂ i : Fin (k - 1), eventC2Between S (e ⟨i.1, by omega⟩).1 (e ⟨i.1 + 1, by omega⟩).1) ∩
    eventD2 S (e ⟨k - 1, by omega⟩).1 n

private lemma mem_excursionChainEvent_iff_profile {Ω : Type*} {S : ℕ → Ω → ℤ} {ω : Ω}
    (h : UnitStepTrajectory S ω) {k n : ℕ} (hk : 2 ≤ k) (e : Fin k ↪o Fin n) :
    ω ∈ excursionChainEvent S hk e ↔
      StrictMono (fun i : Fin k ↦ S (e i).1 ω) ∧
      (∀ i : Fin k, 0 ≤ S (e i).1 ω ∧ edgeLocalTime S (S (e i).1 ω) n ω = 1 ∧
        S ((e i).1 + 1) ω = S (e i).1 ω + 1) := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_two hk
  have hk1 : k - 1 < k := Nat.sub_lt hk0 Nat.zero_lt_one
  constructor
  · rintro ⟨⟨hD1, hC2⟩, hD2⟩
    rw [Set.mem_iInter] at hC2
    have hmono : StrictMono (fun i : Fin k ↦ S (e i).1 ω) :=
      strictMono_fin_of_lt_succ fun i hi ↦ by
        have hi1 : i < k - 1 := Nat.lt_pred_iff.mpr hi
        have hlt_e : (e ⟨i, Nat.lt_of_succ_lt hi⟩).1 < (e ⟨i + 1, hi⟩).1 :=
          e.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
        exact ((hC2 ⟨i, hi1⟩) (e ⟨i + 1, hi⟩).1 hlt_e le_rfl).1
    refine ⟨hmono, fun i ↦ ?_⟩
    have h0le : 0 ≤ S (e ⟨0, hk0⟩).1 ω := by rw [← h.1]; exact hD1 0 (Nat.zero_le _)
    refine ⟨h0le.trans (hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))), ?_⟩
    set j := (e i).1
    have hstep_j : S (j + 1) ω = S j ω + 1 := by
      have hgt : S j ω < S (j + 1) ω := by
        by_cases hik : i.1 < k - 1
        · have hlt_e : (e ⟨i.1, i.2⟩).1 < (e ⟨i.1 + 1, Nat.lt_pred_iff.mp hik⟩).1 :=
            e.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
          have hlt := ((hC2 ⟨i.1, hik⟩) (j + 1) (by dsimp [j] at *; omega)
            (by dsimp [j] at *; omega)).1
          dsimp [j] at *; omega
        · have hi_last : i = ⟨k - 1, hk1⟩ :=
            Fin.ext (by change i.1 = k - 1; have := i.isLt; omega)
          simpa [j, hi_last] using hD2 (j + 1) (by simp [j, hi_last]) (e i).2
      have hs := h.2 j; omega
    have hle_j : ∀ l ≤ j, S l ω ≤ S j ω := by
      intro l hlj
      by_cases hlj0 : l ≤ (e ⟨0, hk0⟩).1
      · exact (hD1 l hlj0).trans (hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.1)))
      · obtain ⟨r, hr1, hr2⟩ := exists_interval_of_le hk e i.2 (not_le.mp hlj0) hlj
        have hr_le_i : (⟨r.1 + 1, Nat.lt_pred_iff.mp r.isLt⟩ : Fin k) ≤ i := by
          by_contra hgt
          have hlt_ir : i.1 < r.1 + 1 := Fin.lt_def.mp (not_le.mp hgt)
          have hle_e : (e i).1 ≤ (e ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le k 1)⟩).1 :=
            e.monotone (Fin.mk_le_mk.mpr (by omega))
          omega
        exact ((hC2 r) l hr1 hr2).2.trans (hmono.monotone hr_le_i)
    have hge_j : ∀ l, j + 1 ≤ l → l ≤ n → S j ω + 1 ≤ S l ω := by
      intro l hjl hln
      by_cases hlk : (e ⟨k - 1, hk1⟩).1 < l
      · have h1 := hD2 l hlk hln
        have h2 := hmono.monotone
          (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt) : i ≤ ⟨k - 1, hk1⟩)
        dsimp [j]; omega
      · have h0j : (e ⟨0, hk0⟩).1 ≤ j := e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
        obtain ⟨r, hr1, hr2⟩ := exists_interval_of_le hk e hk1 (by omega) (not_lt.mp hlk)
        have hi_le_r : i ≤ ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le k 1)⟩ := by
          by_contra hgt
          have hgt' : r.1 < i.1 := Fin.lt_def.mp (not_le.mp hgt)
          have hle_e : (e ⟨r.1 + 1, Nat.lt_pred_iff.mp r.isLt⟩).1 ≤ j :=
            e.monotone (Fin.mk_le_mk.mpr (by omega))
          omega
        have h2 := hmono.monotone hi_le_r
        have hsr := ((hC2 r) l hr1 hr2).1
        dsimp [j] at *; omega
    exact ⟨edgeLocalTime_eq_one_of_profile S (S j ω) n ω (e i).2 rfl hstep_j hle_j hge_j, hstep_j⟩
  · rintro ⟨_, hall⟩
    have hprof (i : Fin k) :=
      unitStep_crossing_profile_of_edgeLocalTime_one h (hall i).2.1 (e i).2 rfl (hall i).2.2
    refine ⟨⟨(hprof ⟨0, hk0⟩).1, Set.mem_iInter.mpr fun r l hrl1 hrl2 ↦ ?_⟩, ?_⟩
    · have h1 := (hprof ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le k 1)⟩).2 l (by omega)
        (hrl2.trans (Nat.le_of_lt (e ⟨r.1 + 1, Nat.lt_pred_iff.mp r.isLt⟩).2))
      have h2 := (hprof ⟨r.1 + 1, Nat.lt_pred_iff.mp r.isLt⟩).1 l hrl2
      omega
    · intro l hlk hln
      have h1 := (hprof ⟨k - 1, hk1⟩).2 l (by omega) hln; omega

private lemma posRarelyVisitedEdgeSubsets_eq_sum {Ω : Type*} {S : ℕ → Ω → ℤ} {ω : Ω}
    (h : UnitStepTrajectory S ω) {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    posRarelyVisitedEdgeSubsets S k n ω =
      ∑ e : Fin k ↪o Fin n, (excursionChainEvent S hk e).indicator (fun _ ↦ (1 : ℕ)) ω := by
  classical
  have hsum_filt : (∑ e : Fin k ↪o Fin n,
      (excursionChainEvent S hk e).indicator (fun _ ↦ (1 : ℕ)) ω) =
      ∑ _e ∈ Finset.univ.filter (fun e : Fin k ↪o Fin n ↦ ω ∈ excursionChainEvent S hk e),
        (1 : ℕ) := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun e _ ↦ ?_
    by_cases he : ω ∈ excursionChainEvent S hk e <;> simp [he]
  rw [posRarelyVisitedEdgeSubsets_def, Finset.card_eq_sum_ones, hsum_filt]
  refine (sum_bij
      (s := Finset.univ.filter (fun e : Fin k ↪o Fin n ↦ ω ∈ excursionChainEvent S hk e))
      (fun (e : Fin k ↪o Fin n) _ ↦ Finset.univ.image (fun i : Fin k ↦ S (e i).1 ω))
      ?_ ?_ ?_ ?_).symm
  · intro e he
    have hmem : ω ∈ excursionChainEvent S hk e := (mem_filter.mp he).2
    rcases (mem_excursionChainEvent_iff_profile h hk e).mp hmem with ⟨hmono, hall⟩
    rw [mem_powersetCard, card_image_of_injective _ hmono.injective, card_univ, Fintype.card_fin]
    exact ⟨fun z hz ↦ by
      rcases mem_image.mp hz with ⟨i, _, rfl⟩
      exact (mem_posRarelyVisitedEdges S _ n ω).mpr ⟨(hall i).1, (hall i).2.1⟩, rfl⟩
  · intro e₁ he₁ e₂ he₂ heq
    have hmem₁ : ω ∈ excursionChainEvent S hk e₁ := (mem_filter.mp he₁).2
    have hmem₂ : ω ∈ excursionChainEvent S hk e₂ := (mem_filter.mp he₂).2
    rcases (mem_excursionChainEvent_iff_profile h hk e₁).mp hmem₁ with ⟨hmono₁, hall₁⟩
    rcases (mem_excursionChainEvent_iff_profile h hk e₂).mp hmem₂ with ⟨hmono₂, hall₂⟩
    have hsub1 (m : Fin k) : S (e₁ m).1 ω ∈ Finset.univ.image (fun j : Fin k ↦ S (e₂ j).1 ω) :=
      heq ▸ mem_image_of_mem _ (mem_univ m)
    have hsub2 (m : Fin k) : S (e₂ m).1 ω ∈ Finset.univ.image (fun j : Fin k ↦ S (e₁ j).1 ω) :=
      heq.symm ▸ mem_image_of_mem _ (mem_univ m)
    have hind : ∀ m : ℕ, (hm : m < k) → S (e₁ ⟨m, hm⟩).1 ω = S (e₂ ⟨m, hm⟩).1 ω := by
      intro m hm
      induction m with
      | zero =>
        rcases mem_image.mp (hsub1 ⟨0, hm⟩) with ⟨j₂, _, hj₂⟩
        rcases mem_image.mp (hsub2 ⟨0, hm⟩) with ⟨j₁, _, hj₁⟩
        have h1 := hmono₂.monotone (Fin.le_def.mpr (Nat.zero_le j₂.1) : (⟨0, hm⟩ : Fin k) ≤ j₂)
        have h2 := hmono₁.monotone (Fin.le_def.mpr (Nat.zero_le j₁.1) : (⟨0, hm⟩ : Fin k) ≤ j₁)
        omega
      | succ m ihm =>
        have hprev := ihm (Nat.lt_of_succ_lt hm)
        rcases mem_image.mp (hsub1 ⟨m + 1, hm⟩) with ⟨j₂, _, hj₂⟩
        rcases mem_image.mp (hsub2 ⟨m + 1, hm⟩) with ⟨j₁, _, hj₁⟩
        have hm_lt : m < k := Nat.lt_of_succ_lt hm
        have hlt2 : (⟨m, hm_lt⟩ : Fin k) < j₂ := hmono₂.lt_iff_lt.mp <| by
          calc S (e₂ ⟨m, hm_lt⟩).1 ω = S (e₁ ⟨m, hm_lt⟩).1 ω := hprev.symm
            _ < S (e₁ ⟨m + 1, hm⟩).1 ω := hmono₁ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
            _ = S (e₂ j₂).1 ω := hj₂.symm
        have hlt1 : (⟨m, hm_lt⟩ : Fin k) < j₁ := hmono₁.lt_iff_lt.mp <| by
          calc S (e₁ ⟨m, hm_lt⟩).1 ω = S (e₂ ⟨m, hm_lt⟩).1 ω := hprev
            _ < S (e₂ ⟨m + 1, hm⟩).1 ω := hmono₂ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
            _ = S (e₁ j₁).1 ω := hj₁.symm
        have hj₂_ge : m + 1 ≤ j₂.1 := Nat.succ_le_of_lt (Fin.lt_def.mp hlt2)
        have hj₁_ge : m + 1 ≤ j₁.1 := Nat.succ_le_of_lt (Fin.lt_def.mp hlt1)
        have h1 := hmono₂.monotone (Fin.le_def.mpr hj₂_ge : (⟨m + 1, hm⟩ : Fin k) ≤ j₂)
        have h2 := hmono₁.monotone (Fin.le_def.mpr hj₁_ge : (⟨m + 1, hm⟩ : Fin k) ≤ j₁)
        omega
    ext i
    have hval : S (e₁ i).1 ω = S (e₂ i).1 ω := hind i.1 i.2
    have hp1 := unitStep_crossing_profile_of_edgeLocalTime_one h (hall₁ i).2.1 (e₁ i).2 rfl
      (hall₁ i).2.2
    have hp2 := unitStep_crossing_profile_of_edgeLocalTime_one h (hall₁ i).2.1 (e₂ i).2 hval.symm
      (by rw [hval]; exact (hall₂ i).2.2)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hp1.2 (e₂ i).1 (by have := Fin.lt_def.mp hlt; omega) (Nat.le_of_lt (e₂ i).2)
      omega
    · have := hp2.2 (e₁ i).1 (by have := Fin.lt_def.mp hgt; omega) (Nat.le_of_lt (e₁ i).2)
      omega
  · intro A hA
    rcases mem_powersetCard.mp hA with ⟨hAsub, hAcard⟩
    let z : Fin k ↪o ℤ := A.orderEmbOfFin hAcard
    have hz_mem (i : Fin k) : 0 ≤ z i ∧ edgeLocalTime S (z i) n ω = 1 :=
      (mem_posRarelyVisitedEdges S (z i) n ω).mp (hAsub (orderEmbOfFin_mem A hAcard i))
    have hex_j (i : Fin k) : ∃ j < n, S j ω = z i ∧ S (j + 1) ω = z i + 1 :=
      exists_pos_crossing_time h (hz_mem i).1 (hz_mem i).2
    let j : Fin k → ℕ := fun i ↦ Classical.choose (hex_j i)
    have hj_spec (i : Fin k) : j i < n ∧ S (j i) ω = z i ∧ S (j i + 1) ω = z i + 1 :=
      Classical.choose_spec (hex_j i)
    have hj_mono : StrictMono (fun i : Fin k ↦ (⟨j i, (hj_spec i).1⟩ : Fin n)) := by
      intro a b hab
      have hzab : z a < z b := z.lt_iff_lt.mpr hab
      have hpa := unitStep_crossing_profile_of_edgeLocalTime_one h (hz_mem a).2
        (hj_spec a).1 (hj_spec a).2.1 (hj_spec a).2.2
      by_contra hle
      have := hpa.1 (j b) (not_lt.mp hle)
      rw [(hj_spec b).2.1] at this; omega
    let e : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono _ hj_mono
    have he_mem : ω ∈ excursionChainEvent S hk e := by
      rw [mem_excursionChainEvent_iff_profile h hk e]
      refine ⟨fun a b hab ↦ ?_, fun i ↦ ?_⟩
      · dsimp [e]; rw [(hj_spec a).2.1, (hj_spec b).2.1]; exact z.lt_iff_lt.mpr hab
      · dsimp [e]; rw [(hj_spec i).2.1]
        exact ⟨(hz_mem i).1, (hz_mem i).2, (hj_spec i).2.2⟩
    refine ⟨e, mem_filter.mpr ⟨mem_univ _, he_mem⟩, ?_⟩
    ext x
    simp only [mem_image, mem_univ, true_and, e, OrderEmbedding.coe_ofStrictMono]
    simp_rw [(hj_spec _).2.1]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ orderEmbOfFin_mem A hAcard i, fun hx ↦ by
      obtain ⟨i, hi⟩ := Set.mem_range.mp (by rw [range_orderEmbOfFin A hAcard]; exact hx)
      exact ⟨i, hi⟩⟩
  · intro e _; rfl

end TrajectoryDecomposition

/-! ### Independent block factorization and convolution reindexing -/

section BlockFactorization

private lemma sum_Ico_step_sub {Ω : Type*} (S : ℕ → Ω → ℤ) {a l : ℕ} (hal : a ≤ l) (ω : Ω) :
    ∑ m ∈ Finset.Ico a l, (S (m + 1) ω - S m ω) = S l ω - S a ω := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hal
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right a d), ih (Nat.le_add_right a d)]
    ring

private lemma probReal_iInter_blockEvents {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    (s : Finset ι) (I : ι → Finset ℕ)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (I a) (I b))
    (B : ∀ r : ι, Set (I r → ℤ)) :
    P.real (⋂ r ∈ s, {ω : Ω | (fun i : I r ↦ S (i.1 + 1) ω - S i.1 ω) ∈ B r}) =
      ∏ r ∈ s, P.real {ω : Ω | (fun i : I r ↦ S (i.1 + 1) ω - S i.1 ω) ∈ B r} := by
  classical
  have hX_meas (m : ℕ) : Measurable (fun ω ↦ S (m + 1) ω - S m ω) :=
    (IsSimpleSymmRandomWalkAt.measurable_step (P := P) (S := S) (x := 0) (m + 1)).sub
      (IsSimpleSymmRandomWalkAt.measurable_step (P := P) (S := S) (x := 0) m)
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    let T : Finset ℕ := s.biUnion I
    have hIaT : Disjoint (I a) T := Finset.disjoint_left.mpr fun x hxa hxT ↦ by
      rcases mem_biUnion.mp hxT with ⟨b, hb, hxb⟩
      exact Finset.disjoint_left.mp
        (hdisj a (mem_insert_self a s) b (mem_insert_of_mem hb) (fun hab ↦ ha (hab ▸ hb)))
        hxa hxb
    have hind : IndepFun (fun ω (i : I a) ↦ S (i.1 + 1) ω - S i.1 ω)
        (fun ω (j : T) ↦ S (j.1 + 1) ω - S j.1 ω) P :=
      (IsSimpleSymmRandomWalkAt.indep_increments (P := P) (S := S) (x := 0)).indepFun_finset
        (I a) T hIaT hX_meas
    let BT : Set (T → ℤ) := {u | ∀ r (hr : r ∈ s),
      (fun i : I r ↦ u ⟨i.1, mem_biUnion.mpr ⟨r, hr, i.2⟩⟩) ∈ B r}
    have hinter_eq : (⋂ r ∈ s, {ω : Ω | (fun i : I r ↦ S (i.1 + 1) ω - S i.1 ω) ∈ B r}) =
        (fun ω (j : T) ↦ S (j.1 + 1) ω - S j.1 ω) ⁻¹' BT := by
      ext ω; simp [BT]
    have hpre_a : {ω : Ω | (fun i : I a ↦ S (i.1 + 1) ω - S i.1 ω) ∈ B a} =
        (fun ω (i : I a) ↦ S (i.1 + 1) ω - S i.1 ω) ⁻¹' B a := rfl
    have hind_meas := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) (B a) BT
      MeasurableSet.of_discrete MeasurableSet.of_discrete
    have hind_real : P.real
        ((fun ω (i : I a) ↦ S (i.1 + 1) ω - S i.1 ω) ⁻¹' B a ∩
          (fun ω (j : T) ↦ S (j.1 + 1) ω - S j.1 ω) ⁻¹' BT) =
        P.real ((fun ω (i : I a) ↦ S (i.1 + 1) ω - S i.1 ω) ⁻¹' B a) *
          P.real ((fun ω (j : T) ↦ S (j.1 + 1) ω - S j.1 ω) ⁻¹' BT) := by
      simp only [measureReal_def, hind_meas, ENNReal.toReal_mul]
    rw [hinter_eq, hpre_a, hind_real, ← hinter_eq,
      ih fun x hx y hy hxy ↦ hdisj x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy]

private lemma measurableSet_excursionChainEvent {Ω : Type*} [MeasurableSpace Ω]
    {S : ℕ → Ω → ℤ} (hS : ∀ m : ℕ, Measurable (S m)) {k n : ℕ} (hk : 2 ≤ k)
    (e : Fin k ↪o Fin n) : MeasurableSet (excursionChainEvent S hk e) := by
  refine ((measurableSet_eventD1 hS _).inter (MeasurableSet.iInter fun i ↦ ?_)).inter
    (measurableSet_eventD2 hS _ _)
  exact measurableSet_eventC2Between hS _ _

private lemma probReal_excursionChainEvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    {k n : ℕ} (hk : 2 ≤ k) (e : Fin k ↪o Fin n) :
    P.real (excursionChainEvent S hk e) =
      P.real (eventD1 S (e ⟨0, by omega⟩).1) *
        (∏ i : Fin (k - 1),
          P.real (eventC2 S ((e ⟨i.1 + 1, by omega⟩).1 - (e ⟨i.1, by omega⟩).1))) *
        P.real (eventD2 S 0 (n - (e ⟨k - 1, by omega⟩).1)) := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_two hk
  have hk1 : k - 1 < k := Nat.sub_lt hk0 Nat.zero_lt_one
  let pt : ℕ → ℕ := fun r ↦
    if hr0 : r = 0 then 0
    else if hrk : r ≤ k then (e ⟨r - 1, by omega⟩).1
    else n
  have hpt_zero : pt 0 = 0 := by simp [pt]
  have hpt_mid {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) : pt r = (e ⟨r - 1, by omega⟩).1 := by
    simp [pt, show r ≠ 0 by omega, hrk]
  have hpt_top : pt (k + 1) = n := by simp [pt, show ¬(k + 1 ≤ k) by omega]
  have hpt_mono : Monotone pt := by
    intro a b hab; dsimp [pt]
    split_ifs with ha0 hb0 hbk hbk2 ha_le hb_le
    all_goals try omega
    · exact e.monotone (Fin.mk_le_mk.mpr (by omega))
  have sum_attach_sub {a b : ℕ} {T : Finset ℕ} (hT : ∀ m : Finset.Ico a b, m.1 ∈ T)
      (hab : a ≤ b) (ω : Ω) :
      ∑ m ∈ (Finset.Ico a b).attach,
        (fun i : T ↦ S (i.1 + 1) ω - S i.1 ω) ⟨m.1, hT m⟩ = S b ω - S a ω := by
    change ∑ m ∈ (Finset.Ico a b).attach, (fun x ↦ S (x + 1) ω - S x ω) m.1 = _
    rw [Finset.sum_attach (Finset.Ico a b) (fun x ↦ S (x + 1) ω - S x ω),
      sum_Ico_step_sub S hab ω]
  let I : Fin (k + 1) → Finset ℕ := fun r ↦ Finset.Ico (pt r.1) (pt (r.1 + 1))
  have hdisj : ∀ a ∈ (univ : Finset (Fin (k + 1))), ∀ b ∈ (univ : Finset (Fin (k + 1))),
      a ≠ b → Disjoint (I a) (I b) := by
    intro a _ b _ hab; rw [Finset.disjoint_left]; intro m hma hmb
    rcases mem_Ico.mp hma with ⟨_, _⟩; rcases mem_Ico.mp hmb with ⟨_, _⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · have := hpt_mono (by omega : a.1 + 1 ≤ b.1); omega
    · have := hpt_mono (by omega : b.1 + 1 ≤ a.1); omega
  have hmem0 (r : Fin (k + 1)) (hr0 : r.1 = 0) {l : ℕ}
      (m : Finset.Ico l (e ⟨0, hk0⟩).1) : m.1 ∈ I r := by
    have hm := mem_Ico.mp m.2
    have h0 : pt r.1 = 0 := by rw [hr0, hpt_zero]
    have h1 : pt (r.1 + 1) = (e ⟨0, hk0⟩).1 := by
      rw [hr0, zero_add, hpt_mid (by omega) (by omega)]
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hmemk (r : Fin (k + 1)) (hrk : r.1 = k) {l : ℕ} (hl2 : l ≤ n)
      (m : Finset.Ico (e ⟨k - 1, hk1⟩).1 l) : m.1 ∈ I r := by
    have hm := mem_Ico.mp m.2
    have h0 : pt r.1 = (e ⟨k - 1, hk1⟩).1 := by rw [hrk, hpt_mid (by omega) le_rfl]
    have h1 : pt (r.1 + 1) = n := by rw [hrk, hpt_top]
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hmem_mid (r : Fin (k + 1)) (hr0 : r.1 ≠ 0) (hrk : r.1 ≠ k)
      {l : ℕ} (hl2 : l ≤ (e ⟨r.1, by have := r.2; omega⟩).1)
      (m : Finset.Ico (e ⟨r.1 - 1, by have := r.2; omega⟩).1 l) : m.1 ∈ I r := by
    have hm := mem_Ico.mp m.2
    have hlt : r.1 < k := by have := r.2; omega
    have h0 : pt r.1 = (e ⟨r.1 - 1, by omega⟩).1 := hpt_mid (by omega) (by omega)
    have h1 : pt (r.1 + 1) = (e ⟨r.1, hlt⟩).1 := by
      have heq := hpt_mid (r := r.1 + 1) (by omega) (by omega)
      simpa using heq
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  let B : ∀ r : Fin (k + 1), Set (I r → ℤ) := fun r ↦
    if hr0 : r.1 = 0 then
      {u | ∀ l (hl : l ≤ (e ⟨0, hk0⟩).1),
        0 ≤ ∑ m ∈ (Finset.Ico l (e ⟨0, hk0⟩).1).attach, u ⟨m.1, hmem0 r hr0 m⟩}
    else if hrk : r.1 = k then
      {u | ∀ l (hl1 : (e ⟨k - 1, hk1⟩).1 < l) (hl2 : l ≤ n),
        0 < ∑ m ∈ (Finset.Ico (e ⟨k - 1, hk1⟩).1 l).attach, u ⟨m.1, hmemk r hrk hl2 m⟩}
    else
      {u | ∀ l (hl1 : (e ⟨r.1 - 1, by have := r.2; omega⟩).1 < l)
          (hl2 : l ≤ (e ⟨r.1, by have := r.2; omega⟩).1),
        0 < ∑ m ∈ (Finset.Ico (e ⟨r.1 - 1, by have := r.2; omega⟩).1 l).attach,
          u ⟨m.1, hmem_mid r hr0 hrk hl2 m⟩ ∧
        ∑ m ∈ (Finset.Ico (e ⟨r.1 - 1, by have := r.2; omega⟩).1 l).attach,
          u ⟨m.1, hmem_mid r hr0 hrk hl2 m⟩ ≤
          ∑ m ∈ (Finset.Ico (e ⟨r.1 - 1, by have := r.2; omega⟩).1
            (e ⟨r.1, by have := r.2; omega⟩).1).attach,
            u ⟨m.1, hmem_mid r hr0 hrk le_rfl m⟩}
  have hEv0 :
      {ω : Ω | (fun i : I ⟨0, Nat.zero_lt_succ k⟩ ↦ S (i.1 + 1) ω - S i.1 ω) ∈
        B ⟨0, Nat.zero_lt_succ k⟩} = eventD1 S (e ⟨0, hk0⟩).1 := by
    ext ω; dsimp only [B]
    have h0 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).1 = 0 := rfl
    rw [dite_eq_left h0]
    simp only [Set.mem_ofPred_eq, mem_eventD1]
    refine forall_congr' fun l ↦ imp_congr_right fun hl ↦ ?_
    rw [sum_attach_sub (fun m ↦ hmem0 ⟨0, Nat.zero_lt_succ k⟩ h0 m) hl ω]
    omega
  have hEvk :
      {ω : Ω | (fun i : I ⟨k, Nat.lt_succ_self k⟩ ↦ S (i.1 + 1) ω - S i.1 ω) ∈
        B ⟨k, Nat.lt_succ_self k⟩} = eventD2 S (e ⟨k - 1, hk1⟩).1 n := by
    ext ω; dsimp only [B]
    have h0 : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).1 ≠ 0 := by change k ≠ 0; omega
    have hk' : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).1 = k := rfl
    rw [dite_eq_right h0, dite_eq_left hk']
    simp only [Set.mem_ofPred_eq, mem_eventD2]
    refine forall_congr' fun l ↦ imp_congr_right fun hl1 ↦ imp_congr_right fun hl2 ↦ ?_
    rw [sum_attach_sub (fun m ↦ hmemk ⟨k, Nat.lt_succ_self k⟩ hk' hl2 m) (Nat.le_of_lt hl1) ω]
    omega
  have hEvi (i : Fin (k - 1)) :
      {ω : Ω | (fun u : I ⟨i.1 + 1, Nat.lt_succ_of_lt (Nat.lt_pred_iff.mp i.isLt)⟩ ↦
        S (u.1 + 1) ω - S u.1 ω) ∈
        B ⟨i.1 + 1, Nat.lt_succ_of_lt (Nat.lt_pred_iff.mp i.isLt)⟩} =
      eventC2Between S (e ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le k 1)⟩).1
        (e ⟨i.1 + 1, Nat.lt_pred_iff.mp i.isLt⟩).1 := by
    ext ω; dsimp only [B]
    let r : Fin (k + 1) := ⟨i.1 + 1, Nat.lt_succ_of_lt (Nat.lt_pred_iff.mp i.isLt)⟩
    have h0 : r.1 ≠ 0 := Nat.succ_ne_zero i.1
    have hk' : r.1 ≠ k := by change i.1 + 1 ≠ k; have := i.isLt; omega
    rw [dite_eq_right h0, dite_eq_right hk']
    have hsub_lt : (i.1 + 1) - 1 < k := by have := i.isLt; omega
    have hidx : (e ⟨(i.1 + 1) - 1, hsub_lt⟩).1 =
        (e ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le k 1)⟩).1 :=
      congrArg (fun x : Fin k ↦ (e x).1) (Fin.ext (Nat.add_sub_cancel i.1 1))
    simp only [Set.mem_ofPred_eq, mem_eventC2Between]
    refine forall_congr' fun l ↦ imp_congr_right fun hl1 ↦ imp_congr_right fun hl2 ↦ ?_
    have hl1' : (e ⟨(i.1 + 1) - 1, hsub_lt⟩).1 < l := hidx ▸ hl1
    rw [sum_attach_sub (fun m ↦ hmem_mid r h0 hk' hl2 m) (Nat.le_of_lt hl1') ω,
      sum_attach_sub (fun m ↦ hmem_mid r h0 hk' le_rfl m)
        (Nat.le_of_lt (hl1'.trans_le hl2)) ω,
      hidx]
    dsimp only [r]; omega
  have hinter : excursionChainEvent S hk e =
      ⋂ r ∈ (univ : Finset (Fin (k + 1))),
        {ω : Ω | (fun i : I r ↦ S (i.1 + 1) ω - S i.1 ω) ∈ B r} := by
    ext ω
    simp only [excursionChainEvent, Set.mem_inter_iff, Set.mem_iInter, mem_univ, true_implies]
    refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ r ↦ ?_, fun hall ↦ ⟨⟨?_, fun i ↦ ?_⟩, ?_⟩⟩
    · have hr2 := r.2
      by_cases hr0 : r.1 = 0
      · have hr_eq : r = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hr0
        rw [hr_eq, hEv0]; exact h1
      · by_cases hrk : r.1 = k
        · have hr_eq : r = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hrk
          rw [hr_eq, hEvk]; exact h3
        · have hr1_lt : r.1 - 1 < k - 1 := by omega
          let r1 : Fin (k - 1) := ⟨r.1 - 1, hr1_lt⟩
          have hr_eq : r = ⟨r1.1 + 1, Nat.lt_succ_of_lt (Nat.lt_pred_iff.mp r1.isLt)⟩ :=
            Fin.ext (by change r.1 = (r.1 - 1) + 1; omega)
          rw [hr_eq, hEvi r1]; exact h2 r1
    · rw [← hEv0]; exact hall ⟨0, Nat.zero_lt_succ k⟩
    · rw [← hEvi i]; exact hall ⟨i.1 + 1, Nat.lt_succ_of_lt (Nat.lt_pred_iff.mp i.isLt)⟩
    · rw [← hEvk]; exact hall ⟨k, Nat.lt_succ_self k⟩
  rw [hinter, probReal_iInter_blockEvents univ I hdisj B, Fin.prod_univ_succ]
  have h0_eq : (0 : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ := rfl
  rw [h0_eq, hEv0]
  have hk_split : (∏ i : Fin k,
      P.real {ω : Ω | (fun u : I i.succ ↦ S (u.1 + 1) ω - S u.1 ω) ∈ B i.succ}) =
      (∏ j : Fin (k - 1),
        P.real (eventC2Between S (e ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le k 1)⟩).1
          (e ⟨j.1 + 1, Nat.lt_pred_iff.mp j.isLt⟩).1)) *
      P.real (eventD2 S (e ⟨k - 1, hk1⟩).1 n) := by
    let lastIdx : Fin k := ⟨k - 1, hk1⟩
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ lastIdx), mul_comm]
    congr 1
    · refine (prod_bij
          (fun (j : Fin (k - 1)) _ ↦
            (⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le k 1)⟩ : Fin k))
          ?_ ?_ ?_ ?_).symm
      · intro j _
        rw [Finset.mem_sdiff, Finset.mem_singleton, Fin.ext_iff]
        refine ⟨mem_univ _, ?_⟩
        change j.1 ≠ k - 1
        have := j.isLt; omega
      · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro i hi
        have hne : i ≠ lastIdx := fun h ↦ (mem_sdiff.mp hi).2 (mem_singleton.mpr h)
        have hilt : i.1 < k - 1 := by
          have := i.isLt; have : i.1 ≠ k - 1 := fun h ↦ hne (Fin.ext h); omega
        exact ⟨⟨i.1, hilt⟩, mem_univ _, Fin.ext rfl⟩
      · intro j _
        have hsuc : (⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le k 1)⟩ : Fin k).succ =
            ⟨j.1 + 1, Nat.lt_succ_of_lt (Nat.lt_pred_iff.mp j.isLt)⟩ := Fin.ext rfl
        rw [hsuc, hEvi j]
    · have hsuc : lastIdx.succ = ⟨k, Nat.lt_succ_self k⟩ :=
        Fin.ext (by change (lastIdx.1 + 1 : ℕ) = k; dsimp [lastIdx]; omega)
      rw [hsuc, hEvk]
  rw [hk_split]
  have hshift_eq (a : ℕ) {A : Set (ℕ → ℤ)} (hA : MeasurableSet A) :
      P.real ((fun ω m ↦ S (a + m) ω - S a ω) ⁻¹' A) = P.real ((fun ω m ↦ S m ω) ⁻¹' A) := by
    let _ : IsSimpleSymmRandomWalk P (fun m ω ↦ S (a + m) ω - S a ω) :=
      IsSimpleSymmRandomWalkAt.shift_sub (P := P) (S := S) (x := 0) a
    exact measureReal_preimage_path_eq (P := P) (P' := P)
      (S := fun m ω ↦ S (a + m) ω - S a ω) (S' := S) (x := 0) hA
  have hshiftC2 (a b : ℕ) (hab : a ≤ b) :
      P.real (eventC2Between S a b) = P.real (eventC2 S (b - a)) := by
    conv_lhs =>
      rw [← Nat.add_sub_of_le hab, eventC2Between_add_eq_eventC2_shift,
        eventC2_eq_preimage_coordWalk]
    conv_rhs => rw [eventC2_eq_preimage_coordWalk]
    exact hshift_eq a (measurableSet_eventC2 measurable_coordWalk (b - a))
  have hshiftD2 (a b : ℕ) (hab : a ≤ b) :
      P.real (eventD2 S a b) = P.real (eventD2 S 0 (b - a)) := by
    conv_lhs =>
      rw [← Nat.add_sub_of_le hab, eventD2_add_eq_eventD2_shift, eventD2_eq_preimage_coordWalk]
    conv_rhs => rw [eventD2_eq_preimage_coordWalk]
    exact hshift_eq a (measurableSet_eventD2 measurable_coordWalk 0 (b - a))
  have hC2_prod : (∏ x : Fin (k - 1),
      P.real (eventC2Between S (e ⟨x.1, Nat.lt_of_lt_of_le x.isLt (Nat.sub_le k 1)⟩).1
        (e ⟨x.1 + 1, Nat.lt_pred_iff.mp x.isLt⟩).1)) =
      ∏ x : Fin (k - 1),
        P.real (eventC2 S ((e ⟨x.1 + 1, Nat.lt_pred_iff.mp x.isLt⟩).1 -
          (e ⟨x.1, Nat.lt_of_lt_of_le x.isLt (Nat.sub_le k 1)⟩).1)) :=
    prod_congr rfl fun x _ ↦
      hshiftC2 _ _ (e.monotone (Fin.mk_le_mk.mpr (Nat.le_succ x.1)))
  rw [hC2_prod, hshiftD2 _ _ (Nat.le_of_lt (e ⟨k - 1, hk1⟩).2)]
  ring

private def validStepSet (k n : ℕ) : Finset (ℕ × (Fin (k - 1) → ℕ)) :=
  ((Finset.range n) ×ˢ Fintype.piFinset (fun _ : Fin (k - 1) ↦ Finset.Icc 1 (n - 1))).filter
    (fun p ↦ p.1 + ∑ i, p.2 i < n)

private lemma mem_validStepSet_iff {k n : ℕ} (p : ℕ × (Fin (k - 1) → ℕ)) :
    p ∈ validStepSet k n ↔ (∀ i : Fin (k - 1), 0 < p.2 i) ∧ p.1 + ∑ i, p.2 i < n := by
  simp only [validStepSet, mem_filter, mem_product, mem_range, Fintype.mem_piFinset, mem_Icc]
  refine ⟨fun ⟨⟨_, hb⟩, hs⟩ ↦ ⟨fun i ↦ by have := hb i; omega, hs⟩,
    fun ⟨hp, hs⟩ ↦ ⟨⟨by omega, fun i ↦ ⟨hp i, ?_⟩⟩, hs⟩⟩
  have hle := single_le_sum (f := p.2) (fun j _ ↦ Nat.zero_le _) (mem_univ i); omega

private lemma orderEmbedding_telescoping {k n : ℕ} (hk : 2 ≤ k) (e : Fin k ↪o Fin n) :
    (e ⟨0, by omega⟩).1 +
      ∑ i : Fin (k - 1), ((e ⟨i.1 + 1, by omega⟩).1 - (e ⟨i.1, by omega⟩).1) =
    (e ⟨k - 1, by omega⟩).1 := by
  have hind : ∀ m : ℕ, (hm : m < k) →
      (e ⟨0, by omega⟩).1 +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k - 1) ↦ i.1 < m),
          ((e ⟨i.1 + 1, by omega⟩).1 - (e ⟨i.1, by omega⟩).1) = (e ⟨m, hm⟩).1 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ihm =>
      have hfilt : (Finset.univ.filter fun i : Fin (k - 1) ↦ i.1 < m + 1) =
          insert ⟨m, by omega⟩ (Finset.univ.filter fun i : Fin (k - 1) ↦ i.1 < m) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [hfilt, sum_insert (by simp)]
      have hih := ihm (by omega)
      have hle : (e ⟨m, by omega⟩).1 ≤ (e ⟨m + 1, hm⟩).1 := e.monotone (Fin.mk_le_mk.mpr (by omega))
      change (e ⟨0, by omega⟩).1 + (((e ⟨m + 1, hm⟩).1 - (e ⟨m, by omega⟩).1) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k - 1) ↦ i.1 < m),
          ((e ⟨i.1 + 1, by omega⟩).1 - (e ⟨i.1, by omega⟩).1)) = (e ⟨m + 1, hm⟩).1
      omega
  have hall : (Finset.univ.filter fun i : Fin (k - 1) ↦ i.1 < k - 1) = univ := by ext i; simp
  simpa [hall] using hind (k - 1) (by omega)

private lemma integral_posRarelyVisitedEdgeSubsets_eq_sum_valid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∫ ω, (posRarelyVisitedEdgeSubsets S k n ω : ℝ) ∂P =
      ∑ p ∈ validStepSet k n,
        P.real (eventD1 S p.1) * (∏ i : Fin (k - 1), P.real (eventC2 S (p.2 i))) *
          P.real (eventD2 S 0 (n - (p.1 + ∑ i, p.2 i))) := by
  classical
  have hae : (fun ω ↦ (posRarelyVisitedEdgeSubsets S k n ω : ℝ)) =ᶠ[ae P]
      fun ω ↦ ∑ e : Fin k ↪o Fin n, (excursionChainEvent S hk e).indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [ae_unit_steps (P := P) (S := S) (x := 0)] with ω hω
    rw [posRarelyVisitedEdgeSubsets_eq_sum hω hk n, Nat.cast_sum]
    refine sum_congr rfl fun e _ ↦ ?_
    by_cases he : ω ∈ excursionChainEvent S hk e <;> simp [Set.indicator, he]
  have hmeas := IsSimpleSymmRandomWalkAt.measurable_step (P := P) (S := S) (x := 0)
  have hint_one (e : Fin k ↪o Fin n) :
      Integrable ((excursionChainEvent S hk e).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_excursionChainEvent hmeas hk e)
  have hint_sum : ∫ ω, (∑ e : Fin k ↪o Fin n,
      (excursionChainEvent S hk e).indicator (fun _ ↦ (1 : ℝ)) ω) ∂P =
      ∑ e : Fin k ↪o Fin n,
        ∫ ω, (excursionChainEvent S hk e).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    have haux : ∀ s : Finset (Fin k ↪o Fin n),
        (∫ ω, (∑ e ∈ s, (excursionChainEvent S hk e).indicator (fun _ ↦ (1 : ℝ)) ω) ∂P =
          ∑ e ∈ s, ∫ ω, (excursionChainEvent S hk e).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) ∧
        Integrable (fun ω ↦
          ∑ e ∈ s, (excursionChainEvent S hk e).indicator (fun _ ↦ (1 : ℝ)) ω) P := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hsum_fn : (fun ω ↦ ∑ e ∈ insert a s,
            (excursionChainEvent S hk e).indicator (fun _ ↦ (1 : ℝ)) ω) =
            fun ω ↦ (excursionChainEvent S hk a).indicator (fun _ ↦ (1 : ℝ)) ω +
              ∑ e ∈ s, (excursionChainEvent S hk e).indicator (fun _ ↦ (1 : ℝ)) ω := by
          ext ω; exact sum_insert ha
        rw [hsum_fn, integral_add (hint_one a) ih.2, sum_insert ha, ih.1]
        exact ⟨rfl, (hint_one a).add ih.2⟩
    exact (haux univ).1
  rw [integral_congr_ae hae, hint_sum]
  have hpi : ∀ e : Fin k ↪o Fin n,
      (∫ ω, (excursionChainEvent S hk e).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) =
        P.real (excursionChainEvent S hk e) := fun e ↦
    integral_indicator_one (measurableSet_excursionChainEvent hmeas hk e)
  simp_rw [hpi, probReal_excursionChainEvent hk]
  have hk0 : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_two hk
  have hk1 : k - 1 < k := Nat.sub_lt hk0 Nat.zero_lt_one
  refine sum_bij (fun (e : Fin k ↪o Fin n) _ ↦
      ((e ⟨0, hk0⟩).1, fun i : Fin (k - 1) ↦
        (e ⟨i.1 + 1, Nat.lt_pred_iff.mp i.isLt⟩).1 -
          (e ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le k 1)⟩).1)) ?_ ?_ ?_ ?_
  · intro e _
    rw [mem_validStepSet_iff]
    refine ⟨fun i ↦ ?_, by rw [orderEmbedding_telescoping hk e]; exact (e ⟨k - 1, hk1⟩).2⟩
    have hi0 : (⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le k 1)⟩ : Fin k) <
        ⟨i.1 + 1, Nat.lt_pred_iff.mp i.isLt⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)
    exact Nat.sub_pos_of_lt (e.lt_iff_lt.mpr hi0)
  · intro e₁ _ e₂ _ heq
    have h0 : (e₁ ⟨0, hk0⟩).1 = (e₂ ⟨0, hk0⟩).1 := congrArg Prod.fst heq
    have hd (i : Fin (k - 1)) :
        (e₁ ⟨i.1 + 1, Nat.lt_pred_iff.mp i.isLt⟩).1 -
          (e₁ ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le k 1)⟩).1 =
        (e₂ ⟨i.1 + 1, Nat.lt_pred_iff.mp i.isLt⟩).1 -
          (e₂ ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le k 1)⟩).1 :=
      congrFun (congrArg Prod.snd heq) i
    have hind : ∀ m : ℕ, (hm : m < k) → (e₁ ⟨m, hm⟩).1 = (e₂ ⟨m, hm⟩).1 := by
      intro m hm
      induction m with
      | zero => exact h0
      | succ m ihm =>
        have h1 := ihm (Nat.lt_of_succ_lt hm)
        have hm1 : m < k - 1 := Nat.lt_pred_iff.mpr hm
        have h2 : (e₁ ⟨m + 1, hm⟩).1 - (e₁ ⟨m, Nat.lt_of_succ_lt hm⟩).1 =
            (e₂ ⟨m + 1, hm⟩).1 - (e₂ ⟨m, Nat.lt_of_succ_lt hm⟩).1 := by
          simpa using hd ⟨m, hm1⟩
        have hle1 : (e₁ ⟨m, Nat.lt_of_succ_lt hm⟩).1 ≤ (e₁ ⟨m + 1, hm⟩).1 :=
          e₁.monotone (Fin.mk_le_mk.mpr (Nat.le_succ m))
        have hle2 : (e₂ ⟨m, Nat.lt_of_succ_lt hm⟩).1 ≤ (e₂ ⟨m + 1, hm⟩).1 :=
          e₂.monotone (Fin.mk_le_mk.mpr (Nat.le_succ m))
        omega
    ext i; exact hind i.1 i.2
  · intro p hp
    rw [mem_validStepSet_iff] at hp
    let pos (m : ℕ) : ℕ :=
      p.1 + ∑ i ∈ Finset.univ.filter (fun i : Fin (k - 1) ↦ i.1 < m), p.2 i
    have hpos_succ (m : ℕ) (hm : m < k - 1) : pos (m + 1) = pos m + p.2 ⟨m, hm⟩ := by
      dsimp [pos]
      have hfilt : (Finset.univ.filter fun i : Fin (k - 1) ↦ i.1 < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter fun i : Fin (k - 1) ↦ i.1 < m) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [hfilt, sum_insert (by simp)]; ring
    have hpos_lt (m : ℕ) (hm : m < k) : pos m < n :=
      lt_of_le_of_lt (by dsimp [pos]; gcongr; exact filter_subset _ _) hp.2
    have hpos_mono : StrictMono (fun i : Fin k ↦ (⟨pos i.1, hpos_lt i.1 i.2⟩ : Fin n)) :=
      strictMono_fin_of_lt_succ fun i hi ↦ by
        change pos i < pos (i + 1)
        rw [hpos_succ i (Nat.lt_pred_iff.mpr hi)]
        exact Nat.lt_add_of_pos_right (hp.1 ⟨i, Nat.lt_pred_iff.mpr hi⟩)
    refine ⟨OrderEmbedding.ofStrictMono _ hpos_mono, mem_univ _, Prod.ext ?_ (funext fun i ↦ ?_)⟩
    · simp [pos]
    · simp only [OrderEmbedding.coe_ofStrictMono]
      rw [hpos_succ i.1 i.isLt, Nat.add_sub_cancel_left]
  · intro e _; rw [orderEmbedding_telescoping hk e]

private lemma sum_piFinset_const_prod (d : ℕ) (S₀ : Finset ℕ) (g : ℕ → ℝ) :
    ∑ y ∈ Fintype.piFinset (fun _ : Fin d ↦ S₀), ∏ i : Fin d, g (y i) =
      (∑ x ∈ S₀, g x) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ']
    refine (sum_bij (s := Fintype.piFinset (fun _ : Fin (d + 1) ↦ S₀))
      (t := S₀ ×ˢ Fintype.piFinset (fun _ : Fin d ↦ S₀))
      (g := fun p ↦ g p.1 * ∏ i : Fin d, g (p.2 i))
      (fun (y : Fin (d + 1) → ℕ) _ ↦ (y 0, fun i : Fin d ↦ y i.succ))
      ?_ ?_ ?_ ?_).trans ?_
    · intro y hy
      simp only [Fintype.mem_piFinset, mem_product] at hy ⊢; exact ⟨hy 0, fun i ↦ hy i.succ⟩
    · intro y₁ _ y₂ _ h
      ext i; exact Fin.cases (congrArg Prod.fst h) (congrFun (congrArg Prod.snd h)) i
    · intro ⟨x, y'⟩ hxy
      simp only [mem_product, Fintype.mem_piFinset] at hxy
      refine ⟨Fin.cons x y', Fintype.mem_piFinset.mpr fun i ↦ Fin.cases hxy.1 hxy.2 i, by
        ext <;> simp⟩
    · intro y _; rw [Fin.prod_univ_succ]
    · rw [Finset.sum_product]; dsimp only; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ih]

/-- Convolution upper bound for `𝔼[α⁺_k(n)]` in terms of `∑_{y=1}^{n-1} ℙ(C₂(y))`. -/
theorem integral_posRarelyVisitedEdgeSubsets_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ r ∈ Finset.Icc 1 (n - 1),
      ∑ j ∈ Finset.Iic (n - 1 - r), P.real (eventD1 S j) * P.real (eventD2 S 0 (n - j - r)) ≤ C) :
    ∫ ω, (posRarelyVisitedEdgeSubsets S k n ω : ℝ) ∂P ≤
      C * (∑ y ∈ Finset.Icc 1 (n - 1), P.real (eventC2 S y)) ^ (k - 1) := by
  rw [integral_posRarelyVisitedEdgeSubsets_eq_sum_valid hk n]
  let Yset := Fintype.piFinset (fun _ : Fin (k - 1) ↦ Finset.Icc 1 (n - 1))
  have hmaps : ∀ p ∈ validStepSet k n, (∑ i : Fin (k - 1), p.2 i) ∈ Finset.Icc (k - 1) (n - 1) := by
    intro p hp; rw [mem_validStepSet_iff] at hp; rw [mem_Icc]
    refine ⟨?_, by omega⟩
    calc k - 1 = ∑ _ : Fin (k - 1), 1 := by simp
      _ ≤ ∑ i : Fin (k - 1), p.2 i := sum_le_sum fun i _ ↦ hp.1 i
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber (r : ℕ) (hr : r ∈ Finset.Icc (k - 1) (n - 1)) :
      (∑ p ∈ (validStepSet k n).filter (fun p ↦ ∑ i, p.2 i = r),
        P.real (eventD1 S p.1) * (∏ i : Fin (k - 1), P.real (eventC2 S (p.2 i))) *
          P.real (eventD2 S 0 (n - (p.1 + ∑ i, p.2 i)))) ≤
      C * ∑ y ∈ Yset.filter (fun y ↦ ∑ i, y i = r),
        ∏ i : Fin (k - 1), P.real (eventC2 S (y i)) := by
    have hfilt_eq : (validStepSet k n).filter (fun p ↦ ∑ i, p.2 i = r) =
        (Finset.Iic (n - 1 - r)) ×ˢ (Yset.filter (fun y ↦ ∑ i, y i = r)) := by
      ext ⟨j, y⟩
      simp only [mem_filter, mem_validStepSet_iff, mem_product, mem_Iic, Yset,
        Fintype.mem_piFinset, mem_Icc]
      refine ⟨fun ⟨⟨hypos, hsum⟩, rfl⟩ ↦ ⟨by omega, ⟨fun i ↦ ⟨hypos i, ?_⟩, rfl⟩⟩,
        fun ⟨hj, ⟨hy, rfl⟩⟩ ↦ ⟨⟨fun i ↦ (hy i).1, by have := (mem_Icc.mp hr).2; omega⟩, rfl⟩⟩
      have hle := single_le_sum (f := y) (fun m _ ↦ Nat.zero_le _) (mem_univ i); omega
    rw [hfilt_eq, Finset.sum_product_right]
    have hrew : ∀ y ∈ Yset.filter (fun y ↦ ∑ i, y i = r),
        (∑ j ∈ Finset.Iic (n - 1 - r),
          P.real (eventD1 S j) * (∏ i : Fin (k - 1), P.real (eventC2 S (y i))) *
            P.real (eventD2 S 0 (n - (j + ∑ i, y i)))) =
        (∑ j ∈ Finset.Iic (n - 1 - r),
          P.real (eventD1 S j) * P.real (eventD2 S 0 (n - j - r))) *
          (∏ i : Fin (k - 1), P.real (eventC2 S (y i))) := by
      intro y hy; rw [Finset.sum_mul]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [(mem_filter.mp hy).2, show n - (j + r) = n - j - r by omega]; ring
    rw [sum_congr rfl hrew, Finset.mul_sum]
    refine sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right
      (hC r (mem_Icc.mpr ⟨by have := (mem_Icc.mp hr).1; omega, (mem_Icc.mp hr).2⟩))
      (prod_nonneg fun i _ ↦ measureReal_nonneg)
  have hfib_le : ∑ r ∈ Finset.Icc (k - 1) (n - 1),
      ∑ y ∈ Yset.filter (fun y ↦ ∑ i, y i = r), ∏ i : Fin (k - 1), P.real (eventC2 S (y i)) ≤
      ∑ y ∈ Yset, ∏ i : Fin (k - 1), P.real (eventC2 S (y i)) := by
    have hrew_fib : ∀ r ∈ Finset.Icc (k - 1) (n - 1),
        (∑ y ∈ Yset.filter (fun y ↦ ∑ i, y i = r), ∏ i : Fin (k - 1), P.real (eventC2 S (y i))) =
        ∑ y ∈ (Yset.filter (fun y ↦ ∑ i, y i ≤ n - 1)).filter (fun y ↦ ∑ i, y i = r),
          ∏ i : Fin (k - 1), P.real (eventC2 S (y i)) := by
      intro r hr; congr 1; ext y; simp only [mem_filter]
      exact ⟨fun ⟨hy, hsum⟩ ↦ ⟨⟨hy, by have := (mem_Icc.mp hr).2; omega⟩, hsum⟩,
        fun ⟨⟨hy, _⟩, hsum⟩ ↦ ⟨hy, hsum⟩⟩
    rw [sum_congr rfl hrew_fib,
      Finset.sum_fiberwise_of_maps_to (g := fun y : Fin (k - 1) → ℕ ↦ ∑ i, y i)
        (t := Finset.Icc (k - 1) (n - 1)) fun y hy ↦ ?_]
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
        prod_nonneg fun _ _ ↦ measureReal_nonneg
    · simp only [mem_filter, Yset, Fintype.mem_piFinset, mem_Icc] at hy; rw [mem_Icc]
      refine ⟨?_, hy.2⟩
      calc k - 1 = ∑ _ : Fin (k - 1), 1 := by simp
        _ ≤ ∑ i : Fin (k - 1), y i := sum_le_sum fun i _ ↦ (hy.1 i).1
  calc ∑ r ∈ Finset.Icc (k - 1) (n - 1),
        ∑ p ∈ (validStepSet k n).filter (fun p ↦ ∑ i, p.2 i = r),
          P.real (eventD1 S p.1) * (∏ i : Fin (k - 1), P.real (eventC2 S (p.2 i))) *
            P.real (eventD2 S 0 (n - (p.1 + ∑ i, p.2 i)))
    _ ≤ ∑ r ∈ Finset.Icc (k - 1) (n - 1),
        C * ∑ y ∈ Yset.filter (fun y ↦ ∑ i, y i = r),
          ∏ i : Fin (k - 1), P.real (eventC2 S (y i)) := sum_le_sum hfiber
    _ = C * ∑ r ∈ Finset.Icc (k - 1) (n - 1),
          ∑ y ∈ Yset.filter (fun y ↦ ∑ i, y i = r),
            ∏ i : Fin (k - 1), P.real (eventC2 S (y i)) := by rw [Finset.mul_sum]
    _ ≤ C * ∑ y ∈ Yset, ∏ i : Fin (k - 1), P.real (eventC2 S (y i)) :=
      mul_le_mul_of_nonneg_left hfib_le hC0
    _ = C * (∑ y ∈ Finset.Icc 1 (n - 1), P.real (eventC2 S y)) ^ (k - 1) := by
      congr 1; dsimp only [Yset]
      exact sum_piFinset_const_prod (k - 1) (Finset.Icc 1 (n - 1)) (fun y ↦ P.real (eventC2 S y))

/-- Truncated convolution lower bound for `𝔼[α⁺_k(n)]` when `(k - 1) * M ≤ n / 3`. -/
theorem integral_posRarelyVisitedEdgeSubsets_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    {k n M : ℕ} (hk : 2 ≤ k) (hn1 : 1 ≤ n) (hMk : (k - 1) * M ≤ n / 3)
    {C' : ℝ}
    (hC' : ∀ r ∈ Finset.Icc 1 (n / 3),
      C' ≤ ∑ j ∈ Finset.Iic (n / 3), P.real (eventD1 S j) * P.real (eventD2 S 0 (n - j - r))) :
    C' * (∑ y ∈ Finset.Icc 1 M, P.real (eventC2 S y)) ^ (k - 1) ≤
      ∫ ω, (posRarelyVisitedEdgeSubsets S k n ω : ℝ) ∂P := by
  rw [integral_posRarelyVisitedEdgeSubsets_eq_sum_valid hk n]
  let Ylow := Fintype.piFinset (fun _ : Fin (k - 1) ↦ Finset.Icc 1 M)
  let Slow := (Finset.Iic (n / 3)) ×ˢ Ylow
  have hsub : Slow ⊆ validStepSet k n := by
    intro ⟨j, y⟩ hp; rw [mem_validStepSet_iff]
    simp only [Slow, mem_product, mem_Iic, Ylow, Fintype.mem_piFinset, mem_Icc] at hp
    have hsum_le : ∑ i : Fin (k - 1), y i ≤ n / 3 := by
      calc ∑ i : Fin (k - 1), y i ≤ ∑ _ : Fin (k - 1), M := sum_le_sum fun i _ ↦ (hp.2 i).2
        _ = (k - 1) * M := by simp
        _ ≤ n / 3 := hMk
    dsimp only; refine ⟨fun i ↦ (hp.2 i).1, by omega⟩
  calc C' * (∑ y ∈ Finset.Icc 1 M, P.real (eventC2 S y)) ^ (k - 1)
    _ = ∑ y ∈ Ylow, C' * ∏ i : Fin (k - 1), P.real (eventC2 S (y i)) := by
      rw [← sum_piFinset_const_prod (k - 1) (Finset.Icc 1 M) (fun y ↦ P.real (eventC2 S y)),
        Finset.mul_sum]
    _ ≤ ∑ y ∈ Ylow, (∑ j ∈ Finset.Iic (n / 3),
          P.real (eventD1 S j) * P.real (eventD2 S 0 (n - j - ∑ i, y i))) *
          (∏ i : Fin (k - 1), P.real (eventC2 S (y i))) := by
      refine sum_le_sum fun y hy ↦ ?_
      simp only [Ylow, Fintype.mem_piFinset, mem_Icc] at hy
      have hr1 : 1 ≤ ∑ i : Fin (k - 1), y i := by
        calc 1 ≤ k - 1 := by omega
          _ = ∑ _ : Fin (k - 1), 1 := by simp
          _ ≤ ∑ i : Fin (k - 1), y i := sum_le_sum fun i _ ↦ (hy i).1
      have hr2 : ∑ i : Fin (k - 1), y i ≤ n / 3 := by
        calc ∑ i : Fin (k - 1), y i ≤ ∑ _ : Fin (k - 1), M := sum_le_sum fun i _ ↦ (hy i).2
          _ = (k - 1) * M := by simp
          _ ≤ n / 3 := hMk
      exact mul_le_mul_of_nonneg_right (hC' _ (mem_Icc.mpr ⟨hr1, hr2⟩))
        (prod_nonneg fun i _ ↦ measureReal_nonneg)
    _ = ∑ p ∈ Slow,
          P.real (eventD1 S p.1) * (∏ i : Fin (k - 1), P.real (eventC2 S (p.2 i))) *
            P.real (eventD2 S 0 (n - (p.1 + ∑ i, p.2 i))) := by
      rw [Finset.sum_product_right]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_mul]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [show n - (j + ∑ i, y i) = n - j - ∑ i, y i by omega]; ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
      mul_nonneg (mul_nonneg measureReal_nonneg (prod_nonneg fun i _ ↦ measureReal_nonneg))
        measureReal_nonneg

end BlockFactorization

end Papers.arxiv_2310_16657

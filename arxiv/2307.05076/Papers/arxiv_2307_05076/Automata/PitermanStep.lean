module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.Automata.Piterman

/-!
# Safra–Piterman Step Invariants and Priority Decoding

Proves preservation of `PitermanTree.Valid` under `pitermanStep`, exact characterization of
`pitLoc3`, `pitAlive`, `pitRank`/`pitInvRank`, successor node labels `pitermanStep_inLabel_iff`,
and priority-decoding lemmas connecting `(pitermanStep B T a).prio` to liveness and greening.

## Main results

* `Papers.arxiv_2307_05076.pitAlive_iff`: survival iff nonempty and no green proper ancestor.
* `Papers.arxiv_2307_05076.pitermanStep_valid`: preservation of `PitermanTree.Valid`.
* `Papers.arxiv_2307_05076.pitermanStep_inLabel_iff`: exact successor labels under `pitRank`.
-/

namespace Papers.arxiv_2307_05076

public section

/-! ### Micro-Step 3 (`pitLoc3` and `pitAlive`) -/

theorem pitLoc3_of_sentinel {A : ℕ} (B : NBW A) {T : PitermanTree B.numStates} (hT : T.Valid)
    (a : Fin A) (q' : Fin B.numStates) (hs : pitLoc2 B T a q' = 2 * B.numStates) :
    pitLoc3 B T a q' = 2 * B.numStates := by
  have hk := hT.1
  rw [pitLoc3_eq]
  have hnot : ¬ (pitLoc2 B T a q' < 2 * T.k) := by omega
  simp [hnot]

theorem pitLoc3_spec {A : ℕ} (B : NBW A) {T : PitermanTree B.numStates} (hT : T.Valid)
    (a : Fin A) (q' : Fin B.numStates) (hv : pitLoc2 B T a q' < 2 * T.k) :
    let v := pitLoc2 B T a q'
    let w := pitLoc3 B T a q'
    w < 2 * T.k ∧
    isAncFn (pitPar1 T) (2 * T.k) w v = true ∧
    (∀ y < w, isAncFn (pitPar1 T) (2 * T.k) y w = true → pitGreen B T a y = false) ∧
    (pitGreen B T a w = true ∨ (w = v ∧ pitGreen B T a w = false)) := by
  dsimp only
  rw [pitLoc3_eq]
  simp only [hv, ↓reduceIte]
  cases hf : (List.range (2 * T.k)).find?
      (fun x => isAncFn (pitPar1 T) (2 * T.k) x (pitLoc2 B T a q') && pitGreen B T a x) with
  | none =>
    simp only [Option.getD_none]
    have hnone := List.find?_eq_none.mp hf
    have hng : ∀ y < 2 * T.k, isAncFn (pitPar1 T) (2 * T.k) y (pitLoc2 B T a q') = true →
        pitGreen B T a y = false := by
      intro y hy hanc
      have hne := hnone y (List.mem_range.mpr hy)
      cases hg : pitGreen B T a y
      · rfl
      · simp [hanc, hg] at hne
    refine ⟨hv, isAncFn_self _ _ _, fun y hy hanc => hng y (hy.trans hv) hanc,
      Or.inr ⟨trivial, hng _ hv (isAncFn_self _ _ _)⟩⟩
  | some w =>
    simp only [Option.getD_some]
    have hwLt : w < 2 * T.k := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true] at hpred
    refine ⟨hwLt, hpred.1, fun y hy hanc => ?_, Or.inl hpred.2⟩
    obtain ⟨_, idx, _, hwEq, hfirst⟩ := List.find?_eq_some_iff_getElem.mp hf
    have hidxEq : idx = w := by simpa [List.getElem_range] using hwEq
    have hyNeg := hfirst y (by omega)
    simp only [List.getElem_range] at hyNeg
    have hancv := isAncFn_trans hT.pitPar1_zero hT.pitPar1_dec (hy.trans hwLt) hwLt hv hanc hpred.1
    cases hg : pitGreen B T a y
    · rfl
    · simp [hancv, hg] at hyNeg

theorem pitLoc3_lt_or_sentinel {A : ℕ} (B : NBW A) {T : PitermanTree B.numStates} (hT : T.Valid)
    (a : Fin A) (q' : Fin B.numStates) :
    pitLoc3 B T a q' < 2 * T.k ∨ pitLoc3 B T a q' = 2 * B.numStates := by
  rcases pitLoc2_lt_or_sentinel B hT a q' with hlt | hs
  · left; exact (pitLoc3_spec B hT a q' hlt).1
  · right; exact pitLoc3_of_sentinel B hT a q' hs

theorem pitAlive_iff {A : ℕ} (B : NBW A) {T : PitermanTree B.numStates} (hT : T.Valid)
    (a : Fin A) {x : ℕ} (hx : x < 2 * T.k) :
    pitAlive B T a x = true ↔
      pitNonempty2 B T a x = true ∧
      ∀ y < x, isAncFn (pitPar1 T) (2 * T.k) y x = true → pitGreen B T a y = false := by
  constructor
  · intro hal
    simp only [pitAlive_eq, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_finRange, true_and, beq_iff_eq] at hal
    obtain ⟨_, q', hq'⟩ := hal
    have hv : pitLoc2 B T a q' < 2 * T.k := by
      rcases pitLoc2_lt_or_sentinel B hT a q' with hlt | hs
      · exact hlt
      · have := pitLoc3_of_sentinel B hT a q' hs
        have hk := hT.1; omega
    obtain ⟨_, hanc, hmin, _⟩ := pitLoc3_spec B hT a q' hv
    rw [hq'] at hanc hmin
    refine ⟨?_, hmin⟩
    simp only [pitNonempty2_eq, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_finRange, true_and]
    exact ⟨hx, q', hanc⟩
  · rintro ⟨hne, hmin⟩
    simp only [pitAlive_eq, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_finRange, true_and, beq_iff_eq]
    refine ⟨hx, ?_⟩
    cases hgx : pitGreen B T a x with
    | true =>
      simp only [pitNonempty2_eq, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.mem_finRange, true_and] at hne
      obtain ⟨_, q', hancx⟩ := hne
      have hv : pitLoc2 B T a q' < 2 * T.k := by
        rcases pitLoc2_lt_or_sentinel B hT a q' with hlt | hs
        · exact hlt
        · have hk := hT.1
          rw [hs, isAncFn_of_ge hx (by omega)] at hancx; cases hancx
      obtain ⟨hwLt, hwAnc, hwMin, hwCase⟩ := pitLoc3_spec B hT a q' hv
      refine ⟨q', ?_⟩
      set w := pitLoc3 B T a q'
      rcases isAncFn_comparable hT.pitPar1_zero hT.pitPar1_dec hwLt hx hv hwAnc hancx with
        hwx | hxw
      · have hle := isAncFn_le hT.pitPar1_zero hT.pitPar1_dec hwLt hx hwx
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rfl
        · rcases hwCase with hgw | ⟨hwv, _⟩
          · have := hmin w hlt hwx; rw [hgw] at this; cases this
          · have hle2 := isAncFn_le hT.pitPar1_zero hT.pitPar1_dec hx hv hancx; omega
      · have hle := isAncFn_le hT.pitPar1_zero hT.pitPar1_dec hx hwLt hxw
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rfl
        · have := hwMin x hlt hxw; rw [hgx] at this; cases this
    | false =>
      have hEx : ∃ q' : Fin B.numStates, pitLoc2 B T a q' = x := by
        by_contra hno
        push Not at hno
        have hall : (List.finRange B.numStates).all (fun q' => pitLoc2 B T a q' != x) = true := by
          rw [List.all_eq_true]
          intro q' _; simp [hno q']
        have : pitGreen B T a x = true := by simp [pitGreen_eq, hne, hall]
        rw [hgx] at this; cases this
      obtain ⟨q', hq'⟩ := hEx
      have hv : pitLoc2 B T a q' < 2 * T.k := by omega
      obtain ⟨hwLt, hwAnc, _, hwCase⟩ := pitLoc3_spec B hT a q' hv
      refine ⟨q', ?_⟩
      rw [hq'] at hwAnc
      have hle := isAncFn_le hT.pitPar1_zero hT.pitPar1_dec hwLt hx hwAnc
      rcases eq_or_lt_of_le hle with hEq | hlt
      · exact hEq
      · rcases hwCase with hgw | ⟨hwv, _⟩
        · have := hmin _ hlt hwAnc; rw [hgw] at this; cases this
        · omega

theorem pitAlive_of_isAnc {A : ℕ} (B : NBW A) {T : PitermanTree B.numStates} (hT : T.Valid)
    (a : Fin A) {x y : ℕ} (hx : x < 2 * T.k) (hy : y < 2 * T.k)
    (hal : pitAlive B T a x = true) (hanc : isAncFn (pitPar1 T) (2 * T.k) y x = true) :
    pitAlive B T a y = true := by
  rw [pitAlive_iff B hT a hx] at hal
  rw [pitAlive_iff B hT a hy]
  obtain ⟨hne, hmin⟩ := hal
  refine ⟨?_, fun z hz hzy => ?_⟩
  · simp only [pitNonempty2_eq, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_finRange, true_and] at hne ⊢
    obtain ⟨_, q', hxq⟩ := hne
    have hv : pitLoc2 B T a q' < 2 * T.k := by
      rcases pitLoc2_lt_or_sentinel B hT a q' with hlt | hs
      · exact hlt
      · have hk := hT.1; rw [hs, isAncFn_of_ge hx (by omega)] at hxq; cases hxq
    exact ⟨hy, q', isAncFn_trans hT.pitPar1_zero hT.pitPar1_dec hy hx hv hanc hxq⟩
  · have hyx := isAncFn_le hT.pitPar1_zero hT.pitPar1_dec hy hx hanc
    exact hmin z (lt_of_lt_of_le hz hyx)
      (isAncFn_trans hT.pitPar1_zero hT.pitPar1_dec (hz.trans hy) hy hx hzy hanc)

theorem isAncFn_pitLoc3_iff {A : ℕ} (B : NBW A) {T : PitermanTree B.numStates} (hT : T.Valid)
    (a : Fin A) {x : ℕ} (hx : x < 2 * T.k) (hal : pitAlive B T a x = true)
    (q' : Fin B.numStates) :
    isAncFn (pitPar1 T) (2 * T.k) x (pitLoc3 B T a q') = true ↔
      isAncFn (pitPar1 T) (2 * T.k) x (pitLoc2 B T a q') = true := by
  rcases pitLoc2_lt_or_sentinel B hT a q' with hv | hs
  · obtain ⟨hwLt, hwAnc, _, hwCase⟩ := pitLoc3_spec B hT a q' hv
    constructor
    · intro hxw
      exact isAncFn_trans hT.pitPar1_zero hT.pitPar1_dec hx hwLt hv hxw hwAnc
    · intro hxv
      rcases isAncFn_comparable hT.pitPar1_zero hT.pitPar1_dec hx hwLt hv hxv hwAnc with
        hxw | hwx
      · exact hxw
      · have hle := isAncFn_le hT.pitPar1_zero hT.pitPar1_dec hwLt hx hwx
        rcases eq_or_lt_of_le hle with hEq | hlt
        · rw [hEq]; exact isAncFn_self _ _ _
        · rcases hwCase with hgw | ⟨hwv, _⟩
          · have hmin := (pitAlive_iff B hT a hx).mp hal |>.2
            have := hmin _ hlt hwx; rw [hgw] at this; cases this
          · have hle2 := isAncFn_le hT.pitPar1_zero hT.pitPar1_dec hx hv hxv; omega
  · have h3 := pitLoc3_of_sentinel B hT a q' hs
    have hk := hT.1
    rw [hs, h3, isAncFn_of_ge hx (by omega)]

/-! ### Micro-Step 5 (`pitRank` and `pitInvRank` Order-Preserving Compaction) -/

theorem pitRank_zero {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A) :
    pitRank B T a 0 = 0 := rfl

theorem pitRank_succ {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A) (x : ℕ) :
    pitRank B T a (x + 1) = pitRank B T a x + if pitAlive B T a x then 1 else 0 := by
  rw [pitRank_eq, pitRank_eq, List.range_succ, List.filter_append, List.length_append]
  cases hal : pitAlive B T a x <;> simp [hal]

theorem pitRank_mono {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    {x y : ℕ} (hxy : x ≤ y) : pitRank B T a x ≤ pitRank B T a y := by
  induction y with
  | zero => rw [Nat.eq_zero_of_le_zero hxy]
  | succ y ih =>
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · rw [pitRank_succ]; have := ih (by omega); omega

theorem pitRank_strictMono {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    {x y : ℕ} (hxy : x < y) (hal : pitAlive B T a x = true) :
    pitRank B T a x < pitRank B T a y := by
  have h1 : pitRank B T a x + 1 ≤ pitRank B T a (x + 1) := by
    rw [pitRank_succ, hal]; simp
  have h2 : pitRank B T a (x + 1) ≤ pitRank B T a y := pitRank_mono B T a hxy
  omega

theorem pitRank_le {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A) (x : ℕ) :
    pitRank B T a x ≤ x := by
  induction x with
  | zero => exact le_rfl
  | succ x ih => rw [pitRank_succ]; split_ifs <;> omega

theorem pitRank_eq_self_iff {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (x : ℕ) : pitRank B T a x = x ↔ ∀ y < x, pitAlive B T a y = true := by
  induction x with
  | zero => simp [pitRank_zero]
  | succ x ih =>
    rw [pitRank_succ]
    have hle := pitRank_le B T a x
    constructor
    · intro h y hy
      cases hal : pitAlive B T a x
      · simp [hal] at h; omega
      · simp only [hal, ↓reduceIte] at h
        have hrx : pitRank B T a x = x := by omega
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
        · exact ih.mp hrx y hlt
        · exact hal
    · intro hall
      have hrx : pitRank B T a x = x := ih.mpr fun y hy => hall y (Nat.lt_succ_of_lt hy)
      have hal : pitAlive B T a x = true := hall x (Nat.lt_succ_self x)
      simp [hrx, hal]

theorem pitRank_lt_k' {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    {x : ℕ} (hx : x < 2 * T.k) (hal : pitAlive B T a x = true) :
    pitRank B T a x < pitRank B T a (2 * T.k) :=
  pitRank_strictMono B T a hx hal

theorem pitRank_inj {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    {x y : ℕ} (hx : pitAlive B T a x = true) (hy : pitAlive B T a y = true)
    (heq : pitRank B T a x = pitRank B T a y) : x = y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact (ne_of_lt (pitRank_strictMono B T a hlt hx) heq).elim
  · rfl
  · exact (ne_of_gt (pitRank_strictMono B T a hgt hy) heq).elim

theorem exists_pitRank_eq {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A) :
    ∀ n v', v' < pitRank B T a n → ∃ x < n, pitAlive B T a x = true ∧ pitRank B T a x = v' := by
  intro n
  induction n with
  | zero => intro v' hv'; simp [pitRank_zero] at hv'
  | succ n ih =>
    intro v' hv'
    rw [pitRank_succ] at hv'
    by_cases hlt : v' < pitRank B T a n
    · obtain ⟨x, hxn, hal, hr⟩ := ih v' hlt
      exact ⟨x, Nat.lt_succ_of_lt hxn, hal, hr⟩
    · cases hal : pitAlive B T a n
      · simp [hal] at hv'; omega
      · simp only [hal, ↓reduceIte] at hv'
        exact ⟨n, Nat.lt_succ_self n, hal, by omega⟩

theorem pitInvRank_spec {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    {v' : ℕ} (hv' : v' < pitRank B T a (2 * T.k)) :
    pitInvRank B T a v' < 2 * T.k ∧
    pitAlive B T a (pitInvRank B T a v') = true ∧
    pitRank B T a (pitInvRank B T a v') = v' := by
  obtain ⟨x, hx, halx, hrx⟩ := exists_pitRank_eq B T a (2 * T.k) v' hv'
  rw [pitInvRank_eq]
  cases hf : (List.range (2 * T.k)).find?
      (fun y => pitAlive B T a y && (pitRank B T a y == v')) with
  | none =>
    have hnone := List.find?_eq_none.mp hf x (List.mem_range.mpr hx)
    simp [halx, hrx] at hnone
  | some y =>
    simp only [Option.getD_some]
    have hyLt : y < 2 * T.k := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    exact ⟨hyLt, hpred.1, hpred.2⟩

theorem pitInvRank_pitRank {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    {x : ℕ} (hx : x < 2 * T.k) (hal : pitAlive B T a x = true) :
    pitInvRank B T a (pitRank B T a x) = x := by
  have hlt := pitRank_lt_k' B T a hx hal
  obtain ⟨_, haly, hry⟩ := pitInvRank_spec B T a hlt
  exact pitRank_inj B T a haly hal hry

theorem pitInvRank_zero {A : ℕ} (B : NBW A) {T : PitermanTree B.numStates} (hT : T.Valid)
    (a : Fin A) (hpos : 0 < pitRank B T a (2 * T.k)) :
    pitInvRank B T a 0 = 0 := by
  obtain ⟨x, hx, halx, _⟩ := exists_pitRank_eq B T a (2 * T.k) 0 hpos
  have hal0 : pitAlive B T a 0 = true :=
    pitAlive_of_isAnc B hT a hx (by omega) halx
      (isAncFn_zero hT.pitPar1_zero hT.pitPar1_dec hx)
  have hr0 : pitRank B T a 0 = 0 := pitRank_zero B T a
  rw [← hr0]
  exact pitInvRank_pitRank B T a (by omega) hal0

/-! ### Preservation of `PitermanTree.Valid` and Successor Labels -/

theorem pitermanStep_valid {A : ℕ} (B : NBW A) {T : PitermanTree B.numStates} (hT : T.Valid)
    (a : Fin A) : (pitermanStep B T a).Valid := by
  have hbdd := pitermanStep_bounded B T a hT.1
  refine ⟨hbdd.1, fun v' => ?_, fun q' => ?_, fun v' hv' => ?_, hbdd.2.2.2⟩
  · rw [pitermanStep_k, pitermanStep_parent]
    split_ifs with h
    · obtain ⟨hxLt, hxAl, hxRk⟩ := pitInvRank_spec B T a h.2
      have hxPos : 0 < pitInvRank B T a v'.val := by
        by_contra h0
        have hx0 : pitInvRank B T a v'.val = 0 := by omega
        rw [hx0, pitRank_zero] at hxRk
        omega
      have hpLt : pitPar1 T (pitInvRank B T a v'.val) < pitInvRank B T a v'.val :=
        hT.pitPar1_dec _ hxPos hxLt
      have hpAnc : isAncFn (pitPar1 T) (2 * T.k) (pitPar1 T (pitInvRank B T a v'.val))
          (pitInvRank B T a v'.val) = true :=
        (isAncFn_eq_true_iff hT.pitPar1_zero hT.pitPar1_dec (hpLt.trans hxLt) hxLt).mpr
          (Or.inr ⟨hxPos, isAncFn_self _ _ _⟩)
      have hpAl : pitAlive B T a (pitPar1 T (pitInvRank B T a v'.val)) = true :=
        pitAlive_of_isAnc B hT a hxLt (hpLt.trans hxLt) hxAl hpAnc
      have hstrict := pitRank_strictMono B T a hpLt hpAl
      omega
    · rfl
  · rw [pitermanStep_k, pitermanStep_loc]
    split_ifs with h
    · left
      have hal : pitAlive B T a (pitLoc3 B T a q') = true := by
        simp only [pitAlive_eq, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
          List.mem_finRange, true_and, beq_iff_eq]
        exact ⟨h, q', rfl⟩
      exact pitRank_lt_k' B T a h hal
    · right; rfl
  · obtain ⟨hxLt, hxAl, hxRk⟩ := pitInvRank_spec B T a hv'
    simp only [pitAlive_eq, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_finRange, true_and, beq_iff_eq] at hxAl
    obtain ⟨_, q', hq'⟩ := hxAl
    refine ⟨q', ?_⟩
    rw [pitermanStep_loc, hq']
    simp [hxLt, hxRk]

theorem pitermanRun_valid {A : ℕ} (B : NBW A) (w : ℕ → Fin A) (t : ℕ) :
    (pitermanRun B w t).Valid := by
  induction t with
  | zero => exact pitermanInit_valid B
  | succ t ih => exact pitermanStep_valid B ih (w t)

/-- Ancestor relation on `pitermanStep B T a` commutes with `pitRank` on surviving nodes. -/
theorem isAncFn_pitermanStep_iff {A : ℕ} (B : NBW A) {T : PitermanTree B.numStates} (hT : T.Valid)
    (a : Fin A) {x y : ℕ} (hx : x < 2 * T.k) (hy : y < 2 * T.k)
    (halx : pitAlive B T a x = true) (haly : pitAlive B T a y = true) :
    isAncFn (pitermanStep B T a).parFn (pitermanStep B T a).k
        (pitRank B T a x) (pitRank B T a y) = true ↔
      isAncFn (pitPar1 T) (2 * T.k) x y = true := by
  have hT' := pitermanStep_valid B hT a
  have hrxLt : pitRank B T a x < (pitermanStep B T a).k := pitRank_lt_k' B T a hx halx
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    have hryLt : pitRank B T a y < (pitermanStep B T a).k := pitRank_lt_k' B T a hy haly
    rw [isAncFn_eq_true_iff hT'.parFn_zero hT'.parFn_dec hrxLt hryLt,
      isAncFn_eq_true_iff hT.pitPar1_zero hT.pitPar1_dec hx hy]
    have hEqIff : pitRank B T a x = pitRank B T a y ↔ x = y :=
      ⟨pitRank_inj B T a halx haly, fun h => by rw [h]⟩
    by_cases hy0 : y = 0
    · subst hy0
      rw [pitRank_zero] at hEqIff
      simp [pitRank_zero, hEqIff]
    · have hyPos : 0 < y := Nat.pos_of_ne_zero hy0
      have hal0 : pitAlive B T a 0 = true :=
        pitAlive_of_isAnc B hT a hy (by omega) haly
          (isAncFn_zero hT.pitPar1_zero hT.pitPar1_dec hy)
      have hryPos : 0 < pitRank B T a y := by
        have := pitRank_strictMono B T a hyPos hal0
        rw [pitRank_zero] at this; exact this
      have hpyLt : pitPar1 T y < y := hT.pitPar1_dec y hyPos hy
      have hpyAl : pitAlive B T a (pitPar1 T y) = true :=
        pitAlive_of_isAnc B hT a hy (hpyLt.trans hy) haly
          ((isAncFn_eq_true_iff hT.pitPar1_zero hT.pitPar1_dec (hpyLt.trans hy) hy).mpr
            (Or.inr ⟨hyPos, isAncFn_self _ _ _⟩))
      have hparEq : (pitermanStep B T a).parFn (pitRank B T a y) =
          pitRank B T a (pitPar1 T y) := by
        have hryN : pitRank B T a y < B.numStates := lt_of_lt_of_le hryLt hT'.1
        rw [PitermanTree.parFn_eq]
        simp only [hryN, ↓reduceDIte]
        change (if 0 < pitRank B T a y ∧ pitRank B T a y < (pitermanStep B T a).k then
          pitRank B T a (pitPar1 T (pitInvRank B T a (pitRank B T a y))) else B.numStates) = _
        simp only [hryPos, hryLt, and_self, ↓reduceIte, pitInvRank_pitRank B T a hy haly]
      rw [hEqIff, hparEq]
      have hrec := ih (pitPar1 T y) hpyLt (hpyLt.trans hy) hpyAl
      simp [hyPos, hryPos, hrec]

/-- Exact characterization of successor node labels under `pitRank`. -/
theorem pitermanStep_inLabel_iff {A : ℕ} (B : NBW A) {T : PitermanTree B.numStates} (hT : T.Valid)
    (a : Fin A) {x : ℕ} (hx : x < 2 * T.k) (hal : pitAlive B T a x = true)
    (q' : Fin B.numStates) :
    (pitermanStep B T a).inLabel (pitRank B T a x) q' = true ↔
      isAncFn (pitPar1 T) (2 * T.k) x (pitLoc2 B T a q') = true := by
  have hrxLt : pitRank B T a x < (pitermanStep B T a).k := pitRank_lt_k' B T a hx hal
  rw [PitermanTree.inLabel_eq]
  simp only [hrxLt, decide_true, Bool.true_and]
  rcases pitLoc3_lt_or_sentinel B hT a q' with hw | hs
  · have halw : pitAlive B T a (pitLoc3 B T a q') = true := by
      simp only [pitAlive_eq, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.mem_finRange, true_and, beq_iff_eq]
      exact ⟨hw, q', rfl⟩
    have hlocEq : (pitermanStep B T a).loc q' = pitRank B T a (pitLoc3 B T a q') := by
      rw [pitermanStep_loc]; simp [hw]
    rw [hlocEq, isAncFn_pitermanStep_iff B hT a hx hw hal halw,
      isAncFn_pitLoc3_iff B hT a hx hal q']
  · have hT' := pitermanStep_valid B hT a
    have hk := hT.1
    have hnot : ¬ (pitLoc3 B T a q' < 2 * T.k) := by omega
    have hlocEq : (pitermanStep B T a).loc q' = B.numStates := by
      rw [pitermanStep_loc]; simp [hnot]
    rw [hlocEq, isAncFn_of_ge hrxLt hT'.1]
    have hs2 : pitLoc2 B T a q' = 2 * B.numStates := by
      rcases pitLoc2_lt_or_sentinel B hT a q' with hlt2 | hs2
      · have := (pitLoc3_spec B hT a q' hlt2).1; omega
      · exact hs2
    rw [hs2, isAncFn_of_ge hx (by omega)]

/-- Direct corollary for root label `0`: `q' ∈ L'(0) ↔ q' ∈ L₁(0)`. -/
theorem pitermanStep_inLabel_zero_iff {A : ℕ} (B : NBW A) {T : PitermanTree B.numStates}
    (hT : T.Valid) (a : Fin A) (q' : Fin B.numStates) :
    (pitermanStep B T a).inLabel 0 q' = true ↔
      ∃ q : Fin B.numStates, T.inLabel 0 q = true ∧ B.step q a q' = true := by
  have hl1 : pitInL1 B T a 0 q' = true ↔
      0 < T.k ∧ ∃ q : Fin B.numStates, T.inLabel 0 q = true ∧ B.step q a q' = true := by
    rw [pitInL1_eq]
    by_cases hk : 0 < T.k
    · simp [hk, List.any_eq_true]
    · have hk0 : T.k = 0 := by omega
      simp [hk0]
  by_cases h0 : 0 < T.k ∧ pitInL1 B T a 0 q' = true
  · have hanc0 : isAncFn (pitPar1 T) (2 * T.k) 0 (pitLoc2 B T a q') = true :=
      isAncFn_zero hT.pitPar1_zero hT.pitPar1_dec (pitLoc2_fixed B hT a q' h0).1
    have hal0 : pitAlive B T a 0 = true := by
      rw [pitAlive_iff B hT a (by omega)]
      refine ⟨?_, fun y hy _ => by omega⟩
      simp only [pitNonempty2_eq, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.mem_finRange, true_and]
      exact ⟨by omega, q', hanc0⟩
    have hstep := pitermanStep_inLabel_iff B hT a (by omega) hal0 q'
    rw [pitRank_zero] at hstep
    rw [hstep, hanc0]
    exact ⟨fun _ => (hl1.mp h0.2).2, fun _ => rfl⟩
  · constructor
    · intro hin
      have hk' : 0 < (pitermanStep B T a).k := by
        rw [PitermanTree.inLabel_eq] at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
        exact hin.1
      have h0lt : 0 < 2 * T.k := by
        by_contra hnot
        have hk0 : T.k = 0 := by omega
        have : (pitermanStep B T a).k = 0 := by
          change pitRank B T a (2 * T.k) = 0; rw [hk0]; rfl
        omega
      have hal0 : pitAlive B T a 0 = true := by
        have := pitInvRank_spec B T a hk'
        rw [pitInvRank_zero B hT a hk'] at this
        exact this.2.1
      have hstep := pitermanStep_inLabel_iff B hT a h0lt hal0 q'
      rw [pitRank_zero] at hstep
      have hanc := hstep.mp hin
      have h1 := ((isAncFn_pitLoc2_iff B hT a q' h0lt).mp hanc).1
      exact (h0 ⟨by omega, h1⟩).elim
    · rintro ⟨q, hq, hst⟩
      have hk : 0 < T.k := by
        rw [PitermanTree.inLabel_eq] at hq; simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
        exact hq.1
      exact (h0 ⟨hk, hl1.mpr ⟨hk, q, hq, hst⟩⟩).elim

/-! ### Priority Decoding Lemmas -/

theorem pitE_spec {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A) :
    (∀ u < min (pitE B T a) T.k, pitAlive B T a u = true) ∧
    (pitE B T a < B.numStates → pitE B T a < T.k ∧ pitAlive B T a (pitE B T a) = false) := by
  rw [pitE_eq]
  cases hf : (List.range T.k).find? (fun v => !pitAlive B T a v) with
  | none =>
    simp only [Option.getD_none]
    have hnone := List.find?_eq_none.mp hf
    refine ⟨fun u hu => ?_, fun hlt => by omega⟩
    have h := hnone u (List.mem_range.mpr (by omega))
    cases hal : pitAlive B T a u
    · simp [hal] at h
    · rfl
  | some e =>
    simp only [Option.getD_some]
    have heLt : e < T.k := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hpred := List.find?_some hf
    have halFalse : pitAlive B T a e = false := by
      cases hal : pitAlive B T a e
      · rfl
      · simp [hal] at hpred
    refine ⟨fun u hu => ?_, fun _ => ⟨heLt, halFalse⟩⟩
    obtain ⟨_, idx, _, heEq, hfirst⟩ := List.find?_eq_some_iff_getElem.mp hf
    have hidxEq : idx = e := by simpa [List.getElem_range] using heEq
    have huNeg := hfirst u (by omega)
    simp only [List.getElem_range] at huNeg
    cases hal : pitAlive B T a u
    · simp [hal] at huNeg
    · rfl

theorem pitF_spec {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A) :
    (∀ u < min (pitF B T a) T.k, pitAlive B T a u = true → pitGreen B T a u = false) ∧
    (pitF B T a < B.numStates →
      pitF B T a < T.k ∧ pitAlive B T a (pitF B T a) = true ∧
        pitGreen B T a (pitF B T a) = true) := by
  rw [pitF_eq]
  cases hf : (List.range T.k).find? (fun v => pitAlive B T a v && pitGreen B T a v) with
  | none =>
    simp only [Option.getD_none]
    have hnone := List.find?_eq_none.mp hf
    refine ⟨fun u hu hal => ?_, fun hlt => by omega⟩
    have h := hnone u (List.mem_range.mpr (by omega))
    cases hg : pitGreen B T a u
    · rfl
    · simp [hal, hg] at h
  | some f =>
    simp only [Option.getD_some]
    have hfLt : f < T.k := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true] at hpred
    refine ⟨fun u hu hal => ?_, fun _ => ⟨hfLt, hpred.1, hpred.2⟩⟩
    obtain ⟨_, idx, _, hfEq, hfirst⟩ := List.find?_eq_some_iff_getElem.mp hf
    have hidxEq : idx = f := by simpa [List.getElem_range] using hfEq
    have huNeg := hfirst u (by omega)
    simp only [List.getElem_range] at huNeg
    cases hg : pitGreen B T a u
    · rfl
    · simp [hal, hg] at huNeg

theorem pitermanStep_prio_ge_even {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates)
    (a : Fin A) {v : ℕ} (hv : v < T.k)
    (hpr : 2 * v + 2 ≤ (pitermanStep B T a).prio) :
    (∀ u ≤ v, pitAlive B T a u = true) ∧
    (∀ u < v, pitGreen B T a u = false) ∧
    pitRank B T a v = v ∧
    v < (pitermanStep B T a).k := by
  have hpr' : 2 * v + 2 ≤ min (2 * pitE B T a + 1) (2 * pitF B T a + 2) := hpr
  have heGt : v < pitE B T a := by omega
  have hfGe : v ≤ pitF B T a := by omega
  have hal : ∀ u ≤ v, pitAlive B T a u = true := fun u hu =>
    (pitE_spec B T a).1 u (by omega)
  have hng : ∀ u < v, pitGreen B T a u = false := fun u hu =>
    (pitF_spec B T a).1 u (by omega) (hal u (by omega))
  have hrk : pitRank B T a v = v := (pitRank_eq_self_iff B T a v).mpr fun u hu => hal u (by omega)
  have hlt : v < (pitermanStep B T a).k := by
    rw [← hrk]; exact pitRank_lt_k' B T a (by omega) (hal v le_rfl)
  exact ⟨hal, hng, hrk, hlt⟩

theorem pitermanStep_prio_eq_even {A : ℕ} (B : NBW A) {T : PitermanTree B.numStates}
    (hT : T.Valid) (a : Fin A) {v : ℕ} (hpr : (pitermanStep B T a).prio = 2 * v + 2) :
    v < T.k ∧ pitAlive B T a v = true ∧ pitGreen B T a v = true ∧ pitRank B T a v = v ∧
    v < (pitermanStep B T a).k ∧
    ∀ q' : Fin B.numStates,
      (pitermanStep B T a).inLabel v q' = true → (pitermanStep B T a).loc q' = v := by
  have hpr' : min (2 * pitE B T a + 1) (2 * pitF B T a + 2) = 2 * v + 2 := hpr
  have hfEq : pitF B T a = v := by omega
  have heGt : v < pitE B T a := by omega
  have hfLtN : pitF B T a < B.numStates := by
    have heLe := pitE_le B T a hT.1; omega
  obtain ⟨hvLt, halv, hgv⟩ := (pitF_spec B T a).2 hfLtN
  rw [hfEq] at hvLt halv hgv
  obtain ⟨_, hng, hrk, hvLt'⟩ := pitermanStep_prio_ge_even B T a hvLt (by omega)
  refine ⟨hvLt, halv, hgv, hrk, hvLt', fun q' hin => ?_⟩
  rw [← hrk, pitermanStep_inLabel_iff B hT a (by omega) halv q'] at hin
  have hv2 : pitLoc2 B T a q' < 2 * T.k := by
    rcases pitLoc2_lt_or_sentinel B hT a q' with hlt | hs
    · exact hlt
    · have hk := hT.1; rw [hs, isAncFn_of_ge (by omega) (by omega)] at hin; cases hin
  obtain ⟨hwLt, hwAnc, hwMin, hwCase⟩ := pitLoc3_spec B hT a q' hv2
  have hwEq : pitLoc3 B T a q' = v := by
    rcases isAncFn_comparable hT.pitPar1_zero hT.pitPar1_dec hwLt (by omega) hv2 hwAnc hin with
      hwv | hvw
    · have hle := isAncFn_le hT.pitPar1_zero hT.pitPar1_dec hwLt (by omega) hwv
      rcases eq_or_lt_of_le hle with hEq | hlt
      · exact hEq
      · rcases hwCase with hgw | ⟨hwv2, _⟩
        · have := hng _ hlt; rw [hgw] at this; cases this
        · have hle2 := isAncFn_le hT.pitPar1_zero hT.pitPar1_dec (by omega) hv2 hin; omega
    · have hle := isAncFn_le hT.pitPar1_zero hT.pitPar1_dec (by omega) hwLt hvw
      rcases eq_or_lt_of_le hle with hEq | hlt
      · exact hEq.symm
      · have := hwMin v hlt hvw; rw [hgv] at this; cases this
  rw [pitermanStep_loc, hwEq]
  have hv2k : v < 2 * T.k := by omega
  simp [hv2k, hrk]

theorem pitermanStep_prio_ge_odd {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates)
    (a : Fin A) {u : ℕ} (hpr : 2 * u + 1 ≤ (pitermanStep B T a).prio) :
    ∀ v < u, v < T.k → pitAlive B T a v = true ∧ pitGreen B T a v = false ∧
      pitRank B T a v = v := by
  intro v hvu hvLt
  have hpr' : 2 * u + 1 ≤ min (2 * pitE B T a + 1) (2 * pitF B T a + 2) := hpr
  have heGe : u ≤ pitE B T a := by omega
  have hfGe : u ≤ pitF B T a := by omega
  have hal : pitAlive B T a v = true := (pitE_spec B T a).1 v (by omega)
  have hng : pitGreen B T a v = false := (pitF_spec B T a).1 v (by omega) hal
  have hrk : pitRank B T a v = v := (pitRank_eq_self_iff B T a v).mpr fun y hy =>
    (pitE_spec B T a).1 y (by omega)
  exact ⟨hal, hng, hrk⟩

theorem pitermanStep_prio_eq_odd {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates)
    (a : Fin A) {u : ℕ} (hu : u < B.numStates)
    (hpr : (pitermanStep B T a).prio = 2 * u + 1) :
    u < T.k ∧ pitAlive B T a u = false := by
  have hpr' : min (2 * pitE B T a + 1) (2 * pitF B T a + 2) = 2 * u + 1 := hpr
  have heEq : pitE B T a = u := by omega
  rw [← heEq] at hu ⊢
  exact (pitE_spec B T a).2 hu

end

end Papers.arxiv_2307_05076

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, William Lochet, Saket
   Saurabh, Jie Xue, "Minimum-Membership Geometric Set Cover, Revisited", arXiv:2305.03985,
   https://arxiv.org/abs/2305.03985. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03985.UnitSquaresMain
public import Papers.arxiv_2305_03985.HalfplanePTAS
public import Papers.arxiv_2305_03985.NearLinearSquares

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Degenerate Witnesses for Main Theorems

This module provides concrete, non-degenerate intended-domain instantiations (each featuring
at least two distinct points and at least two distinct overlapping geometric objects with
non-trivial membership/ply `≥ 2`) verifying joint satisfiability of the hypotheses and
non-vacuity of the main results of Bandyapadhyay, Lochet, Saurabh, and Xue (`arXiv:2305.03985`):

* `witness_thm_square`: Theorem 1.2 (`thm_square`) on overlapping unit squares.
* `witness_thm_half`: Theorem 1.3 (`thm_half`) on overlapping halfplanes.
* `witness_lem_decomp`: Lemma 4.1 (`lem_decomp`) across two grid cells.
* `witness_thm_reduction_disks`: Theorem 4.2 (`thm_reduction`) instantiated on unit disks via
  `unitDisks_isFat` and a step-counted exact minimum-size set-cover oracle.
* `witness_thm_ply_unitSquares` and `witness_thm_ply_similarlySizedSquares`: Theorem 1.4
  (`thm_ply_unitSquares` and `thm_ply_similarlySizedSquares`) on overlapping unit and
  similarly sized axis-parallel squares.
-/

public section

namespace Papers.arxiv_2305_03985

open Cslib.Algorithms.Lean

/-! ### Exact Step-Counted Minimum-Size Cover Helper for `thm_reduction` Witness -/

private def optPick {α : Type} : Option (List α) → Option (List α) → Option (List α)
  | none, x => x
  | x, none => x
  | some la, some lb => if la.length ≤ lb.length then some la else some lb

private noncomputable def exactMinCoverLoop {d : ℕ} {Obj : Type} [SetLike Obj (Point d)]
    (Sc : List (Point d)) : List Obj → List Obj → TimeM ℕ (Option (List Obj))
  | [], cur => by
    classical
    exact if ∀ p ∈ Sc, ∃ r ∈ cur, p ∈ r then tickRet (some cur) else tickRet none
  | r :: rs, cur => do
    let a ← exactMinCoverLoop Sc rs cur
    let b ← exactMinCoverLoop Sc rs (r :: cur)
    tickRet (optPick a b)

private theorem exactMinCoverLoop_time_le {d : ℕ} {Obj : Type} [SetLike Obj (Point d)]
    (Sc : List (Point d)) (rem cur : List Obj) :
    (exactMinCoverLoop Sc rem cur).time ≤ 2 * 2 ^ rem.length - 1 := by
  induction rem generalizing cur with
  | nil =>
    unfold exactMinCoverLoop
    split_ifs <;> simp [time_tickRet]
  | cons r rs ih =>
    unfold exactMinCoverLoop
    simp only [TimeM.time_bind, time_tickRet]
    have h1 := ih cur
    have h2 := ih (r :: cur)
    have hpow : 2 ^ (r :: rs).length = 2 * 2 ^ rs.length := by
      simp [List.length_cons, pow_succ]; ring
    have hpos : 1 ≤ 2 ^ rs.length := Nat.one_le_two_pow
    omega

private theorem exactMinCoverLoop_spec {d : ℕ} {Obj : Type} [SetLike Obj (Point d)]
    [DecidableEq Obj] (Sc : List (Point d)) (rem cur : List Obj) :
    (∀ Z, (exactMinCoverLoop Sc rem cur).ret = some Z →
      toFset Z ⊆ toFset rem ∪ toFset cur ∧ IsSetCover (toFset Sc) (toFset Z)) ∧
    (∀ (sub : List Obj), (∀ x ∈ sub, x ∈ rem) →
      IsSetCover (toFset Sc) (toFset sub ∪ toFset cur) →
      ∃ Z, (exactMinCoverLoop Sc rem cur).ret = some Z ∧
        Z.length ≤ sub.length + cur.length) := by
  induction rem generalizing cur with
  | nil =>
    constructor
    · intro Z hZ
      unfold exactMinCoverLoop at hZ
      split_ifs at hZ with hcov
      · simp only [ret_tickRet, Option.some.injEq] at hZ
        subst hZ
        refine ⟨by simp, fun p hp ↦ ?_⟩
        obtain ⟨r, hr, hpr⟩ := hcov p (mem_toFset.mp hp)
        exact ⟨r, mem_toFset.mpr hr, hpr⟩
      · simp [ret_tickRet] at hZ
    · intro sub hsub hcov
      have hcov' : ∀ p ∈ Sc, ∃ r ∈ cur, p ∈ r := by
        intro p hp
        obtain ⟨r, hr, hpr⟩ := hcov p (mem_toFset.mpr hp)
        rcases Finset.mem_union.mp hr with hr1 | hr2
        · exact False.elim (List.not_mem_nil (hsub r (mem_toFset.mp hr1)))
        · exact ⟨r, mem_toFset.mp hr2, hpr⟩
      refine ⟨cur, ?_, by omega⟩
      unfold exactMinCoverLoop
      split_ifs
      exact ret_tickRet _
  | cons r rs ih =>
    have iha := ih cur
    have ihb := ih (r :: cur)
    set ra := (exactMinCoverLoop Sc rs cur).ret
    set rb := (exactMinCoverLoop Sc rs (r :: cur)).ret
    have hstep : (exactMinCoverLoop Sc (r :: rs) cur).ret = optPick ra rb := by
      unfold exactMinCoverLoop
      simp only [TimeM.ret_bind, ret_tickRet, ra, rb]
    have hsubA : ∀ Z, ra = some Z →
        toFset Z ⊆ toFset (r :: rs) ∪ toFset cur ∧ IsSetCover (toFset Sc) (toFset Z) := by
      intro Z hZ
      obtain ⟨hs, hc⟩ := iha.1 Z hZ
      refine ⟨hs.trans (Finset.union_subset_union_left fun x hx ↦ ?_), hc⟩
      exact mem_toFset.mpr (List.mem_cons_of_mem r (mem_toFset.mp hx))
    have hsubB : ∀ Z, rb = some Z →
        toFset Z ⊆ toFset (r :: rs) ∪ toFset cur ∧ IsSetCover (toFset Sc) (toFset Z) := by
      intro Z hZ
      obtain ⟨hs, hc⟩ := ihb.1 Z hZ
      refine ⟨hs.trans fun x hx ↦ ?_, hc⟩
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact Finset.mem_union_left _ (mem_toFset.mpr (List.mem_cons_of_mem r (mem_toFset.mp hx1)))
      · rcases List.mem_cons.mp (mem_toFset.mp hx2) with rfl | hx'
        · exact Finset.mem_union_left _ (mem_toFset.mpr List.mem_cons_self)
        · exact Finset.mem_union_right _ (mem_toFset.mpr hx')
    constructor
    · intro Z hZ
      rw [hstep] at hZ
      cases hra : ra with
      | none =>
        rw [hra] at hZ
        exact hsubB Z (by simpa [optPick] using hZ)
      | some la =>
        cases hrb : rb with
        | none =>
          rw [hra, hrb] at hZ
          simp only [optPick, Option.some.injEq] at hZ
          subst hZ; exact hsubA la hra
        | some lb =>
          rw [hra, hrb] at hZ
          simp only [optPick] at hZ
          split_ifs at hZ with hle
          · simp only [Option.some.injEq] at hZ; subst hZ; exact hsubA la hra
          · simp only [Option.some.injEq] at hZ; subst hZ; exact hsubB lb hrb
    · intro sub hsub hcov
      by_cases hr : r ∈ sub
      · let sub' := sub.erase r
        have hlen_sub' : sub'.length + 1 = sub.length := by
          have h := List.length_erase_of_mem hr
          have hpos : 0 < sub.length := List.length_pos_of_mem hr
          dsimp only [sub']
          omega
        have hsub'_in : ∀ x ∈ sub', x ∈ rs ∨ x = r := fun x hx ↦ by
          have hxm := hsub x (List.mem_of_mem_erase hx)
          rcases List.mem_cons.mp hxm with rfl | hxs
          · exact Or.inr rfl
          · exact Or.inl hxs
        let sub'' := sub'.filter (fun x ↦ decide (x ≠ r))
        have hsub''_in : ∀ x ∈ sub'', x ∈ rs := fun x hx ↦ by
          have h1 := List.mem_filter.mp hx
          rcases hsub'_in x h1.1 with hxs | hxr
          · exact hxs
          · exfalso; simp [hxr] at h1
        have hcov'' : IsSetCover (toFset Sc) (toFset sub'' ∪ toFset (r :: cur)) := by
          intro p hp
          obtain ⟨q, hq, hpq⟩ := hcov p hp
          rcases Finset.mem_union.mp hq with hq1 | hq2
          · by_cases hqr : q = r
            · subst hqr
              exact ⟨q, Finset.mem_union_right _ (mem_toFset.mpr List.mem_cons_self), hpq⟩
            · have hq' : q ∈ sub' := (List.mem_erase_of_ne hqr).mpr (mem_toFset.mp hq1)
              have hq'' : q ∈ sub'' := List.mem_filter.mpr ⟨hq', by simp [hqr]⟩
              exact ⟨q, Finset.mem_union_left _ (mem_toFset.mpr hq''), hpq⟩
          · exact ⟨q, Finset.mem_union_right _
              (mem_toFset.mpr (List.mem_cons_of_mem r (mem_toFset.mp hq2))), hpq⟩
        obtain ⟨Zb, hZb, hZbLen⟩ := ihb.2 sub'' hsub''_in hcov''
        have hsub''_le : sub''.length ≤ sub'.length := List.length_filter_le _ _
        have hZb_bound : Zb.length ≤ sub.length + cur.length := by
          simp only [List.length_cons] at hZbLen; omega
        rw [hstep, hZb]
        cases hra : ra with
        | none => exact ⟨Zb, rfl, hZb_bound⟩
        | some la =>
          simp only [optPick]
          split_ifs with hle
          · exact ⟨la, rfl, hle.trans hZb_bound⟩
          · exact ⟨Zb, rfl, hZb_bound⟩
      · have hsub_rs : ∀ x ∈ sub, x ∈ rs := fun x hx ↦ by
          rcases List.mem_cons.mp (hsub x hx) with rfl | hxs
          · exact False.elim (hr hx)
          · exact hxs
        obtain ⟨Za, hZa, hZaLen⟩ := iha.2 sub hsub_rs hcov
        rw [hstep, hZa]
        cases hrb : rb with
        | none => exact ⟨Za, rfl, hZaLen⟩
        | some lb =>
          simp only [optPick]
          split_ifs with hle
          · exact ⟨Za, rfl, hZaLen⟩
          · exact ⟨lb, rfl, by omega⟩

private noncomputable def exactMinCoverAlg {d : ℕ} {Obj : Type} [SetLike Obj (Point d)]
    (Sc : List (Point d)) (Rc : List Obj) : TimeM ℕ (List Obj) :=
  match Sc with
  | [] => pure []
  | _ :: _ =>
    match Rc with
    | [] => pure []
    | _ :: _ => do
      let res ← exactMinCoverLoop Sc Rc []
      match res with
      | some Z => pure Z
      | none => pure Rc

private theorem exactMinCoverAlg_spec {d : ℕ} {Obj : Type} [SetLike Obj (Point d)]
    (Sc : List (Point d)) (Rc : List Obj) (hcov : IsSetCover (toFset Sc) (toFset Rc)) :
    toFset (exactMinCoverAlg Sc Rc).ret ⊆ toFset Rc ∧
    IsSetCover (toFset Sc) (toFset (exactMinCoverAlg Sc Rc).ret) ∧
    ((toFset (exactMinCoverAlg Sc Rc).ret).card : ℝ) ≤
      1 * (minSetCoverSize (toFset Sc) (toFset Rc) : ℝ) ∧
    (exactMinCoverAlg Sc Rc).time ≤
      2 * (Sc.length + Rc.length) * 2 ^ (Sc.length + Rc.length) := by
  classical
  cases Sc with
  | nil => simp [exactMinCoverAlg, isSetCover_empty_left]
  | cons p₀ ps =>
    cases Rc with
    | nil =>
      exfalso
      obtain ⟨r, hr, _⟩ := hcov p₀ (mem_toFset.mpr List.mem_cons_self)
      simp at hr
    | cons r₀ rs =>
      set Sc' := p₀ :: ps
      set Rc' := r₀ :: rs
      obtain ⟨Zopt, ⟨hZoptR, hZoptCov, _⟩, hZoptCard⟩ := exists_minSetCover hcov
      have hsub_in : ∀ x ∈ Zopt.toList, x ∈ Rc' := fun x hx ↦
        mem_toFset.mp (hZoptR (Finset.mem_toList.mp hx))
      have hsub_cov : IsSetCover (toFset Sc') (toFset Zopt.toList ∪ toFset ([] : List Obj)) := by
        have hEq : toFset Zopt.toList = Zopt := by ext x; simp [Finset.mem_toList]
        simpa [hEq] using hZoptCov
      have hloop := exactMinCoverLoop_spec Sc' Rc' []
      obtain ⟨Z, hZ, hZlen⟩ := hloop.2 Zopt.toList hsub_in hsub_cov
      obtain ⟨hZsub, hZcov⟩ := hloop.1 Z hZ
      have hret : (exactMinCoverAlg Sc' Rc').ret = Z := by
        simp [exactMinCoverAlg, Sc', Rc', hZ]
      rw [hret]
      refine ⟨by simpa using hZsub, hZcov, ?_, ?_⟩
      · have hcard : (toFset Z).card ≤ Z.length := card_toFset_le Z
        have hlen_opt : Zopt.toList.length = minSetCoverSize (toFset Sc') (toFset Rc') := by
          rw [Finset.length_toList, hZoptCard]
        have hle : (toFset Z).card ≤ minSetCoverSize (toFset Sc') (toFset Rc') := by
          simp only [List.length_nil, add_zero] at hZlen
          omega
        have : ((toFset Z).card : ℝ) ≤ (minSetCoverSize (toFset Sc') (toFset Rc') : ℝ) := by
          exact_mod_cast hle
        linarith
      · have ht := exactMinCoverLoop_time_le Sc' Rc' []
        have htime_eq : (exactMinCoverAlg Sc' Rc').time = (exactMinCoverLoop Sc' Rc' []).time := by
          simp [exactMinCoverAlg, Sc', Rc', hZ]
        rw [htime_eq]
        have hpow : 2 ^ Rc'.length ≤ 2 ^ (Sc'.length + Rc'.length) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hSc_pos : 1 ≤ Sc'.length + Rc'.length := by simp [Sc', Rc']; omega
        have h1 : 2 * 2 ^ Rc'.length - 1 ≤ 2 * 2 ^ (Sc'.length + Rc'.length) :=
          (Nat.sub_le _ _).trans (Nat.mul_le_mul_left 2 hpow)
        have h2 : 2 * 2 ^ (Sc'.length + Rc'.length) ≤
            2 * (Sc'.length + Rc'.length) * 2 ^ (Sc'.length + Rc'.length) := by
          have : 2 * 1 ≤ 2 * (Sc'.length + Rc'.length) := Nat.mul_le_mul_left 2 hSc_pos
          simpa using Nat.mul_le_mul_right (2 ^ (Sc'.length + Rc'.length)) this
        exact ht.trans (h1.trans h2)

/-! ### Non-Degenerate Witnesses for the Headline Theorems -/

/-- Concrete non-degenerate witness instantiating **Theorem 1.2** (`thm_square`) on two distinct
points `S = {(0, 0), (3/2, 0)}`, two distinct membership points `S' = {(1/2, 0), (1, 0)}`, and
two distinct overlapping unit squares `[0, 1] × [0, 1]` and `[1, 2] × [0, 1]` (forcing
`opt(S, S', Q) = 2` and `memb(S', Z) ≥ 2`). -/
theorem witness_thm_square :
    ∃ (c : ℕ) (S S' : List (Point 2)) (Q Z : List UnitSquare),
      0 < c ∧
      (toFset S).card = 2 ∧
      (toFset Q).card = 2 ∧
      IsSetCover (toFset S) (toFset Q) ∧
      toFset Z ⊆ toFset Q ∧
      IsSetCover (toFset S) (toFset Z) ∧
      2 ≤ memb (toFset S') (toFset Z) ∧
      memb (toFset S') (toFset Z) ≤ c * mmgscOpt (toFset S) (toFset S') (toFset Q) := by
  classical
  obtain ⟨c, _, _, alg, hc, _, hspec⟩ := thm_square
  let p₁ : Point 2 := mkPt2 0 0
  let p₂ : Point 2 := mkPt2 (3 / 2) 0
  let r₁ : Point 2 := mkPt2 (1 / 2) 0
  let r₂ : Point 2 := mkPt2 1 0
  let q₁ : UnitSquare := ⟨1, 1⟩
  let q₂ : UnitSquare := ⟨2, 1⟩
  let S := [p₁, p₂]
  let S' := [r₁, r₂]
  let Q := [q₁, q₂]
  have hpne : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun p : Point 2 ↦ p 0) h
    simp [p₁, p₂] at this
    norm_num at this
  have hqne : q₁ ≠ q₂ := fun h ↦ by
    have := congrArg UnitSquare.x h
    simp [q₁, q₂] at this
  have hcov : IsSetCover (toFset S) (toFset Q) := by
    intro p hp
    simp only [S, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨q₁, mem_toFset.mpr (by simp [Q]), by simp [mem_unitSquare_iff, p₁, q₁]⟩
    · exact ⟨q₂, mem_toFset.mpr (by simp [Q]),
        by simp [mem_unitSquare_iff, p₂, q₂]; norm_num⟩
  obtain ⟨hZsub, hZcov, hZmemb⟩ := hspec S S' Q hcov
  have hq1Z : q₁ ∈ toFset (alg S S' Q).ret := by
    obtain ⟨q, hq, hp1q⟩ := hZcov p₁ (mem_toFset.mpr (by simp [S]))
    have hqQ := hZsub hq
    simp only [Q, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hqQ
    rcases hqQ with rfl | rfl
    · exact hq
    · simp only [mem_unitSquare_iff, p₁, q₂, mkPt2_zero] at hp1q; linarith
  have hq2Z : q₂ ∈ toFset (alg S S' Q).ret := by
    obtain ⟨q, hq, hp2q⟩ := hZcov p₂ (mem_toFset.mpr (by simp [S]))
    have hqQ := hZsub hq
    simp only [Q, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hqQ
    rcases hqQ with rfl | rfl
    · simp only [mem_unitSquare_iff, p₂, q₁, mkPt2_zero] at hp2q; linarith
    · exact hq
  have hm2 : 2 ≤ memb (toFset S') (toFset (alg S S' Q).ret) := by
    have hpm : 2 ≤ pointMemb r₂ (toFset (alg S S' Q).ret) := by
      rw [pointMemb_eq_card_filter]
      have hsub2 : ({q₁, q₂} : Finset UnitSquare) ⊆
          (toFset (alg S S' Q).ret).filter (fun q ↦ r₂ ∈ q) := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [Finset.mem_filter]
        rcases hq with rfl | rfl
        · exact ⟨hq1Z, by simp [mem_unitSquare_iff, r₂, q₁]⟩
        · exact ⟨hq2Z, by simp [mem_unitSquare_iff, r₂, q₂]; norm_num⟩
      have hcard2 : ({q₁, q₂} : Finset UnitSquare).card = 2 := Finset.card_pair hqne
      exact hcard2.symm.trans_le (Finset.card_le_card hsub2)
    exact hpm.trans (pointMemb_le_memb (mem_toFset.mpr (by simp [S'])))
  have hScard : (toFset S).card = 2 := by
    have : toFset S = {p₁, p₂} := by ext x; simp [S]
    rw [this, Finset.card_pair hpne]
  have hQcard : (toFset Q).card = 2 := by
    have : toFset Q = {q₁, q₂} := by ext x; simp [Q]
    rw [this, Finset.card_pair hqne]
  exact ⟨c, S, S', Q, (alg S S' Q).ret, hc, hScard, hQcard, hcov,
    hZsub, hZcov, hm2, hZmemb⟩

/-- Concrete non-degenerate witness instantiating **Theorem 1.3** (`thm_half`) at `ε = 1` on two
distinct points `S = {(-2, 0), (2, 0)}`, two membership points `S' = {(0, 0), (2, 0)}`, and two
distinct overlapping halfplanes `x ≤ 1` and `x ≥ -1` (forcing `memb(S', Z) = 2`). -/
theorem witness_thm_half :
    ∃ (C D : ℕ) (S S' : List (Point 2)) (H Z : List Halfplane),
      (toFset S).card = 2 ∧
      (toFset H).card = 2 ∧
      IsSetCover (toFset S) (toFset H) ∧
      (mmgscHalfplanesPTAS 1 S S' H).ret = some Z ∧
      toFset Z ⊆ toFset H ∧
      IsSetCover (toFset S) (toFset Z) ∧
      2 ≤ memb (toFset S') (toFset Z) ∧
      (memb (toFset S') (toFset Z) : ℝ) ≤
        (1 + (1 : ℝ)) * (mmgscOpt (toFset S) (toFset S') (toFset H) : ℝ) ∧
      (mmgscHalfplanesPTAS 1 S S' H).time ≤ C * (H.length + 5) ^ D := by
  classical
  obtain ⟨C, D, hspec⟩ := thm_half 1 zero_lt_one
  let p₁ : Point 2 := mkPt2 (-2) 0
  let p₂ : Point 2 := mkPt2 2 0
  let r₁ : Point 2 := mkPt2 0 0
  let h₁ : Halfplane := ⟨-1, 0, 1, by norm_num⟩
  let h₂ : Halfplane := ⟨1, 0, 1, by norm_num⟩
  let S := [p₁, p₂]
  let S' := [r₁, p₂]
  let H := [h₁, h₂]
  have hpne : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun p : Point 2 ↦ p 0) h
    simp [p₁, p₂] at this
    norm_num at this
  have hhne : h₁ ≠ h₂ := fun h ↦ by
    have := congrArg Halfplane.a h
    simp [h₁, h₂] at this
    norm_num at this
  have hcov : IsSetCover (toFset S) (toFset H) := by
    intro p hp
    simp only [S, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨h₁, mem_toFset.mpr (by simp [H]), ?_⟩
      rw [Halfplane.mem_iff_eval, Halfplane.eval_eq_linear]
      simp [p₁, h₁]; norm_num
    · refine ⟨h₂, mem_toFset.mpr (by simp [H]), ?_⟩
      rw [Halfplane.mem_iff_eval, Halfplane.eval_eq_linear]
      simp [p₂, h₂]; norm_num
  obtain ⟨Z, hZret, hZsub, hZcov, hZmemb, hZtime⟩ := hspec S S' H hcov
  have hh1Z : h₁ ∈ toFset Z := by
    obtain ⟨K, hKZ, hp1K⟩ := hZcov p₁ (mem_toFset.mpr (by simp [S]))
    have hKH := hZsub hKZ
    simp only [H, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hKH
    rcases hKH with rfl | rfl
    · exact hKZ
    · rw [Halfplane.mem_iff_eval, Halfplane.eval_eq_linear] at hp1K
      simp [p₁, h₂] at hp1K
  have hh2Z : h₂ ∈ toFset Z := by
    obtain ⟨K, hKZ, hp2K⟩ := hZcov p₂ (mem_toFset.mpr (by simp [S]))
    have hKH := hZsub hKZ
    simp only [H, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hKH
    rcases hKH with rfl | rfl
    · rw [Halfplane.mem_iff_eval, Halfplane.eval_eq_linear] at hp2K
      simp [p₂, h₁] at hp2K
    · exact hKZ
  have hm2 : 2 ≤ memb (toFset S') (toFset Z) := by
    have hpm : 2 ≤ pointMemb r₁ (toFset Z) := by
      rw [pointMemb_eq_card_filter]
      have hsub2 : ({h₁, h₂} : Finset Halfplane) ⊆ (toFset Z).filter (fun K ↦ r₁ ∈ K) := by
        intro K hK
        simp only [Finset.mem_insert, Finset.mem_singleton] at hK
        rw [Finset.mem_filter]
        rcases hK with rfl | rfl
        · exact ⟨hh1Z, by rw [Halfplane.mem_iff_eval, Halfplane.eval_eq_linear]; simp [r₁, h₁]⟩
        · exact ⟨hh2Z, by rw [Halfplane.mem_iff_eval, Halfplane.eval_eq_linear]; simp [r₁, h₂]⟩
      exact (Finset.card_pair hhne).symm.trans_le (Finset.card_le_card hsub2)
    exact hpm.trans (pointMemb_le_memb (mem_toFset.mpr (by simp [S'])))
  have hScard : (toFset S).card = 2 := by
    have : toFset S = {p₁, p₂} := by ext x; simp [S]
    rw [this, Finset.card_pair hpne]
  have hHcard : (toFset H).card = 2 := by
    have : toFset H = {h₁, h₂} := by ext x; simp [H]
    rw [this, Finset.card_pair hhne]
  exact ⟨C, D, S, S', H, Z, hScard, hHcard, hcov, hZret, hZsub, hZcov, hm2, hZmemb, hZtime⟩

/-- Concrete non-degenerate witness instantiating **Lemma 4.1** (`lem_decomp`) across two distinct
unit grid cells `(0, 0)` and `(1, 0)` with two overlapping unit squares (ply `= 2`). -/
theorem witness_lem_decomp :
    ∃ (S : Finset (Point 2)) (Q Z : Finset UnitSquare),
      S.card = 2 ∧
      Q.card = 2 ∧
      Z ⊆ Q ∧
      IsSetCover S Z ∧
      2 ≤ ply Z ∧
      (ply Z : ℝ) ≤ 36 * (1 : ℝ) * (mpgscOpt S Q : ℝ) := by
  classical
  let p₁ : Point 2 := mkPt2 0 0
  let p₂ : Point 2 := mkPt2 (3 / 2) 0
  let q₁ : UnitSquare := ⟨1, 1⟩
  let q₂ : UnitSquare := ⟨2, 1⟩
  let S : Finset (Point 2) := {p₁, p₂}
  let Q : Finset UnitSquare := {q₁, q₂}
  have hpne : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun p : Point 2 ↦ p 0) h; simp [p₁, p₂] at this; norm_num at this
  have hqne : q₁ ≠ q₂ := fun h ↦ by
    have := congrArg UnitSquare.x h; simp [q₁, q₂] at this
  have hcell1 : cellOf p₁ = (0, 0) := by
    ext <;> simp [p₁]
  have hcell2 : cellOf p₂ = (1, 0) := by
    ext
    · simp only [cellOf_fst, p₂, mkPt2_zero]
      exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    · simp [p₂]
  let Qstar : ℤ × ℤ → Finset UnitSquare := fun cell ↦
    if cell = (0, 0) then {q₁} else if cell = (1, 0) then {q₂} else ∅
  have hq1_cell0 : q₁ ∈ squaresInCell Q (0, 0) := by
    rw [mem_squaresInCell_iff]
    refine ⟨by simp [Q], p₁, by simp [mem_unitSquare_iff, p₁, q₁], ?_⟩
    simp [mem_gridCell_iff, p₁]
  have hq2_cell1 : q₂ ∈ squaresInCell Q (1, 0) := by
    rw [mem_squaresInCell_iff]
    refine ⟨by simp [Q], p₂, by simp [mem_unitSquare_iff, p₂, q₂]; norm_num, ?_⟩
    simp [mem_gridCell_iff, p₂]; norm_num
  have hsub : ∀ cell, Qstar cell ⊆ squaresInCell Q cell := by
    intro cell
    simp only [Qstar]
    split_ifs with h0 h1
    · subst h0; exact Finset.singleton_subset_iff.mpr hq1_cell0
    · subst h1; exact Finset.singleton_subset_iff.mpr hq2_cell1
    · exact Finset.empty_subset _
  have hcov : ∀ cell, IsSetCover (pointsInCell S cell) (Qstar cell) := by
    intro cell p hp
    obtain ⟨hpS, hpc⟩ := mem_pointsInCell_iff.mp hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl
    · rw [hcell1] at hpc; subst hpc
      exact ⟨q₁, by simp [Qstar], by simp [mem_unitSquare_iff, p₁, q₁]⟩
    · rw [hcell2] at hpc; subst hpc
      exact ⟨q₂, by simp [Qstar], by simp [mem_unitSquare_iff, p₂, q₂]; norm_num⟩
  have happrox : ∀ cell, ((Qstar cell).card : ℝ) ≤
      1 * (minSetCoverSize (pointsInCell S cell) (squaresInCell Q cell) : ℝ) := by
    intro cell
    simp only [Qstar]
    split_ifs with h0 h1
    · subst h0
      have hpos : 1 ≤ minSetCoverSize (pointsInCell S (0, 0)) (squaresInCell Q (0, 0)) := by
        have hcov0 : IsSetCover (pointsInCell S (0, 0)) (squaresInCell Q (0, 0)) :=
          (hcov (0, 0)).mono_right (hsub (0, 0))
        obtain ⟨Z₀, ⟨_, hZ₀cov, _⟩, hZ₀card⟩ := exists_minSetCover hcov0
        have hp1c : p₁ ∈ pointsInCell S (0, 0) := mem_pointsInCell_iff.mpr ⟨by simp [S], hcell1⟩
        obtain ⟨q, hq, _⟩ := hZ₀cov p₁ hp1c
        rw [← hZ₀card]; exact Finset.card_pos.mpr ⟨q, hq⟩
      have hposR : (1 : ℝ) ≤
          (minSetCoverSize (pointsInCell S (0, 0)) (squaresInCell Q (0, 0)) : ℝ) := by
        exact_mod_cast hpos
      simp; linarith
    · subst h1
      have hpos : 1 ≤ minSetCoverSize (pointsInCell S (1, 0)) (squaresInCell Q (1, 0)) := by
        have hcov1 : IsSetCover (pointsInCell S (1, 0)) (squaresInCell Q (1, 0)) :=
          (hcov (1, 0)).mono_right (hsub (1, 0))
        obtain ⟨Z₁, ⟨_, hZ₁cov, _⟩, hZ₁card⟩ := exists_minSetCover hcov1
        have hp2c : p₂ ∈ pointsInCell S (1, 0) := mem_pointsInCell_iff.mpr ⟨by simp [S], hcell2⟩
        obtain ⟨q, hq, _⟩ := hZ₁cov p₂ hp2c
        rw [← hZ₁card]; exact Finset.card_pos.mpr ⟨q, hq⟩
      have hposR : (1 : ℝ) ≤
          (minSetCoverSize (pointsInCell S (1, 0)) (squaresInCell Q (1, 0)) : ℝ) := by
        exact_mod_cast hpos
      simp; linarith
    · simp
  have hdec := lem_decomp (c := 1) zero_le_one Qstar hsub hcov happrox
  set Z : Finset UnitSquare := (S.image cellOf).biUnion Qstar
  have hZeq : Z = Q := by
    ext q
    simp only [Z, Finset.mem_biUnion, Finset.mem_image, S, Q, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨cell, ⟨p, rfl | rfl, rfl⟩, hq⟩
      · rw [hcell1] at hq
        exact Or.inl (by simpa [Qstar] using hq)
      · rw [hcell2] at hq
        exact Or.inr (by simpa [Qstar] using hq)
    · rintro (rfl | rfl)
      · exact ⟨(0, 0), ⟨p₁, Or.inl rfl, hcell1⟩, by simp [Qstar]⟩
      · exact ⟨(1, 0), ⟨p₂, Or.inr rfl, hcell2⟩, by simp [Qstar]⟩
  have hply2 : 2 ≤ ply Z := by
    have hpm : 2 ≤ pointMemb (mkPt2 1 0) Z := by
      rw [pointMemb_eq_card_filter, hZeq]
      have hf : Q.filter (fun q ↦ mkPt2 1 0 ∈ q) = Q := by
        refine Finset.filter_true_of_mem fun q hq ↦ ?_
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · simp [mem_unitSquare_iff, q₁]
        · simp [mem_unitSquare_iff, q₂]; norm_num
      rw [hf]
      exact (Finset.card_pair hqne).ge
    exact hpm.trans (pointMemb_le_ply (mkPt2 1 0) Z)
  exact ⟨S, Q, Z, Finset.card_pair hpne, Finset.card_pair hqne, hdec.1, hdec.2.1, hply2, hdec.2.2⟩

/-- Concrete non-degenerate witness instantiating **Theorem 4.2** (`thm_reduction`) on unit disks
(`unitDisks_isFat`) with two distinct points and two distinct overlapping unit disks (ply `= 2`). -/
theorem witness_thm_reduction_disks :
    ∃ (ρ : ℝ) (S : List (Point 2)) (R Z : List Disk),
      0 ≤ ρ ∧
      (toFset S).card = 2 ∧
      (toFset R).card = 2 ∧
      IsSetCover (toFset S) (toFset R) ∧
      toFset Z ⊆ toFset R ∧
      IsSetCover (toFset S) (toFset Z) ∧
      2 ≤ ply (toFset Z) ∧
      (ply (toFset Z) : ℝ) ≤ ρ * (mpgscOpt (toFset S) (toFset R) : ℝ) := by
  classical
  have hT : ∀ a b : ℕ, 2 * a * 2 ^ a + 2 * b * 2 ^ b ≤ 2 * (a + b) * 2 ^ (a + b) := by
    intro a b
    have h1 : 2 ^ a ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ b ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
    calc 2 * a * 2 ^ a + 2 * b * 2 ^ b
        ≤ 2 * a * 2 ^ (a + b) + 2 * b * 2 ^ (a + b) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
      _ = 2 * (a + b) * 2 ^ (a + b) := by ring
  obtain ⟨algMPGSC, ρ, _, _, hρ, hspec⟩ :=
    thm_reduction (d := 2) (Obj := Disk) (unitDisks_isFat zero_lt_one) zero_le_one hT
      exactMinCoverAlg (fun Sc Rc _ hcov ↦ exactMinCoverAlg_spec Sc Rc hcov)
  let p₁ : Point 2 := mkPt2 (-1) 0
  let p₂ : Point 2 := mkPt2 2 0
  let d₁ : Disk := ⟨mkPt2 0 0, 1, zero_lt_one⟩
  let d₂ : Disk := ⟨mkPt2 1 0, 1, zero_lt_one⟩
  let S := [p₁, p₂]
  let R := [d₁, d₂]
  have hpne : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun p : Point 2 ↦ p 0) h; simp [p₁, p₂] at this; norm_num at this
  have hdne : d₁ ≠ d₂ := fun h ↦ by
    have := congrArg (fun D : Disk ↦ D.center 0) h; simp [d₁, d₂] at this
  have hR_in : ∀ D ∈ R, (D : Set (Point 2)) ∈
      { s : Set (Point 2) | ∃ D' : Disk, D'.radius = 1 ∧ s = (D' : Set (Point 2)) } := by
    intro D hD
    simp only [R, List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  have hcov : IsSetCover (toFset S) (toFset R) := by
    intro p hp
    simp only [S, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨d₁, mem_toFset.mpr (by simp [R]), ?_⟩
      rw [mem_disk_iff_sq]; simp [p₁, d₁]
    · refine ⟨d₂, mem_toFset.mpr (by simp [R]), ?_⟩
      rw [mem_disk_iff_sq]; simp [p₂, d₂]; norm_num
  obtain ⟨hZsub, hZcov, hZply, _⟩ := hspec S R hR_in hcov
  have hd1Z : d₁ ∈ toFset (algMPGSC S R).ret := by
    obtain ⟨D, hDZ, hp1D⟩ := hZcov p₁ (mem_toFset.mpr (by simp [S]))
    have hDR := hZsub hDZ
    simp only [R, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hDR
    rcases hDR with rfl | rfl
    · exact hDZ
    · rw [mem_disk_iff_sq] at hp1D; simp [p₁, d₂] at hp1D; norm_num at hp1D
  have hd2Z : d₂ ∈ toFset (algMPGSC S R).ret := by
    obtain ⟨D, hDZ, hp2D⟩ := hZcov p₂ (mem_toFset.mpr (by simp [S]))
    have hDR := hZsub hDZ
    simp only [R, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hDR
    rcases hDR with rfl | rfl
    · rw [mem_disk_iff_sq] at hp2D; simp [p₂, d₁] at hp2D
    · exact hDZ
  have hply2 : 2 ≤ ply (toFset (algMPGSC S R).ret) := by
    have hpm : 2 ≤ pointMemb (mkPt2 (1 / 2) 0) (toFset (algMPGSC S R).ret) := by
      rw [pointMemb_eq_card_filter]
      have hsub2 : ({d₁, d₂} : Finset Disk) ⊆
          (toFset (algMPGSC S R).ret).filter (fun D ↦ mkPt2 (1 / 2) 0 ∈ D) := by
        intro D hD
        simp only [Finset.mem_insert, Finset.mem_singleton] at hD
        rw [Finset.mem_filter]
        rcases hD with rfl | rfl
        · exact ⟨hd1Z, by rw [mem_disk_iff_sq]; simp [d₁]; norm_num⟩
        · exact ⟨hd2Z, by rw [mem_disk_iff_sq]; simp [d₂]; norm_num⟩
      exact (Finset.card_pair hdne).symm.trans_le (Finset.card_le_card hsub2)
    exact hpm.trans (pointMemb_le_ply (mkPt2 (1 / 2) 0) _)
  have hScard : (toFset S).card = 2 := by
    have : toFset S = {p₁, p₂} := by ext x; simp [S]
    rw [this, Finset.card_pair hpne]
  have hRcard : (toFset R).card = 2 := by
    have : toFset R = {d₁, d₂} := by ext x; simp [R]
    rw [this, Finset.card_pair hdne]
  exact ⟨ρ, S, R, (algMPGSC S R).ret, hρ, hScard, hRcard, hcov,
    hZsub, hZcov, hply2, hZply⟩

/-- Concrete non-degenerate witness instantiating **Theorem 1.4** (`thm_ply_unitSquares`) on two
distinct points and two distinct overlapping unit squares (ply `= 2`). -/
theorem witness_thm_ply_unitSquares :
    ∃ (ρ : ℝ) (S : List (Point 2)) (R Z : List UnitSquare),
      0 ≤ ρ ∧
      (toFset S).card = 2 ∧
      (toFset R).card = 2 ∧
      IsSetCover (toFset S) (toFset R) ∧
      toFset Z ⊆ toFset R ∧
      IsSetCover (toFset S) (toFset Z) ∧
      2 ≤ ply (toFset Z) ∧
      (ply (toFset Z) : ℝ) ≤ ρ * (mpgscOpt (toFset S) (toFset R) : ℝ) := by
  classical
  obtain ⟨alg, ρ, _, hρ, hspec⟩ := thm_ply_unitSquares
  let p₁ : Point 2 := mkPt2 0 0
  let p₂ : Point 2 := mkPt2 (3 / 2) 0
  let q₁ : UnitSquare := ⟨1, 1⟩
  let q₂ : UnitSquare := ⟨2, 1⟩
  let S := [p₁, p₂]
  let R := [q₁, q₂]
  have hpne : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun p : Point 2 ↦ p 0) h; simp [p₁, p₂] at this; norm_num at this
  have hqne : q₁ ≠ q₂ := fun h ↦ by
    have := congrArg UnitSquare.x h; simp [q₁, q₂] at this
  have hcov : IsSetCover (toFset S) (toFset R) := by
    intro p hp
    simp only [S, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨q₁, mem_toFset.mpr (by simp [R]), by simp [mem_unitSquare_iff, p₁, q₁]⟩
    · exact ⟨q₂, mem_toFset.mpr (by simp [R]), by simp [mem_unitSquare_iff, p₂, q₂]; norm_num⟩
  obtain ⟨hZsub, hZcov, hZply, _⟩ := hspec S R hcov
  have hq1Z : q₁ ∈ toFset (alg S R).ret := by
    obtain ⟨q, hq, hp1q⟩ := hZcov p₁ (mem_toFset.mpr (by simp [S]))
    have hqR := hZsub hq
    simp only [R, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hqR
    rcases hqR with rfl | rfl
    · exact hq
    · simp only [mem_unitSquare_iff, p₁, q₂, mkPt2_zero] at hp1q; linarith
  have hq2Z : q₂ ∈ toFset (alg S R).ret := by
    obtain ⟨q, hq, hp2q⟩ := hZcov p₂ (mem_toFset.mpr (by simp [S]))
    have hqR := hZsub hq
    simp only [R, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hqR
    rcases hqR with rfl | rfl
    · simp only [mem_unitSquare_iff, p₂, q₁, mkPt2_zero] at hp2q; linarith
    · exact hq
  have hply2 : 2 ≤ ply (toFset (alg S R).ret) := by
    have hpm : 2 ≤ pointMemb (mkPt2 1 0) (toFset (alg S R).ret) := by
      rw [pointMemb_eq_card_filter]
      have hsub2 : ({q₁, q₂} : Finset UnitSquare) ⊆
          (toFset (alg S R).ret).filter (fun q ↦ mkPt2 1 0 ∈ q) := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [Finset.mem_filter]
        rcases hq with rfl | rfl
        · exact ⟨hq1Z, by simp [mem_unitSquare_iff, q₁]⟩
        · exact ⟨hq2Z, by simp [mem_unitSquare_iff, q₂]; norm_num⟩
      exact (Finset.card_pair hqne).symm.trans_le (Finset.card_le_card hsub2)
    exact hpm.trans (pointMemb_le_ply (mkPt2 1 0) _)
  have hScard : (toFset S).card = 2 := by
    have : toFset S = {p₁, p₂} := by ext x; simp [S]
    rw [this, Finset.card_pair hpne]
  have hRcard : (toFset R).card = 2 := by
    have : toFset R = {q₁, q₂} := by ext x; simp [R]
    rw [this, Finset.card_pair hqne]
  exact ⟨ρ, S, R, (alg S R).ret, hρ, hScard, hRcard, hcov, hZsub, hZcov, hply2, hZply⟩

/-- Concrete non-degenerate witness instantiating **Theorem 1.4** (`thm_ply_similarlySizedSquares`)
for side-length range `[1, 2]` on two distinct points and two distinct overlapping squares of
unequal side lengths `1` and `2` (ply `= 2`). -/
theorem witness_thm_ply_similarlySizedSquares :
    ∃ (ρ : ℝ) (S : List (Point 2)) (R Z : List AxisSquare),
      0 ≤ ρ ∧
      (toFset S).card = 2 ∧
      (toFset R).card = 2 ∧
      (∀ Q ∈ R, (1 : ℝ) ≤ Q.side ∧ Q.side ≤ 2) ∧
      IsSetCover (toFset S) (toFset R) ∧
      toFset Z ⊆ toFset R ∧
      IsSetCover (toFset S) (toFset Z) ∧
      2 ≤ ply (toFset Z) ∧
      (ply (toFset Z) : ℝ) ≤ ρ * (mpgscOpt (toFset S) (toFset R) : ℝ) := by
  classical
  obtain ⟨alg, ρ, _, hρ, hspec⟩ := thm_ply_similarlySizedSquares (a := 1) (b := 2)
    zero_lt_one (by norm_num)
  let p₁ : Point 2 := mkPt2 0 0
  let p₂ : Point 2 := mkPt2 (5 / 2) 0
  let q₁ : AxisSquare := ⟨0, 0, 1, zero_lt_one⟩
  let q₂ : AxisSquare := ⟨1, 0, 2, by norm_num⟩
  let S := [p₁, p₂]
  let R := [q₁, q₂]
  have hpne : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun p : Point 2 ↦ p 0) h; simp [p₁, p₂] at this; norm_num at this
  have hqne : q₁ ≠ q₂ := fun h ↦ by
    have := congrArg AxisSquare.side h; simp [q₁, q₂] at this
  have hside : ∀ Q ∈ R, (1 : ℝ) ≤ Q.side ∧ Q.side ≤ 2 := by
    intro Q hQ
    simp only [R, List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl <;> simp [q₁, q₂]
  have hcov : IsSetCover (toFset S) (toFset R) := by
    intro p hp
    simp only [S, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨q₁, mem_toFset.mpr (by simp [R]), by simp [mem_axisSquare_iff, p₁, q₁]⟩
    · exact ⟨q₂, mem_toFset.mpr (by simp [R]), by simp [mem_axisSquare_iff, p₂, q₂]; norm_num⟩
  obtain ⟨hZsub, hZcov, hZply, _⟩ := hspec S R hside hcov
  have hq1Z : q₁ ∈ toFset (alg S R).ret := by
    obtain ⟨q, hq, hp1q⟩ := hZcov p₁ (mem_toFset.mpr (by simp [S]))
    have hqR := hZsub hq
    simp only [R, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hqR
    rcases hqR with rfl | rfl
    · exact hq
    · simp only [mem_axisSquare_iff, p₁, q₂, mkPt2_zero] at hp1q; linarith
  have hq2Z : q₂ ∈ toFset (alg S R).ret := by
    obtain ⟨q, hq, hp2q⟩ := hZcov p₂ (mem_toFset.mpr (by simp [S]))
    have hqR := hZsub hq
    simp only [R, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hqR
    rcases hqR with rfl | rfl
    · simp only [mem_axisSquare_iff, p₂, q₁, mkPt2_zero] at hp2q; linarith
    · exact hq
  have hply2 : 2 ≤ ply (toFset (alg S R).ret) := by
    have hpm : 2 ≤ pointMemb (mkPt2 1 0) (toFset (alg S R).ret) := by
      rw [pointMemb_eq_card_filter]
      have hsub2 : ({q₁, q₂} : Finset AxisSquare) ⊆
          (toFset (alg S R).ret).filter (fun q ↦ mkPt2 1 0 ∈ q) := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [Finset.mem_filter]
        rcases hq with rfl | rfl
        · exact ⟨hq1Z, by simp [mem_axisSquare_iff, q₁]⟩
        · exact ⟨hq2Z, by simp [mem_axisSquare_iff, q₂]⟩
      exact (Finset.card_pair hqne).symm.trans_le (Finset.card_le_card hsub2)
    exact hpm.trans (pointMemb_le_ply (mkPt2 1 0) _)
  have hScard : (toFset S).card = 2 := by
    have : toFset S = {p₁, p₂} := by ext x; simp [S]
    rw [this, Finset.card_pair hpne]
  have hRcard : (toFset R).card = 2 := by
    have : toFset R = {q₁, q₂} := by ext x; simp [R]
    rw [this, Finset.card_pair hqne]
  exact ⟨ρ, S, R, (alg S R).ret, hρ, hScard, hRcard, hside, hcov, hZsub, hZcov, hply2, hZply⟩

end Papers.arxiv_2305_03985

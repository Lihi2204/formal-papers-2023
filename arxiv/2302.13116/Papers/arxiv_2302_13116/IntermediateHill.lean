module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2302_13116.IntermediateColor
public import Papers.arxiv_2302_13116.LowerBoundsBase
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hill-Bounded Marked Contexts and Their $\mathsf{AC}^0$ Characterization (Section 5.4)

This module defines the local hill-matching predicates and proves that hill-bounded marked
contexts `hillBoundedContextLang V n` are recognized in $\mathsf{AC}^0$ and characterize the
positive-height contexts of bounded hill width in Section 5.4 of
*"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`).

## Main definitions

* `IsLocalCallMatched`, `IsLocalRetMatched`, `IsHillUnmatchedCall`, `IsHillUnmatchedRet`
* `HillBoundedLeft`, `HillBoundedRight`, `hillBoundedContextLang`, `wmWords2ToN`

## Main results

* `wellMatched_of_hillBounded`, `hillBounded_and_color_of_stair`, `hillBounded_of_stair`
* `mem_wmWords2ToN_iff`, `hillBoundedContextLang_inAC0`
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Hill-bounded marked contexts and `AC^0` recognition -/

/-- Position `i` in `u` starts a well-matched infix of `u` of length between `2` and `n`. -/
@[expose] def IsLocalCallMatched {α : Type*} (V : VPAlphabet α) (n : ℕ) (u : List α)
    (i : ℕ) : Prop :=
  ∃ j : ℕ, i < j ∧ j < u.length ∧ j - i + 1 ≤ n ∧
    WellMatched V ((u.drop i).take (j - i + 1))

/-- Position `j` in `u` ends a well-matched infix of `u` of length between `2` and `n`. -/
@[expose] def IsLocalRetMatched {α : Type*} (V : VPAlphabet α) (n : ℕ) (u : List α)
    (j : ℕ) : Prop :=
  ∃ i : ℕ, i < j ∧ j < u.length ∧ j - i + 1 ≤ n ∧
    WellMatched V ((u.drop i).take (j - i + 1))

/-- Position `i` in `u` is a call not matched within distance `n` inside `u` (`P_call` in
`longversion.tex:6032`). -/
@[expose] def IsHillUnmatchedCall {α : Type*} (V : VPAlphabet α) (n : ℕ) (u : List α)
    (i : ℕ) : Prop :=
  ∃ hi : i < u.length, V.IsCall (u[i]'hi) ∧ ¬ IsLocalCallMatched V n u i

/-- Position `j` in `v` is a return not matched within distance `n` inside `v` (`P_ret` in
`longversion.tex:6041`). -/
@[expose] def IsHillUnmatchedRet {α : Type*} (V : VPAlphabet α) (n : ℕ) (v : List α)
    (j : ℕ) : Prop :=
  ∃ hj : j < v.length, V.IsRet (v[j]'hj) ∧ ¬ IsLocalRetMatched V n v j

/-- Left-half hill-boundedness condition: `u ≠ []`, every return in `u` is matched within `n`,
and `u` has at least one `P_call` position. -/
@[expose] def HillBoundedLeft {α : Type*} (V : VPAlphabet α) (n : ℕ) (u : List α) : Prop :=
  u ≠ [] ∧
  (∀ (j : ℕ) (hj : j < u.length), V.IsRet (u[j]'hj) → IsLocalRetMatched V n u j) ∧
  (∃ i : ℕ, IsHillUnmatchedCall V n u i)

/-- Right-half hill-boundedness condition: `v ≠ []`, every call in `v` is matched within `n`,
and `v` has at least one `P_ret` position. -/
@[expose] def HillBoundedRight {α : Type*} (V : VPAlphabet α) (n : ℕ) (v : List α) : Prop :=
  v ≠ [] ∧
  (∀ (i : ℕ) (hi : i < v.length), V.IsCall (v[i]'hi) → IsLocalCallMatched V n v i) ∧
  (∃ j : ℕ, IsHillUnmatchedRet V n v j)

/-- Pure `FO[arb]` hill-bounded marked-context language $H_n \subseteq (\Sigma \cup \{\#\})^*$. -/
@[expose] def hillBoundedContextLang {α : Type*} (V : VPAlphabet α) (n : ℕ) :
    Language (Option α) :=
  { w | ∃ u v : List α,
      w = u.map some ++ [none] ++ v.map some ∧
      HillBoundedLeft V n u ∧ HillBoundedRight V n v }

private theorem wellMatched_reverse_dual {α : Type*} {V : VPAlphabet α} {w : List α}
    (hw : WellMatched V w) : WellMatched V.dual w.reverse := by
  induction hw with
  | nil => exact .nil
  | int hc => exact .int (V.isInt_dual.mpr hc)
  | wrap ha hb _ ih =>
    simpa [List.reverse_append, List.append_assoc] using
      WellMatched.wrap (V := V.dual) (V.isCall_dual.mpr hb) (V.isRet_dual.mpr ha) ih
  | append _ _ ih1 ih2 =>
    rw [List.reverse_append]; exact .append ih2 ih1

private theorem wellMatched_iff_reverse_dual {α : Type*} {V : VPAlphabet α} {w : List α} :
    WellMatched V.dual w.reverse ↔ WellMatched V w :=
  ⟨fun h => by
    have h2 := wellMatched_reverse_dual h
    simpa [VPAlphabet.dual_dual, List.reverse_reverse] using h2,
   wellMatched_reverse_dual⟩

private theorem heightDelta_prefix_nonneg_of_retMatched {α : Type*} {V : VPAlphabet α} {n : ℕ}
    {u : List α}
    (hret : ∀ (j : ℕ) (hj : j < u.length), V.IsRet (u[j]'hj) → IsLocalRetMatched V n u j) :
    ∀ k ≤ u.length, 0 ≤ heightDelta V (u.take k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases k with
    | zero => simp
    | succ m =>
      have hm : m < u.length := by omega
      have htake : u.take (m + 1) = u.take m ++ [u[m]'hm] := List.take_succ_eq_append_getElem hm
      cases hkm : V.kind (u[m]'hm) with
      | call =>
        rw [htake, heightDelta_append, heightDelta_singleton, V.letterDelta_call hkm]
        have := ih m (by omega) (by omega); omega
      | int =>
        rw [htake, heightDelta_append, heightDelta_singleton, V.letterDelta_int hkm]
        have := ih m (by omega) (by omega); omega
      | ret =>
        obtain ⟨i, him, _, _, hwm⟩ := hret m hm hkm
        have hsplit : u.take (m + 1) = u.take i ++ (u.drop i).take (m - i + 1) := by
          refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
          simp only [List.length_take] at ht₁
          rw [List.getElem_take]
          by_cases hti : t < i
          · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
          · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
            simp only [List.length_take, min_eq_left (by omega : i ≤ u.length)]
            congr 1; omega
        rw [hsplit, heightDelta_append, hwm.heightDelta_eq_zero, add_zero]
        exact ih i (by omega) (by omega)

private theorem heightDelta_gt_of_hillUnmatchedCall {α : Type*} {V : VPAlphabet α} {n : ℕ}
    {u : List α}
    (hret : ∀ (j : ℕ) (hj : j < u.length), V.IsRet (u[j]'hj) → IsLocalRetMatched V n u j)
    {i : ℕ} (hi : IsHillUnmatchedCall V n u i) :
    heightDelta V (u.take i) < heightDelta V u := by
  classical
  obtain ⟨hi_lt, hcall, hnotm⟩ := hi
  by_contra hle
  have hle' : heightDelta V u ≤ heightDelta V (u.take i) := by omega
  have hex : ∃ j : ℕ, i < j ∧ j < u.length ∧
      heightDelta V (u.take (j + 1)) ≤ heightDelta V (u.take i) := by
    refine ⟨u.length - 1, ?_, by omega, ?_⟩
    · by_contra hge
      have hi_last : i = u.length - 1 := by omega
      have h1 : u = u.take i ++ [u[i]'hi_lt] := by
        have := List.take_succ_eq_append_getElem hi_lt
        rw [show i + 1 = u.length by omega, List.take_length] at this; exact this
      have hd := congrArg (heightDelta V) h1
      rw [heightDelta_append, heightDelta_singleton, V.letterDelta_call hcall] at hd
      omega
    · rw [show u.length - 1 + 1 = u.length by omega, List.take_length]; exact hle'
  let j := Nat.find hex
  have hj_spec := Nat.find_spec hex
  have hj_min : ∀ k : ℕ, i < k → k < j →
      heightDelta V (u.take i) < heightDelta V (u.take (k + 1)) := by
    intro k hik hkj
    by_contra hnot
    exact Nat.find_min hex hkj ⟨hik, by omega, by omega⟩
  have hgt_all : ∀ t : ℕ, i < t → t ≤ j →
      heightDelta V (u.take i) < heightDelta V (u.take t) := by
    intro t hit htj
    by_cases ht1 : t = i + 1
    · rw [ht1, List.take_succ_eq_append_getElem hi_lt, heightDelta_append, heightDelta_singleton,
        V.letterDelta_call hcall]; omega
    · exact hj_min (t - 1) (by omega) (by omega) |> fun h => by
        rwa [show t - 1 + 1 = t by omega] at h
  have hstep_j : u.take (j + 1) = u.take j ++ [u[j]'hj_spec.2.1] :=
    List.take_succ_eq_append_getElem hj_spec.2.1
  have hgt_j := hgt_all j hj_spec.1 le_rfl
  have hj_ret : V.IsRet (u[j]'hj_spec.2.1) := by
    have hdj := hj_spec.2.2
    rw [hstep_j, heightDelta_append, heightDelta_singleton] at hdj
    cases hkj : V.kind (u[j]'hj_spec.2.1) with
    | ret => exact hkj
    | call => rw [V.letterDelta_call hkj] at hdj; omega
    | int => rw [V.letterDelta_int hkj] at hdj; omega
  have hdj_eq : heightDelta V (u.take (j + 1)) = heightDelta V (u.take i) := by
    have hdj := hj_spec.2.2
    rw [hstep_j, heightDelta_append, heightDelta_singleton, V.letterDelta_ret hj_ret] at hdj ⊢
    omega
  have hslice_wm : WellMatched V ((u.drop i).take (j - i + 1)) := by
    have hsplit : u.take (j + 1) = u.take i ++ (u.drop i).take (j - i + 1) := by
      refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
      simp only [List.length_take] at ht₁
      rw [List.getElem_take]
      by_cases hti : t < i
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
        simp only [List.length_take, min_eq_left (by omega : i ≤ u.length)]
        congr 1; omega
    rw [wellMatched_iff_heightDelta]
    refine ⟨?_, fun p q hpq => ?_⟩
    · have := congrArg (heightDelta V) hsplit
      rw [heightDelta_append, hdj_eq] at this; omega
    · have hp_len : p.length ≤ j - i + 1 := by
        have := congrArg List.length hpq; simp only [List.length_append, List.length_take,
          List.length_drop] at this; omega
      have htake_p : u.take (i + p.length) = u.take i ++ p := by
        have h1 := congrArg (List.take (i + p.length)) hsplit
        rw [List.take_take, min_eq_left (by omega), hpq, ← List.append_assoc] at h1
        have hlen : i + p.length = (u.take i ++ p).length := by simp; omega
        conv at h1 => rhs; rw [hlen]
        rw [List.take_left] at h1
        exact h1
      have hd_p := congrArg (heightDelta V) htake_p
      rw [heightDelta_append] at hd_p
      by_cases hp0 : p.length = 0
      · have : p = [] := List.eq_nil_of_length_eq_zero hp0; simp [this]
      · by_cases hpend : i + p.length = j + 1
        · rw [hpend, hdj_eq] at hd_p; omega
        · have := hgt_all (i + p.length) (by omega) (by omega); omega
  obtain ⟨i', hi'j, _, hi'len, hi'wm⟩ := hret j hj_spec.2.1 hj_ret
  have hi'_le : i' ≤ i := by
    by_contra hgt
    have hsplit' : u.take (j + 1) = u.take i' ++ (u.drop i').take (j - i' + 1) := by
      refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
      simp only [List.length_take] at ht₁
      rw [List.getElem_take]
      by_cases hti : t < i'
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
        simp only [List.length_take, min_eq_left (by omega : i' ≤ u.length)]
        congr 1; omega
    have hd' := congrArg (heightDelta V) hsplit'
    rw [heightDelta_append, hi'wm.heightDelta_eq_zero, add_zero, hdj_eq] at hd'
    have := hgt_all i' (by omega) (by omega); omega
  exact hnotm ⟨j, hj_spec.1, hj_spec.2.1, by omega, hslice_wm⟩

private theorem hillBoundedRight_iff_dual {α : Type*} {V : VPAlphabet α} {n : ℕ} {v : List α} :
    HillBoundedRight V n v ↔ HillBoundedLeft V.dual n v.reverse := by
  have hrev_slice : ∀ {i j : ℕ}, i < j → j < v.length →
      ((v.reverse.drop (v.length - 1 - j)).take (j - i + 1)) =
        ((v.drop i).take (j - i + 1)).reverse := by
    intro i j hij hj
    refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
    simp only [List.length_take, List.length_drop, List.length_reverse] at ht₁
    rw [List.getElem_take, List.getElem_drop, List.getElem_reverse, List.getElem_reverse,
      List.getElem_take, List.getElem_drop]
    simp only [List.length_take, List.length_drop, min_eq_left (by omega : j - i + 1 ≤
      v.length - i)]
    congr 1; omega
  have hmatch_iff : ∀ {i : ℕ} (hi : i < v.length),
      IsLocalCallMatched V n v i ↔ IsLocalRetMatched V.dual n v.reverse (v.length - 1 - i) := by
    intro i hi
    constructor
    · rintro ⟨j, hij, hj, hlen, hwm⟩
      refine ⟨v.length - 1 - j, by omega, by simp; omega, by omega, ?_⟩
      have hsub : v.length - 1 - i - (v.length - 1 - j) + 1 = j - i + 1 := by omega
      rw [hsub, hrev_slice hij hj]
      exact wellMatched_reverse_dual hwm
    · rintro ⟨i', hi'l, _, hlen, hwm⟩
      refine ⟨v.length - 1 - i', by omega, by omega, by omega, ?_⟩
      have hsub : v.length - 1 - i - i' + 1 = (v.length - 1 - i') - i + 1 := by omega
      have hr := hrev_slice (i := i) (j := v.length - 1 - i') (by omega) (by omega)
      simp only [show v.length - 1 - (v.length - 1 - i') = i' by omega] at hr
      rw [hsub, hr] at hwm
      exact wellMatched_iff_reverse_dual.mp hwm
  have hret_iff : ∀ {j : ℕ} (hj : j < v.length),
      IsLocalRetMatched V n v j ↔ IsLocalCallMatched V.dual n v.reverse (v.length - 1 - j) := by
    intro j hj
    constructor
    · rintro ⟨i, hij, _, hlen, hwm⟩
      refine ⟨v.length - 1 - i, by omega, by simp; omega, by omega, ?_⟩
      have hsub : v.length - 1 - i - (v.length - 1 - j) + 1 = j - i + 1 := by omega
      rw [hsub, hrev_slice hij hj]
      exact wellMatched_reverse_dual hwm
    · rintro ⟨j', hj'1, hj'2, hlen, hwm⟩
      rw [List.length_reverse] at hj'2
      refine ⟨v.length - 1 - j', by omega, hj, by omega, ?_⟩
      have hsub : j' - (v.length - 1 - j) + 1 = j - (v.length - 1 - j') + 1 := by omega
      rw [hsub, hrev_slice (by omega) hj] at hwm
      exact wellMatched_iff_reverse_dual.mp hwm
  constructor
  · rintro ⟨hne, hcall, ⟨j, hj, hjr, hnj⟩⟩
    refine ⟨by simpa using hne, fun k hk hkr => ?_, ?_⟩
    · rw [List.length_reverse] at hk
      rw [List.getElem_reverse] at hkr
      have hc := hcall (v.length - 1 - k) (by omega) (V.isRet_dual.mp hkr)
      simpa [show v.length - 1 - (v.length - 1 - k) =
        k by omega] using (hmatch_iff (by omega)).mp hc
    · refine ⟨v.length - 1 - j, by simp; omega, ?_, fun hm => hnj ((hret_iff hj).mpr hm)⟩
      rw [List.getElem_reverse]
      have : v.length - 1 - (v.length - 1 - j) = j := by omega
      simpa [this] using V.isCall_dual.mpr hjr
  · rintro ⟨hne, hret, ⟨k, hk, hkc, hnk⟩⟩
    rw [List.length_reverse] at hk
    refine ⟨by simpa using hne, fun i hi hic => ?_, ?_⟩
    · have hr := hret (v.length - 1 - i) (by simp; omega) (by
        rw [List.getElem_reverse]
        simpa [show v.length - 1 - (v.length - 1 - i) = i by omega] using V.isRet_dual.mpr hic)
      exact (hmatch_iff hi).mpr hr
    · refine ⟨v.length - 1 - k, by omega, ?_, fun hm => hnk ?_⟩
      · rw [List.getElem_reverse] at hkc; exact V.isCall_dual.mp hkc
      · simpa [show v.length - 1 - (v.length - 1 - k) = k by omega] using
          (hret_iff (by omega)).mp hm

/-- Key soundness property of $H_n$: if `u` and `v` are hill-bounded and have cancelling total
height deltas, then `u ++ v` is well-matched with strictly positive context height `0 < Δ(u)`. -/
theorem wellMatched_of_hillBounded {α : Type*} {V : VPAlphabet α} {n : ℕ} {u v : List α}
    (hu : HillBoundedLeft V n u) (hv : HillBoundedRight V n v)
    (hsum : heightDelta V u + heightDelta V v = 0) :
    WellMatched V (u ++ v) ∧ 0 < heightDelta V u := by
  have hpref_u := heightDelta_prefix_nonneg_of_retMatched hu.2.1
  obtain ⟨i, hi⟩ := hu.2.2
  have hu_pos : 0 < heightDelta V u := by
    have h1 := heightDelta_gt_of_hillUnmatchedCall hu.2.1 hi
    have h2 := hpref_u i (le_of_lt hi.1)
    omega
  have hv_dual := hillBoundedRight_iff_dual.mp hv
  have hpref_vd := heightDelta_prefix_nonneg_of_retMatched hv_dual.2.1
  have hsuff_v : ∀ p q : List α, v = p ++ q → heightDelta V q ≤ 0 := by
    intro p q hpq
    have htk : v.reverse.take q.length = q.reverse := by
      rw [hpq, List.reverse_append, show q.length = q.reverse.length by simp, List.take_left]
    have hnn := hpref_vd q.length (by rw [List.length_reverse, hpq, List.length_append]; omega)
    rw [htk, heightDelta_reverse_dual] at hnn; omega
  refine ⟨?_, hu_pos⟩
  rw [wellMatched_iff_heightDelta]
  refine ⟨by rw [heightDelta_append]; exact hsum, fun p q hpq => ?_⟩
  by_cases hlen : p.length ≤ u.length
  · have hp : p = u.take p.length := by
      have := congrArg (List.take p.length) hpq
      rw [List.take_left, List.take_append_of_le_length hlen] at this; exact this.symm
    rw [hp]; exact hpref_u p.length hlen
  · have hq : v = p.drop u.length ++ q := by
      have := congrArg (List.drop u.length) hpq
      rw [List.drop_left, List.drop_append_of_le_length (by omega)] at this; exact this
    have hq_np := hsuff_v _ q hq
    have hd := congrArg (heightDelta V) hpq
    rw [heightDelta_append, heightDelta_append, hsum] at hd; omega

private theorem wellMatched_local_match_left {α : Type*} {V : VPAlphabet α} {w : List α}
    (hw : WellMatched V w) :
    (∀ (j : ℕ) (hj : j < w.length), V.IsRet (w[j]'hj) →
      ∃ i < j, WellMatched V ((w.drop i).take (j - i + 1))) ∧
    (∀ (i : ℕ) (hi : i < w.length), V.IsCall (w[i]'hi) →
      ∃ j, i < j ∧ j < w.length ∧ WellMatched V ((w.drop i).take (j - i + 1))) := by
  have h1 : ∀ {V' : VPAlphabet α} (w : List α), WellMatched V' w →
      ∀ (j : ℕ) (hj : j < w.length), V'.IsRet (w[j]'hj) →
        ∃ i < j, WellMatched V' ((w.drop i).take (j - i + 1)) := by
    intro V' w hw j hj hret
    have hex : ∃ i < j, heightDelta V' (w.take i) = heightDelta V' (w.take (j + 1)) ∧
        ∀ k, i < k → k ≤ j → heightDelta V' (w.take (j + 1)) < heightDelta V' (w.take k) := by
      have hj_pos : 0 < heightDelta V' (w.take j) := by
        have hstep := List.take_succ_eq_append_getElem hj
        have hnn := hw.prefix_heightDelta_nonneg (w.take (j + 1)) (w.drop (j + 1))
          (List.take_append_drop _ _).symm
        rw [hstep, heightDelta_append, heightDelta_singleton, V'.letterDelta_ret hret] at hnn; omega
      have h0 : heightDelta V' (w.take 0) ≤ heightDelta V' (w.take (j + 1)) := by
        have hnn := hw.prefix_heightDelta_nonneg (w.take (j + 1)) (w.drop (j + 1))
          (List.take_append_drop _ _).symm
        simpa using hnn
      let S : Finset ℕ := (Finset.range j).filter fun i =>
        heightDelta V' (w.take i) ≤ heightDelta V' (w.take (j + 1))
      have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        by_contra h0j
        have hj0 : j = 0 := by omega
        subst hj0; simp at hj_pos), h0⟩
      let i := S.max' ⟨0, h0S⟩
      have hiS : i ∈ S := Finset.max'_mem S ⟨0, h0S⟩
      have hi_lt : i < j := Finset.mem_range.mp (Finset.mem_filter.mp hiS).1
      have hi_le : heightDelta V' (w.take i) ≤ heightDelta V' (w.take (j + 1)) :=
        (Finset.mem_filter.mp hiS).2
      have hgt : ∀ k, i < k → k ≤ j →
        heightDelta V' (w.take (j + 1)) < heightDelta V' (w.take k) := by
        intro k hik hkj
        by_cases hkj' : k = j
        · rw [hkj']
          have hstep := List.take_succ_eq_append_getElem hj
          rw [hstep, heightDelta_append, heightDelta_singleton, V'.letterDelta_ret hret]; omega
        · by_contra hle
          have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
          have := Finset.le_max' S k hkS; omega
      have hi_eq : heightDelta V' (w.take i) = heightDelta V' (w.take (j + 1)) := by
        have hi1 := hgt (i + 1) (by omega) (by omega)
        have hstep := List.take_succ_eq_append_getElem (by omega : i < w.length)
        rw [hstep, heightDelta_append, heightDelta_singleton] at hi1
        have := heightDelta_step_abs V' (w[i]'(by omega)); omega
      exact ⟨i, hi_lt, hi_eq, hgt⟩
    obtain ⟨i, hij, heq, hgt⟩ := hex
    refine ⟨i, hij, ?_⟩
    have hsplit : w.take (j + 1) = w.take i ++ (w.drop i).take (j - i + 1) := by
      refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
      simp only [List.length_take] at ht₁
      rw [List.getElem_take]
      by_cases hti : t < i
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
        simp only [List.length_take, min_eq_left (by omega : i ≤ w.length)]
        congr 1; omega
    rw [wellMatched_iff_heightDelta]
    refine ⟨?_, fun p q hpq => ?_⟩
    · have := congrArg (heightDelta V') hsplit; rw [heightDelta_append, heq] at this; omega
    · have hp_len : p.length ≤ j - i + 1 := by
        have := congrArg List.length hpq; simp only [List.length_append, List.length_take,
          List.length_drop] at this; omega
      have htake_p : w.take (i + p.length) = w.take i ++ p := by
        have h2 := congrArg (List.take (i + p.length)) hsplit
        rw [List.take_take, min_eq_left (by omega), hpq, ← List.append_assoc] at h2
        have hlen : i + p.length = (w.take i ++ p).length := by simp; omega
        conv at h2 => rhs; rw [hlen]
        rw [List.take_left] at h2
        exact h2
      have hd_p := congrArg (heightDelta V') htake_p
      rw [heightDelta_append] at hd_p
      by_cases hp0 : p.length = 0
      · have : p = [] := List.eq_nil_of_length_eq_zero hp0; simp [this]
      · by_cases hpend : i + p.length = j + 1
        · rw [hpend, ← heq] at hd_p; omega
        · have := hgt (i + p.length) (by omega) (by omega); omega
  refine ⟨h1 w hw, fun i hi hic => ?_⟩
  have hw' := wellMatched_reverse_dual hw
  have hret' : V.dual.IsRet (w.reverse[w.length - 1 - i]'(by simp; omega)) := by
    rw [List.getElem_reverse]
    simpa [show w.length - 1 - (w.length - 1 - i) = i by omega] using V.isRet_dual.mpr hic
  obtain ⟨k, hkl, hwm'⟩ := h1 w.reverse hw' (w.length - 1 - i) (by simp; omega) hret'
  refine ⟨w.length - 1 - k, by omega, by omega, ?_⟩
  have hrev_sl : ((w.reverse.drop k).take (w.length - 1 - i - k + 1)) =
      ((w.drop i).take ((w.length - 1 - k) - i + 1)).reverse := by
    refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
    simp only [List.length_take, List.length_drop, List.length_reverse] at ht₁
    rw [List.getElem_take, List.getElem_drop, List.getElem_reverse, List.getElem_reverse,
      List.getElem_take, List.getElem_drop]
    simp only [List.length_take, List.length_drop,
      min_eq_left (by omega : w.length - 1 - k - i + 1 ≤ w.length - i)]
    congr 1; omega
  rw [hrev_sl] at hwm'
  exact wellMatched_iff_reverse_dual.mp hwm'

/-- Completeness of $H_n$ and exactness of `P_call` / `P_ret` on bounded-hill stair
factorizations (`longversion.tex:6032–6076`). -/
theorem hillBounded_and_color_of_stair {α : Type*} {V : VPAlphabet α} {n : ℕ}
    (s : StairFactorization V) (hbd : s.hillsBoundedBy n) :
    (∀ (j : ℕ) (hj : j < s.toContext.left.length), V.IsRet (s.toContext.left[j]'hj) →
      IsLocalRetMatched V n s.toContext.left j) ∧
    (∀ (i : ℕ) (hi : i < s.toContext.right.length), V.IsCall (s.toContext.right[i]'hi) →
      IsLocalCallMatched V n s.toContext.right i) ∧
    (∀ (i : ℕ) (hi : i < s.toContext.left.length),
      (colorStair s).left[i]'(by rw [(colorStair_lengths s).1]; exact hi) =
        @ite _ (IsHillUnmatchedCall V n s.toContext.left i) (Classical.propDecidable _)
          (.orig (s.toContext.left[i]'hi)) (.tilde (s.toContext.left[i]'hi))) ∧
    (∀ (j : ℕ) (hj : j < s.toContext.right.length),
      (colorStair s).right[j]'(by rw [(colorStair_lengths s).2]; exact hj) =
        @ite _ (IsHillUnmatchedRet V n s.toContext.right j) (Classical.propDecidable _)
          (.orig (s.toContext.right[j]'hj)) (.bar (s.toContext.right[j]'hj))) := by
  classical
  have hprefix_nn : ∀ (st : StairFactorization V) (k : ℕ),
      0 ≤ heightDelta V (st.toContext.left.take k) := by
    intro st
    induction st with
    | base x y =>
      intro k
      exact x.prop.prefix_heightDelta_nonneg _ _ (List.take_append_drop k _).symm
    | step x y a b ha hb rest ih =>
      intro k
      have hL : (StairFactorization.step x y a b ha hb rest).toContext.left =
          x.val ++ [a] ++ rest.toContext.left := by
        simp [List.append_assoc]
      rw [hL]
      by_cases h1 : k ≤ x.val.length
      · rw [List.append_assoc, List.take_append_of_le_length h1]
        exact x.prop.prefix_heightDelta_nonneg _ _ (List.take_append_drop k _).symm
      · have htk : (x.val ++ [a] ++ rest.toContext.left).take k =
            x.val ++ [a] ++ rest.toContext.left.take (k - (x.val.length + 1)) := by
          rw [List.take_append, List.take_append]
          simp only [show k - x.val.length = 1 + (k - (x.val.length + 1)) by omega,
            List.take_of_length_le (by omega : x.val.length ≤ k),
            List.take_of_length_le (by simp : ([a] : List α).length ≤ 1 + (k - (x.val.length + 1))),
            List.length_append, List.length_singleton]
        rw [htk, heightDelta_append, heightDelta_append, x.prop.heightDelta_eq_zero,
          heightDelta_singleton, V.letterDelta_call ha]
        have := ih (k - (x.val.length + 1)); omega
  have hslice_append_left : ∀ (u₁ u₂ : List α) (i j : ℕ), i ≤ j → j < u₁.length →
      ((u₁ ++ u₂).drop i).take (j - i + 1) = (u₁.drop i).take (j - i + 1) := by
    intro u₁ u₂ i j hij hj
    refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
    simp only [List.length_take, List.length_drop, List.length_append] at ht₁
    rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
      List.getElem_append_left (by omega)]
  have hslice_append_right : ∀ (u₁ u₂ : List α) (i j : ℕ), u₁.length ≤ i →
      ((u₁ ++ u₂).drop i).take (j - i + 1) = (u₂.drop (i - u₁.length)).take (j - i + 1) := by
    intro u₁ u₂ i j hi
    simp only [List.drop_append, List.drop_eq_nil_of_le hi, List.nil_append]
  induction s with
  | base x y =>
    have hL : (StairFactorization.base x y).toContext.left = x.val := rfl
    have hR : (StairFactorization.base x y).toContext.right = y.val := rfl
    refine ⟨fun j hj hret => ?_, fun i hi hcall => ?_, fun i hi => ?_, fun j hj => ?_⟩
    · obtain ⟨i, hij, hwm⟩ := (wellMatched_local_match_left x.prop).1 j hj hret
      exact ⟨i, hij, hj, by simp only [hL] at hj; have := hbd.1; omega, hwm⟩
    · obtain ⟨j, hij, hj, hwm⟩ := (wellMatched_local_match_left y.prop).2 i hi hcall
      exact ⟨j, hij, hj, by have := hbd.2; omega, hwm⟩
    · have hnot : ¬ IsHillUnmatchedCall V n x.val i := by
        rintro ⟨_, hcall, hnm⟩
        obtain ⟨j, hij, hj, hwm⟩ := (wellMatched_local_match_left x.prop).2 i hi hcall
        exact hnm ⟨j, hij, hj, by have := hbd.1; omega, hwm⟩
      simp only [hL, hnot, ↓reduceIte, colorStair_base, Context.ofPair_left,
        tildeWord_eq_map, List.getElem_map]
    · have hnot : ¬ IsHillUnmatchedRet V n y.val j := by
        rintro ⟨_, hret, hnm⟩
        obtain ⟨i, hij, hwm⟩ := (wellMatched_local_match_left y.prop).1 j hj hret
        exact hnm ⟨i, hij, hj, by have := hbd.2; omega, hwm⟩
      simp only [hR, hnot, ↓reduceIte, colorStair_base,
        Context.ofPair_right, barWord_eq_map, List.getElem_map]
  | step x y a b ha hb rest ih =>
    obtain ⟨ih_ret, ih_call, ih_colL, ih_colR⟩ := ih hbd.2.2
    have hL : (StairFactorization.step x y a b ha hb rest).toContext.left =
        (x.val ++ [a]) ++ rest.toContext.left := by
      simp [List.append_assoc]
    have hR : (StairFactorization.step x y a b ha hb rest).toContext.right =
        rest.toContext.right ++ ([b] ++ y.val) := by
      simp
    have hcL : (colorStair (.step x y a b ha hb rest)).left =
        (tildeWord x.val ++ [.orig a]) ++ (colorStair rest).left := by
      simp
    have hcR : (colorStair (.step x y a b ha hb rest)).right =
        (colorStair rest).right ++ ([.orig b] ++ barWord y.val) := by
      simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj hret
      simp only [hL] at hj hret ⊢
      by_cases hj1 : j < x.val.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj1] at hret
        obtain ⟨i, hij, hwm⟩ := (wellMatched_local_match_left x.prop).1 j hj1 hret
        refine ⟨i, hij, hj, by have := hbd.1; omega, ?_⟩
        rw [List.append_assoc, hslice_append_left x.val _ i j (by omega) hj1]; exact hwm
      · by_cases hj2 : j = x.val.length
        · exfalso
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by omega)] at hret
          simp only [hj2, Nat.sub_self, List.getElem_singleton] at hret
          change V.kind a = .call at ha; change V.kind a = .ret at hret; rw [ha] at hret; cases hret
        · have hj' : j - (x.val.length + 1) < rest.toContext.left.length := by simp at hj; omega
          rw [List.getElem_append_right (by simp; omega)] at hret
          simp only [List.length_append, List.length_singleton] at hret
          obtain ⟨i', hi'j, _, hlen, hwm⟩ := ih_ret (j - (x.val.length + 1)) hj' hret
          refine ⟨x.val.length + 1 + i', by omega, hj, by omega, ?_⟩
          rw [hslice_append_right (x.val ++ [a]) rest.toContext.left _ _ (by simp)]
          have hsub1 : x.val.length + 1 + i' - (x.val ++ [a]).length = i' := by simp
          have hsub2 : j - (x.val.length + 1 + i') + 1 = j - (x.val.length + 1) - i' + 1 := by omega
          rw [hsub1, hsub2]; exact hwm
    · intro i hi hcall
      simp only [hR] at hi hcall ⊢
      by_cases hi1 : i < rest.toContext.right.length
      · rw [List.getElem_append_left hi1] at hcall
        obtain ⟨j, hij, hj, hlen, hwm⟩ := ih_call i hi1 hcall
        refine ⟨j, hij, by simp; omega, hlen, ?_⟩
        rw [hslice_append_left rest.toContext.right _ i j (by omega) hj]; exact hwm
      · by_cases hi2 : i = rest.toContext.right.length
        · exfalso
          rw [List.getElem_append_right (by omega)] at hcall
          simp only [hi2, Nat.sub_self, List.cons_append, List.getElem_cons_zero] at hcall
          change V.kind b = .ret at hb; change V.kind b =
            .call at hcall; rw [hb] at hcall; cases hcall
        · have hi' : i - (rest.toContext.right.length + 1) < y.val.length := by simp at hi; omega
          rw [List.getElem_append_right (by omega),
            List.getElem_append_right (by simp; omega)] at hcall
          simp only [List.length_singleton] at hcall
          obtain ⟨j', hij', hj', hwm⟩ := (wellMatched_local_match_left y.prop).2
            (i - (rest.toContext.right.length + 1)) hi' (by
              convert hcall using 2)
          refine ⟨rest.toContext.right.length + 1 + j', by omega, by simp; omega,
            by have := hbd.2.1; omega, ?_⟩
          rw [← List.append_assoc, hslice_append_right (rest.toContext.right ++ [b]) y.val _ _
            (by simp; omega)]
          have hsub1 : i - (rest.toContext.right ++ [b]).length =
              i - (rest.toContext.right.length + 1) := by simp
          have hsub2 : rest.toContext.right.length + 1 + j' - i + 1 =
              j' - (i - (rest.toContext.right.length + 1)) + 1 := by omega
          rw [hsub1, hsub2]; exact hwm
    · intro i hi
      by_cases hi1 : i < x.val.length
      · have hnot : ¬ IsHillUnmatchedCall V n
            (StairFactorization.step x y a b ha hb rest).toContext.left i := by
          rintro ⟨_, hcall, hnm⟩
          have hget : (StairFactorization.step x y a b ha hb rest).toContext.left[i]'hi =
              x.val[i]'hi1 := by
            have := List.getElem_of_eq hL hi
            rw [this, List.getElem_append_left (by simp; omega), List.getElem_append_left hi1]
          rw [hget] at hcall
          obtain ⟨j, hij, hj, hwm⟩ := (wellMatched_local_match_left x.prop).2 i hi1 hcall
          apply hnm
          refine ⟨j, hij, by simp; omega, by have := hbd.1; omega, ?_⟩
          simp only [hL, List.append_assoc]
          rw [hslice_append_left x.val _ i j (by omega) hj]; exact hwm
        simp only [hnot, ↓reduceIte]
        have hl1 : (colorStair (.step x y a b ha hb rest)).left[i]'
            (by rw [(colorStair_lengths _).1]; exact hi) = .tilde (x.val[i]'hi1) := by
          have := List.getElem_of_eq hcL (by rw [(colorStair_lengths _).1]; exact hi)
          rw [this, List.getElem_append_left (by simp [tildeWord_eq_map]; omega),
            List.getElem_append_left (by simp [tildeWord_eq_map]; omega)]
          simp [tildeWord_eq_map]
        have hl2 : (StairFactorization.step x y a b ha hb rest).toContext.left[i]'hi =
            x.val[i]'hi1 := by
          have := List.getElem_of_eq hL hi
          rw [this, List.getElem_append_left (by simp; omega), List.getElem_append_left hi1]
        rw [hl1, hl2]
      · by_cases hi2 : i = x.val.length
        · have hyes : IsHillUnmatchedCall V n
              (StairFactorization.step x y a b ha hb rest).toContext.left i := by
            have hget_a : (StairFactorization.step x y a b ha hb rest).toContext.left[i]'hi =
              a := by
              have := List.getElem_of_eq hL hi
              rw [this, List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by omega)]
              simp [hi2]
            refine ⟨hi, by rw [hget_a]; exact ha, ?_⟩
            rintro ⟨j, hij, hj, _, hwm⟩
            have hd0 := hwm.heightDelta_eq_zero
            have hsl : (((x.val ++ [a]) ++ rest.toContext.left).drop i).take (j - i + 1) =
                a :: rest.toContext.left.take (j - i) := by
              rw [hi2, List.append_assoc, List.drop_left, List.singleton_append]
              cases hji : j - x.val.length with
              | zero => omega
              | succ m =>
                rw [show m + 1 + 1 = (m + 1) + 1 from rfl, List.take_succ_cons]
            rw [hL, hsl, heightDelta_cons, V.letterDelta_call ha] at hd0
            have := hprefix_nn rest (j - i); omega
          simp only [hyes, ↓reduceIte]
          have hl1 : (colorStair (.step x y a b ha hb rest)).left[i]'
              (by rw [(colorStair_lengths _).1]; exact hi) = .orig a := by
            have := List.getElem_of_eq hcL (by rw [(colorStair_lengths _).1]; exact hi)
            rw [this, List.getElem_append_left (by simp [tildeWord_eq_map]; omega),
              List.getElem_append_right (by simp [tildeWord_eq_map]; omega)]
            simp [tildeWord_eq_map, hi2]
          have hl2 : (StairFactorization.step x y a b ha hb rest).toContext.left[i]'hi = a := by
            have := List.getElem_of_eq hL hi
            rw [this, List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by omega)]
            simp [hi2]
          rw [hl1, hl2]
        · have hi' : i - (x.val.length + 1) < rest.toContext.left.length := by
            rw [hL] at hi; simp at hi; omega
          have hiff : IsHillUnmatchedCall V n
              (StairFactorization.step x y a b ha hb rest).toContext.left i ↔
              IsHillUnmatchedCall V n rest.toContext.left (i - (x.val.length + 1)) := by
            have hget : (StairFactorization.step x y a b ha hb rest).toContext.left[i]'hi =
                rest.toContext.left[i - (x.val.length + 1)]'hi' := by
              have := List.getElem_of_eq hL hi
              rw [this, List.getElem_append_right (by simp; omega)]
              simp only [List.length_append, List.length_singleton]
            constructor
            · rintro ⟨_, hcall, hnm⟩
              refine ⟨hi', hget ▸ hcall, ?_⟩
              rintro ⟨j', hij', hj', hlen, hwm⟩
              apply hnm
              refine ⟨x.val.length + 1 + j', by omega, by rw [hL]; simp; omega, by omega, ?_⟩
              rw [hL, hslice_append_right (x.val ++ [a]) _ _ _ (by simp; omega)]
              have h1 : i - (x.val ++ [a]).length = i - (x.val.length + 1) := by simp
              have h2 : x.val.length + 1 + j' - i + 1 = j' - (i - (x.val.length + 1)) + 1 := by
                omega
              rw [h1, h2]; exact hwm
            · rintro ⟨_, hcall, hnm⟩
              refine ⟨hi, hget.symm ▸ hcall, ?_⟩
              rintro ⟨j, hij, hj, hlen, hwm⟩
              apply hnm
              refine ⟨j - (x.val.length + 1), by omega, by rw [hL] at hj; simp at hj; omega,
                by omega, ?_⟩
              rw [hL, hslice_append_right (x.val ++ [a]) _ _ _ (by simp; omega)] at hwm
              have h1 : i - (x.val ++ [a]).length = i - (x.val.length + 1) := by simp
              have h2 : j - i + 1 = j - (x.val.length + 1) - (i - (x.val.length + 1)) + 1 := by
                omega
              rw [h1, h2] at hwm; exact hwm
          have hl1 : (colorStair (.step x y a b ha hb rest)).left[i]'
              (by rw [(colorStair_lengths _).1]; exact hi) =
              (colorStair rest).left[i - (x.val.length + 1)]'
                (by rw [(colorStair_lengths _).1]; exact hi') := by
            have := List.getElem_of_eq hcL (by rw [(colorStair_lengths _).1]; exact hi)
            rw [this, List.getElem_append_right (by simp [tildeWord_eq_map]; omega)]
            simp only [List.length_append, tildeWord_eq_map, List.length_map, List.length_singleton]
          have hl2 : (StairFactorization.step x y a b ha hb rest).toContext.left[i]'hi =
              rest.toContext.left[i - (x.val.length + 1)]'hi' := by
            have := List.getElem_of_eq hL hi
            rw [this, List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_singleton]
          rw [hl1, hl2, ih_colL (i - (x.val.length + 1)) hi']
          simp only [hiff]
    · intro j hj
      by_cases hj1 : j < rest.toContext.right.length
      · have hiff : IsHillUnmatchedRet V n
            (StairFactorization.step x y a b ha hb rest).toContext.right j ↔
            IsHillUnmatchedRet V n rest.toContext.right j := by
          have hget : (StairFactorization.step x y a b ha hb rest).toContext.right[j]'hj =
              rest.toContext.right[j]'hj1 := by
            have := List.getElem_of_eq hR hj
            rw [this, List.getElem_append_left hj1]
          constructor
          · rintro ⟨_, hret, hnm⟩
            refine ⟨hj1, hget ▸ hret, ?_⟩
            rintro ⟨i', hi'j, _, hlen, hwm⟩
            apply hnm
            refine ⟨i', hi'j, hj, hlen, ?_⟩
            rw [hR, hslice_append_left rest.toContext.right _ i' j (by omega) hj1]; exact hwm
          · rintro ⟨_, hret, hnm⟩
            refine ⟨hj, hget.symm ▸ hret, ?_⟩
            rintro ⟨i', hi'j, _, hlen, hwm⟩
            apply hnm
            refine ⟨i', hi'j, hj1, hlen, ?_⟩
            rw [hR, hslice_append_left rest.toContext.right _ i' j (by omega) hj1] at hwm
            exact hwm
        have hr1 : (colorStair (.step x y a b ha hb rest)).right[j]'
            (by rw [(colorStair_lengths _).2]; exact hj) =
            (colorStair rest).right[j]'(by rw [(colorStair_lengths _).2]; exact hj1) := by
          have := List.getElem_of_eq hcR (by rw [(colorStair_lengths _).2]; exact hj)
          rw [this, List.getElem_append_left (by rw [(colorStair_lengths _).2]; exact hj1)]
        have hr2 : (StairFactorization.step x y a b ha hb rest).toContext.right[j]'hj =
            rest.toContext.right[j]'hj1 := by
          have := List.getElem_of_eq hR hj
          rw [this, List.getElem_append_left hj1]
        rw [hr1, hr2, ih_colR j hj1]
        simp only [hiff]
      · by_cases hj2 : j = rest.toContext.right.length
        · have hyes : IsHillUnmatchedRet V n
              (StairFactorization.step x y a b ha hb rest).toContext.right j := by
            have hget_b : (StairFactorization.step x y a b ha hb rest).toContext.right[j]'hj =
              b := by
              have := List.getElem_of_eq hR hj
              rw [this, List.getElem_append_right (by omega)]
              simp [hj2]
            refine ⟨hj, by rw [hget_b]; exact hb, ?_⟩
            rintro ⟨i', hi'j, _, _, hwm⟩
            have hd0 := hwm.heightDelta_eq_zero
            have hsl : ((rest.toContext.right ++ ([b] ++ y.val)).drop i').take (j - i' + 1) =
                rest.toContext.right.drop i' ++ [b] := by
              rw [hj2, ← List.append_assoc,
                hslice_append_left (rest.toContext.right ++ [b]) y.val i'
                  rest.toContext.right.length (by omega) (by simp)]
              refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
              simp only [List.length_take, List.length_drop, List.length_append,
                List.length_singleton] at ht₁
              rw [List.getElem_take, List.getElem_drop]
              by_cases ht : t < rest.toContext.right.length - i'
              · rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp; omega),
                  List.getElem_drop]
              · rw [List.getElem_append_right (by omega),
                List.getElem_append_right (by simp; omega)]
                simp only [List.length_drop, show i' + t - rest.toContext.right.length = 0 by omega,
                  show t - (rest.toContext.right.length - i') = 0 by omega, List.getElem_singleton]
            rw [hR, hsl, heightDelta_append, heightDelta_singleton, V.letterDelta_ret hb] at hd0
            -- Every suffix of `rest.toContext.right` has `heightDelta ≤ 0`!
            have hsuff_np : ∀ (st : StairFactorization V) (k : ℕ),
                heightDelta V (st.toContext.right.drop k) ≤ 0 := by
              intro st
              induction st with
              | base x₀ y₀ =>
                intro k
                change heightDelta V (y₀.val.drop k) ≤ 0
                have hnn := y₀.prop.prefix_heightDelta_nonneg (y₀.val.take k) (y₀.val.drop k)
                  (List.take_append_drop k _).symm
                have h0 := y₀.prop.heightDelta_eq_zero
                rw [← List.take_append_drop k y₀.val, heightDelta_append] at h0; omega
              | step x₀ y₀ a₀ b₀ ha₀ hb₀ rest₀ ih₀ =>
                intro k
                have hR₀ : (StairFactorization.step x₀ y₀ a₀ b₀ ha₀ hb₀ rest₀).toContext.right =
                    rest₀.toContext.right ++ [b₀] ++ y₀.val := by
                  simp [
                    List.append_assoc]
                rw [hR₀]
                by_cases hk : k ≤ rest₀.toContext.right.length
                · rw [List.append_assoc, List.drop_append_of_le_length hk,
                    heightDelta_append, heightDelta_append, heightDelta_singleton,
                    V.letterDelta_ret hb₀, y₀.prop.heightDelta_eq_zero]
                  have := ih₀ k; omega
                · have hsub : (rest₀.toContext.right ++ [b₀] ++ y₀.val).drop k =
                      y₀.val.drop (k - (rest₀.toContext.right.length + 1)) := by
                    simp only [List.drop_append,
                      List.drop_eq_nil_of_le (by simp; omega :
                        (rest₀.toContext.right ++ [b₀]).length ≤ k),
                      List.nil_append, List.length_append, List.length_singleton]
                  rw [hsub]
                  have hnn := y₀.prop.prefix_heightDelta_nonneg
                    (y₀.val.take (k - (rest₀.toContext.right.length + 1)))
                    (y₀.val.drop (k - (rest₀.toContext.right.length + 1)))
                    (List.take_append_drop _ _).symm
                  have h0 := y₀.prop.heightDelta_eq_zero
                  rw [← List.take_append_drop (k - (rest₀.toContext.right.length + 1)) y₀.val,
                    heightDelta_append] at h0; omega
            have := hsuff_np rest i'; omega
          simp only [hyes, ↓reduceIte]
          have hr1 : (colorStair (.step x y a b ha hb rest)).right[j]'
              (by rw [(colorStair_lengths _).2]; exact hj) = .orig b := by
            have := List.getElem_of_eq hcR (by rw [(colorStair_lengths _).2]; exact hj)
            rw [this, List.getElem_append_right (by rw [(colorStair_lengths _).2]; omega)]
            simp [(colorStair_lengths _).2, hj2]
          have hr2 : (StairFactorization.step x y a b ha hb rest).toContext.right[j]'hj = b := by
            have := List.getElem_of_eq hR hj
            rw [this, List.getElem_append_right (by omega)]
            simp [hj2]
          rw [hr1, hr2]
        · have hj' : j - (rest.toContext.right.length + 1) < y.val.length := by
            rw [hR] at hj; simp at hj; omega
          have hnot : ¬ IsHillUnmatchedRet V n
              (StairFactorization.step x y a b ha hb rest).toContext.right j := by
            rintro ⟨_, hret, hnm⟩
            have hget : (StairFactorization.step x y a b ha hb rest).toContext.right[j]'hj =
                y.val[j - (rest.toContext.right.length + 1)]'hj' := by
              have := List.getElem_of_eq hR hj
              rw [this, List.getElem_append_right (by omega),
                List.getElem_append_right (by simp; omega)]
              simp only [List.length_singleton]
              congr 1
            obtain ⟨i', hi'j, hwm⟩ := (wellMatched_local_match_left y.prop).1
              (j - (rest.toContext.right.length + 1)) hj' (hget ▸ hret)
            apply hnm
            refine ⟨rest.toContext.right.length + 1 + i', by omega, hj,
              (by have := hbd.2.1; omega), ?_⟩
            rw [hR, ← List.append_assoc, hslice_append_right (rest.toContext.right ++ [b]) y.val _ _
              (by simp)]
            have h1 : rest.toContext.right.length + 1 + i' - (rest.toContext.right ++ [b]).length =
                i' := by simp
            have h2 : j - (rest.toContext.right.length + 1 + i') + 1 =
                j - (rest.toContext.right.length + 1) - i' + 1 := by omega
            rw [h1, h2]; exact hwm
          simp only [hnot, ↓reduceIte]
          have hr1 : (colorStair (.step x y a b ha hb rest)).right[j]'
              (by rw [(colorStair_lengths _).2]; exact hj) =
              .bar (y.val[j - (rest.toContext.right.length + 1)]'hj') := by
            have := List.getElem_of_eq hcR (by rw [(colorStair_lengths _).2]; exact hj)
            rw [this, List.getElem_append_right (by rw [(colorStair_lengths _).2]; omega),
              List.getElem_append_right (by rw [(colorStair_lengths _).2]; simp; omega)]
            simp only [(colorStair_lengths _).2, List.length_singleton, barWord_eq_map,
              List.getElem_map]
            congr 2
          have hr2 : (StairFactorization.step x y a b ha hb rest).toContext.right[j]'hj =
              y.val[j - (rest.toContext.right.length + 1)]'hj' := by
            have := List.getElem_of_eq hR hj
            rw [this, List.getElem_append_right (by omega),
              List.getElem_append_right (by simp; omega)]
            simp only [List.length_singleton]
            congr 1
          rw [hr1, hr2]

/-- Every positive-height context `c` with `(stairFactor c).hillsBoundedBy n` belongs to $H_n$. -/
theorem hillBounded_of_stair {α : Type*} {V : VPAlphabet α} {n : ℕ} {c : Context V}
    (hd : 0 < c.delta) (hbd : (stairFactor c).hillsBoundedBy n) :
    HillBoundedLeft V n c.left ∧ HillBoundedRight V n c.right := by
  have hmain := hillBounded_and_color_of_stair (stairFactor c) hbd
  have hL_eq : (stairFactor c).toContext.left = c.left :=
    congrArg Context.left (stairFactor_toContext c)
  have hR_eq : (stairFactor c).toContext.right = c.right :=
    congrArg Context.right (stairFactor_toContext c)
  have hretL := hmain.1
  rw [hL_eq] at hretL
  have hcallR := hmain.2.1
  rw [hR_eq] at hcallR
  have hpos := c.lengths_pos_of_delta_pos hd
  have hexL : ∃ i, IsHillUnmatchedCall V n c.left i := by
    cases hs : stairFactor c with
    | base x y =>
      have : c.delta = 0 := by
        rw [← stairFactor_toContext c, hs, StairFactorization.delta_toContext]; rfl
      omega
    | step x y a b ha hb rest =>
      have hL : c.left = x.val ++ [a] ++ rest.toContext.left := by
        rw [← stairFactor_toContext c, hs]
        simp [List.append_assoc]
      have hcol : (colorStair (stairFactor c)).left[x.val.length]'(by
          rw [(colorStair_lengths _).1, stairFactor_toContext, hL]; simp) = .orig a := by
        have h1 : (colorStair (stairFactor c)).left =
            tildeWord x.val ++ [.orig a] ++ (colorStair rest).left := by
          rw [hs]; simp [List.append_assoc]
        have h2 := List.getElem_of_eq h1 (i := x.val.length) (by rw [h1]; simp [tildeWord_eq_map])
        rw [h2, List.getElem_append_left (by simp [tildeWord_eq_map]),
          List.getElem_append_right (by simp [tildeWord_eq_map])]
        simp [tildeWord_eq_map]
      have hspec := hmain.2.2.1 x.val.length (by rw [hL_eq, hL]; simp)
      rw [hcol] at hspec
      by_contra hnot
      have hni : ¬ IsHillUnmatchedCall V n (stairFactor c).toContext.left x.val.length :=
        fun h => hnot ⟨_, hL_eq ▸ h⟩
      simp only [hni, ↓reduceIte] at hspec; cases hspec
  have hexR : ∃ j, IsHillUnmatchedRet V n c.right j := by
    cases hs : stairFactor c with
    | base x y =>
      have : c.delta = 0 := by
        rw [← stairFactor_toContext c, hs, StairFactorization.delta_toContext]; rfl
      omega
    | step x y a b ha hb rest =>
      have hR : c.right = rest.toContext.right ++ [b] ++ y.val := by
        rw [← stairFactor_toContext c, hs]
        simp [List.append_assoc]
      have hcol : (colorStair (stairFactor c)).right[rest.toContext.right.length]'(by
          rw [(colorStair_lengths _).2, stairFactor_toContext, hR]; simp) = .orig b := by
        have h1 : (colorStair (stairFactor c)).right =
            (colorStair rest).right ++ [.orig b] ++ barWord y.val := by
          rw [hs]; simp [List.append_assoc]
        have hlen_l : rest.toContext.right.length <
            ((colorStair rest).right ++ [UpsilonAlpha.orig b]).length := by
          simp only [List.length_append, List.length_singleton, (colorStair_lengths _).2]; omega
        have h2 := List.getElem_of_eq h1 (i := rest.toContext.right.length)
          (by rw [h1, List.length_append]; omega)
        rw [h2, List.getElem_append_left hlen_l,
          List.getElem_append_right (by rw [(colorStair_lengths _).2])]
        simp [(colorStair_lengths _).2]
      have hspec := hmain.2.2.2 rest.toContext.right.length (by rw [hR_eq, hR]; simp)
      rw [hcol] at hspec
      by_contra hnot
      have hnj : ¬ IsHillUnmatchedRet V n (stairFactor c).toContext.right
          rest.toContext.right.length :=
        fun h => hnot ⟨_, hR_eq ▸ h⟩
      simp only [hnj, ↓reduceIte] at hspec; cases hspec
  exact ⟨⟨List.ne_nil_of_length_pos hpos.1, hretL, hexL⟩,
         ⟨List.ne_nil_of_length_pos hpos.2, hcallR, hexR⟩⟩

/-- Finite list of all well-matched words of length `2 ≤ |x| ≤ n` (for `[Fintype α]`). -/
noncomputable def wmWords2ToN {α : Type*} [Fintype α] (V : VPAlphabet α) (n : ℕ) :
    List (List α) :=
  let : DecidableEq α := Classical.decEq α
  let allUpTo : ℕ → List (List α) := Nat.rec [[]] fun _ prev =>
    [] :: prev.flatMap fun w => Finset.univ.toList.map fun a => a :: w
  (allUpTo n).filter fun w => decide (2 ≤ w.length ∧ WellMatched V w)

theorem mem_wmWords2ToN_iff {α : Type*} [Fintype α] (V : VPAlphabet α) (n : ℕ)
    (w : List α) : w ∈ wmWords2ToN V n ↔ 2 ≤ w.length ∧ w.length ≤ n ∧ WellMatched V w := by
  classical
  have hall : ∀ (k : ℕ) (w : List α),
      w ∈ (Nat.rec (motive := fun _ => List (List α)) [[]] (fun _ prev =>
        [] :: prev.flatMap fun u => Finset.univ.toList.map fun a => a :: u) k) ↔ w.length ≤ k := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      change w ∈ [] :: _ ↔ _
      simp only [List.mem_cons, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and]
      cases w with
      | nil => simp
      | cons a rest =>
        simp only [reduceCtorEq, false_or, List.cons.injEq, List.length_cons]
        constructor
        · rintro ⟨u, hu, b, rfl, rfl⟩; have := (ih u).mp hu; omega
        · intro h; exact ⟨rest, (ih rest).mpr (by omega), a, rfl, rfl⟩
  simp only [wmWords2ToN, List.mem_filter, hall, decide_eq_true_eq]
  tauto

/-- Transparent negation connective on `WordFOFormula` with `IsFOArb` closure. -/
@[expose] def arbNot {α : Type*} {m : ℕ} (φ : WordFOFormula α m) : WordFOFormula α m :=
  .imp φ .falsum

/-- Transparent truth constant on `WordFOFormula` with `IsFOArb` closure. -/
@[expose] def arbTop {α : Type*} {m : ℕ} : WordFOFormula α m := arbNot .falsum

/-- Transparent conjunction connective on `WordFOFormula` with `IsFOArb` closure. -/
@[expose] def arbAnd {α : Type*} {m : ℕ} (φ ψ : WordFOFormula α m) : WordFOFormula α m :=
  arbNot (.imp φ (arbNot ψ))

/-- Transparent disjunction connective on `WordFOFormula` with `IsFOArb` closure. -/
@[expose] def arbOr {α : Type*} {m : ℕ} (φ ψ : WordFOFormula α m) : WordFOFormula α m :=
  .imp (arbNot φ) ψ

/-- Transparent universal quantifier on `WordFOFormula` with `IsFOArb` closure. -/
@[expose] def arbAll {α : Type*} {m : ℕ} (φ : WordFOFormula α (m + 1)) : WordFOFormula α m :=
  arbNot (.ex (arbNot φ))

/-- Transparent finite disjunction over a list of `WordFOFormula`s. -/
@[expose] def arbListOr {α : Type*} {m : ℕ} : List (WordFOFormula α m) → WordFOFormula α m
  | [] => .falsum
  | φ :: φs => arbOr φ (arbListOr φs)

/-- Transparent finite conjunction over a list of `WordFOFormula`s. -/
@[expose] def arbListAnd {α : Type*} {m : ℕ} : List (WordFOFormula α m) → WordFOFormula α m
  | [] => arbTop
  | φ :: φs => arbAnd φ (arbListAnd φs)

theorem realize_arbNot {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {φ : WordFOFormula α m} {v : Fin m → Fin ℓ} :
    (arbNot φ).Realize w M v ↔ ¬ φ.Realize w M v := Iff.rfl

theorem realize_arbTop {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {v : Fin m → Fin ℓ} :
    (arbTop : WordFOFormula α m).Realize w M v := fun h => h

theorem realize_arbAnd {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {φ ψ : WordFOFormula α m} {v : Fin m → Fin ℓ} :
    (arbAnd φ ψ).Realize w M v ↔ φ.Realize w M v ∧ ψ.Realize w M v := by
  simp only [arbAnd, arbNot,
      WordFOFormula.realize_falsum, WordFOFormula.realize_imp
        ]; tauto

theorem realize_arbOr {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {φ ψ : WordFOFormula α m} {v : Fin m → Fin ℓ} :
    (arbOr φ ψ).Realize w M v ↔ φ.Realize w M v ∨ ψ.Realize w M v := by
  simp only [arbOr, arbNot,
      WordFOFormula.realize_falsum, WordFOFormula.realize_imp
        ]; tauto

theorem realize_arbAll {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {φ : WordFOFormula α (m + 1)} {v : Fin m → Fin ℓ} :
    (arbAll φ).Realize w M v ↔ ∀ i : Fin ℓ, φ.Realize w M (Fin.snoc v i) := by
  simp only [arbAll, realize_arbNot,
        WordFOFormula.realize_ex, not_exists, Classical.not_not]

theorem realize_arbListOr {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    (l : List (WordFOFormula α m)) (v : Fin m → Fin ℓ) :
    (arbListOr l).Realize w M v ↔ ∃ φ ∈ l, φ.Realize w M v := by
  induction l with
  | nil => simp [arbListOr]
  | cons φ φs ih => simp [arbListOr, realize_arbOr, ih]

theorem realize_arbListAnd {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    (l : List (WordFOFormula α m)) (v : Fin m → Fin ℓ) :
    (arbListAnd l).Realize w M v ↔ ∀ φ ∈ l, φ.Realize w M v := by
  induction l with
  | nil => simp [arbListAnd, realize_arbTop]
  | cons φ φs ih => simp [arbListAnd, realize_arbAnd, ih]

theorem isFOArb_arbNot {α : Type*} {m : ℕ} {φ : WordFOFormula α m}
    (h : φ.IsFOArb) : (arbNot φ).IsFOArb := ⟨h, trivial⟩

theorem isFOArb_arbTop {α : Type*} {m : ℕ} :
    (arbTop : WordFOFormula α m).IsFOArb := ⟨trivial, trivial⟩

theorem isFOArb_arbAnd {α : Type*} {m : ℕ} {φ ψ : WordFOFormula α m}
    (h1 : φ.IsFOArb) (h2 : ψ.IsFOArb) : (arbAnd φ ψ).IsFOArb :=
  ⟨⟨h1, ⟨h2, trivial⟩⟩, trivial⟩

theorem isFOArb_arbOr {α : Type*} {m : ℕ} {φ ψ : WordFOFormula α m}
    (h1 : φ.IsFOArb) (h2 : ψ.IsFOArb) : (arbOr φ ψ).IsFOArb :=
  ⟨⟨h1, trivial⟩, h2⟩

theorem isFOArb_arbAll {α : Type*} {m : ℕ} {φ : WordFOFormula α (m + 1)}
    (h : φ.IsFOArb) : (arbAll φ).IsFOArb := ⟨⟨h, trivial⟩, trivial⟩

theorem isFOArb_arbListOr {α : Type*} {m : ℕ} {l : List (WordFOFormula α m)}
    (hl : ∀ φ ∈ l, φ.IsFOArb) : (arbListOr l).IsFOArb := by
  induction l with
  | nil => trivial
  | cons φ φs ih =>
    exact isFOArb_arbOr (hl φ List.mem_cons_self)
      (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))

theorem isFOArb_arbListAnd {α : Type*} {m : ℕ} {l : List (WordFOFormula α m)}
    (hl : ∀ φ ∈ l, φ.IsFOArb) : (arbListAnd l).IsFOArb := by
  induction l with
  | nil => exact isFOArb_arbTop
  | cons φ φs ih =>
    exact isFOArb_arbAnd (hl φ List.mem_cons_self)
      (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))

/-- `WordFOFormula (Option α)` predicate asserting `i < j`, `j - i + 1 ≤ n`, and `w[i..j]` is the
`some`-lift of a well-matched word of `V`. -/
private noncomputable def wmInfixOptFormula {α : Type*} [Fintype α] (V : VPAlphabet α) (n : ℕ)
    {m : ℕ} (i j : Fin m) : WordFOFormula (Option α) m :=
  arbListOr <| (wmWords2ToN V n).map fun x =>
    arbAnd
      (.numPred (fun f => f 0 + x.length = f 1 + 1) ![i, j])
      (arbListAnd <| (List.finRange x.length).map fun t =>
        .ex (arbAnd
          (.numPred (fun f => f 0 + t.val = f 1) ![i.castSucc, Fin.last m])
          (.letter (some x[t]) (Fin.last m))))

private theorem isFOArb_wmInfixOptFormula {α : Type*} [Fintype α] (V : VPAlphabet α) (n : ℕ)
    {m : ℕ} (i j : Fin m) : (wmInfixOptFormula V n i j).IsFOArb := by
  refine isFOArb_arbListOr fun φ hφ => ?_
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hφ
  refine isFOArb_arbAnd trivial (isFOArb_arbListAnd fun ψ hψ => ?_)
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hψ
  exact isFOArb_arbAnd trivial trivial

private theorem realize_wmInfixOptFormula {α : Type*} [Fintype α] (V : VPAlphabet α) (n : ℕ)
    {ℓ m : ℕ} {w : Fin ℓ → Option α} {M : Fin ℓ → Fin ℓ → Prop}
    {i j : Fin m} {v : Fin m → Fin ℓ} :
    (wmInfixOptFormula V n i j).Realize w M v ↔
      (v i).val < (v j).val ∧ (v j).val - (v i).val + 1 ≤ n ∧
      ∃ x : List α, WellMatched V x ∧
        ((List.ofFn w).drop (v i).val).take ((v j).val - (v i).val + 1) = x.map some := by
  simp only [wmInfixOptFormula, realize_arbListOr, List.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hform⟩
    simp only [realize_arbAnd, realize_arbListAnd,
        WordFOFormula.realize_numPred,
      List.mem_map, List.mem_finRange, true_and, Matrix.cons_val_zero, Matrix.cons_val_one] at hform
    obtain ⟨hlen, hchars⟩ := hform
    obtain ⟨h2, hle, hwm⟩ := (mem_wmWords2ToN_iff V n x).mp hx
    refine ⟨by omega, by omega, x, hwm, ?_⟩
    refine List.ext_getElem (by simp; have := (v j).isLt; omega) fun t ht₁ ht₂ => ?_
    simp only [List.length_map] at ht₂
    rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_map]
    have hz := hchars _ ⟨⟨t, ht₂⟩, rfl⟩
    simp only [WordFOFormula.realize_letter,
      WordFOFormula.realize_numPred,
        WordFOFormula.realize_ex,
          realize_arbAnd, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.snoc_last, Fin.snoc_castSucc] at hz
    obtain ⟨z, hz1, hz2⟩ := hz
    have hzeq : z = ⟨(v i).val + t, by have := (v j).isLt; omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hzeq] at hz2; exact hz2
  · rintro ⟨hij, hle, x, hwm, hEq⟩
    have hxlen : x.length = (v j).val - (v i).val + 1 := by
      have := congrArg List.length hEq
      simp only [List.length_take, List.length_drop, List.length_ofFn, List.length_map] at this
      have := (v j).isLt; omega
    refine ⟨_, ⟨x, (mem_wmWords2ToN_iff V n x).mpr ⟨by omega, by omega, hwm⟩, rfl⟩, ?_⟩
    simp only [realize_arbAnd, realize_arbListAnd,
        WordFOFormula.realize_numPred,
      List.mem_map, List.mem_finRange, true_and, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨by omega, ?_⟩
    rintro _ ⟨t, rfl⟩
    simp only [WordFOFormula.realize_letter,
      WordFOFormula.realize_numPred,
        WordFOFormula.realize_ex,
          realize_arbAnd, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.snoc_last, Fin.snoc_castSucc]
    refine ⟨⟨(v i).val + t.val, by have := (v j).isLt; omega⟩, by dsimp only; omega, ?_⟩
    have hget := congrArg (fun l => l[t.val]?) hEq
    rw [List.getElem?_eq_getElem (by simp; have := (v j).isLt; omega),
      List.getElem_take, List.getElem_drop, List.getElem_ofFn,
      List.getElem?_eq_getElem (by simp [t.isLt]), List.getElem_map] at hget
    exact Option.some.inj hget

/-- The hill-bounded marked-context language $H_n$ lies in $\mathsf{AC}^0$ for every encoding. -/
theorem hillBoundedContextLang_inAC0 {α : Type*} [Finite α] (V : VPAlphabet α) (n : ℕ)
    (Eopt : AlphabetEncoding (Option α)) :
    InAC0 Eopt (hillBoundedContextLang V n) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let isCallOpt {m : ℕ} (x : Fin m) : WordFOFormula (Option α) m :=
    arbListOr <| (Finset.univ.toList.filter fun a : α => decide (V.IsCall a)).map
      fun a => .letter (some a) x
  let isRetOpt {m : ℕ} (x : Fin m) : WordFOFormula (Option α) m :=
    arbListOr <| (Finset.univ.toList.filter fun b : α => decide (V.IsRet b)).map
      fun b => .letter (some b) x
  -- `p = 0`: the unique `none` position
  let validSplit : WordFOFormula (Option α) 1 :=
    arbAnd (.letter none 0)
      (arbAnd (.numPred (fun f => 1 < f 0) ![0])
        (arbAnd (.ex (.lt 0 1))
          (arbAll (.imp (.numPred (fun f => f 0 ≠ f 1) ![0, 1])
            (arbNot (.letter none 1))))))
  let retMatchedL : WordFOFormula (Option α) 1 :=
    arbAll (.imp (arbAnd (.lt 1 0) (isRetOpt 1))
      (.ex (arbAnd (.lt 2 1) (wmInfixOptFormula V n 2 1))))
  let hasUnmatchedCallL : WordFOFormula (Option α) 1 :=
    .ex (arbAnd (.lt 1 0)
      (arbAnd (isCallOpt 1)
        (arbNot (.ex (arbAnd (.lt 1 2)
          (arbAnd (.lt 2 0) (wmInfixOptFormula V n 1 2)))))))
  let callMatchedR : WordFOFormula (Option α) 1 :=
    arbAll (.imp (arbAnd (.lt 0 1) (isCallOpt 1))
      (.ex (arbAnd (.lt 1 2) (wmInfixOptFormula V n 1 2))))
  let hasUnmatchedRetR : WordFOFormula (Option α) 1 :=
    .ex (arbAnd (.lt 0 1)
      (arbAnd (isRetOpt 1)
        (arbNot (.ex (arbAnd (.lt 0 2)
          (arbAnd (.lt 2 1) (wmInfixOptFormula V n 2 1)))))))
  let φ : WordFOFormula (Option α) 0 :=
    .ex (arbAnd validSplit
      (arbAnd retMatchedL
        (arbAnd hasUnmatchedCallL
          (arbAnd callMatchedR hasUnmatchedRetR))))
  have hArbCall : ∀ {m : ℕ} (x : Fin m), (isCallOpt x).IsFOArb := fun x =>
    isFOArb_arbListOr fun ψ hψ => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ; trivial
  have hArbRet : ∀ {m : ℕ} (x : Fin m), (isRetOpt x).IsFOArb := fun x =>
    isFOArb_arbListOr fun ψ hψ => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ; trivial
  have hφ_arb : φ.IsFOArb :=
    isFOArb_arbAnd
      (isFOArb_arbAnd trivial
        (isFOArb_arbAnd trivial
          (isFOArb_arbAnd trivial
            (isFOArb_arbAll ⟨trivial, isFOArb_arbNot trivial⟩))))
      (isFOArb_arbAnd
        (isFOArb_arbAll ⟨isFOArb_arbAnd trivial (hArbRet _),
          isFOArb_arbAnd trivial (isFOArb_wmInfixOptFormula V n _ _)⟩)
        (isFOArb_arbAnd
          (isFOArb_arbAnd trivial
            (isFOArb_arbAnd (hArbCall _)
              (isFOArb_arbNot
                (isFOArb_arbAnd trivial
                  (isFOArb_arbAnd trivial (isFOArb_wmInfixOptFormula V n _ _))))))
          (isFOArb_arbAnd
            (isFOArb_arbAll ⟨isFOArb_arbAnd trivial (hArbCall _),
              isFOArb_arbAnd trivial (isFOArb_wmInfixOptFormula V n _ _)⟩)
            (isFOArb_arbAnd trivial
              (isFOArb_arbAnd (hArbRet _)
                (isFOArb_arbNot
                  (isFOArb_arbAnd trivial
                    (isFOArb_arbAnd trivial (isFOArb_wmInfixOptFormula V n _ _)))))))))
  have hlang : φ.language = hillBoundedContextLang V n := by
    ext w
    have hcall_r : ∀ {m : ℕ} (x : Fin m) (v : Fin m → Fin w.length),
        (isCallOpt x).Realize (fun k => w[k]) (fun _ _ => False) v ↔
          ∃ a, w[v x] = some a ∧ V.IsCall a := by
      intro m x v
      simp only [isCallOpt, realize_arbListOr, List.mem_map, List.mem_filter,
        Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, heq⟩ => ⟨a, heq, ha⟩, fun ⟨a, heq, ha⟩ => ⟨_, ⟨a, ha, rfl⟩, heq⟩⟩
    have hret_r : ∀ {m : ℕ} (x : Fin m) (v : Fin m → Fin w.length),
        (isRetOpt x).Realize (fun k => w[k]) (fun _ _ => False) v ↔
          ∃ b, w[v x] = some b ∧ V.IsRet b := by
      intro m x v
      simp only [isRetOpt, realize_arbListOr, List.mem_map, List.mem_filter,
        Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
      exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, heq⟩ => ⟨b, heq, hb⟩, fun ⟨b, heq, hb⟩ => ⟨_, ⟨b, hb, rfl⟩, heq⟩⟩
    have hsnoc1 : ∀ (p : Fin w.length), Fin.snoc (α := fun _ => Fin w.length) Fin.elim0 p 0 = p :=
      fun _ => rfl
    have hsnoc2_0 : ∀ (p q : Fin w.length),
        Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc Fin.elim0 p) q 0 = p := fun _ _ => rfl
    have hsnoc2_1 : ∀ (p q : Fin w.length),
        Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc Fin.elim0 p) q 1 = q := fun _ _ => rfl
    have hsnoc3_0 : ∀ (p q r : Fin w.length),
        Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc (Fin.snoc Fin.elim0 p) q) r 0 = p :=
      fun _ _ _ => rfl
    have hsnoc3_1 : ∀ (p q r : Fin w.length),
        Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc (Fin.snoc Fin.elim0 p) q) r 1 = q :=
      fun _ _ _ => rfl
    have hsnoc3_2 : ∀ (p q r : Fin w.length),
        Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc (Fin.snoc Fin.elim0 p) q) r 2 = r :=
      fun _ _ _ => rfl
    have hofFn : List.ofFn (fun k : Fin w.length => w[k]) = w :=
      List.ext_getElem (by simp) fun t _ _ => by simp
    change φ.Realize (fun k => w[k]) (fun _ _ => False) Fin.elim0 ↔ w ∈ hillBoundedContextLang V n
    simp only [φ, validSplit, retMatchedL, hasUnmatchedCallL, callMatchedR, hasUnmatchedRetR,
      WordFOFormula.realize_letter, WordFOFormula.realize_lt,
          WordFOFormula.realize_numPred, WordFOFormula.realize_imp,
            WordFOFormula.realize_ex, realize_arbAnd, realize_arbAll,
      realize_arbNot, hcall_r, hret_r, realize_wmInfixOptFormula, hofFn,
      Matrix.cons_val_zero, Matrix.cons_val_one, hsnoc1, hsnoc2_0, hsnoc2_1, hsnoc3_0, hsnoc3_1,
      hsnoc3_2]
    constructor
    · rintro ⟨p, ⟨hp_none, hp_pos, ⟨q_gt, hq_gt⟩, huniq⟩, hretL, hcallL, hcallR, hretR⟩
      have hne_none : ∀ k : Fin w.length, k ≠ p → ∃ a : α, w[k] = some a := fun k hk =>
        Option.ne_none_iff_exists'.mp (huniq k (by intro h; exact hk (Fin.ext (by omega))))
      let uf : Fin p.val → α := fun i =>
        Classical.choose (hne_none ⟨i.val, by omega⟩ (fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega))
      let vf : Fin (w.length - 1 - p.val) → α := fun j =>
        Classical.choose (hne_none ⟨p.val + 1 + j.val, by omega⟩ (fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega))
      have huf : ∀ i : Fin p.val, w[i.val]'(by omega) = some (uf i) := fun i =>
        Classical.choose_spec (hne_none ⟨i.val, by omega⟩ (fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega))
      have hvf : ∀ j : Fin (w.length - 1 - p.val),
          w[p.val + 1 + j.val]'(by omega) = some (vf j) := fun j =>
        Classical.choose_spec (hne_none ⟨p.val + 1 + j.val, by omega⟩ (fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega))
      let u := List.ofFn uf
      let v := List.ofFn vf
      have hw_eq : w = u.map some ++ [none] ++ v.map some := by
        refine List.ext_getElem (by simp [u, v]; omega) fun t ht₁ ht₂ => ?_
        by_cases hlt : t < p.val
        · rw [List.getElem_append_left (by simp [u]; omega),
            List.getElem_append_left (by simp [u, hlt]), List.getElem_map]
          simpa [u] using huf ⟨t, hlt⟩
        · by_cases heq : t = p.val
          · rw [List.getElem_append_left (by simp [u]; omega),
              List.getElem_append_right (by simp [u]; omega)]
            simp only [u, List.length_map, List.length_ofFn, heq, Nat.sub_self,
              List.getElem_singleton]
            exact hp_none
          · rw [List.getElem_append_right (by simp [u]; omega), List.getElem_map]
            have hvf' := hvf ⟨t - (p.val + 1), by omega⟩
            simpa [u, v, show p.val + 1 + (t - (p.val + 1)) = t by omega] using hvf'
      have hslice_u : ∀ {i j : ℕ}, i < j → j < p.val →
          ((w.drop i).take (j - i + 1)) = ((u.drop i).take (j - i + 1)).map some := by
        intro i j hij hj
        refine List.ext_getElem (by simp [u]; omega) fun t ht₁ ht₂ => ?_
        simp only [List.length_take, List.length_drop] at ht₁
        rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_take,
          List.getElem_drop]
        simpa [u] using huf ⟨i + t, by omega⟩
      have hslice_v : ∀ {i j : ℕ}, i < j → j < v.length →
          ((w.drop (p.val + 1 + i)).take (j - i + 1)) =
            ((v.drop i).take (j - i + 1)).map some := by
        intro i j hij hj
        refine List.ext_getElem (by simp [v] at hj ⊢; omega) fun t ht₁ ht₂ => ?_
        simp only [List.length_take, List.length_drop] at ht₁
        simp only [v, List.length_ofFn] at hj
        rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_take,
          List.getElem_drop]
        simpa [v, Nat.add_assoc] using hvf ⟨i + t, by omega⟩
      refine ⟨u, v, hw_eq, ⟨List.ne_nil_of_length_pos (by simp [u]; omega), ?_, ?_⟩,
        ⟨List.ne_nil_of_length_pos (by simp [v]; omega), ?_, ?_⟩⟩
      · intro j hj hret
        have hj' : j < p.val := by simpa [u] using hj
        obtain ⟨i, hij, _, hlen, x, hwm, hx⟩ := hretL ⟨j, by omega⟩
          ⟨hj', u[j]'hj, by simpa [u] using huf ⟨j, hj'⟩, hret⟩
        rw [hslice_u hij hj'] at hx
        have hx' := List.map_injective_iff.mpr (Option.some_injective α) hx
        exact ⟨i.val, hij, hj, hlen, hx'.symm ▸ hwm⟩
      · obtain ⟨i, hip, ⟨a, hwa, ha⟩, hnm⟩ := hcallL
        have hi_lt : i.val < u.length := by simpa [u] using hip
        have hua : u[i.val]'hi_lt = a := by
          have h1 : w[i.val]'i.isLt = some (uf ⟨i.val, hip⟩) := huf ⟨i.val, hip⟩
          have h2 : w[i.val]'i.isLt = some a := hwa
          exact (Option.some.inj (h2.symm.trans h1)).symm |> fun h => by simpa [u] using h
        refine ⟨i.val, hi_lt, hua ▸ ha, ?_⟩
        rintro ⟨j, hij, hj, hlen, hwm⟩
        have hj' : j < p.val := by simpa [u] using hj
        exact hnm ⟨⟨j, by omega⟩, hij, hj', hij, hlen, _, hwm, hslice_u hij hj'⟩
      · intro i hi hcall
        have hi' : i < w.length - 1 - p.val := by simpa [v] using hi
        obtain ⟨j, hij, _, hlen, x, hwm, hx⟩ := hcallR ⟨p.val + 1 + i, by omega⟩
          ⟨by dsimp only; omega, v[i]'hi, by simpa [v] using hvf ⟨i, hi'⟩, hcall⟩
        have hij' : p.val + 1 + i < j.val := hij
        have hj' : j.val - (p.val + 1) < v.length := by simp [v]; have := j.isLt; omega
        have hsub : j.val - (p.val + 1 + i) + 1 = j.val - (p.val + 1) - i + 1 := by omega
        dsimp only at hlen hx; rw [hsub, hslice_v (by omega) hj'] at hx
        have hx' := List.map_injective_iff.mpr (Option.some_injective α) hx
        exact ⟨j.val - (p.val + 1), by omega, hj', by omega, hx'.symm ▸ hwm⟩
      · obtain ⟨j, hpj, ⟨b, hwb, hb⟩, hnm⟩ := hretR
        have hj_lt : j.val - (p.val + 1) < v.length := by simp [v]; have := j.isLt; omega
        have hvb : v[j.val - (p.val + 1)]'hj_lt = b := by
          have h1 : w[p.val + 1 + (j.val - (p.val + 1))]'(by have := j.isLt; omega) =
              some (vf ⟨j.val - (p.val + 1), by simpa [v] using hj_lt⟩) :=
            hvf ⟨j.val - (p.val + 1), by simpa [v] using hj_lt⟩
          have h2 : w[j.val]'j.isLt = some b := hwb
          have hidx : p.val + 1 + (j.val - (p.val + 1)) = j.val := by omega
          have h1' : w[j.val]'j.isLt =
            some (vf ⟨j.val - (p.val + 1), by simpa [v] using hj_lt⟩) := by
            simpa only [hidx] using h1
          exact (Option.some.inj (h2.symm.trans h1')).symm |> fun h => by simpa [v] using h
        refine ⟨j.val - (p.val + 1), hj_lt, hvb ▸ hb, ?_⟩
        rintro ⟨i, hij, _, hlen, hwm⟩
        refine hnm ⟨⟨p.val + 1 + i, by omega⟩, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega, _, hwm, ?_⟩
        have hsub : j.val - (p.val + 1 + i) + 1 = j.val - (p.val + 1) - i + 1 := by omega
        dsimp only; rw [hsub, hslice_v hij hj_lt]
    · rintro ⟨u, v, rfl, ⟨hu_ne, hretL, ⟨i₀, hi₀_lt, hi₀_c, hi₀_nm⟩⟩,
        ⟨hv_ne, hcallR, ⟨j₀, hj₀_lt, hj₀_r, hj₀_nm⟩⟩⟩
      have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
      have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv_ne
      let p : Fin (u.map some ++ [none] ++ v.map some).length := ⟨u.length, by simp⟩
      have hget_u : ∀ (i : ℕ) (hi : i < u.length),
          (u.map some ++ [none] ++ v.map some)[i]'(by simp; omega) = some (u[i]'hi) := by
        intro i hi
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [hi]),
          List.getElem_map]
      have hget_p : (u.map some ++ [none] ++ v.map some)[p] = none := by
        change (u.map some ++ [none] ++ v.map some)[u.length]'(by simp) = none
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      have hget_v : ∀ (j : ℕ) (hj : j < v.length),
          (u.map some ++ [none] ++ v.map some)[u.length + 1 + j]'(by simp; omega) =
            some (v[j]'hj) := by
        intro j hj
        rw [List.getElem_append_right (by simp), List.getElem_map]
        simp only [List.length_append, List.length_map, List.length_singleton]
        congr 2; omega
      have hslice_u : ∀ {i j : ℕ}, i < j → j < u.length →
          (((u.map some ++ [none] ++ v.map some).drop i).take (j - i + 1)) =
            ((u.drop i).take (j - i + 1)).map some := by
        intro i j hij hj
        refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
        simp only [List.length_take, List.length_drop, List.length_append, List.length_map,
          List.length_singleton] at ht₁
        rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_take,
          List.getElem_drop, hget_u (i + t) (by omega)]
      have hslice_v : ∀ {i j : ℕ}, i < j → j < v.length →
          (((u.map some ++ [none] ++ v.map some).drop (u.length + 1 + i)).take (j - i + 1)) =
            ((v.drop i).take (j - i + 1)).map some := by
        intro i j hij hj
        refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
        simp only [List.length_take, List.length_drop, List.length_append, List.length_map,
          List.length_singleton] at ht₁
        rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_take,
          List.getElem_drop]
        simpa [Nat.add_assoc] using hget_v (i + t) (by omega)
      refine ⟨p, ⟨hget_p, by dsimp only [p]; omega,
          ⟨⟨u.length + 1, by simp; omega⟩, by dsimp only [p]; omega⟩, fun q hqp hqn => ?_⟩,
        ?_, ?_, ?_, ?_⟩
      · have hne : q.val ≠ u.length := by dsimp only [p] at hqp; omega
        have hqn' : (u.map some ++ [none] ++ v.map some)[q.val]'q.isLt = none := hqn
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [hget_u q.val hlt] at hqn'; cases hqn'
        · have hv := hget_v (q.val - (u.length + 1)) (by have := q.isLt; simp at this; omega)
          have hidx : u.length + 1 + (q.val - (u.length + 1)) = q.val := by omega
          have hv' : (u.map some ++ [none] ++ v.map some)[q.val]'q.isLt =
              some (v[q.val - (u.length + 1)]'(by have := q.isLt; simp at this; omega)) := by
            simpa only [hidx] using hv
          rw [hqn'] at hv'; cases hv'
      · rintro j ⟨hjp, b, hwb, hb⟩
        have hj : j.val < u.length := hjp
        have hwb' : (u.map some ++ [none] ++ v.map some)[j.val]'j.isLt = some b := hwb
        rw [hget_u j.val hj] at hwb'; injection hwb' with hEq; subst hEq
        obtain ⟨i, hij, _, hlen, hwm⟩ := hretL j.val hj hb
        exact ⟨⟨i, by simp; omega⟩, hij, hij, hlen, _, hwm, hslice_u hij hj⟩
      · refine ⟨⟨i₀, by simp; omega⟩, hi₀_lt, ⟨u[i₀]'hi₀_lt, hget_u i₀ hi₀_lt, hi₀_c⟩, ?_⟩
        rintro ⟨j, hij, hjp, _, hlen, x, hwm, hx⟩
        rw [hslice_u hij hjp] at hx
        have hx' := List.map_injective_iff.mpr (Option.some_injective α) hx
        exact hi₀_nm ⟨j.val, hij, hjp, hlen, hx'.symm ▸ hwm⟩
      · rintro i ⟨hpi, a, hwa, ha⟩
        have hpi' : u.length < i.val := hpi
        have hi : i.val - (u.length + 1) < v.length := by have := i.isLt; simp at this; omega
        have hwa1 : (u.map some ++ [none] ++ v.map some)[i.val]'i.isLt = some a := hwa
        have hwa2 := hget_v (i.val - (u.length + 1)) hi
        have hidx : u.length + 1 + (i.val - (u.length + 1)) = i.val := by omega
        have hwa2' : (u.map some ++ [none] ++ v.map some)[i.val]'i.isLt =
          some (v[i.val - (u.length + 1)]'hi) := by
          simpa only [hidx] using hwa2
        rw [hwa1] at hwa2'; injection hwa2' with hEq; subst hEq
        obtain ⟨j', hij', hj', hlen, hwm⟩ := hcallR (i.val - (u.length + 1)) hi ha
        refine ⟨⟨u.length + 1 + j', by simp; omega⟩, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, _, hwm, ?_⟩
        have h1 : u.length + 1 + j' - i.val + 1 = j' - (i.val - (u.length + 1)) + 1 := by omega
        have h2 : i.val = u.length + 1 + (i.val - (u.length + 1)) := by omega
        have hsl := hslice_v hij' hj'
        conv_lhs at hsl => rw [← h2, ← h1]
        exact hsl
      · refine ⟨⟨u.length + 1 + j₀, by simp; omega⟩, by dsimp only [p]; omega,
          ⟨v[j₀]'hj₀_lt, hget_v j₀ hj₀_lt, hj₀_r⟩, ?_⟩
        rintro ⟨i, hpi, hij, _, hlen, x, hwm, hx⟩
        have hpi' : u.length < i.val := hpi
        have hij' : i.val < u.length + 1 + j₀ := hij
        have hi' : i.val - (u.length + 1) < j₀ := by omega
        have h1 : u.length + 1 + j₀ - i.val + 1 = j₀ - (i.val - (u.length + 1)) + 1 := by omega
        have h2 : i.val = u.length + 1 + (i.val - (u.length + 1)) := by omega
        have hsl := hslice_v hi' hj₀_lt
        conv_lhs at hsl => rw [← h2, ← h1]
        dsimp only at hlen hx; rw [hsl] at hx
        have hx' : (v.drop (i.val - (u.length + 1))).take (j₀ - (i.val - (u.length + 1)) + 1) = x :=
          List.map_injective_iff.mpr (Option.some_injective α) hx
        exact hj₀_nm ⟨i.val - (u.length + 1), hi', hj₀_lt, by omega, hx'.symm ▸ hwm⟩
  rw [← hlang]
  exact WordFOFormula.inAC0_of_isFOArb Eopt φ hφ_arb


end Papers.arxiv_2302_13116

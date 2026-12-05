module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "On the Limit of the
   Positive $\ell$-Degree Turán Problem", arXiv:2302.08123, https://arxiv.org/abs/2302.08123v1,
   DOI: https://doi.org/10.37236/11912. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-Parameter Binomial Coefficients

This module defines the real-parameter binomial coefficient
`realChoose y r = y(y - 1)⋯(y - r + 1) / r!` used in Section 2 of Oleg Pikhurko,
*On the Limit of the Positive $\ell$-Degree Turán Problem* (`arXiv:2302.08123`), together with
continuity, strict monotonicity on `[r - 1, ∞)`, Pascal's identity, intermediate-value solvability,
and the finite-difference step inequality needed for Lovász's Kruskal–Katona theorem.

## Main declarations

* `Papers.arxiv_2302_08123.realChoose`
* `Papers.arxiv_2302_08123.exists_realChoose_eq`
* `Papers.arxiv_2302_08123.realChoose_step_ineq`

## Source correspondence

* `LimitPositiveCodegreeDensity.tex` (`arXiv:2302.08123`):
  - Section 2, Lemma 2: `realChoose`, `exists_realChoose_eq`, `realChoose_step_ineq`.
-/

@[expose] public section

open Filter Finset Real Set

namespace Papers.arxiv_2302_08123

/-- Real-parameter binomial coefficient `y(y - 1)⋯(y - r + 1) / r!`. -/
noncomputable def realChoose (y : ℝ) (r : ℕ) : ℝ :=
  (∏ i ∈ Finset.range r, (y - (i : ℝ))) / (r.factorial : ℝ)

/-- Definitional unfolding of `realChoose`. -/
lemma realChoose_def (y : ℝ) (r : ℕ) :
    realChoose y r = (∏ i ∈ Finset.range r, (y - (i : ℝ))) / (r.factorial : ℝ) := rfl

@[simp]
lemma realChoose_zero (y : ℝ) : realChoose y 0 = 1 := by
  simp [realChoose]

lemma realChoose_succ (y : ℝ) (r : ℕ) :
    realChoose y (r + 1) = realChoose y r * (y - (r : ℝ)) / ((r + 1 : ℕ) : ℝ) := by
  simp only [realChoose, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
  ring

/-- On natural numbers `n`, `realChoose (n : ℝ) r = (n.choose r : ℝ)`. -/
lemma realChoose_natCast (n r : ℕ) : realChoose (n : ℝ) r = (n.choose r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [realChoose_succ, ih]
    by_cases hnr : n < r
    · have h1 : n.choose r = 0 := Nat.choose_eq_zero_of_lt hnr
      have h2 : n.choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h1, h2]
    · push Not at hnr
      have hmul : (n.choose r) * (n - r) = (n.choose (r + 1)) * (r + 1) := by
        have h := Nat.choose_succ_right_eq n r
        linarith
      have hcast : ((n.choose r : ℝ)) * ((n : ℝ) - (r : ℝ)) =
          ((n.choose (r + 1) : ℝ)) * ((r + 1 : ℕ) : ℝ) := by
        have hsub : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hnr
        exact_mod_cast hmul
      rw [hcast, mul_div_cancel_right₀]
      positivity

lemma realChoose_nonneg {y : ℝ} {r : ℕ} (hy : (r : ℝ) - 1 ≤ y) : 0 ≤ realChoose y r := by
  dsimp only [realChoose]
  refine div_nonneg (Finset.prod_nonneg fun i hi ↦ ?_) (by positivity)
  have hi' : (i : ℝ) ≤ (r : ℝ) - 1 := by
    have hle : i + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hcast : (i : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hle
    linarith
  linarith

lemma realChoose_pos {y : ℝ} {r : ℕ} (hy : (r : ℝ) - 1 < y) : 0 < realChoose y r := by
  dsimp only [realChoose]
  refine div_pos (Finset.prod_pos fun i hi ↦ ?_) (by positivity)
  have hi' : (i : ℝ) ≤ (r : ℝ) - 1 := by
    have hle : i + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hcast : (i : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hle
    linarith
  linarith

lemma realChoose_continuous (r : ℕ) : Continuous (fun y : ℝ ↦ realChoose y r) := by
  unfold realChoose
  fun_prop

private lemma prod_range_lt_prod_range {r : ℕ} (hr : 1 ≤ r) {x y : ℝ}
    (hx : (r : ℝ) - 1 ≤ x) (hxy : x < y) :
    (∏ i ∈ Finset.range r, (x - (i : ℝ))) < ∏ i ∈ Finset.range r, (y - (i : ℝ)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simp [hxy]
    · rw [Finset.prod_range_succ, Finset.prod_range_succ]
      push_cast at hx
      have hx' : (r : ℝ) - 1 ≤ x := by linarith
      have h1 := ih hr1 hx'
      have h2 : 0 ≤ ∏ i ∈ Finset.range r, (x - (i : ℝ)) := by
        refine Finset.prod_nonneg fun i hi ↦ ?_
        have hle : i + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
        have hcast : (i : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hle
        linarith
      have h3 : 0 ≤ x - (r : ℝ) := by linarith
      have h4 : 0 < y - (r : ℝ) := by linarith
      have h5 : x - (r : ℝ) < y - (r : ℝ) := by linarith
      nlinarith

lemma realChoose_strictMonoOn (r : ℕ) (hr : 1 ≤ r) :
    StrictMonoOn (fun y : ℝ ↦ realChoose y r) (Set.Ici ((r : ℝ) - 1)) := by
  intro x hx y _ hxy
  dsimp only [realChoose]
  exact div_lt_div_of_pos_right (prod_range_lt_prod_range hr hx hxy) (by positivity)

lemma realChoose_monoOn (r : ℕ) :
    MonotoneOn (fun y : ℝ ↦ realChoose y r) (Set.Ici ((r : ℝ) - 1)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · intro _ _ _ _ _; simp
  · exact (realChoose_strictMonoOn r hr).monotoneOn

lemma realChoose_pascal (y : ℝ) (r : ℕ) :
    realChoose y (r + 1) = realChoose (y - 1) (r + 1) + realChoose (y - 1) r := by
  induction r with
  | zero => simp [realChoose]
  | succ r ih =>
    rw [realChoose_succ y (r + 1), ih, realChoose_succ (y - 1) (r + 1),
      realChoose_succ (y - 1) r]
    have h1 : (y - 1 - ((r + 1 : ℕ) : ℝ)) = y - ((r + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
    have h2 : (y - 1 - (r : ℝ)) = y - ((r + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h1, h2]
    push_cast
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    have hr2 : (r : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [hr1, hr2]
    ring

/-- Existence of a unique real `x ≥ k` with `realChoose x k = e` for every `k ≥ 1` and `e ≥ 1`. -/
lemma exists_realChoose_eq {k e : ℕ} (hk : 1 ≤ k) (he : 1 ≤ e) :
    ∃ x : ℝ, (k : ℝ) ≤ x ∧ realChoose x k = (e : ℝ) := by
  let b : ℝ := ((k + e : ℕ) : ℝ)
  have hkb : (k : ℝ) ≤ b := by
    dsimp only [b]
    exact_mod_cast Nat.le_add_right k e
  have hlo : realChoose (k : ℝ) k ≤ (e : ℝ) := by
    rw [realChoose_natCast, Nat.choose_self]
    exact_mod_cast he
  have hhi : (e : ℝ) ≤ realChoose b k := by
    rw [realChoose_natCast]
    have hchoose : ∀ j : ℕ, 1 ≤ j → e ≤ (j + e).choose j := by
      intro j hj
      induction j with
      | zero => omega
      | succ j ih =>
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · simp
        · have hp : (j + 1 + e).choose (j + 1) = (j + e).choose (j + 1) + (j + e).choose j := by
            rw [show j + 1 + e = (j + e).succ by omega, Nat.choose_succ_succ (j + e) j, add_comm]
          have hih' := ih hj1
          omega
    exact_mod_cast hchoose k hk
  have hmem : (e : ℝ) ∈ Set.Icc (realChoose (k : ℝ) k) (realChoose b k) := ⟨hlo, hhi⟩
  obtain ⟨x, hxmem, hxeq⟩ := intermediate_value_Icc hkb (realChoose_continuous k).continuousOn hmem
  exact ⟨x, hxmem.1, hxeq⟩

private lemma exists_realChoose_eq_real {k : ℕ} (hk : 1 ≤ k) {v : ℝ} (hv : 0 < v) :
    ∃ x : ℝ, (k : ℝ) - 1 ≤ x ∧ realChoose x k = v := by
  let m : ℕ := Nat.ceil v
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : v ≤ (m : ℝ) := Nat.le_ceil v
    rw [h0, Nat.cast_zero] at hle
    linarith)
  obtain ⟨u, hku, hueq⟩ := exists_realChoose_eq hk hm_pos
  have ha_le_u : (k : ℝ) - 1 ≤ u := by linarith
  have hlo : realChoose ((k : ℝ) - 1) k ≤ v := by
    have h0 : realChoose ((k : ℝ) - 1) k = 0 := by
      dsimp only [realChoose]
      have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      have hfac : ((k : ℝ) - 1 - ((k - 1 : ℕ) : ℝ)) = 0 := by
        rw [Nat.cast_sub hk]; norm_num
      rw [Finset.prod_eq_zero hmem hfac, zero_div]
    linarith
  have hhi : v ≤ realChoose u k := by
    rw [hueq]
    exact Nat.le_ceil v
  obtain ⟨x, hxmem, hxeq⟩ := intermediate_value_Icc ha_le_u (realChoose_continuous k).continuousOn
    ⟨hlo, hhi⟩
  exact ⟨x, hxmem.1, hxeq⟩

private lemma realChoose_sub_le_mul_pascal {r : ℕ} (hr : 1 ≤ r) {m x : ℝ}
    (hm : (r : ℝ) ≤ m) (hmx : m ≤ x) (hxm1 : x ≤ m + 1) :
    realChoose x r - realChoose m r ≤ (x - m) * realChoose m (r - 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simp [realChoose]
    · push_cast at hm
      have hm' : (r : ℝ) ≤ m := by linarith
      have hih := ih hr1 hm'
      have hdiff_nn : 0 ≤ realChoose x r - realChoose m r := by
        have hle := realChoose_monoOn r
          (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hmx
        linarith
      have hpascal_rel : realChoose m (r - 1) * (m - (r : ℝ) + 1) = (r : ℝ) * realChoose m r := by
        have hr1_eq : r - 1 + 1 = r := Nat.sub_add_cancel hr1
        have hs := realChoose_succ m (r - 1)
        rw [hr1_eq] at hs
        have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub hr1]
          norm_num
        rw [hcast] at hs
        have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
        rw [eq_div_iff hr_pos.ne'] at hs
        linarith
      rw [realChoose_succ x r, realChoose_succ m r, Nat.add_sub_cancel]
      have hden_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      rw [← sub_div, div_le_iff₀ hden_pos]
      have hsplit :
          realChoose x r * (x - (r : ℝ)) - realChoose m r * (m - (r : ℝ)) =
            (realChoose x r - realChoose m r) * (x - (r : ℝ)) +
              realChoose m r * (x - m) := by ring
      rw [hsplit]
      have hterm1 :
          (realChoose x r - realChoose m r) * (x - (r : ℝ)) ≤
            ((x - m) * realChoose m (r - 1)) * (m - (r : ℝ) + 1) :=
        mul_le_mul hih (by linarith) (by linarith)
          (mul_nonneg (sub_nonneg.mpr hmx) (realChoose_nonneg (by
            have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
              rw [Nat.cast_sub hr1]
              norm_num
            linarith)))
      have hcast_r1 : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      rw [hcast_r1]
      nlinarith

private lemma realChoose_le_sub_one_of_sub_succ_eq {r : ℕ} (hr : 1 ≤ r) {m x y : ℝ}
    (hm : (r : ℝ) + 1 ≤ m) (hmx : m ≤ x) (hxm1 : x ≤ m + 1)
    (hrel : realChoose y r = realChoose x (r + 1) - realChoose m (r + 1)) :
    y ≤ x - 1 := by
  have hp := realChoose_pascal x r
  have hmono : realChoose (x - 1) (r + 1) ≤ realChoose m (r + 1) :=
    realChoose_monoOn (r + 1)
      (Set.mem_Ici.mpr (by push_cast; linarith))
      (Set.mem_Ici.mpr (by push_cast; linarith)) (by linarith)
  have hle : realChoose y r ≤ realChoose (x - 1) r := by linarith
  by_contra hgt
  push Not at hgt
  have hstrict := realChoose_strictMonoOn r hr
    (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hgt
  linarith

private lemma realChoose_succ_le_sub_succ2 {r : ℕ} (hr : 1 ≤ r) {m x y : ℝ}
    (hm : (r : ℝ) + 1 ≤ m) (hmx : m ≤ x) (hxm1 : x ≤ m + 1)
    (hrel : realChoose y r = realChoose x (r + 1) - realChoose m (r + 1)) :
    realChoose y (r + 1) ≤ realChoose x (r + 2) - realChoose m (r + 2) := by
  have hyx1 : y ≤ x - 1 := realChoose_le_sub_one_of_sub_succ_eq hr hm hmx hxm1 hrel
  have hyr_nn : 0 ≤ realChoose y r := by
    rw [hrel]
    exact sub_nonneg.mpr (realChoose_monoOn (r + 1)
      (Set.mem_Ici.mpr (by push_cast; linarith))
      (Set.mem_Ici.mpr (by push_cast; linarith)) hmx)
  have hmr1_nn : 0 ≤ realChoose m (r + 1) := realChoose_nonneg (by push_cast; linarith)
  have hsy := realChoose_succ y r
  have hsx := realChoose_succ x (r + 1)
  have hsm := realChoose_succ m (r + 1)
  have hsm0 := realChoose_succ m r
  have hden1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hden2_pos : (0 : ℝ) < ((r + 1 + 1 : ℕ) : ℝ) := by positivity
  rw [eq_div_iff hden1_pos.ne'] at hsy hsm0
  rw [eq_div_iff hden2_pos.ne'] at hsx hsm
  have hcast_r1 : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
  have hcast_r2 : ((r + 1 + 1 : ℕ) : ℝ) = (r : ℝ) + 2 := by push_cast; ring
  rw [hcast_r1] at hsy hsm0 hsx hsm
  rw [hcast_r2] at hsx hsm
  have hterm_extra : realChoose y (r + 1) ≤ (x - m) * realChoose m (r + 1) := by
    by_cases hyr : (r : ℝ) ≤ y
    · have hyr_le : realChoose y r ≤ (x - m) * realChoose m r := by
        rw [hrel]
        have hsec := realChoose_sub_le_mul_pascal (by omega : 1 ≤ r + 1)
          (by push_cast; linarith) hmx hxm1
        simpa only [Nat.add_sub_cancel] using hsec
      have h1 : realChoose y r * (y - (r : ℝ)) ≤ ((x - m) * realChoose m r) * (m - (r : ℝ)) :=
        mul_le_mul hyr_le (by linarith) (by linarith)
          (mul_nonneg (sub_nonneg.mpr hmx) (realChoose_nonneg (by linarith)))
      have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      nlinarith
    · push Not at hyr
      have hy_nonpos : realChoose y (r + 1) ≤ 0 := by
        have hprod_nonpos : realChoose y r * (y - (r : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hyr_nn (by linarith)
        have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        nlinarith
      have hrhs_nn : 0 ≤ (x - m) * realChoose m (r + 1) :=
        mul_nonneg (sub_nonneg.mpr hmx) hmr1_nn
      linarith
  have hmul : ((r : ℝ) + 2) * realChoose y (r + 1) ≤
      ((r : ℝ) + 2) * (realChoose x (r + 2) - realChoose m (r + 2)) := by
    have h1 : realChoose y r * (y - (r : ℝ)) ≤ realChoose y r * (x - ((r : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hyr_nn
    have h3 : ((r : ℝ) + 2) * realChoose y (r + 1) =
        realChoose y (r + 1) * ((r : ℝ) + 1) + realChoose y (r + 1) := by ring
    nlinarith
  exact le_of_mul_le_mul_left hmul (by positivity : (0 : ℝ) < (r : ℝ) + 2)

private lemma realChoose_step_ineq_aux {r : ℕ} (hr : 1 ≤ r) :
    ∀ {m x y : ℝ}, (r + 1 : ℝ) ≤ m → m ≤ x → x ≤ m + 1 →
      (r : ℝ) - 1 ≤ y →
      realChoose y r = realChoose x (r + 1) - realChoose m (r + 1) →
      realChoose x r - realChoose m r ≤ realChoose y (r - 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · intro m x y _ hmx hxm1 _ _
      simp only [Nat.reduceAdd, realChoose, Finset.range_one, Finset.prod_singleton,
        Nat.cast_zero, sub_zero, Nat.factorial_one, Nat.cast_one, div_one,
        Nat.sub_self, Finset.range_zero, Finset.prod_empty, Nat.factorial_zero]
      linarith
    · intro m x y hm hmx hxm1 hy hrel
      simp only [Nat.add_sub_cancel]
      rcases eq_or_lt_of_le hmx with rfl | hmx_lt
      · simp only [sub_self]
        exact realChoose_nonneg (by
          have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            rw [Nat.cast_sub hr_pos]; norm_num
          push_cast at hy
          linarith)
      · have hm_ge : (r : ℝ) + 2 ≤ m := by push_cast at hm; linarith
        have hy_ge : (r : ℝ) ≤ y := by push_cast at hy; linarith
        have hdiff_pos : 0 < realChoose (x - 1) (r + 1) - realChoose (m - 1) (r + 1) := by
          refine sub_pos.mpr (realChoose_strictMonoOn (r + 1) (by omega)
            (Set.mem_Ici.mpr (by push_cast; linarith))
            (Set.mem_Ici.mpr (by push_cast; linarith)) (by linarith))
        obtain ⟨y₁, hy₁, hy₁_eq⟩ := exists_realChoose_eq_real hr_pos hdiff_pos
        have hih := ih hr_pos (m := m - 1) (x := x - 1) (y := y₁)
          (by linarith) (by linarith) (by linarith) hy₁ hy₁_eq
        have hy₁_succ : realChoose y₁ (r + 1) ≤
            realChoose (x - 1) (r + 2) - realChoose (m - 1) (r + 2) :=
          realChoose_succ_le_sub_succ2 hr_pos
            (by linarith) (by linarith) (by linarith) hy₁_eq
        have hy₁_le_y : y₁ + 1 ≤ y := by
          by_contra hgt
          push Not at hgt
          have hstrict := realChoose_strictMonoOn (r + 1) (by omega)
            (Set.mem_Ici.mpr (by push_cast; linarith))
            (Set.mem_Ici.mpr (by push_cast; linarith)) hgt
          have hp_y₁ := realChoose_pascal (y₁ + 1) r
          have hp_x := realChoose_pascal x (r + 1)
          have hp_m := realChoose_pascal m (r + 1)
          simp only [add_sub_cancel_right] at hp_y₁
          linarith
        have hmono_y : realChoose (y₁ + 1) r ≤ realChoose y r :=
          realChoose_monoOn r
            (Set.mem_Ici.mpr (by linarith))
            (Set.mem_Ici.mpr (by linarith)) hy₁_le_y
        have hp_y₁r := realChoose_pascal (y₁ + 1) (r - 1)
        have hp_xr := realChoose_pascal x r
        have hp_mr := realChoose_pascal m r
        have hr1_eq : r - 1 + 1 = r := Nat.sub_add_cancel hr_pos
        rw [hr1_eq, add_sub_cancel_right] at hp_y₁r
        linarith

/-- Inductive real-binomial step inequality for Lovász's Kruskal–Katona proof. -/
lemma realChoose_step_ineq {r : ℕ} (hr : 1 ≤ r) {m x y : ℝ}
    (hm : (r + 1 : ℝ) ≤ m) (hmx : m ≤ x) (hxm1 : x ≤ m + 1)
    (hy : (r : ℝ) ≤ y) (hrel : realChoose x (r + 1) - realChoose m (r + 1) = realChoose y r) :
    realChoose x r - realChoose m r ≤ realChoose y (r - 1) :=
  realChoose_step_ineq_aux hr hm hmx hxm1 (by linarith) hrel.symm

end Papers.arxiv_2302_08123

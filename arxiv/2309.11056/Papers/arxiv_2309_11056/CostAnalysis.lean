module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runming Li, Harrison Grodin, Robert Harper,
   "A Verified Cost Analysis of Joinable Red-Black Trees", arXiv:2309.11056,
   https://arxiv.org/abs/2309.11056. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2309_11056.Join

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cost Analysis of Joinable Red-Black Trees (`arXiv:2309.11056`, §3)

This module formalizes every cost bound and logarithmic size-height inequality in §3 of
Runming Li, Harrison Grodin, and Robert Harper,
*A Verified Cost Analysis of Joinable Red-Black Trees* (`arXiv:2309.11056`):

- **Theorem 3.1** (`thm:cost-joinRight-is-bounded`, `joinRight/is-bounded`):
  `joinRight_isBounded` (via the strengthened color-dependent bounds `joinRight_isBounded_black`
  and `joinRight_isBounded_red`), plus the symmetric `joinLeft_isBounded`.
- **Theorem 3.2** (`thm:cost-join-is-bounded`, `join/is-bounded`):
  `join_isBounded` — cost of `Join(t₁, a, t₂)` is bounded by `1 + 2 * (max n₁ n₂ - min n₁ n₂)`.
- **Lemma 3.3** (`lem:nodes-upper-bound`, `nodes/upper-bound`):
  `nodes_upper_bound` (`n ≤ Nat.clog 2 (1 + |t|)`) and `nodes_upper_bound_real`
  (`(n : ℤ) ≤ ⌈Real.logb 2 (1 + |t|)⌉`).
- **Lemma 3.4** (`nodes/lower-bound`):
  `nodes_lower_bound` (`(Nat.clog 2 (1 + |t|) - 1) / 2 ≤ n`) and `nodes_lower_bound_real`
  (`⌊((⌈Real.logb 2 (1 + |t|)⌉ : ℝ) - 1) / 2⌋ ≤ (n : ℤ)`).
- **Theorem 3.5** (`join/is-bounded/nodes`):
  `join_isBounded_nodes` and `join_isBounded_nodes_real` — user-facing cost bound of `Join`
  solely in terms of the sequence lengths `|t₁|` and `|t₂|`.
-/

public section

namespace Papers.arxiv_2309_11056

/-! ### Cost of `JoinRight` and `JoinLeft` (`§3.1`, Theorem 3.1) -/

/-- Strengthened simultaneous cost bound for `JoinRight` (`arXiv:2309.11056`, proof of
`thm:cost-joinRight-is-bounded`): at most `2 * (n₁ - n₂)` when `t₁` is black, and at most
`1 + 2 * (n₁ - n₂)` when `t₁` is red. -/
theorem joinRight_isBounded_color.{u} {α : Type u} :
    ∀ {y₁ y₂ : Color} {n₁ n₂ : ℕ} {l₁ l₂ : List α}
      (t₁ : IRBT α y₁ n₁ l₁) (a : α) (t₂ : IRBT α y₂ n₂ l₂) (h : n₁ > n₂),
      IsBounded (joinRight t₁ a t₂ h) (WorkSpan.stepCost
        (match y₁ with | .black => 2 * (n₁ - n₂) | .red => 1 + 2 * (n₁ - n₂)))
  | _, _, _, _, _, _, .leaf, _, _, h =>
    False.elim (Nat.not_lt_zero _ h)
  | _, _, _, _, _, _, .red t₁₁ a₁ t₁₂, a, t₂, h => by
    -- Case I: `t₁` is red, `t₁₂` is black with black height `n₁`.
    have ih := joinRight_isBounded_color t₁₂ a t₂ h
    dsimp only at ih ⊢
    change (joinRight (.red t₁₁ a₁ t₁₂) a t₂ h).time ≤ _
    rw [joinRight_time_red, ← WorkSpan.stepCost_add]
    exact WorkSpan.add_le_add le_rfl ih
  | _, _, _, n₂, _, _, .black (y₂ := y₁₂) (n := m) t₁₁ a₁ t₁₂, a, t₂, h => by
    dsimp only
    by_cases heq : m = n₂
    · -- Cases II, III, IV: zero cost.
      change (joinRight (.black t₁₁ a₁ t₁₂) a t₂ h).time ≤ _
      rw [joinRight_time_black_eq t₁₁ a₁ t₁₂ a t₂ h heq]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · -- Cases V, VI: `m > n₂`, cost is `1 + cost(JoinRight t₁₂ a t₂)`.
      have hgt : m > n₂ := by omega
      have ih := joinRight_isBounded_color t₁₂ a t₂ hgt
      have ih' : IsBounded (joinRight t₁₂ a t₂ hgt) (WorkSpan.stepCost (1 + 2 * (m - n₂))) := by
        cases y₁₂ with
        | red => exact ih
        | black =>
          dsimp only at ih
          exact ih.mono (WorkSpan.stepCost_mono (by omega))
      change (joinRight (.black t₁₁ a₁ t₁₂) a t₂ h).time ≤ _
      rw [joinRight_time_black_gt t₁₁ a₁ t₁₂ a t₂ h hgt]
      have hstep : WorkSpan.stepCost 1 + (joinRight t₁₂ a t₂ hgt).time ≤
          WorkSpan.stepCost 1 + WorkSpan.stepCost (1 + 2 * (m - n₂)) :=
        WorkSpan.add_le_add le_rfl ih'
      refine le_trans hstep ?_
      rw [WorkSpan.stepCost_add]
      exact WorkSpan.stepCost_mono (by omega)

/-- Strengthened `JoinRight` cost bound for a black left tree (`lem:cost-joinRight-is-bounded-black`
in `arXiv:2309.11056`, §3.1): cost is at most `2 * (n₁ - n₂)`. -/
theorem joinRight_isBounded_black.{u} {α : Type u} {y₂ : Color} {n₁ n₂ : ℕ} {l₁ l₂ : List α}
    (t₁ : IRBT α .black n₁ l₁) (a : α) (t₂ : IRBT α y₂ n₂ l₂) (h : n₁ > n₂) :
    IsBounded (joinRight t₁ a t₂ h) (WorkSpan.stepCost (2 * (n₁ - n₂))) :=
  joinRight_isBounded_color t₁ a t₂ h

/-- Strengthened `JoinRight` cost bound for a red left tree (`lem:cost-joinRight-is-bounded-red`
in `arXiv:2309.11056`, §3.1): cost is at most `1 + 2 * (n₁ - n₂)`. -/
theorem joinRight_isBounded_red.{u} {α : Type u} {y₂ : Color} {n₁ n₂ : ℕ} {l₁ l₂ : List α}
    (t₁ : IRBT α .red n₁ l₁) (a : α) (t₂ : IRBT α y₂ n₂ l₂) (h : n₁ > n₂) :
    IsBounded (joinRight t₁ a t₂ h) (WorkSpan.stepCost (1 + 2 * (n₁ - n₂))) :=
  joinRight_isBounded_color t₁ a t₂ h

/-- **Theorem 3.1 (`thm:cost-joinRight-is-bounded`, `joinRight/is-bounded`)**
(`arXiv:2309.11056`, §3.1): for all valid inputs `t₁`, `a`, `t₂` with `n₁ > n₂`, the cost of
`JoinRight(t₁, a, t₂)` is bounded by `1 + 2 * (n₁ - n₂)`. -/
theorem joinRight_isBounded.{u} {α : Type u} {y₁ y₂ : Color} {n₁ n₂ : ℕ} {l₁ l₂ : List α}
    (t₁ : IRBT α y₁ n₁ l₁) (a : α) (t₂ : IRBT α y₂ n₂ l₂) (h : n₁ > n₂) :
    IsBounded (joinRight t₁ a t₂ h) (WorkSpan.stepCost (1 + 2 * (n₁ - n₂))) := by
  have hb := joinRight_isBounded_color t₁ a t₂ h
  cases y₁ with
  | red => exact hb
  | black =>
    dsimp only at hb
    exact hb.mono (WorkSpan.stepCost_mono (by omega))

/-- Strengthened simultaneous cost bound for the symmetric `JoinLeft` algorithm: at most
`2 * (n₂ - n₁)` when `t₂` is black, and at most `1 + 2 * (n₂ - n₁)` when `t₂` is red. -/
theorem joinLeft_isBounded_color.{u} {α : Type u} :
    ∀ {y₁ y₂ : Color} {n₁ n₂ : ℕ} {l₁ l₂ : List α}
      (t₁ : IRBT α y₁ n₁ l₁) (a : α) (t₂ : IRBT α y₂ n₂ l₂) (h : n₁ < n₂),
      IsBounded (joinLeft t₁ a t₂ h) (WorkSpan.stepCost
        (match y₂ with | .black => 2 * (n₂ - n₁) | .red => 1 + 2 * (n₂ - n₁)))
  | _, _, _, _, _, _, _, _, .leaf, h =>
    False.elim (Nat.not_lt_zero _ h)
  | _, _, _, _, _, _, t₁, a, .red t₂₁ a₂ t₂₂, h => by
    have ih := joinLeft_isBounded_color t₁ a t₂₁ h
    dsimp only at ih ⊢
    change (joinLeft t₁ a (.red t₂₁ a₂ t₂₂) h).time ≤ _
    rw [joinLeft_time_red, ← WorkSpan.stepCost_add]
    exact WorkSpan.add_le_add le_rfl ih
  | _, _, n₁, _, _, _, t₁, a, .black (y₁ := y₂₁) (n := m) t₂₁ a₂ t₂₂, h => by
    dsimp only
    by_cases heq : m = n₁
    · change (joinLeft t₁ a (.black t₂₁ a₂ t₂₂) h).time ≤ _
      rw [joinLeft_time_black_eq t₁ a t₂₁ a₂ t₂₂ h heq]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · have hlt : n₁ < m := by omega
      have ih := joinLeft_isBounded_color t₁ a t₂₁ hlt
      have ih' : IsBounded (joinLeft t₁ a t₂₁ hlt) (WorkSpan.stepCost (1 + 2 * (m - n₁))) := by
        cases y₂₁ with
        | red => exact ih
        | black =>
          dsimp only at ih
          exact ih.mono (WorkSpan.stepCost_mono (by omega))
      change (joinLeft t₁ a (.black t₂₁ a₂ t₂₂) h).time ≤ _
      rw [joinLeft_time_black_lt t₁ a t₂₁ a₂ t₂₂ h hlt]
      have hstep : WorkSpan.stepCost 1 + (joinLeft t₁ a t₂₁ hlt).time ≤
          WorkSpan.stepCost 1 + WorkSpan.stepCost (1 + 2 * (m - n₁)) :=
        WorkSpan.add_le_add le_rfl ih'
      refine le_trans hstep ?_
      rw [WorkSpan.stepCost_add]
      exact WorkSpan.stepCost_mono (by omega)

/-- Symmetric counterpart of Theorem 3.1 for `JoinLeft`: for all valid inputs with `n₁ < n₂`,
the cost of `JoinLeft(t₁, a, t₂)` is bounded by `1 + 2 * (n₂ - n₁)`. -/
theorem joinLeft_isBounded.{u} {α : Type u} {y₁ y₂ : Color} {n₁ n₂ : ℕ} {l₁ l₂ : List α}
    (t₁ : IRBT α y₁ n₁ l₁) (a : α) (t₂ : IRBT α y₂ n₂ l₂) (h : n₁ < n₂) :
    IsBounded (joinLeft t₁ a t₂ h) (WorkSpan.stepCost (1 + 2 * (n₂ - n₁))) := by
  have hb := joinLeft_isBounded_color t₁ a t₂ h
  cases y₂ with
  | red => exact hb
  | black =>
    dsimp only at hb
    exact hb.mono (WorkSpan.stepCost_mono (by omega))

/-! ### Cost of `Join` in terms of black height (`§3.2`, Theorem 3.2) -/

/-- **Theorem 3.2 (`thm:cost-join-is-bounded`, `join/is-bounded`)** (`arXiv:2309.11056`, §3.2):
for all red-black trees `t₁`, `t₂` and key `a`, the cost of `Join(t₁, a, t₂)` is bounded by
`1 + 2 * (max t₁.bheight t₂.bheight - min t₁.bheight t₂.bheight)`. -/
theorem join_isBounded.{u} {α : Type u} (t₁ : RBT α) (a : α) (t₂ : RBT α) :
    IsBounded (join t₁ a t₂)
      (WorkSpan.stepCost (1 + 2 * (max t₁.bheight t₂.bheight - min t₁.bheight t₂.bheight))) := by
  rcases lt_trichotomy t₁.bheight t₂.bheight with hlt | heq | hgt
  · have hmax : max t₁.bheight t₂.bheight = t₂.bheight := Nat.max_eq_right (Nat.le_of_lt hlt)
    have hmin : min t₁.bheight t₂.bheight = t₁.bheight := Nat.min_eq_left (Nat.le_of_lt hlt)
    change (join t₁ a t₂).time ≤ _
    rw [join_time_of_lt t₁ a t₂ hlt, hmax, hmin]
    exact joinLeft_isBounded t₁.tree a t₂.tree hlt
  · change (join t₁ a t₂).time ≤ _
    rw [join_time_of_eq t₁ a t₂ heq]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · have hmax : max t₁.bheight t₂.bheight = t₁.bheight := Nat.max_eq_left (Nat.le_of_lt hgt)
    have hmin : min t₁.bheight t₂.bheight = t₂.bheight := Nat.min_eq_right (Nat.le_of_lt hgt)
    change (join t₁ a t₂).time ≤ _
    rw [join_time_of_gt t₁ a t₂ hgt, hmax, hmin]
    exact joinRight_isBounded t₁.tree a t₂.tree hgt

/-! ### Relating black height to tree size (`§3.2`, Lemmas 3.3 & 3.4) -/

/-- Lower bound on the number of nodes in an indexed red-black tree: `2 ^ n ≤ 1 + t.size`. -/
theorem two_pow_bheight_le_one_add_size {α : Type*} :
    ∀ {y : Color} {n : ℕ} {l : List α} (t : IRBT α y n l), 2 ^ n ≤ 1 + t.size
  | _, _, _, .leaf => by simp
  | _, _, _, .red t₁ _ t₂ => by
    exact le_trans (two_pow_bheight_le_one_add_size t₁) (by simp only [IRBT.size_red]; omega)
  | _, n + 1, _, .black t₁ _ t₂ => by
    have h₁ := two_pow_bheight_le_one_add_size t₁
    have h₂ := two_pow_bheight_le_one_add_size t₂
    simp only [IRBT.size_black, pow_succ]
    omega

/-- Strengthened upper bound on the number of nodes in an indexed red-black tree:
`1 + t.size ≤ 2 ^ (2 * n)` when `t` is black, and `1 + t.size ≤ 2 ^ (2 * n + 1)` when `t` is
red. -/
theorem one_add_size_le_two_pow_color {α : Type*} :
    ∀ {y : Color} {n : ℕ} {l : List α} (t : IRBT α y n l),
      1 + t.size ≤ match y with | .black => 2 ^ (2 * n) | .red => 2 ^ (2 * n + 1)
  | _, _, _, .leaf => by simp
  | _, n, _, .red t₁ _ t₂ => by
    have h₁ := one_add_size_le_two_pow_color t₁
    have h₂ := one_add_size_le_two_pow_color t₂
    dsimp only at h₁ h₂ ⊢
    simp only [IRBT.size_red, pow_succ]
    omega
  | _, n + 1, _, .black (y₁ := y₁) (y₂ := y₂) t₁ _ t₂ => by
    have h₁ := one_add_size_le_two_pow_color t₁
    have h₂ := one_add_size_le_two_pow_color t₂
    have h₁' : 1 + t₁.size ≤ 2 ^ (2 * n + 1) := by
      cases y₁ with
      | red => exact h₁
      | black =>
        dsimp only at h₁
        exact le_trans h₁ (Nat.pow_le_pow_right (by omega) (by omega))
    have h₂' : 1 + t₂.size ≤ 2 ^ (2 * n + 1) := by
      cases y₂ with
      | red => exact h₂
      | black =>
        dsimp only at h₂
        exact le_trans h₂ (Nat.pow_le_pow_right (by omega) (by omega))
    dsimp only
    have hpow : 2 ^ (2 * (n + 1)) = 2 ^ (2 * n + 1) * 2 := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]
    simp only [IRBT.size_black]
    omega

/-- Upper bound on the number of nodes in any indexed red-black tree:
`1 + t.size ≤ 2 ^ (2 * n + 1)`. -/
theorem one_add_size_le_two_pow_bheight {α : Type*} {y : Color} {n : ℕ} {l : List α}
    (t : IRBT α y n l) : 1 + t.size ≤ 2 ^ (2 * n + 1) := by
  have h := one_add_size_le_two_pow_color t
  cases y with
  | red => exact h
  | black =>
    dsimp only at h
    exact le_trans h (Nat.pow_le_pow_right (by omega) (by omega))

/-- Bridge between `Nat.clog 2 (1 + m)` and `⌈Real.logb 2 (1 + m)⌉₊`. -/
theorem natClog_two_eq_natCeil_logb (m : ℕ) :
    Nat.clog 2 (1 + m) = ⌈Real.logb 2 (1 + (m : ℝ))⌉₊ := by
  have hcast : (1 + (m : ℝ)) = ((1 + m : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast]
  exact (Real.natCeil_logb_natCast 2 (1 + m)).symm

/-- Bridge between `(Nat.clog 2 (1 + m) : ℤ)` and `⌈Real.logb 2 (1 + m)⌉`. -/
theorem natClog_two_eq_intCeil_logb (m : ℕ) :
    (Nat.clog 2 (1 + m) : ℤ) = ⌈Real.logb 2 (1 + (m : ℝ))⌉ := by
  rw [natClog_two_eq_natCeil_logb m]
  set x : ℝ := Real.logb 2 (1 + (m : ℝ))
  have hnn : 0 ≤ x := by
    apply Real.logb_nonneg (by norm_num)
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hle : ⌈x⌉ ≤ (⌈x⌉₊ : ℤ) :=
    Int.ceil_le.mpr (by rw [Int.cast_natCast]; exact Nat.le_ceil x)
  have hge : (⌈x⌉₊ : ℤ) ≤ ⌈x⌉ := by
    have hnn' : (0 : ℤ) ≤ ⌈x⌉ := Int.ceil_nonneg hnn
    lift ⌈x⌉ to ℕ using hnn' with k hk
    exact Int.ofNat_le.mpr (Nat.ceil_le.mpr (by
      have h1 : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
      rwa [← hk, Int.cast_natCast] at h1))
  exact le_antisymm hge hle

/-- **Lemma 3.3 (`lem:nodes-upper-bound`, `nodes/upper-bound`)** for indexed red-black trees
(`arXiv:2309.11056`, §3.2): `n ≤ Nat.clog 2 (1 + t.size)`. -/
theorem irbt_nodes_upper_bound {α : Type*} {y : Color} {n : ℕ} {l : List α}
    (t : IRBT α y n l) : n ≤ Nat.clog 2 (1 + t.size) := by
  have hpow : 2 ^ n ≤ 1 + t.size := two_pow_bheight_le_one_add_size t
  have hlog : n ≤ Nat.log 2 (1 + t.size) := Nat.le_log_of_pow_le (by omega) hpow
  exact le_trans hlog (Nat.log_le_clog 2 (1 + t.size))

/-- **Lemma 3.3 (`lem:nodes-upper-bound`, `nodes/upper-bound`)** (`arXiv:2309.11056`, §3.2):
for any red-black tree `t` with black height `t.bheight`, `t.bheight ≤ Nat.clog 2 (1 + t.size)`. -/
theorem nodes_upper_bound {α : Type*} (t : RBT α) :
    t.bheight ≤ Nat.clog 2 (1 + t.size) :=
  irbt_nodes_upper_bound t.tree

/-- Real-logarithm form of **Lemma 3.3 (`lem:nodes-upper-bound`)**:
`(t.bheight : ℤ) ≤ ⌈Real.logb 2 (1 + t.size)⌉`. -/
theorem nodes_upper_bound_real {α : Type*} (t : RBT α) :
    (t.bheight : ℤ) ≤ ⌈Real.logb 2 (1 + (t.size : ℝ))⌉ := by
  rw [← natClog_two_eq_intCeil_logb]
  exact_mod_cast nodes_upper_bound t

/-- **Lemma 3.4 (`nodes/lower-bound`)** for indexed red-black trees (`arXiv:2309.11056`, §3.2):
`(Nat.clog 2 (1 + t.size) - 1) / 2 ≤ n`. -/
theorem irbt_nodes_lower_bound {α : Type*} {y : Color} {n : ℕ} {l : List α}
    (t : IRBT α y n l) : (Nat.clog 2 (1 + t.size) - 1) / 2 ≤ n := by
  have hpow : 1 + t.size ≤ 2 ^ (2 * n + 1) := one_add_size_le_two_pow_bheight t
  have hclog : Nat.clog 2 (1 + t.size) ≤ 2 * n + 1 := Nat.clog_le_of_le_pow hpow
  omega

/-- **Lemma 3.4 (`nodes/lower-bound`)** (`arXiv:2309.11056`, §3.2):
for any red-black tree `t` with black height `t.bheight`,
`(Nat.clog 2 (1 + t.size) - 1) / 2 ≤ t.bheight`. -/
theorem nodes_lower_bound {α : Type*} (t : RBT α) :
    (Nat.clog 2 (1 + t.size) - 1) / 2 ≤ t.bheight :=
  irbt_nodes_lower_bound t.tree

/-- Real-logarithm / integer-floor form of **Lemma 3.4 (`nodes/lower-bound`)**:
`⌊((⌈Real.logb 2 (1 + t.size)⌉ : ℝ) - 1) / 2⌋ ≤ (t.bheight : ℤ)`. -/
theorem nodes_lower_bound_real {α : Type*} (t : RBT α) :
    ⌊(((⌈Real.logb 2 (1 + (t.size : ℝ))⌉ : ℤ) : ℝ) - 1) / 2⌋ ≤ (t.bheight : ℤ) := by
  rw [← natClog_two_eq_intCeil_logb]
  have hpow : 1 + t.size ≤ 2 ^ (2 * t.bheight + 1) := one_add_size_le_two_pow_bheight t.tree
  have hclog : Nat.clog 2 (1 + t.size) ≤ 2 * t.bheight + 1 := Nat.clog_le_of_le_pow hpow
  rw [Int.floor_le_iff]
  have hreal : (Nat.clog 2 (1 + t.size) : ℝ) ≤ (2 * t.bheight + 1 : ℕ) := by
    exact_mod_cast hclog
  push_cast at hreal ⊢
  linarith

/-! ### User-facing size-based cost bound for `Join` (`§3.2`, Theorem 3.5) -/

/-- **Theorem 3.5 (`join/is-bounded/nodes`)** (`arXiv:2309.11056`, §3.2):
for all red-black trees `t₁`, `t₂` and key `a`, the cost of `Join(t₁, a, t₂)` is bounded by
`1 + 2 * (Nat.clog 2 (1 + max |t₁| |t₂|) - (Nat.clog 2 (1 + min |t₁| |t₂|) - 1) / 2)`. -/
theorem join_isBounded_nodes.{u} {α : Type u} (t₁ : RBT α) (a : α) (t₂ : RBT α) :
    IsBounded (join t₁ a t₂)
      (WorkSpan.stepCost
        (1 + 2 * (Nat.clog 2 (1 + max t₁.size t₂.size) -
          (Nat.clog 2 (1 + min t₁.size t₂.size) - 1) / 2))) := by
  have hb := join_isBounded t₁ a t₂
  refine hb.mono (WorkSpan.stepCost_mono ?_)
  have hmax_le : max t₁.bheight t₂.bheight ≤ Nat.clog 2 (1 + max t₁.size t₂.size) := by
    apply max_le
    · exact le_trans (nodes_upper_bound t₁)
        (Nat.clog_mono_right 2 (Nat.add_le_add_left (le_max_left _ _) 1))
    · exact le_trans (nodes_upper_bound t₂)
        (Nat.clog_mono_right 2 (Nat.add_le_add_left (le_max_right _ _) 1))
  have hle_min : (Nat.clog 2 (1 + min t₁.size t₂.size) - 1) / 2 ≤ min t₁.bheight t₂.bheight := by
    apply le_min
    · exact le_trans (Nat.div_le_div_right (Nat.sub_le_sub_right
        (Nat.clog_mono_right 2 (Nat.add_le_add_left (min_le_left _ _) 1)) 1))
        (nodes_lower_bound t₁)
    · exact le_trans (Nat.div_le_div_right (Nat.sub_le_sub_right
        (Nat.clog_mono_right 2 (Nat.add_le_add_left (min_le_right _ _) 1)) 1))
        (nodes_lower_bound t₂)
  omega

/-- Real-logarithm / integer-floor form of **Theorem 3.5 (`join/is-bounded/nodes`)**:
both the sequential work and parallel span of `Join(t₁, a, t₂)` are bounded by
`1 + 2 * (⌈log₂(1 + max |t₁| |t₂|)⌉ - ⌊(⌈log₂(1 + min |t₁| |t₂|)⌉ - 1) / 2⌋)`. -/
theorem join_isBounded_nodes_real.{u} {α : Type u} (t₁ : RBT α) (a : α) (t₂ : RBT α) :
    ((join t₁ a t₂).time.work : ℤ) ≤
      1 + 2 * (⌈Real.logb 2 (1 + (max t₁.size t₂.size : ℝ))⌉ -
        ⌊(((⌈Real.logb 2 (1 + (min t₁.size t₂.size : ℝ))⌉ : ℤ) : ℝ) - 1) / 2⌋) ∧
    ((join t₁ a t₂).time.span : ℤ) ≤
      1 + 2 * (⌈Real.logb 2 (1 + (max t₁.size t₂.size : ℝ))⌉ -
        ⌊(((⌈Real.logb 2 (1 + (min t₁.size t₂.size : ℝ))⌉ : ℤ) : ℝ) - 1) / 2⌋) := by
  have hb := join_isBounded t₁ a t₂
  rw [isBounded_iff, WorkSpan.stepCost_work, WorkSpan.stepCost_span] at hb
  have hcastMax : (max (t₁.size : ℝ) (t₂.size : ℝ)) = ((max t₁.size t₂.size : ℕ) : ℝ) :=
    (Nat.cast_max (m := t₁.size) (n := t₂.size)).symm
  have hcastMin : (min (t₁.size : ℝ) (t₂.size : ℝ)) = ((min t₁.size t₂.size : ℕ) : ℝ) :=
    (Nat.cast_min (m := t₁.size) (n := t₂.size)).symm
  have hmax_le : (max t₁.bheight t₂.bheight : ℤ) ≤
      ⌈Real.logb 2 (1 + (max t₁.size t₂.size : ℝ))⌉ := by
    rw [hcastMax, ← natClog_two_eq_intCeil_logb]
    have hnat : max t₁.bheight t₂.bheight ≤ Nat.clog 2 (1 + max t₁.size t₂.size) := by
      apply max_le
      · exact le_trans (nodes_upper_bound t₁)
          (Nat.clog_mono_right 2 (Nat.add_le_add_left (le_max_left _ _) 1))
      · exact le_trans (nodes_upper_bound t₂)
          (Nat.clog_mono_right 2 (Nat.add_le_add_left (le_max_right _ _) 1))
    exact_mod_cast hnat
  have hle_min : ⌊(((⌈Real.logb 2 (1 + (min t₁.size t₂.size : ℝ))⌉ : ℤ) : ℝ) - 1) / 2⌋ ≤
      (min t₁.bheight t₂.bheight : ℤ) := by
    have hceil_mono : ∀ t : RBT α, min t₁.size t₂.size ≤ t.size →
        ⌈Real.logb 2 (1 + (min t₁.size t₂.size : ℝ))⌉ ≤
          ⌈Real.logb 2 (1 + (t.size : ℝ))⌉ := by
      intro t ht
      rw [hcastMin, ← natClog_two_eq_intCeil_logb, ← natClog_two_eq_intCeil_logb]
      exact_mod_cast Nat.clog_mono_right 2 (Nat.add_le_add_left ht 1)
    have hfl_mono : ∀ t : RBT α, min t₁.size t₂.size ≤ t.size →
        ⌊(((⌈Real.logb 2 (1 + (min t₁.size t₂.size : ℝ))⌉ : ℤ) : ℝ) - 1) / 2⌋ ≤
          (t.bheight : ℤ) := by
      intro t ht
      refine le_trans ?_ (nodes_lower_bound_real t)
      apply Int.floor_mono
      have hc : (⌈Real.logb 2 (1 + (min t₁.size t₂.size : ℝ))⌉ : ℝ) ≤
          (⌈Real.logb 2 (1 + (t.size : ℝ))⌉ : ℝ) := by
        exact_mod_cast hceil_mono t ht
      linarith
    exact le_min (hfl_mono t₁ (min_le_left _ _)) (hfl_mono t₂ (min_le_right _ _))
  have hmin_le_max : min t₁.bheight t₂.bheight ≤ max t₁.bheight t₂.bheight :=
    le_trans (min_le_left _ _) (le_max_left _ _)
  have hsub : ((max t₁.bheight t₂.bheight - min t₁.bheight t₂.bheight : ℕ) : ℤ) =
      (max t₁.bheight t₂.bheight : ℤ) - (min t₁.bheight t₂.bheight : ℤ) := by
    rw [Nat.cast_sub hmin_le_max]
    push_cast
    rfl
  constructor
  · have hw : ((join t₁ a t₂).time.work : ℤ) ≤
        1 + 2 * ((max t₁.bheight t₂.bheight - min t₁.bheight t₂.bheight : ℕ) : ℤ) := by
      exact_mod_cast hb.1
    rw [hsub] at hw
    linarith
  · have hs : ((join t₁ a t₂).time.span : ℤ) ≤
        1 + 2 * ((max t₁.bheight t₂.bheight - min t₁.bheight t₂.bheight : ℕ) : ℤ) := by
      exact_mod_cast hb.2
    rw [hsub] at hs
    linarith

end Papers.arxiv_2309_11056

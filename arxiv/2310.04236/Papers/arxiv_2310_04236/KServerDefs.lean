module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, László Kozma,
   Michal Opler, "Optimization with pattern-avoiding input", arXiv:2310.04236 (v1),
   https://arxiv.org/abs/2310.04236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04236.BalancedCorollaries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Offline $k$-Server Model on $[0, 1]$, Basic Bounds, and Balanced Gridding

Formalization of Section 3.2 (the offline $k$-server model on $[0, 1]$, basic bounds
$\mathrm{OPT}_k$, and Observation `p:k-server-k-inc` for $k$-increasing sequences) and
Corollary `p:bal-gridding` (balanced unit-square griddings for pattern-avoiding point sets) of
Berendsohn, Kozma, and Opler, under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-! ### 1. Offline $k$-Server Model on $[0, 1]$ -/

/-- A valid offline `k`-server schedule `p` for request sequence `X : Fin n → ℝ` in `[0, 1]`. -/
def ValidKServerSchedule (k n : ℕ) (X : Fin n → ℝ) (p : Fin (n + 1) → Fin k → ℝ) : Prop :=
  (∀ j : Fin k, p 0 j = 0) ∧
  (∀ (i : Fin (n + 1)) (j : Fin k), p i j ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ i : Fin n, ∃ j : Fin k, p i.succ j = X i)

/-- Total movement cost `∑_{i ∈ [n]} ∑_{j ∈ [k]} |p_i^j - p_{i-1}^j|` of a `k`-server schedule. -/
def kServerScheduleCost (k n : ℕ) (p : Fin (n + 1) → Fin k → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin k, |p i.succ j - p i.castSucc j|

theorem kServerScheduleCost_def (k n : ℕ) (p : Fin (n + 1) → Fin k → ℝ) :
    kServerScheduleCost k n p =
      ∑ i : Fin n, ∑ j : Fin k, |p i.succ j - p i.castSucc j| := rfl

/-- Offline optimal `k`-server cost `OPT_k(X)` on `[0, 1]`. -/
noncomputable def kServerOpt (k n : ℕ) (X : Fin n → ℝ) : ℝ :=
  sInf { c : ℝ | ∃ p, ValidKServerSchedule k n X p ∧ kServerScheduleCost k n p = c }

theorem kServerScheduleCost_nonneg (k n : ℕ) (p : Fin (n + 1) → Fin k → ℝ) :
    0 ≤ kServerScheduleCost k n p :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem kServerOpt_bddBelow (k n : ℕ) (X : Fin n → ℝ) :
    BddBelow { c : ℝ | ∃ p, ValidKServerSchedule k n X p ∧ kServerScheduleCost k n p = c } :=
  ⟨0, by rintro _ ⟨p, _, rfl⟩; exact kServerScheduleCost_nonneg k n p⟩

theorem kServerOpt_le {k n : ℕ} {X : Fin n → ℝ} {p : Fin (n + 1) → Fin k → ℝ}
    (hp : ValidKServerSchedule k n X p) : kServerOpt k n X ≤ kServerScheduleCost k n p :=
  csInf_le (kServerOpt_bddBelow k n X) ⟨p, hp, rfl⟩

theorem exists_validKServerSchedule {k n : ℕ} (hk : 1 ≤ k) {X : Fin n → ℝ}
    (hX : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) : ∃ p, ValidKServerSchedule k n X p := by
  let j₀ : Fin k := ⟨0, hk⟩
  refine ⟨fun i j ↦ if hi : i.val = 0 then 0 else if j = j₀ then X ⟨i.val - 1, by omega⟩ else 0,
    fun j ↦ by simp, fun i j ↦ ?_, fun i ↦ ⟨j₀, by simp⟩⟩
  dsimp only; split_ifs with hi hj
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hX _
  · exact ⟨le_rfl, zero_le_one⟩

theorem kServerOpt_nonneg (k n : ℕ) (X : Fin n → ℝ) : 0 ≤ kServerOpt k n X :=
  Real.sInf_nonneg (by rintro _ ⟨p, _, rfl⟩; exact kServerScheduleCost_nonneg k n p)

theorem le_kServerOpt {k n : ℕ} (hk : 1 ≤ k) {X : Fin n → ℝ}
    (hX : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) {c : ℝ}
    (hc : ∀ p, ValidKServerSchedule k n X p → c ≤ kServerScheduleCost k n p) :
    c ≤ kServerOpt k n X := by
  rcases exists_validKServerSchedule hk hX with ⟨p₀, hp₀⟩
  exact le_csInf ⟨kServerScheduleCost k n p₀, p₀, hp₀, rfl⟩
    (by rintro _ ⟨p, hp, rfl⟩; exact hc p hp)

theorem kServerOpt_zero_requests (k : ℕ) (X : Fin 0 → ℝ) : kServerOpt k 0 X = 0 := by
  refine le_antisymm ?_ (kServerOpt_nonneg k 0 X)
  have hv : ValidKServerSchedule k 0 X (fun _ _ ↦ 0) :=
    ⟨fun _ ↦ rfl, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun i ↦ Fin.elim0 i⟩
  simpa [kServerScheduleCost] using kServerOpt_le hv

theorem kServerOpt_le_of_le_servers {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) {X : Fin n → ℝ}
    (hX : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) : kServerOpt k₂ n X ≤ kServerOpt k₁ n X := by
  apply le_kServerOpt hk₁ hX; intro p₁ hp₁
  let emb : Fin k₁ ↪ Fin k₂ :=
    ⟨fun r ↦ ⟨r.val, lt_of_lt_of_le r.isLt hk⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hemb_val : ∀ r : Fin k₁, (emb r).val = r.val := fun _ ↦ rfl
  let p₂ : Fin (n + 1) → Fin k₂ → ℝ := fun i j ↦
    if hj : j.val < k₁ then p₁ i ⟨j.val, hj⟩ else 0
  have hp₂ : ValidKServerSchedule k₂ n X p₂ := by
    refine ⟨fun j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
    · dsimp [p₂]; split_ifs with hj
      · exact hp₁.1 ⟨j.val, hj⟩
      · rfl
    · dsimp [p₂]; split_ifs with hj
      · exact hp₁.2.1 i ⟨j.val, hj⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · rcases hp₁.2.2 i with ⟨j, hj⟩; refine ⟨emb j, ?_⟩
      dsimp [p₂]; rw [dite_eq_left (by rw [hemb_val]; exact j.isLt)]; exact hj
  have hcost : kServerScheduleCost k₁ n p₁ = kServerScheduleCost k₂ n p₂ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hzero : ∀ j ∈ (Finset.univ : Finset (Fin k₂)), j ∉ Finset.univ.image emb →
        |p₂ i.succ j - p₂ i.castSucc j| = 0 := by
      intro j _ hj; have hnot : ¬ j.val < k₁ := fun hlt ↦ hj (Finset.mem_image.mpr
        ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      dsimp only [p₂]; rw [dite_eq_right hnot, dite_eq_right hnot, sub_self, abs_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) hzero,
      Finset.sum_image (fun _ _ _ _ h ↦ emb.injective h)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [p₂]; rw [dite_eq_left (by rw [hemb_val]; exact r.isLt),
      dite_eq_left (by rw [hemb_val]; exact r.isLt)]
    have heq : (⟨(emb r).val, by rw [hemb_val]; exact r.isLt⟩ : Fin k₁) = r :=
      Fin.ext (hemb_val r)
    simp only [heq]
  rw [hcost]; exact kServerOpt_le hp₂

/-! ### 2. Interval-Bounded Schedules, Concatenation, Team Splitting, and Affine Scaling -/

/-- A valid `k`-server schedule for `X : Fin n → ℝ` inside `[a, b]` starting at `init`. -/
def ValidKServerScheduleOn (k n : ℕ) (a b : ℝ) (init : Fin k → ℝ)
    (X : Fin n → ℝ) (p : Fin (n + 1) → Fin k → ℝ) : Prop :=
  p 0 = init ∧ (∀ (i : Fin (n + 1)) (j : Fin k), p i j ∈ Set.Icc a b) ∧
  (∀ i : Fin n, ∃ j : Fin k, p i.succ j = X i)

/-- Schedule movement cost plus final repositioning cost from `p (Fin.last n)` to `fin`. -/
def kServerScheduleCostTo (k n : ℕ) (p : Fin (n + 1) → Fin k → ℝ) (fin : Fin k → ℝ) : ℝ :=
  kServerScheduleCost k n p + ∑ j : Fin k, |fin j - p (Fin.last n) j|

theorem kServerScheduleCostTo_def (k n : ℕ) (p : Fin (n + 1) → Fin k → ℝ) (fin : Fin k → ℝ) :
    kServerScheduleCostTo k n p fin =
      kServerScheduleCost k n p + ∑ j : Fin k, |fin j - p (Fin.last n) j| := rfl

theorem kServerScheduleCost_le_costTo (k n : ℕ) (p : Fin (n + 1) → Fin k → ℝ) (fin : Fin k → ℝ) :
    kServerScheduleCost k n p ≤ kServerScheduleCostTo k n p fin :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem validKServerSchedule_of_on_unit {k n : ℕ} {X : Fin n → ℝ}
    {p : Fin (n + 1) → Fin k → ℝ} (hp : ValidKServerScheduleOn k n 0 1 (fun _ ↦ 0) X p) :
    ValidKServerSchedule k n X p :=
  ⟨fun j ↦ congrFun hp.1 j, hp.2.1, hp.2.2⟩

theorem kServerOpt_le_of_on_unit {k n : ℕ} {X : Fin n → ℝ}
    {p : Fin (n + 1) → Fin k → ℝ} (fin : Fin k → ℝ)
    (hp : ValidKServerScheduleOn k n 0 1 (fun _ ↦ 0) X p) :
    kServerOpt k n X ≤ kServerScheduleCostTo k n p fin :=
  le_trans (kServerOpt_le (validKServerSchedule_of_on_unit hp))
    (kServerScheduleCost_le_costTo k n p fin)

theorem validKServerScheduleOn_zero {k : ℕ} {a b : ℝ} {init : Fin k → ℝ}
    (hinit : ∀ j, init j ∈ Set.Icc a b) (X : Fin 0 → ℝ) :
    ValidKServerScheduleOn k 0 a b init X (fun _ ↦ init) :=
  ⟨rfl, fun _ j ↦ hinit j, fun i ↦ Fin.elim0 i⟩

theorem validKServerScheduleOn_congr_len {k n₁ n₂ : ℕ} (hn : n₁ = n₂) {a b : ℝ}
    {init fin : Fin k → ℝ} {X₁ : Fin n₁ → ℝ} {X₂ : Fin n₂ → ℝ} {B : ℝ}
    (hX : ∀ i : Fin n₁, X₁ i = X₂ (i.cast hn))
    (h : ∃ p₁, ValidKServerScheduleOn k n₁ a b init X₁ p₁ ∧
      kServerScheduleCostTo k n₁ p₁ fin ≤ B) :
    ∃ p₂, ValidKServerScheduleOn k n₂ a b init X₂ p₂ ∧
      kServerScheduleCostTo k n₂ p₂ fin ≤ B := by
  subst hn; have heq : X₁ = X₂ := funext hX; subst heq; exact h

theorem validKServerScheduleOn_change_init {k n : ℕ} {a b : ℝ} {init init' fin : Fin k → ℝ}
    (hinit : ∀ j, init j ∈ Set.Icc a b) {X : Fin n → ℝ} {p : Fin (n + 1) → Fin k → ℝ}
    (hp : ValidKServerScheduleOn k n a b init' X p) :
    ∃ q : Fin (n + 1) → Fin k → ℝ,
      ValidKServerScheduleOn k n a b init X q ∧
      kServerScheduleCostTo k n q fin ≤
        (∑ j : Fin k, |init' j - init j|) + kServerScheduleCostTo k n p fin := by
  rcases n with _ | m
  · refine ⟨fun _ ↦ init, validKServerScheduleOn_zero hinit X, ?_⟩
    simp only [kServerScheduleCostTo, kServerScheduleCost, Fin.sum_univ_zero, zero_add]
    have hp0 : p (Fin.last 0) = init' := hp.1
    rw [hp0, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [add_comm]; exact abs_sub_le (fin j) (init' j) (init j)
  · let q : Fin (m + 1 + 1) → Fin k → ℝ := fun i ↦ if i.val = 0 then init else p i
    refine ⟨q, ⟨rfl, fun i j ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · dsimp [q]; split_ifs
      · exact hinit j
      · exact hp.2.1 i j
    · rcases hp.2.2 i with ⟨j, hj⟩; exact ⟨j, by simp [q, hj]⟩
    · dsimp only [kServerScheduleCostTo, kServerScheduleCost]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0 : ∑ j : Fin k, |q (0 : Fin (m + 1)).succ j - q (0 : Fin (m + 1)).castSucc j| ≤
          (∑ j : Fin k, |init' j - init j|) +
          ∑ j : Fin k, |p (0 : Fin (m + 1)).succ j - p (0 : Fin (m + 1)).castSucc j| := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
        have hq1 : q (0 : Fin (m + 1)).succ j = p (0 : Fin (m + 1)).succ j := by simp [q]
        have hq0 : q (0 : Fin (m + 1)).castSucc j = init j := by simp [q]
        have hp0 : p (0 : Fin (m + 1)).castSucc j = init' j := congrFun hp.1 j
        rw [hq1, hq0, hp0]
        have htri := abs_sub_le (p (0 : Fin (m + 1)).succ j) (init' j) (init j)
        linarith [htri]
      have htail : ∑ i : Fin m, ∑ j : Fin k, |q i.succ.succ j - q i.succ.castSucc j| =
          ∑ i : Fin m, ∑ j : Fin k, |p i.succ.succ j - p i.succ.castSucc j| :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [q]
      have hlast : q (Fin.last (m + 1)) = p (Fin.last (m + 1)) := by simp [q]
      rw [htail, hlast]; linarith

theorem validKServerScheduleOn_change_fin {k n : ℕ} (p : Fin (n + 1) → Fin k → ℝ)
    (fin fin' : Fin k → ℝ) :
    kServerScheduleCostTo k n p fin' ≤
      kServerScheduleCostTo k n p fin + ∑ j : Fin k, |fin' j - fin j| := by
  dsimp only [kServerScheduleCostTo]
  have hsum : ∑ j : Fin k, |fin' j - p (Fin.last n) j| ≤
      ∑ j : Fin k, |fin j - p (Fin.last n) j| + ∑ j : Fin k, |fin' j - fin j| := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [add_comm]; exact abs_sub_le (fin' j) (fin j) (p (Fin.last n) j)
  linarith

theorem validKServerScheduleOn_one_server {n : ℕ} {a b : ℝ}
    {init fin : Fin 1 → ℝ} (hinit : init 0 ∈ Set.Icc a b) (hfin : fin 0 ∈ Set.Icc a b)
    {X : Fin n → ℝ} (hX : ∀ i, X i ∈ Set.Icc a b) :
    ∃ p, ValidKServerScheduleOn 1 n a b init X p ∧
      kServerScheduleCostTo 1 n p fin ≤ ((n : ℝ) + 1) * (b - a) := by
  let p : Fin (n + 1) → Fin 1 → ℝ := fun i _ ↦
    if hi : i.val = 0 then init 0 else X ⟨i.val - 1, by omega⟩
  have hp : ValidKServerScheduleOn 1 n a b init X p := by
    refine ⟨funext fun j ↦ by fin_cases j; simp [p], fun i j ↦ ?_, fun i ↦ ⟨0, by simp [p]⟩⟩
    fin_cases j; dsimp [p]; split_ifs
    · exact hinit
    · exact hX _
  have habs : ∀ x y : ℝ, x ∈ Set.Icc a b → y ∈ Set.Icc a b → |x - y| ≤ b - a := fun x y hx hy ↦
    abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  refine ⟨p, hp, ?_⟩
  have hsum : kServerScheduleCost 1 n p ≤ (n : ℝ) * (b - a) :=
    calc kServerScheduleCost 1 n p
      _ ≤ ∑ _i : Fin n, (b - a) := Finset.sum_le_sum fun i _ ↦ by
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
          exact habs _ _ (hp.2.1 i.succ 0) (hp.2.1 i.castSucc 0)
      _ = (n : ℝ) * (b - a) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlast : ∑ j : Fin 1, |fin j - p (Fin.last n) j| ≤ b - a := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    exact habs _ _ hfin (hp.2.1 (Fin.last n) 0)
  dsimp only [kServerScheduleCostTo]
  linarith [show ((n : ℝ) + 1) * (b - a) = (n : ℝ) * (b - a) + (b - a) by ring]

theorem validKServerScheduleOn_prepend {k n : ℕ} {a b : ℝ} {init init₁ fin : Fin k → ℝ}
    {x₀ : ℝ} {X₁ : Fin n → ℝ} {p₁ : Fin (n + 1) → Fin k → ℝ}
    (hinit : ∀ j, init j ∈ Set.Icc a b) (hx₀ : ∃ j : Fin k, init₁ j = x₀)
    (hp₁ : ValidKServerScheduleOn k n a b init₁ X₁ p₁) :
    let X : Fin (n + 1) → ℝ := Fin.cons x₀ X₁
    let p : Fin (n + 1 + 1) → Fin k → ℝ := Fin.cons init p₁
    ValidKServerScheduleOn k (n + 1) a b init X p ∧
    kServerScheduleCostTo k (n + 1) p fin =
      (∑ j : Fin k, |init₁ j - init j|) + kServerScheduleCostTo k n p₁ fin := by
  intro X p
  refine ⟨⟨rfl, fun i j ↦ Fin.cases (hinit j) (fun i' ↦ hp₁.2.1 i' j) i, fun i ↦ ?_⟩, ?_⟩
  · refine Fin.cases ?_ (fun i' ↦ ?_) i
    · rcases hx₀ with ⟨j, hj⟩; exact ⟨j, by simp [p, X, hp₁.1, hj]⟩
    · rcases hp₁.2.2 i' with ⟨j, hj⟩; exact ⟨j, by simp [p, X, hj]⟩
  · dsimp only [kServerScheduleCostTo, kServerScheduleCost]; rw [Fin.sum_univ_succ]
    have h0 : ∑ j : Fin k, |p (0 : Fin (n + 1)).succ j - p (0 : Fin (n + 1)).castSucc j| =
        ∑ j : Fin k, |init₁ j - init j| := by simp [p, hp₁.1]
    rw [h0]; exact add_assoc _ _ _

theorem validKServerScheduleOn_concat {k n₁ n₂ : ℕ} {a b : ℝ} {init mid fin : Fin k → ℝ}
    {X₁ : Fin n₁ → ℝ} {X₂ : Fin n₂ → ℝ}
    {p₁ : Fin (n₁ + 1) → Fin k → ℝ} {p₂ : Fin (n₂ + 1) → Fin k → ℝ}
    (hp₁ : ValidKServerScheduleOn k n₁ a b init X₁ p₁)
    (hp₂ : ValidKServerScheduleOn k n₂ a b mid X₂ p₂) :
    ∃ p : Fin (n₁ + n₂ + 1) → Fin k → ℝ,
      ValidKServerScheduleOn k (n₁ + n₂) a b init (Fin.append X₁ X₂) p ∧
      kServerScheduleCostTo k (n₁ + n₂) p fin ≤
        kServerScheduleCostTo k n₁ p₁ mid + kServerScheduleCostTo k n₂ p₂ fin := by
  rcases validKServerScheduleOn_change_init (hp₁.2.1 (Fin.last n₁)) hp₂ with ⟨q₂, hq₂, hq₂_cost⟩
  let p : Fin (n₁ + n₂ + 1) → Fin k → ℝ := fun i ↦
    if hi : i.val ≤ n₁ then p₁ ⟨i.val, Nat.lt_succ_of_le hi⟩ else q₂ ⟨i.val - n₁, by omega⟩
  have hp_left : ∀ i : Fin (n₁ + 1), p ⟨i.val, by omega⟩ = p₁ i := fun i ↦ by
    simp [p, Nat.le_of_lt_succ i.isLt]
  have hp_right : ∀ i : Fin (n₂ + 1), p ⟨n₁ + i.val, by omega⟩ = q₂ i := by
    intro i; rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hi : i = 0 := Fin.ext hi0
      have hidx : (⟨n₁ + i.val, by omega⟩ : Fin (n₁ + n₂ + 1)) =
          ⟨(Fin.last n₁).val, by omega⟩ := by ext; simp [hi0]
      rw [hidx, hp_left, hi, hq₂.1]
    · have hnot : ¬ (n₁ + i.val ≤ n₁) := by omega
      simp only [p, hnot, ↓reduceDIte]; congr 1; ext; simp
  refine ⟨p, ⟨(hp_left 0).trans hp₁.1, fun i j ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · dsimp [p]; split_ifs
    · exact hp₁.2.1 _ j
    · exact hq₂.2.1 _ j
  · by_cases hi : i.val < n₁
    · have hX : Fin.append X₁ X₂ i = X₁ ⟨i.val, hi⟩ := by
        conv_lhs => rw [show i = Fin.castAdd n₂ ⟨i.val, hi⟩ by ext; simp]
        exact Fin.append_left X₁ X₂ _
      rw [hX]; rcases hp₁.2.2 ⟨i.val, hi⟩ with ⟨j, hj⟩
      have hidx : i.succ = ⟨(⟨i.val, hi⟩ : Fin n₁).succ.val, by omega⟩ := by ext; simp
      exact ⟨j, by rw [hidx, hp_left, hj]⟩
    · have hi' : i.val - n₁ < n₂ := by omega
      have hX : Fin.append X₁ X₂ i = X₂ ⟨i.val - n₁, hi'⟩ := by
        conv_lhs => rw [show i = Fin.natAdd n₁ ⟨i.val - n₁, hi'⟩ by ext; simp; omega]
        exact Fin.append_right X₁ X₂ _
      rw [hX]; rcases hq₂.2.2 ⟨i.val - n₁, hi'⟩ with ⟨j, hj⟩
      have hidx : i.succ = ⟨n₁ + (⟨i.val - n₁, hi'⟩ : Fin n₂).succ.val, by omega⟩ := by
        ext; simp; omega
      exact ⟨j, by rw [hidx, hp_right, hj]⟩
  · dsimp only [kServerScheduleCostTo, kServerScheduleCost] at hq₂_cost ⊢
    rw [Fin.sum_univ_add]
    have hleft : ∑ i : Fin n₁, ∑ j : Fin k,
        |p (Fin.castAdd n₂ i).succ j - p (Fin.castAdd n₂ i).castSucc j| =
        ∑ i : Fin n₁, ∑ j : Fin k, |p₁ i.succ j - p₁ i.castSucc j| :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [show p (Fin.castAdd n₂ i).succ = p₁ i.succ from hp_left i.succ,
          show p (Fin.castAdd n₂ i).castSucc = p₁ i.castSucc from hp_left i.castSucc]
    have hright : ∑ i : Fin n₂, ∑ j : Fin k,
        |p (Fin.natAdd n₁ i).succ j - p (Fin.natAdd n₁ i).castSucc j| =
        ∑ i : Fin n₂, ∑ j : Fin k, |q₂ i.succ j - q₂ i.castSucc j| :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        have hs1 : p (Fin.natAdd n₁ i).succ = q₂ i.succ := hp_right i.succ
        have hs2 : p (Fin.natAdd n₁ i).castSucc = q₂ i.castSucc := hp_right i.castSucc
        rw [hs1, hs2]
    have hlast : p (Fin.last (n₁ + n₂)) = q₂ (Fin.last n₂) := hp_right (Fin.last n₂)
    rw [hleft, hright, hlast]; linarith

/-- Running a `k₁`-server schedule `pS` on a subset of servers indexed by `emb : Fin k₁ ↪ Fin k`,
while keeping all other servers stationary at `init`. -/
theorem validKServerScheduleOn_embed_servers {k k₁ n : ℕ} {a b : ℝ} (emb : Fin k₁ ↪ Fin k)
    {init fin : Fin k → ℝ} (hinit : ∀ j, init j ∈ Set.Icc a b)
    (hother : ∀ j : Fin k, j ∉ Set.range emb → fin j = init j)
    {X : Fin n → ℝ} {pS : Fin (n + 1) → Fin k₁ → ℝ}
    (hpS : ValidKServerScheduleOn k₁ n a b (fun r ↦ init (emb r)) X pS) :
    ∃ p : Fin (n + 1) → Fin k → ℝ,
      ValidKServerScheduleOn k n a b init X p ∧
      kServerScheduleCostTo k n p fin =
        kServerScheduleCostTo k₁ n pS (fun r ↦ fin (emb r)) := by
  classical
  let p : Fin (n + 1) → Fin k → ℝ := fun i j ↦
    if hj : j ∈ Set.range emb then pS i (Classical.choose hj) else init j
  have hp_emb : ∀ (i : Fin (n + 1)) (r : Fin k₁), p i (emb r) = pS i r := fun i r ↦ by
    have hj : emb r ∈ Set.range emb := ⟨r, rfl⟩
    simp only [p, hj, ↓reduceDIte]; exact congrArg (pS i) (emb.injective (Classical.choose_spec hj))
  refine ⟨p, ⟨funext fun j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · by_cases hj : j ∈ Set.range emb
    · rcases hj with ⟨r, rfl⟩; exact (hp_emb 0 r).trans (congrFun hpS.1 r)
    · dsimp [p]; rw [dite_eq_right hj]
  · dsimp [p]; split_ifs with hj
    · exact hpS.2.1 i _
    · exact hinit j
  · rcases hpS.2.2 i with ⟨r, hr⟩; exact ⟨emb r, (hp_emb i.succ r).trans hr⟩
  · have hsum_step : ∀ i : Fin n, (∑ j : Fin k, |p i.succ j - p i.castSucc j|) =
        ∑ r : Fin k₁, |pS i.succ r - pS i.castSucc r| := fun i ↦ by
      have hzero : ∀ j ∈ (Finset.univ : Finset (Fin k)), j ∉ Finset.univ.image emb →
          |p i.succ j - p i.castSucc j| = 0 := fun j _ hj ↦ by
        have hj' : j ∉ Set.range emb := by simpa [Finset.mem_image] using hj
        dsimp only [p]; rw [dite_eq_right hj', dite_eq_right hj', sub_self, abs_zero]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) hzero,
        Finset.sum_image (fun _ _ _ _ h ↦ emb.injective h)]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hp_emb, hp_emb]
    have hsum_last : (∑ j : Fin k, |fin j - p (Fin.last n) j|) =
        ∑ r : Fin k₁, |fin (emb r) - pS (Fin.last n) r| := by
      have hzero : ∀ j ∈ (Finset.univ : Finset (Fin k)), j ∉ Finset.univ.image emb →
          |fin j - p (Fin.last n) j| = 0 := fun j _ hj ↦ by
        have hj' : j ∉ Set.range emb := by simpa [Finset.mem_image] using hj
        dsimp only [p]; rw [dite_eq_right hj', hother j hj', sub_self, abs_zero]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) hzero,
        Finset.sum_image (fun _ _ _ _ h ↦ emb.injective h)]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hp_emb]
    dsimp only [kServerScheduleCostTo, kServerScheduleCost]; simp_rw [hsum_step]; rw [hsum_last]

/-- Affine rescaling of a schedule from `[0, 1]` to `[a, b]`. -/
def scaleSchedule {k n : ℕ} (a b : ℝ) (p : Fin (n + 1) → Fin k → ℝ) :
    Fin (n + 1) → Fin k → ℝ :=
  fun i j ↦ a + (b - a) * p i j

theorem scaleSchedule_def {k n : ℕ} (a b : ℝ) (p : Fin (n + 1) → Fin k → ℝ) :
    scaleSchedule a b p = fun i j ↦ a + (b - a) * p i j := rfl

@[simp]
theorem scaleSchedule_apply {k n : ℕ} (a b : ℝ) (p : Fin (n + 1) → Fin k → ℝ)
    (i : Fin (n + 1)) (j : Fin k) :
    scaleSchedule a b p i j = a + (b - a) * p i j := rfl

theorem validKServerScheduleOn_scale {k n : ℕ} {a b : ℝ} (hab : a ≤ b)
    {init fin : Fin k → ℝ} {X : Fin n → ℝ} {p : Fin (n + 1) → Fin k → ℝ}
    (hp : ValidKServerScheduleOn k n 0 1 init X p) :
    ValidKServerScheduleOn k n a b (fun j ↦ a + (b - a) * init j)
      (fun i ↦ a + (b - a) * X i) (scaleSchedule a b p) ∧
    kServerScheduleCostTo k n (scaleSchedule a b p) (fun j ↦ a + (b - a) * fin j) =
      (b - a) * kServerScheduleCostTo k n p fin := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  refine ⟨⟨funext fun j ↦ by simp [scaleSchedule, hp.1], fun i j ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · have h0 := (hp.2.1 i j).1; have h1 := (hp.2.1 i j).2
    dsimp only [scaleSchedule]; exact ⟨by nlinarith, by nlinarith⟩
  · rcases hp.2.2 i with ⟨j, hj⟩; exact ⟨j, by simp [scaleSchedule, hj]⟩
  · have hdiff : ∀ x y : ℝ, |(a + (b - a) * x) - (a + (b - a) * y)| = (b - a) * |x - y| := by
      intro x y
      rw [show (a + (b - a) * x) - (a + (b - a) * y) = (b - a) * (x - y) by ring,
        abs_mul, abs_of_nonneg hba]
    dsimp only [kServerScheduleCostTo, kServerScheduleCost, scaleSchedule]
    simp_rw [hdiff, ← Finset.mul_sum]; ring

theorem kServerOpt_compl {k n : ℕ} (hk : 1 ≤ k) {X : Fin n → ℝ}
    (hX : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) :
    kServerOpt k n (fun i ↦ 1 - X i) ≤ kServerOpt k n X + (k : ℝ) := by
  have hXc : ∀ i : Fin n, 1 - X i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨by linarith [(hX i).2], by linarith [(hX i).1]⟩
  suffices h : kServerOpt k n (fun i ↦ 1 - X i) - (k : ℝ) ≤ kServerOpt k n X by linarith
  apply le_kServerOpt hk hX; intro p hp
  let p' : Fin (n + 1) → Fin k → ℝ := fun i j ↦ if i.val = 0 then 0 else 1 - p i j
  have hp' : ValidKServerSchedule k n (fun i ↦ 1 - X i) p' := by
    refine ⟨fun j ↦ by simp [p'], fun i j ↦ ?_, fun i ↦ ?_⟩
    · dsimp [p']; split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨by linarith [(hp.2.1 i j).2], by linarith [(hp.2.1 i j).1]⟩
    · rcases hp.2.2 i with ⟨j, hj⟩; exact ⟨j, by simp [p', hj]⟩
  have hcost : kServerScheduleCost k n p' ≤ kServerScheduleCost k n p + (k : ℝ) := by
    rcases n with _ | m
    · simp only [kServerScheduleCost, Fin.sum_univ_zero, Nat.cast_nonneg, le_add_iff_nonneg_right]
    · dsimp only [kServerScheduleCost]; rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0 : ∑ j : Fin k, |p' (0 : Fin (m + 1)).succ j - p' (0 : Fin (m + 1)).castSucc j| ≤
          (∑ j : Fin k, |p (0 : Fin (m + 1)).succ j - p (0 : Fin (m + 1)).castSucc j|) +
            (k : ℝ) := by
        have hk_sum : (k : ℝ) = ∑ _j : Fin k, (1 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        rw [hk_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
        have hq1 : p' (0 : Fin (m + 1)).succ j = 1 - p (0 : Fin (m + 1)).succ j := by simp [p']
        have hq0 : p' (0 : Fin (m + 1)).castSucc j = 0 := by simp [p']
        have hp0 : p (0 : Fin (m + 1)).castSucc j = 0 := hp.1 j
        have hb := hp.2.1 (0 : Fin (m + 1)).succ j
        rw [hq1, hq0, hp0, sub_zero, sub_zero, abs_of_nonneg (by linarith [hb.2]),
          abs_of_nonneg hb.1]
        linarith [hb.1, hb.2]
      have htail : ∑ i : Fin m, ∑ j : Fin k, |p' i.succ.succ j - p' i.succ.castSucc j| =
          ∑ i : Fin m, ∑ j : Fin k, |p i.succ.succ j - p i.succ.castSucc j| :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp only [p', Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, ↓reduceIte]
          rw [show (1 - p i.succ.succ j) - (1 - p i.succ.castSucc j) =
            -(p i.succ.succ j - p i.succ.castSucc j) by ring, abs_neg]
      linarith
  linarith [kServerOpt_le hp']

theorem kServerOpt_rev {k n : ℕ} (hk : 1 ≤ k) {X : Fin n → ℝ}
    (hX : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) :
    kServerOpt k n (fun i ↦ X i.rev) ≤ kServerOpt k n X + (k : ℝ) := by
  suffices h : kServerOpt k n (fun i ↦ X i.rev) - (k : ℝ) ≤ kServerOpt k n X by linarith
  apply le_kServerOpt hk hX; intro p hp
  let p' : Fin (n + 1) → Fin k → ℝ := fun i j ↦
    if hi : i.val = 0 then 0 else p ⟨n + 1 - i.val, by omega⟩ j
  have hp' : ValidKServerSchedule k n (fun i ↦ X i.rev) p' := by
    refine ⟨fun j ↦ by simp [p'], fun i j ↦ ?_, fun i ↦ ?_⟩
    · dsimp [p']; split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact hp.2.1 _ j
    · rcases hp.2.2 i.rev with ⟨j, hj⟩; refine ⟨j, ?_⟩
      simp only [p', Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
      have hidx : (⟨n + 1 - (i.val + 1), by omega⟩ : Fin (n + 1)) = i.rev.succ := by
        ext; simp [Fin.val_rev]; omega
      rw [hidx, hj]
  have hcost : kServerScheduleCost k n p' ≤ kServerScheduleCost k n p + (k : ℝ) := by
    rcases n with _ | m
    · simp only [kServerScheduleCost, Fin.sum_univ_zero, Nat.cast_nonneg, le_add_iff_nonneg_right]
    · dsimp only [kServerScheduleCost]; rw [Fin.sum_univ_succ]
      have h0 : ∑ j : Fin k, |p' (0 : Fin (m + 1)).succ j - p' (0 : Fin (m + 1)).castSucc j| ≤
          (k : ℝ) := by
        calc ∑ j : Fin k, |p' (0 : Fin (m + 1)).succ j - p' (0 : Fin (m + 1)).castSucc j|
          _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              have hb := hp'.2.1 (0 : Fin (m + 1)).succ j
              have hq0 : p' (0 : Fin (m + 1)).castSucc j = 0 := by simp [p']
              rw [hq0, sub_zero, abs_of_nonneg hb.1]; exact hb.2
          _ = (k : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      have htail : ∑ i : Fin m, ∑ j : Fin k, |p' i.succ.succ j - p' i.succ.castSucc j| ≤
          ∑ i : Fin (m + 1), ∑ j : Fin k, |p i.succ j - p i.castSucc j| := by
        let f : Fin m ↪ Fin (m + 1) :=
          ⟨fun i ↦ ⟨m - i.val, by omega⟩, fun a b h ↦ by
            have hv : m - a.val = m - b.val := congrArg Fin.val h
            exact Fin.ext (by omega)⟩
        have hstep_eq : ∀ i : Fin m,
            ∑ j : Fin k, |p' i.succ.succ j - p' i.succ.castSucc j| =
            ∑ j : Fin k, |p (f i).succ j - p (f i).castSucc j| := fun i ↦
          Finset.sum_congr rfl fun j _ ↦ by
            simp only [p', Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, ↓reduceDIte]
            have hs1 :
                (⟨m + 1 + 1 - (i.val + 1 + 1), by omega⟩ : Fin (m + 2)) = (f i).castSucc :=
              Fin.ext (by change m + 1 + 1 - (i.val + 1 + 1) = m - i.val; omega)
            have hs2 :
                (⟨m + 1 + 1 - (i.val + 1), by omega⟩ : Fin (m + 2)) = (f i).succ :=
              Fin.ext (by change m + 1 + 1 - (i.val + 1) = m - i.val + 1; omega)
            rw [hs1, hs2, abs_sub_comm]
        simp_rw [hstep_eq]
        rw [← Finset.sum_image
          (f := fun i : Fin (m + 1) ↦ ∑ j : Fin k, |p i.succ j - p i.castSucc j|)
          (fun _ _ _ _ h ↦ f.injective h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
  linarith [kServerOpt_le hp']

/-! ### 3. Basic Bounds on $\mathrm{OPT}_k(X)$ (Section 3.2, Observation `p:k-server-k-inc`) -/

private noncomputable def equidistantState {k n : ℕ} (hk : 1 ≤ k) (X : Fin n → ℝ) :
    ℕ → Fin k → ℝ
  | 0 => fun j ↦ (j.val : ℝ) / (k : ℝ)
  | i + 1 => fun j ↦
      if hi : i < n then
        if j = ⟨min ⌊(k : ℝ) * X ⟨i, hi⟩⌋₊ (k - 1), by omega⟩ then X ⟨i, hi⟩
        else equidistantState hk X i j
      else equidistantState hk X i j

private theorem equidistantState_succ {k n : ℕ} (hk : 1 ≤ k) (X : Fin n → ℝ)
    {i : ℕ} (hi : i < n) (j : Fin k) :
    equidistantState hk X (i + 1) j =
      if j = ⟨min ⌊(k : ℝ) * X ⟨i, hi⟩⌋₊ (k - 1), by omega⟩ then X ⟨i, hi⟩
      else equidistantState hk X i j := by simp [equidistantState, hi]

/-- Interval-assignment schedule starting at equidistant points `j / k`: cost at most `n / k`. -/
theorem kServerOpt_le_div_of_equidistant_init {k n : ℕ} (hk : 1 ≤ k) {X : Fin n → ℝ}
    (hX : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p : Fin (n + 1) → Fin k → ℝ,
      ValidKServerScheduleOn k n 0 1 (fun j ↦ (j.val : ℝ) / (k : ℝ)) X p ∧
      kServerScheduleCost k n p ≤ (n : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let bucket : ℝ → Fin k := fun x ↦ ⟨min ⌊(k : ℝ) * x⌋₊ (k - 1), by omega⟩
  have hbucket_mem : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      x ∈ Set.Icc (((bucket x).val : ℝ) / (k : ℝ)) ((((bucket x).val + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    intro x hx; dsimp [bucket]
    by_cases hlt : ⌊(k : ℝ) * x⌋₊ < k - 1
    · rw [min_eq_left (le_of_lt hlt)]
      have hfl : ((⌊(k : ℝ) * x⌋₊ : ℕ) : ℝ) ≤ (k : ℝ) * x := Nat.floor_le (by nlinarith [hx.1])
      have hlt' : (k : ℝ) * x < ((⌊(k : ℝ) * x⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      exact ⟨(div_le_iff₀ hk_pos).mpr (by linarith), (le_div_iff₀ hk_pos).mpr (by linarith)⟩
    · have hge : k - 1 ≤ ⌊(k : ℝ) * x⌋₊ := by omega
      rw [min_eq_right hge]
      have hle_fl : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) * x :=
        le_trans (by exact_mod_cast hge) (Nat.floor_le (by nlinarith [hx.1]))
      have htop : (((k - 1 + 1 : ℕ) : ℝ)) / (k : ℝ) = 1 := by
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1, div_self (ne_of_gt hk_pos)]
      exact ⟨(div_le_iff₀ hk_pos).mpr (by linarith), by rw [htop]; exact hx.2⟩
  have hp_in_bucket : ∀ (i : ℕ) (j : Fin k),
      equidistantState hk X i j ∈
        Set.Icc ((j.val : ℝ) / (k : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    intro i; induction i with
    | zero =>
      intro j; dsimp [equidistantState]
      exact ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j.val)
        (le_of_lt hk_pos)⟩
    | succ i ih =>
      intro j; dsimp [equidistantState]; split_ifs with hi hj
      · rw [hj]; exact hbucket_mem _ (hX _)
      · exact ih j
      · exact ih j
  refine ⟨fun i ↦ equidistantState hk X i.val,
    ⟨rfl, fun i j ↦ ?_, fun i ↦ ⟨bucket (X i), by
      change equidistantState hk X (i.val + 1) _ = X i
      rw [equidistantState_succ hk X i.isLt]; simp [bucket]⟩⟩, ?_⟩
  · have hb := hp_in_bucket i.val j
    exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hk_pos)) hb.1,
      le_trans hb.2 ((div_le_one hk_pos).mpr (by exact_mod_cast j.isLt))⟩
  · have hstep : ∀ i : Fin n,
        (∑ j : Fin k, |equidistantState hk X (i.val + 1) j - equidistantState hk X i.val j|) ≤
          (1 : ℝ) / (k : ℝ) := by
      intro i; let b := bucket (X i)
      have hzero : ∀ j ∈ (Finset.univ : Finset (Fin k)), j ≠ b →
          |equidistantState hk X (i.val + 1) j - equidistantState hk X i.val j| = 0 := by
        intro j _ hj; rw [equidistantState_succ hk X i.isLt]
        have hne : j ≠ ⟨min ⌊(k : ℝ) * X ⟨i.val, i.isLt⟩⌋₊ (k - 1), by omega⟩ := hj
        rw [ite_eq_right hne, sub_self, abs_zero]
      rw [Finset.sum_eq_single b hzero (fun h ↦ absurd (Finset.mem_univ b) h)]
      have hb1 := hp_in_bucket (i.val + 1) b; have hb0 := hp_in_bucket i.val b
      have hdiff_eq : (((b.val + 1 : ℕ) : ℝ) / (k : ℝ)) - ((b.val : ℝ) / (k : ℝ)) =
          (1 : ℝ) / (k : ℝ) := by push_cast; ring
      rw [abs_le]; constructor <;> linarith [hb1.1, hb1.2, hb0.1, hb0.2]
    calc kServerScheduleCost k n (fun i ↦ equidistantState hk X i.val)
      _ ≤ ∑ _i : Fin n, ((1 : ℝ) / (k : ℝ)) := Finset.sum_le_sum fun i _ ↦ hstep i
      _ = (n : ℝ) / (k : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Upper bound for `p 0 j = 0`: `OPT_k(X) ≤ n / k + (k - 1) / 2` for `1 ≤ k` and `X ∈ [0, 1]^n`. -/
theorem kServerOpt_le_div_add {k n : ℕ} (hk : 1 ≤ k) {X : Fin n → ℝ}
    (hX : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) :
    kServerOpt k n X ≤ (n : ℝ) / (k : ℝ) + ((k : ℝ) - 1) / 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rcases kServerOpt_le_div_of_equidistant_init hk hX with ⟨p, hp, hcost⟩
  rcases validKServerScheduleOn_change_init (init := fun _ ↦ 0)
    (fun _ ↦ ⟨le_rfl, zero_le_one⟩) hp (fin := p (Fin.last n)) with ⟨q, hq, hq_cost⟩
  have hsum_j : (∑ j : Fin k, |(j.val : ℝ) / (k : ℝ) - 0|) = ((k : ℝ) - 1) / 2 := by
    have habs : ∀ j : Fin k, |(j.val : ℝ) / (k : ℝ) - 0| = (j.val : ℝ) / (k : ℝ) := fun j ↦ by
      rw [sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hk_pos))]
    simp_rw [habs, ← Finset.sum_div]
    have hnat : (∑ j : Fin k, (j.val : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      have h' : ((∑ i ∈ Finset.range k, i : ℕ) : ℝ) = ((k * (k - 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast Finset.sum_range_id k
      push_cast at h'; rw [← Fin.sum_univ_eq_sum_range] at h'; rw [h']
      have hdvd : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
      rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
      norm_num
    rw [hnat]; field_simp [ne_of_gt hk_pos]
  have hto : kServerScheduleCostTo k n p (p (Fin.last n)) = kServerScheduleCost k n p := by
    simp [kServerScheduleCostTo]
  have hq0 : ValidKServerSchedule k n X q := ⟨fun j ↦ congrFun hq.1 j, hq.2.1, hq.2.2⟩
  linarith [kServerOpt_le hq0, kServerScheduleCost_le_costTo k n q (p (Fin.last n))]

private theorem abs_sub_le_path_variation : ∀ {L : ℕ} (f : Fin (L + 1) → ℝ) {a b : Fin (L + 1)},
    a ≤ b → |f b - f a| ≤ ∑ t : Fin L, |f t.succ - f t.castSucc|
  | 0, f, a, b, _ => by fin_cases a; fin_cases b; simp
  | L + 1, f, a, b, hab => by
    rw [Fin.sum_univ_castSucc]
    rcases lt_or_eq_of_le (Fin.le_last b) with hblt | hbeq
    · let a' : Fin (L + 1) := ⟨a.val, lt_of_le_of_lt hab hblt⟩
      let b' : Fin (L + 1) := ⟨b.val, hblt⟩
      have hab' : a' ≤ b' := Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hab)
      have hih := abs_sub_le_path_variation (fun i : Fin (L + 1) ↦ f i.castSucc) hab'
      have ha' : a'.castSucc = a := rfl
      have hb' : b'.castSucc = b := rfl
      rw [ha', hb'] at hih
      exact le_trans hih (le_add_of_nonneg_right (abs_nonneg _))
    · rw [hbeq]
      rcases eq_or_lt_of_le (Fin.le_last a) with haeq | halt
      · rw [haeq, sub_self, abs_zero]
        exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _)
      · let a' : Fin (L + 1) := ⟨a.val, halt⟩
        have hih := abs_sub_le_path_variation (fun i : Fin (L + 1) ↦ f i.castSucc) (Fin.le_last a')
        have ha' : a'.castSucc = a := rfl
        rw [ha'] at hih
        change |f (Fin.last L).castSucc - f a| ≤
          ∑ t : Fin L, |f t.castSucc.succ - f t.castSucc.castSucc| at hih
        have htri : |f (Fin.last (L + 1)) - f a| ≤
            |f (Fin.last L).succ - f (Fin.last L).castSucc| +
            |f (Fin.last L).castSucc - f a| := by
          change |f (Fin.last L).succ - f a| ≤ _
          simpa only [sub_add_sub_cancel] using
            abs_add_le (f (Fin.last L).succ - f (Fin.last L).castSucc)
              (f (Fin.last L).castSucc - f a)
        linarith

private theorem periodic_block_kServerOpt_ge {k n L : ℕ} (hk : 1 ≤ k) (hL : 0 < L)
    {v : Fin L → ℝ} (hv01 : ∀ r : Fin L, v r ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hv_sep : ∀ (r₁ r₂ : Fin L), r₁ ≤ r₂ → ((r₂.val - r₁.val : ℕ) : ℝ) * δ ≤ v r₂ - v r₁) :
    ((n / L : ℕ) : ℝ) * (((L : ℝ) - (k : ℝ)) * δ) ≤
      kServerOpt k n (fun i : Fin n ↦ v ⟨i.val % L, Nat.mod_lt _ hL⟩) := by
  classical
  apply le_kServerOpt hk (fun i ↦ hv01 _); intro p hp
  let B := n / L; have hB_le : B * L ≤ n := Nat.div_mul_le_self n L
  have hbL : ∀ b : Fin B, b.val * L + L ≤ n := fun b ↦ by
    have hmul : (b.val + 1) * L ≤ B * L := Nat.mul_le_mul_right L b.isLt
    have hexp : (b.val + 1) * L = b.val * L + L := by ring
    omega
  have hblock : ∀ b : Fin B, ((L : ℝ) - (k : ℝ)) * δ ≤
      ∑ t : Fin L, ∑ j : Fin k,
        |p ⟨b.val * L + t.val + 1, by have := hbL b; have := t.isLt; omega⟩ j -
         p ⟨b.val * L + t.val, by have := hbL b; have := t.isLt; omega⟩ j| := by
    intro b; have hbb := hbL b
    let vis : Fin k → Finset (Fin L) := fun j ↦
      Finset.univ.filter fun r : Fin L ↦ ∃ t : Fin L, p ⟨b.val * L + t.val + 1, by omega⟩ j = v r
    have hcover : (Finset.univ : Finset (Fin L)) ⊆ Finset.univ.biUnion vis := by
      intro r _; rcases hp.2.2 ⟨b.val * L + r.val, by omega⟩ with ⟨j, hj⟩
      have hmod : (b.val * L + r.val) % L = r.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hXidx : v ⟨(b.val * L + r.val) % L, Nat.mod_lt _ hL⟩ = v r := by congr 1; ext; exact hmod
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, r, hj.trans hXidx⟩⟩
    have hsum_card : (L : ℝ) ≤ ∑ j : Fin k, ((vis j).card : ℝ) := by
      exact_mod_cast le_trans (by simp)
        (le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le)
    have hj_bound : ∀ j : Fin k, (((vis j).card : ℝ) - 1) * δ ≤
        ∑ t : Fin L,
          |p ⟨b.val * L + t.val + 1, by omega⟩ j - p ⟨b.val * L + t.val, by omega⟩ j| := by
      intro j; rcases (vis j).eq_empty_or_nonempty with hemp | hne
      · rw [hemp, Finset.card_empty, Nat.cast_zero]
        exact le_trans (by nlinarith) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      · let rmin := (vis j).min' hne; let rmax := (vis j).max' hne
        have hr_le : rmin ≤ rmax := Finset.min'_le _ _ (Finset.max'_mem _ hne)
        have hcard_le : (vis j).card ≤ rmax.val - rmin.val + 1 := by
          have hsub : vis j ⊆ Finset.Icc rmin rmax := fun r hr ↦
            Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hr, Finset.le_max' _ _ hr⟩
          calc (vis j).card ≤ (Finset.Icc rmin rmax).card := Finset.card_le_card hsub
            _ = rmax.val + 1 - rmin.val := Fin.card_Icc rmin rmax
            _ = rmax.val - rmin.val + 1 := by omega
        rcases (Finset.mem_filter.mp (Finset.min'_mem (vis j) hne)).2 with ⟨tmin, htmin⟩
        rcases (Finset.mem_filter.mp (Finset.max'_mem (vis j) hne)).2 with ⟨tmax, htmax⟩
        let path : Fin (L + 1) → ℝ := fun u ↦ p ⟨b.val * L + u.val, by omega⟩ j
        have hpath_var : |v rmax - v rmin| ≤ ∑ t : Fin L, |path t.succ - path t.castSucc| := by
          rw [← htmin, ← htmax]
          rcases le_total tmin.succ tmax.succ with h12 | h21
          · exact abs_sub_le_path_variation path h12
          · rw [abs_sub_comm]; exact abs_sub_le_path_variation path h21
        have hsub_cast : (((vis j).card : ℝ) - 1) ≤ ((rmax.val - rmin.val : ℕ) : ℝ) := by
          have h1 : ((vis j).card : ℝ) ≤ ((rmax.val - rmin.val : ℕ) : ℝ) + 1 := by
            exact_mod_cast hcard_le
          linarith
        exact le_trans (mul_le_mul_of_nonneg_right hsub_cast hδ)
          (le_trans (hv_sep rmin rmax hr_le) (le_trans (le_abs_self _) hpath_var))
    rw [Finset.sum_comm]
    have hsum_j : ∑ j : Fin k, (((vis j).card : ℝ) - 1) * δ =
        ((∑ j : Fin k, ((vis j).card : ℝ)) - (k : ℝ)) * δ := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hδ)
      (hsum_j ▸ Finset.sum_le_sum fun j _ ↦ hj_bound j)
  let emb : Fin B × Fin L → Fin n := fun ⟨b, t⟩ ↦
    ⟨b.val * L + t.val, by have := hbL b; have := t.isLt; omega⟩
  have hemb_inj : Function.Injective emb := by
    rintro ⟨b₁, t₁⟩ ⟨b₂, t₂⟩ h
    have hval : b₁.val * L + t₁.val = b₂.val * L + t₂.val := congrArg Fin.val h
    have hb_eq : b₁.val = b₂.val := by
      have h1 : (b₁.val * L + t₁.val) / L = (b₂.val * L + t₂.val) / L := congrArg (· / L) hval
      rw [Nat.mul_comm b₁.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt t₁.isLt,
        Nat.mul_comm b₂.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt t₂.isLt] at h1
      exact Nat.add_right_cancel h1
    have hmul : b₁.val * L = b₂.val * L := congrArg (· * L) hb_eq
    have ht_eq : t₁.val = t₂.val := by linarith
    exact Prod.ext (Fin.ext hb_eq) (Fin.ext ht_eq)
  let term : Fin B × Fin L → ℝ := fun bt ↦ ∑ j : Fin k, |p (emb bt).succ j - p (emb bt).castSucc j|
  calc ((B : ℝ)) * (((L : ℝ) - (k : ℝ)) * δ)
    _ = ∑ _b : Fin B, (((L : ℝ) - (k : ℝ)) * δ) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ b : Fin B, ∑ t : Fin L, term (b, t) := Finset.sum_le_sum fun b _ ↦ hblock b
    _ = ∑ bt : Fin B × Fin L, term bt := (Fintype.sum_prod_type term).symm
    _ ≤ kServerScheduleCost k n p := by
        dsimp only [kServerScheduleCost, term]
        rw [← Finset.sum_image (f := fun i ↦ ∑ j : Fin k, |p i.succ j - p i.castSucc j|)
          (fun _ _ _ _ h ↦ hemb_inj h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Lower bound matching `n / k` (Observation 3.5): for every `1 ≤ k` and `n : ℕ`, there exists
`X ∈ [0, 1]^n` with `OPT_k(X) ≥ n / (4k)`. -/
theorem exists_kServerOpt_ge_div {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∃ X : Fin n → ℝ,
      (∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) ∧
      (n : ℝ) / (4 * (k : ℝ)) ≤ kServerOpt k n X := by
  rcases n with _ | m
  · refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    simp only [Nat.cast_zero, zero_div]
    exact le_kServerOpt hk (fun i ↦ Fin.elim0 i) fun p _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · have hk2_pos : 0 < 2 * k := by omega
    have hk2_real : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast hk2_pos
    let valOf : Fin (2 * k) → ℝ := fun r ↦ ((r.val + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)
    have hv01 : ∀ r : Fin (2 * k), valOf r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦
      ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        (div_le_one hk2_real).mpr (by exact_mod_cast Nat.succ_le_of_lt r.isLt)⟩
    let Y : Fin m → ℝ := fun i ↦ valOf ⟨i.val % (2 * k), Nat.mod_lt _ hk2_pos⟩
    let X : Fin (m + 1) → ℝ := Fin.cons 1 Y
    have hX01 : ∀ i : Fin (m + 1), X i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i; refine Fin.cases ?_ ?_ i
      · exact ⟨zero_le_one, le_rfl⟩
      · intro j; exact hv01 _
    refine ⟨X, hX01, ?_⟩
    apply le_kServerOpt hk hX01
    intro p hp
    have hstep0 : (1 : ℝ) ≤ ∑ j : Fin k, |p ⟨1, by omega⟩ j - p 0 j| := by
      rcases hp.2.2 0 with ⟨j₀, hj₀⟩
      have hj₀_val : p ⟨1, by omega⟩ j₀ = 1 := by simpa [X] using hj₀
      have hj₀_init : p 0 j₀ = 0 := hp.1 j₀
      calc (1 : ℝ) = |p ⟨1, by omega⟩ j₀ - p 0 j₀| := by rw [hj₀_val, hj₀_init]; norm_num
        _ ≤ ∑ j : Fin k, |p ⟨1, by omega⟩ j - p 0 j| :=
            Finset.single_le_sum (f := fun j : Fin k ↦ |p ⟨1, by omega⟩ j - p 0 j|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀)
    let q : Fin (m + 1) → Fin k → ℝ := fun t j ↦ p t.succ j
    have hq_blocks : ((m / (2 * k) : ℕ) : ℝ) / 2 ≤
        ∑ i : Fin m, ∑ j : Fin k, |q i.succ j - q i.castSucc j| := by
      -- Apply the periodic block lower bound directly on the tail `q` starting from `q 0 = p 1`
      let B := m / (2 * k)
      have hB_le : B * (2 * k) ≤ m := Nat.div_mul_le_self m (2 * k)
      have hbL : ∀ b : Fin B, b.val * (2 * k) + 2 * k ≤ m := fun b ↦ by
        have hmul : (b.val + 1) * (2 * k) ≤ B * (2 * k) := Nat.mul_le_mul_right (2 * k) b.isLt
        have hexp : (b.val + 1) * (2 * k) = b.val * (2 * k) + 2 * k := by ring
        omega
      let δ : ℝ := (1 : ℝ) / ((2 * k : ℕ) : ℝ)
      have hδ : 0 ≤ δ := by positivity
      have hv_sep : ∀ (r₁ r₂ : Fin (2 * k)), r₁ ≤ r₂ →
          ((r₂.val - r₁.val : ℕ) : ℝ) * δ ≤ valOf r₂ - valOf r₁ := fun r₁ r₂ hr ↦ by
        dsimp [valOf, δ]; rw [Nat.cast_sub (Fin.le_iff_val_le_val.mp hr), mul_one_div, ← sub_div]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        push_cast; linarith
      have hblock : ∀ b : Fin B, (((2 * k : ℕ) : ℝ) - (k : ℝ)) * δ ≤
          ∑ t : Fin (2 * k), ∑ j : Fin k,
            |q ⟨b.val * (2 * k) + t.val + 1, by have := hbL b; have := t.isLt; omega⟩ j -
             q ⟨b.val * (2 * k) + t.val, by have := hbL b; have := t.isLt; omega⟩ j| := by
        intro b; have hbb := hbL b
        let vis : Fin k → Finset (Fin (2 * k)) := fun j ↦
          Finset.univ.filter fun r : Fin (2 * k) ↦
            ∃ t : Fin (2 * k), q ⟨b.val * (2 * k) + t.val + 1, by omega⟩ j = valOf r
        have hcover : (Finset.univ : Finset (Fin (2 * k))) ⊆ Finset.univ.biUnion vis := by
          intro r _
          have hidx : b.val * (2 * k) + r.val < m := by have := r.isLt; omega
          rcases hp.2.2 (Fin.succ ⟨b.val * (2 * k) + r.val, hidx⟩) with ⟨j, hj⟩
          have hmod : (b.val * (2 * k) + r.val) % (2 * k) = r.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
          have hXidx : X (Fin.succ ⟨b.val * (2 * k) + r.val, hidx⟩) = valOf r := by
            simp only [X, Fin.cons_succ, Y]; congr 1; ext; exact hmod
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
            Finset.mem_filter.mpr ⟨Finset.mem_univ r, r, by
              have hqeq : q ⟨b.val * (2 * k) + r.val + 1, by omega⟩ j =
                  p (Fin.succ ⟨b.val * (2 * k) + r.val, hidx⟩).succ j := rfl
              exact hqeq.trans (hj.trans hXidx)⟩⟩
        have hsum_card : ((2 * k : ℕ) : ℝ) ≤ ∑ j : Fin k, ((vis j).card : ℝ) := by
          exact_mod_cast le_trans (by simp)
            (le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le)
        have hj_bound : ∀ j : Fin k, (((vis j).card : ℝ) - 1) * δ ≤
            ∑ t : Fin (2 * k),
              |q ⟨b.val * (2 * k) + t.val + 1, by omega⟩ j -
               q ⟨b.val * (2 * k) + t.val, by omega⟩ j| := by
          intro j; rcases (vis j).eq_empty_or_nonempty with hemp | hne
          · rw [hemp, Finset.card_empty, Nat.cast_zero]
            exact le_trans (by nlinarith) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          · let rmin := (vis j).min' hne; let rmax := (vis j).max' hne
            have hr_le : rmin ≤ rmax := Finset.min'_le _ _ (Finset.max'_mem _ hne)
            have hcard_le : (vis j).card ≤ rmax.val - rmin.val + 1 := by
              have hsub : vis j ⊆ Finset.Icc rmin rmax := fun r hr ↦
                Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hr, Finset.le_max' _ _ hr⟩
              calc (vis j).card ≤ (Finset.Icc rmin rmax).card := Finset.card_le_card hsub
                _ = rmax.val + 1 - rmin.val := Fin.card_Icc rmin rmax
                _ = rmax.val - rmin.val + 1 := by omega
            rcases (Finset.mem_filter.mp (Finset.min'_mem (vis j) hne)).2 with ⟨tmin, htmin⟩
            rcases (Finset.mem_filter.mp (Finset.max'_mem (vis j) hne)).2 with ⟨tmax, htmax⟩
            let path : Fin (2 * k + 1) → ℝ := fun u ↦ q ⟨b.val * (2 * k) + u.val, by omega⟩ j
            have hpath_var : |valOf rmax - valOf rmin| ≤
                ∑ t : Fin (2 * k), |path t.succ - path t.castSucc| := by
              rw [← htmin, ← htmax]
              rcases le_total tmin.succ tmax.succ with h12 | h21
              · exact abs_sub_le_path_variation path h12
              · rw [abs_sub_comm]; exact abs_sub_le_path_variation path h21
            have hsub_cast : (((vis j).card : ℝ) - 1) ≤ ((rmax.val - rmin.val : ℕ) : ℝ) := by
              have h1 : ((vis j).card : ℝ) ≤ ((rmax.val - rmin.val : ℕ) : ℝ) + 1 := by
                exact_mod_cast hcard_le
              linarith
            exact le_trans (mul_le_mul_of_nonneg_right hsub_cast hδ)
              (le_trans (hv_sep rmin rmax hr_le) (le_trans (le_abs_self _) hpath_var))
        rw [Finset.sum_comm]
        have hsum_j : ∑ j : Fin k, (((vis j).card : ℝ) - 1) * δ =
            ((∑ j : Fin k, ((vis j).card : ℝ)) - (k : ℝ)) * δ := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hδ)
          (hsum_j ▸ Finset.sum_le_sum fun j _ ↦ hj_bound j)
      let emb : Fin B × Fin (2 * k) → Fin m := fun ⟨b, t⟩ ↦
        ⟨b.val * (2 * k) + t.val, by have := hbL b; have := t.isLt; omega⟩
      have hemb_inj : Function.Injective emb := by
        rintro ⟨b₁, t₁⟩ ⟨b₂, t₂⟩ h
        have hval : b₁.val * (2 * k) + t₁.val = b₂.val * (2 * k) + t₂.val := congrArg Fin.val h
        have hb_eq : b₁.val = b₂.val := by
          have h1 : (b₁.val * (2 * k) + t₁.val) / (2 * k) =
              (b₂.val * (2 * k) + t₂.val) / (2 * k) := congrArg (· / (2 * k)) hval
          rw [Nat.mul_comm b₁.val (2 * k), Nat.mul_add_div hk2_pos, Nat.div_eq_of_lt t₁.isLt,
            Nat.mul_comm b₂.val (2 * k), Nat.mul_add_div hk2_pos, Nat.div_eq_of_lt t₂.isLt] at h1
          exact Nat.add_right_cancel h1
        have hmul : b₁.val * (2 * k) = b₂.val * (2 * k) := congrArg (· * (2 * k)) hb_eq
        exact Prod.ext (Fin.ext hb_eq) (Fin.ext (by linarith))
      have hhalf : (((2 * k : ℕ) : ℝ) - (k : ℝ)) * δ = (1 : ℝ) / 2 := by
        dsimp [δ]; push_cast; field_simp [ne_of_gt hk2_real]; ring
      let term : Fin B × Fin (2 * k) → ℝ := fun bt ↦
        ∑ j : Fin k, |q (emb bt).succ j - q (emb bt).castSucc j|
      calc ((B : ℝ)) / 2
        _ = ((B : ℝ)) * ((((2 * k : ℕ) : ℝ) - (k : ℝ)) * δ) := by rw [hhalf]; ring
        _ = ∑ _b : Fin B, ((((2 * k : ℕ) : ℝ) - (k : ℝ)) * δ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b : Fin B, ∑ t : Fin (2 * k), term (b, t) := Finset.sum_le_sum fun b _ ↦ hblock b
        _ = ∑ bt : Fin B × Fin (2 * k), term bt := (Fintype.sum_prod_type term).symm
        _ ≤ ∑ i : Fin m, ∑ j : Fin k, |q i.succ j - q i.castSucc j| := by
            dsimp only [term]
            rw [← Finset.sum_image (f := fun i : Fin m ↦ ∑ j : Fin k, |q i.succ j - q i.castSucc j|)
              (fun _ _ _ _ h ↦ hemb_inj h)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hsplit_cost : kServerScheduleCost k (m + 1) p =
        (∑ j : Fin k, |p ⟨1, by omega⟩ j - p 0 j|) +
        (∑ i : Fin m, ∑ j : Fin k, |q i.succ j - q i.castSucc j|) := by
      dsimp only [kServerScheduleCost, q]
      rw [Fin.sum_univ_succ]
      rfl
    have hdiv_le : ((m + 1 : ℕ) : ℝ) / (4 * (k : ℝ)) ≤ 1 + ((m / (2 * k) : ℕ) : ℝ) / 2 := by
      have hm_le : m + 1 ≤ (m / (2 * k) + 1) * (2 * k) := by
        have hdm := Nat.div_add_mod m (2 * k)
        have hlt := Nat.mod_lt m hk2_pos
        nlinarith
      have hm_real : ((m + 1 : ℕ) : ℝ) ≤ (((m / (2 * k) : ℕ) : ℝ) + 1) * (2 * (k : ℝ)) := by
        exact_mod_cast hm_le
      have hk4_pos : (0 : ℝ) < 4 * (k : ℝ) := by positivity
      rw [div_le_iff₀ hk4_pos]
      nlinarith
    linarith

private def HasAntiChainEndingAt {n : ℕ} (X : Fin n → ℝ) (i m : ℕ) (v : ℝ) : Prop :=
  ∃ ι : Fin (m + 1) ↪o Fin n,
    (∀ u, (ι u).val < i) ∧ StrictAnti (fun u ↦ X (ι u)) ∧ X (ι ⟨m, Nat.lt_succ_self m⟩) = v

private theorem hasAntiChainEndingAt_extend {n m i : ℕ} (hi : i < n) {X : Fin n → ℝ} {v : ℝ}
    (h : HasAntiChainEndingAt X i m v) (hv : X ⟨i, hi⟩ < v) :
    HasAntiChainEndingAt X (i + 1) (m + 1) (X ⟨i, hi⟩) := by
  rcases h with ⟨ι, hι_lt, hι_anti, hι_end⟩
  let f : Fin (m + 2) → Fin n := fun u ↦ if hu : u.val < m + 1 then ι ⟨u.val, hu⟩ else ⟨i, hi⟩
  have hf_mono : StrictMono f := fun u v huv ↦ by
    dsimp [f]; by_cases hv' : v.val < m + 1
    · have hu' : u.val < m + 1 := by omega
      simp only [hu', hv', ↓reduceDIte]; exact ι.strictMono (Fin.mk_lt_mk.mpr huv)
    · simp only [hv', ↓reduceDIte]; split_ifs with hu'
      · exact Fin.mk_lt_mk.mpr (hι_lt _)
      · have := u.isLt; omega
  have hf_anti : StrictAnti (fun u ↦ X (f u)) := fun u v huv ↦ by
    dsimp [f]; by_cases hv' : v.val < m + 1
    · have hu' : u.val < m + 1 := by omega
      simp only [hu', hv', ↓reduceDIte]; exact hι_anti (Fin.mk_lt_mk.mpr huv)
    · simp only [hv', ↓reduceDIte]; split_ifs with hu'
      · have hle : X (ι ⟨m, Nat.lt_succ_self m⟩) ≤ X (ι ⟨u.val, hu'⟩) :=
          hι_anti.antitone (Fin.mk_le_mk.mpr (by omega))
        linarith
      · have := u.isLt; omega
  refine ⟨OrderEmbedding.ofStrictMono f hf_mono, fun u ↦ ?_, hf_anti, by simp [f]⟩
  dsimp [f]; split_ifs
  · exact Nat.lt_succ_of_lt (hι_lt _)
  · exact Nat.lt_succ_self i

private noncomputable def patiencePick {k : ℕ} (hk : 1 ≤ k) (pos : Fin k → ℝ) (x : ℝ) : Fin k := by
  classical
  let S := Finset.univ.filter fun r : Fin k ↦ pos r ≤ x
  exact if h : S.Nonempty then S.min' h else ⟨0, hk⟩

private noncomputable def patienceState {k n : ℕ} (hk : 1 ≤ k) (X : Fin n → ℝ) : ℕ → Fin k → ℝ
  | 0 => fun _ ↦ 0
  | i + 1 => fun r ↦
      if hi : i < n then
        if r = patiencePick hk (patienceState hk X i) (X ⟨i, hi⟩) then X ⟨i, hi⟩
        else patienceState hk X i r
      else patienceState hk X i r

private theorem patience_step_exists {k n i : ℕ} (hk : 1 ≤ k) (hi : i < n)
    {X : Fin n → ℝ} (hx0 : 0 ≤ X ⟨i, hi⟩) (hkinc : IsKIncreasingSeq k X)
    {pos : Fin k → ℝ} (hchain : ∀ r : Fin k, 0 < pos r → HasAntiChainEndingAt X i r.val (pos r)) :
    ∃ r : Fin k, pos r ≤ X ⟨i, hi⟩ := by
  by_contra hnone; push Not at hnone
  let rlast : Fin k := ⟨k - 1, by omega⟩
  rcases hasAntiChainEndingAt_extend hi (hchain rlast (lt_of_le_of_lt hx0 (hnone rlast)))
    (hnone rlast) with ⟨ι', _, hι'_anti, _⟩
  apply hkinc
  let emb : Fin (k + 1) ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun u : Fin (k + 1) ↦ ι' (u.cast (by omega : k + 1 = k - 1 + 2)))
      (fun u v huv ↦ ι'.strictMono (Fin.mk_lt_mk.mpr huv))
  refine ⟨emb, fun u v ↦ ?_⟩
  have hrev : (revPerm (k + 1)) u < (revPerm (k + 1)) v ↔ v < u := by
    change Fin.revPerm u < Fin.revPerm v ↔ v < u
    simp only [Fin.revPerm_apply, Fin.lt_def, Fin.val_rev]; omega
  constructor
  · intro hlt; rcases lt_trichotomy u v with huv | rfl | hvu
    · exact absurd (hι'_anti (Fin.mk_lt_mk.mpr huv)) (lt_asymm hlt)
    · exact absurd hlt (lt_irrefl _)
    · exact hrev.mpr hvu
  · intro hlt; exact hι'_anti (Fin.mk_lt_mk.mpr (hrev.mp hlt))

/-- **Observation `p:k-server-k-inc` (upper bound)**: Every `k`-increasing request sequence
`X ∈ [0, 1]^n` (`1 ≤ k`) can be served by `k` servers with total cost at most `k`. -/
theorem kServerOpt_le_of_isKIncreasing {k n : ℕ} (hk : 1 ≤ k) {X : Fin n → ℝ}
    (hX : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) (hkinc : IsKIncreasingSeq k X) :
    kServerOpt k n X ≤ (k : ℝ) := by
  classical
  have hinv : ∀ (i : ℕ), i ≤ n →
      (∀ r : Fin k, patienceState hk X i r ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ (a b : Fin k), a < b → 0 < patienceState hk X i b →
        patienceState hk X i b < patienceState hk X i a) ∧
      (∀ r : Fin k, 0 < patienceState hk X i r →
        HasAntiChainEndingAt X i r.val (patienceState hk X i r)) := by
    intro i hin; induction i with
    | zero => refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ _ h ↦ absurd h (lt_irrefl _),
        fun _ h ↦ absurd h (lt_irrefl _)⟩
    | succ i ih =>
      rcases ih (by omega) with ⟨hbounds, hanti_pos, hchain⟩
      have hi : i < n := by omega
      let x := X ⟨i, hi⟩
      have hex := patience_step_exists hk hi (hX ⟨i, hi⟩).1 hkinc hchain
      let r₀ := patiencePick hk (patienceState hk X i) x
      have hr₀_spec : patienceState hk X i r₀ ≤ x ∧
          ∀ (r : Fin k), r < r₀ → x < patienceState hk X i r := by
        let S := Finset.univ.filter fun r : Fin k ↦ patienceState hk X i r ≤ x
        have hSne : S.Nonempty :=
          let ⟨r, hr⟩ := hex; ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
        have hr₀_eq : r₀ = S.min' hSne := dite_eq_left hSne
        refine ⟨hr₀_eq ▸ (Finset.mem_filter.mp (S.min'_mem hSne)).2, fun r hr ↦ ?_⟩
        by_contra hle; push Not at hle
        exact not_le_of_gt (hr₀_eq ▸ hr)
          (S.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hle⟩))
      refine ⟨fun r ↦ ?_, fun a b hab hb ↦ ?_, fun r hr ↦ ?_⟩
      · simp only [patienceState, hi, ↓reduceDIte]; split_ifs
        · exact hX ⟨i, hi⟩
        · exact hbounds r
      · simp only [patienceState, hi, ↓reduceDIte] at hb ⊢
        split_ifs at hb ⊢ with hbr har har
        · rw [hbr, har] at hab; exact absurd hab (lt_irrefl _)
        · rw [hbr] at hab; exact hr₀_spec.2 a hab
        · rw [har] at hab; exact lt_of_lt_of_le (hanti_pos r₀ b hab hb) hr₀_spec.1
        · exact hanti_pos a b hab hb
      · simp only [patienceState, hi, ↓reduceDIte] at hr ⊢
        split_ifs at hr ⊢ with hrr
        · subst hrr; rcases Nat.eq_zero_or_pos r₀.val with hr0 | hrpos
          · have h0 : (patiencePick hk (patienceState hk X i) (X ⟨i, hi⟩)).val = 0 := hr0
            refine ⟨OrderEmbedding.ofStrictMono (fun _ ↦ ⟨i, hi⟩) (fun u v huv ↦ by
              have huv' : u.val < v.val := huv; have hu := u.isLt; have hv := v.isLt; omega),
              fun _ ↦ Nat.lt_succ_self i,
              fun u v huv ↦ by
                have huv' : u.val < v.val := huv; have hu := u.isLt; have hv := v.isLt; omega,
              rfl⟩
          · let rprev : Fin k := ⟨r₀.val - 1, by omega⟩
            have hrprev_lt : rprev < r₀ := Fin.mk_lt_mk.mpr (Nat.sub_lt hrpos Nat.one_pos)
            rcases hasAntiChainEndingAt_extend hi
              (hchain rprev (lt_of_lt_of_le hr (le_of_lt (hr₀_spec.2 rprev hrprev_lt))))
              (hr₀_spec.2 rprev hrprev_lt) with ⟨ι'', hι''_lt, hι''_anti, hι''_end⟩
            refine ⟨OrderEmbedding.ofStrictMono
              (fun u : Fin (r₀.val + 1) ↦ ι'' (u.cast (by omega : r₀.val + 1 = r₀.val - 1 + 2)))
              (fun u v huv ↦ ι''.strictMono (Fin.mk_lt_mk.mpr huv)),
              fun u ↦ hι''_lt _, fun u v huv ↦ hι''_anti (Fin.mk_lt_mk.mpr huv), ?_⟩
            have hidx : (⟨r₀.val, Nat.lt_succ_self _⟩ : Fin (r₀.val + 1)).cast
                (by omega : r₀.val + 1 = r₀.val - 1 + 2) =
                ⟨r₀.val - 1 + 1, Nat.lt_succ_self (r₀.val - 1 + 1)⟩ := by ext; simp; omega
            change X (ι'' ((⟨r₀.val, Nat.lt_succ_self _⟩ : Fin (r₀.val + 1)).cast
              (by omega : r₀.val + 1 = r₀.val - 1 + 2))) = x
            rw [hidx, hι''_end]
        · rcases hchain r hr with ⟨ι', hι'_lt, hι'_anti, hι'_end⟩
          exact ⟨ι', fun u ↦ Nat.lt_succ_of_lt (hι'_lt u), hι'_anti, hι'_end⟩
  have hmono : ∀ (i : ℕ) (hi : i < n) (r : Fin k),
      patienceState hk X i r ≤ patienceState hk X (i + 1) r := fun i hi r ↦ by
    have hex := patience_step_exists hk hi (hX ⟨i, hi⟩).1 hkinc (hinv i (by omega)).2.2
    simp only [patienceState, hi, ↓reduceDIte]; split_ifs with hrr
    · rw [hrr]
      let S := Finset.univ.filter fun r' : Fin k ↦ patienceState hk X i r' ≤ X ⟨i, hi⟩
      have hSne : S.Nonempty :=
        let ⟨r', hr'⟩ := hex; ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ r', hr'⟩⟩
      dsimp [patiencePick]; rw [dite_eq_left hSne]; exact (Finset.mem_filter.mp (S.min'_mem hSne)).2
    · exact le_rfl
  let p : Fin (n + 1) → Fin k → ℝ := fun i ↦ patienceState hk X i.val
  have hp_valid : ValidKServerSchedule k n X p :=
    ⟨fun _ ↦ rfl, fun i r ↦ (hinv i.val (by omega)).1 r, fun i ↦
      ⟨patiencePick hk (patienceState hk X i.val) (X i), by
        change patienceState hk X (i.val + 1) _ = X i
        simp [patienceState, i.isLt]⟩⟩
  refine le_trans (kServerOpt_le hp_valid) ?_
  dsimp only [kServerScheduleCost]; rw [Finset.sum_comm]
  calc ∑ r : Fin k, ∑ i : Fin n, |patienceState hk X (i.val + 1) r - patienceState hk X i.val r|
    _ = ∑ r : Fin k, ∑ i : Fin n, (patienceState hk X (i.val + 1) r - patienceState hk X i.val r) :=
        Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
          abs_of_nonneg (sub_nonneg.mpr (hmono i.val i.isLt r))
    _ = ∑ r : Fin k, (patienceState hk X n r - patienceState hk X 0 r) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [Fin.sum_univ_eq_sum_range (fun m ↦ patienceState hk X (m + 1) r -
            patienceState hk X m r)]
          exact Finset.sum_range_sub (fun m ↦ patienceState hk X m r) n
    _ ≤ ∑ _r : Fin k, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ by
          have hb := (hinv n le_rfl).1 r; have h0 : patienceState hk X 0 r = 0 := rfl
          linarith [hb.1, hb.2]
    _ = (k : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **Observation `p:k-server-k-inc` (lower bound)**: For every `1 ≤ k` and `n : ℕ`, there exists
a `(k + 1)`-increasing input `X ∈ [0, 1]^n` with `OPT_k(X) ≥ ⌊n / (k + 1)⌋ / k`. -/
theorem exists_isKIncreasing_kServerOpt_ge {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∃ X : Fin n → ℝ,
      (∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) ∧
      IsKIncreasingSeq (k + 1) X ∧
      ((n / (k + 1) : ℕ) : ℝ) / (k : ℝ) ≤ kServerOpt k n X := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : 0 < k + 1 := by omega
  let valOf : Fin (k + 1) → ℝ := fun r ↦ (r.val : ℝ) / (k : ℝ)
  let X : Fin n → ℝ := fun i ↦ valOf ⟨i.val % (k + 1), Nat.mod_lt _ hk1_pos⟩
  have hv01 : ∀ r : Fin (k + 1), valOf r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦
    ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hk_pos),
      (div_le_one hk_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ r.isLt)⟩
  have hkinc : IsKIncreasingSeq (k + 1) X := by
    rintro ⟨ι, hι⟩
    have hrem_anti : StrictAnti (fun u : Fin (k + 2) ↦ (ι u).val % (k + 1)) := fun u v huv ↦ by
      have hlt : revPerm (k + 1 + 1) v < revPerm (k + 1 + 1) u ↔ u < v := by
        change Fin.revPerm v < Fin.revPerm u ↔ u < v
        simp only [Fin.revPerm_apply, Fin.lt_def, Fin.val_rev]; omega
      have hXlt : X (ι v) < X (ι u) := (hι v u).mpr (hlt.mpr huv)
      dsimp [X, valOf] at hXlt; rwa [div_lt_div_iff_of_pos_right hk_pos, Nat.cast_lt] at hXlt
    have hstep : ∀ (d : ℕ) (hd : d < k + 2), (ι ⟨d, hd⟩).val % (k + 1) + d ≤ k := by
      intro d; induction d with
      | zero => intro hd; simpa using Nat.le_of_lt_succ (Nat.mod_lt (ι ⟨0, hd⟩).val hk1_pos)
      | succ d ih =>
        intro hd; have ih' := ih (by omega)
        have hlt : (ι ⟨d + 1, hd⟩).val % (k + 1) < (ι ⟨d, by omega⟩).val % (k + 1) :=
          hrem_anti (Fin.mk_lt_mk.mpr (Nat.lt_succ_self d))
        omega
    have hbad := hstep (k + 1) (by omega); omega
  refine ⟨X, fun i ↦ hv01 _, hkinc, ?_⟩
  have hge := periodic_block_kServerOpt_ge (n := n) hk hk1_pos hv01
    (div_nonneg zero_le_one (le_of_lt hk_pos)) (fun r₁ r₂ hr ↦ by
      dsimp [valOf]; rw [Nat.cast_sub (Fin.le_iff_val_le_val.mp hr), mul_one_div, ← sub_div])
  have hone_k : (((k + 1 : ℕ) : ℝ) - (k : ℝ)) * ((1 : ℝ) / (k : ℝ)) = (1 : ℝ) / (k : ℝ) := by
    push_cast; ring
  rw [hone_k, mul_one_div] at hge; exact hge

/-! ### 4. Corollary `p:bal-gridding` and Sequence-to-Point-Set Embedding -/

/-- **Corollary 3 (`p:bal-gridding`)**: For any non-trivial permutation `π` (`2 ≤ k_pat`), any
`π`-avoiding planar point set `P ⊆ [0, 1]^2` in general position, and any `m : ℝ` with
`2 ≤ m ≤ |P| / ⌈5 c_π⌉`, there exists an `r × s` gridding `G` of `[0, 1]^2` satisfying (I)–(III). -/
theorem exists_balanced_gridding_of_avoidsPattern {k_pat : ℕ} (hk : 2 ≤ k_pat)
    (π : Equiv.Perm (Fin k_pat)) {P : Finset Point2} (hP : InGeneralPosition P)
    (hP01 : ∀ p ∈ P, p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1)
    (hav : PointSetAvoidsPattern P π) {m : ℝ} (hm2 : 2 ≤ m)
    (hmn : m ≤ (P.card : ℝ) / (Nat.ceil (5 * π.furediHajnalLimit) : ℝ)) :
    let d := Nat.ceil (5 * π.furediHajnalLimit)
    ∃ (r s : ℕ) (G : UnitSquareGridding r s),
      (m ≤ (r : ℝ) ∧ (r : ℝ) ≤ 3 * m ∧ m ≤ (s : ℝ) ∧ (s : ℝ) ≤ 3 * m) ∧
      (∀ x : Fin r,
        (@Finset.filter (Fin s) (fun y ↦
          ∃ pt ∈ P, G.cols.memCell x (xCoord pt) ∧ G.rows.memCell y (yCoord pt))
          (Classical.decPred _) Finset.univ).card ≤ d) ∧
      (∀ y : Fin s,
        (@Finset.filter (Fin r) (fun x ↦
          ∃ pt ∈ P, G.cols.memCell x (xCoord pt) ∧ G.rows.memCell y (yCoord pt))
          (Classical.decPred _) Finset.univ).card ≤ d) ∧
      (∀ x : Fin r, (40 : ℝ) / m < G.cols.width x →
        (@Finset.filter Point2 (fun pt ↦ G.cols.memCell x (xCoord pt))
          (Classical.decPred _) P).card ≤ d) ∧
      (∀ y : Fin s, (40 : ℝ) / m < G.rows.width y →
        (@Finset.filter Point2 (fun pt ↦ G.rows.memCell y (yCoord pt))
          (Classical.decPred _) P).card ≤ d) := by
  classical
  intro d
  have hfh_ge1 : 1 ≤ π.furediHajnalLimit := π.one_le_furediHajnalLimit hk
  have hd_ge5 : 5 ≤ d := by
    have h5 : (5 : ℝ) ≤ (d : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
    exact_mod_cast h5
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hPne : P.Nonempty := by
    have hcard_pos : (0 : ℝ) < (P.card : ℝ) := by
      have h1 : (d : ℝ) * m ≤ (P.card : ℝ) := (le_div_iff₀' hd_pos).mp hmn
      nlinarith
    exact Finset.card_pos.mp (by exact_mod_cast hcard_pos)
  rcases exists_distanceBalanced_mergeSequence_unitSquare hk π hP hP01 hPne hav with ⟨db, _⟩
  convert db.exists_balanced_gridding hP hd_ge5 hm2 hmn

/-- Planar point set `{ ((i + 1) / (n + 1), X i) | i : Fin n } ⊆ [0, 1]^2` associated to `X`. -/
noncomputable def seqToPointSet {n : ℕ} (X : Fin n → ℝ) : Finset Point2 := by
  classical
  exact Finset.univ.image fun i : Fin n ↦
    mkPoint2 (((i.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) (X i)

theorem seqToPointSet_def {n : ℕ} (X : Fin n → ℝ) :
    seqToPointSet X = Finset.univ.image (fun i : Fin n ↦
      mkPoint2 (((i.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) (X i)) := by
  classical
  rfl

@[simp]
theorem card_seqToPointSet {n : ℕ} (X : Fin n → ℝ) : (seqToPointSet X).card = n := by
  classical
  rw [seqToPointSet, Finset.card_image_of_injective _ (fun i j hij ↦ by
    have hx := congrArg xCoord hij
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    simp only [xCoord_mkPoint2, div_left_inj₀ (ne_of_gt hn_pos), Nat.cast_inj] at hx
    exact Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]

theorem inGeneralPosition_seqToPointSet {n : ℕ} {X : Fin n → ℝ}
    (hX : InGeneralPositionSeq X) : InGeneralPosition (seqToPointSet X) := by
  classical
  intro p hp q hq hpq
  rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
  have hij : i ≠ j := fun h ↦ hpq (by rw [h])
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · simp only [xCoord_mkPoint2, ne_eq, div_left_inj₀ (ne_of_gt hn_pos), Nat.cast_inj]
    intro heq; exact hij (Fin.ext (by omega))
  · simp only [yCoord_mkPoint2, ne_eq]; exact fun h ↦ hij (hX h)

theorem seqToPointSet_in_unitSquare {n : ℕ} {X : Fin n → ℝ}
    (hX : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ p ∈ seqToPointSet X, p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  change xCoord _ ∈ Set.Icc (0 : ℝ) 1 ∧ yCoord _ ∈ Set.Icc (0 : ℝ) 1
  simp only [xCoord_mkPoint2, yCoord_mkPoint2, Set.mem_Icc]
  refine ⟨⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos),
    (div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt i.isLt))⟩, hX i⟩

theorem pointSetAvoidsPattern_seqToPointSet {n k : ℕ} {X : Fin n → ℝ}
    {π : Equiv.Perm (Fin k)} (hav : SeqAvoidsPattern X π) :
    PointSetAvoidsPattern (seqToPointSet X) π := by
  classical
  rintro ⟨f, hfP, hfx, hfy⟩; apply hav
  choose idx hidx using fun r ↦ Finset.mem_image.mp (hfP r)
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hmono : StrictMono idx := fun r₁ r₂ hr ↦ by
    have h1 := hfx r₁ r₂ hr
    rw [← (hidx r₁).2, ← (hidx r₂).2] at h1
    simp only [xCoord_mkPoint2, div_lt_div_iff_of_pos_right hn_pos, Nat.cast_lt] at h1
    exact Fin.mk_lt_mk.mpr (by omega)
  refine ⟨OrderEmbedding.ofStrictMono idx hmono, fun r₁ r₂ ↦ ?_⟩
  have h1 := hfy r₁ r₂; rw [← (hidx r₁).2, ← (hidx r₂).2] at h1
  simpa only [OrderEmbedding.coe_ofStrictMono, yCoord_mkPoint2] using h1

end Papers.arxiv_2310_04236

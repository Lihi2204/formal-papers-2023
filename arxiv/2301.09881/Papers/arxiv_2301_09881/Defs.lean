module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lewis-Pye, Ittai Abraham, "Fever:
   Optimal Responsive View Synchronisation", arXiv:2301.09881, https://arxiv.org/abs/2301.09881.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fever: System Parameters, Execution Trace, and Protocol Semantics

This module defines the mathematical model of the Fever view synchronisation protocol from
Section 2 and Section 3 of Andrew Lewis-Pye and Ittai Abraham,
*Fever: Optimal Responsive View Synchronisation* (`arXiv:2301.09881`).

## Main definitions

* `FeverParams`: System parameters `(n, k, Δ, x)` with resilience `t = ⌊(n - 1) / 3⌋`, view clock
  spacing `Γ = x * Δ`, initial views `k ∣ v`, round-robin leaders `⌊v / k⌋ mod n`, and view clock
  thresholds `c_v = v * Γ`.
* `PartialClockSync`: Condition `(†_{Γ, t})` requiring that for every correct processor `p`, at
  least `t + 1` correct processors have local clock values at least `c(p) - Γ`.
* `RawTrace`: Continuous-time message and certificate receipt trace with exact closed-form local
  clock `clock`, current view `view`, view clock-reach time `reachTime`, first view-entry time
  `firstReachTime` (`t(v)`), and first QC-receipt time `firstQCTime` (`s_j`).
* `FeverExecution`: A `RawTrace` satisfying optimal resilience, partial initial clock
  synchronisation `(†_{Γ, 0})`, Fever's `view` message and VC formation rules, cryptographic
  threshold-signature unforgeability for VCs (`t + 1` signers) and QCs (`n - t` signers), partial
  synchrony after GST with actual delay bound `δ ≤ Δ`, and the underlying protocol's view
  completion guarantee.

## Main results

* `FeverParams.three_mul_t_lt` and `FeverParams.t_maximal`: `t = (n - 1) / 3` is the largest
  integer strictly less than `n / 3`.
* `RawTrace.clock_mono_add`: Local clocks advance at rate at least `1`.
* `RawTrace.view_eq_some_clock_ge` and `RawTrace.view_eq_some_clock_lt_nextInit`: Exact
  correspondence between current view and local clock bounds.
* `RawTrace.clock_ge_iff_reachTime_le`: Exact characterization of clock-reach times.
-/

public section

namespace Papers.arxiv_2301_09881

/-- System parameters for the Fever view synchronisation protocol (Sections 2–3 of
`arXiv:2301.09881`). -/
@[ext]
structure FeverParams where
  /-- Total number of processors `n`. -/
  n : ℕ
  /-- Number of views per leader `k` (`k ≥ 3`). -/
  k : ℕ
  /-- Known upper bound `Δ` on message delay after GST. -/
  Δ : ℝ
  /-- Known underlying-protocol completion multiplier `x` (`x ≥ 2`). -/
  x : ℝ
  /-- There is at least one processor. -/
  hn : 0 < n
  /-- Views are grouped into blocks of size `k ≥ 3`. -/
  hk : 3 ≤ k
  /-- The known delay bound `Δ` is strictly positive. -/
  hΔ : 0 < Δ
  /-- The completion multiplier satisfies `x ≥ 2`, ensuring `Γ = x * Δ ≥ 2 * Δ`. -/
  hx : 2 ≤ x

namespace FeverParams

variable (P : FeverParams)

/-- Resilience bound `t`: the largest integer strictly less than `n / 3`. -/
def t : ℕ := (P.n - 1) / 3

/-- Clock-spacing parameter `Γ := x * Δ` (Section 2, "Sufficient time for view completion"). -/
def Γ : ℝ := P.x * P.Δ

/-- Defining equation for `Γ`. -/
theorem Γ_eq : P.Γ = P.x * P.Δ := by rfl

/-- A view `v` is *initial* if `v mod k = 0`. -/
def IsInitial (v : ℕ) : Prop := v % P.k = 0

instance instDecidablePredIsInitial : DecidablePred P.IsInitial :=
  fun v => inferInstanceAs (Decidable (v % P.k = 0))

/-- The greatest initial view `≤ v`. -/
def initView (v : ℕ) : ℕ := (v / P.k) * P.k

/-- Defining equation for `initView`. -/
theorem initView_eq (v : ℕ) : P.initView v = (v / P.k) * P.k := by rfl

/-- The least initial view strictly greater than `v`. -/
def nextInitView (v : ℕ) : ℕ := (v / P.k + 1) * P.k

/-- Defining equation for `nextInitView`. -/
theorem nextInitView_eq (v : ℕ) : P.nextInitView v = (v / P.k + 1) * P.k := by rfl

/-- The designated leader `lead(v) := p_i` where `i = ⌊v / k⌋ mod n`. -/
def lead (v : ℕ) : Fin P.n := ⟨(v / P.k) % P.n, Nat.mod_lt _ P.hn⟩

/-- Defining equation for `(lead v).val`. -/
theorem lead_val (v : ℕ) : (P.lead v).val = (v / P.k) % P.n := by rfl

/-- Predetermined clock-time `c_v := v * Γ` corresponding to view `v`. -/
def viewClock (v : ℕ) : ℝ := (v : ℝ) * P.Γ

/-- `k > 0` follows from `3 ≤ k`. -/
theorem hk_pos : 0 < P.k := by
  have := P.hk
  omega

/-- Optimal resilience upper bound `3 * t < n`. -/
theorem three_mul_t_lt : 3 * P.t < P.n := by
  unfold t
  have := P.hn
  omega

/-- Optimal resilience maximality bound `n ≤ 3 * (t + 1)`. -/
theorem n_le_three_mul_t_succ : P.n ≤ 3 * (P.t + 1) := by
  unfold t
  have := P.hn
  omega

/-- `t` is the largest integer strictly less than `n / 3`. -/
theorem t_maximal {m : ℕ} (hm : 3 * m < P.n) : m ≤ P.t := by
  unfold t
  omega

/-- `t < n`. -/
theorem t_lt_n : P.t < P.n := by
  have := P.three_mul_t_lt
  omega

/-- `2 * t + 1 ≤ n`. -/
theorem two_mul_t_succ_le_n : 2 * P.t + 1 ≤ P.n := by
  have := P.three_mul_t_lt
  omega

/-- `2 * Δ ≤ Γ`. -/
theorem two_mul_Δ_le_Γ : 2 * P.Δ ≤ P.Γ := by
  unfold Γ
  nlinarith [P.hΔ, P.hx]

/-- `0 < Γ`. -/
theorem hΓ_pos : 0 < P.Γ := by
  have := P.two_mul_Δ_le_Γ
  linarith [P.hΔ]

/-- `Δ < Γ`. -/
theorem Δ_lt_Γ : P.Δ < P.Γ := by
  have := P.two_mul_Δ_le_Γ
  linarith [P.hΔ]

/-- `0` is an initial view. -/
theorem isInitial_zero : P.IsInitial 0 := by
  simp [IsInitial]

/-- `v` is initial iff `k ∣ v`. -/
theorem isInitial_iff_dvd (v : ℕ) : P.IsInitial v ↔ P.k ∣ v :=
  Nat.dvd_iff_mod_eq_zero.symm

/-- Non-initiality of `v + j` for initial `v` and `0 < j < k`. -/
theorem not_isInitial_add {v j : ℕ} (hv : P.IsInitial v) (hj0 : 0 < j) (hjk : j < P.k) :
    ¬ P.IsInitial (v + j) := by
  unfold IsInitial at hv ⊢
  rw [Nat.add_mod, hv, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hjk]
  omega

/-- Adding `k` preserves being initial. -/
theorem isInitial_add_k {v : ℕ} (hv : P.IsInitial v) : P.IsInitial (v + P.k) := by
  unfold IsInitial at hv ⊢
  rw [Nat.add_mod_right, hv]

/-- Subtracting `k` preserves being initial. -/
theorem isInitial_sub_k {v : ℕ} (hv : P.IsInitial v) :
    P.IsInitial (v - P.k) := by
  rw [isInitial_iff_dvd] at hv ⊢
  exact Nat.dvd_sub hv (dvd_refl P.k)

/-- `initView v` is always initial. -/
theorem isInitial_initView (v : ℕ) : P.IsInitial (P.initView v) := by
  simp [IsInitial, initView]

/-- `nextInitView v` is always initial. -/
theorem isInitial_nextInitView (v : ℕ) : P.IsInitial (P.nextInitView v) := by
  simp [IsInitial, nextInitView]

/-- `initView v ≤ v`. -/
theorem initView_le (v : ℕ) : P.initView v ≤ v := by
  unfold initView
  rw [Nat.mul_comm]
  exact Nat.mul_div_le v P.k

/-- `v < nextInitView v`. -/
theorem lt_nextInitView (v : ℕ) : v < P.nextInitView v := by
  unfold nextInitView
  have hk := P.hk_pos
  have hdiv := Nat.div_add_mod v P.k
  have hmod := Nat.mod_lt v hk
  nlinarith

/-- `nextInitView v = initView v + k`. -/
theorem nextInitView_eq_initView_add (v : ℕ) : P.nextInitView v = P.initView v + P.k := by
  unfold nextInitView initView
  ring

/-- If `v` is initial, `initView v = v`. -/
theorem initView_eq_self {v : ℕ} (hv : P.IsInitial v) : P.initView v = v := by
  unfold initView
  have h := Nat.div_add_mod v P.k
  rw [hv, add_zero, Nat.mul_comm] at h
  exact h

/-- If `v` is initial, `nextInitView v = v + k`. -/
theorem nextInitView_eq_add_k {v : ℕ} (hv : P.IsInitial v) : P.nextInitView v = v + P.k := by
  rw [nextInitView_eq_initView_add, initView_eq_self P hv]

/-- For initial `u` and any `w ∈ [u, u + k)`, `nextInitView w = u + k`. -/
theorem nextInitView_of_between {u w : ℕ} (hu : P.IsInitial u) (hwu : u ≤ w)
    (hwk : w < u + P.k) : P.nextInitView w = u + P.k := by
  have hdiv : w / P.k = u / P.k := by
    have hu_eq : u = P.k * (u / P.k) := by
      have h := P.initView_eq_self hu
      rw [P.initView_eq, Nat.mul_comm] at h
      exact h.symm
    have h1 : w = P.k * (u / P.k) + (w - u) := by omega
    rw [h1, Nat.mul_add_div P.hk_pos, Nat.div_eq_of_lt (show w - u < P.k by omega), add_zero]
  rw [P.nextInitView_eq, hdiv, ← P.nextInitView_eq, P.nextInitView_eq_add_k hu]

/-- Any initial view `u ≤ v` satisfies `u ≤ initView v`. -/
theorem le_initView_of_isInitial {u v : ℕ} (hu : P.IsInitial u) (huv : u ≤ v) :
    u ≤ P.initView v := by
  rw [← P.initView_eq_self hu]
  unfold initView
  exact Nat.mul_le_mul_right P.k (Nat.div_le_div_right huv)

/-- Any initial view `u > v` satisfies `nextInitView v ≤ u`. -/
theorem nextInitView_le_of_isInitial {u v : ℕ} (hu : P.IsInitial u) (hvu : v < u) :
    P.nextInitView v ≤ u := by
  rw [← P.initView_eq_self hu]
  unfold nextInitView initView
  apply Nat.mul_le_mul_right P.k
  have hk := P.hk_pos
  have h1 := Nat.div_add_mod v P.k
  have h2 := Nat.div_add_mod u P.k
  rw [hu, add_zero] at h2
  have hmod := Nat.mod_lt v hk
  by_contra hc
  push Not at hc
  have hle : u / P.k ≤ v / P.k := by omega
  have hmul : P.k * (u / P.k) ≤ P.k * (v / P.k) := Nat.mul_le_mul_left P.k hle
  omega

/-- Any initial view `u < v + k` (for initial `v`) satisfies `u ≤ v`. -/
theorem le_of_isInitial_lt_add_k {u v : ℕ} (hv : P.IsInitial v) (hu : P.IsInitial u)
    (hlt : u < v + P.k) : u ≤ v := by
  by_contra h
  push Not at h
  have := P.nextInitView_le_of_isInitial hu h
  rw [P.nextInitView_eq_add_k hv] at this
  omega

/-- All views within the same block `[v, v + k)` share the same leader. -/
theorem lead_add_of_lt {v j : ℕ} (hv : P.IsInitial v) (hj : j < P.k) :
    P.lead (v + j) = P.lead v := by
  ext
  simp only [lead]
  have hdiv : (v + j) / P.k = v / P.k := by
    have h1 := Nat.div_add_mod v P.k
    rw [hv, add_zero] at h1
    have h2 : v + j = P.k * (v / P.k) + j := by omega
    rw [h2, Nat.mul_add_div P.hk_pos, Nat.div_eq_of_lt hj, add_zero]
  rw [hdiv]

/-- `lead (initView v) = lead v`. -/
theorem lead_initView (v : ℕ) : P.lead (P.initView v) = P.lead v := by
  ext
  simp only [lead, initView]
  rw [Nat.mul_div_cancel _ P.hk_pos]

/-- Clock-time of view `0` is `0`. -/
@[simp]
theorem viewClock_zero : P.viewClock 0 = 0 := by
  simp [viewClock]

/-- `viewClock` is non-negative. -/
theorem viewClock_nonneg (v : ℕ) : 0 ≤ P.viewClock v := by
  unfold viewClock
  exact mul_nonneg (Nat.cast_nonneg v) (le_of_lt P.hΓ_pos)

/-- `viewClock (v + 1) = viewClock v + Γ`. -/
theorem viewClock_succ (v : ℕ) : P.viewClock (v + 1) = P.viewClock v + P.Γ := by
  unfold viewClock
  push_cast
  ring

/-- `viewClock (v + m) = viewClock v + m * Γ`. -/
theorem viewClock_add (v m : ℕ) : P.viewClock (v + m) = P.viewClock v + (m : ℝ) * P.Γ := by
  unfold viewClock
  push_cast
  ring

/-- `viewClock` is strictly monotone. -/
theorem viewClock_lt_iff {u v : ℕ} : P.viewClock u < P.viewClock v ↔ u < v := by
  unfold viewClock
  rw [mul_lt_mul_iff_left₀ P.hΓ_pos, Nat.cast_lt]

/-- `viewClock` is monotone. -/
theorem viewClock_le_iff {u v : ℕ} : P.viewClock u ≤ P.viewClock v ↔ u ≤ v := by
  unfold viewClock
  rw [mul_le_mul_iff_left₀ P.hΓ_pos, Nat.cast_le]

/-- `viewClock` is injective. -/
theorem viewClock_injective : Function.Injective P.viewClock := by
  intro u v h
  exact le_antisymm (P.viewClock_le_iff.mp (le_of_eq h)) (P.viewClock_le_iff.mp (le_of_eq h.symm))

end FeverParams

/-- The set of correct processors given the set `B` of Byzantine processors. -/
def correctSet (P : FeverParams) (B : Finset (Fin P.n)) : Finset (Fin P.n) :=
  Finset.univ \ B

/-- Membership characterization for `correctSet`. -/
theorem mem_correctSet_iff {P : FeverParams} {B : Finset (Fin P.n)} {p : Fin P.n} :
    p ∈ correctSet P B ↔ p ∉ B := by
  simp [correctSet]

/-- Every set of at least `t + 1` processors contains a correct processor when `|B| ≤ t`. -/
theorem exists_correct_mem_of_card_ge {P : FeverParams} {B S : Finset (Fin P.n)}
    (hB : B.card ≤ P.t) (hS : P.t + 1 ≤ S.card) : ∃ p ∈ S, p ∉ B := by
  by_contra h
  push Not at h
  have hsub : S ⊆ B := fun p hp => h p hp
  have hcard : S.card ≤ B.card := Finset.card_le_card hsub
  omega

/-- Every quorum of at least `n - t` processors contains at least `t + 1` correct processors
when `|B| ≤ t`. -/
theorem card_correct_quorum_ge {P : FeverParams} {B S : Finset (Fin P.n)}
    (hB : B.card ≤ P.t) (hS : P.n - P.t ≤ S.card) : P.t + 1 ≤ (S \ B).card := by
  have h1 : S.card - B.card ≤ (S \ B).card := Finset.le_card_sdiff B S
  have h2 := P.three_mul_t_lt
  omega

/-- The set of all correct processors has size at least `n - t` (hence at least `t + 1`). -/
theorem card_correctSet_ge {P : FeverParams} {B : Finset (Fin P.n)} (hB : B.card ≤ P.t) :
    P.n - P.t ≤ (correctSet P B).card := by
  unfold correctSet
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  omega

/-- The set of correct processors is nonempty whenever `|B| ≤ t`. -/
theorem correctSet_nonempty {P : FeverParams} {B : Finset (Fin P.n)} (hB : B.card ≤ P.t) :
    (correctSet P B).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have h1 := card_correctSet_ge hB
  rw [h, Finset.card_empty] at h1
  have h2 := P.t_lt_n
  omega

/-- Condition `(†_{Γ, t})` (Section 2 & Lemma 1 of `arXiv:2301.09881`): for every correct
processor `p`, at least `t + 1` correct processors have local clock values at least `clk p - Γ`. -/
def PartialClockSync (P : FeverParams) (B : Finset (Fin P.n)) (Γ : ℝ) (clk : Fin P.n → ℝ) :
    Prop :=
  ∀ p, p ∉ B →
    P.t + 1 ≤ (Finset.univ.filter fun q => q ∉ B ∧ clk p - Γ ≤ clk q).card

/-- Characterization of `PartialClockSync`. -/
theorem partialClockSync_iff {P : FeverParams} {B : Finset (Fin P.n)} {Γ : ℝ} {clk : Fin P.n → ℝ} :
    PartialClockSync P B Γ clk ↔
      ∀ p, p ∉ B →
        P.t + 1 ≤ (Finset.univ.filter fun q => q ∉ B ∧ clk p - Γ ≤ clk q).card :=
  Iff.rfl

/-- Monotonicity of `PartialClockSync` in the spread parameter `Γ`. -/
theorem PartialClockSync.mono {P : FeverParams} {B : Finset (Fin P.n)} {Γ₁ Γ₂ : ℝ}
    {clk : Fin P.n → ℝ} (h : PartialClockSync P B Γ₁ clk) (hΓ : Γ₁ ≤ Γ₂) :
    PartialClockSync P B Γ₂ clk := by
  intro p hp
  refine le_trans (h p hp) (Finset.card_le_card ?_)
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  exact ⟨hq.1, by linarith [hq.2]⟩

/-- A continuous-time raw execution trace of Fever, recording initial clocks, `view` messages,
View Certificates (VCs), and Quorum Certificates (QCs), with a local-finiteness (`nonZeno`)
condition ensuring only finitely many views receive certificates by any finite time. -/
structure RawTrace (P : FeverParams) where
  /-- Set of Byzantine processors (processors corrupted at any point in the execution). -/
  byzantine : Finset (Fin P.n)
  /-- Global Stabilisation Time (GST). -/
  gst : ℝ
  /-- Actual upper bound `δ ≤ Δ` on post-GST message delay. -/
  δ : ℝ
  /-- Local clock value of each processor at global time `0`. -/
  initClock : Fin P.n → ℝ
  /-- Time at which processor `p` sends a `view v` message to `lead(v)`, if ever. -/
  viewMsgSent : Fin P.n → ℕ → Option ℝ
  /-- Time at which `lead(v)` receives a `view v` message from `p`, if ever. -/
  viewMsgRecv : Fin P.n → ℕ → Option ℝ
  /-- Time at which a correct `lead(v)` forms and broadcasts a VC for initial view `v`, if ever. -/
  vcSent : ℕ → Option ℝ
  /-- First time at which processor `p` receives a valid VC for initial view `v`, if ever. -/
  vcRecv : Fin P.n → ℕ → Option ℝ
  /-- Time at which a correct `lead(v)` produces a QC for view `v`, if ever. -/
  qcProd : ℕ → Option ℝ
  /-- First time at which processor `p` receives a valid QC for view `v`, if ever. -/
  qcRecv : Fin P.n → ℕ → Option ℝ
  /-- Non-Zeno property: at any finite time `τ`, only finitely many views have certificates
  received or produced at or before `τ`. -/
  nonZeno : ∀ τ : ℝ, ∃ V : ℕ,
    (∀ p v, V ≤ v → ∀ r, vcRecv p v = some r → τ < r) ∧
    (∀ p v, V ≤ v → ∀ r, qcRecv p v = some r → τ < r) ∧
    (∀ v, V ≤ v → ∀ r, qcProd v = some r → τ < r)

namespace RawTrace

variable {P : FeverParams} (tr : RawTrace P)

/-- Actual number `f` of Byzantine processors in the execution. -/
def actualFaults : ℕ := tr.byzantine.card

/-- Defining equation for `actualFaults`. -/
theorem actualFaults_eq : tr.actualFaults = tr.byzantine.card := by rfl

/-- Whether processor `p` is correct (never corrupted). -/
def IsCorrect (p : Fin P.n) : Prop := p ∉ tr.byzantine

/-- Contribution of a single VC receipt at view `u` to processor `p`'s clock at time `τ`. -/
noncomputable def vcClockTerm (p : Fin P.n) (τ : ℝ) (u : ℕ) : ℝ :=
  match tr.vcRecv p u with
  | some r => if r ≤ τ then P.viewClock u + (τ - r) else tr.initClock p + τ
  | none => tr.initClock p + τ

/-- Contribution of a single QC receipt at view `u` to processor `p`'s clock at time `τ`. -/
noncomputable def qcClockTerm (p : Fin P.n) (τ : ℝ) (u : ℕ) : ℝ :=
  match tr.qcRecv p u with
  | some r => if r ≤ τ then P.viewClock (u + 1) + (τ - r) else tr.initClock p + τ
  | none => tr.initClock p + τ

/-- Maximum clock contribution over all views `< V` (initial ticking, VCs, and QCs). -/
noncomputable def clockUpTo (p : Fin P.n) (τ : ℝ) (V : ℕ) : ℝ :=
  let initVal := tr.initClock p + τ
  let vcMax := (Finset.range V).fold max initVal (tr.vcClockTerm p τ)
  let qcMax := (Finset.range V).fold max initVal (tr.qcClockTerm p τ)
  max vcMax qcMax

private theorem fold_max_ge_init {α : Type*} (s : Finset α) (init : ℝ) (f : α → ℝ) :
    init ≤ s.fold max init f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans ih (le_max_right _ _)

private theorem fold_max_ge_mem {α : Type*} (s : Finset α) (init : ℝ) (f : α → ℝ)
    {a : α} (ha : a ∈ s) : f a ≤ s.fold max init f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd ha (Finset.notMem_empty a)
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private theorem fold_max_le {α : Type*} (s : Finset α) (init b : ℝ) (f : α → ℝ)
    (hi : init ≤ b) (hf : ∀ a ∈ s, f a ≤ b) : s.fold max init f ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hi
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private theorem fold_max_attained {α : Type*} (s : Finset α) (init : ℝ) (f : α → ℝ) :
    s.fold max init f = init ∨ ∃ a ∈ s, s.fold max init f = f a := by
  classical
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases le_total (f a) (s.fold max init f) with hle | hle
    · rw [max_eq_right hle]
      rcases ih with h0 | ⟨b, hb, hfb⟩
      · exact Or.inl h0
      · exact Or.inr ⟨b, Finset.mem_insert_of_mem hb, hfb⟩
    · rw [max_eq_left hle]
      exact Or.inr ⟨a, Finset.mem_insert_self a s, rfl⟩

/-- `clockUpTo` stabilizes once `V` exceeds the non-Zeno cutoff for `τ`. -/
theorem clockUpTo_eq_of_cutoff {p : Fin P.n} {τ : ℝ} {V₁ V₂ : ℕ}
    (hV₁ : (∀ q v, V₁ ≤ v → ∀ r, tr.vcRecv q v = some r → τ < r) ∧
           (∀ q v, V₁ ≤ v → ∀ r, tr.qcRecv q v = some r → τ < r))
    (hV₂ : (∀ q v, V₂ ≤ v → ∀ r, tr.vcRecv q v = some r → τ < r) ∧
           (∀ q v, V₂ ≤ v → ∀ r, tr.qcRecv q v = some r → τ < r)) :
    tr.clockUpTo p τ V₁ = tr.clockUpTo p τ V₂ := by
  have hle : ∀ W₁ W₂,
      ((∀ q v, W₁ ≤ v → ∀ r, tr.vcRecv q v = some r → τ < r) ∧
       (∀ q v, W₁ ≤ v → ∀ r, tr.qcRecv q v = some r → τ < r)) →
      tr.clockUpTo p τ W₂ ≤ tr.clockUpTo p τ W₁ := by
    intro W₁ W₂ hW₁
    unfold clockUpTo
    refine max_le ?_ ?_
    · refine fold_max_le _ _ _ _ (le_trans (fold_max_ge_init _ _ _) (le_max_left _ _)) ?_
      intro u hu
      by_cases hlt : u < W₁
      · exact le_trans (fold_max_ge_mem _ _ _ (Finset.mem_range.mpr hlt)) (le_max_left _ _)
      · have hge : W₁ ≤ u := Nat.le_of_not_lt hlt
        unfold vcClockTerm
        cases hvc : tr.vcRecv p u with
        | none => exact le_trans (fold_max_ge_init _ _ _) (le_max_left _ _)
        | some r =>
          have hr : ¬ (r ≤ τ) := not_le.mpr (hW₁.1 p u hge r hvc)
          simp only [hr, ↓reduceIte]
          exact le_trans (fold_max_ge_init _ _ _) (le_max_left _ _)
    · refine fold_max_le _ _ _ _ (le_trans (fold_max_ge_init _ _ _) (le_max_right _ _)) ?_
      intro u hu
      by_cases hlt : u < W₁
      · exact le_trans (fold_max_ge_mem _ _ _ (Finset.mem_range.mpr hlt)) (le_max_right _ _)
      · have hge : W₁ ≤ u := Nat.le_of_not_lt hlt
        unfold qcClockTerm
        cases hqc : tr.qcRecv p u with
        | none => exact le_trans (fold_max_ge_init _ _ _) (le_max_right _ _)
        | some r =>
          have hr : ¬ (r ≤ τ) := not_le.mpr (hW₁.2 p u hge r hqc)
          simp only [hr, ↓reduceIte]
          exact le_trans (fold_max_ge_init _ _ _) (le_max_right _ _)
  exact le_antisymm (hle V₂ V₁ hV₂) (hle V₁ V₂ hV₁)

/-- Local clock `c(p, τ)` of processor `p` at global time `τ`, advancing at unit speed and
forwarding instantaneously to `c_v` upon receiving a VC for `v` and to `c_{v+1}` upon receiving a
QC for `v`. -/
noncomputable def clock (p : Fin P.n) (τ : ℝ) : ℝ :=
  tr.clockUpTo p τ (tr.nonZeno τ).choose

/-- `clock p τ` equals `clockUpTo p τ V` for any valid non-Zeno cutoff `V` at `τ`. -/
theorem clock_eq_clockUpTo {p : Fin P.n} {τ : ℝ} {V : ℕ}
    (hVvc : ∀ q v, V ≤ v → ∀ r, tr.vcRecv q v = some r → τ < r)
    (hVqc : ∀ q v, V ≤ v → ∀ r, tr.qcRecv q v = some r → τ < r) :
    tr.clock p τ = tr.clockUpTo p τ V := by
  unfold clock
  have hspec := (tr.nonZeno τ).choose_spec
  exact tr.clockUpTo_eq_of_cutoff ⟨hspec.1, hspec.2.1⟩ ⟨hVvc, hVqc⟩

/-- `initClock p + τ ≤ clock p τ`. -/
theorem initClock_add_le_clock (p : Fin P.n) (τ : ℝ) : tr.initClock p + τ ≤ tr.clock p τ := by
  unfold clock clockUpTo
  exact le_trans (fold_max_ge_init _ _ _) (le_max_left _ _)

/-- Receipt of a VC for `u` at `r ≤ τ` ensures `c_u + (τ - r) ≤ clock p τ`. -/
theorem vc_le_clock {p : Fin P.n} {u : ℕ} {r τ : ℝ}
    (hvc : tr.vcRecv p u = some r) (hr : r ≤ τ) :
    P.viewClock u + (τ - r) ≤ tr.clock p τ := by
  have hspec := (tr.nonZeno τ).choose_spec
  have hu : u < (tr.nonZeno τ).choose := by
    by_contra h
    exact absurd (hspec.1 p u (Nat.le_of_not_lt h) r hvc) (not_lt.mpr hr)
  unfold clock clockUpTo
  have hmem := fold_max_ge_mem (Finset.range (tr.nonZeno τ).choose) (tr.initClock p + τ)
    (tr.vcClockTerm p τ) (Finset.mem_range.mpr hu)
  have hterm : tr.vcClockTerm p τ u = P.viewClock u + (τ - r) := by
    simp [vcClockTerm, hvc, hr]
  rw [hterm] at hmem
  exact le_trans hmem (le_max_left _ _)

/-- Receipt of a QC for `u` at `r ≤ τ` ensures `c_{u+1} + (τ - r) ≤ clock p τ`. -/
theorem qc_le_clock {p : Fin P.n} {u : ℕ} {r τ : ℝ}
    (hqc : tr.qcRecv p u = some r) (hr : r ≤ τ) :
    P.viewClock (u + 1) + (τ - r) ≤ tr.clock p τ := by
  have hspec := (tr.nonZeno τ).choose_spec
  have hu : u < (tr.nonZeno τ).choose := by
    by_contra h
    exact absurd (hspec.2.1 p u (Nat.le_of_not_lt h) r hqc) (not_lt.mpr hr)
  unfold clock clockUpTo
  have hmem := fold_max_ge_mem (Finset.range (tr.nonZeno τ).choose) (tr.initClock p + τ)
    (tr.qcClockTerm p τ) (Finset.mem_range.mpr hu)
  have hterm : tr.qcClockTerm p τ u = P.viewClock (u + 1) + (τ - r) := by
    simp [qcClockTerm, hqc, hr]
  rw [hterm] at hmem
  exact le_trans hmem (le_max_right _ _)

/-- Exact attainment lemma: `clock p τ` is attained by either initial ticking, a VC received at
some `r ≤ τ`, or a QC received at some `r ≤ τ`. -/
theorem clock_attained (p : Fin P.n) (τ : ℝ) :
    tr.clock p τ = tr.initClock p + τ ∨
    (∃ u r, tr.vcRecv p u = some r ∧ r ≤ τ ∧ tr.clock p τ = P.viewClock u + (τ - r)) ∨
    (∃ u r, tr.qcRecv p u = some r ∧ r ≤ τ ∧ tr.clock p τ = P.viewClock (u + 1) + (τ - r)) := by
  unfold clock clockUpTo
  set V := (tr.nonZeno τ).choose
  set initVal := tr.initClock p + τ
  set vcM := (Finset.range V).fold max initVal (tr.vcClockTerm p τ)
  set qcM := (Finset.range V).fold max initVal (tr.qcClockTerm p τ)
  rcases le_total vcM qcM with hle | hle
  · rw [max_eq_right hle]
    rcases fold_max_attained (Finset.range V) initVal (tr.qcClockTerm p τ) with h0 | ⟨u, _, hfu⟩
    · exact Or.inl h0
    · unfold qcClockTerm at hfu
      cases hqc : tr.qcRecv p u with
      | none =>
        rw [hqc] at hfu
        exact Or.inl hfu
      | some r =>
        rw [hqc] at hfu
        by_cases hr : r ≤ τ
        · simp only [hr, ↓reduceIte] at hfu
          exact Or.inr (Or.inr ⟨u, r, hqc, hr, hfu⟩)
        · simp only [hr, ↓reduceIte] at hfu
          exact Or.inl hfu
  · rw [max_eq_left hle]
    rcases fold_max_attained (Finset.range V) initVal (tr.vcClockTerm p τ) with h0 | ⟨u, _, hfu⟩
    · exact Or.inl h0
    · unfold vcClockTerm at hfu
      cases hvc : tr.vcRecv p u with
      | none =>
        rw [hvc] at hfu
        exact Or.inl hfu
      | some r =>
        rw [hvc] at hfu
        by_cases hr : r ≤ τ
        · simp only [hr, ↓reduceIte] at hfu
          exact Or.inr (Or.inl ⟨u, r, hvc, hr, hfu⟩)
        · simp only [hr, ↓reduceIte] at hfu
          exact Or.inl hfu

/-- Upper bound characterization for `clock p τ`. -/
theorem clock_le_of_bounds {p : Fin P.n} {τ b : ℝ}
    (hinit : tr.initClock p + τ ≤ b)
    (hvc : ∀ u r, tr.vcRecv p u = some r → r ≤ τ → P.viewClock u + (τ - r) ≤ b)
    (hqc : ∀ u r, tr.qcRecv p u = some r → r ≤ τ → P.viewClock (u + 1) + (τ - r) ≤ b) :
    tr.clock p τ ≤ b := by
  rcases tr.clock_attained p τ with h | ⟨u, r, h1, h2, h3⟩ | ⟨u, r, h1, h2, h3⟩
  · linarith
  · rw [h3]; exact hvc u r h1 h2
  · rw [h3]; exact hqc u r h1 h2

/-- Local clocks advance at rate at least `1`: `clock p τ₁ + (τ₂ - τ₁) ≤ clock p τ₂` whenever
`τ₁ ≤ τ₂`. -/
theorem clock_mono_add (p : Fin P.n) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    tr.clock p τ₁ + (τ₂ - τ₁) ≤ tr.clock p τ₂ := by
  rcases tr.clock_attained p τ₁ with h | ⟨u, r, hvc, hr, h⟩ | ⟨u, r, hqc, hr, h⟩
  · rw [h]
    have := tr.initClock_add_le_clock p τ₂
    linarith
  · rw [h]
    have := tr.vc_le_clock hvc (le_trans hr hτ)
    linarith
  · rw [h]
    have := tr.qc_le_clock hqc (le_trans hr hτ)
    linarith

/-- Local clocks are monotone in time. -/
theorem clock_mono (p : Fin P.n) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    tr.clock p τ₁ ≤ tr.clock p τ₂ := by
  have := tr.clock_mono_add p hτ
  linarith

/-- Maximum view entered via QCs or initial clock thresholds up to bound `V`. -/
noncomputable def viewUpTo (p : Fin P.n) (τ : ℝ) (V : ℕ) : ℕ :=
  let initM := (Finset.range V).fold max 0 fun u =>
    if P.IsInitial u ∧ P.viewClock u ≤ tr.clock p τ then u else 0
  let qcM := (Finset.range V).fold max 0 fun u =>
    match tr.qcRecv p u with
    | some r => if r ≤ τ then u + 1 else 0
    | none => 0
  max initM qcM

private theorem nat_fold_max_le {α : Type*} (s : Finset α) (init b : ℕ) (f : α → ℕ)
    (hi : init ≤ b) (hf : ∀ a ∈ s, f a ≤ b) : s.fold max init f ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hi
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private theorem nat_fold_max_ge_mem {α : Type*} (s : Finset α) (init : ℕ) (f : α → ℕ)
    {a : α} (ha : a ∈ s) : f a ≤ s.fold max init f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd ha (Finset.notMem_empty a)
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private theorem nat_fold_max_attained {α : Type*} (s : Finset α) (init : ℕ) (f : α → ℕ) :
    s.fold max init f = init ∨ ∃ a ∈ s, s.fold max init f = f a := by
  classical
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases le_total (f a) (s.fold max init f) with hle | hle
    · rw [max_eq_right hle]
      rcases ih with h0 | ⟨b, hb, hfb⟩
      · exact Or.inl h0
      · exact Or.inr ⟨b, Finset.mem_insert_of_mem hb, hfb⟩
    · rw [max_eq_left hle]
      exact Or.inr ⟨a, Finset.mem_insert_self a s, rfl⟩

/-- An explicit finite upper bound on all views whose clock threshold is `≤ clock p τ` or whose QC
was received at `≤ τ`. -/
noncomputable def viewCutoff (p : Fin P.n) (τ : ℝ) : ℕ :=
  max (tr.nonZeno τ).choose (Nat.floor (max 0 (tr.clock p τ) / P.Γ) + 1)

/-- Current view of processor `p` at global time `τ`: `none` if `clock p τ < 0` (processor has
not yet started view `0`), and `some v` otherwise. -/
noncomputable def view (p : Fin P.n) (τ : ℝ) : Option ℕ :=
  if 0 ≤ tr.clock p τ then some (tr.viewUpTo p τ (tr.viewCutoff p τ)) else none

private theorem viewClock_gt_of_ge_cutoff (p : Fin P.n) (τ : ℝ) {u : ℕ}
    (hu : tr.viewCutoff p τ ≤ u) : tr.clock p τ < P.viewClock u := by
  have h1 : Nat.floor (max 0 (tr.clock p τ) / P.Γ) + 1 ≤ u :=
    le_trans (le_max_right _ _) hu
  have h2 : max 0 (tr.clock p τ) / P.Γ < (u : ℝ) := by
    have hf := Nat.lt_floor_add_one (max 0 (tr.clock p τ) / P.Γ)
    have hcast : ((Nat.floor (max 0 (tr.clock p τ) / P.Γ) + 1 : ℕ) : ℝ) ≤ (u : ℝ) := by
      exact_mod_cast h1
    push_cast at hcast
    linarith
  have h3 : max 0 (tr.clock p τ) < (u : ℝ) * P.Γ := (div_lt_iff₀ P.hΓ_pos).mp h2
  exact lt_of_le_of_lt (le_max_right _ _) h3

/-- If `v` is initial and `c_v ≤ clock p τ`, then `view p τ = some w` with `v ≤ w`. -/
theorem le_view_of_isInitial_clock_le {p : Fin P.n} {τ : ℝ} {v : ℕ}
    (hv : P.IsInitial v) (hc : P.viewClock v ≤ tr.clock p τ) :
    ∃ w, tr.view p τ = some w ∧ v ≤ w := by
  have h0 : 0 ≤ tr.clock p τ := le_trans (P.viewClock_nonneg v) hc
  refine ⟨tr.viewUpTo p τ (tr.viewCutoff p τ), by simp [view, h0], ?_⟩
  have hlt : v < tr.viewCutoff p τ := by
    by_contra h
    exact absurd (tr.viewClock_gt_of_ge_cutoff p τ (Nat.le_of_not_lt h)) (not_lt.mpr hc)
  unfold viewUpTo
  have hmem := nat_fold_max_ge_mem (Finset.range (tr.viewCutoff p τ)) 0
    (fun u => if P.IsInitial u ∧ P.viewClock u ≤ tr.clock p τ then u else 0)
    (Finset.mem_range.mpr hlt)
  simp only [hv, hc, and_self, ↓reduceIte] at hmem
  exact le_trans hmem (le_max_left _ _)

/-- If `p` receives a QC for `u` at `r ≤ τ`, then `view p τ = some w` with `u + 1 ≤ w`. -/
theorem le_view_of_qcRecv {p : Fin P.n} {u : ℕ} {r τ : ℝ}
    (hqc : tr.qcRecv p u = some r) (hr : r ≤ τ) :
    ∃ w, tr.view p τ = some w ∧ u + 1 ≤ w := by
  have hc : P.viewClock (u + 1) ≤ tr.clock p τ := by
    have := tr.qc_le_clock hqc hr
    linarith
  have h0 : 0 ≤ tr.clock p τ := le_trans (P.viewClock_nonneg (u + 1)) hc
  refine ⟨tr.viewUpTo p τ (tr.viewCutoff p τ), by simp [view, h0], ?_⟩
  have hspec := (tr.nonZeno τ).choose_spec
  have hlt : u < tr.viewCutoff p τ := by
    have hu : u < (tr.nonZeno τ).choose := by
      by_contra h
      exact absurd (hspec.2.1 p u (Nat.le_of_not_lt h) r hqc) (not_lt.mpr hr)
    exact lt_of_lt_of_le hu (le_max_left _ _)
  unfold viewUpTo
  have hmem := nat_fold_max_ge_mem (Finset.range (tr.viewCutoff p τ)) 0
    (fun v => match tr.qcRecv p v with
      | some r' => if r' ≤ τ then v + 1 else 0
      | none => 0)
    (Finset.mem_range.mpr hlt)
  simp only [hqc, hr, ↓reduceIte] at hmem
  exact le_trans hmem (le_max_right _ _)

/-- Exact attainment lemma for `view p τ = some v`: either `v` is initial with `c_v ≤ clock p τ`,
or `v = u + 1` for some QC received at `r ≤ τ`. -/
theorem view_eq_some_cases {p : Fin P.n} {τ : ℝ} {v : ℕ} (hv : tr.view p τ = some v) :
    (P.IsInitial v ∧ P.viewClock v ≤ tr.clock p τ) ∨
    (∃ u r, v = u + 1 ∧ tr.qcRecv p u = some r ∧ r ≤ τ) := by
  unfold view at hv
  split_ifs at hv with h0
  · injection hv with hveq
    rw [← hveq]
    unfold viewUpTo
    set V := tr.viewCutoff p τ
    let f₁ : ℕ → ℕ := fun u => if P.IsInitial u ∧ P.viewClock u ≤ tr.clock p τ then u else 0
    let f₂ : ℕ → ℕ := fun u => match tr.qcRecv p u with
      | some r => if r ≤ τ then u + 1 else 0
      | none => 0
    change (P.IsInitial (max ((Finset.range V).fold max 0 f₁) ((Finset.range V).fold max 0 f₂)) ∧
        P.viewClock (max ((Finset.range V).fold max 0 f₁) ((Finset.range V).fold max 0 f₂)) ≤
          tr.clock p τ) ∨
      ∃ u r, max ((Finset.range V).fold max 0 f₁) ((Finset.range V).fold max 0 f₂) = u + 1 ∧
        tr.qcRecv p u = some r ∧ r ≤ τ
    rcases le_total ((Finset.range V).fold max 0 f₁) ((Finset.range V).fold max 0 f₂) with
        hle | hle
    · rw [max_eq_right hle]
      rcases nat_fold_max_attained (Finset.range V) 0 f₂ with hzero | ⟨u, _, hfu⟩
      · rw [hzero]
        exact Or.inl ⟨P.isInitial_zero, by simpa using h0⟩
      · rw [hfu]
        dsimp only [f₂]
        cases hqc : tr.qcRecv p u with
        | none => exact Or.inl ⟨P.isInitial_zero, by simpa using h0⟩
        | some r =>
          by_cases hr : r ≤ τ
          · simp only [hr, ↓reduceIte]
            exact Or.inr ⟨u, r, rfl, hqc, hr⟩
          · simp only [hr, ↓reduceIte]
            exact Or.inl ⟨P.isInitial_zero, by simpa using h0⟩
    · rw [max_eq_left hle]
      rcases nat_fold_max_attained (Finset.range V) 0 f₁ with hzero | ⟨u, _, hfu⟩
      · rw [hzero]
        exact Or.inl ⟨P.isInitial_zero, by simpa using h0⟩
      · rw [hfu]
        dsimp only [f₁]
        split_ifs with hcond
        · exact Or.inl hcond
        · exact Or.inl ⟨P.isInitial_zero, by simpa using h0⟩

/-- Upper bound criterion for `view p τ`. -/
theorem view_le_of_bounds {p : Fin P.n} {τ : ℝ} {v b : ℕ} (hv : tr.view p τ = some v)
    (hinit : ∀ u, P.IsInitial u → P.viewClock u ≤ tr.clock p τ → u ≤ b)
    (hqc : ∀ u r, tr.qcRecv p u = some r → r ≤ τ → u + 1 ≤ b) :
    v ≤ b := by
  rcases tr.view_eq_some_cases hv with ⟨hi, hc⟩ | ⟨u, r, rfl, hq, hr⟩
  · exact hinit v hi hc
  · exact hqc u r hq hr

/-- Golden lower invariant: if processor `p` is in view `v` at time `τ`, then
`c_v ≤ clock p τ`. -/
theorem view_eq_some_clock_ge {p : Fin P.n} {τ : ℝ} {v : ℕ} (hv : tr.view p τ = some v) :
    P.viewClock v ≤ tr.clock p τ := by
  rcases tr.view_eq_some_cases hv with ⟨_, hc⟩ | ⟨u, r, rfl, hqc, hr⟩
  · exact hc
  · have := tr.qc_le_clock hqc hr
    linarith

/-- Golden upper invariant: if processor `p` is in view `v` at time `τ`, then
`clock p τ < c_{nextInitView v}`. -/
theorem view_eq_some_clock_lt_nextInit {p : Fin P.n} {τ : ℝ} {v : ℕ} (hv : tr.view p τ = some v) :
    tr.clock p τ < P.viewClock (P.nextInitView v) := by
  by_contra h
  push Not at h
  obtain ⟨w, hw, hle⟩ := tr.le_view_of_isInitial_clock_le (P.isInitial_nextInitView v) h
  rw [hv] at hw
  injection hw with hvw
  have := P.lt_nextInitView v
  omega

/-- For any initial view `v`, `clock p τ ≥ c_v` iff `view p τ = some w` with `v ≤ w`. -/
theorem view_ge_init_iff {p : Fin P.n} {τ : ℝ} {v : ℕ} (hv : P.IsInitial v) :
    (∃ w, tr.view p τ = some w ∧ v ≤ w) ↔ P.viewClock v ≤ tr.clock p τ := by
  constructor
  · rintro ⟨w, hw, hvw⟩
    exact le_trans (P.viewClock_le_iff.mpr hvw) (tr.view_eq_some_clock_ge hw)
  · exact tr.le_view_of_isInitial_clock_le hv

/-- Condition (1) of the view synchronisation task (Section 2, line 301): if processor `p` is in
view `v` at time `τ₁` and in view `v'` at time `τ₂ ≥ τ₁`, then `v ≤ v'`. -/
theorem view_mono {p : Fin P.n} {τ₁ τ₂ : ℝ} {v v' : ℕ} (hτ : τ₁ ≤ τ₂)
    (hv₁ : tr.view p τ₁ = some v) (hv₂ : tr.view p τ₂ = some v') : v ≤ v' := by
  rcases tr.view_eq_some_cases hv₁ with ⟨hi, hc⟩ | ⟨u, r, rfl, hqc, hr⟩
  · obtain ⟨w, hw, hvw⟩ := tr.le_view_of_isInitial_clock_le hi
      (le_trans hc (tr.clock_mono p hτ))
    rw [hv₂] at hw
    injection hw with hweq
    omega
  · obtain ⟨w, hw, hvw⟩ := tr.le_view_of_qcRecv hqc (le_trans hr hτ)
    rw [hv₂] at hw
    injection hw with hweq
    omega

/-- Once `view p τ₁ = some v`, at every later time `τ₂ ≥ τ₁`, `view p τ₂ = some v'` for some
`v' ≥ v`. -/
theorem view_isSome_of_le {p : Fin P.n} {τ₁ τ₂ : ℝ} {v : ℕ} (hτ : τ₁ ≤ τ₂)
    (hv₁ : tr.view p τ₁ = some v) : ∃ v', tr.view p τ₂ = some v' ∧ v ≤ v' := by
  have hc : 0 ≤ tr.clock p τ₂ :=
    le_trans (le_trans (P.viewClock_nonneg v) (tr.view_eq_some_clock_ge hv₁)) (tr.clock_mono p hτ)
  refine ⟨tr.viewUpTo p τ₂ (tr.viewCutoff p τ₂), by simp [view, hc], ?_⟩
  exact tr.view_mono hτ hv₁ (by simp [view, hc])

/-- Clock-reach time of processor `p` for view `v` up to cutoff `V`: the exact earliest time
`τ ≥ 0` at which `clock p τ ≥ c_v`. -/
noncomputable def reachTimeUpTo (p : Fin P.n) (v V : ℕ) : ℝ :=
  let base := max 0 (P.viewClock v - tr.initClock p)
  let vcMin := (Finset.range V).fold min base fun u =>
    match tr.vcRecv p u with
    | some r => max 0 (max r (r + (P.viewClock v - P.viewClock u)))
    | none => base
  let qcMin := (Finset.range V).fold min base fun u =>
    match tr.qcRecv p u with
    | some r => max 0 (max r (r + (P.viewClock v - P.viewClock (u + 1))))
    | none => base
  min vcMin qcMin

private theorem fold_min_le_init {α : Type*} (s : Finset α) (init : ℝ) (f : α → ℝ) :
    s.fold min init f ≤ init := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans (min_le_right _ _) ih

private theorem fold_min_le_mem {α : Type*} (s : Finset α) (init : ℝ) (f : α → ℝ)
    {a : α} (ha : a ∈ s) : s.fold min init f ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd ha (Finset.notMem_empty a)
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih hmem)

private theorem le_fold_min {α : Type*} (s : Finset α) (init b : ℝ) (f : α → ℝ)
    (hi : b ≤ init) (hf : ∀ a ∈ s, b ≤ f a) : b ≤ s.fold min init f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hi
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_min (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private theorem fold_min_attained {α : Type*} (s : Finset α) (init : ℝ) (f : α → ℝ) :
    s.fold min init f = init ∨ ∃ a ∈ s, s.fold min init f = f a := by
  classical
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases le_total (f a) (s.fold min init f) with hle | hle
    · rw [min_eq_left hle]
      exact Or.inr ⟨a, Finset.mem_insert_self a s, rfl⟩
    · rw [min_eq_right hle]
      rcases ih with h0 | ⟨b, hb, hfb⟩
      · exact Or.inl h0
      · exact Or.inr ⟨b, Finset.mem_insert_of_mem hb, hfb⟩

/-- Exact earliest time `τ ≥ 0` at which processor `p`'s clock reaches `c_v`. -/
noncomputable def reachTime (p : Fin P.n) (v : ℕ) : ℝ :=
  tr.reachTimeUpTo p v (tr.nonZeno (max 0 (P.viewClock v - tr.initClock p))).choose

/-- `0 ≤ reachTime p v`. -/
theorem reachTime_nonneg (p : Fin P.n) (v : ℕ) : 0 ≤ tr.reachTime p v := by
  unfold reachTime reachTimeUpTo
  refine le_min ?_ ?_
  · refine le_fold_min _ _ _ _ (le_max_left _ _) ?_
    intro u _
    cases tr.vcRecv p u with
    | none => exact le_max_left _ _
    | some r => exact le_max_left _ _
  · refine le_fold_min _ _ _ _ (le_max_left _ _) ?_
    intro u _
    cases tr.qcRecv p u with
    | none => exact le_max_left _ _
    | some r => exact le_max_left _ _

/-- `reachTime p v ≤ max 0 (c_v - initClock p)`. -/
theorem reachTime_le_base (p : Fin P.n) (v : ℕ) :
    tr.reachTime p v ≤ max 0 (P.viewClock v - tr.initClock p) := by
  unfold reachTime reachTimeUpTo
  exact le_trans (min_le_left _ _) (fold_min_le_init _ _ _)

/-- Exact characterization: for `τ ≥ 0`, `c_v ≤ clock p τ` iff `reachTime p v ≤ τ`. -/
theorem clock_ge_iff_reachTime_le {p : Fin P.n} {v : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    P.viewClock v ≤ tr.clock p τ ↔ tr.reachTime p v ≤ τ := by
  set base := max 0 (P.viewClock v - tr.initClock p)
  set V := (tr.nonZeno base).choose
  have hspec := (tr.nonZeno base).choose_spec
  constructor
  · intro hc
    by_cases hbase : base ≤ τ
    · exact le_trans (tr.reachTime_le_base p v) hbase
    · push Not at hbase
      rcases tr.clock_attained p τ with h | ⟨u, r, hvc, hr, h⟩ | ⟨u, r, hqc, hr, h⟩
      · have : P.viewClock v - tr.initClock p ≤ τ := by linarith
        have : base ≤ τ := max_le hτ this
        linarith
      · have hr_lt : r < base := lt_of_le_of_lt hr hbase
        have hu : u < V := by
          by_contra hge
          exact absurd (hspec.1 p u (Nat.le_of_not_lt hge) r hvc) (not_lt.mpr (le_of_lt hr_lt))
        have hmem := fold_min_le_mem (Finset.range V) base
          (fun u' => match tr.vcRecv p u' with
            | some r' => max 0 (max r' (r' + (P.viewClock v - P.viewClock u')))
            | none => base)
          (Finset.mem_range.mpr hu)
        simp only [hvc] at hmem
        have hle_τ : max 0 (max r (r + (P.viewClock v - P.viewClock u))) ≤ τ :=
          max_le hτ (max_le hr (by linarith))
        exact le_trans (le_trans (min_le_left _ _) hmem) hle_τ
      · have hr_lt : r < base := lt_of_le_of_lt hr hbase
        have hu : u < V := by
          by_contra hge
          exact absurd (hspec.2.1 p u (Nat.le_of_not_lt hge) r hqc) (not_lt.mpr (le_of_lt hr_lt))
        have hmem := fold_min_le_mem (Finset.range V) base
          (fun u' => match tr.qcRecv p u' with
            | some r' => max 0 (max r' (r' + (P.viewClock v - P.viewClock (u' + 1))))
            | none => base)
          (Finset.mem_range.mpr hu)
        simp only [hqc] at hmem
        have hle_τ : max 0 (max r (r + (P.viewClock v - P.viewClock (u + 1)))) ≤ τ :=
          max_le hτ (max_le hr (by linarith))
        exact le_trans (le_trans (min_le_right _ _) hmem) hle_τ
  · intro hle
    have hcases :
        tr.reachTime p v = base ∨
        (∃ u r, tr.vcRecv p u = some r ∧
          tr.reachTime p v = max 0 (max r (r + (P.viewClock v - P.viewClock u)))) ∨
        (∃ u r, tr.qcRecv p u = some r ∧
          tr.reachTime p v = max 0 (max r (r + (P.viewClock v - P.viewClock (u + 1))))) := by
      unfold reachTime reachTimeUpTo
      set f₁ : ℕ → ℝ := fun u => match tr.vcRecv p u with
        | some r => max 0 (max r (r + (P.viewClock v - P.viewClock u)))
        | none => base
      set f₂ : ℕ → ℝ := fun u => match tr.qcRecv p u with
        | some r => max 0 (max r (r + (P.viewClock v - P.viewClock (u + 1))))
        | none => base
      set m₁ := (Finset.range V).fold min base f₁
      set m₂ := (Finset.range V).fold min base f₂
      rcases le_total m₁ m₂ with h12 | h12
      · rw [min_eq_left h12]
        rcases fold_min_attained (Finset.range V) base f₁ with h0 | ⟨u, _, hfu⟩
        · exact Or.inl h0
        · simp only [f₁] at hfu
          cases hvc : tr.vcRecv p u with
          | none => rw [hvc] at hfu; exact Or.inl hfu
          | some r => rw [hvc] at hfu; exact Or.inr (Or.inl ⟨u, r, hvc, hfu⟩)
      · rw [min_eq_right h12]
        rcases fold_min_attained (Finset.range V) base f₂ with h0 | ⟨u, _, hfu⟩
        · exact Or.inl h0
        · simp only [f₂] at hfu
          cases hqc : tr.qcRecv p u with
          | none => rw [hqc] at hfu; exact Or.inl hfu
          | some r => rw [hqc] at hfu; exact Or.inr (Or.inr ⟨u, r, hqc, hfu⟩)
    rcases hcases with h | ⟨u, r, hvc, h⟩ | ⟨u, r, hqc, h⟩
    · have : P.viewClock v - tr.initClock p ≤ τ := le_trans (le_max_right _ _) (h ▸ hle)
      have := tr.initClock_add_le_clock p τ
      linarith
    · have hr : r ≤ τ :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (h ▸ hle)
      have hdiff : r + (P.viewClock v - P.viewClock u) ≤ τ :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (h ▸ hle)
      have := tr.vc_le_clock hvc hr
      linarith
    · have hr : r ≤ τ :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (h ▸ hle)
      have hdiff : r + (P.viewClock v - P.viewClock (u + 1)) ≤ τ :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (h ▸ hle)
      have := tr.qc_le_clock hqc hr
      linarith

/-- At `reachTime p v`, processor `p`'s clock is at least `c_v`. -/
theorem viewClock_le_clock_reachTime (p : Fin P.n) (v : ℕ) :
    P.viewClock v ≤ tr.clock p (tr.reachTime p v) :=
  (tr.clock_ge_iff_reachTime_le (tr.reachTime_nonneg p v)).mpr (le_refl _)

/-- Strictly before `reachTime p v`, processor `p`'s clock is strictly below `c_v`. -/
theorem clock_lt_viewClock_of_lt_reachTime {p : Fin P.n} {v : ℕ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hlt : τ < tr.reachTime p v) : tr.clock p τ < P.viewClock v := by
  by_contra h
  push Not at h
  exact absurd ((tr.clock_ge_iff_reachTime_le hτ).mp h) (not_le.mpr hlt)

/-- `reachTime p v` is monotone in `v`. -/
theorem reachTime_mono (p : Fin P.n) {u v : ℕ} (huv : u ≤ v) :
    tr.reachTime p u ≤ tr.reachTime p v := by
  rw [← tr.clock_ge_iff_reachTime_le (tr.reachTime_nonneg p v)]
  exact le_trans (P.viewClock_le_iff.mpr huv) (tr.viewClock_le_clock_reachTime p v)

/-- `reachTime p v ≤ τ` if `clock p τ ≥ c_v` and `0 ≤ τ`. -/
theorem reachTime_le_of_clock_ge {p : Fin P.n} {v : ℕ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hc : P.viewClock v ≤ tr.clock p τ) : tr.reachTime p v ≤ τ :=
  (tr.clock_ge_iff_reachTime_le hτ).mp hc

/-- First time `t(v)` at which any correct processor reaches clock `c_v` (for initial views `v`,
Lemma 2 proves this equals Definition 1 of `arXiv:2301.09881`, the first time any correct
processor enters view `v`). -/
noncomputable def firstReachTime (hB : tr.byzantine.card ≤ P.t) (v : ℕ) : ℝ :=
  (correctSet P tr.byzantine).inf' (correctSet_nonempty hB) (fun p => tr.reachTime p v)

/-- `0 ≤ firstReachTime hB v`. -/
theorem firstReachTime_nonneg (hB : tr.byzantine.card ≤ P.t) (v : ℕ) :
    0 ≤ tr.firstReachTime hB v := by
  unfold firstReachTime
  rw [Finset.le_inf'_iff]
  intro p _
  exact tr.reachTime_nonneg p v

/-- `firstReachTime hB v ≤ reachTime p v` for every correct processor `p`. -/
theorem firstReachTime_le (hB : tr.byzantine.card ≤ P.t) {p : Fin P.n} (hp : p ∉ tr.byzantine)
    (v : ℕ) : tr.firstReachTime hB v ≤ tr.reachTime p v := by
  unfold firstReachTime
  exact Finset.inf'_le _ (by simp [correctSet, hp])

/-- `firstReachTime hB v` is attained by some correct processor `p`. -/
theorem exists_correct_reachTime_eq (hB : tr.byzantine.card ≤ P.t) (v : ℕ) :
    ∃ p, p ∉ tr.byzantine ∧ tr.reachTime p v = tr.firstReachTime hB v := by
  obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_inf' (correctSet_nonempty hB)
    (fun p => tr.reachTime p v)
  simp only [correctSet, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
  exact ⟨p, hp, heq.symm⟩

/-- The finite set of correct processors that ever receive a QC for view `u`. -/
noncomputable def qcCorrectReceivers (u : ℕ) : Finset (Fin P.n) :=
  (correctSet P tr.byzantine).filter fun p => (tr.qcRecv p u).isSome

/-- Whether any correct processor ever receives a QC for view `u` (`s_j ↓` in Lemma 3). -/
def HasCorrectQC (u : ℕ) : Prop :=
  ∃ p, p ∉ tr.byzantine ∧ (tr.qcRecv p u).isSome

/-- Constructing `HasCorrectQC` from a specific correct processor's QC receipt. -/
theorem hasCorrectQC_of_qcRecv {u : ℕ} {p : Fin P.n} {r : ℝ}
    (hp : p ∉ tr.byzantine) (hqc : tr.qcRecv p u = some r) : tr.HasCorrectQC u :=
  ⟨p, hp, by simp [hqc]⟩

/-- First time `s_j` at which any correct processor sees a QC for view `u`, given `HasCorrectQC u`.
-/
noncomputable def firstQCTime {u : ℕ} (hu : tr.HasCorrectQC u) : ℝ :=
  have hne : (tr.qcCorrectReceivers u).Nonempty := by
    rcases hu with ⟨p, hp, hs⟩
    exact ⟨p, by simp [qcCorrectReceivers, correctSet, hp, hs]⟩
  (tr.qcCorrectReceivers u).inf' hne fun p => (tr.qcRecv p u).getD 0

/-- Congruence for `firstQCTime` across equal view indices. -/
theorem firstQCTime_congr {u₁ u₂ : ℕ} (h : u₁ = u₂)
    (h₁ : tr.HasCorrectQC u₁) (h₂ : tr.HasCorrectQC u₂) :
    tr.firstQCTime h₁ = tr.firstQCTime h₂ := by
  subst h
  rfl

/-- `firstQCTime hu ≤ r` whenever any correct processor `p` receives a QC for `u` at time `r`. -/
theorem firstQCTime_le {u : ℕ} (hu : tr.HasCorrectQC u) {p : Fin P.n} {r : ℝ}
    (hp : p ∉ tr.byzantine) (hqc : tr.qcRecv p u = some r) :
    tr.firstQCTime hu ≤ r := by
  unfold firstQCTime
  have hmem : p ∈ tr.qcCorrectReceivers u := by
    simp [qcCorrectReceivers, correctSet, hp, hqc]
  have hle := Finset.inf'_le (f := fun q => (tr.qcRecv q u).getD 0) hmem
  rw [hqc, Option.getD_some] at hle
  exact hle

/-- `firstQCTime hu` is attained by some correct processor `p`. -/
theorem exists_correct_qcRecv_eq_firstQCTime {u : ℕ} (hu : tr.HasCorrectQC u) :
    ∃ p, p ∉ tr.byzantine ∧ tr.qcRecv p u = some (tr.firstQCTime hu) := by
  have hne : (tr.qcCorrectReceivers u).Nonempty := by
    rcases hu with ⟨p, hp, hs⟩
    exact ⟨p, by simp [qcCorrectReceivers, correctSet, hp, hs]⟩
  obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_inf' hne fun q => (tr.qcRecv q u).getD 0
  simp only [qcCorrectReceivers, Finset.mem_filter, correctSet, Finset.mem_sdiff,
    Finset.mem_univ, true_and] at hp
  cases hqc : tr.qcRecv p u with
  | none => simp [hqc] at hp
  | some r =>
    refine ⟨p, hp.1, ?_⟩
    have hr : r = tr.firstQCTime hu := by
      unfold firstQCTime
      simpa [hqc] using heq.symm
    rw [hqc, hr]

/-- Number of Fever `view` messages sent by correct processors strictly in the interval `(a, b]`.
Each `view v` message is 1 word sent to `lead(v)`. -/
noncomputable def viewMsgWordCount (a b : ℝ) (V : ℕ) : ℕ :=
  ((correctSet P tr.byzantine ×ˢ Finset.range V).filter
    (fun pq => ∃ ts, tr.viewMsgSent pq.1 pq.2 = some ts ∧ a < ts ∧ ts ≤ b)).card

/-- Number of Fever VC words broadcast by correct leaders strictly in the interval `(a, b]`.
Each VC broadcast sends 1 word to each of the `n` processors (`n` words per VC). -/
noncomputable def vcBroadcastWordCount (a b : ℝ) (V : ℕ) : ℕ :=
  P.n * ((Finset.range V).filter fun u =>
    P.lead u ∉ tr.byzantine ∧ ∃ ts, tr.vcSent u = some ts ∧ a < ts ∧ ts ≤ b).card

/-- Total Fever protocol words (`view` messages plus VC broadcasts) sent by correct processors in
`(a, b]` across views `< V`. -/
noncomputable def feverWordCount (a b : ℝ) (V : ℕ) : ℕ :=
  tr.viewMsgWordCount a b V + tr.vcBroadcastWordCount a b V

/-- Decomposition of `feverWordCount` into `view` messages and VC broadcasts. -/
theorem feverWordCount_eq (a b : ℝ) (V : ℕ) :
    tr.feverWordCount a b V =
      ((correctSet P tr.byzantine ×ˢ Finset.range V).filter
        (fun pq => ∃ ts, tr.viewMsgSent pq.1 pq.2 = some ts ∧ a < ts ∧ ts ≤ b)).card +
      P.n * ((Finset.range V).filter fun u =>
        P.lead u ∉ tr.byzantine ∧ ∃ ts, tr.vcSent u = some ts ∧ a < ts ∧ ts ≤ b).card := by
  rfl

/-- Shrinking the left endpoint `(a₂, b] ⊆ (a₁, b]` does not increase `feverWordCount`. -/
theorem feverWordCount_mono_left {a₁ a₂ b : ℝ} (h : a₁ ≤ a₂) (V : ℕ) :
    tr.feverWordCount a₂ b V ≤ tr.feverWordCount a₁ b V := by
  classical
  rw [tr.feverWordCount_eq, tr.feverWordCount_eq]
  refine Nat.add_le_add (Finset.card_le_card ?_) (Nat.mul_le_mul_left P.n (Finset.card_le_card ?_))
  · intro pq hpq
    simp only [Finset.mem_filter] at hpq ⊢
    rcases hpq with ⟨hmem, ts, hsent, hgt, hle⟩
    exact ⟨hmem, ts, hsent, lt_of_le_of_lt h hgt, hle⟩
  · intro u hu
    simp only [Finset.mem_filter] at hu ⊢
    rcases hu with ⟨hmem, hlu, ts, hvc, hgt, hle⟩
    exact ⟨hmem, hlu, ts, hvc, lt_of_le_of_lt h hgt, hle⟩

end RawTrace

/-- A valid continuous-time execution of the Fever view synchronisation protocol (Sections 2–3 of
`arXiv:2301.09881`).

The local clocks `clock p τ` and views `view p τ` are defined constructively from the raw trace in
`RawTrace`; the fields below capture only the assumptions of Section 2 (optimal resilience, partial
initial clock synchronisation `(†_{Γ, 0})`, threshold signature unforgeability, partial synchrony
with actual post-GST delay `δ ≤ Δ`, and underlying-protocol view completion) and the protocol
instructions of Section 3 (`view` message emission and VC formation by honest leaders). -/
structure FeverExecution (P : FeverParams) extends RawTrace P where
  /-- At most `t` processors are Byzantine. -/
  hbyz : byzantine.card ≤ P.t
  /-- Global Stabilisation Time is non-negative. -/
  hgst : 0 ≤ gst
  /-- Actual post-GST network delay bound is strictly positive. -/
  hδ_pos : 0 < δ
  /-- Actual post-GST network delay bound is at most `Δ`. -/
  hδ_le : δ ≤ P.Δ
  /-- All correct processors start with initial clocks `≤ 0` (waiting to start at time `≥ 0`). -/
  hinit_le : ∀ p, p ∉ byzantine → initClock p ≤ 0
  /-- At least one correct processor begins the protocol at global time `0` (clock `0`). -/
  hinit_zero : ∃ p, p ∉ byzantine ∧ initClock p = 0
  /-- Partial initial clock synchronisation `(†_{Γ, 0})` (Section 2, line 275). -/
  hinit_sync : PartialClockSync P byzantine P.Γ initClock
  /-- All `viewMsgSent` timestamps are non-negative and occur only on initial views. -/
  hviewMsgSent_valid : ∀ p v ts, viewMsgSent p v = some ts → 0 ≤ ts ∧ P.IsInitial v
  /-- All `vcSent` timestamps are non-negative and occur only on initial views. -/
  hvcSent_valid : ∀ v ts, vcSent v = some ts → 0 ≤ ts ∧ P.IsInitial v
  /-- All `vcRecv` timestamps are non-negative and occur only on initial views. -/
  hvcRecv_valid : ∀ p v r, vcRecv p v = some r → 0 ≤ r ∧ P.IsInitial v
  /-- All `qcProd` timestamps are non-negative. -/
  hqcProd_nonneg : ∀ v tp, qcProd v = some tp → 0 ≤ tp
  /-- All `qcRecv` timestamps are non-negative. -/
  hqcRecv_nonneg : ∀ p v r, qcRecv p v = some r → 0 ≤ r
  /-- Fever protocol rule (Section 3, line 332; Algorithm 1 lines 371–374): a correct processor `p`
  sends `view v` to `lead(v)` at time `ts` iff `v` is initial, `ts = reachTime p v`, and `p`
  actually enters view `v` at `ts`. -/
  hviewMsg_rule : ∀ p v ts, p ∉ byzantine →
    (viewMsgSent p v = some ts ↔
      P.IsInitial v ∧ ts = toRawTrace.reachTime p v ∧ toRawTrace.view p ts = some v)
  /-- Partial synchrony delivery of `view v` messages sent by correct processors to correct leaders
  (Section 2, line 262): every message arrives with strictly positive transit time and by
  `max gst ts + δ`. -/
  hviewMsg_delivery : ∀ p v ts, p ∉ byzantine → P.lead v ∉ byzantine →
    viewMsgSent p v = some ts →
    ∃ trv, viewMsgRecv p v = some trv ∧ ts < trv ∧ trv ≤ max gst ts + δ
  /-- Authenticated channels for `view v` messages: a correct leader receives `view v` from a
  correct processor `p` only after `p` sent it. -/
  hviewMsg_auth : ∀ p v trv, p ∉ byzantine → P.lead v ∉ byzantine →
    viewMsgRecv p v = some trv →
    ∃ ts, viewMsgSent p v = some ts ∧ ts < trv
  /-- Fever VC formation rule (Section 3, line 332): once a correct `lead(v)` for initial `v`
  receives `view v` messages from `t + 1` distinct processors by time `τ`, it forms and sends a
  VC for `v` at some time `ts ≤ τ`. -/
  hvc_form : ∀ v (S : Finset (Fin P.n)) (τ : ℝ), P.IsInitial v → P.lead v ∉ byzantine →
    P.t + 1 ≤ S.card →
    (∀ q ∈ S, ∃ trv, viewMsgRecv q v = some trv ∧ trv ≤ τ) →
    ∃ ts, vcSent v = some ts ∧ ts ≤ τ
  /-- Soundness of honest-leader VC broadcasts: if a correct `lead(v)` sends a VC for `v` at `ts`,
  then `t + 1` distinct processors sent `view v` messages received by `ts`, and every correct
  processor receives a VC for `v` by `max gst ts + δ`. -/
  hvc_broadcast : ∀ v ts, P.lead v ∉ byzantine → vcSent v = some ts →
    (∃ S : Finset (Fin P.n), P.t + 1 ≤ S.card ∧
      ∀ q ∈ S, ∃ trv, viewMsgRecv q v = some trv ∧ trv ≤ ts) ∧
    (∀ q, q ∉ byzantine → ∃ r, vcRecv q v = some r ∧ r ≤ max gst ts + δ)
  /-- Cryptographic unforgeability of VCs (Section 2, line 257): any VC for `v` received by a
  correct processor at time `r` combines `t + 1` signatures from distinct processors, and each
  correct signer entered view `v` at a strictly earlier time `0 ≤ ts < r`. -/
  hvc_unforgeable : ∀ p v r, p ∉ byzantine → vcRecv p v = some r →
    ∃ S : Finset (Fin P.n), P.t + 1 ≤ S.card ∧
      ∀ q ∈ S, q ∉ byzantine → ∃ ts, 0 ≤ ts ∧ ts < r ∧ toRawTrace.view q ts = some v
  /-- Cryptographic unforgeability of QCs (Section 2, line 288): any QC for `v` received by a
  correct processor at time `r` combines `n - t` signatures from distinct processors, and each
  correct signer was in view `v` at a strictly earlier time `0 ≤ ts < r`. -/
  hqc_unforgeable : ∀ p v r, p ∉ byzantine → qcRecv p v = some r →
    ∃ S : Finset (Fin P.n), P.n - P.t ≤ S.card ∧
      ∀ q ∈ S, q ∉ byzantine → ∃ ts, 0 ≤ ts ∧ ts < r ∧ toRawTrace.view q ts = some v
  /-- Honest-leader QC origin (Section 2, line 289): for a view `v` with correct leader, any QC
  received by a correct processor at time `r` was produced by `lead(v)` at some `tp ≤ r`. -/
  hqc_honest_origin : ∀ p v r, p ∉ byzantine → P.lead v ∉ byzantine →
    qcRecv p v = some r → ∃ tp, qcProd v = some tp ∧ tp ≤ r
  /-- Honest-leader QC production validity and partial-synchrony broadcast (Section 2, line 289):
  when a correct `lead(v)` produces a QC for `v` at `tp`, at least `n - t` distinct processors
  contributed (correct ones in view `v` strictly before `tp`), and every correct processor receives
  a QC for `v` by `max gst tp + δ`. -/
  hqc_prod_valid : ∀ v tp, P.lead v ∉ byzantine → qcProd v = some tp →
    (∃ S : Finset (Fin P.n), P.n - P.t ≤ S.card ∧
      ∀ q ∈ S, q ∉ byzantine → ∃ ts, 0 ≤ ts ∧ ts < tp ∧ toRawTrace.view q ts = some v) ∧
    (∀ q, q ∉ byzantine → ∃ r, qcRecv q v = some r ∧ tp ≤ r ∧ r ≤ max gst tp + δ)
  /-- Underlying protocol view completion (Section 2, "Sufficient time for view completion",
  line 290): if `lead(v)` is correct, `τ ≥ gst`, and at least `n - t` correct processors remain in
  view `v` from `τ` until either they receive a QC for `v` or until `τ + x * δ`, then `lead(v)`
  produces a QC for `v` and all correct processors receive a QC for `v` by `τ + x * δ`. -/
  hview_completion : ∀ v (τ : ℝ) (Q : Finset (Fin P.n)),
    P.lead v ∉ byzantine → gst ≤ τ →
    P.n - P.t ≤ Q.card → (∀ q ∈ Q, q ∉ byzantine) →
    (∀ q ∈ Q, ∀ τ', τ ≤ τ' → τ' < τ + P.x * δ →
      (∀ r, qcRecv q v = some r → τ' < r) → toRawTrace.view q τ' = some v) →
    ∃ tp, qcProd v = some tp ∧ tp ≤ τ + P.x * δ ∧
      ∀ q, q ∉ byzantine → ∃ r, qcRecv q v = some r ∧ r ≤ τ + P.x * δ

namespace FeverExecution

variable {P : FeverParams} (E : FeverExecution P)

/-- Convenience accessor for `t(v)` (`firstReachTime`) on a `FeverExecution`. -/
noncomputable def tView (v : ℕ) : ℝ := E.toRawTrace.firstReachTime E.hbyz v

/-- `0 ≤ E.tView v`. -/
theorem tView_nonneg (v : ℕ) : 0 ≤ E.tView v :=
  E.toRawTrace.firstReachTime_nonneg E.hbyz v

/-- `E.tView v ≤ E.reachTime p v` for every correct processor `p`. -/
theorem tView_le {p : Fin P.n} (hp : p ∉ E.byzantine) (v : ℕ) :
    E.tView v ≤ E.toRawTrace.reachTime p v :=
  E.toRawTrace.firstReachTime_le E.hbyz hp v

/-- `E.tView v` is attained by some correct processor `p`. -/
theorem exists_correct_reachTime_eq_tView (v : ℕ) :
    ∃ p, p ∉ E.byzantine ∧ E.toRawTrace.reachTime p v = E.tView v :=
  E.toRawTrace.exists_correct_reachTime_eq E.hbyz v

/-- `E.tView 0 = 0`, since some correct processor starts with clock `0`. -/
theorem tView_zero : E.tView 0 = 0 := by
  apply le_antisymm _ (E.tView_nonneg 0)
  obtain ⟨p, hp, h0⟩ := E.hinit_zero
  have hle := E.tView_le hp 0
  have hbase := E.toRawTrace.reachTime_le_base p 0
  rw [P.viewClock_zero, h0, sub_self, max_self] at hbase
  linarith

/-- `E.x * E.δ ≤ P.Γ`. -/
theorem x_mul_δ_le_Γ : P.x * E.δ ≤ P.Γ := by
  unfold FeverParams.Γ
  have hx : 0 ≤ P.x := by linarith [P.hx]
  exact mul_le_mul_of_nonneg_left E.hδ_le hx

/-- `2 * E.δ ≤ P.Γ`. -/
theorem two_mul_δ_le_Γ : 2 * E.δ ≤ P.Γ :=
  le_trans (by linarith [E.hδ_le]) P.two_mul_Δ_le_Γ

/-- `E.δ < P.Γ`. -/
theorem δ_lt_Γ : E.δ < P.Γ :=
  lt_of_le_of_lt E.hδ_le P.Δ_lt_Γ

end FeverExecution

end Papers.arxiv_2301_09881

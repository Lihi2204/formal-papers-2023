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

public import Papers.arxiv_2301_09881.Defs

import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fever: Drifting Hardware Clocks and Oscillating Synchrony (Section 5.2)

This module formalizes the full trace-level execution model for Section 5.2 ("Revisiting the
assumptions regarding clock synchronisation", lines 508–536) of Andrew Lewis-Pye and Ittai Abraham,
*Fever: Optimal Responsive View Synchronisation* (`arXiv:2301.09881`).

Unlike `BoundedDriftModel` (which takes spread evolution and synchrony restoration as structure
fields), `DriftingTrace` and `DriftingFeverExecution` model all Fever protocol messages
(`viewMsgSent`, `viewMsgRecv`, `vcSent`, `vcRecv`, `qcProd`, `qcRecv`), continuous-time drifting
hardware clocks `hwClock` with bounded drift rate `ρ`, minimum QC formation latency `u > 0`, and
Fever's partial synchrony delivery and view-completion rules on synchronous intervals
`[t_i, t_i + ℓ]`, **deriving both `spread_evolution` and `sync_restore` (and hence
`partialClockSync_forever`) as theorems** with no assumed `hsync_broadcast` quiescence field.

## Main definitions

* `DriftingTrace`: Continuous-time Fever trace with per-processor drifting `hwClock` and all
  `view`/VC/QC message fields.
* `DriftingFeverExecution`: Full Fever execution semantics under hardware clock drift `ρ`, minimum
  QC latency `u > 0`, and oscillating synchronous intervals `[t_i, t_i + ℓ]`.
* `syncRestoredSpread`: The clock spread
  `max ((1 + ρ) * Δ) ((2ρ / (1 - ρ)) * Γ + (1 + ρ) * (x_vc + 3) * Δ)`
  restored during every synchronous interval `[t_i, t_i + ℓ]`.

## Main results

* `DriftingFeverExecution.spread_evolution`: Derived clock-spread evolution across asynchronous and
  synchronous intervals.
* `DriftingFeverExecution.sync_restore`: Derived synchrony restoration inside every synchronous
  interval `[t_i, t_i + ℓ]` under `(1 + ρ)/(1 - ρ) * Γ + (1 + ρ) * (x_vc + 3) * Δ < k * Γ`.
* `DriftingFeverExecution.partialClockSync_forever`: Derived global `(†_{Γ, τ})` preservation for
  all `τ ≥ 0`.
-/

public section

namespace Papers.arxiv_2301_09881

private theorem dr_fold_max_ge_init {α β : Type*} [LinearOrder β]
    (s : Finset α) (init : β) (f : α → β) :
    init ≤ s.fold max init f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_trans ih (le_max_right _ _)

private theorem dr_fold_max_ge_mem {α β : Type*} [LinearOrder β]
    (s : Finset α) (init : β) (f : α → β) {a : α} (ha : a ∈ s) : f a ≤ s.fold max init f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd ha (Finset.notMem_empty a)
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private theorem dr_fold_max_attained {α β : Type*} [LinearOrder β]
    (s : Finset α) (init : β) (f : α → β) :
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

/-- Constructive continuous-time trace of Fever with per-processor drifting hardware clocks
`hwClock p τ`, `view` messages, VC/QC broadcasts and receipts, and local-finiteness (`nonZeno`). -/
structure DriftingTrace (P : FeverParams) where
  /-- Set of Byzantine processors. -/
  byzantine : Finset (Fin P.n)
  /-- Underlying physical/hardware clock `hwClock p τ` before VC/QC forwarding. -/
  hwClock : Fin P.n → ℝ → ℝ
  /-- Time at which processor `p` sends a `view v` message to `lead(v)`, if ever. -/
  viewMsgSent : Fin P.n → ℕ → Option ℝ
  /-- Time at which `lead(v)` receives a `view v` message from `p`, if ever. -/
  viewMsgRecv : Fin P.n → ℕ → Option ℝ
  /-- Time at which a correct `lead(v)` forms and broadcasts a VC for initial view `v`, if ever. -/
  vcSent : ℕ → Option ℝ
  /-- Time at which processor `p` receives a VC for view `v`, if ever. -/
  vcRecv : Fin P.n → ℕ → Option ℝ
  /-- Time at which a correct `lead(v)` produces a QC for view `v`, if ever. -/
  qcProd : ℕ → Option ℝ
  /-- Time at which processor `p` receives a QC for view `v`, if ever. -/
  qcRecv : Fin P.n → ℕ → Option ℝ
  /-- Only finitely many views have certificates received or produced by any finite time `T`. -/
  nonZeno : ∀ T : ℝ, ∃ V : ℕ,
    (∀ p u, V ≤ u → ∀ r, vcRecv p u = some r → T < r) ∧
    (∀ p u, V ≤ u → ∀ r, qcRecv p u = some r → T < r) ∧
    (∀ u, V ≤ u → ∀ r, qcProd u = some r → T < r)

namespace DriftingTrace

variable {P : FeverParams} (dtr : DriftingTrace P)

private noncomputable def vcClockTerm (p : Fin P.n) (τ : ℝ) (u : ℕ) : ℝ :=
  match dtr.vcRecv p u with
  | some r =>
    if r ≤ τ then P.viewClock u + (dtr.hwClock p τ - dtr.hwClock p r) else dtr.hwClock p τ
  | none => dtr.hwClock p τ

private noncomputable def qcClockTerm (p : Fin P.n) (τ : ℝ) (u : ℕ) : ℝ :=
  match dtr.qcRecv p u with
  | some r =>
    if r ≤ τ then P.viewClock (u + 1) + (dtr.hwClock p τ - dtr.hwClock p r) else dtr.hwClock p τ
  | none => dtr.hwClock p τ

/-- Local clock up to view cutoff `V`. -/
noncomputable def clockUpTo (p : Fin P.n) (τ : ℝ) (V : ℕ) : ℝ :=
  max ((Finset.range V).fold max (dtr.hwClock p τ) (dtr.vcClockTerm p τ))
      ((Finset.range V).fold max (dtr.hwClock p τ) (dtr.qcClockTerm p τ))

/-- Constructive local clock `clock p τ` advancing via `hwClock` and jumping on VC/QC receipt. -/
noncomputable def clock (p : Fin P.n) (τ : ℝ) : ℝ :=
  dtr.clockUpTo p τ (dtr.nonZeno τ).choose

private theorem clockUpTo_eq_of_cutoff {p : Fin P.n} {τ : ℝ} {V₁ V₂ : ℕ}
    (hV₁ : (∀ q u, V₁ ≤ u → ∀ r, dtr.vcRecv q u = some r → τ < r) ∧
           (∀ q u, V₁ ≤ u → ∀ r, dtr.qcRecv q u = some r → τ < r))
    (hV₂ : (∀ q u, V₂ ≤ u → ∀ r, dtr.vcRecv q u = some r → τ < r) ∧
           (∀ q u, V₂ ≤ u → ∀ r, dtr.qcRecv q u = some r → τ < r)) :
    dtr.clockUpTo p τ V₁ = dtr.clockUpTo p τ V₂ := by
  have hle : ∀ W₁ W₂,
      ((∀ q u, W₁ ≤ u → ∀ r, dtr.vcRecv q u = some r → τ < r) ∧
       (∀ q u, W₁ ≤ u → ∀ r, dtr.qcRecv q u = some r → τ < r)) →
      dtr.clockUpTo p τ W₂ ≤ dtr.clockUpTo p τ W₁ := by
    intro W₁ W₂ hW₁
    unfold clockUpTo
    have fold_le : ∀ (s : Finset ℕ) (init b : ℝ) (f : ℕ → ℝ),
        init ≤ b → (∀ a ∈ s, f a ≤ b) → s.fold max init f ≤ b := by
      intro s init b f hi hf
      classical
      induction s using Finset.induction_on with
      | empty => simpa using hi
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        exact max_le (hf a (Finset.mem_insert_self a s))
          (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))
    refine max_le ?_ ?_
    · refine fold_le _ _ _ _ (le_trans (dr_fold_max_ge_init _ _ _) (le_max_left _ _)) ?_
      intro u _
      by_cases hlt : u < W₁
      · exact le_trans (dr_fold_max_ge_mem _ _ _ (Finset.mem_range.mpr hlt)) (le_max_left _ _)
      · have hge : W₁ ≤ u := Nat.le_of_not_lt hlt
        unfold vcClockTerm
        cases hvc : dtr.vcRecv p u with
        | none => exact le_trans (dr_fold_max_ge_init _ _ _) (le_max_left _ _)
        | some r =>
          have hr : ¬ (r ≤ τ) := not_le.mpr (hW₁.1 p u hge r hvc)
          simp only [hr, ↓reduceIte]
          exact le_trans (dr_fold_max_ge_init _ _ _) (le_max_left _ _)
    · refine fold_le _ _ _ _ (le_trans (dr_fold_max_ge_init _ _ _) (le_max_right _ _)) ?_
      intro u _
      by_cases hlt : u < W₁
      · exact le_trans (dr_fold_max_ge_mem _ _ _ (Finset.mem_range.mpr hlt)) (le_max_right _ _)
      · have hge : W₁ ≤ u := Nat.le_of_not_lt hlt
        unfold qcClockTerm
        cases hqc : dtr.qcRecv p u with
        | none => exact le_trans (dr_fold_max_ge_init _ _ _) (le_max_right _ _)
        | some r =>
          have hr : ¬ (r ≤ τ) := not_le.mpr (hW₁.2 p u hge r hqc)
          simp only [hr, ↓reduceIte]
          exact le_trans (dr_fold_max_ge_init _ _ _) (le_max_right _ _)
  exact le_antisymm (hle V₂ V₁ hV₂) (hle V₁ V₂ hV₁)

/-- `clock p τ` equals `clockUpTo p τ V` for any valid non-Zeno cutoff `V` at `τ`. -/
theorem clock_eq_clockUpTo {p : Fin P.n} {τ : ℝ} {V : ℕ}
    (hVvc : ∀ q u, V ≤ u → ∀ r, dtr.vcRecv q u = some r → τ < r)
    (hVqc : ∀ q u, V ≤ u → ∀ r, dtr.qcRecv q u = some r → τ < r) :
    dtr.clock p τ = dtr.clockUpTo p τ V := by
  unfold clock
  have hspec := (dtr.nonZeno τ).choose_spec
  exact dtr.clockUpTo_eq_of_cutoff ⟨hspec.1, hspec.2.1⟩ ⟨hVvc, hVqc⟩

/-- `hwClock p τ ≤ clock p τ`. -/
theorem hwClock_le_clock (p : Fin P.n) (τ : ℝ) : dtr.hwClock p τ ≤ dtr.clock p τ := by
  unfold clock clockUpTo
  exact le_trans (dr_fold_max_ge_init _ _ _) (le_max_left _ _)

/-- Receipt of a VC for `u` at `r ≤ τ` ensures `c_u + (hwClock p τ - hwClock p r) ≤ clock p τ`. -/
theorem vc_le_clock {p : Fin P.n} {u : ℕ} {r τ : ℝ}
    (hvc : dtr.vcRecv p u = some r) (hr : r ≤ τ) :
    P.viewClock u + (dtr.hwClock p τ - dtr.hwClock p r) ≤ dtr.clock p τ := by
  have hspec := (dtr.nonZeno τ).choose_spec
  have hu : u < (dtr.nonZeno τ).choose := by
    by_contra h
    exact absurd (hspec.1 p u (Nat.le_of_not_lt h) r hvc) (not_lt.mpr hr)
  unfold clock clockUpTo
  have hmem := dr_fold_max_ge_mem (Finset.range (dtr.nonZeno τ).choose) (dtr.hwClock p τ)
    (dtr.vcClockTerm p τ) (Finset.mem_range.mpr hu)
  have hterm : dtr.vcClockTerm p τ u = P.viewClock u + (dtr.hwClock p τ - dtr.hwClock p r) := by
    simp [vcClockTerm, hvc, hr]
  rw [hterm] at hmem
  exact le_trans hmem (le_max_left _ _)

/-- Receipt of a QC for `u` at `r ≤ τ` ensures
`c_{u+1} + (hwClock p τ - hwClock p r) ≤ clock p τ`. -/
theorem qc_le_clock {p : Fin P.n} {u : ℕ} {r τ : ℝ}
    (hqc : dtr.qcRecv p u = some r) (hr : r ≤ τ) :
    P.viewClock (u + 1) + (dtr.hwClock p τ - dtr.hwClock p r) ≤ dtr.clock p τ := by
  have hspec := (dtr.nonZeno τ).choose_spec
  have hu : u < (dtr.nonZeno τ).choose := by
    by_contra h
    exact absurd (hspec.2.1 p u (Nat.le_of_not_lt h) r hqc) (not_lt.mpr hr)
  unfold clock clockUpTo
  have hmem := dr_fold_max_ge_mem (Finset.range (dtr.nonZeno τ).choose) (dtr.hwClock p τ)
    (dtr.qcClockTerm p τ) (Finset.mem_range.mpr hu)
  have hterm :
      dtr.qcClockTerm p τ u = P.viewClock (u + 1) + (dtr.hwClock p τ - dtr.hwClock p r) := by
    simp [qcClockTerm, hqc, hr]
  rw [hterm] at hmem
  exact le_trans hmem (le_max_right _ _)

/-- Exact attainment lemma for `DriftingTrace.clock`. -/
theorem clock_attained (p : Fin P.n) (τ : ℝ) :
    dtr.clock p τ = dtr.hwClock p τ ∨
    (∃ u r, dtr.vcRecv p u = some r ∧ r ≤ τ ∧
      dtr.clock p τ = P.viewClock u + (dtr.hwClock p τ - dtr.hwClock p r)) ∨
    (∃ u r, dtr.qcRecv p u = some r ∧ r ≤ τ ∧
      dtr.clock p τ = P.viewClock (u + 1) + (dtr.hwClock p τ - dtr.hwClock p r)) := by
  unfold clock clockUpTo
  set V := (dtr.nonZeno τ).choose
  set initVal := dtr.hwClock p τ
  set vcM := (Finset.range V).fold max initVal (dtr.vcClockTerm p τ)
  set qcM := (Finset.range V).fold max initVal (dtr.qcClockTerm p τ)
  rcases le_total vcM qcM with hle | hle
  · rw [max_eq_right hle]
    rcases dr_fold_max_attained (Finset.range V) initVal (dtr.qcClockTerm p τ) with h0 | ⟨u, _, hfu⟩
    · exact Or.inl h0
    · unfold qcClockTerm at hfu
      cases hqc : dtr.qcRecv p u with
      | none => rw [hqc] at hfu; exact Or.inl hfu
      | some r =>
        rw [hqc] at hfu
        by_cases hr : r ≤ τ
        · simp only [hr, ↓reduceIte] at hfu
          exact Or.inr (Or.inr ⟨u, r, hqc, hr, hfu⟩)
        · simp only [hr, ↓reduceIte] at hfu
          exact Or.inl hfu
  · rw [max_eq_left hle]
    rcases dr_fold_max_attained (Finset.range V) initVal (dtr.vcClockTerm p τ) with h0 | ⟨u, _, hfu⟩
    · exact Or.inl h0
    · unfold vcClockTerm at hfu
      cases hvc : dtr.vcRecv p u with
      | none => rw [hvc] at hfu; exact Or.inl hfu
      | some r =>
        rw [hvc] at hfu
        by_cases hr : r ≤ τ
        · simp only [hr, ↓reduceIte] at hfu
          exact Or.inr (Or.inl ⟨u, r, hvc, hr, hfu⟩)
        · simp only [hr, ↓reduceIte] at hfu
          exact Or.inl hfu

/-- Upper bound criterion for `DriftingTrace.clock`. -/
theorem clock_le_of_bounds {p : Fin P.n} {τ b : ℝ}
    (hhw : dtr.hwClock p τ ≤ b)
    (hvc : ∀ u r, dtr.vcRecv p u = some r → r ≤ τ →
      P.viewClock u + (dtr.hwClock p τ - dtr.hwClock p r) ≤ b)
    (hqc : ∀ u r, dtr.qcRecv p u = some r → r ≤ τ →
      P.viewClock (u + 1) + (dtr.hwClock p τ - dtr.hwClock p r) ≤ b) :
    dtr.clock p τ ≤ b := by
  rcases dtr.clock_attained p τ with h | ⟨u, r, h1, h2, h3⟩ | ⟨u, r, h1, h2, h3⟩
  · linarith
  · rw [h3]; exact hvc u r h1 h2
  · rw [h3]; exact hqc u r h1 h2

/-- Maximum view entered via QCs or initial clock thresholds up to bound `V`. -/
noncomputable def viewUpTo (p : Fin P.n) (τ : ℝ) (V : ℕ) : ℕ :=
  let initM := (Finset.range V).fold max 0 fun u =>
    if P.IsInitial u ∧ P.viewClock u ≤ dtr.clock p τ then u else 0
  let qcM := (Finset.range V).fold max 0 fun u =>
    match dtr.qcRecv p u with
    | some r => if r ≤ τ then u + 1 else 0
    | none => 0
  max initM qcM

/-- Finite view cutoff at `(p, τ)`. -/
noncomputable def viewCutoff (p : Fin P.n) (τ : ℝ) : ℕ :=
  max (dtr.nonZeno τ).choose (Nat.floor (max 0 (dtr.clock p τ) / P.Γ) + 1)

/-- Constructive local view of processor `p` at global time `τ`. -/
noncomputable def view (p : Fin P.n) (τ : ℝ) : Option ℕ :=
  if 0 ≤ dtr.clock p τ then some (dtr.viewUpTo p τ (dtr.viewCutoff p τ)) else none

private theorem viewClock_gt_of_ge_cutoff (p : Fin P.n) (τ : ℝ) {u : ℕ}
    (hu : dtr.viewCutoff p τ ≤ u) : dtr.clock p τ < P.viewClock u := by
  have h1 : Nat.floor (max 0 (dtr.clock p τ) / P.Γ) + 1 ≤ u :=
    le_trans (le_max_right _ _) hu
  have h2 : max 0 (dtr.clock p τ) / P.Γ < (u : ℝ) := by
    have hf := Nat.lt_floor_add_one (max 0 (dtr.clock p τ) / P.Γ)
    have hcast : ((Nat.floor (max 0 (dtr.clock p τ) / P.Γ) + 1 : ℕ) : ℝ) ≤ (u : ℝ) := by
      exact_mod_cast h1
    push_cast at hcast
    linarith
  have h3 : max 0 (dtr.clock p τ) < (u : ℝ) * P.Γ := (div_lt_iff₀ P.hΓ_pos).mp h2
  have hu_eq : P.viewClock u = (u : ℝ) * P.Γ := by
    simpa using P.viewClock_add 0 u
  rw [hu_eq]
  exact lt_of_le_of_lt (le_max_right _ _) h3

/-- If `v` is initial and `c_v ≤ clock p τ`, then `view p τ = some w` with `v ≤ w`. -/
theorem le_view_of_isInitial_clock_le {p : Fin P.n} {τ : ℝ} {v : ℕ}
    (hv : P.IsInitial v) (hc : P.viewClock v ≤ dtr.clock p τ) :
    ∃ w, dtr.view p τ = some w ∧ v ≤ w := by
  have h0 : 0 ≤ dtr.clock p τ := le_trans (P.viewClock_nonneg v) hc
  refine ⟨dtr.viewUpTo p τ (dtr.viewCutoff p τ), by simp [view, h0], ?_⟩
  have hlt : v < dtr.viewCutoff p τ := by
    by_contra h
    exact absurd (dtr.viewClock_gt_of_ge_cutoff p τ (Nat.le_of_not_lt h)) (not_lt.mpr hc)
  unfold viewUpTo
  have hmem := dr_fold_max_ge_mem (Finset.range (dtr.viewCutoff p τ)) 0
    (fun u => if P.IsInitial u ∧ P.viewClock u ≤ dtr.clock p τ then u else 0)
    (Finset.mem_range.mpr hlt)
  simp only [hv, hc, and_self, ↓reduceIte] at hmem
  exact le_trans hmem (le_max_left _ _)

/-- If `p` receives a QC for `u` at `r ≤ τ` and `c_{u+1} ≤ clock p τ`, then
`view p τ = some w` with `u + 1 ≤ w`. -/
theorem le_view_of_qcRecv_clock {p : Fin P.n} {u : ℕ} {r τ : ℝ}
    (hqc : dtr.qcRecv p u = some r) (hr : r ≤ τ)
    (hc : P.viewClock (u + 1) ≤ dtr.clock p τ) :
    ∃ w, dtr.view p τ = some w ∧ u + 1 ≤ w := by
  have h0 : 0 ≤ dtr.clock p τ := le_trans (P.viewClock_nonneg (u + 1)) hc
  refine ⟨dtr.viewUpTo p τ (dtr.viewCutoff p τ), by simp [view, h0], ?_⟩
  have hspec := (dtr.nonZeno τ).choose_spec
  have hlt : u < dtr.viewCutoff p τ := by
    have hu : u < (dtr.nonZeno τ).choose := by
      by_contra h
      exact absurd (hspec.2.1 p u (Nat.le_of_not_lt h) r hqc) (not_lt.mpr hr)
    exact lt_of_lt_of_le hu (le_max_left _ _)
  unfold viewUpTo
  have hmem := dr_fold_max_ge_mem (Finset.range (dtr.viewCutoff p τ)) 0
    (fun v => match dtr.qcRecv p v with
      | some r' => if r' ≤ τ then v + 1 else 0
      | none => 0)
    (Finset.mem_range.mpr hlt)
  simp only [hqc, hr, ↓reduceIte] at hmem
  exact le_trans hmem (le_max_right _ _)

/-- Exact attainment lemma for `DriftingTrace.view`. -/
theorem view_eq_some_cases {p : Fin P.n} {τ : ℝ} {v : ℕ} (hv : dtr.view p τ = some v) :
    (P.IsInitial v ∧ P.viewClock v ≤ dtr.clock p τ) ∨
    (∃ u r, v = u + 1 ∧ dtr.qcRecv p u = some r ∧ r ≤ τ) := by
  unfold view at hv
  split_ifs at hv with h0
  · injection hv with hveq
    rw [← hveq]
    unfold viewUpTo
    set V := dtr.viewCutoff p τ
    let f₁ : ℕ → ℕ := fun u => if P.IsInitial u ∧ P.viewClock u ≤ dtr.clock p τ then u else 0
    let f₂ : ℕ → ℕ := fun u => match dtr.qcRecv p u with
      | some r => if r ≤ τ then u + 1 else 0
      | none => 0
    change (P.IsInitial (max ((Finset.range V).fold max 0 f₁) ((Finset.range V).fold max 0 f₂)) ∧
        P.viewClock (max ((Finset.range V).fold max 0 f₁) ((Finset.range V).fold max 0 f₂)) ≤
          dtr.clock p τ) ∨
      ∃ u r, max ((Finset.range V).fold max 0 f₁) ((Finset.range V).fold max 0 f₂) = u + 1 ∧
        dtr.qcRecv p u = some r ∧ r ≤ τ
    rcases le_total ((Finset.range V).fold max 0 f₁) ((Finset.range V).fold max 0 f₂) with
        hle | hle
    · rw [max_eq_right hle]
      rcases dr_fold_max_attained (Finset.range V) 0 f₂ with hzero | ⟨u, _, hfu⟩
      · rw [hzero]; exact Or.inl ⟨P.isInitial_zero, by simpa using h0⟩
      · rw [hfu]; dsimp only [f₂]
        cases hqc : dtr.qcRecv p u with
        | none => exact Or.inl ⟨P.isInitial_zero, by simpa using h0⟩
        | some r =>
          by_cases hr : r ≤ τ
          · simp only [hr, ↓reduceIte]; exact Or.inr ⟨u, r, rfl, hqc, hr⟩
          · simp only [hr, ↓reduceIte]; exact Or.inl ⟨P.isInitial_zero, by simpa using h0⟩
    · rw [max_eq_left hle]
      rcases dr_fold_max_attained (Finset.range V) 0 f₁ with hzero | ⟨u, _, hfu⟩
      · rw [hzero]; exact Or.inl ⟨P.isInitial_zero, by simpa using h0⟩
      · rw [hfu]; dsimp only [f₁]
        split_ifs with hcond
        · exact Or.inl hcond
        · exact Or.inl ⟨P.isInitial_zero, by simpa using h0⟩

/-- Earliest non-negative time `τ` at which `clock p τ ≥ c_v`. -/
noncomputable def reachTime (p : Fin P.n) (v : ℕ) : ℝ :=
  sInf { τ : ℝ | 0 ≤ τ ∧ P.viewClock v ≤ dtr.clock p τ }

/-- If `0 ≤ τ` and `clock p τ ≥ c_v`, then `reachTime p v ≤ τ`. -/
theorem reachTime_le_of_clock_ge {p : Fin P.n} {v : ℕ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hc : P.viewClock v ≤ dtr.clock p τ) :
    dtr.reachTime p v ≤ τ :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hτ, hc⟩

/-- Lower bound criterion for `DriftingTrace.reachTime`. -/
theorem le_reachTime_of_forall_lt {p : Fin P.n} {v : ℕ} {a : ℝ}
    (hw : ∃ τ, 0 ≤ τ ∧ P.viewClock v ≤ dtr.clock p τ)
    (hle : ∀ τ, 0 ≤ τ → P.viewClock v ≤ dtr.clock p τ → a ≤ τ) :
    a ≤ dtr.reachTime p v :=
  le_csInf hw fun _ h => hle _ h.1 h.2

end DriftingTrace

/-- Clock spread restored inside every synchronous interval `[t_i, t_i + ℓ]`:
`max ((1 + ρ) * Δ) ((2ρ / (1 - ρ)) * Γ + (1 + ρ) * (x_vc + 3) * Δ)`. -/
@[expose] noncomputable def syncRestoredSpread (P : FeverParams) (ρ x_vc : ℝ) : ℝ :=
  max ((1 + ρ) * P.Δ) ((2 * ρ / (1 - ρ)) * P.Γ + (1 + ρ) * (x_vc + 3) * P.Δ)

/-- Full Section 5.2 execution semantics for Fever under bounded hardware clock drift `ρ`,
minimum QC formation latency `u > 0`, and oscillating synchronous intervals `[t_i, t_i + ℓ]`.
Both `spread_evolution` and `sync_restore` (and hence `partialClockSync_forever`) are **derived
as theorems** from Fever's synchronous-interval certificate delivery and view-completion rules, with
no assumed `hsync_broadcast` quiescence field. -/
structure DriftingFeverExecution (P : FeverParams) extends DriftingTrace P where
  /-- Resilience bound `|B| ≤ t`. -/
  hbyz : byzantine.card ≤ P.t
  /-- Hardware clock drift rate `ρ` (`0 ≤ ρ < 1`). -/
  ρ : ℝ
  /-- `0 ≤ ρ`. -/
  hρ_nonneg : 0 ≤ ρ
  /-- `ρ < 1`. -/
  hρ_lt_one : ρ < 1
  /-- Minimum elapsed time `u > 0` between `t + 1` correct processors entering `v` and the first
  correct QC delivery for `v` (line 525). -/
  u : ℝ
  /-- `0 < u`. -/
  hu_pos : 0 < u
  /-- View-completion multiplier `xVc ≥ 2` on synchronous intervals (line 290). -/
  xVc : ℝ
  /-- `2 ≤ xVc`. -/
  hx_vc : 2 ≤ xVc
  /-- Length `ℓ ≥ 0` of each synchronous interval `[t_i, t_i + ℓ]`. -/
  ℓ : ℝ
  /-- `0 ≤ ℓ`. -/
  hℓ_nonneg : 0 ≤ ℓ
  /-- Maximum separation `tMax > 0` between consecutive synchronous intervals. -/
  tMax : ℝ
  /-- `0 < tMax`. -/
  hT_pos : 0 < tMax
  /-- Sequence `(t_i)_{i ≥ 0}` of synchronous interval start times. -/
  syncStart : ℕ → ℝ
  /-- `0 ≤ t_0`. -/
  hsync_zero_nonneg : 0 ≤ syncStart 0
  /-- `t_0 < tMax`. -/
  hsync_zero_lt : syncStart 0 < tMax
  /-- Disjoint intervals: `t_i + ℓ ≤ t_{i+1}`. -/
  hsync_step_ge : ∀ i, syncStart i + ℓ ≤ syncStart (i + 1)
  /-- Bounded gap: `t_{i+1} - t_i < tMax`. -/
  hsync_step_lt : ∀ i, syncStart (i + 1) - syncStart i < tMax
  /-- Synchronous intervals cover all non-negative times. -/
  hsync_unbounded : ∀ τ : ℝ, ∃ i : ℕ, τ < syncStart i
  /-- All correct hardware clocks start at `≤ 0`. -/
  hinit_le : ∀ p, p ∉ byzantine → hwClock p 0 ≤ 0
  /-- At least one correct processor starts at clock `0`. -/
  hinit_zero : ∃ p, p ∉ byzantine ∧ hwClock p 0 = 0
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
  /-- Bounded hardware clock drift
  `(1 - ρ)(τ₂ - τ₁) ≤ hwClock p τ₂ - hwClock p τ₁ ≤ (1 + ρ)(τ₂ - τ₁)`
  for all correct processors `p` and `0 ≤ τ₁ ≤ τ₂`. -/
  hhwClock_drift : ∀ p, p ∉ byzantine → ∀ τ₁ τ₂, 0 ≤ τ₁ → τ₁ ≤ τ₂ →
    (1 - ρ) * (τ₂ - τ₁) ≤ hwClock p τ₂ - hwClock p τ₁ ∧
      hwClock p τ₂ - hwClock p τ₁ ≤ (1 + ρ) * (τ₂ - τ₁)
  /-- Initial tighter clock synchronisation `(†_{(1 + ρ) * Δ, 0})`. -/
  hinit_tight : PartialClockSync P byzantine ((1 + ρ) * P.Δ) (fun p => toDriftingTrace.clock p 0)
  /-- Fever `view` message rule: a correct processor `p` sends `view v` iff `v` is initial and
  `p` enters `v` at `reachTime p v`. -/
  hviewMsg_rule : ∀ p v ts, p ∉ byzantine →
    (viewMsgSent p v = some ts ↔
      P.IsInitial v ∧ ts = toDriftingTrace.reachTime p v ∧ toDriftingTrace.view p ts = some v)
  /-- Authenticated channels for `view v` messages received by a correct leader. -/
  hviewMsg_auth : ∀ p v trv, p ∉ byzantine → P.lead v ∉ byzantine →
    viewMsgRecv p v = some trv → ∃ ts, viewMsgSent p v = some ts ∧ ts < trv
  /-- Fever VC formation rule: when `lead(v)` is correct and receives `t + 1` `view v` messages by
  time `τ`, it forms and broadcasts a VC for `v` by `τ`. -/
  hvc_form : ∀ v (S : Finset (Fin P.n)) (τ : ℝ),
    P.IsInitial v → P.lead v ∉ byzantine → P.t + 1 ≤ S.card →
    (∀ q ∈ S, ∃ trv, viewMsgRecv q v = some trv ∧ trv ≤ τ) →
    ∃ ts, vcSent v = some ts ∧ ts ≤ τ
  /-- Every VC broadcast by an honest leader requires `t + 1` received `view v` messages. -/
  hvc_sent_auth : ∀ v ts, P.lead v ∉ byzantine → vcSent v = some ts →
    ∃ S : Finset (Fin P.n), P.t + 1 ≤ S.card ∧
      ∀ q ∈ S, ∃ trv, viewMsgRecv q v = some trv ∧ trv ≤ ts
  /-- VC unforgeability: receiving a VC for `v` at `r` requires `t + 1` signatures, at least one
  from a correct processor `q` in view `v` at some `0 ≤ ts < r`. -/
  hvc_unforgeable : ∀ p v r, p ∉ byzantine → vcRecv p v = some r →
    ∃ S : Finset (Fin P.n), P.t + 1 ≤ S.card ∧
      ∀ q ∈ S, q ∉ byzantine → ∃ ts, 0 ≤ ts ∧ ts < r ∧ toDriftingTrace.view q ts = some v
  /-- QC unforgeability: receiving a QC for `v` at `r` requires `n - t` signers. -/
  hqc_unforgeable : ∀ p v r, p ∉ byzantine → qcRecv p v = some r →
    ∃ S : Finset (Fin P.n), P.n - P.t ≤ S.card ∧
      ∀ q ∈ S, q ∉ byzantine → ∃ ts, 0 ≤ ts ∧ ts < r ∧ toDriftingTrace.view q ts = some v
  /-- Minimum QC formation latency `u` (line 525): any correct receipt of a QC for `v` at `r`
  occurs at least `u` after a time `t_first ≥ 0` when `t + 1` correct processors are in `v`. -/
  hqc_min_formation_time : ∀ p v r, p ∉ byzantine → qcRecv p v = some r →
    ∃ t_first : ℝ, 0 ≤ t_first ∧ t_first + u ≤ r ∧
      ∃ Q : Finset (Fin P.n), P.t + 1 ≤ Q.card ∧
        ∀ q ∈ Q, q ∉ byzantine ∧ toDriftingTrace.view q t_first = some v
  /-- Honest-leader QC origin: a QC for `v` with correct `lead(v)` originates at `qcProd v`. -/
  hqc_honest_origin : ∀ p v r, p ∉ byzantine → P.lead v ∉ byzantine →
    qcRecv p v = some r → ∃ tp, qcProd v = some tp ∧ tp ≤ r
  /-- Honest-leader QC production validity: `qcProd v = some tp` requires `n - t` signers in `v`
  strictly before `tp`. -/
  hqc_prod_auth : ∀ v tp, P.lead v ∉ byzantine → qcProd v = some tp →
    ∃ S : Finset (Fin P.n), P.n - P.t ≤ S.card ∧
      ∀ q ∈ S, q ∉ byzantine → ∃ ts, 0 ≤ ts ∧ ts < tp ∧ toDriftingTrace.view q ts = some v
  /-- Synchronous-interval `view` message delivery (`Δ` bound on messages sent inside
  `[t_i, t_i + ℓ]`). -/
  hviewMsg_delivery_sync : ∀ i p v ts, p ∉ byzantine → P.lead v ∉ byzantine →
    viewMsgSent p v = some ts → syncStart i ≤ ts → ts ≤ syncStart i + ℓ →
    ∃ trv, viewMsgRecv p v = some trv ∧ ts < trv ∧ trv ≤ ts + P.Δ
  /-- Synchronous-interval VC broadcast delivery (`Δ` bound on VCs sent inside `[t_i, t_i + ℓ]`). -/
  hvc_broadcast_sync : ∀ i v ts, P.lead v ∉ byzantine → vcSent v = some ts →
    syncStart i ≤ ts → ts ≤ syncStart i + ℓ →
    ∀ q, q ∉ byzantine → ∃ r, vcRecv q v = some r ∧ ts ≤ r ∧ r ≤ ts + P.Δ
  /-- Synchronous-interval QC broadcast delivery (`Δ` bound on QCs produced inside
  `[t_i, t_i + ℓ]`). -/
  hqc_prod_delivery_sync : ∀ i v tp, P.lead v ∉ byzantine → qcProd v = some tp →
    syncStart i ≤ tp → tp ≤ syncStart i + ℓ →
    ∀ q, q ∉ byzantine → ∃ r, qcRecv q v = some r ∧ tp ≤ r ∧ r ≤ tp + P.Δ
  /-- Synchronous-interval underlying view completion (line 290 & line 514): if `lead(v)` is
  correct and `n - t` correct processors remain in `v` across `[τ, τ + xVc * Δ) ⊆ [t_i, t_i + ℓ]`
  until receiving a QC for `v`, then `lead(v)` produces a QC for `v` and all correct processors
  receive it by `τ + xVc * Δ`. -/
  hview_completion_sync : ∀ i v (τ : ℝ) (Q : Finset (Fin P.n)),
    P.lead v ∉ byzantine → syncStart i ≤ τ → τ + xVc * P.Δ ≤ syncStart i + ℓ →
    P.n - P.t ≤ Q.card → (∀ q ∈ Q, q ∉ byzantine) →
    (∀ q ∈ Q, ∀ τ', τ ≤ τ' → τ' < τ + xVc * P.Δ →
      (∀ r, qcRecv q v = some r → τ' < r) → toDriftingTrace.view q τ' = some v) →
    ∃ tp, qcProd v = some tp ∧ tp ≤ τ + xVc * P.Δ ∧
      ∀ q, q ∉ byzantine → ∃ r, qcRecv q v = some r ∧ r ≤ τ + xVc * P.Δ

namespace DriftingFeverExecution

variable {P : FeverParams} (E : DriftingFeverExecution P)

/-- Correct local clocks advance at rate at least `1 - ρ`. -/
theorem clock_drift_lower {p : Fin P.n} (hp : p ∉ E.byzantine) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    E.toDriftingTrace.clock p τ₁ + (1 - E.ρ) * (τ₂ - τ₁) ≤ E.toDriftingTrace.clock p τ₂ := by
  have hlo := (E.hhwClock_drift p hp τ₁ τ₂ hτ₁ hτ).1
  rcases E.toDriftingTrace.clock_attained p τ₁ with h | ⟨u, r, hvc, hr, h⟩ | ⟨u, r, hqc, hr, h⟩
  · rw [h]; have := E.toDriftingTrace.hwClock_le_clock p τ₂; linarith
  · rw [h]; have := E.toDriftingTrace.vc_le_clock hvc (le_trans hr hτ); linarith
  · rw [h]; have := E.toDriftingTrace.qc_le_clock hqc (le_trans hr hτ); linarith

/-- Correct local clocks are monotone on `[0, ∞)`. -/
theorem clock_mono {p : Fin P.n} (hp : p ∉ E.byzantine) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    E.toDriftingTrace.clock p τ₁ ≤ E.toDriftingTrace.clock p τ₂ := by
  have h1 := E.clock_drift_lower hp hτ₁ hτ
  have h2 : 0 ≤ (1 - E.ρ) * (τ₂ - τ₁) := mul_nonneg (by linarith [E.hρ_lt_one]) (by linarith)
  linarith

/-- Golden lower invariant for correct processors in `DriftingFeverExecution`. -/
theorem view_eq_some_clock_ge {p : Fin P.n} (hp : p ∉ E.byzantine) {τ : ℝ} {v : ℕ}
    (hv : E.toDriftingTrace.view p τ = some v) :
    P.viewClock v ≤ E.toDriftingTrace.clock p τ := by
  rcases E.toDriftingTrace.view_eq_some_cases hv with ⟨_, hc⟩ | ⟨u, r, rfl, hqc, hr⟩
  · exact hc
  · have hr0 := E.hqcRecv_nonneg p u r hqc
    have hhw := (E.hhwClock_drift p hp r τ hr0 hr).1
    have hnonneg : 0 ≤ (1 - E.ρ) * (τ - r) := mul_nonneg (by linarith [E.hρ_lt_one]) (by linarith)
    have hqc_le := E.toDriftingTrace.qc_le_clock hqc hr
    linarith

/-- Golden upper invariant for correct processors in `DriftingFeverExecution`. -/
theorem view_eq_some_clock_lt_nextInit {p : Fin P.n} {τ : ℝ} {v : ℕ}
    (hv : E.toDriftingTrace.view p τ = some v) :
    E.toDriftingTrace.clock p τ < P.viewClock (P.nextInitView v) := by
  by_contra h
  push Not at h
  obtain ⟨w, hw, hle⟩ :=
    E.toDriftingTrace.le_view_of_isInitial_clock_le (P.isInitial_nextInitView v) h
  rw [hv] at hw
  injection hw with hvw
  have := P.lt_nextInitView v
  omega

/-- View monotonicity for correct processors in `DriftingFeverExecution`. -/
theorem view_mono {p : Fin P.n} (hp : p ∉ E.byzantine) {τ₁ τ₂ : ℝ} {v v' : ℕ}
    (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂)
    (hv₁ : E.toDriftingTrace.view p τ₁ = some v)
    (hv₂ : E.toDriftingTrace.view p τ₂ = some v') : v ≤ v' := by
  rcases E.toDriftingTrace.view_eq_some_cases hv₁ with ⟨hi, hc⟩ | ⟨u, r, rfl, hqc, hr⟩
  · obtain ⟨w, hw, hvw⟩ := E.toDriftingTrace.le_view_of_isInitial_clock_le hi
      (le_trans hc (E.clock_mono hp hτ₁ hτ))
    rw [hv₂] at hw
    injection hw with hweq
    omega
  · have hr0 := E.hqcRecv_nonneg p u r hqc
    have hhw := (E.hhwClock_drift p hp r τ₂ hr0 (le_trans hr hτ)).1
    have hnonneg : 0 ≤ (1 - E.ρ) * (τ₂ - r) :=
      mul_nonneg (by linarith [E.hρ_lt_one]) (by linarith)
    have hqc_le := E.toDriftingTrace.qc_le_clock hqc (le_trans hr hτ)
    obtain ⟨w, hw, hvw⟩ := E.toDriftingTrace.le_view_of_qcRecv_clock hqc (le_trans hr hτ)
      (by linarith)
    rw [hv₂] at hw
    injection hw with hweq
    omega

private theorem hwClock_continuousOn {p : Fin P.n} (hp : p ∉ E.byzantine) {a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (E.hwClock p) (Set.Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have h1ρ : 0 < 1 + E.ρ := by linarith [E.hρ_nonneg]
  refine ⟨ε / (1 + E.ρ), div_pos hε h1ρ, fun y hy hxy => ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  rcases le_total x y with hle | hle
  · have hdr := E.hhwClock_drift p hp x y (le_trans ha hx.1) hle
    have h0 : 0 ≤ (1 - E.ρ) * (y - x) := mul_nonneg (by linarith [E.hρ_lt_one]) (by linarith)
    rw [abs_of_nonneg (by linarith)] at hxy ⊢
    have hmul : (1 + E.ρ) * (y - x) < ε := by
      calc (1 + E.ρ) * (y - x) < (1 + E.ρ) * (ε / (1 + E.ρ)) :=
            mul_lt_mul_of_pos_left hxy h1ρ
        _ = ε := by field_simp
    linarith
  · have hdr := E.hhwClock_drift p hp y x (le_trans ha hy.1) hle
    have h0 : 0 ≤ (1 - E.ρ) * (x - y) := mul_nonneg (by linarith [E.hρ_lt_one]) (by linarith)
    rw [abs_sub_comm] at hxy ⊢
    rw [abs_of_nonneg (by linarith)] at hxy ⊢
    have hmul : (1 + E.ρ) * (x - y) < ε := by
      calc (1 + E.ρ) * (x - y) < (1 + E.ρ) * (ε / (1 + E.ρ)) :=
            mul_lt_mul_of_pos_left hxy h1ρ
        _ = ε := by field_simp
    linarith

private theorem reachSet_nonempty {p : Fin P.n} (hp : p ∉ E.byzantine) (v : ℕ) :
    { τ : ℝ | 0 ≤ τ ∧ P.viewClock v ≤ E.toDriftingTrace.clock p τ }.Nonempty := by
  have h1ρ : 0 < 1 - E.ρ := by linarith [E.hρ_lt_one]
  let τ := max 0 ((P.viewClock v - E.hwClock p 0) / (1 - E.ρ))
  refine ⟨τ, le_max_left _ _, ?_⟩
  have hdr := (E.hhwClock_drift p hp 0 τ (le_refl 0) (le_max_left _ _)).1
  have hle : (P.viewClock v - E.hwClock p 0) / (1 - E.ρ) ≤ τ := le_max_right _ _
  have hmul : P.viewClock v - E.hwClock p 0 ≤ (1 - E.ρ) * (τ - 0) := by
    have := mul_le_mul_of_nonneg_left hle (le_of_lt h1ρ)
    rw [mul_div_cancel₀ _ (ne_of_gt h1ρ)] at this
    linarith
  have hhw := E.toDriftingTrace.hwClock_le_clock p τ
  linarith

theorem reachTime_nonneg {p : Fin P.n} (v : ℕ) :
    0 ≤ E.toDriftingTrace.reachTime p v :=
  Real.sInf_nonneg fun _ h => h.1

theorem viewClock_le_clock_reachTime {p : Fin P.n} (hp : p ∉ E.byzantine) (v : ℕ) :
    P.viewClock v ≤ E.toDriftingTrace.clock p (E.toDriftingTrace.reachTime p v) := by
  let S : Set ℝ := { τ : ℝ | 0 ≤ τ ∧ P.viewClock v ≤ E.toDriftingTrace.clock p τ }
  set τ₀ := E.toDriftingTrace.reachTime p v
  have hτ₀_nonneg : 0 ≤ τ₀ := E.reachTime_nonneg v
  have hne : S.Nonempty := E.reachSet_nonempty hp v
  have hbdd : BddBelow S := ⟨0, fun _ h => h.1⟩
  let V := (E.nonZeno (τ₀ + 1)).choose
  have hVspec := (E.nonZeno (τ₀ + 1)).choose_spec
  let futureTimes : Finset ℝ :=
    ((Finset.range V).biUnion fun u =>
      match E.vcRecv p u with
      | some r => if τ₀ < r then {r} else ∅
      | none => ∅) ∪
    ((Finset.range V).biUnion fun u =>
      match E.qcRecv p u with
      | some r => if τ₀ < r then {r} else ∅
      | none => ∅)
  let r_min : ℝ := (insert (τ₀ + 1) futureTimes).min' (Finset.insert_nonempty _ _)
  have hr_min_gt : τ₀ < r_min := by
    rw [Finset.lt_min'_iff]
    intro x hx
    simp only [Finset.mem_insert, futureTimes, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_range] at hx
    rcases hx with rfl | ⟨u, _, hu⟩ | ⟨u, _, hu⟩
    · linarith
    · cases hvc : E.vcRecv p u with
      | none => simp [hvc] at hu
      | some r =>
        simp only [hvc] at hu
        split_ifs at hu with hgt
        · simp only [Finset.mem_singleton] at hu; rw [hu]; exact hgt
        · simp at hu
    · cases hqc : E.qcRecv p u with
      | none => simp [hqc] at hu
      | some r =>
        simp only [hqc] at hu
        split_ifs at hu with hgt
        · simp only [Finset.mem_singleton] at hu; rw [hu]; exact hgt
        · simp at hu
  have hgap_pos : 0 < r_min - τ₀ := sub_pos.mpr hr_min_gt
  have h_le_up : ∀ τ' ∈ S, τ' < r_min →
      E.toDriftingTrace.clock p τ' ≤
        E.toDriftingTrace.clock p τ₀ + (1 + E.ρ) * (τ' - τ₀) := by
    intro τ' hτ' hτ'_lt
    have hτ'0 : 0 ≤ τ' := hτ'.1
    have hτ'_ge : τ₀ ≤ τ' := csInf_le hbdd hτ'
    have hdr := (E.hhwClock_drift p hp τ₀ τ' hτ₀_nonneg hτ'_ge).2
    apply E.toDriftingTrace.clock_le_of_bounds
    · have hhw0 := E.toDriftingTrace.hwClock_le_clock p τ₀
      linarith
    · intro u r hvc hr
      have hr_le_τ₀ : r ≤ τ₀ := by
        by_contra hgt; push Not at hgt
        have hu_lt_V : u < V := by
          by_contra hge
          have h1 := hVspec.1 p u (Nat.le_of_not_lt hge) r hvc
          have hr_min_le : r_min ≤ τ₀ + 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
          linarith
        have hmem : r ∈ insert (τ₀ + 1) futureTimes := by
          apply Finset.mem_insert_of_mem
          apply Finset.mem_union_left
          refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_range.mpr hu_lt_V, ?_⟩
          simp [hvc, hgt]
        have := Finset.min'_le _ _ hmem
        linarith
      have h1 := E.toDriftingTrace.vc_le_clock hvc hr_le_τ₀
      linarith
    · intro u r hqc hr
      have hr_le_τ₀ : r ≤ τ₀ := by
        by_contra hgt; push Not at hgt
        have hu_lt_V : u < V := by
          by_contra hge
          have h1 := hVspec.2.1 p u (Nat.le_of_not_lt hge) r hqc
          have hr_min_le : r_min ≤ τ₀ + 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
          linarith
        have hmem : r ∈ insert (τ₀ + 1) futureTimes := by
          apply Finset.mem_insert_of_mem
          apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_range.mpr hu_lt_V, ?_⟩
          simp [hqc, hgt]
        have := Finset.min'_le _ _ hmem
        linarith
      have h1 := E.toDriftingTrace.qc_le_clock hqc hr_le_τ₀
      linarith
  by_contra hlt
  push Not at hlt
  set δ₀ := min (r_min - τ₀) ((P.viewClock v - E.toDriftingTrace.clock p τ₀) / (2 * (1 + E.ρ)))
  have h1ρ : 0 < 1 + E.ρ := by linarith [E.hρ_nonneg]
  have hδ₀_pos : 0 < δ₀ := lt_min hgap_pos (div_pos (sub_pos.mpr hlt) (by linarith))
  obtain ⟨τ', hτ'S, hτ'_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right τ₀ hδ₀_pos)
  have hmin_le : δ₀ ≤ r_min - τ₀ := min_le_left _ _
  have hτ'_lt_rmin : τ' < r_min := by linarith
  have hup := h_le_up τ' hτ'S hτ'_lt_rmin
  have hτ'_ge : τ₀ ≤ τ' := csInf_le hbdd hτ'S
  have hmin_r : δ₀ ≤ (P.viewClock v - E.toDriftingTrace.clock p τ₀) / (2 * (1 + E.ρ)) :=
    min_le_right _ _
  have hdiff : τ' - τ₀ < (P.viewClock v - E.toDriftingTrace.clock p τ₀) / (2 * (1 + E.ρ)) := by
    linarith
  have hmul : (1 + E.ρ) * (τ' - τ₀) < (P.viewClock v - E.toDriftingTrace.clock p τ₀) / 2 := by
    calc (1 + E.ρ) * (τ' - τ₀)
        < (1 + E.ρ) * ((P.viewClock v - E.toDriftingTrace.clock p τ₀) / (2 * (1 + E.ρ))) :=
          mul_lt_mul_of_pos_left hdiff h1ρ
      _ = (P.viewClock v - E.toDriftingTrace.clock p τ₀) / 2 := by field_simp
  linarith [hτ'S.2]

theorem reachTime_le_of_le_clock {p : Fin P.n} {v : ℕ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hc : P.viewClock v ≤ E.toDriftingTrace.clock p τ) :
    E.toDriftingTrace.reachTime p v ≤ τ :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hτ, hc⟩

theorem clock_lt_of_lt_reachTime {p : Fin P.n} {v : ℕ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hlt : τ < E.toDriftingTrace.reachTime p v) :
    E.toDriftingTrace.clock p τ < P.viewClock v := by
  by_contra hge
  push Not at hge
  exact absurd (E.reachTime_le_of_le_clock hτ hge) (not_le_of_gt hlt)

/-- Earliest time `t(v)` at which any correct processor reaches clock `c_v`. -/
noncomputable def tView (v : ℕ) : ℝ :=
  (correctSet P E.byzantine).inf' (correctSet_nonempty E.hbyz)
    (fun p => E.toDriftingTrace.reachTime p v)

theorem tView_nonneg (v : ℕ) : 0 ≤ E.tView v :=
  Finset.le_inf' (correctSet_nonempty E.hbyz) _ fun _ _ => E.reachTime_nonneg v

theorem tView_le {p : Fin P.n} (hp : p ∉ E.byzantine) (v : ℕ) :
    E.tView v ≤ E.toDriftingTrace.reachTime p v :=
  Finset.inf'_le _ (mem_correctSet_iff.mpr hp)

theorem exists_correct_reachTime_eq_tView (v : ℕ) :
    ∃ p, p ∉ E.byzantine ∧ E.toDriftingTrace.reachTime p v = E.tView v := by
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' (correctSet_nonempty E.hbyz)
    (fun p => E.toDriftingTrace.reachTime p v)
  exact ⟨p, mem_correctSet_iff.mp hp, hpeq.symm⟩

theorem view_lt_of_lt_tView {v : ℕ} {p : Fin P.n} {τ : ℝ}
    (hp : p ∉ E.byzantine) (hτ0 : 0 ≤ τ) (hlt : τ < E.tView v) :
    E.toDriftingTrace.clock p τ < P.viewClock v ∧
      ∀ w, E.toDriftingTrace.view p τ = some w → w < v := by
  have hclk : E.toDriftingTrace.clock p τ < P.viewClock v :=
    E.clock_lt_of_lt_reachTime hτ0 (lt_of_lt_of_le hlt (E.tView_le hp v))
  refine ⟨hclk, fun w hw => ?_⟩
  by_contra hge
  push Not at hge
  have hle : P.viewClock v ≤ P.viewClock w := P.viewClock_le_iff.mpr hge
  have hwc := E.view_eq_some_clock_ge hp hw
  linarith

/-- Lemma 2(iii) for `DriftingFeverExecution`: at `t(v)` for initial `v`, every correct processor
has `clock p (t(v)) ≤ c_v`. -/
theorem lemma2_clock_le {v : ℕ} (_hv : P.IsInitial v) {p : Fin P.n} (hp : p ∉ E.byzantine) :
    E.toDriftingTrace.clock p (E.tView v) ≤ P.viewClock v := by
  by_contra hgt
  push Not at hgt
  set τ := E.tView v
  have hτ0 : 0 ≤ τ := E.tView_nonneg v
  rcases eq_or_lt_of_le hτ0 with h0 | hpos
  · rw [← h0] at hgt
    rcases E.toDriftingTrace.clock_attained p 0 with
        h | ⟨u, r, hvc, hr, hclk⟩ | ⟨u, r, hqc, hr, hclk⟩
    · have h1 := E.hinit_le p hp
      have h2 := P.viewClock_nonneg v
      linarith
    · have hr0 := E.hvcRecv_valid p u r hvc
      have hreq : r = 0 := le_antisymm hr hr0.1
      rw [hreq, sub_self, add_zero] at hclk
      have hvu : v < u := P.viewClock_lt_iff.mp (by linarith)
      obtain ⟨S, hScard, hS⟩ := E.hvc_unforgeable p u r hp hvc
      obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hScard
      obtain ⟨ts, hts0, hts_lt, _⟩ := hS q hqS hqcorr
      linarith
    · have hr0 := E.hqcRecv_nonneg p u r hqc
      have hreq : r = 0 := le_antisymm hr hr0
      obtain ⟨t_first, ht0, htu, _⟩ := E.hqc_min_formation_time p u r hp hqc
      linarith [E.hu_pos]
  · rcases E.toDriftingTrace.clock_attained p τ with
        h | ⟨u, r, hvc, hr, hclk⟩ | ⟨u, r, hqc, hr, hclk⟩
    · have hcont : ContinuousOn (E.hwClock p) (Set.Icc 0 τ) := E.hwClock_continuousOn hp (le_refl 0)
      have h0_le : E.hwClock p 0 ≤ P.viewClock v :=
        le_trans (E.hinit_le p hp) (P.viewClock_nonneg v)
      have hmem : P.viewClock v ∈ Set.Icc (E.hwClock p 0) (E.hwClock p τ) :=
        ⟨h0_le, by linarith⟩
      obtain ⟨τ', ⟨hτ'0, hτ'le⟩, hτ'eq⟩ := intermediate_value_Icc (le_of_lt hpos) hcont hmem
      have hτ'_lt : τ' < τ := lt_of_le_of_ne hτ'le (fun heq => by rw [heq] at hτ'eq; linarith)
      have hreach : E.toDriftingTrace.reachTime p v ≤ τ' :=
        E.reachTime_le_of_le_clock hτ'0 (hτ'eq ▸ E.toDriftingTrace.hwClock_le_clock p τ')
      exact absurd (le_trans (E.tView_le hp v) hreach) (not_le_of_gt hτ'_lt)
    · by_cases hvu : v ≤ u
      · obtain ⟨S, hScard, hS⟩ := E.hvc_unforgeable p u r hp hvc
        obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hScard
        obtain ⟨ts, hts0, hts_lt, hqview⟩ := hS q hqS hqcorr
        have hclk_q : P.viewClock v ≤ E.toDriftingTrace.clock q ts :=
          le_trans (P.viewClock_le_iff.mpr hvu) (E.view_eq_some_clock_ge hqcorr hqview)
        have hreach := E.reachTime_le_of_le_clock hts0 hclk_q
        exact absurd (le_trans (E.tView_le hqcorr v) hreach)
          (not_le_of_gt (lt_of_lt_of_le hts_lt hr))
      · push Not at hvu
        have hcv_gt : P.viewClock u < P.viewClock v := P.viewClock_lt_iff.mpr hvu
        have hr0 : 0 ≤ r := (E.hvcRecv_valid p u r hvc).1
        have hhw_lt : E.hwClock p r < E.hwClock p τ := by linarith
        have hr_lt : r < τ := by
          by_contra hge; push Not at hge
          have := (E.hhwClock_drift p hp τ r hτ0 hge).1
          have h1ρ : 0 ≤ (1 - E.ρ) * (r - τ) :=
            mul_nonneg (by linarith [E.hρ_lt_one]) (by linarith)
          linarith
        let g : ℝ → ℝ := fun t' => P.viewClock u + (E.hwClock p t' - E.hwClock p r)
        have hg_cont : ContinuousOn g (Set.Icc r τ) :=
          continuous_const.continuousOn.add
            ((E.hwClock_continuousOn hp hr0).sub continuous_const.continuousOn)
        have hmem : P.viewClock v ∈ Set.Icc (g r) (g τ) :=
          ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
        obtain ⟨τ', ⟨hτ'r, hτ'le⟩, hτ'eq⟩ := intermediate_value_Icc (le_of_lt hr_lt) hg_cont hmem
        have hτ'_lt : τ' < τ := lt_of_le_of_ne hτ'le (fun heq => by rw [heq] at hτ'eq; linarith)
        have hreach : E.toDriftingTrace.reachTime p v ≤ τ' :=
          E.reachTime_le_of_le_clock (le_trans hr0 hτ'r)
            (hτ'eq ▸ E.toDriftingTrace.vc_le_clock hvc hτ'r)
        exact absurd (le_trans (E.tView_le hp v) hreach) (not_le_of_gt hτ'_lt)
    · by_cases hvu : v ≤ u
      · obtain ⟨S, hScard, hS⟩ := E.hqc_unforgeable p u r hp hqc
        have hScard' : P.t + 1 ≤ S.card := by have := P.three_mul_t_lt; omega
        obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hScard'
        obtain ⟨ts, hts0, hts_lt, hqview⟩ := hS q hqS hqcorr
        have hclk_q : P.viewClock v ≤ E.toDriftingTrace.clock q ts :=
          le_trans (P.viewClock_le_iff.mpr hvu) (E.view_eq_some_clock_ge hqcorr hqview)
        have hreach := E.reachTime_le_of_le_clock hts0 hclk_q
        exact absurd (le_trans (E.tView_le hqcorr v) hreach)
          (not_le_of_gt (lt_of_lt_of_le hts_lt hr))
      · push Not at hvu
        have hcv_ge : P.viewClock (u + 1) ≤ P.viewClock v := P.viewClock_le_iff.mpr (by omega)
        have hr0 : 0 ≤ r := E.hqcRecv_nonneg p u r hqc
        have hhw_lt : E.hwClock p r < E.hwClock p τ := by linarith
        have hr_lt : r < τ := by
          by_contra hge; push Not at hge
          have := (E.hhwClock_drift p hp τ r hτ0 hge).1
          have h1ρ : 0 ≤ (1 - E.ρ) * (r - τ) :=
            mul_nonneg (by linarith [E.hρ_lt_one]) (by linarith)
          linarith
        let g : ℝ → ℝ := fun t' => P.viewClock (u + 1) + (E.hwClock p t' - E.hwClock p r)
        have hg_cont : ContinuousOn g (Set.Icc r τ) :=
          continuous_const.continuousOn.add
            ((E.hwClock_continuousOn hp hr0).sub continuous_const.continuousOn)
        have hmem : P.viewClock v ∈ Set.Icc (g r) (g τ) :=
          ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
        obtain ⟨τ', ⟨hτ'r, hτ'le⟩, hτ'eq⟩ := intermediate_value_Icc (le_of_lt hr_lt) hg_cont hmem
        have hτ'_lt : τ' < τ := lt_of_le_of_ne hτ'le (fun heq => by rw [heq] at hτ'eq; linarith)
        have hreach : E.toDriftingTrace.reachTime p v ≤ τ' :=
          E.reachTime_le_of_le_clock (le_trans hr0 hτ'r)
            (hτ'eq ▸ E.toDriftingTrace.qc_le_clock hqc hτ'r)
        exact absurd (le_trans (E.tView_le hp v) hreach) (not_le_of_gt hτ'_lt)

/-- Lemma 2(ii) for `DriftingFeverExecution`: at `t(v)` for initial `v`, no correct processor is
in a view `> v`. -/
theorem lemma2_no_higher_view {v : ℕ} (hv : P.IsInitial v) {p : Fin P.n} {w : ℕ}
    (hp : p ∉ E.byzantine) (hw : E.toDriftingTrace.view p (E.tView v) = some w) : w ≤ v := by
  by_contra hlt
  push Not at hlt
  rcases E.toDriftingTrace.view_eq_some_cases hw with ⟨_, hc⟩ | ⟨u, r, rfl, hqc, hr⟩
  · have hle := E.lemma2_clock_le hv hp
    have hltc : P.viewClock v < P.viewClock w := P.viewClock_lt_iff.mpr hlt
    linarith
  · obtain ⟨S, hScard, hS⟩ := E.hqc_unforgeable p u r hp hqc
    have hScard' : P.t + 1 ≤ S.card := by have := P.three_mul_t_lt; omega
    obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hScard'
    obtain ⟨ts, hts0, hts_lt, hqview⟩ := hS q hqS hqcorr
    have hvu : v ≤ u := by omega
    have hclk_q : P.viewClock v ≤ E.toDriftingTrace.clock q ts :=
      le_trans (P.viewClock_le_iff.mpr hvu) (E.view_eq_some_clock_ge hqcorr hqview)
    have hreach := E.reachTime_le_of_le_clock hts0 hclk_q
    exact absurd (le_trans (E.tView_le hqcorr v) hreach) (not_le_of_gt (lt_of_lt_of_le hts_lt hr))

/-- Epoch sequentiality for QCs within `[v, v + k)` in `DriftingFeverExecution`. -/
theorem qc_epoch_sequential {v j : ℕ} (hv : P.IsInitial v) (hj0 : 0 < j) (hjk : j < P.k)
    {p : Fin P.n} {r : ℝ} (hp : p ∉ E.byzantine) (hqc : E.qcRecv p (v + j) = some r) :
    ∃ q r', q ∉ E.byzantine ∧ E.qcRecv q (v + j - 1) = some r' ∧ r' < r := by
  obtain ⟨S, hScard, hS⟩ := E.hqc_unforgeable p (v + j) r hp hqc
  have hScard' : P.t + 1 ≤ S.card := by have := P.three_mul_t_lt; omega
  obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hScard'
  obtain ⟨ts, _, hts_lt, hqview⟩ := hS q hqS hqcorr
  rcases E.toDriftingTrace.view_eq_some_cases hqview with ⟨hinit, _⟩ | ⟨u, r', hu, hqc', hr'⟩
  · exfalso; exact P.not_isInitial_add hv hj0 hjk hinit
  · have hueq : u = v + j - 1 := by omega
    rw [hueq] at hqc'
    exact ⟨q, r', hqcorr, hqc', lt_of_le_of_lt hr' hts_lt⟩

/-- Epoch sequentiality induction down to `j = 0`. -/
theorem qc_epoch_reduces_to_zero {v j : ℕ} (hv : P.IsInitial v) (hjk : j < P.k)
    {p : Fin P.n} {r : ℝ} (hp : p ∉ E.byzantine) (hqc : E.qcRecv p (v + j) = some r) :
    ∃ q r', q ∉ E.byzantine ∧ E.qcRecv q v = some r' ∧ r' ≤ r := by
  induction j generalizing p r with
  | zero => exact ⟨p, r, hp, hqc, le_refl r⟩
  | succ m ih =>
    obtain ⟨q, r', hqcorr, hqc', hlt⟩ := E.qc_epoch_sequential hv (Nat.succ_pos m) hjk hp hqc
    rw [show v + (m + 1) - 1 = v + m by omega] at hqc'
    obtain ⟨q₀, r₀, hq₀corr, hqc₀, hle⟩ := ih (by omega) hqcorr hqc'
    exact ⟨q₀, r₀, hq₀corr, hqc₀, le_trans hle (le_of_lt hlt)⟩

/-- **Derived Spread Evolution Theorem** (Section 5.2, lines 531–532): VC jumps preserve clock
spread up to drift `2ρ`, and QC jumps reset spread to at most `Γ - (1 - ρ)u` plus drift. -/
theorem spread_evolution {τ₀ τ Γ₀ : ℝ}
    (hτ₀ : 0 ≤ τ₀) (hτ : τ₀ ≤ τ)
    (hsync₀ : PartialClockSync P E.byzantine Γ₀ (fun p => E.toDriftingTrace.clock p τ₀)) :
    PartialClockSync P E.byzantine
      (max Γ₀ (P.Γ - (1 - E.ρ) * E.u) + 2 * E.ρ * (τ - τ₀))
      (fun p => E.toDriftingTrace.clock p τ) := by
  classical
  let B := max Γ₀ (P.Γ - (1 - E.ρ) * E.u)
  have hΓ₀_le_B : Γ₀ ≤ B := le_max_left _ _
  have hΓu_le_B : P.Γ - (1 - E.ρ) * E.u ≤ B := le_max_right _ _
  let V := (E.nonZeno τ).choose
  let vcSet : ℝ → Finset (Fin P.n × ℕ) := fun t' =>
    (Finset.univ ×ˢ Finset.range V).filter fun qv => ∃ r, E.vcRecv qv.1 qv.2 = some r ∧ r ≤ t'
  have hind : ∀ N : ℕ, ∀ t' : ℝ, τ₀ ≤ t' → t' ≤ τ → (vcSet t').card ≤ N →
      PartialClockSync P E.byzantine (B + 2 * E.ρ * (t' - τ₀))
        (fun p => E.toDriftingTrace.clock p t') := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro t' ht'_lo ht'_hi hcard
      rw [partialClockSync_iff]
      intro p hp
      have ht'0 : 0 ≤ t' := le_trans hτ₀ ht'_lo
      have hbase_step :
          E.toDriftingTrace.clock p t' ≤
            E.toDriftingTrace.clock p τ₀ + (1 + E.ρ) * (t' - τ₀) →
          P.t + 1 ≤ (Finset.univ.filter fun q =>
            q ∉ E.byzantine ∧
              E.toDriftingTrace.clock p t' - (B + 2 * E.ρ * (t' - τ₀)) ≤
                E.toDriftingTrace.clock q t').card := by
        intro hup
        refine le_trans (partialClockSync_iff.mp hsync₀ p hp) (Finset.card_le_card ?_)
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        refine ⟨hq.1, ?_⟩
        have hq_drift := E.clock_drift_lower hq.1 hτ₀ ht'_lo
        have hdiff : 0 ≤ (B - Γ₀) := sub_nonneg.mpr hΓ₀_le_B
        linarith
      rcases E.toDriftingTrace.clock_attained p t' with
          hhw | ⟨v, r, hvc, hr, hclk⟩ | ⟨v, r, hqc, hr, hclk⟩
      · apply hbase_step
        have h1 := E.toDriftingTrace.hwClock_le_clock p τ₀
        have h2 := (E.hhwClock_drift p hp τ₀ t' hτ₀ ht'_lo).2
        linarith
      · by_cases hr_le : r ≤ τ₀
        · apply hbase_step
          have hr0 := (E.hvcRecv_valid p v r hvc).1
          have h1 := E.toDriftingTrace.vc_le_clock hvc hr_le
          have h2 := (E.hhwClock_drift p hp τ₀ t' hτ₀ ht'_lo).2
          linarith
        · push Not at hr_le
          obtain ⟨S_sig, hScard, hSsign⟩ := E.hvc_unforgeable p v r hp hvc
          obtain ⟨q₀, hq₀S, hq₀_corr⟩ := exists_correct_mem_of_card_ge E.hbyz hScard
          obtain ⟨ts, hts0, hts_lt, hq₀view⟩ := hSsign q₀ hq₀S hq₀_corr
          have hv_clock_le : P.viewClock v ≤ E.toDriftingTrace.clock q₀ ts :=
            E.view_eq_some_clock_ge hq₀_corr hq₀view
          have hr_drift : E.hwClock p t' - E.hwClock p r ≤ (1 + E.ρ) * (t' - r) :=
            (E.hhwClock_drift p hp r t' (E.hvcRecv_valid p v r hvc).1 hr).2
          by_cases hts_le : ts ≤ τ₀
          · have hv_τ₀ : P.viewClock v ≤ E.toDriftingTrace.clock q₀ τ₀ :=
              le_trans hv_clock_le (E.clock_mono hq₀_corr hts0 hts_le)
            refine le_trans (partialClockSync_iff.mp hsync₀ q₀ hq₀_corr) (Finset.card_le_card ?_)
            intro q hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            refine ⟨hq.1, ?_⟩
            have hq_drift := E.clock_drift_lower hq.1 hτ₀ ht'_lo
            have hp_up : E.toDriftingTrace.clock p t' ≤
                P.viewClock v + (1 + E.ρ) * (t' - τ₀) := by
              have hle' : (1 + E.ρ) * (t' - r) ≤ (1 + E.ρ) * (t' - τ₀) := by
                nlinarith [E.hρ_nonneg]
              linarith
            linarith
          · push Not at hts_le
            have hv_lt_V : v < V := by
              by_contra hge
              exact absurd ((E.nonZeno τ).choose_spec.1 p v (Nat.le_of_not_lt hge) r hvc)
                (not_lt.mpr (le_trans hr ht'_hi))
            have hsub : vcSet ts ⊆ vcSet t' := by
              intro qv hqv
              simp only [vcSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
                at hqv ⊢
              rcases hqv with ⟨hqv_range, r', hvc', hr'⟩
              exact ⟨hqv_range, r', hvc', le_trans hr' (le_of_lt (lt_of_lt_of_le hts_lt hr))⟩
            have hmem_t' : (p, v) ∈ vcSet t' := by
              simp only [vcSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                Finset.mem_range, true_and]
              exact ⟨hv_lt_V, r, hvc, hr⟩
            have hnmem_ts : (p, v) ∉ vcSet ts := by
              simp only [vcSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                Finset.mem_range, true_and]
              rintro ⟨_, r', hvc', hr'⟩
              rw [hvc] at hvc'; injection hvc' with heq; linarith
            have hcard_lt : (vcSet ts).card < N :=
              lt_of_lt_of_le (Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hnmem_ts (h ▸ hmem_t')⟩)) hcard
            have hsync_ts := ih (vcSet ts).card hcard_lt ts (le_of_lt hts_le)
              (le_trans (le_of_lt (lt_of_lt_of_le hts_lt hr)) ht'_hi) (le_refl _)
            refine le_trans (partialClockSync_iff.mp hsync_ts q₀ hq₀_corr) (Finset.card_le_card ?_)
            intro q hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            refine ⟨hq.1, ?_⟩
            have hq_drift := E.clock_drift_lower hq.1 hts0 (le_of_lt (lt_of_lt_of_le hts_lt hr))
            have hp_up : E.toDriftingTrace.clock p t' ≤
                P.viewClock v + (1 + E.ρ) * (t' - ts) := by
              have hle' : (1 + E.ρ) * (t' - r) ≤ (1 + E.ρ) * (t' - ts) := by
                nlinarith [E.hρ_nonneg]
              linarith
            linarith
      · by_cases hr_le : r ≤ τ₀
        · apply hbase_step
          have hr0 := E.hqcRecv_nonneg p v r hqc
          have h1 := E.toDriftingTrace.qc_le_clock hqc hr_le
          have h2 := (E.hhwClock_drift p hp τ₀ t' hτ₀ ht'_lo).2
          linarith
        · push Not at hr_le
          obtain ⟨t_first, ht_f0, ht_fu, Q, hQcard, hQ⟩ := E.hqc_min_formation_time p v r hp hqc
          have hr_drift : E.hwClock p t' - E.hwClock p r ≤ (1 + E.ρ) * (t' - r) :=
            (E.hhwClock_drift p hp r t' (E.hqcRecv_nonneg p v r hqc) hr).2
          have hp_up : E.toDriftingTrace.clock p t' ≤
              P.viewClock v + P.Γ + (1 + E.ρ) * (t' - r) := by
            rw [hclk, P.viewClock_succ]; linarith
          have hQsub : Q ⊆ Finset.univ.filter fun q =>
              q ∉ E.byzantine ∧
                E.toDriftingTrace.clock p t' - (B + 2 * E.ρ * (t' - τ₀)) ≤
                  E.toDriftingTrace.clock q t' := by
            intro q hq
            obtain ⟨hqcorr, hqview⟩ := hQ q hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hqcorr, ?_⟩
            have hq_clk0 : P.viewClock v ≤ E.toDriftingTrace.clock q t_first :=
              E.view_eq_some_clock_ge hqcorr hqview
            have hq_drift :=
              E.clock_drift_lower hqcorr ht_f0 (by linarith [E.hu_pos] : t_first ≤ t')
            have hcore : P.Γ + (1 + E.ρ) * (t' - r) - (1 - E.ρ) * (t' - t_first) ≤
                (P.Γ - (1 - E.ρ) * E.u) + 2 * E.ρ * (t' - τ₀) := by
              by_cases htf_ge : τ₀ ≤ t_first
              · have h1 : (1 + E.ρ) * (t' - r) ≤ (1 + E.ρ) * (t' - t_first - E.u) := by
                  nlinarith [E.hρ_nonneg]
                have h2 : 2 * E.ρ * (t' - t_first) ≤ 2 * E.ρ * (t' - τ₀) := by
                  nlinarith [E.hρ_nonneg]
                have h3 : (1 - E.ρ) * E.u ≤ (1 + E.ρ) * E.u := by
                  nlinarith [E.hρ_nonneg, E.hu_pos]
                linarith
              · push Not at htf_ge
                have h1 : (1 - E.ρ) * (r - τ₀) ≤ (1 + E.ρ) * (r - τ₀) := by
                  nlinarith [E.hρ_nonneg]
                have h2 : (1 - E.ρ) * E.u ≤ (1 - E.ρ) * (r - t_first) := by
                  nlinarith [E.hρ_lt_one]
                linarith
            linarith
          exact le_trans hQcard (Finset.card_le_card hQsub)
  exact hind (vcSet τ).card τ hτ (le_refl τ) (le_refl _)


end DriftingFeverExecution

end Papers.arxiv_2301_09881

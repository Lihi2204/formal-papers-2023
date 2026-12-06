module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz F. Afra Brito, Marcelo Keese
   Albertini, Bruno A. N. Travençolo, "A Dynamic Data Structure for Representing Timed
   Transitive Closures on Disk", arXiv:2306.13937, https://arxiv.org/abs/2306.13937. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2306_13937.DiskEncoding

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disk-Based TTC Operations: Update, Queries, and Journey Reconstruction

Formalization of Section 4 (`sec:disk-operations`) of Brito, Albertini, and Travençolo,
*"A Dynamic Data Structure for Representing Timed Transitive Closures on Disk"*
(`arXiv:2306.13937`), covering:

* **Algorithm 1 (`alg:1-disk`, Section 4.1)**: `addContactDisk`, supporting non-chronological
  contact insertion with constructive successor updates, its full functional correctness
  (`addContactDisk_correct`), and its $O(n^2 \tau / B)$ worst-case disk-page complexity
  (**Theorem 2**, `the:cost-algb-disk`, `main.tex:495-507`);
* **Section 4.2 Queries**: `canReachDisk` (exact `1`-page access) and `isConnectedDisk`
  ($O(n^2 / B)$ page accesses), with exact semantic correctness;
* **Algorithm 2 (`alg:2-disk`, Section 4.3)**: `reconstructJourneyDisk`, its full
  functional correctness (`reconstructJourneyDisk_correct`, producing a valid simple journey
  of length $< n$ in `[t₁, t₂]` whenever reachable), and its $O(n / B)$ sequential
  disk-page complexity (**Theorem 3**, `main.tex:555-566`).

## Main definitions

* `Papers.arxiv_2306_13937.addContactDisk`: Algorithm 1 (`alg:1-disk`) in `TimeM ℕ`.
* `Papers.arxiv_2306_13937.canReachDisk`: reachability query (`Section 4.2`).
* `Papers.arxiv_2306_13937.isConnectedDisk`: temporal connectivity query (`Section 4.2`).
* `Papers.arxiv_2306_13937.reconstructJourneyDisk`: Algorithm 2 (`alg:2-disk`) in `TimeM ℕ`.

## Main results

* `addContactDisk_correct`: Algorithm 1 preserves `IsValidDiskTTC` under arbitrary
  non-chronological contact insertions.
* `time_addContactDisk_le`, `addContactDisk_costIsBigO`: **Theorem 2** (`the:cost-algb-disk`),
  $O(n^2 \tau / B)$ disk pages.
* `canReachDisk_correct`, `time_canReachDisk`: exact `1`-page reachability query.
* `isConnectedDisk_correct`, `time_isConnectedDisk_le`, `isConnectedDisk_costIsBigO`:
  exact connectivity query in $O(n^2 / B)$ disk pages.
* `reconstructJourneyDisk_correct`: Algorithm 2 reconstructs a valid journey in `[t₁, t₂]`
  iff reachability holds.
* `time_reconstructJourneyDisk_le`, `reconstructJourneyDisk_costIsBigO`: **Theorem 3**
  (`main.tex:555-566`), $O(n / B)$ sequential disk pages.
-/

public section

namespace Papers.arxiv_2306_13937

open Asymptotics Cslib Cslib.Algorithms.Lean Filter

/-! ### Helper Fold over `TimeM ℕ` -/

/-- Monadic fold over a list in `TimeM ℕ`, accumulating page-access costs. -/
@[expose] def foldTimeM {α β : Type*} (f : α → β → TimeM ℕ β) :
    List α → β → TimeM ℕ β
  | [], acc => pure acc
  | x :: xs, acc => do
    let acc' ← f x acc
    foldTimeM f xs acc'

private theorem time_foldTimeM_le {α β : Type*} (f : α → β → TimeM ℕ β) (K : ℕ)
    (hf : ∀ x s, (f x s).time ≤ K) (xs : List α) (init : β) :
    (foldTimeM f xs init).time ≤ xs.length * K := by
  induction xs generalizing init with
  | nil => simp [foldTimeM]
  | cons x xs ih =>
    simp only [foldTimeM, TimeM.time_bind, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := hf x init
    have h2 := ih (f x init).ret
    omega

/-! ### Algorithm 1 (`alg:1-disk`): `add_contact(u, v, t)` -/

/-- Inner `while` loop of Algorithm 1 (lines 8–14, `main.tex:435-444`): walks backward from
departure timestamp `t'` down to `1`, taking componentwise `min` with `tPlus` and breaking as
soon as an adjacency row of `M_out` does not change. -/
@[expose] def updateOutWhile {n τ δ : ℕ} (B : ℕ) (wMinus : Fin n)
    (tPlus : Fin n → WithTop ℕ) : ℕ → DiskTTC n τ δ → TimeM ℕ (DiskTTC n τ δ)
  | 0, D => pure D
  | t' + 1, D => do
    let cur ← D.readAdjOut B wMinus (t' + 1)
    let next : Fin n → WithTop ℕ := fun wPlus ↦ min (cur wPlus) (tPlus wPlus)
    if ∀ wPlus : Fin n, next wPlus = cur wPlus then
      pure D
    else
      let D₁ ← D.writeAdjOut B wMinus (t' + 1) next
      updateOutWhile B wMinus tPlus t' D₁

/-- Inner `while` loop of Algorithm 1 (lines 17–23, `main.tex:450-459`, augmented with
first-successor updates per Section 4.3, `main.tex:520-523`): walks forward from arrival
timestamp `t''` for `steps` iterations up to `τ + δ`, taking componentwise `max` with
`tMinus` (and updating `.succ` whenever `.t` strictly improves) and breaking as soon as an
adjacency row of `M_in` does not change. -/
@[expose] def updateInWhile {n τ δ : ℕ} (B : ℕ) (wPlus : Fin n)
    (tMinus : Fin n → WithBot ℕ × Option (Fin n)) :
    ℕ → ℕ → DiskTTC n τ δ → TimeM ℕ (DiskTTC n τ δ)
  | 0, _, D => pure D
  | steps + 1, t'', D => do
    let cur ← D.readAdjIn B wPlus t''
    let next : Fin n → WithBot ℕ × Option (Fin n) := fun wMinus ↦
      if (cur wMinus).1 < (tMinus wMinus).1 then tMinus wMinus else cur wMinus
    if ∀ wMinus : Fin n, (next wMinus).1 = (cur wMinus).1 then
      pure D
    else
      let D₁ ← D.writeAdjIn B wPlus t'' next
      updateInWhile B wPlus tMinus steps (t'' + 1) D₁

/-- Outer `M_out` loop of Algorithm 1 (lines 6–14, `main.tex:432-445`). -/
@[expose] def updateOutAll {n τ δ : ℕ} (B : ℕ)
    (tMinus : Fin n → WithBot ℕ × Option (Fin n))
    (tPlus : Fin n → WithTop ℕ) (D : DiskTTC n τ δ) : TimeM ℕ (DiskTTC n τ δ) :=
  foldTimeM (fun wMinus acc ↦
    match (tMinus wMinus).1 with
    | ⊥ => pure acc
    | (t₀ : ℕ) => updateOutWhile B wMinus tPlus (min t₀ τ) acc) (List.finRange n) D

/-- Outer `M_in` loop of Algorithm 1 (lines 15–23, `main.tex:447-460`). -/
@[expose] def updateInAll {n τ δ : ℕ} (B : ℕ)
    (tMinus : Fin n → WithBot ℕ × Option (Fin n))
    (tPlus : Fin n → WithTop ℕ) (D : DiskTTC n τ δ) : TimeM ℕ (DiskTTC n τ δ) :=
  foldTimeM (fun wPlus acc ↦
    match tPlus wPlus with
    | ⊤ => pure acc
    | (t₀ : ℕ) =>
      if 1 + δ ≤ t₀ ∧ t₀ ≤ τ + δ then
        updateInWhile B wPlus tMinus (τ + δ + 1 - t₀) t₀ acc
      else
        pure acc) (List.finRange n) D

/-- **Algorithm 1 (`alg:1-disk`, `main.tex:411-463`)**: `add_contact(u, v, t)` on disk,
updating both $M_{\mathrm{out}}$ and successor-augmented $M_{\mathrm{in}}$ while tracking
exact disk-page accesses in `TimeM ℕ`. -/
@[expose] def addContactDisk {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (u v : Fin n) (t : ℕ) : TimeM ℕ (DiskTTC n τ δ) := do
  let cur ← D.readCellOut B u t v
  if cur = ((t + δ : ℕ) : WithTop ℕ) then
    pure D
  else
    let tMinus₀ ← D.readAdjIn B u t
    let tPlus₀ ← D.readAdjOut B v (t + δ)
    let tMinus : Fin n → WithBot ℕ × Option (Fin n) := fun w ↦
      if w = u then ((t : WithBot ℕ), some v) else tMinus₀ w
    let tPlus : Fin n → WithTop ℕ := fun w ↦
      if w = v then ((t + δ : ℕ) : WithTop ℕ) else tPlus₀ w
    let D₁ ← updateOutAll B tMinus tPlus D
    updateInAll B tMinus tPlus D₁

/-! #### Page-Access Analysis of Algorithm 1 (Theorem 2, `the:cost-algb-disk`) -/

private theorem time_updateOutWhile_le {n τ δ : ℕ} {B : ℕ} (hB : 1 ≤ B) (wMinus : Fin n)
    (tPlus : Fin n → WithTop ℕ) (k : ℕ) (D : DiskTTC n τ δ) :
    (updateOutWhile B wMinus tPlus k D).time ≤ k * (2 * (n / B + 2)) := by
  induction k generalizing D with
  | zero => simp [updateOutWhile]
  | succ k ih =>
    unfold updateOutWhile
    simp only [TimeM.time_bind]
    split_ifs
    · simp only [TimeM.time_pure]
      have h1 := DiskTTC.time_readAdjOut_le hB D wMinus (k + 1)
      calc
        (D.readAdjOut B wMinus (k + 1)).time + 0 ≤ n / B + 2 := by omega
        _ ≤ 1 * (2 * (n / B + 2)) := by omega
        _ ≤ (k + 1) * (2 * (n / B + 2)) := Nat.mul_le_mul_right _ (by omega)
    · simp only [TimeM.time_bind]
      have h1 := DiskTTC.time_readAdjOut_le hB D wMinus (k + 1)
      have h2 := DiskTTC.time_writeAdjOut_le hB D wMinus (k + 1)
        (fun wPlus ↦ min ((D.readAdjOut B wMinus (k + 1)).ret wPlus) (tPlus wPlus))
      have h3 := ih (D.writeAdjOut B wMinus (k + 1)
        (fun wPlus ↦ min ((D.readAdjOut B wMinus (k + 1)).ret wPlus) (tPlus wPlus))).ret
      have hmul : (k + 1) * (2 * (n / B + 2)) =
          2 * (n / B + 2) + k * (2 * (n / B + 2)) := by ring
      omega

private theorem time_updateInWhile_le {n τ δ : ℕ} {B : ℕ} (hB : 1 ≤ B) (wPlus : Fin n)
    (tMinus : Fin n → WithBot ℕ × Option (Fin n)) (steps t'' : ℕ) (D : DiskTTC n τ δ) :
    (updateInWhile B wPlus tMinus steps t'' D).time ≤ steps * (2 * (n / B + 2)) := by
  induction steps generalizing t'' D with
  | zero => simp [updateInWhile]
  | succ steps ih =>
    unfold updateInWhile
    simp only [TimeM.time_bind]
    split_ifs
    · simp only [TimeM.time_pure]
      have h1 := DiskTTC.time_readAdjIn_le hB D wPlus t''
      calc
        (D.readAdjIn B wPlus t'').time + 0 ≤ n / B + 2 := by omega
        _ ≤ 1 * (2 * (n / B + 2)) := by omega
        _ ≤ (steps + 1) * (2 * (n / B + 2)) := Nat.mul_le_mul_right _ (by omega)
    · simp only [TimeM.time_bind]
      have h1 := DiskTTC.time_readAdjIn_le hB D wPlus t''
      have h2 := DiskTTC.time_writeAdjIn_le hB D wPlus t''
        (fun wMinus ↦
          if ((D.readAdjIn B wPlus t'').ret wMinus).1 < (tMinus wMinus).1 then tMinus wMinus
          else (D.readAdjIn B wPlus t'').ret wMinus)
      have h3 := ih (t'' + 1) (D.writeAdjIn B wPlus t''
        (fun wMinus ↦
          if ((D.readAdjIn B wPlus t'').ret wMinus).1 < (tMinus wMinus).1 then tMinus wMinus
          else (D.readAdjIn B wPlus t'').ret wMinus)).ret
      have hmul : (steps + 1) * (2 * (n / B + 2)) =
          2 * (n / B + 2) + steps * (2 * (n / B + 2)) := by ring
      omega

/-- Exact worst-case disk-page bound for Algorithm 1 (`the:cost-algb-disk`, `main.tex:495-507`)
for all `n, τ, δ` and page size `B ≥ 1`: at most `1 + (2 + 4 · n · τ) · (n / B + 2)` pages. -/
theorem time_addContactDisk_le {n τ δ B : ℕ} (hB : 1 ≤ B) (D : DiskTTC n τ δ)
    (u v : Fin n) (t : ℕ) :
    (addContactDisk B D u v t).time ≤ 1 + (2 + 4 * n * τ) * (n / B + 2) := by
  unfold addContactDisk
  simp only [TimeM.time_bind, DiskTTC.time_readCellOut]
  split_ifs
  · simp only [TimeM.time_pure]
    omega
  · simp only [TimeM.time_bind]
    have hr1 := DiskTTC.time_readAdjIn_le hB D u t
    have hr2 := DiskTTC.time_readAdjOut_le hB D v (t + δ)
    have hout : ∀ (tMinus : Fin n → WithBot ℕ × Option (Fin n)) (tPlus : Fin n → WithTop ℕ)
        (D₀ : DiskTTC n τ δ),
        (updateOutAll B tMinus tPlus D₀).time ≤ n * (τ * (2 * (n / B + 2))) := by
      intro tMinus tPlus D₀
      unfold updateOutAll
      have hstep : ∀ (wMinus : Fin n) (acc : DiskTTC n τ δ),
          (match (tMinus wMinus).1 with
           | ⊥ => pure acc
           | (t₀ : ℕ) => updateOutWhile B wMinus tPlus (min t₀ τ) acc).time ≤
            τ * (2 * (n / B + 2)) := by
        intro wMinus acc
        cases (tMinus wMinus).1 with
        | bot => simp
        | coe t₀ =>
          exact (time_updateOutWhile_le hB wMinus tPlus (min t₀ τ) acc).trans
            (Nat.mul_le_mul_right _ (Nat.min_le_right t₀ τ))
      simpa [List.length_finRange] using time_foldTimeM_le _ _ hstep (List.finRange n) D₀
    have hin : ∀ (tMinus : Fin n → WithBot ℕ × Option (Fin n)) (tPlus : Fin n → WithTop ℕ)
        (D₀ : DiskTTC n τ δ),
        (updateInAll B tMinus tPlus D₀).time ≤ n * (τ * (2 * (n / B + 2))) := by
      intro tMinus tPlus D₀
      unfold updateInAll
      have hstep : ∀ (wPlus : Fin n) (acc : DiskTTC n τ δ),
          (match tPlus wPlus with
           | ⊤ => pure acc
           | (t₀ : ℕ) =>
             if 1 + δ ≤ t₀ ∧ t₀ ≤ τ + δ then
               updateInWhile B wPlus tMinus (τ + δ + 1 - t₀) t₀ acc
             else pure acc).time ≤ τ * (2 * (n / B + 2)) := by
        intro wPlus acc
        cases tPlus wPlus with
        | top => simp
        | coe t₀ =>
          dsimp only
          split_ifs with h
          · exact (time_updateInWhile_le hB wPlus tMinus (τ + δ + 1 - t₀) t₀ acc).trans
              (Nat.mul_le_mul_right _ (by omega))
          · simp
      simpa [List.length_finRange] using time_foldTimeM_le _ _ hstep (List.finRange n) D₀
    let tMinus : Fin n → WithBot ℕ × Option (Fin n) := fun w ↦
      if w = u then ((t : WithBot ℕ), some v) else (D.readAdjIn B u t).ret w
    let tPlus : Fin n → WithTop ℕ := fun w ↦
      if w = v then ((t + δ : ℕ) : WithTop ℕ) else (D.readAdjOut B v (t + δ)).ret w
    have h1 := hout tMinus tPlus D
    have h2 := hin tMinus tPlus (updateOutAll B tMinus tPlus D).ret
    have hmul : (2 + 4 * n * τ) * (n / B + 2) =
        (n / B + 2) + (n / B + 2) + n * (τ * (2 * (n / B + 2))) +
          n * (τ * (2 * (n / B + 2))) := by ring
    change 1 + ((D.readAdjIn B u t).time + ((D.readAdjOut B v (t + δ)).time +
      ((updateOutAll B tMinus tPlus D).time +
        (updateInAll B tMinus tPlus (updateOutAll B tMinus tPlus D).ret).time))) ≤
      1 + (2 + 4 * n * τ) * (n / B + 2)
    linarith

/-- Explicit constant bound for Algorithm 1 when `1 ≤ B ≤ n` and `1 ≤ τ`: at most
`19 · n² · τ / B` disk pages. -/
theorem time_addContactDisk_le_real {n τ δ B : ℕ} (hB : 1 ≤ B) (hBn : B ≤ n) (hτ : 1 ≤ τ)
    (D : DiskTTC n τ δ) (u v : Fin n) (t : ℕ) :
    ((addContactDisk B D u v t).time : ℝ) ≤ 19 * ((n : ℝ) ^ 2 * (τ : ℝ) / (B : ℝ)) := by
  have h1 : ((addContactDisk B D u v t).time : ℝ) ≤
      ((1 + (2 + 4 * n * τ) * (n / B + 2) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (time_addContactDisk_le hB D u v t)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hn_ge_B : (B : ℝ) ≤ (n : ℝ) := by exact_mod_cast hBn
  have hn_ge_1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := le_trans hB hBn
    exact_mod_cast this
  have hτ_ge_1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hdiv_le : ((n / B : ℕ) : ℝ) ≤ (n : ℝ) / (B : ℝ) := by
    rw [le_div_iff₀ hBpos]
    exact_mod_cast Nat.div_mul_le_self n B
  have hratio_ge_1 : (1 : ℝ) ≤ (n : ℝ) / (B : ℝ) := by
    rw [one_le_div hBpos]
    exact hn_ge_B
  have hnτ_ge_1 : (1 : ℝ) ≤ (n : ℝ) * (τ : ℝ) := by nlinarith
  have hprod_le : (1 : ℝ) ≤ (n : ℝ) ^ 2 * (τ : ℝ) / (B : ℝ) := by
    have : (n : ℝ) ^ 2 * (τ : ℝ) / (B : ℝ) = ((n : ℝ) * (τ : ℝ)) * ((n : ℝ) / (B : ℝ)) := by ring
    rw [this]
    nlinarith
  push_cast at h1
  have hstep1 : ((n / B : ℕ) : ℝ) + 2 ≤ 3 * ((n : ℝ) / (B : ℝ)) := by linarith
  have hstep2 : (2 : ℝ) + 4 * (n : ℝ) * (τ : ℝ) ≤ 6 * ((n : ℝ) * (τ : ℝ)) := by nlinarith
  have hstep3 :
      (2 + 4 * (n : ℝ) * (τ : ℝ)) * (((n / B : ℕ) : ℝ) + 2) ≤
        (6 * ((n : ℝ) * (τ : ℝ))) * (3 * ((n : ℝ) / (B : ℝ))) :=
    mul_le_mul hstep2 hstep1 (by positivity) (by positivity)
  have hident :
      (6 * ((n : ℝ) * (τ : ℝ))) * (3 * ((n : ℝ) / (B : ℝ))) =
        18 * ((n : ℝ) ^ 2 * (τ : ℝ) / (B : ℝ)) := by ring
  linarith

/-- Input bundle for asymptotic disk-page cost of Algorithm 1 at fixed page size `B`. -/
structure AddContactInput where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Lifetime `τ`. -/
  τ : ℕ
  /-- Constant latency `δ`. -/
  δ : ℕ
  /-- Current disk-based TTC state. -/
  state : DiskTTC n τ δ
  /-- Source vertex of the new contact. -/
  u : Fin n
  /-- Destination vertex of the new contact. -/
  v : Fin n
  /-- Timestamp of the new contact. -/
  t : ℕ

/-- **Theorem 2 (`the:cost-algb-disk`, `main.tex:495-507`)**: for every fixed page size
`B ≥ 1`, Algorithm 1 (`add_contact`) accesses $O(n^2 \tau / B)$ pages on disk in the
worst case, expressed via `Cslib.CostIsBigO`. -/
theorem addContactDisk_costIsBigO {B : ℕ} (hB : 1 ≤ B) :
    CostIsBigO (atTop ×ˢ atTop)
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 * (p.2 : ℝ) / (B : ℝ))
      (fun inp : AddContactInput ↦ (inp.n, inp.τ))
      (fun inp : AddContactInput ↦ (addContactDisk B inp.state inp.u inp.v inp.t).time) := by
  refine CostIsBigO.of_le_nat
    (F := fun p : ℕ × ℕ ↦ 1 + (2 + 4 * p.1 * p.2) * (p.1 / B + 2)) ?_ ?_ ?_
  · rintro ⟨n₁, τ₁⟩ ⟨n₂, τ₂⟩ ⟨hn, hτ⟩
    dsimp only at hn hτ ⊢
    have hdiv : n₁ / B ≤ n₂ / B := Nat.div_le_div_right hn
    have h1 : 2 + 4 * n₁ * τ₁ ≤ 2 + 4 * n₂ * τ₂ := by
      have hmul : n₁ * τ₁ ≤ n₂ * τ₂ := Nat.mul_le_mul hn hτ
      have h4 : 4 * (n₁ * τ₁) ≤ 4 * (n₂ * τ₂) := Nat.mul_le_mul_left 4 hmul
      linarith
    have h2 : (2 + 4 * n₁ * τ₁) * (n₁ / B + 2) ≤ (2 + 4 * n₂ * τ₂) * (n₂ / B + 2) :=
      Nat.mul_le_mul h1 (Nat.add_le_add_right hdiv 2)
    linarith
  · refine IsBigO.of_bound 19 ?_
    filter_upwards [(eventually_ge_atTop B).prod_mk (eventually_ge_atTop 1)] with ⟨n, τ⟩ ⟨hBn, hτ⟩
    dsimp only at hBn hτ ⊢
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hn_ge_B : (B : ℝ) ≤ (n : ℝ) := by exact_mod_cast hBn
    have hn_ge_1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := le_trans hB hBn
      exact_mod_cast this
    have hτ_ge_1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
    have hdiv_le : ((n / B : ℕ) : ℝ) ≤ (n : ℝ) / (B : ℝ) := by
      rw [le_div_iff₀ hBpos]
      exact_mod_cast Nat.div_mul_le_self n B
    have hratio_ge_1 : (1 : ℝ) ≤ (n : ℝ) / (B : ℝ) := by
      rw [one_le_div hBpos]
      exact hn_ge_B
    have hnτ_ge_1 : (1 : ℝ) ≤ (n : ℝ) * (τ : ℝ) := by nlinarith
    have hprod_le : (1 : ℝ) ≤ (n : ℝ) ^ 2 * (τ : ℝ) / (B : ℝ) := by
      have : (n : ℝ) ^ 2 * (τ : ℝ) / (B : ℝ) = ((n : ℝ) * (τ : ℝ)) * ((n : ℝ) / (B : ℝ)) := by ring
      rw [this]
      nlinarith
    push_cast
    have hstep1 : ((n / B : ℕ) : ℝ) + 2 ≤ 3 * ((n : ℝ) / (B : ℝ)) := by linarith
    have hstep2 : (2 : ℝ) + 4 * (n : ℝ) * (τ : ℝ) ≤ 6 * ((n : ℝ) * (τ : ℝ)) := by nlinarith
    have hstep3 :
        (2 + 4 * (n : ℝ) * (τ : ℝ)) * (((n / B : ℕ) : ℝ) + 2) ≤
          (6 * ((n : ℝ) * (τ : ℝ))) * (3 * ((n : ℝ) / (B : ℝ))) :=
      mul_le_mul hstep2 hstep1 (by positivity) (by positivity)
    have hident :
        (6 * ((n : ℝ) * (τ : ℝ))) * (3 * ((n : ℝ) / (B : ℝ))) =
          18 * ((n : ℝ) ^ 2 * (τ : ℝ) / (B : ℝ)) := by ring
    linarith
  · intro inp
    exact time_addContactDisk_le hB inp.state inp.u inp.v inp.t

/-! #### Full Functional Correctness of Algorithm 1 -/

private theorem ret_updateOutWhile {n τ δ : ℕ} (B : ℕ) (wMinus : Fin n)
    (tPlus : Fin n → WithTop ℕ) (k : ℕ) (D : DiskTTC n τ δ)
    (hmono : ∀ (wPlus : Fin n) (t₁ t₂ : ℕ), 1 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ k →
      D.outArr wMinus t₁ wPlus ≤ D.outArr wMinus t₂ wPlus) :
    let D' := (updateOutWhile B wMinus tPlus k D).ret
    D'.inTime = D.inTime ∧
    D'.inSucc = D.inSucc ∧
    (∀ u t₁ v, D'.outArr u t₁ v =
      if u = wMinus ∧ 1 ≤ t₁ ∧ t₁ ≤ k then min (D.outArr u t₁ v) (tPlus v)
      else D.outArr u t₁ v) := by
  induction k generalizing D with
  | zero =>
    refine ⟨rfl, rfl, fun u t₁ v ↦ ?_⟩
    simp only [updateOutWhile, TimeM.ret_pure]
    split_ifs with hc
    · omega
    · rfl
  | succ k ih =>
    dsimp only
    unfold updateOutWhile
    simp only [TimeM.ret_bind]
    split_ifs with hno
    · refine ⟨rfl, rfl, fun u t₁ v ↦ ?_⟩
      split_ifs with hc
      · rcases hc with ⟨rfl, h1, hle⟩
        have htop : min (D.outArr u (k + 1) v) (tPlus v) = D.outArr u (k + 1) v := hno v
        have hle_tp : D.outArr u (k + 1) v ≤ tPlus v := min_eq_left_iff.mp htop
        have hle' : D.outArr u t₁ v ≤ tPlus v :=
          le_trans (hmono v t₁ (k + 1) h1 hle le_rfl) hle_tp
        exact (min_eq_left hle').symm
      · rfl
    · let next : Fin n → WithTop ℕ :=
        fun wPlus ↦ min ((D.readAdjOut B wMinus (k + 1)).ret wPlus) (tPlus wPlus)
      let D₁ := (D.writeAdjOut B wMinus (k + 1) next).ret
      have hD₁_eq : ∀ u t₁ v, D₁.outArr u t₁ v =
          if u = wMinus ∧ t₁ = k + 1 then min (D.outArr wMinus (k + 1) v) (tPlus v)
          else D.outArr u t₁ v := by
        intro u t₁ v
        simp only [D₁, DiskTTC.outArr_ret_writeAdjOut, DiskTTC.ret_readAdjOut, next]
      have hmono₁ : ∀ (wPlus : Fin n) (t₁ t₂ : ℕ), 1 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ k →
          D₁.outArr wMinus t₁ wPlus ≤ D₁.outArr wMinus t₂ wPlus := by
        intro wPlus t₁ t₂ h1 h12 h2k
        rw [hD₁_eq, hD₁_eq]
        have hn1 : t₁ ≠ k + 1 := by omega
        have hn2 : t₂ ≠ k + 1 := by omega
        simp only [hn1, hn2, and_false, ↓reduceIte]
        exact hmono wPlus t₁ t₂ h1 h12 (by omega)
      obtain ⟨hInT, hInS, hOut⟩ := ih D₁ hmono₁
      refine ⟨hInT, hInS, fun u t₁ v ↦ ?_⟩
      change (updateOutWhile B wMinus tPlus k D₁).ret.outArr u t₁ v = _
      rw [hOut u t₁ v, hD₁_eq u t₁ v]
      by_cases hu : u = wMinus
      · subst hu
        simp only [true_and]
        split_ifs <;> first | (subst_vars; rfl) | omega
      · simp only [hu, false_and, ↓reduceIte]

private theorem ret_updateInWhile {n τ δ : ℕ} (B : ℕ) (wPlus : Fin n)
    (tMinus : Fin n → WithBot ℕ × Option (Fin n)) (steps t'' : ℕ) (D : DiskTTC n τ δ)
    (hmono : ∀ (wMinus : Fin n) (a b : ℕ), t'' ≤ a → a ≤ b → b < t'' + steps →
      D.inTime wPlus a wMinus ≤ D.inTime wPlus b wMinus) :
    let D' := (updateInWhile B wPlus tMinus steps t'' D).ret
    D'.outArr = D.outArr ∧
    (∀ v a u, D'.inTime v a u =
      if v = wPlus ∧ t'' ≤ a ∧ a < t'' + steps then max (D.inTime v a u) (tMinus u).1
      else D.inTime v a u) ∧
    (∀ v a u,
      (D'.inTime v a u = D.inTime v a u ∧ D'.inSucc v a u = D.inSucc v a u) ∨
      (v = wPlus ∧ t'' ≤ a ∧ a < t'' + steps ∧
        D'.inTime v a u = (tMinus u).1 ∧ D'.inSucc v a u = (tMinus u).2)) := by
  induction steps generalizing t'' D with
  | zero =>
    refine ⟨rfl, fun v a u ↦ ?_, fun v a u ↦ Or.inl ⟨rfl, rfl⟩⟩
    simp [updateInWhile]
  | succ steps ih =>
    dsimp only
    unfold updateInWhile
    simp only [TimeM.ret_bind]
    split_ifs with hno
    · refine ⟨rfl, fun v a u ↦ ?_, fun v a u ↦ Or.inl ⟨rfl, rfl⟩⟩
      split_ifs with hc
      · rcases hc with ⟨rfl, hge, hlt⟩
        have hstep : (if D.inTime v t'' u < (tMinus u).1 then tMinus u
            else (D.inTime v t'' u, D.inSucc v t'' u)).1 = D.inTime v t'' u := hno u
        have hle_tm : (tMinus u).1 ≤ D.inTime v t'' u := by
          by_contra hlt'
          push Not at hlt'
          simp only [hlt', ↓reduceIte] at hstep
          exact ne_of_lt hlt' hstep.symm
        have hle' : (tMinus u).1 ≤ D.inTime v a u :=
          le_trans hle_tm (hmono u t'' a le_rfl hge hlt)
        exact (max_eq_left hle').symm
      · rfl
    · let next : Fin n → WithBot ℕ × Option (Fin n) := fun wMinus ↦
        if ((D.readAdjIn B wPlus t'').ret wMinus).1 < (tMinus wMinus).1 then tMinus wMinus
        else (D.readAdjIn B wPlus t'').ret wMinus
      let D₁ := (D.writeAdjIn B wPlus t'' next).ret
      have hD₁_time : ∀ v a u, D₁.inTime v a u =
          if v = wPlus ∧ a = t'' then max (D.inTime wPlus t'' u) (tMinus u).1
          else D.inTime v a u := by
        intro v a u
        simp only [D₁, DiskTTC.inTime_ret_writeAdjIn, DiskTTC.ret_readAdjIn, next]
        by_cases h1 : v = wPlus ∧ a = t''
        · simp only [h1.1, h1.2, and_self, ↓reduceIte]
          by_cases h2 : D.inTime wPlus t'' u < (tMinus u).1
          · simp only [h2, ↓reduceIte]
            exact (max_eq_right (le_of_lt h2)).symm
          · simp only [h2, ↓reduceIte]
            exact (max_eq_left (not_lt.mp h2)).symm
        · simp [h1]
      have hD₁_succ : ∀ v a u,
          (D₁.inTime v a u = D.inTime v a u ∧ D₁.inSucc v a u = D.inSucc v a u) ∨
          (v = wPlus ∧ a = t'' ∧ D₁.inTime v a u = (tMinus u).1 ∧
            D₁.inSucc v a u = (tMinus u).2) := by
        intro v a u
        simp only [D₁, DiskTTC.inTime_ret_writeAdjIn, DiskTTC.inSucc_ret_writeAdjIn,
          DiskTTC.ret_readAdjIn, next]
        by_cases h1 : v = wPlus ∧ a = t''
        · by_cases h2 : D.inTime wPlus t'' u < (tMinus u).1
          · exact Or.inr ⟨h1.1, h1.2, by simp [h1, h2], by simp [h1, h2]⟩
          · exact Or.inl ⟨by simp [h1, h2], by simp [h1, h2]⟩
        · exact Or.inl ⟨by simp [h1], by simp [h1]⟩
      have hmono₁ : ∀ (wMinus : Fin n) (a b : ℕ), t'' + 1 ≤ a → a ≤ b →
          b < t'' + 1 + steps → D₁.inTime wPlus a wMinus ≤ D₁.inTime wPlus b wMinus := by
        intro wMinus a b h1 hab hb
        rw [hD₁_time, hD₁_time]
        have hn1 : a ≠ t'' := by omega
        have hn2 : b ≠ t'' := by omega
        simp only [hn1, hn2, and_false, ↓reduceIte]
        exact hmono wMinus a b (by omega) hab (by omega)
      obtain ⟨hOut, hInT, hInS⟩ := ih (t'' + 1) D₁ hmono₁
      refine ⟨hOut, fun v a u ↦ ?_, fun v a u ↦ ?_⟩
      · change (updateInWhile B wPlus tMinus steps (t'' + 1) D₁).ret.inTime v a u = _
        rw [hInT v a u, hD₁_time v a u]
        by_cases hv : v = wPlus
        · subst hv
          simp only [true_and]
          split_ifs <;> first | (subst_vars; rfl) | omega
        · simp only [hv, false_and, ↓reduceIte]
      · change ((updateInWhile B wPlus tMinus steps (t'' + 1) D₁).ret.inTime v a u =
            D.inTime v a u ∧
          (updateInWhile B wPlus tMinus steps (t'' + 1) D₁).ret.inSucc v a u =
            D.inSucc v a u) ∨ _
        rcases hInS v a u with ⟨h1, h2⟩ | ⟨hv, hge, hlt, h1, h2⟩
        · rcases hD₁_succ v a u with ⟨h3, h4⟩ | ⟨hv, ha, h3, h4⟩
          · exact Or.inl ⟨h1.trans h3, h2.trans h4⟩
          · exact Or.inr ⟨hv, by omega, by omega, h1.trans h3, h2.trans h4⟩
        · exact Or.inr ⟨hv, by omega, by omega, h1, h2⟩

private theorem ret_fold_updateOut {n τ δ : ℕ} (B : ℕ)
    (tMinus : Fin n → WithBot ℕ × Option (Fin n)) (tPlus : Fin n → WithTop ℕ)
    (ws : List (Fin n)) (D : DiskTTC n τ δ)
    (hmono : ∀ (wMinus wPlus : Fin n) (t₁ t₂ : ℕ), 1 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ τ →
      D.outArr wMinus t₁ wPlus ≤ D.outArr wMinus t₂ wPlus) :
    let f : Fin n → DiskTTC n τ δ → TimeM ℕ (DiskTTC n τ δ) := fun wMinus acc ↦
      match (tMinus wMinus).1 with
      | ⊥ => pure acc
      | (t₀ : ℕ) => updateOutWhile B wMinus tPlus (min t₀ τ) acc
    let D' := (foldTimeM f ws D).ret
    D'.inTime = D.inTime ∧
    D'.inSucc = D.inSucc ∧
    (∀ u t₁ v, D'.outArr u t₁ v =
      if u ∈ ws ∧ 1 ≤ t₁ ∧ t₁ ≤ τ ∧ ((t₁ : ℕ) : WithBot ℕ) ≤ (tMinus u).1 then
        min (D.outArr u t₁ v) (tPlus v)
      else D.outArr u t₁ v) := by
  induction ws generalizing D with
  | nil =>
    refine ⟨rfl, rfl, fun u t₁ v ↦ ?_⟩
    simp [foldTimeM]
  | cons w ws ih =>
    dsimp only
    let f : Fin n → DiskTTC n τ δ → TimeM ℕ (DiskTTC n τ δ) := fun wMinus acc ↦
      match (tMinus wMinus).1 with
      | ⊥ => pure acc
      | (t₀ : ℕ) => updateOutWhile B wMinus tPlus (min t₀ τ) acc
    let D₁ := (f w D).ret
    have hD₁ : D₁.inTime = D.inTime ∧ D₁.inSucc = D.inSucc ∧
        ∀ u t₁ v, D₁.outArr u t₁ v =
          if u = w ∧ 1 ≤ t₁ ∧ t₁ ≤ τ ∧ ((t₁ : ℕ) : WithBot ℕ) ≤ (tMinus u).1 then
            min (D.outArr u t₁ v) (tPlus v)
          else D.outArr u t₁ v := by
      cases htm : (tMinus w).1 with
      | bot =>
        refine ⟨by simp [D₁, f, htm], by simp [D₁, f, htm], fun u t₁ v ↦ ?_⟩
        simp only [D₁, f, htm, TimeM.ret_pure]
        split_ifs with hc
        · rcases hc with ⟨rfl, _, _, hle⟩
          rw [htm] at hle
          simp at hle
        · rfl
      | coe t₀ =>
        have hstep := ret_updateOutWhile B w tPlus (min t₀ τ) D
          (fun wPlus t₁ t₂ h1 h12 h2le ↦
            hmono w wPlus t₁ t₂ h1 h12 (le_trans h2le (Nat.min_le_right _ _)))
        simp only [D₁, f, htm]
        refine ⟨hstep.1, hstep.2.1, fun u t₁ v ↦ ?_⟩
        rw [hstep.2.2 u t₁ v]
        by_cases hu : u = w
        · subst hu
          have hle_iff : ((t₁ : ℕ) : WithBot ℕ) ≤ WithBot.some t₀ ↔ t₁ ≤ t₀ := WithBot.coe_le_coe
          split_ifs with h1 h2 h3
          · rfl
          · exfalso
            apply h2
            refine ⟨rfl, h1.2.1, le_trans h1.2.2 (Nat.min_le_right _ _), ?_⟩
            rw [htm]
            exact hle_iff.mpr (le_trans h1.2.2 (Nat.min_le_left _ _))
          · exfalso
            apply h1
            have hle := h3.2.2.2
            rw [htm] at hle
            exact ⟨rfl, h3.2.1, le_min (hle_iff.mp hle) h3.2.2.1⟩
          · rfl
        · have h1 : ¬ (u = w ∧ 1 ≤ t₁ ∧ t₁ ≤ min t₀ τ) := fun h ↦ hu h.1
          have h2 : ¬ (u = w ∧ 1 ≤ t₁ ∧ t₁ ≤ τ ∧ ((t₁ : ℕ) : WithBot ℕ) ≤ (tMinus u).1) :=
            fun h ↦ hu h.1
          simp only [h1, h2, ↓reduceIte]
    have hmono₁ : ∀ (wMinus wPlus : Fin n) (t₁ t₂ : ℕ), 1 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ τ →
        D₁.outArr wMinus t₁ wPlus ≤ D₁.outArr wMinus t₂ wPlus := by
      intro wMinus wPlus t₁ t₂ h1 h12 h2τ
      rw [hD₁.2.2, hD₁.2.2]
      split_ifs with hc1 hc2 hc2
      · exact min_le_min (hmono wMinus wPlus t₁ t₂ h1 h12 h2τ) le_rfl
      · exact le_trans (min_le_left _ _) (hmono wMinus wPlus t₁ t₂ h1 h12 h2τ)
      · exfalso
        apply hc1
        exact ⟨hc2.1, h1, le_trans h12 h2τ, le_trans (Nat.cast_le.mpr h12) hc2.2.2.2⟩
      · exact hmono wMinus wPlus t₁ t₂ h1 h12 h2τ
    obtain ⟨hInT, hInS, hOut⟩ := ih D₁ hmono₁
    refine ⟨hInT.trans hD₁.1, hInS.trans hD₁.2.1, fun u t₁ v ↦ ?_⟩
    change (foldTimeM f ws D₁).ret.outArr u t₁ v = _
    rw [hOut u t₁ v, hD₁.2.2 u t₁ v]
    by_cases hA : u ∈ ws ∧ 1 ≤ t₁ ∧ t₁ ≤ τ ∧ ((t₁ : ℕ) : WithBot ℕ) ≤ (tMinus u).1
    · have hC : u ∈ w :: ws ∧ 1 ≤ t₁ ∧ t₁ ≤ τ ∧ ((t₁ : ℕ) : WithBot ℕ) ≤ (tMinus u).1 :=
        ⟨List.mem_cons_of_mem _ hA.1, hA.2⟩
      split_ifs
      · rw [min_assoc, min_self]
      · rfl
    · by_cases hB : u = w ∧ 1 ≤ t₁ ∧ t₁ ≤ τ ∧ ((t₁ : ℕ) : WithBot ℕ) ≤ (tMinus u).1
      · have hC : u ∈ w :: ws ∧ 1 ≤ t₁ ∧ t₁ ≤ τ ∧ ((t₁ : ℕ) : WithBot ℕ) ≤ (tMinus u).1 :=
          ⟨hB.1 ▸ List.mem_cons_self, hB.2⟩
        split_ifs
        rfl
      · have hC : ¬ (u ∈ w :: ws ∧ 1 ≤ t₁ ∧ t₁ ≤ τ ∧
            ((t₁ : ℕ) : WithBot ℕ) ≤ (tMinus u).1) := by
          simp only [List.mem_cons]; tauto
        split_ifs
        rfl

private theorem ret_fold_updateIn {n τ δ : ℕ} (B : ℕ)
    (tMinus : Fin n → WithBot ℕ × Option (Fin n)) (tPlus : Fin n → WithTop ℕ)
    (htp_bounds : ∀ wPlus (t₀ : ℕ), tPlus wPlus = (t₀ : WithTop ℕ) → 1 + δ ≤ t₀ ∧ t₀ ≤ τ + δ)
    (ws : List (Fin n)) (D : DiskTTC n τ δ)
    (hmono : ∀ (wPlus wMinus : Fin n) (a b : ℕ), 1 + δ ≤ a → a ≤ b → b ≤ τ + δ →
      D.inTime wPlus a wMinus ≤ D.inTime wPlus b wMinus) :
    let f : Fin n → DiskTTC n τ δ → TimeM ℕ (DiskTTC n τ δ) := fun wPlus acc ↦
      match tPlus wPlus with
      | ⊤ => pure acc
      | (t₀ : ℕ) =>
        if 1 + δ ≤ t₀ ∧ t₀ ≤ τ + δ then
          updateInWhile B wPlus tMinus (τ + δ + 1 - t₀) t₀ acc
        else pure acc
    let D' := (foldTimeM f ws D).ret
    D'.outArr = D.outArr ∧
    (∀ v a u, D'.inTime v a u =
      if v ∈ ws ∧ a ≤ τ + δ ∧ tPlus v ≤ (a : WithTop ℕ) then
        max (D.inTime v a u) (tMinus u).1
      else D.inTime v a u) ∧
    (∀ v a u,
      (D'.inTime v a u = D.inTime v a u ∧ D'.inSucc v a u = D.inSucc v a u) ∨
      (v ∈ ws ∧ a ≤ τ + δ ∧ tPlus v ≤ (a : WithTop ℕ) ∧
        D'.inTime v a u = (tMinus u).1 ∧ D'.inSucc v a u = (tMinus u).2)) := by
  induction ws generalizing D with
  | nil =>
    refine ⟨rfl, fun v a u ↦ ?_, fun v a u ↦ Or.inl ⟨rfl, rfl⟩⟩
    simp [foldTimeM]
  | cons w ws ih =>
    dsimp only
    let f : Fin n → DiskTTC n τ δ → TimeM ℕ (DiskTTC n τ δ) := fun wPlus acc ↦
      match tPlus wPlus with
      | ⊤ => pure acc
      | (t₀ : ℕ) =>
        if 1 + δ ≤ t₀ ∧ t₀ ≤ τ + δ then
          updateInWhile B wPlus tMinus (τ + δ + 1 - t₀) t₀ acc
        else pure acc
    let D₁ := (f w D).ret
    have hD₁ : D₁.outArr = D.outArr ∧
        (∀ v a u, D₁.inTime v a u =
          if v = w ∧ a ≤ τ + δ ∧ tPlus v ≤ (a : WithTop ℕ) then
            max (D.inTime v a u) (tMinus u).1
          else D.inTime v a u) ∧
        (∀ v a u,
          (D₁.inTime v a u = D.inTime v a u ∧ D₁.inSucc v a u = D.inSucc v a u) ∨
          (v = w ∧ a ≤ τ + δ ∧ tPlus v ≤ (a : WithTop ℕ) ∧
            D₁.inTime v a u = (tMinus u).1 ∧ D₁.inSucc v a u = (tMinus u).2)) := by
      cases htp : tPlus w with
      | top =>
        refine ⟨by simp [D₁, f, htp], fun v a u ↦ ?_, fun v a u ↦ Or.inl ⟨by simp [D₁, f, htp],
          by simp [D₁, f, htp]⟩⟩
        simp only [D₁, f, htp, TimeM.ret_pure]
        split_ifs with hc
        · rcases hc with ⟨rfl, _, hle⟩
          rw [htp] at hle
          simp at hle
        · rfl
      | coe t₀ =>
        have hbd := htp_bounds w t₀ htp
        have hstep := ret_updateInWhile B w tMinus (τ + δ + 1 - t₀) t₀ D
          (fun wMinus a b h1 hab hb ↦ hmono w wMinus a b (by omega) hab (by omega))
        simp only [D₁, f, htp, hbd, and_self, ↓reduceIte]
        refine ⟨hstep.1, fun v a u ↦ ?_, fun v a u ↦ ?_⟩
        · rw [hstep.2.1 v a u]
          by_cases hv : v = w
          · subst hv
            have hle_iff : WithTop.some t₀ ≤ (a : WithTop ℕ) ↔ t₀ ≤ a := WithTop.coe_le_coe
            split_ifs with h1 h2 h3
            · rfl
            · exfalso
              apply h2
              refine ⟨rfl, by omega, ?_⟩
              rw [htp]
              exact hle_iff.mpr h1.2.1
            · exfalso
              apply h1
              have hle := h3.2.2
              rw [htp] at hle
              have hge := hle_iff.mp hle
              exact ⟨rfl, hge, by omega⟩
            · rfl
          · have h1 : ¬ (v = w ∧ t₀ ≤ a ∧ a < t₀ + (τ + δ + 1 - t₀)) := fun h ↦ hv h.1
            have h2 : ¬ (v = w ∧ a ≤ τ + δ ∧ tPlus v ≤ (a : WithTop ℕ)) := fun h ↦ hv h.1
            simp only [h1, h2, ↓reduceIte]
        · rcases hstep.2.2 v a u with hsame | ⟨rfl, hge, hlt, h1, h2⟩
          · exact Or.inl hsame
          · refine Or.inr ⟨rfl, by omega, ?_, h1, h2⟩
            rw [htp]
            exact WithTop.coe_le_coe.mpr hge
    have hmono₁ : ∀ (wPlus wMinus : Fin n) (a b : ℕ), 1 + δ ≤ a → a ≤ b → b ≤ τ + δ →
        D₁.inTime wPlus a wMinus ≤ D₁.inTime wPlus b wMinus := by
      intro wPlus wMinus a b h1 hab hb
      rw [hD₁.2.1, hD₁.2.1]
      split_ifs with hc1 hc2 hc2
      · exact max_le_max (hmono wPlus wMinus a b h1 hab hb) le_rfl
      · exfalso
        apply hc2
        exact ⟨hc1.1, hb, le_trans hc1.2.2 (Nat.cast_le.mpr hab)⟩
      · exact le_trans (hmono wPlus wMinus a b h1 hab hb) (le_max_left _ _)
      · exact hmono wPlus wMinus a b h1 hab hb
    obtain ⟨hOut, hInT, hInS⟩ := ih D₁ hmono₁
    refine ⟨hOut.trans hD₁.1, fun v a u ↦ ?_, fun v a u ↦ ?_⟩
    · change (foldTimeM f ws D₁).ret.inTime v a u = _
      rw [hInT v a u, hD₁.2.1 v a u]
      by_cases hA : v ∈ ws ∧ a ≤ τ + δ ∧ tPlus v ≤ (a : WithTop ℕ)
      · have hC : v ∈ w :: ws ∧ a ≤ τ + δ ∧ tPlus v ≤ (a : WithTop ℕ) :=
          ⟨List.mem_cons_of_mem _ hA.1, hA.2⟩
        split_ifs
        · rw [max_assoc, max_self]
        · rfl
      · by_cases hB : v = w ∧ a ≤ τ + δ ∧ tPlus v ≤ (a : WithTop ℕ)
        · have hC : v ∈ w :: ws ∧ a ≤ τ + δ ∧ tPlus v ≤ (a : WithTop ℕ) :=
            ⟨hB.1 ▸ List.mem_cons_self, hB.2⟩
          split_ifs
          rfl
        · have hC : ¬ (v ∈ w :: ws ∧ a ≤ τ + δ ∧ tPlus v ≤ (a : WithTop ℕ)) := by
            simp only [List.mem_cons]; tauto
          split_ifs
          rfl
    · change ((foldTimeM f ws D₁).ret.inTime v a u = D.inTime v a u ∧
        (foldTimeM f ws D₁).ret.inSucc v a u = D.inSucc v a u) ∨ _
      rcases hInS v a u with ⟨h1, h2⟩ | ⟨hmem, ha, htp, h1, h2⟩
      · rcases hD₁.2.2 v a u with ⟨h3, h4⟩ | ⟨rfl, ha, htp, h3, h4⟩
        · exact Or.inl ⟨h1.trans h3, h2.trans h4⟩
        · exact Or.inr ⟨List.mem_cons_self, ha, htp, h1.trans h3, h2.trans h4⟩
      · exact Or.inr ⟨List.mem_cons_of_mem _ hmem, ha, htp, h1, h2⟩

/-- **Full functional correctness of Algorithm 1 (`alg:1-disk`)**: given a valid `DiskTTC` for
`G` with positive latency `1 ≤ G.latency` and a timestamp `1 ≤ t ≤ G.lifetime`, running
`addContactDisk B D u v t` produces a valid `DiskTTC` for `G.addContact u v t`, preserving
both `M_out`, `M_in`, and the constructive first-successor invariant for arbitrary
non-chronological contact insertions. -/
theorem addContactDisk_correct {n : ℕ} {G : TemporalGraph (Fin n)}
    {D : DiskTTC n G.lifetime G.latency} (hD : IsValidDiskTTC G D)
    (hδ : 1 ≤ G.latency) {u v : Fin n} {t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ G.lifetime) (B : ℕ) :
    IsValidDiskTTC (G.addContact u v t) (addContactDisk B D u v t).ret := by
  unfold addContactDisk
  simp only [TimeM.ret_bind]
  split_ifs with hpresent
  · -- Contact `(u, v, t)` is already in `G`, so `G.addContact u v t` has the same contacts.
    have hc : G.HasContact ⟨u, v, t⟩ := (hD.outArr_eq_add_latency_iff hδ u v ht₁).mp hpresent
    have hreach_eq : ∀ a b t₁ t₂,
        CanReach (G.addContact u v t) a b t₁ t₂ ↔ CanReach G a b t₁ t₂ := by
      intro a b t₁ t₂
      constructor
      · rintro ⟨J, hJ, hd, ha⟩
        have hJG : IsJourney G a b J := by
          clear hd ha
          induction hJ with
          | single hs =>
            rw [G.hasContact_addContact_iff ht₁ ht₂] at hs
            rcases hs with hG | heq
            · exact IsJourney.single hG
            · exact IsJourney.single (heq ▸ hc)
          | cons hs _ hstep ih =>
            rw [G.hasContact_addContact_iff ht₁ ht₂] at hs
            rcases hs with hG | heq
            · exact IsJourney.cons hG ih hstep
            · exact IsJourney.cons (heq ▸ hc) ih hstep
        exact ⟨J, hJG, hd, ha⟩
      · exact CanReach.mono_addContact
    refine ⟨fun a b t₁ h1 t₂ ↦ ?_, fun b t₂ ht₂' a t₁ ↦ ?_, fun b t₂ ht₂' a t₁ heq ↦ ?_⟩
    · exact (hD.out_spec a b h1 t₂).trans (hreach_eq a b t₁ t₂).symm
    · exact (hD.in_spec b ht₂' a t₁).trans (hreach_eq a b t₁ t₂).symm
    · rcases hD.succ_spec b ht₂' a t₁ heq with ⟨w, hsucc, J, hJ, hdep, harr, hhead⟩
      exact ⟨w, hsucc, J, hJ.mono_addContact, hdep, harr, hhead⟩
  · -- Contact `(u, v, t)` is new; analyze `tMinus`, `tPlus`, `updateOutAll`, `updateInAll`.
    let tMinus : Fin n → WithBot ℕ × Option (Fin n) := fun w ↦
      if w = u then ((t : WithBot ℕ), some v) else (D.inTime u t w, D.inSucc u t w)
    let tPlus : Fin n → WithTop ℕ := fun w ↦
      if w = v then ((t + G.latency : ℕ) : WithTop ℕ) else D.outArr v (t + G.latency) w
    have ht_le_end : t ≤ G.lifetime + G.latency := by omega
    have htm_iff : ∀ (a : Fin n) (t₁ : ℕ),
        ((t₁ : ℕ) : WithBot ℕ) ≤ (tMinus a).1 ↔ (a = u ∧ t₁ ≤ t) ∨ CanReach G a u t₁ t := by
      intro a t₁
      by_cases ha : a = u
      · subst ha
        simp only [tMinus, ↓reduceIte, true_and]
        have hle_iff : ((t₁ : ℕ) : WithBot ℕ) ≤ (t : WithBot ℕ) ↔ t₁ ≤ t := by
          exact_mod_cast Iff.rfl
        rw [hle_iff]
        constructor
        · intro h
          exact Or.inl h
        · rintro (h | ⟨J, hJ, hdep, harr⟩)
          · exact h
          · have h1 := hJ.departure_add_latency_le_arrival
            omega
      · simp only [tMinus, ha, ↓reduceIte, false_and, false_or]
        exact hD.in_spec u ht_le_end a t₁
    have htp_iff : ∀ (b : Fin n) (t₂ : ℕ),
        tPlus b ≤ (t₂ : WithTop ℕ) ↔ (b = v ∧ t + G.latency ≤ t₂) ∨
          CanReach G v b (t + G.latency) t₂ := by
      intro b t₂
      by_cases hb : b = v
      · subst hb
        simp only [tPlus, ↓reduceIte, true_and]
        have hle_iff : ((t + G.latency : ℕ) : WithTop ℕ) ≤ (t₂ : WithTop ℕ) ↔
            t + G.latency ≤ t₂ := by
          exact_mod_cast Iff.rfl
        rw [hle_iff]
        constructor
        · intro h
          exact Or.inl h
        · rintro (h | ⟨J, hJ, hdep, harr⟩)
          · exact h
          · have h1 := hJ.departure_add_latency_le_arrival
            omega
      · simp only [tPlus, hb, ↓reduceIte, false_and, false_or]
        exact hD.out_spec v b (by omega) t₂
    have htp_bounds : ∀ (wPlus : Fin n) (t₀ : ℕ),
        tPlus wPlus = (t₀ : WithTop ℕ) → 1 + G.latency ≤ t₀ ∧ t₀ ≤ G.lifetime + G.latency := by
      intro wPlus t₀ h
      by_cases hw : wPlus = v
      · subst hw
        simp only [tPlus, ↓reduceIte] at h
        have heq : t + G.latency = t₀ := by exact_mod_cast h
        omega
      · simp only [tPlus, hw, ↓reduceIte] at h
        have h1 := hD.add_latency_le_of_outArr_eq (by omega) h
        have h2 := hD.le_lifetime_add_latency_of_outArr_eq (by omega) h
        omega
    let D₁ := (updateOutAll B tMinus tPlus D).ret
    let D₂ := (updateInAll B tMinus tPlus D₁).ret
    have hD₁ := ret_fold_updateOut B tMinus tPlus (List.finRange n) D
      (fun wMinus wPlus t₁ t₂ h1 h12 _ ↦ hD.outArr_mono wMinus wPlus h1 h12)
    have hD₁_inTime : D₁.inTime = D.inTime := hD₁.1
    have hD₁_inSucc : D₁.inSucc = D.inSucc := hD₁.2.1
    have hD₁_outArr : ∀ a t₁ b, D₁.outArr a t₁ b =
        if 1 ≤ t₁ ∧ t₁ ≤ G.lifetime ∧ ((t₁ : ℕ) : WithBot ℕ) ≤ (tMinus a).1 then
          min (D.outArr a t₁ b) (tPlus b)
        else D.outArr a t₁ b := by
      intro a t₁ b
      simpa [D₁, updateOutAll, List.mem_finRange] using hD₁.2.2 a t₁ b
    have hD₂ := ret_fold_updateIn B tMinus tPlus htp_bounds (List.finRange n) D₁
      (fun wPlus wMinus a b _ hab hb ↦ by
        rw [hD₁_inTime]
        exact hD.inTime_mono wPlus wMinus hab hb)
    have hD₂_outArr : D₂.outArr = D₁.outArr := hD₂.1
    have hD₂_inTime : ∀ b t₂ a, D₂.inTime b t₂ a =
        if t₂ ≤ G.lifetime + G.latency ∧ tPlus b ≤ (t₂ : WithTop ℕ) then
          max (D.inTime b t₂ a) (tMinus a).1
        else D.inTime b t₂ a := by
      intro b t₂ a
      simpa [D₂, updateInAll, List.mem_finRange, hD₁_inTime] using hD₂.2.1 b t₂ a
    have hD₂_succ : ∀ b t₂ a,
        (D₂.inTime b t₂ a = D.inTime b t₂ a ∧ D₂.inSucc b t₂ a = D.inSucc b t₂ a) ∨
        (t₂ ≤ G.lifetime + G.latency ∧ tPlus b ≤ (t₂ : WithTop ℕ) ∧
          D₂.inTime b t₂ a = (tMinus a).1 ∧ D₂.inSucc b t₂ a = (tMinus a).2) := by
      intro b t₂ a
      simpa [D₂, updateInAll, List.mem_finRange, hD₁_inTime, hD₁_inSucc] using hD₂.2.2 b t₂ a
    -- Verify the three fields of `IsValidDiskTTC (G.addContact u v t) D₂`.
    change IsValidDiskTTC (G.addContact u v t) D₂
    refine ⟨?_, ?_, ?_⟩
    · -- `out_spec`
      intro a b t₁ h1 t₂
      rw [hD₂_outArr, hD₁_outArr a t₁ b, canReach_addContact_iff G hδ ht₁ ht₂]
      split_ifs with hcond
      · rw [min_le_iff, hD.out_spec a b h1 t₂, htp_iff b t₂]
        have hpre : (a = u ∧ t₁ ≤ t) ∨ CanReach G a u t₁ t := (htm_iff a t₁).mp hcond.2.2
        tauto
      · rw [hD.out_spec a b h1 t₂]
        have hnpre : ¬ ((a = u ∧ t₁ ≤ t) ∨ CanReach G a u t₁ t) := by
          intro hpre
          apply hcond
          have hle_tm : ((t₁ : ℕ) : WithBot ℕ) ≤ (tMinus a).1 := (htm_iff a t₁).mpr hpre
          have hle_life : t₁ ≤ G.lifetime := by
            rcases hpre with ⟨_, hle⟩ | ⟨J, hJ, hdep, _⟩
            · exact le_trans hle ht₂
            · exact le_trans hdep hJ.departure_le_lifetime
          exact ⟨h1, hle_life, hle_tm⟩
        tauto
    · -- `in_spec`
      intro b t₂ ht₂' a t₁
      rw [hD₂_inTime b t₂ a, canReach_addContact_iff G hδ ht₁ ht₂]
      split_ifs with hcond
      · rw [le_max_iff, hD.in_spec b ht₂' a t₁, htm_iff a t₁]
        have hsuf : (b = v ∧ t + G.latency ≤ t₂) ∨ CanReach G v b (t + G.latency) t₂ :=
          (htp_iff b t₂).mp hcond.2
        tauto
      · rw [hD.in_spec b ht₂' a t₁]
        have hnsuf : ¬ ((b = v ∧ t + G.latency ≤ t₂) ∨ CanReach G v b (t + G.latency) t₂) := by
          intro hsuf
          apply hcond
          exact ⟨ht₂', (htp_iff b t₂).mpr hsuf⟩
        tauto
    · -- `succ_spec`
      intro b t₂ ht₂' a t₁ heq
      rcases hD₂_succ b t₂ a with ⟨hT, hS⟩ | ⟨_, htp, hT, hS⟩
      · have hold : D.inTime b t₂ a = (t₁ : WithBot ℕ) := hT.symm.trans heq
        rcases hD.succ_spec b ht₂' a t₁ hold with ⟨w, hw, J, hJ, hdep, harr, hhead⟩
        exact ⟨w, hS.trans hw, J, hJ.mono_addContact, hdep, harr, hhead⟩
      · have htm_eq : (tMinus a).1 = (t₁ : WithBot ℕ) := hT.symm.trans heq
        have hsuf : (b = v ∧ t + G.latency ≤ t₂) ∨ CanReach G v b (t + G.latency) t₂ :=
          (htp_iff b t₂).mp htp
        have hcontact : (G.addContact u v t).HasContact ⟨u, v, t⟩ :=
          (G.hasContact_addContact_iff ht₁ ht₂ _).mpr (Or.inr rfl)
        by_cases ha : a = u
        · subst a
          simp only [tMinus, ↓reduceIte] at htm_eq hS
          have ht1_eq : t = t₁ := WithBot.coe_injective htm_eq
          subst ht1_eq
          refine ⟨v, hS, ?_⟩
          rcases hsuf with ⟨hb, hle⟩ | ⟨J₂, hJ₂, hdep₂, harr₂⟩
          · subst b
            exact ⟨[⟨u, v, t⟩], IsJourney.single hcontact, rfl, hle, rfl⟩
          · refine ⟨⟨u, v, t⟩ :: J₂,
              IsJourney.cons hcontact hJ₂.mono_addContact hdep₂, rfl, ?_, rfl⟩
            rwa [journeyArrival_cons_of_ne_nil _ _ hJ₂.ne_nil]
        · simp only [tMinus, ha, ↓reduceIte] at htm_eq hS
          rcases hD.succ_spec u ht_le_end a t₁ htm_eq with ⟨w, hw, J₁, hJ₁, hdep₁, harr₁, hhead₁⟩
          refine ⟨w, hS.trans hw, ?_⟩
          rcases hsuf with ⟨hb, hle⟩ | ⟨J₂, hJ₂, hdep₂, harr₂⟩
          · subst b
            have hJ₁' : IsJourney (G.addContact u v t) a u J₁ := hJ₁.mono_addContact
            have htriv : IsJourney (G.addContact u v t) u v [⟨u, v, t⟩] :=
              IsJourney.single hcontact
            have hJ₁₂ : IsJourney (G.addContact u v t) a v (J₁ ++ [⟨u, v, t⟩]) :=
              hJ₁'.append htriv harr₁
            refine ⟨J₁ ++ [⟨u, v, t⟩], hJ₁₂, ?_, ?_, ?_⟩
            · rwa [journeyDeparture_append_of_ne_nil hJ₁.ne_nil]
            · simpa [journeyArrival_append_of_ne_nil _ _ (List.cons_ne_nil _ _)] using hle
            · cases J₁ with
              | nil => exact absurd rfl hJ₁.ne_nil
              | cons c cs => simpa using hhead₁
          · have hmid : IsJourney (G.addContact u v t) u b (⟨u, v, t⟩ :: J₂) :=
              IsJourney.cons hcontact hJ₂.mono_addContact hdep₂
            refine ⟨J₁ ++ (⟨u, v, t⟩ :: J₂), hJ₁.mono_addContact.append hmid harr₁, ?_, ?_, ?_⟩
            · rwa [journeyDeparture_append_of_ne_nil hJ₁.ne_nil]
            · rw [journeyArrival_append_of_ne_nil _ _ (List.cons_ne_nil _ _),
                journeyArrival_cons_of_ne_nil _ _ hJ₂.ne_nil]
              exact harr₂
            · cases J₁ with
              | nil => exact absurd rfl hJ₁.ne_nil
              | cons c cs => simpa using hhead₁

/-- Iterated non-chronological contact insertion starting from any valid `(G, D)`. -/
@[expose] def addContactsDisk {n τ δ : ℕ} (B : ℕ) (cs : List (Contact (Fin n)))
    (D : DiskTTC n τ δ) : TimeM ℕ (DiskTTC n τ δ) :=
  foldTimeM (fun c acc ↦ addContactDisk B acc c.src c.dst c.time) cs D

/-- Iterated contact insertion into a temporal graph. -/
@[expose] def addContactsGraph {V : Type*} [DecidableEq V] (cs : List (Contact V))
    (G : TemporalGraph V) : TemporalGraph V :=
  cs.foldl (fun acc c ↦ acc.addContact c.src c.dst c.time) G

/-- Adding zero contacts leaves the temporal graph unchanged. -/
@[simp]
theorem addContactsGraph_nil {V : Type*} [DecidableEq V] (G : TemporalGraph V) :
    addContactsGraph [] G = G := rfl

/-- Adding a cons list of contacts inserts the head contact first, then the tail. -/
@[simp]
theorem addContactsGraph_cons {V : Type*} [DecidableEq V] (c : Contact V)
    (cs : List (Contact V)) (G : TemporalGraph V) :
    addContactsGraph (c :: cs) G = addContactsGraph cs (G.addContact c.src c.dst c.time) := rfl

/-- Iterated contact insertion preserves the lifetime of `G`. -/
@[simp]
theorem lifetime_addContactsGraph {V : Type*} [DecidableEq V] (cs : List (Contact V))
    (G : TemporalGraph V) : (addContactsGraph cs G).lifetime = G.lifetime := by
  induction cs generalizing G with
  | nil => rfl
  | cons c cs ih => simpa using ih (G.addContact c.src c.dst c.time)

/-- Iterated contact insertion preserves the latency of `G`. -/
@[simp]
theorem latency_addContactsGraph {V : Type*} [DecidableEq V] (cs : List (Contact V))
    (G : TemporalGraph V) : (addContactsGraph cs G).latency = G.latency := by
  induction cs generalizing G with
  | nil => rfl
  | cons c cs ih => simpa using ih (G.addContact c.src c.dst c.time)

/-- Iterated non-chronological insertion preserves `IsValidDiskTTC`. -/
theorem addContactsDisk_correct {n : ℕ} {G : TemporalGraph (Fin n)}
    {D : DiskTTC n G.lifetime G.latency} (hD : IsValidDiskTTC G D)
    (hδ : 1 ≤ G.latency) (cs : List (Contact (Fin n)))
    (hcs : ∀ c ∈ cs, 1 ≤ c.time ∧ c.time ≤ G.lifetime) (B : ℕ) :
    let G' := addContactsGraph cs G
    ∃ hτ : G'.lifetime = G.lifetime, ∃ hδ' : G'.latency = G.latency,
      IsValidDiskTTC G' (hτ ▸ hδ' ▸ (addContactsDisk B cs D).ret) := by
  induction cs generalizing G D with
  | nil =>
    exact ⟨rfl, rfl, hD⟩
  | cons c cs ih =>
    have hc := hcs c List.mem_cons_self
    have hD₁ := addContactDisk_correct hD hδ (u := c.src) (v := c.dst) hc.1 hc.2 B
    have hcs' : ∀ x ∈ cs, 1 ≤ x.time ∧ x.time ≤ (G.addContact c.src c.dst c.time).lifetime :=
      fun x hx ↦ hcs x (List.mem_cons_of_mem _ hx)
    simpa [addContactsDisk, addContactsGraph, foldTimeM] using ih hD₁ hδ hcs'

/-! ### Section 4.2: Reachability and Connectivity Queries -/

/-- `can_reach(u, v, t₁, t₂)` (Section 4.2, `main.tex:512`): reads a single cell
`M_out[u, t₁, v]` from disk and tests whether it is `≤ t₂`. -/
@[expose] def canReachDisk {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (u v : Fin n) (t₁ t₂ : ℕ) : TimeM ℕ Bool := do
  let arr ← D.readCellOut B u t₁ v
  pure (decide (arr ≤ (t₂ : WithTop ℕ)))

/-- `canReachDisk` accesses exactly `1` page on disk (`main.tex:512`). -/
@[simp]
theorem time_canReachDisk {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (u v : Fin n) (t₁ t₂ : ℕ) :
    (canReachDisk B D u v t₁ t₂).time = 1 := by
  cases D
  simp [canReachDisk]

/-- Exact functional correctness of `canReachDisk` (Section 4.2, `main.tex:512`). -/
theorem canReachDisk_correct {n : ℕ} {G : TemporalGraph (Fin n)}
    {D : DiskTTC n G.lifetime G.latency} (hD : IsValidDiskTTC G D)
    (B : ℕ) (u v : Fin n) {t₁ : ℕ} (ht₁ : 1 ≤ t₁) (t₂ : ℕ) :
    (canReachDisk B D u v t₁ t₂).ret = true ↔ CanReach G u v t₁ t₂ := by
  unfold canReachDisk
  simp only [TimeM.ret_bind, TimeM.ret_pure, DiskTTC.ret_readCellOut]
  exact decide_eq_true_iff.trans (hD.out_spec u v ht₁ t₂)

/-- Helper loop for `is_connected(t₁, t₂)` scanning origin vertices in `us` with early exit
as soon as a vertex fails to reach some destination within `[t₁, t₂]`. -/
@[expose] def isConnectedLoop {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ) (t₁ t₂ : ℕ) :
    List (Fin n) → TimeM ℕ Bool
  | [] => pure true
  | u :: us => do
    let row ← D.readAdjOut B u t₁
    if ∀ v : Fin n, row v ≤ (t₂ : WithTop ℕ) then
      isConnectedLoop B D t₁ t₂ us
    else
      pure false

/-- `is_connected(t₁, t₂)` (Section 4.2, `main.tex:513-515`): checks whether all vertices
can reach each other within `[t₁, t₂]` by scanning adjacency rows of `M_out`. -/
@[expose] def isConnectedDisk {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (t₁ t₂ : ℕ) : TimeM ℕ Bool :=
  isConnectedLoop B D t₁ t₂ (List.finRange n)

private theorem time_isConnectedLoop_le {n τ δ B : ℕ} (hB : 1 ≤ B) (D : DiskTTC n τ δ)
    (t₁ t₂ : ℕ) (us : List (Fin n)) :
    (isConnectedLoop B D t₁ t₂ us).time ≤ us.length * (n / B + 2) := by
  induction us with
  | nil => simp [isConnectedLoop]
  | cons u us ih =>
    unfold isConnectedLoop
    simp only [TimeM.time_bind, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hr := DiskTTC.time_readAdjOut_le hB D u t₁
    split_ifs
    · omega
    · simp only [TimeM.time_pure]
      omega

private theorem ret_isConnectedLoop_iff {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (t₁ t₂ : ℕ) (us : List (Fin n)) :
    (isConnectedLoop B D t₁ t₂ us).ret = true ↔
      ∀ u ∈ us, ∀ v : Fin n, D.outArr u t₁ v ≤ (t₂ : WithTop ℕ) := by
  induction us with
  | nil => simp [isConnectedLoop]
  | cons u us ih =>
    unfold isConnectedLoop
    simp only [TimeM.ret_bind, List.mem_cons]
    split_ifs with h
    · rw [ih]
      constructor
      · intro hrest x hx v
        rcases hx with rfl | hmem
        · exact h v
        · exact hrest x hmem v
      · intro hall x hx v
        exact hall x (Or.inr hx) v
    · simp only [TimeM.ret_pure, Bool.false_eq_true, false_iff]
      intro hall
      exact h fun v ↦ hall u (Or.inl rfl) v

/-- Exact worst-case disk-page bound for `is_connected` (Section 4.2, `main.tex:515`):
at most `n · (n / B + 2)` pages. -/
theorem time_isConnectedDisk_le {n τ δ B : ℕ} (hB : 1 ≤ B) (D : DiskTTC n τ δ) (t₁ t₂ : ℕ) :
    (isConnectedDisk B D t₁ t₂).time ≤ n * (n / B + 2) := by
  simpa [isConnectedDisk, List.length_finRange] using
    time_isConnectedLoop_le hB D t₁ t₂ (List.finRange n)

private theorem nat_div_add_const_le_real {n B c : ℕ} (hB : 1 ≤ B) (hBn : B ≤ n) :
    ((n / B : ℕ) : ℝ) + (c : ℝ) ≤ ((c + 1 : ℕ) : ℝ) * ((n : ℝ) / (B : ℝ)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hdiv_le : ((n / B : ℕ) : ℝ) ≤ (n : ℝ) / (B : ℝ) := by
    rw [le_div_iff₀ hBpos]
    exact_mod_cast Nat.div_mul_le_self n B
  have hratio : (1 : ℝ) ≤ (n : ℝ) / (B : ℝ) := by
    rw [one_le_div hBpos]
    exact_mod_cast hBn
  push_cast
  nlinarith

/-- Exact functional correctness of `isConnectedDisk` (Section 4.2, `main.tex:513-514`). -/
theorem isConnectedDisk_correct {n : ℕ} {G : TemporalGraph (Fin n)}
    {D : DiskTTC n G.lifetime G.latency} (hD : IsValidDiskTTC G D)
    (B : ℕ) {t₁ : ℕ} (ht₁ : 1 ≤ t₁) (t₂ : ℕ) :
    (isConnectedDisk B D t₁ t₂).ret = true ↔ IsTemporallyConnected G t₁ t₂ := by
  unfold isConnectedDisk
  rw [isTemporallyConnected_iff, ret_isConnectedLoop_iff]
  simp [List.mem_finRange, hD.out_spec _ _ ht₁ t₂]

/-- Input bundle for asymptotic disk-page cost of `is_connected` at fixed page size `B`. -/
structure IsConnectedInput where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Lifetime `τ`. -/
  τ : ℕ
  /-- Constant latency `δ`. -/
  δ : ℕ
  /-- Current disk-based TTC state. -/
  state : DiskTTC n τ δ
  /-- Start of query interval. -/
  t₁ : ℕ
  /-- End of query interval. -/
  t₂ : ℕ

/-- Asymptotic $O(n^2 / B)$ page-access bound for `is_connected` (Section 4.2, `main.tex:515`). -/
theorem isConnectedDisk_costIsBigO {B : ℕ} (hB : 1 ≤ B) :
    CostIsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ 2 / (B : ℝ))
      (fun inp : IsConnectedInput ↦ inp.n)
      (fun inp : IsConnectedInput ↦ (isConnectedDisk B inp.state inp.t₁ inp.t₂).time) := by
  refine CostIsBigO.of_le_nat (F := fun n ↦ n * (n / B + 2)) ?_ ?_ ?_
  · intro n₁ n₂ h
    exact Nat.mul_le_mul h (Nat.add_le_add_right (Nat.div_le_div_right h) 2)
  · refine IsBigO.of_bound 3 ?_
    filter_upwards [eventually_ge_atTop B] with n hBn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h1 : ((n / B : ℕ) : ℝ) + 2 ≤ 3 * ((n : ℝ) / (B : ℝ)) := by
      simpa using nat_div_add_const_le_real (c := 2) hB hBn
    push_cast
    have h2 : (n : ℝ) * (((n / B : ℕ) : ℝ) + 2) ≤ (n : ℝ) * (3 * ((n : ℝ) / (B : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [show (n : ℝ) * (3 * ((n : ℝ) / (B : ℝ))) = 3 * ((n : ℝ) ^ 2 / (B : ℝ)) by ring]
  · intro inp
    exact time_isConnectedDisk_le hB inp.state inp.t₁ inp.t₂

/-! ### Algorithm 2 (`alg:2-disk`): `reconstruct_journey(u, v, t₁, t₂)` & Theorem 3 -/

/-- In-memory reconstruction loop of Algorithm 2 (lines 6–10, `main.tex:544-549`): follows
`(inRow curr).t` and `(inRow curr).succ` until reaching `v`, using `fuel` bounded by `n` and
issuing zero additional disk accesses. -/
@[expose] def reconstructLoop {n : ℕ}
    (inRow : Fin n → WithBot ℕ × Option (Fin n)) (v : Fin n) :
    ℕ → Fin n → List (Contact (Fin n))
  | 0, _ => []
  | fuel + 1, curr =>
    if curr = v then []
    else
      match inRow curr with
      | ((tMinus : ℕ), some nextSucc) =>
        ⟨curr, nextSucc, tMinus⟩ :: reconstructLoop inRow v fuel nextSucc
      | _ => []

/-- **Algorithm 2 (`alg:2-disk`, `main.tex:534-553`)**: `reconstruct_journey(u, v, t₁, t₂)`,
reading `M_out[u, t₁, v]` (1 page), and if `≤ t₂`, reading `M_in[v, t⁺, ·]` sequentially
once ($O(n/B)$ pages) and unfolding the journey in main memory. -/
@[expose] def reconstructJourneyDisk {n τ δ : ℕ} (B : ℕ) (D : DiskTTC n τ δ)
    (u v : Fin n) (t₁ t₂ : ℕ) : TimeM ℕ (List (Contact (Fin n))) := do
  let tPlus ← D.readCellOut B u t₁ v
  match tPlus with
  | ⊤ => pure []
  | (arr : ℕ) =>
    if arr ≤ t₂ then
      let inRow ← D.readAdjIn B v arr
      pure (reconstructLoop inRow v n u)
    else
      pure []

/-- Exact worst-case disk-page bound for Algorithm 2 (`main.tex:555-566`): accesses at most
`n / B + 3` disk pages (`1` page for `read_cell`, plus at most `n / B + 2` sequential pages
for the single `read_adjacency` call). -/
theorem time_reconstructJourneyDisk_le {n τ δ B : ℕ} (hB : 1 ≤ B) (D : DiskTTC n τ δ)
    (u v : Fin n) (t₁ t₂ : ℕ) :
    (reconstructJourneyDisk B D u v t₁ t₂).time ≤ n / B + 3 := by
  unfold reconstructJourneyDisk
  simp only [TimeM.time_bind, DiskTTC.time_readCellOut]
  cases h : D.outArr u t₁ v with
  | top =>
    simp only [DiskTTC.ret_readCellOut, h, TimeM.time_pure]
    have := Nat.zero_le (n / B)
    linarith
  | coe arr =>
    simp only [DiskTTC.ret_readCellOut, h]
    split_ifs
    · simp only [TimeM.time_bind, TimeM.time_pure]
      have hr := DiskTTC.time_readAdjIn_le hB D v arr
      linarith
    · simp only [TimeM.time_pure]
      have := Nat.zero_le (n / B)
      linarith

/-- Explicit constant bound for Algorithm 2 when `1 ≤ B ≤ n`: at most `4 · n / B` pages. -/
theorem time_reconstructJourneyDisk_le_real {n τ δ B : ℕ} (hB : 1 ≤ B) (hBn : B ≤ n)
    (D : DiskTTC n τ δ) (u v : Fin n) (t₁ t₂ : ℕ) :
    ((reconstructJourneyDisk B D u v t₁ t₂).time : ℝ) ≤ 4 * ((n : ℝ) / (B : ℝ)) := by
  have h1 : ((reconstructJourneyDisk B D u v t₁ t₂).time : ℝ) ≤ ((n / B + 3 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (time_reconstructJourneyDisk_le hB D u v t₁ t₂)
  have h2 : ((n / B : ℕ) : ℝ) + 3 ≤ 4 * ((n : ℝ) / (B : ℝ)) := by
    simpa using nat_div_add_const_le_real (c := 3) hB hBn
  push_cast at h1
  linarith

/-- Input bundle for asymptotic disk-page cost of Algorithm 2 at fixed page size `B`. -/
structure ReconstructJourneyInput where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Lifetime `τ`. -/
  τ : ℕ
  /-- Constant latency `δ`. -/
  δ : ℕ
  /-- Current disk-based TTC state. -/
  state : DiskTTC n τ δ
  /-- Source vertex. -/
  u : Fin n
  /-- Destination vertex. -/
  v : Fin n
  /-- Start of query interval. -/
  t₁ : ℕ
  /-- End of query interval. -/
  t₂ : ℕ

/-- **Theorem 3 (`main.tex:555-566`)**: for every fixed page size `B ≥ 1`, Algorithm 2
(`reconstruct_journey`) sequentially accesses $O(n / B)$ pages on disk, expressed via
`Cslib.CostIsBigO`. -/
theorem reconstructJourneyDisk_costIsBigO {B : ℕ} (hB : 1 ≤ B) :
    CostIsBigO atTop (fun n : ℕ ↦ (n : ℝ) / (B : ℝ))
      (fun inp : ReconstructJourneyInput ↦ inp.n)
      (fun inp : ReconstructJourneyInput ↦
        (reconstructJourneyDisk B inp.state inp.u inp.v inp.t₁ inp.t₂).time) := by
  refine CostIsBigO.of_le_nat (F := fun n ↦ n / B + 3) ?_ ?_ ?_
  · intro n₁ n₂ h
    exact Nat.add_le_add_right (Nat.div_le_div_right h) 3
  · refine IsBigO.of_bound 4 ?_
    filter_upwards [eventually_ge_atTop B] with n hBn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h2 : ((n / B : ℕ) : ℝ) + 3 ≤ 4 * ((n : ℝ) / (B : ℝ)) := by
      simpa using nat_div_add_const_le_real (c := 3) hB hBn
    push_cast
    linarith
  · intro inp
    exact time_reconstructJourneyDisk_le hB inp.state inp.u inp.v inp.t₁ inp.t₂

/-! #### Full Functional Correctness of Algorithm 2 -/

private theorem reconstructLoop_correct {n : ℕ} {G : TemporalGraph (Fin n)}
    {D : DiskTTC n G.lifetime G.latency} (hD : IsValidDiskTTC G D)
    (hδ : 1 ≤ G.latency) {v : Fin n} {arr : ℕ} (harr_le : arr ≤ G.lifetime + G.latency) :
    ∀ (fuel : ℕ) (curr : Fin n) (t₀ : ℕ),
      curr ≠ v →
      D.inTime v arr curr = (t₀ : WithBot ℕ) →
      (Finset.univ.filter (fun w : Fin n ↦ w ≠ v ∧ (t₀ : WithBot ℕ) ≤ D.inTime v arr w)).card ≤
        fuel →
      let inRow : Fin n → WithBot ℕ × Option (Fin n) := fun w ↦ (D.inTime v arr w, D.inSucc v arr w)
      let J := reconstructLoop inRow v fuel curr
      IsJourney G curr v J ∧ journeyDeparture J = t₀ ∧ journeyArrival G.latency J ≤ arr ∧
        J.length ≤ fuel ∧ (∀ c ∈ J, D.inTime v arr c.src = (c.time : WithBot ℕ)) ∧
        (J.map Contact.src ++ [v]).Nodup := by
  intro fuel
  induction fuel with
  | zero =>
    intro curr t₀ hne heq hcard
    exfalso
    have hmem : curr ∈ Finset.univ.filter
        (fun w : Fin n ↦ w ≠ v ∧ (t₀ : WithBot ℕ) ≤ D.inTime v arr w) := by
      simp [hne, heq]
    have hpos : 0 < (Finset.univ.filter
        (fun w : Fin n ↦ w ≠ v ∧ (t₀ : WithBot ℕ) ≤ D.inTime v arr w)).card :=
      Finset.card_pos.mpr ⟨curr, hmem⟩
    omega
  | succ fuel ih =>
    intro curr t₀ hne heq hcard
    dsimp only
    rcases hD.succ_spec v harr_le curr t₀ heq with ⟨w, hw_succ, J₀, hJ₀, hdep₀, harr₀, hhead₀⟩
    have hcontact : G.HasContact ⟨curr, w, t₀⟩ := by
      cases hJ₀ with
      | single hc =>
        simp only [journeyDeparture_cons] at hdep₀
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead₀
        subst hdep₀ hhead₀
        exact hc
      | cons hc _ _ =>
        simp only [journeyDeparture_cons] at hdep₀
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead₀
        subst hdep₀ hhead₀
        exact hc
    unfold reconstructLoop
    simp only [hne, ↓reduceIte, heq, hw_succ]
    by_cases hwv : w = v
    · subst w
      have hnil : reconstructLoop (fun x ↦ (D.inTime v arr x, D.inSucc v arr x)) v fuel v = [] := by
        cases fuel with
        | zero => rfl
        | succ m => simp [reconstructLoop]
      rw [hnil]
      have harr_le' : t₀ + G.latency ≤ arr :=
        le_trans (hdep₀ ▸ hJ₀.departure_add_latency_le_arrival) harr₀
      refine ⟨IsJourney.single hcontact, rfl, harr_le', by simp, ?_, ?_⟩
      · simp [heq]
      · simp [hne]
    · -- `w ≠ v`, so `J₀` has a nonempty tail from `w` to `v` departing at `≥ t₀ + δ`.
      have htail_reach : CanReach G w v (t₀ + G.latency) arr := by
        cases hJ₀ with
        | single _ =>
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead₀
          exact absurd hhead₀.symm hwv
        | cons _ hJ_tail hstep =>
          simp only [journeyDeparture_cons] at hdep₀
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead₀
          rw [journeyArrival_cons_of_ne_nil G.latency _ hJ_tail.ne_nil] at harr₀
          subst hdep₀ hhead₀
          exact ⟨_, hJ_tail, hstep, harr₀⟩
      have hle_next : ((t₀ + G.latency : ℕ) : WithBot ℕ) ≤ D.inTime v arr w :=
        (hD.in_spec v harr_le w (t₀ + G.latency)).mpr htail_reach
      cases hnext : D.inTime v arr w with
      | bot =>
        rw [hnext] at hle_next
        simp at hle_next
      | coe t₁' =>
        rw [hnext] at hle_next
        have hle_next' : t₀ + G.latency ≤ t₁' := WithBot.coe_le_coe.mp hle_next
        have hlt_time : t₀ < t₁' := by omega
        let S₀ := Finset.univ.filter (fun x : Fin n ↦ x ≠ v ∧ (t₀ : WithBot ℕ) ≤ D.inTime v arr x)
        let S₁ := Finset.univ.filter (fun x : Fin n ↦ x ≠ v ∧ (t₁' : WithBot ℕ) ≤ D.inTime v arr x)
        have hss : S₁ ⊂ S₀ := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨curr, ?_, ?_⟩
            · simp [S₀, hne, heq]
            · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, heq]
              intro hle_c
              have : t₁' ≤ t₀ := WithBot.coe_le_coe.mp hle_c.2
              omega
          · intro x hx
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hx.1, le_trans (Nat.cast_le.mpr (le_of_lt hlt_time)) hx.2⟩
        have hcard₀ : S₀.card ≤ fuel + 1 := hcard
        have hcard₁ : S₁.card ≤ fuel := by
          have hlt := Finset.card_lt_card hss
          omega
        obtain ⟨hJ_rec, hdep_rec, harr_rec, hlen_rec, hmem_rec, hnodup_rec⟩ :=
          ih w t₁' hwv hnext hcard₁
        refine ⟨IsJourney.cons hcontact hJ_rec (hdep_rec.symm ▸ hle_next'), rfl, ?_, ?_, ?_, ?_⟩
        · rwa [journeyArrival_cons_of_ne_nil G.latency _ hJ_rec.ne_nil]
        · simp only [List.length_cons]
          omega
        · simp only [List.mem_cons]
          rintro c (rfl | hc)
          · exact heq
          · exact hmem_rec c hc
        · simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_append,
            List.mem_map, List.mem_singleton, not_or, not_exists, not_and]
          refine ⟨⟨?_, hne⟩, hnodup_rec⟩
          intro c hc hsrc
          have htime_eq : ((c.time : ℕ) : WithBot ℕ) = (t₀ : WithBot ℕ) := by
            rw [← hmem_rec c hc, hsrc, heq]
          have hc_eq : c.time = t₀ := WithBot.coe_injective htime_eq
          have hle_c := hJ_rec.departure_le_time_of_mem hc
          rw [hdep_rec, hc_eq] at hle_c
          omega

/-- **Full functional correctness of Algorithm 2 (`alg:2-disk`, `main.tex:534-553`)**:
for a valid `DiskTTC` of `G` with `1 ≤ G.latency`, `u ≠ v`, and `1 ≤ t₁`:
* if `u` cannot reach `v` within `[t₁, t₂]`, `reconstructJourneyDisk` returns `[]`;
* if `u` can reach `v` within `[t₁, t₂]`, `reconstructJourneyDisk` returns a nonempty valid
  vertex-simple journey `J` from `u` to `v` in `G` with `t₁ ≤ departure J`, `arrival J ≤ t₂`,
  `J.length ≤ n`, and `(J.map Contact.src ++ [v]).Nodup`. -/
theorem reconstructJourneyDisk_correct {n : ℕ} {G : TemporalGraph (Fin n)}
    {D : DiskTTC n G.lifetime G.latency} (hD : IsValidDiskTTC G D)
    (hδ : 1 ≤ G.latency) (B : ℕ) {u v : Fin n} (huv : u ≠ v) {t₁ : ℕ} (ht₁ : 1 ≤ t₁) (t₂ : ℕ) :
    let J := (reconstructJourneyDisk B D u v t₁ t₂).ret
    (¬ CanReach G u v t₁ t₂ → J = []) ∧
    (CanReach G u v t₁ t₂ →
      IsJourney G u v J ∧ t₁ ≤ journeyDeparture J ∧ journeyArrival G.latency J ≤ t₂ ∧
        J.length ≤ n ∧ (J.map Contact.src ++ [v]).Nodup) := by
  dsimp only
  unfold reconstructJourneyDisk
  simp only [TimeM.ret_bind, DiskTTC.ret_readCellOut]
  cases h : D.outArr u t₁ v with
  | top =>
    simp only [TimeM.ret_pure]
    constructor
    · intro _; trivial
    · intro hreach
      have hle := (hD.out_spec u v ht₁ t₂).mpr hreach
      rw [h] at hle
      simp at hle
  | coe arr =>
    by_cases hle : arr ≤ t₂
    · simp only [hle, ↓reduceIte, TimeM.ret_bind, DiskTTC.ret_readAdjIn, TimeM.ret_pure]
      have hreach_arr : CanReach G u v t₁ arr := (hD.out_spec u v ht₁ arr).mp (h ▸ le_rfl)
      have hreach_t2 : CanReach G u v t₁ t₂ := hreach_arr.mono_interval le_rfl hle
      constructor
      · intro hnr
        exact absurd hreach_t2 hnr
      · intro _
        have harr_le : arr ≤ G.lifetime + G.latency :=
          hD.le_lifetime_add_latency_of_outArr_eq ht₁ h
        have htm_ge : (t₁ : WithBot ℕ) ≤ D.inTime v arr u :=
          (hD.in_spec v harr_le u t₁).mpr hreach_arr
        cases htm : D.inTime v arr u with
        | bot =>
          rw [htm] at htm_ge
          simp at htm_ge
        | coe t₀ =>
          rw [htm] at htm_ge
          have htm_ge' : t₁ ≤ t₀ := WithBot.coe_le_coe.mp htm_ge
          have hcard : (Finset.univ.filter
              (fun w : Fin n ↦ w ≠ v ∧ (t₀ : WithBot ℕ) ≤ D.inTime v arr w)).card ≤ n := by
            calc
              (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin n)).card :=
                Finset.card_filter_le _ _
              _ = n := Fintype.card_fin n
          obtain ⟨hJ, hdep, harrJ, hlen, _, hnodup⟩ :=
            reconstructLoop_correct hD hδ harr_le n u t₀ huv htm hcard
          exact ⟨hJ, hdep ▸ htm_ge', le_trans harrJ hle, hlen, hnodup⟩
    · simp only [hle, ↓reduceIte, TimeM.ret_pure]
      constructor
      · intro _; trivial
      · intro hreach
        have hle' := (hD.out_spec u v ht₁ t₂).mpr hreach
        rw [h] at hle'
        have hle'' : arr ≤ t₂ := WithTop.coe_le_coe.mp hle'
        exact absurd hle'' hle

end Papers.arxiv_2306_13937

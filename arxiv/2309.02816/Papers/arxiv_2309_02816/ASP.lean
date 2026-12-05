module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Solving the recoverable robust shortest path problem in DAGs", arXiv:2309.02816,
   https://arxiv.org/abs/2309.02816. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2309_02816.ASPTree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arc series-parallel DP algorithms (Algorithms 1 & 2) and Theorem 3

This module formalizes Section 2.3 of Marcel Jackiewicz, Adam Kasperski, and Pawel Zielinski,
*"Solving the recoverable robust shortest path problem in DAGs"* (`arXiv:2309.02816`,
`main.tex` lines 273–434):

- Exact DP table specifications matching equations `\label{locost}` (`ASPTree.IsLocost`),
  `\label{upcost}` (`ASPTree.IsUpcost`), and `\label{optcost}` (`ASPTree.IsOptcost`).
- `aspLeafInit` (`main.tex` lines 305–309), **Algorithm 1** `aspParallelStep` (`\label{parallel}`,
  lines 327–345), **Algorithm 2** `aspSeriesStep` (`\label{series}`, lines 346–362), and bottom-up
  tree DP `aspDP` / `solveRecSPASP` in `Cslib.Algorithms.Lean.TimeM ℕ`.
- `theorem_asp_recSP` and `theorem_asp_recSP_isBigO` (**Theorem 3**, lines 365–368): solves
  `Rec SP` with `Φ(X, k)` in an ASP multidigraph in `O(|A| k^2)` elementary operations under
  standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_02816

open Cslib Cslib.Algorithms.Lean

namespace ASPTree

/-! ### Equations (3), (4), (5) -/

section Specs

variable {W : Type*} [LinearOrder W] [AddCommMonoid W]

/-- Equation (3) (`\label{locost}`, `main.tex` line 276): `val` is the minimum `C`-cost of a
`source`–`sink` path in `G_t`. -/
def IsLocost (t : ASPTree) (C : t.Arc → W) (val : W) : Prop :=
  IsLeast { w : W | ∃ X, t.toMultidigraph.IsDipath t.source t.sink X ∧
    Multidigraph.pathCost C X = w } val

theorem isLocost_iff (t : ASPTree) (C : t.Arc → W) (val : W) :
    IsLocost t C val ↔
      IsLeast { w : W | ∃ X, t.toMultidigraph.IsDipath t.source t.sink X ∧
        Multidigraph.pathCost C X = w } val := by
  rfl

/-- Equation (4) (`\label{upcost}`, `main.tex` lines 284–289): `val : WithTop W` is the minimum
`cBar`-cost of a `source`–`sink` path in `G_t` using **exactly `l` arcs** (or `⊤` if none). -/
def IsUpcost (t : ASPTree) (cBar : t.Arc → W) (l : ℕ) (val : WithTop W) : Prop :=
  IsMinCost { w : W | ∃ Y, t.toMultidigraph.IsDipath t.source t.sink Y ∧ Y.length = l ∧
    Multidigraph.pathCost cBar Y = w } val

theorem isUpcost_iff (t : ASPTree) (cBar : t.Arc → W) (l : ℕ) (val : WithTop W) :
    IsUpcost t cBar l val ↔
      IsMinCost { w : W | ∃ Y, t.toMultidigraph.IsDipath t.source t.sink Y ∧ Y.length = l ∧
        Multidigraph.pathCost cBar Y = w } val := by
  rfl

/-- Equation (5) (`\label{optcost}`, `main.tex` lines 296–303): `val : WithTop W` is the minimum
combined cost `∑_{e ∈ X} C_e + ∑_{e ∈ Y} cBar_e` over `X, Y ∈ Φ_{G_t}` with `|Y \ X| = l`
(or `⊤` if none). -/
def IsOptcost (t : ASPTree) (C cBar : t.Arc → W) (l : ℕ) (val : WithTop W) : Prop :=
  IsMinCost { w : W | ∃ X Y, t.toMultidigraph.IsDipath t.source t.sink X ∧
    t.toMultidigraph.IsDipath t.source t.sink Y ∧
    Multidigraph.recoveryDiff X Y = l ∧
    Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y = w } val

theorem isOptcost_iff (t : ASPTree) (C cBar : t.Arc → W) (l : ℕ) (val : WithTop W) :
    IsOptcost t C cBar l val ↔
      IsMinCost { w : W | ∃ X Y, t.toMultidigraph.IsDipath t.source t.sink X ∧
        t.toMultidigraph.IsDipath t.source t.sink Y ∧
        Multidigraph.recoveryDiff X Y = l ∧
        Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y = w } val := by
  rfl

/-- The three DP quantities stored at each node `σ` of the binary decomposition tree `𝒯`
(`main.tex`, lines 273–304). -/
structure ASPTable (W : Type*) (k : ℕ) where
  /-- `C_{G_σ}`: shortest `source`–`sink` path cost under `C`. -/
  locost : W
  /-- `cBar_{G_σ}[l]`: shortest `source`–`sink` `l`-arc path cost under `cBar` (`0 ≤ l ≤ k`). -/
  upcost : Fin (k + 1) → WithTop W
  /-- `c*_{G_σ}[l]`: optimal `Rec SP` pair cost with `|Y \ X| = l` (`0 ≤ l ≤ k`). -/
  optcost : Fin (k + 1) → WithTop W

/-- Joint correctness predicate asserting that `tbl` stores the exact values of equations (3), (4),
and (5) for `t`. -/
def IsValidTable (t : ASPTree) (C cBar : t.Arc → W) (k : ℕ) (tbl : ASPTable W k) : Prop :=
  IsLocost t C tbl.locost ∧
  (∀ l : Fin (k + 1), IsUpcost t cBar l.1 (tbl.upcost l)) ∧
  (∀ l : Fin (k + 1), IsOptcost t C cBar l.1 (tbl.optcost l))

theorem isValidTable_iff (t : ASPTree) (C cBar : t.Arc → W) (k : ℕ) (tbl : ASPTable W k) :
    IsValidTable t C cBar k tbl ↔
      IsLocost t C tbl.locost ∧
      (∀ l : Fin (k + 1), IsUpcost t cBar l.1 (tbl.upcost l)) ∧
      (∀ l : Fin (k + 1), IsOptcost t C cBar l.1 (tbl.optcost l)) := by
  rfl

end Specs

/-! ### Leaf initialization, Algorithm 1, Algorithm 2, and `solveRecSPASP` -/

section Algorithms

variable {W : Type*} [LinearOrder W] [AddCommMonoid W] [IsOrderedAddMonoid W]

/-- **Leaf initialization** (`main.tex`, lines 305–309) in `TimeM ℕ`:
`C = C_e`, `cBar[1] = cBar_e` (`+∞` for `l ≠ 1`), `c*[0] = C_e + cBar_e` (`+∞` for `l ≥ 1`),
charging `2k + 2` ticks. -/
def aspLeafInit (c₁ c₂ : W) (k : ℕ) : TimeM ℕ (ASPTable W k) :=
  ⟨{ locost := c₁
     upcost := fun l => if l.1 = 1 then (c₂ : WithTop W) else ⊤
     optcost := fun l => if l.1 = 0 then ((c₁ + c₂ : W) : WithTop W) else ⊤ },
    2 * k + 2⟩

/-- Single loop iteration `idx ↦ l = idx + 1` of Algorithm 1 (`aspParallelStep`). -/
private def aspParallelLoopStep {k : ℕ} (L R : ASPTable W k)
    (st : (Fin (k + 1) → WithTop W) × (Fin (k + 1) → WithTop W)) (idx : ℕ) :
    TimeM ℕ ((Fin (k + 1) → WithTop W) × (Fin (k + 1) → WithTop W)) :=
  if hlt : idx < k then
    let lf : Fin (k + 1) := ⟨idx + 1, Nat.succ_lt_succ hlt⟩
    let vOpt :=
      min (min (L.optcost lf) (R.optcost lf))
        (min ((L.locost : WithTop W) + R.upcost lf) ((R.locost : WithTop W) + L.upcost lf))
    let vUp := min (L.upcost lf) (R.upcost lf)
    ⟨(fun j => if j = lf then vOpt else st.1 j, fun j => if j = lf then vUp else st.2 j), 6⟩
  else
    ⟨st, 6⟩

/-- **Algorithm 1 (`\label{parallel}`, `main.tex` lines 327–345)** in `TimeM ℕ`: combines the DP
tables of `G_{left(σ)}` and `G_{right(σ)}` under parallel composition in `2 + 6k` ticks. -/
def aspParallelStep {k : ℕ} (L R : ASPTable W k) : TimeM ℕ (ASPTable W k) :=
  let cLoc := min L.locost R.locost
  let opt0 := min (L.optcost ⟨0, Nat.zero_lt_succ k⟩) (R.optcost ⟨0, Nat.zero_lt_succ k⟩)
  let initOpt : Fin (k + 1) → WithTop W := fun l => if l.1 = 0 then opt0 else ⊤
  let initUp : Fin (k + 1) → WithTop W := fun _ => ⊤
  let res := (List.range k).foldlM (aspParallelLoopStep L R) (initOpt, initUp)
  ⟨{ locost := cLoc, upcost := res.ret.2, optcost := res.ret.1 }, 2 + res.time⟩

/-- Single step of `minRangeM`. -/
private def minRangeStep (f : ℕ → WithTop W) (lo : ℕ) (acc : WithTop W) (d : ℕ) :
    TimeM ℕ (WithTop W) :=
  ⟨min acc (f (lo + d)), 1⟩

/-- Helper: compute `min_{a ≤ j ≤ b} f j` sequentially in `TimeM ℕ`, charging `b + 1 - a` ticks. -/
def minRangeM (f : ℕ → WithTop W) (lo hi : ℕ) : TimeM ℕ (WithTop W) :=
  (List.range (hi + 1 - lo)).foldlM (minRangeStep f lo) ⊤

/-- Single `optcost` entry update in Algorithm 2 (`aspSeriesStep`, line 2). -/
private def aspSeriesOptStep {k : ℕ} (L R : ASPTable W k)
    (tbl : Fin (k + 1) → WithTop W) (l : Fin (k + 1)) :
    TimeM ℕ (Fin (k + 1) → WithTop W) :=
  let v := minRangeM (fun j =>
    if h1 : j ≤ k then
      if h2 : l.1 - j ≤ k then
        L.optcost ⟨j, Nat.lt_succ_of_le h1⟩ + R.optcost ⟨l.1 - j, Nat.lt_succ_of_le h2⟩
      else ⊤
    else ⊤) 0 l.1
  ⟨fun x => if x = l then v.ret else tbl x, v.time⟩

/-- Single `upcost` entry update in Algorithm 2 (`aspSeriesStep`, line 4). -/
private def aspSeriesUpStep {k : ℕ} (L R : ASPTable W k)
    (tbl : Fin (k + 1) → WithTop W) (l : Fin (k + 1)) :
    TimeM ℕ (Fin (k + 1) → WithTop W) :=
  if 2 ≤ l.1 then
    let v := minRangeM (fun j =>
      if h1 : j ≤ k then
        if h2 : l.1 - j ≤ k then
          L.upcost ⟨j, Nat.lt_succ_of_le h1⟩ + R.upcost ⟨l.1 - j, Nat.lt_succ_of_le h2⟩
        else ⊤
      else ⊤) 1 (l.1 - 1)
    ⟨fun x => if x = l then v.ret else tbl x, v.time⟩
  else
    ⟨tbl, 0⟩

/-- **Algorithm 2 (`\label{series}`, `main.tex` lines 346–362)** in `TimeM ℕ`: combines the DP
tables of `G_{left(σ)}` and `G_{right(σ)}` under series composition in `O(k^2)` ticks. -/
def aspSeriesStep {k : ℕ} (L R : ASPTable W k) : TimeM ℕ (ASPTable W k) :=
  let optTbl := (List.finRange (k + 1)).foldlM (aspSeriesOptStep L R) (fun _ => ⊤)
  let cLoc := L.locost + R.locost
  let upTbl := (List.finRange (k + 1)).foldlM (aspSeriesUpStep L R) (fun _ => ⊤)
  ⟨{ locost := cLoc, upcost := upTbl.ret, optcost := optTbl.ret },
    optTbl.time + 2 + upTbl.time⟩

/-- Bottom-up dynamic program over the binary decomposition tree `t : ASPTree` (`main.tex`,
lines 310–318). -/
def aspDP : (t : ASPTree) → (C cBar : t.Arc → W) → (k : ℕ) → TimeM ℕ (ASPTable W k)
  | leaf, C, cBar, k => aspLeafInit (C ()) (cBar ()) k
  | parallel l r, C, cBar, k => do
    let tblL ← aspDP l (fun e => C (Sum.inl e)) (fun e => cBar (Sum.inl e)) k
    let tblR ← aspDP r (fun e => C (Sum.inr e)) (fun e => cBar (Sum.inr e)) k
    aspParallelStep tblL tblR
  | series l r, C, cBar, k => do
    let tblL ← aspDP l (fun e => C (Sum.inl e)) (fun e => cBar (Sum.inl e)) k
    let tblR ← aspDP r (fun e => C (Sum.inr e)) (fun e => cBar (Sum.inr e)) k
    aspSeriesStep tblL tblR

/-- Single minimization step scanning `c*_{G_root}[l]` for `0 ≤ l ≤ k`. -/
private def aspScanStep {k : ℕ} (tbl : ASPTable W k) (acc : WithTop W) (l : Fin (k + 1)) :
    TimeM ℕ (WithTop W) :=
  ⟨min acc (tbl.optcost l), 1⟩

/-- **Complete Theorem 3 Solver (`solveRecSPASP`)**: runs `aspDP` bottom-up on `t` and returns
`min_{0 ≤ l ≤ k} c*_{G_root}[l]` (`main.tex`, lines 319–323). -/
def solveRecSPASP (t : ASPTree) (C cBar : t.Arc → W) (k : ℕ) : TimeM ℕ (WithTop W) :=
  let tbl := aspDP t C cBar k
  let scan := (List.finRange (k + 1)).foldlM (aspScanStep tbl.ret) ⊤
  ⟨scan.ret, tbl.time + scan.time⟩

/-! ### Exact time bounds for `aspLeafInit`, Algorithms 1 & 2, `aspDP`, and `solveRecSPASP` -/

omit [AddCommMonoid W] [IsOrderedAddMonoid W] in
private theorem minRangeM_time (f : ℕ → WithTop W) (lo hi : ℕ) :
    (minRangeM f lo hi).time = hi + 1 - lo := by
  have haux : ∀ (l : List ℕ) (acc : WithTop W),
      (l.foldlM (minRangeStep f lo) acc).time = l.length := by
    intro l
    induction l with
    | nil => intro acc; simp [TimeM.time_pure]
    | cons d rest ih =>
      intro acc
      simp only [List.foldlM_cons, TimeM.time_bind, minRangeStep, ih, List.length_cons]
      omega
  simpa [minRangeM] using haux (List.range (hi + 1 - lo)) ⊤

omit [AddCommMonoid W] [IsOrderedAddMonoid W] in
private theorem minRangeM_ret (f : ℕ → WithTop W) (lo hi : ℕ) :
    (minRangeM f lo hi).ret = (Finset.Icc lo hi).inf f := by
  have haux : ∀ (n : ℕ) (acc : WithTop W),
      ((List.range n).foldlM (minRangeStep f lo) acc).ret =
        acc ⊓ (Finset.range n).inf (fun d => f (lo + d)) := by
    intro n
    induction n with
    | zero => intro acc; simp [TimeM.ret_pure]
    | succ n ih =>
      intro acc
      rw [List.range_succ, List.foldlM_append, TimeM.ret_bind, ih]
      simp only [List.foldlM_cons, List.foldlM_nil, TimeM.ret_bind, TimeM.ret_pure,
        minRangeStep, Finset.range_add_one, Finset.inf_insert]
      ac_rfl
  rw [minRangeM, haux, top_inf_eq]
  apply le_antisymm
  · refine Finset.le_inf fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hd : j - lo ∈ Finset.range (hi + 1 - lo) := by
      rw [Finset.mem_range]; omega
    simpa [Nat.add_sub_of_le hj.1] using Finset.inf_le (f := fun d => f (lo + d)) hd
  · refine Finset.le_inf fun d hd => ?_
    rw [Finset.mem_range] at hd
    have hj : lo + d ∈ Finset.Icc lo hi := by
      rw [Finset.mem_Icc]; omega
    exact Finset.inf_le (f := f) hj

omit [IsOrderedAddMonoid W] in
/-- Exact tick count of Algorithm 1 (`aspParallelStep`): `2 + 6k`. -/
theorem aspParallelStep_time {k : ℕ} (L R : ASPTable W k) :
    (aspParallelStep L R).time = 2 + 6 * k := by
  have haux : ∀ (l : List ℕ) (st : (Fin (k + 1) → WithTop W) × (Fin (k + 1) → WithTop W)),
      (l.foldlM (aspParallelLoopStep L R) st).time = 6 * l.length := by
    intro l
    induction l with
    | nil => intro st; simp [TimeM.time_pure]
    | cons idx rest ih =>
      intro st
      simp only [List.foldlM_cons, TimeM.time_bind, List.length_cons]
      have ht : (aspParallelLoopStep L R st idx).time = 6 := by
        unfold aspParallelLoopStep
        split_ifs <;> rfl
      rw [ht, ih]
      ring
  change 2 + ((List.range k).foldlM (aspParallelLoopStep L R) _).time = 2 + 6 * k
  rw [haux, List.length_range]

omit [IsOrderedAddMonoid W] in
/-- Operation bound for Algorithm 2 (`aspSeriesStep`): at most `2 * k^2 + 3 * k + 3` ticks
(`O(k^2)`). -/
theorem aspSeriesStep_time_le {k : ℕ} (L R : ASPTable W k) :
    (aspSeriesStep L R).time ≤ 2 * k ^ 2 + 3 * k + 3 := by
  have hopt : ∀ (l : List (Fin (k + 1))) (tbl : Fin (k + 1) → WithTop W),
      (l.foldlM (aspSeriesOptStep L R) tbl).time ≤ l.length * (k + 1) := by
    intro l
    induction l with
    | nil => intro tbl; simp [TimeM.time_pure]
    | cons x rest ih =>
      intro tbl
      simp only [List.foldlM_cons, TimeM.time_bind, List.length_cons]
      have ht : (aspSeriesOptStep L R tbl x).time = x.1 + 1 := by
        simp [aspSeriesOptStep, minRangeM_time]
      have h2 := ih (aspSeriesOptStep L R tbl x).ret
      have hx : x.1 ≤ k := Nat.le_of_lt_succ x.2
      have hmul : (rest.length + 1) * (k + 1) = (k + 1) + rest.length * (k + 1) := by ring
      omega
  have hup : ∀ (l : List (Fin (k + 1))) (tbl : Fin (k + 1) → WithTop W),
      (l.foldlM (aspSeriesUpStep L R) tbl).time ≤ l.length * k := by
    intro l
    induction l with
    | nil => intro tbl; simp [TimeM.time_pure]
    | cons x rest ih =>
      intro tbl
      simp only [List.foldlM_cons, TimeM.time_bind, List.length_cons]
      have h2 := ih (aspSeriesUpStep L R tbl x).ret
      have hx : x.1 ≤ k := Nat.le_of_lt_succ x.2
      have ht : (aspSeriesUpStep L R tbl x).time ≤ k := by
        unfold aspSeriesUpStep
        by_cases hge : 2 ≤ x.1
        · simp only [hge, ↓reduceIte]
          rw [minRangeM_time]
          omega
        · simp [hge]
      have hmul : (rest.length + 1) * k = k + rest.length * k := by ring
      omega
  have h1 := hopt (List.finRange (k + 1)) (fun _ => ⊤)
  have h2 := hup (List.finRange (k + 1)) (fun _ => ⊤)
  simp only [List.length_finRange] at h1 h2
  change ((List.finRange (k + 1)).foldlM (aspSeriesOptStep L R) (fun _ => ⊤)).time + 2 +
      ((List.finRange (k + 1)).foldlM (aspSeriesUpStep L R) (fun _ => ⊤)).time ≤
    2 * k ^ 2 + 3 * k + 3
  have hcalc : (k + 1) * (k + 1) + 2 + (k + 1) * k = 2 * k ^ 2 + 3 * k + 3 := by ring
  omega

omit [IsOrderedAddMonoid W] in
private theorem aspDP_time_add_le : ∀ (t : ASPTree) (C cBar : t.Arc → W) (k : ℕ),
    (aspDP t C cBar k).time + (2 * k ^ 2 + 6 * k + 3) ≤
      t.numArcs * (2 * k ^ 2 + 8 * k + 5)
  | leaf, C, cBar, k => by
    simp only [aspDP, aspLeafInit, numArcs_leaf, one_mul]
    omega
  | parallel l r, C, cBar, k => by
    simp only [aspDP, numArcs_parallel, TimeM.time_bind]
    have hl := aspDP_time_add_le l (fun e => C (Sum.inl e)) (fun e => cBar (Sum.inl e)) k
    have hr := aspDP_time_add_le r (fun e => C (Sum.inr e)) (fun e => cBar (Sum.inr e)) k
    have hp := aspParallelStep_time
      (aspDP l (fun e => C (Sum.inl e)) (fun e => cBar (Sum.inl e)) k).ret
      (aspDP r (fun e => C (Sum.inr e)) (fun e => cBar (Sum.inr e)) k).ret
    have hmul : (l.numArcs + r.numArcs) * (2 * k ^ 2 + 8 * k + 5) =
        l.numArcs * (2 * k ^ 2 + 8 * k + 5) + r.numArcs * (2 * k ^ 2 + 8 * k + 5) := by ring
    omega
  | series l r, C, cBar, k => by
    simp only [aspDP, numArcs_series, TimeM.time_bind]
    have hl := aspDP_time_add_le l (fun e => C (Sum.inl e)) (fun e => cBar (Sum.inl e)) k
    have hr := aspDP_time_add_le r (fun e => C (Sum.inr e)) (fun e => cBar (Sum.inr e)) k
    have hs := aspSeriesStep_time_le
      (aspDP l (fun e => C (Sum.inl e)) (fun e => cBar (Sum.inl e)) k).ret
      (aspDP r (fun e => C (Sum.inr e)) (fun e => cBar (Sum.inr e)) k).ret
    have hmul : (l.numArcs + r.numArcs) * (2 * k ^ 2 + 8 * k + 5) =
        l.numArcs * (2 * k ^ 2 + 8 * k + 5) + r.numArcs * (2 * k ^ 2 + 8 * k + 5) := by ring
    omega

omit [IsOrderedAddMonoid W] in
/-- Exact operation bound of `solveRecSPASP`: at most `t.numArcs * (2 * k^2 + 8 * k + 5)` ticks. -/
theorem solveRecSPASP_time_le (t : ASPTree) (C cBar : t.Arc → W) (k : ℕ) :
    (solveRecSPASP t C cBar k).time ≤ t.numArcs * (2 * k ^ 2 + 8 * k + 5) := by
  have hscan : ∀ (l : List (Fin (k + 1))) (tbl : ASPTable W k) (acc : WithTop W),
      (l.foldlM (aspScanStep tbl) acc).time = l.length := by
    intro l
    induction l with
    | nil => intro _ _; simp [TimeM.time_pure]
    | cons i rest ih =>
      intro tbl acc
      simp only [List.foldlM_cons, TimeM.time_bind, aspScanStep, ih, List.length_cons]
      omega
  change (aspDP t C cBar k).time +
      ((List.finRange (k + 1)).foldlM (aspScanStep (aspDP t C cBar k).ret) ⊤).time ≤
    t.numArcs * (2 * k ^ 2 + 8 * k + 5)
  rw [hscan, List.length_finRange]
  have hdp := aspDP_time_add_le t C cBar k
  omega

/-! ### Correctness of Leaf Init, Algorithm 1 (`parallel`), Algorithm 2 (`series`), and `aspDP` -/

omit [IsOrderedAddMonoid W] in
/-- Exactness of leaf initialization (`main.tex`, lines 305–309). -/
theorem aspLeafInit_correct (C cBar : leaf.Arc → W) (k : ℕ) :
    IsValidTable leaf C cBar k (aspLeafInit (C ()) (cBar ()) k).ret := by
  simp only [IsValidTable, aspLeafInit]
  refine ⟨?_, ?_, ?_⟩
  · -- Eq. (3): `locost`
    have hset : { w : W | ∃ X, leaf.toMultidigraph.IsDipath leaf.source leaf.sink X ∧
        Multidigraph.pathCost C X = w } = {C ()} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨X, hX, rfl⟩
        rw [(isDipath_leaf_iff X).mp hX]
        simp
      · rintro rfl
        exact ⟨[()], (isDipath_leaf_iff [()]).mpr rfl, by simp⟩
    rw [IsLocost, hset]
    exact isLeast_singleton
  · -- Eq. (4): `upcost`
    intro l
    have hset : { w : W | ∃ Y, leaf.toMultidigraph.IsDipath leaf.source leaf.sink Y ∧
        Y.length = l.1 ∧ Multidigraph.pathCost cBar Y = w } =
        if l.1 = 1 then {cBar ()} else ∅ := by
      ext w
      by_cases h1 : l.1 = 1
      · simp only [h1, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨Y, hY, _, rfl⟩
          rw [(isDipath_leaf_iff Y).mp hY]
          simp
        · rintro rfl
          exact ⟨[()], (isDipath_leaf_iff [()]).mpr rfl, rfl, by simp⟩
      · simp only [h1, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_exists, not_and]
        intro Y hY hlen _
        rw [(isDipath_leaf_iff Y).mp hY] at hlen
        exact h1 hlen.symm
    rw [IsUpcost, hset]
    by_cases h1 : l.1 = 1
    · simpa [h1] using isMinCost_singleton (cBar ())
    · simpa [h1] using isMinCost_empty (W := W)
  · -- Eq. (5): `optcost`
    intro l
    have hset : { w : W | ∃ X Y, leaf.toMultidigraph.IsDipath leaf.source leaf.sink X ∧
        leaf.toMultidigraph.IsDipath leaf.source leaf.sink Y ∧
        Multidigraph.recoveryDiff X Y = l.1 ∧
        Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y = w } =
        if l.1 = 0 then {C () + cBar ()} else ∅ := by
      ext w
      by_cases h0 : l.1 = 0
      · simp only [h0, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨X, Y, hX, hY, _, rfl⟩
          rw [(isDipath_leaf_iff X).mp hX, (isDipath_leaf_iff Y).mp hY]
          simp
        · rintro rfl
          exact ⟨[()], [()], (isDipath_leaf_iff [()]).mpr rfl, (isDipath_leaf_iff [()]).mpr rfl,
            by simp, by simp⟩
      · simp only [h0, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_exists, not_and]
        intro X Y hX hY hdiff _
        rw [(isDipath_leaf_iff X).mp hX, (isDipath_leaf_iff Y).mp hY] at hdiff
        simp at hdiff
        exact h0 hdiff.symm
    rw [IsOptcost, hset]
    by_cases h0 : l.1 = 0
    · simpa [h0] using isMinCost_singleton (C () + cBar ())
    · simpa [h0] using isMinCost_empty (W := W)

omit [IsOrderedAddMonoid W] in
private theorem aspParallelStep_ret {k : ℕ} (L R : ASPTable W k) :
    let res := (aspParallelStep L R).ret
    res.locost = min L.locost R.locost ∧
    (∀ l : Fin (k + 1), res.upcost l =
      if l.1 = 0 then ⊤ else min (L.upcost l) (R.upcost l)) ∧
    (∀ l : Fin (k + 1), res.optcost l =
      if l.1 = 0 then min (L.optcost ⟨0, Nat.zero_lt_succ k⟩) (R.optcost ⟨0, Nat.zero_lt_succ k⟩)
      else min (min (L.optcost l) (R.optcost l))
        (min ((L.locost : WithTop W) + R.upcost l) ((R.locost : WithTop W) + L.upcost l))) := by
  have hfold : ∀ (n : ℕ) (hn : n ≤ k)
      (st : (Fin (k + 1) → WithTop W) × (Fin (k + 1) → WithTop W)),
      let out := ((List.range n).foldlM (aspParallelLoopStep L R) st).ret
      (∀ l : Fin (k + 1), out.1 l =
        if 1 ≤ l.1 ∧ l.1 ≤ n then
          min (min (L.optcost l) (R.optcost l))
            (min ((L.locost : WithTop W) + R.upcost l) ((R.locost : WithTop W) + L.upcost l))
        else st.1 l) ∧
      (∀ l : Fin (k + 1), out.2 l =
        if 1 ≤ l.1 ∧ l.1 ≤ n then min (L.upcost l) (R.upcost l) else st.2 l) := by
    intro n
    induction n with
    | zero =>
      intro _ st
      refine ⟨fun l => ?_, fun l => ?_⟩
      · have hnot : ¬ (1 ≤ l.1 ∧ l.1 ≤ 0) := by omega
        simp only [hnot, ↓reduceIte, List.range_zero, List.foldlM_nil, TimeM.ret_pure]
      · have hnot : ¬ (1 ≤ l.1 ∧ l.1 ≤ 0) := by omega
        simp only [hnot, ↓reduceIte, List.range_zero, List.foldlM_nil, TimeM.ret_pure]
    | succ n ih =>
      intro hn st
      have hprev := ih (Nat.le_of_succ_le hn) st
      rw [List.range_succ, List.foldlM_append, TimeM.ret_bind]
      simp only [List.foldlM_cons, List.foldlM_nil, TimeM.ret_bind, TimeM.ret_pure,
        aspParallelLoopStep, Nat.lt_of_succ_le hn, ↓reduceDIte]
      refine ⟨fun l => ?_, fun l => ?_⟩
      · by_cases heq : l = ⟨n + 1, Nat.succ_lt_succ hn⟩
        · subst heq; simp
        · simp only [heq, ↓reduceIte, hprev.1 l]
          have hne : l.1 ≠ n + 1 := fun h => heq (Fin.ext h)
          have hiff : (1 ≤ l.1 ∧ l.1 ≤ n) ↔ (1 ≤ l.1 ∧ l.1 ≤ n + 1) := by omega
          simp [hiff]
      · by_cases heq : l = ⟨n + 1, Nat.succ_lt_succ hn⟩
        · subst heq; simp
        · simp only [heq, ↓reduceIte, hprev.2 l]
          have hne : l.1 ≠ n + 1 := fun h => heq (Fin.ext h)
          have hiff : (1 ≤ l.1 ∧ l.1 ≤ n) ↔ (1 ≤ l.1 ∧ l.1 ≤ n + 1) := by omega
          simp [hiff]
  have hf := hfold k le_rfl
    (fun l : Fin (k + 1) =>
      if l.1 = 0 then min (L.optcost ⟨0, Nat.zero_lt_succ k⟩) (R.optcost ⟨0, Nat.zero_lt_succ k⟩)
      else ⊤, fun _ => ⊤)
  refine ⟨rfl, fun l => ?_, fun l => ?_⟩
  · change ((List.range k).foldlM (aspParallelLoopStep L R) _).ret.2 l = _
    rw [hf.2 l]
    have hl : l.1 ≤ k := Nat.le_of_lt_succ l.2
    by_cases h0 : l.1 = 0
    · simp [h0]
    · have h1 : 1 ≤ l.1 := Nat.pos_of_ne_zero h0
      simp [h0, h1, hl]
  · change ((List.range k).foldlM (aspParallelLoopStep L R) _).ret.1 l = _
    rw [hf.1 l]
    have hl : l.1 ≤ k := Nat.le_of_lt_succ l.2
    by_cases h0 : l.1 = 0
    · simp [h0]
    · have h1 : 1 ≤ l.1 := Nat.pos_of_ne_zero h0
      simp [h0, h1, hl]

/-- **Correctness of Algorithm 1 (`\label{parallel}`, `main.tex` lines 388–401)**: if `L` and `R`
are valid DP tables for `l` and `r`, then `(aspParallelStep L R).ret` is a valid DP table for
`parallel l r`. -/
theorem aspParallelStep_correct {l r : ASPTree} (C cBar : (parallel l r).Arc → W) (k : ℕ)
    {L R : ASPTable W k}
    (hL : IsValidTable l (fun e => C (Sum.inl e)) (fun e => cBar (Sum.inl e)) k L)
    (hR : IsValidTable r (fun e => C (Sum.inr e)) (fun e => cBar (Sum.inr e)) k R) :
    IsValidTable (parallel l r) C cBar k (aspParallelStep L R).ret := by
  have hret := aspParallelStep_ret L R
  let CL : l.Arc → W := fun e => C (Sum.inl e)
  let CR : r.Arc → W := fun e => C (Sum.inr e)
  let cBarL : l.Arc → W := fun e => cBar (Sum.inl e)
  let cBarR : r.Arc → W := fun e => cBar (Sum.inr e)
  have hcost_inl : ∀ (f : (parallel l r).Arc → W) (p : List l.Arc),
      Multidigraph.pathCost f (p.map Sum.inl) =
        Multidigraph.pathCost (fun e => f (Sum.inl e)) p := by
    intro f p
    induction p with
    | nil => simp
    | cons e rest ih => simp [ih]
  have hcost_inr : ∀ (f : (parallel l r).Arc → W) (p : List r.Arc),
      Multidigraph.pathCost f (p.map Sum.inr) =
        Multidigraph.pathCost (fun e => f (Sum.inr e)) p := by
    intro f p
    induction p with
    | nil => simp
    | cons e rest ih => simp [ih]
  refine ⟨?_, ?_, ?_⟩
  · -- Eq. (3): `locost = min L.locost R.locost`.
    rw [IsLocost, hret.1]
    have hset : { w : W | ∃ X, (parallel l r).toMultidigraph.IsDipath (parallel l r).source
        (parallel l r).sink X ∧ Multidigraph.pathCost C X = w } =
        { w : W | ∃ X₁, l.toMultidigraph.IsDipath l.source l.sink X₁ ∧
            Multidigraph.pathCost CL X₁ = w } ∪
        { w : W | ∃ X₂, r.toMultidigraph.IsDipath r.source r.sink X₂ ∧
            Multidigraph.pathCost CR X₂ = w } := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨X, hX, rfl⟩
        rcases (isDipath_parallel_iff l r X).mp hX with ⟨X₁, hX₁, rfl⟩ | ⟨X₂, hX₂, rfl⟩
        · exact Or.inl ⟨X₁, hX₁, (hcost_inl C X₁).symm⟩
        · exact Or.inr ⟨X₂, hX₂, (hcost_inr C X₂).symm⟩
      · rintro (⟨X₁, hX₁, rfl⟩ | ⟨X₂, hX₂, rfl⟩)
        · exact ⟨X₁.map Sum.inl, (isDipath_parallel_iff l r _).mpr (Or.inl ⟨X₁, hX₁, rfl⟩),
            hcost_inl C X₁⟩
        · exact ⟨X₂.map Sum.inr, (isDipath_parallel_iff l r _).mpr (Or.inr ⟨X₂, hX₂, rfl⟩),
            hcost_inr C X₂⟩
    rw [hset, ← isMinCost_coe_iff_isLeast]
    have hmin := isMinCost_union (isMinCost_coe_iff_isLeast.mpr hL.1)
      (isMinCost_coe_iff_isLeast.mpr hR.1)
    simpa [WithTop.coe_min] using hmin
  · -- Eq. (4): `upcost[l]`.
    intro i
    rw [IsUpcost, hret.2.1 i]
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceIte]
      have hemp : { w : W | ∃ Y, (parallel l r).toMultidigraph.IsDipath (parallel l r).source
          (parallel l r).sink Y ∧ Y.length = 0 ∧ Multidigraph.pathCost cBar Y = w } = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro Y hY hlen _
        exact ne_nil_of_isDipath hY (List.eq_nil_of_length_eq_zero hlen)
      rw [hemp]
      exact isMinCost_empty
    · simp only [h0, ↓reduceIte]
      have hset : { w : W | ∃ Y, (parallel l r).toMultidigraph.IsDipath (parallel l r).source
          (parallel l r).sink Y ∧ Y.length = i.1 ∧ Multidigraph.pathCost cBar Y = w } =
          { w : W | ∃ Y₁, l.toMultidigraph.IsDipath l.source l.sink Y₁ ∧ Y₁.length = i.1 ∧
              Multidigraph.pathCost cBarL Y₁ = w } ∪
          { w : W | ∃ Y₂, r.toMultidigraph.IsDipath r.source r.sink Y₂ ∧ Y₂.length = i.1 ∧
              Multidigraph.pathCost cBarR Y₂ = w } := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨Y, hY, hlen, rfl⟩
          rcases (isDipath_parallel_iff l r Y).mp hY with ⟨Y₁, hY₁, rfl⟩ | ⟨Y₂, hY₂, rfl⟩
          · exact Or.inl ⟨Y₁, hY₁, by simpa using hlen, (hcost_inl cBar Y₁).symm⟩
          · exact Or.inr ⟨Y₂, hY₂, by simpa using hlen, (hcost_inr cBar Y₂).symm⟩
        · rintro (⟨Y₁, hY₁, hlen, rfl⟩ | ⟨Y₂, hY₂, hlen, rfl⟩)
          · exact ⟨Y₁.map Sum.inl, (isDipath_parallel_iff l r _).mpr (Or.inl ⟨Y₁, hY₁, rfl⟩),
              by simpa using hlen, hcost_inl cBar Y₁⟩
          · exact ⟨Y₂.map Sum.inr, (isDipath_parallel_iff l r _).mpr (Or.inr ⟨Y₂, hY₂, rfl⟩),
              by simpa using hlen, hcost_inr cBar Y₂⟩
      rw [hset]
      exact isMinCost_union (hL.2.1 i) (hR.2.1 i)
  · -- Eq. (5): `optcost[i]`.
    intro i
    rw [IsOptcost, hret.2.2 i]
    have hset_all :
        { w : W | ∃ X Y, (parallel l r).toMultidigraph.IsDipath (parallel l r).source
            (parallel l r).sink X ∧
          (parallel l r).toMultidigraph.IsDipath (parallel l r).source (parallel l r).sink Y ∧
          Multidigraph.recoveryDiff X Y = i.1 ∧
          Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y = w } =
        ({ w : W | ∃ X₁ Y₁, l.toMultidigraph.IsDipath l.source l.sink X₁ ∧
            l.toMultidigraph.IsDipath l.source l.sink Y₁ ∧
            Multidigraph.recoveryDiff X₁ Y₁ = i.1 ∧
            Multidigraph.pathCost CL X₁ + Multidigraph.pathCost cBarL Y₁ = w } ∪
         { w : W | ∃ X₂ Y₂, r.toMultidigraph.IsDipath r.source r.sink X₂ ∧
            r.toMultidigraph.IsDipath r.source r.sink Y₂ ∧
            Multidigraph.recoveryDiff X₂ Y₂ = i.1 ∧
            Multidigraph.pathCost CR X₂ + Multidigraph.pathCost cBarR Y₂ = w }) ∪
        (Set.image2 (· + ·)
          { w : W | ∃ X₁, l.toMultidigraph.IsDipath l.source l.sink X₁ ∧
              Multidigraph.pathCost CL X₁ = w }
          { w : W | ∃ Y₂, r.toMultidigraph.IsDipath r.source r.sink Y₂ ∧
              Y₂.length = i.1 ∧ Multidigraph.pathCost cBarR Y₂ = w } ∪
         Set.image2 (· + ·)
          { w : W | ∃ X₂, r.toMultidigraph.IsDipath r.source r.sink X₂ ∧
              Multidigraph.pathCost CR X₂ = w }
          { w : W | ∃ Y₁, l.toMultidigraph.IsDipath l.source l.sink Y₁ ∧
              Y₁.length = i.1 ∧ Multidigraph.pathCost cBarL Y₁ = w }) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image2]
      constructor
      · rintro ⟨X, Y, hX, hY, hdiff, rfl⟩
        rcases (isDipath_parallel_iff l r X).mp hX with ⟨X₁, hX₁, rfl⟩ | ⟨X₂, hX₂, rfl⟩ <;>
        rcases (isDipath_parallel_iff l r Y).mp hY with ⟨Y₁, hY₁, rfl⟩ | ⟨Y₂, hY₂, rfl⟩
        · rw [recoveryDiff_map_inl_inl] at hdiff
          exact Or.inl (Or.inl ⟨X₁, Y₁, hX₁, hY₁, hdiff,
            by rw [hcost_inl C X₁, hcost_inl cBar Y₁]⟩)
        · rw [recoveryDiff_map_inl_inr X₁ hY₂.nodup] at hdiff
          exact Or.inr (Or.inl ⟨Multidigraph.pathCost CL X₁, ⟨X₁, hX₁, rfl⟩,
            Multidigraph.pathCost cBarR Y₂, ⟨Y₂, hY₂, hdiff, rfl⟩,
            by rw [hcost_inl C X₁, hcost_inr cBar Y₂]⟩)
        · rw [recoveryDiff_map_inr_inl X₂ hY₁.nodup] at hdiff
          exact Or.inr (Or.inr ⟨Multidigraph.pathCost CR X₂, ⟨X₂, hX₂, rfl⟩,
            Multidigraph.pathCost cBarL Y₁, ⟨Y₁, hY₁, hdiff, rfl⟩,
            by rw [hcost_inr C X₂, hcost_inl cBar Y₁]⟩)
        · rw [recoveryDiff_map_inr_inr] at hdiff
          exact Or.inl (Or.inr ⟨X₂, Y₂, hX₂, hY₂, hdiff,
            by rw [hcost_inr C X₂, hcost_inr cBar Y₂]⟩)
      · rintro ((⟨X₁, Y₁, hX₁, hY₁, hdiff, rfl⟩ | ⟨X₂, Y₂, hX₂, hY₂, hdiff, rfl⟩) |
          (⟨_, ⟨X₁, hX₁, rfl⟩, _, ⟨Y₂, hY₂, hlen, rfl⟩, rfl⟩ |
           ⟨_, ⟨X₂, hX₂, rfl⟩, _, ⟨Y₁, hY₁, hlen, rfl⟩, rfl⟩))
        · exact ⟨X₁.map Sum.inl, Y₁.map Sum.inl,
            (isDipath_parallel_iff l r _).mpr (Or.inl ⟨X₁, hX₁, rfl⟩),
            (isDipath_parallel_iff l r _).mpr (Or.inl ⟨Y₁, hY₁, rfl⟩),
            by rw [recoveryDiff_map_inl_inl]; exact hdiff,
            by rw [hcost_inl C X₁, hcost_inl cBar Y₁]⟩
        · exact ⟨X₂.map Sum.inr, Y₂.map Sum.inr,
            (isDipath_parallel_iff l r _).mpr (Or.inr ⟨X₂, hX₂, rfl⟩),
            (isDipath_parallel_iff l r _).mpr (Or.inr ⟨Y₂, hY₂, rfl⟩),
            by rw [recoveryDiff_map_inr_inr]; exact hdiff,
            by rw [hcost_inr C X₂, hcost_inr cBar Y₂]⟩
        · exact ⟨X₁.map Sum.inl, Y₂.map Sum.inr,
            (isDipath_parallel_iff l r _).mpr (Or.inl ⟨X₁, hX₁, rfl⟩),
            (isDipath_parallel_iff l r _).mpr (Or.inr ⟨Y₂, hY₂, rfl⟩),
            by rw [recoveryDiff_map_inl_inr X₁ hY₂.nodup]; exact hlen,
            by rw [hcost_inl C X₁, hcost_inr cBar Y₂]⟩
        · exact ⟨X₂.map Sum.inr, Y₁.map Sum.inl,
            (isDipath_parallel_iff l r _).mpr (Or.inr ⟨X₂, hX₂, rfl⟩),
            (isDipath_parallel_iff l r _).mpr (Or.inl ⟨Y₁, hY₁, rfl⟩),
            by rw [recoveryDiff_map_inr_inl X₂ hY₁.nodup]; exact hlen,
            by rw [hcost_inr C X₂, hcost_inl cBar Y₁]⟩
    rw [hset_all]
    have hmain := isMinCost_union
      (isMinCost_union (hL.2.2 i) (hR.2.2 i))
      (isMinCost_union
        (isMinCost_image2_add (isMinCost_coe_iff_isLeast.mpr hL.1) (hR.2.1 i))
        (isMinCost_image2_add (isMinCost_coe_iff_isLeast.mpr hR.1) (hL.2.1 i)))
    by_cases h0 : i.1 = 0
    · have hi0 : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext h0
      subst hi0
      simp only [↓reduceIte]
      have hupR0 : R.upcost ⟨0, Nat.zero_lt_succ k⟩ = ⊤ := by
        rw [(hR.2.1 ⟨0, Nat.zero_lt_succ k⟩).eq_top_iff]
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro Y hY hlen _
        exact ne_nil_of_isDipath hY (List.eq_nil_of_length_eq_zero hlen)
      have hupL0 : L.upcost ⟨0, Nat.zero_lt_succ k⟩ = ⊤ := by
        rw [(hL.2.1 ⟨0, Nat.zero_lt_succ k⟩).eq_top_iff]
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro Y hY hlen _
        exact ne_nil_of_isDipath hY (List.eq_nil_of_length_eq_zero hlen)
      rw [hupR0, hupL0, WithTop.add_top, WithTop.add_top, min_self, min_top_right] at hmain
      exact hmain
    · simpa [h0] using hmain

omit [IsOrderedAddMonoid W] in
private theorem aspSeriesStep_ret {k : ℕ} (L R : ASPTable W k) :
    let res := (aspSeriesStep L R).ret
    res.locost = L.locost + R.locost ∧
    (∀ l : Fin (k + 1), res.optcost l =
      (Finset.Icc 0 l.1).inf fun j =>
        if h1 : j ≤ k then
          if h2 : l.1 - j ≤ k then
            L.optcost ⟨j, Nat.lt_succ_of_le h1⟩ + R.optcost ⟨l.1 - j, Nat.lt_succ_of_le h2⟩
          else ⊤
        else ⊤) ∧
    (∀ l : Fin (k + 1), res.upcost l =
      if 2 ≤ l.1 then
        (Finset.Icc 1 (l.1 - 1)).inf fun j =>
          if h1 : j ≤ k then
            if h2 : l.1 - j ≤ k then
              L.upcost ⟨j, Nat.lt_succ_of_le h1⟩ + R.upcost ⟨l.1 - j, Nat.lt_succ_of_le h2⟩
            else ⊤
          else ⊤
      else ⊤) := by
  have hfold_opt : ∀ (l : List (Fin (k + 1))) (tbl : Fin (k + 1) → WithTop W),
      l.Nodup → ∀ x : Fin (k + 1),
      (l.foldlM (aspSeriesOptStep L R) tbl).ret x =
        if x ∈ l then
          (Finset.Icc 0 x.1).inf fun j =>
            if h1 : j ≤ k then
              if h2 : x.1 - j ≤ k then
                L.optcost ⟨j, Nat.lt_succ_of_le h1⟩ + R.optcost ⟨x.1 - j, Nat.lt_succ_of_le h2⟩
              else ⊤
            else ⊤
        else tbl x := by
    intro l
    induction l with
    | nil => intro tbl _ x; simp [TimeM.ret_pure]
    | cons a rest ih =>
      intro tbl hnd x
      rw [List.nodup_cons] at hnd
      simp only [List.foldlM_cons, TimeM.ret_bind]
      rw [ih _ hnd.2 x]
      by_cases hxr : x ∈ rest
      · simp [hxr]
      · simp only [hxr, ↓reduceIte, List.mem_cons, or_false]
        by_cases hxa : x = a
        · subst hxa
          simp [aspSeriesOptStep, minRangeM_ret]
        · simp [aspSeriesOptStep, hxa]
  have hfold_up : ∀ (l : List (Fin (k + 1))) (tbl : Fin (k + 1) → WithTop W),
      l.Nodup → ∀ x : Fin (k + 1),
      (l.foldlM (aspSeriesUpStep L R) tbl).ret x =
        if x ∈ l ∧ 2 ≤ x.1 then
          (Finset.Icc 1 (x.1 - 1)).inf fun j =>
            if h1 : j ≤ k then
              if h2 : x.1 - j ≤ k then
                L.upcost ⟨j, Nat.lt_succ_of_le h1⟩ + R.upcost ⟨x.1 - j, Nat.lt_succ_of_le h2⟩
              else ⊤
            else ⊤
        else tbl x := by
    intro l
    induction l with
    | nil => intro tbl _ x; simp [TimeM.ret_pure]
    | cons a rest ih =>
      intro tbl hnd x
      rw [List.nodup_cons] at hnd
      simp only [List.foldlM_cons, TimeM.ret_bind]
      rw [ih _ hnd.2 x]
      by_cases hxr : x ∈ rest
      · have hxa : x ≠ a := fun h => hnd.1 (h ▸ hxr)
        have hstep : (aspSeriesUpStep L R tbl a).ret x = tbl x := by
          unfold aspSeriesUpStep
          split_ifs <;> simp [hxa]
        simp [hxr, hstep]
      · simp only [hxr, false_and, ↓reduceIte, List.mem_cons, or_false]
        by_cases hxa : x = a
        · subst hxa
          unfold aspSeriesUpStep
          by_cases hge : 2 ≤ x.1
          · simp [hge, minRangeM_ret]
          · simp [hge]
        · unfold aspSeriesUpStep
          by_cases hge : 2 ≤ a.1
          · simp [hge, hxa]
          · simp [hge, hxa]
  refine ⟨rfl, fun l => ?_, fun l => ?_⟩
  · change ((List.finRange (k + 1)).foldlM (aspSeriesOptStep L R) (fun _ => ⊤)).ret l = _
    simpa [List.mem_finRange] using hfold_opt (List.finRange (k + 1)) (fun _ => ⊤)
      (List.nodup_finRange _) l
  · change ((List.finRange (k + 1)).foldlM (aspSeriesUpStep L R) (fun _ => ⊤)).ret l = _
    simpa [List.mem_finRange] using hfold_up (List.finRange (k + 1)) (fun _ => ⊤)
      (List.nodup_finRange _) l

/-- **Correctness of Algorithm 2 (`\label{series}`, `main.tex` lines 402–419)**: if `L` and `R`
are valid DP tables for `l` and `r`, then `(aspSeriesStep L R).ret` is a valid DP table for
`series l r`. -/
theorem aspSeriesStep_correct {l r : ASPTree} (C cBar : (series l r).Arc → W) (k : ℕ)
    {L R : ASPTable W k}
    (hL : IsValidTable l (fun e => C (Sum.inl e)) (fun e => cBar (Sum.inl e)) k L)
    (hR : IsValidTable r (fun e => C (Sum.inr e)) (fun e => cBar (Sum.inr e)) k R) :
    IsValidTable (series l r) C cBar k (aspSeriesStep L R).ret := by
  have hret := aspSeriesStep_ret L R
  let CL : l.Arc → W := fun e => C (Sum.inl e)
  let CR : r.Arc → W := fun e => C (Sum.inr e)
  let cBarL : l.Arc → W := fun e => cBar (Sum.inl e)
  let cBarR : r.Arc → W := fun e => cBar (Sum.inr e)
  have hcost_app : ∀ (f : (series l r).Arc → W) (p₁ : List l.Arc) (p₂ : List r.Arc),
      Multidigraph.pathCost f (p₁.map Sum.inl ++ p₂.map Sum.inr) =
        Multidigraph.pathCost (fun e => f (Sum.inl e)) p₁ +
        Multidigraph.pathCost (fun e => f (Sum.inr e)) p₂ := by
    intro f p₁ p₂
    rw [Multidigraph.pathCost_append]
    congr 1
    · induction p₁ with
      | nil => simp
      | cons e rest ih => simp [ih]
    · induction p₂ with
      | nil => simp
      | cons e rest ih => simp [ih]
  refine ⟨?_, ?_, ?_⟩
  · -- Eq. (3): `locost = L.locost + R.locost`.
    rw [IsLocost, hret.1]
    have hset : { w : W | ∃ X, (series l r).toMultidigraph.IsDipath (series l r).source
        (series l r).sink X ∧ Multidigraph.pathCost C X = w } =
        Set.image2 (· + ·)
          { w : W | ∃ X₁, l.toMultidigraph.IsDipath l.source l.sink X₁ ∧
              Multidigraph.pathCost CL X₁ = w }
          { w : W | ∃ X₂, r.toMultidigraph.IsDipath r.source r.sink X₂ ∧
              Multidigraph.pathCost CR X₂ = w } := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_image2]
      constructor
      · rintro ⟨X, hX, rfl⟩
        obtain ⟨X₁, X₂, hX₁, hX₂, rfl⟩ := (isDipath_series_iff l r X).mp hX
        exact ⟨Multidigraph.pathCost CL X₁, ⟨X₁, hX₁, rfl⟩,
          Multidigraph.pathCost CR X₂, ⟨X₂, hX₂, rfl⟩, (hcost_app C X₁ X₂).symm⟩
      · rintro ⟨_, ⟨X₁, hX₁, rfl⟩, _, ⟨X₂, hX₂, rfl⟩, rfl⟩
        exact ⟨X₁.map Sum.inl ++ X₂.map Sum.inr,
          (isDipath_series_iff l r _).mpr ⟨X₁, X₂, hX₁, hX₂, rfl⟩, hcost_app C X₁ X₂⟩
    rw [hset, ← isMinCost_coe_iff_isLeast]
    have hmin := isMinCost_image2_add (isMinCost_coe_iff_isLeast.mpr hL.1)
      (isMinCost_coe_iff_isLeast.mpr hR.1)
    simpa [WithTop.coe_add] using hmin
  · -- Eq. (4): `upcost[i]`.
    intro i
    rw [IsUpcost, hret.2.2 i]
    have hi_le : i.1 ≤ k := Nat.le_of_lt_succ i.2
    by_cases hge : 2 ≤ i.1
    · simp only [hge, ↓reduceIte]
      have hset : { w : W | ∃ Y, (series l r).toMultidigraph.IsDipath (series l r).source
          (series l r).sink Y ∧ Y.length = i.1 ∧ Multidigraph.pathCost cBar Y = w } =
          ⋃ j ∈ Finset.Icc 1 (i.1 - 1),
            Set.image2 (· + ·)
              { w : W | ∃ Y₁, l.toMultidigraph.IsDipath l.source l.sink Y₁ ∧ Y₁.length = j ∧
                  Multidigraph.pathCost cBarL Y₁ = w }
              { w : W | ∃ Y₂, r.toMultidigraph.IsDipath r.source r.sink Y₂ ∧
                  Y₂.length = i.1 - j ∧ Multidigraph.pathCost cBarR Y₂ = w } := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, Set.mem_image2]
        constructor
        · rintro ⟨Y, hY, hlen, rfl⟩
          obtain ⟨Y₁, Y₂, hY₁, hY₂, rfl⟩ := (isDipath_series_iff l r Y).mp hY
          have h1 : 1 ≤ Y₁.length := List.length_pos_of_ne_nil (ne_nil_of_isDipath hY₁)
          have h2 : 1 ≤ Y₂.length := List.length_pos_of_ne_nil (ne_nil_of_isDipath hY₂)
          simp only [List.length_append, List.length_map] at hlen
          refine ⟨Y₁.length, ⟨h1, by omega⟩, Multidigraph.pathCost cBarL Y₁,
            ⟨Y₁, hY₁, rfl, rfl⟩, Multidigraph.pathCost cBarR Y₂,
            ⟨Y₂, hY₂, by omega, rfl⟩, (hcost_app cBar Y₁ Y₂).symm⟩
        · rintro ⟨j, ⟨hj1, hj2⟩, _, ⟨Y₁, hY₁, hlen₁, rfl⟩, _, ⟨Y₂, hY₂, hlen₂, rfl⟩, rfl⟩
          refine ⟨Y₁.map Sum.inl ++ Y₂.map Sum.inr,
            (isDipath_series_iff l r _).mpr ⟨Y₁, Y₂, hY₁, hY₂, rfl⟩, ?_, hcost_app cBar Y₁ Y₂⟩
          simp only [List.length_append, List.length_map]
          omega
      rw [hset]
      refine isMinCost_biUnion_finset (Finset.Icc 1 (i.1 - 1)) fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have h1 : j ≤ k := by omega
      have h2 : i.1 - j ≤ k := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact isMinCost_image2_add (hL.2.1 ⟨j, Nat.lt_succ_of_le h1⟩)
        (hR.2.1 ⟨i.1 - j, Nat.lt_succ_of_le h2⟩)
    · simp only [hge, ↓reduceIte]
      have hemp : { w : W | ∃ Y, (series l r).toMultidigraph.IsDipath (series l r).source
          (series l r).sink Y ∧ Y.length = i.1 ∧ Multidigraph.pathCost cBar Y = w } = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro Y hY hlen _
        obtain ⟨Y₁, Y₂, hY₁, hY₂, rfl⟩ := (isDipath_series_iff l r Y).mp hY
        have h1 : 1 ≤ Y₁.length := List.length_pos_of_ne_nil (ne_nil_of_isDipath hY₁)
        have h2 : 1 ≤ Y₂.length := List.length_pos_of_ne_nil (ne_nil_of_isDipath hY₂)
        simp only [List.length_append, List.length_map] at hlen
        omega
      rw [hemp]
      exact isMinCost_empty
  · -- Eq. (5): `optcost[i]`.
    intro i
    rw [IsOptcost, hret.2.1 i]
    have hi_le : i.1 ≤ k := Nat.le_of_lt_succ i.2
    have hset : { w : W | ∃ X Y, (series l r).toMultidigraph.IsDipath (series l r).source
        (series l r).sink X ∧
        (series l r).toMultidigraph.IsDipath (series l r).source (series l r).sink Y ∧
        Multidigraph.recoveryDiff X Y = i.1 ∧
        Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y = w } =
        ⋃ j ∈ Finset.Icc 0 i.1,
          Set.image2 (· + ·)
            { w : W | ∃ X₁ Y₁, l.toMultidigraph.IsDipath l.source l.sink X₁ ∧
                l.toMultidigraph.IsDipath l.source l.sink Y₁ ∧
                Multidigraph.recoveryDiff X₁ Y₁ = j ∧
                Multidigraph.pathCost CL X₁ + Multidigraph.pathCost cBarL Y₁ = w }
            { w : W | ∃ X₂ Y₂, r.toMultidigraph.IsDipath r.source r.sink X₂ ∧
                r.toMultidigraph.IsDipath r.source r.sink Y₂ ∧
                Multidigraph.recoveryDiff X₂ Y₂ = i.1 - j ∧
                Multidigraph.pathCost CR X₂ + Multidigraph.pathCost cBarR Y₂ = w } := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, Set.mem_image2]
      constructor
      · rintro ⟨X, Y, hX, hY, hdiff, rfl⟩
        obtain ⟨X₁, X₂, hX₁, hX₂, rfl⟩ := (isDipath_series_iff l r X).mp hX
        obtain ⟨Y₁, Y₂, hY₁, hY₂, rfl⟩ := (isDipath_series_iff l r Y).mp hY
        rw [recoveryDiff_series_append] at hdiff
        refine ⟨Multidigraph.recoveryDiff X₁ Y₁, ⟨Nat.zero_le _, by omega⟩,
          Multidigraph.pathCost CL X₁ + Multidigraph.pathCost cBarL Y₁,
          ⟨X₁, Y₁, hX₁, hY₁, rfl, rfl⟩,
          Multidigraph.pathCost CR X₂ + Multidigraph.pathCost cBarR Y₂,
          ⟨X₂, Y₂, hX₂, hY₂, by omega, rfl⟩, ?_⟩
        rw [hcost_app C X₁ X₂, hcost_app cBar Y₁ Y₂]
        ac_rfl
      · rintro ⟨j, ⟨_, hj2⟩, _, ⟨X₁, Y₁, hX₁, hY₁, hd₁, rfl⟩,
          _, ⟨X₂, Y₂, hX₂, hY₂, hd₂, rfl⟩, rfl⟩
        refine ⟨X₁.map Sum.inl ++ X₂.map Sum.inr, Y₁.map Sum.inl ++ Y₂.map Sum.inr,
          (isDipath_series_iff l r _).mpr ⟨X₁, X₂, hX₁, hX₂, rfl⟩,
          (isDipath_series_iff l r _).mpr ⟨Y₁, Y₂, hY₁, hY₂, rfl⟩, ?_, ?_⟩
        · rw [recoveryDiff_series_append]; omega
        · rw [hcost_app C X₁ X₂, hcost_app cBar Y₁ Y₂]; ac_rfl
    rw [hset]
    refine isMinCost_biUnion_finset (Finset.Icc 0 i.1) fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have h1 : j ≤ k := by omega
    have h2 : i.1 - j ≤ k := by omega
    simp only [h1, h2, ↓reduceDIte]
    exact isMinCost_image2_add (hL.2.2 ⟨j, Nat.lt_succ_of_le h1⟩)
      (hR.2.2 ⟨i.1 - j, Nat.lt_succ_of_le h2⟩)

/-- **Bottom-up DP correctness (`main.tex`, lines 370–419)**: for every ASP decomposition tree `t`,
`(aspDP t C cBar k).ret` stores the exact values of equations (3), (4), and (5). -/
theorem aspDP_correct : ∀ (t : ASPTree) (C cBar : t.Arc → W) (k : ℕ),
    IsValidTable t C cBar k (aspDP t C cBar k).ret
  | leaf, C, cBar, k => aspLeafInit_correct C cBar k
  | parallel l r, C, cBar, k => by
    simp only [aspDP, TimeM.ret_bind]
    exact aspParallelStep_correct C cBar k
      (aspDP_correct l (fun e => C (Sum.inl e)) (fun e => cBar (Sum.inl e)) k)
      (aspDP_correct r (fun e => C (Sum.inr e)) (fun e => cBar (Sum.inr e)) k)
  | series l r, C, cBar, k => by
    simp only [aspDP, TimeM.ret_bind]
    exact aspSeriesStep_correct C cBar k
      (aspDP_correct l (fun e => C (Sum.inl e)) (fun e => cBar (Sum.inl e)) k)
      (aspDP_correct r (fun e => C (Sum.inr e)) (fun e => cBar (Sum.inr e)) k)

/-- **Theorem 3 (Exact Optimality & Operation Bound, `main.tex`, lines 365–368)**:
`solveRecSPASP` computes the exact optimal value of `Rec SP` with `Φ(X, k)` in any ASP
multidigraph `G` (represented by its binary decomposition tree `t`) in at most
`|A| · (2 k^2 + 8 k + 5)` elementary operations (`O(|A| k^2)`). -/
theorem theorem_asp_recSP (t : ASPTree) (C cBar : t.Arc → W) (k : ℕ) :
    t.toMultidigraph.IsMinRecSPCost C cBar t.source t.sink k (solveRecSPASP t C cBar k).ret ∧
    (solveRecSPASP t C cBar k).time ≤ Fintype.card t.Arc * (2 * k ^ 2 + 8 * k + 5) := by
  have hret_scan : ∀ (l : List (Fin (k + 1))) (tbl : ASPTable W k) (acc : WithTop W),
      (l.foldlM (aspScanStep tbl) acc).ret = acc ⊓ l.toFinset.inf tbl.optcost := by
    intro l
    induction l with
    | nil => intro _ _; simp [TimeM.ret_pure]
    | cons i rest ih =>
      intro tbl acc
      simp only [List.foldlM_cons, TimeM.ret_bind, aspScanStep, ih, List.toFinset_cons,
        Finset.inf_insert]
      ac_rfl
  constructor
  · have hvalid := aspDP_correct t C cBar k
    have hret : (solveRecSPASP t C cBar k).ret =
        (Finset.univ : Finset (Fin (k + 1))).inf (aspDP t C cBar k).ret.optcost := by
      change ((List.finRange (k + 1)).foldlM (aspScanStep (aspDP t C cBar k).ret) ⊤).ret = _
      rw [hret_scan, top_inf_eq]
      congr 1
      ext i
      simp
    rw [hret]
    have hset : t.toMultidigraph.recSPCostSet C cBar t.source t.sink k =
        ⋃ l ∈ (Finset.univ : Finset (Fin (k + 1))),
          { w : W | ∃ X Y, t.toMultidigraph.IsDipath t.source t.sink X ∧
              t.toMultidigraph.IsDipath t.source t.sink Y ∧
              Multidigraph.recoveryDiff X Y = l.1 ∧
              Multidigraph.pathCost C X + Multidigraph.pathCost cBar Y = w } := by
      ext w
      simp only [Multidigraph.mem_recSPCostSet_iff, Multidigraph.inNeighborhood_iff,
        Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨X, Y, hX, ⟨hY, hdiff⟩, rfl⟩
        exact ⟨⟨Multidigraph.recoveryDiff X Y, Nat.lt_succ_of_le hdiff⟩, X, Y, hX, hY, rfl, rfl⟩
      · rintro ⟨l, X, Y, hX, hY, hdiff, rfl⟩
        exact ⟨X, Y, hX, ⟨hY, hdiff ▸ Nat.le_of_lt_succ l.2⟩, rfl⟩
    rw [Multidigraph.isMinRecSPCost_iff_isMinCost, hset]
    exact isMinCost_biUnion_finset Finset.univ fun l _ => hvalid.2.2 l
  · rw [t.card_arc]
    exact solveRecSPASP_time_le t C cBar k

/-- A bundled ASP `Rec SP` instance over `W` for stating the uniform asymptotic `Cslib.CostIsBigO`
complexity bound of Theorem 3. -/
structure ASPRecSPInput (W : Type*) where
  /-- Binary decomposition tree of the ASP multidigraph. -/
  tree : ASPTree
  /-- First-stage arc costs `C`. -/
  costC : tree.Arc → W
  /-- Worst-case second-stage arc costs `cBar`. -/
  costCBar : tree.Arc → W
  /-- Recovery parameter `k`. -/
  k : ℕ

/-- **Theorem 3 (Asymptotic `Cslib.CostIsBigO` bound, `main.tex`, lines 365–368)**:
`solveRecSPASP` solves `Rec SP` with `Φ(X, k)` in any ASP multidigraph `G = (V, A)` in
`O(|A| k^2)` elementary operations. -/
theorem theorem_asp_recSP_isBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun p : ℕ × ℕ => ((p.1 * p.2 ^ 2 : ℕ) : ℝ))
      (fun I : ASPRecSPInput W => (Fintype.card I.tree.Arc, I.k))
      (fun I : ASPRecSPInput W => (solveRecSPASP I.tree I.costC I.costCBar I.k).time) := by
  let F : ℕ × ℕ → ℕ := fun p => p.1 * (2 * p.2 ^ 2 + 8 * p.2 + 5)
  refine Cslib.CostIsBigO.of_le_nat (F := F) ?_ ?_ ?_
  · intro p q hpq
    obtain ⟨hm, hk⟩ := hpq
    dsimp only [F]
    have h1 : p.2 ^ 2 ≤ q.2 ^ 2 := Nat.pow_le_pow_left hk 2
    exact Nat.mul_le_mul hm (by omega)
  · refine Asymptotics.IsBigO.of_bound 15 ?_
    filter_upwards [Filter.eventually_ge_atTop (1, 1)] with p hp
    obtain ⟨hm, hk⟩ := hp
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hm' : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hm
    have hk' : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hk
    have hksq : (p.2 : ℝ) ≤ (p.2 : ℝ) ^ 2 := by nlinarith
    dsimp only [F]
    push_cast
    nlinarith
  · intro I
    exact (theorem_asp_recSP I.tree I.costC I.costCBar I.k).2

end Algorithms

/-- **Corollary (Theorem 3 for `Rob Rec SP`, `main.tex`, Sections 2 & 2.3)**: under interval
uncertainty `U` with `0 ≤ delta e`, `solveRecSPASP` with `cBar = upperScenario cHat delta`
solves `Rob Rec SP` in any ASP multidigraph in `O(|A| k^2)` elementary operations. -/
theorem theorem_asp_robRecSP (t : ASPTree) (C cHat : t.Arc → ℝ) {delta : t.Arc → ℝ}
    (hdelta : ∀ e, 0 ≤ delta e) (k : ℕ) :
    let res := solveRecSPASP t C (Multidigraph.upperScenario cHat delta) k
    t.toMultidigraph.IsMinRobRecSPCost C cHat delta t.source t.sink k res.ret ∧
    res.time ≤ Fintype.card t.Arc * (2 * k ^ 2 + 8 * k + 5) := by
  have h := theorem_asp_recSP t C (Multidigraph.upperScenario cHat delta) k
  exact ⟨(t.toMultidigraph.isMinRobRecSPCost_iff_isMinRecSPCost C hdelta t.source t.sink k _).mpr
    h.1, h.2⟩

end ASPTree

end Papers.arxiv_2309_02816

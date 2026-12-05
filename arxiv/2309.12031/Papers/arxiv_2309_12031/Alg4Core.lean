module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Jäger, Philipp Warode, "Simple
   Approximation Algorithms for Minimizing the Total Weighted Completion Time of
   Precedence-Constrained Jobs", arXiv:2309.12031, https://arxiv.org/abs/2309.12031. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Computability.RAM.Cost
public import Papers.arxiv_2309_12031.McNaughtonWrap
public import Papers.arxiv_2309_12031.ParametricFlow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 4 Core: Strongly Polynomial Virtual Schedule, Wrap-Around, and Encoding Length

Computable `TimeM ℕ` implementation of Algorithm 4 (`main.tex:504–540`) on integral instances
`IntegralInstance n`, together with:

* `posAvailDec`: `O(n²)` reverse-BFS computation of `F⁺(U)`.
* `alg4Rate`, `pickMinTau`, `alg4VirtStep`, `alg4VirtLoop`, `alg4WrapLoop`, `alg4`: full
  two-phase Algorithm 4 (virtual schedule via GGT89 + McNaughton wrap-around).
* `alg4_time_bound`: `O(n⁴)` running-time bound (`≤ 30 * (n + 4) ^ 4`).
* `alg4_segments_le`: `≤ 2 * n ^ 2` segment / preemption bound (`Corollary 5.2`).
* `inputBitLength`, `alg4_encoding_length_poly`: **Lemma A.1** (`lem:encoding-length`,
  `main.tex:596–609`) proving that every rational number computed during Algorithm 4 has
  binary encoding length polynomially bounded in `inputBitLength I m` via `Cslib.RAM.bitLength`.
-/

public section

namespace Papers.arxiv_2309_12031

open Finset Cslib.Algorithms.Lean Cslib.RAM

/-! ### `O(n²)` reverse-BFS computation of `F⁺(U)` -/

section PosAvailBFS

/-- Queue-based reverse BFS inside `U` starting from positive-weight jobs `{j ∈ U | 0 < I.w j}`.
Runs in at most `n²` ticks and computes `{u ∈ U | ∃ j ∈ U, I.Reachable u j ∧ 0 < I.w j}`. -/
def revReachAux {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec] (U : Finset (Fin n)) :
    ℕ → Finset (Fin n) → List (Fin n) → TimeM ℕ (Finset (Fin n))
  | 0, vis, _ => pure vis
  | _ + 1, vis, [] => pure vis
  | k + 1, vis, v :: rest => do
    TimeM.tick n
    let newPreds :=
      (List.finRange n).filter fun u : Fin n => decide (u ∈ U ∧ u ∉ vis ∧ I.prec u v)
    revReachAux I U k (vis ∪ newPreds.toFinset) (rest ++ newPreds)

/-- Computable `O(n²)` evaluation of `F⁺(U) = {i ∈ F(U) | ∃ j ∈ U, I.Reachable i j ∧ 0 < w_j}`. -/
def posAvailDec {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec] (U : Finset (Fin n)) :
    TimeM ℕ (Finset (Fin n)) := do
  TimeM.tick n
  let seeds := (List.finRange n).filter fun j : Fin n => decide (j ∈ U ∧ 0 < I.w j)
  let vis ← revReachAux I U n seeds.toFinset seeds
  pure ((availDec I U).filter fun i => i ∈ vis)

private theorem revReachAux_time_le {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    (U : Finset (Fin n)) (k : ℕ) :
    ∀ (vis : Finset (Fin n)) (q : List (Fin n)), (revReachAux I U k vis q).time ≤ k * n := by
  induction k with
  | zero => intro _ _; simp [revReachAux]
  | succ k ih =>
    intro vis q
    cases q with
    | nil => simp [revReachAux]
    | cons v rest =>
      dsimp only [revReachAux]
      simp only [TimeM.time_bind, TimeM.time_tick]
      let np := (List.finRange n).filter fun u => decide (u ∈ U ∧ u ∉ vis ∧ I.prec u v)
      have h1 := ih (vis ∪ np.toFinset) (rest ++ np)
      dsimp only [np] at h1
      have heq : (k + 1) * n = n + k * n := by ring
      omega

theorem posAvailDec_time_le {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    (U : Finset (Fin n)) :
    (posAvailDec I U).time ≤ n * n + n := by
  dsimp only [posAvailDec]
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  let seeds := (List.finRange n).filter fun j : Fin n => decide (j ∈ U ∧ 0 < I.w j)
  have h1 := revReachAux_time_le I U n seeds.toFinset seeds
  dsimp only [seeds] at h1
  omega

private theorem revReachAux_spec {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    {U : Finset (Fin n)} (hU : I.toSchedulingInstance.IsUpwardClosed U) (k : ℕ) :
    ∀ (vis : Finset (Fin n)) (q : List (Fin n)),
      (∀ u ∈ vis, u ∈ U ∧ ∃ j ∈ U, I.toSchedulingInstance.Reachable u j ∧ 0 < I.w j) →
      (∀ j ∈ U, 0 < I.w j → j ∈ vis) →
      q.Nodup →
      (∀ v ∈ q, v ∈ vis) →
      (∀ v ∈ vis, v ∉ q → ∀ u ∈ U, I.prec u v → u ∈ vis) →
      n ≤ vis.card - q.length + k →
      ∀ u : Fin n, u ∈ (revReachAux I U k vis q).ret ↔
        u ∈ U ∧ ∃ j ∈ U, I.toSchedulingInstance.Reachable u j ∧ 0 < I.w j := by
  induction k with
  | zero =>
    intro vis q hsub hseeds hnd hqvis hexp hk
    dsimp only [revReachAux]
    rw [TimeM.ret_pure]
    have hq_nil : q = [] := by
      have hqlen : q.length ≤ vis.card := by
        rw [← List.toFinset_card_of_nodup hnd]
        exact Finset.card_le_card fun x hx => hqvis x (List.mem_toFinset.mp hx)
      have hvis_le : vis.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ vis
      have h0 : q.length = 0 := by omega
      exact List.eq_nil_of_length_eq_zero h0
    have hclosed : ∀ v ∈ vis, ∀ u ∈ U, I.prec u v → u ∈ vis := fun v hv =>
      hexp v hv (by simp [hq_nil])
    intro u
    constructor
    · exact hsub u
    · rintro ⟨huU, j, hjU, huj, hwj⟩
      have hrel := I.toSchedulingInstance.reachable_iff.mp huj
      clear huj
      revert huU
      induction hrel using Relation.ReflTransGen.head_induction_on with
      | refl => intro _; exact hseeds j hjU hwj
      | @head a b hab hbj ih =>
        intro haU
        have hbU : b ∈ U := (I.toSchedulingInstance.isUpwardClosed_iff.mp hU) haU hab
        exact hclosed b (ih hbU) a haU hab
  | succ k ih =>
    intro vis q hsub hseeds hnd hqvis hexp hk
    cases q with
    | nil =>
      dsimp only [revReachAux]
      rw [TimeM.ret_pure]
      have hclosed : ∀ v ∈ vis, ∀ u ∈ U, I.prec u v → u ∈ vis := fun v hv =>
        hexp v hv (by simp)
      intro u
      constructor
      · exact hsub u
      · rintro ⟨huU, j, hjU, huj, hwj⟩
        have hrel := I.toSchedulingInstance.reachable_iff.mp huj
        clear huj
        revert huU
        induction hrel using Relation.ReflTransGen.head_induction_on with
        | refl => intro _; exact hseeds j hjU hwj
        | @head a b hab hbj ih =>
          intro haU
          have hbU : b ∈ U := (I.toSchedulingInstance.isUpwardClosed_iff.mp hU) haU hab
          exact hclosed b (ih hbU) a haU hab
    | cons v rest =>
      dsimp only [revReachAux]
      simp only [TimeM.ret_bind]
      let newPreds :=
        (List.finRange n).filter fun u : Fin n => decide (u ∈ U ∧ u ∉ vis ∧ I.prec u v)
      have hnp_nd : newPreds.Nodup := (List.nodup_finRange n).filter _
      have hnp_mem : ∀ u, u ∈ newPreds ↔ u ∈ U ∧ u ∉ vis ∧ I.prec u v := fun u => by
        simp [newPreds]
      have hv_vis : v ∈ vis := hqvis v List.mem_cons_self
      have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hdisj_np : Disjoint vis newPreds.toFinset := Finset.disjoint_left.mpr fun u hu hnp =>
        ((hnp_mem u).mp (List.mem_toFinset.mp hnp)).2.1 hu
      have hcard_union : (vis ∪ newPreds.toFinset).card = vis.card + newPreds.length := by
        rw [Finset.card_union_of_disjoint hdisj_np, List.toFinset_card_of_nodup hnp_nd]
      have hnd' : (rest ++ newPreds).Nodup := by
        rw [List.nodup_append]
        refine ⟨hrest_nd, hnp_nd, fun a ha b hb hEq => ?_⟩
        subst hEq
        exact ((hnp_mem a).mp hb).2.1 (hqvis a (List.mem_cons_of_mem v ha))
      have hqlen_le : rest.length + 1 ≤ vis.card := by
        have h1 : (v :: rest).toFinset.card ≤ vis.card :=
          Finset.card_le_card fun x hx => hqvis x (List.mem_toFinset.mp hx)
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at h1
        exact h1
      have hsub' : ∀ u ∈ vis ∪ newPreds.toFinset,
          u ∈ U ∧ ∃ j ∈ U, I.toSchedulingInstance.Reachable u j ∧ 0 < I.w j := by
        intro u hu
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact hsub u h1
        · obtain ⟨huU, _, huv⟩ := (hnp_mem u).mp (List.mem_toFinset.mp h2)
          obtain ⟨_, j, hjU, hvj, hwj⟩ := hsub v hv_vis
          exact ⟨huU, j, hjU,
            I.toSchedulingInstance.reachable_trans (I.toSchedulingInstance.reachable_of_prec huv)
              hvj, hwj⟩
      have hseeds' : ∀ j ∈ U, 0 < I.w j → j ∈ vis ∪ newPreds.toFinset := fun j hjU hwj =>
        Finset.mem_union_left _ (hseeds j hjU hwj)
      have hqvis' : ∀ w ∈ rest ++ newPreds, w ∈ vis ∪ newPreds.toFinset := by
        intro w hw
        rcases List.mem_append.mp hw with h1 | h2
        · exact Finset.mem_union_left _ (hqvis w (List.mem_cons_of_mem v h1))
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h2)
      have hexp' : ∀ w ∈ vis ∪ newPreds.toFinset, w ∉ rest ++ newPreds →
          ∀ u ∈ U, I.prec u w → u ∈ vis ∪ newPreds.toFinset := by
        intro w hw hwnot u huU huw
        have hwnot_rest : w ∉ rest := fun h => hwnot (List.mem_append_left _ h)
        have hwnot_np : w ∉ newPreds := fun h => hwnot (List.mem_append_right _ h)
        have hw_vis : w ∈ vis := by
          rcases Finset.mem_union.mp hw with h1 | h2
          · exact h1
          · exact absurd (List.mem_toFinset.mp h2) hwnot_np
        by_cases hwv : w = v
        · subst hwv
          by_cases huvis : u ∈ vis
          · exact Finset.mem_union_left _ huvis
          · exact Finset.mem_union_right _
              (List.mem_toFinset.mpr ((hnp_mem u).mpr ⟨huU, huvis, huw⟩))
        · exact Finset.mem_union_left _
            (hexp w hw_vis (fun h => by
              rcases List.mem_cons.mp h with rfl | h'
              · exact hwv rfl
              · exact hwnot_rest h') u huU huw)
      have hk' : n ≤ (vis ∪ newPreds.toFinset).card - (rest ++ newPreds).length + k := by
        rw [hcard_union, List.length_append]
        rw [List.length_cons] at hk
        omega
      exact ih (vis ∪ newPreds.toFinset) (rest ++ newPreds) hsub' hseeds' hnd' hqvis' hexp' hk'

theorem posAvailDec_eq_posAvailable {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    {U : Finset (Fin n)} (hU : I.toSchedulingInstance.IsUpwardClosed U) :
    (posAvailDec I U).ret = I.toSchedulingInstance.posAvailable U := by
  dsimp only [posAvailDec]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  let seeds := (List.finRange n).filter fun j : Fin n => decide (j ∈ U ∧ 0 < I.w j)
  have hseeds_nd : seeds.Nodup := (List.nodup_finRange n).filter _
  have hseeds_mem : ∀ j, j ∈ seeds ↔ j ∈ U ∧ 0 < I.w j := fun j => by simp [seeds]
  have hvis := revReachAux_spec I hU n seeds.toFinset seeds
    (fun u hu => by
      obtain ⟨huU, hwu⟩ := (hseeds_mem u).mp (List.mem_toFinset.mp hu)
      exact ⟨huU, u, huU, I.toSchedulingInstance.reachable_refl u, hwu⟩)
    (fun j hjU hwj => List.mem_toFinset.mpr ((hseeds_mem j).mpr ⟨hjU, hwj⟩))
    hseeds_nd
    (fun v hv => List.mem_toFinset.mpr hv)
    (fun v hv hnot => absurd (List.mem_toFinset.mp hv) hnot)
    (by omega)
  ext i
  simp only [Finset.mem_filter, availDec_eq_available, SchedulingInstance.mem_posAvailable]
  rw [hvis i]
  constructor
  · rintro ⟨hiF, _, j, hjU, hij, hwj⟩
    refine ⟨hiF, j, hjU, hij, ?_⟩
    change (0 : ℝ) < (I.w j : ℝ)
    exact_mod_cast hwj
  · rintro ⟨hiF, j, hjU, hij, hwj⟩
    refine ⟨hiF, I.toSchedulingInstance.available_subset U hiF, j, hjU, hij, ?_⟩
    change (0 : ℝ) < (I.w j : ℝ) at hwj
    exact_mod_cast hwj

end PosAvailBFS

/-! ### Algorithm 4 data structures, rate oracle, virtual simulation, and wrap-around -/

section Alg4Def

/-- Input binary encoding length `L = n + bitLength m + ∑_j (bitLength p_j + bitLength w_j)`
measured via `Cslib.RAM.bitLength`. -/
@[expose] def inputBitLength {n : ℕ} (I : IntegralInstance n) (m : ℕ) : ℕ :=
  n + bitLength m + ∑ j : Fin n, (bitLength (I.p j) + bitLength (I.w j))

/-- Uniform common-denominator and magnitude bound satisfied by every rational appearing during
Algorithm 4 (`Lemma A.1`). -/
@[expose] def Alg4PolyRatBound {n : ℕ} (I : IntegralInstance n) (m : ℕ) (q : ℚ) : Prop :=
  ∃ D B : ℕ,
    0 < D ∧
    D ≤ max m ((max 1 I.totalWeight) ^ n) ∧
    B ≤ (n + 5) * ((m + 1) * (I.totalWeight + 1) + 4 * I.totalProc +
          I.totalProc * (I.totalWeight + 1) + 1) ∧
    RatDvdBound D (B : ℚ) q

/-- One virtual-schedule interval `[tStart, tEnd]` produced by an iteration of Algorithm 4. -/
structure Alg4VirtInterval (n : ℕ) where
  /-- Rational start time `t_k` of the interval. -/
  tStart : ℚ
  /-- Rational end time `t_{k+1} = C'_{j_k}` of the interval. -/
  tEnd : ℚ
  /-- Per-job virtual work increment `Δ_j = Y_j(t_{k+1}) - Y_j(t_k)` during this interval. -/
  delta : Fin n → ℚ
  /-- Unfinished job set `U` at the start of this interval. -/
  unfinished : Finset (Fin n)

/-- Output of the single-step rate oracle inside Algorithm 4. -/
structure Alg4RateResult (n : ℕ) where
  /-- Positive integer rate denominator `α ∈ [1, max 1 W]`. -/
  alpha : ℕ
  /-- Positive integer breakpoint denominator `ρ ∈ [1, max 1 m]`. -/
  rho : ℕ
  /-- Integral rate numerators `υ_i ≤ α` so that `R_i = υ_i / α`. -/
  upsilon : Fin n → ℕ
  /-- All intermediate rationals produced while computing the rate vector. -/
  traceRats : List ℚ

/-- Single-step rate computation for Algorithm 4 (`main.tex:510–512`):
calls `ggtParametricSolver` when `m < |F⁺(U)|`, runs all of `F⁺(U)` at rate `1` when
`0 < |F⁺(U)| ≤ m`, and runs the first available job at rate `1` when `F⁺(U) = ∅`. -/
def alg4Rate {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    (U : Finset (Fin n)) (m : ℕ) : TimeM ℕ (Alg4RateResult n) := do
  let Fpos ← posAvailDec I U
  if m < Fpos.card then
    let g ← ggtParametricSolver I U m
    let F := availDec I U
    pure ⟨g.alpha, g.rho, fun i => if i ∈ F then g.upsilon i else 0,
      ((g.alpha : ℚ) / (g.rho : ℚ)) :: g.traceRats⟩
  else if Fpos.Nonempty then
    pure ⟨1, 1, fun i => if i ∈ Fpos then 1 else 0, []⟩
  else
    let F := availDec I U
    match (List.finRange n).find? fun i => decide (i ∈ F) with
    | some i₀ => pure ⟨1, 1, fun i => if i = i₀ then 1 else 0, []⟩
    | none => pure ⟨1, 1, fun _ => 0, []⟩

/-- Computable `O(n)` minimum-remaining-time scan over `L` for jobs with `0 < υ i`. -/
def pickMinTauAux {n : ℕ} (rem : Fin n → ℚ) (α : ℕ) (υ : Fin n → ℕ) :
    List (Fin n) → Option (Fin n × ℚ) → TimeM ℕ (Option (Fin n × ℚ))
  | [], best => pure best
  | i :: is, best => do
    TimeM.tick 1
    if 0 < υ i then
      let τ : ℚ := rem i * (α : ℚ) / (υ i : ℚ)
      let best' := match best with
        | none => some (i, τ)
        | some (j, τj) => if τ < τj then some (i, τ) else some (j, τj)
      pickMinTauAux rem α υ is best'
    else
      pickMinTauAux rem α υ is best

/-- Internal state of Algorithm 4's virtual-schedule loop (`main.tex:507–518`). -/
structure Alg4VirtState (n : ℕ) where
  /-- Unfinished jobs `U`. -/
  U : Finset (Fin n)
  /-- Current virtual clock `t`. -/
  t : ℚ
  /-- Virtual work `Y_j(t)` completed on each job so far. -/
  Y : Fin n → ℚ
  /-- Recorded virtual completion time `C'_j` for finished jobs. -/
  virtComp : Fin n → ℚ
  /-- Virtual completion order in reverse (newest job at head). -/
  revOrder : List (Fin n)
  /-- Recorded virtual intervals in reverse chronological order. -/
  revIntervals : List (Alg4VirtInterval n)
  /-- Running trace of all rationals computed so far. -/
  allRats : List ℚ

/-- Initial state of Algorithm 4's virtual-schedule loop (`t = 0, U = univ, Y = 0`). -/
@[expose] def alg4InitState (n : ℕ) : Alg4VirtState n where
  U := Finset.univ
  t := 0
  Y := fun _ => 0
  virtComp := fun _ => 0
  revOrder := []
  revIntervals := []
  allRats := []

theorem alg4InitState_U (n : ℕ) : (alg4InitState n).U = Finset.univ := rfl

theorem alg4InitState_t (n : ℕ) : (alg4InitState n).t = 0 := rfl

theorem alg4InitState_Y (n : ℕ) (j : Fin n) : (alg4InitState n).Y j = 0 := rfl

/-- One iteration of Algorithm 4's virtual-schedule loop (`main.tex:509–518`). -/
def alg4VirtStep {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec] (m : ℕ)
    (st : Alg4VirtState n) : TimeM ℕ (Alg4VirtState n) := do
  if _hne : st.U.Nonempty then
    let F := availDec I st.U
    let rr ← alg4Rate I st.U m
    let rem : Fin n → ℚ := fun i => (I.p i : ℚ) - st.Y i
    let picked ← pickMinTauAux rem rr.alpha rr.upsilon (List.finRange n) none
    TimeM.tick (2 * n + 2)
    match picked with
    | none => pure st
    | some (j₀, Δ) =>
      let t' : ℚ := st.t + Δ
      let Y' : Fin n → ℚ := fun k =>
        if k ∈ F then
          st.Y k + ((rr.upsilon k : ℚ) / (rr.upsilon j₀ : ℚ)) * ((I.p j₀ : ℚ) - st.Y j₀)
        else st.Y k
      let delta : Fin n → ℚ := fun k => if k ∈ F then Y' k - st.Y k else 0
      let rateRats : List ℚ := (List.finRange n).map fun i => (rr.upsilon i : ℚ) / (rr.alpha : ℚ)
      let tauRats : List ℚ := ((List.finRange n).filter fun i => decide (0 < rr.upsilon i)).map
        fun i => rem i * (rr.alpha : ℚ) / (rr.upsilon i : ℚ)
      let yRats : List ℚ := (List.finRange n).map Y'
      let dRats : List ℚ := (List.finRange n).map delta
      let stepRats : List ℚ :=
        t' :: Δ :: (rr.traceRats ++ rateRats ++ tauRats ++ yRats ++ dRats)
      let iv : Alg4VirtInterval n := ⟨st.t, t', delta, st.U⟩
      pure
        { U := st.U.erase j₀
          t := t'
          Y := Y'
          virtComp := Function.update st.virtComp j₀ t'
          revOrder := j₀ :: st.revOrder
          revIntervals := iv :: st.revIntervals
          allRats := stepRats ++ st.allRats }
  else
    pure st

/-- `k`-iteration virtual-schedule loop of Algorithm 4. -/
@[expose] def alg4VirtLoop {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec] (m : ℕ) :
    ℕ → Alg4VirtState n → TimeM ℕ (Alg4VirtState n)
  | 0, st => pure st
  | k + 1, st => do
    let st' ← alg4VirtStep I m st
    alg4VirtLoop I m k st'

theorem alg4VirtLoop_zero {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec] (m : ℕ)
    (st : Alg4VirtState n) : alg4VirtLoop I m 0 st = pure st := rfl

theorem alg4VirtLoop_succ {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec] (m : ℕ)
    (k : ℕ) (st : Alg4VirtState n) :
    alg4VirtLoop I m (k + 1) st = (alg4VirtStep I m st >>= fun st' => alg4VirtLoop I m k st') := rfl

/-- Second part of Algorithm 4 (`main.tex:519–538`): apply McNaughton's wrap-around rule on each
chronological virtual interval `[t_k, t_{k+1}]` in order `order`. -/
@[expose] def alg4WrapLoop {n : ℕ} (order : List (Fin n)) :
    List (Alg4VirtInterval n) → TimeM ℕ (List (List (MachineSegment n)))
  | [] => pure []
  | iv :: ivs => do
    let segs ← mcnaughtonInterval iv.tStart iv.tEnd iv.delta order
    let rest ← alg4WrapLoop order ivs
    pure (segs :: rest)

theorem alg4WrapLoop_nil {n : ℕ} (order : List (Fin n)) : alg4WrapLoop order [] = pure [] := rfl

theorem alg4WrapLoop_cons {n : ℕ} (order : List (Fin n)) (iv : Alg4VirtInterval n)
    (ivs : List (Alg4VirtInterval n)) :
    alg4WrapLoop order (iv :: ivs) =
      (mcnaughtonInterval iv.tStart iv.tEnd iv.delta order >>= fun segs =>
        alg4WrapLoop order ivs >>= fun rest => pure (segs :: rest)) := rfl

/-- Output of Algorithm 4 (`alg4`). -/
structure Alg4Output (n : ℕ) where
  /-- Virtual completion order of jobs (`C'_1 ≤ ... ≤ C'_n`). -/
  order : List (Fin n)
  /-- Rational virtual completion time `C'_j` for each job `j`. -/
  virtualCompletion : Fin n → ℚ
  /-- Chronological virtual intervals `[t_0, t_1], ..., [t_{n-1}, t_n]`. -/
  intervals : List (Alg4VirtInterval n)
  /-- Per-interval McNaughton machine segments paired 1:1 with `intervals`. -/
  intervalSegments : List (List (MachineSegment n))
  /-- Flattened list of all machine segments (`≤ 2 * n²` segments / preemptions). -/
  segments : List (MachineSegment n)
  /-- Complete trace of all rational numbers appearing in Algorithm 4 (including GGT89 and
  McNaughton segment endpoints). -/
  allRats : List ℚ

/-- **Algorithm 4** (`main.tex:504–540`): strongly polynomial `3`-approximation for clairvoyant
preemptive parallel-machine scheduling (`P | prec, pmtn | ∑ w_j C_j`). -/
@[expose] def alg4 {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec] (m : ℕ) :
    TimeM ℕ (Alg4Output n) := do
  let stF ← alg4VirtLoop I m n (alg4InitState n)
  let order := stF.revOrder.reverse
  let ivs := stF.revIntervals.reverse
  let ivSegs ← alg4WrapLoop order ivs
  let flatSegs := ivSegs.flatten
  let segRats := flatSegs.flatMap fun s => [s.start, s.stop]
  pure
    { order := order
      virtualCompletion := stF.virtComp
      intervals := ivs
      intervalSegments := ivSegs
      segments := flatSegs
      allRats := segRats ++ stF.allRats }

/-- Output and time decomposition of `alg4`. -/
theorem alg4_ret_and_time {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec] (m : ℕ) :
    let stF := (alg4VirtLoop I m n (alg4InitState n)).ret
    let order := stF.revOrder.reverse
    let ivs := stF.revIntervals.reverse
    let ivSegs := (alg4WrapLoop order ivs).ret
    let flatSegs := ivSegs.flatten
    let segRats := flatSegs.flatMap fun s => [s.start, s.stop]
    (alg4 I m).ret =
      { order := order
        virtualCompletion := stF.virtComp
        intervals := ivs
        intervalSegments := ivSegs
        segments := flatSegs
        allRats := segRats ++ stF.allRats } ∧
    (alg4 I m).time =
      (alg4VirtLoop I m n (alg4InitState n)).time + (alg4WrapLoop order ivs).time := by
  simp [alg4]

end Alg4Def

/-! ### Correctness, `O(n⁴)` time bound, `≤ 2n²` segments, and Lemma A.1 -/

section Alg4Spec

theorem bitLength_sum_le {α : Type*} (S : Finset α) (f : α → ℕ) :
    bitLength (∑ x ∈ S, f x) ≤ (∑ x ∈ S, bitLength (f x)) + 1 := by
  classical
  induction S using Finset.induction with
  | empty => simp [bitLength_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd := bitLength_add_le (f a) (∑ x ∈ s, f x)
    omega

theorem bitLength_le_self_add_one (k : ℕ) : bitLength k ≤ k + 1 := by
  have h1 : k < 2 ^ (k + 1) := by
    calc k < 2 ^ k := Nat.lt_two_pow_self
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
  exact (bitLength_le_iff (Nat.succ_ne_zero k)).mpr h1

/-- **Lemma A.1 helper**: any rational satisfying `Alg4PolyRatBound I m q` has binary encoding
length `≤ 20 * (inputBitLength I m + 1) ^ 2`. -/
theorem ratBitLength_le_of_alg4PolyRatBound {n : ℕ} {I : IntegralInstance n} {m : ℕ} {q : ℚ}
    (hq : Alg4PolyRatBound I m q) :
    ratBitLength q ≤ 20 * (inputBitLength I m + 1) ^ 2 := by
  rcases hq with ⟨D, B, hD_pos, hD_le, hB_le, hrat⟩
  have hrb := (ratBitLength_le_of_ratDvdBound hD_pos hrat).2.2.2
  set L := inputBitLength I m
  have hn_le : n ≤ L := by dsimp only [L, inputBitLength]; omega
  have hbm_le : bitLength m ≤ L := by dsimp only [L, inputBitLength]; omega
  have hW_bl : bitLength I.totalWeight ≤ L + 1 := by
    have h1 := bitLength_sum_le (Finset.univ : Finset (Fin n)) I.w
    have h2 : ∑ j : Fin n, bitLength (I.w j) ≤
        ∑ j : Fin n, (bitLength (I.p j) + bitLength (I.w j)) :=
      Finset.sum_le_sum fun j _ => Nat.le_add_left _ _
    rw [I.totalWeight_eq]
    dsimp only [L, inputBitLength] at *
    omega
  have hP_bl : bitLength I.totalProc ≤ L + 1 := by
    have h1 := bitLength_sum_le (Finset.univ : Finset (Fin n)) I.p
    have h2 : ∑ j : Fin n, bitLength (I.p j) ≤
        ∑ j : Fin n, (bitLength (I.p j) + bitLength (I.w j)) :=
      Finset.sum_le_sum fun j _ => Nat.le_add_right _ _
    rw [I.totalProc_eq]
    dsimp only [L, inputBitLength] at *
    omega
  have h1_bl : bitLength 1 = 1 := by rw [bitLength_eq_size (by decide)]; decide
  have hmax1W_bl : bitLength (max 1 I.totalWeight) ≤ L + 1 := by
    rcases le_total 1 I.totalWeight with h | h
    · rw [max_eq_right h]; exact hW_bl
    · rw [max_eq_left h, h1_bl]; omega
  have hD_bl : bitLength D ≤ (L + 1) ^ 2 + 1 := by
    have h1 : bitLength D ≤ bitLength (max m ((max 1 I.totalWeight) ^ n)) := bitLength_mono hD_le
    rcases le_total m ((max 1 I.totalWeight) ^ n) with hle | hle
    · rw [max_eq_right hle] at h1
      have hp := bitLength_pow_le (max 1 I.totalWeight) n
      have hmul : n * bitLength (max 1 I.totalWeight) ≤ (L + 1) ^ 2 := by
        calc n * bitLength (max 1 I.totalWeight)
            ≤ (L + 1) * (L + 1) := Nat.mul_le_mul (by omega) hmax1W_bl
          _ = (L + 1) ^ 2 := by ring
      omega
    · rw [max_eq_left hle] at h1
      have hsq : L ≤ (L + 1) ^ 2 := by nlinarith
      omega
  have hL1 : 1 ≤ L := by
    have hbl_ge1 : ∀ k, 1 ≤ bitLength k := fun k => by dsimp only [bitLength]; omega
    have := hbl_ge1 m
    omega
  have hB_bl : bitLength B ≤ 6 * L + 15 := by
    have h0 := bitLength_mono hB_le
    have hbm1 : bitLength (m + 1) ≤ L + 1 :=
      (bitLength_add_le m 1).trans (by rw [h1_bl]; omega)
    have hbW1 : bitLength (I.totalWeight + 1) ≤ L + 2 :=
      (bitLength_add_le I.totalWeight 1).trans (by rw [h1_bl]; omega)
    have hbP4 : bitLength (4 * I.totalProc) ≤ L + 4 := by
      have h4 : bitLength 4 = 3 := by rw [bitLength_eq_size (by decide)]; decide
      exact (bitLength_mul_le 4 I.totalProc).trans (by omega)
    have h1 : bitLength ((m + 1) * (I.totalWeight + 1)) ≤ 2 * L + 3 :=
      (bitLength_mul_le _ _).trans (by omega)
    have h2 : bitLength (I.totalProc * (I.totalWeight + 1)) ≤ 2 * L + 3 :=
      (bitLength_mul_le _ _).trans (by omega)
    have h3 : bitLength ((m + 1) * (I.totalWeight + 1) + 4 * I.totalProc +
        I.totalProc * (I.totalWeight + 1) + 1) ≤ 5 * L + 11 := by
      have ha := bitLength_add_le ((m + 1) * (I.totalWeight + 1) + 4 * I.totalProc +
        I.totalProc * (I.totalWeight + 1)) 1
      have hb := bitLength_add_le ((m + 1) * (I.totalWeight + 1) + 4 * I.totalProc)
        (I.totalProc * (I.totalWeight + 1))
      have hc := bitLength_add_le ((m + 1) * (I.totalWeight + 1)) (4 * I.totalProc)
      omega
    have h4 := bitLength_mul_le (n + 5) ((m + 1) * (I.totalWeight + 1) + 4 * I.totalProc +
      I.totalProc * (I.totalWeight + 1) + 1)
    have hb5 : bitLength 5 = 3 := by rw [bitLength_eq_size (by decide)]; decide
    have hbn5' : bitLength (n + 5) ≤ L + 4 := by
      have := bitLength_add_le n 5
      have := bitLength_le_self_add_one n
      omega
    omega
  clear * - hrb hD_bl hB_bl hL1
  nlinarith

private theorem pickMinTauAux_spec {n : ℕ} (rem : Fin n → ℚ) (α : ℕ) (υ : Fin n → ℕ)
    (L : List (Fin n)) :
    ∀ (best : Option (Fin n × ℚ)),
      (pickMinTauAux rem α υ L best).time = L.length ∧
      (∀ j τ, best = some (j, τ) →
        ∃ j₀ τ₀, (pickMinTauAux rem α υ L best).ret = some (j₀, τ₀) ∧
          ((j₀ = j ∧ τ₀ = τ) ∨ (j₀ ∈ L ∧ 0 < υ j₀ ∧ τ₀ = rem j₀ * (α : ℚ) / (υ j₀ : ℚ))) ∧
          τ₀ ≤ τ ∧ ∀ i ∈ L, 0 < υ i → τ₀ ≤ rem i * (α : ℚ) / (υ i : ℚ)) ∧
      (best = none → (∃ i ∈ L, 0 < υ i) →
        ∃ j₀ τ₀, (pickMinTauAux rem α υ L best).ret = some (j₀, τ₀) ∧
          j₀ ∈ L ∧ 0 < υ j₀ ∧ τ₀ = rem j₀ * (α : ℚ) / (υ j₀ : ℚ) ∧
          ∀ i ∈ L, 0 < υ i → τ₀ ≤ rem i * (α : ℚ) / (υ i : ℚ)) := by
  induction L with
  | nil =>
    intro best
    refine ⟨by simp [pickMinTauAux], ?_, ?_⟩
    · intro j τ hbest
      refine ⟨j, τ, by simp [pickMinTauAux, hbest], Or.inl ⟨rfl, rfl⟩, le_rfl,
        fun _ hi => by simp at hi⟩
    · intro _ ⟨_, hi, _⟩; simp at hi
  | cons i is ih =>
    intro best
    dsimp only [pickMinTauAux]
    simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.length_cons]
    by_cases hυ : 0 < υ i
    · simp only [hυ, ↓reduceIte]
      let τi : ℚ := rem i * (α : ℚ) / (υ i : ℚ)
      let best' := match best with
        | none => some (i, τi)
        | some (j, τj) => if τi < τj then some (i, τi) else some (j, τj)
      have hrec := ih best'
      refine ⟨by dsimp only [best', τi] at hrec; omega, ?_, ?_⟩
      · intro j τ hbest
        have hbest' : best' = if τi < τ then some (i, τi) else some (j, τ) := by
          simp [best', hbest]
        by_cases hlt : τi < τ
        · have hb1 : best' = some (i, τi) := by rw [hbest', ite_eq_left hlt]
          obtain ⟨j₀, τ₀, hret, hsrc, hle_i, hle_is⟩ := hrec.2.1 i τi hb1
          refine ⟨j₀, τ₀, hret, ?_, hle_i.trans hlt.le, fun x hx hυx => ?_⟩
          · rcases hsrc with ⟨rfl, rfl⟩ | ⟨hjis, hυj, hτj⟩
            · exact Or.inr ⟨List.mem_cons_self, hυ, rfl⟩
            · exact Or.inr ⟨List.mem_cons_of_mem i hjis, hυj, hτj⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact hle_i
            · exact hle_is x hx' hυx
        · have hb1 : best' = some (j, τ) := by rw [hbest', ite_eq_right hlt]
          obtain ⟨j₀, τ₀, hret, hsrc, hle_j, hle_is⟩ := hrec.2.1 j τ hb1
          refine ⟨j₀, τ₀, hret, ?_, hle_j, fun x hx hυx => ?_⟩
          · rcases hsrc with ⟨rfl, rfl⟩ | ⟨hjis, hυj, hτj⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨List.mem_cons_of_mem i hjis, hυj, hτj⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact hle_j.trans (not_lt.mp hlt)
            · exact hle_is x hx' hυx
      · intro hnone _
        have hb1 : best' = some (i, τi) := by simp [best', hnone]
        obtain ⟨j₀, τ₀, hret, hsrc, hle_i, hle_is⟩ := hrec.2.1 i τi hb1
        refine ⟨j₀, τ₀, hret, ?_, ?_, ?_, fun x hx hυx => ?_⟩
        · rcases hsrc with ⟨rfl, _⟩ | ⟨hjis, _, _⟩
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem i hjis
        · rcases hsrc with ⟨rfl, _⟩ | ⟨_, hυj, _⟩
          · exact hυ
          · exact hυj
        · rcases hsrc with ⟨rfl, rfl⟩ | ⟨_, _, hτj⟩
          · rfl
          · exact hτj
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hle_i
          · exact hle_is x hx' hυx
    · simp only [hυ, ↓reduceIte]
      have hrec := ih best
      refine ⟨by omega, ?_, ?_⟩
      · intro j τ hbest
        obtain ⟨j₀, τ₀, hret, hsrc, hle_j, hle_is⟩ := hrec.2.1 j τ hbest
        refine ⟨j₀, τ₀, hret, ?_, hle_j, fun x hx hυx => ?_⟩
        · rcases hsrc with h1 | ⟨hjis, hυj, hτj⟩
          · exact Or.inl h1
          · exact Or.inr ⟨List.mem_cons_of_mem i hjis, hυj, hτj⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd hυx hυ
          · exact hle_is x hx' hυx
      · intro hnone ⟨x, hx, hυx⟩
        have hxis : x ∈ is := by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd hυx hυ
          · exact hx'
        obtain ⟨j₀, τ₀, hret, hjis, hυj, hτj, hle_is⟩ := hrec.2.2 hnone ⟨x, hxis, hυx⟩
        refine ⟨j₀, τ₀, hret, List.mem_cons_of_mem i hjis, hυj, hτj, fun y hy hυy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact absurd hυy hυ
        · exact hle_is y hy' hυy

/-- Specification of `alg4Rate`: exact feasibility, Algorithm 2 characterization, `O(n³)` time,
and polynomial rational bounds on all traced rationals. -/
theorem alg4Rate_spec {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    {U : Finset (Fin n)} (hU : I.toSchedulingInstance.IsUpwardClosed U) (hne : U.Nonempty)
    {m : ℕ} (hm : 0 < m) :
    let res := alg4Rate I U m
    let rr := res.ret
    1 ≤ rr.alpha ∧ rr.alpha ≤ max 1 I.totalWeight ∧
    1 ≤ rr.rho ∧ rr.rho ≤ max 1 m ∧
    (∀ i, rr.upsilon i ≤ rr.alpha) ∧
    (∀ i, i ∉ I.toSchedulingInstance.available U → rr.upsilon i = 0) ∧
    (1 : ℚ) ≤ ∑ i ∈ I.toSchedulingInstance.available U, (rr.upsilon i : ℚ) / (rr.alpha : ℚ) ∧
    (∑ i ∈ I.toSchedulingInstance.available U, (rr.upsilon i : ℚ) / (rr.alpha : ℚ)) ≤ (m : ℚ) ∧
    (∃ i ∈ I.toSchedulingInstance.available U, 0 < rr.upsilon i) ∧
    res.time ≤ 23 * (n + 4) ^ 3 ∧
    (∀ q ∈ rr.traceRats, Alg4PolyRatBound I m q) ∧
    (if m < (I.toSchedulingInstance.posAvailable U).card then
      ∃ x : FlowNode (Fin n) × FlowNode (Fin n) → ℝ,
        IsFieldFlow (flowCap I.toSchedulingInstance U m (piStar I.toSchedulingInstance U m hm))
          .srcA .sinkZ x ∧
        fieldNetOut x .srcA = (m : ℝ) ∧
        ∀ i ∈ I.toSchedulingInstance.available U,
          x (.midB, .job i) = (rr.upsilon i : ℝ) / (rr.alpha : ℝ)
    else
      ∀ i ∈ I.toSchedulingInstance.posAvailable U, rr.upsilon i = rr.alpha) := by
  have hn_pos : 0 < n := by
    obtain ⟨j, _⟩ := hne
    exact Fin.pos j
  dsimp only [alg4Rate]
  simp only [TimeM.time_bind, TimeM.ret_bind]
  have hpos_eq : (posAvailDec I U).ret = I.toSchedulingInstance.posAvailable U :=
    posAvailDec_eq_posAvailable I hU
  have hpos_t : (posAvailDec I U).time ≤ n * n + n := posAvailDec_time_le I U
  have hpos_le_cube : n * n + n ≤ (n + 4) ^ 3 := by clear * -; nlinarith
  rw [hpos_eq]
  by_cases hgt : m < (I.toSchedulingInstance.posAvailable U).card
  · simp only [hgt, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
      add_zero]
    have hg := ggtParametricSolver_spec I hU hm hgt
    set gOut := ggtParametricSolver I U m
    set g := gOut.ret
    obtain ⟨x, hx_feas, hx_val, hx_eq⟩ := hg.2.2.2.2.2.2.1
    obtain ⟨D, hD_pos, hD_le, htrace⟩ := hg.2.2.2.2.2.2.2.2
    have hα_pos : 1 ≤ g.alpha := hg.1
    have hα_le : g.alpha ≤ I.totalWeight := hg.2.1
    have hρ_pos : 1 ≤ g.rho := hg.2.2.1
    have hρ_le : g.rho ≤ m := hg.2.2.2.1
    have hυ_out : ∀ i, i ∉ I.toSchedulingInstance.available U →
        (if i ∈ availDec I U then g.upsilon i else 0) = 0 := by
      intro i hi
      rw [availDec_eq_available, ite_eq_right hi]
    have hυ_le : ∀ i, (if i ∈ availDec I U then g.upsilon i else 0) ≤ g.alpha := fun i => by
      split_ifs
      · exact hg.2.2.2.2.2.1 i
      · exact Nat.zero_le _
    have hsum_eq_m_r :
        (∑ i ∈ I.toSchedulingInstance.available U,
          (g.upsilon i : ℝ) / (g.alpha : ℝ)) = (m : ℝ) := by
      have h1 : ∑ i ∈ I.toSchedulingInstance.available U, (g.upsilon i : ℝ) / (g.alpha : ℝ) =
          ∑ i ∈ I.toSchedulingInstance.available U, x (.midB, .job i) :=
        Finset.sum_congr rfl fun i hi => (hx_eq i hi).symm
      rw [h1]
      have hcons := hx_feas.conservation .midB (by simp) (by simp)
      have hzero_in : ∀ u : FlowNode (Fin n), u ≠ .srcA → x (u, .midB) = 0 := fun u hu => by
        have hle := hx_feas.le_cap u .midB
        have hcap0 : flowCap I.toSchedulingInstance U m
            (piStar I.toSchedulingInstance U m hm) u .midB = 0 :=
          flowCap_eq_zero_of_not_arc _ _ _ _
            (fun h => hu ((isFlowArc_to_midB_iff _ _ u).mp h))
        linarith [hx_feas.nonneg u .midB]
      have hin : ∑ u : FlowNode (Fin n), x (u, .midB) = x (.srcA, .midB) :=
        Finset.sum_eq_single .srcA (fun u _ hu => hzero_in u hu)
          (fun h => absurd (Finset.mem_univ _) h)
      have hsrcA_out : fieldNetOut x .srcA = x (.srcA, .midB) := by
        rw [fieldNetOut_eq_sub_sum]
        have hout : ∑ v : FlowNode (Fin n), x (.srcA, v) = x (.srcA, .midB) :=
          Finset.sum_eq_single (FlowNode.midB : FlowNode (Fin n)) (fun v _ hv => by
            have hle := hx_feas.le_cap .srcA v
            have hcap0 : flowCap I.toSchedulingInstance U m
                (piStar I.toSchedulingInstance U m hm) .srcA v = 0 :=
              flowCap_eq_zero_of_not_arc _ _ _ _
                (fun h => hv ((isFlowArc_srcA_iff _ _ v).mp h))
            linarith [hx_feas.nonneg .srcA v]) (fun h => absurd (Finset.mem_univ _) h)
        have hin0 : ∑ u : FlowNode (Fin n), x (u, .srcA) = 0 :=
          Finset.sum_eq_zero fun u _ => by
            have hle := hx_feas.le_cap u .srcA
            have hcap0 : flowCap I.toSchedulingInstance U m
                (piStar I.toSchedulingInstance U m hm) u .srcA = 0 :=
              flowCap_eq_zero_of_not_arc _ _ _ _ (not_isFlowArc_to_srcA _ _ u)
            linarith [hx_feas.nonneg u .srcA]
        linarith
      have hout_midB : ∑ v : FlowNode (Fin n), x (.midB, v) =
          ∑ i ∈ I.toSchedulingInstance.available U, x (.midB, .job i) := by
        have hsub : (I.toSchedulingInstance.available U).map
            ⟨FlowNode.job, fun _ _ h => by injection h⟩ ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_map]; rfl
        · intro v _ hv
          have hle := hx_feas.le_cap .midB v
          have hnot_arc : ¬IsFlowArc I.toSchedulingInstance U .midB v := by
            intro harc
            obtain ⟨j, hj, rfl⟩ := (isFlowArc_midB_iff _ _ v).mp harc
            exact hv (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
          have hcap0 := flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m
            (piStar I.toSchedulingInstance U m hm) hnot_arc
          linarith [hx_feas.nonneg .midB v]
      linarith
    have hsum_eq_m :
        (∑ i ∈ I.toSchedulingInstance.available U,
          ((if i ∈ availDec I U then g.upsilon i else 0 : ℕ) : ℚ) / (g.alpha : ℚ)) = (m : ℚ) := by
      have hcongr : ∑ i ∈ I.toSchedulingInstance.available U,
          ((if i ∈ availDec I U then g.upsilon i else 0 : ℕ) : ℚ) / (g.alpha : ℚ) =
          ∑ i ∈ I.toSchedulingInstance.available U, (g.upsilon i : ℚ) / (g.alpha : ℚ) :=
        Finset.sum_congr rfl fun i hi => by rw [availDec_eq_available, ite_eq_left hi]
      rw [hcongr]
      have h1 : (((∑ i ∈ I.toSchedulingInstance.available U,
          (g.upsilon i : ℚ) / (g.alpha : ℚ)) : ℚ) : ℝ) = ((m : ℚ) : ℝ) := by
        push_cast; exact hsum_eq_m_r
      exact_mod_cast h1
    have hex_pos : ∃ i ∈ I.toSchedulingInstance.available U,
        0 < (if i ∈ availDec I U then g.upsilon i else 0) := by
      by_contra hno
      push Not at hno
      have hzero : ∑ i ∈ I.toSchedulingInstance.available U,
          ((if i ∈ availDec I U then g.upsilon i else 0 : ℕ) : ℚ) / (g.alpha : ℚ) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have := Nat.eq_zero_of_le_zero (hno i hi)
          simp [this]
      have hm_q : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
      linarith
    have hm_le_n : m ≤ n := by
      have h1 : (I.toSchedulingInstance.posAvailable U).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (I.toSchedulingInstance.posAvailable U)
      omega
    have hD_le_pow : D ≤ (max 1 I.totalWeight) ^ n := by
      have hW_le : I.totalWeight ≤ max 1 I.totalWeight := le_max_right 1 _
      calc D ≤ I.totalWeight ^ m := hD_le
        _ ≤ (max 1 I.totalWeight) ^ m := Nat.pow_le_pow_left hW_le m
        _ ≤ (max 1 I.totalWeight) ^ n := Nat.pow_le_pow_right (le_max_left 1 _) hm_le_n
    refine ⟨hα_pos, hα_le.trans (le_max_right 1 _), hρ_pos, hρ_le.trans (le_max_right 1 _),
      hυ_le, hυ_out, by rw [hsum_eq_m]; exact_mod_cast hm, hsum_eq_m.le, hex_pos,
      by have := hg.2.2.2.2.2.2.2.1; omega, ?_,
      ⟨x, hx_feas, hx_val, fun i hi => by
        rw [availDec_eq_available, ite_eq_left hi]; exact hx_eq i hi⟩⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · refine ⟨g.rho, I.totalWeight, by omega, hρ_le.trans (le_max_left m _), ?_, ?_⟩
      · calc I.totalWeight ≤ 1 * (I.totalWeight + 1) := by omega
          _ ≤ (m + 1) * (I.totalWeight + 1) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (m + 1) * (I.totalWeight + 1) + 4 * I.totalProc +
                I.totalProc * (I.totalWeight + 1) + 1 := by omega
          _ ≤ (n + 5) * _ := Nat.le_mul_of_pos_left _ (by omega)
      · refine ⟨⟨g.alpha, by
          have hne_ρ : (g.rho : ℚ) ≠ 0 := by exact_mod_cast (show 0 < g.rho by omega).ne'
          push_cast; field_simp [hne_ρ]⟩, ?_⟩
        have hnn : (0 : ℚ) ≤ (g.alpha : ℚ) / (g.rho : ℚ) := by positivity
        rw [abs_of_nonneg hnn]
        have h1 : (1 : ℚ) ≤ (g.rho : ℚ) := by exact_mod_cast hρ_pos
        have h2 : (g.alpha : ℚ) ≤ (I.totalWeight : ℚ) := by exact_mod_cast hα_le
        exact (div_le_iff₀ (by positivity)).mpr (by clear * - h1 h2; nlinarith)
    · refine ⟨D, (n + 5) * (m * I.totalWeight + m + 1), hD_pos,
        hD_le_pow.trans (le_max_right m _), ?_, ?_⟩
      · refine Nat.mul_le_mul_left (n + 5) ?_
        have : m * I.totalWeight + m + 1 ≤ (m + 1) * (I.totalWeight + 1) := by clear * -; nlinarith
        omega
      · have h1 := htrace q hq'
        have hcast : (((n + 5) * (m * I.totalWeight + m + 1) : ℕ) : ℚ) =
            ((n + 5 : ℕ) : ℚ) * ((m * I.totalWeight + m + 1 : ℕ) : ℚ) := by push_cast; ring
        rw [hcast]
        exact h1
  · simp only [hgt, ↓reduceIte]
    have hcard_le : (I.toSchedulingInstance.posAvailable U).card ≤ m := not_lt.mp hgt
    by_cases hneP : (I.toSchedulingInstance.posAvailable U).Nonempty
    · simp only [hneP, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure, add_zero]
      have hsubF : I.toSchedulingInstance.posAvailable U ⊆ I.toSchedulingInstance.available U :=
        I.toSchedulingInstance.posAvailable_subset_available U
      have hsum_eq :
          (∑ i ∈ I.toSchedulingInstance.available U,
            ((if i ∈ I.toSchedulingInstance.posAvailable U then (1 : ℕ) else 0 : ℕ) : ℚ) /
              ((1 : ℕ) : ℚ)) = ((I.toSchedulingInstance.posAvailable U).card : ℚ) := by
        simp only [Nat.cast_one, div_one]
        rw [← Finset.sum_subset hsubF (fun i _ hi => by simp [hi])]
        simp
      obtain ⟨i₀, hi₀⟩ := hneP
      refine ⟨le_rfl, le_max_left 1 _, le_rfl, le_max_left 1 _,
        fun i => by split_ifs <;> omega,
        fun i hi => ite_eq_right (fun h => hi (hsubF h)),
        by rw [hsum_eq]; exact_mod_cast Finset.card_pos.mpr ⟨i₀, hi₀⟩,
        by rw [hsum_eq]; exact_mod_cast hcard_le,
        ⟨i₀, hsubF hi₀, by simp [hi₀]⟩,
        by omega, fun _ hq => by simp at hq, fun i hi => by simp [hi]⟩
    · simp only [hneP, ↓reduceIte]
      have hFne : (I.toSchedulingInstance.available U).Nonempty :=
        I.toSchedulingInstance.available_nonempty hne
      have hex_find : ∃ i ∈ List.finRange n, decide (i ∈ availDec I U) = true := by
        obtain ⟨i, hi⟩ := hFne
        exact ⟨i, List.mem_finRange i, by rw [availDec_eq_available]; simpa using hi⟩
      cases hfind : (List.finRange n).find? fun i => decide (i ∈ availDec I U) with
      | none =>
        exfalso
        obtain ⟨i, hiL, hit⟩ := hex_find
        exact absurd hit (by simpa using List.find?_eq_none.mp hfind i hiL)
      | some i₀ =>
        simp only [TimeM.time_pure, TimeM.ret_pure, add_zero]
        have hi₀F : i₀ ∈ I.toSchedulingInstance.available U := by
          have h1 := List.find?_some hfind
          rw [availDec_eq_available] at h1
          exact of_decide_eq_true h1
        have hsum_eq :
            (∑ i ∈ I.toSchedulingInstance.available U,
              ((if i = i₀ then (1 : ℕ) else 0 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = 1 := by
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd hi₀F h
        refine ⟨le_rfl, le_max_left 1 _, le_rfl, le_max_left 1 _,
          fun i => by split_ifs <;> omega,
          fun i hi => ite_eq_right (fun (h : i = i₀) => hi (h ▸ hi₀F)),
          by rw [hsum_eq], by rw [hsum_eq]; exact_mod_cast hm,
          ⟨i₀, hi₀F, by simp⟩,
          by omega, fun _ hq => by simp at hq,
          fun i hi => absurd ⟨i, hi⟩ hneP⟩

/-- Loop invariant for Algorithm 4's virtual-schedule loop (`alg4VirtLoop`). -/
structure Alg4VirtInv {n : ℕ} (I : IntegralInstance n) (m : ℕ) (st : Alg4VirtState n) : Prop where
  /-- `U` is upward-closed under `I.prec`. -/
  upward : I.toSchedulingInstance.IsUpwardClosed st.U
  /-- Current virtual clock is nonnegative and at most `I.totalProc`. -/
  t_bounds : 0 ≤ st.t ∧ st.t ≤ (I.totalProc : ℚ)
  /-- Virtual elapsed work obeys `0 ≤ Y j ≤ p j` for all `j`. -/
  Y_bounds : ∀ j, 0 ≤ st.Y j ∧ st.Y j ≤ (I.p j : ℚ)
  /-- Every finished job has `Y j = p j`. -/
  Y_done : ∀ j, j ∉ st.U → st.Y j = (I.p j : ℚ)
  /-- Total work done so far is at least the current clock `t` (since total rate `≥ 1`). -/
  t_le_work : st.t ≤ (∑ j ∈ Finset.univ \ st.U, (I.p j : ℚ)) + ∑ j ∈ st.U, st.Y j
  /-- Recorded reverse order contains exactly the finished jobs without duplicates. -/
  revOrder_nodup : st.revOrder.Nodup
  revOrder_mem : ∀ j, j ∈ st.revOrder ↔ j ∉ st.U
  /-- Every finished job has `0 ≤ virtComp j ≤ t`. -/
  virtComp_le_t : ∀ j, j ∉ st.U → 0 ≤ st.virtComp j ∧ st.virtComp j ≤ st.t
  /-- Precedence constraints respect `virtComp` among finished jobs. -/
  virtComp_prec : ∀ k j, k ∉ st.U → j ∉ st.U → I.prec k j → st.virtComp k ≤ st.virtComp j
  /-- Recorded intervals are contiguous from `0` to `t`, with valid `Δ_j` and exact telescoping
  work `Y_j(t)`. -/
  intervals_len : st.revIntervals.length = n - st.U.card
  intervals_valid : ∀ iv ∈ st.revIntervals,
    0 ≤ iv.tStart ∧ iv.tStart ≤ iv.tEnd ∧ iv.tEnd ≤ st.t ∧
    (∀ k, 0 ≤ iv.delta k ∧ iv.delta k ≤ iv.tEnd - iv.tStart) ∧
    (∑ k : Fin n, iv.delta k ≤ (m : ℚ) * (iv.tEnd - iv.tStart)) ∧
    (∀ k, 0 < iv.delta k → k ∈ I.toSchedulingInstance.available iv.unfinished) ∧
    (∀ k, k ∉ iv.unfinished → k ∉ st.U ∧ st.virtComp k ≤ iv.tStart) ∧
    (∀ k, k ∈ iv.unfinished → k ∉ st.U → iv.tEnd ≤ st.virtComp k)
  intervals_contig :
    (∀ k (hk : k < st.revIntervals.reverse.length),
      st.revIntervals.reverse[k].tStart =
        ((st.revIntervals.reverse.take k).map fun iv => iv.tEnd - iv.tStart).sum) ∧
    ((st.revIntervals.reverse.map fun iv => iv.tEnd - iv.tStart).sum = st.t)
  intervals_work : ∀ k : Fin n,
    (st.revIntervals.map fun iv => iv.delta k).sum = st.Y k
  /-- Common-denominator invariant `Q ≤ (max 1 W)^(n - |U|)` for `t`, `Y`, and all interval data
  (`main.tex:603–608`). -/
  denom_inv : ∃ Q : ℕ, 0 < Q ∧ Q ≤ (max 1 I.totalWeight) ^ (n - st.U.card) ∧
    RatDvdBound Q (I.totalProc : ℚ) st.t ∧
    (∀ k, RatDvdBound Q (I.totalProc : ℚ) (st.Y k)) ∧
    (∀ iv ∈ st.revIntervals,
      RatDvdBound Q (I.totalProc : ℚ) iv.tStart ∧
      RatDvdBound Q (I.totalProc : ℚ) iv.tEnd ∧
      ∀ k, RatDvdBound Q (I.totalProc : ℚ) (iv.delta k))
  /-- Every rational recorded in `allRats` satisfies `Alg4PolyRatBound I m`. -/
  rats_bound : ∀ q ∈ st.allRats, Alg4PolyRatBound I m q

theorem alg4InitState_inv {n : ℕ} (I : IntegralInstance n) (m : ℕ) :
    Alg4VirtInv I m (alg4InitState n) where
  upward := I.toSchedulingInstance.isUpwardClosed_univ
  t_bounds := ⟨le_rfl, Nat.cast_nonneg _⟩
  Y_bounds := fun j => ⟨le_rfl, Nat.cast_nonneg _⟩
  Y_done := fun _ h => absurd (Finset.mem_univ _) h
  t_le_work := by simp [alg4InitState]
  revOrder_nodup := List.nodup_nil
  revOrder_mem := fun j => by simp [alg4InitState]
  virtComp_le_t := fun _ h => absurd (Finset.mem_univ _) h
  virtComp_prec := fun _ _ h => absurd (Finset.mem_univ _) h
  intervals_len := by simp [alg4InitState]
  intervals_valid := fun _ h => by simp [alg4InitState] at h
  intervals_contig := ⟨fun _ hk => by simp [alg4InitState] at hk, by simp [alg4InitState]⟩
  intervals_work := fun _ => by simp [alg4InitState]
  denom_inv := ⟨1, Nat.one_pos, by simp [alg4InitState],
    ratDvdBound_zero 1 (Nat.cast_nonneg _),
    fun _ => ratDvdBound_zero 1 (Nat.cast_nonneg _),
    fun _ h => by simp [alg4InitState] at h⟩
  rats_bound := fun _ h => by simp [alg4InitState] at h

/-- One-step preservation and time/rate specification of `alg4VirtStep`. -/
theorem alg4VirtStep_spec {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    {m : ℕ} (hm : 0 < m) {st : Alg4VirtState n} (hinv : Alg4VirtInv I m st)
    (hne : st.U.Nonempty) :
    let out := alg4VirtStep I m st
    let st' := out.ret
    Alg4VirtInv I m st' ∧
    out.time ≤ 24 * (n + 4) ^ 3 ∧
    ∃ (rr : Alg4RateResult n) (j₀ : Fin n) (Δ : ℚ),
      rr = (alg4Rate I st.U m).ret ∧
      j₀ ∈ I.toSchedulingInstance.available st.U ∧
      0 < rr.upsilon j₀ ∧
      0 ≤ Δ ∧
      (∀ i ∈ I.toSchedulingInstance.available st.U,
        ((rr.upsilon i : ℚ) / (rr.alpha : ℚ)) * Δ ≤ (I.p i : ℚ) - st.Y i) ∧
      ((rr.upsilon j₀ : ℚ) / (rr.alpha : ℚ)) * Δ = (I.p j₀ : ℚ) - st.Y j₀ ∧
      st'.U = st.U.erase j₀ ∧
      st'.t = st.t + Δ ∧
      st'.Y = (fun k =>
        if k ∈ I.toSchedulingInstance.available st.U then
          st.Y k + ((rr.upsilon k : ℚ) / (rr.alpha : ℚ)) * Δ
        else st.Y k) ∧
      st'.virtComp = Function.update st.virtComp j₀ (st.t + Δ) := by
  have hrate := alg4Rate_spec I hinv.upward hne hm
  set outR := alg4Rate I st.U m
  set rr := outR.ret
  set rem : Fin n → ℚ := fun i => (I.p i : ℚ) - st.Y i
  have hrem_nn : ∀ i, 0 ≤ rem i := fun i => by dsimp only [rem]; linarith [(hinv.Y_bounds i).2]
  have hα_pos : 0 < rr.alpha := hrate.1
  have hα_qpos : (0 : ℚ) < (rr.alpha : ℚ) := by exact_mod_cast hα_pos
  have hex_pos : ∃ i ∈ List.finRange n, 0 < rr.upsilon i := by
    obtain ⟨i, _, hυi⟩ := hrate.2.2.2.2.2.2.2.2.1
    exact ⟨i, List.mem_finRange i, hυi⟩
  have hpick := pickMinTauAux_spec rem rr.alpha rr.upsilon (List.finRange n) none
  obtain ⟨j₀, Δ, hpick_eq, _, hυj₀_pos, hΔ_eq, hΔ_min⟩ := hpick.2.2 rfl hex_pos
  have hj₀F : j₀ ∈ I.toSchedulingInstance.available st.U := by
    by_contra hnot
    have h0 : rr.upsilon j₀ = 0 := hrate.2.2.2.2.2.1 j₀ hnot
    omega
  have hj₀U : j₀ ∈ st.U := I.toSchedulingInstance.available_subset st.U hj₀F
  have hυj₀_qpos : (0 : ℚ) < (rr.upsilon j₀ : ℚ) := by exact_mod_cast hυj₀_pos
  have hΔ_nn : 0 ≤ Δ := by
    rw [hΔ_eq]; exact div_nonneg (mul_nonneg (hrem_nn j₀) hα_qpos.le) hυj₀_qpos.le
  have hmul_eq : ((rr.upsilon j₀ : ℚ) / (rr.alpha : ℚ)) * Δ = (I.p j₀ : ℚ) - st.Y j₀ := by
    rw [hΔ_eq]; dsimp only [rem]; field_simp [hα_qpos.ne', hυj₀_qpos.ne']
  have hmul_le : ∀ i ∈ I.toSchedulingInstance.available st.U,
      ((rr.upsilon i : ℚ) / (rr.alpha : ℚ)) * Δ ≤ (I.p i : ℚ) - st.Y i := by
    intro i _
    by_cases hυi : 0 < rr.upsilon i
    · have h1 := hΔ_min i (List.mem_finRange i) hυi
      have hυi_qpos : (0 : ℚ) < (rr.upsilon i : ℚ) := by exact_mod_cast hυi
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hυi_qpos.le hα_qpos.le)
      have hcancel : ((rr.upsilon i : ℚ) / (rr.alpha : ℚ)) *
          (rem i * (rr.alpha : ℚ) / (rr.upsilon i : ℚ)) = rem i := by
        field_simp [hα_qpos.ne', hυi_qpos.ne']
      linarith
    · have h0 : rr.upsilon i = 0 := by omega
      simp only [h0, Nat.cast_zero, zero_div, zero_mul]
      exact hrem_nn i
  have hstep_cancel : ∀ k : Fin n,
      ((rr.upsilon k : ℚ) / (rr.upsilon j₀ : ℚ)) * ((I.p j₀ : ℚ) - st.Y j₀) =
        ((rr.upsilon k : ℚ) / (rr.alpha : ℚ)) * Δ := by
    intro k
    rw [hΔ_eq]; dsimp only [rem]; field_simp [hα_qpos.ne', hυj₀_qpos.ne']
  set F := I.toSchedulingInstance.available st.U
  set t' : ℚ := st.t + Δ
  set Y' : Fin n → ℚ := fun k =>
    if k ∈ F then st.Y k + ((rr.upsilon k : ℚ) / (rr.alpha : ℚ)) * Δ else st.Y k
  set delta : Fin n → ℚ := fun k => if k ∈ F then Y' k - st.Y k else 0
  have hdelta_eq : ∀ k : Fin n, delta k =
      if k ∈ F then ((rr.upsilon k : ℚ) / (rr.alpha : ℚ)) * Δ else 0 := fun k => by
    dsimp only [delta, Y']
    split_ifs <;> ring
  have hY'_eq_rat : (fun k =>
      if k ∈ availDec I st.U then
        st.Y k + ((rr.upsilon k : ℚ) / (rr.upsilon j₀ : ℚ)) * ((I.p j₀ : ℚ) - st.Y j₀)
      else st.Y k) = Y' := by
    funext k
    rw [availDec_eq_available, hstep_cancel k]
  have hY'_bounds : ∀ k, 0 ≤ Y' k ∧ Y' k ≤ (I.p k : ℚ) := by
    intro k
    dsimp only [Y']
    split_ifs with hkF
    · have hrate_nn : 0 ≤ ((rr.upsilon k : ℚ) / (rr.alpha : ℚ)) * Δ := by positivity
      exact ⟨by linarith [(hinv.Y_bounds k).1], by linarith [hmul_le k hkF]⟩
    · exact hinv.Y_bounds k
  have hYj₀ : Y' j₀ = (I.p j₀ : ℚ) := by
    dsimp only [Y']
    rw [ite_eq_left hj₀F, hmul_eq]; ring
  have hwork_step : (∑ k ∈ Finset.univ \ st.U.erase j₀, (I.p k : ℚ)) +
      (∑ k ∈ st.U.erase j₀, Y' k) =
      (∑ k ∈ Finset.univ \ st.U, (I.p k : ℚ)) + (∑ k ∈ st.U, st.Y k) +
      (∑ k ∈ F, ((rr.upsilon k : ℚ) / (rr.alpha : ℚ))) * Δ := by
    have hsdiff : Finset.univ \ st.U.erase j₀ = insert j₀ (Finset.univ \ st.U) := by
      ext k; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
        not_and_or, not_not, Finset.mem_insert]
    have hj₀_not : j₀ ∉ Finset.univ \ st.U := by simp [hj₀U]
    have hsum_er : (I.p j₀ : ℚ) + ∑ k ∈ st.U.erase j₀, Y' k = ∑ k ∈ st.U, Y' k := by
      rw [← hYj₀]
      exact Finset.add_sum_erase st.U Y' hj₀U
    have hsumY : ∑ k ∈ st.U, Y' k =
        (∑ k ∈ st.U, st.Y k) + (∑ k ∈ F, ((rr.upsilon k : ℚ) / (rr.alpha : ℚ))) * Δ := by
      have h1 : ∑ k ∈ st.U, Y' k =
          (∑ k ∈ st.U, st.Y k) + ∑ k ∈ st.U, delta k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [Y']; rw [hdelta_eq k]; split_ifs <;> ring
      rw [h1]
      congr 1
      rw [← Finset.sum_subset (I.toSchedulingInstance.available_subset st.U)
        (fun k _ hkF => by rw [hdelta_eq k, ite_eq_right hkF])]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k hkF => by rw [hdelta_eq k, ite_eq_left hkF]
    rw [hsdiff, Finset.sum_insert hj₀_not]
    linarith
  have ht'_le_work : t' ≤ (∑ k ∈ Finset.univ \ st.U.erase j₀, (I.p k : ℚ)) +
      ∑ k ∈ st.U.erase j₀, Y' k := by
    rw [hwork_step]
    have h1 := hinv.t_le_work
    have hge1 := hrate.2.2.2.2.2.2.1
    have hΔ_le : Δ ≤ (∑ k ∈ F, ((rr.upsilon k : ℚ) / (rr.alpha : ℚ))) * Δ := by nlinarith
    linarith
  have ht'_le_P : t' ≤ (I.totalProc : ℚ) := by
    have hle_sum : (∑ k ∈ Finset.univ \ st.U.erase j₀, (I.p k : ℚ)) +
        (∑ k ∈ st.U.erase j₀, Y' k) ≤ (I.totalProc : ℚ) := by
      have h1 : ∑ k ∈ st.U.erase j₀, Y' k ≤ ∑ k ∈ st.U.erase j₀, (I.p k : ℚ) :=
        Finset.sum_le_sum fun k _ => (hY'_bounds k).2
      have h2 := Finset.sum_sdiff (Finset.subset_univ (st.U.erase j₀)) (f := fun k => (I.p k : ℚ))
      have hP : ∑ k : Fin n, (I.p k : ℚ) = (I.totalProc : ℚ) := by
        rw [I.totalProc_eq, Nat.cast_sum]
      linarith
    exact ht'_le_work.trans hle_sum
  -- Common-denominator invariant `Q' = Q * υ j₀`.
  obtain ⟨Q, hQ_pos, hQ_le, htQ, hYQ, hivQ⟩ := hinv.denom_inv
  let Q' := Q * rr.upsilon j₀
  have hQ'_pos : 0 < Q' := Nat.mul_pos hQ_pos hυj₀_pos
  have hQ'_card : n - (st.U.erase j₀).card = (n - st.U.card) + 1 := by
    have h1 : st.U.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ st.U
    have h2 : 0 < st.U.card := Finset.card_pos.mpr hne
    rw [Finset.card_erase_of_mem hj₀U]; omega
  have hυj₀_le_W : rr.upsilon j₀ ≤ max 1 I.totalWeight :=
    (hrate.2.2.2.2.1 j₀).trans hrate.2.1
  have hQ'_le : Q' ≤ (max 1 I.totalWeight) ^ (n - (st.U.erase j₀).card) := by
    rw [hQ'_card, pow_succ]
    exact Nat.mul_le_mul hQ_le hυj₀_le_W
  have hQ'_le_n : Q' ≤ (max 1 I.totalWeight) ^ n := by
    have hcard_le : n - (st.U.erase j₀).card ≤ n := Nat.sub_le _ _
    exact hQ'_le.trans (Nat.pow_le_pow_right (le_max_left 1 _) hcard_le)
  have hrem_Q : ∀ k : Fin n, RatDvdBound Q (I.totalProc : ℚ) (rem k) := by
    intro k
    have hp_le : (I.p k : ℚ) ≤ (I.totalProc : ℚ) := by
      exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    refine ⟨?_, ?_⟩
    · rcases (hYQ k).1 with ⟨z, hz⟩
      refine ⟨(Q : ℤ) * (I.p k : ℤ) - z, ?_⟩
      dsimp only [rem]; push_cast; linarith
    · rw [abs_of_nonneg (hrem_nn k)]
      linarith [(hinv.Y_bounds k).1]
  have hΔ_Q' : RatDvdBound Q' (I.totalProc : ℚ) Δ := by
    rcases (hrem_Q j₀).1 with ⟨z, hz⟩
    refine ⟨⟨z * (rr.alpha : ℤ), ?_⟩, ?_⟩
    · rw [hΔ_eq]
      have hne_υ : (rr.upsilon j₀ : ℚ) ≠ 0 := hυj₀_qpos.ne'
      dsimp only [Q']; push_cast; field_simp [hne_υ]
      exact hz
    · rw [abs_of_nonneg hΔ_nn]
      linarith [hinv.t_bounds.1]
  have ht'_Q' : RatDvdBound Q' (I.totalProc : ℚ) t' := by
    refine ⟨(ratDvdBound_add (ratDvdBound_mono (dvd_mul_right Q _) le_rfl htQ) hΔ_Q').1, ?_⟩
    rw [abs_of_nonneg (by linarith [hinv.t_bounds.1])]
    exact ht'_le_P
  have hdelta_Q' : ∀ k : Fin n, RatDvdBound Q' (I.totalProc : ℚ) (delta k) := by
    intro k
    rw [hdelta_eq k]
    split_ifs with hkF
    · rw [← hstep_cancel k]
      rcases (hrem_Q j₀).1 with ⟨z, hz⟩
      have hnn : 0 ≤ ((rr.upsilon k : ℚ) / (rr.upsilon j₀ : ℚ)) * ((I.p j₀ : ℚ) - st.Y j₀) := by
        rw [hstep_cancel k]; positivity
      refine ⟨⟨(rr.upsilon k : ℤ) * z, ?_⟩, ?_⟩
      · have hne_υ : (rr.upsilon j₀ : ℚ) ≠ 0 := hυj₀_qpos.ne'
        dsimp only [Q']; push_cast; field_simp [hne_υ]
        have h1 : (I.p j₀ : ℚ) - st.Y j₀ = rem j₀ := rfl
        rw [h1]
        calc (Q : ℚ) * (rr.upsilon k : ℚ) * rem j₀ =
              (rr.upsilon k : ℚ) * ((Q : ℚ) * rem j₀) := by ring
          _ = (rr.upsilon k : ℚ) * (z : ℚ) := by rw [hz]
      · rw [abs_of_nonneg hnn, hstep_cancel k]
        have hp_le : (I.p k : ℚ) ≤ (I.totalProc : ℚ) := by
          exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        linarith [hmul_le k hkF, (hinv.Y_bounds k).1]
    · exact ratDvdBound_zero Q' (Nat.cast_nonneg _)
  have hY'_Q' : ∀ k : Fin n, RatDvdBound Q' (I.totalProc : ℚ) (Y' k) := by
    intro k
    have hY'_sum : Y' k = st.Y k + delta k := by
      dsimp only [Y']; rw [hdelta_eq k]; split_ifs <;> ring
    have hp_le : (I.p k : ℚ) ≤ (I.totalProc : ℚ) := by
      exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    refine ⟨?_, ?_⟩
    · rw [hY'_sum]
      exact (ratDvdBound_add (ratDvdBound_mono (dvd_mul_right Q _) le_rfl (hYQ k)) (hdelta_Q' k)).1
    · rw [abs_of_nonneg (hY'_bounds k).1]
      exact (hY'_bounds k).2.trans hp_le
  -- Bound all newly recorded rationals by `Alg4PolyRatBound I m`.
  have hn_pos : 0 < n := Fin.pos j₀
  have hP_le_B : I.totalProc ≤ (n + 5) * ((m + 1) * (I.totalWeight + 1) + 4 * I.totalProc +
      I.totalProc * (I.totalWeight + 1) + 1) :=
    (show I.totalProc ≤ (m + 1) * (I.totalWeight + 1) + 4 * I.totalProc +
      I.totalProc * (I.totalWeight + 1) + 1 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hPW_le_B : I.totalProc * (I.totalWeight + 1) ≤
      (n + 5) * ((m + 1) * (I.totalWeight + 1) + 4 * I.totalProc +
        I.totalProc * (I.totalWeight + 1) + 1) :=
    (show I.totalProc * (I.totalWeight + 1) ≤ (m + 1) * (I.totalWeight + 1) + 4 * I.totalProc +
      I.totalProc * (I.totalWeight + 1) + 1 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have h1_le_B : 1 ≤ (n + 5) * ((m + 1) * (I.totalWeight + 1) + 4 * I.totalProc +
      I.totalProc * (I.totalWeight + 1) + 1) :=
    (show 1 ≤ (m + 1) * (I.totalWeight + 1) + 4 * I.totalProc +
      I.totalProc * (I.totalWeight + 1) + 1 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hpoly_of_Q' : ∀ q, RatDvdBound Q' (I.totalProc : ℚ) q → Alg4PolyRatBound I m q :=
    fun q hq => ⟨Q', I.totalProc, hQ'_pos, hQ'_le_n.trans (le_max_right m _), hP_le_B, hq⟩
  have htau_poly : ∀ i : Fin n, 0 < rr.upsilon i →
      Alg4PolyRatBound I m (rem i * (rr.alpha : ℚ) / (rr.upsilon i : ℚ)) := by
    intro i hυi
    let Di := Q * rr.upsilon i
    have hDi_pos : 0 < Di := Nat.mul_pos hQ_pos hυi
    have hDi_le : Di ≤ (max 1 I.totalWeight) ^ n := by
      have hυi_le : rr.upsilon i ≤ max 1 I.totalWeight := (hrate.2.2.2.2.1 i).trans hrate.2.1
      have h1 : Di ≤ (max 1 I.totalWeight) ^ ((n - st.U.card) + 1) := by
        rw [pow_succ]; exact Nat.mul_le_mul hQ_le hυi_le
      have hcard_le : (n - st.U.card) + 1 ≤ n := by
        have : 0 < st.U.card := Finset.card_pos.mpr hne
        have : st.U.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ st.U
        omega
      exact h1.trans (Nat.pow_le_pow_right (le_max_left 1 _) hcard_le)
    refine ⟨Di, I.totalProc * (I.totalWeight + 1), hDi_pos, hDi_le.trans (le_max_right m _),
      hPW_le_B, ?_⟩
    rcases (hrem_Q i).1 with ⟨z, hz⟩
    have hυi_qpos : (0 : ℚ) < (rr.upsilon i : ℚ) := by exact_mod_cast hυi
    refine ⟨⟨z * (rr.alpha : ℤ), ?_⟩, ?_⟩
    · dsimp only [Di]; push_cast; field_simp [hυi_qpos.ne']
      exact hz
    · have hnn : 0 ≤ rem i * (rr.alpha : ℚ) / (rr.upsilon i : ℚ) := by
        exact div_nonneg (mul_nonneg (hrem_nn i) hα_qpos.le) hυi_qpos.le
      rw [abs_of_nonneg hnn]
      have h1 : (1 : ℚ) ≤ (rr.upsilon i : ℚ) := by exact_mod_cast hυi
      have h2 : rem i ≤ (I.totalProc : ℚ) := (abs_of_nonneg (hrem_nn i)) ▸ (hrem_Q i).2
      have h3 : (rr.alpha : ℚ) ≤ ((I.totalWeight + 1 : ℕ) : ℚ) := by
        have hle1 : rr.alpha ≤ max 1 I.totalWeight := hrate.2.1
        have hle2 : max 1 I.totalWeight ≤ I.totalWeight + 1 := max_le (by omega) (by omega)
        exact_mod_cast hle1.trans hle2
      have hmul : rem i * (rr.alpha : ℚ) ≤
          (I.totalProc : ℚ) * ((I.totalWeight + 1 : ℕ) : ℚ) :=
        mul_le_mul h2 h3 hα_qpos.le (Nat.cast_nonneg _)
      rw [div_le_iff₀ hυi_qpos]
      have hnnP : (0 : ℚ) ≤ (I.totalProc : ℚ) * ((I.totalWeight + 1 : ℕ) : ℚ) := by positivity
      have hstep : (I.totalProc : ℚ) * ((I.totalWeight + 1 : ℕ) : ℚ) ≤
          (I.totalProc : ℚ) * ((I.totalWeight + 1 : ℕ) : ℚ) * (rr.upsilon i : ℚ) :=
        le_mul_of_one_le_right hnnP h1
      push_cast at hmul hstep ⊢
      linarith
  have hrate_poly : ∀ i : Fin n, Alg4PolyRatBound I m ((rr.upsilon i : ℚ) / (rr.alpha : ℚ)) := by
    intro i
    have hα_le_pow : rr.alpha ≤ (max 1 I.totalWeight) ^ n := by
      have h1 : (max 1 I.totalWeight) ^ 1 ≤ (max 1 I.totalWeight) ^ n :=
        Nat.pow_le_pow_right (le_max_left 1 _) hn_pos
      rw [pow_one] at h1
      exact hrate.2.1.trans h1
    refine ⟨rr.alpha, 1, hα_pos, hα_le_pow.trans (le_max_right m _), h1_le_B, ?_⟩
    refine ⟨⟨rr.upsilon i, by push_cast; field_simp [hα_qpos.ne']⟩, ?_⟩
    have hnn : 0 ≤ (rr.upsilon i : ℚ) / (rr.alpha : ℚ) := by positivity
    rw [abs_of_nonneg hnn, Nat.cast_one, div_le_iff₀ hα_qpos, one_mul]
    exact_mod_cast hrate.2.2.2.2.1 i
  -- Compute exact `alg4VirtStep` return and time.
  dsimp only
  dsimp only [alg4VirtStep]
  simp only [hne, ↓reduceDIte, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
  have hpick_eq' : (pickMinTauAux (fun i => (I.p i : ℚ) - st.Y i)
      (alg4Rate I st.U m).ret.alpha (alg4Rate I st.U m).ret.upsilon
      (List.finRange n) none).ret = some (j₀, Δ) := hpick_eq
  rw [hpick_eq']
  simp only [TimeM.time_pure, TimeM.ret_pure, add_zero]
  have hY'_eq_rat' : (fun k =>
      if k ∈ availDec I st.U then
        st.Y k + (((alg4Rate I st.U m).ret.upsilon k : ℚ) /
          ((alg4Rate I st.U m).ret.upsilon j₀ : ℚ)) * ((I.p j₀ : ℚ) - st.Y j₀)
      else st.Y k) = Y' := hY'_eq_rat
  rw [hY'_eq_rat']
  have hdelta_fn : (fun k =>
      if k ∈ availDec I st.U then
        (if k ∈ availDec I st.U then
          st.Y k + (((alg4Rate I st.U m).ret.upsilon k : ℚ) /
            ((alg4Rate I st.U m).ret.upsilon j₀ : ℚ)) * ((I.p j₀ : ℚ) - st.Y j₀)
        else st.Y k) - st.Y k
      else 0) = delta := by
    funext k
    have h1 := congrFun hY'_eq_rat' k
    rw [h1, availDec_eq_available]
  rw [hdelta_fn]
  -- Assemble `Alg4VirtInv` for `st'`.
  let iv : Alg4VirtInterval n := ⟨st.t, t', delta, st.U⟩
  let stepRats : List ℚ := t' :: Δ :: (rr.traceRats ++
    ((List.finRange n).map fun i => (rr.upsilon i : ℚ) / (rr.alpha : ℚ)) ++
    (((List.finRange n).filter fun i => decide (0 < rr.upsilon i)).map
      fun i => rem i * (rr.alpha : ℚ) / (rr.upsilon i : ℚ)) ++
    ((List.finRange n).map Y') ++
    ((List.finRange n).map delta))
  have hinv' : Alg4VirtInv I m
      { U := st.U.erase j₀
        t := t'
        Y := Y'
        virtComp := Function.update st.virtComp j₀ t'
        revOrder := j₀ :: st.revOrder
        revIntervals := iv :: st.revIntervals
        allRats := stepRats ++ st.allRats } :=
    { upward := I.toSchedulingInstance.isUpwardClosed_erase hinv.upward hj₀F
      t_bounds := ⟨by linarith [hinv.t_bounds.1], ht'_le_P⟩
      Y_bounds := hY'_bounds
      Y_done := fun k hk => by
        by_cases hkj : k = j₀
        · subst hkj; exact hYj₀
        · have hkU : k ∉ st.U := fun h => hk (Finset.mem_erase.mpr ⟨hkj, h⟩)
          have hkF : k ∉ F := fun h => hkU (I.toSchedulingInstance.available_subset st.U h)
          dsimp only [Y']; rw [ite_eq_right hkF]; exact hinv.Y_done k hkU
      t_le_work := ht'_le_work
      revOrder_nodup := List.nodup_cons.mpr ⟨fun h => (hinv.revOrder_mem j₀).mp h hj₀U,
        hinv.revOrder_nodup⟩
      revOrder_mem := fun k => by
        simp only [List.mem_cons, hinv.revOrder_mem k, Finset.mem_erase, not_and_or, not_not]
      virtComp_le_t := fun k hk => by
        dsimp only
        by_cases hkj : k = j₀
        · subst k; simp [show 0 ≤ t' by linarith [hinv.t_bounds.1]]
        · have hkU : k ∉ st.U := fun h => hk (Finset.mem_erase.mpr ⟨hkj, h⟩)
          rw [Function.update_of_ne hkj]
          exact ⟨(hinv.virtComp_le_t k hkU).1, by linarith [(hinv.virtComp_le_t k hkU).2]⟩
      virtComp_prec := fun a b ha hb hab => by
        dsimp only
        by_cases hbj : b = j₀
        · subst b
          have haj : a ≠ j₀ := fun h => I.toSchedulingInstance.prec_irrefl j₀ (h ▸ hab)
          have haU : a ∉ st.U := fun h => (I.toSchedulingInstance.mem_available.mp hj₀F).2 a h hab
          rw [Function.update_of_ne haj, Function.update_self]
          linarith [(hinv.virtComp_le_t a haU).2]
        · have hbU : b ∉ st.U := fun h => hb (Finset.mem_erase.mpr ⟨hbj, h⟩)
          have haj : a ≠ j₀ := fun h => by
            subst a
            exact hbU ((I.toSchedulingInstance.isUpwardClosed_iff.mp hinv.upward) hj₀U hab)
          have haU : a ∉ st.U := fun h => ha (Finset.mem_erase.mpr ⟨haj, h⟩)
          rw [Function.update_of_ne haj, Function.update_of_ne hbj]
          exact hinv.virtComp_prec a b haU hbU hab
      intervals_len := by
        simp only [List.length_cons, hinv.intervals_len, hQ'_card]
      intervals_valid := fun iv0 hiv0 => by
        dsimp only
        rcases List.mem_cons.mp hiv0 with rfl | hiv'
        · dsimp only [iv]
          refine ⟨hinv.t_bounds.1, by linarith, le_rfl, fun k => ?_, ?_, fun k hk => ?_,
            fun k hk => ?_, fun k hkU hkdone => ?_⟩
          · rw [hdelta_eq k]
            split_ifs with hkF
            · have hle1 : (rr.upsilon k : ℚ) / (rr.alpha : ℚ) ≤ 1 :=
                (div_le_one hα_qpos).mpr (by exact_mod_cast hrate.2.2.2.2.1 k)
              exact ⟨by positivity, by nlinarith⟩
            · exact ⟨le_rfl, by linarith⟩
          · have hsum_d : ∑ k : Fin n, delta k =
                (∑ k ∈ F, (rr.upsilon k : ℚ) / (rr.alpha : ℚ)) * Δ := by
              rw [← Finset.sum_subset (Finset.subset_univ F)
                (fun k _ hkF => by rw [hdelta_eq k, ite_eq_right hkF])]
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k hkF => by rw [hdelta_eq k, ite_eq_left hkF]
            rw [hsum_d]
            have hle_m := hrate.2.2.2.2.2.2.2.1
            have : t' - st.t = Δ := by dsimp only [t']; ring
            rw [this]
            exact mul_le_mul_of_nonneg_right hle_m hΔ_nn
          · rw [hdelta_eq k] at hk
            by_contra hnot
            rw [ite_eq_right hnot] at hk
            linarith
          · have hne_j : k ≠ j₀ := fun h => hk (h ▸ hj₀U)
            have hk_er : k ∉ st.U.erase j₀ := fun h => hk (Finset.mem_of_mem_erase h)
            exact ⟨hk_er, by rw [Function.update_of_ne hne_j]; exact (hinv.virtComp_le_t k hk).2⟩
          · have hkj : k = j₀ := by
              by_contra hne
              exact hkdone (Finset.mem_erase.mpr ⟨hne, hkU⟩)
            subst k
            simp
        · have hv := hinv.intervals_valid iv0 hiv'
          refine ⟨hv.1, hv.2.1, hv.2.2.1.trans (by linarith), hv.2.2.2.1, hv.2.2.2.2.1,
            hv.2.2.2.2.2.1, fun k hk => ?_, fun k hkU hkdone => ?_⟩
          · have h1 := hv.2.2.2.2.2.2.1 k hk
            have hne_j : k ≠ j₀ := fun h => h1.1 (h ▸ hj₀U)
            exact ⟨fun h => h1.1 (Finset.mem_of_mem_erase h),
              by rw [Function.update_of_ne hne_j]; exact h1.2⟩
          · by_cases hkj : k = j₀
            · subst k
              rw [Function.update_self]
              exact hv.2.2.1.trans (by linarith)
            · have hkU' : k ∉ st.U := fun h => hkdone (Finset.mem_erase.mpr ⟨hkj, h⟩)
              rw [Function.update_of_ne hkj]
              exact hv.2.2.2.2.2.2.2 k hkU hkU'
      intervals_contig := by
        dsimp only
        rw [List.reverse_cons]
        constructor
        · intro k hk
          rw [List.length_append, List.length_singleton] at hk
          by_cases hlt : k < st.revIntervals.reverse.length
          · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]
            exact hinv.intervals_contig.1 k hlt
          · have hkeq : k = st.revIntervals.reverse.length := by omega
            subst k
            rw [List.getElem_append_right le_rfl, List.take_append_of_le_length le_rfl,
              List.take_length, hinv.intervals_contig.2]
            simp [iv]
        · rw [List.map_append, List.sum_append, hinv.intervals_contig.2]
          simp [iv, t']
      intervals_work := fun k => by
        dsimp only
        rw [List.map_cons, List.sum_cons, hinv.intervals_work k]
        dsimp only [iv, Y']
        rw [hdelta_eq k]
        split_ifs <;> ring
      denom_inv := ⟨Q', hQ'_pos, hQ'_le, ht'_Q', hY'_Q', fun iv0 hiv0 => by
        rcases List.mem_cons.mp hiv0 with rfl | hiv'
        · exact ⟨ratDvdBound_mono (dvd_mul_right Q _) le_rfl htQ, ht'_Q', hdelta_Q'⟩
        · have h1 := hivQ iv0 hiv'
          exact ⟨ratDvdBound_mono (dvd_mul_right Q _) le_rfl h1.1,
            ratDvdBound_mono (dvd_mul_right Q _) le_rfl h1.2.1,
            fun k => ratDvdBound_mono (dvd_mul_right Q _) le_rfl (h1.2.2 k)⟩⟩
      rats_bound := fun q hq => by
        dsimp only at hq
        rcases List.mem_append.mp hq with hnew | hold
        · dsimp only [stepRats] at hnew
          rcases List.mem_cons.mp hnew with hqt | hnew
          · rw [hqt]; exact hpoly_of_Q' t' ht'_Q'
          · rcases List.mem_cons.mp hnew with hqΔ | hnew
            · rw [hqΔ]; exact hpoly_of_Q' Δ hΔ_Q'
            · simp only [List.mem_append] at hnew
              rcases hnew with (((h1 | h2) | h3) | h4) | h5
              · exact hrate.2.2.2.2.2.2.2.2.2.2.1 q h1
              · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
                exact hrate_poly i
              · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h3
                have hυi : 0 < rr.upsilon i := of_decide_eq_true (List.mem_filter.mp hi).2
                exact htau_poly i hυi
              · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h4
                exact hpoly_of_Q' (Y' i) (hY'_Q' i)
              · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h5
                exact hpoly_of_Q' (delta i) (hdelta_Q' i)
        · exact hinv.rats_bound q hold }
  have htime_step : outR.time +
      ((pickMinTauAux rem rr.alpha rr.upsilon (List.finRange n) none).time +
      (2 * n + 2)) ≤ 24 * (n + 4) ^ 3 := by
    have h1 := hrate.2.2.2.2.2.2.2.2.2.1
    have h2 : (pickMinTauAux rem rr.alpha rr.upsilon (List.finRange n) none).time = n := by
      rw [hpick.1, List.length_finRange]
    have h3 : n + (2 * n + 2) ≤ (n + 4) ^ 3 := by
      have : (n + 4) ^ 3 = n ^ 3 + 12 * n ^ 2 + 48 * n + 64 := by ring
      omega
    omega
  refine ⟨hinv', htime_step, rr, j₀, Δ, rfl, hj₀F, hυj₀_pos, hΔ_nn, hmul_le, hmul_eq,
    rfl, rfl, rfl, rfl⟩

theorem alg4VirtLoop_spec {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ∀ (st : Alg4VirtState n), Alg4VirtInv I m st → st.U.card = k →
      let out := alg4VirtLoop I m k st
      Alg4VirtInv I m out.ret ∧ out.ret.U = ∅ ∧ out.time ≤ k * (24 * (n + 4) ^ 3) := by
  induction k with
  | zero =>
    intro st hinv hcard
    exact ⟨hinv, Finset.card_eq_zero.mp hcard, by simp [alg4VirtLoop]⟩
  | succ k ih =>
    intro st hinv hcard
    have hne : st.U.Nonempty := Finset.card_pos.mp (by omega)
    have hstep := alg4VirtStep_spec I hm hinv hne
    obtain ⟨hinv', htime_s, _, j₀, _, _, hj₀F, _, _, _, _, hU', _, _, _⟩ := hstep
    have hj₀U : j₀ ∈ st.U := I.toSchedulingInstance.available_subset st.U hj₀F
    have hcard' : (alg4VirtStep I m st).ret.U.card = k := by
      rw [hU', Finset.card_erase_of_mem hj₀U, hcard]; omega
    have hrec := ih (alg4VirtStep I m st).ret hinv' hcard'
    dsimp only [alg4VirtLoop]
    simp only [TimeM.time_bind, TimeM.ret_bind]
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    have hmul : (k + 1) * (24 * (n + 4) ^ 3) = 24 * (n + 4) ^ 3 + k * (24 * (n + 4) ^ 3) := by ring
    omega

end Alg4Spec

end Papers.arxiv_2309_12031

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01015.Model
public import Papers.arxiv_2305_01015.ZonotopeTree
public import Papers.arxiv_2305_01015.DiscreteTree
public import Papers.arxiv_2305_01015.UncoupledTree
public import Papers.arxiv_2305_01015.Observation6
public import Papers.arxiv_2305_01015.SpanningTree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General-Graph Collision Detection (Extension of Theorems 2 and 4)

This module extends all continuous and discrete collision-detection algorithms and asymptotic time
bounds from trees (`ZonotopeTree`, `DiscreteTree`, `UncoupledTree`) to **arbitrary connected grid
shapes `S`** (`arXiv:2305.01015`, Section 3.2, lines 383–391):

* `hasDiscreteCollidingSchedule_of_cycleCollision`: any cycle collision is realized by a discrete
  (and hence also continuous) schedule;
* `checkCycleCollisionCoupled` (`O(n²)`): spanning-tree potential verification for every active
  coupling group;
* `checkCycleCollisionUncoupled` (`O(n)`): single-pass non-tree operation and Tarjan `lowlink`
  bridge test for uncoupled systems;
* `general_theorem2_general`, `general_theorem2_constCoupling`, `general_theorem2_axisAligned`,
  `general_theorem2_uncoupled`: continuous-time collision detection on general connected shapes
  in `O(n² log² n)`, `O_B(n²)`, `O(n²)`, and `O(n log² n)` steps;
* `general_theorem4_general`, `general_theorem4_constCoupling`, `general_theorem4_axisAligned`,
  `general_theorem4_uncoupled`: discrete-time collision detection on general connected shapes in
  `O(n^{17/3})`, `O_B(n⁵)`, `O(n⁵)`, and `O(n log² n)` steps.
-/

namespace Papers.arxiv_2305_01015

public section

/-! ### Cycle collisions induce discrete and continuous colliding schedules -/

/-- Any cycle that can cause a cycle collision induces a discrete colliding schedule (by scheduling
the offending coupling first at time `0` and all other couplings at distinct integers `≥ 2`). -/
theorem hasDiscreteCollidingSchedule_of_cycleCollision {S : Shape} (ops : OpSystem S)
    (hcyc : ∃ t₀ : ContinuousSchedule ops.numCouplings, HasCycleCollision ops t₀) :
    HasDiscreteCollidingSchedule ops := by
  rcases (hasCycleCollision_exists_iff ops).mp hcyc with ⟨u, p, c₀, hc₀⟩
  let d : DiscreteSchedule ops.numCouplings :=
    ⟨fun c => if c = c₀ then 0 else (c.val : ℤ) + 2, fun c₁ c₂ h => by
      dsimp only at h
      by_cases h1 : c₁ = c₀ <;> by_cases h2 : c₂ = c₀
      · exact h1.trans h2.symm
      · simp only [h1, h2, ↓reduceIte] at h; omega
      · simp only [h1, h2, ↓reduceIte] at h; omega
      · simp only [h1, h2, ↓reduceIte] at h
        exact Fin.ext (by omega)⟩
  refine ⟨d, 1, Or.inl ⟨u, p, ?_⟩⟩
  have hval : walkDisp ops d.toContinuous 1 p =
      (((ops.walkCouplingDelta c₀ p).1 : ℝ), ((ops.walkCouplingDelta c₀ p).2 : ℝ)) := by
    have h0 : progress (d.toContinuous c₀) 1 = 1 := by
      rw [DiscreteSchedule.toContinuous_apply]
      dsimp only [d]; simp only [↓reduceIte, Int.cast_zero]
      exact progress_eq_one_of_le (by norm_num)
    have hother : ∀ c : Fin ops.numCouplings, c ≠ c₀ → progress (d.toContinuous c) 1 = 0 := by
      intro c hc
      rw [DiscreteSchedule.toContinuous_apply]
      dsimp only [d]; simp only [hc, ↓reduceIte]
      apply progress_eq_zero_of_le
      have : (0 : ℝ) ≤ (c.val : ℝ) := Nat.cast_nonneg c.val
      push_cast; linarith
    refine Prod.ext ?_ ?_
    · rw [walkDisp_fst]
      rw [Finset.sum_eq_single c₀]
      · rw [h0, one_mul]
      · intro c _ hc; rw [hother c hc, zero_mul]
      · intro h; exact absurd (Finset.mem_univ c₀) h
    · rw [walkDisp_snd]
      rw [Finset.sum_eq_single c₀]
      · rw [h0, one_mul]
      · intro c _ hc; rw [hother c hc, zero_mul]
      · intro h; exact absurd (Finset.mem_univ c₀) h
  rw [hval]
  intro h0
  apply hc₀
  have h1 : ((ops.walkCouplingDelta c₀ p).1 : ℝ) = 0 := congrArg Prod.fst h0
  have h2 : ((ops.walkCouplingDelta c₀ p).2 : ℝ) = 0 := congrArg Prod.snd h0
  exact Prod.ext (Int.cast_eq_zero.mp h1) (Int.cast_eq_zero.mp h2)

/-- Any cycle collision induces a continuous colliding schedule. -/
theorem hasCollidingSchedule_of_cycleCollision {S : Shape} (ops : OpSystem S)
    (hcyc : ∃ t₀ : ContinuousSchedule ops.numCouplings, HasCycleCollision ops t₀) :
    HasCollidingSchedule ops :=
  (hasDiscreteCollidingSchedule_of_cycleCollision ops hcyc).toContinuous

/-! ### Coupled cycle-collision detector (`O(n²)`) -/

private theorem walkCouplingDelta_of_pot {S : Shape} (ops : OpSystem S)
    (c : Fin ops.numCouplings) (pot : Fin S.n → ℤ × ℤ)
    {G_adj : SimpleGraph (Fin S.n)} (hsub : ∀ u v, G_adj.Adj u v → S.adj.Adj u v)
    (hpot : ∀ u v, G_adj.Adj u v → vecAdd (pot u) (ops.couplingEdgeDelta c u v) = pot v) :
    ∀ {a b : Fin S.n} (p : G_adj.Walk a b),
      vecAdd (pot a) (ops.walkCouplingDelta c (liftTreeWalk hsub p)) = pot b
  | a, _, .nil => by
    simp only [liftTreeWalk_nil, OpSystem.walkCouplingDelta_nil, vecAdd_zero_right]
  | a, b, .cons hab rest => by
    have ih := walkCouplingDelta_of_pot ops c pot hsub hpot rest
    have hstep := hpot _ _ hab
    simp only [liftTreeWalk_cons, OpSystem.walkCouplingDelta_cons]
    have h1 := congrArg Prod.fst hstep
    have h2 := congrArg Prod.snd hstep
    have i1 := congrArg Prod.fst ih
    have i2 := congrArg Prod.snd ih
    simp only [vecAdd_fst, vecAdd_snd] at h1 h2 i1 i2
    exact Prod.ext (by simp only [vecAdd_fst]; omega) (by simp only [vecAdd_snd]; omega)

/-- Collect coupling IDs occurring on neighbors of `u`. -/
def collectCouplingsNbrs {S : Shape} (ops : OpSystem S) (u : Fin S.n) :
    List (Fin S.n) → Timed (List (Fin ops.numCouplings))
  | [] => Timed.tick 1 []
  | v :: vs =>
    (collectCouplingsNbrs ops u vs).bind fun rest =>
      match ops.coupling u v with
      | some c => Timed.tick 1 (c :: rest)
      | none => Timed.tick 1 rest

private theorem collectCouplingsNbrs_spec {S : Shape} (ops : OpSystem S) (u : Fin S.n) :
    ∀ vs : List (Fin S.n),
      (collectCouplingsNbrs ops u vs).val.length ≤ vs.length ∧
      (∀ v ∈ vs, ∀ c, ops.coupling u v = some c → c ∈ (collectCouplingsNbrs ops u vs).val) ∧
      (collectCouplingsNbrs ops u vs).steps = vs.length + 1
  | [] => by simp [collectCouplingsNbrs]
  | v :: vs => by
    rcases collectCouplingsNbrs_spec ops u vs with ⟨hlen, hmem, hsteps⟩
    unfold collectCouplingsNbrs
    simp only [Timed.val_bind, Timed.steps_bind, List.length_cons]
    cases hc : ops.coupling u v with
    | none =>
      simp only [Timed.val_tick, Timed.steps_tick]
      refine ⟨by omega, fun w hw c hcw => ?_, by omega⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · rw [hc] at hcw; cases hcw
      · exact hmem w hw' c hcw
    | some c₀ =>
      simp only [Timed.val_tick, Timed.steps_tick, List.length_cons]
      refine ⟨by omega, fun w hw c hcw => ?_, by omega⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · rw [hc] at hcw; rcases Option.some.inj hcw with rfl; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hmem w hw' c hcw)

private def appendCouplings {k : ℕ} : List (Fin k) → List (Fin k) → Timed (List (Fin k))
  | [], L₂ => Timed.tick 1 L₂
  | x :: xs, L₂ => (appendCouplings xs L₂).bind fun rest => Timed.tick 1 (x :: rest)

private theorem appendCouplings_spec {k : ℕ} (L₁ L₂ : List (Fin k)) :
    (appendCouplings L₁ L₂).val = L₁ ++ L₂ ∧ (appendCouplings L₁ L₂).steps = L₁.length + 1 := by
  induction L₁ with
  | nil => simp [appendCouplings]
  | cons x xs ih => simp [appendCouplings, ih]

/-- Collect all active coupling IDs occurring on any edge of `S` (`≤ 4 * n` entries, `O(n)`). -/
def activeCouplingsAux {S : Shape} (G : AdjList S) (ops : OpSystem S) :
    List (Fin S.n) → Timed (List (Fin ops.numCouplings))
  | [] => Timed.tick 1 []
  | u :: us =>
    (collectCouplingsNbrs ops u (G.nbrs u)).bind fun cs =>
      (activeCouplingsAux G ops us).bind fun rest =>
        appendCouplings cs rest

private theorem activeCouplingsAux_spec {S : Shape} (G : AdjList S) (ops : OpSystem S) :
    ∀ us : List (Fin S.n),
      (activeCouplingsAux G ops us).val.length ≤ 4 * us.length ∧
      (∀ u ∈ us, ∀ v c, S.adj.Adj u v → ops.coupling u v = some c →
        c ∈ (activeCouplingsAux G ops us).val) ∧
      (activeCouplingsAux G ops us).steps ≤ 14 * us.length + 1
  | [] => by simp [activeCouplingsAux]
  | u :: us => by
    unfold activeCouplingsAux
    simp only [Timed.val_bind, Timed.steps_bind, List.length_cons]
    rcases collectCouplingsNbrs_spec ops u (G.nbrs u) with ⟨h1, h2, h3⟩
    rcases activeCouplingsAux_spec G ops us with ⟨r1, r2, r3⟩
    rcases appendCouplings_spec (collectCouplingsNbrs ops u (G.nbrs u)).val
      (activeCouplingsAux G ops us).val with ⟨ha1, ha2⟩
    have hdeg := G.length_le_four u
    rw [ha1, ha2, List.length_append]
    refine ⟨by omega, fun a ha v c hav hcv => ?_, by omega⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact List.mem_append_left _ (h2 v ((G.mem_iff a v).mpr hav) c hcv)
    · exact List.mem_append_right _ (r2 a ha' v c hav hcv)

/-- Scan neighbors of `u` for a potential violation
`vecAdd (pot u) (couplingEdgeDelta c u v) ≠ pot v`. -/
def checkPotNbrs {S : Shape} (ops : OpSystem S) (c : Fin ops.numCouplings)
    (pot : Fin S.n → ℤ × ℤ) (u : Fin S.n) : List (Fin S.n) → Timed Bool
  | [] => Timed.tick 1 false
  | v :: vs =>
    if vecAdd (pot u) (ops.couplingEdgeDelta c u v) != pot v then
      Timed.tick 1 true
    else
      (checkPotNbrs ops c pot u vs).charge 1

private theorem checkPotNbrs_spec {S : Shape} (ops : OpSystem S) (c : Fin ops.numCouplings)
    (pot : Fin S.n → ℤ × ℤ) (u : Fin S.n) :
    ∀ vs : List (Fin S.n),
      ((checkPotNbrs ops c pot u vs).val = true ↔
        ∃ v ∈ vs, vecAdd (pot u) (ops.couplingEdgeDelta c u v) ≠ pot v) ∧
      (checkPotNbrs ops c pot u vs).steps ≤ vs.length + 1
  | [] => by simp [checkPotNbrs]
  | v :: vs => by
    rcases checkPotNbrs_spec ops c pot u vs with ⟨hv, hs⟩
    unfold checkPotNbrs
    by_cases hneq : (vecAdd (pot u) (ops.couplingEdgeDelta c u v) != pot v) = true
    · simp only [hneq, ↓reduceIte, Timed.val_tick, Timed.steps_tick, List.length_cons, true_iff]
      have hne : vecAdd (pot u) (ops.couplingEdgeDelta c u v) ≠ pot v := by simpa using hneq
      exact ⟨⟨v, List.mem_cons_self .., hne⟩, by omega⟩
    · simp only [hneq, Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.steps_charge,
        List.length_cons]
      have heq : vecAdd (pot u) (ops.couplingEdgeDelta c u v) = pot v := by simpa using hneq
      refine ⟨?_, by omega⟩
      rw [hv]
      constructor
      · rintro ⟨w, hw, hne⟩; exact ⟨w, List.mem_cons_of_mem _ hw, hne⟩
      · rintro ⟨w, hw, hne⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact absurd heq hne
        · exact ⟨w, hw', hne⟩

/-- Scan all vertices in `us` for a potential violation of coupling `c`. -/
def checkPotVerts {S : Shape} (G : AdjList S) (ops : OpSystem S) (c : Fin ops.numCouplings)
    (pot : Fin S.n → ℤ × ℤ) : List (Fin S.n) → Timed Bool
  | [] => Timed.tick 1 false
  | u :: us =>
    (checkPotNbrs ops c pot u (G.nbrs u)).bind fun hit =>
      if hit then Timed.tick 1 true
      else (checkPotVerts G ops c pot us).charge 1

private theorem checkPotVerts_spec {S : Shape} (G : AdjList S) (ops : OpSystem S)
    (c : Fin ops.numCouplings) (pot : Fin S.n → ℤ × ℤ) :
    ∀ us : List (Fin S.n),
      ((checkPotVerts G ops c pot us).val = true ↔
        ∃ u ∈ us, ∃ v, S.adj.Adj u v ∧ vecAdd (pot u) (ops.couplingEdgeDelta c u v) ≠ pot v) ∧
      (checkPotVerts G ops c pot us).steps ≤ 6 * us.length + 1
  | [] => by simp [checkPotVerts]
  | u :: us => by
    rcases checkPotNbrs_spec ops c pot u (G.nbrs u) with ⟨hnv, hns⟩
    rcases checkPotVerts_spec G ops c pot us with ⟨hrv, hrs⟩
    have hdeg := G.length_le_four u
    unfold checkPotVerts
    simp only [Timed.val_bind, Timed.steps_bind, List.length_cons]
    cases hhit : (checkPotNbrs ops c pot u (G.nbrs u)).val with
    | true =>
      simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, true_iff]
      rcases hnv.mp hhit with ⟨v, hv, hne⟩
      exact ⟨⟨u, List.mem_cons_self .., v, (G.mem_iff u v).mp hv, hne⟩, by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.steps_charge]
      refine ⟨?_, by omega⟩
      rw [hrv]
      constructor
      · rintro ⟨a, ha, v, hav, hne⟩; exact ⟨a, List.mem_cons_of_mem _ ha, v, hav, hne⟩
      · rintro ⟨a, ha, v, hav, hne⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · have ht := hnv.mpr ⟨v, (G.mem_iff a v).mpr hav, hne⟩; rw [hhit] at ht; cases ht
        · exact ⟨a, ha', v, hav, hne⟩

/-- Test whether a single coupling `c` causes a cycle collision via its spanning-tree potential. -/
def checkSingleCoupling {S : Shape} (G : AdjList S) (st : DfsState S.n) (ops : OpSystem S)
    (c : Fin ops.numCouplings) : Timed Bool :=
  (computeTreePot st (fun u v => ops.couplingEdgeDelta c u v)).bind fun pot =>
    checkPotVerts G ops c pot (List.finRange S.n)

private theorem checkSingleCoupling_spec {S : Shape} (G : AdjList S) (ops : OpSystem S)
    (c : Fin ops.numCouplings) :
    let st := (runDfs G).val
    ((checkSingleCoupling G st ops c).val = true ↔
      ∃ (u : Fin S.n) (p : S.adj.Walk u u), ops.walkCouplingDelta c p ≠ (0, 0)) ∧
    (checkSingleCoupling G st ops c).steps ≤ 8 * S.n + 3 := by
  rcases runDfs_spec G with
    ⟨_, _, hanc, hsub, hconn, htree, _, _, _, _, ht_lt, ht_inj, hpt, _⟩
  set st := (runDfs G).val
  have hw_anti : ∀ u v, st.treeAdj.Adj u v →
      vecAdd (ops.couplingEdgeDelta c u v) (ops.couplingEdgeDelta c v u) = (0, 0) := by
    intro u v _
    rw [ops.couplingEdgeDelta_symm c u v]
    exact Prod.ext (by simp [vecAdd_fst, vecNeg_fst]) (by simp [vecAdd_snd, vecNeg_snd])
  rcases computeTreePot_spec st (fun u v => ops.couplingEdgeDelta c u v) hanc ht_lt ht_inj hpt
      hw_anti with ⟨_, hpot_tree, hpot_steps⟩
  unfold checkSingleCoupling
  simp only [Timed.val_bind, Timed.steps_bind]
  set pot := (computeTreePot st (fun u v => ops.couplingEdgeDelta c u v)).val
  rcases checkPotVerts_spec G ops c pot (List.finRange S.n) with ⟨hcv, hcs⟩
  rw [List.length_finRange] at hcs
  refine ⟨?_, by omega⟩
  rw [hcv]
  constructor
  · rintro ⟨u, _, v, huv, hne⟩
    let S_T := S.ofSpanningTree st.treeAdj hsub hconn
    have hT : S_T.IsTree := htree
    let q : st.treeAdj.Walk v u := S_T.treePath hT v u
    let cyc : S.adj.Walk u u := .cons huv (liftTreeWalk hsub q)
    refine ⟨u, cyc, ?_⟩
    have hq_pot := walkCouplingDelta_of_pot ops c pot hsub hpot_tree q
    intro h0
    apply hne
    have h01 := congrArg Prod.fst h0
    have h02 := congrArg Prod.snd h0
    have hq1 := congrArg Prod.fst hq_pot
    have hq2 := congrArg Prod.snd hq_pot
    simp only [cyc, OpSystem.walkCouplingDelta_cons, vecAdd_fst, vecAdd_snd] at h01 h02 hq1 hq2
    exact Prod.ext (by simp only [vecAdd_fst]; omega) (by simp only [vecAdd_snd]; omega)
  · rintro ⟨u, p, hp⟩
    by_contra hall
    push Not at hall
    have hedge : ∀ a b, S.adj.Adj a b → vecAdd (pot a) (ops.couplingEdgeDelta c a b) = pot b :=
      fun a b hab => hall a (List.mem_finRange a) b hab
    have hwalk : ∀ {a b : Fin S.n} (w : S.adj.Walk a b),
        vecAdd (pot a) (ops.walkCouplingDelta c w) = pot b := by
      intro a b w
      induction w with
      | nil => simp only [OpSystem.walkCouplingDelta_nil, vecAdd_zero_right]
      | @cons x y z hxy rest ih =>
        have hstep := hedge x y hxy
        simp only [OpSystem.walkCouplingDelta_cons]
        have h1 := congrArg Prod.fst hstep
        have h2 := congrArg Prod.snd hstep
        have i1 := congrArg Prod.fst ih
        have i2 := congrArg Prod.snd ih
        simp only [vecAdd_fst, vecAdd_snd] at h1 h2 i1 i2
        exact Prod.ext (by simp only [vecAdd_fst]; omega) (by simp only [vecAdd_snd]; omega)
    have hpu := hwalk p
    have h1 := congrArg Prod.fst hpu
    have h2 := congrArg Prod.snd hpu
    simp only [vecAdd_fst, vecAdd_snd] at h1 h2
    exact hp (Prod.ext (by omega) (by omega))

/-- Test every coupling in `cs` for a cycle collision. -/
def checkCouplingsLoop {S : Shape} (G : AdjList S) (st : DfsState S.n) (ops : OpSystem S) :
    List (Fin ops.numCouplings) → Timed Bool
  | [] => Timed.tick 1 false
  | c :: cs =>
    (checkSingleCoupling G st ops c).bind fun hit =>
      if hit then Timed.tick 1 true
      else (checkCouplingsLoop G st ops cs).charge 1

private theorem checkCouplingsLoop_spec {S : Shape} (G : AdjList S) (ops : OpSystem S) :
    ∀ cs : List (Fin ops.numCouplings),
      ((checkCouplingsLoop G (runDfs G).val ops cs).val = true ↔
        ∃ c ∈ cs, ∃ (u : Fin S.n) (p : S.adj.Walk u u), ops.walkCouplingDelta c p ≠ (0, 0)) ∧
      (checkCouplingsLoop G (runDfs G).val ops cs).steps ≤ cs.length * (8 * S.n + 4) + 1 := by
  intro cs
  induction cs with
  | nil => simp [checkCouplingsLoop]
  | cons c rest ih =>
    rcases checkSingleCoupling_spec G ops c with ⟨h1v, h1s⟩
    unfold checkCouplingsLoop
    simp only [Timed.val_bind, Timed.steps_bind, List.length_cons]
    have hmul : (rest.length + 1) * (8 * S.n + 4) = rest.length * (8 * S.n + 4) + (8 * S.n + 4) :=
      by ring
    cases hhit : (checkSingleCoupling G (runDfs G).val ops c).val with
    | true =>
      simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, true_iff]
      exact ⟨⟨c, List.mem_cons_self .., h1v.mp hhit⟩, by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.steps_charge]
      refine ⟨?_, by omega⟩
      rw [ih.1]
      constructor
      · rintro ⟨c', hc', hw⟩; exact ⟨c', List.mem_cons_of_mem _ hc', hw⟩
      · rintro ⟨c', hc', hw⟩
        rcases List.mem_cons.mp hc' with rfl | hc''
        · have ht := h1v.mpr hw; rw [hhit] at ht; cases ht
        · exact ⟨c', hc'', hw⟩

/-- Step-counted `O(n²)` cycle-collision detector for arbitrary coupled operation systems. -/
def checkCycleCollisionCoupled {S : Shape} (G : AdjList S) (st : DfsState S.n)
    (ops : OpSystem S) : Timed Bool :=
  (activeCouplingsAux G ops (List.finRange S.n)).bind fun cs =>
    checkCouplingsLoop G st ops cs

/-- Exact specification of `checkCycleCollisionCoupled`: decides `∃ t₀, HasCycleCollision ops t₀`
in `≤ 32 * n² + 30 * n + 2` steps. -/
theorem checkCycleCollisionCoupled_spec {S : Shape} (G : AdjList S) (ops : OpSystem S) :
    ((checkCycleCollisionCoupled G (runDfs G).val ops).val = true ↔
      ∃ t₀ : ContinuousSchedule ops.numCouplings, HasCycleCollision ops t₀) ∧
    (checkCycleCollisionCoupled G (runDfs G).val ops).steps ≤ 32 * S.n * S.n + 30 * S.n + 2 := by
  unfold checkCycleCollisionCoupled
  simp only [Timed.val_bind, Timed.steps_bind]
  rcases activeCouplingsAux_spec G ops (List.finRange S.n) with ⟨hlen, hmem, hact_s⟩
  rw [List.length_finRange] at hlen hact_s
  set cs := (activeCouplingsAux G ops (List.finRange S.n)).val
  rcases checkCouplingsLoop_spec G ops cs with ⟨hlv, hls⟩
  refine ⟨?_, ?_⟩
  · rw [hlv, hasCycleCollision_exists_iff]
    constructor
    · rintro ⟨c, _, u, p, hp⟩; exact ⟨u, p, c, hp⟩
    · rintro ⟨u, p, c, hp⟩
      by_cases hc : c ∈ cs
      · exact ⟨c, hc, u, p, hp⟩
      · exfalso
        have hzero : ∀ {a b : Fin S.n} (w : S.adj.Walk a b),
            ops.walkCouplingDelta c w = (0, 0) := by
          intro a b w
          induction w with
          | nil => rfl
          | @cons x y _ hxy rest ih =>
            have hne : ops.coupling x y ≠ some c := fun h =>
              hc (hmem x (List.mem_finRange x) y c hxy h)
            simp only [OpSystem.walkCouplingDelta_cons, OpSystem.couplingEdgeDelta_eq, hne,
              ↓reduceIte, ih, vecAdd_zero_left]
        exact hp (hzero p)
  · have hmul : cs.length * (8 * S.n + 4) ≤ 4 * S.n * (8 * S.n + 4) :=
      Nat.mul_le_mul_right _ hlen
    have hexp : 4 * S.n * (8 * S.n + 4) = 32 * S.n * S.n + 16 * S.n := by ring
    omega

/-! ### Uncoupled linear-time cycle-collision detector (`O(n)`) via Tarjan `lowlink` -/

private theorem op_edgeDelta_ne_zero {S : Shape} (ops : OpSystem S) {u v : Fin S.n}
    (hop : (ops.op u v).isSome) : ops.edgeDelta u v ≠ (0, 0) := by
  rcases Option.isSome_iff_exists.mp hop with ⟨k, hk⟩
  have hga := S.adj_grid (ops.op_adj u v hop)
  rw [gridAdj_iff] at hga
  rw [OpSystem.edgeDelta_eq, hk]
  cases k <;> intro h0 <;>
    (have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0;
     dsimp only at h1 h2; omega)

/-- Scan neighbors of `u` for an uncoupled cycle collision: either a non-tree operation edge or a
non-bridge tree operation edge (`st.low v < st.tin v`). -/
def checkUncoupledNbrs {S : Shape} (st : DfsState S.n) (ops : OpSystem S) (u : Fin S.n) :
    List (Fin S.n) → Timed Bool
  | [] => Timed.tick 1 false
  | v :: vs =>
    let bad : Bool :=
      (ops.op u v).isSome &&
        (decide (¬ st.treeAdj.Adj u v) || decide (st.parent v = some u ∧ st.low v < st.tin v))
    if bad then Timed.tick 1 true
    else (checkUncoupledNbrs st ops u vs).charge 1

private theorem checkUncoupledNbrs_spec {S : Shape} (st : DfsState S.n) (ops : OpSystem S)
    (u : Fin S.n) :
    ∀ vs : List (Fin S.n),
      ((checkUncoupledNbrs st ops u vs).val = true ↔
        ∃ v ∈ vs, (ops.op u v).isSome ∧
          (¬ st.treeAdj.Adj u v ∨ (st.parent v = some u ∧ st.low v < st.tin v))) ∧
      (checkUncoupledNbrs st ops u vs).steps ≤ vs.length + 1
  | [] => by simp [checkUncoupledNbrs]
  | v :: vs => by
    rcases checkUncoupledNbrs_spec st ops u vs with ⟨hv, hs⟩
    unfold checkUncoupledNbrs
    dsimp only
    by_cases hbad : ((ops.op u v).isSome &&
        (decide (¬ st.treeAdj.Adj u v) ||
          decide (st.parent v = some u ∧ st.low v < st.tin v))) = true
    · simp only [hbad, ↓reduceIte, Timed.val_tick, Timed.steps_tick, List.length_cons, true_iff]
      have hbad' : (ops.op u v).isSome ∧
          (¬ st.treeAdj.Adj u v ∨ (st.parent v = some u ∧ st.low v < st.tin v)) := by
        simpa [Bool.and_eq_true, Bool.or_eq_true] using hbad
      exact ⟨⟨v, List.mem_cons_self .., hbad'⟩, by omega⟩
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.steps_charge,
        List.length_cons]
      have hnbad : ¬ ((ops.op u v).isSome ∧
          (¬ st.treeAdj.Adj u v ∨ (st.parent v = some u ∧ st.low v < st.tin v))) := by
        intro h; apply hbad; simpa [Bool.and_eq_true, Bool.or_eq_true] using h
      refine ⟨?_, by omega⟩
      rw [hv]
      constructor
      · rintro ⟨w, hw, h⟩; exact ⟨w, List.mem_cons_of_mem _ hw, h⟩
      · rintro ⟨w, hw, h⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact absurd h hnbad
        · exact ⟨w, hw', h⟩

/-- Scan vertices `us` for an uncoupled cycle collision. -/
def checkUncoupledVerts {S : Shape} (G : AdjList S) (st : DfsState S.n) (ops : OpSystem S) :
    List (Fin S.n) → Timed Bool
  | [] => Timed.tick 1 false
  | u :: us =>
    (checkUncoupledNbrs st ops u (G.nbrs u)).bind fun hit =>
      if hit then Timed.tick 1 true
      else (checkUncoupledVerts G st ops us).charge 1

private theorem checkUncoupledVerts_spec {S : Shape} (G : AdjList S) (st : DfsState S.n)
    (ops : OpSystem S) :
    ∀ us : List (Fin S.n),
      ((checkUncoupledVerts G st ops us).val = true ↔
        ∃ u ∈ us, ∃ v, S.adj.Adj u v ∧ (ops.op u v).isSome ∧
          (¬ st.treeAdj.Adj u v ∨ (st.parent v = some u ∧ st.low v < st.tin v))) ∧
      (checkUncoupledVerts G st ops us).steps ≤ 6 * us.length + 1
  | [] => by simp [checkUncoupledVerts]
  | u :: us => by
    rcases checkUncoupledNbrs_spec st ops u (G.nbrs u) with ⟨hnv, hns⟩
    rcases checkUncoupledVerts_spec G st ops us with ⟨hrv, hrs⟩
    have hdeg := G.length_le_four u
    unfold checkUncoupledVerts
    simp only [Timed.val_bind, Timed.steps_bind, List.length_cons]
    cases hhit : (checkUncoupledNbrs st ops u (G.nbrs u)).val with
    | true =>
      simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, true_iff]
      rcases hnv.mp hhit with ⟨v, hv, hop, hcond⟩
      exact ⟨⟨u, List.mem_cons_self .., v, (G.mem_iff u v).mp hv, hop, hcond⟩, by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.steps_charge]
      refine ⟨?_, by omega⟩
      rw [hrv]
      constructor
      · rintro ⟨a, ha, v, hav, hop, hc⟩; exact ⟨a, List.mem_cons_of_mem _ ha, v, hav, hop, hc⟩
      · rintro ⟨a, ha, v, hav, hop, hc⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · have ht := hnv.mpr ⟨v, (G.mem_iff a v).mpr hav, hop, hc⟩; rw [hhit] at ht; cases ht
        · exact ⟨a, ha', v, hav, hop, hc⟩

/-- Linear-time `O(n)` cycle-collision detector for uncoupled operation systems using the DFS
spanning tree and Tarjan `lowlink` bridge criterion. -/
def checkCycleCollisionUncoupled {S : Shape} (G : AdjList S) (st : DfsState S.n)
    (ops : OpSystem S) : Timed Bool :=
  checkUncoupledVerts G st ops (List.finRange S.n)

/-- Exact specification of `checkCycleCollisionUncoupled`: for any uncoupled operation system,
decides `∃ t₀, HasCycleCollision ops t₀` in `≤ 6 * n + 1` steps. -/
theorem checkCycleCollisionUncoupled_spec {S : Shape} (G : AdjList S) {ops : OpSystem S}
    (hU : ops.Uncoupled) :
    ((checkCycleCollisionUncoupled G (runDfs G).val ops).val = true ↔
      ∃ t₀ : ContinuousSchedule ops.numCouplings, HasCycleCollision ops t₀) ∧
    (checkCycleCollisionUncoupled G (runDfs G).val ops).steps ≤ 6 * S.n + 1 := by
  rcases runDfs_spec G with
    ⟨_, _, _, hsub, hconn, htree, hbridge, hsub_par, hsub_child, hsub_refl, _, _, hpt, _⟩
  set st := (runDfs G).val
  rcases checkUncoupledVerts_spec G st ops (List.finRange S.n) with ⟨hcv, hcs⟩
  rw [List.length_finRange] at hcs
  unfold checkCycleCollisionUncoupled
  refine ⟨?_, hcs⟩
  rw [hcv, hasCycleCollision_exists_iff]
  have hp_not_in : ∀ u p, st.parent u = some p → ¬ st.inSubtree u p := by
    intro u p hpu hin
    have hlt := hpt u p hpu
    rw [DfsState.inSubtree_iff] at hin
    omega
  constructor
  · rintro ⟨u, _, v, huv, hop, hnt | ⟨hpv, hlow⟩⟩
    · by_contra hnc
      push Not at hnc
      exact hnt (observation6_uncoupled_no_nontree_ops hU hsub hconn htree hnc hop)
    · rcases Option.isSome_iff_exists.mp ((ops.coupling_isSome_iff u v).mpr hop) with ⟨c, hc⟩
      rcases (hbridge v u hpv).mp hlow with ⟨z, y, hzin, hynot, hzy, hne_vu⟩
      let S_T := S.ofSpanningTree st.treeAdj hsub hconn
      have hT : S_T.IsTree := htree
      let q : st.treeAdj.Walk y z := S_T.treePath hT y z
      let cyc : S.adj.Walk z z := .cons hzy (liftTreeWalk hsub q)
      let δ := ops.edgeDelta u v
      classical
      let cutPot : Fin S.n → ℤ := fun x => if st.inSubtree v x then 1 else 0
      have htree_edge : ∀ a b, st.treeAdj.Adj a b →
          ops.couplingEdgeDelta c a b =
            ((cutPot b - cutPot a) * δ.1, (cutPot b - cutPot a) * δ.2) := by
        intro a b hab
        have hcut_cross :
            (st.inSubtree v a ∧ ¬ st.inSubtree v b → a = v ∧ b = u) ∧
            (¬ st.inSubtree v a ∧ st.inSubtree v b → a = u ∧ b = v) := by
          constructor
          · rintro ⟨ha, hnb⟩
            rcases hab.2 with hpb | hpa
            · exact absurd (hsub_child v b a hpb ha) hnb
            · rcases hsub_par v a ha with rfl | ⟨q', hq', hq'in⟩
              · rw [hpv] at hpa; exact ⟨rfl, Option.some.inj hpa.symm⟩
              · rw [hpa] at hq'; rcases Option.some.inj hq' with rfl; exact absurd hq'in hnb
          · rintro ⟨hna, hb⟩
            rcases hab.2 with hpb | hpa
            · rcases hsub_par v b hb with rfl | ⟨q', hq', hq'in⟩
              · rw [hpv] at hpb; exact ⟨Option.some.inj hpb.symm, rfl⟩
              · rw [hpb] at hq'; rcases Option.some.inj hq' with rfl; exact absurd hq'in hna
            · exact absurd (hsub_child v a b hpa hb) hna
        by_cases ha : st.inSubtree v a <;> by_cases hb : st.inSubtree v b
        · have hne1 : ¬ (a = u ∧ b = v) := fun ⟨h1, _⟩ => hp_not_in v u hpv (h1 ▸ ha)
          have hne2 : ¬ (a = v ∧ b = u) := fun ⟨_, h2⟩ => hp_not_in v u hpv (h2 ▸ hb)
          have hnc' : ops.coupling a b ≠ some c := fun hcab =>
            (hU a b u v c hcab hc).elim hne1 hne2
          simp [OpSystem.couplingEdgeDelta_eq, hnc', cutPot, ha, hb]
        · rcases hcut_cross.1 ⟨ha, hb⟩ with ⟨ha_eq, hb_eq⟩
          subst ha_eq; subst hb_eq
          have hvu : ops.coupling a b = some c := by rw [ops.coupling_symm]; exact hc
          have hsym := ops.edgeDelta_symm b a
          simp only [OpSystem.couplingEdgeDelta_eq, hvu, ↓reduceIte, hsym, vecNeg_pair, cutPot, ha,
            hb, δ]
          exact Prod.ext (by ring) (by ring)
        · rcases hcut_cross.2 ⟨ha, hb⟩ with ⟨ha_eq, hb_eq⟩
          subst ha_eq; subst hb_eq
          simp only [OpSystem.couplingEdgeDelta_eq, hc, ↓reduceIte, cutPot, ha, hb, δ]
          exact Prod.ext (by ring) (by ring)
        · have hne1 : ¬ (a = u ∧ b = v) := fun ⟨_, h2⟩ => hb (h2 ▸ hsub_refl v)
          have hne2 : ¬ (a = v ∧ b = u) := fun ⟨h1, _⟩ => ha (h1 ▸ hsub_refl v)
          have hnc' : ops.coupling a b ≠ some c := fun hcab =>
            (hU a b u v c hcab hc).elim hne1 hne2
          simp [OpSystem.couplingEdgeDelta_eq, hnc', cutPot, ha, hb]
      have hwalk_tree : ∀ {a b : Fin S.n} (w : st.treeAdj.Walk a b),
          ops.walkCouplingDelta c (liftTreeWalk hsub w) =
            ((cutPot b - cutPot a) * δ.1, (cutPot b - cutPot a) * δ.2) := by
        intro a b w
        induction w with
        | nil => simp [liftTreeWalk_nil, OpSystem.walkCouplingDelta_nil]
        | @cons x y r hxy rest ih =>
          simp only [liftTreeWalk_cons, OpSystem.walkCouplingDelta_cons, htree_edge x y hxy, ih,
            vecAdd_pair]
          exact Prod.ext (by ring) (by ring)
      have hzy_ne : ops.coupling z y ≠ some c := by
        intro hczy
        rcases hU z y u v c hczy hc with ⟨hz_eq, hy_eq⟩ | ⟨hz_eq, hy_eq⟩
        · exact hynot (hy_eq ▸ hsub_refl v)
        · exact hne_vu ⟨hz_eq, hy_eq⟩
      refine ⟨z, cyc, c, ?_⟩
      simp only [cyc, OpSystem.walkCouplingDelta_cons, hwalk_tree q, OpSystem.couplingEdgeDelta_eq,
        hzy_ne, ↓reduceIte, cutPot, hzin, hynot, vecAdd_pair]
      have hδ := op_edgeDelta_ne_zero ops hop
      intro h0
      apply hδ
      have h1 := congrArg Prod.fst h0
      have h2 := congrArg Prod.snd h0
      dsimp only [δ] at h1 h2 ⊢
      exact Prod.ext (by linarith) (by linarith)
  · rintro ⟨w, p, c, hp⟩
    by_contra hnone
    push Not at hnone
    have hno_edge : ∀ a b, S.adj.Adj a b → (ops.op a b).isSome →
        st.treeAdj.Adj a b ∧ (st.parent b = some a → ¬ st.low b < st.tin b) :=
      fun a b hab hop => by
        have h := hnone a (List.mem_finRange a) b hab hop
        exact ⟨h.1, fun hp' => not_lt.mpr (h.2 hp')⟩
    by_cases hex : ∃ a b : Fin S.n, ops.coupling a b = some c
    · rcases hex with ⟨a, b, hcab⟩
      have hop_ab : (ops.op a b).isSome := (ops.coupling_isSome_iff a b).mp (by simp [hcab])
      have hab_adj : S.adj.Adj a b := ops.op_adj a b hop_ab
      have hab_tree : st.treeAdj.Adj a b := (hno_edge a b hab_adj hop_ab).1
      have hbridge_uv : ∃ u v : Fin S.n, st.parent v = some u ∧ ops.coupling u v = some c ∧
          ¬ st.low v < st.tin v := by
        rcases hab_tree.2 with hpb | hpa
        · exact ⟨a, b, hpb, hcab, (hno_edge a b hab_adj hop_ab).2 hpb⟩
        · have hop_ba : (ops.op b a).isSome := by rw [ops.op_symm]; exact hop_ab
          have hcba : ops.coupling b a = some c := by rw [ops.coupling_symm]; exact hcab
          exact ⟨b, a, hpa, hcba, (hno_edge b a hab_adj.symm hop_ba).2 hpa⟩
      rcases hbridge_uv with ⟨u, v, hpv, hcuv, hnlow⟩
      let δ := ops.edgeDelta u v
      classical
      let cutPot : Fin S.n → ℤ := fun x => if st.inSubtree v x then 1 else 0
      have hedge : ∀ x y, S.adj.Adj x y →
          ops.couplingEdgeDelta c x y =
            ((cutPot y - cutPot x) * δ.1, (cutPot y - cutPot x) * δ.2) := by
        intro x y hxy
        have hcross :
            (st.inSubtree v x ∧ ¬ st.inSubtree v y → x = v ∧ y = u) ∧
            (¬ st.inSubtree v x ∧ st.inSubtree v y → x = u ∧ y = v) := by
          constructor
          · rintro ⟨hx, hny⟩
            by_contra hne
            exact hnlow ((hbridge v u hpv).mpr ⟨x, y, hx, hny, hxy, hne⟩)
          · rintro ⟨hnx, hy⟩
            by_contra hne
            have hne' : ¬ (y = v ∧ x = u) := fun ⟨h1, h2⟩ => hne ⟨h2, h1⟩
            exact hnlow ((hbridge v u hpv).mpr ⟨y, x, hy, hnx, hxy.symm, hne'⟩)
        by_cases hx : st.inSubtree v x <;> by_cases hy : st.inSubtree v y
        · have hne1 : ¬ (x = u ∧ y = v) := fun ⟨h1, _⟩ => hp_not_in v u hpv (h1 ▸ hx)
          have hne2 : ¬ (x = v ∧ y = u) := fun ⟨_, h2⟩ => hp_not_in v u hpv (h2 ▸ hy)
          have hnc' : ops.coupling x y ≠ some c := fun hcxy =>
            (hU x y u v c hcxy hcuv).elim hne1 hne2
          simp [OpSystem.couplingEdgeDelta_eq, hnc', cutPot, hx, hy]
        · rcases hcross.1 ⟨hx, hy⟩ with ⟨hx_eq, hy_eq⟩
          subst hx_eq; subst hy_eq
          have hvu : ops.coupling x y = some c := by rw [ops.coupling_symm]; exact hcuv
          have hsym := ops.edgeDelta_symm y x
          simp only [OpSystem.couplingEdgeDelta_eq, hvu, ↓reduceIte, hsym, vecNeg_pair, cutPot, hx,
            hy, δ]
          exact Prod.ext (by ring) (by ring)
        · rcases hcross.2 ⟨hx, hy⟩ with ⟨hx_eq, hy_eq⟩
          subst hx_eq; subst hy_eq
          simp only [OpSystem.couplingEdgeDelta_eq, hcuv, ↓reduceIte, cutPot, hx, hy, δ]
          exact Prod.ext (by ring) (by ring)
        · have hne1 : ¬ (x = u ∧ y = v) := fun ⟨_, h2⟩ => hy (h2 ▸ hsub_refl v)
          have hne2 : ¬ (x = v ∧ y = u) := fun ⟨h1, _⟩ => hx (h1 ▸ hsub_refl v)
          have hnc' : ops.coupling x y ≠ some c := fun hcxy =>
            (hU x y u v c hcxy hcuv).elim hne1 hne2
          simp [OpSystem.couplingEdgeDelta_eq, hnc', cutPot, hx, hy]
      have hwalk : ∀ {a b : Fin S.n} (q : S.adj.Walk a b),
          ops.walkCouplingDelta c q =
            ((cutPot b - cutPot a) * δ.1, (cutPot b - cutPot a) * δ.2) := by
        intro a b q
        induction q with
        | nil => simp [OpSystem.walkCouplingDelta_nil]
        | @cons x y r hxy rest ih =>
          simp only [OpSystem.walkCouplingDelta_cons, hedge x y hxy, ih, vecAdd_pair]
          exact Prod.ext (by ring) (by ring)
      apply hp
      rw [hwalk p]
      simp
    · push Not at hex
      have hwalk : ∀ {a b : Fin S.n} (q : S.adj.Walk a b), ops.walkCouplingDelta c q = (0, 0) := by
        intro a b q
        induction q with
        | nil => rfl
        | @cons x y _ _ rest ih =>
          simp only [OpSystem.walkCouplingDelta_cons, OpSystem.couplingEdgeDelta_eq, hex x y,
            ↓reduceIte, ih, vecAdd_zero_left]
      exact hp (hwalk p)

/-! ### General-graph continuous collision detection (Theorem 2 on general shapes) -/

/-- Complete continuous-time collision-detection algorithm on any connected grid shape `S`:
first tests cycle collisions in `O(n²)`, then runs `treeCollidingScheduleAlgExempt` on the
spanning tree while exempting contracting edges of `S`. -/
def generalContinuousAlg {S : Shape} (G : AdjList S) (ops : OpSystem S) : Timed Bool :=
  let hspec := runDfs_spec G
  let st := (runDfs G).val
  let hsub := hspec.2.2.2.1
  let hconn := hspec.2.2.2.2.1
  (runDfs G).bind fun _ =>
    (checkCycleCollisionCoupled G st ops).bind fun cycHit =>
      if cycHit then Timed.tick 1 true
      else
        (buildSpanningTreeAdj G st hsub hconn).bind fun G_T =>
          let ops_T := ops.restrictToSpanningTree st.treeAdj hsub hconn
          treeCollidingScheduleAlgExempt G_T ops_T
            (fun v w => decide (ops.op v w = some .contract))

private theorem runDfs_core_props {S : Shape} (G : AdjList S) :
    (∀ u v, (runDfs G).val.treeAdj.Adj u v → S.adj.Adj u v) ∧
    (runDfs G).val.treeAdj.Connected ∧
    (runDfs G).val.treeAdj.IsTree ∧
    (runDfs G).steps ≤ 8 * S.n := by
  have hspec := runDfs_spec G
  exact ⟨hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem noCycleCollisionAt_of_false {S : Shape} {ops : OpSystem S} {b : Bool}
    (hcv : b = true ↔ ∃ t₀ : ContinuousSchedule ops.numCouplings, HasCycleCollision ops t₀)
    (hf : b = false) : ∀ t₀ t, ¬ HasCycleCollisionAt ops t₀ t := fun t₀ t hc => by
  have ht := hcv.mpr ⟨t₀, t, hc⟩
  rw [hf] at ht
  cases ht

private theorem generalContinuousAlg_master {S : Shape} (G : AdjList S) (ops : OpSystem S) (M : ℕ)
    (hM : ∀ (v x : Fin S.n) (t : AugAVL),
      let hspec := runDfs_spec G
      let st := (runDfs G).val
      let hsub := hspec.2.2.2.1
      let hconn := hspec.2.2.2.2.1
      let hT : (S.ofSpanningTree st.treeAdj hsub hconn).IsTree := hspec.2.2.2.2.2.1
      RepresentsVecs t (treePathVecs hT (ops.restrictToSpanningTree st.treeAdj hsub hconn) v x) →
        t.size ≤ M) :
    ((generalContinuousAlg G ops).val = true ↔ HasCollidingSchedule ops) ∧
    (generalContinuousAlg G ops).steps ≤
      S.n * (treeNodeBudget M * S.n + 1) + 32 * S.n * S.n + 43 * S.n + 4 := by
  rcases runDfs_core_props G with ⟨hsub, hconn, htree, hdfs_s⟩
  rcases checkCycleCollisionCoupled_spec G ops with ⟨hcv, hcs⟩
  unfold generalContinuousAlg
  simp only [Timed.val_bind, Timed.steps_bind]
  cases hhit : (checkCycleCollisionCoupled G (runDfs G).val ops).val with
  | true =>
    simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, true_iff]
    exact ⟨hasCollidingSchedule_of_cycleCollision ops (hcv.mp hhit), by omega⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_bind, Timed.steps_bind]
    have hnc := noCycleCollisionAt_of_false hcv hhit
    let S_T := S.ofSpanningTree (runDfs G).val.treeAdj hsub hconn
    let ops_T := ops.restrictToSpanningTree (runDfs G).val.treeAdj hsub hconn
    have hT : S_T.IsTree := htree
    let G_T := (buildSpanningTreeAdj G (runDfs G).val hsub hconn).val
    rcases treeCollidingScheduleAlgExempt_spec hT G_T ops_T
        (fun v w => decide (ops.op v w = some .contract)) M hM with ⟨htv, hts⟩
    have hbst_s : (buildSpanningTreeAdj G (runDfs G).val hsub hconn).steps = 5 * S.n := rfl
    have hts' : (treeCollidingScheduleAlgExempt
        (buildSpanningTreeAdj G (runDfs G).val hsub hconn).val
        (ops.restrictToSpanningTree (runDfs G).val.treeAdj hsub hconn)
        (fun v w => decide (ops.op v w = some .contract))).steps ≤
        S.n * (treeNodeBudget M * S.n + 1) + 1 := hts
    refine ⟨?_, ?_⟩
    · refine htv.trans (Iff.trans ?_ (observation6_continuous_iff ops hsub hconn htree hnc).symm)
      exact exists_congr fun v => exists_congr fun w =>
        ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun h => by simp [h] at h2, h3⟩,
         fun ⟨h1, h2, h3⟩ => ⟨h1, by simp [h2], h3⟩⟩
    · have hgoal_s :
          (buildSpanningTreeAdj G (runDfs G).val (runDfs_spec G).2.2.2.1
            (runDfs_spec G).2.2.2.2.1).steps +
          (treeCollidingScheduleAlgExempt
            (buildSpanningTreeAdj G (runDfs G).val (runDfs_spec G).2.2.2.1
              (runDfs_spec G).2.2.2.2.1).val
            (ops.restrictToSpanningTree (runDfs G).val.treeAdj (runDfs_spec G).2.2.2.1
              (runDfs_spec G).2.2.2.2.1)
            (fun v w => decide (ops.op v w = some .contract))).steps ≤
          5 * S.n + (S.n * (treeNodeBudget M * S.n + 1) + 1) :=
        Nat.add_le_add (le_of_eq hbst_s) hts'
      omega

/-- **Theorem 2, Bullet 1 on General Connected Shapes (`arXiv:2305.01015`, Section 3.2)**:
decides `HasCollidingSchedule ops` on any connected grid shape `S` of `n` modules in
`O(n² log² n)` unit-cost steps. -/
theorem general_theorem2_general {S : Shape} (G : AdjList S) (ops : OpSystem S) :
    ((generalContinuousAlg G ops).val = true ↔ HasCollidingSchedule ops) ∧
    (generalContinuousAlg G ops).steps ≤
      S.n * (treeNodeBudget S.n * S.n + 1) + 32 * S.n * S.n + 43 * S.n + 4 :=
  generalContinuousAlg_master G ops S.n fun v x _ hrep =>
    let hspec := runDfs_spec G
    let S_T := S.ofSpanningTree (runDfs G).val.treeAdj hspec.2.2.2.1 hspec.2.2.2.2.1
    let ops_T := ops.restrictToSpanningTree (runDfs G).val.treeAdj hspec.2.2.2.1 hspec.2.2.2.2.1
    representsVecs_size_le_n ops_T (S_T.treePath_isPath hspec.2.2.2.2.2.1 v x) hrep

/-- **Theorem 2, Bullet 2a on General Connected Shapes (`arXiv:2305.01015`, Section 3.2)**:
when every coupling has size at most `B`, decides `HasCollidingSchedule ops` on any connected grid
shape `S` of `n` modules in `O_B(n²)` unit-cost steps. -/
theorem general_theorem2_constCoupling {S : Shape} (G : AdjList S) {ops : OpSystem S} {B : ℕ}
    (hB : ops.CouplingSizeLe B) :
    ((generalContinuousAlg G ops).val = true ↔ HasCollidingSchedule ops) ∧
    (generalContinuousAlg G ops).steps ≤
      S.n * (treeNodeBudget ((2 * B + 1) * (B + 1)) * S.n + 1) + 32 * S.n * S.n + 43 * S.n + 4 :=
  generalContinuousAlg_master G ops ((2 * B + 1) * (B + 1)) fun v x _ hrep =>
    let hspec := runDfs_spec G
    let S_T := S.ofSpanningTree (runDfs G).val.treeAdj hspec.2.2.2.1 hspec.2.2.2.2.1
    representsVecs_size_le_couplingSizeLe
      (restrictToSpanningTree_couplingSizeLe hspec.2.2.2.1 hspec.2.2.2.2.1 hB)
      (S_T.treePath_isPath hspec.2.2.2.2.2.1 v x) hrep

/-- **Theorem 2, Bullet 2b on General Connected Shapes (`arXiv:2305.01015`, Section 3.2)**:
when every coupling is axis-aligned, decides `HasCollidingSchedule ops` on any connected grid shape
`S` of `n` modules in `≤ 625 * n² + 5` (`O(n²)`) unit-cost steps. -/
theorem general_theorem2_axisAligned {S : Shape} (G : AdjList S) {ops : OpSystem S}
    (hA : ops.CouplingAxisAligned) :
    ((generalContinuousAlg G ops).val = true ↔ HasCollidingSchedule ops) ∧
    (generalContinuousAlg G ops).steps ≤ 625 * S.n * S.n + 5 := by
  have hspec := generalContinuousAlg_master G ops 2 fun v x _ hrep =>
    let hs := runDfs_spec G
    let S_T := S.ofSpanningTree (runDfs G).val.treeAdj hs.2.2.2.1 hs.2.2.2.2.1
    representsVecs_size_le_axisAligned
      (restrictToSpanningTree_couplingAxisAligned hs.2.2.2.1 hs.2.2.2.2.1 hA)
      (S_T.treePath hs.2.2.2.2.2.1 v x) hrep
  have hbud : treeNodeBudget 2 ≤ 548 := by
    rw [treeNodeBudget_eq]
    have hlog3 : Nat.log 2 5 = 2 := by decide
    have hlog1 : Nat.log 2 3 = 1 := by decide
    rw [show (2 : ℕ) + 3 = 5 from rfl, show (2 : ℕ) + 1 = 3 from rfl, hlog3, hlog1]
    norm_num
  have hnpos : 1 ≤ S.n := S.n_pos
  refine ⟨hspec.1, ?_⟩
  have h1 : treeNodeBudget 2 * S.n + 1 ≤ 549 * S.n := by nlinarith
  have h2 : S.n * (treeNodeBudget 2 * S.n + 1) ≤ S.n * (549 * S.n) := Nat.mul_le_mul_left S.n h1
  nlinarith [hspec.2]

/-! ### General-graph discrete collision detection (Theorem 4 on general shapes) -/

/-- Test one entity `e₁` of `S` against all entities in `es` using spanning-tree vectors `ops_T`. -/
def testOneGeneralEntity {S : Shape} (ops : OpSystem S)
    {adjT : SimpleGraph (Fin S.n)} (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v)
    (hconn : adjT.Connected) [DecidableRel adjT.Adj]
    (G_T : AdjList (S.ofSpanningTree adjT hsub hconn)) (e₁ : Entity ops) :
    List (Entity ops) → Timed Bool
  | [] => Timed.tick 1 false
  | e₂ :: rest =>
    if e₁ == e₂ || entityIsContractingBool ops e₁ e₂ then
      (testOneGeneralEntity ops hsub hconn G_T e₁ rest).charge 1
    else
      let ops_T := ops.restrictToSpanningTree adjT hsub hconn
      (testDiscreteRawPair G_T ops_T e₁.base e₁.offset e₁.req
        e₂.base e₂.offset e₂.req).bind fun hit =>
          if hit then Timed.tick 1 true
          else (testOneGeneralEntity ops hsub hconn G_T e₁ rest).charge 1

private theorem testOneGeneralEntity_spec {S : Shape} (ops : OpSystem S)
    {adjT : SimpleGraph (Fin S.n)} (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v)
    (hconn : adjT.Connected) (hT : adjT.IsTree) [DecidableRel adjT.Adj]
    (G_T : AdjList (S.ofSpanningTree adjT hsub hconn)) (e₁ : Entity ops) (Dmax : ℕ)
    (hD : ∀ e₂ : Entity ops,
      (((Finset.univ.image
        (treePathVecs (S := S.ofSpanningTree adjT hsub hconn) hT
          (ops.restrictToSpanningTree adjT hsub hconn) e₁.base e₂.base)).erase (0, 0)).image
        posDirOf).card ≤ Dmax) :
    ∀ es : List (Entity ops),
      ((testOneGeneralEntity ops hsub hconn G_T e₁ es).val = true ↔
        ∃ e₂ ∈ es, e₁ ≠ e₂ ∧ ¬ e₁.IsContractingPair e₂ ∧
          DiscreteRawCollides (S := S.ofSpanningTree adjT hsub hconn) hT
            (ops.restrictToSpanningTree adjT hsub hconn)
            e₁.base e₁.offset e₁.req e₂.base e₂.offset e₂.req) ∧
      (testOneGeneralEntity ops hsub hconn G_T e₁ es).steps ≤
        es.length * (475 * (Dmax + 1) * S.n ^ 3 + 1) + 1
  | [] => by simp [testOneGeneralEntity]
  | e₂ :: rest => by
    rcases testOneGeneralEntity_spec ops hsub hconn hT G_T e₁ Dmax hD rest with ⟨hrv, hrs⟩
    unfold testOneGeneralEntity
    by_cases hskip : (e₁ == e₂ || entityIsContractingBool ops e₁ e₂) = true
    · simp only [hskip, ↓reduceIte, Timed.val_charge, Timed.steps_charge, List.length_cons]
      have hskip' : e₁ = e₂ ∨ e₁.IsContractingPair e₂ := by
        rw [Bool.or_eq_true, beq_iff_eq, entityIsContractingBool_iff] at hskip
        exact hskip
      refine ⟨?_, by rw [Nat.add_mul, Nat.one_mul]; omega⟩
      rw [hrv]
      constructor
      · rintro ⟨e, he, hne, hncp, hc⟩; exact ⟨e, List.mem_cons_of_mem _ he, hne, hncp, hc⟩
      · rintro ⟨e, he, hne, hncp, hc⟩
        rcases List.mem_cons.mp he with rfl | he'
        · rcases hskip' with h | h
          · exact absurd h hne
          · exact absurd h hncp
        · exact ⟨e, he', hne, hncp, hc⟩
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte, Timed.val_bind, Timed.steps_bind,
        List.length_cons]
      have hnskip : e₁ ≠ e₂ ∧ ¬ e₁.IsContractingPair e₂ := by
        constructor
        · intro h; apply hskip; simp [h]
        · intro h; apply hskip; simp [(entityIsContractingBool_iff ops e₁ e₂).mpr h]
      let ops_T := ops.restrictToSpanningTree adjT hsub hconn
      have hT' : (S.ofSpanningTree adjT hsub hconn).IsTree := hT
      rcases testDiscreteRawPair_spec hT' G_T ops_T e₁.base e₁.offset e₁.req
          e₂.base e₂.offset e₂.req with ⟨hpv, hps⟩
      have hps' : (testDiscreteRawPair G_T ops_T e₁.base e₁.offset e₁.req
          e₂.base e₂.offset e₂.req).steps ≤ 475 * (Dmax + 1) * S.n ^ 3 :=
        le_trans hps
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hD e₂) 1)))
      dsimp only [ops_T] at hps'
      set C := 475 * (Dmax + 1) * S.n ^ 3 + 1
      have hmul : (rest.length + 1) * C = rest.length * C + C := by ring
      cases hhit : (testDiscreteRawPair G_T ops_T e₁.base e₁.offset e₁.req
          e₂.base e₂.offset e₂.req).val with
      | true =>
        simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, true_iff]
        exact ⟨⟨e₂, List.mem_cons_self .., hnskip.1, hnskip.2, hpv.mp hhit⟩, by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.steps_charge]
        refine ⟨?_, by omega⟩
        rw [hrv]
        constructor
        · rintro ⟨e, he, hne, hncp, hc⟩; exact ⟨e, List.mem_cons_of_mem _ he, hne, hncp, hc⟩
        · rintro ⟨e, he, hne, hncp, hc⟩
          rcases List.mem_cons.mp he with rfl | he'
          · have ht := hpv.mpr hc; rw [hhit] at ht; cases ht
          · exact ⟨e, he', hne, hncp, hc⟩

/-- Test all pairs of entities from `es₁ × es₂` using spanning-tree vectors `ops_T`. -/
def testGeneralEntityPairs {S : Shape} (ops : OpSystem S)
    {adjT : SimpleGraph (Fin S.n)} (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v)
    (hconn : adjT.Connected) [DecidableRel adjT.Adj]
    (G_T : AdjList (S.ofSpanningTree adjT hsub hconn)) (es₂ : List (Entity ops)) :
    List (Entity ops) → Timed Bool
  | [] => Timed.tick 1 false
  | e₁ :: rest =>
    (testOneGeneralEntity ops hsub hconn G_T e₁ es₂).bind fun hit =>
      if hit then Timed.tick 1 true
      else (testGeneralEntityPairs ops hsub hconn G_T es₂ rest).charge 1

private theorem testGeneralEntityPairs_spec {S : Shape} (ops : OpSystem S)
    {adjT : SimpleGraph (Fin S.n)} (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v)
    (hconn : adjT.Connected) (hT : adjT.IsTree) [DecidableRel adjT.Adj]
    (G_T : AdjList (S.ofSpanningTree adjT hsub hconn)) (es₂ : List (Entity ops)) (Dmax : ℕ)
    (hD : ∀ e₁ e₂ : Entity ops,
      (((Finset.univ.image
        (treePathVecs (S := S.ofSpanningTree adjT hsub hconn) hT
          (ops.restrictToSpanningTree adjT hsub hconn) e₁.base e₂.base)).erase (0, 0)).image
        posDirOf).card ≤ Dmax) :
    ∀ es₁ : List (Entity ops),
      ((testGeneralEntityPairs ops hsub hconn G_T es₂ es₁).val = true ↔
        ∃ e₁ ∈ es₁, ∃ e₂ ∈ es₂, e₁ ≠ e₂ ∧ ¬ e₁.IsContractingPair e₂ ∧
          DiscreteRawCollides (S := S.ofSpanningTree adjT hsub hconn) hT
            (ops.restrictToSpanningTree adjT hsub hconn)
            e₁.base e₁.offset e₁.req e₂.base e₂.offset e₂.req) ∧
      (testGeneralEntityPairs ops hsub hconn G_T es₂ es₁).steps ≤
        es₁.length * (es₂.length * (475 * (Dmax + 1) * S.n ^ 3 + 1) + 2) + 1
  | [] => by simp [testGeneralEntityPairs]
  | e₁ :: rest => by
    rcases testOneGeneralEntity_spec ops hsub hconn hT G_T e₁ Dmax (hD e₁) es₂ with ⟨h1v, h1s⟩
    rcases testGeneralEntityPairs_spec ops hsub hconn hT G_T es₂ Dmax hD rest with ⟨hrv, hrs⟩
    unfold testGeneralEntityPairs
    simp only [Timed.val_bind, Timed.steps_bind, List.length_cons]
    set C := es₂.length * (475 * (Dmax + 1) * S.n ^ 3 + 1) + 2
    have hmul : (rest.length + 1) * C = rest.length * C + C := by ring
    cases hhit : (testOneGeneralEntity ops hsub hconn G_T e₁ es₂).val with
    | true =>
      simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, true_iff]
      rcases h1v.mp hhit with ⟨e₂, he₂, hne, hncp, hc⟩
      exact ⟨⟨e₁, List.mem_cons_self .., e₂, he₂, hne, hncp, hc⟩, by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.steps_charge]
      refine ⟨?_, by omega⟩
      rw [hrv]
      constructor
      · rintro ⟨e, he, e₂, he₂, hne, hncp, hc⟩
        exact ⟨e, List.mem_cons_of_mem _ he, e₂, he₂, hne, hncp, hc⟩
      · rintro ⟨e, he, e₂, he₂, hne, hncp, hc⟩
        rcases List.mem_cons.mp he with rfl | he'
        · have ht := h1v.mpr ⟨e₂, he₂, hne, hncp, hc⟩; rw [hhit] at ht; cases ht
        · exact ⟨e, he', e₂, he₂, hne, hncp, hc⟩

/-- Complete discrete-time collision-detection algorithm on any connected grid shape `S`:
tests cycle collisions in `O(n²)`, then tests all pairs of entities of `S` (including expansion
entities on non-tree edges) using the spanning-tree vector table of `ops_T`. -/
def generalDiscreteAlg {S : Shape} (G : AdjList S) (ops : OpSystem S) : Timed Bool :=
  let hspec := runDfs_spec G
  let st := (runDfs G).val
  let hsub := hspec.2.2.2.1
  let hconn := hspec.2.2.2.2.1
  (runDfs G).bind fun _ =>
    (checkCycleCollisionCoupled G st ops).bind fun cycHit =>
      if cycHit then Timed.tick 1 true
      else
        (buildSpanningTreeAdj G st hsub hconn).bind fun G_T =>
          (allEntities G ops).bind fun es =>
            testGeneralEntityPairs ops hsub hconn G_T es es

private theorem generalDiscreteAlg_master {S : Shape} (G : AdjList S) (ops : OpSystem S)
    (Dmax : ℕ)
    (hD : ∀ u w : Fin S.n,
      let hspec := runDfs_spec G
      let st := (runDfs G).val
      let hsub := hspec.2.2.2.1
      let hconn := hspec.2.2.2.2.1
      let hT : (S.ofSpanningTree st.treeAdj hsub hconn).IsTree := hspec.2.2.2.2.2.1
      (((Finset.univ.image
        (treePathVecs hT (ops.restrictToSpanningTree st.treeAdj hsub hconn) u w)).erase
        (0, 0)).image posDirOf).card ≤ Dmax) :
    ((generalDiscreteAlg G ops).val = true ↔ HasDiscreteCollidingSchedule ops) ∧
    (generalDiscreteAlg G ops).steps ≤ 12500 * (Dmax + 1) * S.n ^ 5 := by
  rcases runDfs_core_props G with ⟨hsub, hconn, htree, hdfs_s⟩
  have hn_pos : 1 ≤ S.n := S.n_pos
  have h2 : S.n ^ 2 ≤ (Dmax + 1) * S.n ^ 5 :=
    le_trans (Nat.pow_le_pow_right hn_pos (by decide))
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos Dmax))
  have h3 : S.n ≤ (Dmax + 1) * S.n ^ 5 :=
    le_trans (Nat.le_self_pow (by decide) S.n) (Nat.le_mul_of_pos_left _ (Nat.succ_pos Dmax))
  have h4 : 1 ≤ (Dmax + 1) * S.n ^ 5 :=
    le_trans (Nat.one_le_pow 5 S.n hn_pos) (Nat.le_mul_of_pos_left _ (Nat.succ_pos Dmax))
  have h32 : 32 * S.n * S.n = 32 * S.n ^ 2 := by ring
  rcases checkCycleCollisionCoupled_spec G ops with ⟨hcv, hcs⟩
  rw [h32] at hcs
  unfold generalDiscreteAlg
  simp only [Timed.val_bind, Timed.steps_bind]
  cases hhit : (checkCycleCollisionCoupled G (runDfs G).val ops).val with
  | true =>
    simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, true_iff]
    refine ⟨hasDiscreteCollidingSchedule_of_cycleCollision ops (hcv.mp hhit), ?_⟩
    have h1b : 12500 * (Dmax + 1) * S.n ^ 5 = 12500 * ((Dmax + 1) * S.n ^ 5) := by ring
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_bind, Timed.steps_bind]
    have hnc : ∀ t₀ t, ¬ HasCycleCollisionAt ops t₀ t := fun t₀ t hc => by
      have ht := hcv.mpr ⟨t₀, t, hc⟩; rw [hhit] at ht; cases ht
    rcases allEntities_spec G ops with ⟨he_len, he_mem, he_steps⟩
    set es := (allEntities G ops).val
    let G_T := (buildSpanningTreeAdj G (runDfs G).val hsub hconn).val
    rcases testGeneralEntityPairs_spec ops hsub hconn htree G_T es Dmax
        (fun e₁ e₂ => hD e₁.base e₂.base) es with ⟨hpv, hps⟩
    have hbst_s : (buildSpanningTreeAdj G (runDfs G).val hsub hconn).steps = 5 * S.n := rfl
    refine ⟨?_, ?_⟩
    · refine hpv.trans (Iff.trans ?_ (observation6_discrete_iff ops hsub hconn htree hnc).symm)
      constructor
      · rintro ⟨e₁, _, e₂, _, hne, hncp, hc⟩; exact ⟨e₁, e₂, hne, hncp, hc⟩
      · rintro ⟨e₁, e₂, hne, hncp, hc⟩
        exact ⟨e₁, he_mem e₁, e₂, he_mem e₂, hne, hncp, hc⟩
    · have hstep1 : es.length * (es.length * (475 * (Dmax + 1) * S.n ^ 3 + 1) + 2) ≤
          (5 * S.n) * ((5 * S.n) * (475 * (Dmax + 1) * S.n ^ 3 + 1) + 2) :=
        Nat.mul_le_mul he_len (Nat.add_le_add_right (Nat.mul_le_mul_right _ he_len) 2)
      have h1 : (5 * S.n) * ((5 * S.n) * (475 * (Dmax + 1) * S.n ^ 3 + 1) + 2) =
          11875 * ((Dmax + 1) * S.n ^ 5) + 25 * S.n ^ 2 + 10 * S.n := by ring
      have h1b : 12500 * (Dmax + 1) * S.n ^ 5 = 12500 * ((Dmax + 1) * S.n ^ 5) := by ring
      have hsub_s : (buildSpanningTreeAdj G (runDfs G).val hsub hconn).steps +
          ((allEntities G ops).steps +
            (testGeneralEntityPairs ops hsub hconn G_T es es).steps) ≤
          5 * S.n + (16 * S.n + 1 +
            (es.length * (es.length * (475 * (Dmax + 1) * S.n ^ 3 + 1) + 2) + 1)) :=
        Nat.add_le_add (le_of_eq hbst_s) (Nat.add_le_add he_steps hps)
      have htot := Nat.add_le_add hdfs_s (Nat.add_le_add hcs hsub_s)
      exact le_trans htot (by omega)

/-- **Theorem 4, Bullet 1 on General Connected Shapes (`arXiv:2305.01015`, Section 3.2)**:
decides `HasDiscreteCollidingSchedule ops` on any connected grid shape `S` of `n` modules in
`O(n^{17/3})` unit-cost steps. -/
theorem general_theorem4_general {S : Shape} (G : AdjList S) (ops : OpSystem S) :
    ((generalDiscreteAlg G ops).val = true ↔ HasDiscreteCollidingSchedule ops) ∧
    (generalDiscreteAlg G ops).steps ≤ 12500 * (13 * (natCbrt S.n) ^ 2 + 1) * S.n ^ 5 ∧
    ((generalDiscreteAlg G ops).steps : ℝ) ≤ 175000 * (S.n : ℝ) ^ ((17 : ℝ) / 3) := by
  rcases generalDiscreteAlg_master G ops (13 * (natCbrt S.n) ^ 2) (fun u w =>
    let hs := runDfs_spec G
    let S_T := S.ofSpanningTree (runDfs G).val.treeAdj hs.2.2.2.1 hs.2.2.2.2.1
    let ops_T := ops.restrictToSpanningTree (runDfs G).val.treeAdj hs.2.2.2.1 hs.2.2.2.2.1
    posDir_image_card_le_general (S := S_T) hs.2.2.2.2.2.1 ops_T u w) with ⟨hv, hs⟩
  refine ⟨hv, hs, ?_⟩
  have hn_pos : (1 : ℝ) ≤ (S.n : ℝ) := by exact_mod_cast S.n_pos
  have hcbrt : ((natCbrt S.n : ℝ) ^ 2) ≤ (S.n : ℝ) ^ ((2 : ℝ) / 3) := natCbrt_sq_le_rpow S.n
  have hone : (1 : ℝ) ≤ (S.n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hn_pos (by norm_num)
  have hpow : (S.n : ℝ) ^ ((2 : ℝ) / 3) * (S.n : ℝ) ^ (5 : ℕ) = (S.n : ℝ) ^ ((17 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (S.n : ℝ) 5, ← Real.rpow_add (by linarith : (0 : ℝ) < (S.n : ℝ))]
    norm_num
  have hsR : ((generalDiscreteAlg G ops).steps : ℝ) ≤
      12500 * (13 * ((natCbrt S.n : ℝ) ^ 2) + 1) * (S.n : ℝ) ^ (5 : ℕ) := by exact_mod_cast hs
  have h14 : 13 * ((natCbrt S.n : ℝ) ^ 2) + 1 ≤ 14 * (S.n : ℝ) ^ ((2 : ℝ) / 3) := by linarith
  calc ((generalDiscreteAlg G ops).steps : ℝ)
      ≤ 12500 * (13 * ((natCbrt S.n : ℝ) ^ 2) + 1) * (S.n : ℝ) ^ (5 : ℕ) := hsR
    _ ≤ 12500 * (14 * (S.n : ℝ) ^ ((2 : ℝ) / 3)) * (S.n : ℝ) ^ (5 : ℕ) := by gcongr
    _ = 175000 * ((S.n : ℝ) ^ ((2 : ℝ) / 3) * (S.n : ℝ) ^ (5 : ℕ)) := by ring
    _ = 175000 * (S.n : ℝ) ^ ((17 : ℝ) / 3) := by rw [hpow]

/-- **Theorem 4, Bullet 2a on General Connected Shapes (`arXiv:2305.01015`, Section 3.2)**:
when every coupling has size at most `B`, decides `HasDiscreteCollidingSchedule ops` on any
connected grid shape `S` of `n` modules in `O_B(n⁵)` unit-cost steps. -/
theorem general_theorem4_constCoupling {S : Shape} (G : AdjList S) {ops : OpSystem S} {B : ℕ}
    (hB : ops.CouplingSizeLe B) :
    ((generalDiscreteAlg G ops).val = true ↔ HasDiscreteCollidingSchedule ops) ∧
    (generalDiscreteAlg G ops).steps ≤ 12500 * ((2 * B + 1) ^ 2 + 1) * S.n ^ 5 :=
  generalDiscreteAlg_master G ops ((2 * B + 1) ^ 2) fun u w =>
    let hs := runDfs_spec G
    let S_T := S.ofSpanningTree (runDfs G).val.treeAdj hs.2.2.2.1 hs.2.2.2.2.1
    posDir_image_card_le_const (S := S_T) hs.2.2.2.2.2.1
      (restrictToSpanningTree_couplingSizeLe hs.2.2.2.1 hs.2.2.2.2.1 hB) u w

/-- **Theorem 4, Bullet 2b on General Connected Shapes (`arXiv:2305.01015`, Section 3.2)**:
when every coupling is axis-aligned, decides `HasDiscreteCollidingSchedule ops` on any connected
grid shape `S` of `n` modules in `≤ 62500 * n⁵` (`O(n⁵)`) unit-cost steps. -/
theorem general_theorem4_axisAligned {S : Shape} (G : AdjList S) {ops : OpSystem S}
    (hA : ops.CouplingAxisAligned) :
    ((generalDiscreteAlg G ops).val = true ↔ HasDiscreteCollidingSchedule ops) ∧
    (generalDiscreteAlg G ops).steps ≤ 62500 * S.n ^ 5 :=
  generalDiscreteAlg_master G ops 4 fun u w =>
    let hs := runDfs_spec G
    let S_T := S.ofSpanningTree (runDfs G).val.treeAdj hs.2.2.2.1 hs.2.2.2.2.1
    posDir_image_card_le_axis (S := S_T) hs.2.2.2.2.2.1
      (restrictToSpanningTree_couplingAxisAligned hs.2.2.2.1 hs.2.2.2.2.1 hA) u w

/-! ### General-graph uncoupled collision detection (`O(n log² n)`) -/

/-- Complete `O(n log² n)` uncoupled collision-detection algorithm on any connected grid shape `S`:
tests cycle collisions in `O(n)` via Tarjan `lowlink`, then runs `uncoupledTreeAlg` on the
spanning tree. -/
def generalUncoupledAlg {S : Shape} (G : AdjList S) (ops : OpSystem S) : Timed Bool :=
  let hspec := runDfs_spec G
  let st := (runDfs G).val
  let hsub := hspec.2.2.2.1
  let hconn := hspec.2.2.2.2.1
  (runDfs G).bind fun _ =>
    (checkCycleCollisionUncoupled G st ops).bind fun cycHit =>
      if cycHit then Timed.tick 1 true
      else
        (buildSpanningTreeAdj G st hsub hconn).bind fun G_T =>
          let ops_T := ops.restrictToSpanningTree st.treeAdj hsub hconn
          uncoupledTreeAlg ops_T G_T

private theorem generalUncoupledAlg_both {S : Shape} (G : AdjList S) {ops : OpSystem S}
    (hU : ops.Uncoupled) :
    ((generalUncoupledAlg G ops).val = true ↔ HasCollidingSchedule ops) ∧
    ((generalUncoupledAlg G ops).val = true ↔ HasDiscreteCollidingSchedule ops) ∧
    (generalUncoupledAlg G ops).steps ≤
      500 * S.n * (Nat.log 2 (S.n + 1) + 5) * (Nat.log 2 S.n + 1) + 19 * S.n + 2 := by
  rcases runDfs_core_props G with ⟨hsub, hconn, htree, hdfs_s⟩
  rcases checkCycleCollisionUncoupled_spec G hU with ⟨hcv, hcs⟩
  unfold generalUncoupledAlg
  simp only [Timed.val_bind, Timed.steps_bind]
  cases hhit : (checkCycleCollisionUncoupled G (runDfs G).val ops).val with
  | true =>
    simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, true_iff]
    exact ⟨hasCollidingSchedule_of_cycleCollision ops (hcv.mp hhit),
      hasDiscreteCollidingSchedule_of_cycleCollision ops (hcv.mp hhit), by omega⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_bind, Timed.steps_bind]
    have hnc := noCycleCollisionAt_of_false hcv hhit
    let S_T := S.ofSpanningTree (runDfs G).val.treeAdj hsub hconn
    let ops_T := ops.restrictToSpanningTree (runDfs G).val.treeAdj hsub hconn
    have hT : S_T.IsTree := htree
    have hUT : ops_T.Uncoupled := restrictToSpanningTree_uncoupled hsub hconn hU
    let G_T := (buildSpanningTreeAdj G (runDfs G).val hsub hconn).val
    rcases theorem2_uncoupled hT hUT G_T with ⟨htv2, hts⟩
    rcases theorem4_uncoupled hT hUT G_T with ⟨htv4, _⟩
    have hbst_s : (buildSpanningTreeAdj G (runDfs G).val hsub hconn).steps = 5 * S.n := rfl
    rcases observation6_uncoupled_iff hU hsub hconn htree hnc with ⟨heq2, heq4⟩
    have htot : (runDfs G).steps +
        ((checkCycleCollisionUncoupled G (runDfs G).val ops).steps +
          ((buildSpanningTreeAdj G (runDfs G).val hsub hconn).steps +
            (uncoupledTreeAlg ops_T G_T).steps)) ≤
        8 * S.n + ((6 * S.n + 1) +
          (5 * S.n +
            500 * S.n * (Nat.log 2 (S.n + 1) + 5) * (Nat.log 2 S.n + 1))) :=
      Nat.add_le_add hdfs_s (Nat.add_le_add hcs (Nat.add_le_add (le_of_eq hbst_s) hts))
    exact ⟨htv2.trans heq2.symm, htv4.trans heq4.symm, le_trans htot (by omega)⟩

/-- **Theorem 2, Bullet 3 on General Connected Shapes (`arXiv:2305.01015`, Section 3.2)**:
for any uncoupled operation system on any connected grid shape `S` of `n` modules,
`generalUncoupledAlg` decides `HasCollidingSchedule ops` in `O(n log² n)` unit-cost steps. -/
theorem general_theorem2_uncoupled {S : Shape} (G : AdjList S) {ops : OpSystem S}
    (hU : ops.Uncoupled) :
    ((generalUncoupledAlg G ops).val = true ↔ HasCollidingSchedule ops) ∧
    (generalUncoupledAlg G ops).steps ≤
      500 * S.n * (Nat.log 2 (S.n + 1) + 5) * (Nat.log 2 S.n + 1) + 19 * S.n + 2 :=
  let h := generalUncoupledAlg_both G hU
  ⟨h.1, h.2.2⟩

/-- **Theorem 4, Bullet 3 on General Connected Shapes (`arXiv:2305.01015`, Section 3.2)**:
for any uncoupled operation system on any connected grid shape `S` of `n` modules,
`generalUncoupledAlg` decides `HasDiscreteCollidingSchedule ops` in `O(n log² n)` steps. -/
theorem general_theorem4_uncoupled {S : Shape} (G : AdjList S) {ops : OpSystem S}
    (hU : ops.Uncoupled) :
    ((generalUncoupledAlg G ops).val = true ↔ HasDiscreteCollidingSchedule ops) ∧
    (generalUncoupledAlg G ops).steps ≤
      500 * S.n * (Nat.log 2 (S.n + 1) + 5) * (Nat.log 2 S.n + 1) + 19 * S.n + 2 :=
  let h := generalUncoupledAlg_both G hU
  ⟨h.2.1, h.2.2⟩

end

end Papers.arxiv_2305_01015

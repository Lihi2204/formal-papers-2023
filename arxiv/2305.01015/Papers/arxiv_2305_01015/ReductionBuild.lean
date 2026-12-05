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

public import Papers.arxiv_2305_01015.NPVerifier
public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
public import CslibFrontier.Logics.Propositional.CNF.Compact
public import CslibFrontier.Logics.Propositional.CNF.Compact.Relabel
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Reduction Builder for Theorems 7 and 9 (`arXiv:2305.01015`)

This module constructs the polynomial-time many-one reduction `reduceFormula` from
`Cslib.Complexity.ThreeSATThree` to `GridInstance` used for **Theorem 7** (NP-completeness of
**Discrete Collision-free Schedule** on horizontal expansions with coupling size at most `5`) and
**Theorem 9** (NP-hardness of **Continuous Collision-free Schedule**) in `arXiv:2305.01015`.

## Architecture

Each non-trivial 3SAT-3 formula `φ` is compacted via `CNF.compact` into `ψ` on variables
`0, ..., N - 1`, and compiled into a fixed-18-slot, stride-6-row tree shape attached to a vertical
stationary spine `(0, 0), ..., (0, 6G - 1)`:

* Tag 0 (`geSum a b c`): horizontal gadget enforcing `α_c ≤ α_a + α_b` (variable setting `V1`).
* Tag 1 (`le1 a b`): horizontal gadget enforcing `α_a ≤ α_b` (unit clauses and discrete chain).
* Tag 2 (`le2 a b c`): horizontal gadget enforcing `α_a + α_b ≤ 1 + α_c` (`V2` and 2-clauses).
* Tag 3 (`le3 a b c d`): horizontal gadget enforcing `α_a + α_b + α_c ≤ 2 + α_d` (3-clauses).
* Tag 4 (`strictOrd a b`): horizontal+vertical gadget enforcing `τ(a) + 1 ≤ τ(b)` (continuous
  chain when `strictOrder = true`).

## Main definitions

* `Papers.arxiv_2305_01015.yesInst`, `Papers.arxiv_2305_01015.noInst`: canonical positive and
  negative `GridInstance` witnesses.
* `Papers.arxiv_2305_01015.GadgetSpec`, `Papers.arxiv_2305_01015.buildGadgetSpecs`,
  `Papers.arxiv_2305_01015.buildGridInstance`, `Papers.arxiv_2305_01015.reduceFormula`:
  uniform gadget compiler.
## Main results

* `Papers.arxiv_2305_01015.yesInst_mem_discreteHorizExpConst`,
  `Papers.arxiv_2305_01015.noInst_not_mem_continuous`: canonical positive/negative witnesses.
* `Papers.arxiv_2305_01015.computableInPolyTime_reduceFormula`: polynomial-time computability.
-/

namespace Papers.arxiv_2305_01015

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

public section

private theorem polyPair {α β γ : Type} {encIn : α ↪ List Bool}
    {enc₁ : β ↪ List Bool} {enc₂ : γ ↪ List Bool} {f : α → β} {g : α → γ}
    (hf : ComputableInPolyTime f encIn enc₁) (hg : ComputableInPolyTime g encIn enc₂) :
    ComputableInPolyTime (fun x => (f x, g x)) encIn (encPair enc₁ enc₂) :=
  ComputableInPolyTime.pair hf hg

/-! ### Canonical positive and negative base instances -/

/-- Canonical positive `GridInstance`: a single stationary module with zero operations. -/
@[expose] def yesInst : GridInstance where
  positions := [(0, 0)]
  edges := []
  numCouplings := 0
  ops := []

/-- Canonical negative `GridInstance`: a 4-cycle with one horizontal expansion on `(0, 1)`, which
always suffers a cycle collision under every continuous (and hence every discrete) schedule. -/
@[expose] def noInst : GridInstance where
  positions := [(0, 0), (1, 0), (1, 1), (0, 1)]
  edges := [(0, 1), (1, 2), (2, 3), (3, 0)]
  numCouplings := 1
  ops := [((0, 1), (true, 0))]

/-- `yesInst` is a valid `GridInstance`. -/
theorem yesInst_valid : yesInst.Valid := (yesInst.valid_iff_checkValid).mpr (by decide)

/-- `yesInst` has all horizontal operations. -/
theorem yesInst_allHorizontal : (yesInst.toOpSystem yesInst_valid).AllHorizontal :=
  (yesInst.checkAllHorizontal_iff yesInst_valid).mp (by decide)

/-- `yesInst` has all expansion operations. -/
theorem yesInst_allExpansions : (yesInst.toOpSystem yesInst_valid).AllExpansions :=
  (yesInst.checkAllExpansions_iff yesInst_valid).mp (by decide)

/-- Every coupling in `yesInst` has size at most `B`. -/
theorem yesInst_couplingSizeLe (B : ℕ) : (yesInst.toOpSystem yesInst_valid).CouplingSizeLe B :=
  (yesInst.checkCouplingSizeLe_iff B yesInst_valid).mp rfl

/-- `yesInst` admits a discrete collision-free schedule. -/
theorem yesInst_discreteCollisionFree :
    HasDiscreteCollisionFreeSchedule (yesInst.toOpSystem yesInst_valid) := by
  refine ⟨⟨Fin.elim0, fun a => a.elim0⟩, ?_⟩
  rintro ⟨t, ⟨u, p, hp⟩ | ⟨e₁, e₂, hne, _, _⟩⟩
  · apply hp
    refine Prod.ext ?_ ?_
    · rw [walkDisp_fst]
      exact Finset.sum_eq_zero fun c _ => by have hlt : c.val < 0 := c.isLt; omega
    · rw [walkDisp_snd]
      exact Finset.sum_eq_zero fun c _ => by have hlt : c.val < 0 := c.isLt; omega
  · cases e₁ with
    | orig v₁ =>
      cases e₂ with
      | orig v₂ =>
        exact hne (congrArg Entity.orig (Fin.ext (by
          have h1 : v₁.val < 1 := v₁.isLt; have h2 : v₂.val < 1 := v₂.isLt; omega)))
      | exp u v _ hexp =>
        rw [yesInst.toOpSystem_op] at hexp
        simp [GridInstance.findOp_eq, yesInst] at hexp
    | exp u v _ hexp =>
      rw [yesInst.toOpSystem_op] at hexp
      simp [GridInstance.findOp_eq, yesInst] at hexp

/-- `yesInst` belongs to `DiscreteCollisionFreeHorizExpConstSet B` for every `B`. -/
theorem yesInst_mem_discreteHorizExpConst (B : ℕ) :
    yesInst ∈ DiscreteCollisionFreeHorizExpConstSet B :=
  ⟨yesInst_valid, yesInst_allHorizontal, yesInst_allExpansions, yesInst_couplingSizeLe B,
    yesInst_discreteCollisionFree⟩

/-- `yesInst` belongs to `DiscreteCollisionFreeSet`. -/
theorem yesInst_mem_discrete : yesInst ∈ DiscreteCollisionFreeSet :=
  ⟨yesInst_valid, yesInst_discreteCollisionFree⟩

/-- `yesInst` belongs to `ContinuousCollisionFreeSet`. -/
theorem yesInst_mem_continuous : yesInst ∈ ContinuousCollisionFreeSet :=
  ⟨yesInst_valid,
    let ⟨d, hd⟩ := yesInst_discreteCollisionFree
    ⟨d.toContinuous, hd⟩⟩

/-- `noInst` is a valid `GridInstance`. -/
theorem noInst_valid : noInst.Valid := (noInst.valid_iff_checkValid).mpr (by decide)

/-- `noInst` has all horizontal operations. -/
theorem noInst_allHorizontal : (noInst.toOpSystem noInst_valid).AllHorizontal :=
  (noInst.checkAllHorizontal_iff noInst_valid).mp (by decide)

/-- `noInst` has all expansion operations. -/
theorem noInst_allExpansions : (noInst.toOpSystem noInst_valid).AllExpansions :=
  (noInst.checkAllExpansions_iff noInst_valid).mp (by decide)

/-- Every coupling in `noInst` has size at most `B` whenever `1 ≤ B`. -/
theorem noInst_couplingSizeLe {B : ℕ} (hB : 1 ≤ B) :
    (noInst.toOpSystem noInst_valid).CouplingSizeLe B := by
  rw [← noInst.checkCouplingSizeLe_iff B noInst_valid, GridInstance.checkCouplingSizeLe_eq]
  simp [noInst, hB]

/-- `noInst` admits no continuous collision-free schedule. -/
theorem noInst_not_continuousCollisionFree (hv : noInst.Valid) :
    ¬ HasCollisionFreeSchedule (noInst.toOpSystem hv) := by
  rintro ⟨τ, hnc⟩
  apply hnc
  let S := noInst.toShape hv
  let ops := noInst.toOpSystem hv
  let v0 : Fin S.n := ⟨0, by rw [noInst.toShape_n]; simp [noInst]⟩
  let v1 : Fin S.n := ⟨1, by rw [noInst.toShape_n]; simp [noInst]⟩
  let v2 : Fin S.n := ⟨2, by rw [noInst.toShape_n]; simp [noInst]⟩
  let v3 : Fin S.n := ⟨3, by rw [noInst.toShape_n]; simp [noInst]⟩
  have h01 : S.adj.Adj v0 v1 := by change noInst.adjBool 0 1 = true; decide
  have h12 : S.adj.Adj v1 v2 := by change noInst.adjBool 1 2 = true; decide
  have h23 : S.adj.Adj v2 v3 := by change noInst.adjBool 2 3 = true; decide
  have h30 : S.adj.Adj v3 v0 := by change noInst.adjBool 3 0 = true; decide
  let w : S.adj.Walk v0 v0 := .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))
  let c0 : Fin ops.numCouplings := ⟨0, by rw [noInst.toOpSystem_numCouplings]; simp [noInst]⟩
  have hw_delta : ops.walkCouplingDelta c0 w = (1, 0) := by
    have h01' : ops.couplingEdgeDelta c0 v0 v1 = (1, 0) := by
      have hc : ops.coupling v0 v1 = some c0 := congrArg some (Fin.ext rfl)
      rw [OpSystem.couplingEdgeDelta_of_eq hc, OpSystem.edgeDelta_eq]
      rfl
    have h12' : ops.couplingEdgeDelta c0 v1 v2 = (0, 0) := by
      have hnc : ops.coupling v1 v2 = none :=
        (noInst.toOpSystem_coupling_eq_none hv v1 v2).mpr (by rw [GridInstance.findOp_eq]; rfl)
      rw [OpSystem.couplingEdgeDelta_eq, hnc]; simp
    have h23' : ops.couplingEdgeDelta c0 v2 v3 = (0, 0) := by
      have hnc : ops.coupling v2 v3 = none :=
        (noInst.toOpSystem_coupling_eq_none hv v2 v3).mpr (by rw [GridInstance.findOp_eq]; rfl)
      rw [OpSystem.couplingEdgeDelta_eq, hnc]; simp
    have h30' : ops.couplingEdgeDelta c0 v3 v0 = (0, 0) := by
      have hnc : ops.coupling v3 v0 = none :=
        (noInst.toOpSystem_coupling_eq_none hv v3 v0).mpr (by rw [GridInstance.findOp_eq]; rfl)
      rw [OpSystem.couplingEdgeDelta_eq, hnc]; simp
    simp [w, OpSystem.walkCouplingDelta_cons, OpSystem.walkCouplingDelta_nil,
      h01', h12', h23', h30']
  refine ⟨τ c0 + 1, Or.inl ⟨v0, w, ?_⟩⟩
  intro hzero
  have hx := congrArg Prod.fst hzero
  rw [walkDisp_fst] at hx
  have hsum : (∑ c : Fin ops.numCouplings, progress (τ c) (τ c0 + 1) *
      ((ops.walkCouplingDelta c w).1 : ℝ)) = 1 := by
    rw [Finset.sum_eq_single c0]
    · rw [hw_delta, progress_eq_one_of_le (le_refl _)]; norm_num
    · intro c _ hcne
      exfalso; apply hcne; apply Fin.ext
      have hlt : c.val < 1 := c.isLt
      change c.val = 0; omega
    · intro h; exact absurd (Finset.mem_univ c0) h
  linarith

/-- `noInst` does not belong to `ContinuousCollisionFreeSet`. -/
theorem noInst_not_mem_continuous : noInst ∉ ContinuousCollisionFreeSet := by
  rintro ⟨hv, hcf⟩
  exact noInst_not_continuousCollisionFree hv hcf

/-- `noInst` does not belong to `DiscreteCollisionFreeSet`. -/
theorem noInst_not_mem_discrete : noInst ∉ DiscreteCollisionFreeSet := by
  rintro ⟨hv, ⟨d, hd⟩⟩
  exact noInst_not_continuousCollisionFree hv ⟨d.toContinuous, hd⟩

/-- `noInst` does not belong to `DiscreteCollisionFreeHorizExpConstSet B`. -/
theorem noInst_not_mem_discreteHorizExpConst (B : ℕ) :
    noInst ∉ DiscreteCollisionFreeHorizExpConstSet B := by
  rintro ⟨hv, _, _, _, ⟨d, hd⟩⟩
  exact noInst_not_continuousCollisionFree hv ⟨d.toContinuous, hd⟩

/-! ### Uniform 18-slot gadget compiler -/

/-- Specification of a single 18-slot gadget: `((tag, (a, b)), (c, d))` where `tag ∈ {0, 1, 2, 3,
4}` selects one of the five templates and `a, b, c, d` are coupling indices. -/
abbrev GadgetSpec : Type := (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)

/-- Encoding of `GadgetSpec` using unary `tag` and binary coupling indices `a, b, c, d`. -/
@[expose] def encSpec : GadgetSpec ↪ List Bool :=
  encPair (encPair encUnary (encPair encNat encNat)) (encPair encNat encNat)

/-- Boolean syntax check for 3SAT-3: every clause has length at most `3`, and every variable occurs
at most `3` times. -/
@[expose] def threeSATThreeSyntaxCheck (φ : CNF ℕ) : Bool :=
  (φ.all fun c => decide (c.length ≤ 3)) &&
    (φ.vars.all fun v => decide (φ.vars.count v ≤ 3))

/-- `threeSATThreeSyntaxCheck φ = true` iff `φ` satisfies the 3SAT-3 width and occurrence bounds. -/
theorem threeSATThreeSyntaxCheck_iff (φ : CNF ℕ) :
    threeSATThreeSyntaxCheck φ = true ↔
      (∀ c ∈ φ, c.length ≤ 3) ∧ (∀ v, φ.vars.count v ≤ 3) := by
  unfold threeSATThreeSyntaxCheck
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨hw, ho⟩ => ⟨hw, fun v => ?_⟩, fun ⟨hw, ho⟩ => ⟨hw, fun v _ => ho v⟩⟩
  by_cases hv : v ∈ φ.vars
  · exact ho v hv
  · simp [List.count_eq_zero.mpr hv]

/-- Coupling index representing the negation of literal `l = (v, b)`: `2*v + 1` if `b = true`,
and `2*v` if `b = false`. -/
@[expose] def barCoup (l : Literal ℕ) : ℕ :=
  if l.2 then l.1 + l.1 + 1 else l.1 + l.1

/-- `barCoup` on a positive literal `(v, true)`. -/
@[simp] theorem barCoup_true (v : ℕ) : barCoup (v, true) = v + v + 1 := rfl
/-- `barCoup` on a negative literal `(v, false)`. -/
@[simp] theorem barCoup_false (v : ℕ) : barCoup (v, false) = v + v := rfl
/-- Conditional formula for `barCoup`. -/
theorem barCoup_eq (l : Literal ℕ) : barCoup l = if l.2 then l.1 + l.1 + 1 else l.1 + l.1 := rfl

/-- Build the gadget specification list for a compacted formula `ψ` with `N` variables. -/
@[expose] def buildGadgetSpecs (strictOrder : Bool) (N : ℕ) (ψ : CNF ℕ) : List GadgetSpec :=
  let m := ψ.length
  let v1 := (List.range N).map fun i => ((0, (i + i, i + i + 1)), (N + N + i, 0))
  let v2 := (List.range N).map fun i => ((2, (i + i, i + i + 1)), (N + N + N + 2 + m + i, 0))
  let clauses := ψ.zipIdx.map fun ch =>
    let c := ch.1
    let uh := N + N + N + 2 + ch.2
    if c.length == 1 then
      ((1, (barCoup (c.getD 0 (0, true)), uh)), (0, 0))
    else if c.length == 2 then
      ((2, (barCoup (c.getD 0 (0, true)), barCoup (c.getD 1 (0, true)))), (uh, 0))
    else
      ((3, (barCoup (c.getD 0 (0, true)), barCoup (c.getD 1 (0, true)))),
        (barCoup (c.getD 2 (0, true)), uh))
  let chain := (List.range (N + N + m + 1)).map fun j =>
    let cj := N + N + j
    let cj1 := N + N + j + 1
    if strictOrder then ((4, (cj, cj1)), (0, 0)) else ((1, (cj1, cj)), (0, 0))
  v1 ++ v2 ++ clauses ++ chain

/-- Expansion of `buildGadgetSpecs` into its four gadget sections. -/
theorem buildGadgetSpecs_eq (strictOrder : Bool) (N : ℕ) (ψ : CNF ℕ) :
    buildGadgetSpecs strictOrder N ψ =
      ((List.range N).map fun i => ((0, (i + i, i + i + 1)), (N + N + i, 0))) ++
      ((List.range N).map fun i =>
        ((2, (i + i, i + i + 1)), (N + N + N + 2 + ψ.length + i, 0))) ++
      (ψ.zipIdx.map fun ch =>
        if ch.1.length == 1 then
          ((1, (barCoup (ch.1.getD 0 (0, true)), N + N + N + 2 + ch.2)), (0, 0))
        else if ch.1.length == 2 then
          ((2, (barCoup (ch.1.getD 0 (0, true)), barCoup (ch.1.getD 1 (0, true)))),
            (N + N + N + 2 + ch.2, 0))
        else
          ((3, (barCoup (ch.1.getD 0 (0, true)), barCoup (ch.1.getD 1 (0, true)))),
            (barCoup (ch.1.getD 2 (0, true)), N + N + N + 2 + ch.2))) ++
      ((List.range (N + N + ψ.length + 1)).map fun j =>
        if strictOrder then ((4, (N + N + j, N + N + j + 1)), (0, 0))
        else ((1, (N + N + j + 1, N + N + j)), (0, 0))) := rfl

/-- Relative integer grid coordinates of the 18 slots in template `tag ∈ {0, 1, 2, 3, 4}`. -/
@[expose] def tmplRelCoords (tag : ℕ) : List (ℤ × ℤ) :=
  if tag == 0 then
    [(1, 0), (2, 0), (3, 0), (4, 0), (4, 1),
     (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (5, 1),
     (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4)]
  else if tag == 1 then
    [(1, 0), (2, 0), (2, 1),
     (1, 2), (2, 2), (3, 2), (3, 1),
     (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4)]
  else if tag == 2 then
    [(1, 0), (2, 0), (3, 0), (4, 0), (4, 1),
     (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (6, 1),
     (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4)]
  else if tag == 3 then
    [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (6, 1),
     (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (9, 2), (9, 1),
     (1, 4)]
  else
    [(1, 0), (2, 0), (3, 0), (3, 1),
     (1, 3), (2, 3), (3, 3), (3, 2),
     (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4)]

/-- Relative coordinates for template `0`. -/
@[simp] theorem tmplRelCoords_zero : tmplRelCoords 0 =
    [(1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (5, 1),
     (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4)] := rfl
/-- Relative coordinates for template `1`. -/
@[simp] theorem tmplRelCoords_one : tmplRelCoords 1 =
    [(1, 0), (2, 0), (2, 1), (1, 2), (2, 2), (3, 2), (3, 1), (1, 4), (2, 4), (3, 4), (4, 4),
     (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4)] := rfl
/-- Relative coordinates for template `2`. -/
@[simp] theorem tmplRelCoords_two : tmplRelCoords 2 =
    [(1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2),
     (6, 1), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4)] := rfl
/-- Relative coordinates for template `3`. -/
@[simp] theorem tmplRelCoords_three : tmplRelCoords 3 =
    [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (6, 1), (1, 2), (2, 2), (3, 2), (4, 2),
     (5, 2), (6, 2), (7, 2), (8, 2), (9, 2), (9, 1), (1, 4)] := rfl
/-- Relative coordinates for template `≥ 4`. -/
theorem tmplRelCoords_ge_four {tag : ℕ} (h : 4 ≤ tag) : tmplRelCoords tag =
    [(1, 0), (2, 0), (3, 0), (3, 1), (1, 3), (2, 3), (3, 3), (3, 2), (1, 4), (2, 4), (3, 4),
     (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4)] := by
  unfold tmplRelCoords
  have h0 : (tag == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h1 : (tag == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h2 : (tag == 2) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h3 : (tag == 3) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

/-- Spine-attachment pairs `(dy, slot)` connecting `(0, 6*g + dy)` to gadget vertex `B + slot`. -/
@[expose] def tmplSpineAttach (tag : ℕ) : List (ℕ × ℕ) :=
  if tag == 0 then [(0, 0), (2, 5), (4, 11)]
  else if tag == 1 then [(0, 0), (2, 3), (4, 7)]
  else if tag == 2 then [(0, 0), (2, 5), (4, 12)]
  else if tag == 3 then [(0, 0), (2, 7), (4, 17)]
  else [(0, 0), (3, 4), (4, 8)]

/-- Spine-attachment formula for `tmplSpineAttach`. -/
theorem tmplSpineAttach_eq (tag : ℕ) :
    tmplSpineAttach tag =
      if tag == 0 then [(0, 0), (2, 5), (4, 11)]
      else if tag == 1 then [(0, 0), (2, 3), (4, 7)]
      else if tag == 2 then [(0, 0), (2, 5), (4, 12)]
      else if tag == 3 then [(0, 0), (2, 7), (4, 17)]
      else [(0, 0), (3, 4), (4, 8)] := rfl

/-- Internal edges `(r₁, r₂)` (with `r₁ < r₂ < 18`) of template `tag`. -/
@[expose] def tmplIntEdges (tag : ℕ) : List (ℕ × ℕ) :=
  if tag == 0 then
    [(0, 1), (1, 2), (2, 3), (3, 4),
     (5, 6), (6, 7), (7, 8), (8, 9), (9, 10),
     (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17)]
  else if tag == 1 then
    [(0, 1), (1, 2),
     (3, 4), (4, 5), (5, 6),
     (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17)]
  else if tag == 2 then
    [(0, 1), (1, 2), (2, 3), (3, 4),
     (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11),
     (12, 13), (13, 14), (14, 15), (15, 16), (16, 17)]
  else if tag == 3 then
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6),
     (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16)]
  else
    [(0, 1), (1, 2), (2, 3),
     (4, 5), (5, 6), (6, 7),
     (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17)]

/-- Internal edges for template `0`. -/
@[simp] theorem tmplIntEdges_zero : tmplIntEdges 0 =
    [(0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10),
     (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17)] := rfl
/-- Internal edges for template `1`. -/
@[simp] theorem tmplIntEdges_one : tmplIntEdges 1 =
    [(0, 1), (1, 2), (3, 4), (4, 5), (5, 6), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12),
     (12, 13), (13, 14), (14, 15), (15, 16), (16, 17)] := rfl
/-- Internal edges for template `2`. -/
@[simp] theorem tmplIntEdges_two : tmplIntEdges 2 =
    [(0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11),
     (12, 13), (13, 14), (14, 15), (15, 16), (16, 17)] := rfl
/-- Internal edges for template `3`. -/
@[simp] theorem tmplIntEdges_three : tmplIntEdges 3 =
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (7, 8), (8, 9), (9, 10), (10, 11),
     (11, 12), (12, 13), (13, 14), (14, 15), (15, 16)] := rfl
/-- Internal edges for template `≥ 4`. -/
theorem tmplIntEdges_ge_four {tag : ℕ} (h : 4 ≤ tag) : tmplIntEdges tag =
    [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6), (6, 7), (8, 9), (9, 10), (10, 11), (11, 12),
     (12, 13), (13, 14), (14, 15), (15, 16), (16, 17)] := by
  unfold tmplIntEdges
  have h0 : (tag == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h1 : (tag == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h2 : (tag == 2) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h3 : (tag == 3) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

/-- Expansion operations of a single gadget `spec` placed at vertex offset `B`. -/
@[expose] def gadgetOps (B : ℕ) (spec : GadgetSpec) : List ((ℕ × ℕ) × (Bool × ℕ)) :=
  let tag := spec.1.1
  let a := spec.1.2.1
  let b := spec.1.2.2
  let c := spec.2.1
  let d := spec.2.2
  if tag == 0 then
    [((B + 0, B + 1), (true, c)), ((B + 5, B + 6), (true, a)), ((B + 7, B + 8), (true, b))]
  else if tag == 1 then
    [((B + 0, B + 1), (true, a)), ((B + 3, B + 4), (true, b))]
  else if tag == 2 then
    [((B + 0, B + 1), (true, a)), ((B + 2, B + 3), (true, b)), ((B + 5, B + 6), (true, c))]
  else if tag == 3 then
    [((B + 0, B + 1), (true, a)), ((B + 2, B + 3), (true, b)),
     ((B + 4, B + 5), (true, c)), ((B + 7, B + 8), (true, d))]
  else
    [((B + 2, B + 3), (true, b)), ((B + 4, B + 5), (true, a))]

/-- Explicit case formula for `gadgetOps`. -/
theorem gadgetOps_eq (B : ℕ) (spec : GadgetSpec) :
    gadgetOps B spec =
      if spec.1.1 == 0 then
        [((B + 0, B + 1), (true, spec.2.1)), ((B + 5, B + 6), (true, spec.1.2.1)),
         ((B + 7, B + 8), (true, spec.1.2.2))]
      else if spec.1.1 == 1 then
        [((B + 0, B + 1), (true, spec.1.2.1)), ((B + 3, B + 4), (true, spec.1.2.2))]
      else if spec.1.1 == 2 then
        [((B + 0, B + 1), (true, spec.1.2.1)), ((B + 2, B + 3), (true, spec.1.2.2)),
         ((B + 5, B + 6), (true, spec.2.1))]
      else if spec.1.1 == 3 then
        [((B + 0, B + 1), (true, spec.1.2.1)), ((B + 2, B + 3), (true, spec.1.2.2)),
         ((B + 4, B + 5), (true, spec.2.1)), ((B + 7, B + 8), (true, spec.2.2))]
      else
        [((B + 2, B + 3), (true, spec.1.2.2)), ((B + 4, B + 5), (true, spec.1.2.1))] := rfl

/-- Compile a list of `GadgetSpec`s with `K` couplings into a single tree-shaped `GridInstance`. -/
@[expose] def buildGridInstance (K : ℕ) (specs : List GadgetSpec) : GridInstance :=
  let G := specs.length
  let S := 6 * G
  let spinePos := (List.range S).map fun (y : ℕ) => ((0 : ℤ), (y : ℤ))
  let gadPos := specs.zipIdx.flatMap fun sg =>
    (tmplRelCoords sg.1.1.1).map fun p => (p.1, p.2 + ((6 * sg.2 : ℕ) : ℤ))
  let spineEdges := (List.range (S - 1)).map fun y => (y, y + 1)
  let gadEdges := specs.zipIdx.flatMap fun sg =>
    let y0 := 6 * sg.2
    let B := S + 18 * sg.2
    ((tmplSpineAttach sg.1.1.1).map fun p => (y0 + p.1, B + p.2)) ++
      ((tmplIntEdges sg.1.1.1).map fun p => (B + p.1, B + p.2))
  let ops := specs.zipIdx.flatMap fun sg => gadgetOps (S + 18 * sg.2) sg.1
  { positions := spinePos ++ gadPos
    edges := spineEdges ++ gadEdges
    numCouplings := K
    ops := ops }

/-- `positions` field of `buildGridInstance`. -/
theorem buildGridInstance_positions (K : ℕ) (specs : List GadgetSpec) :
    (buildGridInstance K specs).positions =
      ((List.range (6 * specs.length)).map fun (y : ℕ) => ((0 : ℤ), (y : ℤ))) ++
      specs.zipIdx.flatMap fun sg =>
        (tmplRelCoords sg.1.1.1).map fun p => (p.1, p.2 + ((6 * sg.2 : ℕ) : ℤ)) := rfl
/-- `edges` field of `buildGridInstance`. -/
theorem buildGridInstance_edges (K : ℕ) (specs : List GadgetSpec) :
    (buildGridInstance K specs).edges =
      ((List.range (6 * specs.length - 1)).map fun y => (y, y + 1)) ++
      specs.zipIdx.flatMap fun sg =>
        ((tmplSpineAttach sg.1.1.1).map fun p =>
          (6 * sg.2 + p.1, 6 * specs.length + 18 * sg.2 + p.2)) ++
        ((tmplIntEdges sg.1.1.1).map fun p =>
          (6 * specs.length + 18 * sg.2 + p.1, 6 * specs.length + 18 * sg.2 + p.2)) := rfl
/-- `numCouplings` field of `buildGridInstance`. -/
@[simp] theorem buildGridInstance_numCouplings (K : ℕ) (specs : List GadgetSpec) :
    (buildGridInstance K specs).numCouplings = K := rfl
/-- `ops` field of `buildGridInstance`. -/
theorem buildGridInstance_ops (K : ℕ) (specs : List GadgetSpec) :
    (buildGridInstance K specs).ops =
      specs.zipIdx.flatMap fun sg => gadgetOps (6 * specs.length + 18 * sg.2) sg.1 := rfl

/-- Many-one reduction from `ThreeSATThree` to `GridInstance` (`strictOrder = false` for Theorem 7,
`strictOrder = true` for Theorem 9). -/
@[expose] def reduceFormula (strictOrder : Bool) (φ : CNF ℕ) : GridInstance :=
  if !(threeSATThreeSyntaxCheck φ) || φ.any List.isEmpty then noInst
  else if φ.isEmpty then yesInst
  else
    let ψ := φ.compact
    let N := φ.vars.length
    let m := ψ.length
    buildGridInstance (N + N + N + N + m + 2) (buildGadgetSpecs strictOrder N ψ)

/-- Conditional formula for `reduceFormula`. -/
theorem reduceFormula_eq (strictOrder : Bool) (φ : CNF ℕ) :
    reduceFormula strictOrder φ =
      if !(threeSATThreeSyntaxCheck φ) || φ.any List.isEmpty then noInst
      else if φ.isEmpty then yesInst
      else
        buildGridInstance (φ.vars.length + φ.vars.length + φ.vars.length + φ.vars.length +
          φ.compact.length + 2) (buildGadgetSpecs strictOrder φ.vars.length φ.compact) := rfl

/-! ### Polynomial-time computability of `reduceFormula` -/

private theorem computableInPolyTime_threeSATThreeSyntaxCheck :
    ComputableInPolyTime threeSATThreeSyntaxCheck encCNF encBool := by
  unfold threeSATThreeSyntaxCheck
  have hid := ComputableInPolyTime.id' (encIn := encCNF)
  have hw : ComputableInPolyTime (fun φ : CNF ℕ => φ.all fun c => decide (c.length ≤ 3))
      encCNF encBool := by
    let encQ := encPair encBool (encClause encNat)
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hlen := Clause.computableInPolyTime_length (ComputableInPolyTime.snd' hq)
    have hle := ComputableInPolyTime.unary_le' hlen
      (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 3)
    exact ComputableInPolyTime.allWith hle
      (ComputableInPolyTime.const (encIn := encCNF) (encOut := encBool) false) hid
  have ho : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.vars.all fun v => decide (φ.vars.count v ≤ 3)) encCNF encBool := by
    have hvars := CNF.computableInPolyTime_vars encNat
    let encQ := encPair (encList encNat) encNat
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hcnt := ComputableInPolyTime.countWithInput
      (list := fun q : List ℕ × ℕ => q.1) (value := fun q => q.2)
      (ComputableInPolyTime.fst' hq) (ComputableInPolyTime.snd' hq)
    have hle := ComputableInPolyTime.unary_le' hcnt
      (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 3)
    exact ComputableInPolyTime.allWith hle hvars hvars
  exact ComputableInPolyTime.bool_and' hw ho

private theorem computableInPolyTime_barCoup :
    ComputableInPolyTime barCoup (encPair encNat encBool) encNat := by
  unfold barCoup
  have hid := ComputableInPolyTime.id' (encIn := encPair encNat encBool)
  have hv := ComputableInPolyTime.fst' hid
  have hb := ComputableInPolyTime.snd' hid
  have h2 := ComputableInPolyTime.binary_add' hv hv
  have h2p1 := ComputableInPolyTime.binary_add' h2
    (ComputableInPolyTime.const (encIn := encPair encNat encBool) (encOut := encNat) 1)
  exact ComputableInPolyTime.ite' hb h2p1 h2

private theorem computableInPolyTime_buildGadgetSpecs (strictOrder : Bool) :
    ComputableInPolyTime (fun p : ℕ × CNF ℕ => buildGadgetSpecs strictOrder p.1 p.2)
      (encPair encUnary encCNF) (encList encSpec) := by
  unfold buildGadgetSpecs
  let encP := encPair encUnary encCNF
  have hp := ComputableInPolyTime.id' (encIn := encP)
  have hNu := ComputableInPolyTime.fst' hp
  have hψ := ComputableInPolyTime.snd' hp
  have hNb := ComputableInPolyTime.unary_to_binary.comp hNu
  have hmu := CNF.computableInPolyTime_length hψ
  have hmb := ComputableInPolyTime.unary_to_binary.comp hmu
  have hrangeN := ComputableInPolyTime.unary_range' hNu
  have hv1 : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ =>
        (List.range p.1).map fun i => ((0, (i + i, i + i + 1)), (p.1 + p.1 + i, 0)))
      encP (encList encSpec) := by
    let encQ := encPair encNat encUnary
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hN := ComputableInPolyTime.fst' hq
    have hi := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd' hq)
    have h0u := ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 0
    have h0b := ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) 0
    have h1b := ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) 1
    have hii := ComputableInPolyTime.binary_add' hi hi
    have hbody := polyPair
      (polyPair h0u (polyPair hii (ComputableInPolyTime.binary_add' hii h1b)))
      (polyPair (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hN hN) hi) h0b)
    exact ComputableInPolyTime.mapWith hbody hNb hrangeN
  have hv2 : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ =>
        (List.range p.1).map fun i =>
          ((2, (i + i, i + i + 1)), (p.1 + p.1 + p.1 + 2 + p.2.length + i, 0)))
      encP (encList encSpec) := by
    let encQ := encPair (encPair encNat encNat) encUnary
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hN := ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hq)
    have hm := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hq)
    have hi := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd' hq)
    have h2u := ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 2
    have h0b := ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) 0
    have h1b := ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) 1
    have h2b := ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) 2
    have hii := ComputableInPolyTime.binary_add' hi hi
    have h3N := ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hN hN) hN
    have hz := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' h3N h2b) hm) hi
    have hbody := polyPair
      (polyPair h2u (polyPair hii (ComputableInPolyTime.binary_add' hii h1b)))
      (polyPair hz h0b)
    exact ComputableInPolyTime.mapWith hbody (polyPair hNb hmb) hrangeN
  have hclauses : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ =>
        p.2.zipIdx.map fun ch =>
          let c := ch.1
          let uh := p.1 + p.1 + p.1 + 2 + ch.2
          if c.length == 1 then
            ((1, (barCoup (c.getD 0 (0, true)), uh)), (0, 0))
          else if c.length == 2 then
            ((2, (barCoup (c.getD 0 (0, true)), barCoup (c.getD 1 (0, true)))), (uh, 0))
          else
            ((3, (barCoup (c.getD 0 (0, true)), barCoup (c.getD 1 (0, true)))),
              (barCoup (c.getD 2 (0, true)), uh)))
      encP (encList encSpec) := by
    let encQ := encPair encNat (encPair (encClause encNat) encUnary)
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hN := ComputableInPolyTime.fst' hq
    have hc := ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hq)
    have hh := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hq))
    have h0b := ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) 0
    have h2b := ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) 2
    have h3N := ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hN hN) hN
    have huh := ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' h3N h2b) hh
    have hlen := Clause.computableInPolyTime_length hc
    have hl0 := computableInPolyTime_barCoup.comp
      (ComputableInPolyTime.listGetDWithInput (list := fun q : ℕ × (Clause ℕ × ℕ) => q.2.1)
        (index := fun _ => 0) hc
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 0) ((0 : ℕ), true))
    have hl1 := computableInPolyTime_barCoup.comp
      (ComputableInPolyTime.listGetDWithInput (list := fun q : ℕ × (Clause ℕ × ℕ) => q.2.1)
        (index := fun _ => 1) hc
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 1) ((0 : ℕ), true))
    have hl2 := computableInPolyTime_barCoup.comp
      (ComputableInPolyTime.listGetDWithInput (list := fun q : ℕ × (Clause ℕ × ℕ) => q.2.1)
        (index := fun _ => 2) hc
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 2) ((0 : ℕ), true))
    have hb1 := polyPair
      (polyPair (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 1)
        (polyPair hl0 huh))
      (polyPair h0b h0b)
    have hb2 := polyPair
      (polyPair (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 2)
        (polyPair hl0 hl1))
      (polyPair huh h0b)
    have hb3 := polyPair
      (polyPair (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 3)
        (polyPair hl0 hl1))
      (polyPair hl2 huh)
    have hbody := ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq hlen
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 1))
      hb1
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_beq hlen
          (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 2))
        hb2 hb3)
    exact ComputableInPolyTime.mapWith hbody hNb
      ((ComputableInPolyTime.zipIdx (encClause encNat)).comp hψ)
  have hchain : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ =>
        (List.range (p.1 + p.1 + p.2.length + 1)).map fun j =>
          let cj := p.1 + p.1 + j
          let cj1 := p.1 + p.1 + j + 1
          if strictOrder then ((4, (cj, cj1)), (0, 0)) else ((1, (cj1, cj)), (0, 0)))
      encP (encList encSpec) := by
    let encQ := encPair encNat encUnary
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hN := ComputableInPolyTime.fst' hq
    have hj := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd' hq)
    have h0b := ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) 0
    have h1b := ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) 1
    have hcj := ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hN hN) hj
    have hcj1 := ComputableInPolyTime.binary_add' hcj h1b
    have hbody : ComputableInPolyTime
        (fun q : ℕ × ℕ =>
          let cj := q.1 + q.1 + q.2
          let cj1 := q.1 + q.1 + q.2 + 1
          if strictOrder then ((4, (cj, cj1)), (0, 0)) else ((1, (cj1, cj)), (0, 0)))
        encQ encSpec := by
      cases strictOrder
      · exact polyPair
          (polyPair (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 1)
            (polyPair hcj1 hcj))
          (polyPair h0b h0b)
      · exact polyPair
          (polyPair (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 4)
            (polyPair hcj hcj1))
          (polyPair h0b h0b)
    have hclen := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hNu hNu) hmu)
      (ComputableInPolyTime.const (encIn := encP) (encOut := encUnary) 1)
    exact ComputableInPolyTime.mapWith hbody hNb (ComputableInPolyTime.unary_range' hclen)
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hv1 hv2) hclauses) hchain

private theorem computableInPolyTime_tagTable {α : Type} {encOut : α ↪ List Bool}
    (v0 v1 v2 v3 v4 : α) :
    ComputableInPolyTime (fun tag : ℕ =>
      if tag == 0 then v0 else if tag == 1 then v1 else if tag == 2 then v2
      else if tag == 3 then v3 else v4) encUnary encOut := by
  have ht := ComputableInPolyTime.id' (encIn := encUnary)
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const (encIn := encUnary) 0))
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encOut) v0)
    (ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const (encIn := encUnary) 1))
      (ComputableInPolyTime.const (encIn := encUnary) (encOut := encOut) v1)
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const (encIn := encUnary) 2))
        (ComputableInPolyTime.const (encIn := encUnary) (encOut := encOut) v2)
        (ComputableInPolyTime.ite'
          (ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const (encIn := encUnary) 3))
          (ComputableInPolyTime.const (encIn := encUnary) (encOut := encOut) v3)
          (ComputableInPolyTime.const (encIn := encUnary) (encOut := encOut) v4))))

private theorem computableInPolyTime_tmplRelCoords :
    ComputableInPolyTime tmplRelCoords encUnary (encList (encPair encIntBin encIntBin)) :=
  computableInPolyTime_tagTable _ _ _ _ _

private theorem computableInPolyTime_tmplSpineAttach :
    ComputableInPolyTime tmplSpineAttach encUnary (encList (encPair encNat encNat)) :=
  computableInPolyTime_tagTable _ _ _ _ _

private theorem computableInPolyTime_tmplIntEdges :
    ComputableInPolyTime tmplIntEdges encUnary (encList (encPair encNat encNat)) :=
  computableInPolyTime_tagTable _ _ _ _ _

private theorem computableInPolyTime_gadgetOps :
    ComputableInPolyTime (fun p : ℕ × GadgetSpec => gadgetOps p.1 p.2)
      (encPair encNat encSpec)
      (encList (encPair (encPair encNat encNat) (encPair encBool encNat))) := by
  unfold gadgetOps
  let encP := encPair encNat encSpec
  let encOp := encPair (encPair encNat encNat) (encPair encBool encNat)
  let encOut := encList encOp
  have hp := ComputableInPolyTime.id' (encIn := encP)
  have hB := ComputableInPolyTime.fst' hp
  have hsp := ComputableInPolyTime.snd' hp
  have htag := ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hsp)
  have ha := ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hsp))
  have hb := ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hsp))
  have hc := ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hsp)
  have hd := ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hsp)
  have htrue := ComputableInPolyTime.const (encIn := encP) (encOut := encBool) true
  have hnil := ComputableInPolyTime.const (encIn := encP) (encOut := encOut) ([] : List _)
  let mkOp (r₁ r₂ : ℕ) {f : ℕ × GadgetSpec → ℕ} (hcp : ComputableInPolyTime f encP encNat) :
      ComputableInPolyTime (fun x => ((x.1 + r₁, x.1 + r₂), (true, f x))) encP encOp :=
    polyPair
      (polyPair
        (ComputableInPolyTime.binary_add' hB (ComputableInPolyTime.const (encIn := encP) r₁))
        (ComputableInPolyTime.binary_add' hB (ComputableInPolyTime.const (encIn := encP) r₂)))
      (polyPair htrue hcp)
  have h0 := ComputableInPolyTime.cons' (mkOp 0 1 hc)
    (ComputableInPolyTime.cons' (mkOp 5 6 ha) (ComputableInPolyTime.cons' (mkOp 7 8 hb) hnil))
  have h1 := ComputableInPolyTime.cons' (mkOp 0 1 ha)
    (ComputableInPolyTime.cons' (mkOp 3 4 hb) hnil)
  have h2 := ComputableInPolyTime.cons' (mkOp 0 1 ha)
    (ComputableInPolyTime.cons' (mkOp 2 3 hb) (ComputableInPolyTime.cons' (mkOp 5 6 hc) hnil))
  have h3 := ComputableInPolyTime.cons' (mkOp 0 1 ha)
    (ComputableInPolyTime.cons' (mkOp 2 3 hb)
      (ComputableInPolyTime.cons' (mkOp 4 5 hc) (ComputableInPolyTime.cons' (mkOp 7 8 hd) hnil)))
  have h4 := ComputableInPolyTime.cons' (mkOp 2 3 hb)
    (ComputableInPolyTime.cons' (mkOp 4 5 ha) hnil)
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const (encIn := encP) 0)) h0
    (ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const (encIn := encP) 1)) h1
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const (encIn := encP) 2)) h2
        (ComputableInPolyTime.ite'
          (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const (encIn := encP) 3)) h3
          h4)))

private theorem computableInPolyTime_buildGridInstance :
    ComputableInPolyTime (fun p : ℕ × List GadgetSpec => buildGridInstance p.1 p.2)
      (encPair encNat (encList encSpec)) encGridInstance := by
  unfold buildGridInstance
  let encP := encPair encNat (encList encSpec)
  let encPt := encPair encIntBin encIntBin
  let encEdge := encPair encNat encNat
  let encOp := encPair (encPair encNat encNat) (encPair encBool encNat)
  have hp := ComputableInPolyTime.id' (encIn := encP)
  have hK := ComputableInPolyTime.fst' hp
  have hspecs := ComputableInPolyTime.snd' hp
  have hGu := (ComputableInPolyTime.length_list encSpec).comp hspecs
  have hSu := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.const (encIn := encP) (encOut := encUnary) 6) hGu
  have hSb := ComputableInPolyTime.unary_to_binary.comp hSu
  have hzip := (ComputableInPolyTime.zipIdx encSpec).comp hspecs
  have hspinePos : ComputableInPolyTime
      (fun p : ℕ × List GadgetSpec =>
        (List.range (6 * p.2.length)).map fun (y : ℕ) => ((0 : ℤ), (y : ℤ)))
      encP (encList encPt) := by
    let encQ := encPair encBool encUnary
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hbody := polyPair
      (ComputableInPolyTime.const (encIn := encQ) (encOut := encIntBin) (0 : ℤ))
      (ComputableInPolyTime.intBin_natCast_unary.comp (ComputableInPolyTime.snd' hq))
    exact ComputableInPolyTime.mapWith hbody
      (ComputableInPolyTime.const (encIn := encP) (encOut := encBool) false)
      (ComputableInPolyTime.unary_range' hSu)
  have hgadPos : ComputableInPolyTime
      (fun p : ℕ × List GadgetSpec =>
        p.2.zipIdx.flatMap fun sg =>
          (tmplRelCoords sg.1.1.1).map fun q => (q.1, q.2 + ((6 * sg.2 : ℕ) : ℤ)))
      encP (encList encPt) := by
    let encQ := encPair encBool (encPair encSpec encUnary)
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hsg := ComputableInPolyTime.snd' hq
    have htag := ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hsg))
    have h6g := ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 6)
      (ComputableInPolyTime.snd' hsg)
    have h6gz := ComputableInPolyTime.intBin_natCast_unary.comp h6g
    have hcoords := computableInPolyTime_tmplRelCoords.comp htag
    let encR := encPair encIntBin encPt
    have hr := ComputableInPolyTime.id' (encIn := encR)
    have hshift := polyPair
      (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hr))
      (ComputableInPolyTime.intBin_add'
        (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hr))
        (ComputableInPolyTime.fst' hr))
    have hbody := ComputableInPolyTime.mapWith hshift h6gz hcoords
    exact ComputableInPolyTime.flatMapWith hbody
      (ComputableInPolyTime.const (encIn := encP) (encOut := encBool) false) hzip
  have hspineEdges : ComputableInPolyTime
      (fun p : ℕ × List GadgetSpec =>
        (List.range (6 * p.2.length - 1)).map fun y => (y, y + 1))
      encP (encList encEdge) := by
    let encQ := encPair encBool encUnary
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hy := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd' hq)
    have hbody := polyPair hy
      (ComputableInPolyTime.binary_add' hy
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) 1))
    have hSm1 := ComputableInPolyTime.unary_sub' hSu
      (ComputableInPolyTime.const (encIn := encP) (encOut := encUnary) 1)
    exact ComputableInPolyTime.mapWith hbody
      (ComputableInPolyTime.const (encIn := encP) (encOut := encBool) false)
      (ComputableInPolyTime.unary_range' hSm1)
  have hgadEdges : ComputableInPolyTime
      (fun p : ℕ × List GadgetSpec =>
        p.2.zipIdx.flatMap fun sg =>
          let y0 := 6 * sg.2
          let B := 6 * p.2.length + 18 * sg.2
          ((tmplSpineAttach sg.1.1.1).map fun q => (y0 + q.1, B + q.2)) ++
            ((tmplIntEdges sg.1.1.1).map fun q => (B + q.1, B + q.2)))
      encP (encList encEdge) := by
    let encQ := encPair encNat (encPair encSpec encUnary)
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hS := ComputableInPolyTime.fst' hq
    have hsg := ComputableInPolyTime.snd' hq
    have htag := ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hsg))
    have hg := ComputableInPolyTime.snd' hsg
    have hy0 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 6) hg)
    have h18g := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 18) hg)
    have hB := ComputableInPolyTime.binary_add' hS h18g
    let encR1 := encPair (encPair encNat encNat) encEdge
    have hr1 := ComputableInPolyTime.id' (encIn := encR1)
    have hmap1 := polyPair
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hr1))
        (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hr1)))
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hr1))
        (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hr1)))
    have haEdges := ComputableInPolyTime.mapWith hmap1 (polyPair hy0 hB)
      (computableInPolyTime_tmplSpineAttach.comp htag)
    let encR2 := encPair encNat encEdge
    have hr2 := ComputableInPolyTime.id' (encIn := encR2)
    have hmap2 := polyPair
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.fst' hr2)
        (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hr2)))
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.fst' hr2)
        (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hr2)))
    have hiEdges := ComputableInPolyTime.mapWith hmap2 hB
      (computableInPolyTime_tmplIntEdges.comp htag)
    exact ComputableInPolyTime.flatMapWith
      (ComputableInPolyTime.listAppend' haEdges hiEdges) hSb hzip
  have hops : ComputableInPolyTime
      (fun p : ℕ × List GadgetSpec =>
        p.2.zipIdx.flatMap fun sg => gadgetOps (6 * p.2.length + 18 * sg.2) sg.1)
      encP (encList encOp) := by
    let encQ := encPair encNat (encPair encSpec encUnary)
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hS := ComputableInPolyTime.fst' hq
    have hsg := ComputableInPolyTime.snd' hq
    have hsp := ComputableInPolyTime.fst' hsg
    have h18g := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 18)
        (ComputableInPolyTime.snd' hsg))
    have hB := ComputableInPolyTime.binary_add' hS h18g
    have hbody := computableInPolyTime_gadgetOps.comp (polyPair hB hsp)
    exact ComputableInPolyTime.flatMapWith hbody hSb hzip
  exact encGridInstance_mk_polyTime
    (ComputableInPolyTime.listAppend' hspinePos hgadPos)
    (ComputableInPolyTime.listAppend' hspineEdges hgadEdges)
    hK hops

/-- `reduceFormula strictOrder` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_reduceFormula (strictOrder : Bool) :
    ComputableInPolyTime (reduceFormula strictOrder) encCNF encGridInstance := by
  unfold reduceFormula
  have hid := ComputableInPolyTime.id' (encIn := encCNF)
  have hsyn := computableInPolyTime_threeSATThreeSyntaxCheck
  have hanyEmpty : ComputableInPolyTime (fun φ : CNF ℕ => φ.any List.isEmpty) encCNF encBool := by
    let encQ := encPair encBool (encClause encNat)
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hlen := Clause.computableInPolyTime_length (ComputableInPolyTime.snd' hq)
    have htest : ComputableInPolyTime (fun q : Bool × Clause ℕ => q.2.isEmpty) encQ encBool := by
      have h0 := ComputableInPolyTime.unary_beq hlen
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 0)
      convert h0 using 1
      funext q
      cases q.2 <;> rfl
    exact ComputableInPolyTime.anyWithInput (list := id) (test := fun _ c => c.isEmpty) hid
      (htest.comp (polyPair
        (ComputableInPolyTime.const (encIn := encPair encCNF (encClause encNat))
          (encOut := encBool) false)
        (ComputableInPolyTime.snd' (ComputableInPolyTime.id'
          (encIn := encPair encCNF (encClause encNat))))))
  have hisEmpty : ComputableInPolyTime (fun φ : CNF ℕ => φ.isEmpty) encCNF encBool := by
    have h0 := ComputableInPolyTime.unary_beq (CNF.computableInPolyTime_length hid)
      (ComputableInPolyTime.const (encIn := encCNF) (encOut := encUnary) 0)
    convert h0 using 1
    funext φ
    cases φ <;> rfl
  have hψ : ComputableInPolyTime (CNF.compact (V := ℕ)) encCNF encCNF := by
    have hrel := (CNF.computableInPolyTime_relabel ComputableInPolyTime.unary_to_binary).comp
      (CNF.isPolyTime_compact encNat)
    have heq : ((CNF.relabel fun n : ℕ => n) ∘ CNF.compact) = (CNF.compact (V := ℕ)) := by
      funext φ
      simp only [Function.comp_apply, CNF.relabel]
      have hcl : ∀ c : Clause ℕ, Clause.relabel (fun n : ℕ => n) c = c := fun c => by
        induction c with
        | nil => rfl
        | cons l tl ih =>
          change (l.1, l.2) :: Clause.relabel (fun n : ℕ => n) tl = l :: tl
          rw [ih]
      have hmap : ∀ (L : CNF ℕ), L.map (Clause.relabel fun n : ℕ => n) = L := fun L => by
        induction L with
        | nil => rfl
        | cons c tl ih => simp [hcl, ih]
      exact hmap φ.compact
    rw [heq] at hrel
    exact hrel
  have hNu := CNF.computableInPolyTime_vars_length hid
  have hNb := ComputableInPolyTime.unary_to_binary.comp hNu
  have hmb := ComputableInPolyTime.unary_to_binary.comp (CNF.computableInPolyTime_length hψ)
  have hK := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_add' hNb hNb) hNb) hNb) hmb)
    (ComputableInPolyTime.const (encIn := encCNF) (encOut := encNat) 2)
  have hspecs := (computableInPolyTime_buildGadgetSpecs strictOrder).comp (polyPair hNu hψ)
  have hbuild := computableInPolyTime_buildGridInstance.comp (polyPair hK hspecs)
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hsyn) hanyEmpty)
    (ComputableInPolyTime.const (encIn := encCNF) (encOut := encGridInstance) noInst)
    (ComputableInPolyTime.ite' hisEmpty
      (ComputableInPolyTime.const (encIn := encCNF) (encOut := encGridInstance) yesInst)
      hbuild)

end

end Papers.arxiv_2305_01015

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Carrasco, Héctor Ferrada, Cristóbal
   A. Navarro, Nancy Hitschfeld, "An Evaluation of GPU Filters for Accelerating the 2D Convex
   Hull", arXiv:2303.10581, https://arxiv.org/abs/2303.10581. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_10581/README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Depth
public import Cslib.Computability.Circuit.Signature
public import Papers.arxiv_2303_10581.Defs

import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Formula
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.Data.List.BalancedFold
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Parallel Circuit Depth and Work Complexity (`arXiv:2303.10581`, Sections 3.1, 3.4, 4.1.1)

Formal parallel complexity analysis of the three filtering subphases of Carrasco, Ferrada,
Navarro, and Hitschfeld (*"An Evaluation of GPU Filters for Accelerating the 2D Convex Hull"*,
`arXiv:2303.10581`, Sections 3.1, 3.2, and 3.4, `main.tex:242, 265, 271–273, 306`) using canonical
bounded-fan-in algebraic circuits (`Cslib.Circuits.Circuit`, `Cslib.Circuits.Formula`, and
`List.balancedFold`):

1. **Stage 1 (`findingPolygonCircuit`)**: balanced parallel min/max reductions compute the four
   axis-extreme points, four bounding-box corners, and four Manhattan-closest corner points in
   parallel depth `≤ 2 * Nat.clog 2 n + 1` (`O(log n)`) and total work `8 * (n - 1) + 4` (`O(n)`),
   with fan-in at most `3`, satisfying `IsManhattanOctagon`.
2. **Stage 2a (`buildingFilterCircuit`)**: constant-depth parallel point-in-octagon classification
   computes `buildingFilter pts oct` in parallel depth `≤ 6` (`O(1)`) and total work `32 * n`
   (`O(n)`), with fan-in at most `3`.
3. **Stage 2b (`blellochScanCircuit`)**: work-efficient Blelloch / Ladner–Fischer parallel
   exclusive prefix-sum circuit computes `fun x j ↦ TauCeti.prefixSum j.val x` (both every
   `exclusiveScan` scatter address and `selectedCount`) for every `n : ℕ` in parallel depth
   `≤ 2 * Nat.log 2 n + 1` (`O(log n)`) and total work `≤ 2 * n` (`n ≥ 1`, `O(n)`), with fan-in
   at most `2`.
4. **Combined Section 3.4 bound (`filtering_parallel_complexity`)**: summing the parallel depths
   and sizes of all three phases yields `O(log n)` total parallel depth and `O(n)` total work
   (linear sequential cost).

## References

* R. Carrasco, H. Ferrada, C. A. Navarro, N. Hitschfeld, *"An Evaluation of GPU Filters for
  Accelerating the 2D Convex Hull"*, `arXiv:2303.10581`, 2023.
* G. E. Blelloch, *"Prefix Sums and Their Applications"*, Technical Report CMU-CS-90-190, 1990.
-/

public section

namespace Papers.arxiv_2303_10581

open Cslib.Circuits

/-! ### Reusable Parallel Circuit Composition Helpers -/

private def parId {σ : Signature} {a b : ℕ} (c : Circuit σ a b) (k : ℕ) :
    Circuit σ (a + k) (b + k) :=
  (c.comp (Circuit.wiring σ (Fin.castAdd k))).append (Circuit.wiring σ (Fin.natAdd a))

private theorem eval_parId {σ : Signature} {U : Type*} {a b k : ℕ} (c : Circuit σ a b)
    (I : Interpretation σ U) (x : Fin (a + k) → U) :
    (parId c k).eval I x = Fin.append (c.eval I (x ∘ Fin.castAdd k)) (x ∘ Fin.natAdd a) := by
  simp [parId, Circuit.eval_append, Circuit.eval_comp, Circuit.eval_wiring]

private theorem size_parId {σ : Signature} {a b k : ℕ} (c : Circuit σ a b) :
    (parId c k).size = c.size := by
  simp [parId, Circuit.size_append, Circuit.size_comp, Circuit.size_wiring]

private theorem depth_wiring_eq_zero {σ : Signature} {n m : ℕ} (select : Fin m → Fin n) :
    (Circuit.wiring σ select).depth = 0 := by
  rw [← Circuit.depthWith_one, Circuit.depthWith_wiring]

private theorem depth_parId_le {σ : Signature} {a b k : ℕ} (c : Circuit σ a b) :
    (parId c k).depth ≤ c.depth := by
  unfold parId
  have h1 : (c.comp (Circuit.wiring σ (Fin.castAdd k : Fin a → Fin (a + k)))).depth ≤ c.depth := by
    have hcomp := Circuit.depth_comp_le c (Circuit.wiring σ (Fin.castAdd k : Fin a → Fin (a + k)))
    rw [depth_wiring_eq_zero, add_zero] at hcomp
    exact hcomp
  have h2 : (Circuit.wiring σ (Fin.natAdd a : Fin k → Fin (a + k))).depth = 0 :=
    depth_wiring_eq_zero _
  have happ := Circuit.depth_append_le
    (c.comp (Circuit.wiring σ (Fin.castAdd k : Fin a → Fin (a + k))))
    (Circuit.wiring σ (Fin.natAdd a : Fin k → Fin (a + k)))
  omega

private theorem program_fanInAtMost_of_signature {σ : Signature} {n g r : ℕ}
    (hσ : ∀ op : σ.Op, σ.Arity op ≤ r) (p : Program σ n g) : p.FanInAtMost r := by
  induction p with
  | empty => trivial
  | gate p line ih => exact ⟨ih, hσ line.op⟩

private theorem fanInAtMost_of_signature {σ : Signature} {n m r : ℕ}
    (hσ : ∀ op : σ.Op, σ.Arity op ≤ r) (c : Circuit σ n m) : c.FanInAtMost r :=
  program_fanInAtMost_of_signature hσ c.program

/-! ### Stage 1: `O(log n)`-Depth, `O(n)`-Work Octagon Circuit (Section 3.1 & 3.4) -/

/-- Gate operations for Stage 1 (`findingPolygon`): four axis-extreme binary selectors, one
bounding-box corner constructor, and one ternary Manhattan-distance comparator. -/
inductive PolygonOp : Type where
  /-- Select the point with larger `x`-coordinate. -/
  | pickRight
  /-- Select the point with larger `y`-coordinate. -/
  | pickTop
  /-- Select the point with smaller `x`-coordinate. -/
  | pickLeft
  /-- Select the point with smaller `y`-coordinate. -/
  | pickDown
  /-- Form the bounding-box corner `(a 0, b 1)` from two axis-extreme points. -/
  | mkCorner
  /-- Select whichever of `a`, `b` has smaller Manhattan distance to corner `c`. -/
  | closerManhattan

/-- Algebraic signature for Stage 1 (`findingPolygon`), with constant fan-in at most `3`. -/
abbrev polygonSignature : Signature where
  Op := PolygonOp
  Arity
    | .pickRight => 2
    | .pickTop => 2
    | .pickLeft => 2
    | .pickDown => 2
    | .mkCorner => 2
    | .closerManhattan => 3

/-- Standard Euclidean-plane interpretation of `polygonSignature`. -/
noncomputable def polygonInterpretation :
    Interpretation polygonSignature (EuclideanSpace ℝ (Fin 2))
  | .pickRight, args => pickMaxBy (fun p ↦ p 0) (args 0) (args 1)
  | .pickTop, args => pickMaxBy (fun p ↦ p 1) (args 0) (args 1)
  | .pickLeft, args => pickMinBy (fun p ↦ p 0) (args 0) (args 1)
  | .pickDown, args => pickMinBy (fun p ↦ p 1) (args 0) (args 1)
  | .mkCorner, args => mkPoint (args 0 0) (args 1 1)
  | .closerManhattan, args =>
      pickMinBy (fun p ↦ manhattanDist p (args 0)) (args 1) (args 2)

private theorem polygonSignature_arity_le : ∀ op : polygonSignature.Op,
    polygonSignature.Arity op ≤ 3 := by
  intro op
  cases op <;> decide

private def balancedReduceFormula (op : polygonSignature.Op)
    (hop : polygonSignature.Arity op = 2) {n : ℕ} (hn : 0 < n) :
    Formula polygonSignature n :=
  Formula.balanced op hop (Formula.input ⟨0, hn⟩)
    ((List.finRange n).map (Formula.input : Fin n → Formula polygonSignature n))

private theorem balancedReduceFormula_depth_le (op : polygonSignature.Op)
    (hop : polygonSignature.Arity op = 2) {n : ℕ} (hn : 0 < n) :
    (balancedReduceFormula op hop hn).depth ≤ Nat.clog 2 n := by
  have h := Formula.depthWith_balanced_le (cost := 1) (op := op) (hop := hop)
    (unit := (Formula.input ⟨0, hn⟩ : Formula polygonSignature n))
    (l := (List.finRange n).map (Formula.input : Fin n → Formula polygonSignature n)) (d := 0)
    (fun F hF ↦ by
      rcases List.mem_map.mp hF with ⟨i, _, rfl⟩
      simp)
    (fun hnil ↦ by
      have hlen := congrArg List.length hnil
      simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
      omega)
  simpa [balancedReduceFormula] using h

private theorem balancedReduceFormula_size (op : polygonSignature.Op)
    (hop : polygonSignature.Arity op = 2) {n : ℕ} (hn : 0 < n) :
    (balancedReduceFormula op hop hn).size = n - 1 := by
  have hne :
      (List.finRange n).map (Formula.input : Fin n → Formula polygonSignature n) ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
    omega
  have h := Formula.size_balanced_add_one (op := op) (hop := hop)
    (Formula.input ⟨0, hn⟩) hne
  have hzero :
      (((List.finRange n).map
        (Formula.input : Fin n → Formula polygonSignature n)).map Formula.size).sum = 0 := by
    rw [List.map_map]
    have hconst : (List.finRange n).map
        (Formula.size ∘ (Formula.input : Fin n → Formula polygonSignature n)) =
        List.replicate n 0 := by
      refine List.ext_getElem (by simp) fun i _ _ ↦ by simp
    simp [hconst]
  rw [hzero, zero_add, List.length_map, List.length_finRange] at h
  change (balancedReduceFormula op hop hn).size + 1 = n at h
  omega

private theorem balancedFold_map_eq {α β γ : Type*} (op : α → α → α) (e : α)
    (g : β → γ) (f : γ → α) :
    ∀ (k : ℕ) (l : List β), l.length = k →
      (l.map g).balancedFold op e f = l.balancedFold op e (f ∘ g) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro l hl
    by_cases h0 : l = []
    · subst h0; simp [List.balancedFold_nil]
    · by_cases h1 : l.length = 1
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
        simp [List.balancedFold_singleton]
      · have h2 : 2 ≤ l.length := by
          have hpos : 0 < l.length := List.length_pos_of_ne_nil h0
          omega
        have h2m : 2 ≤ (l.map g).length := by simpa using h2
        rw [List.balancedFold_of_two_le h2m, List.balancedFold_of_two_le h2]
        simp only [List.length_map, ← List.map_take, ← List.map_drop]
        congr 1
        · exact ih (l.take (l.length / 2)).length (by simp; omega) _ rfl
        · exact ih (l.drop (l.length / 2)).length (by simp; omega) _ rfl

private theorem eval_balancedFold_extremum {n : ℕ}
    (op : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (score : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hop_mem : ∀ a b, op a b = a ∨ op a b = b)
    (hop_left : ∀ a b, score a ≤ score (op a b))
    (hop_right : ∀ a b, score b ≤ score (op a b))
    (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (init : EuclideanSpace ℝ (Fin 2))
    (l : List (Fin n)) (hl : l ≠ []) :
    l.balancedFold op init pts ∈ Set.range pts ∧
      ∀ i ∈ l, score (pts i) ≤ score (l.balancedFold op init pts) := by
  refine List.balancedFold_induction (p := fun l v ↦
      l ≠ [] → v ∈ Set.range pts ∧ ∀ i ∈ l, score (pts i) ≤ score v)
    (fun h ↦ absurd rfl h)
    (fun i _ ↦ ⟨⟨i, rfl⟩, fun j hj ↦ by rw [List.mem_singleton.mp hj]⟩)
    (fun l₁ l₂ x y h₁ h₂ ih₁ ih₂ _ ↦ ?_) l hl
  obtain ⟨hx_mem, hx_ge⟩ := ih₁ h₁
  obtain ⟨hy_mem, hy_ge⟩ := ih₂ h₂
  refine ⟨?_, ?_⟩
  · rcases hop_mem x y with h | h
    · rw [h]; exact hx_mem
    · rw [h]; exact hy_mem
  · intro i hi
    rcases List.mem_append.mp hi with hi₁ | hi₂
    · exact (hx_ge i hi₁).trans (hop_left x y)
    · exact (hy_ge i hi₂).trans (hop_right x y)

private theorem eval_balancedReduceFormula_max {n : ℕ} (hn : 0 < n)
    (op : polygonSignature.Op) (hop : polygonSignature.Arity op = 2)
    (score : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hinterp : ∀ a b, polygonInterpretation op (fun j ↦ ![a, b] (j.cast hop)) =
      pickMaxBy score a b)
    (pts : Fin n → EuclideanSpace ℝ (Fin 2)) :
    (balancedReduceFormula op hop hn).eval polygonInterpretation pts ∈ Set.range pts ∧
      ∀ p ∈ Set.range pts,
        score p ≤ score ((balancedReduceFormula op hop hn).eval polygonInterpretation pts) := by
  have hne : List.finRange n ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have heval : (balancedReduceFormula op hop hn).eval polygonInterpretation pts =
      (List.finRange n).balancedFold (pickMaxBy score) (pts ⟨0, hn⟩) pts := by
    unfold balancedReduceFormula
    rw [Formula.eval_balanced]
    have hop_eq : (fun a b ↦ polygonInterpretation op fun j ↦ ![a, b] (j.cast hop)) =
        pickMaxBy score := funext fun a ↦ funext fun b ↦ hinterp a b
    rw [hop_eq, Formula.eval_input,
      balancedFold_map_eq (pickMaxBy score) (pts ⟨0, hn⟩)
        (Formula.input : Fin n → Formula polygonSignature n)
        (·.eval polygonInterpretation pts) n (List.finRange n) (List.length_finRange)]
    rfl
  rw [heval]
  obtain ⟨hmem, hge⟩ := eval_balancedFold_extremum (pickMaxBy score) score
    (pickMaxBy_mem score) (le_score_pickMaxBy_left score) (le_score_pickMaxBy_right score)
    pts (pts ⟨0, hn⟩) (List.finRange n) hne
  exact ⟨hmem, by rintro _ ⟨i, rfl⟩; exact hge i (List.mem_finRange i)⟩

private theorem eval_balancedReduceFormula_min {n : ℕ} (hn : 0 < n)
    (op : polygonSignature.Op) (hop : polygonSignature.Arity op = 2)
    (score : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hinterp : ∀ a b, polygonInterpretation op (fun j ↦ ![a, b] (j.cast hop)) =
      pickMinBy score a b)
    (pts : Fin n → EuclideanSpace ℝ (Fin 2)) :
    (balancedReduceFormula op hop hn).eval polygonInterpretation pts ∈ Set.range pts ∧
      ∀ p ∈ Set.range pts,
        score ((balancedReduceFormula op hop hn).eval polygonInterpretation pts) ≤ score p := by
  have hne : List.finRange n ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have heval : (balancedReduceFormula op hop hn).eval polygonInterpretation pts =
      (List.finRange n).balancedFold (pickMinBy score) (pts ⟨0, hn⟩) pts := by
    unfold balancedReduceFormula
    rw [Formula.eval_balanced]
    have hop_eq : (fun a b ↦ polygonInterpretation op fun j ↦ ![a, b] (j.cast hop)) =
        pickMinBy score := funext fun a ↦ funext fun b ↦ hinterp a b
    rw [hop_eq, Formula.eval_input,
      balancedFold_map_eq (pickMinBy score) (pts ⟨0, hn⟩)
        (Formula.input : Fin n → Formula polygonSignature n)
        (·.eval polygonInterpretation pts) n (List.finRange n) (List.length_finRange)]
    rfl
  rw [heval]
  obtain ⟨hmem, hge⟩ := eval_balancedFold_extremum (pickMinBy score) (fun p ↦ -score p)
    (pickMinBy_mem score)
    (fun a b ↦ neg_le_neg (score_pickMinBy_le_left score a b))
    (fun a b ↦ neg_le_neg (score_pickMinBy_le_right score a b))
    pts (pts ⟨0, hn⟩) (List.finRange n) hne
  refine ⟨hmem, ?_⟩
  rintro _ ⟨i, rfl⟩
  linarith [hge i (List.mem_finRange i)]

/-- Stage 1a parallel circuit computing the four axis-extreme points `(right, top, left, down)`. -/
def axisExtremeCircuit (n : ℕ) (hn : 0 < n) : Circuit polygonSignature n 4 :=
  Circuit.pi ![
    (balancedReduceFormula .pickRight rfl hn).toCircuit,
    (balancedReduceFormula .pickTop rfl hn).toCircuit,
    (balancedReduceFormula .pickLeft rfl hn).toCircuit,
    (balancedReduceFormula .pickDown rfl hn).toCircuit]

/-- Stage 1a has parallel depth at most `⌈log₂ n⌉`. -/
theorem axisExtremeCircuit_depth_le (n : ℕ) (hn : 0 < n) :
    (axisExtremeCircuit n hn).depth ≤ Nat.clog 2 n := by
  unfold axisExtremeCircuit
  refine Circuit.depth_pi_le _ fun j ↦ ?_
  match j with
  | 0 =>
    exact (Formula.depth_toCircuit_le _).trans (balancedReduceFormula_depth_le .pickRight rfl hn)
  | 1 =>
    exact (Formula.depth_toCircuit_le _).trans (balancedReduceFormula_depth_le .pickTop rfl hn)
  | 2 =>
    exact (Formula.depth_toCircuit_le _).trans (balancedReduceFormula_depth_le .pickLeft rfl hn)
  | 3 =>
    exact (Formula.depth_toCircuit_le _).trans (balancedReduceFormula_depth_le .pickDown rfl hn)

/-- Stage 1a uses exact total work `4 * (n - 1)`. -/
theorem axisExtremeCircuit_size (n : ℕ) (hn : 0 < n) :
    (axisExtremeCircuit n hn).size = 4 * (n - 1) := by
  unfold axisExtremeCircuit
  rw [Circuit.size_pi, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Formula.size_toCircuit]
  rw [balancedReduceFormula_size .pickRight rfl hn, balancedReduceFormula_size .pickTop rfl hn,
    balancedReduceFormula_size .pickLeft rfl hn, balancedReduceFormula_size .pickDown rfl hn]
  omega

/-- Balanced parallel Manhattan-distance min-reduction formula over `n` points with respect to a
fixed corner passed on wire `0 : Fin (1 + n)`. -/
private def manhattanCornerFormula (n : ℕ) (hn : 0 < n) : Formula polygonSignature (1 + n) :=
  (List.finRange n).balancedFold
    (fun F G ↦ Formula.gate .closerManhattan ![Formula.input 0, F, G])
    (Formula.input (Fin.natAdd 1 ⟨0, hn⟩))
    (fun i ↦ Formula.input (Fin.natAdd 1 i))

private theorem manhattanCornerFormula_depth_le (n : ℕ) (hn : 0 < n) :
    (manhattanCornerFormula n hn).depth ≤ Nat.clog 2 n := by
  have h := List.apply_balancedFold_le (d := Formula.depth) (c := 1) (D := 0)
    (op := fun F G : Formula polygonSignature (1 + n) ↦
      Formula.gate (σ := polygonSignature) .closerManhattan ![Formula.input 0, F, G])
    (e := Formula.input (Fin.natAdd 1 ⟨0, hn⟩))
    (f := fun i : Fin n ↦ Formula.input (Fin.natAdd 1 i))
    (hop := fun F G ↦ by
      rw [Formula.depth_gate]
      have hsup : (Finset.univ.sup fun j : Fin 3 ↦
          (![Formula.input 0, F, G] j).depth) = max F.depth G.depth := by
        simp [Fin.univ_succ, Finset.sup_insert]
      change (Finset.univ.sup fun j : Fin 3 ↦ (![Formula.input 0, F, G] j).depth) + 1 ≤
        max F.depth G.depth + 1
      rw [hsup])
    (l := List.finRange n)
    (hf := fun _ _ ↦ by simp)
    (he := fun hnil ↦ by
      have := congrArg List.length hnil; simp at this; omega)
  simpa [manhattanCornerFormula] using h

private theorem manhattanCornerFormula_size (n : ℕ) (hn : 0 < n) :
    (manhattanCornerFormula n hn).size = n - 1 := by
  have hne : List.finRange n ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have h : (manhattanCornerFormula n hn).size + 1 = (List.finRange n).length := by
    refine List.balancedFold_induction (p := fun l (F : Formula polygonSignature (1 + n)) ↦
        l ≠ [] → F.size + 1 = l.length)
      (fun h ↦ absurd rfl h)
      (fun _ _ ↦ by simp)
      (fun l₁ l₂ F G h₁ h₂ ih₁ ih₂ _ ↦ ?_) (List.finRange n) hne
    have hF := ih₁ h₁
    have hG := ih₂ h₂
    have hsz : (Formula.gate (σ := polygonSignature) .closerManhattan
        ![Formula.input 0, F, G]).size = F.size + G.size + 1 := by
      rw [Formula.size_gate]
      change (∑ j : Fin 3, (![Formula.input 0, F, G] j).size) + 1 = F.size + G.size + 1
      simp [Fin.sum_univ_three]
    rw [hsz, List.length_append]
    omega
  rw [List.length_finRange] at h
  omega

private theorem eval_manhattanCornerFormula (n : ℕ) (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin 2)) (pts : Fin n → EuclideanSpace ℝ (Fin 2)) :
    let v := (manhattanCornerFormula n hn).eval polygonInterpretation
      (Fin.append (fun _ : Fin 1 ↦ c) pts)
    v ∈ Set.range pts ∧ ∀ p ∈ Set.range pts, manhattanDist v c ≤ manhattanDist p c := by
  set x : Fin (1 + n) → EuclideanSpace ℝ (Fin 2) := Fin.append (fun _ : Fin 1 ↦ c) pts
  have hne : List.finRange n ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hx0 : x 0 = c := by
    have h0 : (0 : Fin (1 + n)) = Fin.castAdd n 0 := rfl
    rw [h0]
    exact Fin.append_left (fun _ : Fin 1 ↦ c) pts 0
  have hxi : ∀ i : Fin n, x (Fin.natAdd 1 i) = pts i := fun i ↦
    Fin.append_right (fun _ : Fin 1 ↦ c) pts i
  have hhom : (manhattanCornerFormula n hn).eval polygonInterpretation x =
      (List.finRange n).balancedFold (pickMinBy fun p ↦ manhattanDist p c) (pts ⟨0, hn⟩) pts := by
    unfold manhattanCornerFormula
    have hstep := List.balancedFold_hom (·.eval polygonInterpretation x)
      (op := fun F G : Formula polygonSignature (1 + n) ↦
        Formula.gate (σ := polygonSignature) .closerManhattan ![Formula.input 0, F, G])
      (op' := pickMinBy fun p ↦ manhattanDist p c)
      (e := Formula.input (Fin.natAdd 1 ⟨0, hn⟩))
      (f := fun i : Fin n ↦ Formula.input (Fin.natAdd 1 i))
      (hg := fun F G ↦ by
        rw [Formula.eval_gate]
        change pickMinBy (fun p ↦ manhattanDist p (x 0))
          (F.eval polygonInterpretation x) (G.eval polygonInterpretation x) = _
        rw [hx0])
      (List.finRange n)
    rw [hstep]
    have hf : ((·.eval polygonInterpretation x) ∘
        fun i : Fin n ↦ (Formula.input (Fin.natAdd 1 i) : Formula polygonSignature (1 + n))) =
        pts := funext hxi
    rw [hf, Formula.eval_input, hxi]
  dsimp only
  rw [hhom]
  obtain ⟨hmem, hge⟩ := eval_balancedFold_extremum
    (pickMinBy fun p ↦ manhattanDist p c) (fun p ↦ -manhattanDist p c)
    (pickMinBy_mem (fun p ↦ manhattanDist p c))
    (fun a b ↦ neg_le_neg (score_pickMinBy_le_left (fun p ↦ manhattanDist p c) a b))
    (fun a b ↦ neg_le_neg (score_pickMinBy_le_right (fun p ↦ manhattanDist p c) a b))
    pts (pts ⟨0, hn⟩) (List.finRange n) hne
  refine ⟨hmem, ?_⟩
  rintro _ ⟨i, rfl⟩
  linarith [hge i (List.mem_finRange i)]

/-- Stage 1b: four `mkCorner` gates producing `(TR, TL, BL, BR)` from `(right, top, left, down)`
in parallel depth `1` and size `4`. -/
private def boundingCornersCircuit : Circuit polygonSignature 4 4 :=
  Circuit.pi ![
    Circuit.oneGate (σ := polygonSignature) .mkCorner ![0, 1],
    Circuit.oneGate (σ := polygonSignature) .mkCorner ![2, 1],
    Circuit.oneGate (σ := polygonSignature) .mkCorner ![2, 3],
    Circuit.oneGate (σ := polygonSignature) .mkCorner ![0, 3]]

private theorem boundingCornersCircuit_depth_le : boundingCornersCircuit.depth ≤ 1 := by
  unfold boundingCornersCircuit
  refine Circuit.depth_pi_le _ fun j ↦ ?_
  match j with
  | 0 | 1 | 2 | 3 => simp [Circuit.depth_oneGate]

private theorem boundingCornersCircuit_size : boundingCornersCircuit.size = 4 := by
  unfold boundingCornersCircuit
  rw [Circuit.size_pi, Fin.sum_univ_four]
  simp [Circuit.size_oneGate]

private def cornerSelectWire (n : ℕ) (k : Fin 4) : Fin (1 + n) → Fin (8 + n) :=
  Fin.addCases (fun _ : Fin 1 ↦ Fin.castAdd n (Fin.natAdd 4 k)) (fun i : Fin n ↦ Fin.natAdd 8 i)

/-- Stage 1c: given `(right, top, left, down, TR, TL, BL, BR, pts[0..n-1])` (`8 + n` wires),
compute the eight octagon vertices `(right, c₁, top, c₂, left, c₃, down, c₄)` in parallel. -/
private def octagonAssemblyCircuit (n : ℕ) (hn : 0 < n) : Circuit polygonSignature (8 + n) 8 :=
  let cCircuit (k : Fin 4) : Circuit polygonSignature (8 + n) 1 :=
    (manhattanCornerFormula n hn).toCircuit.comp
      (Circuit.wiring polygonSignature (cornerSelectWire n k))
  Circuit.pi ![
    Circuit.wiring polygonSignature (fun _ ↦ Fin.castAdd n 0),
    cCircuit 0,
    Circuit.wiring polygonSignature (fun _ ↦ Fin.castAdd n 1),
    cCircuit 1,
    Circuit.wiring polygonSignature (fun _ ↦ Fin.castAdd n 2),
    cCircuit 2,
    Circuit.wiring polygonSignature (fun _ ↦ Fin.castAdd n 3),
    cCircuit 3]

private theorem octagonAssemblyCircuit_depth_le (n : ℕ) (hn : 0 < n) :
    (octagonAssemblyCircuit n hn).depth ≤ Nat.clog 2 n := by
  unfold octagonAssemblyCircuit
  refine Circuit.depth_pi_le _ fun j ↦ ?_
  match j with
  | 0 | 2 | 4 | 6 => simp
  | 1 =>
    have hcomp := Circuit.depth_comp_le (manhattanCornerFormula n hn).toCircuit
      (Circuit.wiring polygonSignature (cornerSelectWire n 0))
    rw [depth_wiring_eq_zero, add_zero] at hcomp
    exact hcomp.trans ((Formula.depth_toCircuit_le _).trans (manhattanCornerFormula_depth_le n hn))
  | 3 =>
    have hcomp := Circuit.depth_comp_le (manhattanCornerFormula n hn).toCircuit
      (Circuit.wiring polygonSignature (cornerSelectWire n 1))
    rw [depth_wiring_eq_zero, add_zero] at hcomp
    exact hcomp.trans ((Formula.depth_toCircuit_le _).trans (manhattanCornerFormula_depth_le n hn))
  | 5 =>
    have hcomp := Circuit.depth_comp_le (manhattanCornerFormula n hn).toCircuit
      (Circuit.wiring polygonSignature (cornerSelectWire n 2))
    rw [depth_wiring_eq_zero, add_zero] at hcomp
    exact hcomp.trans ((Formula.depth_toCircuit_le _).trans (manhattanCornerFormula_depth_le n hn))
  | 7 =>
    have hcomp := Circuit.depth_comp_le (manhattanCornerFormula n hn).toCircuit
      (Circuit.wiring polygonSignature (cornerSelectWire n 3))
    rw [depth_wiring_eq_zero, add_zero] at hcomp
    exact hcomp.trans ((Formula.depth_toCircuit_le _).trans (manhattanCornerFormula_depth_le n hn))

private theorem octagonAssemblyCircuit_size (n : ℕ) (hn : 0 < n) :
    (octagonAssemblyCircuit n hn).size = 4 * (n - 1) := by
  unfold octagonAssemblyCircuit
  rw [Circuit.size_pi, Fin.sum_univ_eight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Circuit.size_wiring, Circuit.size_comp, Formula.size_toCircuit,
    manhattanCornerFormula_size n hn]
  omega

/-- **Complete Stage 1 Parallel Circuit (`findingPolygonCircuit`, Sections 3.1 & 3.4)**:
computes the eight vertices `(right, c₁, top, c₂, left, c₃, down, c₄)` of a valid Manhattan octagon
from `n` input points in `O(log n)` parallel depth and `O(n)` total work. -/
def findingPolygonCircuit (n : ℕ) (hn : 0 < n) : Circuit polygonSignature n 8 :=
  let stage1 := (axisExtremeCircuit n hn).append (Circuit.id polygonSignature n)
  let stage2 := parId ((Circuit.id polygonSignature 4).append boundingCornersCircuit) n
  (octagonAssemblyCircuit n hn).comp (stage2.comp stage1)

/-- **Stage 1 Circuit Parallel Depth (`main.tex:242, 272`)**: `findingPolygonCircuit` has depth at
most `2 * ⌈log₂ n⌉ + 1` (`O(log n)`). -/
theorem findingPolygonCircuit_depth_le (n : ℕ) (hn : 0 < n) :
    (findingPolygonCircuit n hn).depth ≤ 2 * Nat.clog 2 n + 1 := by
  unfold findingPolygonCircuit
  dsimp only
  have h1 : ((axisExtremeCircuit n hn).append (Circuit.id polygonSignature n)).depth ≤
      Nat.clog 2 n := by
    have ha := Circuit.depth_append_le (axisExtremeCircuit n hn) (Circuit.id polygonSignature n)
    have hid : (Circuit.id polygonSignature n).depth = 0 := depth_wiring_eq_zero _
    have hax := axisExtremeCircuit_depth_le n hn
    omega
  have h2 :
      (parId ((Circuit.id polygonSignature 4).append boundingCornersCircuit) n).depth ≤ 1 := by
    refine (depth_parId_le _).trans ?_
    have ha := Circuit.depth_append_le (Circuit.id polygonSignature 4) boundingCornersCircuit
    have hid : (Circuit.id polygonSignature 4).depth = 0 := depth_wiring_eq_zero _
    have hbc := boundingCornersCircuit_depth_le
    omega
  have h3 := octagonAssemblyCircuit_depth_le n hn
  have hc1 := Circuit.depth_comp_le (octagonAssemblyCircuit n hn)
    ((parId ((Circuit.id polygonSignature 4).append boundingCornersCircuit) n).comp
      ((axisExtremeCircuit n hn).append (Circuit.id polygonSignature n)))
  have hc2 := Circuit.depth_comp_le
    (parId ((Circuit.id polygonSignature 4).append boundingCornersCircuit) n)
    ((axisExtremeCircuit n hn).append (Circuit.id polygonSignature n))
  omega

/-- **Stage 1 Circuit Total Work (`main.tex:272`)**: `findingPolygonCircuit` has exact circuit size
`8 * (n - 1) + 4` (`O(n)`). -/
theorem findingPolygonCircuit_size (n : ℕ) (hn : 0 < n) :
    (findingPolygonCircuit n hn).size = 8 * (n - 1) + 4 := by
  unfold findingPolygonCircuit
  simp only [Circuit.size_comp, Circuit.size_append, size_parId, Circuit.size_wiring,
    axisExtremeCircuit_size n hn, boundingCornersCircuit_size, octagonAssemblyCircuit_size n hn]
  omega

/-- `findingPolygonCircuit` has constant fan-in at most `3`. -/
theorem findingPolygonCircuit_fanIn (n : ℕ) (hn : 0 < n) :
    (findingPolygonCircuit n hn).FanInAtMost 3 :=
  fanInAtMost_of_signature polygonSignature_arity_le _

/-- **Stage 1 Circuit Correctness**: for every nonempty input array `pts`, evaluating
`findingPolygonCircuit` yields a valid `IsManhattanOctagon (Set.range pts)`. -/
theorem findingPolygonCircuit_isManhattanOctagon {n : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (hn : 0 < n) :
    IsManhattanOctagon (Set.range pts)
      ⟨(findingPolygonCircuit n hn).eval polygonInterpretation pts⟩ := by
  set ext4 := (axisExtremeCircuit n hn).eval polygonInterpretation pts
  set crn4 := boundingCornersCircuit.eval polygonInterpretation ext4
  set mid : Fin (8 + n) → EuclideanSpace ℝ (Fin 2) := Fin.append (Fin.append ext4 crn4) pts
  have heval_mid : ((parId ((Circuit.id polygonSignature 4).append boundingCornersCircuit) n).comp
      ((axisExtremeCircuit n hn).append (Circuit.id polygonSignature n))).eval
      polygonInterpretation pts = mid := by
    rw [Circuit.eval_comp, Circuit.eval_append, eval_parId, Circuit.eval_append]
    simp only [Circuit.eval_wiring, Fin.append_comp_castAdd, Fin.append_comp_natAdd,
      Function.comp_id, ext4, crn4, mid]
  have hout : (findingPolygonCircuit n hn).eval polygonInterpretation pts =
      (octagonAssemblyCircuit n hn).eval polygonInterpretation mid := by
    unfold findingPolygonCircuit
    rw [Circuit.eval_comp, heval_mid]
  have hmid_ext : ∀ k : Fin 4, mid (Fin.castAdd n (Fin.castAdd 4 k)) = ext4 k := fun k ↦ by
    simp only [mid, Fin.append_left]
  have hmid_crn : ∀ k : Fin 4, mid (Fin.castAdd n (Fin.natAdd 4 k)) = crn4 k := fun k ↦ by
    simp only [mid, Fin.append_left, Fin.append_right]
  have hmid_pts : ∀ i : Fin n, mid (Fin.natAdd 8 i) = pts i := fun i ↦ by
    simp only [mid, Fin.append_right]
  have hright := eval_balancedReduceFormula_max hn .pickRight rfl (fun p ↦ p 0)
    (fun a b ↦ by rfl) pts
  have htop := eval_balancedReduceFormula_max hn .pickTop rfl (fun p ↦ p 1)
    (fun a b ↦ by rfl) pts
  have hleft := eval_balancedReduceFormula_min hn .pickLeft rfl (fun p ↦ p 0)
    (fun a b ↦ by rfl) pts
  have hdown := eval_balancedReduceFormula_min hn .pickDown rfl (fun p ↦ p 1)
    (fun a b ↦ by rfl) pts
  have hext0 :
      ext4 0 = (balancedReduceFormula .pickRight rfl hn).eval polygonInterpretation pts := by
    simp [ext4, axisExtremeCircuit, Circuit.eval_pi, Formula.eval_toCircuit]
  have hext1 :
      ext4 1 = (balancedReduceFormula .pickTop rfl hn).eval polygonInterpretation pts := by
    simp [ext4, axisExtremeCircuit, Circuit.eval_pi, Formula.eval_toCircuit]
  have hext2 :
      ext4 2 = (balancedReduceFormula .pickLeft rfl hn).eval polygonInterpretation pts := by
    simp [ext4, axisExtremeCircuit, Circuit.eval_pi, Formula.eval_toCircuit]
  have hext3 :
      ext4 3 = (balancedReduceFormula .pickDown rfl hn).eval polygonInterpretation pts := by
    simp [ext4, axisExtremeCircuit, Circuit.eval_pi, Formula.eval_toCircuit]
  have hcrn0 : crn4 0 = mkPoint (ext4 0 0) (ext4 1 1) := by
    simp [crn4, boundingCornersCircuit, Circuit.eval_pi, Circuit.eval_oneGate,
      polygonInterpretation]
  have hcrn1 : crn4 1 = mkPoint (ext4 2 0) (ext4 1 1) := by
    simp [crn4, boundingCornersCircuit, Circuit.eval_pi, Circuit.eval_oneGate,
      polygonInterpretation]
  have hcrn2 : crn4 2 = mkPoint (ext4 2 0) (ext4 3 1) := by
    simp [crn4, boundingCornersCircuit, Circuit.eval_pi, Circuit.eval_oneGate,
      polygonInterpretation]
  have hcrn3 : crn4 3 = mkPoint (ext4 0 0) (ext4 3 1) := by
    simp [crn4, boundingCornersCircuit, Circuit.eval_pi, Circuit.eval_oneGate,
      polygonInterpretation]
  have hwire : ∀ k : Fin 4,
      mid ∘ cornerSelectWire n k = Fin.append (fun _ : Fin 1 ↦ crn4 k) pts := by
    intro k
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Function.comp_apply, cornerSelectWire, Fin.addCases_left, Fin.append_left]
      exact hmid_crn k
    · intro j
      simp only [Function.comp_apply, cornerSelectWire, Fin.addCases_right, Fin.append_right]
      exact hmid_pts j
  have hv0 : (findingPolygonCircuit n hn).eval polygonInterpretation pts 0 = ext4 0 := by
    rw [hout]
    simpa [octagonAssemblyCircuit, Circuit.eval_pi, Circuit.eval_wiring] using hmid_ext 0
  have hv2 : (findingPolygonCircuit n hn).eval polygonInterpretation pts 2 = ext4 1 := by
    rw [hout]
    simpa [octagonAssemblyCircuit, Circuit.eval_pi, Circuit.eval_wiring] using hmid_ext 1
  have hv4 : (findingPolygonCircuit n hn).eval polygonInterpretation pts 4 = ext4 2 := by
    rw [hout]
    simpa [octagonAssemblyCircuit, Circuit.eval_pi, Circuit.eval_wiring] using hmid_ext 2
  have hv6 : (findingPolygonCircuit n hn).eval polygonInterpretation pts 6 = ext4 3 := by
    rw [hout]
    simpa [octagonAssemblyCircuit, Circuit.eval_pi, Circuit.eval_wiring] using hmid_ext 3
  have hc0 := eval_manhattanCornerFormula n hn (crn4 0) pts
  have hc1 := eval_manhattanCornerFormula n hn (crn4 1) pts
  have hc2 := eval_manhattanCornerFormula n hn (crn4 2) pts
  have hc3 := eval_manhattanCornerFormula n hn (crn4 3) pts
  have hv1 : (findingPolygonCircuit n hn).eval polygonInterpretation pts 1 =
      (manhattanCornerFormula n hn).eval polygonInterpretation
        (Fin.append (fun _ : Fin 1 ↦ crn4 0) pts) := by
    rw [hout]; simp [octagonAssemblyCircuit, Circuit.eval_pi, Circuit.eval_comp,
      Circuit.eval_wiring, Formula.eval_toCircuit, hwire 0]
  have hv3 : (findingPolygonCircuit n hn).eval polygonInterpretation pts 3 =
      (manhattanCornerFormula n hn).eval polygonInterpretation
        (Fin.append (fun _ : Fin 1 ↦ crn4 1) pts) := by
    rw [hout]; simp [octagonAssemblyCircuit, Circuit.eval_pi, Circuit.eval_comp,
      Circuit.eval_wiring, Formula.eval_toCircuit, hwire 1]
  have hv5 : (findingPolygonCircuit n hn).eval polygonInterpretation pts 5 =
      (manhattanCornerFormula n hn).eval polygonInterpretation
        (Fin.append (fun _ : Fin 1 ↦ crn4 2) pts) := by
    rw [hout]; simp [octagonAssemblyCircuit, Circuit.eval_pi, Circuit.eval_comp,
      Circuit.eval_wiring, Formula.eval_toCircuit, hwire 2]
  have hv7 : (findingPolygonCircuit n hn).eval polygonInterpretation pts 7 =
      (manhattanCornerFormula n hn).eval polygonInterpretation
        (Fin.append (fun _ : Fin 1 ↦ crn4 3) pts) := by
    rw [hout]; simp [octagonAssemblyCircuit, Circuit.eval_pi, Circuit.eval_comp,
      Circuit.eval_wiring, Formula.eval_toCircuit, hwire 3]
  constructor
  · intro k
    change (findingPolygonCircuit n hn).eval polygonInterpretation pts k ∈ Set.range pts
    match k with
    | 0 => rw [hv0, hext0]; exact hright.1
    | 1 => rw [hv1]; exact hc0.1
    | 2 => rw [hv2, hext1]; exact htop.1
    | 3 => rw [hv3]; exact hc1.1
    | 4 => rw [hv4, hext2]; exact hleft.1
    | 5 => rw [hv5]; exact hc2.1
    | 6 => rw [hv6, hext3]; exact hdown.1
    | 7 => rw [hv7]; exact hc3.1
  · intro p hp; change p 0 ≤ (findingPolygonCircuit n hn).eval polygonInterpretation pts 0 0
    rw [hv0, hext0]; exact hright.2 p hp
  · intro p hp; change p 1 ≤ (findingPolygonCircuit n hn).eval polygonInterpretation pts 2 1
    rw [hv2, hext1]; exact htop.2 p hp
  · intro p hp; change (findingPolygonCircuit n hn).eval polygonInterpretation pts 4 0 ≤ p 0
    rw [hv4, hext2]; exact hleft.2 p hp
  · intro p hp; change (findingPolygonCircuit n hn).eval polygonInterpretation pts 6 1 ≤ p 1
    rw [hv6, hext3]; exact hdown.2 p hp
  · intro p hp
    have htr : topRightCorner ⟨(findingPolygonCircuit n hn).eval polygonInterpretation pts⟩ =
        crn4 0 := by
      apply point_ext <;> simp [hv0, hv2, hcrn0]
    rw [htr]; change manhattanDist ((findingPolygonCircuit n hn).eval polygonInterpretation pts 1)
      (crn4 0) ≤ manhattanDist p (crn4 0)
    rw [hv1]; exact hc0.2 p hp
  · intro p hp
    have htl : topLeftCorner ⟨(findingPolygonCircuit n hn).eval polygonInterpretation pts⟩ =
        crn4 1 := by
      apply point_ext <;> simp [hv4, hv2, hcrn1]
    rw [htl]; change manhattanDist ((findingPolygonCircuit n hn).eval polygonInterpretation pts 3)
      (crn4 1) ≤ manhattanDist p (crn4 1)
    rw [hv3]; exact hc1.2 p hp
  · intro p hp
    have hbl : bottomLeftCorner ⟨(findingPolygonCircuit n hn).eval polygonInterpretation pts⟩ =
        crn4 2 := by
      apply point_ext <;> simp [hv4, hv6, hcrn2]
    rw [hbl]; change manhattanDist ((findingPolygonCircuit n hn).eval polygonInterpretation pts 5)
      (crn4 2) ≤ manhattanDist p (crn4 2)
    rw [hv5]; exact hc2.2 p hp
  · intro p hp
    have hbr : bottomRightCorner ⟨(findingPolygonCircuit n hn).eval polygonInterpretation pts⟩ =
        crn4 3 := by
      apply point_ext <;> simp [hv0, hv6, hcrn3]
    rw [hbr]; change manhattanDist ((findingPolygonCircuit n hn).eval polygonInterpretation pts 7)
      (crn4 3) ≤ manhattanDist p (crn4 3)
    rw [hv7]; exact hc3.2 p hp

/-! ### Stage 2a: `O(1)`-Depth, `O(n)`-Work Point-in-Octagon Filter Circuit (Section 3.2 & 3.4) -/

/-- Gate operations for Stage 2a (`buildingFilter`): edge half-plane test, vertex equality test,
and Boolean connectives, all with fan-in at most `3`. -/
inductive FilterCheckOp : Type where
  /-- Test `0 ≤ cross2D (v₁ - v₀) (p - v₀)` for a directed edge `(v₀, v₁)` and query point `p`. -/
  | edgeHalfPlane
  /-- Test point equality `p = v`. -/
  | eqPoint
  /-- Boolean negation. -/
  | bNot
  /-- Boolean conjunction. -/
  | bAnd
  /-- Boolean disjunction. -/
  | bOr

/-- Signature for Stage 2a (`buildingFilter`), with constant fan-in at most `3`. -/
abbrev filterCheckSignature : Signature where
  Op := FilterCheckOp
  Arity
    | .edgeHalfPlane => 3
    | .eqPoint => 2
    | .bNot => 1
    | .bAnd => 2
    | .bOr => 2

/-- Interpretation of `filterCheckSignature` on `EuclideanSpace ℝ (Fin 2) ⊕ Bool`. -/
noncomputable def filterCheckInterpretation :
    Interpretation filterCheckSignature (EuclideanSpace ℝ (Fin 2) ⊕ Bool)
  | .edgeHalfPlane, args =>
      match args 0, args 1, args 2 with
      | .inl v₀, .inl v₁, .inl p => by
          classical exact .inr (if 0 ≤ cross2D (v₁ - v₀) (p - v₀) then true else false)
      | _, _, _ => .inr false
  | .eqPoint, args =>
      match args 0, args 1 with
      | .inl p, .inl v => by classical exact .inr (if p = v then true else false)
      | _, _ => .inr false
  | .bNot, args =>
      match args 0 with
      | .inr b => .inr (!b)
      | .inl _ => .inr false
  | .bAnd, args =>
      match args 0, args 1 with
      | .inr a, .inr b => .inr (a && b)
      | _, _ => .inr false
  | .bOr, args =>
      match args 0, args 1 with
      | .inr a, .inr b => .inr (a || b)
      | _, _ => .inr false

private theorem filterCheckSignature_arity_le : ∀ op : filterCheckSignature.Op,
    filterCheckSignature.Arity op ≤ 3 := by
  intro op
  cases op <;> decide

private def tree8 (op : filterCheckSignature.Op) (hop : filterCheckSignature.Arity op = 2)
    (f : Fin 8 → Formula filterCheckSignature 9) : Formula filterCheckSignature 9 :=
  let g := Formula.gate₂ op hop
  g (g (g (f 0) (f 1)) (g (f 2) (f 3))) (g (g (f 4) (f 5)) (g (f 6) (f 7)))

private def singlePointCandidateFormula : Formula filterCheckSignature 9 :=
  let v (k : Fin 8) : Formula filterCheckSignature 9 := Formula.input (Fin.castSucc k)
  let p : Formula filterCheckSignature 9 := Formula.input (Fin.last 8)
  let edgeCheck (k : Fin 8) : Formula filterCheckSignature 9 :=
    Formula.gate (σ := filterCheckSignature) .edgeHalfPlane ![v k, v (k + 1), p]
  let eqCheck (k : Fin 8) : Formula filterCheckSignature 9 :=
    Formula.gate (σ := filterCheckSignature) .eqPoint ![p, v k]
  let inOct := tree8 .bAnd rfl edgeCheck
  let isVert := tree8 .bOr rfl eqCheck
  Formula.gate (σ := filterCheckSignature) .bOr
    ![isVert, Formula.gate (σ := filterCheckSignature) .bNot ![inOct]]

private theorem singlePointCandidateFormula_depth :
    singlePointCandidateFormula.depth ≤ 6 := by
  have hedge : ∀ k : Fin 8,
      (Formula.gate (σ := filterCheckSignature) .edgeHalfPlane
        ![Formula.input (Fin.castSucc k), Formula.input (Fin.castSucc (k + 1)),
          Formula.input (Fin.last 8)]).depth = 1 := fun k ↦ by
    simp [Formula.depth_gate, Fin.univ_succ, Finset.sup_insert]
  have heq : ∀ k : Fin 8,
      (Formula.gate (σ := filterCheckSignature) .eqPoint
        ![Formula.input (Fin.last 8), Formula.input (Fin.castSucc k)]).depth = 1 := fun k ↦ by
    simp [Formula.depth_gate, Fin.univ_succ, Finset.sup_insert]
  have htree : ∀ (op : filterCheckSignature.Op) (hop : filterCheckSignature.Arity op = 2)
      (f : Fin 8 → Formula filterCheckSignature 9),
      (∀ k, (f k).depth = 1) → (tree8 op hop f).depth = 4 := by
    intro op hop f hf
    rw [← Formula.depthWith_one]
    simp only [tree8, Formula.depthWith_gate₂, Formula.depthWith_one, hf, Pi.one_apply, max_self]
    norm_num
  unfold singlePointCandidateFormula
  rw [Formula.depth_gate]
  have hnot_le : (Formula.gate (σ := filterCheckSignature) .bNot
      ![tree8 .bAnd rfl fun k : Fin 8 ↦
        Formula.gate (σ := filterCheckSignature) .edgeHalfPlane
          ![Formula.input (Fin.castSucc k), Formula.input (Fin.castSucc (k + 1)),
            Formula.input (Fin.last 8)]]).depth ≤ 5 := by
    rw [Formula.depth_gate]
    refine Nat.succ_le_succ (Finset.sup_le fun j _ ↦ ?_)
    fin_cases j
    change (tree8 .bAnd rfl fun k : Fin 8 ↦
      Formula.gate (σ := filterCheckSignature) .edgeHalfPlane
        ![Formula.input (Fin.castSucc k), Formula.input (Fin.castSucc (k + 1)),
          Formula.input (Fin.last 8)]).depth ≤ 4
    rw [htree .bAnd rfl _ hedge]
  refine Nat.succ_le_succ (Finset.sup_le fun j _ ↦ ?_)
  fin_cases j
  · change (tree8 .bOr rfl fun k : Fin 8 ↦
      Formula.gate (σ := filterCheckSignature) .eqPoint
        ![Formula.input (Fin.last 8), Formula.input (Fin.castSucc k)]).depth ≤ 5
    rw [htree .bOr rfl _ heq]
    omega
  · exact hnot_le

private theorem singlePointCandidateFormula_size :
    singlePointCandidateFormula.size = 32 := by
  have hedge : ∀ k : Fin 8,
      (Formula.gate (σ := filterCheckSignature) .edgeHalfPlane
        ![Formula.input (Fin.castSucc k), Formula.input (Fin.castSucc (k + 1)),
          Formula.input (Fin.last 8)]).size = 1 := fun k ↦ by
    simp [Formula.size_gate, Fin.sum_univ_three]
  have heq : ∀ k : Fin 8,
      (Formula.gate (σ := filterCheckSignature) .eqPoint
        ![Formula.input (Fin.last 8), Formula.input (Fin.castSucc k)]).size = 1 := fun k ↦ by
    simp [Formula.size_gate, Fin.sum_univ_two]
  have htree : ∀ (op : filterCheckSignature.Op) (hop : filterCheckSignature.Arity op = 2)
      (f : Fin 8 → Formula filterCheckSignature 9),
      (∀ k, (f k).size = 1) → (tree8 op hop f).size = 15 := by
    intro op hop f hf
    simp only [tree8, Formula.size_gate₂, hf]
  unfold singlePointCandidateFormula
  rw [Formula.size_gate]
  change (∑ j : Fin 2, _) + 1 = 32
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Formula.size_gate, Fin.sum_univ_one]
  rw [htree .bOr rfl _ heq, htree .bAnd rfl _ hedge]

private theorem eval_singlePointCandidateFormula (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8)
    (p : EuclideanSpace ℝ (Fin 2)) :
    singlePointCandidateFormula.eval filterCheckInterpretation
      (Fin.snoc (fun k : Fin 8 ↦ Sum.inl (oct k)) (Sum.inl p)) =
      Sum.inr (by classical exact if isCandidate oct p then true else false) := by
  classical
  set x : Fin 9 → EuclideanSpace ℝ (Fin 2) ⊕ Bool :=
    Fin.snoc (fun j : Fin 8 ↦ Sum.inl (oct j)) (Sum.inl p)
  set e : Fin 8 → Bool := fun k ↦
    if 0 ≤ cross2D (oct (k + 1) - oct k) (p - oct k) then true else false
  set q : Fin 8 → Bool := fun k ↦ if p = oct k then true else false
  have hx_last : x (Fin.last 8) = Sum.inl p := Fin.snoc_last _ _
  have hin : ∀ k : Fin 8,
      (Formula.gate (σ := filterCheckSignature) .edgeHalfPlane
        ![Formula.input (Fin.castSucc k), Formula.input (Fin.castSucc (k + 1)),
          Formula.input (Fin.last 8)]).eval filterCheckInterpretation x = Sum.inr (e k) := by
    intro k
    rw [Formula.eval_gate]
    simp only [filterCheckInterpretation, Formula.eval_input, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hx_last, x, Fin.snoc_castSucc, e]
  have heq : ∀ k : Fin 8,
      (Formula.gate (σ := filterCheckSignature) .eqPoint
        ![Formula.input (Fin.last 8), Formula.input (Fin.castSucc k)]).eval
        filterCheckInterpretation x = Sum.inr (q k) := by
    intro k
    rw [Formula.eval_gate]
    simp only [filterCheckInterpretation, Formula.eval_input, Matrix.cons_val_zero,
      Matrix.cons_val_one, hx_last, x, Fin.snoc_castSucc, q]
  have hand : (tree8 .bAnd rfl fun k : Fin 8 ↦
      Formula.gate (σ := filterCheckSignature) .edgeHalfPlane
        ![Formula.input (Fin.castSucc k), Formula.input (Fin.castSucc (k + 1)),
          Formula.input (Fin.last 8)]).eval filterCheckInterpretation x =
      Sum.inr (((e 0 && e 1) && (e 2 && e 3)) && ((e 4 && e 5) && (e 6 && e 7))) := by
    simp only [tree8, Formula.eval_gate₂, hin, filterCheckInterpretation]
    rfl
  have hor : (tree8 .bOr rfl fun k : Fin 8 ↦
      Formula.gate (σ := filterCheckSignature) .eqPoint
        ![Formula.input (Fin.last 8), Formula.input (Fin.castSucc k)]).eval
      filterCheckInterpretation x =
      Sum.inr (((q 0 || q 1) || (q 2 || q 3)) || ((q 4 || q 5) || (q 6 || q 7))) := by
    simp only [tree8, Formula.eval_gate₂, heq, filterCheckInterpretation]
    rfl
  have hnot_eval : (Formula.gate (σ := filterCheckSignature) .bNot
      ![tree8 .bAnd rfl fun k : Fin 8 ↦
        Formula.gate (σ := filterCheckSignature) .edgeHalfPlane
          ![Formula.input (Fin.castSucc k), Formula.input (Fin.castSucc (k + 1)),
            Formula.input (Fin.last 8)]]).eval filterCheckInterpretation x =
      Sum.inr (!(((e 0 && e 1) && (e 2 && e 3)) && ((e 4 && e 5) && (e 6 && e 7)))) := by
    rw [Formula.eval_gate]
    simp only [filterCheckInterpretation, Matrix.cons_val_zero, hand]
  unfold singlePointCandidateFormula
  rw [Formula.eval_gate]
  simp only [filterCheckInterpretation, Matrix.cons_val_zero, Matrix.cons_val_one, hor, hnot_eval]
  congr 1
  have hand_iff : (((e 0 && e 1) && (e 2 && e 3)) && ((e 4 && e 5) && (e 6 && e 7))) = true ↔
      inOctagonHalfPlanes oct p := by
    rw [inOctagonHalfPlanes_iff]
    simp only [Bool.and_eq_true, e, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, ⟨⟨h4, h5⟩, ⟨h6, h7⟩⟩⟩ k
      match k with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
      | 3 => exact h3
      | 4 => exact h4
      | 5 => exact h5
      | 6 => exact h6
      | 7 => exact h7
    · intro h
      exact ⟨⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩⟩, ⟨⟨h 4, h 5⟩, ⟨h 6, h 7⟩⟩⟩
  have hor_iff : (((q 0 || q 1) || (q 2 || q 3)) || ((q 4 || q 5) || (q 6 || q 7))) = true ↔
      ∃ k : Fin 8, p = oct k := by
    simp only [Bool.or_eq_true, q, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
    constructor
    · rintro ((⟨h0 | h1⟩ | ⟨h2 | h3⟩) | (⟨h4 | h5⟩ | ⟨h6 | h7⟩))
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
      · exact ⟨4, h4⟩
      · exact ⟨5, h5⟩
      · exact ⟨6, h6⟩
      · exact ⟨7, h7⟩
    · rintro ⟨k, hk⟩
      match k with
      | 0 => exact Or.inl (Or.inl (Or.inl hk))
      | 1 => exact Or.inl (Or.inl (Or.inr hk))
      | 2 => exact Or.inl (Or.inr (Or.inl hk))
      | 3 => exact Or.inl (Or.inr (Or.inr hk))
      | 4 => exact Or.inr (Or.inl (Or.inl hk))
      | 5 => exact Or.inr (Or.inl (Or.inr hk))
      | 6 => exact Or.inr (Or.inr (Or.inl hk))
      | 7 => exact Or.inr (Or.inr (Or.inr hk))
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, hor_iff, isCandidate_iff,
    ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not, ne_eq]
  rw [hand_iff]

private def filterSelectWire (n : ℕ) (i : Fin n) : Fin 9 → Fin (8 + n) :=
  Fin.lastCases (Fin.natAdd 8 i) (fun k : Fin 8 ↦ Fin.castAdd n k)

/-- **Stage 2a Parallel Circuit (`buildingFilterCircuit`, Sections 3.2 & 3.4)**: takes the eight
octagon vertices and `n` points (`8 + n` inputs) and classifies all `n` points in parallel in
constant depth `≤ 6` (`O(1)`) and linear work `32 * n` (`O(n)`). -/
def buildingFilterCircuit (n : ℕ) : Circuit filterCheckSignature (8 + n) n :=
  Circuit.pi fun i : Fin n ↦
    singlePointCandidateFormula.toCircuit.comp
      (Circuit.wiring filterCheckSignature (filterSelectWire n i))

/-- **Stage 2a Constant Parallel Depth (`main.tex:272`)**: `buildingFilterCircuit n` has depth
at most `6`, completely independent of `n` (`O(1)`). -/
theorem buildingFilterCircuit_depth_le (n : ℕ) :
    (buildingFilterCircuit n).depth ≤ 6 := by
  unfold buildingFilterCircuit
  refine Circuit.depth_pi_le _ fun i ↦ ?_
  have hcomp := Circuit.depth_comp_le singlePointCandidateFormula.toCircuit
    (Circuit.wiring filterCheckSignature (filterSelectWire n i))
  rw [depth_wiring_eq_zero, add_zero] at hcomp
  exact hcomp.trans ((Formula.depth_toCircuit_le _).trans singlePointCandidateFormula_depth)

/-- **Stage 2a Linear Work**: `buildingFilterCircuit n` has exact size `32 * n` (`O(n)`). -/
theorem buildingFilterCircuit_size (n : ℕ) :
    (buildingFilterCircuit n).size = 32 * n := by
  unfold buildingFilterCircuit
  rw [Circuit.size_pi]
  simp only [Circuit.size_comp, Circuit.size_wiring, Formula.size_toCircuit,
    singlePointCandidateFormula_size, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- `buildingFilterCircuit n` has constant fan-in at most `3`. -/
theorem buildingFilterCircuit_fanIn (n : ℕ) :
    (buildingFilterCircuit n).FanInAtMost 3 :=
  fanInAtMost_of_signature filterCheckSignature_arity_le _

/-- **Stage 2a Circuit Correctness**: `buildingFilterCircuit n` computes `buildingFilter pts oct`
on every input array `pts` and octagon `oct`. -/
theorem buildingFilterCircuit_eval {n : ℕ} (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8)
    (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    (buildingFilterCircuit n).eval filterCheckInterpretation
      (Fin.append (fun k : Fin 8 ↦ Sum.inl (oct k)) (fun j : Fin n ↦ Sum.inl (pts j))) i =
      Sum.inr (buildingFilter pts oct i) := by
  unfold buildingFilterCircuit
  rw [Circuit.eval_pi]
  dsimp only
  rw [Circuit.eval_comp, Circuit.eval_wiring, Formula.eval_toCircuit]
  have harg : (Fin.append (fun k : Fin 8 ↦ (Sum.inl (oct k) : EuclideanSpace ℝ (Fin 2) ⊕ Bool))
      (fun j : Fin n ↦ Sum.inl (pts j)) ∘ filterSelectWire n i) =
      Fin.snoc (fun k : Fin 8 ↦ Sum.inl (oct k)) (Sum.inl (pts i)) := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp only [Function.comp_apply, filterSelectWire, Fin.lastCases_last, Fin.append_right,
        Fin.snoc_last]
    · intro k
      simp only [Function.comp_apply, filterSelectWire, Fin.lastCases_castSucc, Fin.append_left,
        Fin.snoc_castSucc]
  rw [harg, eval_singlePointCandidateFormula oct (pts i)]
  congr 1
  rw [Bool.eq_iff_iff, buildingFilter_eq_true_iff]
  classical
  simp

/-! ### Stage 2b: Work-Efficient Blelloch Parallel Exclusive Scan Circuit (Section 3.4 & 4.1.1) -/

/-- Additive monoid operations (`0`, `+`) for parallel prefix-sum (scan) circuits. -/
inductive AddScanOp : Type where
  /-- Constant `0`. -/
  | zero
  /-- Binary addition `+`. -/
  | add

/-- Algebraic signature for parallel prefix-sum circuits, with fan-in at most `2`. -/
abbrev addScanSignature : Signature where
  Op := AddScanOp
  Arity
    | .zero => 0
    | .add => 2

/-- Standard natural-number interpretation `(ℕ, +, 0)` of `addScanSignature`. -/
def addScanInterpretation : Interpretation addScanSignature ℕ
  | .zero, _ => 0
  | .add, args => args 0 + args 1

private theorem addScanSignature_arity_le : ∀ op : addScanSignature.Op,
    addScanSignature.Arity op ≤ 2 := by
  intro op
  cases op <;> decide

/-- Pairwise-sum contraction layer: maps `x : Fin n → ℕ` to `(fun k ↦ x (2k) + x (2k+1), x)`. -/
private def scanPairLayer (n : ℕ) : Circuit addScanSignature n (n / 2 + n) :=
  let pairs : Circuit addScanSignature n (n / 2) :=
    Circuit.pi fun k : Fin (n / 2) ↦
      Circuit.oneGate (σ := addScanSignature) .add
        ![⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩]
  pairs.append (Circuit.id addScanSignature n)

private theorem scanPairLayer_size (n : ℕ) : (scanPairLayer n).size = n / 2 := by
  unfold scanPairLayer
  dsimp only
  simp [Circuit.size_append, Circuit.size_pi, Circuit.size_oneGate, Circuit.size_wiring]

private theorem scanPairLayer_depth_le (n : ℕ) : (scanPairLayer n).depth ≤ 1 := by
  unfold scanPairLayer
  dsimp only
  have hp : (Circuit.pi fun k : Fin (n / 2) ↦
      Circuit.oneGate (σ := addScanSignature) (n := n) .add
        ![⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩]).depth ≤ 1 :=
    Circuit.depth_pi_le _ fun _ ↦ by simp [Circuit.depth_oneGate]
  have hid : (Circuit.id addScanSignature n).depth = 0 := depth_wiring_eq_zero _
  have ha := Circuit.depth_append_le
    (Circuit.pi fun k : Fin (n / 2) ↦
      Circuit.oneGate (σ := addScanSignature) (n := n) .add
        ![⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩])
    (Circuit.id addScanSignature n)
  omega

/-- Expansion layer: given `(s : Fin (n / 2 + 1) → ℕ, x : Fin n → ℕ)` where
`s k = prefixSum (2k) x`, produces all `n + 1` prefix sums `j ↦ prefixSum j x` in depth `≤ 1`. -/
private def scanExpandLayer (n : ℕ) : Circuit addScanSignature ((n / 2 + 1) + n) (n + 1) :=
  Circuit.pi fun j : Fin (n + 1) ↦
    if h : j.val % 2 = 0 then
      Circuit.wiring addScanSignature (fun _ ↦ Fin.castAdd n ⟨j.val / 2, by omega⟩)
    else
      Circuit.oneGate (σ := addScanSignature) .add
        ![Fin.castAdd n ⟨j.val / 2, by omega⟩, Fin.natAdd (n / 2 + 1) ⟨j.val - 1, by omega⟩]

private theorem scanExpandLayer_depth_le (n : ℕ) : (scanExpandLayer n).depth ≤ 1 := by
  unfold scanExpandLayer
  refine Circuit.depth_pi_le _ fun j ↦ ?_
  split_ifs
  · simp
  · simp [Circuit.depth_oneGate]

private theorem sum_odd_indicator (n : ℕ) :
    (∑ j : Fin (n + 1), if j.val % 2 = 0 then 0 else 1) = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.val_castSucc]
    rw [ih, Fin.val_last]
    split_ifs <;> omega

private theorem scanExpandLayer_size (n : ℕ) : (scanExpandLayer n).size = (n + 1) / 2 := by
  unfold scanExpandLayer
  rw [Circuit.size_pi]
  have hterm : ∀ j : Fin (n + 1),
      (if h : j.val % 2 = 0 then
          Circuit.wiring addScanSignature (fun _ ↦ Fin.castAdd n ⟨j.val / 2, by omega⟩)
        else
          Circuit.oneGate (σ := addScanSignature) .add
            ![Fin.castAdd n ⟨j.val / 2, by omega⟩,
              Fin.natAdd (n / 2 + 1) ⟨j.val - 1, by omega⟩]).size =
        if j.val % 2 = 0 then 0 else 1 := by
    intro j
    split_ifs <;> simp [Circuit.size_wiring, Circuit.size_oneGate]
  simp_rw [hterm]
  exact sum_odd_indicator n

/-- **Work-Efficient Blelloch / Ladner–Fischer Parallel Exclusive Prefix-Sum Circuit
(`blellochScanCircuit`, Section 3.4 & 4.1.1, `main.tex:265, 272, 306`)**:
computes all `n + 1` exclusive prefix sums `j ↦ TauCeti.prefixSum j.val x` (both every scatter
address `exclusiveScan` and `selectedCount`) in `O(log n)` parallel depth and `O(n)` total work
for arbitrary `n : ℕ`. -/
def blellochScanCircuit : (n : ℕ) → Circuit addScanSignature n (n + 1)
  | 0 => Circuit.oneGate (σ := addScanSignature) .zero Fin.elim0
  | 1 => (Circuit.oneGate (σ := addScanSignature) .zero Fin.elim0).append
      (Circuit.id addScanSignature 1)
  | n + 2 =>
      let m := (n + 2) / 2
      have _hm : m < n + 2 := by omega
      (scanExpandLayer (n + 2)).comp ((parId (blellochScanCircuit m) (n + 2)).comp
        (scanPairLayer (n + 2)))
termination_by n => n

private theorem prefixSum_pairs {n : ℕ} (x : Fin n → ℕ) (k : ℕ) (hk : k ≤ n / 2) :
    TauCeti.prefixSum k (fun r : Fin (n / 2) ↦
      x ⟨2 * r.val, by omega⟩ + x ⟨2 * r.val + 1, by omega⟩) =
      TauCeti.prefixSum (2 * k) x := by
  induction k with
  | zero => simp [TauCeti.prefixSum_zero]
  | succ r ih =>
    have hr : r < n / 2 := by omega
    rw [TauCeti.prefixSum_succ hr, ih (by omega)]
    have h2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [h2, TauCeti.prefixSum_succ (by omega), TauCeti.prefixSum_succ (by omega), add_assoc]

/-- **Blelloch Scan Circuit Correctness**: for every `n : ℕ`, input `x : Fin n → ℕ`, and output
index `j : Fin (n + 1)`, `blellochScanCircuit n` computes `TauCeti.prefixSum j.val x`. -/
theorem blellochScanCircuit_eval :
    ∀ (n : ℕ) (x : Fin n → ℕ) (j : Fin (n + 1)),
      (blellochScanCircuit n).eval addScanInterpretation x j = TauCeti.prefixSum j.val x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x j
    match n with
    | 0 =>
      fin_cases j
      simp [blellochScanCircuit, Circuit.eval_oneGate, addScanInterpretation,
        TauCeti.prefixSum_zero]
    | 1 =>
      match j with
      | 0 =>
        rw [blellochScanCircuit, Circuit.eval_append]
        have h0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 0 := rfl
        rw [h0, Fin.append_left, Circuit.eval_oneGate]
        simp [addScanInterpretation, TauCeti.prefixSum_zero]
      | 1 =>
        rw [blellochScanCircuit, Circuit.eval_append]
        have h1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 0 := rfl
        rw [h1, Fin.append_right, Circuit.eval_wiring]
        simp [TauCeti.prefixSum_succ (show 0 < 1 by omega), TauCeti.prefixSum_zero]
    | k + 2 =>
      have hm : (k + 2) / 2 < k + 2 := by omega
      have hpair : (scanPairLayer (k + 2)).eval addScanInterpretation x =
          Fin.append (fun r : Fin ((k + 2) / 2) ↦
            x ⟨2 * r.val, by omega⟩ + x ⟨2 * r.val + 1, by omega⟩) x := by
        unfold scanPairLayer
        rw [Circuit.eval_append, Circuit.eval_wiring]
        congr 1
        funext r
        simp [Circuit.eval_pi, Circuit.eval_oneGate, addScanInterpretation]
      have hrec : (parId (blellochScanCircuit ((k + 2) / 2)) (k + 2)).eval addScanInterpretation
          ((scanPairLayer (k + 2)).eval addScanInterpretation x) =
          Fin.append (fun r : Fin ((k + 2) / 2 + 1) ↦ TauCeti.prefixSum (2 * r.val) x) x := by
        rw [hpair, eval_parId, Fin.append_comp_castAdd, Fin.append_comp_natAdd]
        congr 1
        funext r
        rw [ih ((k + 2) / 2) hm _ r]
        exact prefixSum_pairs x r.val (Nat.le_of_lt_succ r.isLt)
      rw [blellochScanCircuit, Circuit.eval_comp, Circuit.eval_comp, hrec]
      unfold scanExpandLayer
      rw [Circuit.eval_pi]
      dsimp only
      split_ifs with heven
      · simp only [Circuit.eval_wiring, Function.comp_apply, Fin.append_left]
        have h2 : 2 * (j.val / 2) = j.val := by omega
        rw [h2]
      · simp only [Circuit.eval_oneGate, addScanInterpretation, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.append_left, Fin.append_right]
        have h2 : 2 * (j.val / 2) = j.val - 1 := by omega
        have hlt : j.val - 1 < k + 2 := by omega
        have hsucc : (j.val - 1) + 1 = j.val := by omega
        rw [h2, ← TauCeti.prefixSum_succ hlt, hsucc]

/-- Specialization of `blellochScanCircuit_eval` to exclusive-scan scatter addresses
`exclusiveScan flag i` (`i : Fin n`). -/
theorem blellochScanCircuit_eval_exclusiveScan {n : ℕ} (flag : Fin n → Bool) (i : Fin n) :
    (blellochScanCircuit n).eval addScanInterpretation (flagBit flag) i.castSucc =
      exclusiveScan flag i := by
  rw [blellochScanCircuit_eval, exclusiveScan_eq_prefixSum, Fin.val_castSucc]

/-- Specialization of `blellochScanCircuit_eval` to the total candidate count
`selectedCount flag`. -/
theorem blellochScanCircuit_eval_selectedCount {n : ℕ} (flag : Fin n → Bool) :
    (blellochScanCircuit n).eval addScanInterpretation (flagBit flag) (Fin.last n) =
      selectedCount flag := by
  rw [blellochScanCircuit_eval, selectedCount_eq_prefixSum, Fin.val_last]

/-- **Blelloch Scan Logarithmic Parallel Depth (`main.tex:265, 272, 306`)**:
`(blellochScanCircuit n).depth ≤ 2 * ⌊log₂ n⌋ + 1` (`O(log n)`). -/
theorem blellochScanCircuit_depth_le (n : ℕ) :
    (blellochScanCircuit n).depth ≤ 2 * Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [blellochScanCircuit, Circuit.depth_oneGate]
    | 1 =>
      unfold blellochScanCircuit
      have ha := Circuit.depth_append_le
        (Circuit.oneGate (σ := addScanSignature) (n := 1) .zero Fin.elim0)
        (Circuit.id addScanSignature 1)
      have h0 : (Circuit.oneGate (σ := addScanSignature) (n := 1) .zero Fin.elim0).depth = 1 :=
        Circuit.depth_oneGate _ _
      have hid : (Circuit.id addScanSignature 1).depth = 0 := depth_wiring_eq_zero _
      omega
    | k + 2 =>
      have hm : (k + 2) / 2 < k + 2 := by omega
      have hlog : Nat.log 2 (k + 2) = Nat.log 2 ((k + 2) / 2) + 1 := by
        rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
        have hlo : 2 ^ Nat.log 2 ((k + 2) / 2) ≤ (k + 2) / 2 :=
          Nat.pow_log_le_self 2 (by omega)
        have hhi : (k + 2) / 2 < 2 ^ (Nat.log 2 ((k + 2) / 2) + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num) _
        constructor
        · rw [pow_succ]; omega
        · rw [pow_succ]; omega
      rw [blellochScanCircuit]
      have hc1 := Circuit.depth_comp_le (scanExpandLayer (k + 2))
        ((parId (blellochScanCircuit ((k + 2) / 2)) (k + 2)).comp (scanPairLayer (k + 2)))
      have hc2 := Circuit.depth_comp_le
        (parId (blellochScanCircuit ((k + 2) / 2)) (k + 2)) (scanPairLayer (k + 2))
      have hpar := depth_parId_le (blellochScanCircuit ((k + 2) / 2)) (k := k + 2)
      have hexp := scanExpandLayer_depth_le (k + 2)
      have hpair := scanPairLayer_depth_le (k + 2)
      have hrec := ih ((k + 2) / 2) hm
      omega

/-- **Blelloch Scan Linear Work (`main.tex:272`)**: for every `n ≥ 1`,
`(blellochScanCircuit n).size ≤ 2 * n` (`O(n)` total work). -/
theorem blellochScanCircuit_size_le {n : ℕ} (hn : 0 < n) :
    (blellochScanCircuit n).size ≤ 2 * n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      simp [blellochScanCircuit, Circuit.size_append, Circuit.size_oneGate, Circuit.size_wiring]
    | k + 2 =>
      have hm_lt : (k + 2) / 2 < k + 2 := by omega
      have hm_pos : 0 < (k + 2) / 2 := by omega
      rw [blellochScanCircuit, Circuit.size_comp, Circuit.size_comp, size_parId,
        scanPairLayer_size, scanExpandLayer_size]
      have hrec := ih ((k + 2) / 2) hm_lt hm_pos
      omega

/-- `blellochScanCircuit n` has fan-in at most `2`. -/
theorem blellochScanCircuit_fanIn (n : ℕ) :
    (blellochScanCircuit n).FanInAtMost 2 :=
  fanInAtMost_of_signature addScanSignature_arity_le _

/-! ### Combined Section 3.4 Parallel Complexity Theorem (`main.tex:271–273`) -/

/-- **Combined Filtering Complexity Theorem (Section 3.4, `main.tex:271–273`)**:
across all three filtering phases — Stage 1 (`findingPolygonCircuit`), Stage 2a
(`buildingFilterCircuit`), and Stage 2b (`blellochScanCircuit`) — the total parallel depth is at
most `4 * ⌈log₂ n⌉ + 8` (`O(log n)`) and the total work (combined circuit size) is at most `42 * n`
(`O(n)`), while every phase has constant fan-in at most `3`. -/
theorem filtering_parallel_complexity (n : ℕ) (hn : 0 < n) :
    (findingPolygonCircuit n hn).depth + (buildingFilterCircuit n).depth +
        (blellochScanCircuit n).depth ≤ 4 * Nat.clog 2 n + 8 ∧
      (findingPolygonCircuit n hn).size + (buildingFilterCircuit n).size +
        (blellochScanCircuit n).size ≤ 42 * n := by
  have hd1 := findingPolygonCircuit_depth_le n hn
  have hd2 := buildingFilterCircuit_depth_le n
  have hd3 := blellochScanCircuit_depth_le n
  have hlog_le : Nat.log 2 n ≤ Nat.clog 2 n := Nat.log_le_clog 2 n
  have hs1 := findingPolygonCircuit_size n hn
  have hs2 := buildingFilterCircuit_size n
  have hs3 := blellochScanCircuit_size_le hn
  omega

end Papers.arxiv_2303_10581
